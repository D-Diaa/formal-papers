module

public import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
public import PaperLib.Probability.JumpDirichletHeatKernel.SubMarkovKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Discrete-Skeleton Exit Integrals and Isotropic Stable Exit-Time Processes

Under standard Lean axioms, measure-theoretic and probabilistic infrastructure for multi-time and
uniform-step
discrete transition chain integrals, isotropic $\alpha$-stable and Brownian exit-time processes
($0 < \alpha \le 2$) on Euclidean space $\mathbb{R}^d$ ($d \ge 1$), pathwise first-exit laws,
Bochner subordination discrete-chain transfer, two-domain $L^q$ exit-time perturbation bounds, and
uniform survival convergence under $L^1$ exit-time convergence and boundary survival regularity.

## Main declarations

* `ProbabilityTheory.multiTimeChainIntegral`, `ProbabilityTheory.discreteChainIntegral`,
  `ProbabilityTheory.measurable_multiTimeChainIntegral`,
  `ProbabilityTheory.multiTimeChainIntegral_nonneg`,
  `ProbabilityTheory.multiTimeChainIntegral_le_one`,
  `ProbabilityTheory.multiTimeChainIntegral_mono_domain`,
  `ProbabilityTheory.multiTimeChainIntegral_gaussian_translate`,
  `ProbabilityTheory.multiTimeChainIntegral_gaussian_linearIsometryEquiv`: recursive multi-time and
  uniform-step discrete chain integrals, measurability, $[0, 1]$ bounds, domain monotonicity, and
  Euclidean equivariance for `ProbabilityTheory.gaussianWholeSpaceKernel`.
* `ProbabilityTheory.IsIsotropicStableExitProcess`,
  `ProbabilityTheory.isIsotropicStableExitProcess_iff`,
  `ProbabilityTheory.not_isIsotropicStableExitProcess_zero`,
  `ProbabilityTheory.exists_not_isIsotropicStableExitProcess`: proxy-free canonical specification
  of an isotropic $\alpha$-stable or Brownian exit-time process on $\mathbb{R}^d$, projections,
  and `Nontrivial` negative witnesses.
* `ProbabilityTheory.IsIsotropicStableExitProcess.exitTime_mono_ae`,
  `ProbabilityTheory.IsIsotropicStableExitProcess.exitTime_eq_zero_of_notMem_ae`,
  `ProbabilityTheory.IsIsotropicStableExitProcess.exitTime_inter_eq_min_ae`,
  `ProbabilityTheory.IsIsotropicStableExitProcess.prob_exitTime_gt_eq_survivalProb`: pathwise
  domain monotonicity, exterior vanishing, intersection minimum law, and killed-density survival
  representation.
* `ProbabilityTheory.IsIsotropicStableExitProcess.discreteChainIntegral_le_of_gaussian_chain_le`,
  `ProbabilityTheory.IsIsotropicStableExitProcess.prob_exitTime_gt_le_of_gaussian_exhaustion`:
  Fubini–Bochner subordination transfer of multi-time Gaussian discrete-chain inequalities to
  uniform discrete chains and open-exhaustion survival probabilities.
* `ProbabilityTheory.IsIsotropicStableExitProcess.lintegral_ennrealAbsDiff_rpow_le`,
  `ProbabilityTheory.IsIsotropicStableExitProcess.lintegral_ennrealAbsDiff_rpow_le_two_mul_max`,
  `ProbabilityTheory.IsIsotropicStableExitProcess.lintegral_ennrealAbsDiff_rpow_le_of_le_one`:
  two-domain $L^q$ exit-time perturbation bounds across all $q > 0$ and fractional $q \in (0, 1]$.
* `IsIsotropicStableExitProcess.tendsto_uniform_survival_of_lintegral_ennrealAbsDiff`,
  `IsIsotropicStableExitProcess.tendsto_survival_of_tendsto_point`: uniform
  and joint spatial survival convergence from uniform $L^1$ exit-time convergence and boundary
  survival regularity.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Multi-Time and Uniform Discrete Chain Integrals -/

section DiscreteChainIntegrals

variable {E : Type*} [MeasurableSpace E]

/-- Multi-time discrete transition chain integral $I_q(U, \mathbf{s}, x, \mu)$, defined recursively
by $I_q(U, [], x, \mu) = 1$ and
$I_q(U, s :: \mathbf{s}', x, \mu) = \int_U q(s, x, y)\,I_q(U, \mathbf{s}', y, \mu)\,d\mu(y)$. -/
noncomputable def multiTimeChainIntegral (q : ℝ → E → E → ℝ) (U : Set E) :
    List ℝ → E → Measure E → ℝ
  | [], _, _ => 1
  | s :: ss, x, μ => ∫ y in U, q s x y * multiTimeChainIntegral q U ss y μ ∂μ

/-- Base case of `ProbabilityTheory.multiTimeChainIntegral` on the empty time list. -/
@[simp, grind =]
lemma multiTimeChainIntegral_nil (q : ℝ → E → E → ℝ) (U : Set E) (x : E) (μ : Measure E) :
    multiTimeChainIntegral q U [] x μ = 1 := rfl

/-- Recursive step of `ProbabilityTheory.multiTimeChainIntegral` on `s :: ss`. -/
@[simp, grind =]
lemma multiTimeChainIntegral_cons (q : ℝ → E → E → ℝ) (U : Set E) (s : ℝ) (ss : List ℝ)
    (x : E) (μ : Measure E) :
    multiTimeChainIntegral q U (s :: ss) x μ =
      ∫ y in U, q s x y * multiTimeChainIntegral q U ss y μ ∂μ := rfl

/-- Single-step evaluation of `ProbabilityTheory.multiTimeChainIntegral`. -/
lemma multiTimeChainIntegral_singleton (q : ℝ → E → E → ℝ) (U : Set E) (s : ℝ)
    (x : E) (μ : Measure E) :
    multiTimeChainIntegral q U [s] x μ = ∫ y in U, q s x y ∂μ := by simp

/-- Uniform-step $k$-fold discrete transition chain integral
$I^{(k)}_q(U, \Delta t, x, \mu) = I_q(U, [\Delta t, \dots, \Delta t], x, \mu)$ with $k$ copies of
step size $\Delta t$. -/
noncomputable def discreteChainIntegral (q : ℝ → E → E → ℝ) (U : Set E) (dt : ℝ) (k : ℕ) (x : E)
    (μ : Measure E := by volume_tac) : ℝ :=
  multiTimeChainIntegral q U (List.replicate k dt) x μ

/-- Definitional unfolding of `ProbabilityTheory.discreteChainIntegral`. -/
lemma discreteChainIntegral_def (q : ℝ → E → E → ℝ) (U : Set E) (dt : ℝ) (k : ℕ)
    (x : E) (μ : Measure E) :
    discreteChainIntegral q U dt k x μ =
      multiTimeChainIntegral q U (List.replicate k dt) x μ := rfl

/-- Zero-step base case of `ProbabilityTheory.discreteChainIntegral`. -/
@[simp, grind =]
lemma discreteChainIntegral_zero (q : ℝ → E → E → ℝ) (U : Set E) (dt : ℝ)
    (x : E) (μ : Measure E) :
    discreteChainIntegral q U dt 0 x μ = 1 := rfl

/-- Inductive step of `ProbabilityTheory.discreteChainIntegral` from $k$ to $k + 1$. -/
@[simp, grind =]
lemma discreteChainIntegral_succ (q : ℝ → E → E → ℝ) (U : Set E) (dt : ℝ) (k : ℕ)
    (x : E) (μ : Measure E) :
    discreteChainIntegral q U dt (k + 1) x μ =
      ∫ y in U, q dt x y * discreteChainIntegral q U dt k y μ ∂μ := by
  simp [discreteChainIntegral_def, List.replicate_succ]

/-- Borel measurability of $x \mapsto I_q(U, \mathbf{s}, x, \mu)$ on an $S$-finite measure space
for any jointly measurable kernel $q$. -/
theorem measurable_multiTimeChainIntegral {μ : Measure E} [SFinite μ] {q : ℝ → E → E → ℝ}
    (hq : Measurable (fun w : ℝ × E × E ↦ q w.1 w.2.1 w.2.2)) (U : Set E) (ss : List ℝ) :
    Measurable (fun x ↦ multiTimeChainIntegral q U ss x μ) := by
  induction ss with
  | nil => exact measurable_const
  | cons s ss ih =>
      have hprod : Measurable (fun xy : E × E ↦
          q s xy.1 xy.2 * multiTimeChainIntegral q U ss xy.2 μ) :=
        (hq.comp (measurable_const.prodMk measurable_id)).mul (ih.comp measurable_snd)
      change Measurable (fun x ↦ ∫ y in U, q s x y * multiTimeChainIntegral q U ss y μ ∂μ)
      exact hprod.stronglyMeasurable.integral_prod_right'.measurable

/-- Borel measurability of $x \mapsto I^{(k)}_q(U, \Delta t, x, \mu)$ for any jointly measurable
kernel $q$. -/
theorem measurable_discreteChainIntegral {μ : Measure E} [SFinite μ] {q : ℝ → E → E → ℝ}
    (hq : Measurable (fun w : ℝ × E × E ↦ q w.1 w.2.1 w.2.2)) (U : Set E) (dt : ℝ) (k : ℕ) :
    Measurable (fun x ↦ discreteChainIntegral q U dt k x μ) :=
  measurable_multiTimeChainIntegral hq U (List.replicate k dt)

/-- Pointwise nonnegativity of $I_q(U, \mathbf{s}, x, \mu)$ for positive-time lists $\mathbf{s}$. -/
theorem multiTimeChainIntegral_nonneg {q : ℝ → E → E → ℝ} (hq_nn : ∀ s > 0, ∀ x y, 0 ≤ q s x y)
    (U : Set E) (μ : Measure E) {ss : List ℝ} (hss : ∀ s ∈ ss, 0 < s) (x : E) :
    0 ≤ multiTimeChainIntegral q U ss x μ := by
  induction ss generalizing x with
  | nil => exact zero_le_one
  | cons s ss ih =>
      have hs : 0 < s := hss s List.mem_cons_self
      have hss' : ∀ r ∈ ss, 0 < r := fun r hr ↦ hss r (List.mem_cons_of_mem s hr)
      rw [multiTimeChainIntegral_cons]
      exact integral_nonneg fun y ↦ mul_nonneg (hq_nn s hs x y) (ih hss' y)

/-- Pointwise nonnegativity of $I^{(k)}_q(U, \Delta t, x, \mu)$ for $\Delta t > 0$. -/
theorem discreteChainIntegral_nonneg {q : ℝ → E → E → ℝ} (hq_nn : ∀ s > 0, ∀ x y, 0 ≤ q s x y)
    (U : Set E) {dt : ℝ} (hdt : 0 < dt) (k : ℕ) (x : E) (μ : Measure E) :
    0 ≤ discreteChainIntegral q U dt k x μ :=
  multiTimeChainIntegral_nonneg hq_nn U μ
    (fun _ hs ↦ (List.mem_replicate.mp hs).2.symm ▸ hdt) x

private lemma integrableOn_mul_multiTimeChainIntegral {μ : Measure E} [SFinite μ]
    {q : ℝ → E → E → ℝ} (hq_meas : Measurable (fun w : ℝ × E × E ↦ q w.1 w.2.1 w.2.2))
    (hq_nn : ∀ s > 0, ∀ x y, 0 ≤ q s x y) (hq_int : ∀ s > 0, ∀ x, Integrable (fun y ↦ q s x y) μ)
    {U V : Set E} (hU : MeasurableSet U) {s : ℝ} (hs : 0 < s)
    {ss : List ℝ} (hss : ∀ r ∈ ss, 0 < r)
    (hbound : ∀ y, multiTimeChainIntegral q V ss y μ ≤ 1) (x : E) :
    IntegrableOn (fun y ↦ q s x y * multiTimeChainIntegral q V ss y μ) U μ := by
  have hgm := measurable_multiTimeChainIntegral (μ := μ) hq_meas V ss
  refine (hq_int s hs x).restrict.mono'
    ((hq_int s hs x).restrict.aestronglyMeasurable.mul hgm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hU] with y _
  rw [Real.norm_of_nonneg
    (mul_nonneg (hq_nn s hs x y) (multiTimeChainIntegral_nonneg hq_nn V μ hss y))]
  exact mul_le_of_le_one_right (hq_nn s hs x y) (hbound y)

/-- Sub-Markov upper bound $I_q(U, \mathbf{s}, x, \mu) \le 1$ for positive-time lists $\mathbf{s}$
and measurable $U \subseteq E$. -/
theorem multiTimeChainIntegral_le_one {μ : Measure E} [SFinite μ] {q : ℝ → E → E → ℝ}
    (hq_meas : Measurable (fun w : ℝ × E × E ↦ q w.1 w.2.1 w.2.2))
    (hq_nn : ∀ s > 0, ∀ x y, 0 ≤ q s x y) (hq_int : ∀ s > 0, ∀ x, Integrable (fun y ↦ q s x y) μ)
    (hq_sub : ∀ s > 0, ∀ x, ∫ y, q s x y ∂μ ≤ 1)
    {U : Set E} (hU : MeasurableSet U) {ss : List ℝ} (hss : ∀ s ∈ ss, 0 < s) (x : E) :
    multiTimeChainIntegral q U ss x μ ≤ 1 := by
  induction ss generalizing x with
  | nil => exact le_rfl
  | cons s ss ih =>
      have hs : 0 < s := hss s List.mem_cons_self
      have hss' : ∀ r ∈ ss, 0 < r := fun r hr ↦ hss r (List.mem_cons_of_mem s hr)
      have hint := integrableOn_mul_multiTimeChainIntegral hq_meas hq_nn hq_int hU hs hss'
        (fun y ↦ ih hss' y) x
      rw [multiTimeChainIntegral_cons]
      calc ∫ y in U, q s x y * multiTimeChainIntegral q U ss y μ ∂μ
          ≤ ∫ y in U, q s x y ∂μ :=
            setIntegral_mono_on hint (hq_int s hs x).integrableOn hU fun y _ ↦
              mul_le_of_le_one_right (hq_nn s hs x y) (ih hss' y)
        _ ≤ ∫ y, q s x y ∂μ :=
            setIntegral_le_integral (hq_int s hs x) (Eventually.of_forall fun y ↦ hq_nn s hs x y)
        _ ≤ 1 := hq_sub s hs x

/-- Sub-Markov upper bound $I^{(k)}_q(U, \Delta t, x, \mu) \le 1$ for $\Delta t > 0$ and measurable
$U \subseteq E$. -/
theorem discreteChainIntegral_le_one {μ : Measure E} [SFinite μ] {q : ℝ → E → E → ℝ}
    (hq_meas : Measurable (fun w : ℝ × E × E ↦ q w.1 w.2.1 w.2.2))
    (hq_nn : ∀ s > 0, ∀ x y, 0 ≤ q s x y) (hq_int : ∀ s > 0, ∀ x, Integrable (fun y ↦ q s x y) μ)
    (hq_sub : ∀ s > 0, ∀ x, ∫ y, q s x y ∂μ ≤ 1)
    {U : Set E} (hU : MeasurableSet U) {dt : ℝ} (hdt : 0 < dt) (k : ℕ) (x : E) :
    discreteChainIntegral q U dt k x μ ≤ 1 :=
  multiTimeChainIntegral_le_one hq_meas hq_nn hq_int hq_sub hU
    (fun _ hs ↦ (List.mem_replicate.mp hs).2.symm ▸ hdt) x

/-- Domain monotonicity $I_q(U_1, \mathbf{s}, x, \mu) \le I_q(U_2, \mathbf{s}, x, \mu)$ for
measurable domains $U_1 \subseteq U_2$ and positive-time lists $\mathbf{s}$. -/
theorem multiTimeChainIntegral_mono_domain {μ : Measure E} [SFinite μ] {q : ℝ → E → E → ℝ}
    (hq_meas : Measurable (fun w : ℝ × E × E ↦ q w.1 w.2.1 w.2.2))
    (hq_nn : ∀ s > 0, ∀ x y, 0 ≤ q s x y) (hq_int : ∀ s > 0, ∀ x, Integrable (fun y ↦ q s x y) μ)
    (hq_sub : ∀ s > 0, ∀ x, ∫ y, q s x y ∂μ ≤ 1)
    {U₁ U₂ : Set E} (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂) (hsub : U₁ ⊆ U₂)
    {ss : List ℝ} (hss : ∀ s ∈ ss, 0 < s) (x : E) :
    multiTimeChainIntegral q U₁ ss x μ ≤ multiTimeChainIntegral q U₂ ss x μ := by
  induction ss generalizing x with
  | nil => exact le_rfl
  | cons s ss ih =>
      have hs : 0 < s := hss s List.mem_cons_self
      have hss' : ∀ r ∈ ss, 0 < r := fun r hr ↦ hss r (List.mem_cons_of_mem s hr)
      have hb₁ := fun y ↦ multiTimeChainIntegral_le_one hq_meas hq_nn hq_int hq_sub hU₁ hss' y
      have hb₂ := fun y ↦ multiTimeChainIntegral_le_one hq_meas hq_nn hq_int hq_sub hU₂ hss' y
      have hint₁ := integrableOn_mul_multiTimeChainIntegral hq_meas hq_nn hq_int hU₁ hs hss' hb₁ x
      have hint₂₁ := integrableOn_mul_multiTimeChainIntegral hq_meas hq_nn hq_int hU₁ hs hss' hb₂ x
      have hint₂ := integrableOn_mul_multiTimeChainIntegral hq_meas hq_nn hq_int hU₂ hs hss' hb₂ x
      rw [multiTimeChainIntegral_cons, multiTimeChainIntegral_cons]
      calc ∫ y in U₁, q s x y * multiTimeChainIntegral q U₁ ss y μ ∂μ
          ≤ ∫ y in U₁, q s x y * multiTimeChainIntegral q U₂ ss y μ ∂μ :=
            setIntegral_mono_on hint₁ hint₂₁ hU₁ fun y _ ↦
              mul_le_mul_of_nonneg_left (ih hss' y) (hq_nn s hs x y)
        _ ≤ ∫ y in U₂, q s x y * multiTimeChainIntegral q U₂ ss y μ ∂μ :=
            setIntegral_mono_set hint₂
              (ae_of_all _ fun y ↦ mul_nonneg (hq_nn s hs x y)
                (multiTimeChainIntegral_nonneg hq_nn U₂ μ hss' y)) hsub.eventuallySubset

/-- Domain monotonicity $I^{(k)}_q(U_1, \Delta t, x, \mu) \le I^{(k)}_q(U_2, \Delta t, x, \mu)$ for
measurable $U_1 \subseteq U_2$ and $\Delta t > 0$. -/
theorem discreteChainIntegral_mono_domain {μ : Measure E} [SFinite μ] {q : ℝ → E → E → ℝ}
    (hq_meas : Measurable (fun w : ℝ × E × E ↦ q w.1 w.2.1 w.2.2))
    (hq_nn : ∀ s > 0, ∀ x y, 0 ≤ q s x y) (hq_int : ∀ s > 0, ∀ x, Integrable (fun y ↦ q s x y) μ)
    (hq_sub : ∀ s > 0, ∀ x, ∫ y, q s x y ∂μ ≤ 1)
    {U₁ U₂ : Set E} (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂) (hsub : U₁ ⊆ U₂)
    {dt : ℝ} (hdt : 0 < dt) (k : ℕ) (x : E) :
    discreteChainIntegral q U₁ dt k x μ ≤ discreteChainIntegral q U₂ dt k x μ :=
  multiTimeChainIntegral_mono_domain hq_meas hq_nn hq_int hq_sub hU₁ hU₂ hsub
    (fun _ hs ↦ (List.mem_replicate.mp hs).2.symm ▸ hdt) x

/-- Equivariance of `ProbabilityTheory.multiTimeChainIntegral` along any measure-preserving
`MeasurableEquiv` under which the transition kernel $q$ is invariant. -/
theorem multiTimeChainIntegral_image_measurableEquiv {μ : Measure E} {q : ℝ → E → E → ℝ}
    (e : E ≃ᵐ E) (he : MeasurePreserving e μ μ) (hq : ∀ s x y, q s (e x) (e y) = q s x y)
    (U : Set E) (ss : List ℝ) (x : E) :
    multiTimeChainIntegral q (e '' U) ss (e x) μ = multiTimeChainIntegral q U ss x μ := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
      rw [multiTimeChainIntegral_cons, multiTimeChainIntegral_cons]
      have himg := (he.setIntegral_preimage_emb e.measurableEmbedding
        (fun y ↦ q s (e x) y * multiTimeChainIntegral q (e '' U) ss y μ) (e '' U)).symm
      rw [e.injective.preimage_image] at himg
      rw [himg]; congr 1; ext y; rw [hq, ih]

end DiscreteChainIntegrals

section GaussianChainEquivariance

/-- Spatial translation invariance of `ProbabilityTheory.multiTimeChainIntegral` for
`ProbabilityTheory.gaussianWholeSpaceKernel`. -/
theorem multiTimeChainIntegral_gaussian_translate {d : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin d))) (ss : List ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    multiTimeChainIntegral (gaussianWholeSpaceKernel (d := d)) ((· + v) '' U) ss (x + v) volume =
      multiTimeChainIntegral (gaussianWholeSpaceKernel (d := d)) U ss x volume :=
  multiTimeChainIntegral_image_measurableEquiv (MeasurableEquiv.addRight v)
    (measurePreserving_add_right volume v)
    (fun s a b ↦ gaussianWholeSpaceKernel_translate s a b v) U ss x

/-- Orthogonal invariance of `ProbabilityTheory.multiTimeChainIntegral` for
`ProbabilityTheory.gaussianWholeSpaceKernel` under any linear isometric equivalence of
$\mathbb{R}^d$. -/
@[simp]
theorem multiTimeChainIntegral_gaussian_linearIsometryEquiv {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) (ss : List ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multiTimeChainIntegral (gaussianWholeSpaceKernel (d := d)) (L '' U) ss (L x) volume =
      multiTimeChainIntegral (gaussianWholeSpaceKernel (d := d)) U ss x volume :=
  multiTimeChainIntegral_image_measurableEquiv L.toHomeomorph.toMeasurableEquiv L.measurePreserving
    (fun s a b ↦ gaussianWholeSpaceKernel_linearIsometryEquiv L s a b) U ss x

/-- Spatial translation invariance of `ProbabilityTheory.discreteChainIntegral` for
`ProbabilityTheory.gaussianWholeSpaceKernel`. -/
theorem discreteChainIntegral_gaussian_translate {d : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin d))) (dt : ℝ) (k : ℕ) (x v : EuclideanSpace ℝ (Fin d)) :
    discreteChainIntegral (gaussianWholeSpaceKernel (d := d)) ((· + v) '' U) dt k (x + v) volume =
      discreteChainIntegral (gaussianWholeSpaceKernel (d := d)) U dt k x volume :=
  multiTimeChainIntegral_gaussian_translate U (List.replicate k dt) x v

/-- Orthogonal invariance of `ProbabilityTheory.discreteChainIntegral` for
`ProbabilityTheory.gaussianWholeSpaceKernel` under any linear isometric equivalence of
$\mathbb{R}^d$. -/
@[simp]
theorem discreteChainIntegral_gaussian_linearIsometryEquiv {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) (dt : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    discreteChainIntegral (gaussianWholeSpaceKernel (d := d)) (L '' U) dt k (L x) volume =
      discreteChainIntegral (gaussianWholeSpaceKernel (d := d)) U dt k x volume :=
  multiTimeChainIntegral_gaussian_linearIsometryEquiv L U (List.replicate k dt) x

end GaussianChainEquivariance

/-! ### Isotropic $\alpha$-Stable Exit-Time Process Specification -/

section IsotropicStableExitProcess

/-- Canonical proxy-free specification that $(\alpha, p, (p_D), \eta, (\mathbb{P}_x), X, (\tau_D))$
forms an isotropic $\alpha$-stable ($0 < \alpha < 2$) or Brownian ($\alpha = 2$) exit-time process
on $\mathbb{R}^d$ ($d \ge 1$) over a measurable space $(\Omega, \mathcal{F})$:
1. $d \ge 1$, $\alpha \in (0, 2]$, $(p, p_D)$ is a conservative killed heat-kernel family on
   $\mathbb{R}^d$, $p$ is translation- and orthogonally invariant, and $p(t, \cdot, \cdot)$ is
   uniformly bounded for every $t > 0$;
2. $p = p^{\mathrm{BM}}_d$ (`ProbabilityTheory.gaussianWholeSpaceKernel`) and $\eta = 0$ when
   $\alpha = 2$, and Bochner subordination against an $(\alpha / 2)$-stable subordinator density
   $\eta$ with Laplace transform $\int_0^\infty e^{-u s}\eta(t, s)\,ds = e^{-t u^{\alpha / 2}}$
   when $\alpha \in (0, 2)$;
3. probability measures $\mathbb{P}_x$, measurable sample paths $X_t$ (vanishing on $(-\infty, 0)$,
   right-continuous on $[0, \infty)$ with $X_0 = x$ $\mathbb{P}_x$-a.s.) obeying the finite-cylinder
   Markov transition law for $p$, measurable first exit times $\tau_D$ equal $\mathbb{P}_x$-a.s. to
   $\inf\{s \ge 0 : X_s \notin D\}$ (finite a.s. on bounded open $D$ and zero for non-open $D$),
   and the killed transition law $\mathbb{P}_x(\tau_D > t \wedge X_t \in B) = \int_B p_D(t, x, y)\,
   dy$ for Borel $B \subseteq D$;
4. exhaustion survival convergence and dyadic discrete-skeleton survival convergence along every
   compact-closure bounded open exhaustion $U_i \nearrow D$. -/
def IsIsotropicStableExitProcess {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (α : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (subDensity : ℝ → ℝ → ℝ)
    (prob : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞) : Prop :=
  1 ≤ d ∧ 0 < α ∧ α ≤ 2 ∧
    IsConservativeKilledHeatKernelFamily p pD ∧
    (∀ t > 0, ∀ x y v : EuclideanSpace ℝ (Fin d), p t (x + v) (y + v) = p t x y) ∧
    (∀ t > 0, ∀ (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) x y,
      p t (L x) (L y) = p t x y) ∧
    (∀ t > 0, ∃ M > 0, ∀ x y, p t x y ≤ M) ∧
    ((α = 2 ∧ p = gaussianWholeSpaceKernel (d := d) ∧ subDensity = 0) ∨
      (α < 2 ∧
        (∀ t ≤ 0, ∀ s, subDensity t s = 0) ∧ (∀ t, ∀ s ≤ 0, subDensity t s = 0) ∧
        (∀ t > 0, Measurable (subDensity t) ∧ (∀ s, 0 ≤ subDensity t s) ∧
          IntegrableOn (subDensity t) (Ioi 0) volume ∧ (∫ s in Ioi 0, subDensity t s) = 1 ∧
          (∀ u ≥ 0, (∫ s in Ioi 0, Real.exp (-(u * s)) * subDensity t s) =
            Real.exp (-(t * u ^ (α / 2)))) ∧
          ∀ x y, p t x y = ∫ s in Ioi 0, gaussianWholeSpaceKernel (2 * s) x y * subDensity t s))) ∧
    (∀ x, IsProbabilityMeasure (prob x)) ∧
    (∀ t < 0, X t = 0) ∧ (∀ t ≥ 0, Measurable (X t)) ∧
    (∀ x, ∀ᵐ ω ∂(prob x),
      X 0 ω = x ∧ ∀ t₀ ≥ 0, ContinuousWithinAt (fun t ↦ X t ω) (Ici t₀) t₀) ∧
    (∀ (m : ℕ) (r : Fin m → ℝ) (s t : ℝ), 0 ≤ s → 0 < t →
      (∀ i, 0 ≤ r i) → (∀ i, r i ≤ s) →
      ∀ (A : Fin m → Set (EuclideanSpace ℝ (Fin d))), (∀ i, MeasurableSet (A i)) →
      ∀ (B : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet B → ∀ x,
        (prob x).real {ω | (∀ i, X (r i) ω ∈ A i) ∧ X (s + t) ω ∈ B} =
          ∫ ω in {ω | ∀ i, X (r i) ω ∈ A i}, (∫ y in B, p t (X s ω) y) ∂(prob x)) ∧
    (∀ D, ¬ IsOpen D → exitTime D = 0) ∧ (∀ D, IsOpen D → Measurable (exitTime D)) ∧
    (∀ D, IsOpen D → ∀ x, ∀ᵐ ω ∂(prob x),
      exitTime D ω = sInf {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ r = ENNReal.ofReal s ∧ X s ω ∉ D}) ∧
    (∀ D, IsOpen D → Bornology.IsBounded D → ∀ x, ∀ᵐ ω ∂(prob x), exitTime D ω < ⊤) ∧
    (∀ D, IsOpen D → ∀ B, MeasurableSet B → B ⊆ D → ∀ t > 0, ∀ x,
      (prob x).real {ω | ENNReal.ofReal t < exitTime D ω ∧ X t ω ∈ B} = ∫ y in B, pD D t x y) ∧
    (∀ (D : Set (EuclideanSpace ℝ (Fin d))), IsOpen D →
      ∀ U : ℕ → Set (EuclideanSpace ℝ (Fin d)),
        (∀ i, IsOpen (U i)) → (∀ i, Bornology.IsBounded (U i)) →
        (∀ i, closure (U i) ⊆ U (i + 1)) → (∀ i, U i ⊆ D) → (⋃ i, U i) = D →
        ∀ t > 0, ∀ x,
          Tendsto (fun i ↦ survivalProb (pD (U i)) (U i) t x volume) atTop
            (nhds (survivalProb (pD D) D t x volume)) ∧
          ∃ u : ℕ → ℝ,
            (∀ i, Tendsto
              (fun n : ℕ ↦ discreteChainIntegral p (U i) (t / (2 : ℝ) ^ n) (2 ^ n) x volume)
              atTop (nhds (u i))) ∧
            Tendsto u atTop (nhds (survivalProb (pD D) D t x volume)))

/- Omitting `@[simp]` on this multi-clause `_iff` lemma avoids nested `simpNF` expansion timeouts
in downstream declarations quantifying over `IsIsotropicStableExitProcess`. -/
/-- Definitional unfolding of `ProbabilityTheory.IsIsotropicStableExitProcess`. -/
@[grind =]
lemma isIsotropicStableExitProcess_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (α : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (subDensity : ℝ → ℝ → ℝ)
    (prob : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞) :
    IsIsotropicStableExitProcess α p pD subDensity prob X exitTime ↔
      1 ≤ d ∧ 0 < α ∧ α ≤ 2 ∧
        IsConservativeKilledHeatKernelFamily p pD ∧
        (∀ t > 0, ∀ x y v : EuclideanSpace ℝ (Fin d), p t (x + v) (y + v) = p t x y) ∧
        (∀ t > 0, ∀ (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) x y,
          p t (L x) (L y) = p t x y) ∧
        (∀ t > 0, ∃ M > 0, ∀ x y, p t x y ≤ M) ∧
        ((α = 2 ∧ p = gaussianWholeSpaceKernel (d := d) ∧ subDensity = 0) ∨
          (α < 2 ∧
            (∀ t ≤ 0, ∀ s, subDensity t s = 0) ∧ (∀ t, ∀ s ≤ 0, subDensity t s = 0) ∧
            (∀ t > 0, Measurable (subDensity t) ∧ (∀ s, 0 ≤ subDensity t s) ∧
              IntegrableOn (subDensity t) (Ioi 0) volume ∧ (∫ s in Ioi 0, subDensity t s) = 1 ∧
              (∀ u ≥ 0, (∫ s in Ioi 0, Real.exp (-(u * s)) * subDensity t s) =
                Real.exp (-(t * u ^ (α / 2)))) ∧
              ∀ x y, p t x y =
                ∫ s in Ioi 0, gaussianWholeSpaceKernel (2 * s) x y * subDensity t s))) ∧
        (∀ x, IsProbabilityMeasure (prob x)) ∧
        (∀ t < 0, X t = 0) ∧ (∀ t ≥ 0, Measurable (X t)) ∧
        (∀ x, ∀ᵐ ω ∂(prob x),
          X 0 ω = x ∧ ∀ t₀ ≥ 0, ContinuousWithinAt (fun t ↦ X t ω) (Ici t₀) t₀) ∧
        (∀ (m : ℕ) (r : Fin m → ℝ) (s t : ℝ), 0 ≤ s → 0 < t →
          (∀ i, 0 ≤ r i) → (∀ i, r i ≤ s) →
          ∀ (A : Fin m → Set (EuclideanSpace ℝ (Fin d))), (∀ i, MeasurableSet (A i)) →
          ∀ (B : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet B → ∀ x,
            (prob x).real {ω | (∀ i, X (r i) ω ∈ A i) ∧ X (s + t) ω ∈ B} =
              ∫ ω in {ω | ∀ i, X (r i) ω ∈ A i}, (∫ y in B, p t (X s ω) y) ∂(prob x)) ∧
        (∀ D, ¬ IsOpen D → exitTime D = 0) ∧ (∀ D, IsOpen D → Measurable (exitTime D)) ∧
        (∀ D, IsOpen D → ∀ x, ∀ᵐ ω ∂(prob x),
          exitTime D ω =
            sInf {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ r = ENNReal.ofReal s ∧ X s ω ∉ D}) ∧
        (∀ D, IsOpen D → Bornology.IsBounded D → ∀ x, ∀ᵐ ω ∂(prob x), exitTime D ω < ⊤) ∧
        (∀ D, IsOpen D → ∀ B, MeasurableSet B → B ⊆ D → ∀ t > 0, ∀ x,
          (prob x).real {ω | ENNReal.ofReal t < exitTime D ω ∧ X t ω ∈ B} =
            ∫ y in B, pD D t x y) ∧
        (∀ (D : Set (EuclideanSpace ℝ (Fin d))), IsOpen D →
          ∀ U : ℕ → Set (EuclideanSpace ℝ (Fin d)),
            (∀ i, IsOpen (U i)) → (∀ i, Bornology.IsBounded (U i)) →
            (∀ i, closure (U i) ⊆ U (i + 1)) → (∀ i, U i ⊆ D) → (⋃ i, U i) = D →
            ∀ t > 0, ∀ x,
              Tendsto (fun i ↦ survivalProb (pD (U i)) (U i) t x volume) atTop
                (nhds (survivalProb (pD D) D t x volume)) ∧
              ∃ u : ℕ → ℝ,
                (∀ i, Tendsto
                  (fun n : ℕ ↦ discreteChainIntegral p (U i) (t / (2 : ℝ) ^ n) (2 ^ n) x volume)
                  atTop (nhds (u i))) ∧
                Tendsto u atTop (nhds (survivalProb (pD D) D t x volume))) :=
  Iff.rfl

namespace IsIsotropicStableExitProcess

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

/-- Dimension positivity $1 \le d$ for an isotropic stable exit process. -/
lemma one_le_dim (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) :
    1 ≤ d := h.1

/-- Positivity $0 < \alpha$ of the stability index. -/
lemma alpha_pos (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) :
    0 < α := h.2.1

/-- Upper bound $\alpha \le 2$ on the stability index. -/
lemma alpha_le_two (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) :
    α ≤ 2 := h.2.2.1

/-- Underlying conservative killed heat-kernel family property. -/
lemma killedFamily (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) :
    IsConservativeKilledHeatKernelFamily p pD := h.2.2.2.1

/-- Spatial translation invariance of the whole-space transition density $p$. -/
lemma translate (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {t : ℝ} (ht : 0 < t) (x y v : EuclideanSpace ℝ (Fin d)) :
    p t (x + v) (y + v) = p t x y := h.2.2.2.2.1 t ht x y v

/-- Rotational (orthogonal isometry) invariance of the whole-space transition density $p$. -/
lemma linearIsometryEquiv (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {t : ℝ} (ht : 0 < t) (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    p t (L x) (L y) = p t x y := h.2.2.2.2.2.1 t ht L x y

/-- Uniform spatial boundedness of $p(t, \cdot, \cdot)$ at each positive time $t > 0$. -/
lemma exists_upperBound (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {t : ℝ} (ht : 0 < t) : ∃ M > 0, ∀ x y, p t x y ≤ M := h.2.2.2.2.2.2.1 t ht

/-- Gaussian ($\alpha = 2$) or Bochner-subordinated ($\alpha < 2$) representation of $p$. -/
lemma bochner_or_brownian (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) :
    (α = 2 ∧ p = gaussianWholeSpaceKernel (d := d) ∧ subDensity = 0) ∨
      (α < 2 ∧
        (∀ t ≤ 0, ∀ s, subDensity t s = 0) ∧ (∀ t, ∀ s ≤ 0, subDensity t s = 0) ∧
        (∀ t > 0, Measurable (subDensity t) ∧ (∀ s, 0 ≤ subDensity t s) ∧
          IntegrableOn (subDensity t) (Ioi 0) volume ∧ (∫ s in Ioi 0, subDensity t s) = 1 ∧
          (∀ u ≥ 0, (∫ s in Ioi 0, Real.exp (-(u * s)) * subDensity t s) =
            Real.exp (-(t * u ^ (α / 2)))) ∧
          ∀ x y, p t x y = ∫ s in Ioi 0, gaussianWholeSpaceKernel (2 * s) x y * subDensity t s)) :=
  h.2.2.2.2.2.2.2.1

/-- Each path law $\mathbb{P}_x$ is a probability measure on $\Omega$. -/
lemma isProbabilityMeasure (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (x : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (prob x) := h.2.2.2.2.2.2.2.2.1 x

/-- Vanishing of the coordinate process $X_t$ at negative times $t < 0$. -/
lemma X_eq_zero_of_neg (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {t : ℝ} (ht : t < 0) : X t = 0 := h.2.2.2.2.2.2.2.2.2.1 t ht

/-- Measurability of $X_t$ for every nonnegative time $t \ge 0$. -/
lemma measurable_X (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {t : ℝ} (ht : 0 ≤ t) : Measurable (X t) := h.2.2.2.2.2.2.2.2.2.2.1 t ht

/-- Almost-sure initial position $X_0 = x$ and right-continuity of paths under $\mathbb{P}_x$. -/
lemma ae_start_rightCont (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(prob x), X 0 ω = x ∧ ∀ t₀ ≥ 0, ContinuousWithinAt (fun t ↦ X t ω) (Ici t₀) t₀ :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 x

/-- Finite-dimensional Markov cylinder transition law for $X$. -/
lemma markov_cylinder (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {m : ℕ} (r : Fin m → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ s)
    (A : Fin m → Set (EuclideanSpace ℝ (Fin d))) (hA : ∀ i, MeasurableSet (A i))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (x : EuclideanSpace ℝ (Fin d)) :
    (prob x).real {ω | (∀ i, X (r i) ω ∈ A i) ∧ X (s + t) ω ∈ B} =
      ∫ ω in {ω | ∀ i, X (r i) ω ∈ A i}, (∫ y in B, p t (X s ω) y) ∂(prob x) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 m r s t hs ht (fun i ↦ (hr i).1) (fun i ↦ (hr i).2) A hA B hB x

/-- Default vanishing of `exitTime D` when $D$ is not open. -/
lemma exitTime_eq_zero_of_not_isOpen
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : ¬ IsOpen D) : exitTime D = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD

/-- Measurability of the first exit time `exitTime D` for every open set $D$. -/
lemma measurable_exitTime (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) : Measurable (exitTime D) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD

/-- Almost-sure identification of `exitTime D` with the first hitting time of $D^c$. -/
lemma ae_exitTime_eq_sInf (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(prob x),
      exitTime D ω = sInf {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ r = ENNReal.ofReal s ∧ X s ω ∉ D} :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD x

/-- Almost-sure finiteness of `exitTime D` for every bounded open set $D$. -/
lemma ae_exitTime_lt_top (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (x : EuclideanSpace ℝ (Fin d)) : ∀ᵐ ω ∂(prob x), exitTime D ω < ⊤ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD hbdd x

/-- Identification of the killed transition law with the spatial integral of `pD D`. -/
lemma killed_transition_law (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D B : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hB : MeasurableSet B) (hBD : B ⊆ D)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    (prob x).real {ω | ENNReal.ofReal t < exitTime D ω ∧ X t ω ∈ B} = ∫ y in B, pD D t x y :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD B hB hBD t ht x

/-- Exhaustion and dyadic skeleton approximation of survival probabilities on open domains $D$. -/
lemma exhaustion_tendsto (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hU : ∀ i, IsOpen (U i) ∧ Bornology.IsBounded (U i) ∧ closure (U i) ⊆ U (i + 1) ∧ U i ⊆ D)
    (hU_union : (⋃ i, U i) = D) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i ↦ survivalProb (pD (U i)) (U i) t x volume) atTop
      (nhds (survivalProb (pD D) D t x volume)) ∧
    ∃ u : ℕ → ℝ,
      (∀ i, Tendsto
        (fun n : ℕ ↦ discreteChainIntegral p (U i) (t / (2 : ℝ) ^ n) (2 ^ n) x volume)
        atTop (nhds (u i))) ∧
      Tendsto u atTop (nhds (survivalProb (pD D) D t x volume)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 D hD U
    (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1) (fun i ↦ (hU i).2.2.1) (fun i ↦ (hU i).2.2.2)
    hU_union t ht x

end IsIsotropicStableExitProcess

/-- Non-tautology witness: identically zero densities and measures violate
`ProbabilityTheory.IsIsotropicStableExitProcess` for every index $\alpha \in \mathbb{R}$. -/
theorem not_isIsotropicStableExitProcess_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) :
    ¬ IsIsotropicStableExitProcess (d := d) (Ω := Ω) α 0 0 0 (fun _ ↦ 0) 0 0 :=
  fun h ↦ not_isConservativeKilledHeatKernelFamily_zero d h.killedFamily

/-- Explicit `Nontrivial` negative witness for `ProbabilityTheory.IsIsotropicStableExitProcess`
on $\mathbb{R}^d$ for every $d \ge 1$. -/
theorem exists_not_isIsotropicStableExitProcess {d : ℕ} (hd : 1 ≤ d) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d))) (α : ℝ)
      (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (subDensity : ℝ → ℝ → ℝ)
      (prob : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
      (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (exitTime : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞),
      0 < α ∧ α ≤ 2 ∧ ¬ IsIsotropicStableExitProcess α p pD subDensity prob X exitTime :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, 2, 0, 0, 0, fun _ ↦ 0, 0, 0,
    two_pos, le_rfl, not_isIsotropicStableExitProcess_zero 2⟩

end IsotropicStableExitProcess

/-! ### Pathwise Exit Laws, Subordination Transfer, $L^q$ Bounds, and Survival Convergence -/

section ExitProcessTheory

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

namespace IsIsotropicStableExitProcess

/-- Almost-sure domain monotonicity $\tau_{D_1} \le \tau_{D_2}$ across nested open sets
$D_1 \subseteq D_2$, deduced from the pathwise first-exit representation. -/
theorem exitTime_mono_ae (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₁ ⊆ D₂) (x : EuclideanSpace ℝ (Fin d)) :
    exitTime D₁ ≤ᵐ[prob x] exitTime D₂ := by
  filter_upwards [h.ae_exitTime_eq_sInf hD₁ x, h.ae_exitTime_eq_sInf hD₂ x] with ω h₁ h₂
  rw [h₁, h₂]
  exact sInf_le_sInf fun r ⟨s, hs, hr, hnot⟩ ↦ ⟨s, hs, hr, fun hmem ↦ hnot (hsub hmem)⟩

/-- Almost-sure exterior vanishing $\tau_D = 0$ for $x \notin D$, deduced from $X_0 = x$ a.s. and
the pathwise first-exit representation. -/
theorem exitTime_eq_zero_of_notMem_ae
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ D) :
    exitTime D =ᵐ[prob x] 0 := by
  filter_upwards [h.ae_exitTime_eq_sInf hD x, h.ae_start_rightCont x] with ω hτ ⟨hX0, _⟩
  change exitTime D ω = 0
  rw [hτ, ← nonpos_iff_eq_zero]
  exact sInf_le ⟨0, le_rfl, ENNReal.ofReal_zero.symm, hX0 ▸ hx⟩

/-- Almost-sure intersection minimum law $\tau_{D \cap G} = \min(\tau_D, \tau_G)$ for open sets
$D, G \subseteq \mathbb{R}^d$, deduced via `sInf_union` on the pathwise exit sets. -/
theorem exitTime_inter_eq_min_ae
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D G : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hG : IsOpen G)
    (x : EuclideanSpace ℝ (Fin d)) :
    exitTime (D ∩ G) =ᵐ[prob x] fun ω ↦ min (exitTime D ω) (exitTime G ω) := by
  filter_upwards [h.ae_exitTime_eq_sInf (hD.inter hG) x,
    h.ae_exitTime_eq_sInf hD x, h.ae_exitTime_eq_sInf hG x] with ω hDG hDω hGω
  rw [hDG, hDω, hGω]
  have hunion :
      {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ r = ENNReal.ofReal s ∧ X s ω ∉ D ∩ G} =
        {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ r = ENNReal.ofReal s ∧ X s ω ∉ D} ∪
          {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ r = ENNReal.ofReal s ∧ X s ω ∉ G} := by
    ext r
    simp only [mem_inter_iff, not_and_or, mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, hr, hnotD | hnotG⟩
      exacts [Or.inl ⟨s, hs, hr, hnotD⟩, Or.inr ⟨s, hs, hr, hnotG⟩]
    · rintro (⟨s, hs, hr, hnotD⟩ | ⟨s, hs, hr, hnotG⟩)
      exacts [⟨s, hs, hr, Or.inl hnotD⟩, ⟨s, hs, hr, Or.inr hnotG⟩]
  rw [hunion, sInf_union]

/-- Survival-probability integral identity $\mathbb{P}_x(\tau_D > t) = \int_D p_D(t, x, y)\,dy$
for every open set $D \subseteq \mathbb{R}^d$, $t > 0$, and $x \in \mathbb{R}^d$. -/
theorem prob_exitTime_gt_eq_survivalProb
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    (prob x).real {ω | ENNReal.ofReal t < exitTime D ω} =
      survivalProb (pD D) D t x volume := by
  have hae : ({ω | ENNReal.ofReal t < exitTime D ω} : Set Ω) =ᵐ[prob x]
      {ω | ENNReal.ofReal t < exitTime D ω ∧ X t ω ∈ D} := by
    filter_upwards [h.ae_exitTime_eq_sInf hD x] with ω hτ
    exact ⟨fun hlt ↦ ⟨hlt, by
      by_contra hnot
      exact not_le_of_gt hlt (hτ ▸ sInf_le ⟨t, ht.le, rfl, hnot⟩)⟩, fun hboth ↦ hboth.1⟩
  rw [measureReal_congr hae, h.killed_transition_law hD hD.measurableSet Subset.rfl ht x,
    survivalProb_apply]

end IsIsotropicStableExitProcess

private lemma integrable_prod_of_subMarkov_bound {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : MeasurableSet U) {η : ℝ → ℝ} (hη_nn : ∀ s, 0 ≤ η s)
    (hη_int : IntegrableOn η (Ioi 0) volume)
    {f q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hq_nn : ∀ s > 0, ∀ y, 0 ≤ q s y) (hq_int : ∀ s > 0, Integrable (q s) volume)
    (hq_sub : ∀ s > 0, ∫ y, q s y ≤ 1)
    (hf_bound : ∀ s > 0, ∀ y ∈ U, 0 ≤ f s y ∧ f s y ≤ η s * q s y) :
    Integrable (Function.uncurry f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict U)) := by
  have hslice : ∀ {s : ℝ}, 0 < s → IntegrableOn (f s) U volume := fun {s} hs ↦ by
    refine ((hq_int s hs).const_mul (η s)).restrict.mono'
      (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hU] with y hy
    rw [Real.norm_of_nonneg (hf_bound s hs y hy).1]
    exact (hf_bound s hs y hy).2
  rw [integrable_prod_iff hf_meas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hslice hs
  · refine hη_int.mono' hf_meas.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc ∫ y in U, ‖f s y‖
        ≤ ∫ y in U, η s * q s y :=
          setIntegral_mono_on (hslice hs).norm ((hq_int s hs).const_mul (η s)).integrableOn hU
            fun y hy ↦ by
              rw [Real.norm_of_nonneg (hf_bound s hs y hy).1]; exact (hf_bound s hs y hy).2
      _ = η s * ∫ y in U, q s y := integral_const_mul _ _
      _ ≤ η s * ∫ y, q s y := mul_le_mul_of_nonneg_left
            (setIntegral_le_integral (hq_int s hs) (Eventually.of_forall (hq_nn s hs))) (hη_nn s)
      _ ≤ η s * 1 := mul_le_mul_of_nonneg_left (hq_sub s hs) (hη_nn s)
      _ = η s := mul_one _

private lemma setIntegral_subordinate_swap (hd : 1 ≤ d) {η : ℝ → ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) {dt : ℝ}
    (hη_meas : Measurable (η dt)) (hη_nn : ∀ s, 0 ≤ η dt s)
    (hη_int : IntegrableOn (η dt) (Ioi 0) volume)
    (hsub : ∀ x y, p dt x y = ∫ s in Ioi 0, gaussianWholeSpaceKernel (2 * s) x y * η dt s)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_m : Measurable g)
    (hg_nn : ∀ y ∈ U, 0 ≤ g y) (hg_le : ∀ y ∈ U, g y ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ y in U, p dt x y * g y) =
      ∫ s in Ioi 0, η dt s * (∫ y in U, gaussianWholeSpaceKernel (2 * s) x y * g y) := by
  have hgauss :=
    (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
  have hprod_meas : Measurable
      (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦
        gaussianWholeSpaceKernel (2 * sy.1) x sy.2 * η dt sy.1 * g sy.2) :=
    ((hgauss.measurable.comp
      (Measurable.prodMk (measurable_const.mul measurable_fst)
        (Measurable.prodMk measurable_const measurable_snd))).mul
      (hη_meas.comp measurable_fst)).mul (hg_m.comp measurable_snd)
  have hprod_int := integrable_prod_of_subMarkov_bound (d := d) hU hη_nn hη_int
    (f := fun s y ↦ gaussianWholeSpaceKernel (2 * s) x y * η dt s * g y)
    (q := fun s y ↦ gaussianWholeSpaceKernel (2 * s) x y) hprod_meas
    (fun s _ y ↦ gaussianWholeSpaceKernel_nonneg (2 * s) x y)
    (fun s hs ↦ hgauss.integrable (mul_pos two_pos hs) x)
    (fun s hs ↦ (integral_gaussianWholeSpaceKernel_eq_one (mul_pos two_pos hs) x).le)
    fun s _ y hy ↦ ⟨mul_nonneg
        (mul_nonneg (gaussianWholeSpaceKernel_nonneg (2 * s) x y) (hη_nn s)) (hg_nn y hy), by
      rw [mul_comm (gaussianWholeSpaceKernel (2 * s) x y) (η dt s)]
      exact mul_le_of_le_one_right
        (mul_nonneg (hη_nn s) (gaussianWholeSpaceKernel_nonneg (2 * s) x y)) (hg_le y hy)⟩
  calc ∫ y in U, p dt x y * g y
      = ∫ y in U, (∫ s in Ioi 0, gaussianWholeSpaceKernel (2 * s) x y * η dt s) * g y := by
          simp_rw [hsub x]
    _ = ∫ y in U, (∫ s in Ioi 0, gaussianWholeSpaceKernel (2 * s) x y * η dt s * g y) :=
          setIntegral_congr_fun hU fun _ _ ↦ (integral_mul_const _ _).symm
    _ = ∫ s in Ioi 0, (∫ y in U, gaussianWholeSpaceKernel (2 * s) x y * η dt s * g y) :=
          (integral_integral_swap hprod_int).symm
    _ = ∫ s in Ioi 0, η dt s * (∫ y in U, gaussianWholeSpaceKernel (2 * s) x y * g y) :=
          setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
            have hfn : (fun y ↦ gaussianWholeSpaceKernel (2 * s) x y * η dt s * g y) =
                fun y ↦ η dt s * (gaussianWholeSpaceKernel (2 * s) x y * g y) := by ext y; ring
            rw [hfn, integral_const_mul]

private noncomputable def hybridSubordinateChain
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (dt : ℝ) :
    ℕ → List ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, ss, x => multiTimeChainIntegral (gaussianWholeSpaceKernel (d := d)) U (ss.map (2 * ·)) x
      volume
  | m + 1, ss, x => ∫ y in U, p dt x y * hybridSubordinateChain p U dt m ss y

private lemma hybridSubordinateChain_eq_discreteChainIntegral
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (dt : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    hybridSubordinateChain p U dt k [] x = discreteChainIntegral p U dt k x volume := by
  induction k generalizing x with
  | zero => simp [hybridSubordinateChain]
  | succ k ih =>
      simp only [hybridSubordinateChain, discreteChainIntegral_succ]
      congr 1; ext y; rw [ih y]

private lemma measurable_hybridSubordinateChain_joint (hd : 1 ≤ d)
    (hp_meas : Measurable (fun w : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p w.1 w.2.1 w.2.2))
    (U : Set (EuclideanSpace ℝ (Fin d))) (dt : ℝ) (ss : List ℝ) (m : ℕ) :
    Measurable (hybridSubordinateChain p U dt m ss) ∧
      Measurable (fun sx : ℝ × EuclideanSpace ℝ (Fin d) ↦
        hybridSubordinateChain p U dt m (sx.1 :: ss) sx.2) := by
  have hgauss :=
    (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
  induction m with
  | zero =>
      have hg_m := measurable_multiTimeChainIntegral (μ := volume) hgauss.measurable U
        (ss.map (2 * ·))
      refine ⟨hg_m, ?_⟩
      have hprod : Measurable
          (fun sx_y : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
            gaussianWholeSpaceKernel (2 * sx_y.1.1) sx_y.1.2 sx_y.2 *
              multiTimeChainIntegral (gaussianWholeSpaceKernel (d := d)) U
                (ss.map (2 * ·)) sx_y.2 volume) :=
        (hgauss.measurable.comp
          (Measurable.prodMk (measurable_const.mul (measurable_fst.comp measurable_fst))
            (Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd))).mul
          (hg_m.comp measurable_snd)
      exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  | succ m ih =>
      refine ⟨?_, ?_⟩
      · have hprod : Measurable
            (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              p dt xy.1 xy.2 * hybridSubordinateChain p U dt m ss xy.2) :=
          (hp_meas.comp (measurable_const.prodMk measurable_id)).mul (ih.1.comp measurable_snd)
        exact hprod.stronglyMeasurable.integral_prod_right'.measurable
      · have hprod : Measurable
            (fun sx_y : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
              p dt sx_y.1.2 sx_y.2 *
                hybridSubordinateChain p U dt m (sx_y.1.1 :: ss) sx_y.2) :=
          (hp_meas.comp (Measurable.prodMk measurable_const
            (Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd))).mul
            (ih.2.comp (Measurable.prodMk (measurable_fst.comp measurable_fst) measurable_snd))
        exact hprod.stronglyMeasurable.integral_prod_right'.measurable

private lemma hybridSubordinateChain_bounds
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) {dt : ℝ} (hdt : 0 < dt)
    (m : ℕ) : ∀ {ss : List ℝ}, (∀ s ∈ ss, 0 < s) → ∀ x,
      0 ≤ hybridSubordinateChain p U dt m ss x ∧ hybridSubordinateChain p U dt m ss x ≤ 1 := by
  have hp_amb := h.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hgauss :=
    (isConservativeKilledHeatKernelFamily_gaussian h.one_le_dim).isSymmetricSubMarkovDensity_ambient
  induction m with
  | zero =>
      intro ss hss x
      have hss2 : ∀ r ∈ ss.map (2 * ·), 0 < r := fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨s, hs_mem, rfl⟩; exact mul_pos two_pos (hss s hs_mem)
      exact ⟨multiTimeChainIntegral_nonneg (fun _ _ ↦ gaussianWholeSpaceKernel_nonneg _)
          U volume hss2 x,
        multiTimeChainIntegral_le_one hgauss.measurable
          (fun _ _ ↦ gaussianWholeSpaceKernel_nonneg _) (fun _ hs ↦ hgauss.integrable hs)
          (fun _ hs z ↦ (integral_gaussianWholeSpaceKernel_eq_one hs z).le) hU hss2 x⟩
  | succ m ih =>
      intro ss hss x
      have hgm :=
        (measurable_hybridSubordinateChain_joint h.one_le_dim hp_amb.measurable U dt ss m).1
      have hp_int := hp_amb.integrable hdt x
      have hint : IntegrableOn
          (fun y ↦ p dt x y * hybridSubordinateChain p U dt m ss y) U volume := by
        refine hp_int.restrict.mono'
          (hp_int.restrict.aestronglyMeasurable.mul hgm.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hU] with y _
        rw [Real.norm_of_nonneg (mul_nonneg (hp_amb.nonneg hdt x y) (ih hss y).1)]
        exact mul_le_of_le_one_right (hp_amb.nonneg hdt x y) (ih hss y).2
      have hsurv_le : ∫ y, p dt x y ≤ 1 := by
        simpa only [survivalProb_apply, setIntegral_univ] using hp_amb.survivalProb_le_one hdt x
      refine ⟨integral_nonneg fun y ↦ mul_nonneg (hp_amb.nonneg hdt x y) (ih hss y).1, ?_⟩
      calc ∫ y in U, p dt x y * hybridSubordinateChain p U dt m ss y
          ≤ ∫ y in U, p dt x y :=
            setIntegral_mono_on hint hp_int.integrableOn hU fun y _ ↦
              mul_le_of_le_one_right (hp_amb.nonneg hdt x y) (ih hss y).2
        _ ≤ ∫ y, p dt x y :=
            setIntegral_le_integral hp_int (Eventually.of_forall fun y ↦ hp_amb.nonneg hdt x y)
        _ ≤ 1 := hsurv_le

private lemma hybridSubordinateChain_step_eq
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) {dt : ℝ} (hdt : 0 < dt)
    (hη_meas : Measurable (subDensity dt)) (hη_nn : ∀ s, 0 ≤ subDensity dt s)
    (hη_int : IntegrableOn (subDensity dt) (Ioi 0) volume)
    (hsub : ∀ x y, p dt x y =
      ∫ s in Ioi 0, gaussianWholeSpaceKernel (2 * s) x y * subDensity dt s) (m : ℕ) :
    ∀ {ss : List ℝ}, (∀ s ∈ ss, 0 < s) → ∀ x,
      hybridSubordinateChain p U dt (m + 1) ss x =
        ∫ s in Ioi 0, subDensity dt s * hybridSubordinateChain p U dt m (s :: ss) x := by
  have hp_amb := h.killedFamily.isSymmetricSubMarkovDensity_ambient
  induction m with
  | zero =>
      intro ss hss x
      have hgm :=
        (measurable_hybridSubordinateChain_joint h.one_le_dim hp_amb.measurable U dt ss 0).1
      have hb := fun y ↦ hybridSubordinateChain_bounds h hU hdt 0 hss y
      exact setIntegral_subordinate_swap h.one_le_dim hU hη_meas hη_nn hη_int hsub hgm
        (fun y _ ↦ (hb y).1) (fun y _ ↦ (hb y).2) x
  | succ m ih =>
      intro ss hss x
      have hinner_meas :=
        (measurable_hybridSubordinateChain_joint h.one_le_dim hp_amb.measurable U dt ss m).2
      have hprod_meas : Measurable
          (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦
            p dt x sy.2 * (subDensity dt sy.1 *
              hybridSubordinateChain p U dt m (sy.1 :: ss) sy.2)) :=
        (hp_amb.measurable.comp
          (Measurable.prodMk measurable_const
            (Measurable.prodMk measurable_const measurable_snd))).mul
          ((hη_meas.comp measurable_fst).mul hinner_meas)
      have hsurv_le : ∫ y, p dt x y ≤ 1 := by
        simpa only [survivalProb_apply, setIntegral_univ] using hp_amb.survivalProb_le_one hdt x
      have hprod_int := integrable_prod_of_subMarkov_bound (d := d) hU hη_nn hη_int
        (f := fun s y ↦ p dt x y * (subDensity dt s *
          hybridSubordinateChain p U dt m (s :: ss) y))
        (q := fun _ y ↦ p dt x y) hprod_meas (fun _ _ y ↦ hp_amb.nonneg hdt x y)
        (fun _ _ ↦ hp_amb.integrable hdt x) (fun _ _ ↦ hsurv_le)
        fun s hs y _ ↦ by
          have hb := hybridSubordinateChain_bounds h hU hdt m (List.forall_mem_cons.mpr ⟨hs, hss⟩) y
          refine ⟨mul_nonneg (hp_amb.nonneg hdt x y) (mul_nonneg (hη_nn s) hb.1), ?_⟩
          calc p dt x y * (subDensity dt s * hybridSubordinateChain p U dt m (s :: ss) y)
              = (subDensity dt s * p dt x y) * hybridSubordinateChain p U dt m (s :: ss) y := by
                  ring
            _ ≤ subDensity dt s * p dt x y :=
                  mul_le_of_le_one_right (mul_nonneg (hη_nn s) (hp_amb.nonneg hdt x y)) hb.2
      calc hybridSubordinateChain p U dt (m + 2) ss x
          = ∫ y in U, p dt x y *
              (∫ s in Ioi 0, subDensity dt s * hybridSubordinateChain p U dt m (s :: ss) y) := by
                rw [hybridSubordinateChain]
                exact setIntegral_congr_fun hU fun y _ ↦ by rw [ih hss y]
        _ = ∫ y in U, (∫ s in Ioi 0,
              p dt x y * (subDensity dt s * hybridSubordinateChain p U dt m (s :: ss) y)) :=
                setIntegral_congr_fun hU fun _ _ ↦ (integral_const_mul _ _).symm
        _ = ∫ s in Ioi 0, (∫ y in U,
              p dt x y * (subDensity dt s * hybridSubordinateChain p U dt m (s :: ss) y)) :=
                (integral_integral_swap hprod_int).symm
        _ = ∫ s in Ioi 0, subDensity dt s * hybridSubordinateChain p U dt (m + 1) (s :: ss) x :=
                setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
                  have hfn : (fun y ↦ p dt x y *
                      (subDensity dt s * hybridSubordinateChain p U dt m (s :: ss) y)) =
                      fun y ↦ subDensity dt s *
                        (p dt x y * hybridSubordinateChain p U dt m (s :: ss) y) := by ext y; ring
                  rw [hfn, integral_const_mul]; rfl

namespace IsIsotropicStableExitProcess

/-- Bochner subordination transfer for discrete transition chains: if every multi-time Gaussian
chain integral on $(U, x_0)$ is bounded above by the corresponding multi-time Gaussian chain
integral on $(V, x_0^\#)$, then the uniform-step chain integrals of $p$ satisfy
$I^{(k)}_p(U, \Delta t, x_0) \le I^{(k)}_p(V, \Delta t, x_0^\#)$ for all $k \ge 1$ and
$\Delta t > 0$. -/
theorem discreteChainIntegral_le_of_gaussian_chain_le
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {U V : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) (hV : MeasurableSet V)
    {x₀ x₀s : EuclideanSpace ℝ (Fin d)}
    (hgauss : ∀ ss : List ℝ, ss ≠ [] → (∀ s ∈ ss, 0 < s) →
      multiTimeChainIntegral (gaussianWholeSpaceKernel (d := d)) U (ss.map (2 * ·)) x₀ volume ≤
        multiTimeChainIntegral (gaussianWholeSpaceKernel (d := d)) V (ss.map (2 * ·)) x₀s volume)
    {k : ℕ} (hk : 1 ≤ k) {dt : ℝ} (hdt : 0 < dt) :
    discreteChainIntegral p U dt k x₀ volume ≤ discreteChainIntegral p V dt k x₀s volume := by
  rcases h.bochner_or_brownian with ⟨_, hp_eq, _⟩ | ⟨_, _, _, hsub_all⟩
  · rw [hp_eq, discreteChainIntegral_def, discreteChainIntegral_def]
    have hmap : List.replicate k dt = (List.replicate k (dt / 2)).map (2 * ·) := by
      rw [List.map_replicate]; congr 1; ring
    rw [hmap]
    refine hgauss (List.replicate k (dt / 2)) ?_ fun s hs ↦ ?_
    · intro hempty; have hlen := congrArg List.length hempty; simp at hlen; omega
    · rw [(List.mem_replicate.mp hs).2]; exact half_pos hdt
  · obtain ⟨hη_meas, hη_nn, hη_int, _, _, hsub⟩ := hsub_all dt hdt
    have hp_amb := h.killedFamily.isSymmetricSubMarkovDensity_ambient
    have hrec : ∀ (m : ℕ) {ss : List ℝ}, (m = 0 → ss ≠ []) → (∀ s ∈ ss, 0 < s) →
        hybridSubordinateChain p U dt m ss x₀ ≤ hybridSubordinateChain p V dt m ss x₀s := by
      intro m
      induction m with
      | zero => intro ss hne hss; exact hgauss ss (hne rfl) hss
      | succ m ih =>
          intro ss _ hss
          rw [hybridSubordinateChain_step_eq h hU hdt hη_meas hη_nn hη_int hsub m hss x₀,
            hybridSubordinateChain_step_eq h hV hdt hη_meas hη_nn hη_int hsub m hss x₀s]
          have hint_side : ∀ {W : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet W → ∀ z,
              IntegrableOn (fun s ↦ subDensity dt s * hybridSubordinateChain p W dt m (s :: ss) z)
                (Ioi 0) volume := fun {W} hW z ↦ by
            have hm_W :=
              (measurable_hybridSubordinateChain_joint h.one_le_dim hp_amb.measurable W dt ss m).2
            refine hη_int.mono' ((hη_meas.mul
              (hm_W.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            have hb := hybridSubordinateChain_bounds h hW hdt m
              (List.forall_mem_cons.mpr ⟨hs, hss⟩) z
            rw [Real.norm_of_nonneg (mul_nonneg (hη_nn s) hb.1)]
            exact mul_le_of_le_one_right (hη_nn s) hb.2
          refine setIntegral_mono_on (hint_side hU x₀) (hint_side hV x₀s) measurableSet_Ioi
            fun s hs ↦ mul_le_mul_of_nonneg_left
              (ih (fun _ ↦ List.cons_ne_nil s ss) (List.forall_mem_cons.mpr ⟨hs, hss⟩)) (hη_nn s)
    rw [← hybridSubordinateChain_eq_discreteChainIntegral,
      ← hybridSubordinateChain_eq_discreteChainIntegral]
    exact hrec k (fun _ ↦ by omega) (fun _ hmem ↦ False.elim (List.not_mem_nil hmem))

/-- Exhaustion-level survival comparison transferred from multi-time Gaussian discrete-chain
inequalities across compact-closure bounded open exhaustions $U_i \nearrow D$ and
$V_i \nearrow \widetilde{D}$. -/
theorem prob_exitTime_gt_le_of_gaussian_exhaustion
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D Ds : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hDs : IsOpen Ds)
    {U V : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hU : ∀ i, IsOpen (U i) ∧ Bornology.IsBounded (U i) ∧ closure (U i) ⊆ U (i + 1) ∧ U i ⊆ D)
    (hU_union : (⋃ i, U i) = D)
    (hV : ∀ i, IsOpen (V i) ∧ Bornology.IsBounded (V i) ∧ closure (V i) ⊆ V (i + 1) ∧ V i ⊆ Ds)
    (hV_union : (⋃ i, V i) = Ds)
    {x₀ x₀s : EuclideanSpace ℝ (Fin d)}
    (hgauss : ∀ i : ℕ, ∀ ss : List ℝ, ss ≠ [] → (∀ s ∈ ss, 0 < s) →
      multiTimeChainIntegral (gaussianWholeSpaceKernel (d := d)) (U i) (ss.map (2 * ·)) x₀ volume ≤
        multiTimeChainIntegral (gaussianWholeSpaceKernel (d := d)) (V i) (ss.map (2 * ·)) x₀s
          volume)
    {t : ℝ} (ht : 0 < t) :
    (prob x₀).real {ω | ENNReal.ofReal t < exitTime D ω} ≤
      (prob x₀s).real {ω | ENNReal.ofReal t < exitTime Ds ω} := by
  rw [h.prob_exitTime_gt_eq_survivalProb hD ht x₀,
    h.prob_exitTime_gt_eq_survivalProb hDs ht x₀s]
  obtain ⟨_, u, hu_lim, hu_surv⟩ := h.exhaustion_tendsto hD U hU hU_union ht x₀
  obtain ⟨_, v, hv_lim, hv_surv⟩ := h.exhaustion_tendsto hDs V hV hV_union ht x₀s
  refine le_of_tendsto_of_tendsto hu_surv hv_surv (Eventually.of_forall fun i ↦ ?_)
  refine le_of_tendsto_of_tendsto (hu_lim i) (hv_lim i) (Eventually.of_forall fun n ↦ ?_)
  exact h.discreteChainIntegral_le_of_gaussian_chain_le (hU i).1.measurableSet
    (hV i).1.measurableSet (hgauss i) Nat.one_le_two_pow (div_pos ht (by positivity))

end IsIsotropicStableExitProcess

private lemma ennrealAbsDiff_rpow_eq_add_of_min {a b c : ℝ≥0∞} (hc : c = min a b)
    {q : ℝ} (hq : 0 < q) :
    ennrealAbsDiff a b ^ q = ennrealAbsDiff a c ^ q + ennrealAbsDiff b c ^ q := by
  subst hc
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, ennrealAbsDiff_self, ENNReal.zero_rpow_of_pos hq, zero_add,
      ennrealAbsDiff_symm]
  · rw [min_eq_right hba, ennrealAbsDiff_self, ENNReal.zero_rpow_of_pos hq, add_zero]

private lemma measurable_ennrealAbsDiff {a b : Ω → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun ω ↦ ennrealAbsDiff (a ω) (b ω)) := by
  simp_rw [ennrealAbsDiff_def]; exact (ha.sub hb).max (hb.sub ha)

namespace IsIsotropicStableExitProcess

/-- Two-domain exit-time $L^q$ perturbation bound for $q > 0$ from intersection bounds on $D$ and
$G$: if $\int_\Omega |\tau_D - \tau_{D \cap G}|_\infty^q\,d\mathbb{P}_x \le A_D$ on $D$ and
$\int_\Omega |\tau_G - \tau_{G \cap D}|_\infty^q\,d\mathbb{P}_x \le A_G$ on $G$, then
$\int_\Omega |\tau_D - \tau_G|_\infty^q\,d\mathbb{P}_x \le A_D + A_G$ for every $x \in
\mathbb{R}^d$. -/
theorem lintegral_ennrealAbsDiff_rpow_le
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D G : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hG : IsOpen G)
    {q : ℝ} (hq : 0 < q) {AD AG : ℝ≥0∞}
    (hAD : ∀ x ∈ D,
      ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤ AD)
    (hAG : ∀ x ∈ G,
      ∫⁻ ω, ennrealAbsDiff (exitTime G ω) (exitTime (G ∩ D) ω) ^ q ∂(prob x) ≤ AG)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime G ω) ^ q ∂(prob x) ≤ AD + AG := by
  by_cases hxD : x ∈ D
  · by_cases hxG : x ∈ G
    · have hae_eq :
          (fun ω ↦ ennrealAbsDiff (exitTime D ω) (exitTime G ω) ^ q) =ᵐ[prob x]
          fun ω ↦ ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q +
            ennrealAbsDiff (exitTime G ω) (exitTime (G ∩ D) ω) ^ q := by
        filter_upwards [h.exitTime_inter_eq_min_ae hD hG x] with ω hω
        rw [inter_comm G D]; exact ennrealAbsDiff_rpow_eq_add_of_min hω hq
      have hm1 : Measurable
          (fun ω ↦ ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q) :=
        (measurable_ennrealAbsDiff (h.measurable_exitTime hD)
          (h.measurable_exitTime (hD.inter hG))).pow_const q
      rw [lintegral_congr_ae hae_eq, lintegral_add_left hm1]
      exact add_le_add (hAD x hxD) (hAG x hxG)
    · have hae_eq :
          (fun ω ↦ ennrealAbsDiff (exitTime D ω) (exitTime G ω) ^ q) =ᵐ[prob x]
          fun ω ↦ ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q := by
        filter_upwards [h.exitTime_eq_zero_of_notMem_ae hG hxG,
          h.exitTime_eq_zero_of_notMem_ae (hD.inter hG) (fun hmem ↦ hxG hmem.2)] with ω h1 h2
        change exitTime G ω = 0 at h1; change exitTime (D ∩ G) ω = 0 at h2; rw [h1, h2]
      rw [lintegral_congr_ae hae_eq]; exact (hAD x hxD).trans le_self_add
  · by_cases hxG : x ∈ G
    · have hae_eq :
          (fun ω ↦ ennrealAbsDiff (exitTime D ω) (exitTime G ω) ^ q) =ᵐ[prob x]
          fun ω ↦ ennrealAbsDiff (exitTime G ω) (exitTime (G ∩ D) ω) ^ q := by
        filter_upwards [h.exitTime_eq_zero_of_notMem_ae hD hxD,
          h.exitTime_eq_zero_of_notMem_ae (hG.inter hD) (fun hmem ↦ hxD hmem.2)] with ω h1 h2
        change exitTime D ω = 0 at h1; change exitTime (G ∩ D) ω = 0 at h2
        rw [ennrealAbsDiff_symm, h1, h2]
      rw [lintegral_congr_ae hae_eq]; exact (hAG x hxG).trans le_add_self
    · have hae_zero :
          (fun ω ↦ ennrealAbsDiff (exitTime D ω) (exitTime G ω) ^ q) =ᵐ[prob x] fun _ ↦ 0 := by
        filter_upwards [h.exitTime_eq_zero_of_notMem_ae hD hxD,
          h.exitTime_eq_zero_of_notMem_ae hG hxG] with ω h1 h2
        change exitTime D ω = 0 at h1; change exitTime G ω = 0 at h2
        simp [h1, h2, ENNReal.zero_rpow_of_pos hq]
      rw [lintegral_congr_ae hae_zero]; simp

/-- Symmetric maximum form of the two-domain exit-time $L^q$ perturbation bound:
$\int_\Omega |\tau_D - \tau_G|_\infty^q\,d\mathbb{P}_x \le 2 \max(A_D, A_G)$ for $q > 0$. -/
theorem lintegral_ennrealAbsDiff_rpow_le_two_mul_max
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D G : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hG : IsOpen G)
    {q : ℝ} (hq : 0 < q) {AD AG : ℝ≥0∞}
    (hAD : ∀ x ∈ D,
      ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤ AD)
    (hAG : ∀ x ∈ G,
      ∫⁻ ω, ennrealAbsDiff (exitTime G ω) (exitTime (G ∩ D) ω) ^ q ∂(prob x) ≤ AG)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime G ω) ^ q ∂(prob x) ≤ 2 * max AD AG := by
  refine (h.lintegral_ennrealAbsDiff_rpow_le hD hG hq hAD hAG x).trans ?_
  rw [two_mul]; exact add_le_add (le_max_left AD AG) (le_max_right AD AG)

/-- Two-domain fractional exit-time $L^q$ perturbation bound for $q \in (0, 1]$ from $L^1$
intersection bounds via probability-measure $L^q \le L^1$ monotonicity and concave subadditivity. -/
theorem lintegral_ennrealAbsDiff_rpow_le_of_le_one
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D G : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hG : IsOpen G)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {AD AG : ℝ≥0∞}
    (hAD : ∀ x ∈ D,
      ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ∂(prob x) ≤ AD)
    (hAG : ∀ x ∈ G,
      ∫⁻ ω, ennrealAbsDiff (exitTime G ω) (exitTime (G ∩ D) ω) ∂(prob x) ≤ AG)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime G ω) ^ q ∂(prob x) ≤ AD ^ q + AG ^ q := by
  have : IsProbabilityMeasure (prob x) := h.isProbabilityMeasure x
  let g : Ω → ℝ≥0∞ := fun ω ↦ ennrealAbsDiff (exitTime D ω) (exitTime G ω)
  have hg_m : Measurable g :=
    measurable_ennrealAbsDiff (h.measurable_exitTime hD) (h.measurable_exitTime hG)
  have hlp := eLpNorm_le_eLpNorm_of_exponent_le (μ := prob x) (f := g)
    (show ENNReal.ofReal q ≤ 1 by simpa [ENNReal.ofReal_le_one] using hq1)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top hg_m.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hg_m.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at hlp
  simp only [eNorm_eq_self] at hlp
  have hL1 : ∫⁻ ω, g ω ∂(prob x) ≤ AD + AG := by
    simpa [g, ENNReal.rpow_one] using
      h.lintegral_ennrealAbsDiff_rpow_le hD hG zero_lt_one
        (fun y hy ↦ by simpa [ENNReal.rpow_one] using hAD y hy)
        (fun y hy ↦ by simpa [ENNReal.rpow_one] using hAG y hy) x
  calc ∫⁻ ω, g ω ^ q ∂(prob x)
      = ((∫⁻ ω, g ω ^ q ∂(prob x)) ^ (1 / q)) ^ q := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ (∫⁻ ω, g ω ∂(prob x)) ^ q := ENNReal.rpow_le_rpow hlp hq0.le
    _ ≤ (AD + AG) ^ q := ENNReal.rpow_le_rpow hL1 hq0.le
    _ ≤ AD ^ q + AG ^ q := ENNReal.rpow_add_le_add_rpow AD AG hq0.le hq1

end IsIsotropicStableExitProcess

private lemma p_le_upper_of_le_time
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {M₀ : ℝ} (hM₀_pos : 0 < M₀) (hM₀ : ∀ x y, p t₀ x y ≤ M₀)
    {s : ℝ} (hs : t₀ ≤ s) (x y : EuclideanSpace ℝ (Fin d)) : p s x y ≤ M₀ := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact hM₀ x y
  · have hp_amb := h.killedFamily.isSymmetricSubMarkovDensity_ambient
    have hrem : 0 < s - t₀ := sub_pos.mpr hlt
    have hck : p s x y = ∫ z, p t₀ x z * p (s - t₀) z y := by
      simpa only [add_sub_cancel, setIntegral_univ] using hp_amb.chapmanKolmogorov ht₀ hrem x y
    have hint_ck : Integrable (fun z ↦ p t₀ x z * p (s - t₀) z y) volume := by
      simpa only [integrableOn_univ] using hp_amb.integrableOn_mul ht₀ hrem x y
    have hint_rem : Integrable (fun z ↦ p (s - t₀) z y) volume := by
      have hsym_fn : (fun z ↦ p (s - t₀) z y) = fun z ↦ p (s - t₀) y z := by
        ext z; exact hp_amb.symm hrem z y
      rw [hsym_fn]; exact hp_amb.integrable hrem y
    have hsurv_le : ∫ z, p (s - t₀) y z ≤ 1 := by
      simpa only [survivalProb_apply, setIntegral_univ] using hp_amb.survivalProb_le_one hrem y
    rw [hck]
    calc ∫ z, p t₀ x z * p (s - t₀) z y
        ≤ ∫ z, M₀ * p (s - t₀) z y :=
          integral_mono hint_ck (hint_rem.const_mul M₀) fun z ↦
            mul_le_mul_of_nonneg_right (hM₀ x z) (hp_amb.nonneg hrem z y)
      _ = M₀ * ∫ z, p (s - t₀) z y := integral_const_mul _ _
      _ = M₀ * ∫ z, p (s - t₀) y z := by
          congr 1; exact integral_congr_ae (Eventually.of_forall fun z ↦ hp_amb.symm hrem z y)
      _ ≤ M₀ * 1 := mul_le_mul_of_nonneg_left hsurv_le hM₀_pos.le
      _ = M₀ := mul_one M₀

private lemma continuousOn_indicator_survival
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hbd : ∀ Q ∈ frontier D,
      Tendsto (fun y ↦ (prob y).real {ω | ENNReal.ofReal t₀ < exitTime D ω})
        (nhdsWithin Q D) (nhds 0)) :
    ContinuousOn
      (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦ D.indicator (survivalProb (pD D) D sy.1) sy.2)
      (Ici t₀ ×ˢ closure D) := by
  have hpD_sym := h.killedFamily.isSymmetricSubMarkovDensity hD_open
  have hpD_cont := h.killedFamily.continuousOn hD_open
  rintro sy₀ ⟨hs₀, hy₀_cl⟩
  have hs₀_pos : 0 < sy₀.1 := ht₀.trans_le hs₀
  by_cases hy₀D : sy₀.2 ∈ D
  · have hcont_int : ContinuousAt
        (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦ survivalProb (pD D) D sy.1 sy.2 volume) sy₀ := by
      have hnhds_t : Ioi (t₀ / 2) ∈ nhds sy₀.1 :=
        isOpen_Ioi.mem_nhds ((half_lt_self ht₀).trans_le hs₀)
      obtain ⟨M₁, hM₁_pos, hM₁⟩ := h.exists_upperBound (half_pos ht₀)
      simp_rw [survivalProb_apply]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M₁) ?_ ?_
        (integrableOn_const hD_bdd.measure_lt_top.ne) ?_
      · filter_upwards [prod_mem_nhds hnhds_t (hD_open.mem_nhds hy₀D)] with sy _
        exact (hpD_sym.measurable.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      · filter_upwards [prod_mem_nhds hnhds_t (hD_open.mem_nhds hy₀D)] with sy hsy
        have hsy_pos : 0 < sy.1 := (half_pos ht₀).trans hsy.1
        filter_upwards [ae_restrict_mem hD_open.measurableSet] with z _
        rw [Real.norm_of_nonneg (hpD_sym.nonneg hsy_pos sy.2 z)]
        exact (h.killedFamily.le_ambient hD_open hsy_pos sy.2 z).trans
          (p_le_upper_of_le_time h (half_pos ht₀) hM₁_pos hM₁ hsy.1.le sy.2 z)
      · filter_upwards [ae_restrict_mem hD_open.measurableSet] with z hz
        have hpt : (sy₀.1, sy₀.2, z) ∈ Ioi (0 : ℝ) ×ˢ (D ×ˢ D) := ⟨hs₀_pos, hy₀D, hz⟩
        have hc := hpD_cont.continuousAt
          ((isOpen_Ioi.prod (hD_open.prod hD_open)).mem_nhds hpt)
        exact hc.comp (f := fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦ (sy.1, sy.2, z)) (by fun_prop)
    refine (hcont_int.congr ?_).continuousWithinAt
    filter_upwards [prod_mem_nhds univ_mem (hD_open.mem_nhds hy₀D)] with sy hsy
    exact (Set.indicator_of_mem hsy.2 (fun z ↦ survivalProb (pD D) D sy.1 z volume)).symm
  · have hy₀F : sy₀.2 ∈ frontier D := ⟨hy₀_cl, fun hint ↦ hy₀D (hD_open.interior_eq ▸ hint)⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hbd_surv : Tendsto (fun y ↦ survivalProb (pD D) D t₀ y volume)
        (nhdsWithin sy₀.2 D) (nhds 0) :=
      (hbd sy₀.2 hy₀F).congr fun y ↦ h.prob_exitTime_gt_eq_survivalProb hD_open ht₀ y
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.tendsto_nhdsWithin_nhds.mp hbd_surv ε hε
    refine ⟨δ, hδ, fun sy hsy hdist ↦ ?_⟩
    rw [Set.indicator_of_notMem hy₀D]
    by_cases hyD : sy.2 ∈ D
    · rw [Set.indicator_of_mem hyD]
      have hsurv_nn := hpD_sym.survivalProb_nonneg (ht₀.trans_le hsy.1) sy.2
      have hsurv_mono := hpD_sym.survivalProb_antitone_time ht₀ hsy.1 sy.2
      have hy_dist : dist sy.2 sy₀.2 < δ := by
        rw [Prod.dist_eq] at hdist; exact (le_max_right _ _).trans_lt hdist
      have hlt_t0 := hδ_prop hyD hy_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsurv_nn.trans hsurv_mono)] at hlt_t0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hsurv_nn]
      exact hsurv_mono.trans_lt hlt_t0
    · rw [Set.indicator_of_notMem hyD, dist_self]; exact hε

private lemma abs_prob_gt_sub_le_markov {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : Ω → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) {t δ : ℝ} (hδ : 0 < δ) (htδ : δ ≤ t)
    (hfin : (∫⁻ ω, ennrealAbsDiff (a ω) (b ω) ∂μ) ≠ ⊤) :
    |μ.real {ω | ENNReal.ofReal t < a ω} - μ.real {ω | ENNReal.ofReal t < b ω}| ≤
      (μ.real {ω | ENNReal.ofReal (t - δ) < b ω} - μ.real {ω | ENNReal.ofReal (t + δ) < b ω}) +
        ((∫⁻ ω, ennrealAbsDiff (a ω) (b ω) ∂μ) / ENNReal.ofReal δ).toReal := by
  have hmarkov_enn : μ {ω | ENNReal.ofReal δ ≤ ennrealAbsDiff (a ω) (b ω)} ≤
      (∫⁻ ω, ennrealAbsDiff (a ω) (b ω) ∂μ) / ENNReal.ofReal δ := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hδ).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact mul_meas_ge_le_lintegral (measurable_ennrealAbsDiff ha hb) (ENNReal.ofReal δ)
  have hmarkov : μ.real {ω | ENNReal.ofReal δ ≤ ennrealAbsDiff (a ω) (b ω)} ≤
      ((∫⁻ ω, ennrealAbsDiff (a ω) (b ω) ∂μ) / ENNReal.ofReal δ).toReal :=
    ENNReal.toReal_mono (ENNReal.div_ne_top hfin (ENNReal.ofReal_pos.mpr hδ).ne') hmarkov_enn
  have hinc₁ : {ω | ENNReal.ofReal t < a ω} ⊆
      {ω | ENNReal.ofReal (t - δ) < b ω} ∪
        {ω | ENNReal.ofReal δ ≤ ennrealAbsDiff (a ω) (b ω)} := fun ω hω ↦ by
    by_cases hlt : ENNReal.ofReal (t - δ) < b ω
    · exact Or.inl hlt
    · refine Or.inr ?_; rw [Set.mem_ofPred_eq, ennrealAbsDiff_def]
      refine le_trans ?_ (le_max_left (a ω - b ω) (b ω - a ω))
      have hb_le : b ω ≤ ENNReal.ofReal (t - δ) := not_lt.mp hlt
      exact ENNReal.le_sub_of_add_le_right (lt_of_le_of_lt hb_le ENNReal.ofReal_lt_top).ne <|
        calc ENNReal.ofReal δ + b ω ≤ ENNReal.ofReal δ + ENNReal.ofReal (t - δ) :=
              add_le_add_right hb_le _
          _ = ENNReal.ofReal t := by
              rw [← ENNReal.ofReal_add hδ.le (sub_nonneg.mpr htδ), add_sub_cancel]
          _ ≤ a ω := le_of_lt hω
  have hinc₂ : {ω | ENNReal.ofReal (t + δ) < b ω} ⊆
      {ω | ENNReal.ofReal t < a ω} ∪
        {ω | ENNReal.ofReal δ ≤ ennrealAbsDiff (a ω) (b ω)} := fun ω hω ↦ by
    by_cases hlt : ENNReal.ofReal t < a ω
    · exact Or.inl hlt
    · refine Or.inr ?_; rw [Set.mem_ofPred_eq, ennrealAbsDiff_def]
      refine le_trans ?_ (le_max_right (a ω - b ω) (b ω - a ω))
      have ha_le : a ω ≤ ENNReal.ofReal t := not_lt.mp hlt
      exact ENNReal.le_sub_of_add_le_right (lt_of_le_of_lt ha_le ENNReal.ofReal_lt_top).ne <|
        calc ENNReal.ofReal δ + a ω ≤ ENNReal.ofReal δ + ENNReal.ofReal t :=
              add_le_add_right ha_le _
          _ = ENNReal.ofReal (t + δ) := by
              rw [← ENNReal.ofReal_add hδ.le (hδ.le.trans htδ), add_comm]
          _ ≤ b ω := le_of_lt hω
  have hmono_hi : μ.real {ω | ENNReal.ofReal t < b ω} ≤
      μ.real {ω | ENNReal.ofReal (t - δ) < b ω} :=
    measureReal_mono (fun _ hω ↦ (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hω)
      (measure_ne_top _ _)
  have hmono_lo : μ.real {ω | ENNReal.ofReal (t + δ) < b ω} ≤
      μ.real {ω | ENNReal.ofReal t < b ω} :=
    measureReal_mono (fun _ hω ↦ (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hω)
      (measure_ne_top _ _)
  have hub₁ := (measureReal_mono hinc₁ (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have hub₂ := (measureReal_mono hinc₂ (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  rw [abs_le]; refine ⟨?_, ?_⟩ <;> linarith

namespace IsIsotropicStableExitProcess

/-- Uniform convergence on $D'$ of domain survival probabilities from uniform $L^1$ exit-time
convergence and boundary survival regularity of $D'$. -/
theorem tendsto_uniform_survival_of_lintegral_ennrealAbsDiff
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D' : Set (EuclideanSpace ℝ (Fin d))} (hD'_open : IsOpen D') (hD'_bdd : Bornology.IsBounded D')
    (hD'_bd : ∀ Q ∈ frontier D', ∀ s > 0,
      Tendsto (fun y ↦ (prob y).real {ω | ENNReal.ofReal s < exitTime D' ω})
        (nhdsWithin Q D') (nhds 0))
    {Dm : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hDm_open : ∀ m, IsOpen (Dm m))
    (hl1 : Tendsto (fun m : ℕ ↦ ⨆ y ∈ D',
      ∫⁻ ω, ennrealAbsDiff (exitTime (Dm m) ω) (exitTime D' ω) ∂(prob y))
      atTop (nhds 0))
    {t : ℝ} (ht : 0 < t) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∀ y ∈ D',
      |(prob y).real {ω | ENNReal.ofReal t < exitTime (Dm m) ω} -
        (prob y).real {ω | ENNReal.ofReal t < exitTime D' ω}| < ε := by
  intro ε hε
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc (t / 2) (3 * t / 2) ×ˢ closure D'
  have hcont_K : ContinuousOn
      (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦
        D'.indicator (survivalProb (pD D') D' sy.1) sy.2) K :=
    (continuousOn_indicator_survival h hD'_open hD'_bdd (half_pos ht)
      (fun Q hQ ↦ hD'_bd Q hQ (t / 2) (half_pos ht))).mono (prod_mono (fun _ hs ↦ hs.1) Subset.rfl)
  obtain ⟨η, hη_pos, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hD'_bdd.isCompact_closure).uniformContinuousOn_of_continuous hcont_K)
    (ε / 2) (half_pos hε)
  let δ : ℝ := min (t / 4) (η / 3)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_t4 : δ ≤ t / 4 := min_le_left _ _
  have h2δ_lt_η : 2 * δ < η := by linarith [min_le_right (t / 4) (η / 3)]
  have hgap_lt : ∀ y ∈ D',
      (prob y).real {ω | ENNReal.ofReal (t - δ) < exitTime D' ω} -
        (prob y).real {ω | ENNReal.ofReal (t + δ) < exitTime D' ω} < ε / 2 := fun y hy ↦ by
    have hdist_pts : dist (t - δ, y) (t + δ, y) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
        show (t - δ) - (t + δ) = -(2 * δ) by ring, abs_neg, abs_of_pos (mul_pos two_pos hδ_pos)]
      exact h2δ_lt_η
    have hu := hη_unif (t - δ, y) ⟨⟨by linarith, by linarith⟩, subset_closure hy⟩
      (t + δ, y) ⟨⟨by linarith, by linarith⟩, subset_closure hy⟩ hdist_pts
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
      ← h.prob_exitTime_gt_eq_survivalProb hD'_open (by linarith) y,
      ← h.prob_exitTime_gt_eq_survivalProb hD'_open (by linarith) y, Real.dist_eq] at hu
    exact (le_abs_self _).trans_lt hu
  have hl1_ev := hl1.eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (mul_pos hδ_pos (half_pos hε))))
  filter_upwards [hl1_ev] with m hm y hy
  have : IsProbabilityMeasure (prob y) := h.isProbabilityMeasure y
  have hy_lt : ∫⁻ ω, ennrealAbsDiff (exitTime (Dm m) ω) (exitTime D' ω) ∂(prob y) <
      ENNReal.ofReal (δ * (ε / 2)) :=
    (le_biSup (fun z ↦ ∫⁻ ω, ennrealAbsDiff (exitTime (Dm m) ω) (exitTime D' ω)
      ∂(prob z)) hy).trans_lt hm
  have hy_fin := (hy_lt.trans ENNReal.ofReal_lt_top).ne
  have hmarkov := abs_prob_gt_sub_le_markov (t := t)
    (h.measurable_exitTime (hDm_open m)) (h.measurable_exitTime hD'_open)
    hδ_pos (by linarith) hy_fin
  have hquot_lt :
      ((∫⁻ ω, ennrealAbsDiff (exitTime (Dm m) ω) (exitTime D' ω) ∂(prob y)) /
        ENNReal.ofReal δ).toReal < ε / 2 := by
    have hdiv_lt : (∫⁻ ω, ennrealAbsDiff (exitTime (Dm m) ω) (exitTime D' ω) ∂(prob y)) /
        ENNReal.ofReal δ < ENNReal.ofReal (ε / 2) := by
      rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hδ_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (half_pos hε).le, mul_comm]
      exact hy_lt
    simpa only [ENNReal.toReal_ofReal (half_pos hε).le] using
      (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top hy_fin (ENNReal.ofReal_pos.mpr hδ_pos).ne')
        ENNReal.ofReal_ne_top).mpr hdiv_lt
  linarith [hgap_lt y hy]

/-- Joint convergence $\mathbb{P}_{x_m}(\tau_{D_m} > t) \to \mathbb{P}_{x'}(\tau_{D'} > t)$ for
every $t > 0$ from uniform $L^1$ exit-time convergence on $D'$, boundary survival regularity of
$D'$, and spatial convergence $x_m \to x' \in D'$. -/
theorem tendsto_survival_of_tendsto_point
    (h : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D' : Set (EuclideanSpace ℝ (Fin d))} (hD'_open : IsOpen D') (hD'_bdd : Bornology.IsBounded D')
    (hD'_bd : ∀ Q ∈ frontier D', ∀ s > 0,
      Tendsto (fun y ↦ (prob y).real {ω | ENNReal.ofReal s < exitTime D' ω})
        (nhdsWithin Q D') (nhds 0))
    {Dm : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hDm_open : ∀ m, IsOpen (Dm m))
    (hl1 : Tendsto (fun m : ℕ ↦ ⨆ y ∈ D',
      ∫⁻ ω, ennrealAbsDiff (exitTime (Dm m) ω) (exitTime D' ω) ∂(prob y))
      atTop (nhds 0))
    {xm : ℕ → EuclideanSpace ℝ (Fin d)} {x' : EuclideanSpace ℝ (Fin d)}
    (hx' : x' ∈ D') (hxm : Tendsto xm atTop (nhds x')) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ ↦ (prob (xm m)).real {ω | ENNReal.ofReal t < exitTime (Dm m) ω})
      atTop (nhds ((prob x').real {ω | ENNReal.ofReal t < exitTime D' ω})) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hunif := h.tendsto_uniform_survival_of_lintegral_ennrealAbsDiff
    hD'_open hD'_bdd hD'_bd hDm_open hl1 ht (ε / 2) (half_pos hε)
  have hxm_in : ∀ᶠ m in atTop, xm m ∈ D' := hxm.eventually (hD'_open.mem_nhds hx')
  have hcont_ind := continuousOn_indicator_survival h hD'_open hD'_bdd (half_pos ht)
    (fun Q hQ ↦ hD'_bd Q hQ (t / 2) (half_pos ht))
  have hcont_at : ContinuousAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ D'.indicator (survivalProb (pD D') D' t) y) x' :=
    (hcont_ind.continuousAt (prod_mem_nhds (Ici_mem_nhds (half_lt_self ht))
      (Filter.mem_of_superset (hD'_open.mem_nhds hx') subset_closure))).comp
      (f := fun y ↦ (t, y)) (by fun_prop)
  have hsp_ev := Metric.tendsto_nhds.mp (hcont_at.tendsto.comp hxm) (ε / 2) (half_pos hε)
  filter_upwards [hunif, hxm_in, hsp_ev] with m hm_unif hm_in hm_sp
  dsimp only [Function.comp_apply] at hm_sp
  rw [Set.indicator_of_mem hm_in, Set.indicator_of_mem hx',
    ← h.prob_exitTime_gt_eq_survivalProb hD'_open ht (xm m),
    ← h.prob_exitTime_gt_eq_survivalProb hD'_open ht x', Real.dist_eq] at hm_sp
  rw [Real.dist_eq]
  exact (abs_sub_le _ ((prob (xm m)).real {ω | ENNReal.ofReal t < exitTime D' ω}) _).trans_lt
    (by linarith [hm_unif (xm m) hm_in])

end IsIsotropicStableExitProcess

end ExitProcessTheory

end ProbabilityTheory
