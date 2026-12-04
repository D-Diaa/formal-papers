module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Banach-Space $\varphi$-Series Bounds, Duhamel Calculus, and Niesen–Wright Substepping

Reusable Banach-space and bounded-operator theory for entire $\varphi$-functions (`phiSeries`),
semigroup-uniform operator norm estimates, two-way variation-of-constants (Duhamel) calculus, and
the Niesen–Wright single-$\varphi_p$ substepping recurrence for polynomial-in-time semilinear
evolutions $y'(t) = A y(t) + \sum_{j=1}^p \frac{t^{j-1}}{(j-1)!} v_j$.

## Main declarations

- `NumericalAnalysis.phiSeries_zero_apply`, `NumericalAnalysis.phiSeries_zero_smul`,
  `NumericalAnalysis.apply_phiSeries_succ`, `NumericalAnalysis.smul_apply_phiSeries_succ`,
  `NumericalAnalysis.phiSeries_succ_apply_smul`: zero-argument evaluations and vector recurrences
  for `phiSeries` on bounded operators $A \in \mathcal{L}(E)$.
- `NumericalAnalysis.exp_smul_add_exp_smul`, `NumericalAnalysis.hasDerivAt_exp_smul_apply`,
  `NumericalAnalysis.IsSemilinearBanachODESolution`,
  `NumericalAnalysis.isSemilinearBanachODESolution_def`,
  `NumericalAnalysis.isSemilinearBanachODESolution_iff`,
  `NumericalAnalysis.IsSemilinearBanachODESolution.continuous`,
  `NumericalAnalysis.isSemilinearBanachODESolution_iff_duhamel`,
  `NumericalAnalysis.duhamel_eq_of_hasDerivAt`,
  `NumericalAnalysis.eq_of_hasDerivAt_linear_forcing`: operator-exponential group law, product
  derivative, exact two-way Banach-space Duhamel equivalence, and uniqueness for inhomogeneous
  linear ODEs.
- `NumericalAnalysis.phiSeries_succ_apply_eq_integral_sub`,
  `NumericalAnalysis.banach_duhamelMonomialIntegral_eq`,
  `NumericalAnalysis.banach_duhamelPolyForcing_eq`: vector Bochner integral representations and
  exact Banach-space monomial and polynomial Duhamel response formulas.
- `NumericalAnalysis.norm_phiSeries_smul_le_of_norm_exp_le`,
  `NumericalAnalysis.norm_phiSeries_smul_le_of_nonpos`,
  `NumericalAnalysis.norm_phiSeries_le_exp_norm_div_factorial`: semigroup-uniform $\varphi_k$
  operator norm bounds (with dissipative specialization $\omega \le 0$) and bounded-norm estimate.
- `NumericalAnalysis.phiCombTraj`, `NumericalAnalysis.phiCombTraj_def`,
  `NumericalAnalysis.phiCombTraj_zero`, `NumericalAnalysis.phiCombTraj_smul`,
  `NumericalAnalysis.phiCombTraj_eq_duhamel`, `NumericalAnalysis.hasDerivAt_phiCombTraj`,
  `NumericalAnalysis.eq_phiCombTraj_of_hasDerivAt`: Niesen–Wright $\varphi$-combination trajectory
  and its unique characterization as the classical polynomial-forcing ODE solution.
- `NumericalAnalysis.phiSubstepVec`, `NumericalAnalysis.phiSubstepVec_zero`,
  `NumericalAnalysis.phiSubstepVec_succ`, `NumericalAnalysis.phiSubstepVecSkipZero`,
  `NumericalAnalysis.phiSubstepVecSkipZero_zero`,
  `NumericalAnalysis.phiSubstepVecSkipZero_succ_of_eq_zero`,
  `NumericalAnalysis.phiSubstepVecSkipZero_succ_of_ne_zero`,
  `NumericalAnalysis.phiSubstepVecSkipZero_eq_phiSubstepVec`,
  `NumericalAnalysis.phiSubstepUpdate`, `NumericalAnalysis.phiSubstepUpdate_def`,
  `NumericalAnalysis.phiSubstepUpdate_zero_step`,
  `NumericalAnalysis.phiCombTraj_add_eq_substep`,
  `NumericalAnalysis.phiSubstepUpdate_phiCombTraj`,
  `NumericalAnalysis.phiSubstepIter`, `NumericalAnalysis.phiSubstepIter_zero`,
  `NumericalAnalysis.phiSubstepIter_succ`, `NumericalAnalysis.phiSubstepIter_eq_phiCombTraj`,
  `NumericalAnalysis.phiSubstepIter_partition_eq`: Niesen–Wright auxiliary vectors, zero-skipping
  equivalence, single-$\varphi_p$ substep propagation, and iterated partition propagation.
- `NumericalAnalysis.exists_isSemilinearBanachODESolution`,
  `NumericalAnalysis.exists_not_isSemilinearBanachODESolution`,
  `NumericalAnalysis.exists_phiCombTraj_nonconst`,
  `NumericalAnalysis.exists_phiSubstep_truncation_ne`: nontrivial separation and upper-limit
  sharpness witnesses.
-/

@[expose] public section

open MeasureTheory NormedSpace
open scoped Topology

namespace NumericalAnalysis

private theorem integral_one_sub_pow_div_factorial (j : ℕ) :
    ∫ θ in (0 : ℝ)..1, (1 - θ) ^ j / (j.factorial : ℝ) = (((j + 1).factorial : ℝ))⁻¹ := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ θ ^ j / (j.factorial : ℝ)) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [sub_self, sub_zero] at hsub
  rw [hsub, intervalIntegral.integral_div, integral_pow]
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [zero_pow (Nat.succ_ne_zero j), sub_zero, one_pow, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

/-! ### Semigroup-Uniform $\varphi$-Series Operator Norm Bounds -/

section BanachAlgebraBounds

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Semigroup-uniform norm estimate for $\varphi_k(h A)$ in any real Banach algebra: if $M \ge 0$,
$\omega \in \mathbb{R}$, $h \ge 0$, and $\|\exp(s A)\| \le M e^{\omega s}$ for all $s \in [0, h]$,
then $\|\varphi_k(h A)\| \le \frac{M e^{\max(\omega, 0) h}}{k!}$ for every $k \in \mathbb{N}$. -/
theorem norm_phiSeries_smul_le_of_norm_exp_le {A : 𝔸} {M ω h : ℝ} (hM : 0 ≤ M) (hh : 0 ≤ h)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖NormedSpace.exp (s • A)‖ ≤ M * Real.exp (ω * s)) (k : ℕ) :
    ‖phiSeries k (h • A)‖ ≤ M * Real.exp (max ω 0 * h) / (k.factorial : ℝ) := by
  cases k with
  | zero =>
    rw [phiSeries_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact (hexp h ⟨hh, le_rfl⟩).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ω 0) hh)) hM)
  | succ j =>
    rw [phiSeries_succ_eq_integral_sub]
    set B : ℝ := M * Real.exp (max ω 0 * h)
    have hgi : IntervalIntegrable (fun θ : ℝ ↦ ((1 - θ) ^ j / (j.factorial : ℝ)) * B)
        volume 0 1 :=
      (((continuous_const.sub continuous_id).pow j |>.div_const _).mul
        continuous_const).intervalIntegrable 0 1
    have hle : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
        ‖((1 - θ) ^ j / (j.factorial : ℝ)) • NormedSpace.exp (θ • (h • A))‖ ≤
          ((1 - θ) ^ j / (j.factorial : ℝ)) * B := by
      rw [Set.uIoc_of_le zero_le_one]
      rintro θ ⟨hθ0, hθ1⟩
      have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
      have hθh : θ * h ∈ Set.Icc (0 : ℝ) h := ⟨mul_nonneg hθ0.le hh, by nlinarith⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (hexp (θ * h) hθh).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
      calc ω * (θ * h) ≤ max ω 0 * (θ * h) :=
            mul_le_mul_of_nonneg_right (le_max_left ω 0) hθh.1
        _ ≤ max ω 0 * h := mul_le_mul_of_nonneg_left hθh.2 (le_max_right ω 0)
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun θ hθ ↦ hle θ (by rwa [Set.uIoc_of_le zero_le_one]))
      hgi).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_div_factorial]
    dsimp [B]
    ring

/-- Dissipative specialization of `norm_phiSeries_smul_le_of_norm_exp_le`: when $\omega \le 0$ and
$\|\exp(s A)\| \le M e^{\omega s}$ on $[0, h]$ ($M \ge 0$, $h \ge 0$),
$\|\varphi_k(h A)\| \le \frac{M}{k!}$ uniformly in $h \ge 0$. -/
theorem norm_phiSeries_smul_le_of_nonpos {A : 𝔸} {M ω h : ℝ} (hM : 0 ≤ M) (hω : ω ≤ 0)
    (hh : 0 ≤ h)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖NormedSpace.exp (s • A)‖ ≤ M * Real.exp (ω * s)) (k : ℕ) :
    ‖phiSeries k (h • A)‖ ≤ M / (k.factorial : ℝ) := by
  have h := norm_phiSeries_smul_le_of_norm_exp_le hM hh hexp k
  rwa [max_eq_right hω, zero_mul, Real.exp_zero, mul_one] at h

end BanachAlgebraBounds

/-! ### Normed-Space Bounded-Operator Definitions and Basic API -/

section NormedOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation of `phiSeries k` at the zero bounded operator on a vector:
$\varphi_k(0) v = \frac{1}{k!} v$. -/
@[simp, grind =]
theorem phiSeries_zero_apply (k : ℕ) (v : E) :
    phiSeries k (0 : E →L[ℝ] E) v = (k.factorial : ℝ)⁻¹ • v := by
  rw [phiSeries_apply_zero_of_algebra ℝ k, smul_apply, one_apply_eq_self]

/-- Evaluation of `phiSeries k` at the zero scalar multiple $0 \cdot A$:
$\varphi_k(0 \cdot A) = \frac{1}{k!} I_E$. -/
theorem phiSeries_zero_smul (k : ℕ) (A : E →L[ℝ] E) :
    phiSeries k ((0 : ℝ) • A) = (k.factorial : ℝ)⁻¹ • (1 : E →L[ℝ] E) := by
  rw [zero_smul, phiSeries_apply_zero_of_algebra ℝ k]

/-- Classical solution predicate for the Banach-space semilinear ODE
$u'(t) = A u(t) + N(t, u(t))$ on $\mathbb{R}$. -/
def IsSemilinearBanachODESolution (A : E →L[ℝ] E) (N : ℝ → E → E) (u : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt u (A (u t) + N t (u t)) t

/-- Definitional unfolding of `IsSemilinearBanachODESolution`. -/
theorem isSemilinearBanachODESolution_def (A : E →L[ℝ] E) (N : ℝ → E → E) (u : ℝ → E) :
    IsSemilinearBanachODESolution A N u =
      ∀ t : ℝ, HasDerivAt u (A (u t) + N t (u t)) t := rfl

/-- Characterization of `IsSemilinearBanachODESolution` via pointwise time derivatives. -/
@[simp, grind =]
theorem isSemilinearBanachODESolution_iff {A : E →L[ℝ] E} {N : ℝ → E → E} {u : ℝ → E} :
    IsSemilinearBanachODESolution A N u ↔ ∀ t : ℝ, HasDerivAt u (A (u t) + N t (u t)) t :=
  Iff.rfl

/-- Every classical solution of a Banach-space semilinear ODE is continuous on $\mathbb{R}$. -/
theorem IsSemilinearBanachODESolution.continuous {A : E →L[ℝ] E} {N : ℝ → E → E} {u : ℝ → E}
    (hu : IsSemilinearBanachODESolution A N u) : Continuous u :=
  Differentiable.continuous fun t ↦ (hu t).differentiableAt

/-- Niesen–Wright $\varphi$-combination trajectory of degree $p$ generated by $A \in \mathcal{L}(E)$
and vectors $v_0, \dots, v_p \in E$:
$y(t) = \sum_{l=0}^p t^l \varphi_l(t A) v_l$. -/
noncomputable def phiCombTraj (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E) (t : ℝ) : E :=
  ∑ l : Fin (p + 1), (t ^ (l : ℕ)) • phiSeries (l : ℕ) (t • A) (v l)

/-- Definitional unfolding of `phiCombTraj`. -/
theorem phiCombTraj_def (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E) (t : ℝ) :
    phiCombTraj A v t = ∑ l : Fin (p + 1), (t ^ (l : ℕ)) • phiSeries (l : ℕ) (t • A) (v l) := rfl

/-- Initial-value evaluation of `phiCombTraj`: $y(0) = v_0$. -/
@[simp, grind =]
theorem phiCombTraj_zero (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E) :
    phiCombTraj A v 0 = v 0 := by
  rw [phiCombTraj_def, Fin.sum_univ_succ]
  simp [zero_pow (Nat.succ_ne_zero _)]

/-- Scaling identity for `phiCombTraj`: rescaling $A \mapsto h A$ and $v_l \mapsto h^l v_l$
corresponds to evaluating the original trajectory at $\rho h$. -/
theorem phiCombTraj_smul (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E) (h ρ : ℝ) :
    phiCombTraj (h • A) (fun l ↦ (h ^ (l : ℕ)) • v l) ρ = phiCombTraj A v (ρ * h) := by
  simp only [phiCombTraj_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_smul, ← mul_pow, smul_smul]

/-- Niesen–Wright substepping auxiliary vectors $w_0, w_1, \dots$ defined recursively at time $t$
and state $y \in E$ by $w_0 = y$ and
$w_{j+1} = A w_j + \sum_{l = j + 1}^{p} \frac{t^{l - (j + 1)}}{(l - (j + 1))!} v_l$. -/
noncomputable def phiSubstepVec (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (t : ℝ) (y : E) : ℕ → E
  | 0 => y
  | j + 1 =>
      A (phiSubstepVec A v t y j) +
        ∑ l : Fin (p + 1),
          if j + 1 ≤ (l : ℕ) then
            (t ^ ((l : ℕ) - (j + 1)) / (((l : ℕ) - (j + 1)).factorial : ℝ)) • v l
          else 0

/-- Base case $j = 0$ of `phiSubstepVec`: $w_0 = y$. -/
@[simp, grind =]
theorem phiSubstepVec_zero (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E) (t : ℝ) (y : E) :
    phiSubstepVec A v t y 0 = y := rfl

/-- Recursive step $j + 1$ of `phiSubstepVec`. -/
@[simp, grind =]
theorem phiSubstepVec_succ (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E) (t : ℝ) (y : E) (j : ℕ) :
    phiSubstepVec A v t y (j + 1) =
      A (phiSubstepVec A v t y j) +
        ∑ l : Fin (p + 1),
          if j + 1 ≤ (l : ℕ) then
            (t ^ ((l : ℕ) - (j + 1)) / (((l : ℕ) - (j + 1)).factorial : ℝ)) • v l
          else 0 := rfl

/-- Zero-skipping variant of `phiSubstepVec` avoiding evaluation of $A w_j$ whenever $w_j = 0$. -/
noncomputable def phiSubstepVecSkipZero (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (t : ℝ) (y : E) : ℕ → E
  | 0 => y
  | j + 1 => by
      classical
      let prev := phiSubstepVecSkipZero A v t y j
      let c := ∑ l : Fin (p + 1),
        if j + 1 ≤ (l : ℕ) then
          (t ^ ((l : ℕ) - (j + 1)) / (((l : ℕ) - (j + 1)).factorial : ℝ)) • v l
        else 0
      exact if prev = 0 then c else A prev + c

/-- Base case $j = 0$ of `phiSubstepVecSkipZero`: $w_0 = y$. -/
@[simp, grind =]
theorem phiSubstepVecSkipZero_zero (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E) (t : ℝ) (y : E) :
    phiSubstepVecSkipZero A v t y 0 = y := rfl

/-- Zero-branch evaluation of `phiSubstepVecSkipZero` when the previous iterate vanishes. -/
theorem phiSubstepVecSkipZero_succ_of_eq_zero (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (t : ℝ) (y : E) {j : ℕ} (h : phiSubstepVecSkipZero A v t y j = 0) :
    phiSubstepVecSkipZero A v t y (j + 1) =
      ∑ l : Fin (p + 1),
        if j + 1 ≤ (l : ℕ) then
          (t ^ ((l : ℕ) - (j + 1)) / (((l : ℕ) - (j + 1)).factorial : ℝ)) • v l
        else 0 := by
  simp only [phiSubstepVecSkipZero, h, ↓reduceIte]

/-- Nonzero-branch evaluation of `phiSubstepVecSkipZero` when the previous iterate is nonzero. -/
theorem phiSubstepVecSkipZero_succ_of_ne_zero (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (t : ℝ) (y : E) {j : ℕ} (h : phiSubstepVecSkipZero A v t y j ≠ 0) :
    phiSubstepVecSkipZero A v t y (j + 1) =
      A (phiSubstepVecSkipZero A v t y j) +
        ∑ l : Fin (p + 1),
          if j + 1 ≤ (l : ℕ) then
            (t ^ ((l : ℕ) - (j + 1)) / (((l : ℕ) - (j + 1)).factorial : ℝ)) • v l
          else 0 := by
  simp only [phiSubstepVecSkipZero, h, ↓reduceIte]

/-- Exact equivalence of the zero-skipping auxiliary vectors with `phiSubstepVec`. -/
theorem phiSubstepVecSkipZero_eq_phiSubstepVec (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (t : ℝ) (y : E) (j : ℕ) :
    phiSubstepVecSkipZero A v t y j = phiSubstepVec A v t y j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : phiSubstepVecSkipZero A v t y j = 0
    · rw [phiSubstepVecSkipZero_succ_of_eq_zero A v t y h, phiSubstepVec_succ, ← ih, h,
        map_zero, zero_add]
    · rw [phiSubstepVecSkipZero_succ_of_ne_zero A v t y h, phiSubstepVec_succ, ih]

/-- One-step Niesen–Wright substep update map advancing state $y$ from time $t$ by step $\tau$
using a single $\varphi_p(\tau A)$ evaluation. -/
noncomputable def phiSubstepUpdate (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (t τ : ℝ) (y : E) : E :=
  (τ ^ p) • phiSeries p (τ • A) (phiSubstepVec A v t y p) +
    ∑ j ∈ Finset.range p, (τ ^ j / (j.factorial : ℝ)) • phiSubstepVec A v t y j

/-- Definitional unfolding of `phiSubstepUpdate`. -/
theorem phiSubstepUpdate_def (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (t τ : ℝ) (y : E) :
    phiSubstepUpdate A v t τ y =
      (τ ^ p) • phiSeries p (τ • A) (phiSubstepVec A v t y p) +
        ∑ j ∈ Finset.range p, (τ ^ j / (j.factorial : ℝ)) • phiSubstepVec A v t y j := rfl

/-- At zero step size $\tau = 0$, the Niesen–Wright substep update equals the input state $y$. -/
@[simp, grind =]
theorem phiSubstepUpdate_zero_step (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (t : ℝ) (y : E) : phiSubstepUpdate A v t 0 y = y := by
  rw [phiSubstepUpdate_def]
  cases p with
  | zero => simp
  | succ m =>
    rw [zero_pow (Nat.succ_ne_zero m), zero_smul, zero_add, Finset.sum_range_succ']
    simp [zero_pow (Nat.succ_ne_zero _)]

/-- Iterated Niesen–Wright substepping trajectory along an arbitrary sequence of step sizes
$\tau : \mathbb{N} \to \mathbb{R}$ starting at time $t_0$ and state $y_0$. -/
noncomputable def phiSubstepIter (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (τ : ℕ → ℝ) (t₀ : ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | k + 1 =>
      phiSubstepUpdate A v (t₀ + ∑ i ∈ Finset.range k, τ i) (τ k)
        (phiSubstepIter A v τ t₀ y₀ k)

/-- Base step $k = 0$ of `phiSubstepIter` equals the initial state $y_0$. -/
@[simp, grind =]
theorem phiSubstepIter_zero (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (τ : ℕ → ℝ) (t₀ : ℝ) (y₀ : E) :
    phiSubstepIter A v τ t₀ y₀ 0 = y₀ := rfl

/-- Recursive step $k + 1$ of `phiSubstepIter`. -/
@[simp, grind =]
theorem phiSubstepIter_succ (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (τ : ℕ → ℝ) (t₀ : ℝ) (y₀ : E) (k : ℕ) :
    phiSubstepIter A v τ t₀ y₀ (k + 1) =
      phiSubstepUpdate A v (t₀ + ∑ i ∈ Finset.range k, τ i) (τ k)
        (phiSubstepIter A v τ t₀ y₀ k) := rfl

/-- Positive separation witness on any nontrivial real normed space: there exist $A$, $N$, and a
non-constant trajectory $u$ satisfying `IsSemilinearBanachODESolution A N u`. -/
theorem exists_isSemilinearBanachODESolution [Nontrivial E] :
    ∃ (A : E →L[ℝ] E) (N : ℝ → E → E) (u : ℝ → E),
      u 1 ≠ u 0 ∧ IsSemilinearBanachODESolution A N u := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨0, fun _ _ ↦ x, fun t ↦ t • x, by simpa using hx, fun t ↦ ?_⟩
  simpa using (hasDerivAt_id t).smul_const x

/-- Negative separation witness on any nontrivial real normed space: there exist $A$, $N$, and a
continuous curve $u$ failing `IsSemilinearBanachODESolution A N u`. -/
theorem exists_not_isSemilinearBanachODESolution [Nontrivial E] :
    ∃ (A : E →L[ℝ] E) (N : ℝ → E → E) (u : ℝ → E),
      Continuous u ∧ ¬ IsSemilinearBanachODESolution A N u := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨0, fun _ _ ↦ x, fun _ ↦ 0, continuous_const, fun h ↦ ?_⟩
  have h0 := h 0
  simp only [zero_apply, zero_add] at h0
  exact hx (h0.unique (hasDerivAt_const (0 : ℝ) (0 : E)))

/-- Non-constancy witness for `phiCombTraj` on any nontrivial real normed space: for every
$p \ge 1$, there exist $A$ and $v$ such that `phiCombTraj A v 1 ≠ phiCombTraj A v 0`. -/
theorem exists_phiCombTraj_nonconst [Nontrivial E] {p : ℕ} (hp : 1 ≤ p) :
    ∃ (A : E →L[ℝ] E) (v : Fin (p + 1) → E), phiCombTraj A v 1 ≠ phiCombTraj A v 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let v : Fin (p + 1) → E := fun l ↦ if (l : ℕ) = 1 then x else 0
  refine ⟨0, v, ?_⟩
  have hv0 : phiCombTraj (0 : E →L[ℝ] E) v 0 = 0 := by
    rw [phiCombTraj_zero]; simp [v]
  have hv1 : phiCombTraj (0 : E →L[ℝ] E) v 1 = x := by
    rw [phiCombTraj_def]
    have h1 : (⟨1, by omega⟩ : Fin (p + 1)) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp [v]
    · intro l _ hl
      have hne : (l : ℕ) ≠ 1 := fun h ↦ hl (Fin.ext h)
      simp [v, hne]
    · intro h; exact absurd h1 h
  rw [hv0, hv1]
  exact hx

private theorem continuous_polyForcing {p : ℕ} (v : Fin (p + 1) → E) :
    Continuous fun s : ℝ ↦
      ∑ j : Fin p, (s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • v j.succ :=
  continuous_finsetSum _ fun j _ ↦ ((continuous_pow (j : ℕ)).div_const _).smul continuous_const

private theorem pow_add_div_factorial_eq_sum_fin {p : ℕ} (k : Fin p) (t s : ℝ) :
    (t + s) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) =
      ∑ j : Fin p,
        if (j : ℕ) ≤ (k : ℕ) then
          (s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) *
            (t ^ ((k : ℕ) - (j : ℕ)) / (((k : ℕ) - (j : ℕ)).factorial : ℝ))
        else 0 := by
  have hbinom : (s + t) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) =
      ∑ j ∈ Finset.range ((k : ℕ) + 1),
        (s ^ j / (j.factorial : ℝ)) *
          (t ^ ((k : ℕ) - j) / (((k : ℕ) - j).factorial : ℝ)) := by
    rw [add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ (k : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hchoose : (((k : ℕ).choose j : ℝ)) * (j.factorial : ℝ) *
        (((k : ℕ) - j).factorial : ℝ) = ((k : ℕ).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hkf : ((k : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k : ℕ).factorial_ne_zero
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hkjf : (((k : ℕ) - j).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((k : ℕ) - j).factorial_ne_zero
    field_simp
    rw [← hchoose]
    ring
  rw [add_comm t s, hbinom, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j hj ↦ ⟨j, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      k.isLt⟩) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩
  · intro _ _ _ _ h
    exact congrArg Fin.val h
  · intro b hb
    have hbk : (b : ℕ) ≤ (k : ℕ) := (Finset.mem_filter.mp hb).2
    exact ⟨b, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hbk), Fin.ext rfl⟩
  · intro _ _; rfl

private theorem polyForcing_shift_eq (p : ℕ) (v : Fin (p + 1) → E) (t s : ℝ) :
    ∑ k : Fin p, ((t + s) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • v k.succ =
      ∑ j : Fin p, (s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) •
        (∑ l : Fin (p + 1),
          if (j : ℕ) + 1 ≤ (l : ℕ) then
            (t ^ ((l : ℕ) - ((j : ℕ) + 1)) / (((l : ℕ) - ((j : ℕ) + 1)).factorial : ℝ)) • v l
          else 0) := by
  have hinner (j : Fin p) :
      (∑ l : Fin (p + 1),
        if (j : ℕ) + 1 ≤ (l : ℕ) then
          (t ^ ((l : ℕ) - ((j : ℕ) + 1)) / (((l : ℕ) - ((j : ℕ) + 1)).factorial : ℝ)) • v l
        else 0) =
      ∑ k : Fin p,
        if (j : ℕ) ≤ (k : ℕ) then
          (t ^ ((k : ℕ) - (j : ℕ)) / (((k : ℕ) - (j : ℕ)).factorial : ℝ)) • v k.succ
        else 0 := by
    rw [Fin.sum_univ_succ]
    have h0 : ¬ ((j : ℕ) + 1 ≤ 0) := by omega
    simp only [Fin.val_zero, h0, ↓reduceIte, zero_add, Fin.val_succ,
      Nat.add_le_add_iff_right, Nat.add_sub_add_right]
  simp_rw [hinner, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_add_div_factorial_eq_sum_fin k t s, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [smul_smul]

end NormedOperator

/-! ### Banach-Space Bounded-Operator Duhamel Calculus and Niesen–Wright Substepping -/

section BanachOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Bounded-norm estimate for $\varphi_k(A)$ on any bounded linear operator $A \in \mathcal{L}(E)$:
$\|\varphi_k(A)\| \le \frac{e^{\|A\|}}{k!}$. -/
theorem norm_phiSeries_le_exp_norm_div_factorial (A : E →L[ℝ] E) (k : ℕ) :
    ‖phiSeries k A‖ ≤ Real.exp ‖A‖ / (k.factorial : ℝ) := by
  have hexp : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖NormedSpace.exp (s • A)‖ ≤ 1 * Real.exp (‖A‖ * s) := fun s hs ↦ by
    rw [one_mul]
    simpa only [Real.norm_of_nonneg hs.1] using
      TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le A s
  simpa only [one_smul, one_mul, max_eq_left (norm_nonneg A), mul_one] using
    norm_phiSeries_smul_le_of_norm_exp_le zero_le_one zero_le_one hexp k

/-- Invertibility-free left operator recurrence applied to a vector:
$A \varphi_{k+1}(A) v = \varphi_k(A) v - \frac{1}{k!} v$. -/
theorem apply_phiSeries_succ (A : E →L[ℝ] E) (k : ℕ) (v : E) :
    A (phiSeries (k + 1) A v) = phiSeries k A v - (k.factorial : ℝ)⁻¹ • v := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have hmul := mul_phiSeries_succ k A
  rw [← inv_natCast_smul_eq ℝ ℚ k.factorial (1 : E →L[ℝ] E)] at hmul
  simpa only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self] using
    congrArg (fun T : E →L[ℝ] E ↦ T v) hmul

/-- Scaled left operator recurrence applied to a vector:
$h A \varphi_{k+1}(h A) v = \varphi_k(h A) v - \frac{1}{k!} v$. -/
theorem smul_apply_phiSeries_succ (A : E →L[ℝ] E) (k : ℕ) (h : ℝ) (v : E) :
    h • A (phiSeries (k + 1) (h • A) v) = phiSeries k (h • A) v - (k.factorial : ℝ)⁻¹ • v := by
  simpa only [smul_apply] using apply_phiSeries_succ (h • A) k v

/-- Scaled right operator recurrence applied to a vector:
$\varphi_{k+1}(h A)(h A v) = \varphi_k(h A) v - \frac{1}{k!} v$. -/
theorem phiSeries_succ_apply_smul (A : E →L[ℝ] E) (k : ℕ) (h : ℝ) (v : E) :
    phiSeries (k + 1) (h • A) (h • A v) = phiSeries k (h • A) v - (k.factorial : ℝ)⁻¹ • v := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have hmul := phiSeries_succ_mul k (h • A)
  rw [← inv_natCast_smul_eq ℝ ℚ k.factorial (1 : E →L[ℝ] E)] at hmul
  simpa only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self] using
    congrArg (fun T : E →L[ℝ] E ↦ T v) hmul

/-- Semigroup group law for the operator exponential on `E →L[ℝ] E`:
$\exp(s A) \exp(t A) = \exp((s + t) A)$. -/
theorem exp_smul_add_exp_smul (A : E →L[ℝ] E) (s t : ℝ) :
    NormedSpace.exp (s • A) * NormedSpace.exp (t • A) = NormedSpace.exp ((s + t) • A) :=
  (NormedSpace.exp_add_smul A s t).symm

/-- Product-rule derivative of the operator exponential applied to a differentiable Banach-valued
curve: $\frac{d}{ds}\bigl(\exp(s A) g(s)\bigr)\big|_{s=t} = A(\exp(t A) g(t)) + \exp(t A) g'(t)$. -/
theorem hasDerivAt_exp_smul_apply (A : E →L[ℝ] E) {g : ℝ → E} {g' : E} {t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) (g s))
      (A (NormedSpace.exp (t • A) (g t)) + NormedSpace.exp (t • A) g') t := by
  simpa only [mul_apply_eq_comp] using (hasDerivAt_exp_smul_const' A t).clm_apply hg

private theorem hasDerivAt_exp_neg_smul_apply (A : E →L[ℝ] E) {g : ℝ → E} {g' : E} {t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) (g s))
      (NormedSpace.exp ((-t) • A) (g' - A (g t))) t := by
  have heq : (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) (g s)) =
      fun s : ℝ ↦ NormedSpace.exp (s • (-A)) (g s) := by
    ext s; rw [neg_smul, smul_neg]
  rw [heq]
  refine (hasDerivAt_exp_smul_apply (-A) hg).congr_deriv ?_
  have hcomm : (-A) * NormedSpace.exp (t • (-A)) = NormedSpace.exp (t • (-A)) * (-A) :=
    ((Commute.refl (-A)).smul_right t).exp_right
  have hcomm_apply : (-A) (NormedSpace.exp (t • (-A)) (g t)) =
      NormedSpace.exp (t • (-A)) ((-A) (g t)) := by
    simpa only [mul_apply_eq_comp] using congrArg (fun T : E →L[ℝ] E ↦ T (g t)) hcomm
  rw [hcomm_apply, smul_neg, ← neg_smul, neg_apply, map_sub, map_neg]
  abel

private theorem continuous_exp_smul_apply (A : E →L[ℝ] E) {g : ℝ → E} (hg : Continuous g) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) (g s) :=
  (differentiable_exp_smul_const ℝ A).continuous.clm_apply hg

private theorem hasDerivAt_duhamel_of_continuous (A : E →L[ℝ] E) {g u : ℝ → E}
    (hg : Continuous g) {u₀ : E}
    (hu : ∀ r : ℝ, u r = NormedSpace.exp (r • A) u₀ +
      ∫ s in (0 : ℝ)..r, NormedSpace.exp ((r - s) • A) (g s)) (t : ℝ) :
    HasDerivAt u (A (u t) + g t) t := by
  let f : ℝ → E := fun s ↦ NormedSpace.exp ((-s) • A) (g s)
  have hf_cont : Continuous f := by
    simpa only [f, neg_smul, ← smul_neg] using continuous_exp_smul_apply (-A) hg
  let G : ℝ → E := fun r ↦ u₀ + ∫ s in (0 : ℝ)..r, f s
  have hG_deriv : HasDerivAt G (f t) t := by
    simpa only [G] using (intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt).const_add u₀
  have hu_eq : u = fun r : ℝ ↦ NormedSpace.exp (r • A) (G r) := by
    ext r
    rw [hu r]
    dsimp only [G]
    rw [map_add, ← (NormedSpace.exp (r • A)).intervalIntegral_comp_comm
      (hf_cont.intervalIntegrable 0 r)]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [f]
    rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]
  rw [hu_eq]
  refine (hasDerivAt_exp_smul_apply A hG_deriv).congr_deriv ?_
  dsimp only [f]
  rw [← congr_fun hu_eq t, ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel,
    zero_smul, NormedSpace.exp_zero, one_apply_eq_self]

/-- Full `iff` Duhamel variation-of-constants characterization on a real Banach space: when
$s \mapsto N(s, u(s))$ is continuous on $\mathbb{R}$, $u$ solves $u'(t) = A u(t) + N(t, u(t))$
everywhere iff $u$ is continuous and satisfies
$u(t + \tau) = \exp(\tau A) u(t) + \int_0^\tau \exp((\tau - s) A) N(t + s, u(t + s))\,ds$ for all
$t, \tau \in \mathbb{R}$. -/
theorem isSemilinearBanachODESolution_iff_duhamel {A : E →L[ℝ] E} {N : ℝ → E → E} {u : ℝ → E}
    (hN : Continuous fun s ↦ N s (u s)) :
    IsSemilinearBanachODESolution A N u ↔
      (Continuous u ∧ ∀ t τ : ℝ,
        u (t + τ) = NormedSpace.exp (τ • A) (u t) +
          ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) (N (t + s) (u (t + s)))) := by
  constructor
  · intro hu
    refine ⟨hu.continuous, fun t τ ↦ ?_⟩
    let F : ℝ → E := fun s ↦ NormedSpace.exp ((-s) • A) (u (t + s))
    let f : ℝ → E := fun s ↦ NormedSpace.exp ((-s) • A) (N (t + s) (u (t + s)))
    have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt F (f s) s := fun s _ ↦ by
      refine (hasDerivAt_exp_neg_smul_apply A
        ((hu (t + s)).comp_const_add t s)).congr_deriv ?_
      simp [f]
    have hf_cont : Continuous f := by
      have hg : Continuous fun s : ℝ ↦ N (t + s) (u (t + s)) :=
        hN.comp (continuous_const.add continuous_id)
      simpa only [f, neg_smul, ← smul_neg] using continuous_exp_smul_apply (-A) hg
    have hf_int : IntervalIntegrable f volume 0 τ := hf_cont.intervalIntegrable 0 τ
    have hmul := congrArg (fun x : E ↦ NormedSpace.exp (τ • A) x)
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hf_int)
    rw [← (NormedSpace.exp (τ • A)).intervalIntegral_comp_comm hf_int, map_sub] at hmul
    have hFτ : NormedSpace.exp (τ • A) (F τ) = u (t + τ) := by
      dsimp only [F]
      rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
        NormedSpace.exp_zero, one_apply_eq_self]
    have hint_eq : ∫ s in (0 : ℝ)..τ, NormedSpace.exp (τ • A) (f s) =
        ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) (N (t + s) (u (t + s))) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [f]
        rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]
    rw [show F 0 = u t by simp [F], hFτ, hint_eq] at hmul
    exact eq_add_of_sub_eq' hmul.symm
  · rintro ⟨_, hduh⟩ t
    exact hasDerivAt_duhamel_of_continuous A hN (fun r ↦ by simpa only [zero_add] using hduh 0 r) t

/-- Forward Banach-space Duhamel variation-of-constants identity for inhomogeneous linear ODEs
$u'(t) = A u(t) + g(t)$ with continuous forcing $g : \mathbb{R} \to E$. -/
theorem duhamel_eq_of_hasDerivAt {A : E →L[ℝ] E} {g u : ℝ → E} (hg : Continuous g)
    (hu : ∀ t : ℝ, HasDerivAt u (A (u t) + g t) t) (t τ : ℝ) :
    u (t + τ) = NormedSpace.exp (τ • A) (u t) +
      ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) (g (t + s)) :=
  ((isSemilinearBanachODESolution_iff_duhamel (N := fun s _ ↦ g s) hg).mp hu).2 t τ

/-- Uniqueness of global classical solutions to the inhomogeneous linear Banach-space ODE
$u'(t) = A u(t) + g(t)$ with continuous forcing $g : \mathbb{R} \to E$. -/
theorem eq_of_hasDerivAt_linear_forcing {A : E →L[ℝ] E} {g u₁ u₂ : ℝ → E} (hg : Continuous g)
    (hu₁ : ∀ t : ℝ, HasDerivAt u₁ (A (u₁ t) + g t) t)
    (hu₂ : ∀ t : ℝ, HasDerivAt u₂ (A (u₂ t) + g t) t) {t₀ : ℝ} (h0 : u₁ t₀ = u₂ t₀) :
    u₁ = u₂ := by
  ext t
  have h1 := duhamel_eq_of_hasDerivAt hg hu₁ t₀ (t - t₀)
  have h2 := duhamel_eq_of_hasDerivAt hg hu₂ t₀ (t - t₀)
  rw [add_sub_cancel] at h1 h2
  rw [h1, h2, h0]

/-- Swapped-variable vector Bochner integral representation of $\varphi_{j+1}(A) v$:
$\varphi_{j+1}(A) v = \int_0^1 \frac{(1 - \theta)^j}{j!} \exp(\theta A) v\,d\theta$. -/
theorem phiSeries_succ_apply_eq_integral_sub (A : E →L[ℝ] E) (j : ℕ) (v : E) :
    phiSeries (j + 1) A v =
      ∫ θ in (0 : ℝ)..1, ((1 - θ) ^ j / (j.factorial : ℝ)) • NormedSpace.exp (θ • A) v := by
  rw [phiSeries_succ_apply_eq_integral]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ (θ ^ j / (j.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • A) v)
    (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
  exact hsub.symm

/-- Exact Banach-space Duhamel integral response to monomial forcing $s \mapsto \frac{s^j}{j!} v$:
$\int_0^\tau \exp((\tau - s) A)\left(\frac{s^j}{j!} v\right)\,ds =
\tau^{j+1} \varphi_{j+1}(\tau A) v$. -/
theorem banach_duhamelMonomialIntegral_eq (A : E →L[ℝ] E) (j : ℕ) (τ : ℝ) (v : E) :
    ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) ((s ^ j / (j.factorial : ℝ)) • v) =
      (τ ^ (j + 1)) • phiSeries (j + 1) (τ • A) v := by
  by_cases hτ : τ = 0
  · subst hτ; simp [zero_pow (Nat.succ_ne_zero j)]
  · have hcomp := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A) ((s ^ j / (j.factorial : ℝ)) • v))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := τ) hτ
    simp only [mul_zero, mul_one] at hcomp
    have hsubst : ∫ s in (0 : ℝ)..τ,
          NormedSpace.exp ((τ - s) • A) ((s ^ j / (j.factorial : ℝ)) • v) =
        τ • ∫ θ in (0 : ℝ)..1,
          NormedSpace.exp ((τ - τ * θ) • A) (((τ * θ) ^ j / (j.factorial : ℝ)) • v) := by
      rw [hcomp, smul_inv_smul₀ hτ]
    rw [hsubst, phiSeries_succ_apply_eq_integral, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [map_smul, smul_smul, smul_smul]
    congr 1
    · rw [mul_pow, pow_succ']; ring
    · rw [show τ - τ * θ = (1 - θ) * τ by ring, mul_smul]

/-- Exact Banach-space Duhamel integral response to polynomial-in-time forcing
$s \mapsto \sum_{j=0}^{m-1} \frac{s^j}{j!} c_j$:
$\int_0^\tau \exp((\tau - s) A)\left(\sum_{j=0}^{m-1} \frac{s^j}{j!} c_j\right)\,ds =
\sum_{j=0}^{m-1} \tau^{j+1} \varphi_{j+1}(\tau A) c_j$. -/
theorem banach_duhamelPolyForcing_eq (A : E →L[ℝ] E) (m : ℕ) (τ : ℝ) (c : Fin m → E) :
    ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A)
        (∑ j : Fin m, (s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • c j) =
      ∑ j : Fin m, (τ ^ ((j : ℕ) + 1)) • phiSeries ((j : ℕ) + 1) (τ • A) (c j) := by
  have hrew : (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A)
        (∑ j : Fin m, (s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • c j)) =
      fun s : ℝ ↦ ∑ j : Fin m,
        NormedSpace.exp ((τ - s) • A) ((s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • c j) := by
    ext s; exact map_sum _ _ _
  rw [hrew, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ banach_duhamelMonomialIntegral_eq A j τ (c j)
  · intro j _
    exact (((differentiable_exp_smul_const ℝ A).continuous.comp
      (continuous_const.sub continuous_id)).clm_apply
      (((continuous_pow (j : ℕ)).div_const _).smul continuous_const)).intervalIntegrable 0 τ

/-- Duhamel integral representation of `phiCombTraj`:
$y(t) = \exp(t A) v_0 + \int_0^t \exp((t - s) A)
\left(\sum_{j=0}^{p-1} \frac{s^j}{j!} v_{j+1}\right) ds$. -/
theorem phiCombTraj_eq_duhamel (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E) (t : ℝ) :
    phiCombTraj A v t = NormedSpace.exp (t • A) (v 0) +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A)
        (∑ j : Fin p, (s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • v j.succ) := by
  rw [phiCombTraj_def, Fin.sum_univ_succ, banach_duhamelPolyForcing_eq]
  simp

/-- Niesen–Wright polynomial-forcing ODE theorem: `phiCombTraj A v` satisfies
$y'(t) = A y(t) + \sum_{j=0}^{p-1} \frac{t^j}{j!} v_{j+1}$ for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_phiCombTraj (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E) (t : ℝ) :
    HasDerivAt (phiCombTraj A v)
      (A (phiCombTraj A v t) +
        ∑ j : Fin p, (t ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • v j.succ) t :=
  hasDerivAt_duhamel_of_continuous A (continuous_polyForcing v) (phiCombTraj_eq_duhamel A v) t

/-- Uniqueness of the Niesen–Wright polynomial-forcing trajectory: any curve $y : \mathbb{R} \to E$
with $y(0) = v_0$ and $y'(t) = A y(t) + \sum_{j=0}^{p-1} \frac{t^j}{j!} v_{j+1}$ equals
`phiCombTraj A v`. -/
theorem eq_phiCombTraj_of_hasDerivAt (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E) {y : ℝ → E}
    (hy0 : y 0 = v 0)
    (hyd : ∀ t : ℝ, HasDerivAt y
      (A (y t) + ∑ j : Fin p, (t ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • v j.succ) t) :
    y = phiCombTraj A v :=
  eq_of_hasDerivAt_linear_forcing (continuous_polyForcing v) hyd (hasDerivAt_phiCombTraj A v)
    (hy0.trans (phiCombTraj_zero A v).symm)

private theorem phiSubstep_reduction (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (t τ : ℝ) (y : E) (k : ℕ) :
    NormedSpace.exp (τ • A) y +
        ∑ j ∈ Finset.range k,
          (τ ^ (j + 1)) • phiSeries (j + 1) (τ • A)
            (∑ l : Fin (p + 1),
              if j + 1 ≤ (l : ℕ) then
                (t ^ ((l : ℕ) - (j + 1)) / (((l : ℕ) - (j + 1)).factorial : ℝ)) • v l
              else 0) =
      (τ ^ k) • phiSeries k (τ • A) (phiSubstepVec A v t y k) +
        ∑ j ∈ Finset.range k, (τ ^ j / (j.factorial : ℝ)) • phiSubstepVec A v t y j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ]
    have hrec : (τ ^ k) • phiSeries k (τ • A) (phiSubstepVec A v t y k) =
        (τ ^ k / (k.factorial : ℝ)) • phiSubstepVec A v t y k +
          (τ ^ (k + 1)) • phiSeries (k + 1) (τ • A) (A (phiSubstepVec A v t y k)) := by
      have h1 := phiSeries_succ_apply_smul A k τ (phiSubstepVec A v t y k)
      have h2 : phiSeries k (τ • A) (phiSubstepVec A v t y k) =
          (k.factorial : ℝ)⁻¹ • phiSubstepVec A v t y k +
            τ • phiSeries (k + 1) (τ • A) (A (phiSubstepVec A v t y k)) := by
        rw [map_smul] at h1
        exact eq_add_of_sub_eq' h1.symm
      rw [h2, smul_add, smul_smul, smul_smul, div_eq_mul_inv, pow_succ]
    rw [phiSubstepVec_succ, map_add, smul_add, hrec]
    abel

/-- Niesen–Wright single-$\varphi_p$ substep propagation theorem: advancing the
$\varphi$-combination trajectory from $t$ to $t + \tau$ reduces to a single evaluation of
$\varphi_p(\tau A)$ on $w_p$ plus a Taylor sum of length $p$ over $w_0, \dots, w_{p-1}$. -/
theorem phiCombTraj_add_eq_substep (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E) (t τ : ℝ) :
    phiCombTraj A v (t + τ) =
      (τ ^ p) • phiSeries p (τ • A) (phiSubstepVec A v t (phiCombTraj A v t) p) +
        ∑ j ∈ Finset.range p,
          (τ ^ j / (j.factorial : ℝ)) • phiSubstepVec A v t (phiCombTraj A v t) j := by
  have hduh := duhamel_eq_of_hasDerivAt (continuous_polyForcing v)
    (hasDerivAt_phiCombTraj A v) t τ
  have hshift : (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A)
        (∑ k : Fin p, ((t + s) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • v k.succ)) =
      fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A)
        (∑ j : Fin p, (s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) •
          (∑ l : Fin (p + 1),
            if (j : ℕ) + 1 ≤ (l : ℕ) then
              (t ^ ((l : ℕ) - ((j : ℕ) + 1)) / (((l : ℕ) - ((j : ℕ) + 1)).factorial : ℝ)) • v l
            else 0)) := by
    ext s; rw [polyForcing_shift_eq]
  rw [hduh, hshift, banach_duhamelPolyForcing_eq,
    ← phiSubstep_reduction A v t τ (phiCombTraj A v t) p]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j ↦ (τ ^ (j + 1)) • phiSeries (j + 1) (τ • A)
    (∑ l : Fin (p + 1),
      if j + 1 ≤ (l : ℕ) then
        (t ^ ((l : ℕ) - (j + 1)) / (((l : ℕ) - (j + 1)).factorial : ℝ)) • v l
      else 0)) p

/-- Exact propagation of `phiCombTraj` under `phiSubstepUpdate`. -/
theorem phiSubstepUpdate_phiCombTraj (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E) (t τ : ℝ) :
    phiSubstepUpdate A v t τ (phiCombTraj A v t) = phiCombTraj A v (t + τ) :=
  (phiCombTraj_add_eq_substep A v t τ).symm

/-- Exactness of iterated Niesen–Wright substepping from an arbitrary initial time $t_0$:
the $k$-th iterate agrees identically with `phiCombTraj` at $t_0 + \sum_{i=0}^{k-1} \tau_i$. -/
theorem phiSubstepIter_eq_phiCombTraj (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (τ : ℕ → ℝ) (t₀ : ℝ) (k : ℕ) :
    phiSubstepIter A v τ t₀ (phiCombTraj A v t₀) k =
      phiCombTraj A v (t₀ + ∑ i ∈ Finset.range k, τ i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [phiSubstepIter_succ, ih, phiSubstepUpdate_phiCombTraj, Finset.sum_range_succ, add_assoc]

/-- Iterated partition propagation theorem: advancing from $t_0 = 0$ and $y_0 = v_0$ along any
partition of substeps $\tau_0, \dots, \tau_{K-1}$ with $\sum_{i=0}^{K-1} \tau_i = T$ reproduces
`phiCombTraj A v T` exactly. -/
theorem phiSubstepIter_partition_eq (A : E →L[ℝ] E) {p : ℕ} (v : Fin (p + 1) → E)
    (τ : ℕ → ℝ) {K : ℕ} {T : ℝ} (hsum : ∑ i ∈ Finset.range K, τ i = T) :
    phiSubstepIter A v τ 0 (v 0) K = phiCombTraj A v T := by
  rw [← phiCombTraj_zero A v, phiSubstepIter_eq_phiCombTraj, zero_add, hsum]

end BanachOperator

/-! ### Upper-Limit Sharpness Witness -/

/-- Sharpness witness for the upper summation limit $p - 1$ in Niesen–Wright substepping: for
every $p \ge 2$ and $i \ge 2$, truncating the Taylor sum in `phiCombTraj_add_eq_substep` to
$\sum_{j=0}^{p - i - 1}$ fails on the $1$-dimensional Banach space $\mathbb{R}$. -/
theorem exists_phiSubstep_truncation_ne {p i : ℕ} (hp : 2 ≤ p) (hi : 2 ≤ i) :
    ∃ (A : ℝ →L[ℝ] ℝ) (v : Fin (p + 1) → ℝ) (t τ : ℝ),
      phiCombTraj A v (t + τ) ≠
        (τ ^ p) • phiSeries p (τ • A) (phiSubstepVec A v t (phiCombTraj A v t) p) +
          ∑ j ∈ Finset.range (p - i),
            (τ ^ j / (j.factorial : ℝ)) • phiSubstepVec A v t (phiCombTraj A v t) j := by
  let v : Fin (p + 1) → ℝ := fun l ↦ if (l : ℕ) = p - 1 then 1 else 0
  refine ⟨0, v, 0, 1, ?_⟩
  have hy0 : phiCombTraj (0 : ℝ →L[ℝ] ℝ) v 0 = 0 := by
    rw [phiCombTraj_zero]
    have hne : (0 : ℕ) ≠ p - 1 := by omega
    simp [v, hne]
  have hw (j : ℕ) :
      phiSubstepVec (0 : ℝ →L[ℝ] ℝ) v 0 0 j = if j = p - 1 then 1 else 0 := by
    cases j with
    | zero =>
      have hne : (0 : ℕ) ≠ p - 1 := by omega
      simp [hne]
    | succ m =>
      rw [phiSubstepVec_succ, zero_apply, zero_add]
      by_cases hm : m + 1 = p - 1
      · rw [ite_eq_left hm, Finset.sum_eq_single ⟨p - 1, by omega⟩]
        · simp [hm, v]
        · intro l _ hl
          have hne : (l : ℕ) ≠ p - 1 := fun h ↦ hl (Fin.ext h)
          simp [v, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hm]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hl : (l : ℕ) = p - 1
        · by_cases hle : m + 1 ≤ (l : ℕ)
          · have hsub : (l : ℕ) - (m + 1) ≠ 0 := by omega
            simp [hle, zero_pow hsub]
          · simp [hle]
        · simp [v, hl]
  have hlhs : phiCombTraj (0 : ℝ →L[ℝ] ℝ) v (0 + 1) = (((p - 1).factorial : ℝ))⁻¹ := by
    rw [zero_add, phiCombTraj_def, Finset.sum_eq_single ⟨p - 1, by omega⟩]
    · simp [v]
    · intro l _ hl
      have hne : (l : ℕ) ≠ p - 1 := fun h ↦ hl (Fin.ext h)
      simp [v, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hwp : phiSubstepVec (0 : ℝ →L[ℝ] ℝ) v 0 0 p = 0 := by
    rw [hw p, ite_eq_right (by omega)]
  have hsum_zero : ∑ j ∈ Finset.range (p - i),
      ((1 : ℝ) ^ j / (j.factorial : ℝ)) • phiSubstepVec (0 : ℝ →L[ℝ] ℝ) v 0 0 j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hlt : j < p - i := Finset.mem_range.mp hj
    rw [hw j, ite_eq_right (by omega), smul_zero]
  rw [hy0, hlhs, hwp, map_zero, smul_zero, zero_add, hsum_zero]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (p - 1).factorial_ne_zero)

end NumericalAnalysis
