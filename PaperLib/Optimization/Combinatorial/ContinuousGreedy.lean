module

public import PaperLib.Optimization.Combinatorial.GreedyApproximation
public import PaperLib.Optimization.Combinatorial.PipageRounding
public import PaperLib.Optimization.Combinatorial.MultilinearCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Discrete-Time Continuous Greedy Algorithm and Piecewise-Linear ODE Trajectory

This module formalizes the discrete-time Euler discretization of the continuous greedy algorithm
for maximizing a polymatroid rank function over a finite feasible family, establishes its
`(1 - 1/e) - O(r^2 M / T)` approximation guarantee and pipage-rounding corollary, and constructs
the explicit piecewise-linear trajectory inhabiting the continuous-time greedy differential
inclusion:

* **Discrete-time continuous greedy step and Euler sequence**:
  `Optimization.continuousGreedyBestSet`, `Optimization.continuousGreedyEulerStep`,
  `Optimization.continuousGreedyEulerSeq`, `Optimization.continuousGreedyEulerVec`, hypercube
  containment (`continuousGreedyEulerSeq_mem_box`, `continuousGreedyEulerVec_mem_box`),
  monotonicity (`continuousGreedyEulerSeq_mono`), and cardinality-budget feasibility
  (`sum_continuousGreedyEulerSeq_le`, `sum_continuousGreedyEulerVec_le`).
* **Second-derivative bound and single-step Taylor increment**: Fréchet differentiability of first
  partial derivatives (`Optimization.hasFDerivAt_multilinearPartialDeriv`), directional
  derivatives along subset indicators, the singleton lower bound
  `IsPolymatroidFn.neg_singleton_le_multilinearSecondPartialDeriv`, and the quadratic-error
  single-step lower bound `IsPolymatroidFn.multilinearExtension_add_indicator_ge`.
* **Discrete-time `(1 - 1/e)` approximation and pipage rounding**: geometric optimality-gap decay
  (`IsPolymatroidFn.sub_multilinearExtension_continuousGreedyEulerSeq_le`), the finite-horizon
  approximation theorem (`IsPolymatroidFn.continuousGreedyEuler_approx`), its universal singleton
  bound (`IsPolymatroidFn.continuousGreedyEuler_approx_univ_bound`), integral subset rounding via
  pipage rounding (`IsPolymatroidFn.exists_card_le_ge_continuousGreedyEuler`), and asymptotic
  `(1 - 1/e - ε)` convergence (`IsPolymatroidFn.continuousGreedyEuler_tendsto_approx`).
* **Piecewise-linear continuous-time trajectory**: `Optimization.continuousGreedyPiecewisePath`,
  continuity on `[0, 1]` (`continuousOn_continuousGreedyPiecewisePath`), hypercube and budget
  invariance (`continuousGreedyPiecewisePath_mem_box`, `sum_continuousGreedyPiecewisePath_le`),
  piecewise greedy derivative (`hasDerivAt_continuousGreedyPiecewisePath`), and endpoint
  approximation (`IsPolymatroidFn.continuousGreedy_piecewise_ode_approx`).

## Main declarations

* `Optimization.continuousGreedyBestSet`, `Optimization.continuousGreedyEulerStep`,
  `Optimization.continuousGreedyEulerSeq`, `Optimization.continuousGreedyEulerVec`,
  `Optimization.continuousGreedyEulerSeq_mem_box`, `Optimization.sum_continuousGreedyEulerVec_le`.
* `Optimization.hasFDerivAt_multilinearPartialDeriv`,
  `IsPolymatroidFn.neg_singleton_le_multilinearSecondPartialDeriv`,
  `IsPolymatroidFn.multilinearExtension_add_indicator_ge`,
  `IsPolymatroidFn.multilinearExtension_add_indicator_ge_of_card_le`.
* `IsPolymatroidFn.continuousGreedyEuler_approx`,
  `IsPolymatroidFn.continuousGreedyEuler_approx_univ_bound`,
  `IsPolymatroidFn.exists_card_le_ge_continuousGreedyEuler`,
  `IsPolymatroidFn.continuousGreedyEuler_tendsto_approx`.
* `Optimization.continuousGreedyPiecewisePath`,
  `Optimization.continuousOn_continuousGreedyPiecewisePath`,
  `Optimization.continuousGreedyPiecewisePath_mem_box`,
  `Optimization.hasDerivAt_continuousGreedyPiecewisePath`,
  `IsPolymatroidFn.continuousGreedy_piecewise_ode_approx`.
-/

public section

open scoped BigOperators

namespace Optimization

/-! ### Discrete-time continuous greedy step and Euler trajectory -/

section EulerTrajectory

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A subset `I ∈ ℐ` maximizing the linear objective `I ↦ ∑ s ∈ I, multilinearPartialDeriv f s x`
at a fractional point `x : E → ℝ`. -/
@[expose] noncomputable def continuousGreedyBestSet (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (x : E → ℝ) : Finset E :=
  Classical.choose
    (Finset.exists_max_image ℐ (fun I ↦ ∑ s ∈ I, multilinearPartialDeriv f s x) hℐ)

/-- Definitional formula for `continuousGreedyBestSet`. -/
theorem continuousGreedyBestSet_def (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (x : E → ℝ) :
    continuousGreedyBestSet f ℐ hℐ x =
      Classical.choose
        (Finset.exists_max_image ℐ (fun I ↦ ∑ s ∈ I, multilinearPartialDeriv f s x) hℐ) :=
  rfl

/-- The greedy direction subset `continuousGreedyBestSet f ℐ hℐ x` belongs to `ℐ`. -/
theorem continuousGreedyBestSet_mem (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (x : E → ℝ) :
    continuousGreedyBestSet f ℐ hℐ x ∈ ℐ :=
  (Classical.choose_spec
    (Finset.exists_max_image ℐ (fun I ↦ ∑ s ∈ I, multilinearPartialDeriv f s x) hℐ)).1

/-- Every feasible subset `O ∈ ℐ` has partial-derivative sum at most that of
`continuousGreedyBestSet f ℐ hℐ x`. -/
theorem le_sum_partialDeriv_continuousGreedyBestSet (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (x : E → ℝ) {O : Finset E} (hO : O ∈ ℐ) :
    ∑ s ∈ O, multilinearPartialDeriv f s x ≤
      ∑ s ∈ continuousGreedyBestSet f ℐ hℐ x, multilinearPartialDeriv f s x :=
  (Classical.choose_spec
    (Finset.exists_max_image ℐ (fun I ↦ ∑ s ∈ I, multilinearPartialDeriv f s x) hℐ)).2 O hO

/-- One discrete Euler step of step size `1 / T` in the direction of the indicator vector of
`continuousGreedyBestSet f ℐ hℐ x`. -/
@[expose] noncomputable def continuousGreedyEulerStep (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) (x : E → ℝ) : E → ℝ :=
  x + ((1 : ℝ) / (T : ℝ)) •
    fun e ↦ if e ∈ continuousGreedyBestSet f ℐ hℐ x then (1 : ℝ) else 0

/-- Definitional formula for `continuousGreedyEulerStep`. -/
theorem continuousGreedyEulerStep_def (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) (x : E → ℝ) :
    continuousGreedyEulerStep f ℐ hℐ T x =
      x + ((1 : ℝ) / (T : ℝ)) •
        fun e ↦ if e ∈ continuousGreedyBestSet f ℐ hℐ x then (1 : ℝ) else 0 :=
  rfl

/-- Coordinatewise evaluation of `continuousGreedyEulerStep`. -/
@[simp] theorem continuousGreedyEulerStep_apply (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) (x : E → ℝ) (e : E) :
    continuousGreedyEulerStep f ℐ hℐ T x e =
      x e + (T : ℝ)⁻¹ * if e ∈ continuousGreedyBestSet f ℐ hℐ x then 1 else 0 := by
  simp [continuousGreedyEulerStep_def]

/-- The sequence of fractional iterates produced by `T`-step Euler discretization of the
continuous greedy algorithm starting from `0`. -/
@[expose] noncomputable def continuousGreedyEulerSeq (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) : ℕ → E → ℝ
  | 0 => 0
  | k + 1 => continuousGreedyEulerStep f ℐ hℐ T (continuousGreedyEulerSeq f ℐ hℐ T k)

/-- At step `0`, `continuousGreedyEulerSeq` starts at `0`. -/
@[simp, grind =] theorem continuousGreedyEulerSeq_zero (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) :
    continuousGreedyEulerSeq f ℐ hℐ T 0 = 0 :=
  rfl

/-- Step `k + 1` of `continuousGreedyEulerSeq` applies `continuousGreedyEulerStep` to step `k`. -/
@[simp, grind =] theorem continuousGreedyEulerSeq_succ (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T k : ℕ) :
    continuousGreedyEulerSeq f ℐ hℐ T (k + 1) =
      continuousGreedyEulerStep f ℐ hℐ T (continuousGreedyEulerSeq f ℐ hℐ T k) :=
  rfl

/-- The terminal fractional vector `continuousGreedyEulerSeq f ℐ hℐ T T` produced after `T`
Euler steps. -/
@[expose] noncomputable def continuousGreedyEulerVec (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) : E → ℝ :=
  continuousGreedyEulerSeq f ℐ hℐ T T

/-- Definitional equality for `continuousGreedyEulerVec`. -/
theorem continuousGreedyEulerVec_def (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) :
    continuousGreedyEulerVec f ℐ hℐ T = continuousGreedyEulerSeq f ℐ hℐ T T :=
  rfl

/-- Every coordinate of every iterate `continuousGreedyEulerSeq f ℐ hℐ T k` is nonnegative. -/
theorem continuousGreedyEulerSeq_nonneg (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T k : ℕ) (e : E) :
    0 ≤ continuousGreedyEulerSeq f ℐ hℐ T k e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [continuousGreedyEulerSeq_succ, continuousGreedyEulerStep_apply]
    have hstep : 0 ≤ (T : ℝ)⁻¹ *
        if e ∈ continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T k)
        then (1 : ℝ) else 0 := by
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) ?_
      split_ifs <;> norm_num
    linarith

/-- After `k` Euler steps of size `1 / T`, every coordinate is bounded above by `k / T`. -/
theorem continuousGreedyEulerSeq_le_div (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T k : ℕ) (e : E) :
    continuousGreedyEulerSeq f ℐ hℐ T k e ≤ (k : ℝ) / (T : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [continuousGreedyEulerSeq_succ, continuousGreedyEulerStep_apply]
    have hind : (if e ∈ continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T k)
        then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hmul : (T : ℝ)⁻¹ *
        (if e ∈ continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T k)
        then (1 : ℝ) else 0) ≤ (T : ℝ)⁻¹ := by
      simpa using mul_le_mul_of_nonneg_left hind (inv_nonneg.mpr (Nat.cast_nonneg T))
    have hcast : (((k + 1 : ℕ) : ℝ)) / (T : ℝ) = (k : ℝ) / (T : ℝ) + (T : ℝ)⁻¹ := by
      rw [Nat.cast_add, Nat.cast_one, add_div, one_div]
    linarith

/-- For every `k ≤ T`, the `k`-th Euler iterate lies in the unit hypercube `[0, 1]^E`. -/
theorem continuousGreedyEulerSeq_mem_box (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) {T k : ℕ} (hk : k ≤ T) (e : E) :
    continuousGreedyEulerSeq f ℐ hℐ T k e ∈ Set.Icc 0 1 := by
  refine ⟨continuousGreedyEulerSeq_nonneg f ℐ hℐ T k e, ?_⟩
  have hle := continuousGreedyEulerSeq_le_div f ℐ hℐ T k e
  have hdiv : (k : ℝ) / (T : ℝ) ≤ 1 := by
    rcases eq_or_ne T 0 with rfl | hT
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT))).mpr (Nat.cast_le.mpr hk)
  exact hle.trans hdiv

/-- The terminal Euler output `continuousGreedyEulerVec f ℐ hℐ T` lies in `[0, 1]^E`. -/
theorem continuousGreedyEulerVec_mem_box (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) (e : E) :
    continuousGreedyEulerVec f ℐ hℐ T e ∈ Set.Icc 0 1 :=
  continuousGreedyEulerSeq_mem_box f ℐ hℐ le_rfl e

/-- The Euler iterate sequence is coordinatewise nondecreasing in the step index `k`. -/
theorem continuousGreedyEulerSeq_mono (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) :
    Monotone (continuousGreedyEulerSeq f ℐ hℐ T) := by
  refine monotone_nat_of_le_succ fun k e ↦ ?_
  rw [continuousGreedyEulerSeq_succ, continuousGreedyEulerStep_apply]
  have hstep : 0 ≤ (T : ℝ)⁻¹ *
      if e ∈ continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T k)
      then (1 : ℝ) else 0 := by
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) ?_
    split_ifs <;> norm_num
  linarith

/-- If every subset in `ℐ` has cardinality at most `r`, then after `k` Euler steps the coordinate
sum is at most `(k / T) * r`. -/
theorem sum_continuousGreedyEulerSeq_le (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) {r : ℕ} (hr : ∀ I ∈ ℐ, I.card ≤ r) (T k : ℕ) :
    ∑ e : E, continuousGreedyEulerSeq f ℐ hℐ T k e ≤ ((k : ℝ) / (T : ℝ)) * (r : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [continuousGreedyEulerSeq_succ]
    simp only [continuousGreedyEulerStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    set I_k := continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T k)
    have hI_card : (I_k.card : ℝ) ≤ (r : ℝ) :=
      Nat.cast_le.mpr (hr I_k (continuousGreedyBestSet_mem f ℐ hℐ _))
    have hmul : (T : ℝ)⁻¹ * (I_k.card : ℝ) ≤ (T : ℝ)⁻¹ * (r : ℝ) :=
      mul_le_mul_of_nonneg_left hI_card (inv_nonneg.mpr (Nat.cast_nonneg T))
    have hcast : (((k + 1 : ℕ) : ℝ) / (T : ℝ)) * (r : ℝ) =
        ((k : ℝ) / (T : ℝ)) * (r : ℝ) + (T : ℝ)⁻¹ * (r : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_div, one_div, add_mul]
    linarith

/-- If every subset in `ℐ` has cardinality at most `r`, then the terminal Euler vector satisfies
`∑ e, continuousGreedyEulerVec f ℐ hℐ T e ≤ r`. -/
theorem sum_continuousGreedyEulerVec_le (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) {r : ℕ} (hr : ∀ I ∈ ℐ, I.card ≤ r) (T : ℕ) :
    ∑ e : E, continuousGreedyEulerVec f ℐ hℐ T e ≤ (r : ℝ) := by
  have h := sum_continuousGreedyEulerSeq_le f ℐ hℐ hr T T
  rcases eq_or_ne T 0 with rfl | hT
  · simp [continuousGreedyEulerVec_def]
  · have hdiv : ((T : ℝ) / (T : ℝ)) * (r : ℝ) = (r : ℝ) := by
      rw [div_self (Nat.cast_ne_zero.mpr hT), one_mul]
    rw [continuousGreedyEulerVec_def]
    linarith

end EulerTrajectory

/-! ### Differentiability of partial derivatives and single-step Taylor bound -/

section PartialDerivCalculus

variable {E : Type*} [Fintype E] [DecidableEq E]

private lemma exists_hasFDerivAt_finset_prod {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Finset ι) (g : ι → F → ℝ) (y : F)
    (hg : ∀ s ∈ S, ∃ L : F →L[ℝ] ℝ, HasFDerivAt (g s) L y) :
    ∃ L : F →L[ℝ] ℝ, HasFDerivAt (fun z ↦ ∏ s ∈ S, g s z) L y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simpa using hasFDerivAt_const (1 : ℝ) y⟩
  | @insert s S' hs ih =>
    obtain ⟨L₁, hL₁⟩ := hg s (Finset.mem_insert_self s S')
    obtain ⟨L₂, hL₂⟩ := ih fun t ht ↦ hg t (Finset.mem_insert_of_mem ht)
    refine ⟨g s y • L₂ + (∏ t ∈ S', g t y) • L₁, ?_⟩
    have hfun : (fun z ↦ ∏ t ∈ insert s S', g t z) = fun z ↦ g s z * ∏ t ∈ S', g t z := by
      ext z; exact Finset.prod_insert hs
    rw [hfun]
    exact hL₁.mul hL₂

/-- Each first partial derivative `multilinearPartialDeriv f s : (E → ℝ) → ℝ` is Fréchet
differentiable everywhere with derivative
`h ↦ ∑ b ∈ Finset.univ.erase s, h b * multilinearSecondPartialDeriv f s b y`. -/
theorem hasFDerivAt_multilinearPartialDeriv (f : Finset E → ℝ) (s : E) (y : E → ℝ) :
    HasFDerivAt (multilinearPartialDeriv f s)
      (∑ b ∈ Finset.univ.erase s,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) b).smulRight
          (multilinearSecondPartialDeriv f s b y)) y := by
  let filt := Finset.univ.filter (fun T : Finset E ↦ s ∉ T)
  have hex : ∀ S : Finset E, ∃ L : (E → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun z : E → ℝ ↦ (f (insert s S) - f S) *
        ((∏ u ∈ S, z u) * ∏ u ∈ (Finset.univ.erase s) \ S, (1 - z u))) L y := by
    intro S
    let projS (u : E) : (E → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) u
    obtain ⟨L₁, hL₁⟩ := exists_hasFDerivAt_finset_prod S (fun u z ↦ z u) y fun u _ ↦
      ⟨projS u, (projS u).hasFDerivAt⟩
    obtain ⟨L₂, hL₂⟩ := exists_hasFDerivAt_finset_prod ((Finset.univ.erase s) \ S)
      (fun u z ↦ 1 - z u) y fun u _ ↦
        ⟨0 - projS u, (hasFDerivAt_const (1 : ℝ) y).sub (projS u).hasFDerivAt⟩
    exact ⟨_, (hL₁.mul hL₂).const_mul (f (insert s S) - f S)⟩
  choose L hL using hex
  let Ltot : (E → ℝ) →L[ℝ] ℝ := ∑ S ∈ filt, L S
  have hLtot : HasFDerivAt (multilinearPartialDeriv f s) Ltot y := by
    have hfun : multilinearPartialDeriv f s =
        (∑ S ∈ filt, fun z : E → ℝ ↦ (f (insert s S) - f S) *
          ((∏ u ∈ S, z u) * ∏ u ∈ (Finset.univ.erase s) \ S, (1 - z u))) := by
      ext z
      rw [multilinearPartialDeriv_def, Finset.sum_apply]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      ring
    rw [hfun]
    exact HasFDerivAt.sum fun S _ ↦ hL S
  have hLtot_eq : Ltot = ∑ b ∈ Finset.univ.erase s,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) b).smulRight
        (multilinearSecondPartialDeriv f s b y) := by
    ext h
    have hsingle_self : Ltot (Pi.single s 1) = 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • Pi.single s 1) (Pi.single s 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single s 1)).const_add y
      have hLtot₀ : HasFDerivAt (multilinearPartialDeriv f s) Ltot
          (y + (0 : ℝ) • Pi.single s 1) := by
        simpa using hLtot
      have hcomp : HasDerivAt (fun t : ℝ ↦ multilinearPartialDeriv f s (y + t • Pi.single s 1))
          (Ltot (Pi.single s 1)) 0 := by
        simpa [Function.comp_def] using hLtot₀.comp_hasDerivAt 0 hline
      have hconst : (fun t : ℝ ↦ multilinearPartialDeriv f s (y + t • Pi.single s 1)) =
          fun _ : ℝ ↦ multilinearPartialDeriv f s y := by
        ext t
        have hupd : y + t • Pi.single s 1 = Function.update y s (y s + t) := by
          ext u
          by_cases hus : u = s
          · subst hus; simp
          · simp [hus]
        rw [hupd, multilinearPartialDeriv_update_self]
      rw [hconst] at hcomp
      exact hcomp.unique (hasDerivAt_const (0 : ℝ) (multilinearPartialDeriv f s y))
    have hsingle_ne : ∀ b : E, s ≠ b →
        Ltot (Pi.single b 1) = multilinearSecondPartialDeriv f s b y := by
      intro b hsb
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • Pi.single b 1) (Pi.single b 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single b 1)).const_add y
      have hLtot₀ : HasFDerivAt (multilinearPartialDeriv f s) Ltot
          (y + (0 : ℝ) • Pi.single b 1) := by
        simpa using hLtot
      have hcomp : HasDerivAt (fun t : ℝ ↦ multilinearPartialDeriv f s (y + t • Pi.single b 1))
          (Ltot (Pi.single b 1)) 0 := by
        simpa [Function.comp_def] using hLtot₀.comp_hasDerivAt 0 hline
      have hupd : (fun t : ℝ ↦ multilinearPartialDeriv f s (y + t • Pi.single b 1)) =
          fun t : ℝ ↦ multilinearPartialDeriv f s (Function.update y b (y b + t)) := by
        ext t
        congr 1
        ext u
        by_cases hub : u = b
        · subst hub; simp
        · simp [hub]
      rw [hupd] at hcomp
      have hshift : HasDerivAt (fun t : ℝ ↦ y b + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (y b)
      have hcoord0 : HasDerivAt (fun t : ℝ ↦ multilinearPartialDeriv f s (Function.update y b t))
          (multilinearSecondPartialDeriv f s b y) (y b + 0) := by
        simpa using hasDerivAt_multilinearPartialDeriv_update f hsb y
      have hcoord : HasDerivAt
          (fun t : ℝ ↦ multilinearPartialDeriv f s (Function.update y b (y b + t)))
          (multilinearSecondPartialDeriv f s b y) 0 := by
        simpa [Function.comp_def] using hcoord0.comp 0 hshift
      exact hcomp.unique hcoord
    have hdecomp : h = ∑ b : E, h b • Pi.single b 1 := by
      ext u
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      Ltot h = Ltot (∑ b : E, h b • Pi.single b 1) := by rw [← hdecomp]
      _ = ∑ b : E, h b * Ltot (Pi.single b 1) := by
          simp [map_sum, map_smul, smul_eq_mul]
      _ = h s * Ltot (Pi.single s 1) +
            ∑ b ∈ Finset.univ.erase s, h b * Ltot (Pi.single b 1) :=
          (Finset.add_sum_erase Finset.univ (fun b ↦ h b * Ltot (Pi.single b 1))
            (Finset.mem_univ s)).symm
      _ = ∑ b ∈ Finset.univ.erase s, h b * multilinearSecondPartialDeriv f s b y := by
          rw [hsingle_self, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          rw [hsingle_ne b (Finset.mem_erase.mp hb).1.symm]
      _ = (∑ b ∈ Finset.univ.erase s,
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) b).smulRight
              (multilinearSecondPartialDeriv f s b y)) h := by
          simp [sum_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rwa [← hLtot_eq]

/-- Directional derivative of `multilinearPartialDeriv f s` along the indicator vector of `I`. -/
theorem hasDerivAt_multilinearPartialDeriv_add_indicator (f : Finset E → ℝ) (y : E → ℝ)
    (I : Finset E) (s : E) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ multilinearPartialDeriv f s (y + u • fun e ↦ if e ∈ I then (1 : ℝ) else 0))
      (∑ b ∈ I.erase s,
        multilinearSecondPartialDeriv f s b (y + t • fun e ↦ if e ∈ I then (1 : ℝ) else 0)) t := by
  let ind : E → ℝ := fun e ↦ if e ∈ I then (1 : ℝ) else 0
  have hline : HasDerivAt (fun u : ℝ ↦ y + u • ind) ind t := by
    simpa using ((hasDerivAt_id t).smul_const ind).const_add y
  have hcomp := (hasFDerivAt_multilinearPartialDeriv f s (y + t • ind)).comp_hasDerivAt t hline
  have hval : (∑ b ∈ Finset.univ.erase s,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) b).smulRight
        (multilinearSecondPartialDeriv f s b (y + t • ind))) ind =
      ∑ b ∈ I.erase s, multilinearSecondPartialDeriv f s b (y + t • ind) := by
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      ind, smul_eq_mul, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext b
    simp [and_comm]
  rwa [hval] at hcomp

/-- Directional derivative of `multilinearExtension f` along the indicator vector of `I`. -/
theorem hasDerivAt_multilinearExtension_add_indicator (f : Finset E → ℝ) (y : E → ℝ)
    (I : Finset E) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ multilinearExtension f (y + u • fun e ↦ if e ∈ I then (1 : ℝ) else 0))
      (∑ s ∈ I,
        multilinearPartialDeriv f s (y + t • fun e ↦ if e ∈ I then (1 : ℝ) else 0)) t := by
  let ind : E → ℝ := fun e ↦ if e ∈ I then (1 : ℝ) else 0
  have hline : HasDerivAt (fun u : ℝ ↦ y + u • ind) ind t := by
    simpa using ((hasDerivAt_id t).smul_const ind).const_add y
  have hcomp := (hasFDerivAt_multilinearExtension f (y + t • ind)).comp_hasDerivAt t hline
  have hval : (∑ e : E,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).smulRight
        (multilinearPartialDeriv f e (y + t • ind))) ind =
      ∑ s ∈ I, multilinearPartialDeriv f s (y + t • ind) := by
    simp [sum_apply, ContinuousLinearMap.smulRight_apply, ind, Finset.sum_ite_mem]
  rwa [hval] at hcomp

end PartialDerivCalculus

end Optimization

namespace IsPolymatroidFn

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- For a polymatroid rank function `f` and `x ∈ [0, 1]^E`, every off-diagonal second partial
derivative satisfies `-f {a} ≤ multilinearSecondPartialDeriv f a b x`. The hypothesis `a ≠ b`
records the off-diagonal domain on which `multilinearSecondPartialDeriv f a b` represents the
mixed partial derivative `∂_b ∂_a F`. -/
theorem neg_singleton_le_multilinearSecondPartialDeriv {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {x : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc 0 1) {a b : E} (_hab : a ≠ b) :
    -f {a} ≤ Optimization.multilinearSecondPartialDeriv f a b x := by
  let U : Finset E := (Finset.univ.erase a).erase b
  have hfilt : Finset.univ.filter (fun T : Finset E ↦ a ∉ T ∧ b ∉ T) = U.powerset := by
    ext T
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_erase]
    exact ⟨fun ⟨ha, hb⟩ u hu ↦ ⟨fun h ↦ hb (h ▸ hu), fun h ↦ ha (h ▸ hu), trivial⟩,
      fun h ↦ ⟨fun ha ↦ (h ha).2.1 rfl, fun hb ↦ (h hb).1 rfl⟩⟩
  have hsum_w : ∑ S ∈ U.powerset,
      (∏ u ∈ S, x u) * ∏ u ∈ U \ S, (1 - x u) = 1 := by
    rw [← Finset.prod_add]
    exact Finset.prod_eq_one fun u _ ↦ add_sub_cancel (x u) 1
  rw [Optimization.multilinearSecondPartialDeriv_def, hfilt]
  calc
    -f {a} = ∑ S ∈ U.powerset, (-f {a}) * ((∏ u ∈ S, x u) * ∏ u ∈ U \ S, (1 - x u)) := by
      rw [← Finset.mul_sum, hsum_w, mul_one]
    _ ≤ ∑ S ∈ U.powerset,
          (f (insert a (insert b S)) - f (insert b S) - f (insert a S) + f S) *
            (∏ u ∈ S, x u) * ∏ u ∈ U \ S, (1 - x u) := by
      refine Finset.sum_le_sum fun S _ ↦ ?_
      have hw : 0 ≤ (∏ u ∈ S, x u) * ∏ u ∈ U \ S, (1 - x u) :=
        mul_nonneg (Finset.prod_nonneg fun u _ ↦ (hx u).1)
          (Finset.prod_nonneg fun u _ ↦ sub_nonneg.mpr (hx u).2)
      have hmono : 0 ≤ f (insert a (insert b S)) - f (insert b S) :=
        sub_nonneg.mpr (hf.monotone (Finset.subset_insert a (insert b S)))
      have hsub : f (insert a S) - f S ≤ f {a} := by
        by_cases haS : a ∈ S
        · rw [Finset.insert_eq_of_mem haS, sub_self]
          exact hf.nonneg {a}
        · have hdim := hf.submodular.marginalReturn_le_of_subset (Finset.empty_subset S) haS
          simpa [marginalReturn_def, hf.map_empty] using hdim
      have hcoeff : -f {a} ≤
          f (insert a (insert b S)) - f (insert b S) - f (insert a S) + f S := by
        linarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff hw

omit [Fintype E] in
private lemma box_add_indicator_of_mem_Icc {y : E → ℝ} (hy : ∀ e, y e ∈ Set.Icc 0 1)
    {I : Finset E} {δ : ℝ} (hδ1 : ∀ e ∈ I, y e + δ ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc 0 δ)
    (e : E) :
    (y + t • fun u ↦ if u ∈ I then (1 : ℝ) else 0) e ∈ Set.Icc 0 1 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
  by_cases he : e ∈ I
  · simp only [he, ↓reduceIte, mul_one]
    exact ⟨by linarith [(hy e).1, ht.1], by linarith [hδ1 e he, ht.2]⟩
  · simp only [he, ↓reduceIte, mul_zero, add_zero]
    exact hy e

/-- Along an indicator step `y + t • 1_I` inside `[0, 1]^E`, each partial derivative drops by at
most `t * |(I.erase s)| * f {s}`. -/
theorem multilinearPartialDeriv_sub_add_indicator_le {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {y : E → ℝ} (hy : ∀ e, y e ∈ Set.Icc 0 1) (I : Finset E) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : ∀ e ∈ I, y e + t ≤ 1) (s : E) :
    Optimization.multilinearPartialDeriv f s y - t * (((I.erase s).card : ℝ) * f {s}) ≤
      Optimization.multilinearPartialDeriv f s
        (y + t • fun e ↦ if e ∈ I then (1 : ℝ) else 0) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · let ind : E → ℝ := fun e ↦ if e ∈ I then (1 : ℝ) else 0
    let φ : ℝ → ℝ := fun u ↦ Optimization.multilinearPartialDeriv f s (y + u • ind)
    let φ' : ℝ → ℝ := fun u ↦ ∑ b ∈ I.erase s,
      Optimization.multilinearSecondPartialDeriv f s b (y + u • ind)
    have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u :=
      Optimization.hasDerivAt_multilinearPartialDeriv_add_indicator f y I s
    have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
      (continuous_iff_continuousAt.mpr fun u ↦ (hφ_deriv u).continuousAt).continuousOn
    obtain ⟨τ, hτ, hslope⟩ :=
      exists_hasDerivAt_eq_slope φ φ' ht_pos hφ_cont fun u _ ↦ hφ_deriv u
    have hτ_box : ∀ e, (y + τ • ind) e ∈ Set.Icc 0 1 :=
      box_add_indicator_of_mem_Icc hy ht1 (Set.Ioo_subset_Icc_self hτ)
    have hφ'_ge : -(((I.erase s).card : ℝ) * f {s}) ≤ φ' τ := by
      calc
        -(((I.erase s).card : ℝ) * f {s}) = ∑ _b ∈ I.erase s, (-f {s}) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ φ' τ := Finset.sum_le_sum fun b hb ↦
          hf.neg_singleton_le_multilinearSecondPartialDeriv hτ_box
            (Finset.mem_erase.mp hb).1.symm
    have hdiff : φ t - φ 0 = t * φ' τ := by
      rw [hslope, sub_zero, mul_div_cancel₀ _ ht_pos.ne']
    have hφ0 : φ 0 = Optimization.multilinearPartialDeriv f s y := by simp [φ]
    have hmul : -(t * (((I.erase s).card : ℝ) * f {s})) ≤ t * φ' τ := by
      have := mul_le_mul_of_nonneg_left hφ'_ge ht_pos.le
      linarith
    dsimp only [φ, ind] at hdiff hφ0
    linarith

/-- **Single-step Taylor lower bound for `multilinearExtension`**: for a polymatroid rank
function `f`, `y ∈ [0, 1]^E`, `I : Finset E`, and `0 ≤ δ` with `y e + δ ≤ 1` for `e ∈ I`,
moving from `y` to `y + δ • 1_I` gains at least
`δ * ∑ s ∈ I, ∂_s F(y) - (δ^2 / 2) * ∑ s ∈ I, |I \ {s}| * f {s}`. -/
theorem multilinearExtension_add_indicator_ge {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {y : E → ℝ} (hy : ∀ e, y e ∈ Set.Icc 0 1) (I : Finset E) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : ∀ e ∈ I, y e + δ ≤ 1) :
    Optimization.multilinearExtension f y +
        δ * (∑ s ∈ I, Optimization.multilinearPartialDeriv f s y) -
        (δ ^ 2 / 2) * (∑ s ∈ I, ((I.erase s).card : ℝ) * f {s}) ≤
      Optimization.multilinearExtension f
        (y + δ • fun e ↦ if e ∈ I then (1 : ℝ) else 0) := by
  let ind : E → ℝ := fun e ↦ if e ∈ I then (1 : ℝ) else 0
  let A : ℝ := ∑ s ∈ I, Optimization.multilinearPartialDeriv f s y
  let B : ℝ := ∑ s ∈ I, ((I.erase s).card : ℝ) * f {s}
  let ψ : ℝ → ℝ := fun t ↦
    Optimization.multilinearExtension f (y + t • ind) - t * A + (t ^ 2 / 2) * B
  have hF_deriv : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ ↦ Optimization.multilinearExtension f (y + u • ind))
      (∑ s ∈ I, Optimization.multilinearPartialDeriv f s (y + t • ind)) t :=
    Optimization.hasDerivAt_multilinearExtension_add_indicator f y I
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
      ((∑ s ∈ I, Optimization.multilinearPartialDeriv f s (y + t • ind)) - A + t * B) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ ↦ u * A) A t := by
      simpa using (hasDerivAt_id t).mul_const A
    have hquad : HasDerivAt (fun u : ℝ ↦ (u ^ 2 / 2) * B) (t * B) t := by
      have hp : HasDerivAt (fun u : ℝ ↦ u * u) (1 * t + t * 1) t :=
        (hasDerivAt_id t).mul (hasDerivAt_id t)
      have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        convert hp using 1
        · ext u; ring
        · ring
      convert (hp2.div_const 2).mul_const B using 1
      ring
    exact ((hF_deriv t).sub hlin).add hquad
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 δ) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hψ_deriv t).continuousAt).continuousOn
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) hψ_cont ?_ ?_
    · rw [interior_Icc]
      intro t _
      exact (hψ_deriv t).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hψ_deriv t).deriv]
      have ht_le : ∀ e ∈ I, y e + t ≤ 1 := fun e he ↦ by linarith [hδ1 e he, ht.2]
      have hsum_ge : A - t * B ≤
          ∑ s ∈ I, Optimization.multilinearPartialDeriv f s (y + t • ind) := by
        calc
          A - t * B = ∑ s ∈ I,
              (Optimization.multilinearPartialDeriv f s y -
                t * (((I.erase s).card : ℝ) * f {s})) := by
            simp only [A, B, Finset.mul_sum, Finset.sum_sub_distrib]
          _ ≤ ∑ s ∈ I, Optimization.multilinearPartialDeriv f s (y + t • ind) :=
            Finset.sum_le_sum fun s _ ↦
              hf.multilinearPartialDeriv_sub_add_indicator_le hy I ht.1.le ht_le s
      linarith
  have h0δ : ψ 0 ≤ ψ δ :=
    hψ_mono (Set.left_mem_Icc.mpr hδ0) (Set.right_mem_Icc.mpr hδ0) hδ0
  dsimp only [ψ, ind, A, B] at h0δ
  simp only [zero_smul, add_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h0δ
  linarith

/-- Uniform quadratic-error single-step Taylor bound when `I.card ≤ r` and singleton values on `I`
are bounded above by `maxSing ≥ 0`. -/
theorem multilinearExtension_add_indicator_ge_of_card_le {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) {y : E → ℝ} (hy : ∀ e, y e ∈ Set.Icc 0 1) {I : Finset E}
    {r : ℕ} (hcard : I.card ≤ r) {maxSing : ℝ} (hmax : 0 ≤ maxSing)
    (hsing : ∀ s ∈ I, f {s} ≤ maxSing) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : ∀ e ∈ I, y e + δ ≤ 1) :
    Optimization.multilinearExtension f y +
        δ * (∑ s ∈ I, Optimization.multilinearPartialDeriv f s y) -
        (δ ^ 2 / 2) * ((r : ℝ) ^ 2 * maxSing) ≤
      Optimization.multilinearExtension f
        (y + δ • fun e ↦ if e ∈ I then (1 : ℝ) else 0) := by
  have hbase := hf.multilinearExtension_add_indicator_ge hy I hδ0 hδ1
  have hB_le : ∑ s ∈ I, ((I.erase s).card : ℝ) * f {s} ≤ (r : ℝ) ^ 2 * maxSing := by
    calc
      ∑ s ∈ I, ((I.erase s).card : ℝ) * f {s}
          ≤ ∑ _s ∈ I, (r : ℝ) * maxSing := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            have hc : ((I.erase s).card : ℝ) ≤ (r : ℝ) :=
              Nat.cast_le.mpr (Finset.card_erase_le.trans hcard)
            exact mul_le_mul hc (hsing s hs) (hf.nonneg {s}) (Nat.cast_nonneg r)
      _ = (I.card : ℝ) * ((r : ℝ) * maxSing) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * ((r : ℝ) * maxSing) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
              (mul_nonneg (Nat.cast_nonneg r) hmax)
      _ = (r : ℝ) ^ 2 * maxSing := by ring
  have hquad_le : (δ ^ 2 / 2) * (∑ s ∈ I, ((I.erase s).card : ℝ) * f {s}) ≤
      (δ ^ 2 / 2) * ((r : ℝ) ^ 2 * maxSing) :=
    mul_le_mul_of_nonneg_left hB_le (by positivity)
  linarith

/-! ### Discrete-time continuous greedy approximation and pipage rounding -/

/-- One-step optimality-gap contraction for `continuousGreedyEulerSeq` with quadratic discretization
error `((1 / T)^2 / 2) * r^2 * maxSing`. -/
theorem sub_multilinearExtension_continuousGreedyEulerSeq_succ_le {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) (ℐ : Finset (Finset E)) (hℐ : ℐ.Nonempty) {r : ℕ}
    (hr : ∀ S ∈ ℐ, S.card ≤ r) {maxSing : ℝ} (hmax : 0 ≤ maxSing)
    (hsing : ∀ S ∈ ℐ, ∀ s ∈ S, f {s} ≤ maxSing) {T k : ℕ} (hk : k < T)
    {O : Finset E} (hO : O ∈ ℐ) :
    f O - Optimization.multilinearExtension f
        (Optimization.continuousGreedyEulerSeq f ℐ hℐ T (k + 1)) ≤
      (1 - 1 / (T : ℝ)) *
          (f O - Optimization.multilinearExtension f
            (Optimization.continuousGreedyEulerSeq f ℐ hℐ T k)) +
        (((1 : ℝ) / (T : ℝ)) ^ 2 / 2) * ((r : ℝ) ^ 2 * maxSing) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k) hk)
  let xk := Optimization.continuousGreedyEulerSeq f ℐ hℐ T k
  let Ik := Optimization.continuousGreedyBestSet f ℐ hℐ xk
  have hIk_mem : Ik ∈ ℐ := Optimization.continuousGreedyBestSet_mem f ℐ hℐ xk
  have hxk_box : ∀ e, xk e ∈ Set.Icc 0 1 :=
    Optimization.continuousGreedyEulerSeq_mem_box f ℐ hℐ hk.le
  have hδ0 : 0 ≤ (1 : ℝ) / (T : ℝ) := by positivity
  have hδ1 : ∀ e ∈ Ik, xk e + (1 : ℝ) / (T : ℝ) ≤ 1 := by
    intro e _
    have hle := Optimization.continuousGreedyEulerSeq_le_div f ℐ hℐ T k e
    have hk1 : (((k + 1 : ℕ) : ℝ)) / (T : ℝ) ≤ 1 :=
      (div_le_one hT_pos).mpr (Nat.cast_le.mpr hk)
    have hcast : (((k + 1 : ℕ) : ℝ)) / (T : ℝ) = (k : ℝ) / (T : ℝ) + (1 : ℝ) / (T : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_div]
    linarith
  have hstep := hf.multilinearExtension_add_indicator_ge_of_card_le hxk_box (hr Ik hIk_mem)
    hmax (hsing Ik hIk_mem) hδ0 hδ1
  have hdom := hf.sub_multilinearExtension_le_sum_partialDeriv hxk_box O
  have hgreedy := Optimization.le_sum_partialDeriv_continuousGreedyBestSet f ℐ hℐ xk hO
  have hmul : (1 / (T : ℝ)) * (f O - Optimization.multilinearExtension f xk) ≤
      (1 / (T : ℝ)) * (∑ s ∈ Ik, Optimization.multilinearPartialDeriv f s xk) :=
    mul_le_mul_of_nonneg_left (hdom.trans hgreedy) hδ0
  rw [Optimization.continuousGreedyEulerSeq_succ, Optimization.continuousGreedyEulerStep_def]
  dsimp only [xk, Ik] at hstep hmul ⊢
  linarith

/-- After `k ≤ T` Euler steps, the optimality gap is bounded by
`(1 - 1 / T)^k * f O + k * (((1 / T)^2 / 2) * r^2 * maxSing)`. -/
theorem sub_multilinearExtension_continuousGreedyEulerSeq_le {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) (ℐ : Finset (Finset E)) (hℐ : ℐ.Nonempty) {r : ℕ}
    (hr : ∀ S ∈ ℐ, S.card ≤ r) {maxSing : ℝ} (hmax : 0 ≤ maxSing)
    (hsing : ∀ S ∈ ℐ, ∀ s ∈ S, f {s} ≤ maxSing) {T k : ℕ} (hT : 1 ≤ T) (hk : k ≤ T)
    {O : Finset E} (hO : O ∈ ℐ) :
    f O - Optimization.multilinearExtension f
        (Optimization.continuousGreedyEulerSeq f ℐ hℐ T k) ≤
      (1 - 1 / (T : ℝ)) ^ k * f O +
        (k : ℝ) * ((((1 : ℝ) / (T : ℝ)) ^ 2 / 2) * ((r : ℝ) ^ 2 * maxSing)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ge : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hfac_nonneg : 0 ≤ 1 - 1 / (T : ℝ) := sub_nonneg.mpr ((div_le_one hT_pos).mpr hT_ge)
  let η : ℝ := (((1 : ℝ) / (T : ℝ)) ^ 2 / 2) * ((r : ℝ) ^ 2 * maxSing)
  have hη : 0 ≤ η := by positivity
  induction k with
  | zero =>
    simp [hf.map_empty]
  | succ k ih =>
    have hk_lt : k < T := hk
    have hstep := hf.sub_multilinearExtension_continuousGreedyEulerSeq_succ_le
      ℐ hℐ hr hmax hsing hk_lt hO
    have ih' := ih hk_lt.le
    have hmul : (1 - 1 / (T : ℝ)) *
        (f O - Optimization.multilinearExtension f
          (Optimization.continuousGreedyEulerSeq f ℐ hℐ T k)) ≤
        (1 - 1 / (T : ℝ)) * ((1 - 1 / (T : ℝ)) ^ k * f O + (k : ℝ) * η) :=
      mul_le_mul_of_nonneg_left ih' hfac_nonneg
    have hcoeff : ((1 - 1 / (T : ℝ)) * (k : ℝ) + 1) * η ≤ (((k + 1 : ℕ) : ℝ)) * η := by
      refine mul_le_mul_of_nonneg_right ?_ hη
      have h1T : 0 ≤ 1 / (T : ℝ) := by positivity
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, h1T]
    dsimp only [η] at hη hmul hcoeff
    calc
      f O - Optimization.multilinearExtension f
          (Optimization.continuousGreedyEulerSeq f ℐ hℐ T (k + 1))
          ≤ (1 - 1 / (T : ℝ)) *
              (f O - Optimization.multilinearExtension f
                (Optimization.continuousGreedyEulerSeq f ℐ hℐ T k)) + η := hstep
      _ ≤ (1 - 1 / (T : ℝ)) * ((1 - 1 / (T : ℝ)) ^ k * f O + (k : ℝ) * η) + η :=
            add_le_add hmul le_rfl
      _ = (1 - 1 / (T : ℝ)) ^ (k + 1) * f O + ((1 - 1 / (T : ℝ)) * (k : ℝ) + 1) * η := by ring
      _ ≤ (1 - 1 / (T : ℝ)) ^ (k + 1) * f O + (((k + 1 : ℕ) : ℝ)) * η :=
            add_le_add le_rfl hcoeff

/-- **Discrete-Time Continuous Greedy Approximation Theorem**: for a polymatroid rank function
`f : Finset E → ℝ`, a nonempty finite family `ℐ` of sets of cardinality at most `r` with
singleton values bounded by `maxSing ≥ 0`, and `T ≥ 1` Euler steps, the terminal fractional
vector `continuousGreedyEulerVec f ℐ hℐ T` satisfies
`(1 - Real.exp (-1)) * f O - (r^2 * maxSing) / (2 * T) ≤ multilinearExtension f (...)`
for every `O ∈ ℐ`. -/
theorem continuousGreedyEuler_approx {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    (ℐ : Finset (Finset E)) (hℐ : ℐ.Nonempty) {r : ℕ} (hr : ∀ S ∈ ℐ, S.card ≤ r)
    {maxSing : ℝ} (hmax : 0 ≤ maxSing) (hsing : ∀ S ∈ ℐ, ∀ s ∈ S, f {s} ≤ maxSing)
    {T : ℕ} (hT : 1 ≤ T) {O : Finset E} (hO : O ∈ ℐ) :
    (1 - Real.exp (-1)) * f O - ((r : ℝ) ^ 2 * maxSing) / (2 * (T : ℝ)) ≤
      Optimization.multilinearExtension f (Optimization.continuousGreedyEulerVec f ℐ hℐ T) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hgap := hf.sub_multilinearExtension_continuousGreedyEulerSeq_le
    ℐ hℐ hr hmax hsing hT le_rfl hO
  rw [← Optimization.continuousGreedyEulerVec_def] at hgap
  have hexp : (1 - 1 / (T : ℝ)) ^ T * f O ≤ Real.exp (-1) * f O :=
    mul_le_mul_of_nonneg_right (Optimization.one_sub_inv_pow_le_exp_neg_one hT) (hf.nonneg O)
  have herr : (T : ℝ) * ((((1 : ℝ) / (T : ℝ)) ^ 2 / 2) * ((r : ℝ) ^ 2 * maxSing)) =
      ((r : ℝ) ^ 2 * maxSing) / (2 * (T : ℝ)) := by
    field_simp [hT_pos.ne']
  linarith

/-- Discrete-time continuous greedy approximation bound using the ground-set singleton sum
`∑ e : E, f {e}` as an automatic upper bound on singleton values. -/
theorem continuousGreedyEuler_approx_univ_bound {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    (ℐ : Finset (Finset E)) (hℐ : ℐ.Nonempty) {r : ℕ} (hr : ∀ S ∈ ℐ, S.card ≤ r)
    {T : ℕ} (hT : 1 ≤ T) {O : Finset E} (hO : O ∈ ℐ) :
    (1 - Real.exp (-1)) * f O - ((r : ℝ) ^ 2 * ∑ e : E, f {e}) / (2 * (T : ℝ)) ≤
      Optimization.multilinearExtension f (Optimization.continuousGreedyEulerVec f ℐ hℐ T) :=
  hf.continuousGreedyEuler_approx ℐ hℐ hr
    (Finset.sum_nonneg fun e _ ↦ hf.nonneg {e})
    (fun _ _ s _ ↦ Finset.single_le_sum (fun e _ ↦ hf.nonneg {e}) (Finset.mem_univ s))
    hT hO

omit [Fintype E] in
/-- **Continuous Greedy + Pipage Rounding**: for a polymatroid rank function `f` and a nonempty
finite family `ℐ` of sets of cardinality at most `r` with singleton values bounded by `maxSing ≥ 0`,
rounding `continuousGreedyEulerVec f ℐ hℐ T` produces an integral subset `S : Finset E` with
`S.card ≤ r` and `(1 - Real.exp (-1)) * f O - (r^2 * maxSing) / (2 * T) ≤ f S`. -/
theorem exists_card_le_ge_continuousGreedyEuler [Finite E] {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) (ℐ : Finset (Finset E)) (hℐ : ℐ.Nonempty) {r : ℕ}
    (hr : ∀ S ∈ ℐ, S.card ≤ r) {maxSing : ℝ} (hmax : 0 ≤ maxSing)
    (hsing : ∀ S ∈ ℐ, ∀ s ∈ S, f {s} ≤ maxSing) {T : ℕ} (hT : 1 ≤ T) {O : Finset E}
    (hO : O ∈ ℐ) :
    ∃ S : Finset E, S.card ≤ r ∧
      (1 - Real.exp (-1)) * f O - ((r : ℝ) ^ 2 * maxSing) / (2 * (T : ℝ)) ≤ f S := by
  let _ : Fintype E := Fintype.ofFinite E
  obtain ⟨S, hSr, hSf⟩ := hf.exists_card_le_ge_multilinearExtension
    (Optimization.continuousGreedyEulerVec_mem_box f ℐ hℐ T)
    (Optimization.sum_continuousGreedyEulerVec_le f ℐ hℐ hr T)
  exact ⟨S, hSr,
    (hf.continuousGreedyEuler_approx ℐ hℐ hr hmax hsing hT hO).trans hSf⟩

/-- **Asymptotic `(1 - 1/e - ε)` Approximation Guarantee**: for any `ε > 0`, choosing `T ≥ 1`
sufficiently large guarantees both fractional and rounded `(1 - Real.exp (-1)) * f O - ε`
approximation simultaneously for all `O ∈ ℐ`. -/
theorem continuousGreedyEuler_tendsto_approx {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    (ℐ : Finset (Finset E)) (hℐ : ℐ.Nonempty) {r : ℕ} (hr : ∀ S ∈ ℐ, S.card ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ O ∈ ℐ,
      (1 - Real.exp (-1)) * f O - ε ≤
        Optimization.multilinearExtension f (Optimization.continuousGreedyEulerVec f ℐ hℐ T) ∧
      ∃ S : Finset E, S.card ≤ r ∧ (1 - Real.exp (-1)) * f O - ε ≤ f S := by
  let B : ℝ := (r : ℝ) ^ 2 * ∑ e : E, f {e}
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (2 * ε))
  let T : ℕ := max 1 N
  have hT1 : 1 ≤ T := le_max_left 1 N
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hN_le_T : (N : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (le_max_right 1 N)
  have herr_le : B / (2 * (T : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : B < (N : ℝ) * (2 * ε) := (div_lt_iff₀ (by positivity)).mp hN
    nlinarith
  refine ⟨T, hT1, fun O hO ↦ ?_⟩
  have hfrac := hf.continuousGreedyEuler_approx_univ_bound ℐ hℐ hr hT1 hO
  have hfrac' : (1 - Real.exp (-1)) * f O - ε ≤
      Optimization.multilinearExtension f (Optimization.continuousGreedyEulerVec f ℐ hℐ T) := by
    dsimp only [B] at herr_le
    linarith
  obtain ⟨S, hSr, hSf⟩ := hf.exists_card_le_ge_multilinearExtension
    (Optimization.continuousGreedyEulerVec_mem_box f ℐ hℐ T)
    (Optimization.sum_continuousGreedyEulerVec_le f ℐ hℐ hr T)
  exact ⟨hfrac', S, hSr, hfrac'.trans hSf⟩

end IsPolymatroidFn

/-! ### Piecewise-linear continuous-time interpolation trajectory -/

namespace Optimization

section PiecewisePath

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The piecewise-linear trajectory `t ↦ x(t)` on `[0, 1]` interpolating the `T`-step Euler
iterates `continuousGreedyEulerSeq f ℐ hℐ T k` at breakpoints `t = k / T`. -/
@[expose] noncomputable def continuousGreedyPiecewisePath (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) (t : ℝ) : E → ℝ :=
  if T = 0 then 0
  else
    let k : ℕ := min ⌊t * (T : ℝ)⌋₊ (T - 1)
    continuousGreedyEulerSeq f ℐ hℐ T k +
      ((t * (T : ℝ) - (k : ℝ)) / (T : ℝ)) •
        fun e ↦ if e ∈ continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T k)
          then (1 : ℝ) else 0

/-- Definitional formula for `continuousGreedyPiecewisePath`. -/
theorem continuousGreedyPiecewisePath_def (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) (t : ℝ) :
    continuousGreedyPiecewisePath f ℐ hℐ T t =
      if T = 0 then 0
      else
        let k : ℕ := min ⌊t * (T : ℝ)⌋₊ (T - 1)
        continuousGreedyEulerSeq f ℐ hℐ T k +
          ((t * (T : ℝ) - (k : ℝ)) / (T : ℝ)) •
            fun e ↦ if e ∈ continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T k)
              then (1 : ℝ) else 0 :=
  rfl

/-- For `T = 0`, `continuousGreedyPiecewisePath` is identically `0`. -/
@[simp] theorem continuousGreedyPiecewisePath_zero_steps (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (t : ℝ) :
    continuousGreedyPiecewisePath f ℐ hℐ 0 t = 0 := by
  simp [continuousGreedyPiecewisePath_def]

/-- At `t = 0`, `continuousGreedyPiecewisePath` starts at `0`. -/
@[simp] theorem continuousGreedyPiecewisePath_at_zero (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) :
    continuousGreedyPiecewisePath f ℐ hℐ T 0 = 0 := by
  rw [continuousGreedyPiecewisePath_def]
  split_ifs with hT
  · rfl
  · simp

/-- At `t = 1`, `continuousGreedyPiecewisePath` reaches `continuousGreedyEulerVec f ℐ hℐ T`. -/
@[simp] theorem continuousGreedyPiecewisePath_at_one (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) :
    continuousGreedyPiecewisePath f ℐ hℐ T 1 = continuousGreedyEulerVec f ℐ hℐ T := by
  rw [continuousGreedyPiecewisePath_def]
  split_ifs with hT
  · subst hT
    simp [continuousGreedyEulerVec_def]
  · have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr hT
    have hfl : ⌊(1 : ℝ) * (T : ℝ)⌋₊ = T := by
      rw [one_mul]
      exact Nat.floor_natCast T
    have hmin : min ⌊(1 : ℝ) * (T : ℝ)⌋₊ (T - 1) = T - 1 := by
      rw [hfl]
      exact min_eq_right (Nat.sub_le T 1)
    have hcast : ((T : ℝ) - ((T - 1 : ℕ) : ℝ)) = 1 := by
      rw [Nat.cast_sub hT1, Nat.cast_one]
      ring
    have hT_succ : (T - 1) + 1 = T := Nat.sub_add_cancel hT1
    have hvec : continuousGreedyEulerVec f ℐ hℐ T =
        continuousGreedyEulerSeq f ℐ hℐ T ((T - 1) + 1) := by
      rw [continuousGreedyEulerVec_def, hT_succ]
    dsimp only
    rw [hmin, one_mul, hcast, hvec, continuousGreedyEulerSeq_succ, continuousGreedyEulerStep_def]

/-- On every closed subinterval `[j / T, (j + 1) / T]` (`j < T`), `continuousGreedyPiecewisePath`
coincides with the affine interpolation from `x_j` to `x_{j+1}`. -/
theorem continuousGreedyPiecewisePath_eq_on_subinterval (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) {T j : ℕ} (hj : j < T) {t : ℝ}
    (ht : t ∈ Set.Icc ((j : ℝ) / (T : ℝ)) (((j + 1 : ℕ) : ℝ) / (T : ℝ))) :
    continuousGreedyPiecewisePath f ℐ hℐ T t =
      continuousGreedyEulerSeq f ℐ hℐ T j +
        (t - (j : ℝ) / (T : ℝ)) •
          fun e ↦ if e ∈ continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T j)
            then (1 : ℝ) else 0 := by
  have hT_ne : T ≠ 0 := (lt_of_le_of_lt (Nat.zero_le j) hj).ne'
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT_ne)
  have hcoeff_eq : ∀ u : ℝ, (u * (T : ℝ) - (j : ℝ)) / (T : ℝ) = u - (j : ℝ) / (T : ℝ) := fun u ↦ by
    field_simp [hT_pos.ne']
  rw [continuousGreedyPiecewisePath_def, ite_eq_right_iff.mpr fun h ↦ absurd h hT_ne]
  rcases eq_or_lt_of_le ht.2 with ht_right | ht_lt
  · subst ht_right
    have hj1_le : j + 1 ≤ T := hj
    have hright : continuousGreedyEulerSeq f ℐ hℐ T j +
        ((((j + 1 : ℕ) : ℝ) / (T : ℝ)) - (j : ℝ) / (T : ℝ)) •
          (fun e ↦ if e ∈ continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T j)
            then (1 : ℝ) else 0) =
        continuousGreedyEulerSeq f ℐ hℐ T (j + 1) := by
      have hdiff : (((j + 1 : ℕ) : ℝ) / (T : ℝ)) - (j : ℝ) / (T : ℝ) = (1 : ℝ) / (T : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
        ring
      rw [hdiff, continuousGreedyEulerSeq_succ, continuousGreedyEulerStep_def]
    rcases lt_or_eq_of_le hj1_le with hj1_lt | hj1_eq
    · have hfl : ⌊(((j + 1 : ℕ) : ℝ) / (T : ℝ)) * (T : ℝ)⌋₊ = j + 1 := by
        rw [div_mul_cancel₀ _ hT_pos.ne']
        exact Nat.floor_natCast (j + 1)
      have hmin : min ⌊(((j + 1 : ℕ) : ℝ) / (T : ℝ)) * (T : ℝ)⌋₊ (T - 1) = j + 1 := by
        rw [hfl]
        exact min_eq_left (Nat.le_sub_one_of_lt hj1_lt)
      dsimp only
      rw [hmin, div_mul_cancel₀ _ hT_pos.ne', hright]
      simp
    · have ht_one : (((j + 1 : ℕ) : ℝ) / (T : ℝ)) = 1 := by
        rw [hj1_eq]
        exact div_self hT_pos.ne'
      have hfl : ⌊(((j + 1 : ℕ) : ℝ) / (T : ℝ)) * (T : ℝ)⌋₊ = T := by
        rw [ht_one, one_mul]
        exact Nat.floor_natCast T
      have hmin : min ⌊(((j + 1 : ℕ) : ℝ) / (T : ℝ)) * (T : ℝ)⌋₊ (T - 1) = T - 1 := by
        rw [hfl]
        exact min_eq_right (Nat.sub_le T 1)
      have hj_eq : j = T - 1 := Nat.eq_sub_of_add_eq hj1_eq
      dsimp only
      rw [hmin, ← hj_eq, hcoeff_eq]
  · have hlo : (j : ℝ) ≤ t * (T : ℝ) := (div_le_iff₀ hT_pos).mp ht.1
    have hhi : t * (T : ℝ) < (j : ℝ) + 1 := by
      have h := (lt_div_iff₀ hT_pos).mp ht_lt
      push_cast at h
      exact h
    have hfl : ⌊t * (T : ℝ)⌋₊ = j :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) hlo)).mpr ⟨hlo, hhi⟩
    have hmin : min ⌊t * (T : ℝ)⌋₊ (T - 1) = j := by
      rw [hfl]
      exact min_eq_left (Nat.le_sub_one_of_lt hj)
    dsimp only
    rw [hmin, hcoeff_eq]

/-- `continuousGreedyPiecewisePath f ℐ hℐ T` is continuous on `[0, 1]`. -/
theorem continuousOn_continuousGreedyPiecewisePath (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) :
    ContinuousOn (continuousGreedyPiecewisePath f ℐ hℐ T) (Set.Icc 0 1) := by
  rcases eq_or_ne T 0 with rfl | hT
  · rw [show continuousGreedyPiecewisePath f ℐ hℐ 0 = fun _ ↦ 0 from
      funext (continuousGreedyPiecewisePath_zero_steps f ℐ hℐ)]
    exact continuousOn_const
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    have hpref : ∀ m : ℕ, m ≤ T →
        ContinuousOn (continuousGreedyPiecewisePath f ℐ hℐ T) (Set.Icc 0 ((m : ℝ) / (T : ℝ))) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.cast_zero, zero_div, Set.Icc_self]
        exact continuousOn_singleton _ _
      | succ m ih =>
        intro hm
        have hm_lt : m < T := hm
        have hm_div_le : (m : ℝ) / (T : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (T : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) hT_pos.le
        have hzero_le : (0 : ℝ) ≤ (m : ℝ) / (T : ℝ) :=
          div_nonneg (Nat.cast_nonneg m) hT_pos.le
        have hunion : Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) / (T : ℝ)) =
            Set.Icc 0 ((m : ℝ) / (T : ℝ)) ∪
              Set.Icc ((m : ℝ) / (T : ℝ)) (((m + 1 : ℕ) : ℝ) / (T : ℝ)) :=
          (Set.Icc_union_Icc_eq_Icc hzero_le hm_div_le).symm
        rw [hunion]
        refine (ih hm_lt.le).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
        let aff : ℝ → E → ℝ := fun t ↦
          continuousGreedyEulerSeq f ℐ hℐ T m +
            (t - (m : ℝ) / (T : ℝ)) •
              fun e ↦ if e ∈ continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T m)
                then (1 : ℝ) else 0
        have haff_cont : Continuous aff := by
          refine continuous_pi fun e ↦ ?_
          dsimp only [aff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
        exact haff_cont.continuousOn.congr fun t ht ↦
          continuousGreedyPiecewisePath_eq_on_subinterval f ℐ hℐ hm_lt ht
    have hT_eq : ((T : ℝ) / (T : ℝ)) = 1 := div_self hT_pos.ne'
    simpa only [hT_eq] using hpref T le_rfl

/-- At every time `t ∈ [0, 1]`, `continuousGreedyPiecewisePath f ℐ hℐ T t` lies in `[0, 1]^E`. -/
theorem continuousGreedyPiecewisePath_mem_box (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) (T : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (e : E) :
    continuousGreedyPiecewisePath f ℐ hℐ T t e ∈ Set.Icc 0 1 := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    let j : ℕ := min ⌊t * (T : ℝ)⌋₊ (T - 1)
    have hj_lt : j < T := lt_of_le_of_lt (min_le_right _ _)
      (Nat.sub_lt (Nat.pos_of_ne_zero hT) zero_lt_one)
    have hj_le_fl : j ≤ ⌊t * (T : ℝ)⌋₊ := min_le_left _ _
    have hlo : (j : ℝ) / (T : ℝ) ≤ t := by
      rw [div_le_iff₀ hT_pos]
      exact (Nat.cast_le.mpr hj_le_fl).trans
        (Nat.floor_le (mul_nonneg ht.1 (Nat.cast_nonneg T)))
    have hhi : t ≤ ((j + 1 : ℕ) : ℝ) / (T : ℝ) := by
      rcases le_or_gt (T - 1) ⌊t * (T : ℝ)⌋₊ with hge | hlt
      · have hj_eq : j = T - 1 := min_eq_right hge
        have hj1 : ((j + 1 : ℕ) : ℝ) / (T : ℝ) = 1 := by
          rw [hj_eq, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hT)]
          exact div_self hT_pos.ne'
        rw [hj1]
        exact ht.2
      · have hj_eq : j = ⌊t * (T : ℝ)⌋₊ := min_eq_left hlt.le
        rw [le_div_iff₀ hT_pos, hj_eq, Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one (t * (T : ℝ))).le
    have hsub := continuousGreedyPiecewisePath_eq_on_subinterval f ℐ hℐ hj_lt ⟨hlo, hhi⟩
    have hxj := continuousGreedyEulerSeq_mem_box f ℐ hℐ hj_lt.le e
    have hxj1 := continuousGreedyEulerSeq_mem_box f ℐ hℐ (Nat.succ_le_of_lt hj_lt) e
    have hstep_nonneg : 0 ≤ t - (j : ℝ) / (T : ℝ) := sub_nonneg.mpr hlo
    have hstep_le : t - (j : ℝ) / (T : ℝ) ≤ (1 : ℝ) / (T : ℝ) := by
      have hdiff : ((j + 1 : ℕ) : ℝ) / (T : ℝ) - (j : ℝ) / (T : ℝ) = (1 : ℝ) / (T : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
        ring
      linarith
    rw [hsub, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases he : e ∈ continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T j)
    · simp only [he, ↓reduceIte, mul_one]
      have hxj1_eq : continuousGreedyEulerSeq f ℐ hℐ T (j + 1) e =
          continuousGreedyEulerSeq f ℐ hℐ T j e + (T : ℝ)⁻¹ := by
        rw [continuousGreedyEulerSeq_succ, continuousGreedyEulerStep_apply]
        simp [he]
      rw [one_div] at hstep_le
      exact ⟨by linarith [hxj.1], by linarith [hxj1.2, hxj1_eq]⟩
    · simp only [he, ↓reduceIte, mul_zero, add_zero]
      exact hxj

/-- If every subset in `ℐ` has cardinality at most `r`, then
`∑ e, continuousGreedyPiecewisePath f ℐ hℐ T t e ≤ r` for all `t ∈ [0, 1]`. -/
theorem sum_continuousGreedyPiecewisePath_le (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) {r : ℕ} (hr : ∀ I ∈ ℐ, I.card ≤ r) (T : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    ∑ e : E, continuousGreedyPiecewisePath f ℐ hℐ T t e ≤ (r : ℝ) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    let j : ℕ := min ⌊t * (T : ℝ)⌋₊ (T - 1)
    have hj_lt : j < T := lt_of_le_of_lt (min_le_right _ _)
      (Nat.sub_lt (Nat.pos_of_ne_zero hT) zero_lt_one)
    have hlo : (j : ℝ) / (T : ℝ) ≤ t := by
      rw [div_le_iff₀ hT_pos]
      exact (Nat.cast_le.mpr (min_le_left _ _)).trans
        (Nat.floor_le (mul_nonneg ht.1 (Nat.cast_nonneg T)))
    have hhi : t ≤ ((j + 1 : ℕ) : ℝ) / (T : ℝ) := by
      rcases le_or_gt (T - 1) ⌊t * (T : ℝ)⌋₊ with hge | hlt
      · have hj_eq : j = T - 1 := min_eq_right hge
        have hj1 : ((j + 1 : ℕ) : ℝ) / (T : ℝ) = 1 := by
          rw [hj_eq, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hT)]
          exact div_self hT_pos.ne'
        rw [hj1]; exact ht.2
      · have hj_eq : j = ⌊t * (T : ℝ)⌋₊ := min_eq_left hlt.le
        rw [le_div_iff₀ hT_pos, hj_eq, Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one (t * (T : ℝ))).le
    have hsub := continuousGreedyPiecewisePath_eq_on_subinterval f ℐ hℐ hj_lt ⟨hlo, hhi⟩
    have hstep_le : t - (j : ℝ) / (T : ℝ) ≤ (1 : ℝ) / (T : ℝ) := by
      have hdiff : ((j + 1 : ℕ) : ℝ) / (T : ℝ) - (j : ℝ) / (T : ℝ) = (1 : ℝ) / (T : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
        ring
      linarith
    rw [hsub]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    set Ij := continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T j)
    have hsum_j := sum_continuousGreedyEulerSeq_le f ℐ hℐ hr T j
    have hIj_card : (Ij.card : ℝ) ≤ (r : ℝ) :=
      Nat.cast_le.mpr (hr Ij (continuousGreedyBestSet_mem f ℐ hℐ _))
    have hmul1 : (t - (j : ℝ) / (T : ℝ)) * (Ij.card : ℝ) ≤ (t - (j : ℝ) / (T : ℝ)) * (r : ℝ) :=
      mul_le_mul_of_nonneg_left hIj_card (sub_nonneg.mpr hlo)
    have hmul2 : (t - (j : ℝ) / (T : ℝ)) * (r : ℝ) ≤ ((1 : ℝ) / (T : ℝ)) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right hstep_le (Nat.cast_nonneg r)
    have hj1_le : (((j + 1 : ℕ) : ℝ) / (T : ℝ)) ≤ 1 :=
      (div_le_one hT_pos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hj_lt))
    have hcast : (((j + 1 : ℕ) : ℝ) / (T : ℝ)) * (r : ℝ) =
        ((j : ℝ) / (T : ℝ)) * (r : ℝ) + ((1 : ℝ) / (T : ℝ)) * (r : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_div, add_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) r]

/-- On each open subinterval `(j / T, (j + 1) / T)` (`j < T`), `continuousGreedyPiecewisePath`
is differentiable with derivative equal to the indicator vector of the `j`-th greedy subset. -/
theorem hasDerivAt_continuousGreedyPiecewisePath (f : Finset E → ℝ) (ℐ : Finset (Finset E))
    (hℐ : ℐ.Nonempty) {T j : ℕ} (hj : j < T) {t : ℝ}
    (ht : t ∈ Set.Ioo ((j : ℝ) / (T : ℝ)) (((j + 1 : ℕ) : ℝ) / (T : ℝ))) :
    HasDerivAt (continuousGreedyPiecewisePath f ℐ hℐ T)
      (fun e ↦ if e ∈ continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T j)
        then (1 : ℝ) else 0) t := by
  let ind : E → ℝ :=
    fun e ↦ if e ∈ continuousGreedyBestSet f ℐ hℐ (continuousGreedyEulerSeq f ℐ hℐ T j)
      then (1 : ℝ) else 0
  let aff : ℝ → E → ℝ := fun u ↦
    continuousGreedyEulerSeq f ℐ hℐ T j + (u - (j : ℝ) / (T : ℝ)) • ind
  have haff : HasDerivAt aff ind t := by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - (j : ℝ) / (T : ℝ)) 1 t :=
      (hasDerivAt_id t).sub_const _
    simpa [aff] using (hsub.smul_const ind).const_add (continuousGreedyEulerSeq f ℐ hℐ T j)
  refine haff.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact continuousGreedyPiecewisePath_eq_on_subinterval f ℐ hℐ hj (Set.Ioo_subset_Icc_self hu)

end PiecewisePath

end Optimization

namespace IsPolymatroidFn

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Piecewise-Linear Continuous Greedy Approximation Theorem**: the endpoint `t = 1` of the
explicit continuous piecewise-linear trajectory `Optimization.continuousGreedyPiecewisePath`
achieves `(1 - Real.exp (-1)) * f O - (r^2 * maxSing) / (2 * T)` for every `O ∈ ℐ`. -/
theorem continuousGreedy_piecewise_ode_approx {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    (ℐ : Finset (Finset E)) (hℐ : ℐ.Nonempty) {r : ℕ} (hr : ∀ S ∈ ℐ, S.card ≤ r)
    {maxSing : ℝ} (hmax : 0 ≤ maxSing) (hsing : ∀ S ∈ ℐ, ∀ s ∈ S, f {s} ≤ maxSing)
    {T : ℕ} (hT : 1 ≤ T) {O : Finset E} (hO : O ∈ ℐ) :
    (1 - Real.exp (-1)) * f O - ((r : ℝ) ^ 2 * maxSing) / (2 * (T : ℝ)) ≤
      Optimization.multilinearExtension f
        (Optimization.continuousGreedyPiecewisePath f ℐ hℐ T 1) := by
  rw [Optimization.continuousGreedyPiecewisePath_at_one]
  exact hf.continuousGreedyEuler_approx ℐ hℐ hr hmax hsing hT hO

end IsPolymatroidFn

/-! ### Explicit `Fin 2` non-vacuity witness -/

namespace Optimization

/-- Rank-one uniform matroid feasible family `{∅, {0}, {1}}` on `Fin 2`. -/
@[expose] def rankOneFamilyFinTwo : Finset (Finset (Fin 2)) := {∅, {0}, {1}}

/-- `rankOneFamilyFinTwo` is nonempty. -/
theorem rankOneFamilyFinTwo_nonempty : rankOneFamilyFinTwo.Nonempty := by decide

private lemma continuousGreedyBestSet_uniformCapOneRealFinTwo_zero :
    continuousGreedyBestSet uniformCapOneRealFinTwo rankOneFamilyFinTwo
      rankOneFamilyFinTwo_nonempty 0 ∈
      ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))) := by
  have hmem := continuousGreedyBestSet_mem uniformCapOneRealFinTwo rankOneFamilyFinTwo
    rankOneFamilyFinTwo_nonempty 0
  have hmax := le_sum_partialDeriv_continuousGreedyBestSet uniformCapOneRealFinTwo
    rankOneFamilyFinTwo rankOneFamilyFinTwo_nonempty 0 (O := {0}) (by decide)
  set I₀ := continuousGreedyBestSet uniformCapOneRealFinTwo rankOneFamilyFinTwo
    rankOneFamilyFinTwo_nonempty 0
  simp only [rankOneFamilyFinTwo, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  rcases hmem with h | h | h
  · exfalso
    rw [h] at hmax
    have hd := (multilinearPartialDeriv_uniformCapOneRealFinTwo 0).1
    simp only [Finset.sum_empty, Finset.sum_singleton, Pi.zero_apply, sub_zero] at hmax hd
    linarith
  · exact Or.inl h
  · exact Or.inr h

/-- On `uniformCapOneRealFinTwo` over `rankOneFamilyFinTwo`, the `2`-step Euler trajectory
attains the exact maximum value `1`. -/
theorem multilinearExtension_continuousGreedyEulerVec_uniformCapOneRealFinTwo :
    multilinearExtension uniformCapOneRealFinTwo
      (continuousGreedyEulerVec uniformCapOneRealFinTwo rankOneFamilyFinTwo
        rankOneFamilyFinTwo_nonempty 2) = 1 := by
  rw [continuousGreedyEulerVec_def, continuousGreedyEulerSeq_succ,
    continuousGreedyEulerSeq_succ, continuousGreedyEulerSeq_zero]
  have hI₀ := continuousGreedyBestSet_uniformCapOneRealFinTwo_zero
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI₀
  rcases hI₀ with hI₀ | hI₀
  · have hx₁ : continuousGreedyEulerStep uniformCapOneRealFinTwo rankOneFamilyFinTwo
        rankOneFamilyFinTwo_nonempty 2 0 = (![1 / 2, 0] : Fin 2 → ℝ) := by
      ext e
      fin_cases e <;> simp [continuousGreedyEulerStep_apply, hI₀]
    rw [hx₁]
    have hI₁ : continuousGreedyBestSet uniformCapOneRealFinTwo rankOneFamilyFinTwo
        rankOneFamilyFinTwo_nonempty (![1 / 2, 0] : Fin 2 → ℝ) = {0} := by
      have hmem := continuousGreedyBestSet_mem uniformCapOneRealFinTwo rankOneFamilyFinTwo
        rankOneFamilyFinTwo_nonempty (![1 / 2, 0] : Fin 2 → ℝ)
      have hmax := le_sum_partialDeriv_continuousGreedyBestSet uniformCapOneRealFinTwo
        rankOneFamilyFinTwo rankOneFamilyFinTwo_nonempty (![1 / 2, 0] : Fin 2 → ℝ)
        (O := {0}) (by decide)
      set I₁ := continuousGreedyBestSet uniformCapOneRealFinTwo rankOneFamilyFinTwo
        rankOneFamilyFinTwo_nonempty (![1 / 2, 0] : Fin 2 → ℝ)
      simp only [rankOneFamilyFinTwo, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hd := multilinearPartialDeriv_uniformCapOneRealFinTwo (![1 / 2, 0] : Fin 2 → ℝ)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd
      rcases hmem with h | h | h
      · exfalso
        rw [h] at hmax
        simp only [Finset.sum_empty, Finset.sum_singleton] at hmax
        linarith
      · exact h
      · exfalso
        rw [h] at hmax
        simp only [Finset.sum_singleton] at hmax
        linarith
    have hx₂ : continuousGreedyEulerStep uniformCapOneRealFinTwo rankOneFamilyFinTwo
        rankOneFamilyFinTwo_nonempty 2 (![1 / 2, 0] : Fin 2 → ℝ) = (![1, 0] : Fin 2 → ℝ) := by
      ext e
      rw [continuousGreedyEulerStep_apply, hI₁]
      (fin_cases e <;> simp)
      norm_num
    rw [hx₂, multilinearExtension_uniformCapOneRealFinTwo]
    norm_num
  · have hx₁ : continuousGreedyEulerStep uniformCapOneRealFinTwo rankOneFamilyFinTwo
        rankOneFamilyFinTwo_nonempty 2 0 = (![0, 1 / 2] : Fin 2 → ℝ) := by
      ext e
      fin_cases e <;> simp [continuousGreedyEulerStep_apply, hI₀]
    rw [hx₁]
    have hI₁ : continuousGreedyBestSet uniformCapOneRealFinTwo rankOneFamilyFinTwo
        rankOneFamilyFinTwo_nonempty (![0, 1 / 2] : Fin 2 → ℝ) = {1} := by
      have hmem := continuousGreedyBestSet_mem uniformCapOneRealFinTwo rankOneFamilyFinTwo
        rankOneFamilyFinTwo_nonempty (![0, 1 / 2] : Fin 2 → ℝ)
      have hmax := le_sum_partialDeriv_continuousGreedyBestSet uniformCapOneRealFinTwo
        rankOneFamilyFinTwo rankOneFamilyFinTwo_nonempty (![0, 1 / 2] : Fin 2 → ℝ)
        (O := {1}) (by decide)
      set I₁ := continuousGreedyBestSet uniformCapOneRealFinTwo rankOneFamilyFinTwo
        rankOneFamilyFinTwo_nonempty (![0, 1 / 2] : Fin 2 → ℝ)
      simp only [rankOneFamilyFinTwo, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hd := multilinearPartialDeriv_uniformCapOneRealFinTwo (![0, 1 / 2] : Fin 2 → ℝ)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd
      rcases hmem with h | h | h
      · exfalso
        rw [h] at hmax
        simp only [Finset.sum_empty, Finset.sum_singleton] at hmax
        linarith
      · exfalso
        rw [h] at hmax
        simp only [Finset.sum_singleton] at hmax
        linarith
      · exact h
    have hx₂ : continuousGreedyEulerStep uniformCapOneRealFinTwo rankOneFamilyFinTwo
        rankOneFamilyFinTwo_nonempty 2 (![0, 1 / 2] : Fin 2 → ℝ) = (![0, 1] : Fin 2 → ℝ) := by
      ext e
      rw [continuousGreedyEulerStep_apply, hI₁]
      (fin_cases e <;> simp)
      norm_num
    rw [hx₂, multilinearExtension_uniformCapOneRealFinTwo]
    norm_num

/-- Non-vacuity witness on `Fin 2`: `uniformCapOneRealFinTwo` and `rankOneFamilyFinTwo` jointly
satisfy all hypotheses of `IsPolymatroidFn.continuousGreedyEuler_approx` with `r = 1`,
`maxSing = 1`, and `T = 2`, achieving the exact optimum `1`. -/
theorem exists_isPolymatroidFn_continuousGreedyEuler_witness :
    ∃ (ℐ : Finset (Finset (Fin 2))) (hℐ : ℐ.Nonempty),
      (∀ S ∈ ℐ, S.card ≤ 1) ∧
      (∀ S ∈ ℐ, ∀ s ∈ S, uniformCapOneRealFinTwo {s} ≤ 1) ∧
      (1 - Real.exp (-1)) * uniformCapOneRealFinTwo {0} -
          ((1 : ℝ) ^ 2 * 1) / (2 * (2 : ℕ)) ≤
        multilinearExtension uniformCapOneRealFinTwo
          (continuousGreedyEulerVec uniformCapOneRealFinTwo ℐ hℐ 2) := by
  refine ⟨rankOneFamilyFinTwo, rankOneFamilyFinTwo_nonempty, ?_, ?_, ?_⟩
  · intro S hS
    simp only [rankOneFamilyFinTwo, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl <;> decide
  · intro S _ s _
    simp [uniformCapOneRealFinTwo_apply]
  · rw [multilinearExtension_continuousGreedyEulerVec_uniformCapOneRealFinTwo]
    have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
    simp only [uniformCapOneRealFinTwo_apply, Finset.card_singleton, Nat.cast_one, min_self]
    norm_num
    linarith

end Optimization

end
