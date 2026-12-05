module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Absorbing Continuous-Time Markov Chains, Tilted Semigroups, and Uniformization

Honest continuous-time Markov chain (CTMC) transition functions on `Option C` (`none` absorbing,
`some i` transient): survival and conditional state laws, tilted transient semigroups,
Kingman--Vere-Jones $\lambda$-classification and $\lambda$-(sub)invariance, bounded-rate Poisson
uniformization, Kolmogorov backward/forward differential equations, bounded backward-ODE
uniqueness, and the pure-killing witness on `Unit`.

## Main declarations

- `ProbabilityTheory.IsHonestAbsorbingCTMC`,
  `ProbabilityTheory.IsHonestAbsorbingCTMC.transient_chapman_kolmogorov`,
  `ProbabilityTheory.absorbingSurvivalProb`, `ProbabilityTheory.absorbingCondProb`,
  `ProbabilityTheory.IsIrreducibleTransient`, `ProbabilityTheory.IsAlmostSurelyAbsorbed`,
  `ProbabilityTheory.tiltedTransientSemigroup`,
  `ProbabilityTheory.IsHonestAbsorbingCTMC.tiltedTransientSemigroup_add`
- `ProbabilityTheory.HasDecayParameter`, `ProbabilityTheory.IsLambdaTransient`,
  `ProbabilityTheory.IsLambdaRecurrent`, `ProbabilityTheory.IsLambdaInvariantMeasure`,
  `ProbabilityTheory.IsLambdaInvariantVector`, `ProbabilityTheory.IsLambdaSubinvariantMeasure`,
  `ProbabilityTheory.IsLambdaSubinvariantVector`, `ProbabilityTheory.IsReversibleTransient`,
  `ProbabilityTheory.IsAbsorbingQMatrix`, `ProbabilityTheory.IsQSubinvariantMeasure`,
  `ProbabilityTheory.IsQSubinvariantVector`, `ProbabilityTheory.IsQInvariantMeasure`,
  `ProbabilityTheory.IsQInvariantVector`
- `ProbabilityTheory.uniformizedStep`, `ProbabilityTheory.discreteIterKernel`,
  `ProbabilityTheory.ctmcOfBoundedQ`, `ProbabilityTheory.isHonestAbsorbingCTMC_ctmcOfBoundedQ`,
  `ProbabilityTheory.hasDerivAt_ctmcOfBoundedQ_backward`,
  `ProbabilityTheory.hasDerivWithinAt_ctmcOfBoundedQ_backward`,
  `ProbabilityTheory.hasDerivAt_ctmcOfBoundedQ_forward`,
  `ProbabilityTheory.hasDerivWithinAt_ctmcOfBoundedQ_forward`,
  `ProbabilityTheory.eq_zero_of_bounded_backward_ode`,
  `ProbabilityTheory.eq_ctmcOfBoundedQ_of_backward_ode`,
  `ProbabilityTheory.ctmcOfBoundedQ_congr_rate`,
  `ProbabilityTheory.isIrreducibleTransient_ctmcOfBoundedQ_of_reflTransGen`,
  `ProbabilityTheory.pureKillingQ`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

private lemma tsum_option_eq {C : Type*} {f : Option C → ℝ} (hf : Summable f) :
    (∑' y : Option C, f y) = f none + ∑' j : C, f (some j) := by
  classical
  rw [hf.tsum_eq_add_tsum_ite none]
  congr 1
  have h1 : (∑' j : C, f (some j)) = ∑' j : C, (if some j = none then 0 else f (some j)) :=
    tsum_congr fun j ↦ by simp only [reduceCtorEq, ↓reduceIte]
  rw [h1]
  exact ((Option.some_injective C).tsum_eq fun y hy ↦ by
    cases y with
    | none =>
      simp only [Function.mem_support, ↓reduceIte] at hy
      exact (hy rfl).elim
    | some j => exact ⟨j, rfl⟩).symm

/-! ### 1. Honest Absorbing Continuous-Time Markov Chains -/

section HonestAbsorbingCTMC

variable {C : Type*}

/-- Honest absorbing continuous-time Markov chain transition function on `Option C`. -/
def IsHonestAbsorbingCTMC (P : ℝ → Option C → Option C → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ x y, 0 ≤ P t x y) ∧ (∀ t ≥ 0, ∀ x, HasSum (P t x) 1) ∧
  (∀ x y, P 0 x y = ({x} : Set (Option C)).indicator 1 y) ∧
  (∀ t ≥ 0, ∀ s ≥ 0, ∀ x z, P (t + s) x z = ∑' y, P t x y * P s y z) ∧
  (∀ x, Tendsto (fun t ↦ P t x x) (𝓝[≥] 0) (𝓝 1)) ∧ (∀ t ≥ 0, P t none none = 1)

lemma isHonestAbsorbingCTMC_def (P : ℝ → Option C → Option C → ℝ) :
    IsHonestAbsorbingCTMC P = ((∀ t ≥ 0, ∀ x y, 0 ≤ P t x y) ∧ (∀ t ≥ 0, ∀ x, HasSum (P t x) 1) ∧
      (∀ x y, P 0 x y = ({x} : Set (Option C)).indicator 1 y) ∧
      (∀ t ≥ 0, ∀ s ≥ 0, ∀ x z, P (t + s) x z = ∑' y, P t x y * P s y z) ∧
      (∀ x, Tendsto (fun t ↦ P t x x) (𝓝[≥] 0) (𝓝 1)) ∧ (∀ t ≥ 0, P t none none = 1)) := rfl

lemma isHonestAbsorbingCTMC_iff {P : ℝ → Option C → Option C → ℝ} :
    IsHonestAbsorbingCTMC P ↔ (∀ t ≥ 0, ∀ x y, 0 ≤ P t x y) ∧ (∀ t ≥ 0, ∀ x, HasSum (P t x) 1) ∧
      (∀ x y, P 0 x y = ({x} : Set (Option C)).indicator 1 y) ∧
      (∀ t ≥ 0, ∀ s ≥ 0, ∀ x z, P (t + s) x z = ∑' y, P t x y * P s y z) ∧
      (∀ x, Tendsto (fun t ↦ P t x x) (𝓝[≥] 0) (𝓝 1)) ∧ (∀ t ≥ 0, P t none none = 1) := Iff.rfl

section Projections

variable {P : ℝ → Option C → Option C → ℝ}

/-- Transition probabilities of an honest absorbing CTMC are nonnegative for $t \ge 0$. -/
lemma IsHonestAbsorbingCTMC.nonneg (hP : IsHonestAbsorbingCTMC P) {t : ℝ} (ht : 0 ≤ t)
    (x y : Option C) : 0 ≤ P t x y := hP.1 t ht x y

/-- Each row of an honest absorbing CTMC sums to $1$ for $t \ge 0$. -/
lemma IsHonestAbsorbingCTMC.hasSum_one (hP : IsHonestAbsorbingCTMC P) {t : ℝ} (ht : 0 ≤ t)
    (x : Option C) : HasSum (P t x) 1 := hP.2.1 t ht x

/-- Total row sum $\sum_y P_t(x, y) = 1$ for an honest absorbing CTMC and $t \ge 0$. -/
lemma IsHonestAbsorbingCTMC.tsum_eq_one (hP : IsHonestAbsorbingCTMC P) {t : ℝ} (ht : 0 ≤ t)
    (x : Option C) : ∑' y, P t x y = 1 := (hP.hasSum_one ht x).tsum_eq

/-- At $t = 0$, the transition matrix of an honest absorbing CTMC is the Kronecker identity. -/
lemma IsHonestAbsorbingCTMC.zero_time (hP : IsHonestAbsorbingCTMC P) (x y : Option C) :
    P 0 x y = ({x} : Set (Option C)).indicator 1 y := hP.2.2.1 x y

/-- Diagonal initial value $P_0(x, x) = 1$. -/
lemma IsHonestAbsorbingCTMC.zero_time_self (hP : IsHonestAbsorbingCTMC P) (x : Option C) :
    P 0 x x = 1 := by simp only [hP.zero_time, indicator_of_mem (mem_singleton x), Pi.one_apply]

/-- Off-diagonal initial value $P_0(x, y) = 0$ for $x \ne y$. -/
lemma IsHonestAbsorbingCTMC.zero_time_of_ne (hP : IsHonestAbsorbingCTMC P) {x y : Option C}
    (hxy : x ≠ y) : P 0 x y = 0 := by
  simp only [hP.zero_time, indicator_of_notMem (mem_singleton_iff.not.mpr hxy.symm)]

/-- Chapman--Kolmogorov equation on `Option C` for $t, s \ge 0$. -/
lemma IsHonestAbsorbingCTMC.chapman_kolmogorov (hP : IsHonestAbsorbingCTMC P) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (x z : Option C) :
    P (t + s) x z = ∑' y, P t x y * P s y z := hP.2.2.2.1 t ht s hs x z

/-- Standard right-continuity $\lim_{t \to 0^+} P_t(x, x) = 1$ at $t = 0$. -/
lemma IsHonestAbsorbingCTMC.tendsto_zero_right (hP : IsHonestAbsorbingCTMC P) (x : Option C) :
    Tendsto (fun t ↦ P t x x) (𝓝[≥] 0) (𝓝 1) := hP.2.2.2.2.1 x

/-- Cemetery state `none` is absorbing: $P_t(\mathrm{none}, \mathrm{none}) = 1$ for $t \ge 0$. -/
lemma IsHonestAbsorbingCTMC.absorbing_none (hP : IsHonestAbsorbingCTMC P) {t : ℝ} (ht : 0 ≤ t) :
    P t none none = 1 := hP.2.2.2.2.2 t ht

/-- Every transition probability of an honest absorbing CTMC is at most $1$ for $t \ge 0$. -/
theorem IsHonestAbsorbingCTMC.le_one (hP : IsHonestAbsorbingCTMC P) {t : ℝ} (ht : 0 ≤ t)
    (x y : Option C) : P t x y ≤ 1 := by
  classical
  simpa only [Finset.sum_singleton] using sum_le_hasSum ({y} : Finset (Option C))
    (fun z _ ↦ hP.nonneg ht x z) (hP.hasSum_one ht x)

/-- Transitions out of `none` into any transient state `some j` vanish for all $t \ge 0$. -/
theorem IsHonestAbsorbingCTMC.absorbing_none_some (hP : IsHonestAbsorbingCTMC P) {t : ℝ}
    (ht : 0 ≤ t) (j : C) : P t none (some j) = 0 := by
  classical
  have hle := sum_le_hasSum ({none, some j} : Finset (Option C))
    (fun z _ ↦ hP.nonneg ht none z) (hP.hasSum_one ht none)
  rw [Finset.sum_pair (Option.some_ne_none j).symm, hP.absorbing_none ht] at hle
  linarith [hP.nonneg ht none (some j)]

/-- Transient row summability for any `i : C` and $t \ge 0$. -/
theorem IsHonestAbsorbingCTMC.summable_transient (hP : IsHonestAbsorbingCTMC P) {t : ℝ}
    (ht : 0 ≤ t) (i : C) : Summable fun j : C ↦ P t (some i) (some j) :=
  (hP.hasSum_one ht (some i)).summable.comp_injective (Option.some_injective C)

/-- Transient sub-Markov Chapman--Kolmogorov equation on `C` for $t, s \ge 0$. -/
theorem IsHonestAbsorbingCTMC.transient_chapman_kolmogorov (hP : IsHonestAbsorbingCTMC P)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (i k : C) :
    P (t + s) (some i) (some k) = ∑' j : C, P t (some i) (some j) * P s (some j) (some k) := by
  have hprod_sum : Summable fun y : Option C ↦ P t (some i) y * P s y (some k) := by
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hP.nonneg ht _ _) (hP.nonneg hs _ _))
      (fun y ↦ ?_) (hP.hasSum_one ht (some i)).summable
    calc P t (some i) y * P s y (some k)
        ≤ P t (some i) y * 1 :=
          mul_le_mul_of_nonneg_left (hP.le_one hs y (some k)) (hP.nonneg ht (some i) y)
      _ = P t (some i) y := mul_one _
  rw [hP.chapman_kolmogorov ht hs (some i) (some k), tsum_option_eq hprod_sum,
    hP.absorbing_none_some hs k, mul_zero, zero_add]

end Projections
end HonestAbsorbingCTMC

/-! ### 2. Survival Probability, Conditional Distribution, Irreducibility, and Tilted Semigroup -/

section SurvivalAndTiltedSemigroup

variable {C : Type*}

/-- Survival probability $1 - P_t(\mathrm{some}\,i, \mathrm{none})$ from transient state `i : C`. -/
noncomputable def absorbingSurvivalProb (P : ℝ → Option C → Option C → ℝ) (i : C) (t : ℝ) : ℝ :=
  1 - P t (some i) none

lemma absorbingSurvivalProb_def (P : ℝ → Option C → Option C → ℝ) :
    absorbingSurvivalProb P = fun i t ↦ 1 - P t (some i) none := rfl

@[simp, grind =] lemma absorbingSurvivalProb_apply (P : ℝ → Option C → Option C → ℝ) (i : C)
    (t : ℝ) : absorbingSurvivalProb P i t = 1 - P t (some i) none := rfl

/-- For an honest absorbing CTMC and $t \ge 0$, survival probability equals total transient mass. -/
theorem IsHonestAbsorbingCTMC.absorbingSurvivalProb_eq_tsum {P : ℝ → Option C → Option C → ℝ}
    (hP : IsHonestAbsorbingCTMC P) {t : ℝ} (ht : 0 ≤ t) (i : C) :
    absorbingSurvivalProb P i t = ∑' j : C, P t (some i) (some j) := by
  have h1 := hP.tsum_eq_one ht (some i)
  rw [tsum_option_eq (hP.hasSum_one ht (some i)).summable] at h1
  rw [absorbingSurvivalProb_apply]; linarith

/-- At $t = 0$, survival probability from any transient state is $1$. -/
theorem IsHonestAbsorbingCTMC.absorbingSurvivalProb_zero {P : ℝ → Option C → Option C → ℝ}
    (hP : IsHonestAbsorbingCTMC P) (i : C) : absorbingSurvivalProb P i 0 = 1 := by
  rw [absorbingSurvivalProb_apply, hP.zero_time_of_ne (Option.some_ne_none i), sub_zero]

/-- Survival probability is nonnegative for $t \ge 0$. -/
theorem IsHonestAbsorbingCTMC.absorbingSurvivalProb_nonneg {P : ℝ → Option C → Option C → ℝ}
    (hP : IsHonestAbsorbingCTMC P) {t : ℝ} (ht : 0 ≤ t) (i : C) :
    0 ≤ absorbingSurvivalProb P i t := by
  rw [absorbingSurvivalProb_apply]; linarith [hP.le_one ht (some i) none]

/-- Survival probability is at most $1$ for $t \ge 0$. -/
theorem IsHonestAbsorbingCTMC.absorbingSurvivalProb_le_one {P : ℝ → Option C → Option C → ℝ}
    (hP : IsHonestAbsorbingCTMC P) {t : ℝ} (ht : 0 ≤ t) (i : C) :
    absorbingSurvivalProb P i t ≤ 1 := by
  rw [absorbingSurvivalProb_apply]; linarith [hP.nonneg ht (some i) none]

/-- Survival probability $t \mapsto \mathbb{P}_i(T_0 > t)$ is nonincreasing on $[0, \infty)$. -/
theorem IsHonestAbsorbingCTMC.antitoneOn_absorbingSurvivalProb {P : ℝ → Option C → Option C → ℝ}
    (hP : IsHonestAbsorbingCTMC P) (i : C) : AntitoneOn (absorbingSurvivalProb P i) (Ici 0) := by
  intro t ht u _ htu
  have hs : 0 ≤ u - t := sub_nonneg.mpr htu
  rw [absorbingSurvivalProb_apply, absorbingSurvivalProb_apply, show u = t + (u - t) by ring,
    hP.chapman_kolmogorov ht hs (some i) none]
  have hsum : Summable fun y : Option C ↦ P t (some i) y * P (u - t) y none := by
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hP.nonneg ht _ _) (hP.nonneg hs _ _))
      (fun y ↦ ?_) (hP.hasSum_one ht (some i)).summable
    calc P t (some i) y * P (u - t) y none
        ≤ P t (some i) y * 1 :=
          mul_le_mul_of_nonneg_left (hP.le_one hs y none) (hP.nonneg ht (some i) y)
      _ = P t (some i) y := mul_one _
  have hle := hsum.le_tsum none (fun y _ ↦ mul_nonneg (hP.nonneg ht _ _) (hP.nonneg hs _ _))
  rw [hP.absorbing_none hs, mul_one] at hle; linarith

/-- Conditional state distribution $\mathbb{P}_i(X_t = j \mid T_0 > t)$ on `C`. -/
noncomputable def absorbingCondProb (P : ℝ → Option C → Option C → ℝ) (i j : C) (t : ℝ) : ℝ :=
  P t (some i) (some j) / absorbingSurvivalProb P i t

lemma absorbingCondProb_def (P : ℝ → Option C → Option C → ℝ) :
    absorbingCondProb P = fun i j t ↦ P t (some i) (some j) / absorbingSurvivalProb P i t := rfl

@[simp, grind =] lemma absorbingCondProb_apply (P : ℝ → Option C → Option C → ℝ) (i j : C)
    (t : ℝ) : absorbingCondProb P i j t = P t (some i) (some j) / absorbingSurvivalProb P i t := rfl

/-- When $t \ge 0$ and survival probability from `i` is positive, `absorbingCondProb P i · t` sums
to $1$ over `C`. -/
theorem IsHonestAbsorbingCTMC.hasSum_absorbingCondProb_one {P : ℝ → Option C → Option C → ℝ}
    (hP : IsHonestAbsorbingCTMC P) {t : ℝ} (ht : 0 ≤ t) {i : C}
    (hpos : 0 < absorbingSurvivalProb P i t) :
    HasSum (fun j : C ↦ absorbingCondProb P i j t) 1 := by
  have htsum : HasSum (fun j : C ↦ P t (some i) (some j)) (absorbingSurvivalProb P i t) := by
    rw [hP.absorbingSurvivalProb_eq_tsum ht i]; exact (hP.summable_transient ht i).hasSum
  simpa only [absorbingCondProb_apply, div_self hpos.ne'] using
    htsum.div_const (absorbingSurvivalProb P i t)

/-- Transient irreducibility: every pair of transient states communicates for all $t > 0$. -/
def IsIrreducibleTransient (P : ℝ → Option C → Option C → ℝ) : Prop :=
  ∀ i j : C, ∀ t > 0, 0 < P t (some i) (some j)

lemma isIrreducibleTransient_def (P : ℝ → Option C → Option C → ℝ) :
    IsIrreducibleTransient P = (∀ i j : C, ∀ t > 0, 0 < P t (some i) (some j)) := rfl

lemma isIrreducibleTransient_iff {P : ℝ → Option C → Option C → ℝ} :
    IsIrreducibleTransient P ↔ ∀ i j : C, ∀ t > 0, 0 < P t (some i) (some j) := Iff.rfl

/-- Under transient irreducibility, survival probability from every `i : C` is positive for
$t \ge 0$. -/
theorem IsHonestAbsorbingCTMC.absorbingSurvivalProb_pos {P : ℝ → Option C → Option C → ℝ}
    (hP : IsHonestAbsorbingCTMC P) (hirr : IsIrreducibleTransient P) (i : C) {t : ℝ} (ht : 0 ≤ t) :
    0 < absorbingSurvivalProb P i t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [hP.absorbingSurvivalProb_zero]; exact zero_lt_one
  · rw [hP.absorbingSurvivalProb_eq_tsum ht i]
    exact lt_of_lt_of_le (hirr i i t ht_pos)
      ((hP.summable_transient ht i).le_tsum i fun j _ ↦ hP.nonneg ht (some i) (some j))

/-- Almost sure absorption (evanescence): survival probability from every `i : C` tends to $0$. -/
def IsAlmostSurelyAbsorbed (P : ℝ → Option C → Option C → ℝ) : Prop :=
  ∀ i : C, Tendsto (absorbingSurvivalProb P i) atTop (𝓝 0)

lemma isAlmostSurelyAbsorbed_def (P : ℝ → Option C → Option C → ℝ) :
    IsAlmostSurelyAbsorbed P = ∀ i : C, Tendsto (absorbingSurvivalProb P i) atTop (𝓝 0) := rfl

lemma isAlmostSurelyAbsorbed_iff {P : ℝ → Option C → Option C → ℝ} :
    IsAlmostSurelyAbsorbed P ↔ ∀ i : C, Tendsto (absorbingSurvivalProb P i) atTop (𝓝 0) := Iff.rfl

/-- Exponentially tilted transient semigroup $G^{(\lambda)}_t(i, j) = e^{\lambda t} P_t(i, j)$. -/
noncomputable def tiltedTransientSemigroup (P : ℝ → Option C → Option C → ℝ)
    (lam t : ℝ) (i j : C) : ℝ :=
  Real.exp (lam * t) * P t (some i) (some j)

lemma tiltedTransientSemigroup_def (P : ℝ → Option C → Option C → ℝ) :
    tiltedTransientSemigroup P = fun lam t i j ↦ Real.exp (lam * t) * P t (some i) (some j) := rfl

@[simp, grind =] lemma tiltedTransientSemigroup_apply (P : ℝ → Option C → Option C → ℝ)
    (lam t : ℝ) (i j : C) :
    tiltedTransientSemigroup P lam t i j = Real.exp (lam * t) * P t (some i) (some j) := rfl

/-- Exact semigroup property $G^{(\lambda)}_{t+s} = G^{(\lambda)}_t G^{(\lambda)}_s$. -/
theorem IsHonestAbsorbingCTMC.tiltedTransientSemigroup_add {P : ℝ → Option C → Option C → ℝ}
    (hP : IsHonestAbsorbingCTMC P) (lam : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (i k : C) :
    tiltedTransientSemigroup P lam (t + s) i k =
      ∑' j : C, tiltedTransientSemigroup P lam t i j * tiltedTransientSemigroup P lam s j k := by
  have hpt : ∀ j : C, tiltedTransientSemigroup P lam t i j * tiltedTransientSemigroup P lam s j k =
      Real.exp (lam * (t + s)) * (P t (some i) (some j) * P s (some j) (some k)) := fun j ↦ by
    rw [tiltedTransientSemigroup_apply, tiltedTransientSemigroup_apply, mul_add, Real.exp_add]; ring
  simp_rw [hpt, tsum_mul_left, ← hP.transient_chapman_kolmogorov ht hs i k,
    tiltedTransientSemigroup_apply]

end SurvivalAndTiltedSemigroup

/-! ### 3. Kingman--Vere-Jones $\lambda$-Classification, (Sub)Invariance, and $Q$-Matrices -/

section LambdaClassificationAndGenerators

variable {C : Type*}

/-- Common Kingman decay parameter $\lambda \ge 0$ on `C`. Intended for use on irreducible
transient semigroups (where $P_t(\mathrm{some}\,i, \mathrm{some}\,j) > 0$ for all $t > 0$,
avoiding the convention $\log 0 = 0$). -/
def HasDecayParameter (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ i j : C, Tendsto (fun t ↦ Real.log (P t (some i) (some j)) / t) atTop (𝓝 (-lam))

lemma hasDecayParameter_def (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) :
    HasDecayParameter P lam = (0 ≤ lam ∧
      ∀ i j : C, Tendsto (fun t ↦ Real.log (P t (some i) (some j)) / t) atTop (𝓝 (-lam))) := rfl

lemma hasDecayParameter_iff {P : ℝ → Option C → Option C → ℝ} {lam : ℝ} :
    HasDecayParameter P lam ↔ 0 ≤ lam ∧
      ∀ i j : C, Tendsto (fun t ↦ Real.log (P t (some i) (some j)) / t) atTop (𝓝 (-lam)) := Iff.rfl

/-- $\lambda$-transience on `C`: integrability of $t \mapsto e^{\lambda t} P_t(i, j)$ on
$(0, \infty)$. -/
def IsLambdaTransient (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) : Prop :=
  ∀ i j : C, IntegrableOn (fun t ↦ Real.exp (lam * t) * P t (some i) (some j)) (Ioi 0) volume

lemma isLambdaTransient_def (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) :
    IsLambdaTransient P lam = ∀ i j : C,
      IntegrableOn (fun t ↦ Real.exp (lam * t) * P t (some i) (some j)) (Ioi 0) volume := rfl

lemma isLambdaTransient_iff {P : ℝ → Option C → Option C → ℝ} {lam : ℝ} :
    IsLambdaTransient P lam ↔ ∀ i j : C,
      IntegrableOn (fun t ↦ Real.exp (lam * t) * P t (some i) (some j)) (Ioi 0) volume := Iff.rfl

/-- $\lambda$-recurrence on `C`: non-integrability of $t \mapsto e^{\lambda t} P_t(i, j)$ on
$(0, \infty)$ (equivalently, divergence of the tilted Green integral when $t \mapsto P_t(i, j)$
is measurable and nonnegative). -/
def IsLambdaRecurrent (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) : Prop :=
  ∀ i j : C, ¬ IntegrableOn (fun t ↦ Real.exp (lam * t) * P t (some i) (some j)) (Ioi 0) volume

lemma isLambdaRecurrent_def (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) :
    IsLambdaRecurrent P lam = ∀ i j : C,
      ¬ IntegrableOn (fun t ↦ Real.exp (lam * t) * P t (some i) (some j)) (Ioi 0) volume := rfl

lemma isLambdaRecurrent_iff {P : ℝ → Option C → Option C → ℝ} {lam : ℝ} :
    IsLambdaRecurrent P lam ↔ ∀ i j : C,
      ¬ IntegrableOn (fun t ↦ Real.exp (lam * t) * P t (some i) (some j)) (Ioi 0) volume := Iff.rfl

/-- Strictly positive $\lambda$-invariant measure $m : C \to \mathbb{R}$ for the semigroup. -/
def IsLambdaInvariantMeasure (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) (m : C → ℝ) : Prop :=
  (∀ i, 0 < m i) ∧
    ∀ t ≥ 0, ∀ j : C, HasSum (fun i ↦ m i * P t (some i) (some j)) (Real.exp (-lam * t) * m j)

lemma isLambdaInvariantMeasure_def (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) (m : C → ℝ) :
    IsLambdaInvariantMeasure P lam m = ((∀ i, 0 < m i) ∧ ∀ t ≥ 0, ∀ j : C,
      HasSum (fun i ↦ m i * P t (some i) (some j)) (Real.exp (-lam * t) * m j)) := rfl

lemma isLambdaInvariantMeasure_iff {P : ℝ → Option C → Option C → ℝ} {lam : ℝ}
    {m : C → ℝ} : IsLambdaInvariantMeasure P lam m ↔ (∀ i, 0 < m i) ∧ ∀ t ≥ 0, ∀ j : C,
      HasSum (fun i ↦ m i * P t (some i) (some j)) (Real.exp (-lam * t) * m j) := Iff.rfl

/-- Strictly positive $\lambda$-invariant right vector $x : C \to \mathbb{R}$ for the semigroup. -/
def IsLambdaInvariantVector (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) (x : C → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧
    ∀ t ≥ 0, ∀ i : C, HasSum (fun j ↦ P t (some i) (some j) * x j) (Real.exp (-lam * t) * x i)

lemma isLambdaInvariantVector_def (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) (x : C → ℝ) :
    IsLambdaInvariantVector P lam x = ((∀ i, 0 < x i) ∧ ∀ t ≥ 0, ∀ i : C,
      HasSum (fun j ↦ P t (some i) (some j) * x j) (Real.exp (-lam * t) * x i)) := rfl

lemma isLambdaInvariantVector_iff {P : ℝ → Option C → Option C → ℝ} {lam : ℝ}
    {x : C → ℝ} : IsLambdaInvariantVector P lam x ↔ (∀ i, 0 < x i) ∧ ∀ t ≥ 0, ∀ i : C,
      HasSum (fun j ↦ P t (some i) (some j) * x j) (Real.exp (-lam * t) * x i) := Iff.rfl

/-- Strictly positive $\lambda$-subinvariant measure $m : C \to \mathbb{R}$ for the semigroup. -/
def IsLambdaSubinvariantMeasure (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) (m : C → ℝ) : Prop :=
  (∀ i, 0 < m i) ∧ ∀ t ≥ 0, ∀ j : C,
    Summable (fun i ↦ m i * P t (some i) (some j)) ∧
      (∑' i, m i * P t (some i) (some j)) ≤ Real.exp (-lam * t) * m j

lemma isLambdaSubinvariantMeasure_def (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) (m : C → ℝ) :
    IsLambdaSubinvariantMeasure P lam m = ((∀ i, 0 < m i) ∧ ∀ t ≥ 0, ∀ j : C,
      Summable (fun i ↦ m i * P t (some i) (some j)) ∧
        (∑' i, m i * P t (some i) (some j)) ≤ Real.exp (-lam * t) * m j) := rfl

lemma isLambdaSubinvariantMeasure_iff {P : ℝ → Option C → Option C → ℝ} {lam : ℝ}
    {m : C → ℝ} : IsLambdaSubinvariantMeasure P lam m ↔ (∀ i, 0 < m i) ∧ ∀ t ≥ 0, ∀ j : C,
      Summable (fun i ↦ m i * P t (some i) (some j)) ∧
        (∑' i, m i * P t (some i) (some j)) ≤ Real.exp (-lam * t) * m j := Iff.rfl

/-- Strictly positive $\lambda$-subinvariant right vector $x : C \to \mathbb{R}$ on `C`. -/
def IsLambdaSubinvariantVector (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) (x : C → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∀ t ≥ 0, ∀ i : C,
    Summable (fun j ↦ P t (some i) (some j) * x j) ∧
      (∑' j, P t (some i) (some j) * x j) ≤ Real.exp (-lam * t) * x i

lemma isLambdaSubinvariantVector_def (P : ℝ → Option C → Option C → ℝ) (lam : ℝ) (x : C → ℝ) :
    IsLambdaSubinvariantVector P lam x = ((∀ i, 0 < x i) ∧ ∀ t ≥ 0, ∀ i : C,
      Summable (fun j ↦ P t (some i) (some j) * x j) ∧
        (∑' j, P t (some i) (some j) * x j) ≤ Real.exp (-lam * t) * x i) := rfl

lemma isLambdaSubinvariantVector_iff {P : ℝ → Option C → Option C → ℝ} {lam : ℝ}
    {x : C → ℝ} : IsLambdaSubinvariantVector P lam x ↔ (∀ i, 0 < x i) ∧ ∀ t ≥ 0, ∀ i : C,
      Summable (fun j ↦ P t (some i) (some j) * x j) ∧
        (∑' j, P t (some i) (some j) * x j) ≤ Real.exp (-lam * t) * x i := Iff.rfl

/-- Every $\lambda$-invariant measure is $\lambda$-subinvariant. -/
theorem IsLambdaInvariantMeasure.isLambdaSubinvariantMeasure {P : ℝ → Option C → Option C → ℝ}
    {lam : ℝ} {m : C → ℝ} (hm : IsLambdaInvariantMeasure P lam m) :
    IsLambdaSubinvariantMeasure P lam m :=
  ⟨hm.1, fun t ht j ↦ ⟨(hm.2 t ht j).summable, (hm.2 t ht j).tsum_eq.le⟩⟩

/-- Every $\lambda$-invariant vector is $\lambda$-subinvariant. -/
theorem IsLambdaInvariantVector.isLambdaSubinvariantVector {P : ℝ → Option C → Option C → ℝ}
    {lam : ℝ} {x : C → ℝ} (hx : IsLambdaInvariantVector P lam x) :
    IsLambdaSubinvariantVector P lam x :=
  ⟨hx.1, fun t ht i ↦ ⟨(hx.2 t ht i).summable, (hx.2 t ht i).tsum_eq.le⟩⟩

/-- Reversibility (detailed balance) of the transient semigroup with respect to $m > 0$. -/
def IsReversibleTransient (P : ℝ → Option C → Option C → ℝ) (m : C → ℝ) : Prop :=
  (∀ i, 0 < m i) ∧ ∀ t ≥ 0, ∀ i j : C, m i * P t (some i) (some j) = m j * P t (some j) (some i)

lemma isReversibleTransient_def (P : ℝ → Option C → Option C → ℝ) (m : C → ℝ) :
    IsReversibleTransient P m = ((∀ i, 0 < m i) ∧
      ∀ t ≥ 0, ∀ i j : C, m i * P t (some i) (some j) = m j * P t (some j) (some i)) := rfl

lemma isReversibleTransient_iff {P : ℝ → Option C → Option C → ℝ} {m : C → ℝ} :
    IsReversibleTransient P m ↔ (∀ i, 0 < m i) ∧
      ∀ t ≥ 0, ∀ i j : C, m i * P t (some i) (some j) = m j * P t (some j) (some i) := Iff.rfl

/-- Conservative $Q$-matrix on `Option C` with `none` absorbing. -/
def IsAbsorbingQMatrix (Q : Option C → Option C → ℝ) : Prop :=
  (∀ x y, x ≠ y → 0 ≤ Q x y) ∧ (∀ x, HasSum (({x}ᶜ : Set (Option C)).indicator (Q x)) (-Q x x)) ∧
    (∀ y, Q none y = 0)

lemma isAbsorbingQMatrix_def (Q : Option C → Option C → ℝ) :
    IsAbsorbingQMatrix Q = ((∀ x y, x ≠ y → 0 ≤ Q x y) ∧
      (∀ x, HasSum (({x}ᶜ : Set (Option C)).indicator (Q x)) (-Q x x)) ∧
      (∀ y, Q none y = 0)) := rfl

lemma isAbsorbingQMatrix_iff {Q : Option C → Option C → ℝ} :
    IsAbsorbingQMatrix Q ↔ (∀ x y, x ≠ y → 0 ≤ Q x y) ∧
      (∀ x, HasSum (({x}ᶜ : Set (Option C)).indicator (Q x)) (-Q x x)) ∧
      (∀ y, Q none y = 0) := Iff.rfl

/-- Strictly positive $\lambda$-subinvariant measure for the generator $Q$ on `C`. -/
def IsQSubinvariantMeasure (Q : Option C → Option C → ℝ) (lam : ℝ) (m : C → ℝ) : Prop :=
  (∀ i, 0 < m i) ∧ ∀ j : C,
    Summable (fun i ↦ m i * Q (some i) (some j)) ∧ (∑' i, m i * Q (some i) (some j)) ≤ -lam * m j

lemma isQSubinvariantMeasure_def (Q : Option C → Option C → ℝ) (lam : ℝ) (m : C → ℝ) :
    IsQSubinvariantMeasure Q lam m = ((∀ i, 0 < m i) ∧ ∀ j : C,
      Summable (fun i ↦ m i * Q (some i) (some j)) ∧
        (∑' i, m i * Q (some i) (some j)) ≤ -lam * m j) := rfl

lemma isQSubinvariantMeasure_iff {Q : Option C → Option C → ℝ} {lam : ℝ}
    {m : C → ℝ} : IsQSubinvariantMeasure Q lam m ↔ (∀ i, 0 < m i) ∧ ∀ j : C,
      Summable (fun i ↦ m i * Q (some i) (some j)) ∧
        (∑' i, m i * Q (some i) (some j)) ≤ -lam * m j := Iff.rfl

/-- Strictly positive $\lambda$-subinvariant right vector for the generator $Q$ on `C`. -/
def IsQSubinvariantVector (Q : Option C → Option C → ℝ) (lam : ℝ) (x : C → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∀ i : C,
    Summable (fun j ↦ Q (some i) (some j) * x j) ∧ (∑' j, Q (some i) (some j) * x j) ≤ -lam * x i

lemma isQSubinvariantVector_def (Q : Option C → Option C → ℝ) (lam : ℝ) (x : C → ℝ) :
    IsQSubinvariantVector Q lam x = ((∀ i, 0 < x i) ∧ ∀ i : C,
      Summable (fun j ↦ Q (some i) (some j) * x j) ∧
        (∑' j, Q (some i) (some j) * x j) ≤ -lam * x i) := rfl

lemma isQSubinvariantVector_iff {Q : Option C → Option C → ℝ} {lam : ℝ}
    {x : C → ℝ} : IsQSubinvariantVector Q lam x ↔ (∀ i, 0 < x i) ∧ ∀ i : C,
      Summable (fun j ↦ Q (some i) (some j) * x j) ∧
        (∑' j, Q (some i) (some j) * x j) ≤ -lam * x i := Iff.rfl

/-- Strictly positive $\lambda$-invariant measure for the generator $Q$ on `C`. -/
def IsQInvariantMeasure (Q : Option C → Option C → ℝ) (lam : ℝ) (m : C → ℝ) : Prop :=
  (∀ i, 0 < m i) ∧ ∀ j : C, HasSum (fun i ↦ m i * Q (some i) (some j)) (-lam * m j)

lemma isQInvariantMeasure_def (Q : Option C → Option C → ℝ) (lam : ℝ) (m : C → ℝ) :
    IsQInvariantMeasure Q lam m =
      ((∀ i, 0 < m i) ∧ ∀ j : C, HasSum (fun i ↦ m i * Q (some i) (some j)) (-lam * m j)) := rfl

lemma isQInvariantMeasure_iff {Q : Option C → Option C → ℝ} {lam : ℝ}
    {m : C → ℝ} : IsQInvariantMeasure Q lam m ↔
      (∀ i, 0 < m i) ∧ ∀ j : C, HasSum (fun i ↦ m i * Q (some i) (some j)) (-lam * m j) := Iff.rfl

/-- Strictly positive $\lambda$-invariant right vector for the generator $Q$ on `C`. -/
def IsQInvariantVector (Q : Option C → Option C → ℝ) (lam : ℝ) (x : C → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∀ i : C, HasSum (fun j ↦ Q (some i) (some j) * x j) (-lam * x i)

lemma isQInvariantVector_def (Q : Option C → Option C → ℝ) (lam : ℝ) (x : C → ℝ) :
    IsQInvariantVector Q lam x =
      ((∀ i, 0 < x i) ∧ ∀ i : C, HasSum (fun j ↦ Q (some i) (some j) * x j) (-lam * x i)) := rfl

lemma isQInvariantVector_iff {Q : Option C → Option C → ℝ} {lam : ℝ}
    {x : C → ℝ} : IsQInvariantVector Q lam x ↔
      (∀ i, 0 < x i) ∧ ∀ i : C, HasSum (fun j ↦ Q (some i) (some j) * x j) (-lam * x i) := Iff.rfl

end LambdaClassificationAndGenerators

/-! ### 4. Countable Bounded-Rate Uniformization and Kolmogorov ODE Uniqueness -/

section UniformizationHelpers

private lemma tsum_comm_of_nonneg {α β : Type*} {f : α → β → ℝ}
    (hf0 : ∀ a b, 0 ≤ f a b) (hrow : ∀ a, Summable (f a)) (hsum : Summable fun a ↦ ∑' b, f a b) :
    (∀ b, Summable fun a ↦ f a b) ∧ (Summable fun b ↦ ∑' a, f a b) ∧
      (∑' a, ∑' b, f a b) = ∑' b, ∑' a, f a b := by
  have hprod := (summable_prod_of_nonneg fun p : α × β ↦ hf0 p.1 p.2).mpr ⟨hrow, hsum⟩
  obtain ⟨hcol, hcol_sum⟩ := (summable_prod_of_nonneg fun p : β × α ↦ hf0 p.2 p.1).mp
    ((Equiv.prodComm β α).summable_iff.mpr hprod)
  exact ⟨hcol, hcol_sum, (hprod.tsum_comm' hrow hcol).symm⟩

private lemma tsum_comm_of_abs_le {α β : Type*} {f : α → β → ℝ} (g : α → β → ℝ)
    (hfg : ∀ a b, |f a b| ≤ g a b) (hg0 : ∀ a b, 0 ≤ g a b)
    (hgrow : ∀ a, Summable (g a)) (hgsum : Summable fun a ↦ ∑' b, g a b) :
    (∑' a, ∑' b, f a b) = ∑' b, ∑' a, f a b := by
  have hprod_g : Summable fun p : α × β ↦ g p.1 p.2 :=
    (summable_prod_of_nonneg fun p : α × β ↦ hg0 p.1 p.2).mpr ⟨hgrow, hgsum⟩
  have hprod_f : Summable fun p : α × β ↦ f p.1 p.2 :=
    Summable.of_norm_bounded hprod_g fun p ↦ by
      simpa only [Real.norm_eq_abs] using hfg p.1 p.2
  obtain ⟨hgcol, _, _⟩ := tsum_comm_of_nonneg hg0 hgrow hgsum
  exact (hprod_f.tsum_comm'
    (fun a ↦ Summable.of_norm_bounded (hgrow a) fun b ↦ by
      simpa only [Real.norm_eq_abs] using hfg a b)
    (fun b ↦ Summable.of_norm_bounded (hgcol b) fun a ↦ by
      simpa only [Real.norm_eq_abs] using hfg a b)).symm

private lemma hasDerivAt_linear_pow_div_factorial (c u : ℝ) (m : ℕ) :
    HasDerivAt (fun v ↦ (c * v) ^ (m + 1) / ((m + 1).factorial : ℝ))
      (c * ((c * u) ^ m / (m.factorial : ℝ))) u := by
  have hlin : HasDerivAt (fun v ↦ c * v) c u := by
    simpa only [mul_one] using (hasDerivAt_id' u).const_mul c
  convert (hlin.fun_pow (m + 1)).div_const ((m + 1).factorial : ℝ) using 1
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ m
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  simp only [Nat.add_sub_cancel, hfac]; field_simp [hm1]

end UniformizationHelpers

section Uniformization

variable {C : Type*}

private lemma indicator_compl_singleton_self {α : Type*} (x : α) (f : α → ℝ) :
    ({x}ᶜ : Set α).indicator f x = 0 :=
  indicator_of_notMem (notMem_compl_iff.mpr (mem_singleton x)) f

private lemma IsAbsorbingQMatrix.diag_nonpos {Q : Option C → Option C → ℝ}
    (hQ : IsAbsorbingQMatrix Q) (x : Option C) : Q x x ≤ 0 := by
  have hnn : 0 ≤ -Q x x := (hQ.2.1 x).nonneg fun y ↦ by
    by_cases h : y = x
    · subst h; rw [indicator_compl_singleton_self]
    · rw [indicator_of_mem (mem_compl_singleton_iff.mpr h)]; exact hQ.1 x y (Ne.symm h)
  linarith

private lemma IsAbsorbingQMatrix.hasSum_row_zero {Q : Option C → Option C → ℝ}
    (hQ : IsAbsorbingQMatrix Q) (x : Option C) : HasSum (Q x) 0 := by
  classical
  have h1 := (hQ.2.1 x).add (hasSum_ite_eq x (Q x x))
  have heq : (fun y ↦ (({x}ᶜ : Set (Option C)).indicator (Q x) y) +
      (if y = x then Q x x else 0)) = Q x := by
    ext y; by_cases h : y = x
    · subst h; rw [indicator_compl_singleton_self, zero_add]; simp only [↓reduceIte]
    · rw [indicator_of_mem (mem_compl_singleton_iff.mpr h)]; simp only [h, ↓reduceIte, add_zero]
  simpa only [heq, neg_add_cancel] using h1

private lemma IsAbsorbingQMatrix.hasSum_abs_row {Q : Option C → Option C → ℝ}
    (hQ : IsAbsorbingQMatrix Q) (x : Option C) : HasSum (fun y ↦ |Q x y|) (-2 * Q x x) := by
  classical
  have h1 := (hQ.2.1 x).add (hasSum_ite_eq x (-Q x x))
  have heq : (fun y ↦ (({x}ᶜ : Set (Option C)).indicator (Q x) y) +
      (if y = x then -Q x x else 0)) = fun y ↦ |Q x y| := by
    ext y; by_cases h : y = x
    · subst h; rw [indicator_compl_singleton_self, zero_add]
      simp only [↓reduceIte, abs_of_nonpos (hQ.diag_nonpos y)]
    · rw [indicator_of_mem (mem_compl_singleton_iff.mpr h)]
      simp only [h, ↓reduceIte, add_zero, abs_of_nonneg (hQ.1 x y (Ne.symm h))]
  rw [heq] at h1; convert h1 using 1; ring

private lemma IsAbsorbingQMatrix.abs_entry_le {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hbd : ∀ x, -Q x x ≤ Λ) (x y : Option C) : |Q x y| ≤ Λ := by
  classical
  by_cases hxy : y = x
  · subst hxy; rw [abs_of_nonpos (hQ.diag_nonpos y)]; exact hbd y
  · rw [abs_of_nonneg (hQ.1 x y (Ne.symm hxy))]
    have hsub := sum_le_hasSum ({y} : Finset (Option C))
      (fun z _ ↦ by
        by_cases hz : z = x
        · subst hz; rw [indicator_compl_singleton_self]
        · rw [indicator_of_mem (mem_compl_singleton_iff.mpr hz)]; exact hQ.1 x z (Ne.symm hz))
      (hQ.2.1 x)
    simp only [Finset.sum_singleton, mem_compl_iff, mem_singleton_iff, hxy, not_false_eq_true,
      indicator_of_mem] at hsub
    linarith [hbd x]

/-- Uniformized discrete-time transition kernel $I + \Lambda^{-1} Q$. -/
noncomputable def uniformizedStep (Q : Option C → Option C → ℝ) (Λ : ℝ) (x y : Option C) : ℝ :=
  ({x} : Set (Option C)).indicator 1 y + Q x y / Λ

lemma uniformizedStep_def (Q : Option C → Option C → ℝ) (Λ : ℝ) :
    uniformizedStep Q Λ = fun x y ↦ ({x} : Set (Option C)).indicator 1 y + Q x y / Λ := rfl

@[simp, grind =] lemma uniformizedStep_apply (Q : Option C → Option C → ℝ) (Λ : ℝ)
    (x y : Option C) :
    uniformizedStep Q Λ x y = ({x} : Set (Option C)).indicator 1 y + Q x y / Λ := rfl

private lemma uniformizedStep_nonneg {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ) (x y : Option C) :
    0 ≤ uniformizedStep Q Λ x y := by
  rw [uniformizedStep_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [indicator_of_mem (mem_singleton x), Pi.one_apply]
    have h1 : -1 ≤ Q x x / Λ := (le_div_iff₀ hΛ).mpr (by linarith [hbd x])
    linarith
  · rw [indicator_of_notMem (mem_singleton_iff.not.mpr (Ne.symm hxy)), zero_add]
    exact div_nonneg (hQ.1 x y hxy) hΛ.le

private lemma hasSum_uniformizedStep_one {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (x : Option C) : HasSum (uniformizedStep Q Λ x) 1 := by
  classical
  have h1 : HasSum (({x} : Set (Option C)).indicator (1 : Option C → ℝ)) 1 := by
    refine (hasSum_ite_eq x (1 : ℝ)).congr_fun fun y ↦ ?_
    by_cases h : y = x
    · subst h; simp only [mem_singleton_iff, indicator_of_mem, Pi.one_apply, ↓reduceIte]
    · simp only [mem_singleton_iff, h, not_false_eq_true, indicator_of_notMem, ↓reduceIte]
  have h2 : HasSum (fun y ↦ Q x y / Λ) 0 := by
    simpa only [zero_div] using (hQ.hasSum_row_zero x).div_const Λ
  simpa only [add_zero] using (h1.add h2).congr_fun fun y ↦ uniformizedStep_apply Q Λ x y

/-- $n$-step discrete iterated kernel $K^{(n)}$ on a state space $S$. -/
noncomputable def discreteIterKernel {S : Type*} (K : S → S → ℝ) : ℕ → S → S → ℝ
  | 0 => fun x y ↦ ({x} : Set S).indicator 1 y
  | n + 1 => fun x z ↦ ∑' y, discreteIterKernel K n x y * K y z

lemma discreteIterKernel_zero_def {S : Type*} (K : S → S → ℝ) :
    discreteIterKernel K 0 = fun x y ↦ ({x} : Set S).indicator 1 y := rfl

@[simp, grind =] lemma discreteIterKernel_zero {S : Type*} (K : S → S → ℝ) (x y : S) :
    discreteIterKernel K 0 x y = ({x} : Set S).indicator 1 y := rfl

lemma discreteIterKernel_succ_def {S : Type*} (K : S → S → ℝ) (n : ℕ) :
    discreteIterKernel K (n + 1) = fun x z ↦ ∑' y, discreteIterKernel K n x y * K y z := rfl

@[simp, grind =] lemma discreteIterKernel_succ {S : Type*} (K : S → S → ℝ) (n : ℕ) (x z : S) :
    discreteIterKernel K (n + 1) x z = ∑' y, discreteIterKernel K n x y * K y z := rfl

private lemma discreteIterKernel_one {S : Type*} (K : S → S → ℝ) (x z : S) :
    discreteIterKernel K 1 x z = K x z := by
  classical
  rw [discreteIterKernel_succ]
  have heq : (fun y ↦ discreteIterKernel K 0 x y * K y z) = fun y ↦ if y = x then K x z else 0 := by
    ext y; rw [discreteIterKernel_zero]
    by_cases hy : y = x
    · subst hy; simp only [mem_singleton_iff, indicator_of_mem, Pi.one_apply, one_mul, ↓reduceIte]
    · simp only [mem_singleton_iff, hy, not_false_eq_true, indicator_of_notMem, zero_mul,
        ↓reduceIte]
  rw [heq]; exact (hasSum_ite_eq x (K x z)).tsum_eq

private lemma discreteIterKernel_nonneg_and_hasSum {S : Type*} {K : S → S → ℝ}
    (hK0 : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, HasSum (K x) 1) (n : ℕ) :
    (∀ x y, 0 ≤ discreteIterKernel K n x y) ∧ ∀ x, HasSum (discreteIterKernel K n x) 1 := by
  classical
  induction n with
  | zero =>
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [discreteIterKernel_zero]
      by_cases h : y = x
      · subst h; simp only [mem_singleton_iff, indicator_of_mem, Pi.one_apply, zero_le_one]
      · simp only [mem_singleton_iff, h, not_false_eq_true, indicator_of_notMem, le_rfl]
    · refine (hasSum_ite_eq x (1 : ℝ)).congr_fun fun y ↦ ?_
      rw [discreteIterKernel_zero]
      by_cases h : y = x
      · subst h; simp only [mem_singleton_iff, indicator_of_mem, Pi.one_apply, ↓reduceIte]
      · simp only [mem_singleton_iff, h, not_false_eq_true, indicator_of_notMem, ↓reduceIte]
  | succ n ih =>
    obtain ⟨hnn, hsum⟩ := ih
    refine ⟨fun x z ↦ tsum_nonneg fun y ↦ mul_nonneg (hnn x y) (hK0 y z), fun x ↦ ?_⟩
    obtain ⟨_, hcol_sum, hcomm⟩ := tsum_comm_of_nonneg
      (fun y z ↦ mul_nonneg (hnn x y) (hK0 y z))
      (fun y ↦ (hK1 y).summable.mul_left _)
      (by simpa only [tsum_mul_left, (hK1 _).tsum_eq, mul_one] using (hsum x).summable)
    have htot : (∑' z, discreteIterKernel K (n + 1) x z) = 1 := by
      simp_rw [discreteIterKernel_succ]; rw [← hcomm]
      simp_rw [tsum_mul_left, (hK1 _).tsum_eq, mul_one]; exact (hsum x).tsum_eq
    exact htot ▸ hcol_sum.hasSum

private lemma discreteIterKernel_le_one {S : Type*} {K : S → S → ℝ}
    (hK0 : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, HasSum (K x) 1) (n : ℕ) (x y : S) :
    discreteIterKernel K n x y ≤ 1 := by
  classical
  obtain ⟨hnn, hsum⟩ := discreteIterKernel_nonneg_and_hasSum hK0 hK1 n
  simpa only [Finset.sum_singleton] using sum_le_hasSum ({y} : Finset S) (fun z _ ↦ hnn x z)
    (hsum x)

private lemma discreteIterKernel_add {S : Type*} {K : S → S → ℝ}
    (hK0 : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, HasSum (K x) 1) (m n : ℕ) (x z : S) :
    discreteIterKernel K (m + n) x z =
      ∑' y, discreteIterKernel K m x y * discreteIterKernel K n y z := by
  classical
  induction n generalizing z with
  | zero =>
    have heq : (fun y ↦ discreteIterKernel K m x y * discreteIterKernel K 0 y z) =
        fun y ↦ if y = z then discreteIterKernel K m x z else 0 := by
      ext y; rw [discreteIterKernel_zero]
      by_cases hy : y = z
      · subst hy; simp only [mem_singleton_iff, indicator_of_mem, Pi.one_apply, mul_one, ↓reduceIte]
      · simp only [mem_singleton_iff, Ne.symm hy, not_false_eq_true, indicator_of_notMem,
          mul_zero, hy, ↓reduceIte]
    rw [Nat.add_zero, heq, (hasSum_ite_eq z (discreteIterKernel K m x z)).tsum_eq]
  | succ n ih =>
    obtain ⟨hnn_m, hsum_m⟩ := discreteIterKernel_nonneg_and_hasSum hK0 hK1 m
    obtain ⟨hnn_n, hsum_n⟩ := discreteIterKernel_nonneg_and_hasSum hK0 hK1 n
    have hK_le : ∀ u v, K u v ≤ 1 := fun u v ↦
      discreteIterKernel_one K u v ▸ discreteIterKernel_le_one hK0 hK1 1 u v
    rw [show m + (n + 1) = (m + n) + 1 by omega, discreteIterKernel_succ]
    simp_rw [ih]
    have h1 : (∑' u, (∑' y, discreteIterKernel K m x y * discreteIterKernel K n y u) * K u z) =
        ∑' u, ∑' y, discreteIterKernel K m x y * (discreteIterKernel K n y u * K u z) := by
      congr 1; ext u; rw [← tsum_mul_right]; congr 1; ext y; ring
    rw [h1]
    obtain ⟨_, _, hcomm⟩ := tsum_comm_of_nonneg
      (fun y u ↦ mul_nonneg (hnn_m x y) (mul_nonneg (hnn_n y u) (hK0 u z)))
      (fun y ↦ Summable.mul_left _ (Summable.of_nonneg_of_le
        (fun u ↦ mul_nonneg (hnn_n y u) (hK0 u z))
        (fun u ↦ by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hK_le u z) (hnn_n y u))
        (hsum_n y).summable))
      (Summable.of_nonneg_of_le
        (fun y ↦ tsum_nonneg fun u ↦ mul_nonneg (hnn_m x y) (mul_nonneg (hnn_n y u) (hK0 u z)))
        (fun y ↦ by
          rw [tsum_mul_left, ← discreteIterKernel_succ]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (discreteIterKernel_le_one hK0 hK1 (n + 1) y z) (hnn_m x y))
        (hsum_m x).summable)
    rw [← hcomm]; congr 1; ext y; rw [tsum_mul_left, discreteIterKernel_succ]

private lemma discreteIterKernel_absorbing_none {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (n : ℕ) (y : Option C) :
    discreteIterKernel (uniformizedStep Q Λ) n none y =
      ({none} : Set (Option C)).indicator 1 y := by
  classical
  induction n generalizing y with
  | zero => rw [discreteIterKernel_zero]
  | succ n ih =>
    rw [discreteIterKernel_succ]
    have heq : (fun z ↦ discreteIterKernel (uniformizedStep Q Λ) n none z *
        uniformizedStep Q Λ z y) =
        fun z ↦ if z = none then ({none} : Set (Option C)).indicator 1 y else 0 := by
      ext z; rw [ih z]
      by_cases hz : z = none
      · subst hz
        simp only [mem_singleton_iff, indicator_of_mem, Pi.one_apply, one_mul,
          uniformizedStep_apply, hQ.2.2 y, zero_div, add_zero, ↓reduceIte]
      · simp only [mem_singleton_iff, hz, not_false_eq_true, indicator_of_notMem, zero_mul,
          ↓reduceIte]
    rw [heq, (hasSum_ite_eq none _).tsum_eq]

/-- Bounded-rate Poisson uniformization transition function for $t \ge 0$ (and $0$ for $t < 0$). -/
noncomputable def ctmcOfBoundedQ (Q : Option C → Option C → ℝ) (Λ t : ℝ) (x y : Option C) : ℝ :=
  if t < 0 then 0
  else Real.exp (-Λ * t) *
    ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * discreteIterKernel (uniformizedStep Q Λ) n x y

lemma ctmcOfBoundedQ_def (Q : Option C → Option C → ℝ) (Λ : ℝ) :
    ctmcOfBoundedQ Q Λ = fun t x y ↦ if t < 0 then 0 else Real.exp (-Λ * t) *
      ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
        discreteIterKernel (uniformizedStep Q Λ) n x y := rfl

@[simp, grind =] lemma ctmcOfBoundedQ_apply (Q : Option C → Option C → ℝ) (Λ t : ℝ)
    (x y : Option C) : ctmcOfBoundedQ Q Λ t x y = if t < 0 then 0 else Real.exp (-Λ * t) *
      ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
        discreteIterKernel (uniformizedStep Q Λ) n x y := rfl

lemma ctmcOfBoundedQ_of_nonneg (Q : Option C → Option C → ℝ) (Λ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x y : Option C) : ctmcOfBoundedQ Q Λ t x y = Real.exp (-Λ * t) *
      ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
        discreteIterKernel (uniformizedStep Q Λ) n x y := by
  have hnot : ¬ t < 0 := not_lt.mpr ht
  simp only [ctmcOfBoundedQ_apply, hnot, ↓reduceIte]

private noncomputable def rawUniformizedCTMC (Q : Option C → Option C → ℝ) (Λ t : ℝ)
    (x y : Option C) : ℝ :=
  Real.exp (-Λ * t) *
    ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * discreteIterKernel (uniformizedStep Q Λ) n x y

private lemma abs_poisson_weight {Λ t : ℝ} (n : ℕ) :
    |(Λ * t) ^ n / (n.factorial : ℝ)| = |Λ * t| ^ n / (n.factorial : ℝ) := by
  rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ (n.factorial : ℝ))]

private lemma summable_poisson_iterKernel {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ) (t : ℝ) (x y : Option C) :
    Summable fun n : ℕ ↦ ((Λ * t) ^ n / (n.factorial : ℝ)) *
      discreteIterKernel (uniformizedStep Q Λ) n x y := by
  have hK0 := uniformizedStep_nonneg hQ hΛ hbd
  have hK1 := hasSum_uniformizedStep_one (Λ := Λ) hQ
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (|Λ * t|)) fun n ↦ ?_
  have hle1 : |discreteIterKernel (uniformizedStep Q Λ) n x y| ≤ 1 := by
    rw [abs_of_nonneg ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 x y)]
    exact discreteIterKernel_le_one hK0 hK1 n x y
  rw [Real.norm_eq_abs, abs_mul, abs_poisson_weight]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (by positivity)

private lemma rawUniformizedCTMC_zero {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ) (x y : Option C) :
    rawUniformizedCTMC Q Λ 0 x y = ({x} : Set (Option C)).indicator 1 y := by
  rw [rawUniformizedCTMC, (summable_poisson_iterKernel hQ hΛ hbd 0 x y).tsum_eq_zero_add]
  have htail : (fun n : ℕ ↦ ((Λ * 0) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
      discreteIterKernel (uniformizedStep Q Λ) (n + 1) x y) = fun _ ↦ 0 := by
    ext n; rw [mul_zero, zero_pow (Nat.succ_ne_zero n), zero_div, zero_mul]
  rw [htail, tsum_zero, mul_zero, Real.exp_zero, one_mul, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_mul, discreteIterKernel_zero, add_zero]

private lemma hasDerivAt_rawUniformizedCTMC {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ) (t : ℝ) (x y : Option C) :
    HasDerivAt (fun s ↦ rawUniformizedCTMC Q Λ s x y)
      (Λ * Real.exp (-Λ * t) * ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
        (discreteIterKernel (uniformizedStep Q Λ) (n + 1) x y -
          discreteIterKernel (uniformizedStep Q Λ) n x y)) t := by
  let a : ℕ → ℝ := fun n ↦ discreteIterKernel (uniformizedStep Q Λ) n x y
  have ha_abs : ∀ n, |a n| ≤ 1 := fun n ↦ by
    have hK0 := uniformizedStep_nonneg hQ hΛ hbd
    have hK1 := hasSum_uniformizedStep_one (Λ := Λ) hQ
    rw [abs_of_nonneg ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 x y)]
    exact discreteIterKernel_le_one hK0 hK1 n x y
  let R : ℝ := |t| + 1
  let g : ℕ → ℝ → ℝ := fun n s ↦ ((Λ * s) ^ n / (n.factorial : ℝ)) * a n
  let g' : ℕ → ℝ → ℝ := fun n s ↦ match n with
    | 0 => 0 | m + 1 => Λ * (((Λ * s) ^ m / (m.factorial : ℝ)) * a (m + 1))
  let u : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0 | m + 1 => Λ * ((Λ * R) ^ m / (m.factorial : ℝ))
  have hu : Summable u :=
    (summable_nat_add_iff 1).mp ((Real.summable_pow_div_factorial (Λ * R)).mul_left Λ)
  have hg_deriv : ∀ n s, s ∈ Ioo (-R) R → HasDerivAt (g n) (g' n s) s := by
    intro n s _; cases n with
    | zero => simpa only [g, g', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
        using hasDerivAt_const s (a 0)
    | succ m =>
      convert (hasDerivAt_linear_pow_div_factorial Λ s m).mul_const (a (m + 1)) using 1
      simp only [g']; ring
  have hg'_bd : ∀ n s, s ∈ Ioo (-R) R → ‖g' n s‖ ≤ u n := by
    intro n s hs; cases n with
    | zero => simp only [g', u, norm_zero, le_rfl]
    | succ m =>
      have hls : |Λ * s| ≤ Λ * R := by
        rw [abs_mul, abs_of_pos hΛ]; exact mul_le_mul_of_nonneg_left (abs_lt.mpr hs).le hΛ.le
      rw [Real.norm_eq_abs]; simp only [g', u]
      rw [abs_mul, abs_of_pos hΛ, abs_mul, abs_poisson_weight]
      refine mul_le_mul_of_nonneg_left ?_ hΛ.le
      simpa only [mul_one] using mul_le_mul
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hls m) (by positivity))
        (ha_abs (m + 1)) (abs_nonneg _) (by positivity)
  have ht_mem : t ∈ Ioo (-R) R := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hS_deriv : HasDerivAt (fun s ↦ ∑' n, g n s) (∑' n, g' n t) t :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
      hg_deriv hg'_bd ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      (summable_poisson_iterKernel hQ hΛ hbd 0 x y) ht_mem
  have hg'_sum : Summable fun n ↦ g' n t := Summable.of_norm_bounded hu fun n ↦ hg'_bd n t ht_mem
  rw [hg'_sum.tsum_eq_zero_add] at hS_deriv
  simp only [g', zero_add, tsum_mul_left] at hS_deriv
  have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-Λ * s)) (-Λ * Real.exp (-Λ * t)) t := by
    have hlin : HasDerivAt (fun s ↦ -Λ * s) (-Λ) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-Λ)
    convert hlin.exp using 1; ring
  have hprod : HasDerivAt (fun s ↦ rawUniformizedCTMC Q Λ s x y)
      ((-Λ * Real.exp (-Λ * t)) * (∑' n, g n t) +
        Real.exp (-Λ * t) * (Λ * ∑' m : ℕ, ((Λ * t) ^ m / (m.factorial : ℝ)) * a (m + 1))) t :=
    hexp_deriv.fun_mul hS_deriv
  convert hprod using 1
  have hsum_a : Summable fun m : ℕ ↦ ((Λ * t) ^ m / (m.factorial : ℝ)) * a m :=
    summable_poisson_iterKernel hQ hΛ hbd t x y
  have hsum_a1 : Summable fun m : ℕ ↦ ((Λ * t) ^ m / (m.factorial : ℝ)) * a (m + 1) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (|Λ * t|)) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_poisson_weight]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha_abs (m + 1)) (by positivity)
  have hsub_tsum : (∑' m : ℕ, ((Λ * t) ^ m / (m.factorial : ℝ)) * (a (m + 1) - a m)) =
      (∑' m : ℕ, ((Λ * t) ^ m / (m.factorial : ℝ)) * a (m + 1)) -
        ∑' m : ℕ, ((Λ * t) ^ m / (m.factorial : ℝ)) * a m := by
    simp_rw [mul_sub]; exact hsum_a1.tsum_sub hsum_a
  simp only [a, g] at hsub_tsum ⊢; rw [hsub_tsum]; ring

/-- For a conservative absorbing $Q$-matrix with bounded diagonal rates $-Q(x, x) \le \Lambda$
($\Lambda > 0$), `ctmcOfBoundedQ Q Λ` is an honest absorbing CTMC. -/
theorem isHonestAbsorbingCTMC_ctmcOfBoundedQ {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ) :
    IsHonestAbsorbingCTMC (ctmcOfBoundedQ Q Λ) := by
  have hK0 := uniformizedStep_nonneg hQ hΛ hbd
  have hK1 := hasSum_uniformizedStep_one (Λ := Λ) hQ
  have hexp_tsum : ∀ r : ℝ, (∑' n : ℕ, r ^ n / (n.factorial : ℝ)) = Real.exp r := fun r ↦ by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x y
    rw [ctmcOfBoundedQ_of_nonneg Q Λ ht]
    exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n ↦
      mul_nonneg (by positivity) ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 x y))
  · intro t ht x
    have hrow_eq : ∀ n : ℕ, (∑' y, ((Λ * t) ^ n / (n.factorial : ℝ)) *
        discreteIterKernel (uniformizedStep Q Λ) n x y) = (Λ * t) ^ n / (n.factorial : ℝ) :=
      fun n ↦ by
        rw [tsum_mul_left, ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).2 x).tsum_eq, mul_one]
    obtain ⟨_, hcol_sum, hcomm⟩ := tsum_comm_of_nonneg
      (f := fun n y ↦ ((Λ * t) ^ n / (n.factorial : ℝ)) *
        discreteIterKernel (uniformizedStep Q Λ) n x y)
      (fun n y ↦ mul_nonneg (by positivity)
        ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 x y))
      (fun n ↦ ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).2 x).summable.mul_left _)
      (by simp_rw [hrow_eq]; exact Real.summable_pow_div_factorial (Λ * t))
    have hscaled := hcol_sum.hasSum.mul_left (Real.exp (-Λ * t))
    have heq_fn : (fun y ↦ Real.exp (-Λ * t) * ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
        discreteIterKernel (uniformizedStep Q Λ) n x y) = ctmcOfBoundedQ Q Λ t x := by
      ext y; exact (ctmcOfBoundedQ_of_nonneg Q Λ ht x y).symm
    have hval : Real.exp (-Λ * t) * (∑' y, ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
        discreteIterKernel (uniformizedStep Q Λ) n x y) = 1 := by
      rw [← hcomm]; simp_rw [hrow_eq]; rw [hexp_tsum, ← Real.exp_add]
      rw [show -Λ * t + Λ * t = 0 by ring, Real.exp_zero]
    rwa [heq_fn, hval] at hscaled
  · intro x y
    rw [ctmcOfBoundedQ_of_nonneg Q Λ le_rfl]; exact rawUniformizedCTMC_zero hQ hΛ hbd x y
  · intro t ht s hs x z
    have hts : 0 ≤ t + s := add_nonneg ht hs
    let f : ℕ → Option C → ℝ := fun k y ↦
      ((Λ * t) ^ k / (k.factorial : ℝ)) * discreteIterKernel (uniformizedStep Q Λ) k x y
    let g : ℕ → Option C → ℝ := fun l y ↦
      ((Λ * s) ^ l / (l.factorial : ℝ)) * discreteIterKernel (uniformizedStep Q Λ) l y z
    have hprod_eq : ∀ y : Option C, ctmcOfBoundedQ Q Λ t x y * ctmcOfBoundedQ Q Λ s y z =
        Real.exp (-Λ * (t + s)) *
          ∑' N : ℕ, ∑ k ∈ Finset.range (N + 1), f k y * g (N - k) y := fun y ↦ by
      rw [ctmcOfBoundedQ_of_nonneg Q Λ ht, ctmcOfBoundedQ_of_nonneg Q Λ hs]
      have hf_s := summable_poisson_iterKernel hQ hΛ hbd t x y
      have hg_s := summable_poisson_iterKernel hQ hΛ hbd s y z
      have hfg_p : Summable (fun p : ℕ × ℕ ↦ f p.1 y * g p.2 y) :=
        (summable_prod_of_nonneg fun p ↦ mul_nonneg
          (mul_nonneg (by positivity) ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 p.1).1 x y))
          (mul_nonneg (by positivity)
            ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 p.2).1 y z))).mpr
          ⟨fun k ↦ hg_s.mul_left (f k y), by
            simpa only [tsum_mul_left] using hf_s.mul_right (∑' l, g l y)⟩
      calc (Real.exp (-Λ * t) * ∑' k, f k y) * (Real.exp (-Λ * s) * ∑' l, g l y)
          = (Real.exp (-Λ * t) * Real.exp (-Λ * s)) * ((∑' k, f k y) * ∑' l, g l y) := by ring
        _ = _ := by
          rw [← Real.exp_add, show -Λ * t + -Λ * s = -Λ * (t + s) by ring,
            hf_s.tsum_mul_tsum_eq_tsum_sum_range hg_s hfg_p]
    simp_rw [hprod_eq, tsum_mul_left]; rw [ctmcOfBoundedQ_of_nonneg Q Λ hts]; congr 1
    let H : ℕ → Option C → ℝ := fun N y ↦ ∑ k ∈ Finset.range (N + 1), f k y * g (N - k) y
    have hfk_sum : ∀ k l : ℕ, Summable (fun y ↦ f k y * g l y) := fun k l ↦
      Summable.of_nonneg_of_le (fun y ↦ mul_nonneg
        (mul_nonneg (by positivity) ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 k).1 x y))
        (mul_nonneg (by positivity) ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 l).1 y z)))
        (fun y ↦ by
          calc f k y * g l y
              = (((Λ * t) ^ k / (k.factorial : ℝ)) * ((Λ * s) ^ l / (l.factorial : ℝ))) *
                  (discreteIterKernel (uniformizedStep Q Λ) k x y *
                    discreteIterKernel (uniformizedStep Q Λ) l y z) := by simp only [f, g]; ring
            _ ≤ (((Λ * t) ^ k / (k.factorial : ℝ)) * ((Λ * s) ^ l / (l.factorial : ℝ))) *
                  (discreteIterKernel (uniformizedStep Q Λ) k x y * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (discreteIterKernel_le_one hK0 hK1 l y z)
                  ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 k).1 x y)) (by positivity)
            _ = _ := by ring)
        (((discreteIterKernel_nonneg_and_hasSum hK0 hK1 k).2 x).summable.mul_left
          (((Λ * t) ^ k / (k.factorial : ℝ)) * ((Λ * s) ^ l / (l.factorial : ℝ))))
    have hH_eval : ∀ N : ℕ, (∑' y, H N y) =
        ((Λ * (t + s)) ^ N / (N.factorial : ℝ)) *
          discreteIterKernel (uniformizedStep Q Λ) N x z := fun N ↦ by
      rw [Summable.tsum_finsetSum fun k _ ↦ hfk_sum k (N - k)]
      have hterm : ∀ k ∈ Finset.range (N + 1), (∑' y, f k y * g (N - k) y) =
          ((N.choose k : ℝ) * (Λ * t) ^ k * (Λ * s) ^ (N - k) / (N.factorial : ℝ)) *
            discreteIterKernel (uniformizedStep Q Λ) N x z := by
        intro k hk
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hrew : (fun y ↦ f k y * g (N - k) y) = fun y ↦
            (((Λ * t) ^ k / (k.factorial : ℝ)) * ((Λ * s) ^ (N - k) / ((N - k).factorial : ℝ))) *
              (discreteIterKernel (uniformizedStep Q Λ) k x y *
                discreteIterKernel (uniformizedStep Q Λ) (N - k) y z) := by
          ext y; simp only [f, g]; ring
        rw [hrew, tsum_mul_left, ← discreteIterKernel_add hK0 hK1 k (N - k) x z,
          Nat.add_sub_of_le hkN]; congr 1
        have hch : (N.choose k : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ) =
            (N.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkN
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hnkf : ((N - k).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k))
        have hNf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        field_simp [hkf, hnkf, hNf]; rw [← hch]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]; congr 1
      rw [show Λ * (t + s) = Λ * t + Λ * s by ring, add_pow (Λ * t) (Λ * s) N, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    obtain ⟨_, _, hcomm⟩ := tsum_comm_of_nonneg (f := H)
      (fun N y ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (mul_nonneg (by positivity) ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 k).1 x y))
        (mul_nonneg (by positivity) ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 (N - k)).1 y z)))
      (fun N ↦ summable_sum fun k _ ↦ hfk_sum k (N - k))
      (by simp_rw [hH_eval]; exact summable_poisson_iterKernel hQ hΛ hbd (t + s) x z)
    rw [← hcomm]; simp_rw [hH_eval]
  · intro x
    have hcont := (hasDerivAt_rawUniformizedCTMC hQ hΛ hbd 0 x x).continuousAt.continuousWithinAt
      (s := Ici 0)
    have h0 : rawUniformizedCTMC Q Λ 0 x x = 1 := by
      rw [rawUniformizedCTMC_zero hQ hΛ hbd x x, indicator_of_mem (mem_singleton x), Pi.one_apply]
    rw [← h0]
    exact hcont.tendsto.congr' (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun t ht ↦
      (ctmcOfBoundedQ_of_nonneg Q Λ ht x x).symm)
  · intro t ht
    rw [ctmcOfBoundedQ_of_nonneg Q Λ ht]
    have h1 : ∀ n : ℕ, discreteIterKernel (uniformizedStep Q Λ) n none none = 1 := fun n ↦ by
      rw [discreteIterKernel_absorbing_none hQ n none, indicator_of_mem (mem_singleton none),
        Pi.one_apply]
    simp_rw [h1, mul_one]
    rw [hexp_tsum, ← Real.exp_add, show -Λ * t + Λ * t = 0 by ring, Real.exp_zero]

private lemma uniformized_deriv_fubini {S : Type*} {Λ t : ℝ} (hΛ : 0 < Λ) (ht : 0 ≤ t)
    (φ b : ℕ → S → ℝ) (hφb : ∀ n z, |φ n z| ≤ b n z) (hb0 : ∀ n z, 0 ≤ b n z)
    (hb_row : ∀ n, Summable (b n)) {C_b : ℝ} (hb_eq : ∀ n, (∑' z, b n z) = C_b) :
    Λ * Real.exp (-Λ * t) * (∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * (Λ⁻¹ * ∑' z, φ n z)) =
      ∑' z, Real.exp (-Λ * t) * ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * φ n z := by
  let f : ℕ → S → ℝ := fun n z ↦ ((Λ * t) ^ n / (n.factorial : ℝ)) * φ n z
  let g : ℕ → S → ℝ := fun n z ↦ ((Λ * t) ^ n / (n.factorial : ℝ)) * b n z
  have hcomm : (∑' n, ∑' z, f n z) = ∑' z, ∑' n, f n z := by
    refine tsum_comm_of_abs_le g (fun n z ↦ ?_)
      (fun n z ↦ mul_nonneg (by positivity) (hb0 n z))
      (fun n ↦ (hb_row n).mul_left _) ?_
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Λ * t) ^ n / (n.factorial : ℝ))]
      exact mul_le_mul_of_nonneg_left (hφb n z) (by positivity)
    · have heq : (fun n : ℕ ↦ ∑' z, g n z) =
          fun n : ℕ ↦ C_b * ((Λ * t) ^ n / (n.factorial : ℝ)) := by
        ext n; simp only [g, tsum_mul_left, hb_eq n]; ring
      rw [heq]; exact (Real.summable_pow_div_factorial (Λ * t)).mul_left C_b
  have hinner : (∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) * (Λ⁻¹ * ∑' z, φ n z)) =
      Λ⁻¹ * ∑' n : ℕ, ∑' z, f n z := by
    rw [← tsum_mul_left]; congr 1; ext n; simp only [f, tsum_mul_left]; ring
  rw [hinner, hcomm]
  calc Λ * Real.exp (-Λ * t) * (Λ⁻¹ * ∑' z, ∑' n, f n z)
      = Real.exp (-Λ * t) * ∑' z, ∑' n, f n z := by field_simp [hΛ.ne']
    _ = ∑' z, Real.exp (-Λ * t) * ∑' n, f n z := tsum_mul_left.symm

private lemma rawUniformizedCTMC_deriv_backward_eq {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ)
    {t : ℝ} (ht : 0 ≤ t) (x y : Option C) :
    Λ * Real.exp (-Λ * t) * (∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
      (discreteIterKernel (uniformizedStep Q Λ) (n + 1) x y -
        discreteIterKernel (uniformizedStep Q Λ) n x y)) =
      ∑' z, Q x z * ctmcOfBoundedQ Q Λ t z y := by
  have hK0 := uniformizedStep_nonneg hQ hΛ hbd
  have hK1 := hasSum_uniformizedStep_one (Λ := Λ) hQ
  have hdiff : ∀ n : ℕ, discreteIterKernel (uniformizedStep Q Λ) (n + 1) x y -
      discreteIterKernel (uniformizedStep Q Λ) n x y =
      Λ⁻¹ * ∑' z, Q x z * discreteIterKernel (uniformizedStep Q Λ) n z y := fun n ↦ by
    have hadd := discreteIterKernel_add hK0 hK1 1 n x y
    rw [Nat.add_comm 1 n] at hadd; simp_rw [discreteIterKernel_one] at hadd
    have hsum_Q : Summable fun z ↦ Q x z * discreteIterKernel (uniformizedStep Q Λ) n z y :=
      Summable.of_norm_bounded (hQ.hasSum_abs_row x).summable fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 z y)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (discreteIterKernel_le_one hK0 hK1 n z y) (abs_nonneg _)
    have hsum_ite : HasSum (fun z ↦ (({x} : Set (Option C)).indicator 1 z) *
        discreteIterKernel (uniformizedStep Q Λ) n z y)
        (discreteIterKernel (uniformizedStep Q Λ) n x y) := by
      classical
      refine (hasSum_ite_eq x (discreteIterKernel (uniformizedStep Q Λ) n x y)).congr_fun fun z ↦ ?_
      by_cases hz : z = x
      · subst hz; simp only [↓reduceIte, mem_singleton_iff, indicator_of_mem, Pi.one_apply, one_mul]
      · simp only [hz, ↓reduceIte, mem_singleton_iff, not_false_eq_true, indicator_of_notMem,
          zero_mul]
    have heq : (fun z ↦ uniformizedStep Q Λ x z * discreteIterKernel (uniformizedStep Q Λ) n z y) =
        fun z ↦ (({x} : Set (Option C)).indicator 1 z) *
          discreteIterKernel (uniformizedStep Q Λ) n z y +
          Λ⁻¹ * (Q x z * discreteIterKernel (uniformizedStep Q Λ) n z y) := by
      ext z; simp only [uniformizedStep_apply, div_eq_inv_mul]; ring
    rw [hadd]; simp_rw [heq]
    rw [hsum_ite.summable.tsum_add (hsum_Q.mul_left Λ⁻¹), hsum_ite.tsum_eq, tsum_mul_left]; ring
  simp_rw [hdiff]
  rw [uniformized_deriv_fubini hΛ ht
    (fun n z ↦ Q x z * discreteIterKernel (uniformizedStep Q Λ) n z y) (fun _ z ↦ |Q x z|)
    (fun n z ↦ by
      rw [abs_mul, abs_of_nonneg ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 z y)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (discreteIterKernel_le_one hK0 hK1 n z y) (abs_nonneg _))
    (fun _ z ↦ abs_nonneg _) (fun _ ↦ (hQ.hasSum_abs_row x).summable)
    (fun _ ↦ (hQ.hasSum_abs_row x).tsum_eq)]
  congr 1; ext z; rw [ctmcOfBoundedQ_of_nonneg Q Λ ht]
  have hf_z : (∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
      (Q x z * discreteIterKernel (uniformizedStep Q Λ) n z y)) =
      Q x z * ∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
        discreteIterKernel (uniformizedStep Q Λ) n z y := by
    rw [← tsum_mul_left]; congr 1; ext n; ring
  rw [hf_z]; ring

private lemma rawUniformizedCTMC_deriv_forward_eq {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ)
    {t : ℝ} (ht : 0 ≤ t) (x y : Option C) :
    Λ * Real.exp (-Λ * t) * (∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
      (discreteIterKernel (uniformizedStep Q Λ) (n + 1) x y -
        discreteIterKernel (uniformizedStep Q Λ) n x y)) =
      ∑' z, ctmcOfBoundedQ Q Λ t x z * Q z y := by
  have hK0 := uniformizedStep_nonneg hQ hΛ hbd
  have hK1 := hasSum_uniformizedStep_one (Λ := Λ) hQ
  have hdiff : ∀ n : ℕ, discreteIterKernel (uniformizedStep Q Λ) (n + 1) x y -
      discreteIterKernel (uniformizedStep Q Λ) n x y =
      Λ⁻¹ * ∑' z, discreteIterKernel (uniformizedStep Q Λ) n x z * Q z y := fun n ↦ by
    have hsum_Q : Summable fun z ↦ discreteIterKernel (uniformizedStep Q Λ) n x z * Q z y :=
      Summable.of_norm_bounded
        (((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).2 x).summable.mul_right Λ) fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 x z)]
        exact mul_le_mul_of_nonneg_left (hQ.abs_entry_le hbd z y)
          ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 x z)
    have hsum_ite : HasSum (fun z ↦ discreteIterKernel (uniformizedStep Q Λ) n x z *
        (({z} : Set (Option C)).indicator 1 y))
        (discreteIterKernel (uniformizedStep Q Λ) n x y) := by
      classical
      refine (hasSum_ite_eq y (discreteIterKernel (uniformizedStep Q Λ) n x y)).congr_fun fun z ↦ ?_
      by_cases hz : z = y
      · subst hz; simp only [↓reduceIte, mem_singleton_iff, indicator_of_mem, Pi.one_apply, mul_one]
      · simp only [hz, ↓reduceIte, mem_singleton_iff, Ne.symm hz, not_false_eq_true,
          indicator_of_notMem, mul_zero]
    have heq : (fun z ↦ discreteIterKernel (uniformizedStep Q Λ) n x z * uniformizedStep Q Λ z y) =
        fun z ↦ discreteIterKernel (uniformizedStep Q Λ) n x z *
          (({z} : Set (Option C)).indicator 1 y) +
          Λ⁻¹ * (discreteIterKernel (uniformizedStep Q Λ) n x z * Q z y) := by
      ext z; simp only [uniformizedStep_apply, div_eq_inv_mul]; ring
    rw [discreteIterKernel_succ]; simp_rw [heq]
    rw [hsum_ite.summable.tsum_add (hsum_Q.mul_left Λ⁻¹), hsum_ite.tsum_eq, tsum_mul_left]; ring
  simp_rw [hdiff]
  rw [uniformized_deriv_fubini hΛ ht
    (fun n z ↦ discreteIterKernel (uniformizedStep Q Λ) n x z * Q z y)
    (fun n z ↦ Λ * discreteIterKernel (uniformizedStep Q Λ) n x z)
    (fun n z ↦ by
      rw [abs_mul, abs_of_nonneg ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 x z),
        mul_comm Λ]
      exact mul_le_mul_of_nonneg_left (hQ.abs_entry_le hbd z y)
        ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 x z))
    (fun n z ↦ mul_nonneg hΛ.le ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 x z))
    (fun n ↦ ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).2 x).summable.mul_left Λ)
    (fun n ↦ by
      rw [tsum_mul_left, ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).2 x).tsum_eq, mul_one])]
  congr 1; ext z; rw [ctmcOfBoundedQ_of_nonneg Q Λ ht]
  have hf_z : (∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
      (discreteIterKernel (uniformizedStep Q Λ) n x z * Q z y)) =
      (∑' n : ℕ, ((Λ * t) ^ n / (n.factorial : ℝ)) *
        discreteIterKernel (uniformizedStep Q Λ) n x z) * Q z y := by
    rw [← tsum_mul_right]; congr 1; ext n; ring
  rw [hf_z]; ring

/-- Kolmogorov backward differential equation on $(0, \infty)$ for `ctmcOfBoundedQ Q Λ`. -/
theorem hasDerivAt_ctmcOfBoundedQ_backward {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ)
    {t : ℝ} (ht : 0 < t) (x y : Option C) :
    HasDerivAt (fun s ↦ ctmcOfBoundedQ Q Λ s x y) (∑' z, Q x z * ctmcOfBoundedQ Q Λ t z y) t := by
  have hd := hasDerivAt_rawUniformizedCTMC hQ hΛ hbd t x y
  rw [rawUniformizedCTMC_deriv_backward_eq hQ hΛ hbd ht.le x y] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact ctmcOfBoundedQ_of_nonneg Q Λ hs.le x y

/-- Kolmogorov backward differential equation within $[0, \infty)$ for all $t \ge 0$. -/
theorem hasDerivWithinAt_ctmcOfBoundedQ_backward {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ)
    {t : ℝ} (ht : 0 ≤ t) (x y : Option C) :
    HasDerivWithinAt (fun s ↦ ctmcOfBoundedQ Q Λ s x y)
      (∑' z, Q x z * ctmcOfBoundedQ Q Λ t z y) (Ici 0) t := by
  have hd := (hasDerivAt_rawUniformizedCTMC hQ hΛ hbd t x y).hasDerivWithinAt (s := Ici 0)
  rw [rawUniformizedCTMC_deriv_backward_eq hQ hΛ hbd ht x y] at hd
  exact hd.congr (fun s hs ↦ ctmcOfBoundedQ_of_nonneg Q Λ hs x y)
    (ctmcOfBoundedQ_of_nonneg Q Λ ht x y)

/-- Kolmogorov forward differential equation on $(0, \infty)$ for `ctmcOfBoundedQ Q Λ`. -/
theorem hasDerivAt_ctmcOfBoundedQ_forward {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ)
    {t : ℝ} (ht : 0 < t) (x y : Option C) :
    HasDerivAt (fun s ↦ ctmcOfBoundedQ Q Λ s x y) (∑' z, ctmcOfBoundedQ Q Λ t x z * Q z y) t := by
  have hd := hasDerivAt_rawUniformizedCTMC hQ hΛ hbd t x y
  rw [rawUniformizedCTMC_deriv_forward_eq hQ hΛ hbd ht.le x y] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact ctmcOfBoundedQ_of_nonneg Q Λ hs.le x y

/-- Kolmogorov forward differential equation within $[0, \infty)$ for all $t \ge 0$. -/
theorem hasDerivWithinAt_ctmcOfBoundedQ_forward {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ)
    {t : ℝ} (ht : 0 ≤ t) (x y : Option C) :
    HasDerivWithinAt (fun s ↦ ctmcOfBoundedQ Q Λ s x y)
      (∑' z, ctmcOfBoundedQ Q Λ t x z * Q z y) (Ici 0) t := by
  have hd := (hasDerivAt_rawUniformizedCTMC hQ hΛ hbd t x y).hasDerivWithinAt (s := Ici 0)
  rw [rawUniformizedCTMC_deriv_forward_eq hQ hΛ hbd ht x y] at hd
  exact hd.congr (fun s hs ↦ ctmcOfBoundedQ_of_nonneg Q Λ hs x y)
    (ctmcOfBoundedQ_of_nonneg Q Λ ht x y)

/-- **Bounded backward-ODE uniqueness**: any family $D$ continuous on $[0, \infty)$, bounded on
$[0, T]$, vanishing at $0$, and solving $D'_t(x) = \sum_z Q(x, z) D_t(z)$ on $(0, \infty)$ under a
bounded-rate absorbing $Q$-matrix vanishes identically on $[0, \infty)$. -/
theorem eq_zero_of_bounded_backward_ode {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ) {D : ℝ → Option C → ℝ}
    (hcont : ∀ x, ContinuousOn (fun t ↦ D t x) (Ici 0))
    (hbdd : ∀ T ≥ 0, ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ x, |D t x| ≤ M)
    (hzero : ∀ x, D 0 x = 0)
    (hderiv : ∀ t > 0, ∀ x, HasDerivAt (fun s ↦ D s x) (∑' z, Q x z * D t z) t)
    {t : ℝ} (ht : 0 ≤ t) (x : Option C) : D t x = 0 := by
  obtain ⟨M, hM0, hM⟩ := hbdd t ht
  have hiter : ∀ (k : ℕ) (s : ℝ), s ∈ Icc 0 t → ∀ y : Option C,
      |D s y| ≤ M * ((2 * Λ * s) ^ k / (k.factorial : ℝ)) := by
    intro k; induction k with
    | zero => intro s hs y; simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        mul_one] using hM s hs y
    | succ k ih =>
      intro s hs y
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · simp only [hzero y, abs_zero, mul_zero, zero_pow (Nat.succ_ne_zero k), zero_div, le_rfl]
      · have h_eps : ∀ ε ∈ Ioo 0 s,
            |D s y| ≤ |D ε y| + M * ((2 * Λ * s) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          intro ε hε
          let B : ℝ → ℝ := fun u ↦
            |D ε y| + M * ((2 * Λ * u) ^ (k + 1) / ((k + 1).factorial : ℝ))
          let B' : ℝ → ℝ := fun u ↦ 2 * Λ * (M * ((2 * Λ * u) ^ k / (k.factorial : ℝ)))
          have hB_deriv : ∀ u : ℝ, HasDerivAt B (B' u) u := fun u ↦ by
            convert (hasDerivAt_const u |D ε y|).add
              ((hasDerivAt_linear_pow_div_factorial (2 * Λ) u k).const_mul M) using 1
            simp only [B']; ring
          have hha : ‖D ε y‖ ≤ B ε := by
            rw [Real.norm_eq_abs]; have hε0 : 0 ≤ ε := hε.1.le
            have hnn : 0 ≤ M * ((2 * Λ * ε) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by positivity
            linarith
          have hbound : ∀ u ∈ Ico ε s, ‖∑' z, Q y z * D u z‖ ≤ B' u := by
            intro u hu
            have hu_mem : u ∈ Icc 0 t := ⟨le_trans hε.1.le hu.1, le_trans hu.2.le hs.2⟩
            have hu0 : 0 ≤ u := hu_mem.1
            let Ck : ℝ := M * ((2 * Λ * u) ^ k / (k.factorial : ℝ))
            have hCk : 0 ≤ Ck := by positivity
            have hdom : Summable fun z ↦ |Q y z| * Ck :=
              (hQ.hasSum_abs_row y).summable.mul_right Ck
            have hle_z : ∀ z, ‖Q y z * D u z‖ ≤ |Q y z| * Ck := fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (ih u hu_mem z) (abs_nonneg _)
            have hfn : Summable fun z ↦ ‖Q y z * D u z‖ :=
              Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_z hdom
            calc ‖∑' z, Q y z * D u z‖
                ≤ ∑' z, ‖Q y z * D u z‖ := norm_tsum_le_tsum_norm hfn
              _ ≤ ∑' z, |Q y z| * Ck := hfn.tsum_le_tsum hle_z hdom
              _ = (-2 * Q y y) * Ck := by rw [tsum_mul_right, (hQ.hasSum_abs_row y).tsum_eq]
              _ ≤ (2 * Λ) * Ck := mul_le_mul_of_nonneg_right (by linarith [hbd y]) hCk
              _ = B' u := rfl
          have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
            ((hcont y).mono fun u hu ↦ le_trans hε.1.le hu.1)
            (fun u hu ↦ (hderiv u (lt_of_lt_of_le hε.1 hu.1) y).hasDerivWithinAt)
            hha hB_deriv hbound (right_mem_Icc.mpr hε.2.le)
          rwa [Real.norm_eq_abs] at hres
        have hc0 : ContinuousWithinAt (fun ε ↦ |D ε y|) (Ioi 0) 0 :=
          continuous_abs.continuousAt.comp_continuousWithinAt
            ((hcont y 0 self_mem_Ici).mono Ioi_subset_Ici_self)
        have hlim : Tendsto (fun ε ↦ |D ε y| +
            M * ((2 * Λ * s) ^ (k + 1) / ((k + 1).factorial : ℝ))) (𝓝[>] 0)
            (𝓝 (|D 0 y| + M * ((2 * Λ * s) ^ (k + 1) / ((k + 1).factorial : ℝ)))) :=
          hc0.tendsto.add tendsto_const_nhds
        rw [hzero y, abs_zero, zero_add] at hlim
        exact ge_of_tendsto hlim
          (Filter.eventually_iff_exists_mem.mpr ⟨Ioo 0 s, Ioo_mem_nhdsGT hs_pos, h_eps⟩)
  have hlim_k : Tendsto (fun k : ℕ ↦ M * ((2 * Λ * t) ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.summable_pow_div_factorial (2 * Λ * t)).tendsto_atTop_zero.const_mul M
  exact abs_nonpos_iff.mp (ge_of_tendsto' hlim_k fun k ↦ hiter k t ⟨ht, le_rfl⟩ x)

/-- Any family $F$ continuous on $[0, \infty)$, bounded on $[0, T]$, with $F_0(x, y) = \delta_{x,y}$
and solving the backward ODE on $(0, \infty)$ equals `ctmcOfBoundedQ Q Λ` for all $t \ge 0$. -/
theorem eq_ctmcOfBoundedQ_of_backward_ode {Q : Option C → Option C → ℝ} {Λ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ)
    {F : ℝ → Option C → Option C → ℝ}
    (hcont : ∀ x y, ContinuousOn (fun t ↦ F t x y) (Ici 0))
    (hbdd : ∀ y, ∀ T ≥ 0, ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ x, |F t x y| ≤ M)
    (hzero : ∀ x y, F 0 x y = ({x} : Set (Option C)).indicator 1 y)
    (hderiv : ∀ t > 0, ∀ x y, HasDerivAt (fun s ↦ F s x y) (∑' z, Q x z * F t z y) t)
    {t : ℝ} (ht : 0 ≤ t) (x y : Option C) : F t x y = ctmcOfBoundedQ Q Λ t x y := by
  have hHonest := isHonestAbsorbingCTMC_ctmcOfBoundedQ hQ hΛ hbd
  let D : ℝ → Option C → ℝ := fun s z ↦ F s z y - ctmcOfBoundedQ Q Λ s z y
  have hD_bdd : ∀ T ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc 0 T, ∀ z, |D s z| ≤ M := by
    intro T hT; obtain ⟨M, hM0, hM⟩ := hbdd y T hT
    refine ⟨M + 1, by positivity, fun s hs z ↦ (abs_sub _ _).trans (add_le_add (hM s hs z) ?_)⟩
    rw [abs_of_nonneg (hHonest.nonneg hs.1 z y)]; exact hHonest.le_one hs.1 z y
  have hD_deriv : ∀ s > 0, ∀ z, HasDerivAt (fun u ↦ D u z) (∑' w, Q z w * D s w) s := by
    intro s hs z; obtain ⟨M, _, hM⟩ := hbdd y s hs.le
    have hsum_F : Summable fun w ↦ Q z w * F s w y :=
      Summable.of_norm_bounded ((hQ.hasSum_abs_row z).summable.mul_right M) fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hM s ⟨hs.le, le_rfl⟩ w) (abs_nonneg _)
    have hsum_P : Summable fun w ↦ Q z w * ctmcOfBoundedQ Q Λ s w y :=
      Summable.of_norm_bounded (hQ.hasSum_abs_row z).summable fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hHonest.nonneg hs.le w y)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hHonest.le_one hs.le w y)
          (abs_nonneg _)
    have hsub_tsum : (∑' w, Q z w * D s w) =
        (∑' w, Q z w * F s w y) - ∑' w, Q z w * ctmcOfBoundedQ Q Λ s w y := by
      simp_rw [D, mul_sub]; exact hsum_F.tsum_sub hsum_P
    rw [hsub_tsum]
    exact (hderiv s hs z y).sub (hasDerivAt_ctmcOfBoundedQ_backward hQ hΛ hbd hs z y)
  exact sub_eq_zero.mp (eq_zero_of_bounded_backward_ode hQ hΛ hbd
    (fun z ↦ (hcont z y).sub fun s hs ↦
      (hasDerivWithinAt_ctmcOfBoundedQ_backward hQ hΛ hbd hs z y).continuousWithinAt)
    hD_bdd (fun z ↦ sub_eq_zero.mpr ((hzero z y).trans (hHonest.zero_time z y).symm))
    hD_deriv ht x)

/-- Independence of `ctmcOfBoundedQ Q Λ` from the choice of uniformization rate $\Lambda > 0$. -/
theorem ctmcOfBoundedQ_congr_rate {Q : Option C → Option C → ℝ} {Λ₁ Λ₂ : ℝ}
    (hQ : IsAbsorbingQMatrix Q) (hΛ₁ : 0 < Λ₁) (hbd₁ : ∀ x, -Q x x ≤ Λ₁)
    (hΛ₂ : 0 < Λ₂) (hbd₂ : ∀ x, -Q x x ≤ Λ₂) {t : ℝ} (ht : 0 ≤ t) (x y : Option C) :
    ctmcOfBoundedQ Q Λ₁ t x y = ctmcOfBoundedQ Q Λ₂ t x y := by
  have hHonest₁ := isHonestAbsorbingCTMC_ctmcOfBoundedQ hQ hΛ₁ hbd₁
  exact eq_ctmcOfBoundedQ_of_backward_ode hQ hΛ₂ hbd₂
    (fun a b s hs ↦
      (hasDerivWithinAt_ctmcOfBoundedQ_backward hQ hΛ₁ hbd₁ hs a b).continuousWithinAt)
    (fun _ _ _ ↦ ⟨1, zero_le_one, fun s hs a ↦ by
      rw [abs_of_nonneg (hHonest₁.nonneg hs.1 a _)]; exact hHonest₁.le_one hs.1 a _⟩)
    hHonest₁.zero_time
    (fun s hs a b ↦ hasDerivAt_ctmcOfBoundedQ_backward hQ hΛ₁ hbd₁ hs a b) ht x y

/-- Positive-rate directed reachability on `C` implies transient irreducibility of
`ctmcOfBoundedQ Q Λ`. -/
theorem isIrreducibleTransient_ctmcOfBoundedQ_of_reflTransGen {Q : Option C → Option C → ℝ}
    {Λ : ℝ} (hQ : IsAbsorbingQMatrix Q) (hΛ : 0 < Λ) (hbd : ∀ x, -Q x x ≤ Λ)
    (hirr : ∀ i j : C, Relation.ReflTransGen (fun a b : C ↦ a ≠ b ∧ 0 < Q (some a) (some b)) i j) :
    IsIrreducibleTransient (ctmcOfBoundedQ Q Λ) := by
  have hK0 := uniformizedStep_nonneg hQ hΛ hbd
  have hK1 := hasSum_uniformizedStep_one (Λ := Λ) hQ
  intro i j t ht
  have hex_n : ∃ n : ℕ, 0 < discreteIterKernel (uniformizedStep Q Λ) n (some i) (some j) := by
    induction hirr i j with
    | refl =>
      exact ⟨0, by simp only [discreteIterKernel_zero, mem_singleton_iff, indicator_of_mem,
        Pi.one_apply, zero_lt_one]⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, hn⟩ := ih; refine ⟨n + 1, ?_⟩; rw [discreteIterKernel_succ]
      have hsum : Summable fun y ↦ discreteIterKernel (uniformizedStep Q Λ) n (some i) y *
          uniformizedStep Q Λ y (some c) :=
        Summable.of_nonneg_of_le
          (fun y ↦ mul_nonneg ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 _ y) (hK0 y _))
          (fun y ↦ by
            have hK_le : uniformizedStep Q Λ y (some c) ≤ 1 :=
              discreteIterKernel_one (uniformizedStep Q Λ) y (some c) ▸
                discreteIterKernel_le_one hK0 hK1 1 y (some c)
            calc discreteIterKernel (uniformizedStep Q Λ) n (some i) y *
                  uniformizedStep Q Λ y (some c)
                ≤ discreteIterKernel (uniformizedStep Q Λ) n (some i) y * 1 :=
                  mul_le_mul_of_nonneg_left hK_le
                    ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 _ y)
              _ = _ := mul_one _)
          ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).2 (some i)).summable
      have hKbc : 0 < uniformizedStep Q Λ (some b) (some c) := by
        have hne : (some c : Option C) ≠ some b := fun h ↦ hbc.1 (Option.some_injective C h).symm
        simp only [uniformizedStep_apply, mem_singleton_iff, hne, not_false_eq_true,
          indicator_of_notMem, zero_add]
        exact div_pos hbc.2 hΛ
      exact lt_of_lt_of_le (mul_pos hn hKbc) (hsum.le_tsum (some b) fun y _ ↦
        mul_nonneg ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 n).1 _ y) (hK0 y _))
  obtain ⟨n, hn⟩ := hex_n
  rw [ctmcOfBoundedQ_of_nonneg Q Λ ht.le]
  refine mul_pos (Real.exp_pos _) (lt_of_lt_of_le ?_
    ((summable_poisson_iterKernel hQ hΛ hbd t (some i) (some j)).le_tsum n fun m _ ↦
      mul_nonneg (by positivity) ((discreteIterKernel_nonneg_and_hasSum hK0 hK1 m).1 _ _)))
  exact mul_pos (div_pos (pow_pos (mul_pos hΛ ht) n) (Nat.cast_pos.mpr (Nat.factorial_pos n))) hn

end Uniformization

/-! ### 5. Non-Vacuity Witness: Pure Killing on `Unit` -/

section PureKillingWitness

/-- Absorbing $Q$-matrix on `Option Unit` representing pure exponential killing at rate $\delta$. -/
def pureKillingQ (δ : ℝ) : Option Unit → Option Unit → ℝ
  | none, _ => 0
  | some (), none => δ
  | some (), some () => -δ

lemma pureKillingQ_def (δ : ℝ) :
    pureKillingQ δ = fun x y ↦ match x, y with
      | none, _ => 0 | some (), none => δ | some (), some () => -δ := rfl

@[simp, grind =] lemma pureKillingQ_none (δ : ℝ) (y : Option Unit) :
    pureKillingQ δ none y = 0 := rfl

@[simp, grind =] lemma pureKillingQ_some_none (δ : ℝ) : pureKillingQ δ (some ()) none = δ := rfl

@[simp, grind =] lemma pureKillingQ_some_some (δ : ℝ) :
    pureKillingQ δ (some ()) (some ()) = -δ := rfl

/-- For $\delta \ge 0$, `pureKillingQ δ` is an absorbing $Q$-matrix with diagonal bound $\delta$. -/
theorem isAbsorbingQMatrix_pureKillingQ {δ : ℝ} (hδ : 0 ≤ δ) :
    IsAbsorbingQMatrix (pureKillingQ δ) ∧ ∀ x, -pureKillingQ δ x x ≤ δ := by
  refine ⟨⟨?_, ?_, fun _ ↦ rfl⟩, ?_⟩
  · intro x y hxy; cases x <;> cases y
    · exact (hxy rfl).elim
    · exact le_rfl
    · exact hδ
    · exact (hxy rfl).elim
  · intro x; cases x with
    | none =>
      simpa only [show (({none}ᶜ : Set (Option Unit)).indicator (pureKillingQ δ none)) =
        fun _ ↦ 0 from funext fun y ↦ by by_cases h : y = none <;> simp [h],
        pureKillingQ_none, neg_zero] using hasSum_zero
    | some u =>
      obtain rfl : u = () := rfl
      rw [pureKillingQ_some_some, neg_neg]
      refine (hasSum_ite_eq none δ).congr_fun fun y ↦ ?_
      cases y with
      | none =>
        simp only [↓reduceIte, mem_compl_iff, mem_singleton_iff, reduceCtorEq, not_false_eq_true,
          indicator_of_mem, pureKillingQ_some_none]
      | some v =>
        obtain rfl : v = () := rfl
        rw [indicator_compl_singleton_self]; simp only [reduceCtorEq, ↓reduceIte]
  · intro x; cases x with
    | none => simp only [pureKillingQ_none, neg_zero, hδ]
    | some u => obtain rfl : u = () := rfl; simp only [pureKillingQ_some_some, neg_neg, le_rfl]

/-- Exact transient transition probability $e^{-\delta t}$ for the pure-killing CTMC on `Unit`. -/
theorem ctmcOfBoundedQ_pureKillingQ_some_some {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    ctmcOfBoundedQ (pureKillingQ δ) δ t (some ()) (some ()) = Real.exp (-δ * t) := by
  have hiter : ∀ n : ℕ,
      discreteIterKernel (uniformizedStep (pureKillingQ δ) δ) n (some ()) (some ()) =
        if n = 0 then 1 else 0 := by
    intro n; cases n with
    | zero => simp only [discreteIterKernel_zero, mem_singleton_iff, indicator_of_mem, Pi.one_apply,
        ↓reduceIte]
    | succ m =>
      simp only [discreteIterKernel_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have heq : (fun y : Option Unit ↦
          discreteIterKernel (uniformizedStep (pureKillingQ δ) δ) m (some ()) y *
            uniformizedStep (pureKillingQ δ) δ y (some ())) = fun _ ↦ 0 := funext fun y ↦ by
        cases y with
        | none => simp only [uniformizedStep_apply, mem_singleton_iff, reduceCtorEq,
            not_false_eq_true, indicator_of_notMem, pureKillingQ_none, zero_div, add_zero, mul_zero]
        | some v => obtain rfl : v = () := rfl; simp only [uniformizedStep_apply, mem_singleton_iff,
            indicator_of_mem, Pi.one_apply, pureKillingQ_some_some, neg_div, div_self hδ.ne',
            add_neg_cancel, mul_zero]
      rw [heq, tsum_zero]
  obtain ⟨hQ, hbd⟩ := isAbsorbingQMatrix_pureKillingQ hδ.le
  rw [ctmcOfBoundedQ_of_nonneg _ _ ht,
    (summable_poisson_iterKernel hQ hδ hbd t (some ()) (some ())).tsum_eq_zero_add]
  have htail : (fun n : ℕ ↦ ((δ * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
      discreteIterKernel (uniformizedStep (pureKillingQ δ) δ) (n + 1) (some ()) (some ())) =
      fun _ ↦ 0 := funext fun n ↦ by
    simp only [hiter (n + 1), Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero]
  rw [htail, tsum_zero, hiter 0]
  simp only [↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, add_zero]

/-- Exact absorption probability $1 - e^{-\delta t}$ for the pure-killing CTMC on `Unit`. -/
theorem ctmcOfBoundedQ_pureKillingQ_some_none {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    ctmcOfBoundedQ (pureKillingQ δ) δ t (some ()) none = 1 - Real.exp (-δ * t) := by
  obtain ⟨hQ, hbd⟩ := isAbsorbingQMatrix_pureKillingQ hδ.le
  have hHonest := isHonestAbsorbingCTMC_ctmcOfBoundedQ hQ hδ hbd
  have hsum := hHonest.tsum_eq_one ht (some ())
  rw [tsum_option_eq (hHonest.hasSum_one ht (some ())).summable, tsum_fintype, Finset.univ_unique,
    Finset.sum_singleton, PUnit.default_eq_unit,
    ctmcOfBoundedQ_pureKillingQ_some_some hδ ht] at hsum
  linarith

/-- Joint non-vacuity witness: for $\delta > 0$, `ctmcOfBoundedQ (pureKillingQ δ) δ` is honest,
irreducible on `Unit`, almost surely absorbed, and has Kingman decay parameter $\delta$. -/
theorem isHonest_irreducible_absorbed_decay_pureKillingQ {δ : ℝ} (hδ : 0 < δ) :
    IsHonestAbsorbingCTMC (ctmcOfBoundedQ (pureKillingQ δ) δ) ∧
      IsIrreducibleTransient (ctmcOfBoundedQ (pureKillingQ δ) δ) ∧
      IsAlmostSurelyAbsorbed (ctmcOfBoundedQ (pureKillingQ δ) δ) ∧
      HasDecayParameter (ctmcOfBoundedQ (pureKillingQ δ) δ) δ := by
  obtain ⟨hQ, hbd⟩ := isAbsorbingQMatrix_pureKillingQ hδ.le
  refine ⟨isHonestAbsorbingCTMC_ctmcOfBoundedQ hQ hδ hbd,
    isIrreducibleTransient_ctmcOfBoundedQ_of_reflTransGen hQ hδ hbd
      fun i j ↦ by cases i; cases j; exact .refl, ?_, hδ.le, ?_⟩
  · intro i; obtain rfl : i = () := rfl
    have hev : absorbingSurvivalProb (ctmcOfBoundedQ (pureKillingQ δ) δ) () =ᶠ[atTop]
        fun t ↦ Real.exp (-δ * t) := (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only
      rw [absorbingSurvivalProb_apply, ctmcOfBoundedQ_pureKillingQ_some_none hδ ht]
      ring
    exact (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))).congr' hev.symm
  · intro i j; obtain rfl : i = () := rfl; obtain rfl : j = () := rfl
    have hev : (fun t ↦ Real.log (ctmcOfBoundedQ (pureKillingQ δ) δ t (some ()) (some ())) / t)
        =ᶠ[atTop] fun _ ↦ -δ :=
      (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp only; rw [ctmcOfBoundedQ_pureKillingQ_some_some hδ ht.le, Real.log_exp,
          mul_div_cancel_right₀ _ ht.ne']
    exact tendsto_const_nhds.congr' hev.symm
end PureKillingWitness
end ProbabilityTheory
