module

public import PaperLib.Combinatorics.Words.Kolakoski
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Combinatorics.Enumerative.SuccessorArray
public import TauCeti.Probability.MarkovChain.MarkovProperty

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Process.SuccessorArray

/-!
# Two-State Symmetric Markov Kernels and Markov-Directed Kolakoski Sequences

This module constructs the two-state symmetric Markov transition kernel on $\mathbb{N}$ and
establishes exact multi-step transition formulas, prefix conditioning identities, visit-count tail
bounds, and the canonical statement of the Markov-directed Kolakoski density conjecture of
Boisson, Jamet, and Marcovici (2023):

1. **Two-state symmetric transition kernel (`ProbabilityTheory.twoPointProbMeasure`,
   `ProbabilityTheory.twoStateSymmetricKernel`)**:
   convex combination $(1 - p)\delta_x + p\delta_y$ on $\mathbb{N}$ and the Markov kernel on
   $\mathbb{N}$ switching between `a` and `b` with clamped probability $q = \max(0, \min(1, p))$
   and acting as the identity outside $\{a, b\}$, with unconditional `IsMarkovKernel` instance and
   pointwise/singleton evaluation lemmas.
2. **Exact $d$-step transition probabilities**:
   explicit closed forms for $((\kappa^d) x)\{y\}$ and their `.real` counterparts in terms of
   $(1 \pm (1 - 2p)^d)/2$, together with uniform interval bounds for $0 \le p \le 1$ and
   $\ell \le d$.
3. **History-prefix conditional transition identity and state support**:
   factorization of $P(H \cap \{\omega_s = x\})$ for prefix events $H$ ending at state $y$ at time
   $r \le s$ via `MeasureTheory.Measure.markovChainLaw_restrict_map_shift_iterate` and
   `MeasureTheory.Measure.markovChainLaw_map_eval`, and almost-sure containment in $\{a, b\}$ when
   the initial distribution is supported on $\{a, b\}$.
4. **Visit-count second-moment tail bound (`TauCeti.visitCount`,
   `ProbabilityTheory.tendsto_measureReal_visitCount_lt`)**:
   covariance computation for centered visit indicators, geometric-series bound on the second
   moment of `TauCeti.visitCount ω b M - M / 2` for $0 < p < 1$, and $O(1/M)$ Chebyshev decay of
   $P(\mathrm{visitCount}\, \omega\, b\, M < K)$.
5. **Open conjecture (`ProbabilityTheory.MarkovDirectedKolakoskiConjecture`)**:
   the conjecture of Boisson, Jamet, and Marcovici (2023) that for every $p \in (0, 1)$, the
   directed run-length sequence $\mathcal{O}_T$ of the two-state symmetric Markov chain on
   $\{1, 2\}$ started at $1$ has asymptotic density $1/2$ of `1`s almost surely.

## Main declarations

* `ProbabilityTheory.twoPointProbMeasure`, `ProbabilityTheory.twoPointProbMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_twoPointProbMeasure`.
* `ProbabilityTheory.twoStateSymmetricKernel`, `ProbabilityTheory.twoStateSymmetricKernel_def`,
  `ProbabilityTheory.twoStateSymmetricKernel_apply_left`,
  `ProbabilityTheory.twoStateSymmetricKernel_apply_right`,
  `ProbabilityTheory.twoStateSymmetricKernel_apply_other`,
  `ProbabilityTheory.twoStateSymmetricKernel_apply_singleton_left_left`,
  `ProbabilityTheory.twoStateSymmetricKernel_apply_singleton_left_right`,
  `ProbabilityTheory.twoStateSymmetricKernel_apply_singleton_right_left`,
  `ProbabilityTheory.twoStateSymmetricKernel_apply_singleton_right_right`,
  `ProbabilityTheory.twoStateSymmetricKernel_apply_singleton_of_ne`.
* `ProbabilityTheory.twoStateSymmetricKernel_pow_apply_left`,
  `ProbabilityTheory.twoStateSymmetricKernel_pow_apply_right`,
  `ProbabilityTheory.twoStateSymmetricKernel_pow_apply_singleton_left_left`,
  `ProbabilityTheory.twoStateSymmetricKernel_pow_apply_singleton_left_right`,
  `ProbabilityTheory.twoStateSymmetricKernel_pow_apply_singleton_right_left`,
  `ProbabilityTheory.twoStateSymmetricKernel_pow_apply_singleton_right_right`,
  `ProbabilityTheory.twoStateSymmetricKernel_pow_apply_singleton_ne`,
  `ProbabilityTheory.twoStateSymmetricKernel_pow_real_singleton_left_left`,
  `ProbabilityTheory.twoStateSymmetricKernel_pow_real_singleton_left_right`,
  `ProbabilityTheory.twoStateSymmetricKernel_pow_real_singleton_right_left`,
  `ProbabilityTheory.twoStateSymmetricKernel_pow_real_singleton_right_right`,
  `ProbabilityTheory.twoStateSymmetricKernel_pow_real_singleton_ne`,
  `ProbabilityTheory.le_twoStateSymmetricKernel_pow_real_singleton_left`,
  `ProbabilityTheory.twoStateSymmetricKernel_pow_real_singleton_left_le`.
* `ProbabilityTheory.markovChainLaw_prefix_inter_eval_eq`,
  `ProbabilityTheory.markovChainLaw_prefix_inter_eval_real_eq`,
  `ProbabilityTheory.markovChainLaw_eval_not_mem_pair_eq_zero`,
  `ProbabilityTheory.ae_mem_pair_of_markovChainLaw`,
  `ProbabilityTheory.ae_mem_pair_of_markovChainLaw_dirac`.
* `ProbabilityTheory.tendsto_measureReal_visitCount_lt`.
* `ProbabilityTheory.MarkovDirectedKolakoskiConjecture`,
  `ProbabilityTheory.markovDirectedKolakoskiConjecture_def`,
  `ProbabilityTheory.markovDirectedKolakoskiConjecture_iff`.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

section TwoStateKernel

/-- The two-point convex combination `(1 - p) • Measure.dirac x + p • Measure.dirac y` on `ℕ`.
-/
noncomputable def twoPointProbMeasure (x y : ℕ) (p : ℝ) : Measure ℕ :=
  ENNReal.ofReal (1 - p) • Measure.dirac x + ENNReal.ofReal p • Measure.dirac y

/-- Definitional unfolding of `ProbabilityTheory.twoPointProbMeasure`. -/
theorem twoPointProbMeasure_def (x y : ℕ) (p : ℝ) :
    twoPointProbMeasure x y p =
      ENNReal.ofReal (1 - p) • Measure.dirac x + ENNReal.ofReal p • Measure.dirac y := by
  rfl

/-- For `0 ≤ p ≤ 1`, `twoPointProbMeasure x y p` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_twoPointProbMeasure {x y : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointProbMeasure x y p) where
  measure_univ := by
    simp only [twoPointProbMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

/-- The two-state symmetric Markov transition kernel on `ℕ` between `a` and `b` with switching
probability `p` (clamped to `[0, 1]`), acting as `Measure.dirac x` outside `{a, b}`. -/
noncomputable def twoStateSymmetricKernel (a b : ℕ) (p : ℝ) : Kernel ℕ ℕ :=
  let q := max 0 (min 1 p)
  Kernel.mk
    (fun x ↦
      if x = a then twoPointProbMeasure a b q
      else if x = b then twoPointProbMeasure b a q
      else Measure.dirac x)
    Measurable.of_discrete

/-- Definitional unfolding of `ProbabilityTheory.twoStateSymmetricKernel`. -/
theorem twoStateSymmetricKernel_def (a b : ℕ) (p : ℝ) :
    twoStateSymmetricKernel a b p =
      let q := max 0 (min 1 p)
      Kernel.mk
        (fun x ↦
          if x = a then twoPointProbMeasure a b q
          else if x = b then twoPointProbMeasure b a q
          else Measure.dirac x)
        Measurable.of_discrete := by
  rfl

instance instIsMarkovKernelTwoStateSymmetricKernel (a b : ℕ) (p : ℝ) :
    IsMarkovKernel (twoStateSymmetricKernel a b p) where
  isProbabilityMeasure x := by
    dsimp only [twoStateSymmetricKernel, Kernel.coe_mk]
    have hq0 : 0 ≤ max 0 (min 1 p) := le_max_left 0 _
    have hq1 : max 0 (min 1 p) ≤ 1 := max_le zero_le_one (min_le_left 1 p)
    split_ifs
    · exact isProbabilityMeasure_twoPointProbMeasure hq0 hq1
    · exact isProbabilityMeasure_twoPointProbMeasure hq0 hq1
    · infer_instance

private lemma max_zero_min_one_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    max 0 (min 1 p) = p := by
  rw [min_eq_right hp1, max_eq_right hp0]

/-- Evaluation of `twoStateSymmetricKernel a b p` at `a` when `0 ≤ p ≤ 1`. -/
@[simp, grind =]
theorem twoStateSymmetricKernel_apply_left {a b : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoStateSymmetricKernel a b p a = twoPointProbMeasure a b p := by
  simp [twoStateSymmetricKernel, max_zero_min_one_eq hp0 hp1]

/-- Evaluation of `twoStateSymmetricKernel a b p` at `b` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
@[simp, grind =]
theorem twoStateSymmetricKernel_apply_right {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoStateSymmetricKernel a b p b = twoPointProbMeasure b a p := by
  simp [twoStateSymmetricKernel, hab.symm, max_zero_min_one_eq hp0 hp1]

/-- Evaluation of `twoStateSymmetricKernel a b p` at any state `x ∉ {a, b}`. -/
@[simp, grind =]
theorem twoStateSymmetricKernel_apply_other {a b x : ℕ} (hxa : x ≠ a) (hxb : x ≠ b) (p : ℝ) :
    twoStateSymmetricKernel a b p x = Measure.dirac x := by
  simp [twoStateSymmetricKernel, hxa, hxb]

/-- One-step holding probability at `a` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_apply_singleton_left_left {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoStateSymmetricKernel a b p a {a} = ENNReal.ofReal (1 - p) := by
  rw [twoStateSymmetricKernel_apply_left hp0 hp1, twoPointProbMeasure_def]
  simp [hab]

/-- One-step switching probability from `a` to `b` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_apply_singleton_left_right {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoStateSymmetricKernel a b p a {b} = ENNReal.ofReal p := by
  rw [twoStateSymmetricKernel_apply_left hp0 hp1, twoPointProbMeasure_def]
  simp [hab.symm]

/-- One-step switching probability from `b` to `a` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_apply_singleton_right_left {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoStateSymmetricKernel a b p b {a} = ENNReal.ofReal p := by
  rw [twoStateSymmetricKernel_apply_right hab hp0 hp1, twoPointProbMeasure_def]
  simp [hab]

/-- One-step holding probability at `b` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_apply_singleton_right_right {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoStateSymmetricKernel a b p b {b} = ENNReal.ofReal (1 - p) := by
  rw [twoStateSymmetricKernel_apply_right hab hp0 hp1, twoPointProbMeasure_def]
  simp [hab.symm]

/-- One-step transition probability from `x ∈ {a, b}` to any `y ∉ {a, b}` is `0`. -/
@[simp, grind =]
theorem twoStateSymmetricKernel_apply_singleton_of_ne {a b x y : ℕ}
    (hx : x = a ∨ x = b) (hya : y ≠ a) (hyb : y ≠ b) (p : ℝ) :
    twoStateSymmetricKernel a b p x {y} = 0 := by
  rcases hx with hxa | hxb
  · subst hxa
    simp [twoStateSymmetricKernel, twoPointProbMeasure, hya.symm, hyb.symm]
  · subst hxb
    by_cases hba : x = a
    · simp [twoStateSymmetricKernel, twoPointProbMeasure, hba, hya.symm]
    · simp [twoStateSymmetricKernel, twoPointProbMeasure, hba, hya.symm, hyb.symm]

end TwoStateKernel

section KernelPowers

private lemma abs_one_sub_two_mul_pow_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    |(1 - 2 * p) ^ d| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma one_add_pow_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    0 ≤ (1 + (1 - 2 * p) ^ d) / 2 := by
  have h := (abs_le.mp (abs_one_sub_two_mul_pow_le_one hp0 hp1 d)).1
  linarith

private lemma one_sub_pow_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    0 ≤ (1 - (1 - 2 * p) ^ d) / 2 := by
  have h := (abs_le.mp (abs_one_sub_two_mul_pow_le_one hp0 hp1 d)).2
  linarith

private lemma twoStateSymmetricKernel_pow_apply_pair {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    (twoStateSymmetricKernel a b p ^ d) a =
      twoPointProbMeasure a b ((1 - (1 - 2 * p) ^ d) / 2) ∧
    (twoStateSymmetricKernel a b p ^ d) b =
      twoPointProbMeasure b a ((1 - (1 - 2 * p) ^ d) / 2) := by
  set κ := twoStateSymmetricKernel a b p
  induction d with
  | zero =>
    rw [pow_zero]
    change Kernel.id a = _ ∧ Kernel.id b = _
    rw [Kernel.id_apply, Kernel.id_apply]
    simp [twoPointProbMeasure_def]
  | succ d ih =>
    set qd := (1 - (1 - 2 * p) ^ d) / 2
    have hqd0 : 0 ≤ qd := one_sub_pow_nonneg hp0 hp1 d
    have h1qd0 : 0 ≤ 1 - qd := by
      have h := one_add_pow_nonneg hp0 hp1 d
      dsimp [qd]
      linarith
    have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hstep : ∀ u v : ℕ,
        κ u = twoPointProbMeasure u v p →
        (κ ^ d) u = twoPointProbMeasure u v qd →
        (κ ^ d) v = twoPointProbMeasure v u qd →
        (κ ^ (d + 1)) u = twoPointProbMeasure u v ((1 - (1 - 2 * p) ^ (d + 1)) / 2) := by
      intro u v hku hdu hdv
      rw [pow_succ]
      change ((κ ^ d) ∘ₖ κ) u = _
      rw [Kernel.comp_apply, hku, twoPointProbMeasure_def, Measure.comp_add,
        Measure.comp_smul, Measure.comp_smul, Measure.dirac_bind (Kernel.measurable _),
        Measure.dirac_bind (Kernel.measurable _), hdu, hdv]
      simp only [twoPointProbMeasure_def, smul_add, smul_smul, ← ENNReal.ofReal_mul h1p0,
        ← ENNReal.ofReal_mul hp0]
      rw [add_comm (ENNReal.ofReal (p * (1 - qd)) • Measure.dirac v),
        add_add_add_comm, ← add_smul, ← add_smul,
        ← ENNReal.ofReal_add (mul_nonneg h1p0 h1qd0) (mul_nonneg hp0 hqd0),
        ← ENNReal.ofReal_add (mul_nonneg h1p0 hqd0) (mul_nonneg hp0 h1qd0)]
      have hcoeff1 : (1 - p) * (1 - qd) + p * qd = 1 - (1 - (1 - 2 * p) ^ (d + 1)) / 2 := by
        dsimp [qd]; ring
      have hcoeff2 : (1 - p) * qd + p * (1 - qd) = (1 - (1 - 2 * p) ^ (d + 1)) / 2 := by
        dsimp [qd]; ring
      rw [hcoeff1, hcoeff2]
    exact ⟨hstep a b (twoStateSymmetricKernel_apply_left hp0 hp1) ih.1 ih.2,
      hstep b a (twoStateSymmetricKernel_apply_right hab hp0 hp1) ih.2 ih.1⟩

/-- Exact `d`-step transition law starting from `a` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_pow_apply_left {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    (twoStateSymmetricKernel a b p ^ d) a =
      twoPointProbMeasure a b ((1 - (1 - 2 * p) ^ d) / 2) :=
  (twoStateSymmetricKernel_pow_apply_pair hab hp0 hp1 d).1

/-- Exact `d`-step transition law starting from `b` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_pow_apply_right {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    (twoStateSymmetricKernel a b p ^ d) b =
      twoPointProbMeasure b a ((1 - (1 - 2 * p) ^ d) / 2) :=
  (twoStateSymmetricKernel_pow_apply_pair hab hp0 hp1 d).2

/-- Exact `d`-step return probability from `a` to `a` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_pow_apply_singleton_left_left {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    ((twoStateSymmetricKernel a b p ^ d) a) {a} =
      ENNReal.ofReal ((1 + (1 - 2 * p) ^ d) / 2) := by
  rw [twoStateSymmetricKernel_pow_apply_left hab hp0 hp1 d, twoPointProbMeasure_def]
  simp [hab, show (1 : ℝ) - (1 - (1 - 2 * p) ^ d) / 2 = (1 + (1 - 2 * p) ^ d) / 2 by ring]

/-- Exact `d`-step transition probability from `a` to `b` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_pow_apply_singleton_left_right {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    ((twoStateSymmetricKernel a b p ^ d) a) {b} =
      ENNReal.ofReal ((1 - (1 - 2 * p) ^ d) / 2) := by
  rw [twoStateSymmetricKernel_pow_apply_left hab hp0 hp1 d, twoPointProbMeasure_def]
  simp [hab.symm]

/-- Exact `d`-step transition probability from `b` to `a` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_pow_apply_singleton_right_left {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    ((twoStateSymmetricKernel a b p ^ d) b) {a} =
      ENNReal.ofReal ((1 - (1 - 2 * p) ^ d) / 2) := by
  rw [twoStateSymmetricKernel_pow_apply_right hab hp0 hp1 d, twoPointProbMeasure_def]
  simp [hab]

/-- Exact `d`-step return probability from `b` to `b` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_pow_apply_singleton_right_right {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    ((twoStateSymmetricKernel a b p ^ d) b) {b} =
      ENNReal.ofReal ((1 + (1 - 2 * p) ^ d) / 2) := by
  rw [twoStateSymmetricKernel_pow_apply_right hab hp0 hp1 d, twoPointProbMeasure_def]
  simp [hab.symm, show (1 : ℝ) - (1 - (1 - 2 * p) ^ d) / 2 = (1 + (1 - 2 * p) ^ d) / 2 by ring]

private lemma twoStateSymmetricKernel_eq_clamped (a b : ℕ) (p : ℝ) :
    twoStateSymmetricKernel a b p = twoStateSymmetricKernel a b (max 0 (min 1 p)) := by
  ext x s _
  simp only [twoStateSymmetricKernel, Kernel.coe_mk]
  have hclamp : max 0 (min 1 (max 0 (min 1 p))) = max 0 (min 1 p) := by
    rw [min_eq_right (max_le zero_le_one (min_le_left 1 p)),
      max_eq_right (le_max_left 0 (min 1 p))]
  rw [hclamp]

private lemma twoStateSymmetricKernel_pow_apply_self_eq (a : ℕ) (p : ℝ) (d : ℕ) :
    (twoStateSymmetricKernel a a p ^ d) a = Measure.dirac a := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact Kernel.id_apply a
  | succ d ih =>
    rw [pow_succ]
    change ((twoStateSymmetricKernel a a p ^ d) ∘ₖ twoStateSymmetricKernel a a p) a = _
    have h1 : twoStateSymmetricKernel a a p a = Measure.dirac a := by
      let q := max 0 (min 1 p)
      have hq0 : 0 ≤ q := le_max_left 0 _
      have hq1 : q ≤ 1 := max_le zero_le_one (min_le_left 1 p)
      rw [twoStateSymmetricKernel_eq_clamped a a p, twoStateSymmetricKernel_apply_left hq0 hq1,
        twoPointProbMeasure_def, ← add_smul,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel, ENNReal.ofReal_one, one_smul]
    rw [Kernel.comp_apply, h1, Measure.dirac_bind (Kernel.measurable _), ih]

private lemma twoStateSymmetricKernel_pow_compl_pair_eq_zero {a b x : ℕ}
    (hx : x ∈ ({a, b} : Set ℕ)) (p : ℝ) (d : ℕ) :
    ((twoStateSymmetricKernel a b p ^ d) x) ({a, b}ᶜ) = 0 := by
  by_cases hab : a = b
  · subst hab
    have hxa : x = a := by rcases hx with h | h <;> exact h
    subst hxa
    rw [twoStateSymmetricKernel_pow_apply_self_eq,
      Measure.dirac_apply' _ (MeasurableSet.of_discrete : MeasurableSet ({x, x}ᶜ))]
    simp
  · let q := max 0 (min 1 p)
    have hq0 : 0 ≤ q := le_max_left 0 _
    have hq1 : q ≤ 1 := max_le zero_le_one (min_le_left 1 p)
    rw [twoStateSymmetricKernel_eq_clamped a b p]
    rcases hx with hxa | hxb
    · rw [hxa, twoStateSymmetricKernel_pow_apply_left hab hq0 hq1 d, twoPointProbMeasure_def]
      simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete : MeasurableSet ({a, b}ᶜ))]
    · rw [hxb, twoStateSymmetricKernel_pow_apply_right hab hq0 hq1 d, twoPointProbMeasure_def]
      simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete : MeasurableSet ({a, b}ᶜ))]

/-- For `x ∈ {a, b}` and `y ∉ {a, b}`, the `d`-step transition probability from `x` to `y` is
`0`. -/
theorem twoStateSymmetricKernel_pow_apply_singleton_ne {a b x y : ℕ}
    (hx : x ∈ ({a, b} : Set ℕ)) (hya : y ≠ a) (hyb : y ≠ b) (p : ℝ) (d : ℕ) :
    ((twoStateSymmetricKernel a b p ^ d) x) {y} = 0 := by
  have hsub : ({y} : Set ℕ) ⊆ ({a, b}ᶜ) := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simp [hya, hyb]
  exact le_antisymm
    ((measure_mono hsub).trans (twoStateSymmetricKernel_pow_compl_pair_eq_zero hx p d).le)
    bot_le

/-- Real-valued `d`-step return probability from `a` to `a` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_pow_real_singleton_left_left {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    ((twoStateSymmetricKernel a b p ^ d) a).real {a} = (1 + (1 - 2 * p) ^ d) / 2 := by
  rw [Measure.real, twoStateSymmetricKernel_pow_apply_singleton_left_left hab hp0 hp1 d,
    ENNReal.toReal_ofReal (one_add_pow_nonneg hp0 hp1 d)]

/-- Real-valued `d`-step transition probability from `a` to `b` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_pow_real_singleton_left_right {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    ((twoStateSymmetricKernel a b p ^ d) a).real {b} = (1 - (1 - 2 * p) ^ d) / 2 := by
  rw [Measure.real, twoStateSymmetricKernel_pow_apply_singleton_left_right hab hp0 hp1 d,
    ENNReal.toReal_ofReal (one_sub_pow_nonneg hp0 hp1 d)]

/-- Real-valued `d`-step transition probability from `b` to `a` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_pow_real_singleton_right_left {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    ((twoStateSymmetricKernel a b p ^ d) b).real {a} = (1 - (1 - 2 * p) ^ d) / 2 := by
  rw [Measure.real, twoStateSymmetricKernel_pow_apply_singleton_right_left hab hp0 hp1 d,
    ENNReal.toReal_ofReal (one_sub_pow_nonneg hp0 hp1 d)]

/-- Real-valued `d`-step return probability from `b` to `b` when `a ≠ b` and `0 ≤ p ≤ 1`. -/
theorem twoStateSymmetricKernel_pow_real_singleton_right_right {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    ((twoStateSymmetricKernel a b p ^ d) b).real {b} = (1 + (1 - 2 * p) ^ d) / 2 := by
  rw [Measure.real, twoStateSymmetricKernel_pow_apply_singleton_right_right hab hp0 hp1 d,
    ENNReal.toReal_ofReal (one_add_pow_nonneg hp0 hp1 d)]

/-- Real-valued `d`-step transition probability from `x ∈ {a, b}` to `y ∉ {a, b}` is `0`. -/
theorem twoStateSymmetricKernel_pow_real_singleton_ne {a b x y : ℕ}
    (hx : x ∈ ({a, b} : Set ℕ)) (hya : y ≠ a) (hyb : y ≠ b) (p : ℝ) (d : ℕ) :
    ((twoStateSymmetricKernel a b p ^ d) x).real {y} = 0 := by
  rw [Measure.real, twoStateSymmetricKernel_pow_apply_singleton_ne hx hya hyb p d,
    ENNReal.toReal_zero]

/-- Uniform lower bound on the `d`-step probability of visiting `a` from `x ∈ {a, b}` for
`ℓ ≤ d`. -/
theorem le_twoStateSymmetricKernel_pow_real_singleton_left {a b x : ℕ} (hab : a ≠ b)
    (hx : x ∈ ({a, b} : Set ℕ)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ℓ d : ℕ}
    (hℓd : ℓ ≤ d) :
    (1 - |1 - 2 * p| ^ ℓ) / 2 ≤ ((twoStateSymmetricKernel a b p ^ d) x).real {a} := by
  have hpow_le : |1 - 2 * p| ^ d ≤ |1 - 2 * p| ^ ℓ :=
    pow_le_pow_of_le_one (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) hℓd
  rcases hx with hxa | hxb
  · rw [hxa, twoStateSymmetricKernel_pow_real_singleton_left_left hab hp0 hp1 d]
    have h1 := (abs_le.mp (le_rfl : |(1 - 2 * p) ^ d| ≤ |(1 - 2 * p) ^ d|)).1
    rw [abs_pow] at h1
    linarith
  · rw [hxb, twoStateSymmetricKernel_pow_real_singleton_right_left hab hp0 hp1 d]
    have h2 := (abs_le.mp (le_rfl : |(1 - 2 * p) ^ d| ≤ |(1 - 2 * p) ^ d|)).2
    rw [abs_pow] at h2
    linarith

/-- Uniform upper bound on the `d`-step probability of visiting `a` from `x ∈ {a, b}` for
`ℓ ≤ d`. -/
theorem twoStateSymmetricKernel_pow_real_singleton_left_le {a b x : ℕ} (hab : a ≠ b)
    (hx : x ∈ ({a, b} : Set ℕ)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ℓ d : ℕ}
    (hℓd : ℓ ≤ d) :
    ((twoStateSymmetricKernel a b p ^ d) x).real {a} ≤ (1 + |1 - 2 * p| ^ ℓ) / 2 := by
  have hpow_le : |1 - 2 * p| ^ d ≤ |1 - 2 * p| ^ ℓ :=
    pow_le_pow_of_le_one (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) hℓd
  rcases hx with hxa | hxb
  · rw [hxa, twoStateSymmetricKernel_pow_real_singleton_left_left hab hp0 hp1 d]
    have h2 := (abs_le.mp (le_rfl : |(1 - 2 * p) ^ d| ≤ |(1 - 2 * p) ^ d|)).2
    rw [abs_pow] at h2
    linarith
  · rw [hxb, twoStateSymmetricKernel_pow_real_singleton_right_left hab hp0 hp1 d]
    have h1 := (abs_le.mp (le_rfl : |(1 - 2 * p) ^ d| ≤ |(1 - 2 * p) ^ d|)).1
    rw [abs_pow] at h1
    linarith

end KernelPowers

section PrefixConditioning

/-- Conditional transition factorization on history prefixes for `twoStateSymmetricKernel`: if
every prefix in `A` ends at `y` at time `r ≤ s`, then
`P(H ∩ {ω s = x}) = P(H) * (κ ^ (s - r)) y {x}`. -/
theorem markovChainLaw_prefix_inter_eval_eq (a b : ℕ) (p : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {r s : ℕ} (hrs : r ≤ s) (A : Set (Fin (r + 1) → ℕ))
    {y : ℕ} (hAy : ∀ w ∈ A, w (Fin.last r) = y) (x : ℕ) :
    TauCeti.Probability.markovChainLaw ν (twoStateSymmetricKernel a b p)
        (((fun (ω : ℕ → ℕ) (i : Fin (r + 1)) ↦ ω i.1) ⁻¹' A) ∩ {ω | ω s = x}) =
      TauCeti.Probability.markovChainLaw ν (twoStateSymmetricKernel a b p)
          ((fun (ω : ℕ → ℕ) (i : Fin (r + 1)) ↦ ω i.1) ⁻¹' A) *
        ((twoStateSymmetricKernel a b p ^ (s - r)) y) {x} := by
  set κ := twoStateSymmetricKernel a b p
  set P := TauCeti.Probability.markovChainLaw ν κ
  set H := (fun (ω : ℕ → ℕ) (i : Fin (r + 1)) ↦ ω i.1) ⁻¹' A
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hx_meas : MeasurableSet {ω : ℕ → ℕ | ω (s - r) = x} :=
    measurableSet_eq_fun (measurable_pi_apply (s - r)) measurable_const
  have hshift_set : {ω : ℕ → ℕ | ω s = x} =
      (TauCeti.Probability.shift ℕ)^[r] ⁻¹' {ω : ℕ → ℕ | ω (s - r) = x} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, TauCeti.Probability.shift_iterate_apply]
    rw [show s - r + r = s by omega]
  have h1 : P (H ∩ {ω | ω s = x}) =
      ((P.restrict H).map (TauCeti.Probability.shift ℕ)^[r]) {ω | ω (s - r) = x} := by
    rw [hshift_set, Set.inter_comm,
      ← Measure.restrict_apply (hx_meas.preimage (TauCeti.Probability.measurable_shift_iterate r)),
      Measure.map_apply (TauCeti.Probability.measurable_shift_iterate r) hx_meas]
  have h2 : TauCeti.Probability.markovChainLaw ((P.restrict H).map fun ω ↦ ω r) κ
      {ω | ω (s - r) = x} =
      ((κ ^ (s - r)) ∘ₘ ((P.restrict H).map fun ω ↦ ω r)) {x} := by
    have hpre : {ω : ℕ → ℕ | ω (s - r) = x} = (fun ω : ℕ → ℕ ↦ ω (s - r)) ⁻¹' {x} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply (s - r)) (measurableSet_singleton x),
      Measure.markovChainLaw_map_eval]
  have hmap_r : ((P.restrict H).map fun ω : ℕ → ℕ ↦ ω r) = P H • Measure.dirac y := by
    ext B hB
    rw [Measure.map_apply (measurable_pi_apply r) hB,
      Measure.restrict_apply (hB.preimage (measurable_pi_apply r)),
      smul_apply, smul_eq_mul, Measure.dirac_apply' y hB]
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hyB, Pi.one_apply, mul_one]
      congr 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_right_iff_imp]
      intro hω
      have hlast : ω r = y := hAy _ hω
      rw [hlast]
      exact hyB
    · rw [Set.indicator_of_notMem hyB, mul_zero]
      have hemp : (fun ω : ℕ → ℕ ↦ ω r) ⁻¹' B ∩ H = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hωB hωH
        have hlast : ω r = y := hAy _ hωH
        rw [hlast] at hωB
        exact hyB hωB
      rw [hemp, measure_empty]
  rw [h1, Measure.markovChainLaw_restrict_map_shift_iterate ν κ r hA, h2, hmap_r,
    Measure.comp_smul, Measure.dirac_bind (Kernel.measurable _), smul_apply, smul_eq_mul]

/-- Real-valued conditional transition factorization on history prefixes for
`twoStateSymmetricKernel`. -/
theorem markovChainLaw_prefix_inter_eval_real_eq (a b : ℕ) (p : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {r s : ℕ} (hrs : r ≤ s) (A : Set (Fin (r + 1) → ℕ))
    {y : ℕ} (hAy : ∀ w ∈ A, w (Fin.last r) = y) (x : ℕ) :
    (TauCeti.Probability.markovChainLaw ν (twoStateSymmetricKernel a b p)).real
        (((fun (ω : ℕ → ℕ) (i : Fin (r + 1)) ↦ ω i.1) ⁻¹' A) ∩ {ω | ω s = x}) =
      (TauCeti.Probability.markovChainLaw ν (twoStateSymmetricKernel a b p)).real
          ((fun (ω : ℕ → ℕ) (i : Fin (r + 1)) ↦ ω i.1) ⁻¹' A) *
        ((twoStateSymmetricKernel a b p ^ (s - r)) y).real {x} := by
  simp only [Measure.real, markovChainLaw_prefix_inter_eval_eq a b p ν hrs A hAy x,
    ENNReal.toReal_mul]

/-- For any initial measure `ν` with `ν ({a, b}ᶜ) = 0`, the chain has probability `0` of
occupying a state outside `{a, b}` at any time `n`. -/
theorem markovChainLaw_eval_not_mem_pair_eq_zero {a b : ℕ} (p : ℝ) {ν : Measure ℕ}
    (hν : ν ({a, b}ᶜ) = 0) (n : ℕ) :
    TauCeti.Probability.markovChainLaw ν (twoStateSymmetricKernel a b p)
      {ω | ω n ≠ a ∧ ω n ≠ b} = 0 := by
  have hpre : {ω : ℕ → ℕ | ω n ≠ a ∧ ω n ≠ b} = (fun ω : ℕ → ℕ ↦ ω n) ⁻¹' ({a, b}ᶜ) := by
    ext ω
    simp [not_or]
  rw [hpre, ← Measure.map_apply (measurable_pi_apply n) MeasurableSet.of_discrete,
    Measure.markovChainLaw_map_eval, Measure.comp_eq_sum_of_countable,
    Measure.sum_apply _ MeasurableSet.of_discrete, tsum_eq_zero_iff]
  intro x
  rw [smul_apply, smul_eq_mul]
  by_cases hx : x ∈ ({a, b} : Set ℕ)
  · rw [twoStateSymmetricKernel_pow_compl_pair_eq_zero hx p n, mul_zero]
  · have hx_compl : ({x} : Set ℕ) ⊆ ({a, b}ᶜ) := by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hx
    have hνx : ν {x} = 0 := le_antisymm ((measure_mono hx_compl).trans hν.le) bot_le
    rw [hνx, zero_mul]

/-- If `ν ({a, b}ᶜ) = 0`, then almost every trajectory of the two-state symmetric Markov chain
remains in `{a, b}` at all times `n : ℕ`. -/
theorem ae_mem_pair_of_markovChainLaw {a b : ℕ} (p : ℝ) {ν : Measure ℕ}
    (hν : ν ({a, b}ᶜ) = 0) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw ν (twoStateSymmetricKernel a b p)),
      ∀ n, ω n = a ∨ ω n = b := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  simpa only [not_or] using markovChainLaw_eval_not_mem_pair_eq_zero p hν n

/-- Started at `a`, almost every trajectory of `twoStateSymmetricKernel a b p` remains in
`{a, b}` at all times `n : ℕ`. -/
theorem ae_mem_pair_of_markovChainLaw_dirac (a b : ℕ) (p : ℝ) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac a)
      (twoStateSymmetricKernel a b p)),
      ∀ n, ω n = a ∨ ω n = b := by
  refine ae_mem_pair_of_markovChainLaw p ?_
  rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  simp

end PrefixConditioning

section VisitCountTail

private noncomputable def centeredVisitIndicator (b j : ℕ) (ω : ℕ → ℕ) : ℝ :=
  (if ω j = b then (1 : ℝ) else 0) - 1 / 2

private lemma measurable_centeredVisitIndicator (b j : ℕ) :
    Measurable (centeredVisitIndicator b j) :=
  (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
    (measurable_const : Measurable (fun _ ↦ (1 : ℝ))) measurable_const).sub measurable_const

private lemma abs_centeredVisitIndicator_le (b j : ℕ) (ω : ℕ → ℕ) :
    |centeredVisitIndicator b j ω| ≤ 1 / 2 := by
  dsimp [centeredVisitIndicator]
  split_ifs <;> norm_num

private lemma integrable_centeredVisitIndicator_mul (P : Measure (ℕ → ℕ)) [IsFiniteMeasure P]
    (b i j : ℕ) :
    Integrable (fun ω ↦ centeredVisitIndicator b i ω * centeredVisitIndicator b j ω) P := by
  refine Integrable.of_bound
    ((measurable_centeredVisitIndicator b i).mul
      (measurable_centeredVisitIndicator b j)).aestronglyMeasurable
    (1 / 4) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |centeredVisitIndicator b i ω| * |centeredVisitIndicator b j ω|
        ≤ (1 / 2) * (1 / 2) := mul_le_mul (abs_centeredVisitIndicator_le b i ω)
          (abs_centeredVisitIndicator_le b j ω) (abs_nonneg _) (by norm_num)
    _ = 1 / 4 := by norm_num

private lemma sum_centeredVisitIndicator_eq (b M : ℕ) (ω : ℕ → ℕ) :
    (∑ j ∈ Finset.range M, centeredVisitIndicator b j ω) =
      (TauCeti.visitCount ω b M : ℝ) - (M : ℝ) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, TauCeti.visitCount_succ]
    dsimp [centeredVisitIndicator]
    split_ifs <;> push_cast <;> ring

private lemma measureReal_eq_left_add_measureReal_eq_right {a b : ℕ} (hab : a ≠ b)
    (p : ℝ) {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν : ν ({a, b}ᶜ) = 0) (i : ℕ) :
    (TauCeti.Probability.markovChainLaw ν (twoStateSymmetricKernel a b p)).real {ω | ω i = a} +
      (TauCeti.Probability.markovChainLaw ν (twoStateSymmetricKernel a b p)).real
        {ω | ω i = b} = 1 := by
  have ha_m : MeasurableSet {ω : ℕ → ℕ | ω i = a} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hb_m : MeasurableSet {ω : ℕ → ℕ | ω i = b} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hdisj : Disjoint {ω : ℕ → ℕ | ω i = a} {ω : ℕ → ℕ | ω i = b} := by
    rw [Set.disjoint_left]
    intro ω ha hb
    exact hab (ha.symm.trans hb)
  have hunion : {ω : ℕ → ℕ | ω i = a} ∪ {ω : ℕ → ℕ | ω i = b} =
      ({ω : ℕ → ℕ | ω i ≠ a ∧ ω i ≠ b})ᶜ := by
    ext ω
    simp [or_iff_not_and_not]
  have hcompl_m : MeasurableSet {ω : ℕ → ℕ | ω i ≠ a ∧ ω i ≠ b} :=
    ha_m.compl.inter hb_m.compl
  rw [← measureReal_union hdisj hb_m, hunion, measureReal_compl hcompl_m]
  simp [Measure.real, markovChainLaw_eval_not_mem_pair_eq_zero p hν i]

private lemma integral_centeredVisitIndicator_mul_of_le {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ν ({a, b}ᶜ) = 0) {i j : ℕ} (hij : i ≤ j) :
    ∫ ω, centeredVisitIndicator b i ω * centeredVisitIndicator b j ω ∂
        (TauCeti.Probability.markovChainLaw ν (twoStateSymmetricKernel a b p)) =
      (1 - 2 * p) ^ (j - i) / 4 := by
  set κ := twoStateSymmetricKernel a b p
  set P := TauCeti.Probability.markovChainLaw ν κ
  let E : ℕ → ℕ → Set (ℕ → ℕ) := fun u v ↦ {ω | ω i = u} ∩ {ω | ω j = v}
  have hE : ∀ u v : ℕ, MeasurableSet (E u v) := fun u v ↦
    (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
  have hInt : ∀ u v : ℕ,
      Integrable (fun ω ↦ (1 / 4 : ℝ) * (E u v).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    fun u v ↦ ((integrable_const (1 : ℝ)).indicator (hE u v)).const_mul (1 / 4)
  have hae : (fun ω ↦ centeredVisitIndicator b i ω * centeredVisitIndicator b j ω) =ᵐ[P]
      fun ω ↦ (1 / 4 : ℝ) * (E a a).indicator (fun _ ↦ (1 : ℝ)) ω -
        (1 / 4 : ℝ) * (E a b).indicator (fun _ ↦ (1 : ℝ)) ω -
        (1 / 4 : ℝ) * (E b a).indicator (fun _ ↦ (1 : ℝ)) ω +
        (1 / 4 : ℝ) * (E b b).indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [ae_mem_pair_of_markovChainLaw p hν] with ω hω
    rcases hω i with hi | hi <;> rcases hω j with hj | hj
    · simp [centeredVisitIndicator, E, hi, hj, hab]; ring
    · simp [centeredVisitIndicator, E, hi, hj, hab, hab.symm]; ring
    · simp [centeredVisitIndicator, E, hi, hj, hab, hab.symm]; ring
    · simp [centeredVisitIndicator, E, hi, hj, hab.symm]; ring
  have hint_eq : ∀ u v : ℕ,
      (∫ ω, (1 / 4 : ℝ) * (E u v).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
        (1 / 4 : ℝ) * P.real (E u v) := fun u v ↦ by
    rw [integral_const_mul, integral_indicator (hE u v), setIntegral_const, smul_eq_mul, mul_one]
  rw [integral_congr_ae hae, integral_add _ (hInt b b), integral_sub _ (hInt b a),
    integral_sub (hInt a a) (hInt a b), hint_eq a a, hint_eq a b, hint_eq b a, hint_eq b b]
  · have hfac : ∀ u v : ℕ, P.real (E u v) = P.real {ω | ω i = u} * ((κ ^ (j - i)) u).real {v} :=
      fun u v ↦ markovChainLaw_prefix_inter_eval_real_eq a b p ν hij
        {w : Fin (i + 1) → ℕ | w (Fin.last i) = u} (fun _ h ↦ h) v
    rw [hfac a a, hfac a b, hfac b a, hfac b b,
      twoStateSymmetricKernel_pow_real_singleton_left_left hab hp0 hp1 (j - i),
      twoStateSymmetricKernel_pow_real_singleton_left_right hab hp0 hp1 (j - i),
      twoStateSymmetricKernel_pow_real_singleton_right_left hab hp0 hp1 (j - i),
      twoStateSymmetricKernel_pow_real_singleton_right_right hab hp0 hp1 (j - i)]
    have hsum := measureReal_eq_left_add_measureReal_eq_right hab p hν i
    calc
      (1 / 4 : ℝ) * (P.real {ω | ω i = a} * ((1 + (1 - 2 * p) ^ (j - i)) / 2)) -
          1 / 4 * (P.real {ω | ω i = a} * ((1 - (1 - 2 * p) ^ (j - i)) / 2)) -
          1 / 4 * (P.real {ω | ω i = b} * ((1 - (1 - 2 * p) ^ (j - i)) / 2)) +
          1 / 4 * (P.real {ω | ω i = b} * ((1 + (1 - 2 * p) ^ (j - i)) / 2))
          = (1 - 2 * p) ^ (j - i) / 4 * (P.real {ω | ω i = a} + P.real {ω | ω i = b}) := by ring
      _ = (1 - 2 * p) ^ (j - i) / 4 := by rw [hsum, mul_one]
  · exact (hInt a a).sub (hInt a b)
  · exact ((hInt a a).sub (hInt a b)).sub (hInt b a)

private lemma integral_visitCount_sub_half_sq_le {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ν ({a, b}ᶜ) = 0) (M : ℕ) :
    ∫ ω, ((TauCeti.visitCount ω b M : ℝ) - (M : ℝ) / 2) ^ 2 ∂
        (TauCeti.Probability.markovChainLaw ν (twoStateSymmetricKernel a b p)) ≤
      (M : ℝ) / (2 * (1 - |1 - 2 * p|)) := by
  set P := TauCeti.Probability.markovChainLaw ν (twoStateSymmetricKernel a b p)
  set ρ : ℝ := |1 - 2 * p|
  have hρ0 : 0 ≤ ρ := abs_nonneg _
  have hρ1 : ρ < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hsq : (fun ω ↦ ((TauCeti.visitCount ω b M : ℝ) - (M : ℝ) / 2) ^ 2) =
      fun ω ↦ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        centeredVisitIndicator b i ω * centeredVisitIndicator b j ω := by
    ext ω
    rw [← sum_centeredVisitIndicator_eq b M ω, sq, Finset.sum_mul_sum]
  rw [hsq, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ integrable_centeredVisitIndicator_mul P b i j]
  have hgeom : ∑ d ∈ Finset.range M, ρ ^ d ≤ 1 / (1 - ρ) := by
    rw [geom_sum_eq hρ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hρ0 M)) h1ρ.le
  have hrow : ∀ i ∈ Finset.range M,
      (∫ ω, ∑ j ∈ Finset.range M, centeredVisitIndicator b i ω * centeredVisitIndicator b j ω ∂P) ≤
        1 / (2 * (1 - ρ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [integral_finsetSum _ fun j _ ↦ integrable_centeredVisitIndicator_mul P b i j]
    have hpt : ∀ j ∈ Finset.range M,
        (∫ ω, centeredVisitIndicator b i ω * centeredVisitIndicator b j ω ∂P) ≤
          (if j ≤ i then ρ ^ (i - j) / 4 else 0) +
            (if i ≤ j then ρ ^ (j - i) / 4 else 0) := by
      intro j _
      rcases le_total j i with hji | hij
      · have hle : ∫ ω, centeredVisitIndicator b i ω * centeredVisitIndicator b j ω ∂P ≤
            ρ ^ (i - j) / 4 := by
          simp_rw [mul_comm (centeredVisitIndicator b i _)]
          rw [integral_centeredVisitIndicator_mul_of_le hab hp0.le hp1.le hν hji, ← abs_pow]
          exact div_le_div_of_nonneg_right (le_abs_self _) (by norm_num)
        split_ifs <;> linarith [pow_nonneg hρ0 (i - j), pow_nonneg hρ0 (j - i)]
      · have hle : ∫ ω, centeredVisitIndicator b i ω * centeredVisitIndicator b j ω ∂P ≤
            ρ ^ (j - i) / 4 := by
          rw [integral_centeredVisitIndicator_mul_of_le hab hp0.le hp1.le hν hij, ← abs_pow]
          exact div_le_div_of_nonneg_right (le_abs_self _) (by norm_num)
        split_ifs <;> linarith [pow_nonneg hρ0 (i - j), pow_nonneg hρ0 (j - i)]
    have hsum1 : (∑ j ∈ Finset.range M, if j ≤ i then ρ ^ (i - j) / 4 else 0) ≤
        ∑ d ∈ Finset.range M, ρ ^ d / 4 := by
      rw [← Finset.sum_filter]
      have hnbij :
          (∑ j ∈ (Finset.range M).filter (· ≤ i), ρ ^ (i - j) / 4) =
            ∑ d ∈ Finset.range (i + 1), ρ ^ d / 4 := by
        refine Finset.sum_nbij' (fun j ↦ i - j) (fun d ↦ i - d) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [Finset.mem_range]
          omega
        · intro d hd
          rw [Finset.mem_range] at hd
          rw [Finset.mem_filter, Finset.mem_range]
          omega
        · intro j hj
          rw [Finset.mem_filter] at hj
          omega
        · intro d hd
          rw [Finset.mem_range] at hd
          omega
      rw [hnbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega)) (fun _ _ _ ↦ by positivity)
    have hsum2 : (∑ j ∈ Finset.range M, if i ≤ j then ρ ^ (j - i) / 4 else 0) ≤
        ∑ d ∈ Finset.range M, ρ ^ d / 4 := by
      rw [← Finset.sum_filter]
      have hnbij :
          (∑ j ∈ (Finset.range M).filter (i ≤ ·), ρ ^ (j - i) / 4) =
            ∑ d ∈ Finset.range (M - i), ρ ^ d / 4 := by
        refine Finset.sum_nbij' (fun j ↦ j - i) (fun d ↦ i + d) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [Finset.mem_range]
          omega
        · intro d hd
          rw [Finset.mem_range] at hd
          rw [Finset.mem_filter, Finset.mem_range]
          omega
        · intro j hj
          rw [Finset.mem_filter] at hj
          omega
        · intro d _
          omega
      rw [hnbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega)) (fun _ _ _ ↦ by positivity)
    calc
      (∑ j ∈ Finset.range M, ∫ ω, centeredVisitIndicator b i ω * centeredVisitIndicator b j ω ∂P)
          ≤ ∑ j ∈ Finset.range M,
              ((if j ≤ i then ρ ^ (i - j) / 4 else 0) +
                (if i ≤ j then ρ ^ (j - i) / 4 else 0)) :=
            Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.range M, if j ≤ i then ρ ^ (i - j) / 4 else 0) +
            (∑ j ∈ Finset.range M, if i ≤ j then ρ ^ (j - i) / 4 else 0) :=
            Finset.sum_add_distrib
      _ ≤ (∑ d ∈ Finset.range M, ρ ^ d / 4) + (∑ d ∈ Finset.range M, ρ ^ d / 4) :=
            add_le_add hsum1 hsum2
      _ = (1 / 2) * ∑ d ∈ Finset.range M, ρ ^ d := by
            rw [← Finset.sum_div]
            ring
      _ ≤ (1 / 2) * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
      _ = 1 / (2 * (1 - ρ)) := by field_simp [h1ρ.ne']
  calc
    (∑ i ∈ Finset.range M,
        ∫ ω, ∑ j ∈ Finset.range M, centeredVisitIndicator b i ω * centeredVisitIndicator b j ω ∂P)
        ≤ ∑ _i ∈ Finset.range M, 1 / (2 * (1 - ρ)) := Finset.sum_le_sum hrow
    _ = (M : ℝ) / (2 * (1 - ρ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]

/-- Chebyshev/second-moment `O(1 / M)` tail bound: for `a ≠ b`, `0 < p < 1`, and any initial
probability measure `ν` supported on `{a, b}`, the probability that state `b` is visited fewer
than `K` times in the first `M` steps tends to `0` as `M → ∞`. -/
theorem tendsto_measureReal_visitCount_lt {a b : ℕ} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ν ({a, b}ᶜ) = 0) (K : ℕ) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (TauCeti.Probability.markovChainLaw ν (twoStateSymmetricKernel a b p)).real
          {ω | TauCeti.visitCount ω b M < K})
      Filter.atTop (nhds 0) := by
  set P := TauCeti.Probability.markovChainLaw ν (twoStateSymmetricKernel a b p)
  set ρ : ℝ := |1 - 2 * p|
  have hρ1 : ρ < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hlim : Filter.Tendsto (fun M : ℕ ↦ (8 / (1 - ρ)) / (M : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop (max (4 * K) 1)] with M hM
  have hMK : 4 * K ≤ M := (le_max_left _ _).trans hM
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let E : Set (ℕ → ℕ) := {ω | TauCeti.visitCount ω b M < K}
  have hE : MeasurableSet E :=
    (TauCeti.Probability.measurable_visitCount b M MeasurableSet.of_discrete) measurableSet_Iio
  have hint_sq : Integrable (fun ω ↦ ((TauCeti.visitCount ω b M : ℝ) - (M : ℝ) / 2) ^ 2) P := by
    have hsq : (fun ω ↦ ((TauCeti.visitCount ω b M : ℝ) - (M : ℝ) / 2) ^ 2) =
        fun ω ↦ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          centeredVisitIndicator b i ω * centeredVisitIndicator b j ω := by
      ext ω
      rw [← sum_centeredVisitIndicator_eq b M ω, sq, Finset.sum_mul_sum]
    rw [hsq]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ integrable_centeredVisitIndicator_mul P b i j
  have hmono : ((M : ℝ) ^ 2 / 16) * P.real E ≤
      ∫ ω, ((TauCeti.visitCount ω b M : ℝ) - (M : ℝ) / 2) ^ 2 ∂P := by
    have hind : (∫ ω, E.indicator (fun _ ↦ (M : ℝ) ^ 2 / 16) ω ∂P) =
        ((M : ℝ) ^ 2 / 16) * P.real E := by
      rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hind]
    refine integral_mono ((integrable_const _).indicator hE) hint_sq fun ω ↦ ?_
    rw [Set.indicator_apply]
    split_ifs with hω
    · have hlt : (TauCeti.visitCount ω b M : ℝ) < (K : ℝ) := Nat.cast_lt.mpr hω
      have hle : 4 * (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMK
      have hdiff : (M : ℝ) / 4 ≤ (M : ℝ) / 2 - (TauCeti.visitCount ω b M : ℝ) := by linarith
      calc
        (M : ℝ) ^ 2 / 16 = ((M : ℝ) / 4) ^ 2 := by ring
        _ ≤ ((M : ℝ) / 2 - (TauCeti.visitCount ω b M : ℝ)) ^ 2 :=
            sq_le_sq' (by linarith) hdiff
        _ = ((TauCeti.visitCount ω b M : ℝ) - (M : ℝ) / 2) ^ 2 := by ring
    · positivity
  have hvar := integral_visitCount_sub_half_sq_le hab hp0 hp1 hν M
  have hcomb : ((M : ℝ) ^ 2 / 16) * P.real E ≤ (M : ℝ) / (2 * (1 - ρ)) := hmono.trans hvar
  have hden : (0 : ℝ) < (M : ℝ) / 16 := by positivity
  change P.real E ≤ (8 / (1 - ρ)) / (M : ℝ)
  rw [le_div_iff₀' hM_pos, ← mul_le_mul_iff_right₀ hden]
  calc
    (M : ℝ) / 16 * ((M : ℝ) * P.real E) = ((M : ℝ) ^ 2 / 16) * P.real E := by ring
    _ ≤ (M : ℝ) / (2 * (1 - ρ)) := hcomb
    _ = (M : ℝ) / 16 * (8 / (1 - ρ)) := by field_simp [h1ρ.ne']; ring

end VisitCountTail

section Conjecture

/-- **Markov-Directed Kolakoski Conjecture (Boisson–Jamet–Marcovici, 2023)**:
for every switching probability `p ∈ (0, 1)`, if `T : ℕ → ℕ` is a homogeneous two-state symmetric
Markov chain on `{1, 2}` started at `1` with switching probability `p`, then almost surely the
asymptotic density of `1`s in the directed run-length sequence `InfiniteWord.directedSeq T` exists
and equals `1 / 2`.

Reference: C. Boisson, D. Jamet, and I. Marcovici, *On a probabilistic extension of the
Oldenburger–Kolakoski sequence*, 2023. -/
def MarkovDirectedKolakoskiConjecture : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 →
    ∀ᵐ T ∂(TauCeti.Probability.markovChainLaw (Measure.dirac 1) (twoStateSymmetricKernel 1 2 p)),
      InfiniteWord.HasLetterDensity (InfiniteWord.directedSeq T) 1 (1 / 2)

/-- Definitional unfolding of `ProbabilityTheory.MarkovDirectedKolakoskiConjecture`. -/
theorem markovDirectedKolakoskiConjecture_def :
    MarkovDirectedKolakoskiConjecture =
      (∀ (p : ℝ), 0 < p → p < 1 →
        ∀ᵐ T ∂(TauCeti.Probability.markovChainLaw (Measure.dirac 1)
          (twoStateSymmetricKernel 1 2 p)),
          InfiniteWord.HasLetterDensity (InfiniteWord.directedSeq T) 1 (1 / 2)) := by
  rfl

/-- Equivalent characterization of `ProbabilityTheory.MarkovDirectedKolakoskiConjecture`. -/
theorem markovDirectedKolakoskiConjecture_iff :
    MarkovDirectedKolakoskiConjecture ↔
      ∀ (p : ℝ), 0 < p → p < 1 →
        ∀ᵐ T ∂(TauCeti.Probability.markovChainLaw (Measure.dirac 1)
          (twoStateSymmetricKernel 1 2 p)),
          InfiniteWord.HasLetterDensity (InfiniteWord.directedSeq T) 1 (1 / 2) := by
  exact Iff.rfl

end Conjecture

end ProbabilityTheory
