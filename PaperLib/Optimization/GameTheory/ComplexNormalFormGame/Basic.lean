module

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex Normal-Form Games, Strategy Sets, and Conic Formulations

This module provides paper-independent, universe-polymorphic foundations for finite normal-form
complex games, two-player zero-sum complex matrix games, complex strategy polytopes, and their
homogenized conic and linear complementarity formulations, built on canonical `Mathlib` and
`PaperLib` (`GameTheory`) carriers under standard Lean axioms.

## Main declarations

- **Normal-form complex games**: `GameTheory.ComplexNormalFormGame` and
  `GameTheory.ComplexNormalFormGame.HasCommonArgument`.
- **Complex real inner product, dual cones, supporting hyperplanes, complex LPs, and LCPs**:
  `GameTheory.ComplexGame.realInner`, `GameTheory.ComplexGame.dualCone`,
  `GameTheory.ComplexGame.hyperplane`, `GameTheory.ComplexGame.IsSupportingHyperplane`,
  `GameTheory.ComplexGame.IsMinLPOptimal`, `GameTheory.ComplexGame.IsMaxLPOptimal`, and
  `GameTheory.ComplexGame.IsComplexLCPSolution`.
- **Pure and mixed complex strategy sets**: `GameTheory.ComplexGame.argParam`,
  `GameTheory.ComplexGame.mixedStrategySet`, `GameTheory.ComplexGame.purePairStrategy`,
  `GameTheory.ComplexGame.pureStrategyVec`, and `GameTheory.ComplexGame.pureStrategySet`.
- **Two-player zero-sum complex matrix games, security levels, and equilibria**:
  `GameTheory.ComplexGame.complexPayoff`, `GameTheory.ComplexGame.matrixComplexNormalFormGame`,
  `GameTheory.ComplexGame.complexGamePayoff`,
  `GameTheory.ComplexGame.IsPureComplexNashEquilibrium`,
  `GameTheory.ComplexGame.IsComplexNashEquilibrium`, `GameTheory.ComplexGame.pureLowerValue`,
  `GameTheory.ComplexGame.pureUpperValue`, `GameTheory.ComplexGame.mixedLowerValue`,
  `GameTheory.ComplexGame.mixedUpperValue`, `GameTheory.ComplexGame.gameValue`,
  `GameTheory.ComplexGame.IsOptimalStrategyI`, and `GameTheory.ComplexGame.IsOptimalStrategyII`.
- **Strategy cones, sector cones, and conic duality**: `GameTheory.ComplexGame.strategyCone`,
  `GameTheory.ComplexGame.sectorCone`, `GameTheory.ComplexGame.IsPrimalConicFeasible`,
  `GameTheory.ComplexGame.IsPrimalConicOptimal`, `GameTheory.ComplexGame.IsDualConicFeasible`,
  `GameTheory.ComplexGame.IsDualConicOptimal`, and weak duality
  `GameTheory.ComplexGame.realInner_le_of_isPrimalConicFeasible_of_isDualConicFeasible`.
-/

public section

namespace GameTheory

open scoped ComplexConjugate Matrix

namespace ComplexGame

/-! ### Complex real inner product, dual cones, hyperplanes, and complex LCP -/

section RealInnerAndCones

variable {ι : Type*} [Fintype ι]

/-- Real part $\mathrm{Re}(z^* w) = \sum_i \mathrm{Re}(\overline{z_i}\, w_i)$ of the standard
Hermitian inner product on $\mathbb{C}^\iota$. -/
def realInner (z w : ι → ℂ) : ℝ := (star z ⬝ᵥ w).re

/-- Definitional equality for `realInner`. -/
theorem realInner_def (z w : ι → ℂ) : realInner z w = (star z ⬝ᵥ w).re := by rfl

/-- Coordinate sum formula for `realInner`. -/
@[grind =]
theorem realInner_apply (z w : ι → ℂ) : realInner z w = ∑ i, (conj (z i) * w i).re := by
  simp [realInner, dotProduct]

/-- Symmetry of the real part of the Hermitian inner product. -/
theorem realInner_comm (z w : ι → ℂ) : realInner z w = realInner w z := by
  rw [realInner_apply, realInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- Left zero law for `realInner`. -/
@[simp]
theorem realInner_zero_left (w : ι → ℂ) : realInner 0 w = 0 := by simp [realInner]

/-- Right zero law for `realInner`. -/
@[simp]
theorem realInner_zero_right (z : ι → ℂ) : realInner z 0 = 0 := by simp [realInner]

/-- Left additivity of `realInner`. -/
theorem realInner_add_left (z₁ z₂ w : ι → ℂ) :
    realInner (z₁ + z₂) w = realInner z₁ w + realInner z₂ w := by
  simp [realInner, add_dotProduct]

/-- Right additivity of `realInner`. -/
theorem realInner_add_right (z w₁ w₂ : ι → ℂ) :
    realInner z (w₁ + w₂) = realInner z w₁ + realInner z w₂ := by
  simp [realInner, dotProduct_add]

/-- Left negation law for `realInner`. -/
theorem realInner_neg_left (z w : ι → ℂ) : realInner (-z) w = -realInner z w := by
  simp [realInner]

/-- Right negation law for `realInner`. -/
theorem realInner_neg_right (z w : ι → ℂ) : realInner z (-w) = -realInner z w := by
  simp [realInner]

/-- Left subtraction law for `realInner`. -/
theorem realInner_sub_left (z₁ z₂ w : ι → ℂ) :
    realInner (z₁ - z₂) w = realInner z₁ w - realInner z₂ w := by
  simp [realInner, sub_dotProduct]

/-- Right subtraction law for `realInner`. -/
theorem realInner_sub_right (z w₁ w₂ : ι → ℂ) :
    realInner z (w₁ - w₂) = realInner z w₁ - realInner z w₂ := by
  simp [realInner, dotProduct_sub]

/-- Left real homogeneity of `realInner`. -/
theorem realInner_smul_left (r : ℝ) (z w : ι → ℂ) :
    realInner (r • z) w = r * realInner z w := by
  rw [realInner_apply, realInner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.real_smul, Complex.mul_re]; ring

/-- Right real homogeneity of `realInner`. -/
theorem realInner_smul_right (r : ℝ) (z w : ι → ℂ) :
    realInner z (r • w) = r * realInner z w := by
  rw [realInner_comm, realInner_smul_left, realInner_comm]

/-- Nonnegativity of the quadratic form `realInner z z`. -/
theorem realInner_self_nonneg (z : ι → ℂ) : 0 ≤ realInner z z := by
  rw [realInner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Positive definiteness of `realInner`: `realInner z z = 0` if and only if `z = 0`. -/
theorem realInner_self_eq_zero_iff {z : ι → ℂ} : realInner z z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    rw [realInner_apply] at hz
    have hterm : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ (conj (z i) * z i).re := fun i _ ↦ by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hz
    ext i
    have hi := hzero i (Finset.mem_univ i)
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at hi
    have hre : (z i).re = 0 := by nlinarith [mul_self_nonneg (z i).re, mul_self_nonneg (z i).im]
    have him : (z i).im = 0 := by nlinarith [mul_self_nonneg (z i).re, mul_self_nonneg (z i).im]
    exact Complex.ext hre him
  · rintro rfl; exact realInner_zero_left 0

/-- Dual cone $S^* = \{w \in \mathbb{C}^\iota \mid \forall z \in S,\; 0 \le \mathrm{Re}(z^* w)\}$
of a subset $S \subseteq \mathbb{C}^\iota$ with respect to `realInner`. -/
def dualCone (S : Set (ι → ℂ)) : Set (ι → ℂ) := {w | ∀ z ∈ S, 0 ≤ realInner z w}

/-- Definitional equality for `dualCone`. -/
theorem dualCone_def (S : Set (ι → ℂ)) : dualCone S = {w | ∀ z ∈ S, 0 ≤ realInner z w} := by rfl

/-- Membership characterization for `dualCone`. -/
@[simp, grind =]
theorem mem_dualCone_iff {S : Set (ι → ℂ)} {w : ι → ℂ} :
    w ∈ dualCone S ↔ ∀ z ∈ S, 0 ≤ realInner z w := by rfl

/-- The origin belongs to the dual cone of every subset. -/
theorem zero_mem_dualCone (S : Set (ι → ℂ)) : (0 : ι → ℂ) ∈ dualCone S := fun _ _ ↦ by simp

/-- The dual cone is closed under vector addition. -/
theorem add_mem_dualCone {S : Set (ι → ℂ)} {w₁ w₂ : ι → ℂ} (h₁ : w₁ ∈ dualCone S)
    (h₂ : w₂ ∈ dualCone S) : w₁ + w₂ ∈ dualCone S := fun z hz ↦ by
  rw [realInner_add_right]; exact add_nonneg (h₁ z hz) (h₂ z hz)

/-- The dual cone is closed under nonnegative real scalar multiplication. -/
theorem smul_mem_dualCone {S : Set (ι → ℂ)} {r : ℝ} {w : ι → ℂ} (hr : 0 ≤ r)
    (hw : w ∈ dualCone S) : r • w ∈ dualCone S := fun z hz ↦ by
  rw [realInner_smul_right]; exact mul_nonneg hr (hw z hz)

/-- The dual cone of any subset is convex over $\mathbb{R}$. -/
theorem convex_dualCone (S : Set (ι → ℂ)) : Convex ℝ (dualCone S) :=
  fun _ hw₁ _ hw₂ _ _ ha hb _ ↦ add_mem_dualCone (smul_mem_dualCone ha hw₁)
    (smul_mem_dualCone hb hw₂)

/-- Dual cone inclusion is antitone with respect to subset inclusion. -/
theorem dualCone_antitone {S T : Set (ι → ℂ)} (h : S ⊆ T) : dualCone T ⊆ dualCone S :=
  fun _ hw z hz ↦ hw z (h hz)

/-- Real hyperplane $H(c, a) = \{z \in \mathbb{C}^\iota \mid \mathrm{Re}(c^* z) = a\}$. -/
def hyperplane (c : ι → ℂ) (a : ℝ) : Set (ι → ℂ) := {z | realInner c z = a}

/-- Definitional equality for `hyperplane`. -/
theorem hyperplane_def (c : ι → ℂ) (a : ℝ) : hyperplane c a = {z | realInner c z = a} := by rfl

/-- Membership characterization for `hyperplane`. -/
@[simp, grind =]
theorem mem_hyperplane_iff {c : ι → ℂ} {a : ℝ} {z : ι → ℂ} :
    z ∈ hyperplane c a ↔ realInner c z = a := by rfl

/-- Every real hyperplane in $\mathbb{C}^\iota$ is convex over $\mathbb{R}$. -/
theorem convex_hyperplane (c : ι → ℂ) (a : ℝ) : Convex ℝ (hyperplane c a) := by
  intro z₁ hz₁ z₂ hz₂ r₁ r₂ _ _ hr
  rw [mem_hyperplane_iff] at hz₁ hz₂ ⊢
  rw [realInner_add_right, realInner_smul_right, realInner_smul_right, hz₁, hz₂, ← add_mul, hr,
    one_mul]

/-- Predicate that $H(c, a)$ is a supporting hyperplane of $S \subseteq \mathbb{C}^\iota$:
$H(c, a)$ meets $\partial S$ (`frontier S`) and bounds $S$ within one of its two closed
half-spaces. -/
def IsSupportingHyperplane (S : Set (ι → ℂ)) (c : ι → ℂ) (a : ℝ) : Prop :=
  (frontier S ∩ hyperplane c a).Nonempty ∧
    ((∀ z ∈ S, a ≤ realInner c z) ∨ (∀ z ∈ S, realInner c z ≤ a))

/-- Characterization of `IsSupportingHyperplane`. -/
@[simp, grind =]
theorem isSupportingHyperplane_iff {S : Set (ι → ℂ)} {c : ι → ℂ} {a : ℝ} :
    IsSupportingHyperplane S c a ↔
      (frontier S ∩ hyperplane c a).Nonempty ∧
        ((∀ z ∈ S, a ≤ realInner c z) ∨ (∀ z ∈ S, realInner c z ≤ a)) := by rfl

/-- Optimal feasible solution $z_0 \in S$ of $\min_{z \in S} \mathrm{Re}(c^* z)$. -/
def IsMinLPOptimal (S : Set (ι → ℂ)) (c z₀ : ι → ℂ) : Prop :=
  z₀ ∈ S ∧ ∀ z ∈ S, realInner c z₀ ≤ realInner c z

/-- Characterization of `IsMinLPOptimal`. -/
@[simp, grind =]
theorem isMinLPOptimal_iff {S : Set (ι → ℂ)} {c z₀ : ι → ℂ} :
    IsMinLPOptimal S c z₀ ↔ z₀ ∈ S ∧ ∀ z ∈ S, realInner c z₀ ≤ realInner c z := by rfl

/-- Optimal feasible solution $z_0 \in S$ of $\max_{z \in S} \mathrm{Re}(c^* z)$. -/
def IsMaxLPOptimal (S : Set (ι → ℂ)) (c z₀ : ι → ℂ) : Prop :=
  z₀ ∈ S ∧ ∀ z ∈ S, realInner c z ≤ realInner c z₀

/-- Characterization of `IsMaxLPOptimal`. -/
@[simp, grind =]
theorem isMaxLPOptimal_iff {S : Set (ι → ℂ)} {c z₀ : ι → ℂ} :
    IsMaxLPOptimal S c z₀ ↔ z₀ ∈ S ∧ ∀ z ∈ S, realInner c z ≤ realInner c z₀ := by rfl

/-- Maximizing $\mathrm{Re}(c^* z)$ over $S$ is equivalent to minimizing
$\mathrm{Re}((-c)^* z)$ over $S$. -/
theorem isMaxLPOptimal_iff_isMinLPOptimal_neg {S : Set (ι → ℂ)} {c z₀ : ι → ℂ} :
    IsMaxLPOptimal S c z₀ ↔ IsMinLPOptimal S (-c) z₀ := by
  simp only [isMaxLPOptimal_iff, isMinLPOptimal_iff, realInner_neg_left, neg_le_neg_iff]

/-- Solution predicate for the Complex Linear Complementarity Problem $(M, q, \gamma)$:
$|\arg(x_k)| \le \gamma_k$, $|\arg((q + M x)_k)| \le \frac{\pi}{2} - \gamma_k$ for all $k$, and
$\mathrm{Re}(x^* (q + M x)) = 0$. -/
def IsComplexLCPSolution (M : Matrix ι ι ℂ) (q : ι → ℂ) (γ : ι → ℝ) (x : ι → ℂ) : Prop :=
  (∀ k, |(x k).arg| ≤ γ k) ∧
    (∀ k, |((q + M *ᵥ x) k).arg| ≤ Real.pi / 2 - γ k) ∧
    realInner x (q + M *ᵥ x) = 0

/-- Characterization of `IsComplexLCPSolution`. -/
@[simp, grind =]
theorem isComplexLCPSolution_iff {M : Matrix ι ι ℂ} {q : ι → ℂ} {γ : ι → ℝ} {x : ι → ℂ} :
    IsComplexLCPSolution M q γ x ↔
      (∀ k, |(x k).arg| ≤ γ k) ∧
        (∀ k, |((q + M *ᵥ x) k).arg| ≤ Real.pi / 2 - γ k) ∧
        realInner x (q + M *ᵥ x) = 0 := by rfl

end RealInnerAndCones

/-! ### Complex strategy sets and pure strategy generators -/

/-- Imaginary-part parameter $b(\alpha) = \frac{1}{2} \tan \alpha$ satisfying
$\arg(\frac{1}{2} \pm b(\alpha) i) = \pm \alpha$ for $\alpha \in (0, \frac{\pi}{2})$. -/
noncomputable def argParam (α : ℝ) : ℝ := Real.tan α / 2

/-- Definitional equality for `argParam`. -/
theorem argParam_def (α : ℝ) : argParam α = Real.tan α / 2 := by rfl

/-- Mixed complex strategy set
$S^\iota_\alpha = \{z \in \mathbb{C}^\iota \mid (\forall i, |\arg(z_i)| \le \alpha) \land
\sum_i z_i = 1\}$ with uniform strategy argument $\alpha$. -/
def mixedStrategySet (ι : Type*) [Fintype ι] (α : ℝ) : Set (ι → ℂ) :=
  {z | (∀ i, |(z i).arg| ≤ α) ∧ ∑ i, z i = 1}

/-- Definitional equality for `mixedStrategySet`. -/
theorem mixedStrategySet_def (ι : Type*) [Fintype ι] (α : ℝ) :
    mixedStrategySet ι α = {z | (∀ i, |(z i).arg| ≤ α) ∧ ∑ i, z i = 1} := by rfl

/-- Membership characterization for `mixedStrategySet`. -/
@[simp, grind =]
theorem mem_mixedStrategySet_iff {ι : Type*} [Fintype ι] {α : ℝ} {z : ι → ℂ} :
    z ∈ mixedStrategySet ι α ↔ (∀ i, |(z i).arg| ≤ α) ∧ ∑ i, z i = 1 := by rfl

/-- Every standard basis vector $e^i$ belongs to `mixedStrategySet ι α` whenever $0 \le \alpha$. -/
theorem single_mem_mixedStrategySet {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ} (hα : 0 ≤ α)
    (i : ι) : Pi.single i (1 : ℂ) ∈ mixedStrategySet ι α := by
  refine ⟨fun k ↦ ?_, by simp⟩
  by_cases h : k = i
  · subst h; simp [hα]
  · simp [Pi.single_eq_of_ne h, hα]

/-- The mixed complex strategy set is nonempty whenever $\iota$ is nonempty and $0 \le \alpha$. -/
theorem nonempty_mixedStrategySet {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} (hα : 0 ≤ α) :
    (mixedStrategySet ι α).Nonempty := by
  classical
  exact ⟨Pi.single (Classical.arbitrary ι) (1 : ℂ),
    single_mem_mixedStrategySet hα (Classical.arbitrary ι)⟩

/-- Pure complex strategy generator
$(\frac{1}{2} + b(\alpha) i) e^i + (\frac{1}{2} - b(\alpha) i) e^j$, reducing to the standard
basis vector $e^i$ when $i = j$ and to the off-diagonal extreme point $\eta_{i,j}$ when
$i \neq j$. -/
noncomputable def purePairStrategy {ι : Type*} [DecidableEq ι] (α : ℝ) (i j : ι) : ι → ℂ :=
  ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) • (Pi.single i 1 : ι → ℂ) +
    ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) • (Pi.single j 1 : ι → ℂ)

/-- Definitional equality for `purePairStrategy`. -/
theorem purePairStrategy_def {ι : Type*} [DecidableEq ι] (α : ℝ) (i j : ι) :
    purePairStrategy α i j =
      ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) • (Pi.single i 1 : ι → ℂ) +
        ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) • (Pi.single j 1 : ι → ℂ) := by rfl

/-- Coordinate evaluation of `purePairStrategy`. -/
@[grind =]
theorem purePairStrategy_apply {ι : Type*} [DecidableEq ι] (α : ℝ) (i j k : ι) :
    purePairStrategy α i j k =
      ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) * (Pi.single i 1 : ι → ℂ) k +
        ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) * (Pi.single j 1 : ι → ℂ) k := by rfl

/-- Diagonal pure pair generators coincide with standard basis vectors. -/
@[simp]
theorem purePairStrategy_self {ι : Type*} [DecidableEq ι] (α : ℝ) (i : ι) :
    purePairStrategy α i i = Pi.single i (1 : ℂ) := by
  ext k
  simp only [purePairStrategy_apply, ← add_mul]
  have h1 : ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) +
      ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) = 1 := by ring
  rw [h1, one_mul]

/-- Indexed family $d^0, \dots, d^{m^2 - 1}$ of the $m^2$ pure complex strategy vectors of
$S^m_\alpha$: $d^k = e^k$ for $k < m$, and $d^k = \eta_{q, q.\mathrm{succAbove}(r)}$ for
$k - m = q(m - 1) + r$ when $m \le k < m^2$. -/
@[expose]
noncomputable def pureStrategyVec {m : ℕ} (α : ℝ) (k : Fin (m ^ 2)) : Fin m → ℂ :=
  if hk : k.1 < m then
    Pi.single ⟨k.1, hk⟩ (1 : ℂ)
  else
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m'
      · exact False.elim (Nat.not_lt_zero _ k.2)
      · exact False.elim (hk (by simp))
      · omega
    have hm1 : 0 < m - 1 := by omega
    have hsub : k.1 - m < m * (m - 1) := by
      have hk2 : k.1 < m * m := by simpa [sq] using k.2
      have hmul : m * m - m = m * (m - 1) := by
        cases m with
        | zero => simp
        | succ n => simp [Nat.mul_succ, Nat.succ_mul]
      omega
    let q : Fin m := ⟨(k.1 - m) / (m - 1), (Nat.div_lt_iff_lt_mul hm1).2 hsub⟩
    let r : Fin (m - 1) := ⟨(k.1 - m) % (m - 1), Nat.mod_lt _ hm1⟩
    have hq_succ : m - 1 + 1 = m := by omega
    let j : Fin m := Fin.cast hq_succ ((Fin.cast hq_succ.symm q).succAbove r)
    purePairStrategy α q j

/-- For indices $k < m$, `pureStrategyVec α k` is the $k$-th standard basis vector. -/
theorem pureStrategyVec_of_lt {m : ℕ} (α : ℝ) {k : Fin (m ^ 2)} (hk : k.1 < m) :
    pureStrategyVec α k = Pi.single ⟨k.1, hk⟩ (1 : ℂ) := by
  simp [pureStrategyVec, hk]

/-- Every indexed pure strategy vector `pureStrategyVec α k` equals some
`purePairStrategy α i j`. -/
theorem pureStrategyVec_eq_purePairStrategy {m : ℕ} (α : ℝ) (k : Fin (m ^ 2)) :
    ∃ i j : Fin m, pureStrategyVec α k = purePairStrategy α i j := by
  by_cases hk : k.1 < m
  · exact ⟨⟨k.1, hk⟩, ⟨k.1, hk⟩, by rw [pureStrategyVec_of_lt α hk, purePairStrategy_self]⟩
  · simp only [pureStrategyVec, hk, ↓reduceDIte]
    exact ⟨_, _, rfl⟩

/-- Every pair generator `purePairStrategy α i j` appears in `pureStrategyVec`. -/
theorem exists_pureStrategyVec_eq_purePairStrategy {m : ℕ} (α : ℝ) (i j : Fin m) :
    ∃ k : Fin (m ^ 2), pureStrategyVec α k = purePairStrategy α i j := by
  by_cases hij : i = j
  · subst hij
    have hi2 : i.1 < m ^ 2 := by nlinarith [i.2, Nat.one_le_of_lt i.2]
    exact ⟨⟨i.1, hi2⟩, by rw [pureStrategyVec_of_lt α i.2, purePairStrategy_self]⟩
  · rcases m with _ | _ | n
    · exact i.elim0
    · exact False.elim (hij (Fin.ext (by omega)))
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      have hk_lt : (n + 2) + (i.1 * (n + 1) + r.1) < (n + 2) ^ 2 := by
        have h1 : i.1 * (n + 1) + r.1 < (n + 2) * (n + 1) := by
          calc i.1 * (n + 1) + r.1 < i.1 * (n + 1) + (n + 1) := by omega
            _ = (i.1 + 1) * (n + 1) := by ring
            _ ≤ (n + 2) * (n + 1) := Nat.mul_le_mul_right (n + 1) i.2
        have h2 : (n + 2) + (n + 2) * (n + 1) = (n + 2) ^ 2 := by ring
        omega
      refine ⟨⟨(n + 2) + (i.1 * (n + 1) + r.1), hk_lt⟩, ?_⟩
      have hnotlt : ¬ (n + 2) + (i.1 * (n + 1) + r.1) < n + 2 := by omega
      have hn1 : 0 < n + 1 := Nat.succ_pos n
      simp only [pureStrategyVec, hnotlt, ↓reduceDIte, Nat.add_sub_cancel]
      have hsub : (n + 2) + (i.1 * (n + 1) + r.1) - (n + 2) = r.1 + (n + 1) * i.1 := by
        have : (n + 2) + (i.1 * (n + 1) + r.1) - (n + 2) = i.1 * (n + 1) + r.1 := by omega
        rw [this]; ring
      have hdiv : ((n + 2) + (i.1 * (n + 1) + r.1) - (n + 2)) / (n + 1) = i.1 := by
        rw [hsub, Nat.add_mul_div_left _ _ hn1, Nat.div_eq_of_lt r.2, zero_add]
      have hmod : ((n + 2) + (i.1 * (n + 1) + r.1) - (n + 2)) % (n + 1) = r.1 := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
      have hq_eq : (⟨((n + 2) + (i.1 * (n + 1) + r.1) - (n + 2)) / (n + 1),
          (Nat.div_lt_iff_lt_mul hn1).2 (by nlinarith [r.2, i.2])⟩ : Fin (n + 2)) = i := by
        ext; exact hdiv
      have hr_eq : (⟨((n + 2) + (i.1 * (n + 1) + r.1) - (n + 2)) % (n + 1),
          Nat.mod_lt _ hn1⟩ : Fin (n + 1)) = r := by
        ext; exact hmod
      rw [hq_eq, hr_eq]
      change i.succAbove r = j at hr
      simp [hr]

/-- The range of `pureStrategyVec α` equals the range of `purePairStrategy α`. -/
theorem range_pureStrategyVec {m : ℕ} (α : ℝ) :
    Set.range (pureStrategyVec (m := m) α) =
      Set.range (Function.uncurry (purePairStrategy (ι := Fin m) α)) := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨i, j, h⟩ := pureStrategyVec_eq_purePairStrategy α k
    exact ⟨(i, j), h.symm⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact exists_pureStrategyVec_eq_purePairStrategy α i j

/-- Pure complex strategy set $T^\iota_\alpha := \mathcal{A}(S^\iota_\alpha)$, defined as the set
of $\mathbb{R}$-extreme points of $S^\iota_\alpha$. -/
noncomputable def pureStrategySet (ι : Type*) [Fintype ι] (α : ℝ) : Set (ι → ℂ) :=
  (mixedStrategySet ι α).extremePoints ℝ

/-- Definitional equality for `pureStrategySet`. -/
theorem pureStrategySet_def (ι : Type*) [Fintype ι] (α : ℝ) :
    pureStrategySet ι α = (mixedStrategySet ι α).extremePoints ℝ := by rfl

/-- Membership characterization for `pureStrategySet`. -/
@[simp, grind =]
theorem mem_pureStrategySet_iff {ι : Type*} [Fintype ι] {α : ℝ} {z : ι → ℂ} :
    z ∈ pureStrategySet ι α ↔ z ∈ (mixedStrategySet ι α).extremePoints ℝ := by rfl

private lemma re_nonneg_of_abs_arg_le {z : ℂ} {α : ℝ} (hα : α < Real.pi / 2)
    (hz : |z.arg| ≤ α) : 0 ≤ z.re := by
  by_cases h0 : z = 0
  · simp [h0]
  · have hcos : 0 < Real.cos z.arg :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hz).1], by linarith [(abs_le.mp hz).2]⟩
    have hre : z.re = ‖z‖ * Real.cos z.arg := by
      rw [Complex.cos_arg h0, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
    rw [hre]; exact mul_nonneg (norm_nonneg z) hcos.le

private lemma eq_zero_of_abs_arg_le_of_re_eq_zero {z : ℂ} {α : ℝ} (hα : α < Real.pi / 2)
    (hz : |z.arg| ≤ α) (hre : z.re = 0) : z = 0 := by
  by_contra h0
  have hcos : 0 < Real.cos z.arg :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hz).1], by linarith [(abs_le.mp hz).2]⟩
  have hzero : Real.cos z.arg = 0 := by rw [Complex.cos_arg h0, hre, zero_div]
  linarith

/-- Every standard basis vector $e^i$ is an $\mathbb{R}$-extreme point of `mixedStrategySet ι α`
whenever $0 \le \alpha < \frac{\pi}{2}$. -/
theorem single_mem_pureStrategySet {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < Real.pi / 2) (i : ι) :
    Pi.single i (1 : ℂ) ∈ pureStrategySet ι α := by
  rw [mem_pureStrategySet_iff, mem_extremePoints]
  refine ⟨single_mem_mixedStrategySet hα₀ i, fun z₁ hz₁ z₂ hz₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, _, hab⟩
  have hzero : ∀ k ≠ i, z₁ k = 0 ∧ z₂ k = 0 := by
    intro k hk
    have hk_eq := congr_fun hab k
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Pi.single_eq_of_ne hk] at hk_eq
    have hre_eq : a * (z₁ k).re + b * (z₂ k).re = 0 := by
      simpa using congr_arg Complex.re hk_eq
    have hre₁ := re_nonneg_of_abs_arg_le hα₁ (hz₁.1 k)
    have hre₂ := re_nonneg_of_abs_arg_le hα₁ (hz₂.1 k)
    exact ⟨eq_zero_of_abs_arg_le_of_re_eq_zero hα₁ (hz₁.1 k) (by nlinarith),
      eq_zero_of_abs_arg_le_of_re_eq_zero hα₁ (hz₂.1 k) (by nlinarith)⟩
  have hcoord : ∀ z : ι → ℂ, ∑ k, z k = 1 → (∀ k ≠ i, z k = 0) → z = Pi.single i (1 : ℂ) := by
    intro z hsum hz0
    rw [Finset.sum_eq_single i (fun k _ hk ↦ hz0 k hk)
      (fun h ↦ False.elim (h (Finset.mem_univ i)))] at hsum
    ext k
    by_cases hk : k = i
    · subst hk; simp [hsum]
    · simp [Pi.single_eq_of_ne hk, hz0 k hk]
  exact ⟨hcoord z₁ hz₁.2 fun k hk ↦ (hzero k hk).1, hcoord z₂ hz₂.2 fun k hk ↦ (hzero k hk).2⟩

end ComplexGame

/-! ### Normal-form complex games -/

/-- Normal-form complex game $G_{\mathcal{C}} = (\iota, (S_i)_{i \in \iota}, (h_i)_{i \in \iota})$
with player index type $\iota$, strategy-space dimensions $m_i$, strategy sets
$S_i \subseteq \mathbb{C}^{m_i}$, and real payoff functions $h_i$. -/
structure ComplexNormalFormGame (ι : Type*) where
  /-- Dimension $m_i$ of player $i$'s ambient complex vector space $\mathbb{C}^{m_i}$. -/
  dim : ι → ℕ
  /-- Strategy set $S_i \subseteq \mathbb{C}^{m_i}$ of player $i$. -/
  strategySet : ∀ i : ι, Set (Fin (dim i) → ℂ)
  /-- Real utility function $h_i : \prod_j \mathbb{C}^{m_j} \to \mathbb{R}$ of player $i$. -/
  payoff : ι → (∀ j : ι, Fin (dim j) → ℂ) → ℝ

namespace ComplexNormalFormGame

/-- A normal-form complex game with strategy sets $(S^{m_i}_{\alpha_i})_{i \in \iota}$ has common
argument $\alpha$ if every player shares the same strategy argument $\alpha_i = \alpha$. -/
def HasCommonArgument {ι : Type*} (G : ComplexNormalFormGame ι) (αVec : ι → ℝ) (α : ℝ) : Prop :=
  (∀ i, G.strategySet i = ComplexGame.mixedStrategySet (Fin (G.dim i)) (αVec i)) ∧
    ∀ i, αVec i = α

/-- Definitional equality for `ComplexNormalFormGame.HasCommonArgument`. -/
theorem hasCommonArgument_def {ι : Type*} (G : ComplexNormalFormGame ι) (αVec : ι → ℝ) (α : ℝ) :
    G.HasCommonArgument αVec α =
      ((∀ i, G.strategySet i = ComplexGame.mixedStrategySet (Fin (G.dim i)) (αVec i)) ∧
        ∀ i, αVec i = α) := by rfl

/-- Characterization of `ComplexNormalFormGame.HasCommonArgument`. -/
@[simp, grind =]
theorem hasCommonArgument_iff {ι : Type*} {G : ComplexNormalFormGame ι} {αVec : ι → ℝ} {α : ℝ} :
    G.HasCommonArgument αVec α ↔
      (∀ i, G.strategySet i = ComplexGame.mixedStrategySet (Fin (G.dim i)) (αVec i)) ∧
        ∀ i, αVec i = α := by rfl

end ComplexNormalFormGame

namespace ComplexGame

/-! ### Two-player zero-sum complex matrix games, security levels, and equilibria -/

section MatrixPayoff

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Real bilinear payoff $\mathrm{Re}(z^* A w)$ of player $I$ in a two-player zero-sum complex
matrix game $G_{\mathcal{C}}(A)$. -/
def complexPayoff (A : Matrix m n ℂ) (z : m → ℂ) (w : n → ℂ) : ℝ :=
  (star z ⬝ᵥ (A *ᵥ w)).re

/-- Definitional equality for `complexPayoff`. -/
theorem complexPayoff_def (A : Matrix m n ℂ) (z : m → ℂ) (w : n → ℂ) :
    complexPayoff A z w = (star z ⬝ᵥ (A *ᵥ w)).re := by rfl

/-- Rewrite `complexPayoff A z w` as `realInner z (A *ᵥ w)`. -/
theorem complexPayoff_eq_realInner (A : Matrix m n ℂ) (z : m → ℂ) (w : n → ℂ) :
    complexPayoff A z w = realInner z (A *ᵥ w) := by rfl

/-- Adjoint identity $\mathrm{Re}(z^* A w) = \mathrm{Re}((A^* z)^* w)$ for `complexPayoff`. -/
theorem complexPayoff_eq_realInner_conjTranspose (A : Matrix m n ℂ) (z : m → ℂ) (w : n → ℂ) :
    complexPayoff A z w = realInner (Aᴴ *ᵥ z) w := by
  simp only [complexPayoff, realInner, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    Matrix.dotProduct_mulVec]

/-- Left zero law for `complexPayoff`. -/
@[simp]
theorem complexPayoff_zero_left (A : Matrix m n ℂ) (w : n → ℂ) : complexPayoff A 0 w = 0 :=
  realInner_zero_left _

/-- Right zero law for `complexPayoff`. -/
@[simp]
theorem complexPayoff_zero_right (A : Matrix m n ℂ) (z : m → ℂ) : complexPayoff A z 0 = 0 := by
  rw [complexPayoff_eq_realInner, Matrix.mulVec_zero, realInner_zero_right]

/-- Left additivity of `complexPayoff`. -/
theorem complexPayoff_add_left (A : Matrix m n ℂ) (z₁ z₂ : m → ℂ) (w : n → ℂ) :
    complexPayoff A (z₁ + z₂) w = complexPayoff A z₁ w + complexPayoff A z₂ w :=
  realInner_add_left z₁ z₂ (A *ᵥ w)

/-- Right additivity of `complexPayoff`. -/
theorem complexPayoff_add_right (A : Matrix m n ℂ) (z : m → ℂ) (w₁ w₂ : n → ℂ) :
    complexPayoff A z (w₁ + w₂) = complexPayoff A z w₁ + complexPayoff A z w₂ := by
  rw [complexPayoff_eq_realInner, Matrix.mulVec_add, realInner_add_right]; rfl

/-- Left negation law for `complexPayoff`. -/
theorem complexPayoff_neg_left (A : Matrix m n ℂ) (z : m → ℂ) (w : n → ℂ) :
    complexPayoff A (-z) w = -complexPayoff A z w :=
  realInner_neg_left z (A *ᵥ w)

/-- Right negation law for `complexPayoff`. -/
theorem complexPayoff_neg_right (A : Matrix m n ℂ) (z : m → ℂ) (w : n → ℂ) :
    complexPayoff A z (-w) = -complexPayoff A z w := by
  rw [complexPayoff_eq_realInner, Matrix.mulVec_neg, realInner_neg_right]; rfl

/-- Left subtraction law for `complexPayoff`. -/
theorem complexPayoff_sub_left (A : Matrix m n ℂ) (z₁ z₂ : m → ℂ) (w : n → ℂ) :
    complexPayoff A (z₁ - z₂) w = complexPayoff A z₁ w - complexPayoff A z₂ w :=
  realInner_sub_left z₁ z₂ (A *ᵥ w)

/-- Right subtraction law for `complexPayoff`. -/
theorem complexPayoff_sub_right (A : Matrix m n ℂ) (z : m → ℂ) (w₁ w₂ : n → ℂ) :
    complexPayoff A z (w₁ - w₂) = complexPayoff A z w₁ - complexPayoff A z w₂ := by
  rw [complexPayoff_eq_realInner, Matrix.mulVec_sub, realInner_sub_right]; rfl

/-- Left real homogeneity of `complexPayoff`. -/
theorem complexPayoff_smul_left (A : Matrix m n ℂ) (r : ℝ) (z : m → ℂ) (w : n → ℂ) :
    complexPayoff A (r • z) w = r * complexPayoff A z w :=
  realInner_smul_left r z (A *ᵥ w)

/-- Right real homogeneity of `complexPayoff`. -/
theorem complexPayoff_smul_right (A : Matrix m n ℂ) (r : ℝ) (z : m → ℂ) (w : n → ℂ) :
    complexPayoff A z (r • w) = r * complexPayoff A z w := by
  rw [complexPayoff_eq_realInner_conjTranspose, realInner_smul_right,
    ← complexPayoff_eq_realInner_conjTranspose]

end MatrixPayoff

/-- Two-player zero-sum complex matrix game $G_{\mathcal{C}}(A)$ packaged as a
`ComplexNormalFormGame (Fin 2)` with mixed strategy sets $S^m_\alpha$ and $S^n_\beta$ and utilities
$\mathrm{Re}(z^* A w)$ and $-\mathrm{Re}(z^* A w)$. -/
@[expose]
def matrixComplexNormalFormGame {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    ComplexNormalFormGame (Fin 2) where
  dim := Fin.cases m (fun _ ↦ n)
  strategySet := Fin.cases (mixedStrategySet (Fin m) α) (fun _ ↦ mixedStrategySet (Fin n) β)
  payoff i p :=
    Fin.cases (complexPayoff A (p 0) (p 1)) (fun _ ↦ -complexPayoff A (p 0) (p 1)) i

/-- Player $0$'s strategy dimension in `matrixComplexNormalFormGame A α β` is $m$. -/
@[simp]
theorem matrixComplexNormalFormGame_dim_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    (matrixComplexNormalFormGame A α β).dim 0 = m := by rfl

/-- Player $1$'s strategy dimension in `matrixComplexNormalFormGame A α β` is $n$. -/
@[simp]
theorem matrixComplexNormalFormGame_dim_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    (matrixComplexNormalFormGame A α β).dim 1 = n := by rfl

/-- Player $0$'s strategy set in `matrixComplexNormalFormGame A α β` is
`mixedStrategySet (Fin m) α`. -/
@[simp]
theorem matrixComplexNormalFormGame_strategySet_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (α β : ℝ) : (matrixComplexNormalFormGame A α β).strategySet 0 = mixedStrategySet (Fin m) α := by
  rfl

/-- Player $1$'s strategy set in `matrixComplexNormalFormGame A α β` is
`mixedStrategySet (Fin n) β`. -/
@[simp]
theorem matrixComplexNormalFormGame_strategySet_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (α β : ℝ) : (matrixComplexNormalFormGame A α β).strategySet 1 = mixedStrategySet (Fin n) β := by
  rfl

/-- Player $0$'s payoff in `matrixComplexNormalFormGame A α β` is `complexPayoff A (p 0) (p 1)`. -/
@[simp]
theorem matrixComplexNormalFormGame_payoff_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (p : ∀ j : Fin 2, Fin ((matrixComplexNormalFormGame A α β).dim j) → ℂ) :
    (matrixComplexNormalFormGame A α β).payoff 0 p = complexPayoff A (p 0) (p 1) := by rfl

/-- Player $1$'s payoff in `matrixComplexNormalFormGame A α β` is `-complexPayoff A (p 0) (p 1)`. -/
@[simp]
theorem matrixComplexNormalFormGame_payoff_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (p : ∀ j : Fin 2, Fin ((matrixComplexNormalFormGame A α β).dim j) → ℂ) :
    (matrixComplexNormalFormGame A α β).payoff 1 p = -complexPayoff A (p 0) (p 1) := by rfl

/-- A two-player zero-sum complex matrix game with equal strategy arguments $\alpha_1 = \alpha_2 =
\alpha$ has common argument $\alpha$. -/
theorem hasCommonArgument_matrixComplexNormalFormGame_of_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (α : ℝ) :
    (matrixComplexNormalFormGame A α α).HasCommonArgument ![α, α] α := by
  rw [ComplexNormalFormGame.hasCommonArgument_iff]
  exact ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩

section SameUniverse

universe u

variable {m n : Type u} [Fintype m] [Fintype n]

/-- Two-player strategic-form utility profile of $G_{\mathcal{C}}(A)$ on
`GameTheory.twoPlayerSpace (m → ℂ) (n → ℂ)`: player $0$ (player $I$) receives
$\mathrm{Re}(z^* A w)$ and player $1$ (player $II$) receives $-\mathrm{Re}(z^* A w)$. -/
def complexGamePayoff (A : Matrix m n ℂ) :
    Fin 2 → (∀ j, GameTheory.twoPlayerSpace (m → ℂ) (n → ℂ) j) → ℝ :=
  GameTheory.zeroSumPayoff (fun z w ↦ -complexPayoff A z w)

/-- Definitional equality for `complexGamePayoff`. -/
theorem complexGamePayoff_def (A : Matrix m n ℂ) :
    complexGamePayoff A = GameTheory.zeroSumPayoff (fun z w ↦ -complexPayoff A z w) := by rfl

/-- Player $0$'s payoff under `complexGamePayoff A` is `complexPayoff A (p 0) (p 1)`. -/
@[simp]
theorem complexGamePayoff_zero (A : Matrix m n ℂ)
    (p : ∀ j, GameTheory.twoPlayerSpace (m → ℂ) (n → ℂ) j) :
    complexGamePayoff A 0 p = complexPayoff A (p 0) (p 1) := by
  simp only [complexGamePayoff, GameTheory.zeroSumPayoff_zero, neg_neg]

/-- Player $1$'s payoff under `complexGamePayoff A` is `-complexPayoff A (p 0) (p 1)`. -/
@[simp]
theorem complexGamePayoff_one (A : Matrix m n ℂ)
    (p : ∀ j, GameTheory.twoPlayerSpace (m → ℂ) (n → ℂ) j) :
    complexGamePayoff A 1 p = -complexPayoff A (p 0) (p 1) := by
  simp only [complexGamePayoff, GameTheory.zeroSumPayoff_one]

/-- Pure complex Nash equilibrium $(z_0, w_0) \in T^m_\alpha \times T^n_\beta$ of
$G_{\mathcal{C}}(A)$, defined via `GameTheory.IsNashEquilibriumOn`. -/
def IsPureComplexNashEquilibrium (A : Matrix m n ℂ) (α β : ℝ) (z₀ : m → ℂ) (w₀ : n → ℂ) : Prop :=
  GameTheory.IsNashEquilibriumOn
    (GameTheory.twoPlayerSet (pureStrategySet m α) (pureStrategySet n β))
    (complexGamePayoff A) (GameTheory.twoPlayerProfile z₀ w₀)

/-- Definitional equality for `IsPureComplexNashEquilibrium`. -/
theorem isPureComplexNashEquilibrium_def (A : Matrix m n ℂ) (α β : ℝ) (z₀ : m → ℂ) (w₀ : n → ℂ) :
    IsPureComplexNashEquilibrium A α β z₀ w₀ =
      GameTheory.IsNashEquilibriumOn
        (GameTheory.twoPlayerSet (pureStrategySet m α) (pureStrategySet n β))
        (complexGamePayoff A) (GameTheory.twoPlayerProfile z₀ w₀) := by rfl

/-- Mixed complex Nash equilibrium $(z_0, w_0) \in S^m_\alpha \times S^n_\beta$ of
$G_{\mathcal{C}}(A)$, defined via `GameTheory.IsNashEquilibriumOn`. -/
def IsComplexNashEquilibrium (A : Matrix m n ℂ) (α β : ℝ) (z₀ : m → ℂ) (w₀ : n → ℂ) : Prop :=
  GameTheory.IsNashEquilibriumOn
    (GameTheory.twoPlayerSet (mixedStrategySet m α) (mixedStrategySet n β))
    (complexGamePayoff A) (GameTheory.twoPlayerProfile z₀ w₀)

/-- Definitional equality for `IsComplexNashEquilibrium`. -/
theorem isComplexNashEquilibrium_def (A : Matrix m n ℂ) (α β : ℝ) (z₀ : m → ℂ) (w₀ : n → ℂ) :
    IsComplexNashEquilibrium A α β z₀ w₀ =
      GameTheory.IsNashEquilibriumOn
        (GameTheory.twoPlayerSet (mixedStrategySet m α) (mixedStrategySet n β))
        (complexGamePayoff A) (GameTheory.twoPlayerProfile z₀ w₀) := by rfl

private lemma isSaddlePointOn_neg_iff {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {f : E₁ → E₂ → ℝ} {a : E₁} {b : E₂} (ha : a ∈ X) (hb : b ∈ Y) :
    IsSaddlePointOn X Y (fun x y ↦ -f x y) a b ↔
      ∀ x ∈ X, ∀ y ∈ Y, f x b ≤ f a b ∧ f a b ≤ f a y :=
  ⟨fun h x hx y hy ↦ ⟨neg_le_neg_iff.mp (h x hx b hb), neg_le_neg_iff.mp (h a ha y hy)⟩,
    fun h x hx y hy ↦ neg_le_neg ((h x hx y hy).1.trans (h x hx y hy).2)⟩

/-- Saddle-point characterization of pure complex Nash equilibria on
$T^m_\alpha \times T^n_\beta$. -/
theorem isPureComplexNashEquilibrium_iff {A : Matrix m n ℂ} {α β : ℝ} {z₀ : m → ℂ} {w₀ : n → ℂ} :
    IsPureComplexNashEquilibrium A α β z₀ w₀ ↔
      z₀ ∈ pureStrategySet m α ∧ w₀ ∈ pureStrategySet n β ∧
        ∀ z ∈ pureStrategySet m α, ∀ w ∈ pureStrategySet n β,
          complexPayoff A z w₀ ≤ complexPayoff A z₀ w₀ ∧
            complexPayoff A z₀ w₀ ≤ complexPayoff A z₀ w := by
  rw [isPureComplexNashEquilibrium_def, complexGamePayoff_def,
    GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn]
  exact and_congr_right fun hz₀ ↦ and_congr_right fun hw₀ ↦ isSaddlePointOn_neg_iff hz₀ hw₀

/-- Saddle-point characterization of mixed complex Nash equilibria on
$S^m_\alpha \times S^n_\beta$. -/
theorem isComplexNashEquilibrium_iff {A : Matrix m n ℂ} {α β : ℝ} {z₀ : m → ℂ} {w₀ : n → ℂ} :
    IsComplexNashEquilibrium A α β z₀ w₀ ↔
      z₀ ∈ mixedStrategySet m α ∧ w₀ ∈ mixedStrategySet n β ∧
        ∀ z ∈ mixedStrategySet m α, ∀ w ∈ mixedStrategySet n β,
          complexPayoff A z w₀ ≤ complexPayoff A z₀ w₀ ∧
            complexPayoff A z₀ w₀ ≤ complexPayoff A z₀ w := by
  rw [isComplexNashEquilibrium_def, complexGamePayoff_def,
    GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn]
  exact and_congr_right fun hz₀ ↦ and_congr_right fun hw₀ ↦ isSaddlePointOn_neg_iff hz₀ hw₀

end SameUniverse

/-- Lower security level $\underline{h} = \max_{i} \min_{j} \mathrm{Re}((d^i)^* A d^j)$ in pure
strategies. -/
noncomputable def pureLowerValue {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) : ℝ :=
  have : Nonempty (Fin (m ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos m) 2)
  have : Nonempty (Fin (n ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos n) 2)
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
    Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
      complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j)

/-- Definitional equality for `pureLowerValue`. -/
theorem pureLowerValue_def {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    have : Nonempty (Fin (m ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos m) 2)
    have : Nonempty (Fin (n ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos n) 2)
    pureLowerValue A α β =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
          complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j) := by rfl

/-- Upper security level $\overline{h} = \min_{j} \max_{i} \mathrm{Re}((d^i)^* A d^j)$ in pure
strategies. -/
noncomputable def pureUpperValue {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) : ℝ :=
  have : Nonempty (Fin (m ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos m) 2)
  have : Nonempty (Fin (n ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos n) 2)
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
    Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
      complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j)

/-- Definitional equality for `pureUpperValue`. -/
theorem pureUpperValue_def {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    have : Nonempty (Fin (m ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos m) 2)
    have : Nonempty (Fin (n ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos n) 2)
    pureUpperValue A α β =
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
          complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j) := by rfl

/-- Weak minimax inequality in pure complex strategies:
$\underline{h}(A, \alpha, \beta) \le \overline{h}(A, \alpha, \beta)$. -/
theorem pureLowerValue_le_pureUpperValue {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    pureLowerValue A α β ≤ pureUpperValue A α β := by
  rw [pureLowerValue_def, pureUpperValue_def]
  refine Finset.sup'_le _ _ fun i _ ↦ Finset.le_inf' _ _ fun j _ ↦ ?_
  exact le_trans
    (Finset.inf'_le (fun j' ↦ complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j'))
      (Finset.mem_univ j))
    (Finset.le_sup' (fun i' ↦ complexPayoff A (pureStrategyVec α i') (pureStrategyVec β j))
      (Finset.mem_univ i))

section MixedValuesAndOptimal

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Lower security level $\underline{v} = \sup_{z \in S^m_\alpha} \inf_{w \in S^n_\beta}
\mathrm{Re}(z^* A w)$ of player $I$ in mixed strategies, via `GameTheory.maximinValue`. -/
noncomputable def mixedLowerValue (A : Matrix m n ℂ) (α β : ℝ) : ℝ :=
  GameTheory.maximinValue (mixedStrategySet n β) (mixedStrategySet m α)
    (fun w z ↦ complexPayoff A z w)

/-- Definitional equality for `mixedLowerValue`. -/
theorem mixedLowerValue_def (A : Matrix m n ℂ) (α β : ℝ) :
    mixedLowerValue A α β =
      GameTheory.maximinValue (mixedStrategySet n β) (mixedStrategySet m α)
        (fun w z ↦ complexPayoff A z w) := by rfl

/-- Upper security level $\overline{v} = \inf_{w \in S^n_\beta} \sup_{z \in S^m_\alpha}
\mathrm{Re}(z^* A w)$ of player $II$ in mixed strategies, via `GameTheory.minimaxValue`. -/
noncomputable def mixedUpperValue (A : Matrix m n ℂ) (α β : ℝ) : ℝ :=
  GameTheory.minimaxValue (mixedStrategySet n β) (mixedStrategySet m α)
    (fun w z ↦ complexPayoff A z w)

/-- Definitional equality for `mixedUpperValue`. -/
theorem mixedUpperValue_def (A : Matrix m n ℂ) (α β : ℝ) :
    mixedUpperValue A α β =
      GameTheory.minimaxValue (mixedStrategySet n β) (mixedStrategySet m α)
        (fun w z ↦ complexPayoff A z w) := by rfl

/-- Value $v_A$ of a two-player zero-sum complex game $G_{\mathcal{C}}(A)$ in mixed strategies. -/
noncomputable def gameValue (A : Matrix m n ℂ) (α β : ℝ) : ℝ := mixedLowerValue A α β

/-- Definitional equality for `gameValue`. -/
theorem gameValue_def (A : Matrix m n ℂ) (α β : ℝ) :
    gameValue A α β = mixedLowerValue A α β := by rfl

/-- Strategy $z_0 \in S^m_\alpha$ is optimal for player $I$ if it guarantees at least
$\underline{v}$ against every $w \in S^n_\beta$. -/
def IsOptimalStrategyI (A : Matrix m n ℂ) (α β : ℝ) (z₀ : m → ℂ) : Prop :=
  z₀ ∈ mixedStrategySet m α ∧
    ∀ w ∈ mixedStrategySet n β, mixedLowerValue A α β ≤ complexPayoff A z₀ w

/-- Definitional equality for `IsOptimalStrategyI`. -/
theorem isOptimalStrategyI_def (A : Matrix m n ℂ) (α β : ℝ) (z₀ : m → ℂ) :
    IsOptimalStrategyI A α β z₀ =
      (z₀ ∈ mixedStrategySet m α ∧
        ∀ w ∈ mixedStrategySet n β, mixedLowerValue A α β ≤ complexPayoff A z₀ w) := by rfl

/-- Characterization of `IsOptimalStrategyI`. -/
@[simp, grind =]
theorem isOptimalStrategyI_iff {A : Matrix m n ℂ} {α β : ℝ} {z₀ : m → ℂ} :
    IsOptimalStrategyI A α β z₀ ↔
      z₀ ∈ mixedStrategySet m α ∧
        ∀ w ∈ mixedStrategySet n β, mixedLowerValue A α β ≤ complexPayoff A z₀ w := by rfl

/-- Strategy $w_0 \in S^n_\beta$ is optimal for player $II$ if it caps player $I$'s payoff at most
at $\overline{v}$ against every $z \in S^m_\alpha$. -/
def IsOptimalStrategyII (A : Matrix m n ℂ) (α β : ℝ) (w₀ : n → ℂ) : Prop :=
  w₀ ∈ mixedStrategySet n β ∧
    ∀ z ∈ mixedStrategySet m α, complexPayoff A z w₀ ≤ mixedUpperValue A α β

/-- Definitional equality for `IsOptimalStrategyII`. -/
theorem isOptimalStrategyII_def (A : Matrix m n ℂ) (α β : ℝ) (w₀ : n → ℂ) :
    IsOptimalStrategyII A α β w₀ =
      (w₀ ∈ mixedStrategySet n β ∧
        ∀ z ∈ mixedStrategySet m α, complexPayoff A z w₀ ≤ mixedUpperValue A α β) := by rfl

/-- Characterization of `IsOptimalStrategyII`. -/
@[simp, grind =]
theorem isOptimalStrategyII_iff {A : Matrix m n ℂ} {α β : ℝ} {w₀ : n → ℂ} :
    IsOptimalStrategyII A α β w₀ ↔
      w₀ ∈ mixedStrategySet n β ∧
        ∀ z ∈ mixedStrategySet m α, complexPayoff A z w₀ ≤ mixedUpperValue A α β := by rfl

end MixedValuesAndOptimal

/-! ### Strategy cones, sector cones, and primal-dual conic formulations -/

/-- Closed convex strategy cone
$\hat{\mathcal{S}} = \{z \in \mathbb{C}^\iota \mid (\forall i, |\arg(z_i)| \le \alpha) \land
\sum_i \mathrm{Im}(z_i) = 0\}$. -/
def strategyCone (ι : Type*) [Fintype ι] (α : ℝ) : Set (ι → ℂ) :=
  {z | (∀ i, |(z i).arg| ≤ α) ∧ ∑ i, (z i).im = 0}

/-- Definitional equality for `strategyCone`. -/
theorem strategyCone_def (ι : Type*) [Fintype ι] (α : ℝ) :
    strategyCone ι α = {z | (∀ i, |(z i).arg| ≤ α) ∧ ∑ i, (z i).im = 0} := by rfl

/-- Membership characterization for `strategyCone`. -/
@[simp, grind =]
theorem mem_strategyCone_iff {ι : Type*} [Fintype ι] {α : ℝ} {z : ι → ℂ} :
    z ∈ strategyCone ι α ↔ (∀ i, |(z i).arg| ≤ α) ∧ ∑ i, (z i).im = 0 := by rfl

/-- The origin belongs to `strategyCone ι α` whenever $0 \le \alpha$. -/
theorem zero_mem_strategyCone {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 ≤ α) :
    (0 : ι → ℂ) ∈ strategyCone ι α := ⟨fun _ ↦ by simp [hα], by simp⟩

/-- `strategyCone ι α` is closed under nonnegative real scalar multiplication. -/
theorem smul_mem_strategyCone {ι : Type*} [Fintype ι] {α r : ℝ} {z : ι → ℂ} (hr : 0 ≤ r)
    (hz : z ∈ strategyCone ι α) : r • z ∈ strategyCone ι α := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rcases hr.eq_or_lt with rfl | hr_pos
    · simp only [zero_smul, Pi.zero_apply, Complex.arg_zero, abs_zero]
      exact (abs_nonneg _).trans (hz.1 i)
    · simpa [Complex.real_smul, Complex.arg_real_mul _ hr_pos] using hz.1 i
  · simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, ← Finset.mul_sum, hz.2, mul_zero]

/-- Full sector cone $\tilde{\mathcal{S}} = \{z \in \mathbb{C}^\iota \mid \forall i,
|\arg(z_i)| \le \alpha\}$. -/
def sectorCone (ι : Type*) (α : ℝ) : Set (ι → ℂ) := {z | ∀ i, |(z i).arg| ≤ α}

/-- Definitional equality for `sectorCone`. -/
theorem sectorCone_def (ι : Type*) (α : ℝ) :
    sectorCone ι α = {z | ∀ i, |(z i).arg| ≤ α} := by rfl

/-- Membership characterization for `sectorCone`. -/
@[simp, grind =]
theorem mem_sectorCone_iff {ι : Type*} {α : ℝ} {z : ι → ℂ} :
    z ∈ sectorCone ι α ↔ ∀ i, |(z i).arg| ≤ α := by rfl

/-- The origin belongs to `sectorCone ι α` whenever $0 \le \alpha$. -/
theorem zero_mem_sectorCone {ι : Type*} {α : ℝ} (hα : 0 ≤ α) :
    (0 : ι → ℂ) ∈ sectorCone ι α := fun _ ↦ by simp [hα]

/-- `sectorCone ι α` is closed under nonnegative real scalar multiplication. -/
theorem smul_mem_sectorCone {ι : Type*} {α r : ℝ} {z : ι → ℂ} (hr : 0 ≤ r)
    (hz : z ∈ sectorCone ι α) : r • z ∈ sectorCone ι α := fun i ↦ by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [zero_smul, Pi.zero_apply, Complex.arg_zero, abs_zero]
    exact (abs_nonneg _).trans (hz i)
  · simpa [Complex.real_smul, Complex.arg_real_mul _ hr_pos] using hz i

/-- The strategy cone $\hat{\mathcal{S}}_\alpha$ is contained in the full sector cone
$\tilde{\mathcal{S}}_\alpha$. -/
theorem strategyCone_subset_sectorCone (ι : Type*) [Fintype ι] (α : ℝ) :
    strategyCone ι α ⊆ sectorCone ι α := fun _ hz ↦ hz.1

/-- Passing to dual cones reverses the inclusion between `strategyCone` and `sectorCone`. -/
theorem dualCone_sectorCone_subset_dualCone_strategyCone (ι : Type*) [Fintype ι] (α : ℝ) :
    dualCone (sectorCone ι α) ⊆ dualCone (strategyCone ι α) :=
  dualCone_antitone (strategyCone_subset_sectorCone ι α)

section ConicPrograms

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Primal conic feasibility for the homogenized complex matrix game program:
$z' \in \hat{\mathcal{S}}_\alpha$ and $A^* z' - e \in (\hat{\mathcal{S}}_\beta)^*$. -/
def IsPrimalConicFeasible (A : Matrix m n ℂ) (α β : ℝ) (z' : m → ℂ) : Prop :=
  z' ∈ strategyCone m α ∧ (Aᴴ *ᵥ z' - fun _ ↦ (1 : ℂ)) ∈ dualCone (strategyCone n β)

/-- Characterization of `IsPrimalConicFeasible`. -/
@[simp, grind =]
theorem isPrimalConicFeasible_iff {A : Matrix m n ℂ} {α β : ℝ} {z' : m → ℂ} :
    IsPrimalConicFeasible A α β z' ↔
      z' ∈ strategyCone m α ∧ (Aᴴ *ᵥ z' - fun _ ↦ (1 : ℂ)) ∈ dualCone (strategyCone n β) := by
  rfl

/-- Primal conic optimality: $z'$ is primal conic feasible and minimizes
$\mathrm{Re}(e^* z')$. -/
def IsPrimalConicOptimal (A : Matrix m n ℂ) (α β : ℝ) (z' : m → ℂ) : Prop :=
  IsPrimalConicFeasible A α β z' ∧
    ∀ z'' : m → ℂ, IsPrimalConicFeasible A α β z'' →
      realInner (fun _ ↦ (1 : ℂ)) z' ≤ realInner (fun _ ↦ (1 : ℂ)) z''

/-- Characterization of `IsPrimalConicOptimal`. -/
@[simp, grind =]
theorem isPrimalConicOptimal_iff {A : Matrix m n ℂ} {α β : ℝ} {z' : m → ℂ} :
    IsPrimalConicOptimal A α β z' ↔
      IsPrimalConicFeasible A α β z' ∧
        ∀ z'' : m → ℂ, IsPrimalConicFeasible A α β z'' →
          realInner (fun _ ↦ (1 : ℂ)) z' ≤ realInner (fun _ ↦ (1 : ℂ)) z'' := by rfl

/-- Dual conic feasibility for the homogenized complex matrix game program:
$w' \in \hat{\mathcal{S}}_\beta$ and $-A w' + e \in (\hat{\mathcal{S}}_\alpha)^*$. -/
def IsDualConicFeasible (A : Matrix m n ℂ) (α β : ℝ) (w' : n → ℂ) : Prop :=
  w' ∈ strategyCone n β ∧ (-(A *ᵥ w') + fun _ ↦ (1 : ℂ)) ∈ dualCone (strategyCone m α)

/-- Characterization of `IsDualConicFeasible`. -/
@[simp, grind =]
theorem isDualConicFeasible_iff {A : Matrix m n ℂ} {α β : ℝ} {w' : n → ℂ} :
    IsDualConicFeasible A α β w' ↔
      w' ∈ strategyCone n β ∧ (-(A *ᵥ w') + fun _ ↦ (1 : ℂ)) ∈ dualCone (strategyCone m α) := by
  rfl

/-- Dual conic optimality: $w'$ is dual conic feasible and maximizes $\mathrm{Re}(e^* w')$. -/
def IsDualConicOptimal (A : Matrix m n ℂ) (α β : ℝ) (w' : n → ℂ) : Prop :=
  IsDualConicFeasible A α β w' ∧
    ∀ w'' : n → ℂ, IsDualConicFeasible A α β w'' →
      realInner (fun _ ↦ (1 : ℂ)) w'' ≤ realInner (fun _ ↦ (1 : ℂ)) w'

/-- Characterization of `IsDualConicOptimal`. -/
@[simp, grind =]
theorem isDualConicOptimal_iff {A : Matrix m n ℂ} {α β : ℝ} {w' : n → ℂ} :
    IsDualConicOptimal A α β w' ↔
      IsDualConicFeasible A α β w' ∧
        ∀ w'' : n → ℂ, IsDualConicFeasible A α β w'' →
          realInner (fun _ ↦ (1 : ℂ)) w'' ≤ realInner (fun _ ↦ (1 : ℂ)) w' := by rfl

/-- **Weak conic duality**: for any primal conic feasible $z'$ and dual conic feasible $w'$,
$\mathrm{Re}(e^* w') \le \mathrm{Re}(e^* z')$. -/
theorem realInner_le_of_isPrimalConicFeasible_of_isDualConicFeasible {A : Matrix m n ℂ} {α β : ℝ}
    {z' : m → ℂ} {w' : n → ℂ} (hz : IsPrimalConicFeasible A α β z')
    (hw : IsDualConicFeasible A α β w') :
    realInner (fun _ ↦ (1 : ℂ)) w' ≤ realInner (fun _ ↦ (1 : ℂ)) z' := by
  have hp : 0 ≤ realInner w' (Aᴴ *ᵥ z' - fun _ ↦ (1 : ℂ)) := hz.2 w' hw.1
  have hd : 0 ≤ realInner z' (-(A *ᵥ w') + fun _ ↦ (1 : ℂ)) := hw.2 z' hz.1
  rw [realInner_sub_right, realInner_comm w' (Aᴴ *ᵥ z'), ← complexPayoff_eq_realInner_conjTranspose,
    realInner_comm w'] at hp
  rw [realInner_add_right, realInner_neg_right, ← complexPayoff_eq_realInner,
    realInner_comm z'] at hd
  linarith

end ConicPrograms

/-! ### Non-degenerate witnesses and refutations -/

private def unitComplexBox : Set (Fin 2 → ℂ) :=
  {z | ∀ i, 0 ≤ (z i).re ∧ (z i).re ≤ 1 ∧ -1 ≤ (z i).im ∧ (z i).im ≤ 1}

private lemma abs_sin_eq_sin_abs_of_le_pi {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |Real.sin θ| = Real.sin |θ| := by
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
      (by rwa [abs_of_nonneg h] at hθ))]
  · rw [abs_of_nonpos h, Real.sin_neg]
    have hnn : 0 ≤ -Real.sin θ := by
      rw [← Real.sin_neg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) (by rwa [abs_of_nonpos h] at hθ)
    rw [abs_of_nonpos (by linarith)]

private lemma abs_im_le_re_of_abs_arg_le_pi_div_four {z : ℂ} (hz : |z.arg| ≤ Real.pi / 4) :
    |z.im| ≤ z.re := by
  by_cases h0 : z = 0
  · simp [h0]
  · have hre : z.re = ‖z‖ * Real.cos z.arg := by
      rw [Complex.cos_arg h0, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
    have him : z.im = ‖z‖ * Real.sin z.arg := by
      rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
    have hsin_le : |Real.sin z.arg| ≤ Real.cos z.arg := by
      rw [abs_sin_eq_sin_abs_of_le_pi (by linarith [Real.pi_pos]), ← Real.cos_abs]
      have h1 : Real.sin |z.arg| ≤ Real.sin (Real.pi / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg z.arg, Real.pi_pos])
          (by linarith [Real.pi_pos]) hz
      have h2 : Real.cos (Real.pi / 4) ≤ Real.cos |z.arg| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hz
      rw [Real.sin_pi_div_four] at h1
      rw [Real.cos_pi_div_four] at h2
      linarith
    rw [him, hre, abs_mul, abs_of_nonneg (norm_nonneg z)]
    exact mul_le_mul_of_nonneg_left hsin_le (norm_nonneg z)

private lemma abs_arg_le_pi_div_four_of_re_pos {z : ℂ} (hre : 0 < z.re) (him : |z.im| ≤ z.re) :
    |z.arg| ≤ Real.pi / 4 := by
  have h0 : z ≠ 0 := fun h ↦ by simp [h] at hre
  have harg_mem : z.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩
  have habs_lt : |z.arg| < Real.pi / 2 := abs_lt.mpr harg_mem
  have hsin_le : Real.sin |z.arg| ≤ Real.cos |z.arg| := by
    rw [← abs_sin_eq_sin_abs_of_le_pi (by linarith [Real.pi_pos]), Real.cos_abs]
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr h0
    rw [Complex.sin_arg, Complex.cos_arg h0, abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right him hn.le
  by_contra hlt
  push Not at hlt
  have h1 : Real.sin (Real.pi / 4) < Real.sin |z.arg| :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) habs_lt.le hlt
  have h2 : Real.cos |z.arg| < Real.cos (Real.pi / 4) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hlt
  rw [Real.sin_pi_div_four] at h1
  rw [Real.cos_pi_div_four] at h2
  linarith

/-- Positive and negative non-degenerate witnesses on the complex box
$[0, 1]^2 \times [-1, 1]^2 \subseteq \mathbb{C}^2$ for `IsSupportingHyperplane`,
`IsMinLPOptimal`, and `IsMaxLPOptimal`. -/
theorem exists_witness_supportingHyperplane_and_complexLP :
    ∃ (S : Set (Fin 2 → ℂ)) (c zMin zMax : Fin 2 → ℂ),
      IsSupportingHyperplane S c 0 ∧
      ¬ IsSupportingHyperplane S c (1 / 2) ∧
      IsMinLPOptimal S c zMin ∧
      ¬ IsMinLPOptimal S c zMax ∧
      IsMaxLPOptimal S c zMax ∧
      ¬ IsMaxLPOptimal S c zMin := by
  let c : Fin 2 → ℂ := Pi.single 0 (1 : ℂ)
  let zMin : Fin 2 → ℂ := ![0, Complex.I]
  let zMax : Fin 2 → ℂ := ![1 + Complex.I, -Complex.I]
  have hreal : ∀ z : Fin 2 → ℂ, realInner c z = (z 0).re := fun z ↦ by
    rw [realInner_apply, Fin.sum_univ_two]; simp [c]
  have hzMin_mem : zMin ∈ unitComplexBox := fun i ↦ by fin_cases i <;> simp [zMin]
  have hzMax_mem : zMax ∈ unitComplexBox := fun i ↦ by fin_cases i <;> simp [zMax]
  have hzMin_front : zMin ∈ frontier unitComplexBox := by
    refine ⟨subset_closure hzMin_mem, ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    rintro ⟨ε, hε, hball⟩
    let z' : Fin 2 → ℂ := ![((-(ε / 2) : ℝ) : ℂ), Complex.I]
    have hz'_ball : z' ∈ Metric.ball zMin ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, z', zMin, dist_zero_right,
          Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
        linarith
      · simp [z', zMin, hε]
    have h0 := (hball hz'_ball 0).1
    simp [z'] at h0
    linarith
  refine ⟨unitComplexBox, c, zMin, zMax, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨zMin, hzMin_front, by simp [hreal, zMin]⟩,
    Or.inl fun z hz ↦ by rw [hreal]; exact (hz 0).1⟩
  · rintro ⟨-, hle | hge⟩
    · have h0 := hle zMin hzMin_mem; rw [hreal] at h0; simp [zMin] at h0; linarith
    · have h1 := hge zMax hzMax_mem; rw [hreal] at h1; simp [zMax] at h1; linarith
  · exact ⟨hzMin_mem, fun z hz ↦ by rw [hreal, hreal]; simpa [zMin] using (hz 0).1⟩
  · rintro ⟨-, hmin⟩
    have h1 := hmin zMin hzMin_mem; rw [hreal, hreal] at h1; simp [zMin, zMax] at h1; linarith
  · exact ⟨hzMax_mem, fun z hz ↦ by rw [hreal, hreal]; simpa [zMax] using (hz 0).2.1⟩
  · rintro ⟨-, hmax⟩
    have h1 := hmax zMax hzMax_mem; rw [hreal, hreal] at h1; simp [zMin, zMax] at h1; linarith

/-- Positive and negative non-degenerate `Fin 2` witnesses for `IsComplexLCPSolution` on the
non-real matrix $M = \begin{pmatrix} i & 0 \\ 1 & 1 \end{pmatrix}$ and $q = (0, 1)^T$. -/
theorem exists_witness_isComplexLCPSolution :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 1, 1]
    let q : Fin 2 → ℂ := ![0, 1]
    let γ : Fin 2 → ℝ := ![Real.pi / 4, Real.pi / 4]
    ∃ x y : Fin 2 → ℂ, x ≠ 0 ∧
      IsComplexLCPSolution M q γ x ∧ ¬ IsComplexLCPSolution M q γ y := by
  intro M q γ
  refine ⟨![1 - Complex.I, 0], ![0, 1], ?_, ?_, ?_⟩
  · intro h
    have := congr_arg Complex.re (congr_fun h 0)
    simp at this
  · refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, γ]
      exact abs_arg_le_pi_div_four_of_re_pos (by simp) (by simp)
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.arg_zero, abs_zero, γ]
      linarith [Real.pi_pos]
    · have hv0 : (q + M *ᵥ ![1 - Complex.I, 0]) 0 = 1 + Complex.I := by
        simp [M, q]; ring_nf; simp [Complex.I_sq]; ring
      have hγ0 : Real.pi / 2 - γ 0 = Real.pi / 4 := by simp [γ]; ring
      rw [hv0, hγ0]
      exact abs_arg_le_pi_div_four_of_re_pos (by simp) (by simp)
    · have hv1 : (q + M *ᵥ ![1 - Complex.I, 0]) 1 = 2 - Complex.I := by
        simp [M, q]; ring
      have hγ1 : Real.pi / 2 - γ 1 = Real.pi / 4 := by simp [γ]; ring
      rw [hv1, hγ1]
      exact abs_arg_le_pi_div_four_of_re_pos (by norm_num) (by norm_num)
    · rw [realInner_apply, Fin.sum_univ_two]
      simp [M, q]
  · rintro ⟨-, -, hcomp⟩
    rw [realInner_apply, Fin.sum_univ_two] at hcomp
    simp [M, q] at hcomp

private lemma witness_payoff_abs_le {z w : Fin 2 → ℂ}
    (hz : z ∈ mixedStrategySet (Fin 2) (Real.pi / 4))
    (hw : w ∈ mixedStrategySet (Fin 2) (Real.pi / 4)) :
    |complexPayoff (!![(2 : ℂ), 3 + Complex.I; 1, 4]) z w| ≤ 64 := by
  have hα₁ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hz_sum : (z 0).re + (z 1).re = 1 := by
    simpa [Fin.sum_univ_two] using congr_arg Complex.re hz.2
  have hw_sum : (w 0).re + (w 1).re = 1 := by
    simpa [Fin.sum_univ_two] using congr_arg Complex.re hw.2
  have hz0 := re_nonneg_of_abs_arg_le hα₁ (hz.1 0)
  have hz1 := re_nonneg_of_abs_arg_le hα₁ (hz.1 1)
  have hw0 := re_nonneg_of_abs_arg_le hα₁ (hw.1 0)
  have hw1 := re_nonneg_of_abs_arg_le hα₁ (hw.1 1)
  have hz0i := abs_le.mp (abs_im_le_re_of_abs_arg_le_pi_div_four (hz.1 0))
  have hz1i := abs_le.mp (abs_im_le_re_of_abs_arg_le_pi_div_four (hz.1 1))
  have hw0i := abs_le.mp (abs_im_le_re_of_abs_arg_le_pi_div_four (hw.1 0))
  have hw1i := abs_le.mp (abs_im_le_re_of_abs_arg_le_pi_div_four (hw.1 1))
  have hval : complexPayoff (!![(2 : ℂ), 3 + Complex.I; 1, 4]) z w =
      2 * ((z 0).re * (w 0).re + (z 0).im * (w 0).im) +
      3 * ((z 0).re * (w 1).re + (z 0).im * (w 1).im) +
      ((z 0).im * (w 1).re - (z 0).re * (w 1).im) +
      ((z 1).re * (w 0).re + (z 1).im * (w 0).im) +
      4 * ((z 1).re * (w 1).re + (z 1).im * (w 1).im) := by
    simp [complexPayoff_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hval, abs_le]
  constructor <;> nlinarith

/-- Positive and negative non-degenerate `Fin 2` witnesses on the non-real matrix
$A = \begin{pmatrix} 2 & 3 + i \\ 1 & 4 \end{pmatrix}$ at $\alpha = \beta = \frac{\pi}{4}$
for `ComplexNormalFormGame`, `HasCommonArgument`, `IsPureComplexNashEquilibrium`,
`IsComplexNashEquilibrium`, `IsOptimalStrategyI`, `IsOptimalStrategyII`,
`IsPrimalConicFeasible`, `IsPrimalConicOptimal`, `IsDualConicFeasible`, and
`IsDualConicOptimal`. -/
theorem exists_witness_complexMatrixGame_and_conic :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 3 + Complex.I; 1, 4]
    let α : ℝ := Real.pi / 4
    let e₀ : Fin 2 → ℂ := Pi.single 0 (1 : ℂ)
    let e₁ : Fin 2 → ℂ := Pi.single 1 (1 : ℂ)
    (matrixComplexNormalFormGame A α α).HasCommonArgument ![α, α] α ∧
      ¬ (matrixComplexNormalFormGame A α α).HasCommonArgument ![α, 0] α ∧
      IsPureComplexNashEquilibrium A α α e₀ e₀ ∧
      ¬ IsPureComplexNashEquilibrium A α α e₁ e₀ ∧
      IsComplexNashEquilibrium A α α e₀ e₀ ∧
      ¬ IsComplexNashEquilibrium A α α e₁ e₀ ∧
      IsOptimalStrategyI A α α e₀ ∧
      ¬ IsOptimalStrategyI A α α e₁ ∧
      IsOptimalStrategyII A α α e₀ ∧
      ¬ IsOptimalStrategyII A α α e₁ ∧
      IsPrimalConicFeasible A α α ((1 / 2 : ℝ) • e₀) ∧
      ¬ IsPrimalConicFeasible A α α 0 ∧
      IsPrimalConicOptimal A α α ((1 / 2 : ℝ) • e₀) ∧
      ¬ IsPrimalConicOptimal A α α e₁ ∧
      IsDualConicFeasible A α α ((1 / 2 : ℝ) • e₀) ∧
      ¬ IsDualConicFeasible A α α e₀ ∧
      IsDualConicOptimal A α α ((1 / 2 : ℝ) • e₀) ∧
      ¬ IsDualConicOptimal A α α 0 := by
  intro A α e₀ e₁
  have hα₀ : 0 ≤ α := by dsimp [α]; linarith [Real.pi_pos]
  have hα₁ : α < Real.pi / 2 := by dsimp [α]; linarith [Real.pi_pos]
  have he₀_mix : e₀ ∈ mixedStrategySet (Fin 2) α := single_mem_mixedStrategySet hα₀ 0
  have he₁_mix : e₁ ∈ mixedStrategySet (Fin 2) α := single_mem_mixedStrategySet hα₀ 1
  have he₀_pure : e₀ ∈ pureStrategySet (Fin 2) α := single_mem_pureStrategySet hα₀ hα₁ 0
  have hp00 : complexPayoff A e₀ e₀ = 2 := by
    simp [complexPayoff_def, A, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hp10 : complexPayoff A e₁ e₀ = 1 := by
    simp [complexPayoff_def, A, e₀, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hp11 : complexPayoff A e₁ e₁ = 4 := by
    simp [complexPayoff_def, A, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrow_le : ∀ z ∈ mixedStrategySet (Fin 2) α, complexPayoff A z e₀ ≤ 2 := by
    intro z hz
    have hsum : (z 0).re + (z 1).re = 1 := by
      simpa [Fin.sum_univ_two] using congr_arg Complex.re hz.2
    have hz1_re := re_nonneg_of_abs_arg_le hα₁ (hz.1 1)
    have hval : complexPayoff A z e₀ = 2 * (z 0).re + (z 1).re := by
      simp [complexPayoff_def, A, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    linarith
  have hcol_ge : ∀ w ∈ mixedStrategySet (Fin 2) α, 2 ≤ complexPayoff A e₀ w := by
    intro w hw
    have hsum : (w 0).re + (w 1).re = 1 := by
      simpa [Fin.sum_univ_two] using congr_arg Complex.re hw.2
    have hw1_abs := abs_im_le_re_of_abs_arg_le_pi_div_four (hw.1 1)
    have hval : complexPayoff A e₀ w = 2 * (w 0).re + 3 * (w 1).re - (w 1).im := by
      simp [complexPayoff_def, A, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    linarith [(abs_le.mp hw1_abs).2]
  have hsaddle : IsSaddlePointOn (mixedStrategySet (Fin 2) α) (mixedStrategySet (Fin 2) α)
      (fun w z ↦ complexPayoff A z w) e₀ e₀ := fun w hw z hz ↦ (hrow_le z hz).trans (hcol_ge w hw)
  have hbdd_below : ∀ z ∈ mixedStrategySet (Fin 2) α,
      BddBelow ((fun w ↦ complexPayoff A z w) '' mixedStrategySet (Fin 2) α) := fun z hz ↦
    ⟨-64, by rintro _ ⟨w, hw, rfl⟩; exact (abs_le.mp (witness_payoff_abs_le hz hw)).1⟩
  have hbdd_above : ∀ w ∈ mixedStrategySet (Fin 2) α,
      BddAbove ((fun z ↦ complexPayoff A z w) '' mixedStrategySet (Fin 2) α) := fun w hw ↦
    ⟨64, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (witness_payoff_abs_le hz hw)).2⟩
  have hlow : mixedLowerValue A α α = 2 := by
    rw [mixedLowerValue_def,
      GameTheory.maximinValue_eq_of_isSaddlePointOn he₀_mix he₀_mix hsaddle hbdd_below, hp00]
  have hupp : mixedUpperValue A α α = 2 := by
    rw [mixedUpperValue_def,
      GameTheory.minimaxValue_eq_of_isSaddlePointOn he₀_mix he₀_mix hsaddle hbdd_above, hp00]
  have he₀_cone : e₀ ∈ strategyCone (Fin 2) α := ⟨he₀_mix.1, by simp [e₀]⟩
  have hhalf_cone : ((1 / 2 : ℝ) • e₀) ∈ strategyCone (Fin 2) α :=
    smul_mem_strategyCone (by norm_num) he₀_cone
  have hpf : IsPrimalConicFeasible A α α ((1 / 2 : ℝ) • e₀) := by
    refine ⟨hhalf_cone, fun w hw ↦ ?_⟩
    have hw1_abs := abs_im_le_re_of_abs_arg_le_pi_div_four (hw.1 1)
    have hval : realInner w (Aᴴ *ᵥ ((1 / 2 : ℝ) • e₀) - fun _ ↦ (1 : ℂ)) =
        ((w 1).re - (w 1).im) / 2 := by
      rw [realInner_sub_right, realInner_comm w (Aᴴ *ᵥ _),
        ← complexPayoff_eq_realInner_conjTranspose, complexPayoff_smul_left, realInner_apply,
        Fin.sum_univ_two]
      simp [complexPayoff_def, A, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hval]; linarith [(abs_le.mp hw1_abs).2]
  have hdf : IsDualConicFeasible A α α ((1 / 2 : ℝ) • e₀) := by
    refine ⟨hhalf_cone, fun z hz ↦ ?_⟩
    have hz1_re := re_nonneg_of_abs_arg_le hα₁ (hz.1 1)
    have hval : realInner z (-(A *ᵥ ((1 / 2 : ℝ) • e₀)) + fun _ ↦ (1 : ℂ)) = (z 1).re / 2 := by
      rw [realInner_apply, Fin.sum_univ_two]
      simp [A, e₀, Complex.real_smul]; ring
    rw [hval]; linarith
  have hobj_half : realInner (fun _ ↦ (1 : ℂ)) ((1 / 2 : ℝ) • e₀) = 1 / 2 := by
    rw [realInner_apply, Fin.sum_univ_two]; simp [e₀, Complex.real_smul]
  have hobj_e₁ : realInner (fun _ ↦ (1 : ℂ)) e₁ = 1 := by
    rw [realInner_apply, Fin.sum_univ_two]; simp [e₁]
  refine ⟨hasCommonArgument_matrixComplexNormalFormGame_of_eq A α, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hpf, ?_, ?_, ?_, hdf, ?_, ?_, ?_⟩
  · rintro ⟨-, hαeq⟩; have h1 := hαeq 1; simp [α] at h1; linarith [Real.pi_pos]
  · rw [isPureComplexNashEquilibrium_iff]
    exact ⟨he₀_pure, he₀_pure, fun z hz w hw ↦ by rw [hp00]; exact ⟨hrow_le z hz.1, hcol_ge w hw.1⟩⟩
  · rw [isPureComplexNashEquilibrium_iff]; rintro ⟨-, -, h⟩
    have := (h e₀ he₀_pure e₀ he₀_pure).1; linarith
  · rw [isComplexNashEquilibrium_iff]
    exact ⟨he₀_mix, he₀_mix, fun z hz w hw ↦ by rw [hp00]; exact ⟨hrow_le z hz, hcol_ge w hw⟩⟩
  · rw [isComplexNashEquilibrium_iff]; rintro ⟨-, -, h⟩
    have := (h e₀ he₀_mix e₀ he₀_mix).1; linarith
  · exact ⟨he₀_mix, fun w hw ↦ by rw [hlow]; exact hcol_ge w hw⟩
  · rintro ⟨-, h⟩; have := h e₀ he₀_mix; linarith
  · exact ⟨he₀_mix, fun z hz ↦ by rw [hupp]; exact hrow_le z hz⟩
  · rintro ⟨-, h⟩; have := h e₁ he₁_mix; linarith
  · rintro ⟨-, hdual⟩
    have h0 := hdual e₀ he₀_cone
    rw [realInner_apply, Fin.sum_univ_two] at h0; simp [e₀] at h0; linarith
  · exact ⟨hpf, fun z'' hz'' ↦ by
      simpa [hobj_half] using realInner_le_of_isPrimalConicFeasible_of_isDualConicFeasible hz'' hdf⟩
  · rintro ⟨-, hmin⟩; have := hmin ((1 / 2 : ℝ) • e₀) hpf; linarith
  · rintro ⟨-, hdual⟩
    have h0 := hdual e₀ he₀_cone
    rw [realInner_apply, Fin.sum_univ_two] at h0; simp [A, e₀] at h0
  · exact ⟨hdf, fun w'' hw'' ↦ by
      simpa [hobj_half] using realInner_le_of_isPrimalConicFeasible_of_isDualConicFeasible hpf hw''⟩
  · rintro ⟨-, hmax⟩
    have := hmax ((1 / 2 : ℝ) • e₀) hdf; rw [realInner_zero_right, hobj_half] at this; linarith

end ComplexGame

end GameTheory
