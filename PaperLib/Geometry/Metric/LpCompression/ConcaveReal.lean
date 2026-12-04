module

public import PaperLib.Geometry.Metric.LpCompression.TreeGraded

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries

/-!
# Real-Valued Concave $(C_p)$ Compression Profiles and Degeneracy of $\mathbb{N}$-Valued Profiles

This module develops real-valued nonnegative discrete concave compression profiles
$f : \mathbb{N} \to \mathbb{R}$ (`Metric.IsConcaveNonneg`), Hume's real-valued $(C_q)$ summability
criterion (`Metric.SatisfiesCpConditionReal`), and concave $\ell^p$ compression
(`Metric.HasConcaveRealLpCompression`), together with:

1. **Degeneracy of $\mathbb{N}$-valued concave $(C_q)$ profiles**:
   - `Metric.IsConcaveNat.eventually_const_of_satisfiesCpCondition` and
     `Metric.IsConcaveNat.bddAbove_of_satisfiesCpCondition`: every $\mathbb{N}$-valued discrete
     concave function $f : \mathbb{N} \to \mathbb{N}$ satisfying $(C_q)$ ($q \ge 1$) is eventually
     constant and uniformly bounded.
   - `Metric.hasConcaveLpCompression_of_isConcaveNat_of_satisfiesCpCondition`: consequently,
     $\mathbb{N}$-valued `HasConcaveLpCompression` holds trivially via the constant zero map on
     every pseudometric space.
2. **Real-valued concave calculus and Cauchy condensation**:
   - `Metric.IsConcaveNonneg.diff_anti`, `monotone`, `add_le`, `le_two_mul`, `mul_le`, and
     `summable_dyadic_of_satisfiesCpConditionReal`.
   - `Metric.IsQuasiIsometricEmbedding.hasConcaveRealLpCompression`,
     `Metric.HasConcaveRealLpCompression.pi`,
     `Metric.HasConcaveRealLpCompression.hasLpCompressionWith_rpow`.
3. **Nontrivial real-valued concave $(C_q)$ embeddings**:
   - `SimpleGraph.IsTree.hasConcaveRealLpCompression`: multi-scale dyadic trapezoid embedding for
     every countable simplicial tree.
   - `Metric.AdmitsTreeProductEmbedding.hasConcaveRealLpCompression`: countable tree-product
     spaces.
   - `Metric.TreeGluedSpace.hasConcaveRealLpCompression_of_uniform`: Hume's permanence on
     countable-index rooted tree-glued spaces.
4. **Unbounded power profiles $n \mapsto n^\alpha$ ($\alpha \in (0, 1)$)**:
   - `Metric.isConcaveNonneg_rpow` and `Metric.satisfiesCpConditionReal_rpow`: $f(n) = n^\alpha$
     is unbounded, nonnegative, discrete concave, and satisfies $(C_q)$ for every $q \ge 1$ and
     $\alpha \in (0, 1)$.
   - `Metric.not_const_zero_concaveReal_rpow`: the constant zero map fails the lower bound of
     `HasConcaveRealLpCompression` for $f(n) = n^\alpha$ on any unbounded pseudometric space.
   - `Metric.lpCompressionExponent_eq_one_of_forall_hasConcaveRealLpCompression`: deducing
     $\alpha_q^*(X) = 1$ directly from real-valued concave $(C_q)$ compression.

## Main declarations

- `Metric.IsConcaveNonneg`, `Metric.SatisfiesCpConditionReal`,
  `Metric.HasConcaveRealLpCompression`
- `Metric.IsConcaveNat.eventually_const_of_satisfiesCpCondition`,
  `Metric.IsConcaveNat.bddAbove_of_satisfiesCpCondition`,
  `Metric.hasConcaveLpCompression_of_isConcaveNat_of_satisfiesCpCondition`
- `Metric.IsConcaveNonneg.diff_anti`, `Metric.IsConcaveNonneg.monotone`,
  `Metric.IsConcaveNonneg.add_le`, `Metric.IsConcaveNonneg.le_two_mul`,
  `Metric.IsConcaveNonneg.mul_le`,
  `Metric.IsConcaveNonneg.summable_dyadic_of_satisfiesCpConditionReal`
- `Metric.IsQuasiIsometricEmbedding.hasConcaveRealLpCompression`,
  `Metric.HasConcaveRealLpCompression.pi`,
  `SimpleGraph.IsTree.hasConcaveRealLpCompression`,
  `Metric.AdmitsTreeProductEmbedding.hasConcaveRealLpCompression`,
  `Metric.TreeGluedSpace.hasConcaveRealLpCompression_of_uniform`
- `Metric.isConcaveNonneg_rpow`, `Metric.satisfiesCpConditionReal_rpow`,
  `Metric.not_const_zero_concaveReal_rpow`,
  `Metric.lpCompressionExponent_eq_one_of_forall_hasConcaveRealLpCompression`
-/

open scoped ENNReal

namespace Metric

/-! ### 1. Degeneracy of $\mathbb{N}$-Valued Discrete Concave $(C_q)$ Profiles -/

section NatDegeneracy

/-- Every $\mathbb{N}$-valued discrete concave function $f : \mathbb{N} \to \mathbb{N}$ satisfying
condition $(C_q)$ for some $q \ge 1$ is eventually constant: if every forward difference were at
least $1$ then $f(n) \ge n$ would violate $(C_q)$ via the harmonic series, while a nonpositive
forward difference forces monotonicity to stabilize. -/
public theorem IsConcaveNat.eventually_const_of_satisfiesCpCondition {q : ℝ} (hq : 1 ≤ q)
    {f : ℕ → ℕ} (hf : IsConcaveNat f) (hCp : SatisfiesCpCondition q f) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → f m = f N := by
  by_cases hgrow : ∀ n : ℕ, f n < f (n + 1)
  · exfalso
    have hge : ∀ n : ℕ, n ≤ f n := fun n ↦ by
      induction n with
      | zero => exact Nat.zero_le _
      | succ k ih => have := hgrow k; omega
    have hdom : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤
        (1 / ((n : ℝ) + 1)) * ((f (n + 1) : ℝ) / ((n : ℝ) + 1)) ^ q := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : (1 : ℝ) ≤ (f (n + 1) : ℝ) / ((n : ℝ) + 1) :=
        (one_le_div hpos).mpr (by exact_mod_cast hge (n + 1))
      have hr : (1 : ℝ) ≤ ((f (n + 1) : ℝ) / ((n : ℝ) + 1)) ^ q :=
        Real.one_le_rpow h1 (zero_le_one.trans hq)
      simpa only [one_div, mul_one] using mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hpos.le)
    have hharm : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom hCp
    exact Real.not_summable_natCast_inv <|
      (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hharm)
  · push Not at hgrow
    obtain ⟨N, hN⟩ := hgrow
    refine ⟨N, fun m hm ↦ ?_⟩
    have hconst : ∀ k : ℕ, f (N + k) = f N := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hf.diff_anti (Nat.le_add_right N k)
        have hmono : f (N + k) ≤ f (N + k + 1) := hf.monotone (Nat.le_succ (N + k))
        have heq : N + (k + 1) = N + k + 1 := (Nat.add_assoc N k 1).symm
        rw [heq]; omega
    have hdecomp : N + (m - N) = m := Nat.add_sub_of_le hm
    rw [← hdecomp, hconst (m - N)]

/-- Every $\mathbb{N}$-valued discrete concave function satisfying $(C_q)$ ($q \ge 1$) is uniformly
bounded. -/
public theorem IsConcaveNat.bddAbove_of_satisfiesCpCondition {q : ℝ} (hq : 1 ≤ q)
    {f : ℕ → ℕ} (hf : IsConcaveNat f) (hCp : SatisfiesCpCondition q f) :
    ∃ B : ℕ, ∀ n : ℕ, f n ≤ B := by
  obtain ⟨N, hN⟩ := hf.eventually_const_of_satisfiesCpCondition hq hCp
  refine ⟨f N, fun n ↦ ?_⟩
  rcases le_total n N with hle | hge
  · exact hf.monotone hle
  · exact (hN n hge).le

/-- Degeneracy of $\mathbb{N}$-valued concave compression: for every pseudometric space $X$,
every real $q \ge 1$, and every $\mathbb{N}$-valued discrete concave $f : \mathbb{N} \to \mathbb{N}$
satisfying $(C_q)$, `HasConcaveLpCompression (ENNReal.ofReal q) f X` holds trivially via the
constant zero map. -/
public theorem hasConcaveLpCompression_of_isConcaveNat_of_satisfiesCpCondition
    (X : Type*) [PseudoMetricSpace X] {q : ℝ} (hq : 1 ≤ q)
    {f : ℕ → ℕ} (hf : IsConcaveNat f) (hCp : SatisfiesCpCondition q f) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) := TreeGluedSpace.fact_one_le_ofReal hq
    HasConcaveLpCompression (ENNReal.ofReal q) f X := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := TreeGluedSpace.fact_one_le_ofReal hq
  obtain ⟨B, hB⟩ := hf.bddAbove_of_satisfiesCpCondition hq hCp
  refine ⟨fun _ ↦ 0, 1, (B : ℝ), zero_lt_one, Nat.cast_nonneg B, fun x y ↦ ?_⟩
  rw [dist_self, inv_one, one_mul, one_mul]
  have hfB : (f ⌊dist x y⌋₊ : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (hB _)
  exact ⟨by linarith, by linarith [dist_nonneg (x := x) (y := y), Nat.cast_nonneg (α := ℝ) B]⟩

end NatDegeneracy

/-! ### 2. Real-Valued Nonnegative Concave $(C_q)$ Compression Definitions & API -/

section RealDefinitions

/-- A nonnegative discrete real-valued function $f : \mathbb{N} \to \mathbb{R}$ is concave if
$f(n) \ge 0$ for all $n$ and $f(n + 1) - f(n) \le f(n) - f(n - 1)$ for all $n \ge 1$. -/
@[expose] public def IsConcaveNonneg (f : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ f n) ∧ ∀ n : ℕ, 1 ≤ n → f (n + 1) - f n ≤ f n - f (n - 1)

/-- Hume's summability condition $(C_q)$ for a real-valued profile $f : \mathbb{N} \to \mathbb{R}$:
$\sum_{n \ge 1} \frac{1}{n} \left(\frac{f(n)}{n}\right)^q < \infty$, indexed from $n = 0$ via
$n + 1$ to avoid division by zero. -/
@[expose] public def SatisfiesCpConditionReal (q : ℝ) (f : ℕ → ℝ) : Prop :=
  Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (f (n + 1) / ((n : ℝ) + 1)) ^ q)

/-- A pseudometric space $X$ admits $\ell^p$ compression with real-valued profile
$f : \mathbb{N} \to \mathbb{R}$ if there exist $\varphi : X \to \ell^p(\mathbb{N}, \mathbb{R})$
and constants $L > 0$, $C \ge 0$ such that
$L^{-1} f(\lfloor \mathrm{dist}(x, y) \rfloor) - C \le \mathrm{dist}(\varphi(x), \varphi(y)) \le
L \mathrm{dist}(x, y) + C$ for all $x, y \in X$. -/
@[expose] public def HasConcaveRealLpCompression (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℕ → ℝ)
    (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ (φ : X → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 0 < L ∧ 0 ≤ C ∧
    ∀ x y : X, L⁻¹ * f ⌊dist x y⌋₊ - C ≤ dist (φ x) (φ y) ∧
      dist (φ x) (φ y) ≤ L * dist x y + C

/-- Definitional unfolding of `Metric.IsConcaveNonneg`. -/
public theorem isConcaveNonneg_def (f : ℕ → ℝ) :
    IsConcaveNonneg f =
      ((∀ n : ℕ, 0 ≤ f n) ∧ ∀ n : ℕ, 1 ≤ n → f (n + 1) - f n ≤ f n - f (n - 1)) := rfl

/-- Logical characterization of `Metric.IsConcaveNonneg`. -/
public theorem isConcaveNonneg_iff (f : ℕ → ℝ) :
    IsConcaveNonneg f ↔
      (∀ n : ℕ, 0 ≤ f n) ∧ ∀ n : ℕ, 1 ≤ n → f (n + 1) - f n ≤ f n - f (n - 1) := Iff.rfl

/-- Definitional unfolding of `Metric.SatisfiesCpConditionReal`. -/
public theorem satisfiesCpConditionReal_def (q : ℝ) (f : ℕ → ℝ) :
    SatisfiesCpConditionReal q f =
      Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (f (n + 1) / ((n : ℝ) + 1)) ^ q) := rfl

/-- Logical characterization of `Metric.SatisfiesCpConditionReal`. -/
public theorem satisfiesCpConditionReal_iff (q : ℝ) (f : ℕ → ℝ) :
    SatisfiesCpConditionReal q f ↔
      Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (f (n + 1) / ((n : ℝ) + 1)) ^ q) := Iff.rfl

/-- Definitional unfolding of `Metric.HasConcaveRealLpCompression`. -/
public theorem hasConcaveRealLpCompression_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℕ → ℝ) (X : Type*)
    [PseudoMetricSpace X] :
    HasConcaveRealLpCompression p f X =
      ∃ (φ : X → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 0 < L ∧ 0 ≤ C ∧
        ∀ x y : X, L⁻¹ * f ⌊dist x y⌋₊ - C ≤ dist (φ x) (φ y) ∧
          dist (φ x) (φ y) ≤ L * dist x y + C := rfl

/-- Logical characterization of `Metric.HasConcaveRealLpCompression`. -/
public theorem hasConcaveRealLpCompression_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℕ → ℝ) (X : Type*)
    [PseudoMetricSpace X] :
    HasConcaveRealLpCompression p f X ↔
      ∃ (φ : X → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 0 < L ∧ 0 ≤ C ∧
        ∀ x y : X, L⁻¹ * f ⌊dist x y⌋₊ - C ≤ dist (φ x) (φ y) ∧
          dist (φ x) (φ y) ≤ L * dist x y + C := Iff.rfl

end RealDefinitions

/-! ### 3. Real-Valued Concave Calculus, Cauchy Condensation, QI & Product Stability -/

section RealConcaveCalculus

/-- Nonnegativity of values of `IsConcaveNonneg f`. -/
public theorem IsConcaveNonneg.nonneg {f : ℕ → ℝ} (hf : IsConcaveNonneg f) (n : ℕ) : 0 ≤ f n :=
  hf.1 n

/-- Forward differences of a real-valued concave function are antitone. -/
public theorem IsConcaveNonneg.diff_anti {f : ℕ → ℝ} (hf : IsConcaveNonneg f) {n m : ℕ}
    (hnm : n ≤ m) : f (m + 1) - f m ≤ f (n + 1) - f n := by
  induction m with
  | zero => have hn : n = 0 := Nat.le_zero.mp hnm; subst hn; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · exact le_rfl
    · have hih := ih (Nat.le_of_lt_succ hlt)
      have hstep := hf.2 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      simp only [Nat.add_sub_cancel] at hstep
      linarith

/-- Every nonnegative discrete concave function $f : \mathbb{N} \to \mathbb{R}$ is monotone
nondecreasing. -/
public theorem IsConcaveNonneg.monotone {f : ℕ → ℝ} (hf : IsConcaveNonneg f) : Monotone f := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  by_contra hlt
  push Not at hlt
  set δ : ℝ := f n - f (n + 1)
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hdrop : ∀ k : ℕ, f (n + k) + (k : ℝ) * δ ≤ f n := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hdiff := hf.diff_anti (Nat.le_add_right n k)
      have heq : n + (k + 1) = n + k + 1 := (Nat.add_assoc n k 1).symm
      rw [heq, Nat.cast_add, Nat.cast_one]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (f n / δ)
  have hmul : f n < (k : ℝ) * δ := by
    have := mul_lt_mul_of_pos_right hk hδ
    rwa [div_mul_cancel₀ _ hδ.ne'] at this
  linarith [hdrop k, hf.nonneg (n + k)]

/-- Subadditivity of nonnegative real-valued concave functions: $f(a + b) \le f(a) + f(b)$. -/
public theorem IsConcaveNonneg.add_le {f : ℕ → ℝ} (hf : IsConcaveNonneg f) (a b : ℕ) :
    f (a + b) ≤ f a + f b := by
  induction b with
  | zero => simp [hf.nonneg 0]
  | succ k ih =>
    have hstep := hf.diff_anti (Nat.le_add_left k a)
    have h1 : f (a + (k + 1)) = f (a + k + 1) := by rw [Nat.add_assoc]
    rw [h1]
    linarith

/-- Doubling bound for nonnegative real-valued concave functions: $f(2 m) \le 2 f(m)$. -/
public theorem IsConcaveNonneg.le_two_mul {f : ℕ → ℝ} (hf : IsConcaveNonneg f) (m : ℕ) :
    f (2 * m) ≤ 2 * f m := by
  simpa only [two_mul] using hf.add_le m m

/-- Scaling bound for nonnegative real-valued concave functions: $f(k \cdot m) \le k \cdot f(m)$
for all $k \ge 1$ and $m \in \mathbb{N}$. -/
public theorem IsConcaveNonneg.mul_le {f : ℕ → ℝ} (hf : IsConcaveNonneg f) {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) : f (k * m) ≤ (k : ℝ) * f m := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hih := ih (Nat.pos_of_ne_zero hk0)
      have hadd := hf.add_le (k * m) m
      rw [Nat.add_mul, one_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith

/-- Cauchy condensation for real-valued nonnegative concave $(C_q)$ functions ($q \ge 1$):
$\sum_{k \ge 0} (f(2^k) / 2^k)^q < \infty$. -/
public theorem IsConcaveNonneg.summable_dyadic_of_satisfiesCpConditionReal {q : ℝ} (hq : 1 ≤ q)
    {f : ℕ → ℝ} (hf : IsConcaveNonneg f) (hCp : SatisfiesCpConditionReal q f) :
    Summable (fun k : ℕ ↦ (f (2 ^ k) / (2 ^ k : ℝ)) ^ q) := by
  let a : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) * (f (n + 1) / ((n : ℝ) + 1)) ^ q
  have hq_nonneg : 0 ≤ q := zero_le_one.trans hq
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    dsimp only [a]; have := hf.nonneg (n + 1); positivity
  have hblock : ∀ k : ℕ,
      ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ q)) * (f (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ)) ^ q ≤
        ∑ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), a n := by
    intro k
    have hpow_pos : (0 : ℝ) < (2 ^ (k + 1) : ℝ) := by positivity
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hcard : (Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)).card = 2 ^ k := by
      rw [Nat.card_Ico]
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    have hterm : ∀ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
        (1 / (2 ^ (k + 1) : ℝ)) * ((1 / 2 : ℝ) ^ q) *
            (f (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ)) ^ q ≤ a n := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn1_lo : 2 ^ k ≤ n + 1 := by omega
      have hn1_hi : n + 1 ≤ 2 ^ (k + 1) := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        omega
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn1_hiR : (n : ℝ) + 1 ≤ (2 ^ (k + 1) : ℝ) := by exact_mod_cast hn1_hi
      have hf_le : f (2 ^ (k + 1)) ≤ 2 * f (n + 1) := by
        have h1 : f (2 ^ (k + 1)) ≤ 2 * f (2 ^ k) := by
          rw [pow_succ']; exact hf.le_two_mul (2 ^ k)
        have h2 : f (2 ^ k) ≤ f (n + 1) := hf.monotone hn1_lo
        linarith
      have hfrac : (1 / 2 : ℝ) * (f (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ)) ≤
          f (n + 1) / ((n : ℝ) + 1) := by
        have hdiv1 : (1 / 2 : ℝ) * (f (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ)) ≤
            f (n + 1) / (2 ^ (k + 1) : ℝ) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have : (1 / 2 : ℝ) * f (2 ^ (k + 1)) ≤ f (n + 1) := by linarith
          exact (mul_assoc _ _ _).symm.le.trans
            (mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hpow_pos.le))
        exact hdiv1.trans (div_le_div_of_nonneg_left (hf.nonneg (n + 1)) hn1_pos hn1_hiR)
      have hrpow : ((1 / 2 : ℝ) ^ q) * (f (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ)) ^ q ≤
          (f (n + 1) / ((n : ℝ) + 1)) ^ q := by
        have := hf.nonneg (2 ^ (k + 1))
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hfrac hq_nonneg
      have hinv : (1 / (2 ^ (k + 1) : ℝ)) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le hn1_pos hn1_hiR
      have := hf.nonneg (2 ^ (k + 1))
      calc (1 / (2 ^ (k + 1) : ℝ)) * ((1 / 2 : ℝ) ^ q) *
              (f (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ)) ^ q
          = (1 / (2 ^ (k + 1) : ℝ)) *
              (((1 / 2 : ℝ) ^ q) * (f (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ)) ^ q) := by ring
        _ ≤ (1 / ((n : ℝ) + 1)) * (f (n + 1) / ((n : ℝ) + 1)) ^ q :=
            mul_le_mul hinv hrpow (by positivity) (by positivity)
    have hsum_const := Finset.sum_le_sum hterm
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_const
    have hcoef : ((2 ^ k : ℕ) : ℝ) * ((1 / (2 ^ (k + 1) : ℝ)) * ((1 / 2 : ℝ) ^ q) *
        (f (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ)) ^ q) =
        ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ q)) * (f (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ)) ^ q := by
      push_cast
      rw [pow_succ']
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    rwa [hcoef] at hsum_const
  let c : ℝ := (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ q)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hshift_summable :
      Summable (fun k : ℕ ↦ c * (f (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ)) ^ q) := by
    refine summable_of_sum_le (fun k ↦ by have := hf.nonneg (2 ^ (k + 1)); positivity)
      (c := ∑' n, a n) fun s ↦ ?_
    have hdisj : Set.PairwiseDisjoint (s : Set ℕ)
        (fun k ↦ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro n hni hnj
      rw [Finset.mem_Ico] at hni hnj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hlt; omega
      · have hle : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hgt; omega
    calc ∑ k ∈ s, c * (f (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ)) ^ q
        ≤ ∑ k ∈ s, ∑ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), a n :=
          Finset.sum_le_sum fun k _ ↦ hblock k
      _ = ∑ n ∈ s.biUnion (fun k ↦ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)), a n :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑' n, a n := hCp.sum_le_tsum _ (fun n _ ↦ ha_nn n)
  have hshift' : Summable (fun k : ℕ ↦ (f (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ)) ^ q) := by
    simpa only [inv_mul_cancel_left₀ hc_pos.ne'] using hshift_summable.mul_left c⁻¹
  exact (summable_nat_add_iff 1).mp hshift'

/-- Pullback of `Metric.HasConcaveRealLpCompression` along any quasi-isometric embedding for a
real-valued nonnegative discrete concave profile $f : \mathbb{N} \to \mathbb{R}$. -/
public theorem IsQuasiIsometricEmbedding.hasConcaveRealLpCompression {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {L₀ C₀ : ℝ} {g : X → Y}
    (hg : IsQuasiIsometricEmbedding L₀ C₀ g) {f : ℕ → ℝ} (hf : IsConcaveNonneg f)
    (hY : HasConcaveRealLpCompression p f Y) : HasConcaveRealLpCompression p f X := by
  obtain ⟨φ, L, C, hL, hC, hdist⟩ := hY
  have hL₀ : 1 ≤ L₀ := hg.one_le
  have hL₀pos : 0 < L₀ := hg.pos
  have hC₀ : 0 ≤ C₀ := hg.nonneg
  let k : ℕ := ⌈2 * L₀⌉₊
  have hk_ge : 2 * L₀ ≤ (k : ℝ) := Nat.le_ceil (2 * L₀)
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let B : ℕ := ⌈2 * L₀ * C₀ + 2 * L₀⌉₊
  let L' : ℝ := max (L * L₀) (L * (k : ℝ))
  let C' : ℝ := max (L * C₀ + C) (C + L'⁻¹ * f B)
  have hL'pos : 0 < L' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC'nn : 0 ≤ C' := le_trans (by positivity) (le_max_left _ _)
  refine ⟨φ ∘ g, L', C', hL'pos, hC'nn, fun x y ↦ ?_⟩
  simp only [Function.comp_apply]
  obtain ⟨hloY, hhiY⟩ := hdist (g x) (g y)
  have hg_lo := hg.le_dist x y
  have hg_hi := hg.dist_le x y
  refine ⟨?_, ?_⟩
  · by_cases hsmall : dist x y ≤ 2 * L₀ * C₀ + 2 * L₀
    · have hfl : ⌊dist x y⌋₊ ≤ B := Nat.floor_le_of_le (hsmall.trans (Nat.le_ceil _))
      have hf_le : f ⌊dist x y⌋₊ ≤ f B := hf.monotone hfl
      have hmul : L'⁻¹ * f ⌊dist x y⌋₊ ≤ L'⁻¹ * f B :=
        mul_le_mul_of_nonneg_left hf_le (inv_nonneg.mpr hL'pos.le)
      have hC'ge : C + L'⁻¹ * f B ≤ C' := le_max_right _ _
      linarith [dist_nonneg (x := φ (g x)) (y := φ (g y))]
    · have hbig : 2 * L₀ * C₀ + 2 * L₀ < dist x y := lt_of_not_ge hsmall
      have hstrict : (2 * L₀)⁻¹ * dist x y + 1 < dist (g x) (g y) := by
        have hpos2 : 0 < 2 * L₀ := by positivity
        have h1 : C₀ + 1 < (2 * L₀)⁻¹ * dist x y := by
          rw [inv_mul_eq_div, lt_div_iff₀ hpos2]; linarith
        have heq : L₀⁻¹ * dist x y - (2 * L₀)⁻¹ * dist x y = (2 * L₀)⁻¹ * dist x y := by
          have : L₀ ≠ 0 := hL₀pos.ne'; field_simp; ring
        linarith
      have hfl_ge : (2 * L₀)⁻¹ * dist x y < (⌊dist (g x) (g y)⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (dist (g x) (g y))]
      have hnat_le : ⌊dist x y⌋₊ ≤ k * ⌊dist (g x) (g y)⌋₊ := by
        have hreal : (⌊dist x y⌋₊ : ℝ) ≤ (k : ℝ) * (⌊dist (g x) (g y)⌋₊ : ℝ) := by
          have hfl_le : (⌊dist x y⌋₊ : ℝ) ≤ dist x y := Nat.floor_le dist_nonneg
          have hmul : dist x y ≤ (2 * L₀) * (⌊dist (g x) (g y)⌋₊ : ℝ) := by
            have hpos2 : 0 < 2 * L₀ := by positivity
            have := mul_le_mul_of_nonneg_left hfl_ge.le hpos2.le
            rwa [mul_inv_cancel_left₀ hpos2.ne'] at this
          exact hfl_le.trans (hmul.trans (mul_le_mul_of_nonneg_right hk_ge (Nat.cast_nonneg _)))
        exact_mod_cast hreal
      have hf_mul : f ⌊dist x y⌋₊ ≤ (k : ℝ) * f ⌊dist (g x) (g y)⌋₊ :=
        (hf.monotone hnat_le).trans (hf.mul_le hk1 _)
      have hL'ge : L * (k : ℝ) ≤ L' := le_max_right _ _
      have hinv_le : L'⁻¹ ≤ L⁻¹ * (k : ℝ)⁻¹ := by
        rw [← mul_inv]; exact inv_anti₀ (by positivity) hL'ge
      have hmul : L'⁻¹ * f ⌊dist x y⌋₊ ≤ L⁻¹ * f ⌊dist (g x) (g y)⌋₊ := by
        calc L'⁻¹ * f ⌊dist x y⌋₊
            ≤ (L⁻¹ * (k : ℝ)⁻¹) * ((k : ℝ) * f ⌊dist (g x) (g y)⌋₊) :=
              mul_le_mul hinv_le hf_mul (hf.nonneg _) (by positivity)
          _ = L⁻¹ * f ⌊dist (g x) (g y)⌋₊ := by
              rw [mul_assoc, inv_mul_cancel_left₀ hk_pos.ne']
      have hC_le : C ≤ C' :=
        (le_add_of_nonneg_left (mul_nonneg hL.le hC₀)).trans (le_max_left _ _)
      linarith
  · have hmul : L * dist (g x) (g y) ≤ L * (L₀ * dist x y + C₀) :=
      mul_le_mul_of_nonneg_left hg_hi hL.le
    have hL'ge : L * L₀ ≤ L' := le_max_left _ _
    have hC'ge : L * C₀ + C ≤ C' := le_max_left _ _
    have hmul2 : L * L₀ * dist x y ≤ L' * dist x y :=
      mul_le_mul_of_nonneg_right hL'ge dist_nonneg
    linarith

/-- Finite-indexed $\ell^\infty$ product permanence for `Metric.HasConcaveRealLpCompression`. -/
public theorem HasConcaveRealLpCompression.pi {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hX : ∀ i, HasConcaveRealLpCompression p f (X i)) :
    HasConcaveRealLpCompression p f (∀ i, X i) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine ⟨fun _ ↦ 0, 1, f 0, zero_lt_one, hf 0, fun x y ↦ ?_⟩
    have hxy : x = y := funext fun i ↦ isEmptyElim i; subst hxy
    simp [Nat.floor_zero, hf 0]
  · obtain ⟨F, L, C, hL, hC, hdist⟩ := exists_pi_profile_embedding (p := p)
      (ρ := fun t ↦ f ⌊t⌋₊) (fun _ _ ↦ hf _) hX
    exact ⟨F, L, C, zero_lt_one.trans_le hL, hC, hdist⟩

end RealConcaveCalculus

/-! ### 4. Real-Valued Concave $(C_q)$ Compression for Trees, Products, and Tree-Glued Spaces -/

section TreeAndTreeGlued

universe u

/-- Real-valued concave $\ell^q$ compression for every countable simplicial tree under Hume's
condition $(C_q)$ ($q \ge 1$). -/
public theorem _root_.SimpleGraph.IsTree.hasConcaveRealLpCompression {V : Type u} [Countable V]
    {T : SimpleGraph V} (hT : T.IsTree) {q : ℝ} (hq : 1 ≤ q) {f : ℕ → ℝ}
    (hf : IsConcaveNonneg f) (hCp : SatisfiesCpConditionReal q f) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) := TreeGluedSpace.fact_one_le_ofReal hq
    @HasConcaveRealLpCompression (ENNReal.ofReal q) _ f V
      hT.connected.metricSpace.toPseudoMetricSpace := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := TreeGluedSpace.fact_one_le_ofReal hq
  let _ : PseudoMetricSpace V := hT.connected.metricSpace.toPseudoMetricSpace
  obtain ⟨v₀⟩ := hT.connected.nonempty
  let w : ℕ → ℝ := fun k ↦ f (2 ^ k) / (2 ^ k : ℝ)
  have hw : ∀ k : ℕ, 0 ≤ w k := fun k ↦ by
    dsimp only [w]; have := hf.nonneg (2 ^ k); positivity
  have hw_sum : Summable (fun k : ℕ ↦ (w k) ^ q) :=
    hf.summable_dyadic_of_satisfiesCpConditionReal hq hCp
  obtain ⟨φ, hlip, _, hdyad⟩ :=
    hT.exists_weighted_trapezoid_lp v₀ hq hw hw_sum (c₀ := f 1) (hf.nonneg 1)
  let L₀ : ℝ := (2 * (f 1) ^ q + 3 * ∑' k : ℕ, (w k) ^ q) ^ (1 / q)
  let L : ℝ := max (max L₀ 1) 16
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨φ, L, f 8, hL_pos, hf.nonneg 8, fun x y ↦ ?_⟩
  have hdist_eq : _root_.Dist.dist x y = (T.dist x y : ℝ) :=
    SimpleGraph.Connected.metricSpace_dist_eq hT.connected x y
  have hfloor : ⌊_root_.Dist.dist x y⌋₊ = T.dist x y := by rw [hdist_eq, Nat.floor_natCast]
  refine ⟨?_, ?_⟩
  · rw [hfloor]
    by_cases hsmall : T.dist x y < 8
    · have hf_le : f (T.dist x y) ≤ f 8 := hf.monotone hsmall.le
      have hinv_le : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (le_max_right _ _))
      have hmul : L⁻¹ * f (T.dist x y) ≤ f 8 :=
        (mul_le_mul_of_nonneg_right hinv_le (hf.nonneg _)).trans
          (by simpa only [one_mul] using hf_le)
      linarith [_root_.dist_nonneg (x := φ x) (y := φ y)]
    · have hbig : 8 ≤ T.dist x y := Nat.le_of_not_lt hsmall
      let m : ℕ := T.dist x y / 8
      have hm_pos : 1 ≤ m := Nat.div_pos hbig (by omega)
      let k : ℕ := Nat.log 2 m
      have h2k_le : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hm_lt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) m
      have h8_le : 8 * 2 ^ k ≤ T.dist x y := by
        have := Nat.mul_le_mul_left 8 h2k_le; have := Nat.mul_div_le (T.dist x y) 8; omega
      have hd_le : T.dist x y ≤ 16 * 2 ^ k := by
        have := Nat.lt_mul_div_succ (T.dist x y) (by omega : 0 < 8)
        have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        omega
      have hf_bound : f (T.dist x y) ≤ 16 * f (2 ^ k) := by
        have h1 := (hf.monotone hd_le).trans (hf.mul_le (by omega : 1 ≤ 16) (2 ^ k))
        norm_num at h1 ⊢; exact h1
      have hdyad_k : w k * (2 ^ k : ℝ) ≤ _root_.Dist.dist (φ x) (φ y) := hdyad x y k h8_le
      have hwk_eq : w k * (2 ^ k : ℝ) = f (2 ^ k) := div_mul_cancel₀ _ (by positivity)
      rw [hwk_eq] at hdyad_k
      have hinv_le : L⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_max_right _ _)
      have hstep : L⁻¹ * f (T.dist x y) ≤ f (2 ^ k) := by
        calc L⁻¹ * f (T.dist x y)
            ≤ (16 : ℝ)⁻¹ * (16 * f (2 ^ k)) :=
              mul_le_mul hinv_le hf_bound (hf.nonneg _) (by positivity)
          _ = f (2 ^ k) := by ring
      linarith [hf.nonneg 8]
  · rw [hdist_eq]
    have hL₀_le : L₀ ≤ L := (le_max_left L₀ 1).trans (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_right hL₀_le (Nat.cast_nonneg (α := ℝ) (T.dist x y))
    linarith [hlip x y, hf.nonneg 8]

/-- Every countable pseudometric space admitting a finite metric-tree-product embedding admits
real-valued concave $\ell^q$ compression for every real $q \ge 1$ and every nonnegative discrete
concave $f : \mathbb{N} \to \mathbb{R}$ satisfying Hume's condition $(C_q)$. -/
public theorem AdmitsTreeProductEmbedding.hasConcaveRealLpCompression {m : ℕ} {X : Type u}
    [PseudoMetricSpace X] [Countable X] (h : AdmitsTreeProductEmbedding.{u} m X)
    {q : ℝ} (hq : 1 ≤ q) {f : ℕ → ℝ} (hf : IsConcaveNonneg f)
    (hCp : SatisfiesCpConditionReal q f) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) := TreeGluedSpace.fact_one_le_ofReal hq
    HasConcaveRealLpCompression (ENNReal.ofReal q) f X := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := TreeGluedSpace.fact_one_le_ofReal hq
  by_cases hne : Nonempty X
  · obtain ⟨V, hV_count, G, hG, L, C, ψ, hψ⟩ := h.exists_qi_pi_simplicialTree
    let _ : ∀ j : Fin m, MetricSpace (V j) := fun j ↦ (hG j).connected.metricSpace
    have hpi : HasConcaveRealLpCompression (ENNReal.ofReal q) f (∀ j : Fin m, V j) :=
      HasConcaveRealLpCompression.pi hf.nonneg fun j ↦ (hG j).hasConcaveRealLpCompression hq hf hCp
    exact hψ.hasConcaveRealLpCompression hf hpi
  · exact ⟨fun x ↦ absurd ⟨x⟩ hne, 1, 0, zero_lt_one, le_rfl, fun x ↦ absurd ⟨x⟩ hne⟩

/-- Hume's real-valued concave $(C_q)$ compression permanence on countable-index rooted tree-glued
spaces with uniform positive edge-length lower bound. -/
public theorem TreeGluedSpace.hasConcaveRealLpCompression_of_uniform {I : Type u}
    (D : TreeGluing I) [Countable I] {δ q L C : ℝ} (hδ : 0 < δ)
    (hedge : ∀ i, i ≠ D.tree.root → δ ≤ D.edgeLen i)
    (hq : 1 ≤ q) {f : ℕ → ℝ} (hf : IsConcaveNonneg f) (hCp : SatisfiesCpConditionReal q f)
    (hL : 0 < L) (hC : 0 ≤ C)
    (hX : let _ := TreeGluedSpace.fact_one_le_ofReal hq
      ∀ i : I, ∃ φ : D.X i → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal q),
        ∀ x y : D.X i, L⁻¹ * f ⌊dist x y⌋₊ - C ≤ dist (φ x) (φ y) ∧
          dist (φ x) (φ y) ≤ L * dist x y + C) :
    let _ := TreeGluedSpace.fact_one_le_ofReal hq
    HasConcaveRealLpCompression (ENNReal.ofReal q) f (TreeGluedSpace D) := by
  classical
  let _ := TreeGluedSpace.fact_one_le_ofReal hq
  obtain ⟨V, _, G, hG, ψ, hψ⟩ := TreeGluedSpace.exists_radialTree_tree D
  let _ : MetricSpace V := hG.connected.metricSpace
  obtain ⟨φT, L₁, C₁, hL₁, hC₁, hφT⟩ :=
    hψ.hasConcaveRealLpCompression hf (hG.hasConcaveRealLpCompression hq hf hCp)
  choose φ hφ using hX
  have hρ_half : ∀ t : ℝ, 0 ≤ t → f ⌊t⌋₊ ≤ 2 * f ⌊t / 2⌋₊ + f 1 := fun t ht ↦ by
    have hfl_le : ⌊t⌋₊ ≤ 2 * ⌊t / 2⌋₊ + 1 := Nat.le_of_lt_succ (Nat.cast_lt (α := ℝ).mp (by
      push_cast; linarith [Nat.lt_floor_add_one (t / 2), Nat.floor_le ht]))
    exact (hf.monotone hfl_le).trans
      ((hf.add_le _ 1).trans (add_le_add_left (hf.le_two_mul _) _))
  obtain ⟨Φ, L', C', hL', hC', hdist⟩ := TreeGluedSpace.exists_assembled_profile D
    (p := ENNReal.ofReal q) hδ hedge hL₁ hC₁ hL hC (ρ := fun t ↦ f ⌊t⌋₊)
    (fun _ hab ↦ hf.monotone (Nat.floor_mono hab))
    (fun _ _ ↦ hf.nonneg _) (M := 2) (B := f 1) (by norm_num) (hf.nonneg 1) hρ_half φT hφT φ hφ
  exact ⟨Φ, L', C', zero_lt_one.trans_le hL', hC', hdist⟩

end TreeAndTreeGlued

/-! ### 5. Unbounded Power Profiles $n \mapsto n^\alpha$ ($\alpha \in (0, 1)$) & Non-Degeneracy -/

section UnboundedPowerProfiles

/-- Every sublinear power profile $n \mapsto (n : \mathbb{R})^\alpha$ ($\alpha \in (0, 1)$) is
nonnegative and discrete concave (`Metric.IsConcaveNonneg`). -/
public theorem isConcaveNonneg_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsConcaveNonneg (fun n : ℕ ↦ (n : ℝ) ^ α) := by
  refine ⟨fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) α, fun n hn ↦ ?_⟩
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ α) :=
    Real.concaveOn_rpow hα0.le hα1.le
  have hmid := hconc.2 (x := ((n - 1 : ℕ) : ℝ)) (y := ((n + 1 : ℕ) : ℝ))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have havg : (1 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) = (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]; ring
  simp only [smul_eq_mul, havg] at hmid
  linarith

/-- Every power profile $n \mapsto (n : \mathbb{R})^\alpha$ ($\alpha < 1$) satisfies Hume's
real-valued $(C_q)$ summability condition for every $q \ge 1$. -/
public theorem satisfiesCpConditionReal_rpow {q α : ℝ} (hq : 1 ≤ q) (hα1 : α < 1) :
    SatisfiesCpConditionReal q (fun n : ℕ ↦ (n : ℝ) ^ α) := by
  rw [satisfiesCpConditionReal_iff]
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hexp : 1 < 1 + (1 - α) * q := by nlinarith
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (1 + (1 - α) * q))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hexp
  have hshift : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (1 + (1 - α) * q))⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
  refine hshift.congr fun n ↦ ?_
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hcast, one_div, Real.rpow_add hx, Real.rpow_one, mul_inv]
  congr 1
  have hdiv : ((n : ℝ) + 1) ^ α / ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (α - 1) :=
    (Real.rpow_sub_one hx.ne' α).symm
  rw [hdiv, ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
  congr 1; ring

/-- Real-valued concave $\ell^p$ compression with profile $n \mapsto n^\alpha$ ($\alpha \in (0, 1)$)
implies polynomial compression `Metric.HasLpCompressionWith p α X`. -/
public theorem HasConcaveRealLpCompression.hasLpCompressionWith_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [PseudoMetricSpace X] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h : HasConcaveRealLpCompression p (fun n : ℕ ↦ (n : ℝ) ^ α) X) :
    HasLpCompressionWith p α X := by
  obtain ⟨φ, L, C, hL, hC, hdist⟩ := h
  refine ⟨hα0.le, φ, L, C + L⁻¹, hL, by positivity, fun x y ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hdist x y
  refine ⟨?_, by linarith [inv_nonneg.mpr hL.le]⟩
  have hfl : dist x y ≤ (⌊dist x y⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one (dist x y)).le
  have hsub : (dist x y) ^ α ≤ (⌊dist x y⌋₊ : ℝ) ^ α + 1 := by
    calc (dist x y) ^ α
        ≤ ((⌊dist x y⌋₊ : ℝ) + 1) ^ α := Real.rpow_le_rpow dist_nonneg hfl hα0.le
      _ ≤ (⌊dist x y⌋₊ : ℝ) ^ α + (1 : ℝ) ^ α :=
          Real.rpow_add_le_add_rpow (Nat.cast_nonneg _) zero_le_one hα0.le hα1.le
      _ = (⌊dist x y⌋₊ : ℝ) ^ α + 1 := by rw [Real.one_rpow]
  have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hL.le)
  linarith

/-- Deducing $\ell^q$ compression exponent $1$ directly from real-valued concave $(C_q)$
compression: if $X$ admits real-valued concave $\ell^q$ compression for every nonnegative discrete
concave $f : \mathbb{N} \to \mathbb{R}$ satisfying $(C_q)$, then
`lpCompressionExponent (ENNReal.ofReal q) X = 1`. -/
public theorem lpCompressionExponent_eq_one_of_forall_hasConcaveRealLpCompression
    {X : Type*} [PseudoMetricSpace X] {q : ℝ} (hq : 1 ≤ q)
    (h : let _ := TreeGluedSpace.fact_one_le_ofReal hq
      ∀ {f : ℕ → ℝ}, IsConcaveNonneg f → SatisfiesCpConditionReal q f →
        HasConcaveRealLpCompression (ENNReal.ofReal q) f X) :
    let _ := TreeGluedSpace.fact_one_le_ofReal hq
    lpCompressionExponent (ENNReal.ofReal q) X = 1 := by
  let _ := TreeGluedSpace.fact_one_le_ofReal hq
  exact lpCompressionExponent_eq_one_of_forall_lt fun α hα0 hα1 ↦
    (h (isConcaveNonneg_rpow hα0 hα1)
      (satisfiesCpConditionReal_rpow hq hα1)).hasLpCompressionWith_rpow hα0 hα1

/-- Non-degeneracy for real-valued concave compression: on any unbounded pseudometric space $X$
and for any $\alpha > 0$, the constant zero map fails the lower bound of
`HasConcaveRealLpCompression p (fun n ↦ (n : ℝ) ^ α) X` for every $L > 0$ and $C \in \mathbb{R}$. -/
public theorem not_const_zero_concaveReal_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [PseudoMetricSpace X] (hunb : ¬ Bornology.IsBounded (Set.univ : Set X))
    {α L C : ℝ} (hα0 : 0 < α) (hL : 0 < L) :
    ¬ ∀ x y : X, L⁻¹ * (⌊dist x y⌋₊ : ℝ) ^ α - C ≤
        dist ((fun _ : X ↦ (0 : lp (fun _ : ℕ ↦ ℝ) p)) x)
          ((fun _ : X ↦ (0 : lp (fun _ : ℕ ↦ ℝ) p)) y) := by
  intro hall
  apply hunb
  rw [Metric.isBounded_iff]
  let R : ℝ := (max (L * C) 0 + 1) ^ (1 / α) + 1
  refine ⟨R, fun x _ y _ ↦ ?_⟩
  have hxy := hall x y
  rw [dist_self] at hxy
  have hle : (⌊dist x y⌋₊ : ℝ) ^ α ≤ L * C := by
    have h1 : L⁻¹ * (⌊dist x y⌋₊ : ℝ) ^ α ≤ C := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hL.le
    rwa [mul_inv_cancel_left₀ hL.ne'] at h2
  have hbase_le : (⌊dist x y⌋₊ : ℝ) ^ α ≤ max (L * C) 0 + 1 :=
    hle.trans ((le_max_left _ _).trans (by linarith))
  have hfl_le : (⌊dist x y⌋₊ : ℝ) ≤ (max (L * C) 0 + 1) ^ (1 / α) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) α) hbase_le
      (by positivity : 0 ≤ 1 / α)
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hα0.ne', Real.rpow_one] at hpow
    exact hpow
  linarith [Nat.lt_floor_add_one (dist x y)]

end UnboundedPowerProfiles

end Metric
