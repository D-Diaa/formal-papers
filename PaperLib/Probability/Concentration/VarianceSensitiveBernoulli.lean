module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Variance-Sensitive Bernoulli Bounded-Differences Concentration and Entropy Tail Bounds

This module develops two foundational probabilistic and information-theoretic estimates under
standard Lean axioms:

1. **Variance-sensitive bounded-differences concentration for independent Bernoulli variables**
   (Alon–Kim–Spencer 1997; Dellamonica–Rödl 2019): if `f : (ι → Bool) → ℝ` changes by at most `c`
   under any single-coordinate bit flip, and `X : ι → Ω → Bool` are independent `Bernoulli(p)`
   random variables on a probability space `(Ω, μ)`, then for `σ = √(|ι| c² p (1 - p))` and every
   `0 < α < 2 σ / c`,
   $$\mu_{\mathbb{R}}\bigl(|f(X) - \mathbb{E}[f(X)]| \ge \alpha \sigma\bigr) \le 2 e^{-\alpha^2 /
   4}.$$
   Unlike worst-case McDiarmid/Hoeffding bounds (which scale with `|ι| c²`), the variance proxy
   `σ² = |ι| c² p (1 - p)` captures the `p (1 - p)` factor for biased coins while remaining valid
   up to `α < 2 σ / c`.

2. **Quadratic binary-entropy and Hamming-ball volume bounds**: for all `y ∈ [-1/2, 1/2]`,
   `Real.binEntropy (1 / 2 - y) ≤ Real.log 2 - 2 * y ^ 2` (so in base-`2` bits,
   `h₂(1 / 2 - y) ≤ 1 - (2 / log 2) y² ≤ 1 - 2 y²`), and for `2 * s ≤ m` with `0 < m`,
   $$\sum_{j=0}^{s} \binom{m}{j} \le \exp\bigl(m \cdot H_e(s / m)\bigr)
     = 2^{m \cdot h_2(s / m)}.$$

## Main definitions

* `PaperLib.ProbabilityTheory.VarianceSensitiveBernoulli.HasFlipBoundedDiff`: single-coordinate
  bit-flip bounded differences on `(ι → Bool) → ℝ`.
* `PaperLib.ProbabilityTheory.VarianceSensitiveBernoulli.bernoulliProdWeight`,
  `PaperLib.ProbabilityTheory.VarianceSensitiveBernoulli.bernoulliProdExpect`: product
  `Bernoulli(p)` mass and expectation on `ι → Bool`.
* `PaperLib.ProbabilityTheory.VarianceSensitiveBernoulli.binEntropyBits`: binary Shannon entropy
  in base-`2` bits `Real.binEntropy p / Real.log 2`.

## Main results

* `PaperLib.ProbabilityTheory.VarianceSensitiveBernoulli.bernoulliProdExpect_exp_le`: centered MGF
  bound `𝔼[exp(t (f - 𝔼 f))] ≤ exp(|ι| t² c² p (1 - p))` for `|t| c ≤ 1`.
* `PaperLib.ProbabilityTheory.VarianceSensitiveBernoulli.bernoulliProd_abs_sub_ge_le`:
  product-measure two-sided tail bound `2 exp(-α² / 4)` for `0 < α < 2 σ / c`.
* `measureReal_abs_sub_integral_ge_le_of_bernoulli`: general probability-space two-sided tail bound
  for independent `Bernoulli(p)` coordinates (in
  `PaperLib.ProbabilityTheory.VarianceSensitiveBernoulli`).
* `PaperLib.ProbabilityTheory.VarianceSensitiveBernoulli.binEntropy_half_sub_le`,
  `PaperLib.ProbabilityTheory.VarianceSensitiveBernoulli.binEntropyBits_half_sub_le`: quadratic
  upper bounds on natural and base-`2` binary entropy around `1 / 2`.
* `PaperLib.ProbabilityTheory.VarianceSensitiveBernoulli.sum_choose_le_two_pow_one_sub_two_sq`:
  quadratic base-`2` exponential upper bound on truncated binomial sums around `1 / 2`.

## References

* N. Alon, J.-H. Kim, J. Spencer, *Nearly perfect matchings in regular simple hypergraphs*,
  Israel Journal of Mathematics **100** (1997), 171–187, `doi:10.1007/BF02773639`, `MR1469109`.
* D. Dellamonica Jr., V. Rödl, *Packing paths in Steiner triple systems*,
  SIAM Journal on Discrete Mathematics **33** (2019), no. 3, 1669–1690, `MR4002718`.
* T. M. Cover, J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience, 2006,
  `ISBN 978-0-471-24195-9`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Finset

namespace PaperLib

namespace ProbabilityTheory

namespace VarianceSensitiveBernoulli

/-! ### Quadratic upper bound on the exponential function -/

private lemma exp_le_one_add_add_sq {u : ℝ} (hu : u ≤ 1) : Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := Real.exp_le_one_add_add_sq_div_of_le hu zero_le_one (by norm_num : (1 : ℝ) < 3)
  norm_num at h
  have hsq : 0 ≤ u ^ 2 := sq_nonneg u
  linarith

/-! ### Single-coordinate and product `Bernoulli(p)` MGF bounds -/

/-- A function `f : (ι → Bool) → ℝ` has *flip-bounded differences* with constant `c` if flipping
any single coordinate `i` changes `f` by at most `c`. -/
@[expose]
def HasFlipBoundedDiff {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ℝ) (c : ℝ) : Prop :=
  ∀ (x : ι → Bool) (i : ι), |f x - f (Function.update x i (!x i))| ≤ c

/-- Negating a function preserves `HasFlipBoundedDiff`. -/
theorem HasFlipBoundedDiff.neg {ι : Type*} [DecidableEq ι] {f : (ι → Bool) → ℝ} {c : ℝ}
    (hf : HasFlipBoundedDiff f c) : HasFlipBoundedDiff (fun x ↦ -f x) c := fun x i ↦ by
  simpa only [neg_sub_neg, abs_sub_comm] using hf x i

/-- Equivalence between bit-flip bounded differences and general single-coordinate `Function.update`
bounded differences when `0 ≤ c`. -/
theorem hasFlipBoundedDiff_iff_forall_update {ι : Type*} [DecidableEq ι] {f : (ι → Bool) → ℝ}
    {c : ℝ} (hc : 0 ≤ c) :
    HasFlipBoundedDiff f c ↔ ∀ (x : ι → Bool) (i : ι) (b : Bool),
      |f (Function.update x i b) - f x| ≤ c := by
  constructor
  · intro hf x i b
    by_cases hb : b = x i
    · subst hb
      simpa only [Function.update_eq_self, sub_self, abs_zero] using hc
    · have hnot : b = !x i := by
        cases b <;> cases hxi : x i <;> simp_all
      rw [hnot, abs_sub_comm]
      exact hf x i
  · intro hf x i
    rw [abs_sub_comm]
    exact hf x i (!x i)

/-- The product `Bernoulli(p)` probability mass of a Boolean configuration `x : ι → Bool`. -/
@[expose]
noncomputable def bernoulliProdWeight {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i then p else 1 - p

/-- The expectation of `f : (ι → Bool) → ℝ` under the product `Bernoulli(p)` law. -/
@[expose]
noncomputable def bernoulliProdExpect {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, bernoulliProdWeight p x * f x

/-- Product `Bernoulli(p)` weights are nonnegative for `p ∈ [0, 1]`. -/
theorem bernoulliProdWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (x : ι → Bool) : 0 ≤ bernoulliProdWeight p x := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs
  · exact hp₀
  · linarith

/-- Product `Bernoulli(p)` weights sum to `1` over `ι → Bool`. -/
@[simp]
theorem sum_bernoulliProdWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ x : ι → Bool, bernoulliProdWeight p x = 1 := by
  unfold bernoulliProdWeight
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) ↦ if b then p else 1 - p)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  simp

/-- Expectation of a constant under `bernoulliProdExpect` equals the constant. -/
@[simp]
theorem bernoulliProdExpect_const {ι : Type*} [Fintype ι] [DecidableEq ι] (p a : ℝ) :
    bernoulliProdExpect p (fun _ : ι → Bool ↦ a) = a := by
  rw [bernoulliProdExpect, ← Finset.sum_mul, sum_bernoulliProdWeight, one_mul]

private theorem bernoulliProdExpect_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p c : ℝ) (f : (ι → Bool) → ℝ) :
    bernoulliProdExpect p (fun x ↦ c * f x) = c * bernoulliProdExpect p f := by
  unfold bernoulliProdExpect
  simp_rw [mul_left_comm _ c, ← Finset.mul_sum]

/-- Linearity of `bernoulliProdExpect` over addition. -/
theorem bernoulliProdExpect_add {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (f g : (ι → Bool) → ℝ) :
    bernoulliProdExpect p (fun x ↦ f x + g x) =
      bernoulliProdExpect p f + bernoulliProdExpect p g := by
  simp only [bernoulliProdExpect, mul_add, Finset.sum_add_distrib]

/-- Linearity of `bernoulliProdExpect` over subtraction. -/
theorem bernoulliProdExpect_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (f g : (ι → Bool) → ℝ) :
    bernoulliProdExpect p (fun x ↦ f x - g x) =
      bernoulliProdExpect p f - bernoulliProdExpect p g := by
  simp only [bernoulliProdExpect, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `bernoulliProdExpect` over finite sums. -/
theorem bernoulliProdExpect_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (s : Finset α)
    (f : α → (ι → Bool) → ℝ) :
    bernoulliProdExpect p (fun x ↦ ∑ a ∈ s, f a x) =
      ∑ a ∈ s, bernoulliProdExpect p (f a) := by
  unfold bernoulliProdExpect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Monotonicity of `bernoulliProdExpect` for `p ∈ [0, 1]`. -/
theorem bernoulliProdExpect_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {f g : (ι → Bool) → ℝ} (hfg : ∀ x, f x ≤ g x) :
    bernoulliProdExpect p f ≤ bernoulliProdExpect p g :=
  Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (hfg x) (bernoulliProdWeight_nonneg hp₀ hp₁ x)

/-- Expectation of a `{0, 1}`-valued event indicator equals the total `bernoulliProdWeight` of the
event. -/
theorem bernoulliProdExpect_ite_one_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (P : (ι → Bool) → Prop) [DecidablePred P] :
    bernoulliProdExpect p (fun x ↦ if P x then (1 : ℝ) else 0) =
      ∑ x : ι → Bool with P x, bernoulliProdWeight p x := by
  unfold bernoulliProdExpect
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hP : P x <;> simp [hP]

/-- Product-expectation factorization `𝔼_p[∏ i, g i (x i)] = ∏ i, (p g_i(1) + (1 - p) g_i(0))`
under the independent `Bernoulli(p)` product law. -/
theorem bernoulliProdExpect_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (g : ι → Bool → ℝ) :
    bernoulliProdExpect p (fun x : ι → Bool ↦ ∏ i : ι, g i (x i)) =
      ∏ i : ι, (p * g i true + (1 - p) * g i false) := by
  unfold bernoulliProdExpect bernoulliProdWeight
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) ↦ (if b then p else 1 - p) * g i b)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp

/-- Markov's inequality for `bernoulliProdExpect`: if `f ≥ 0` everywhere and `B ≤ f x` for all
`x ∈ s` (`p ∈ [0, 1]`), then `B * ∑ x ∈ s, bernoulliProdWeight p x ≤ bernoulliProdExpect p f`. -/
theorem mul_sum_bernoulliProdWeight_le_expect {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (s : Finset (ι → Bool)) {B : ℝ} (hB : ∀ x ∈ s, B ≤ f x) :
    B * (∑ x ∈ s, bernoulliProdWeight p x) ≤ bernoulliProdExpect p f := by
  rw [Finset.mul_sum]
  unfold bernoulliProdExpect
  refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun x _ _ ↦
      mul_nonneg (bernoulliProdWeight_nonneg hp₀ hp₁ x) (hf x))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hB x hx) (bernoulliProdWeight_nonneg hp₀ hp₁ x)

/-- Conditioning `bernoulliProdExpect` on a single coordinate `i : ι`. -/
theorem bernoulliProdExpect_split {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (i : ι)
    (H : (ι → Bool) → ℝ) :
    bernoulliProdExpect p H =
      p * bernoulliProdExpect p (fun x ↦ H (Function.update x i true)) +
        (1 - p) * bernoulliProdExpect p (fun x ↦ H (Function.update x i false)) := by
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    Function.Involutive.toPerm (fun x ↦ Function.update x i (!x i)) fun x ↦ by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  have hflip_apply (y : ι → Bool) : flip y = Function.update y i (!y i) :=
    congr_fun (Function.Involutive.coe_toPerm _) y
  let Q : (ι → Bool) → ℝ :=
    fun x ↦ p * H (Function.update x i true) + (1 - p) * H (Function.update x i false)
  have hQ_flip (x : ι → Bool) : Q (flip x) = Q x := by
    dsimp only [Q]
    rw [hflip_apply, Function.update_idem, Function.update_idem]
  have hpair (x : ι → Bool) :
      bernoulliProdWeight p x * H x + bernoulliProdWeight p (flip x) * H (flip x) =
        bernoulliProdWeight p x * Q x + bernoulliProdWeight p (flip x) * Q (flip x) := by
    let P : ℝ := ∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p
    have hw_x : bernoulliProdWeight p x = (if x i then p else 1 - p) * P := by
      unfold bernoulliProdWeight
      exact (Finset.mul_prod_erase Finset.univ (fun j ↦ if x j then p else 1 - p)
        (Finset.mem_univ i)).symm
    have hw_flip : bernoulliProdWeight p (flip x) = (if !x i then p else 1 - p) * P := by
      unfold bernoulliProdWeight
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hflip_apply,
        Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hQ_flip x, hw_x, hw_flip]
    cases hxi : x i
    · have hxt : flip x = Function.update x i true := by
        rw [hflip_apply, hxi]; rfl
      have hxf : Function.update x i false = x := by
        ext j; by_cases hj : j = i <;> [ (subst hj; simp [hxi]); simp [hj] ]
      dsimp only [Q]
      rw [hxt, hxf]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      ring
    · have hxf : flip x = Function.update x i false := by
        rw [hflip_apply, hxi]; rfl
      have hxt : Function.update x i true = x := by
        ext j; by_cases hj : j = i <;> [ (subst hj; simp [hxi]); simp [hj] ]
      dsimp only [Q]
      rw [hxf, hxt]
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      ring
  have hsum_pair :
      (∑ x : ι → Bool, bernoulliProdWeight p x * H x) +
          ∑ x : ι → Bool, bernoulliProdWeight p (flip x) * H (flip x) =
        (∑ x : ι → Bool, bernoulliProdWeight p x * Q x) +
          ∑ x : ι → Bool, bernoulliProdWeight p (flip x) * Q (flip x) := by
    simp only [← Finset.sum_add_distrib, hpair]
  rw [Equiv.sum_comp flip (fun x ↦ bernoulliProdWeight p x * H x),
    Equiv.sum_comp flip (fun x ↦ bernoulliProdWeight p x * Q x)] at hsum_pair
  have heq : bernoulliProdExpect p H = bernoulliProdExpect p Q := by
    unfold bernoulliProdExpect
    linarith
  rw [heq]
  dsimp only [Q]
  rw [bernoulliProdExpect_add, bernoulliProdExpect_const_mul, bernoulliProdExpect_const_mul]

/-- Under `bernoulliProdExpect p`, the indicator that all coordinates in `T` are `true` has
expectation `p ^ #T`. -/
theorem bernoulliProdExpect_all_true {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (T : Finset ι) :
    bernoulliProdExpect p (fun x ↦ if ∀ i ∈ T, x i = true then (1 : ℝ) else 0) = p ^ #T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [bernoulliProdExpect_split p i]
    have htrue :
        (fun x : ι → Bool ↦ if ∀ j ∈ insert i T, Function.update x i true j = true then (1 : ℝ)
          else 0) =
        (fun x : ι → Bool ↦ if ∀ j ∈ T, x j = true then (1 : ℝ) else 0) := by
      ext x
      refine if_ctx_congr ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
      · have hne : j ≠ i := fun hji ↦ hi (hji ▸ hj)
        simpa [hne] using h j (Finset.mem_insert_of_mem hj)
      · rcases Finset.mem_insert.mp hj with rfl | hjT
        · simp
        · have hne : j ≠ i := fun hji ↦ hi (hji ▸ hjT)
          simpa [hne] using h j hjT
    have hfalse :
        (fun x : ι → Bool ↦ if ∀ j ∈ insert i T, Function.update x i false j = true then (1 : ℝ)
          else 0) =
        (fun _ : ι → Bool ↦ 0) := by
      ext x; simp
    rw [htrue, hfalse, ih, bernoulliProdExpect_const, mul_zero, add_zero,
      Finset.card_insert_of_notMem hi, pow_succ']

/-- Under `bernoulliProdExpect p`, the indicator that all coordinates in `T` are `false` has
expectation `(1 - p) ^ #T`. -/
theorem bernoulliProdExpect_all_false {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (T : Finset ι) :
    bernoulliProdExpect p (fun x ↦ if ∀ i ∈ T, x i = false then (1 : ℝ) else 0) =
      (1 - p) ^ #T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [bernoulliProdExpect_split p i]
    have htrue :
        (fun x : ι → Bool ↦ if ∀ j ∈ insert i T, Function.update x i true j = false then (1 : ℝ)
          else 0) =
        (fun _ : ι → Bool ↦ 0) := by
      ext x; simp
    have hfalse :
        (fun x : ι → Bool ↦ if ∀ j ∈ insert i T, Function.update x i false j = false then (1 : ℝ)
          else 0) =
        (fun x : ι → Bool ↦ if ∀ j ∈ T, x j = false then (1 : ℝ) else 0) := by
      ext x
      refine if_ctx_congr ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
      · have hne : j ≠ i := fun hji ↦ hi (hji ▸ hj)
        simpa [hne] using h j (Finset.mem_insert_of_mem hj)
      · rcases Finset.mem_insert.mp hj with rfl | hjT
        · simp
        · have hne : j ≠ i := fun hji ↦ hi (hji ▸ hjT)
          simpa [hne] using h j hjT
    rw [htrue, hfalse, ih, bernoulliProdExpect_const, mul_zero, zero_add,
      Finset.card_insert_of_notMem hi, pow_succ']

/-- Single-coordinate variance-sensitive Bernoulli MGF bound: if `|g true - g false| ≤ c`,
`p ∈ [0, 1]`, `0 ≤ c`, and `|t| * c ≤ 1`, then for `μ = p * g true + (1 - p) * g false`,
`p * exp(t (g true - μ)) + (1 - p) * exp(t (g false - μ)) ≤ exp(t² c² p (1 - p))`. -/
theorem bernoulli_mgf_step {p c t : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hc : 0 ≤ c)
    (ht : |t| * c ≤ 1) {g : Bool → ℝ} (hg : |g true - g false| ≤ c) :
    let μ := p * g true + (1 - p) * g false
    p * Real.exp (t * (g true - μ)) + (1 - p) * Real.exp (t * (g false - μ)) ≤
      Real.exp (t ^ 2 * c ^ 2 * p * (1 - p)) := by
  intro μ
  set d : ℝ := g true - g false
  have hd_abs : |d| ≤ c := hg
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hgt : g true - μ = (1 - p) * d := by dsimp only [μ, d]; ring
  have hgf : g false - μ = -p * d := by dsimp only [μ, d]; ring
  have hut : t * (g true - μ) ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [hgt, abs_mul, abs_mul, abs_of_nonneg h1p]
    calc |t| * ((1 - p) * |d|) ≤ |t| * (1 * c) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hd_abs (abs_nonneg d) zero_le_one)
            (abs_nonneg t)
      _ = |t| * c := by ring
      _ ≤ 1 := ht
  have huf : t * (g false - μ) ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [hgf, abs_mul, abs_mul, abs_neg, abs_of_nonneg hp₀]
    calc |t| * (p * |d|) ≤ |t| * (1 * c) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hp₁ hd_abs (abs_nonneg d) zero_le_one)
            (abs_nonneg t)
      _ = |t| * c := by ring
      _ ≤ 1 := ht
  have hexp_t := exp_le_one_add_add_sq hut
  have hexp_f := exp_le_one_add_add_sq huf
  have hd_sq : d ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs d, ← sq_abs c]
    exact pow_le_pow_left₀ (abs_nonneg d) (by rwa [abs_of_nonneg hc]) 2
  calc p * Real.exp (t * (g true - μ)) + (1 - p) * Real.exp (t * (g false - μ))
      ≤ p * (1 + t * (g true - μ) + (t * (g true - μ)) ^ 2) +
          (1 - p) * (1 + t * (g false - μ) + (t * (g false - μ)) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hexp_t hp₀) (mul_le_mul_of_nonneg_left hexp_f h1p)
    _ = 1 + t ^ 2 * p * (1 - p) * d ^ 2 := by rw [hgt, hgf]; ring
    _ ≤ 1 + t ^ 2 * p * (1 - p) * c ^ 2 := by
        have hcoeff : 0 ≤ t ^ 2 * p * (1 - p) := by positivity
        linarith [mul_le_mul_of_nonneg_left hd_sq hcoeff]
    _ = t ^ 2 * c ^ 2 * p * (1 - p) + 1 := by ring
    _ ≤ Real.exp (t ^ 2 * c ^ 2 * p * (1 - p)) := Real.add_one_le_exp _

private theorem bernoulliProdExpect_exp_piecewise_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p c t : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hc : 0 ≤ c) (ht : |t| * c ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : HasFlipBoundedDiff f c) (s : Finset ι) (x₀ : ι → Bool) :
    bernoulliProdExpect p (fun y ↦ Real.exp (t * (f (s.piecewise y x₀) -
      bernoulliProdExpect p (fun z ↦ f (s.piecewise z x₀))))) ≤
        Real.exp ((s.card : ℝ) * t ^ 2 * c ^ 2 * p * (1 - p)) := by
  induction s using Finset.induction_on generalizing x₀ with
  | empty =>
    simp
  | @insert i s hi ih =>
    have hpw (y : ι → Bool) (b : Bool) :
        (insert i s).piecewise (Function.update y i b) x₀ =
          s.piecewise y (Function.update x₀ i b) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [hi]
      · by_cases hjs : j ∈ s <;> simp [Finset.piecewise, hji, hjs]
    let g : Bool → ℝ := fun b ↦
      bernoulliProdExpect p (fun z ↦ f (s.piecewise z (Function.update x₀ i b)))
    have hmean : bernoulliProdExpect p (fun z ↦ f ((insert i s).piecewise z x₀)) =
        p * g true + (1 - p) * g false := by
      rw [bernoulliProdExpect_split p i]
      simp only [hpw, g]
    have hg_diff : |g true - g false| ≤ c := by
      have hsub : g true - g false =
          ∑ z : ι → Bool, bernoulliProdWeight p z *
            (f (s.piecewise z (Function.update x₀ i true)) -
              f (s.piecewise z (Function.update x₀ i false))) := by
        simp only [g, bernoulliProdExpect, ← Finset.sum_sub_distrib, mul_sub]
      rw [hsub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ z : ι → Bool, |bernoulliProdWeight p z *
              (f (s.piecewise z (Function.update x₀ i true)) -
                f (s.piecewise z (Function.update x₀ i false)))|
          ≤ ∑ z : ι → Bool, bernoulliProdWeight p z * c := by
            refine Finset.sum_le_sum fun z _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (bernoulliProdWeight_nonneg hp₀ hp₁ z)]
            refine mul_le_mul_of_nonneg_left ?_ (bernoulliProdWeight_nonneg hp₀ hp₁ z)
            have hflip : s.piecewise z (Function.update x₀ i false) =
                Function.update (s.piecewise z (Function.update x₀ i true)) i
                  (!(s.piecewise z (Function.update x₀ i true) i)) := by
              ext j
              by_cases hji : j = i
              · subst hji; simp [hi]
              · by_cases hjs : j ∈ s <;> simp [Finset.piecewise, hji, hjs]
            rw [hflip]
            exact hf _ i
        _ = c := by rw [← Finset.sum_mul, sum_bernoulliProdWeight, one_mul]
    rw [hmean, bernoulliProdExpect_split p i]
    simp only [hpw]
    have hbranch (b : Bool) :
        bernoulliProdExpect p (fun y ↦ Real.exp (t *
          (f (s.piecewise y (Function.update x₀ i b)) - (p * g true + (1 - p) * g false)))) ≤
          Real.exp (t * (g b - (p * g true + (1 - p) * g false))) *
            Real.exp ((s.card : ℝ) * t ^ 2 * c ^ 2 * p * (1 - p)) := by
      have hfactor :
          bernoulliProdExpect p (fun y ↦ Real.exp (t *
            (f (s.piecewise y (Function.update x₀ i b)) - (p * g true + (1 - p) * g false)))) =
          Real.exp (t * (g b - (p * g true + (1 - p) * g false))) *
            bernoulliProdExpect p (fun y ↦ Real.exp (t *
              (f (s.piecewise y (Function.update x₀ i b)) - g b))) := by
        unfold bernoulliProdExpect
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left (ih (Function.update x₀ i b)) (Real.exp_pos _).le
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
    calc p * bernoulliProdExpect p (fun y ↦ Real.exp (t *
            (f (s.piecewise y (Function.update x₀ i true)) -
              (p * g true + (1 - p) * g false)))) +
          (1 - p) * bernoulliProdExpect p (fun y ↦ Real.exp (t *
            (f (s.piecewise y (Function.update x₀ i false)) -
              (p * g true + (1 - p) * g false))))
        ≤ p * (Real.exp (t * (g true - (p * g true + (1 - p) * g false))) *
              Real.exp ((s.card : ℝ) * t ^ 2 * c ^ 2 * p * (1 - p))) +
            (1 - p) * (Real.exp (t * (g false - (p * g true + (1 - p) * g false))) *
              Real.exp ((s.card : ℝ) * t ^ 2 * c ^ 2 * p * (1 - p))) :=
          add_le_add (mul_le_mul_of_nonneg_left (hbranch true) hp₀)
            (mul_le_mul_of_nonneg_left (hbranch false) h1p)
      _ = (p * Real.exp (t * (g true - (p * g true + (1 - p) * g false))) +
            (1 - p) * Real.exp (t * (g false - (p * g true + (1 - p) * g false)))) *
              Real.exp ((s.card : ℝ) * t ^ 2 * c ^ 2 * p * (1 - p)) := by ring
      _ ≤ Real.exp (t ^ 2 * c ^ 2 * p * (1 - p)) *
            Real.exp ((s.card : ℝ) * t ^ 2 * c ^ 2 * p * (1 - p)) :=
          mul_le_mul_of_nonneg_right (bernoulli_mgf_step hp₀ hp₁ hc ht hg_diff) (Real.exp_pos _).le
      _ = Real.exp (((insert i s).card : ℝ) * t ^ 2 * c ^ 2 * p * (1 - p)) := by
          rw [← Real.exp_add, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
          ring_nf

/-- **Centered MGF bound for `Bernoulli(p)` bounded-differences functions**: if `f` has single-flip
bounded differences `c` on `ι → Bool`, `p ∈ [0, 1]`, `0 ≤ c`, and `|t| * c ≤ 1`, then
`𝔼[exp(t (f - 𝔼 f))] ≤ exp(|ι| t² c² p (1 - p))`. -/
theorem bernoulliProdExpect_exp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p c t : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hc : 0 ≤ c) (ht : |t| * c ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : HasFlipBoundedDiff f c) :
    bernoulliProdExpect p (fun x ↦ Real.exp (t * (f x - bernoulliProdExpect p f))) ≤
      Real.exp ((Fintype.card ι : ℝ) * t ^ 2 * c ^ 2 * p * (1 - p)) := by
  simpa only [Finset.piecewise_univ, Finset.card_univ] using
    bernoulliProdExpect_exp_piecewise_le hp₀ hp₁ hc ht hf Finset.univ (fun _ ↦ false)

/-- **Upper-tail variance-sensitive `Bernoulli(p)` bounded-differences inequality** on the product
space `ι → Bool`: for `c > 0`, `p ∈ [0, 1]`, `σ = √(|ι| c² p (1 - p))`, and `0 < α < 2 σ / c`,
the product `Bernoulli(p)` mass of `{x | 𝔼 f + α σ ≤ f x}` is at most `exp(-α² / 4)`. -/
theorem bernoulliProd_ge_mean_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p c α : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hc : 0 < c)
    {f : (ι → Bool) → ℝ} (hf : HasFlipBoundedDiff f c)
    (hα₀ : 0 < α)
    (hα₁ : α < 2 * Real.sqrt ((Fintype.card ι : ℝ) * c ^ 2 * p * (1 - p)) / c) :
    ∑ x : ι → Bool with
        bernoulliProdExpect p f +
          α * Real.sqrt ((Fintype.card ι : ℝ) * c ^ 2 * p * (1 - p)) ≤ f x,
      bernoulliProdWeight p x ≤ Real.exp (-α ^ 2 / 4) := by
  classical
  set σ : ℝ := Real.sqrt ((Fintype.card ι : ℝ) * c ^ 2 * p * (1 - p))
  have hσ_sq_nonneg : 0 ≤ (Fintype.card ι : ℝ) * c ^ 2 * p * (1 - p) := by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
    positivity
  have hσ_sq : σ ^ 2 = (Fintype.card ι : ℝ) * c ^ 2 * p * (1 - p) :=
    Real.sq_sqrt hσ_sq_nonneg
  have hσ_pos : 0 < σ := by
    have hdiv_pos : 0 < 2 * σ / c := hα₀.trans hα₁
    have h2σ : 0 < 2 * σ := (div_pos_iff_of_pos_right hc).mp hdiv_pos
    linarith
  set t : ℝ := α / (2 * σ)
  have ht_pos : 0 < t := div_pos hα₀ (by positivity)
  have htc : |t| * c ≤ 1 := by
    rw [abs_of_pos ht_pos]
    have hαc : α * c < 2 * σ := (lt_div_iff₀ hc).mp hα₁
    calc α / (2 * σ) * c = α * c / (2 * σ) := by ring
      _ ≤ 2 * σ / (2 * σ) := div_le_div_of_nonneg_right hαc.le (by positivity)
      _ = 1 := div_self (by positivity)
  have hmgf := bernoulliProdExpect_exp_le hp₀ hp₁ hc.le htc hf
  have hmarkov :
      Real.exp (t * (α * σ)) *
        (∑ x : ι → Bool with bernoulliProdExpect p f + α * σ ≤ f x, bernoulliProdWeight p x) ≤
      bernoulliProdExpect p (fun x ↦ Real.exp (t * (f x - bernoulliProdExpect p f))) := by
    rw [Finset.mul_sum]
    change _ ≤
      ∑ x : ι → Bool, bernoulliProdWeight p x * Real.exp (t * (f x - bernoulliProdExpect p f))
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : ι → Bool ↦ bernoulliProdExpect p f + α * σ ≤ f x)]
    refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun x _ ↦
      mul_nonneg (bernoulliProdWeight_nonneg hp₀ hp₁ x) (Real.exp_pos _).le)
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx
    rw [mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (bernoulliProdWeight_nonneg hp₀ hp₁ x)
    exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) ht_pos.le
  have hcomb := hmarkov.trans hmgf
  have ht_lhs : t * (α * σ) = α ^ 2 / 2 := by
    dsimp only [t]
    field_simp [hσ_pos.ne']
  have ht_rhs : (Fintype.card ι : ℝ) * t ^ 2 * c ^ 2 * p * (1 - p) = α ^ 2 / 4 := by
    calc (Fintype.card ι : ℝ) * t ^ 2 * c ^ 2 * p * (1 - p)
        = t ^ 2 * ((Fintype.card ι : ℝ) * c ^ 2 * p * (1 - p)) := by ring
      _ = t ^ 2 * σ ^ 2 := by rw [hσ_sq]
      _ = α ^ 2 / 4 := by
          dsimp only [t]
          field_simp [hσ_pos.ne']
          ring
  rw [ht_lhs, ht_rhs] at hcomb
  calc ∑ x : ι → Bool with bernoulliProdExpect p f + α * σ ≤ f x, bernoulliProdWeight p x
      = Real.exp (-(α ^ 2 / 2)) *
          (Real.exp (α ^ 2 / 2) *
            ∑ x : ι → Bool with bernoulliProdExpect p f + α * σ ≤
              f x, bernoulliProdWeight p x) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(α ^ 2 / 2)) * Real.exp (α ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le
    _ = Real.exp (-α ^ 2 / 4) := by
          rw [← Real.exp_add]
          congr 1
          ring

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s₁ ∩ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg hf
  linarith

/-- **Two-sided variance-sensitive `Bernoulli(p)` bounded-differences inequality** on the product
space `ι → Bool` (Alon–Kim–Spencer 1997; Dellamonica–Rödl 2019): for `c > 0`, `p ∈ [0, 1]`,
`σ = √(|ι| c² p (1 - p))`, and `0 < α < 2 σ / c`,
`∑_{x : |f x - 𝔼 f| ≥ α σ} w_p(x) ≤ 2 exp(-α² / 4)`. -/
theorem bernoulliProd_abs_sub_ge_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p c α : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hc : 0 < c)
    {f : (ι → Bool) → ℝ} (hf : HasFlipBoundedDiff f c)
    (hα₀ : 0 < α)
    (hα₁ : α < 2 * Real.sqrt ((Fintype.card ι : ℝ) * c ^ 2 * p * (1 - p)) / c) :
    ∑ x : ι → Bool with
        α * Real.sqrt ((Fintype.card ι : ℝ) * c ^ 2 * p * (1 - p)) ≤
          |f x - bernoulliProdExpect p f|,
      bernoulliProdWeight p x ≤ 2 * Real.exp (-α ^ 2 / 4) := by
  classical
  set σ : ℝ := Real.sqrt ((Fintype.card ι : ℝ) * c ^ 2 * p * (1 - p))
  have hup := bernoulliProd_ge_mean_add_le hp₀ hp₁ hc hf hα₀ hα₁
  have hlow_raw := bernoulliProd_ge_mean_add_le hp₀ hp₁ hc hf.neg hα₀ hα₁
  have hneg_mean : bernoulliProdExpect p (fun x ↦ -f x) = -bernoulliProdExpect p f := by
    simp only [bernoulliProdExpect, mul_neg, Finset.sum_neg_distrib]
  rw [hneg_mean] at hlow_raw
  have hunion :
      (∑ x : ι → Bool with α * σ ≤ |f x - bernoulliProdExpect p f|, bernoulliProdWeight p x) ≤
        (∑ x : ι → Bool with bernoulliProdExpect p f + α * σ ≤ f x, bernoulliProdWeight p x) +
          (∑ x : ι → Bool with -bernoulliProdExpect p f + α * σ ≤
            -f x, bernoulliProdWeight p x) := by
    have hsub :
        Finset.univ.filter (fun x : ι → Bool ↦ α * σ ≤ |f x - bernoulliProdExpect p f|) ⊆
          Finset.univ.filter (fun x : ι → Bool ↦ bernoulliProdExpect p f + α * σ ≤ f x) ∪
            Finset.univ.filter (fun x : ι → Bool ↦ -bernoulliProdExpect p f + α * σ ≤ -f x) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
      rcases le_abs.mp hx with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
      bernoulliProdWeight_nonneg hp₀ hp₁ x).trans ?_
    exact sum_union_le_of_nonneg fun x _ ↦ bernoulliProdWeight_nonneg hp₀ hp₁ x
  linarith

/-! ### General probability-space transfer for independent `Bernoulli(p)` variables -/

private theorem measureReal_eq_bernoulliProdWeight {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → Bool} {p : ℝ}
    (h_meas : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (h_prob : ∀ i, μ.real {ω | X i ω = true} = p) (x : ι → Bool) :
    μ.real {ω | (fun i ↦ X i ω) = x} = bernoulliProdWeight p x := by
  have hevent : {ω | (fun i ↦ X i ω) = x} = ⋂ i ∈ (Finset.univ : Finset ι), {ω | X i ω = x i} := by
    ext ω
    simp [funext_iff]
  have hmeas_comap (i : ι) :
      MeasurableSet[(inferInstance : MeasurableSpace Bool).comap (X i)] {ω | X i ω = x i} :=
    ⟨{x i}, measurableSet_singleton (x i), rfl⟩
  have hprod_enn :
      μ (⋂ i ∈ (Finset.univ : Finset ι), {ω | X i ω = x i}) =
        ∏ i ∈ (Finset.univ : Finset ι), μ {ω | X i ω = x i} :=
    h_indep.meas_biInter fun i _ ↦ hmeas_comap i
  rw [measureReal_def, hevent, hprod_enn, ENNReal.toReal_prod]
  unfold bernoulliProdWeight
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def]
  cases hxi : x i
  · have hcompl : {ω | X i ω = false} = {ω | X i ω = true}ᶜ := by
      ext ω; cases X i ω <;> simp
    have hmt : MeasurableSet {ω | X i ω = true} := h_meas i (measurableSet_singleton true)
    rw [hcompl, probReal_compl_eq_one_sub hmt, h_prob i]
    simp
  · simpa using h_prob i

private theorem measureReal_mem_eq_sum_bernoulliProdWeight {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → Bool} {p : ℝ}
    (h_meas : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (h_prob : ∀ i, μ.real {ω | X i ω = true} = p) (S : Set (ι → Bool)) [DecidablePred (· ∈ S)] :
    μ.real {ω | (fun i ↦ X i ω) ∈ S} =
      ∑ x : ι → Bool with x ∈ S, bernoulliProdWeight p x := by
  have hmeas_tuple : Measurable (fun ω (i : ι) ↦ X i ω) := Measurable.of_eval h_meas
  have hdecomp : {ω | (fun i ↦ X i ω) ∈ S} =
      ⋃ x ∈ Finset.univ.filter (· ∈ S), {ω | (fun i ↦ X i ω) = x} := by
    ext ω
    simp
  have hdisj :
      (↑(Finset.univ.filter (· ∈ S)) : Set (ι → Bool)).PairwiseDisjoint
        (fun x ↦ {ω | (fun i ↦ X i ω) = x}) := by
    intro x _ y _ hxy
    refine Set.disjoint_left.mpr fun ω hx hy ↦ hxy ?_
    exact hx.symm.trans hy
  have hmeas_sing (x : ι → Bool) : MeasurableSet {ω | (fun i ↦ X i ω) = x} :=
    hmeas_tuple (measurableSet_singleton x)
  rw [hdecomp, measureReal_biUnion_finset hdisj fun x _ ↦ hmeas_sing x]
  exact Finset.sum_congr rfl fun x _ ↦ measureReal_eq_bernoulliProdWeight h_meas h_indep h_prob x

/-- The Bochner integral of `f (X ·)` for independent `Bernoulli(p)` variables `X : ι → Ω → Bool`
equals `bernoulliProdExpect p f`. -/
theorem integral_eq_bernoulliProdExpect {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → Bool} {p : ℝ}
    (h_meas : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (h_prob : ∀ i, μ.real {ω | X i ω = true} = p) (f : (ι → Bool) → ℝ) :
    (∫ ω, f (fun i ↦ X i ω) ∂μ) = bernoulliProdExpect p f := by
  classical
  have hmeas_tuple : Measurable (fun ω (i : ι) ↦ X i ω) := Measurable.of_eval h_meas
  have hmeas_sing (x : ι → Bool) : MeasurableSet {ω | (fun i ↦ X i ω) = x} :=
    hmeas_tuple (measurableSet_singleton x)
  have hpt (ω : Ω) : f (fun i ↦ X i ω) =
      ∑ x : ι → Bool, ({ω' | (fun i ↦ X i ω') = x}).indicator (fun _ ↦ f x) ω := by
    rw [Finset.sum_eq_single (fun i ↦ X i ω)]
    · simp
    · intro x _ hne
      exact Set.indicator_of_notMem (fun (h : (fun i ↦ X i ω) = x) ↦ hne h.symm) _
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  simp_rw [hpt]
  rw [integral_finsetSum _ fun x _ ↦ (integrable_const (f x)).indicator (hmeas_sing x)]
  unfold bernoulliProdExpect
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_indicator (hmeas_sing x), MeasureTheory.setIntegral_const, smul_eq_mul,
    measureReal_eq_bernoulliProdWeight h_meas h_indep h_prob x]

/-- **Variance-sensitive bounded-differences concentration for independent `Bernoulli(p)` random
variables** (Alon–Kim–Spencer 1997; Dellamonica–Rödl 2019): on any probability space `(Ω, μ)`, if
`X : ι → Ω → Bool` are mutually independent with `μ.real {ω | X i ω = true} = p`, and
`f : (ι → Bool) → ℝ` has single-coordinate bit-flip bounded differences `c > 0`, then for
`σ = √(|ι| c² p (1 - p))` and `0 < α < 2 σ / c`,
`μ.real {ω | α * σ ≤ |f (X ω) - ∫ f(X) ∂μ|} ≤ 2 * exp(-α² / 4)`. -/
theorem measureReal_abs_sub_integral_ge_le_of_bernoulli {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → Bool}
    {p c α : ℝ} (h_meas : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (h_prob : ∀ i, μ.real {ω | X i ω = true} = p) (hc : 0 < c)
    {f : (ι → Bool) → ℝ} (hf : HasFlipBoundedDiff f c) (hα₀ : 0 < α)
    (hα₁ : α < 2 * Real.sqrt ((Fintype.card ι : ℝ) * c ^ 2 * p * (1 - p)) / c) :
    μ.real {ω | α * Real.sqrt ((Fintype.card ι : ℝ) * c ^ 2 * p * (1 - p)) ≤
        |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ|} ≤
      2 * Real.exp (-α ^ 2 / 4) := by
  classical
  have hp₀ : 0 ≤ p := by
    rcases isEmpty_or_nonempty ι with hι | hne
    · rw [Fintype.card_eq_zero_iff.mpr hι] at hα₁
      simp at hα₁
      linarith
    · obtain ⟨i₀⟩ := hne
      rw [← h_prob i₀]
      exact measureReal_nonneg
  have hp₁ : p ≤ 1 := by
    rcases isEmpty_or_nonempty ι with hι | hne
    · rw [Fintype.card_eq_zero_iff.mpr hι] at hα₁
      simp at hα₁
      linarith
    · obtain ⟨i₀⟩ := hne
      rw [← h_prob i₀, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  rw [integral_eq_bernoulliProdExpect h_meas h_indep h_prob f]
  let S : Set (ι → Bool) :=
    {x | α * Real.sqrt ((Fintype.card ι : ℝ) * c ^ 2 * p * (1 - p)) ≤
      |f x - bernoulliProdExpect p f|}
  change μ.real {ω | (fun i ↦ X i ω) ∈ S} ≤ 2 * Real.exp (-α ^ 2 / 4)
  rw [measureReal_mem_eq_sum_bernoulliProdWeight h_meas h_indep h_prob S]
  exact bernoulliProd_abs_sub_ge_le hp₀ hp₁ hc hf hα₀ hα₁

/-! ### Binary-entropy quadratic upper bound and Hamming-ball binomial-sum bound -/

/-- Binary Shannon entropy in base-`2` bits: `h₂(p) = Real.binEntropy p / Real.log 2`. -/
@[expose]
noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Natural-logarithm quadratic upper bound on binary entropy around `1 / 2`: for every
`y ∈ [-1/2, 1/2]`, `Real.binEntropy (1 / 2 - y) ≤ Real.log 2 - 2 * y ^ 2`. -/
theorem binEntropy_half_sub_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    Real.binEntropy (1 / 2 - y) ≤ Real.log 2 - 2 * y ^ 2 := by
  have hwlog : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 →
      Real.binEntropy (1 / 2 - z) ≤ Real.log 2 - 2 * z ^ 2 := by
    intro z hz₀ hz₁
    let g : ℝ → ℝ := fun t ↦ Real.binEntropy (2⁻¹ - t) - (Real.log 2 - 2 * t ^ 2)
    let g' : ℝ → ℝ := fun t ↦ -(Real.log (2⁻¹ + t) - Real.log (2⁻¹ - t)) + 4 * t
    have hcont : ContinuousOn g (Set.Icc 0 (2⁻¹ : ℝ)) := by
      refine Continuous.continuousOn ?_
      unfold g
      fun_prop
    have hderiv_g : ∀ t ∈ Set.Ioo (0 : ℝ) (2⁻¹), HasDerivAt g (g' t) t := fun t ht ↦ by
      have ht0 : (2⁻¹ : ℝ) - t ≠ 0 := by linarith [ht.2]
      have ht1 : (2⁻¹ : ℝ) - t ≠ 1 := by linarith [ht.1]
      have hsub : HasDerivAt (fun u : ℝ ↦ (2⁻¹ : ℝ) - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (2⁻¹ : ℝ)
      have hbin : HasDerivAt (fun u : ℝ ↦ Real.binEntropy ((2⁻¹ : ℝ) - u))
          ((Real.log (1 - ((2⁻¹ : ℝ) - t)) - Real.log ((2⁻¹ : ℝ) - t)) * (-1)) t :=
        (Real.hasDerivAt_binEntropy ht0 ht1).comp t hsub
      have hquad : HasDerivAt (fun u : ℝ ↦ Real.log 2 - 2 * u ^ 2) (-(4 * t)) t := by
        convert ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).const_sub (Real.log 2) using 1
        ring
      convert hbin.sub hquad using 1
      dsimp only [g']
      have h12 : (1 : ℝ) - (2⁻¹ - t) = 2⁻¹ + t := by ring
      rw [h12]
      ring
    have hderiv_g' : ∀ t ∈ Set.Ioo (0 : ℝ) (2⁻¹),
        HasDerivAt g' (-((2⁻¹ + t)⁻¹ + (2⁻¹ - t)⁻¹) + 4) t := fun t ht ↦ by
      have hp_pos : (2⁻¹ : ℝ) + t ≠ 0 := by linarith [ht.1]
      have hm_pos : (2⁻¹ : ℝ) - t ≠ 0 := by linarith [ht.2]
      have hlp : HasDerivAt (fun u : ℝ ↦ Real.log (2⁻¹ + u)) ((2⁻¹ + t)⁻¹) t := by
        convert ((hasDerivAt_id' t).const_add (2⁻¹ : ℝ)).log hp_pos using 1
        ring
      have hlm : HasDerivAt (fun u : ℝ ↦ Real.log (2⁻¹ - u)) (-((2⁻¹ - t)⁻¹)) t := by
        convert ((hasDerivAt_id' t).const_sub (2⁻¹ : ℝ)).log hm_pos using 1
        ring
      have hlin : HasDerivAt (fun u : ℝ ↦ 4 * u) 4 t := by
        simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
      convert ((hlp.sub hlm).neg).add hlin using 1
      ring
    have hg'_nonpos : ∀ t ∈ Set.Ioo (0 : ℝ) (2⁻¹), g' t ≤ 0 := fun t ht ↦ by
      have hcont' : ContinuousOn g' (Set.Icc 0 t) := by
        refine ContinuousOn.add (ContinuousOn.neg (ContinuousOn.sub ?_ ?_))
          (by fun_prop)
        · exact ContinuousOn.log (by fun_prop) fun u hu ↦ by linarith [hu.1]
        · exact ContinuousOn.log (by fun_prop) fun u hu ↦ by linarith [hu.2, ht.2]
      have hdiff' : DifferentiableOn ℝ g' (interior (Set.Icc 0 t)) := by
        rw [interior_Icc]
        exact fun u hu ↦ (hderiv_g' u ⟨hu.1,
          hu.2.trans ht.2⟩).differentiableAt.differentiableWithinAt
      have hanti' : AntitoneOn g' (Set.Icc 0 t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont' hdiff' fun u hu ↦ ?_
        rw [interior_Icc] at hu
        have hu_ioo : u ∈ Set.Ioo (0 : ℝ) (2⁻¹) := ⟨hu.1, hu.2.trans ht.2⟩
        rw [(hderiv_g' u hu_ioo).deriv]
        have hp : 0 < (2⁻¹ : ℝ) + u := by linarith [hu.1]
        have hm : 0 < (2⁻¹ : ℝ) - u := by linarith [hu_ioo.2]
        have hprod : ((2⁻¹ : ℝ) + u) * (2⁻¹ - u) ≤ 4⁻¹ := by
          have hsq_eq : ((2⁻¹ : ℝ) + u) * (2⁻¹ - u) = 4⁻¹ - u ^ 2 := by ring
          linarith [sq_nonneg u]
        have hsum_inv : 4 ≤ ((2⁻¹ : ℝ) + u)⁻¹ + ((2⁻¹ : ℝ) - u)⁻¹ := by
          rw [inv_add_inv hp.ne' hm.ne']
          have hnum : ((2⁻¹ : ℝ) + u) + (2⁻¹ - u) = 1 := by ring
          rw [hnum, le_div_iff₀ (mul_pos hp hm)]
          linarith
        linarith
      have hg'0 : g' 0 = 0 := by simp [g']
      exact hg'0 ▸ hanti' (Set.left_mem_Icc.mpr ht.1.le) (Set.right_mem_Icc.mpr ht.1.le) ht.1.le
    have hdiff_g : DifferentiableOn ℝ g (interior (Set.Icc 0 (2⁻¹ : ℝ))) := by
      rw [interior_Icc]
      exact fun t ht ↦ (hderiv_g t ht).differentiableAt.differentiableWithinAt
    have hanti_g : AntitoneOn g (Set.Icc 0 (2⁻¹ : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (2⁻¹ : ℝ)) hcont hdiff_g fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hderiv_g t ht).deriv]
      exact hg'_nonpos t ht
    have hg0 : g 0 = 0 := by simp [g]
    have hgz : g z ≤ 0 :=
      hg0 ▸ hanti_g (Set.left_mem_Icc.mpr (by norm_num))
        ⟨hz₀, by norm_num at hz₁ ⊢; exact hz₁⟩ hz₀
    dsimp only [g] at hgz
    have h12 : (1 / 2 : ℝ) - z = 2⁻¹ - z := by norm_num
    rw [h12]
    linarith
  rcases le_total 0 y with hy0 | hy0
  · exact hwlog y hy0 ((le_abs_self y).trans hy)
  · have hny0 : 0 ≤ -y := neg_nonneg.mpr hy0
    have hny1 : -y ≤ 1 / 2 := (neg_le_abs y).trans hy
    have hsymm : Real.binEntropy (1 / 2 - y) = Real.binEntropy (1 / 2 - (-y)) := by
      have h1 : (1 / 2 : ℝ) - y = 2⁻¹ + (-y) := by ring
      have h2 : (1 / 2 : ℝ) - (-y) = 2⁻¹ - (-y) := by ring
      rw [h1, h2, Real.binEntropy_two_inv_add]
    rw [hsymm]
    simpa only [neg_sq] using hwlog (-y) hny0 hny1

/-- Base-`2` quadratic upper bound on binary entropy around `1 / 2`: for every `y ∈ [-1/2, 1/2]`,
`binEntropyBits (1 / 2 - y) ≤ 1 - 2 * y ^ 2`. -/
theorem binEntropyBits_half_sub_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    binEntropyBits (1 / 2 - y) ≤ 1 - 2 * y ^ 2 := by
  unfold binEntropyBits
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa only [Real.log_exp] using Real.log_le_log (by norm_num) h2_le_exp1
  rw [div_le_iff₀ hlog2_pos]
  calc Real.binEntropy (1 / 2 - y) ≤ Real.log 2 - 2 * y ^ 2 := binEntropy_half_sub_le hy
    _ ≤ Real.log 2 - 2 * y ^ 2 * Real.log 2 := by
        have hsq : 0 ≤ 2 * y ^ 2 := by positivity
        nlinarith [mul_le_of_le_one_right hsq hlog2_le_one]
    _ = (1 - 2 * y ^ 2) * Real.log 2 := by ring

/-- **Quadratic base-`2` exponential bound on truncated binomial sums**: for `0 ≤ y ≤ 1 / 2` and
`(s : ℝ) ≤ (1 / 2 - y) * m`,
`∑_{j=0}^{s} C(m, j) ≤ 2 ^ ((1 - 2 * y ^ 2) * m)`. -/
theorem sum_choose_le_two_pow_one_sub_two_sq {m s : ℕ} {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1 / 2)
    (hs : (s : ℝ) ≤ (1 / 2 - y) * m) :
    (∑ j ∈ Finset.range (s + 1), (m.choose j : ℝ)) ≤
      (2 : ℝ) ^ ((1 - 2 * y ^ 2) * (m : ℝ)) := by
  have hent := Cslib.sum_choose_le_exp_mul_binEntropy (by linarith : 0 ≤ 1 / 2 - y)
    (by linarith : 1 / 2 - y ≤ 1 / 2) hs
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbits := binEntropyBits_half_sub_le (y := y) (by rwa [abs_of_nonneg hy₀])
  unfold binEntropyBits at hbits
  have hbin_le : Real.binEntropy (1 / 2 - y) ≤ (1 - 2 * y ^ 2) * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp hbits
  have hmul : (m : ℝ) * Real.binEntropy (1 / 2 - y) ≤
      Real.log 2 * ((1 - 2 * y ^ 2) * (m : ℝ)) := by
    calc (m : ℝ) * Real.binEntropy (1 / 2 - y)
        ≤ (m : ℝ) * ((1 - 2 * y ^ 2) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hbin_le (Nat.cast_nonneg m)
      _ = Real.log 2 * ((1 - 2 * y ^ 2) * (m : ℝ)) := by ring
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact hent.trans (Real.exp_le_exp.mpr hmul)

/-! ### Non-vacuity check -/

-- Non-vacuity witness on `Fin 64` for `bernoulliProd_abs_sub_ge_le` with `p = 1 / 2`, `c = 1`,
-- `α = 2 < 2 * 4 / 1 = 8`, and the Hamming-weight functional `f x = ∑ i, if x i then 1 else 0`.
example :
    let f : (Fin 64 → Bool) → ℝ := fun x ↦ ∑ i : Fin 64, if x i then 1 else 0
    HasFlipBoundedDiff f 1 ∧
      ∑ x : Fin 64 → Bool with
          2 * Real.sqrt ((Fintype.card (Fin 64) : ℝ) * (1 : ℝ) ^ 2 * (1 / 2) * (1 - 1 / 2)) ≤
            |f x - bernoulliProdExpect (1 / 2) f|,
        bernoulliProdWeight (1 / 2) x ≤ 2 * Real.exp (-(2 : ℝ) ^ 2 / 4) := by
  dsimp only
  have hf : HasFlipBoundedDiff (fun x : Fin 64 → Bool ↦ ∑ i : Fin 64, if x i then (1 : ℝ) else 0)
      1 := by
    intro x i
    dsimp only
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ
        (fun j ↦ if Function.update x i (!x i) j then (1 : ℝ) else 0) (Finset.mem_univ i)]
    have hrest :
        ∑ j ∈ Finset.univ.erase i, (if Function.update x i (!x i) j then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.univ.erase i, (if x j then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hrest, Function.update_self, add_sub_add_right_eq_sub]
    cases x i <;> norm_num
  refine ⟨hf, bernoulliProd_abs_sub_ge_le (by norm_num) (by norm_num) zero_lt_one hf
    (by norm_num) ?_⟩
  have hsqrt : Real.sqrt ((Fintype.card (Fin 64) : ℝ) * (1 : ℝ) ^ 2 * (1 / 2) * (1 - 1 / 2)) =
      4 := by
    rw [Fintype.card_fin, show ((64 : ℕ) : ℝ) * 1 ^ 2 * (1 / 2) * (1 - 1 / 2) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

end VarianceSensitiveBernoulli

end ProbabilityTheory

end PaperLib
