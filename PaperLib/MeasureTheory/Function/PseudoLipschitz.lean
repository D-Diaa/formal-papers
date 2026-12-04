module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.Process.EmpiricalMeasure
public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth

/-!
# Pseudo-Lipschitz Functions and Empirical-Average Stability

This module develops pseudo-Lipschitz maps of polynomial order `k : ℕ` between seminormed
additive commutative groups `E` and `F`, defined by the quantitative local increment bound
`‖f x - f y‖ ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖` for some `L ≥ 0`, together with the
finite-order predicate `MeasureTheory.IsPseudoLipschitzFiniteOrder`.

We establish characterization and closure properties (constants, identity, Lipschitz maps at order
zero, order monotonicity, linear and pointwise algebraic operations, compositions, polynomial growth
in the sense of `ProbabilityTheory.HasPolynomialGrowth`, local Lipschitz bounds on closed balls,
continuity, Borel measurability, and uniform bounds for finite discrete-normed product families),
concrete separation witnesses (`x ↦ x ^ 2` at order `1` vs. Lipschitz maps, and `Real.exp` failing
finite-order pseudo-Lipschitz regularity), and quantitative stability of empirical averages and
integrals against `TauCeti.Probability.empiricalFiniteMeasure` under `L²` and Hamming convergence in
probability.

## Main declarations

- `MeasureTheory.IsPseudoLipschitz`, `MeasureTheory.IsPseudoLipschitzFiniteOrder`:
  pseudo-Lipschitz map of order `k` and finite-order pseudo-Lipschitz map, with `_def`, `_iff`, and
  `isPseudoLipschitz_iff_unrestricted`.
- `MeasureTheory.isPseudoLipschitz_of_lipschitzWith`,
  `MeasureTheory.isPseudoLipschitz_zero_of_lipschitzWith`,
  `MeasureTheory.isPseudoLipschitz_zero_iff_lipschitzWith`, `MeasureTheory.IsPseudoLipschitz.mono`,
  `MeasureTheory.IsPseudoLipschitz.add`, `MeasureTheory.IsPseudoLipschitz.neg`,
  `MeasureTheory.IsPseudoLipschitz.sub`, `MeasureTheory.IsPseudoLipschitz.smul`,
  `MeasureTheory.IsPseudoLipschitz.const_mul`, `MeasureTheory.IsPseudoLipschitz.mul`,
  `MeasureTheory.IsPseudoLipschitz.comp`: order-zero Lipschitz equivalence, order monotonicity, and
  algebraic closure.
- `MeasureTheory.IsPseudoLipschitz.hasPolynomialGrowth`,
  `MeasureTheory.IsPseudoLipschitz.lipschitzOnWith_closedBall`,
  `MeasureTheory.IsPseudoLipschitz.continuous`, `MeasureTheory.IsPseudoLipschitz.measurable`,
  `MeasureTheory.IsPseudoLipschitz.exists_uniform_bound_of_finite`: polynomial growth, local
  Lipschitz regularity, continuity, measurability, and uniform bounds on finite product families.
- `MeasureTheory.tendstoInMeasure_empiricalAvg_sub_of_isPseudoLipschitz`,
  `MeasureTheory.tendstoInMeasure_empiricalAvg_prod_sub_of_isPseudoLipschitz`,
  `MeasureTheory.tendstoInMeasure_empiricalAvg_prod_sub_of_isPseudoLipschitzFiniteOrder`,
  `MeasureTheory.tendstoInMeasure_integral_empiricalFiniteMeasure_sub_of_isPseudoLipschitz`:
  convergence in measure of empirical averages and integrals against empirical finite measures.
- `MeasureTheory.isPseudoLipschitz_sq`, `MeasureTheory.not_lipschitzWith_sq`,
  `MeasureTheory.not_isPseudoLipschitzFiniteOrder_exp`: separation witnesses.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Private Algebraic and Measure-Inequality Helpers -/

private lemma norm_pow_le_one_add_pow {E : Type*} [SeminormedAddCommGroup E] (x : E)
    {k m : ℕ} (hkm : k ≤ m) : ‖x‖ ^ k ≤ 1 + ‖x‖ ^ m := by
  by_cases hx : ‖x‖ ≤ 1
  · have hk : ‖x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
    have hm : 0 ≤ ‖x‖ ^ m := pow_nonneg (norm_nonneg x) m
    linarith
  · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
    have hpow : ‖x‖ ^ k ≤ ‖x‖ ^ m := pow_le_pow_right₀ hx1 hkm
    linarith

private lemma norm_mul_one_add_pow_le {E : Type*} [SeminormedAddCommGroup E] (x : E) (k : ℕ) :
    ‖x‖ * (1 + ‖x‖ ^ k) ≤ 2 * (1 + ‖x‖ ^ (k + 1)) := by
  by_cases hx : ‖x‖ ≤ 1
  · have hk : ‖x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
    have hm : 0 ≤ ‖x‖ ^ (k + 1) := pow_nonneg (norm_nonneg x) (k + 1)
    have hmul : ‖x‖ * (1 + ‖x‖ ^ k) ≤ 1 * (1 + 1) :=
      mul_le_mul hx (by linarith) (by positivity) zero_le_one
    linarith
  · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
    have h1 : ‖x‖ ≤ ‖x‖ ^ (k + 1) := by simpa using pow_le_pow_right₀ hx1 (Nat.succ_pos k)
    have h2 : ‖x‖ * ‖x‖ ^ k = ‖x‖ ^ (k + 1) := by rw [pow_succ']
    linarith

private lemma norm_le_of_pseudoLipschitz_bound {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {k : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x y : E, ‖f x - f y‖ ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖) (x : E) :
    ‖f x‖ ≤ (‖f 0‖ + 4 * L) * (1 + ‖x‖ ^ (k + 1)) := by
  have h0k : ‖(0 : E)‖ ^ k ≤ 1 := by rw [norm_zero]; cases k <;> simp
  have hstep : 1 + ‖x‖ ^ k + ‖(0 : E)‖ ^ k ≤ 2 * (1 + ‖x‖ ^ k) := by
    have hx : 0 ≤ ‖x‖ ^ k := pow_nonneg (norm_nonneg x) k; linarith
  have hfx0 : ‖f x - f 0‖ ≤ L * (1 + ‖x‖ ^ k + ‖(0 : E)‖ ^ k) * ‖x‖ := by
    simpa only [sub_zero] using hb x 0
  have h2 : ‖f x - f 0‖ ≤ 4 * L * (1 + ‖x‖ ^ (k + 1)) := by
    calc ‖f x - f 0‖ ≤ L * (1 + ‖x‖ ^ k + ‖(0 : E)‖ ^ k) * ‖x‖ := hfx0
      _ ≤ L * (2 * (1 + ‖x‖ ^ k)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hL) (norm_nonneg x)
      _ = 2 * L * (‖x‖ * (1 + ‖x‖ ^ k)) := by ring
      _ ≤ 2 * L * (2 * (1 + ‖x‖ ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left (norm_mul_one_add_pow_le x k) (by positivity)
      _ = 4 * L * (1 + ‖x‖ ^ (k + 1)) := by ring
  have hpow0 : 0 ≤ ‖x‖ ^ (k + 1) := pow_nonneg (norm_nonneg x) (k + 1)
  have hf0 : ‖f 0‖ ≤ ‖f 0‖ * (1 + ‖x‖ ^ (k + 1)) :=
    le_mul_of_one_le_right (norm_nonneg (f 0)) (by linarith)
  calc ‖f x‖ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_le_insert' (f x) (f 0)
    _ ≤ ‖f 0‖ * (1 + ‖x‖ ^ (k + 1)) + 4 * L * (1 + ‖x‖ ^ (k + 1)) := add_le_add hf0 h2
    _ = (‖f 0‖ + 4 * L) * (1 + ‖x‖ ^ (k + 1)) := by ring

private lemma norm_pow_mul_norm_pow_le {E : Type*} [SeminormedAddCommGroup E] (x y : E)
    (a b : ℕ) : ‖y‖ ^ a * ‖x‖ ^ b ≤ 1 + ‖x‖ ^ (a + b) + ‖y‖ ^ (a + b) := by
  set m : ℝ := max ‖x‖ ‖y‖
  have hm0 : 0 ≤ m := le_max_of_le_left (norm_nonneg x)
  by_cases hm : m ≤ 1
  · have hya : ‖y‖ ^ a ≤ 1 := pow_le_one₀ (norm_nonneg y) ((le_max_right ‖x‖ ‖y‖).trans hm)
    have hxb : ‖x‖ ^ b ≤ 1 := pow_le_one₀ (norm_nonneg x) ((le_max_left ‖x‖ ‖y‖).trans hm)
    have hmul : ‖y‖ ^ a * ‖x‖ ^ b ≤ 1 * 1 :=
      mul_le_mul hya hxb (pow_nonneg (norm_nonneg x) b) zero_le_one
    linarith [pow_nonneg (norm_nonneg x) (a + b), pow_nonneg (norm_nonneg y) (a + b)]
  · have hya : ‖y‖ ^ a ≤ m ^ a := pow_le_pow_left₀ (norm_nonneg y) (le_max_right ‖x‖ ‖y‖) a
    have hxb : ‖x‖ ^ b ≤ m ^ b := pow_le_pow_left₀ (norm_nonneg x) (le_max_left ‖x‖ ‖y‖) b
    have hmul : ‖y‖ ^ a * ‖x‖ ^ b ≤ m ^ (a + b) := by
      calc ‖y‖ ^ a * ‖x‖ ^ b ≤ m ^ a * m ^ b :=
            mul_le_mul hya hxb (pow_nonneg (norm_nonneg x) b) (pow_nonneg hm0 a)
        _ = m ^ (a + b) := (pow_add m a b).symm
    have hmax : m ^ (a + b) ≤ ‖x‖ ^ (a + b) + ‖y‖ ^ (a + b) := by
      rcases max_cases ‖x‖ ‖y‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [m, h]
      · linarith [pow_nonneg (norm_nonneg y) (a + b)]
      · linarith [pow_nonneg (norm_nonneg x) (a + b)]
    linarith

private lemma one_add_pow_add_pow_mul_one_add_pow_le {E : Type*} [SeminormedAddCommGroup E]
    (x y : E) (k₁ k₂ : ℕ) :
    (1 + ‖x‖ ^ k₁ + ‖y‖ ^ k₁) * (1 + ‖x‖ ^ (k₂ + 1)) ≤
      6 * (1 + ‖x‖ ^ (k₁ + k₂ + 1) + ‖y‖ ^ (k₁ + k₂ + 1)) := by
  set M : ℕ := k₁ + k₂ + 1
  have h1 : ‖x‖ ^ (k₂ + 1) ≤ 1 + ‖x‖ ^ M := norm_pow_le_one_add_pow x (by omega)
  have h2 : ‖x‖ ^ k₁ ≤ 1 + ‖x‖ ^ M := norm_pow_le_one_add_pow x (by omega)
  have h3 : ‖y‖ ^ k₁ ≤ 1 + ‖y‖ ^ M := norm_pow_le_one_add_pow y (by omega)
  have h4 : ‖x‖ ^ k₁ * ‖x‖ ^ (k₂ + 1) = ‖x‖ ^ M := by rw [← pow_add, ← add_assoc]
  have h5 : ‖y‖ ^ k₁ * ‖x‖ ^ (k₂ + 1) ≤ 1 + ‖x‖ ^ M + ‖y‖ ^ M := by
    simpa [M, add_assoc] using norm_pow_mul_norm_pow_le x y k₁ (k₂ + 1)
  have hx0 : 0 ≤ ‖x‖ ^ M := pow_nonneg (norm_nonneg x) M
  have hy0 : 0 ≤ ‖y‖ ^ M := pow_nonneg (norm_nonneg y) M
  calc (1 + ‖x‖ ^ k₁ + ‖y‖ ^ k₁) * (1 + ‖x‖ ^ (k₂ + 1))
      = 1 + ‖x‖ ^ (k₂ + 1) + ‖x‖ ^ k₁ + ‖x‖ ^ k₁ * ‖x‖ ^ (k₂ + 1) + ‖y‖ ^ k₁ +
          ‖y‖ ^ k₁ * ‖x‖ ^ (k₂ + 1) := by ring
    _ ≤ 1 + (1 + ‖x‖ ^ M) + (1 + ‖x‖ ^ M) + ‖x‖ ^ M + (1 + ‖y‖ ^ M) +
          (1 + ‖x‖ ^ M + ‖y‖ ^ M) := by linarith
    _ ≤ 6 * (1 + ‖x‖ ^ M + ‖y‖ ^ M) := by linarith

private lemma one_add_pow_mul_const_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (1 + a) ^ k ≤ 2 ^ k * (1 + a ^ k) := by
  by_cases ha1 : a ≤ 1
  · have h1 : (1 + a) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
    have hak : 0 ≤ a ^ k := pow_nonneg ha k
    have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
    nlinarith
  · have ha' : 1 ≤ a := le_of_not_ge ha1
    calc (1 + a) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * a ^ k := mul_pow 2 a k
      _ ≤ 2 ^ k * (1 + a ^ k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma three_add_sq_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
  linarith

private lemma inv_nat_mul_nat_le_one (N : ℕ) : (N : ℝ)⁻¹ * (N : ℝ) ≤ 1 := by
  by_cases hN : N = 0
  · subst hN; norm_num
  · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN)]

private lemma avg_const_add_norm_pow_sq_le {E : Type*} [SeminormedAddCommGroup E] (c₀ : ℝ)
    (k N : ℕ) (x y : Fin N → E) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, (c₀ + ‖x i‖ ^ k + ‖y i‖ ^ k) ^ 2 ≤
      3 * (c₀ ^ 2 + (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i‖ ^ (2 * k) +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i‖ ^ (2 * k)) := by
  set c : ℝ := (N : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  have hpt : ∀ i : Fin N,
      (c₀ + ‖x i‖ ^ k + ‖y i‖ ^ k) ^ 2 ≤ 3 * (c₀ ^ 2 + ‖x i‖ ^ (2 * k) + ‖y i‖ ^ (2 * k)) := by
    intro i
    have h3 := three_add_sq_le c₀ (‖x i‖ ^ k) (‖y i‖ ^ k)
    rw [← pow_mul, ← pow_mul, mul_comm k 2] at h3
    exact h3
  calc c * ∑ i : Fin N, (c₀ + ‖x i‖ ^ k + ‖y i‖ ^ k) ^ 2
      ≤ c * ∑ i : Fin N, 3 * (c₀ ^ 2 + ‖x i‖ ^ (2 * k) + ‖y i‖ ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) hc
    _ = 3 * (c₀ ^ 2 * (c * (N : ℝ)) + c * ∑ i : Fin N, ‖x i‖ ^ (2 * k) +
          c * ∑ i : Fin N, ‖y i‖ ^ (2 * k)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ 3 * (c₀ ^ 2 + c * ∑ i : Fin N, ‖x i‖ ^ (2 * k) + c * ∑ i : Fin N, ‖y i‖ ^ (2 * k)) := by
        have hcn : c₀ ^ 2 * (c * (N : ℝ)) ≤ c₀ ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg c₀) (inv_nat_mul_nat_le_one N)
        linarith

private lemma avg_pow_le_one_add_avg_pow {E : Type*} [SeminormedAddCommGroup E]
    {k m : ℕ} (hkm : k ≤ m) (N : ℕ) (x : Fin N → E) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i‖ ^ k ≤ 1 + (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i‖ ^ m := by
  set c : ℝ := (N : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  calc c * ∑ i : Fin N, ‖x i‖ ^ k
      ≤ c * ∑ i : Fin N, (1 + ‖x i‖ ^ m) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ norm_pow_le_one_add_pow (x i) hkm) hc
    _ = c * (N : ℝ) + c * ∑ i : Fin N, ‖x i‖ ^ m := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, mul_add]
    _ ≤ 1 + c * ∑ i : Fin N, ‖x i‖ ^ m := by linarith [inv_nat_mul_nat_le_one N]

private lemma tendsto_add_three_zero {ι : Type*} {l : Filter ι} {f₁ f₂ f₃ f : ι → ℝ≥0∞}
    (h1 : Tendsto f₁ l (𝓝 0)) (h2 : Tendsto f₂ l (𝓝 0)) (h3 : Tendsto f₃ l (𝓝 0))
    (hle : ∀ n, f n ≤ f₁ n + f₂ n + f₃ n) : Tendsto f l (𝓝 0) := by
  have hsum : Tendsto (fun n ↦ f₁ n + f₂ n + f₃ n) l (𝓝 0) := by
    simpa only [add_zero] using (h1.add h2).add h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) hle

private lemma tendsto_add_four_zero {ι : Type*} {l : Filter ι} {f₁ f₂ f₃ f₄ f : ι → ℝ≥0∞}
    (h1 : Tendsto f₁ l (𝓝 0)) (h2 : Tendsto f₂ l (𝓝 0))
    (h3 : Tendsto f₃ l (𝓝 0)) (h4 : Tendsto f₄ l (𝓝 0))
    (hle : ∀ n, f n ≤ f₁ n + f₂ n + f₃ n + f₄ n) : Tendsto f l (𝓝 0) := by
  have hsum : Tendsto (fun n ↦ f₁ n + f₂ n + f₃ n + f₄ n) l (𝓝 0) := by
    simpa only [add_zero] using ((h1.add h2).add h3).add h4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) hle

private lemma tendstoInMeasure_abs_zero_iff {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {f : ι → Ω → ℝ} {l : Filter ι} :
    TendstoInMeasure P (fun n ω ↦ |f n ω|) l 0 ↔ TendstoInMeasure P f l 0 := by
  simp only [tendstoInMeasure_iff_norm, Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_abs]

/-! ### Definitions and Defining Equivalences -/

section Definitions

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- A map `f : E → F` between seminormed additive commutative groups is *pseudo-Lipschitz of order
`k`* if there exists `L ≥ 0` such that `‖f x - f y‖ ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖` for
all `x, y : E`. -/
def IsPseudoLipschitz (k : ℕ) (f : E → F) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E, ‖f x - f y‖ ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖

/-- Definitional equality for `MeasureTheory.IsPseudoLipschitz`. -/
theorem isPseudoLipschitz_def (k : ℕ) (f : E → F) :
    IsPseudoLipschitz k f =
      (∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E, ‖f x - f y‖ ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖) :=
  (rfl)

/-- Definitional characterization of `MeasureTheory.IsPseudoLipschitz`. -/
@[simp, grind =]
theorem isPseudoLipschitz_iff (k : ℕ) (f : E → F) :
    IsPseudoLipschitz k f ↔
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E, ‖f x - f y‖ ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ :=
  Iff.rfl

/-- `MeasureTheory.IsPseudoLipschitz k f` is equivalent to omitting the nonnegativity condition
`0 ≤ L` on the witness constant `L`. -/
theorem isPseudoLipschitz_iff_unrestricted (k : ℕ) (f : E → F) :
    IsPseudoLipschitz k f ↔
      ∃ L : ℝ, ∀ x y : E, ‖f x - f y‖ ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := by
  refine ⟨fun ⟨L, _, hL⟩ ↦ ⟨L, hL⟩, fun ⟨L, hL⟩ ↦ ⟨max L 0, le_max_right L 0, fun x y ↦ ?_⟩⟩
  have hnonneg : 0 ≤ (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := by positivity
  calc ‖f x - f y‖ ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := hL x y
    _ = L * ((1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖) := mul_assoc L _ _
    _ ≤ max L 0 * ((1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_right (le_max_left L 0) hnonneg
    _ = max L 0 * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := (mul_assoc _ _ _).symm

/-- A map `f : E → F` is *pseudo-Lipschitz of finite order* if it satisfies
`MeasureTheory.IsPseudoLipschitz k f` for some `k : ℕ`. -/
def IsPseudoLipschitzFiniteOrder (f : E → F) : Prop :=
  ∃ k : ℕ, IsPseudoLipschitz k f

/-- Definitional equality for `MeasureTheory.IsPseudoLipschitzFiniteOrder`. -/
theorem isPseudoLipschitzFiniteOrder_def (f : E → F) :
    IsPseudoLipschitzFiniteOrder f = (∃ k : ℕ, IsPseudoLipschitz k f) :=
  (rfl)

/-- Expanded characterization of `MeasureTheory.IsPseudoLipschitzFiniteOrder`. -/
@[simp, grind =]
theorem isPseudoLipschitzFiniteOrder_iff (f : E → F) :
    IsPseudoLipschitzFiniteOrder f ↔
      ∃ (k : ℕ) (L : ℝ), 0 ≤ L ∧
        ∀ x y : E, ‖f x - f y‖ ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ :=
  Iff.rfl

/-- Order-level characterization of `MeasureTheory.IsPseudoLipschitzFiniteOrder`. -/
theorem isPseudoLipschitzFiniteOrder_iff_exists (f : E → F) :
    IsPseudoLipschitzFiniteOrder f ↔ ∃ k : ℕ, IsPseudoLipschitz k f :=
  Iff.rfl

/-- Every map that is pseudo-Lipschitz of order `k` is pseudo-Lipschitz of finite order. -/
theorem IsPseudoLipschitz.isPseudoLipschitzFiniteOrder {k : ℕ} {f : E → F}
    (hf : IsPseudoLipschitz k f) : IsPseudoLipschitzFiniteOrder f :=
  ⟨k, hf⟩

end Definitions

/-! ### Basic Properties and Algebraic Closure -/

section BasicClosure

variable {E F G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup G]

/-- Every constant map is pseudo-Lipschitz of arbitrary order `k`. -/
theorem isPseudoLipschitz_const (k : ℕ) (c : F) : IsPseudoLipschitz k (fun _ : E ↦ c) :=
  ⟨0, le_rfl, fun x y ↦ by simp⟩

/-- The identity map on `E` is pseudo-Lipschitz of arbitrary order `k`. -/
theorem isPseudoLipschitz_id (k : ℕ) : IsPseudoLipschitz k (id : E → E) := by
  refine ⟨1, zero_le_one, fun x y ↦ ?_⟩
  have hpow : 1 ≤ 1 + ‖x‖ ^ k + ‖y‖ ^ k := by
    linarith [pow_nonneg (norm_nonneg x) k, pow_nonneg (norm_nonneg y) k]
  simpa using mul_le_mul_of_nonneg_right hpow (norm_nonneg (x - y))

/-- The norm map `x ↦ ‖x‖` on `E` is pseudo-Lipschitz of order `0`. -/
theorem isPseudoLipschitz_norm : IsPseudoLipschitz 0 (fun x : E ↦ ‖x‖) := by
  refine ⟨1, zero_le_one, fun x y ↦ ?_⟩
  rw [Real.norm_eq_abs, pow_zero, pow_zero]
  linarith [abs_norm_sub_norm_le x y, norm_nonneg (x - y)]

/-- The squared norm `x ↦ ‖x‖ ^ 2` on `E` is pseudo-Lipschitz of order `1`. -/
theorem isPseudoLipschitz_norm_sq : IsPseudoLipschitz 1 (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨1, zero_le_one, fun x y ↦ ?_⟩
  rw [Real.norm_eq_abs, pow_one, pow_one,
    show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) by ring, abs_mul]
  have h1 : |‖x‖ + ‖y‖| ≤ 1 + ‖x‖ + ‖y‖ := by
    rw [abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    linarith
  calc |‖x‖ + ‖y‖| * |‖x‖ - ‖y‖|
      ≤ (1 + ‖x‖ + ‖y‖) * ‖x - y‖ :=
        mul_le_mul h1 (abs_norm_sub_norm_le x y) (abs_nonneg _) (by positivity)
    _ = 1 * (1 + ‖x‖ + ‖y‖) * ‖x - y‖ := by ring

/-- Any Lipschitz map is pseudo-Lipschitz of every order `k`. -/
theorem isPseudoLipschitz_of_lipschitzWith {K : ℝ≥0} {f : E → F}
    (hf : LipschitzWith K f) (k : ℕ) : IsPseudoLipschitz k f := by
  refine ⟨K, K.coe_nonneg, fun x y ↦ ?_⟩
  have hdist : ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm_sub] using hf.dist_le_mul x y
  have hpow : 1 ≤ 1 + ‖x‖ ^ k + ‖y‖ ^ k := by
    linarith [pow_nonneg (norm_nonneg x) k, pow_nonneg (norm_nonneg y) k]
  exact hdist.trans <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (norm_nonneg (x - y)) hpow) K.coe_nonneg

/-- Any Lipschitz map is pseudo-Lipschitz of order `0`. -/
theorem isPseudoLipschitz_zero_of_lipschitzWith {K : ℝ≥0} {f : E → F}
    (hf : LipschitzWith K f) : IsPseudoLipschitz 0 f :=
  isPseudoLipschitz_of_lipschitzWith hf 0

/-- Order-`0` pseudo-Lipschitz maps coincide with Lipschitz maps. -/
theorem isPseudoLipschitz_zero_iff_lipschitzWith (f : E → F) :
    IsPseudoLipschitz 0 f ↔ ∃ K : ℝ≥0, LipschitzWith K f := by
  refine ⟨fun ⟨L, hL, hbound⟩ ↦ ?_, fun ⟨K, hK⟩ ↦ isPseudoLipschitz_zero_of_lipschitzWith hK⟩
  let K : ℝ≥0 := ⟨3 * L, by positivity⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hxy := hbound x y
  simp only [pow_zero] at hxy
  have hK : (K : ℝ) = 3 * L := rfl
  rw [dist_eq_norm_sub, dist_eq_norm_sub, hK]
  linarith

/-- Monotonicity in order: if `k ≤ m`, every order-`k` pseudo-Lipschitz map is also pseudo-Lipschitz
of order `m`. -/
theorem IsPseudoLipschitz.mono {k m : ℕ} (hkm : k ≤ m) {f : E → F}
    (hf : IsPseudoLipschitz k f) : IsPseudoLipschitz m f := by
  obtain ⟨L, hL, hbound⟩ := hf
  refine ⟨3 * L, by positivity, fun x y ↦ ?_⟩
  have hx : ‖x‖ ^ k ≤ 1 + ‖x‖ ^ m := norm_pow_le_one_add_pow x hkm
  have hy : ‖y‖ ^ k ≤ 1 + ‖y‖ ^ m := norm_pow_le_one_add_pow y hkm
  have hsum : 1 + ‖x‖ ^ k + ‖y‖ ^ k ≤ 3 * (1 + ‖x‖ ^ m + ‖y‖ ^ m) := by
    linarith [pow_nonneg (norm_nonneg x) m, pow_nonneg (norm_nonneg y) m]
  calc ‖f x - f y‖ ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := hbound x y
    _ ≤ L * (3 * (1 + ‖x‖ ^ m + ‖y‖ ^ m)) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hL) (norm_nonneg (x - y))
    _ = (3 * L) * (1 + ‖x‖ ^ m + ‖y‖ ^ m) * ‖x - y‖ := by ring

/-- Pointwise sum of order-`k` pseudo-Lipschitz maps is pseudo-Lipschitz of order `k`. -/
theorem IsPseudoLipschitz.add {k : ℕ} {f g : E → F}
    (hf : IsPseudoLipschitz k f) (hg : IsPseudoLipschitz k g) :
    IsPseudoLipschitz k (fun x ↦ f x + g x) := by
  obtain ⟨L₁, hL₁, hb₁⟩ := hf
  obtain ⟨L₂, hL₂, hb₂⟩ := hg
  refine ⟨L₁ + L₂, add_nonneg hL₁ hL₂, fun x y ↦ ?_⟩
  calc ‖(f x + g x) - (f y + g y)‖
      = ‖(f x - f y) + (g x - g y)‖ := by rw [add_sub_add_comm]
    _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
    _ ≤ L₁ * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ +
          L₂ * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := add_le_add (hb₁ x y) (hb₂ x y)
    _ = (L₁ + L₂) * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := by ring

/-- Pointwise negation preserves order-`k` pseudo-Lipschitz regularity. -/
theorem IsPseudoLipschitz.neg {k : ℕ} {f : E → F} (hf : IsPseudoLipschitz k f) :
    IsPseudoLipschitz k (fun x ↦ -f x) := by
  obtain ⟨L, hL, hb⟩ := hf
  refine ⟨L, hL, fun x y ↦ ?_⟩
  rw [neg_sub_neg, norm_sub_rev]
  exact hb x y

/-- Pointwise difference of order-`k` pseudo-Lipschitz maps is pseudo-Lipschitz of order `k`. -/
theorem IsPseudoLipschitz.sub {k : ℕ} {f g : E → F}
    (hf : IsPseudoLipschitz k f) (hg : IsPseudoLipschitz k g) :
    IsPseudoLipschitz k (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves order-`k` pseudo-Lipschitz regularity. -/
theorem IsPseudoLipschitz.smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 F]
    [IsBoundedSMul 𝕜 F] (c : 𝕜) {k : ℕ} {f : E → F} (hf : IsPseudoLipschitz k f) :
    IsPseudoLipschitz k (fun x ↦ c • f x) := by
  obtain ⟨L, hL, hb⟩ := hf
  refine ⟨‖c‖ * L, mul_nonneg (norm_nonneg c) hL, fun x y ↦ ?_⟩
  calc ‖c • f x - c • f y‖ = ‖c • (f x - f y)‖ := by rw [← smul_sub]
    _ ≤ ‖c‖ * ‖f x - f y‖ := norm_smul_le c _
    _ ≤ ‖c‖ * (L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hb x y) (norm_nonneg c)
    _ = (‖c‖ * L) * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := by ring

/-- Scalar multiplication on `ℝ` preserves order-`k` pseudo-Lipschitz regularity. -/
theorem IsPseudoLipschitz.const_mul (c : ℝ) {k : ℕ} {f : E → ℝ}
    (hf : IsPseudoLipschitz k f) : IsPseudoLipschitz k (fun x ↦ c * f x) :=
  hf.smul c

/-- Composition with `fun x ↦ ‖f x‖` preserves order-`k` pseudo-Lipschitz regularity. -/
theorem IsPseudoLipschitz.norm {k : ℕ} {f : E → F} (hf : IsPseudoLipschitz k f) :
    IsPseudoLipschitz k (fun x ↦ ‖f x‖) := by
  obtain ⟨L, hL, hb⟩ := hf
  refine ⟨L, hL, fun x y ↦ ?_⟩
  rw [Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le (f x) (f y)).trans (hb x y)

/-- Quantitative polynomial growth bound of degree `k + 1` for an order-`k` pseudo-Lipschitz map:
`‖f x‖ ≤ C * (1 + ‖x‖ ^ (k + 1))` for all `x : E`. -/
theorem IsPseudoLipschitz.exists_norm_le_one_add_pow {k : ℕ} {f : E → F}
    (hf : IsPseudoLipschitz k f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖f x‖ ≤ C * (1 + ‖x‖ ^ (k + 1)) := by
  obtain ⟨L, hL, hb⟩ := hf
  exact ⟨‖f 0‖ + 4 * L, by positivity, norm_le_of_pseudoLipschitz_bound hL hb⟩

/-- Pointwise product of real-valued pseudo-Lipschitz maps of orders `k₁` and `k₂` is
pseudo-Lipschitz of order `k₁ + k₂ + 1`. -/
theorem IsPseudoLipschitz.mul {k₁ k₂ : ℕ} {f g : E → ℝ}
    (hf : IsPseudoLipschitz k₁ f) (hg : IsPseudoLipschitz k₂ g) :
    IsPseudoLipschitz (k₁ + k₂ + 1) (fun x ↦ f x * g x) := by
  obtain ⟨C₁, hC₁, hg₁⟩ := hf.exists_norm_le_one_add_pow
  obtain ⟨C₂, hC₂, hg₂⟩ := hg.exists_norm_le_one_add_pow
  obtain ⟨L₁, hL₁, hb₁⟩ := hf
  obtain ⟨L₂, hL₂, hb₂⟩ := hg
  refine ⟨6 * (L₁ * C₂ + C₁ * L₂), by positivity, fun x y ↦ ?_⟩
  have h1 := one_add_pow_add_pow_mul_one_add_pow_le x y k₁ k₂
  have h2 : (1 + ‖y‖ ^ k₂ + ‖x‖ ^ k₂) * (1 + ‖y‖ ^ (k₁ + 1)) ≤
      6 * (1 + ‖x‖ ^ (k₁ + k₂ + 1) + ‖y‖ ^ (k₁ + k₂ + 1)) := by
    have h2' := one_add_pow_add_pow_mul_one_add_pow_le y x k₂ k₁
    rw [add_comm k₂ k₁] at h2'
    linarith
  have hfx : |f x - f y| ≤ L₁ * (1 + ‖x‖ ^ k₁ + ‖y‖ ^ k₁) * ‖x - y‖ := by
    simpa only [Real.norm_eq_abs] using hb₁ x y
  have hgy : |g x - g y| ≤ L₂ * (1 + ‖x‖ ^ k₂ + ‖y‖ ^ k₂) * ‖x - y‖ := by
    simpa only [Real.norm_eq_abs] using hb₂ x y
  have hgx : |g x| ≤ C₂ * (1 + ‖x‖ ^ (k₂ + 1)) := by
    simpa only [Real.norm_eq_abs] using hg₂ x
  have hfy : |f y| ≤ C₁ * (1 + ‖y‖ ^ (k₁ + 1)) := by
    simpa only [Real.norm_eq_abs] using hg₁ y
  have hterm1 : |f x - f y| * |g x| ≤
      6 * (L₁ * C₂) * (1 + ‖x‖ ^ (k₁ + k₂ + 1) + ‖y‖ ^ (k₁ + k₂ + 1)) * ‖x - y‖ := by
    calc |f x - f y| * |g x|
        ≤ (L₁ * (1 + ‖x‖ ^ k₁ + ‖y‖ ^ k₁) * ‖x - y‖) * (C₂ * (1 + ‖x‖ ^ (k₂ + 1))) :=
          mul_le_mul hfx hgx (abs_nonneg _) (by positivity)
      _ = (L₁ * C₂) * ((1 + ‖x‖ ^ k₁ + ‖y‖ ^ k₁) * (1 + ‖x‖ ^ (k₂ + 1))) * ‖x - y‖ := by ring
      _ ≤ (L₁ * C₂) * (6 * (1 + ‖x‖ ^ (k₁ + k₂ + 1) + ‖y‖ ^ (k₁ + k₂ + 1))) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (mul_nonneg hL₁ hC₂)) (norm_nonneg (x - y))
      _ = 6 * (L₁ * C₂) * (1 + ‖x‖ ^ (k₁ + k₂ + 1) + ‖y‖ ^ (k₁ + k₂ + 1)) * ‖x - y‖ := by ring
  have hterm2 : |f y| * |g x - g y| ≤
      6 * (C₁ * L₂) * (1 + ‖x‖ ^ (k₁ + k₂ + 1) + ‖y‖ ^ (k₁ + k₂ + 1)) * ‖x - y‖ := by
    calc |f y| * |g x - g y|
        ≤ (C₁ * (1 + ‖y‖ ^ (k₁ + 1))) * (L₂ * (1 + ‖x‖ ^ k₂ + ‖y‖ ^ k₂) * ‖x - y‖) :=
          mul_le_mul hfy hgy (abs_nonneg _) (by positivity)
      _ = (C₁ * L₂) * ((1 + ‖y‖ ^ k₂ + ‖x‖ ^ k₂) * (1 + ‖y‖ ^ (k₁ + 1))) * ‖x - y‖ := by ring
      _ ≤ (C₁ * L₂) * (6 * (1 + ‖x‖ ^ (k₁ + k₂ + 1) + ‖y‖ ^ (k₁ + k₂ + 1))) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₁ hL₂)) (norm_nonneg (x - y))
      _ = 6 * (C₁ * L₂) * (1 + ‖x‖ ^ (k₁ + k₂ + 1) + ‖y‖ ^ (k₁ + k₂ + 1)) * ‖x - y‖ := by ring
  rw [Real.norm_eq_abs, show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by ring]
  calc |(f x - f y) * g x + f y * (g x - g y)|
      ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le _ _
    _ = |f x - f y| * |g x| + |f y| * |g x - g y| := by rw [abs_mul, abs_mul]
    _ ≤ 6 * (L₁ * C₂) * (1 + ‖x‖ ^ (k₁ + k₂ + 1) + ‖y‖ ^ (k₁ + k₂ + 1)) * ‖x - y‖ +
          6 * (C₁ * L₂) * (1 + ‖x‖ ^ (k₁ + k₂ + 1) + ‖y‖ ^ (k₁ + k₂ + 1)) * ‖x - y‖ :=
        add_le_add hterm1 hterm2
    _ = 6 * (L₁ * C₂ + C₁ * L₂) * (1 + ‖x‖ ^ (k₁ + k₂ + 1) + ‖y‖ ^ (k₁ + k₂ + 1)) * ‖x - y‖ := by
        ring

/-- Composition of an order-`k₁` pseudo-Lipschitz map with an order-`k₂` pseudo-Lipschitz map is
pseudo-Lipschitz of order `k₁ * (k₂ + 1) + k₂`. -/
theorem IsPseudoLipschitz.comp {k₁ k₂ : ℕ} {g : F → G} {f : E → F}
    (hg : IsPseudoLipschitz k₁ g) (hf : IsPseudoLipschitz k₂ f) :
    IsPseudoLipschitz (k₁ * (k₂ + 1) + k₂) (fun x ↦ g (f x)) := by
  obtain ⟨C, hC, hgrow⟩ := hf.exists_norm_le_one_add_pow
  obtain ⟨L₁, hL₁, hb₁⟩ := hg
  obtain ⟨L₂, hL₂, hb₂⟩ := hf
  set K : ℝ := 2 ^ k₁ * C ^ k₁
  have hK : 0 ≤ K := by positivity
  set M : ℕ := k₁ * (k₂ + 1) + k₂
  have hnorm : ∀ z : E, ‖f z‖ ^ k₁ ≤ K * (1 + ‖z‖ ^ (k₁ * (k₂ + 1))) := fun z ↦ by
    have hpow := pow_le_pow_left₀ (norm_nonneg (f z)) (hgrow z) k₁
    rw [mul_pow] at hpow
    have h1 : (1 + ‖z‖ ^ (k₂ + 1)) ^ k₁ ≤ 2 ^ k₁ * (1 + (‖z‖ ^ (k₂ + 1)) ^ k₁) :=
      one_add_pow_mul_const_le (pow_nonneg (norm_nonneg z) (k₂ + 1)) k₁
    rw [← pow_mul, mul_comm (k₂ + 1) k₁] at h1
    calc ‖f z‖ ^ k₁ ≤ C ^ k₁ * (1 + ‖z‖ ^ (k₂ + 1)) ^ k₁ := hpow
      _ ≤ C ^ k₁ * (2 ^ k₁ * (1 + ‖z‖ ^ (k₁ * (k₂ + 1)))) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hC k₁)
      _ = K * (1 + ‖z‖ ^ (k₁ * (k₂ + 1))) := by simp only [K]; ring
  have hhalf : ∀ u v : E,
      (1 + ‖u‖ ^ (k₁ * (k₂ + 1))) * (1 + ‖u‖ ^ k₂ + ‖v‖ ^ k₂) ≤
        7 * (1 + ‖u‖ ^ M + ‖v‖ ^ M) := fun u v ↦ by
    set A : ℕ := k₁ * (k₂ + 1)
    have huA : ‖u‖ ^ A ≤ 1 + ‖u‖ ^ M := norm_pow_le_one_add_pow u (by omega)
    have huk : ‖u‖ ^ k₂ ≤ 1 + ‖u‖ ^ M := norm_pow_le_one_add_pow u (by omega)
    have hvk : ‖v‖ ^ k₂ ≤ 1 + ‖v‖ ^ M := norm_pow_le_one_add_pow v (by omega)
    have huuk : ‖u‖ ^ A * ‖u‖ ^ k₂ = ‖u‖ ^ M := by rw [← pow_add]
    have huvk : ‖u‖ ^ A * ‖v‖ ^ k₂ ≤ 1 + ‖u‖ ^ M + ‖v‖ ^ M := by
      have := norm_pow_mul_norm_pow_le v u A k₂
      linarith
    have huM : 0 ≤ ‖u‖ ^ M := pow_nonneg (norm_nonneg u) M
    have hvM : 0 ≤ ‖v‖ ^ M := pow_nonneg (norm_nonneg v) M
    calc (1 + ‖u‖ ^ A) * (1 + ‖u‖ ^ k₂ + ‖v‖ ^ k₂)
        = 1 + ‖u‖ ^ k₂ + ‖v‖ ^ k₂ + ‖u‖ ^ A + ‖u‖ ^ A * ‖u‖ ^ k₂ + ‖u‖ ^ A * ‖v‖ ^ k₂ := by
          ring
      _ ≤ 1 + (1 + ‖u‖ ^ M) + (1 + ‖v‖ ^ M) + (1 + ‖u‖ ^ M) + ‖u‖ ^ M +
            (1 + ‖u‖ ^ M + ‖v‖ ^ M) := by linarith
      _ ≤ 7 * (1 + ‖u‖ ^ M + ‖v‖ ^ M) := by linarith
  have hcross : ∀ u v : E,
      (1 + K * (1 + ‖u‖ ^ (k₁ * (k₂ + 1))) + K * (1 + ‖v‖ ^ (k₁ * (k₂ + 1)))) *
          (1 + ‖u‖ ^ k₂ + ‖v‖ ^ k₂) ≤
        (3 + 14 * K) * (1 + ‖u‖ ^ M + ‖v‖ ^ M) := fun u v ↦ by
    have h1 : 1 + ‖u‖ ^ k₂ + ‖v‖ ^ k₂ ≤ 3 * (1 + ‖u‖ ^ M + ‖v‖ ^ M) := by
      have hu : ‖u‖ ^ k₂ ≤ 1 + ‖u‖ ^ M := norm_pow_le_one_add_pow u (by omega)
      have hv : ‖v‖ ^ k₂ ≤ 1 + ‖v‖ ^ M := norm_pow_le_one_add_pow v (by omega)
      linarith [pow_nonneg (norm_nonneg u) M, pow_nonneg (norm_nonneg v) M]
    have h2 := hhalf u v
    have h3 := hhalf v u
    rw [add_right_comm 1 (‖v‖ ^ k₂) (‖u‖ ^ k₂), add_right_comm 1 (‖v‖ ^ M) (‖u‖ ^ M)] at h3
    have hsum :
        (1 + K * (1 + ‖u‖ ^ (k₁ * (k₂ + 1))) + K * (1 + ‖v‖ ^ (k₁ * (k₂ + 1)))) *
            (1 + ‖u‖ ^ k₂ + ‖v‖ ^ k₂) =
          (1 + ‖u‖ ^ k₂ + ‖v‖ ^ k₂) +
            K * ((1 + ‖u‖ ^ (k₁ * (k₂ + 1))) * (1 + ‖u‖ ^ k₂ + ‖v‖ ^ k₂)) +
            K * ((1 + ‖v‖ ^ (k₁ * (k₂ + 1))) * (1 + ‖u‖ ^ k₂ + ‖v‖ ^ k₂)) := by ring
    have hK2 := mul_le_mul_of_nonneg_left h2 hK
    have hK3 := mul_le_mul_of_nonneg_left h3 hK
    linarith
  refine ⟨L₁ * L₂ * (3 + 14 * K), by positivity, fun x y ↦ ?_⟩
  have h1 : 1 + ‖f x‖ ^ k₁ + ‖f y‖ ^ k₁ ≤
      1 + K * (1 + ‖x‖ ^ (k₁ * (k₂ + 1))) + K * (1 + ‖y‖ ^ (k₁ * (k₂ + 1))) := by
    linarith [hnorm x, hnorm y]
  calc ‖g (f x) - g (f y)‖
      ≤ L₁ * (1 + ‖f x‖ ^ k₁ + ‖f y‖ ^ k₁) * ‖f x - f y‖ := hb₁ (f x) (f y)
    _ ≤ L₁ * (1 + K * (1 + ‖x‖ ^ (k₁ * (k₂ + 1))) + K * (1 + ‖y‖ ^ (k₁ * (k₂ + 1)))) *
          (L₂ * (1 + ‖x‖ ^ k₂ + ‖y‖ ^ k₂) * ‖x - y‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hL₁) (hb₂ x y) (norm_nonneg _) (by positivity)
    _ = L₁ * L₂ *
          ((1 + K * (1 + ‖x‖ ^ (k₁ * (k₂ + 1))) + K * (1 + ‖y‖ ^ (k₁ * (k₂ + 1)))) *
            (1 + ‖x‖ ^ k₂ + ‖y‖ ^ k₂)) * ‖x - y‖ := by ring
    _ ≤ L₁ * L₂ * ((3 + 14 * K) * (1 + ‖x‖ ^ M + ‖y‖ ^ M)) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hcross x y) (mul_nonneg hL₁ hL₂)) (norm_nonneg (x - y))
    _ = (L₁ * L₂ * (3 + 14 * K)) * (1 + ‖x‖ ^ M + ‖y‖ ^ M) * ‖x - y‖ := by ring

/-- Pointwise sum of finite-order pseudo-Lipschitz maps is pseudo-Lipschitz of finite order. -/
theorem IsPseudoLipschitzFiniteOrder.add {f g : E → F}
    (hf : IsPseudoLipschitzFiniteOrder f) (hg : IsPseudoLipschitzFiniteOrder g) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ f x + g x) := by
  obtain ⟨k₁, hf₁⟩ := hf
  obtain ⟨k₂, hg₂⟩ := hg
  exact ⟨max k₁ k₂, (hf₁.mono (le_max_left k₁ k₂)).add (hg₂.mono (le_max_right k₁ k₂))⟩

/-- Pointwise negation preserves finite-order pseudo-Lipschitz regularity. -/
theorem IsPseudoLipschitzFiniteOrder.neg {f : E → F} (hf : IsPseudoLipschitzFiniteOrder f) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ -f x) := by
  obtain ⟨k, hfk⟩ := hf
  exact ⟨k, hfk.neg⟩

/-- Pointwise difference of finite-order pseudo-Lipschitz maps is pseudo-Lipschitz of finite
order. -/
theorem IsPseudoLipschitzFiniteOrder.sub {f g : E → F}
    (hf : IsPseudoLipschitzFiniteOrder f) (hg : IsPseudoLipschitzFiniteOrder g) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves finite-order pseudo-Lipschitz regularity. -/
theorem IsPseudoLipschitzFiniteOrder.smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 F]
    [IsBoundedSMul 𝕜 F] (c : 𝕜) {f : E → F} (hf : IsPseudoLipschitzFiniteOrder f) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ c • f x) := by
  obtain ⟨k, hfk⟩ := hf
  exact ⟨k, hfk.smul c⟩

/-- Scalar multiplication on `ℝ` preserves finite-order pseudo-Lipschitz regularity. -/
theorem IsPseudoLipschitzFiniteOrder.const_mul (c : ℝ) {f : E → ℝ}
    (hf : IsPseudoLipschitzFiniteOrder f) : IsPseudoLipschitzFiniteOrder (fun x ↦ c * f x) :=
  hf.smul c

/-- Pointwise product of real-valued finite-order pseudo-Lipschitz maps is pseudo-Lipschitz of
finite order. -/
theorem IsPseudoLipschitzFiniteOrder.mul {f g : E → ℝ}
    (hf : IsPseudoLipschitzFiniteOrder f) (hg : IsPseudoLipschitzFiniteOrder g) :
    IsPseudoLipschitzFiniteOrder (fun x ↦ f x * g x) := by
  obtain ⟨k₁, hf₁⟩ := hf
  obtain ⟨k₂, hg₂⟩ := hg
  exact ⟨k₁ + k₂ + 1, hf₁.mul hg₂⟩

end BasicClosure

/-! ### Polynomial Growth, Regularity, and Product Families -/

section RegularityAndFamilies

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Every pseudo-Lipschitz map has polynomial growth in the sense of
`ProbabilityTheory.HasPolynomialGrowth`. -/
theorem IsPseudoLipschitz.hasPolynomialGrowth {k : ℕ} {f : E → F}
    (hf : IsPseudoLipschitz k f) : ProbabilityTheory.HasPolynomialGrowth f := by
  obtain ⟨C, hC, hb⟩ := hf.exists_norm_le_one_add_pow
  exact ⟨C, k + 1, hC, hb⟩

/-- Every finite-order pseudo-Lipschitz map has polynomial growth in the sense of
`ProbabilityTheory.HasPolynomialGrowth`. -/
theorem IsPseudoLipschitzFiniteOrder.hasPolynomialGrowth {f : E → F}
    (hf : IsPseudoLipschitzFiniteOrder f) : ProbabilityTheory.HasPolynomialGrowth f := by
  obtain ⟨k, hfk⟩ := hf
  exact hfk.hasPolynomialGrowth

/-- An order-`k` pseudo-Lipschitz map is Lipschitz on every closed ball `Metric.closedBall x₀ r`.
-/
theorem IsPseudoLipschitz.lipschitzOnWith_closedBall {k : ℕ} {f : E → F}
    (hf : IsPseudoLipschitz k f) (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.closedBall x₀ r) := by
  obtain ⟨L, hL, hb⟩ := hf
  set R : ℝ := ‖x₀‖ + r
  have hR : 0 ≤ R := add_nonneg (norm_nonneg x₀) hr
  let K : ℝ≥0 := ⟨L * (1 + 2 * R ^ k), by positivity⟩
  refine ⟨K, ?_⟩
  intro x hx y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  have hxR : ‖x‖ ≤ R := by
    have hdx : ‖x - x₀‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm_sub] using hx
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ r + ‖x₀‖ := by linarith
      _ = R := add_comm r ‖x₀‖
  have hyR : ‖y‖ ≤ R := by
    have hdy : ‖y - x₀‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm_sub] using hy
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ r + ‖x₀‖ := by linarith
      _ = R := add_comm r ‖x₀‖
  have hxk : ‖x‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg x) hxR k
  have hyk : ‖y‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg y) hyR k
  have hK : (K : ℝ) = L * (1 + 2 * R ^ k) := rfl
  rw [dist_eq_norm_sub, dist_eq_norm_sub, hK]
  calc ‖f x - f y‖ ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := hb x y
    _ ≤ L * (1 + 2 * R ^ k) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hL) (norm_nonneg (x - y))

/-- Every order-`k` pseudo-Lipschitz map is continuous. -/
theorem IsPseudoLipschitz.continuous {k : ℕ} {f : E → F}
    (hf : IsPseudoLipschitz k f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨K, hK⟩ := hf.lipschitzOnWith_closedBall x₀ zero_le_one
  exact (hK.continuousOn.continuousAt (Metric.closedBall_mem_nhds x₀ zero_lt_one))

/-- Every finite-order pseudo-Lipschitz map is continuous. -/
theorem IsPseudoLipschitzFiniteOrder.continuous {f : E → F}
    (hf : IsPseudoLipschitzFiniteOrder f) : Continuous f := by
  obtain ⟨k, hfk⟩ := hf
  exact hfk.continuous

/-- Every order-`k` pseudo-Lipschitz map is Borel measurable when the domain has
`OpensMeasurableSpace` and the codomain carries its `BorelSpace` σ-algebra. -/
theorem IsPseudoLipschitz.measurable [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace F] [BorelSpace F] {k : ℕ} {f : E → F}
    (hf : IsPseudoLipschitz k f) : Measurable f :=
  hf.continuous.measurable

/-- Every finite-order pseudo-Lipschitz map is Borel measurable. -/
theorem IsPseudoLipschitzFiniteOrder.measurable [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace F] [BorelSpace F] {f : E → F}
    (hf : IsPseudoLipschitzFiniteOrder f) : Measurable f :=
  hf.continuous.measurable

/-- A family `φ : α × E → F` over a finite type `α` whose slices `x ↦ φ (a, x)` are all
order-`k` pseudo-Lipschitz admits a uniform pseudo-Lipschitz constant `L ≥ 0` across `a : α`. -/
theorem IsPseudoLipschitz.exists_uniform_bound_of_finite {α : Type*} [Finite α]
    {k : ℕ} {φ : α × E → F} (hφ : ∀ a : α, IsPseudoLipschitz k (fun x ↦ φ (a, x))) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (a : α) (x y : E), ‖φ (a, x) - φ (a, y)‖ ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  choose L hL0 hLb using hφ
  refine ⟨∑ a : α, L a, Finset.sum_nonneg fun a _ ↦ hL0 a, fun a x y ↦ ?_⟩
  have haL : L a ≤ ∑ b : α, L b :=
    Finset.single_le_sum (fun b _ ↦ hL0 b) (Finset.mem_univ a)
  have hnonneg : 0 ≤ (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := by positivity
  calc ‖φ (a, x) - φ (a, y)‖
      ≤ L a * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := hLb a x y
    _ = L a * ((1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖) := mul_assoc _ _ _
    _ ≤ (∑ b : α, L b) * ((1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_right haL hnonneg
    _ = (∑ b : α, L b) * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖ := (mul_assoc _ _ _).symm

/-- A family `φ : α × E → F` over a finite type `α` whose slices `x ↦ φ (a, x)` are
pseudo-Lipschitz of possibly varying orders `k a` admits a uniform order `m : ℕ` and constant
`L ≥ 0` across `a : α`. -/
theorem IsPseudoLipschitz.exists_uniform_order_bound_of_finite {α : Type*} [Finite α]
    {k : α → ℕ} {φ : α × E → F} (hφ : ∀ a : α, IsPseudoLipschitz (k a) (fun x ↦ φ (a, x))) :
    ∃ (m : ℕ) (L : ℝ), 0 ≤ L ∧
      ∀ (a : α) (x y : E), ‖φ (a, x) - φ (a, y)‖ ≤ L * (1 + ‖x‖ ^ m + ‖y‖ ^ m) * ‖x - y‖ := by
  have : Fintype α := Fintype.ofFinite α
  let m : ℕ := Finset.univ.sup k
  have hm : ∀ a : α, IsPseudoLipschitz m (fun x ↦ φ (a, x)) := fun a ↦
    (hφ a).mono (Finset.le_sup (Finset.mem_univ a))
  exact ⟨m, IsPseudoLipschitz.exists_uniform_bound_of_finite hm⟩

/-- A family `φ : α × E → F` over a finite type `α` whose slices `x ↦ φ (a, x)` are all
finite-order pseudo-Lipschitz admits a uniform order `m : ℕ` and constant `L ≥ 0` across
`a : α`. -/
theorem IsPseudoLipschitzFiniteOrder.exists_uniform_bound_of_finite {α : Type*} [Finite α]
    {φ : α × E → F}
    (hφ : ∀ a : α, IsPseudoLipschitzFiniteOrder (fun x ↦ φ (a, x))) :
    ∃ (m : ℕ) (L : ℝ), 0 ≤ L ∧
      ∀ (a : α) (x y : E), ‖φ (a, x) - φ (a, y)‖ ≤ L * (1 + ‖x‖ ^ m + ‖y‖ ^ m) * ‖x - y‖ := by
  choose k hk using hφ
  exact IsPseudoLipschitz.exists_uniform_order_bound_of_finite hk

end RegularityAndFamilies

/-! ### Empirical-Measure Stability Under `L²` and Hamming Convergence in Probability -/

section EmpiricalStability

private lemma empiricalAvg_sub_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → ℝ} {k : ℕ} {L : ℝ}
    (hb : ∀ x y : E, |φ x - φ y| ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖)
    {N : ℕ} (x y : Fin N → E) :
    ((N : ℝ)⁻¹ * ∑ i : Fin N, φ (x i) - (N : ℝ)⁻¹ * ∑ i : Fin N, φ (y i)) ^ 2 ≤
      L ^ 2 *
        (3 * (1 + (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i‖ ^ (2 * k) +
          (N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i‖ ^ (2 * k))) *
        ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - y i‖ ^ 2) := by
  set c : ℝ := (N : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  have hdiff : |c * ∑ i : Fin N, φ (x i) - c * ∑ i : Fin N, φ (y i)| ≤
      c * ∑ i : Fin N, L * (1 + ‖x i‖ ^ k + ‖y i‖ ^ k) * ‖x i - y i‖ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc, ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hb (x i) (y i))) hc
  have hcs : (∑ i : Fin N, (1 + ‖x i‖ ^ k + ‖y i‖ ^ k) * ‖x i - y i‖) ^ 2 ≤
      (∑ i : Fin N, (1 + ‖x i‖ ^ k + ‖y i‖ ^ k) ^ 2) * ∑ i : Fin N, ‖x i - y i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hsum3 := avg_const_add_norm_pow_sq_le 1 k N x y
  rw [one_pow] at hsum3
  have hsq1 : (c * ∑ i : Fin N, φ (x i) - c * ∑ i : Fin N, φ (y i)) ^ 2 ≤
      (c * ∑ i : Fin N, L * (1 + ‖x i‖ ^ k + ‖y i‖ ^ k) * ‖x i - y i‖) ^ 2 := by
    rw [← sq_abs (c * ∑ i : Fin N, φ (x i) - c * ∑ i : Fin N, φ (y i))]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hxy_nonneg : 0 ≤ c * ∑ i : Fin N, ‖x i - y i‖ ^ 2 :=
    mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc (c * ∑ i : Fin N, φ (x i) - c * ∑ i : Fin N, φ (y i)) ^ 2
      ≤ (c * ∑ i : Fin N, L * (1 + ‖x i‖ ^ k + ‖y i‖ ^ k) * ‖x i - y i‖) ^ 2 := hsq1
    _ = L ^ 2 * (c ^ 2 * (∑ i : Fin N, (1 + ‖x i‖ ^ k + ‖y i‖ ^ k) * ‖x i - y i‖) ^ 2) := by
        have hfac : (∑ i : Fin N, L * (1 + ‖x i‖ ^ k + ‖y i‖ ^ k) * ‖x i - y i‖) =
            L * ∑ i : Fin N, (1 + ‖x i‖ ^ k + ‖y i‖ ^ k) * ‖x i - y i‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfac]; ring
    _ ≤ L ^ 2 * (c ^ 2 *
          ((∑ i : Fin N, (1 + ‖x i‖ ^ k + ‖y i‖ ^ k) ^ 2) * ∑ i : Fin N, ‖x i - y i‖ ^ 2)) := by
        gcongr
    _ = L ^ 2 * (c * ∑ i : Fin N, (1 + ‖x i‖ ^ k + ‖y i‖ ^ k) ^ 2) *
          (c * ∑ i : Fin N, ‖x i - y i‖ ^ 2) := by ring
    _ ≤ L ^ 2 * (3 * (1 + c * ∑ i : Fin N, ‖x i‖ ^ (2 * k) +
          c * ∑ i : Fin N, ‖y i‖ ^ (2 * k))) * (c * ∑ i : Fin N, ‖x i - y i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum3 (sq_nonneg L)) hxy_nonneg

/-- **Empirical-average stability under `L²` convergence in probability.** Let `X, Y` be two
`Fin (N n)`-indexed ensembles in a seminormed space `E` whose average squared discrepancy
`(N n)⁻¹ ∑ i ‖X n i - Y n i‖²` converges to `0` in `P`-measure along a filter `l`, and suppose
the empirical `2k`-th moments of `X` and `Y` are bounded in probability along `l`. Then for any
order-`k` pseudo-Lipschitz test function `φ : E → ℝ`, the difference of empirical averages
`|(N n)⁻¹ ∑ i φ (X n i) - (N n)⁻¹ ∑ i φ (Y n i)|` converges to `0` in `P`-measure. -/
theorem tendstoInMeasure_empiricalAvg_sub_of_isPseudoLipschitz
    {Ω E ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {X Y : (n : ι) → Fin (N n) → Ω → E} {φ : E → ℝ} {k : ℕ}
    (hφ : IsPseudoLipschitz k φ)
    (hXY : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω - Y n i ω‖ ^ 2) l 0)
    (hX_bd : ∃ B > 0,
      Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ (2 * k)})
        l (𝓝 0))
    (hY_bd : ∃ B > 0,
      Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖Y n i ω‖ ^ (2 * k)})
        l (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ |(N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (X n i ω) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (Y n i ω)|) l 0 := by
  obtain ⟨L, _, hbound⟩ := hφ
  obtain ⟨BX, hBX_pos, hBX⟩ := hX_bd
  obtain ⟨BY, _, hBY⟩ := hY_bd
  set B : ℝ := max BX BY
  have hB_pos : 0 < B := lt_max_of_lt_left hBX_pos
  have hBX_mono : Tendsto
      (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ (2 * k)}) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBX (fun _ ↦ zero_le)
      fun n ↦ measure_mono fun ω (hω : B ≤ _) ↦ (le_max_left BX BY).trans hω
  have hBY_mono : Tendsto
      (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖Y n i ω‖ ^ (2 * k)}) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBY (fun _ ↦ zero_le)
      fun n ↦ measure_mono fun ω (hω : B ≤ _) ↦ (le_max_right BX BY).trans hω
  rw [tendstoInMeasure_iff_norm] at hXY ⊢
  intro ε hε
  set K : ℝ := L ^ 2 * (3 * (1 + 2 * B)) + 1
  have hK : 0 < K := by
    have h1 : 0 ≤ L ^ 2 * (3 * (1 + 2 * B)) := mul_nonneg (sq_nonneg L) (by linarith)
    linarith
  set δ : ℝ := ε ^ 2 / K
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) hK
  refine tendsto_add_three_zero hBX_mono hBY_mono (hXY δ hδ) fun n ↦ ?_
  have hsub :
      {ω | ε ≤ ‖|(N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (X n i ω) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (Y n i ω)| - (0 : Ω → ℝ) ω‖} ⊆
      {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ (2 * k)} ∪
      {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖Y n i ω‖ ^ (2 * k)} ∪
      {ω | δ ≤ ‖(N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω - Y n i ω‖ ^ 2 - (0 : Ω → ℝ) ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_abs] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    rcases hnot with ⟨⟨hXlt, hYlt⟩, hXYlt⟩
    rw [Pi.zero_apply, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      at hXYlt
    have hsq := empiricalAvg_sub_sq_le (fun a b ↦ by
      simpa only [Real.norm_eq_abs] using hbound a b) (fun i ↦ X n i ω) (fun i ↦ Y n i ω)
    have hcoeff : L ^ 2 * (3 * (1 + (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ (2 * k) +
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖Y n i ω‖ ^ (2 * k))) < K := by
      have h3 : 3 * (1 + (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ (2 * k) +
          (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖Y n i ω‖ ^ (2 * k)) ≤ 3 * (1 + 2 * B) := by linarith
      linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg L)]
    have hdiff_nn : 0 ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω - Y n i ω‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hlt :
        ((N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (X n i ω) -
          (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (Y n i ω)) ^ 2 < ε ^ 2 := by
      calc ((N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (X n i ω) -
            (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (Y n i ω)) ^ 2
          ≤ L ^ 2 * (3 * (1 + (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ (2 * k) +
              (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖Y n i ω‖ ^ (2 * k))) *
            ((N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω - Y n i ω‖ ^ 2) := hsq
        _ ≤ K * ((N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω - Y n i ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff.le hdiff_nn
        _ < K * δ := mul_lt_mul_of_pos_left hXYlt hK
        _ = ε ^ 2 := mul_div_cancel₀ (ε ^ 2) hK.ne'
    rw [← sq_abs] at hlt
    linarith [lt_of_pow_lt_pow_left₀ 2 hε.le hlt]
  calc P {ω | ε ≤ ‖|(N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (X n i ω) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (Y n i ω)| - (0 : Ω → ℝ) ω‖}
      ≤ P ({ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ (2 * k)} ∪
          {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖Y n i ω‖ ^ (2 * k)} ∪
          {ω | δ ≤ ‖(N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω - Y n i ω‖ ^ 2 -
            (0 : Ω → ℝ) ω‖}) := measure_mono hsub
    _ ≤ P ({ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ (2 * k)} ∪
          {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖Y n i ω‖ ^ (2 * k)}) +
        P {ω | δ ≤ ‖(N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω - Y n i ω‖ ^ 2 -
          (0 : Ω → ℝ) ω‖} := measure_union_le _ _
    _ ≤ P {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ (2 * k)} +
        P {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖Y n i ω‖ ^ (2 * k)} +
        P {ω | δ ≤ ‖(N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω - Y n i ω‖ ^ 2 -
          (0 : Ω → ℝ) ω‖} := by gcongr; exact measure_union_le _ _

/-- Finite-order variant of `MeasureTheory.tendstoInMeasure_empiricalAvg_sub_of_isPseudoLipschitz`
under bounded-in-probability empirical moments of all even orders. -/
theorem tendstoInMeasure_empiricalAvg_sub_of_isPseudoLipschitzFiniteOrder
    {Ω E ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {X Y : (n : ι) → Fin (N n) → Ω → E} {φ : E → ℝ}
    (hφ : IsPseudoLipschitzFiniteOrder φ)
    (hXY : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω - Y n i ω‖ ^ 2) l 0)
    (hX_bd : ∀ m : ℕ, ∃ B > 0,
      Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ (2 * m)})
        l (𝓝 0))
    (hY_bd : ∀ m : ℕ, ∃ B > 0,
      Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖Y n i ω‖ ^ (2 * m)})
        l (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ |(N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (X n i ω) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (Y n i ω)|) l 0 := by
  obtain ⟨k, hfk⟩ := hφ
  exact tendstoInMeasure_empiricalAvg_sub_of_isPseudoLipschitz hfk hXY (hX_bd k) (hY_bd k)

/-- Empirical-measure integral form of
`MeasureTheory.tendstoInMeasure_empiricalAvg_sub_of_isPseudoLipschitz` using
`TauCeti.Probability.empiricalFiniteMeasure`. -/
theorem tendstoInMeasure_integral_empiricalFiniteMeasure_sub_of_isPseudoLipschitz
    {Ω E ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {N : ι → ℕ}
    {X Y : (n : ι) → Fin (N n) → Ω → E} {φ : E → ℝ} {k : ℕ}
    (hφ : IsPseudoLipschitz k φ)
    (hXY : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω - Y n i ω‖ ^ 2) l 0)
    (hX_bd : ∃ B > 0,
      Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ (2 * k)})
        l (𝓝 0))
    (hY_bd : ∃ B > 0,
      Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖Y n i ω‖ ^ (2 * k)})
        l (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦
        ∫ y, φ y ∂(TauCeti.Probability.empiricalFiniteMeasure (fun i ↦ X n i ω) : Measure E) -
        ∫ y, φ y ∂(TauCeti.Probability.empiricalFiniteMeasure (fun i ↦ Y n i ω) : Measure E))
      l 0 := by
  have hsm : StronglyMeasurable φ := hφ.continuous.measurable.stronglyMeasurable
  have heq : (fun n ω ↦
      ∫ y, φ y ∂(TauCeti.Probability.empiricalFiniteMeasure (fun i ↦ X n i ω) : Measure E) -
      ∫ y, φ y ∂(TauCeti.Probability.empiricalFiniteMeasure (fun i ↦ Y n i ω) : Measure E)) =
      fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (X n i ω) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (Y n i ω) := by
    ext n ω
    rw [TauCeti.Probability.integral_empiricalFiniteMeasure hsm,
      TauCeti.Probability.integral_empiricalFiniteMeasure hsm]
    simp only [Fintype.card_fin, smul_eq_mul]
  rw [heq, ← tendstoInMeasure_abs_zero_iff]
  exact tendstoInMeasure_empiricalAvg_sub_of_isPseudoLipschitz hφ hXY hX_bd hY_bd

private lemma empiricalAvg_prod_sub_bound {α E : Type*} [DecidableEq α]
    [SeminormedAddCommGroup E] {φ : α × E → ℝ} {k : ℕ} {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hb : ∀ (a : α) (x y : E), |φ (a, x) - φ (a, y)| ≤ L * (1 + ‖x‖ ^ k + ‖y‖ ^ k) * ‖x - y‖)
    (hg : ∀ (a : α) (x : E), |φ (a, x)| ≤ C * (1 + ‖x‖ ^ (k + 1)))
    {N : ℕ} (a b : Fin N → α) (u v : Fin N → E) :
    ∃ T₁ T₂ : ℝ, 0 ≤ T₁ ∧ 0 ≤ T₂ ∧
      |(N : ℝ)⁻¹ * ∑ i : Fin N, φ (a i, u i) - (N : ℝ)⁻¹ * ∑ i : Fin N, φ (b i, v i)| ≤
        T₁ + T₂ ∧
      T₁ ^ 2 ≤ L ^ 2 *
        (3 * (3 + (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ ^ (2 * (k + 1)) +
          (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i‖ ^ (2 * (k + 1)))) *
        ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i - v i‖ ^ 2) ∧
      T₂ ^ 2 ≤ C ^ 2 *
        ((N : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin N ↦ a i ≠ b i).card : ℝ)) *
        (3 * (4 + (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ ^ (2 * (k + 1)) +
          (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i‖ ^ (2 * (k + 1)))) := by
  set c : ℝ := (N : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  let ind : Fin N → ℝ := fun i ↦ if a i ≠ b i then 1 else 0
  let t₁ : Fin N → ℝ := fun i ↦ L * (1 + ‖u i‖ ^ k + ‖v i‖ ^ k) * ‖u i - v i‖
  let t₂ : Fin N → ℝ := fun i ↦ ind i * (C * (2 + ‖u i‖ ^ (k + 1) + ‖v i‖ ^ (k + 1)))
  refine ⟨c * ∑ i : Fin N, t₁ i, c * ∑ i : Fin N, t₂ i, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg hc (Finset.sum_nonneg fun i _ ↦ by positivity)
  · refine mul_nonneg hc (Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (by positivity))
    dsimp only [ind]; split_ifs <;> norm_num
  · have hpt : ∀ i : Fin N, |φ (a i, u i) - φ (b i, v i)| ≤ t₁ i + t₂ i := fun i ↦ by
      have ht1_nn : 0 ≤ t₁ i := by positivity
      have ht2_nn : 0 ≤ t₂ i := mul_nonneg (by dsimp only [ind]; split_ifs <;> norm_num)
        (by positivity)
      by_cases hab : a i = b i
      · have h1 : |φ (a i, u i) - φ (b i, v i)| ≤ t₁ i := by
          simpa only [hab, t₁] using hb (b i) (u i) (v i)
        linarith
      · have h2 : |φ (a i, u i) - φ (b i, v i)| ≤ t₂ i := by
          have hind : ind i = 1 := by
            dsimp only [ind]; split_ifs with h
            · rfl
            · exact absurd (not_not.mp h) hab
          dsimp only [t₂]
          rw [hind, one_mul]
          calc |φ (a i, u i) - φ (b i, v i)|
              ≤ |φ (a i, u i)| + |φ (b i, v i)| := abs_sub _ _
            _ ≤ C * (1 + ‖u i‖ ^ (k + 1)) + C * (1 + ‖v i‖ ^ (k + 1)) :=
                add_le_add (hg (a i) (u i)) (hg (b i) (v i))
            _ = C * (2 + ‖u i‖ ^ (k + 1) + ‖v i‖ ^ (k + 1)) := by ring
        linarith
    calc |c * ∑ i : Fin N, φ (a i, u i) - c * ∑ i : Fin N, φ (b i, v i)|
        = c * |∑ i : Fin N, (φ (a i, u i) - φ (b i, v i))| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hc, Finset.sum_sub_distrib]
      _ ≤ c * ∑ i : Fin N, |φ (a i, u i) - φ (b i, v i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc
      _ ≤ c * ∑ i : Fin N, (t₁ i + t₂ i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) hc
      _ = c * ∑ i : Fin N, t₁ i + c * ∑ i : Fin N, t₂ i := by
          rw [Finset.sum_add_distrib, mul_add]
  · have hcs1 : (∑ i : Fin N, (1 + ‖u i‖ ^ k + ‖v i‖ ^ k) * ‖u i - v i‖) ^ 2 ≤
        (∑ i : Fin N, (1 + ‖u i‖ ^ k + ‖v i‖ ^ k) ^ 2) * ∑ i : Fin N, ‖u i - v i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hsum_raw := avg_const_add_norm_pow_sq_le 1 k N u v
    have hpow_u := avg_pow_le_one_add_avg_pow (by omega : 2 * k ≤ 2 * (k + 1)) N u
    have hpow_v := avg_pow_le_one_add_avg_pow (by omega : 2 * k ≤ 2 * (k + 1)) N v
    have hsum1 : c * ∑ i : Fin N, (1 + ‖u i‖ ^ k + ‖v i‖ ^ k) ^ 2 ≤
        3 * (3 + c * ∑ i : Fin N, ‖u i‖ ^ (2 * (k + 1)) +
          c * ∑ i : Fin N, ‖v i‖ ^ (2 * (k + 1))) := by
      linarith
    have huv_nn : 0 ≤ c * ∑ i : Fin N, ‖u i - v i‖ ^ 2 :=
      mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc (c * ∑ i : Fin N, t₁ i) ^ 2
        = L ^ 2 * (c ^ 2 * (∑ i : Fin N, (1 + ‖u i‖ ^ k + ‖v i‖ ^ k) * ‖u i - v i‖) ^ 2) := by
          have hfac : (∑ i : Fin N, t₁ i) =
              L * ∑ i : Fin N, (1 + ‖u i‖ ^ k + ‖v i‖ ^ k) * ‖u i - v i‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [t₁]; ring
          rw [hfac]; ring
      _ ≤ L ^ 2 * (c ^ 2 *
            ((∑ i : Fin N, (1 + ‖u i‖ ^ k + ‖v i‖ ^ k) ^ 2) * ∑ i : Fin N, ‖u i - v i‖ ^ 2)) := by
          gcongr
      _ = L ^ 2 * (c * ∑ i : Fin N, (1 + ‖u i‖ ^ k + ‖v i‖ ^ k) ^ 2) *
            (c * ∑ i : Fin N, ‖u i - v i‖ ^ 2) := by ring
      _ ≤ L ^ 2 * (3 * (3 + c * ∑ i : Fin N, ‖u i‖ ^ (2 * (k + 1)) +
            c * ∑ i : Fin N, ‖v i‖ ^ (2 * (k + 1)))) * (c * ∑ i : Fin N, ‖u i - v i‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum1 (sq_nonneg L)) huv_nn
  · have hcs2 : (∑ i : Fin N, ind i * (2 + ‖u i‖ ^ (k + 1) + ‖v i‖ ^ (k + 1))) ^ 2 ≤
        (∑ i : Fin N, ind i ^ 2) * ∑ i : Fin N, (2 + ‖u i‖ ^ (k + 1) + ‖v i‖ ^ (k + 1)) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hind_sq : ∑ i : Fin N, ind i ^ 2 =
        ((Finset.univ.filter fun i : Fin N ↦ a i ≠ b i).card : ℝ) := by
      have hpt : ∀ i : Fin N, ind i ^ 2 = if a i ≠ b i then (1 : ℝ) else 0 := fun i ↦ by
        dsimp only [ind]; split_ifs <;> norm_num
      simp_rw [hpt, Finset.sum_boole]
    have hsum2 := avg_const_add_norm_pow_sq_le 2 (k + 1) N u v
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hsum2
    have hcard_nn :
        0 ≤ C ^ 2 * (c * ((Finset.univ.filter fun i : Fin N ↦ a i ≠ b i).card : ℝ)) :=
      mul_nonneg (sq_nonneg C) (mul_nonneg hc (Nat.cast_nonneg _))
    calc (c * ∑ i : Fin N, t₂ i) ^ 2
        = C ^ 2 * (c ^ 2 *
            (∑ i : Fin N, ind i * (2 + ‖u i‖ ^ (k + 1) + ‖v i‖ ^ (k + 1))) ^ 2) := by
          have hfac : (∑ i : Fin N, t₂ i) =
              C * ∑ i : Fin N, ind i * (2 + ‖u i‖ ^ (k + 1) + ‖v i‖ ^ (k + 1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [t₂]; ring
          rw [hfac]; ring
      _ ≤ C ^ 2 * (c ^ 2 * ((∑ i : Fin N, ind i ^ 2) *
            ∑ i : Fin N, (2 + ‖u i‖ ^ (k + 1) + ‖v i‖ ^ (k + 1)) ^ 2)) := by gcongr
      _ = C ^ 2 * (c * ((Finset.univ.filter fun i : Fin N ↦ a i ≠ b i).card : ℝ)) *
            (c * ∑ i : Fin N, (2 + ‖u i‖ ^ (k + 1) + ‖v i‖ ^ (k + 1)) ^ 2) := by
          rw [hind_sq]; ring
      _ ≤ C ^ 2 * (c * ((Finset.univ.filter fun i : Fin N ↦ a i ≠ b i).card : ℝ)) *
            (3 * (4 + c * ∑ i : Fin N, ‖u i‖ ^ (2 * (k + 1)) +
              c * ∑ i : Fin N, ‖v i‖ ^ (2 * (k + 1)))) :=
          mul_le_mul_of_nonneg_left hsum2 hcard_nn

/-- **Paired discrete-normed empirical-average stability under Hamming and `L²` convergence in
probability.** Let `α` be a finite discrete index type, `E` a seminormed space, `φ : α × E → ℝ`
a test function whose slice `x ↦ φ (a, x)` is pseudo-Lipschitz of order `k` for each `a : α`, and
`(A, U)` and `(B, V)` two `Fin (N n)`-indexed ensembles in `α × E`. Suppose that:
- the normalized Hamming discrepancy `(N n)⁻¹ * #{i | A n i ω ≠ B n i ω}` converges to `0` in
  `P`-measure along `l`;
- the average squared normed discrepancy `(N n)⁻¹ * ∑ i ‖U n i ω - V n i ω‖ ^ 2` converges to
  `0` in `P`-measure along `l`;
- the empirical `2(k + 1)`-th moments of `U` and `V` are bounded in probability along `l`.
Then the empirical-average difference
`|(N n)⁻¹ * ∑ i φ (A n i ω, U n i ω) - (N n)⁻¹ * ∑ i φ (B n i ω, V n i ω)|` converges to `0` in
`P`-measure. -/
theorem tendstoInMeasure_empiricalAvg_prod_sub_of_isPseudoLipschitz
    {Ω α E ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Finite α] [DecidableEq α] [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {A B : (n : ι) → Fin (N n) → Ω → α}
    {U V : (n : ι) → Fin (N n) → Ω → E}
    {φ : α × E → ℝ} {k : ℕ}
    (hφ : ∀ a : α, IsPseudoLipschitz k (fun x ↦ φ (a, x)))
    (hAB : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ *
        ((Finset.univ.filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ)) l 0)
    (hUV : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω - V n i ω‖ ^ 2) l 0)
    (hU_bd : ∃ M > 0,
      Tendsto
        (fun n ↦ P {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1))})
        l (𝓝 0))
    (hV_bd : ∃ M > 0,
      Tendsto
        (fun n ↦ P {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1))})
        l (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ |(N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (A n i ω, U n i ω) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (B n i ω, V n i ω)|) l 0 := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨L, hL, hL_bd⟩ := IsPseudoLipschitz.exists_uniform_bound_of_finite hφ
  set C0 : ℝ := ∑ a : α, |φ (a, 0)|
  set C : ℝ := C0 + 4 * L
  have hC : 0 ≤ C := by positivity
  have hC_bd : ∀ (a : α) (x : E), |φ (a, x)| ≤ C * (1 + ‖x‖ ^ (k + 1)) := fun a x ↦ by
    have ha0 : |φ (a, 0)| ≤ C0 :=
      Finset.single_le_sum (fun b _ ↦ abs_nonneg (φ (b, 0))) (Finset.mem_univ a)
    have h1 := norm_le_of_pseudoLipschitz_bound hL (hL_bd a) x
    simp only [Real.norm_eq_abs] at h1
    have hpow : 0 ≤ 1 + ‖x‖ ^ (k + 1) := by positivity
    calc |φ (a, x)| ≤ (|φ (a, 0)| + 4 * L) * (1 + ‖x‖ ^ (k + 1)) := h1
      _ ≤ C * (1 + ‖x‖ ^ (k + 1)) := mul_le_mul_of_nonneg_right (by linarith) hpow
  obtain ⟨MU, hMU_pos, hMU⟩ := hU_bd
  obtain ⟨MV, _, hMV⟩ := hV_bd
  set M : ℝ := max MU MV
  have hM_pos : 0 < M := lt_max_of_lt_left hMU_pos
  have hMU_mono : Tendsto
      (fun n ↦ P {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1))})
      l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMU (fun _ ↦ zero_le)
      fun n ↦ measure_mono fun ω (hω : M ≤ _) ↦ (le_max_left MU MV).trans hω
  have hMV_mono : Tendsto
      (fun n ↦ P {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1))})
      l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMV (fun _ ↦ zero_le)
      fun n ↦ measure_mono fun ω (hω : M ≤ _) ↦ (le_max_right MU MV).trans hω
  rw [tendstoInMeasure_iff_norm] at hAB hUV ⊢
  intro ε hε
  set K₁ : ℝ := L ^ 2 * (3 * (3 + 2 * M)) + 1
  set K₂ : ℝ := C ^ 2 * (3 * (4 + 2 * M)) + 1
  have hK₁ : 0 < K₁ := by
    have h1 : 0 ≤ L ^ 2 * (3 * (3 + 2 * M)) := mul_nonneg (sq_nonneg L) (by linarith)
    linarith
  have hK₂ : 0 < K₂ := by
    have h1 : 0 ≤ C ^ 2 * (3 * (4 + 2 * M)) := mul_nonneg (sq_nonneg C) (by linarith)
    linarith
  set δ₁ : ℝ := (ε / 2) ^ 2 / K₁
  set δ₂ : ℝ := (ε / 2) ^ 2 / K₂
  have hδ₁ : 0 < δ₁ := div_pos (sq_pos_of_pos (half_pos hε)) hK₁
  have hδ₂ : 0 < δ₂ := div_pos (sq_pos_of_pos (half_pos hε)) hK₂
  refine tendsto_add_four_zero hMU_mono hMV_mono (hUV δ₁ hδ₁) (hAB δ₂ hδ₂) fun n ↦ ?_
  have hsub :
      {ω | ε ≤ ‖|(N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (A n i ω, U n i ω) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (B n i ω, V n i ω)| - (0 : Ω → ℝ) ω‖} ⊆
      {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1))} ∪
      {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1))} ∪
      {ω | δ₁ ≤ ‖(N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω - V n i ω‖ ^ 2 - (0 : Ω → ℝ) ω‖} ∪
      {ω | δ₂ ≤ ‖(N n : ℝ)⁻¹ *
        ((Finset.univ.filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ) -
        (0 : Ω → ℝ) ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_abs] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    rcases hnot with ⟨⟨⟨hUlt, hVlt⟩, hUVlt⟩, hABlt⟩
    rw [Pi.zero_apply, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      at hUVlt
    rw [Pi.zero_apply, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))] at hABlt
    obtain ⟨T₁, T₂, _, _, hle, hT₁sq, hT₂sq⟩ :=
      empiricalAvg_prod_sub_bound hL hC
        (fun a x y ↦ by simpa only [Real.norm_eq_abs] using hL_bd a x y)
        hC_bd (fun i ↦ A n i ω) (fun i ↦ B n i ω) (fun i ↦ U n i ω) (fun i ↦ V n i ω)
    have hcoeff1 : L ^ 2 * (3 * (3 + (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1)) +
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1)))) < K₁ := by
      have h3 : 3 * (3 + (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1)) +
          (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1))) ≤ 3 * (3 + 2 * M) := by
        linarith
      linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg L)]
    have hcoeff2 : C ^ 2 * (3 * (4 + (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1)) +
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1)))) < K₂ := by
      have h3 : 3 * (4 + (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1)) +
          (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1))) ≤ 3 * (4 + 2 * M) := by
        linarith
      linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg C)]
    have hdiff_nn : 0 ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω - V n i ω‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hT₁_lt : T₁ < ε / 2 := by
      have hsq : T₁ ^ 2 < (ε / 2) ^ 2 := by
        calc T₁ ^ 2
            ≤ L ^ 2 * (3 * (3 + (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1)) +
                (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1)))) *
              ((N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω - V n i ω‖ ^ 2) := hT₁sq
          _ ≤ K₁ * ((N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω - V n i ω‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hcoeff1.le hdiff_nn
          _ < K₁ * δ₁ := mul_lt_mul_of_pos_left hUVlt hK₁
          _ = (ε / 2) ^ 2 := mul_div_cancel₀ _ hK₁.ne'
      exact lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le hsq
    have hT₂_lt : T₂ < ε / 2 := by
      have hsq : T₂ ^ 2 < (ε / 2) ^ 2 := by
        calc T₂ ^ 2
            ≤ C ^ 2 * ((N n : ℝ)⁻¹ *
                ((Finset.univ.filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ)) *
              (3 * (4 + (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1)) +
                (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1)))) := hT₂sq
          _ = C ^ 2 * (3 * (4 + (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1)) +
                (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1)))) *
              ((N n : ℝ)⁻¹ *
                ((Finset.univ.filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ)) := by
              ring
          _ ≤ K₂ * ((N n : ℝ)⁻¹ *
                ((Finset.univ.filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoeff2.le
                (mul_nonneg (by positivity) (Nat.cast_nonneg _))
          _ < K₂ * δ₂ := mul_lt_mul_of_pos_left hABlt hK₂
          _ = (ε / 2) ^ 2 := mul_div_cancel₀ _ hK₂.ne'
      exact lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le hsq
    linarith
  calc P {ω | ε ≤ ‖|(N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (A n i ω, U n i ω) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (B n i ω, V n i ω)| - (0 : Ω → ℝ) ω‖}
      ≤ P (({ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1))} ∪
          {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1))} ∪
          {ω | δ₁ ≤ ‖(N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω - V n i ω‖ ^ 2 -
            (0 : Ω → ℝ) ω‖}) ∪
          {ω | δ₂ ≤ ‖(N n : ℝ)⁻¹ *
            ((Finset.univ.filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ) -
            (0 : Ω → ℝ) ω‖}) := measure_mono hsub
    _ ≤ P ({ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1))} ∪
          {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1))} ∪
          {ω | δ₁ ≤ ‖(N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω - V n i ω‖ ^ 2 -
            (0 : Ω → ℝ) ω‖}) +
        P {ω | δ₂ ≤ ‖(N n : ℝ)⁻¹ *
          ((Finset.univ.filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ) -
          (0 : Ω → ℝ) ω‖} := measure_union_le _ _
    _ ≤ P ({ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1))} ∪
          {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1))}) +
        P {ω | δ₁ ≤ ‖(N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω - V n i ω‖ ^ 2 -
          (0 : Ω → ℝ) ω‖} +
        P {ω | δ₂ ≤ ‖(N n : ℝ)⁻¹ *
          ((Finset.univ.filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ) -
          (0 : Ω → ℝ) ω‖} := by gcongr; exact measure_union_le _ _
    _ ≤ P {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1))} +
        P {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1))} +
        P {ω | δ₁ ≤ ‖(N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω - V n i ω‖ ^ 2 -
          (0 : Ω → ℝ) ω‖} +
        P {ω | δ₂ ≤ ‖(N n : ℝ)⁻¹ *
          ((Finset.univ.filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ) -
          (0 : Ω → ℝ) ω‖} := by gcongr; exact measure_union_le _ _

/-- Finite-order paired discrete-normed empirical-average stability under Hamming and `L²`
convergence in probability and bounded-in-probability moments of all even orders. -/
theorem tendstoInMeasure_empiricalAvg_prod_sub_of_isPseudoLipschitzFiniteOrder
    {Ω α E ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Finite α] [DecidableEq α] [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {A B : (n : ι) → Fin (N n) → Ω → α}
    {U V : (n : ι) → Fin (N n) → Ω → E}
    {φ : α × E → ℝ}
    (hφ : ∀ a : α, IsPseudoLipschitzFiniteOrder (fun x ↦ φ (a, x)))
    (hAB : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ *
        ((Finset.univ.filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ)) l 0)
    (hUV : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω - V n i ω‖ ^ 2) l 0)
    (hU_bd : ∀ m : ℕ, ∃ M > 0,
      Tendsto (fun n ↦ P {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * m)}) l (𝓝 0))
    (hV_bd : ∀ m : ℕ, ∃ M > 0,
      Tendsto (fun n ↦ P {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * m)})
        l (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ |(N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (A n i ω, U n i ω) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (B n i ω, V n i ω)|) l 0 := by
  obtain ⟨k, L, hL, hb⟩ := IsPseudoLipschitzFiniteOrder.exists_uniform_bound_of_finite hφ
  have hφk : ∀ a : α, IsPseudoLipschitz k (fun x ↦ φ (a, x)) := fun a ↦
    ⟨L, hL, fun x y ↦ hb a x y⟩
  exact tendstoInMeasure_empiricalAvg_prod_sub_of_isPseudoLipschitz hφk hAB hUV
    (hU_bd (k + 1)) (hV_bd (k + 1))

/-- Empirical-measure integral form of
`MeasureTheory.tendstoInMeasure_empiricalAvg_prod_sub_of_isPseudoLipschitz` using
`TauCeti.Probability.empiricalFiniteMeasure`. -/
theorem tendstoInMeasure_integral_empiricalFiniteMeasure_prod_sub_of_isPseudoLipschitz
    {Ω α E ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {N : ι → ℕ}
    {A B : (n : ι) → Fin (N n) → Ω → α}
    {U V : (n : ι) → Fin (N n) → Ω → E}
    {φ : α × E → ℝ} {k : ℕ}
    (hφ : ∀ a : α, IsPseudoLipschitz k (fun x ↦ φ (a, x)))
    (hAB : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ *
        ((Finset.univ.filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ)) l 0)
    (hUV : TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω - V n i ω‖ ^ 2) l 0)
    (hU_bd : ∃ M > 0,
      Tendsto
        (fun n ↦ P {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖U n i ω‖ ^ (2 * (k + 1))})
        l (𝓝 0))
    (hV_bd : ∃ M > 0,
      Tendsto
        (fun n ↦ P {ω | M ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖V n i ω‖ ^ (2 * (k + 1))})
        l (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦
        ∫ p, φ p ∂(TauCeti.Probability.empiricalFiniteMeasure (fun i ↦ (A n i ω, U n i ω)) :
          Measure (α × E)) -
        ∫ p, φ p ∂(TauCeti.Probability.empiricalFiniteMeasure (fun i ↦ (B n i ω, V n i ω)) :
          Measure (α × E))) l 0 := by
  have : Fintype α := Fintype.ofFinite α
  have hmeas : Measurable φ := by
    have hdecomp : φ = fun p : α × E ↦ ∑ a : α, if p.1 = a then φ (a, p.2) else 0 := by
      ext ⟨a, x⟩; simp
    rw [hdecomp]
    refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    refine Measurable.ite ?_ ((hφ a).measurable.comp measurable_snd) measurable_const
    exact measurable_fst (measurableSet_singleton a)
  have hsm : StronglyMeasurable φ := hmeas.stronglyMeasurable
  have heq : (fun n ω ↦
      ∫ p, φ p ∂(TauCeti.Probability.empiricalFiniteMeasure (fun i ↦ (A n i ω, U n i ω)) :
        Measure (α × E)) -
      ∫ p, φ p ∂(TauCeti.Probability.empiricalFiniteMeasure (fun i ↦ (B n i ω, V n i ω)) :
        Measure (α × E))) =
      fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (A n i ω, U n i ω) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (B n i ω, V n i ω) := by
    ext n ω
    rw [TauCeti.Probability.integral_empiricalFiniteMeasure hsm,
      TauCeti.Probability.integral_empiricalFiniteMeasure hsm]
    simp only [Fintype.card_fin, smul_eq_mul]
  rw [heq, ← tendstoInMeasure_abs_zero_iff]
  exact tendstoInMeasure_empiricalAvg_prod_sub_of_isPseudoLipschitz hφ hAB hUV hU_bd hV_bd

end EmpiricalStability

/-! ### Nontrivial and Separation Witnesses -/

section Witnesses

/-- The quadratic function `x ↦ x ^ 2` on `ℝ` is pseudo-Lipschitz of order `1`. -/
theorem isPseudoLipschitz_sq : IsPseudoLipschitz 1 (fun x : ℝ ↦ x ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs] using isPseudoLipschitz_norm_sq (E := ℝ)

/-- For every Lipschitz constant `K : ℝ≥0`, `x ↦ x ^ 2` on `ℝ` is not `K`-Lipschitz. -/
theorem not_lipschitzWith_sq (K : ℝ≥0) : ¬ LipschitzWith K (fun x : ℝ ↦ x ^ 2) := by
  intro hK
  have hdist := hK.dist_le_mul ((K : ℝ) + 1) (K : ℝ)
  simp only [Real.dist_eq, add_sub_cancel_left, abs_one, mul_one] at hdist
  have hsq : ((K : ℝ) + 1) ^ 2 - (K : ℝ) ^ 2 = 2 * (K : ℝ) + 1 := by ring
  rw [hsq, abs_of_nonneg (by positivity)] at hdist
  linarith [K.coe_nonneg]

/-- The quadratic function `x ↦ x ^ 2` on `ℝ` is not globally Lipschitz for any constant. -/
theorem not_exists_lipschitzWith_sq : ¬ ∃ K : ℝ≥0, LipschitzWith K (fun x : ℝ ↦ x ^ 2) :=
  fun ⟨K, hK⟩ ↦ not_lipschitzWith_sq K hK

/-- The quadratic function `x ↦ x ^ 2` on `ℝ` fails order-`0` pseudo-Lipschitz regularity. -/
theorem not_isPseudoLipschitz_zero_sq : ¬ IsPseudoLipschitz 0 (fun x : ℝ ↦ x ^ 2) := by
  rw [isPseudoLipschitz_zero_iff_lipschitzWith]
  exact not_exists_lipschitzWith_sq

/-- The exponential function `Real.exp` on `ℝ` fails finite-order pseudo-Lipschitz regularity. -/
theorem not_isPseudoLipschitzFiniteOrder_exp : ¬ IsPseudoLipschitzFiniteOrder Real.exp := by
  intro h
  have hpg : ProbabilityTheory.HasPolynomialGrowth Real.exp := h.hasPolynomialGrowth
  obtain ⟨C, k, hC, hb⟩ := hpg
  have heval : ProbabilityTheory.HasPolynomialGrowth (fun x : Unit → ℝ ↦ Real.exp (x ())) := by
    refine ⟨C, k, hC, fun x ↦ ?_⟩
    calc ‖Real.exp (x ())‖ ≤ C * (1 + ‖x ()‖ ^ k) := hb (x ())
      _ ≤ C * (1 + ‖x‖ ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          gcongr
          exact norm_le_pi_norm x ()
  exact ProbabilityTheory.not_hasPolynomialGrowth_exp_eval () heval

end Witnesses

end MeasureTheory
