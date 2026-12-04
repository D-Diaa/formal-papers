module

public import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eratosthenian Floor Sums, Dirichlet Divisor Remainder, and the Divisor Conjecture

Develops Eratosthenian floor-weighted arithmetic identities (`f * ζ` evaluated at integer and real
cutoffs, with exact Möbius, Liouville $\lfloor\sqrt{N}\rfloor$, and Euler totient specializations),
defines the normalized Dirichlet divisor remainder
$\Delta(x) = \sum_{1 \le n \le x} \sigma_0(n) - x \log x - (2\gamma - 1) x$ for $x > 0$, proves its
exact dyadic cancellation law $D(x) - 2 D(x / 2) = (\log 2) x + \Delta(x) - 2 \Delta(x / 2)$ and
unconditional $O(\sqrt{x})$ bound, and establishes the equivalence between
`ArithmeticFunction.HasDivisorErrorExponent θ` ($0 \le \theta < 1$) and dyadic-difference bounds on
$\Delta(x) - 2\Delta(x / 2)$, culminating in `ArithmeticFunction.DirichletDivisorConjecture`
($\theta = 1 / 4$).

## Main declarations

- `ArithmeticFunction.natFloor_natCast_div`, `ArithmeticFunction.summatory_mul_zeta_natCast`:
  exact Eratosthenian floor-sum formula $\sum_{k=1}^N f(k)\lfloor N / k \rfloor =
  \sum_{n=1}^N (f * \zeta)(n)$.
- `ArithmeticFunction.sum_Icc_moebius_mul_div`, `ArithmeticFunction.sum_Icc_moebius_mul_floor`,
  `ArithmeticFunction.sum_Icc_liouville_mul_div`, `ArithmeticFunction.sum_Icc_totient_mul_div`:
  exact floor-weighted identities for $\mu$, $\lambda$ ($\lfloor\sqrt{N}\rfloor$), and $\varphi$.
- `ArithmeticFunction.divisorError`,
  `ArithmeticFunction.summatory_sigma_zero_eq_main_add_divisorError`,
  `ArithmeticFunction.summatory_sigma_zero_sub_two_half`: Dirichlet divisor remainder $\Delta(x)$
  and exact dyadic cancellation identity for all $x > 0$.
- `ArithmeticFunction.abs_divisorError_le_sqrt`, `ArithmeticFunction.isBigO_divisorError_sqrt`:
  Dirichlet's unconditional $O(\sqrt{x})$ remainder bound.
- `ArithmeticFunction.HasDivisorErrorExponent`, `ArithmeticFunction.HasDivisorErrorExponent.mono`,
  `ArithmeticFunction.hasDivisorErrorExponent_half`,
  `ArithmeticFunction.HasDivisorErrorExponent.sub_two_half`,
  `ArithmeticFunction.hasDivisorErrorExponent_of_sub_two_half`,
  `ArithmeticFunction.hasDivisorErrorExponent_iff_sub_two_half`: admissible divisor remainder
  exponents and exact dyadic recovery equivalence for $0 \le \theta < 1$.
- `ArithmeticFunction.DirichletDivisorConjecture`,
  `ArithmeticFunction.dirichletDivisorConjecture_iff`: canonical Dirichlet divisor conjecture
  $\Delta(x) = O_\varepsilon(x^{1/4 + \varepsilon})$.
-/

public section

namespace ArithmeticFunction

open Filter PaperLib.ArithmeticFunction
open scoped ArithmeticFunction Asymptotics zeta sigma

/-! ### 1. Eratosthenian Floor-Sum Identities -/

section EratosthenianFloorSums

/-- Exact equality $\lfloor (N : \mathbb{R}) / (k : \mathbb{R}) \rfloor_+ = N / k$ for all natural
numbers $N, k \in \mathbb{N}$. -/
theorem natFloor_natCast_div (N k : ℕ) : ⌊(N : ℝ) / (k : ℝ)⌋₊ = N / k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg N) hk_pos.le)]
    constructor
    · rw [le_div_iff₀ hk_pos, ← Nat.cast_mul]
      exact Nat.cast_le.mpr (Nat.div_mul_le_self N k)
    · rw [div_lt_iff₀ hk_pos]
      have hlt : N < (N / k + 1) * k := by
        have hmod := Nat.mod_lt N (Nat.pos_of_ne_zero hk)
        have hdiv := Nat.div_add_mod N k
        nlinarith
      exact_mod_cast hlt

/-- Eratosthenian floor-sum identity at integer cutoffs: for any semiring $R$,
$f \in \mathrm{ArithmeticFunction}\,R$, and $N \in \mathbb{N}$,
$\sum_{n=1}^N (f * \zeta)(n) = \sum_{k=1}^N f(k)\,\lfloor N / k \rfloor$. -/
theorem summatory_mul_zeta_natCast {R : Type*} [Semiring R] (f : ArithmeticFunction R) (N : ℕ) :
    summatory (f * (ζ : ArithmeticFunction R)) (N : ℝ) =
      ∑ k ∈ Finset.Icc 1 N, f k * ((N / k : ℕ) : R) := by
  rw [summatory_mul_eq_sum_mul_summatory, Nat.floor_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [summatory_coe_zeta, natFloor_natCast_div]

/-- Möbius floor-sum identity at integer cutoffs:
$\sum_{k=1}^N \mu(k)\,\lfloor N / k \rfloor = \mathbf{1}_{\{N \ge 1\}}$. -/
theorem sum_Icc_moebius_mul_div (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, moebius k * ((N / k : ℕ) : ℤ) = if 1 ≤ N then 1 else 0 := by
  rw [← summatory_mul_zeta_natCast (moebius : ArithmeticFunction ℤ) N, moebius_mul_coe_zeta,
    summatory_natCast]
  by_cases hN : 1 ≤ N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hN h]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb1
      exact one_apply_ne hb1
    · intro h1
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) h1
  · simp [Nat.lt_one_iff.mp (Nat.lt_of_not_ge hN)]

/-- Möbius floor-sum identity at real cutoffs $x \ge 1$:
$\sum_{1 \le k \le x} \mu(k)\,\lfloor x / k \rfloor = 1$. -/
theorem sum_Icc_moebius_mul_floor {x : ℝ} (hx : 1 ≤ x) :
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (moebius k : ℝ) * (⌊x / (k : ℝ)⌋₊ : ℝ) = 1 := by
  have hfl : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊, ⌊x / (k : ℝ)⌋₊ = ⌊x⌋₊ / k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    rw [Nat.floor_eq_iff (div_nonneg hx0 hk_pos.le)]
    constructor
    · rw [le_div_iff₀ hk_pos]
      calc
        ((⌊x⌋₊ / k : ℕ) : ℝ) * (k : ℝ) = (((⌊x⌋₊ / k) * k : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (⌊x⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self ⌊x⌋₊ k)
        _ ≤ x := Nat.floor_le hx0
    · rw [div_lt_iff₀ hk_pos]
      have hlt_nat : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / k + 1) * k := by
        have hmod := Nat.mod_lt ⌊x⌋₊ hk1
        have hdiv := Nat.div_add_mod ⌊x⌋₊ k
        nlinarith
      calc
        x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        _ = ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (((⌊x⌋₊ / k + 1) * k : ℕ) : ℝ) := Nat.cast_le.mpr hlt_nat
        _ = ((⌊x⌋₊ / k : ℕ) + 1) * (k : ℝ) := by push_cast; ring
  have hcongr :
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (moebius k : ℝ) * (⌊x / (k : ℝ)⌋₊ : ℝ) =
        ((∑ k ∈ Finset.Icc 1 ⌊x⌋₊, moebius k * ((⌊x⌋₊ / k : ℕ) : ℤ) : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hfl k hk, Int.cast_mul, Int.cast_natCast]
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  rw [hcongr, sum_Icc_moebius_mul_div ⌊x⌋₊]
  simp [h1]

/-- Liouville floor-sum identity: for every $N \in \mathbb{N}$,
$\sum_{k=1}^N \lambda(k)\,\lfloor N / k \rfloor = \lfloor \sqrt{N} \rfloor$. -/
theorem sum_Icc_liouville_mul_div (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, liouville k * ((N / k : ℕ) : ℤ) = (Nat.sqrt N : ℤ) := by
  rw [← summatory_mul_zeta_natCast (liouville : ArithmeticFunction ℤ) N, liouville_mul_zeta,
    summatory_natCast]
  have hcast :
      ∑ n ∈ Finset.Icc 1 N, ((isSquareIndicator : ArithmeticFunction ℤ) n) =
        ((∑ n ∈ Finset.Icc 1 N, isSquareIndicator n : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun n _ ↦ rfl
  rw [hcast]
  congr 1
  have hfilter :
      ∑ n ∈ Finset.Icc 1 N, isSquareIndicator n =
        ((Finset.Icc 1 N).filter IsSquare).card := by
    classical
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1
    rw [isSquareIndicator_apply_of_ne_zero hn0]
  rw [hfilter]
  classical
  have hbij :
      ((Finset.Icc 1 N).filter IsSquare).card = (Finset.Icc 1 (Nat.sqrt N)).card := by
    symm
    refine Finset.card_nbij (fun m ↦ m * m) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith [hm.1], Nat.le_sqrt.mp hm.2⟩, ⟨m, rfl⟩⟩
    · intro m₁ _ m₂ _ heq
      dsimp only at heq
      exact Nat.mul_self_inj.mp heq
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨hn1, hnN⟩, ⟨m, rfl⟩⟩
      have hm1 : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this
        omega
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm1, Nat.le_sqrt.mpr hnN⟩), rfl⟩
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

/-- Euler totient floor-sum identity: for every $N \in \mathbb{N}$,
$\sum_{k=1}^N \varphi(k)\,\lfloor N / k \rfloor = N (N + 1) / 2$. -/
theorem sum_Icc_totient_mul_div (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, totient k * (N / k) = N * (N + 1) / 2 := by
  have h := summatory_mul_zeta_natCast (R := ℕ) totient N
  simp only [natCoe_nat, totient_mul_zeta, summatory_id, Nat.floor_natCast] at h
  exact h.symm

end EratosthenianFloorSums

/-! ### 2. Normalized Dirichlet Divisor Remainder and Dyadic Equivalence -/

section DivisorRemainder

/-- Normalized Dirichlet divisor remainder
$\Delta(x) = \sum_{1 \le n \le x} \sigma_0(n) - x \log x - (2\gamma - 1) x$ for $x > 0$,
extended by $0$ for $x \le 0$. -/
noncomputable def divisorError (x : ℝ) : ℝ :=
  if 0 < x then
    ((summatory (σ 0) x : ℕ) : ℝ) - (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)
  else 0

/-- Definitional unfolding of `ArithmeticFunction.divisorError`. -/
theorem divisorError_def (x : ℝ) :
    divisorError x =
      if 0 < x then
        ((summatory (σ 0) x : ℕ) : ℝ) -
          (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)
      else 0 := by rfl

/-- Evaluation of `divisorError` on $(0, \infty)$. -/
@[simp, grind =]
theorem divisorError_of_pos {x : ℝ} (hx : 0 < x) :
    divisorError x =
      ((summatory (σ 0) x : ℕ) : ℝ) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x) := by
  rw [divisorError_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

/-- Evaluation of `divisorError` on $(-\infty, 0]$. -/
@[simp, grind =]
theorem divisorError_of_nonpos {x : ℝ} (hx : x ≤ 0) : divisorError x = 0 := by
  rw [divisorError_def, ite_eq_right_iff]
  intro h
  linarith

/-- Decomposition $D(x) = x \log x + (2\gamma - 1) x + \Delta(x)$ for every $x > 0$. -/
theorem summatory_sigma_zero_eq_main_add_divisorError {x : ℝ} (hx : 0 < x) :
    ((summatory (σ 0) x : ℕ) : ℝ) =
      x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x + divisorError x := by
  rw [divisorError_of_pos hx]
  ring

/-- Exact dyadic cancellation identity for all $x > 0$:
$D(x) - 2 D(x / 2) = (\log 2)\,x + \Delta(x) - 2 \Delta(x / 2)$. -/
theorem summatory_sigma_zero_sub_two_half {x : ℝ} (hx : 0 < x) :
    ((summatory (σ 0) x : ℕ) : ℝ) - 2 * ((summatory (σ 0) (x / 2) : ℕ) : ℝ) =
      Real.log 2 * x + divisorError x - 2 * divisorError (x / 2) := by
  have hx2 : 0 < x / 2 := half_pos hx
  rw [summatory_sigma_zero_eq_main_add_divisorError hx,
    summatory_sigma_zero_eq_main_add_divisorError hx2, Real.log_div hx.ne' two_ne_zero]
  ring

/-- Explicit Dirichlet hyperbola bound $|\Delta(x)| \le 6\sqrt{x}$ for all $x \ge 1$. -/
theorem abs_divisorError_le_sqrt {x : ℝ} (hx : 1 ≤ x) :
    |divisorError x| ≤ 6 * Real.sqrt x := by
  rw [divisorError_of_pos (zero_lt_one.trans_le hx)]
  exact abs_summatory_sigma_zero_sub_le hx

/-- Unconditional big-$O$ bound $\Delta(x) = O(\sqrt{x})$ as $x \to \infty$. -/
theorem isBigO_divisorError_sqrt : divisorError =O[atTop] Real.sqrt := by
  refine Asymptotics.IsBigO.of_bound 6 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
  exact abs_divisorError_le_sqrt hx

/-- Predicate asserting that the Dirichlet divisor remainder satisfies
$\Delta(x) = O_\varepsilon(x^{\theta + \varepsilon})$ as $x \to \infty$ for every
$\varepsilon > 0$. -/
def HasDivisorErrorExponent (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → divisorError =O[atTop] fun x ↦ x ^ (θ + ε)

/-- Definitional unfolding of `ArithmeticFunction.HasDivisorErrorExponent`. -/
theorem hasDivisorErrorExponent_def (θ : ℝ) :
    HasDivisorErrorExponent θ =
      (∀ ε : ℝ, 0 < ε → divisorError =O[atTop] fun x ↦ x ^ (θ + ε)) := by rfl

@[simp, grind =]
theorem hasDivisorErrorExponent_iff {θ : ℝ} :
    HasDivisorErrorExponent θ ↔
      ∀ ε : ℝ, 0 < ε → divisorError =O[atTop] fun x ↦ x ^ (θ + ε) := by rfl

/-- Monotonicity of admissible Dirichlet divisor remainder exponents. -/
theorem HasDivisorErrorExponent.mono {θ₁ θ₂ : ℝ} (h : HasDivisorErrorExponent θ₁)
    (hle : θ₁ ≤ θ₂) : HasDivisorErrorExponent θ₂ := by
  rw [hasDivisorErrorExponent_iff] at h ⊢
  intro ε hε
  refine (h ε hε).trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- Dirichlet's hyperbola method yields `HasDivisorErrorExponent (1 / 2)` unconditionally. -/
theorem hasDivisorErrorExponent_half : HasDivisorErrorExponent (1 / 2) := by
  rw [hasDivisorErrorExponent_iff]
  intro ε hε
  refine isBigO_divisorError_sqrt.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [one_mul, Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- Forward dyadic stability: if `HasDivisorErrorExponent θ` holds, then
$\Delta(x) - 2 \Delta(x / 2) = O_\varepsilon(x^{\theta + \varepsilon})$. -/
theorem HasDivisorErrorExponent.sub_two_half {θ : ℝ} (h : HasDivisorErrorExponent θ) {ε : ℝ}
    (hε : 0 < ε) :
    (fun x : ℝ ↦ divisorError x - 2 * divisorError (x / 2)) =O[atTop]
      fun x ↦ x ^ (θ + ε) := by
  have h1 : divisorError =O[atTop] fun x ↦ x ^ (θ + ε) := h ε hε
  have h2 : (fun x : ℝ ↦ divisorError (x / 2)) =O[atTop] fun x ↦ (x / 2) ^ (θ + ε) :=
    h1.comp_tendsto (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h3 : (fun x : ℝ ↦ (x / 2) ^ (θ + ε)) =O[atTop] fun x ↦ x ^ (θ + ε) := by
    refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (-(θ + ε))) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    rw [Real.div_rpow hx0 zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact h1.sub ((h2.trans h3).const_mul_left 2)

private lemma dyadic_telescope_divisorError (x : ℝ) (J : ℕ) :
    divisorError x =
      (2 : ℝ) ^ (-(J : ℤ)) * divisorError ((2 : ℝ) ^ J * x) -
        ∑ j ∈ Finset.range J,
          (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
            (divisorError ((2 : ℝ) ^ (j + 1) * x) -
              2 * divisorError (((2 : ℝ) ^ (j + 1) * x) / 2)) := by
  induction J with
  | zero =>
    simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    have hdiv : ((2 : ℝ) ^ (J + 1) * x) / 2 = (2 : ℝ) ^ J * x := by
      rw [pow_succ]
      ring
    have hzpow : (2 : ℝ) ^ (-((J + 1 : ℕ) : ℤ)) * 2 = (2 : ℝ) ^ (-(J : ℤ)) := by
      have h1 : (-((J + 1 : ℕ) : ℤ)) + 1 = -(J : ℤ) := by omega
      calc
        (2 : ℝ) ^ (-((J + 1 : ℕ) : ℤ)) * 2
          = (2 : ℝ) ^ (-((J + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (1 : ℤ) := by simp
        _ = (2 : ℝ) ^ ((-((J + 1 : ℕ) : ℤ)) + 1) :=
          (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).symm
        _ = (2 : ℝ) ^ (-(J : ℤ)) := by rw [h1]
    rw [hdiv]
    linear_combination -divisorError ((2 : ℝ) ^ J * x) * hzpow

private lemma geom_sum_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, r ^ (j + 1) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  have hident : (∑ j ∈ Finset.range J, r ^ (j + 1)) * (1 - r) = r - r ^ (J + 1) := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  rw [hident]
  have hrpow : 0 ≤ r ^ (J + 1) := pow_nonneg hr0 _
  linarith

/-- Converse dyadic recovery: for any $0 \le \theta < 1$, if
$\Delta(x) - 2 \Delta(x / 2) = O_\varepsilon(x^{\theta + \varepsilon})$ for every $\varepsilon > 0$,
then `HasDivisorErrorExponent θ` holds. -/
theorem hasDivisorErrorExponent_of_sub_two_half {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hdiff : ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ ↦ divisorError x - 2 * divisorError (x / 2)) =O[atTop]
        fun x ↦ x ^ (θ + ε)) :
    HasDivisorErrorExponent θ := by
  rw [hasDivisorErrorExponent_iff]
  intro ε hε
  set δ := min ε ((1 - θ) / 2)
  have hδ_pos : 0 < δ := lt_min hε (by linarith)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hθδ_lt : θ + δ < 1 := by
    have : δ ≤ (1 - θ) / 2 := min_le_right _ _
    linarith
  have hθδ_nonneg : 0 ≤ θ + δ := by linarith
  obtain ⟨C, hC_pos, hC⟩ := (hdiff δ hδ_pos).exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hC
  obtain ⟨X₀, hX₀⟩ := hC
  set M := max 1 X₀
  set r := (2 : ℝ) ^ (θ + δ - 1)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine Asymptotics.IsBigO.of_bound (1 + C * (r / (1 - r))) ?_
  filter_upwards [eventually_ge_atTop M] with x hxM
  have hx1 : 1 ≤ x := (le_max_left 1 X₀).trans hxM
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hxX₀ : X₀ ≤ x := (le_max_right 1 X₀).trans hxM
  have hq_lt : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hq_nonneg : 0 ≤ 1 / Real.sqrt 2 := by positivity
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one
    (mul_pos (by norm_num : (0 : ℝ) < 6) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hx1)))) hq_lt
  rw [dyadic_telescope_divisorError x J, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  have hpow2_ge_one : ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ k := fun k ↦ one_le_pow₀ (by norm_num)
  have hhead : |(2 : ℝ) ^ (-(J : ℤ)) * divisorError ((2 : ℝ) ^ J * x)| ≤ 1 := by
    have h2Jx_ge : 1 ≤ (2 : ℝ) ^ J * x := by nlinarith [hpow2_ge_one J]
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ J) = Real.sqrt 2 ^ J := by
      refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
      rw [← pow_mul, mul_comm J 2, pow_mul, Real.sq_sqrt zero_le_two]
    calc
      (2 : ℝ) ^ (-(J : ℤ)) * |divisorError ((2 : ℝ) ^ J * x)|
        ≤ (2 : ℝ) ^ (-(J : ℤ)) * (6 * Real.sqrt ((2 : ℝ) ^ J * x)) :=
          mul_le_mul_of_nonneg_left (abs_divisorError_le_sqrt h2Jx_ge) (by positivity)
      _ = 6 * Real.sqrt x * (1 / Real.sqrt 2) ^ J := by
          rw [Real.sqrt_mul (by positivity), hsqrt_pow, zpow_neg, zpow_natCast, one_div, inv_pow]
          calc
            ((2 : ℝ) ^ J)⁻¹ * (6 * (Real.sqrt 2 ^ J * Real.sqrt x))
              = 6 * Real.sqrt x * (((2 : ℝ) ^ J)⁻¹ * Real.sqrt 2 ^ J) := by ring
            _ = 6 * Real.sqrt x * (Real.sqrt 2 ^ J)⁻¹ := by
              have h2eq : (2 : ℝ) ^ J = Real.sqrt 2 ^ J * Real.sqrt 2 ^ J := by
                rw [← mul_pow, Real.mul_self_sqrt zero_le_two]
              rw [h2eq, mul_inv, mul_assoc ((Real.sqrt 2 ^ J)⁻¹),
                inv_mul_cancel₀ (pow_ne_zero J (Real.sqrt_ne_zero'.mpr zero_lt_two)), mul_one]
      _ ≤ 6 * Real.sqrt x * (1 / (6 * Real.sqrt x)) :=
          mul_le_mul_of_nonneg_left hJ.le (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  have hsum_le :
      |∑ j ∈ Finset.range J,
          (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
            (divisorError ((2 : ℝ) ^ (j + 1) * x) -
              2 * divisorError (((2 : ℝ) ^ (j + 1) * x) / 2))| ≤
        C * (r / (1 - r)) * x ^ (θ + δ) := by
    calc
      |∑ j ∈ Finset.range J,
          (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
            (divisorError ((2 : ℝ) ^ (j + 1) * x) -
              2 * divisorError (((2 : ℝ) ^ (j + 1) * x) / 2))|
        ≤ ∑ j ∈ Finset.range J,
            |(2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
              (divisorError ((2 : ℝ) ^ (j + 1) * x) -
                2 * divisorError (((2 : ℝ) ^ (j + 1) * x) / 2))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range J, C * x ^ (θ + δ) * r ^ (j + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          set y := (2 : ℝ) ^ (j + 1) * x
          have hyX₀ : X₀ ≤ y := by
            have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := hpow2_ge_one (j + 1)
            calc X₀ ≤ 1 * x := by linarith
              _ ≤ (2 : ℝ) ^ (j + 1) * x := mul_le_mul_of_nonneg_right h1pow hx0
          have hy_pos : 0 ≤ y := by positivity
          have hCj := hX₀ y hyX₀
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hy_pos _)] at hCj
          rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
          calc
            (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * |divisorError y - 2 * divisorError (y / 2)|
              ≤ (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * (C * y ^ (θ + δ)) :=
                mul_le_mul_of_nonneg_left hCj (by positivity)
            _ = C * x ^ (θ + δ) * ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
                  ((2 : ℝ) ^ (j + 1)) ^ (θ + δ)) := by
                dsimp only [y]
                rw [Real.mul_rpow (by positivity) hx0]
                ring
            _ = C * x ^ (θ + δ) * r ^ (j + 1) := by
                congr 1
                have hz : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ (-1 : ℝ)) ^ (j + 1) := by
                  rw [Real.rpow_neg_one, inv_pow, zpow_neg, zpow_natCast]
                have hp : ((2 : ℝ) ^ (j + 1)) ^ (θ + δ) = ((2 : ℝ) ^ (θ + δ)) ^ (j + 1) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
                    Real.rpow_mul zero_le_two, Real.rpow_natCast]
                rw [hz, hp, ← mul_pow, ← Real.rpow_add zero_lt_two]
                dsimp only [r]
                ring_nf
      _ = C * x ^ (θ + δ) * ∑ j ∈ Finset.range J, r ^ (j + 1) := by rw [← Finset.mul_sum]
      _ ≤ C * x ^ (θ + δ) * (r / (1 - r)) :=
          mul_le_mul_of_nonneg_left (geom_sum_le_of_lt_one hr_pos.le hr_lt_one J) (by positivity)
      _ = C * (r / (1 - r)) * x ^ (θ + δ) := by ring
  have h1_le_xpow : 1 ≤ x ^ (θ + δ) := Real.one_le_rpow hx1 hθδ_nonneg
  have hxpow_mono : x ^ (θ + δ) ≤ x ^ (θ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have htri :
      |(2 : ℝ) ^ (-(J : ℤ)) * divisorError ((2 : ℝ) ^ J * x) -
          ∑ j ∈ Finset.range J,
            (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
              (divisorError ((2 : ℝ) ^ (j + 1) * x) -
                2 * divisorError (((2 : ℝ) ^ (j + 1) * x) / 2))| ≤
        |(2 : ℝ) ^ (-(J : ℤ)) * divisorError ((2 : ℝ) ^ J * x)| +
          |∑ j ∈ Finset.range J,
            (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
              (divisorError ((2 : ℝ) ^ (j + 1) * x) -
                2 * divisorError (((2 : ℝ) ^ (j + 1) * x) / 2))| := abs_sub _ _
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hcoef_nonneg : 0 ≤ 1 + C * (r / (1 - r)) := by positivity
  calc
    |(2 : ℝ) ^ (-(J : ℤ)) * divisorError ((2 : ℝ) ^ J * x) -
        ∑ j ∈ Finset.range J,
          (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
            (divisorError ((2 : ℝ) ^ (j + 1) * x) -
              2 * divisorError (((2 : ℝ) ^ (j + 1) * x) / 2))|
      ≤ 1 + C * (r / (1 - r)) * x ^ (θ + δ) := by linarith
    _ ≤ 1 * x ^ (θ + δ) + C * (r / (1 - r)) * x ^ (θ + δ) := by linarith
    _ = (1 + C * (r / (1 - r))) * x ^ (θ + δ) := by ring
    _ ≤ (1 + C * (r / (1 - r))) * x ^ (θ + ε) :=
        mul_le_mul_of_nonneg_left hxpow_mono hcoef_nonneg

/-- Exact dyadic equivalence for $0 \le \theta < 1$: `HasDivisorErrorExponent θ` holds if and only
if $\Delta(x) - 2\Delta(x / 2) = O_\varepsilon(x^{\theta + \varepsilon})$ for all $\varepsilon > 0$.
-/
theorem hasDivisorErrorExponent_iff_sub_two_half {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    HasDivisorErrorExponent θ ↔
      ∀ ε : ℝ, 0 < ε →
        (fun x : ℝ ↦ divisorError x - 2 * divisorError (x / 2)) =O[atTop]
          fun x ↦ x ^ (θ + ε) :=
  ⟨fun h _ hε ↦ h.sub_two_half hε, hasDivisorErrorExponent_of_sub_two_half hθ0 hθ1⟩

/-- **Dirichlet's Divisor Conjecture**: the divisor remainder satisfies
$\Delta(x) = O_\varepsilon(x^{1/4 + \varepsilon})$ as $x \to \infty$ for every
$\varepsilon > 0$. -/
def DirichletDivisorConjecture : Prop :=
  HasDivisorErrorExponent (1 / 4)

/-- Definitional unfolding of `ArithmeticFunction.DirichletDivisorConjecture`. -/
theorem dirichletDivisorConjecture_def :
    DirichletDivisorConjecture = HasDivisorErrorExponent (1 / 4) := by rfl

@[simp, grind =]
theorem dirichletDivisorConjecture_iff :
    DirichletDivisorConjecture ↔
      ∀ ε : ℝ, 0 < ε → divisorError =O[atTop] fun x ↦ x ^ ((1 / 4 : ℝ) + ε) := by
  rw [dirichletDivisorConjecture_def, hasDivisorErrorExponent_iff]

end DivisorRemainder

end ArithmeticFunction
