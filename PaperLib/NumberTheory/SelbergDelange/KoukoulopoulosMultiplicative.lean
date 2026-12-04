module

public import PaperLib.NumberTheory.SelbergDelange.Applications
public import PaperLib.NumberTheory.SelbergDelange.DivisorPower
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.Multiplicative.SelbergDelange.KoukoulopoulosTransfer
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import TauCeti.Analysis.Analytic.Binomial

/-!
# Koukoulopoulos's Asymptotic Formula for Multiplicative Functions

This module formalizes the uniform Selberg--Delange asymptotic expansion of Dimitris Koukoulopoulos
(2019) for complex-valued multiplicative functions $f \colon \mathbb{N} \to \mathbb{C}$ bounded by
divisor-power functions $|f(n)| \le \tau_k(n)$ ($k > 0$) whose prime-weighted Chebyshev sums satisfy
$\sum_{p \le y} f(p) \log p = \alpha y + O_A(y / (\log y)^A)$ for $y \ge Q > 2$. Under such
prime-average cancellation hypotheses, $\sum_p |f(p) - \alpha| / p$ may diverge, so the leading
Euler-product constant converges conditionally in natural prime order $N \to \infty$ over
`Nat.primesLE N` rather than unconditionally over `Nat.Primes`.

## Main declarations

- **Ordered Euler-product constant (under standard Lean axioms)**:
  `ArithmeticFunction.eulerProductLocalFactor`, `ArithmeticFunction.eulerProductPartial`,
  `ArithmeticFunction.orderedEulerProductConst`, `ArithmeticFunction.HasOrderedEulerProduct`,
  `ArithmeticFunction.HasOrderedEulerProduct.orderedEulerProductConst_eq`,
  `ArithmeticFunction.summable_prime_pow_div_of_norm_le_divisorPow`,
  `ArithmeticFunction.hasOrderedEulerProduct_of_hasProd`,
  `ArithmeticFunction.hasOrderedEulerProduct_selbergDelangeConst`.
- **Prime-density bound and Gamma-pole vanishing (under standard Lean axioms)**:
  `ArithmeticFunction.norm_le_of_prime_log_sum_asymptotic`,
  `ArithmeticFunction.koukoulopoulos_mainTerm_eq_zero_of_neg_nat`,
  `ArithmeticFunction.koukoulopoulos_mainTerm_eq_zero_of_zero`.
- **Main theorem and corollaries (under standard Lean axioms)**:
  `ArithmeticFunction.koukoulopoulos_multiplicative_asymptotic`,
  `ArithmeticFunction.koukoulopoulos_multiplicative_asymptotic_forall_A`,
  `ArithmeticFunction.koukoulopoulos_multiplicative_asymptotic_zero_avg`.
- **Base-case witnesses and sharpness counterexamples (under standard Lean axioms)**:
  `ArithmeticFunction.hasOrderedEulerProduct_one_zeta`,
  `ArithmeticFunction.orderedEulerProductConst_one_zeta`,
  `ArithmeticFunction.exists_norm_sum_zeta_sub_main_le`,
  `ArithmeticFunction.not_koukoulopoulos_bound_zeta_zero_avg`,
  `ArithmeticFunction.not_koukoulopoulos_bound_without_prime_avg`.
-/

public section

open Filter Finset
open scoped ArithmeticFunction ArithmeticFunction.zeta Asymptotics Topology

namespace ArithmeticFunction

/-! ### Conditional Ordered Euler-Product Constant -/

/-- The local Euler factor at $p \in \mathbb{N}$ normalized at complex order $\alpha \in \mathbb{C}$
for an arithmetic function $f \colon \mathbb{N} \to \mathbb{C}$:
$\mathcal{E}_\alpha(f, p) \coloneqq (\sum_{r = 0}^\infty f(p^r) / p^r)(1 - 1 / p)^\alpha$. -/
noncomputable def eulerProductLocalFactor (α : ℂ) (f : ArithmeticFunction ℂ) (p : ℕ) : ℂ :=
  (∑' r : ℕ, f (p ^ r) / (p : ℂ) ^ r) * (1 - 1 / (p : ℂ)) ^ α

/-- Definitional formula for `ArithmeticFunction.eulerProductLocalFactor`. -/
theorem eulerProductLocalFactor_def (α : ℂ) (f : ArithmeticFunction ℂ) (p : ℕ) :
    eulerProductLocalFactor α f p =
      (∑' r : ℕ, f (p ^ r) / (p : ℂ) ^ r) * (1 - 1 / (p : ℂ)) ^ α := by
  rfl

/-- Partial Euler product of `eulerProductLocalFactor α f p` over primes $p \le N$ in natural
order. -/
noncomputable def eulerProductPartial (α : ℂ) (f : ArithmeticFunction ℂ) (N : ℕ) : ℂ :=
  ∏ p ∈ Nat.primesLE N, eulerProductLocalFactor α f p

/-- Definitional formula for `ArithmeticFunction.eulerProductPartial`. -/
theorem eulerProductPartial_def (α : ℂ) (f : ArithmeticFunction ℂ) (N : ℕ) :
    eulerProductPartial α f N = ∏ p ∈ Nat.primesLE N, eulerProductLocalFactor α f p := by
  rfl

@[simp]
theorem eulerProductPartial_zero (α : ℂ) (f : ArithmeticFunction ℂ) :
    eulerProductPartial α f 0 = 1 := by
  rw [eulerProductPartial_def, Nat.primesLE_zero, Finset.prod_empty]

@[simp]
theorem eulerProductPartial_one (α : ℂ) (f : ArithmeticFunction ℂ) :
    eulerProductPartial α f 1 = 1 := by
  rw [eulerProductPartial_def, Nat.primesLE_one, Finset.prod_empty]

/-- Stepwise recurrence for the ordered partial Euler product from $N$ to $N + 1$. -/
theorem eulerProductPartial_succ (α : ℂ) (f : ArithmeticFunction ℂ) (N : ℕ) :
    eulerProductPartial α f (N + 1) =
      if (N + 1).Prime then eulerProductLocalFactor α f (N + 1) * eulerProductPartial α f N
      else eulerProductPartial α f N := by
  rw [eulerProductPartial_def, eulerProductPartial_def, Nat.primesLE_succ]
  split_ifs with hp
  · exact Finset.prod_insert (Nat.notMem_primesLE N)
  · rfl

/-- The conditional ordered Euler-product constant
$c_0(\alpha, f) \coloneqq \lim_{N \to \infty} \prod_{p \le N} \mathcal{E}_\alpha(f, p)$,
defined via `limUnder` along `atTop`. -/
noncomputable def orderedEulerProductConst (α : ℂ) (f : ArithmeticFunction ℂ) : ℂ :=
  limUnder atTop (eulerProductPartial α f)

/-- Definitional formula for `ArithmeticFunction.orderedEulerProductConst`. -/
theorem orderedEulerProductConst_def (α : ℂ) (f : ArithmeticFunction ℂ) :
    orderedEulerProductConst α f = limUnder atTop (eulerProductPartial α f) := by
  rfl

/-- Predicate asserting that the ordered prime partial Euler products `eulerProductPartial α f N`
converge to $L \in \mathbb{C}$ as $N \to \infty$. -/
def HasOrderedEulerProduct (α : ℂ) (f : ArithmeticFunction ℂ) (L : ℂ) : Prop :=
  Tendsto (eulerProductPartial α f) atTop (𝓝 L)

/-- Definitional characterization of `ArithmeticFunction.HasOrderedEulerProduct`. -/
theorem hasOrderedEulerProduct_iff {α : ℂ} {f : ArithmeticFunction ℂ} {L : ℂ} :
    HasOrderedEulerProduct α f L ↔ Tendsto (eulerProductPartial α f) atTop (𝓝 L) := by
  rfl

/-- Underlying `Tendsto` statement of `HasOrderedEulerProduct`. -/
theorem HasOrderedEulerProduct.tendsto {α : ℂ} {f : ArithmeticFunction ℂ} {L : ℂ}
    (h : HasOrderedEulerProduct α f L) :
    Tendsto (eulerProductPartial α f) atTop (𝓝 L) :=
  h

/-- When `HasOrderedEulerProduct α f L` holds, `orderedEulerProductConst α f` equals $L$. -/
theorem HasOrderedEulerProduct.orderedEulerProductConst_eq
    {α : ℂ} {f : ArithmeticFunction ℂ} {L : ℂ} (h : HasOrderedEulerProduct α f L) :
    orderedEulerProductConst α f = L := by
  rw [orderedEulerProductConst_def]
  exact h.tendsto.limUnder_eq

/-- Uniqueness of limits for `HasOrderedEulerProduct`. -/
theorem HasOrderedEulerProduct.unique {α : ℂ} {f : ArithmeticFunction ℂ} {L₁ L₂ : ℂ}
    (h₁ : HasOrderedEulerProduct α f L₁) (h₂ : HasOrderedEulerProduct α f L₂) :
    L₁ = L₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- Any convergent ordered Euler product converges to `orderedEulerProductConst α f`. -/
theorem HasOrderedEulerProduct.hasOrderedEulerProduct_orderedEulerProductConst
    {α : ℂ} {f : ArithmeticFunction ℂ} {L : ℂ} (h : HasOrderedEulerProduct α f L) :
    HasOrderedEulerProduct α f (orderedEulerProductConst α f) :=
  h.orderedEulerProductConst_eq.symm ▸ h

/-! ### Local Prime-Power Summability and Bridge to `selbergDelangeConst` -/

/-- For every $z \in \mathbb{C}$ and every prime $p$, the local divisor-power series
$\sum_{r = 0}^\infty \tau_z(p^r) / p^r$ converges to $(1 - 1 / p)^{-z}$. -/
theorem hasSum_divisorPow_prime_pow_div (z : ℂ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun r : ℕ ↦ divisorPow z (p ^ r) / (p : ℂ) ^ r) ((1 - 1 / (p : ℂ)) ^ (-z)) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnorm : ‖(1 / (p : ℂ))‖ < 1 := by
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact (div_lt_one (by positivity)).mpr hp_gt
  have hgeom := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := z) hnorm
  have hval : 1 / (1 - 1 / (p : ℂ)) ^ z = (1 - 1 / (p : ℂ)) ^ (-z) := by
    rw [one_div, Complex.cpow_neg]
  rw [← hval]
  refine hgeom.congr_fun fun r ↦ ?_
  rw [divisorPow_prime_pow z hp r, one_div_pow, one_div, div_eq_mul_inv]

/-- For any $k > 0$, any arithmetic function $f \colon \mathbb{N} \to \mathbb{C}$ bounded by
$\|f(n)\| \le \tau_k(n)$, and any prime $p$, the local prime-power series
$\sum_{r = 0}^\infty f(p^r) / p^r$ converges absolutely. -/
theorem summable_prime_pow_div_of_norm_le_divisorPow {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} (hf : ∀ n, ‖f n‖ ≤ divisorPow k n) {p : ℕ} (hp : p.Prime) :
    Summable (fun r : ℕ ↦ f (p ^ r) / (p : ℂ) ^ r) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have habs : |1 / (p : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact (div_lt_one (by positivity)).mpr hp_gt
  have hmaj : Summable (fun r : ℕ ↦ ‖divisorPow (k : ℂ) (p ^ r) / (p : ℂ) ^ r‖) := by
    refine ((TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := k) habs).summable).congr
      fun r ↦ ?_
    rw [← ofReal_divisorPow k (p ^ r), norm_div, Complex.norm_real,
      Real.norm_of_nonneg (divisorPow_nonneg hk.le (p ^ r)), norm_pow, Complex.norm_natCast,
      divisorPow_prime_pow k hp r, one_div_pow, one_div, ← div_eq_mul_inv]
  refine Summable.of_norm_bounded hmaj fun r ↦ ?_
  rw [norm_div, norm_div, ← ofReal_divisorPow k (p ^ r), Complex.norm_real,
    Real.norm_of_nonneg (divisorPow_nonneg hk.le (p ^ r))]
  exact div_le_div_of_nonneg_right (hf (p ^ r)) (norm_nonneg _)

/-- Upper bound on the local Euler factor under $\|f(n)\| \le \tau_k(n)$ ($k > 0$): for every prime
$p$, $\|\mathcal{E}_\alpha(f, p)\| \le (1 - 1 / p)^{\mathrm{Re}(\alpha) - k}$. -/
theorem norm_eulerProductLocalFactor_le_of_norm_le_divisorPow {k : ℝ} (hk : 0 < k) (α : ℂ)
    {f : ArithmeticFunction ℂ} (hf : ∀ n, ‖f n‖ ≤ divisorPow k n) {p : ℕ} (hp : p.Prime) :
    ‖eulerProductLocalFactor α f p‖ ≤ (1 - 1 / (p : ℝ)) ^ (α.re - k) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsub_pos : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hp_gt)
  have habs : |1 / (p : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact (div_lt_one (by positivity)).mpr hp_gt
  have hgeom := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := k) habs
  have hnorm_sum := (summable_prime_pow_div_of_norm_le_divisorPow hk hf hp).norm
  have hsum_le : ‖∑' r : ℕ, f (p ^ r) / (p : ℂ) ^ r‖ ≤ (1 - 1 / (p : ℝ)) ^ (-k) := by
    calc
      ‖∑' r : ℕ, f (p ^ r) / (p : ℂ) ^ r‖
        ≤ ∑' r : ℕ, ‖f (p ^ r) / (p : ℂ) ^ r‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' r : ℕ, Ring.multichoose k r * (1 / (p : ℝ)) ^ r :=
          Summable.tsum_le_tsum (fun r ↦ by
            rw [norm_div, norm_pow, Complex.norm_natCast, ← divisorPow_prime_pow k hp r,
              one_div_pow, one_div, ← div_eq_mul_inv]
            exact div_le_div_of_nonneg_right (hf (p ^ r)) (by positivity)) hnorm_sum hgeom.summable
      _ = (1 - 1 / (p : ℝ)) ^ (-k) := by rw [hgeom.tsum_eq, one_div, Real.rpow_neg hsub_pos.le]
  have hcpow_norm : ‖(1 - 1 / (p : ℂ)) ^ α‖ = (1 - 1 / (p : ℝ)) ^ α.re := by
    rw [show (1 - 1 / (p : ℂ)) = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hsub_pos]
  rw [eulerProductLocalFactor_def, norm_mul, hcpow_norm]
  calc
    ‖∑' r : ℕ, f (p ^ r) / (p : ℂ) ^ r‖ * (1 - 1 / (p : ℝ)) ^ α.re
      ≤ (1 - 1 / (p : ℝ)) ^ (-k) * (1 - 1 / (p : ℝ)) ^ α.re := by gcongr
    _ = (1 - 1 / (p : ℝ)) ^ (α.re - k) := by rw [← Real.rpow_add hsub_pos]; ring_nf

/-- For every $z \in \mathbb{C}$ and every prime $p$, the $z$-normalized local Euler factor of
$\tau_z$ equals $1$. -/
theorem eulerProductLocalFactor_divisorPow_self (z : ℂ) {p : ℕ} (hp : p.Prime) :
    eulerProductLocalFactor z (divisorPow z) p = 1 := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hne : (1 - 1 / (p : ℂ)) ≠ 0 := by
    have hpos : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hp_gt)
    rw [show (1 - 1 / (p : ℂ)) = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hcpow_ne : (1 - 1 / (p : ℂ)) ^ z ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
  rw [eulerProductLocalFactor_def, (hasSum_divisorPow_prime_pow_div z hp).tsum_eq,
    Complex.cpow_neg, inv_mul_cancel₀ hcpow_ne]

@[simp]
theorem eulerProductPartial_divisorPow_self (z : ℂ) (N : ℕ) :
    eulerProductPartial z (divisorPow z) N = 1 := by
  rw [eulerProductPartial_def]
  exact Finset.prod_eq_one fun p hp ↦
    eulerProductLocalFactor_divisorPow_self z (Nat.prime_of_mem_primesLE hp)

/-- For every $z \in \mathbb{C}$, the ordered Euler product of $\tau_z$ at order $z$ converges to
$1$. -/
theorem hasOrderedEulerProduct_divisorPow_self (z : ℂ) :
    HasOrderedEulerProduct z (divisorPow z) 1 := by
  rw [hasOrderedEulerProduct_iff]
  exact tendsto_const_nhds.congr fun N ↦ (eulerProductPartial_divisorPow_self z N).symm

@[simp]
theorem orderedEulerProductConst_divisorPow_self (z : ℂ) :
    orderedEulerProductConst z (divisorPow z) = 1 :=
  (hasOrderedEulerProduct_divisorPow_self z).orderedEulerProductConst_eq

/-- Unconditional `HasProd` convergence over `Nat.Primes` implies ordered prime Euler-product
convergence `HasOrderedEulerProduct` to the same limit. -/
theorem hasOrderedEulerProduct_of_hasProd {α : ℂ} {f : ArithmeticFunction ℂ} {L : ℂ}
    (h : HasProd (fun p : Nat.Primes ↦ eulerProductLocalFactor α f (p : ℕ)) L) :
    HasOrderedEulerProduct α f L := by
  rw [hasOrderedEulerProduct_iff]
  have htend : Tendsto (fun N : ℕ ↦ (Nat.primesLE N).subtype Nat.Prime) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun S ↦ ⟨S.sup Subtype.val, fun N hN q hq ↦ Finset.mem_subtype.mpr
      (Nat.mem_primesLE.mpr ⟨(Finset.le_sup (f := Subtype.val) hq).trans hN, q.prop⟩)⟩
  refine (h.comp htend).congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [eulerProductPartial_def]
  exact Finset.prod_bij (fun q _ ↦ (q : ℕ)) (fun _ hq ↦ Finset.mem_subtype.mp hq)
    (fun _ _ _ _ ↦ Subtype.ext)
    (fun p hp ↦ ⟨⟨p, Nat.prime_of_mem_primesLE hp⟩, Finset.mem_subtype.mpr hp, rfl⟩)
    fun _ _ ↦ rfl

/-- When `HasProd` holds over `Nat.Primes`, `orderedEulerProductConst α f` agrees with the
unconditional product value. -/
theorem orderedEulerProductConst_eq_of_hasProd {α : ℂ} {f : ArithmeticFunction ℂ} {L : ℂ}
    (h : HasProd (fun p : Nat.Primes ↦ eulerProductLocalFactor α f (p : ℕ)) L) :
    orderedEulerProductConst α f = L :=
  (hasOrderedEulerProduct_of_hasProd h).orderedEulerProductConst_eq

/-- Bridge to `ArithmeticFunction.selbergDelangeConst`: whenever the prime Euler product is
unconditionally `Multipliable` over `Nat.Primes`, the ordered prime Euler product converges to
`selbergDelangeConst α f`. -/
theorem hasOrderedEulerProduct_selbergDelangeConst_of_multipliable
    {α : ℂ} {f : ArithmeticFunction ℂ}
    (h : Multipliable (fun p : Nat.Primes ↦ eulerProductLocalFactor α f (p : ℕ))) :
    HasOrderedEulerProduct α f (selbergDelangeConst α f) := by
  have heq : (fun p : Nat.Primes ↦ eulerProductLocalFactor α f (p : ℕ)) =
      fun p : Nat.Primes ↦ (1 - 1 / (p : ℂ)) ^ α * ∑' k : ℕ, f ((p : ℕ) ^ k) / (p : ℂ) ^ k := by
    ext p; rw [eulerProductLocalFactor_def, mul_comm]
  rw [selbergDelangeConst_def, ← heq]
  exact hasOrderedEulerProduct_of_hasProd h.hasProd

/-- Under the unconditional Selberg--Delange co-factor summability hypotheses, the ordered Euler
product converges to `selbergDelangeConst z f`. -/
theorem hasOrderedEulerProduct_selbergDelangeConst {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) {z : ℂ} {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hσ₁ : σ₀ ≤ 1)
    (hprime : Summable (fun p : Nat.Primes ↦ ‖f (p : ℕ) - z‖ * (p : ℝ) ^ (-σ₀)))
    (hpow : Summable (fun pk : Nat.Primes × ℕ ↦
      ‖f ((pk.1 : ℕ) ^ (pk.2 + 2))‖ * (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀))) :
    HasOrderedEulerProduct z f (selbergDelangeConst z f) :=
  hasOrderedEulerProduct_of_hasProd
    ((hasProd_selbergDelangeConst hf hσ₀ hσ₁ hprime hpow).congr_fun fun p ↦ by
      rw [eulerProductLocalFactor_def, mul_comm])

/-! ### Prime-Density Constraint and Gamma-Pole Vanishing -/

/-- Any complex density parameter $\alpha \in \mathbb{C}$ satisfying
$\|\sum_{p \le y} f(p) \log p - \alpha y\| \le B y / (\log y)^{A_0}$ ($A_0 > 0$) for an arithmetic
function bounded on primes by $\|f(p)\| \le k$ automatically satisfies $\|\alpha\| \le k$. -/
theorem norm_le_of_prime_log_sum_asymptotic {k Q B A₀ : ℝ} (hA₀ : 0 < A₀)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ k)
    (hprime : ∀ y : ℝ, Q ≤ y →
      ‖(∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)) - α * (y : ℂ)‖ ≤
        B * y / (Real.log y) ^ A₀) :
    ‖α‖ ≤ k := by
  have htheta0 : Tendsto (fun y : ℝ ↦ (Chebyshev.theta y - y) / y + 1) atTop (𝓝 1) := by
    simpa using theta_isEquivalent_id.tendsto_div_nhds_zero.add_const (1 : ℝ)
  have htheta : Tendsto (fun y : ℝ ↦ Chebyshev.theta y / y) atTop (𝓝 1) := by
    refine htheta0.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with y hy
    rw [sub_div, div_self hy, sub_add_cancel]
  have hrem : Tendsto (fun y : ℝ ↦ B / (Real.log y) ^ A₀) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_atTop hA₀).comp Real.tendsto_log_atTop
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hpow.inv_tendsto_atTop
  have hrhs : Tendsto (fun y : ℝ ↦ k * (Chebyshev.theta y / y) + B / (Real.log y) ^ A₀)
      atTop (𝓝 k) := by
    simpa using (tendsto_const_nhds.mul htheta).add hrem
  refine ge_of_tendsto hrhs ?_
  filter_upwards [eventually_ge_atTop (max Q 2)] with y hy
  have hyQ : Q ≤ y := (le_max_left Q 2).trans hy
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_two ((le_max_right Q 2).trans hy)
  have hsum_norm : ‖∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)‖ ≤ k * Chebyshev.theta y := by
    calc
      ‖∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)‖
        ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, ‖f p * (Real.log p : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, k * Real.log p :=
          Finset.sum_le_sum fun p hp ↦ by
            have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
            have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
            exact mul_le_mul_of_nonneg_right (hf p hp_prime) hlog_nn
      _ = k * Chebyshev.theta y := by rw [Chebyshev.theta_eq_sum_primesLE, Finset.mul_sum]
  have htri : ‖α‖ * y - k * Chebyshev.theta y ≤ B * y / (Real.log y) ^ A₀ := by
    have h1 : ‖α * (y : ℂ)‖ - ‖∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)‖ ≤
        ‖(∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)) - α * (y : ℂ)‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have h2 : ‖α * (y : ℂ)‖ = ‖α‖ * y := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
    linarith [hprime y hyQ]
  have hmul : ‖α‖ * y ≤ (k * (Chebyshev.theta y / y) + B / (Real.log y) ^ A₀) * y := by
    have hcalc : (k * (Chebyshev.theta y / y) + B / (Real.log y) ^ A₀) * y =
        k * Chebyshev.theta y + B * y / (Real.log y) ^ A₀ := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hy_pos.ne', div_mul_eq_mul_div]
    linarith
  exact le_of_mul_le_mul_right hmul hy_pos

/-- At every nonpositive integer order $\alpha = -m$ ($m \in \mathbb{N}$), the poles of
$\Gamma(-m - j)$ cause `Complex.Gamma (-(m : ℂ) - j) = 0`, so every term of the Selberg--Delange
main-term sum vanishes identically under division by zero. -/
theorem koukoulopoulos_mainTerm_eq_zero_of_neg_nat (c : ℕ → ℂ) (J m : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range J,
      c j * (Real.log x : ℂ) ^ (-(m : ℂ) - (j : ℂ) - 1) /
        Complex.Gamma (-(m : ℂ) - (j : ℂ)) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [show -(m : ℂ) - (j : ℂ) = -((m + j : ℕ) : ℂ) by push_cast; ring,
    Complex.Gamma_neg_nat_eq_zero (m + j), div_zero]

/-- Special case $m = 0$ of `koukoulopoulos_mainTerm_eq_zero_of_neg_nat`: when $\alpha = 0$, the
entire Selberg--Delange main-term expansion vanishes identically. -/
theorem koukoulopoulos_mainTerm_eq_zero_of_zero (c : ℕ → ℂ) (J : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range J,
      c j * (Real.log x : ℂ) ^ ((0 : ℂ) - (j : ℂ) - 1) /
        Complex.Gamma ((0 : ℂ) - (j : ℂ)) = 0 := by
  simpa using koukoulopoulos_mainTerm_eq_zero_of_neg_nat c J 0 x

/-! ### Koukoulopoulos's Multiplicative Summatory Theorem and Corollaries -/

/-- **Koukoulopoulos's asymptotic theorem for multiplicative functions**: for every divisor-bound
parameter $k > 0$, expansion length $J \ge 1$, and range exponent $\varepsilon > 0$, there exists a
prime-error exponent $A_0 > 0$ such that for every prime-error constant $B_{\mathrm{prime}} > 0$
there exist constants $C_{\mathrm{err}}, C_{\mathrm{coeff}} > 0$ with the following uniform
property. For every cutoff $Q > 2$, every multiplicative function
$f \colon \mathbb{N} \to \mathbb{C}$ satisfying $\|f(n)\| \le \tau_k(n)$ for all $n$, and every
$\alpha \in \mathbb{C}$ with $\|\sum_{p \le y} f(p) \log p - \alpha y\| \le
B_{\mathrm{prime}} y / (\log y)^{A_0}$ for all $y \ge Q$, there exist coefficients
$c_0, c_1, \dots \in \mathbb{C}$ such that the ordered Euler product converges to $c_0$,
$\|c_j\| \le C_{\mathrm{coeff}} (\log Q)^{j + 2k}$ for $0 \le j < J$, and the summatory function of
$f$ matches the $J$-term Selberg--Delange expansion within
$C_{\mathrm{err}} x (\log Q)^{2k + J} / (\log x)^{J + 1 - \mathrm{Re}(\alpha)}$ for all
$x \ge \exp((\log Q)^{1 + \varepsilon})$.

Reference: Dimitris Koukoulopoulos (2019), *The Distribution of Prime Numbers*, Graduate Studies in
Mathematics, Vol. 203, American Mathematical Society. -/
theorem koukoulopoulos_multiplicative_asymptotic {k : ℝ} (hk : 0 < k)
    (J : ℕ) (hJ : 1 ≤ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : ℝ, 0 < A₀ ∧
      ∀ {B_prime : ℝ}, 0 < B_prime →
        ∃ C_err C_coeff : ℝ, 0 < C_err ∧ 0 < C_coeff ∧
          ∀ {Q : ℝ}, 2 < Q →
          ∀ (f : ArithmeticFunction ℂ) (α : ℂ),
            f.IsMultiplicative →
            (∀ n : ℕ, ‖f n‖ ≤ divisorPow k n) →
            (∀ y : ℝ, Q ≤ y →
              ‖(∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)) - α * (y : ℂ)‖ ≤
                B_prime * y / (Real.log y) ^ A₀) →
            ∃ c : ℕ → ℂ,
              HasOrderedEulerProduct α f (c 0) ∧
              (∀ j < J, ‖c j‖ ≤ C_coeff * (Real.log Q) ^ ((j : ℝ) + 2 * k)) ∧
              (∀ x : ℝ, Real.exp ((Real.log Q) ^ (1 + ε)) ≤ x →
                ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
                    (x : ℂ) * ∑ j ∈ Finset.range J,
                      c j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) /
                        Complex.Gamma (α - (j : ℂ))‖ ≤
                  C_err * x * (Real.log Q) ^ (2 * k + (J : ℝ)) /
                    (Real.log x) ^ ((J : ℝ) + 1 - α.re)) := by
  obtain ⟨A₀, hA₀, H⟩ := PaperLib.koukoulopoulos_multiplicative_asymptotic_aux hk J hJ hε
  refine ⟨A₀, hA₀, fun {B_prime} hB ↦ ?_⟩
  obtain ⟨C_err, C_coeff, hCe, hCc, H'⟩ := H hB
  refine ⟨C_err, C_coeff, hCe, hCc, fun {Q} hQ f α hmul hdiv hprime ↦ ?_⟩
  have hα : ‖α‖ ≤ k := norm_le_of_prime_log_sum_asymptotic hA₀
    (fun p hp ↦ (hdiv p).trans_eq (divisorPow_prime k hp)) hprime
  obtain ⟨c, hprod, hcoeff, hbound⟩ := H' hQ f α hmul hdiv hα hprime
  refine ⟨c, ?_, hcoeff, hbound⟩
  rw [hasOrderedEulerProduct_iff]
  have hfun : eulerProductPartial α f =
      fun M : ℕ ↦ ∏ p ∈ Nat.primesLE M, PaperLib.localCofactor α f p 1 := by
    ext M
    rw [eulerProductPartial_def]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [eulerProductLocalFactor_def, PaperLib.localCofactor_one]
  rwa [hfun]

/-- All-$A$ prime-error interface to `koukoulopoulos_multiplicative_asymptotic`: when a family of
multiplicative functions satisfies the Chebyshev prime-sum bound for every exponent $A > 0$ with
implied constant $B_{\mathrm{prime}}(A) > 0$, the threshold exponent $A_0$ is discharged
automatically. -/
theorem koukoulopoulos_multiplicative_asymptotic_forall_A {k : ℝ} (hk : 0 < k)
    (J : ℕ) (hJ : 1 ≤ J) {ε : ℝ} (hε : 0 < ε)
    {B_prime : ℝ → ℝ} (hB_pos : ∀ A : ℝ, 0 < A → 0 < B_prime A) :
    ∃ C_err C_coeff : ℝ, 0 < C_err ∧ 0 < C_coeff ∧
      ∀ {Q : ℝ}, 2 < Q →
      ∀ (f : ArithmeticFunction ℂ) (α : ℂ),
        f.IsMultiplicative →
        (∀ n : ℕ, ‖f n‖ ≤ divisorPow k n) →
        (∀ A : ℝ, 0 < A → ∀ y : ℝ, Q ≤ y →
          ‖(∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)) - α * (y : ℂ)‖ ≤
            B_prime A * y / (Real.log y) ^ A) →
        ∃ c : ℕ → ℂ,
          HasOrderedEulerProduct α f (c 0) ∧
          (∀ j < J, ‖c j‖ ≤ C_coeff * (Real.log Q) ^ ((j : ℝ) + 2 * k)) ∧
          (∀ x : ℝ, Real.exp ((Real.log Q) ^ (1 + ε)) ≤ x →
            ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
                (x : ℂ) * ∑ j ∈ Finset.range J,
                  c j * (Real.log x : ℂ) ^ (α - (j : ℂ) - 1) /
                    Complex.Gamma (α - (j : ℂ))‖ ≤
              C_err * x * (Real.log Q) ^ (2 * k + (J : ℝ)) /
                (Real.log x) ^ ((J : ℝ) + 1 - α.re)) := by
  obtain ⟨A₀, hA₀, H⟩ := koukoulopoulos_multiplicative_asymptotic hk J hJ hε
  obtain ⟨C_err, C_coeff, hCe, hCc, H'⟩ := H (hB_pos A₀ hA₀)
  exact ⟨C_err, C_coeff, hCe, hCc, fun hQ f α hmul hdiv hprime ↦
    H' hQ f α hmul hdiv (hprime A₀ hA₀)⟩

/-- Mean-zero prime-average specialization ($\alpha = 0$) of
`koukoulopoulos_multiplicative_asymptotic`: because $1 / \Gamma(-j) = 0$ for all $j \in \mathbb{N}$,
the entire main-term sum vanishes identically, yielding quantitative logarithmic cancellation
$\|\sum_{1 \le n \le x} f(n)\| \le C_{\mathrm{err}} x (\log Q)^{2k + J} / (\log x)^{J + 1}$. -/
theorem koukoulopoulos_multiplicative_asymptotic_zero_avg {k : ℝ} (hk : 0 < k)
    (J : ℕ) (hJ : 1 ≤ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : ℝ, 0 < A₀ ∧
      ∀ {B_prime : ℝ}, 0 < B_prime →
        ∃ C_err : ℝ, 0 < C_err ∧
          ∀ {Q : ℝ}, 2 < Q →
          ∀ f : ArithmeticFunction ℂ,
            f.IsMultiplicative →
            (∀ n : ℕ, ‖f n‖ ≤ divisorPow k n) →
            (∀ y : ℝ, Q ≤ y →
              ‖∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)‖ ≤
                B_prime * y / (Real.log y) ^ A₀) →
            ∀ x : ℝ, Real.exp ((Real.log Q) ^ (1 + ε)) ≤ x →
              ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
                C_err * x * (Real.log Q) ^ (2 * k + (J : ℝ)) /
                  (Real.log x) ^ ((J : ℝ) + 1) := by
  obtain ⟨A₀, hA₀, H⟩ := koukoulopoulos_multiplicative_asymptotic hk J hJ hε
  refine ⟨A₀, hA₀, fun {B_prime} hB ↦ ?_⟩
  obtain ⟨C_err, _, hCe, _, H'⟩ := H hB
  refine ⟨C_err, hCe, fun {Q} hQ f hmul hdiv hprime x hx ↦ ?_⟩
  obtain ⟨c, _, _, hbound⟩ := H' hQ f 0 hmul hdiv fun y hy ↦ by simpa using hprime y hy
  have h := hbound x hx
  rwa [koukoulopoulos_mainTerm_eq_zero_of_zero, mul_zero, sub_zero, Complex.zero_re, sub_zero] at h

/-! ### Base-Case Witnesses and Hypothesis-Sharpness Counterexamples -/

/-- For every $n \in \mathbb{N}$, the arithmetic zeta function $\zeta \colon \mathbb{N} \to
\mathbb{C}$ satisfies $\|\zeta(n)\| \le \tau_1(n)$. -/
theorem norm_zeta_le_divisorPow_one (n : ℕ) :
    ‖(ζ : ArithmeticFunction ℂ) n‖ ≤ divisorPow 1 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [divisorPow_one_left, natCoe_apply, natCoe_apply, zeta_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    simp

/-- Unconditional positive base case (proved under standard Lean axioms): at $\alpha = 1$, the
ordered Euler product of $\zeta \colon \mathbb{N} \to \mathbb{C}$ converges to $1$. -/
theorem hasOrderedEulerProduct_one_zeta :
    HasOrderedEulerProduct 1 (ζ : ArithmeticFunction ℂ) 1 := by
  have hzeta : (ζ : ArithmeticFunction ℂ) = divisorPow 1 := by
    ext n; rw [divisorPow_one_left, natCoe_apply]
  rw [hzeta]
  exact hasOrderedEulerProduct_divisorPow_self 1

@[simp]
theorem orderedEulerProductConst_one_zeta :
    orderedEulerProductConst 1 (ζ : ArithmeticFunction ℂ) = 1 :=
  hasOrderedEulerProduct_one_zeta.orderedEulerProductConst_eq

private lemma sum_Icc_zeta_complex_eq_floor {x : ℝ} :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ζ : ArithmeticFunction ℂ) n = (⌊x⌋₊ : ℂ) := by
  have hcongr : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ζ : ArithmeticFunction ℂ) n =
      ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℂ) := Finset.sum_congr rfl fun n hn ↦ by
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [natCoe_apply, zeta_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hn0, Nat.cast_one]
  rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

/-- Unconditional positive base case (proved under standard Lean axioms): for $f = \zeta$,
$\alpha = 1$, $k = 1$, and $J = 1$, the Koukoulopoulos asymptotic remainder bound holds for all
$Q > 2$, $\varepsilon > 0$, and $x \ge \exp\bigl((\log Q)^{1 + \varepsilon}\bigr)$. -/
theorem exists_norm_sum_zeta_sub_main_le {Q ε : ℝ} (hQ : 2 < Q) (hε : 0 < ε) :
    ∃ C > 0, ∀ x : ℝ, Real.exp ((Real.log Q) ^ (1 + ε)) ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ζ : ArithmeticFunction ℂ) n) -
          (x : ℂ) * (1 * (Real.log x : ℂ) ^ ((1 : ℂ) - 0 - 1) / Complex.Gamma 1)‖ ≤
        C * x * (Real.log Q) ^ (3 : ℝ) / (Real.log x) ^ (1 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogQ_ge : Real.log 2 ≤ Real.log Q := Real.log_le_log zero_lt_two hQ.le
  refine ⟨(Real.log 2)⁻¹ ^ 3, by positivity, fun x hx ↦ ?_⟩
  have hrpow_pos : 0 < (Real.log 2) ^ (1 + ε) := Real.rpow_pos_of_pos hlog2_pos (1 + ε)
  have hrpow_le : (Real.log 2) ^ (1 + ε) ≤ (Real.log Q) ^ (1 + ε) :=
    Real.rpow_le_rpow hlog2_pos.le hlogQ_ge (by linarith)
  have hx_gt_one : 1 < x :=
    (Real.one_lt_exp_iff.mpr hrpow_pos).trans_le ((Real.exp_le_exp.mpr hrpow_le).trans hx)
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt_one
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt_one
  have hmain : (x : ℂ) * (1 * (Real.log x : ℂ) ^ ((1 : ℂ) - 0 - 1) / Complex.Gamma 1) =
      (x : ℂ) := by
    rw [sub_zero, sub_self, Complex.cpow_zero, mul_one, Complex.Gamma_one, div_one, mul_one]
  have hlhs : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ζ : ArithmeticFunction ℂ) n) -
      (x : ℂ) * (1 * (Real.log x : ℂ) ^ ((1 : ℂ) - 0 - 1) / Complex.Gamma 1)‖ ≤ 1 := by
    rw [sum_Icc_zeta_complex_eq_floor, hmain, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx_pos.le))]
    linarith [Nat.lt_floor_add_one x]
  have hQ_term : 1 ≤ (Real.log 2)⁻¹ ^ 3 * (Real.log Q) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      (1 : ℝ) = (Real.log 2)⁻¹ ^ 3 * (Real.log 2) ^ 3 := by field_simp [hlog2_pos.ne']
      _ ≤ (Real.log 2)⁻¹ ^ 3 * (Real.log Q) ^ 3 := by gcongr
  have hx_term : 1 ≤ x / (Real.log x) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (one_le_div hlogx_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hx_pos])
  calc
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ζ : ArithmeticFunction ℂ) n) -
        (x : ℂ) * (1 * (Real.log x : ℂ) ^ ((1 : ℂ) - 0 - 1) / Complex.Gamma 1)‖
      ≤ 1 := hlhs
    _ ≤ ((Real.log 2)⁻¹ ^ 3 * (Real.log Q) ^ (3 : ℝ)) * (x / (Real.log x) ^ (1 : ℝ)) :=
        one_le_mul_of_one_le_of_one_le hQ_term hx_term
    _ = (Real.log 2)⁻¹ ^ 3 * x * (Real.log Q) ^ (3 : ℝ) / (Real.log x) ^ (1 : ℝ) := by ring

/-- Hypothesis-sharpness counterexample for general $J \ge 1$ and $Q > 2$ (proved under standard
Lean axioms): at $\alpha = 0$, the multiplicative function $f = \zeta$ fails the Koukoulopoulos
summatory bound for every $C_{\mathrm{err}} > 0$ and every coefficient sequence $c \colon \mathbb{N}
\to \mathbb{C}$, showing that the prime-average hypothesis matching $\alpha$ cannot be omitted. -/
theorem not_koukoulopoulos_bound_zeta_zero_avg {J : ℕ} (hJ : 1 ≤ J) {Q : ℝ} (hQ : 2 < Q)
    (ε : ℝ) :
    ¬ ∃ (C_err : ℝ) (c : ℕ → ℂ), 0 < C_err ∧
      ∀ x : ℝ, Real.exp ((Real.log Q) ^ (1 + ε)) ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ζ : ArithmeticFunction ℂ) n) -
            (x : ℂ) * ∑ j ∈ Finset.range J,
              c j * (Real.log x : ℂ) ^ ((0 : ℂ) - (j : ℂ) - 1) /
                Complex.Gamma ((0 : ℂ) - (j : ℂ))‖ ≤
          C_err * x * (Real.log Q) ^ (2 * (1 : ℝ) + (J : ℝ)) /
            (Real.log x) ^ ((J : ℝ) + 1 - (0 : ℂ).re) := by
  rintro ⟨C_err, c, hCe, hbound⟩
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (one_lt_two.trans hQ)
  let A : ℝ := (Real.log Q) ^ (1 + ε)
  let P : ℝ := (Real.log Q) ^ (2 * (1 : ℝ) + (J : ℝ))
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hlogQ_pos _
  have hP_pos : 0 < P := Real.rpow_pos_of_pos hlogQ_pos _
  have hCP_pos : 0 < C_err * P := mul_pos hCe hP_pos
  let M : ℝ := A + 2 * (C_err * P) + 2
  have hM_ge_A : A ≤ M := by dsimp [M]; linarith
  have hM_gt_two : 2 < M := by dsimp [M]; linarith
  let x : ℝ := Real.exp M
  have hx_gt_two : 2 < x := by
    have hexp := Real.add_one_le_exp M
    dsimp [x]; linarith
  have hspec := hbound x (Real.exp_le_exp.mpr hM_ge_A)
  rw [sum_Icc_zeta_complex_eq_floor, koukoulopoulos_mainTerm_eq_zero_of_zero, mul_zero, sub_zero,
    Complex.norm_natCast, Complex.zero_re, sub_zero, show Real.log x = M from Real.log_exp M]
    at hspec
  change (⌊x⌋₊ : ℝ) ≤ C_err * x * P / M ^ ((J : ℝ) + 1) at hspec
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    linarith
  have hM_le_rpow : M ≤ M ^ ((J : ℝ) + 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ M) hJ1
  have h2CP_lt_rpow : 2 * (C_err * P) < M ^ ((J : ℝ) + 1) :=
    (show 2 * (C_err * P) < M by dsimp [M]; linarith).trans_le hM_le_rpow
  have hrhs_lt : C_err * x * P / M ^ ((J : ℝ) + 1) < x / 2 := by
    rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) zero_lt_two]
    nlinarith
  have hlhs_gt : x / 2 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  linarith

/-- Hypothesis-sharpness counterexample (proved under standard Lean axioms): when the prime-average
hypothesis is omitted, $f = \zeta$ satisfies both `f.IsMultiplicative` and
`∀ n, ‖f n‖ ≤ divisorPow 1 n`, yet at $\alpha = 0$, $J = 1$, $Q = 3$, and $\varepsilon = 1$ no
constant $C_{\mathrm{err}} > 0$ and coefficient sequence $c \colon \mathbb{N} \to \mathbb{C}$
satisfy Koukoulopoulos's asymptotic inequality. -/
theorem not_koukoulopoulos_bound_without_prime_avg :
    (ζ : ArithmeticFunction ℂ).IsMultiplicative ∧
    (∀ n : ℕ, ‖(ζ : ArithmeticFunction ℂ) n‖ ≤ divisorPow 1 n) ∧
    ¬ ∃ (C_err : ℝ) (c : ℕ → ℂ), 0 < C_err ∧
      ∀ x : ℝ, Real.exp ((Real.log 3) ^ (1 + (1 : ℝ))) ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ζ : ArithmeticFunction ℂ) n) -
            (x : ℂ) * ∑ j ∈ Finset.range 1,
              c j * (Real.log x : ℂ) ^ ((0 : ℂ) - (j : ℂ) - 1) /
                Complex.Gamma ((0 : ℂ) - (j : ℂ))‖ ≤
          C_err * x * (Real.log 3) ^ (2 * (1 : ℝ) + (1 : ℝ)) /
            (Real.log x) ^ ((1 : ℝ) + 1 - (0 : ℂ).re) :=
  ⟨isMultiplicative_zeta.natCast, norm_zeta_le_divisorPow_one, by
    simpa using not_koukoulopoulos_bound_zeta_zero_avg le_rfl (by norm_num : (2 : ℝ) < 3) 1⟩

end ArithmeticFunction
