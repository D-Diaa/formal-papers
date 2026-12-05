module

public import PaperLib.NumberTheory.Multiplicative.SelbergDelange.KoukoulopoulosTrunc
public import PaperLib.NumberTheory.Multiplicative.SelbergDelange.LogZetaOne
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Uniform Euler-Product Estimates and Limit Coefficients for Koukoulopoulos's Theorem

This module proves the uniform analytic, derivative, vertical-strip, and limit-coefficient
estimates for the smoothly truncated Euler product
`eulerProdSmall α f ⌊X⌋₊ s = ∏_{p ≤ X} localCofactor α f p s` and the normalized integrand
`hTrunc α f r X s = eulerProdSmall α f ⌊X⌋₊ s * exp(α * logZetaOne s) / ∏_{j=0}^r (s + j)`.

## Main declarations

- `PaperLib.pMin`, `PaperLib.qEff`
- `PaperLib.eulerProdSmall`, `PaperLib.eulerProdTail`, `PaperLib.tailLogSum`
- `PaperLib.zetaFactor`, `PaperLib.hTrunc`, `PaperLib.expDerivSeq`
- `PaperLib.hTrunc_recurrence`, `PaperLib.zetaFactor_recurrence`
- `PaperLib.exists_zetaFactor_deriv_bound`
- `PaperLib.exists_hTrunc_uniform_package`
-/

public section

open Filter Finset Complex
open scoped Topology

namespace PaperLib

/-! ### Thresholds, Truncated Euler Products, and Faà di Bruno Sequence -/

/-- Prime cutoff $P_{\min}(k) \coloneqq \max(e^4, (4(2k + 1))^2 + 1)$ above which every local
Euler factor admits a convergent logarithmic remainder expansion on $\mathrm{Re}(s) \ge 3/4$. -/
noncomputable def pMin (k : ℝ) : ℝ :=
  max (Real.exp 4) ((4 * (2 * k + 1)) ^ 2 + 1)

/-- Effective cutoff $Q_{\mathrm{eff}}(k, Q) \coloneqq \max(Q + 1, P_{\min}(k))$. -/
noncomputable def qEff (k Q : ℝ) : ℝ :=
  max (Q + 1) (pMin k)

/-- Partial Euler product of local co-factors over primes $p \le N$. -/
noncomputable def eulerProdSmall (α : ℂ) (f : ArithmeticFunction ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ Nat.primesLE N, localCofactor α f p s

/-- Definitional formula for `PaperLib.eulerProdSmall`. -/
theorem eulerProdSmall_def (α : ℂ) (f : ArithmeticFunction ℂ) (N : ℕ) (s : ℂ) :
    eulerProdSmall α f N s = ∏ p ∈ Nat.primesLE N, localCofactor α f p s := by
  rfl

/-- Tail Euler product of local co-factors over primes $N_0 < p \le N_1$. -/
noncomputable def eulerProdTail (α : ℂ) (f : ArithmeticFunction ℂ) (N₀ N₁ : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ Nat.primesLE N₁ \ Nat.primesLE N₀, localCofactor α f p s

/-- Logarithmic sum of tail local co-factors over primes $N_0 < p \le N_1$. -/
noncomputable def tailLogSum (α : ℂ) (f : ArithmeticFunction ℂ) (N₀ N₁ : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ Nat.primesLE N₁ \ Nat.primesLE N₀,
    (ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-s) +
      localCofactorLogRem α f p s)

/-- Definitional formula for `PaperLib.tailLogSum`. -/
theorem tailLogSum_def (α : ℂ) (f : ArithmeticFunction ℂ) (N₀ N₁ : ℕ) (s : ℂ) :
    tailLogSum α f N₀ N₁ s =
      ∑ p ∈ Nat.primesLE N₁ \ Nat.primesLE N₀,
        (ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-s) +
          localCofactorLogRem α f p s) := by
  rfl

/-- Normalized holomorphic zeta factor
$\exp(\alpha \cdot \mathrm{logZetaOne}(s)) / \prod_{j=0}^r (s + j)$. -/
noncomputable def zetaFactor (α : ℂ) (r : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (α * logZetaOne s) / ∏ j ∈ Finset.range (r + 1), (s + (j : ℂ))

/-- Definitional formula for `PaperLib.zetaFactor`. -/
theorem zetaFactor_def (α : ℂ) (r : ℕ) (s : ℂ) :
    zetaFactor α r s =
      Complex.exp (α * logZetaOne s) / ∏ j ∈ Finset.range (r + 1), (s + (j : ℂ)) := by
  rfl

/-- Product `eulerProdSmall α f ⌊X⌋₊ s * zetaFactor α r s` of the partial Euler product and
`zetaFactor α r`. -/
noncomputable def hTrunc (α : ℂ) (f : ArithmeticFunction ℂ) (r : ℕ) (X : ℝ) (s : ℂ) : ℂ :=
  eulerProdSmall α f ⌊X⌋₊ s * zetaFactor α r s

/-- Definitional formula for `PaperLib.hTrunc`. -/
theorem hTrunc_def (α : ℂ) (f : ArithmeticFunction ℂ) (r : ℕ) (X : ℝ) (s : ℂ) :
    hTrunc α f r X s = eulerProdSmall α f ⌊X⌋₊ s * zetaFactor α r s := by
  rfl

/-- Bell-polynomial recursion sequence encoding the iterated derivatives of $\exp \circ L$:
`iteratedDeriv n (exp ∘ L) s = expDerivSeq (fun j ↦ iteratedDeriv j L s) n * exp (L s)`. -/
def expDerivSeq (v : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * v (k + 1) * expDerivSeq v (n - k)

/-- Base value of `PaperLib.expDerivSeq` at index $0$. -/
@[simp]
theorem expDerivSeq_zero (v : ℕ → ℂ) : expDerivSeq v 0 = 1 := by
  simp [expDerivSeq]

/-- Evaluation of `zetaFactor α 0` at $s = 1$. -/
@[simp]
theorem zetaFactor_zero_one (α : ℂ) : zetaFactor α 0 1 = 1 := by
  simp [zetaFactor_def, logZetaOne_one]

/-- Exact algebraic recurrence relating `zetaFactor α r` and `zetaFactor α (r + 1)`. -/
theorem zetaFactor_recurrence (α : ℂ) (r : ℕ) {s : ℂ} (hs : s + ((r + 1 : ℕ) : ℂ) ≠ 0) :
    zetaFactor α r s = (((r + 2 : ℕ) : ℂ) + (s - 1)) * zetaFactor α (r + 1) s := by
  rw [zetaFactor_def, zetaFactor_def]
  conv_rhs => rw [Finset.prod_range_succ]
  have hlin : (((r + 2 : ℕ) : ℂ) + (s - 1)) = s + ((r + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hlin, mul_div_assoc', mul_comm (s + ((r + 1 : ℕ) : ℂ)), mul_div_mul_right _ _ hs]

/-- Exact algebraic recurrence relating `hTrunc α f r X` and `hTrunc α f (r + 1) X`. -/
theorem hTrunc_recurrence (α : ℂ) (f : ArithmeticFunction ℂ) (r : ℕ) (X : ℝ) {s : ℂ}
    (hs : s + ((r + 1 : ℕ) : ℂ) ≠ 0) :
    hTrunc α f r X s = (((r + 2 : ℕ) : ℂ) + (s - 1)) * hTrunc α f (r + 1) X s := by
  rw [hTrunc_def, hTrunc_def, zetaFactor_recurrence α r hs]
  ring

/-! ### Elementary Calculus and Bell-Polynomial Helpers -/

/-- Lower bound $e^4 \le P_{\min}(k)$. -/
theorem pMin_ge_exp4 (k : ℝ) : Real.exp 4 ≤ pMin k :=
  le_max_left _ _

/-- Lower bound $(4(2k + 1))^2 + 1 \le P_{\min}(k)$. -/
theorem pMin_ge_sq (k : ℝ) : (4 * (2 * k + 1)) ^ 2 + 1 ≤ pMin k :=
  le_max_right _ _

/-- Lower bound $4 \le \log P_{\min}(k)$. -/
theorem log_pMin_ge_four (k : ℝ) : (4 : ℝ) ≤ Real.log (pMin k) := by
  rw [← Real.log_exp 4]
  exact Real.log_le_log (Real.exp_pos 4) (pMin_ge_exp4 k)

/-- Lower bound $4 \le \log Q_{\mathrm{eff}}(k, Q)$. -/
theorem log_qEff_ge_four (k Q : ℝ) : (4 : ℝ) ≤ Real.log (qEff k Q) := by
  have hpos : 0 < pMin k := (Real.exp_pos 4).trans_le (pMin_ge_exp4 k)
  exact (log_pMin_ge_four k).trans (Real.log_le_log hpos (le_max_right _ _))

/-- Lower bound $Q \le \lfloor Q_{\mathrm{eff}}(k, Q) \rfloor$. -/
theorem Q_le_floor_qEff (k Q : ℝ) : Q ≤ (⌊qEff k Q⌋₊ : ℝ) := by
  have h1 : Q + 1 ≤ qEff k Q := le_max_left _ _
  have h2 : qEff k Q < (⌊qEff k Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

/-- Lower bound $P_{\min}(k) \le Q_{\mathrm{eff}}(k, Q)$. -/
theorem pMin_le_qEff (k Q : ℝ) : pMin k ≤ qEff k Q :=
  le_max_right _ _

/-- Comparison $\log Q_{\mathrm{eff}}(k, Q) \le \max(2, \log P_{\min}(k) / \log 2) \log Q$
for $Q > 2$. -/
theorem log_qEff_le_mul_log {k Q : ℝ} (hQ : 2 < Q) :
    Real.log (qEff k Q) ≤ max 2 (Real.log (pMin k) / Real.log 2) * Real.log Q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogQ : Real.log 2 < Real.log Q := Real.log_lt_log zero_lt_two hQ
  have hlogQ_pos : 0 < Real.log Q := hlog2.trans hlogQ
  rcases le_total (Q + 1) (pMin k) with hle | hle
  · rw [qEff, max_eq_right hle]
    calc Real.log (pMin k)
      _ = (Real.log (pMin k) / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ max 2 (Real.log (pMin k) / Real.log 2) * Real.log Q := by
          refine mul_le_mul (le_max_right _ _) hlogQ.le hlog2.le ?_
          exact (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  · rw [qEff, max_eq_left hle]
    have hsq : Q + 1 ≤ Q ^ 2 := by nlinarith
    have hlog_sq : Real.log (Q + 1) ≤ 2 * Real.log Q := by
      have h1 : Real.log (Q + 1) ≤ Real.log (Q ^ 2) := Real.log_le_log (by linarith) hsq
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    calc Real.log (Q + 1)
      _ ≤ 2 * Real.log Q := hlog_sq
      _ ≤ max 2 (Real.log (pMin k) / Real.log 2) * Real.log Q :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hlogQ_pos.le

/-- Splitting `eulerProdSmall α f N₁` into `eulerProdSmall α f N₀ * eulerProdTail α f N₀ N₁`. -/
theorem eulerProdSmall_eq_mul_tail (α : ℂ) (f : ArithmeticFunction ℂ) {N₀ N₁ : ℕ}
    (hN : N₀ ≤ N₁) (s : ℂ) :
    eulerProdSmall α f N₁ s = eulerProdSmall α f N₀ s * eulerProdTail α f N₀ N₁ s := by
  rw [eulerProdSmall_def, eulerProdSmall_def, eulerProdTail]
  have hsub : Nat.primesLE N₀ ⊆ Nat.primesLE N₁ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hN, (Nat.mem_primesLE.mp hp).2⟩
  rw [← Finset.prod_sdiff hsub, mul_comm]

/-- Exponential representation `eulerProdTail α f N₀ N₁ s = exp (tailLogSum α f N₀ N₁ s)`
above the prime threshold $P_{\min}(k)$ on $\mathrm{Re}(s) \ge 5/8$. -/
theorem eulerProdTail_eq_exp_tailLogSum {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) (hα : ‖α‖ ≤ k)
    {N₀ N₁ : ℕ} (hN₀ : ⌊pMin k⌋₊ ≤ N₀) {s : ℂ} (hs : (5 / 8 : ℝ) ≤ s.re) :
    eulerProdTail α f N₀ N₁ s = Complex.exp (tailLogSum α f N₀ N₁ s) := by
  rw [eulerProdTail, tailLogSum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_mem : p ∈ Nat.primesLE N₁ := (Finset.mem_sdiff.mp hp).1
  have hp_not : p ∉ Nat.primesLE N₀ := (Finset.mem_sdiff.mp hp).2
  have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp_mem).2
  have hp_gt : N₀ < p := by
    by_contra hle
    exact hp_not (Nat.mem_primesLE.mpr ⟨not_lt.mp hle, hp_prime⟩)
  have hp_real_gt : pMin k < (p : ℝ) := by
    have h1 : ⌊pMin k⌋₊ < p := hN₀.trans_lt hp_gt
    exact (Nat.lt_floor_add_one (pMin k)).trans_le (by exact_mod_cast h1)
  have hp_large : (4 * (2 * k + 1)) ^ 2 ≤ (p : ℝ) := by
    linarith [pMin_ge_sq k]
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
  have hsqrt_ge : 4 * (2 * k + 1) ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (2 * k + 1))]
    exact Real.sqrt_le_sqrt hp_large
  have hsmall : (2 * k + 1) * (p : ℝ) ^ (-s.re) ≤ 1 / 4 := by
    have h1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp_one (by linarith)
    have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (p : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    have h3 : (2 * k + 1) * (Real.sqrt (p : ℝ))⁻¹ ≤ 1 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp_prime.pos))]
      linarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (h2 ▸ h3)
  exact (exp_add_localCofactorLogRem hk hmul hf hα hp_prime (by linarith) hsmall).symm

/-- Holomorphicity of `eulerProdSmall α f N` on $\mathrm{Re}(s) > 1/2$. -/
theorem differentiableOn_eulerProdSmall {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ}
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) (hα : ‖α‖ ≤ k)
    (N : ℕ) :
    DifferentiableOn ℂ (eulerProdSmall α f N) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  have heq : eulerProdSmall α f N = fun s ↦ ∏ p ∈ Nat.primesLE N, localCofactor α f p s :=
    funext fun s ↦ eulerProdSmall_def α f N s
  rw [heq]
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      DifferentiableOn ℂ (fun s ↦ ∏ p ∈ S, localCofactor α f p s)
        {s : ℂ | (1 / 2 : ℝ) < s.re} := by
    intro S hS
    induction S using Finset.induction with
    | empty =>
      simp
    | insert a s ha ih =>
      have hfun : (fun z ↦ ∏ p ∈ insert a s, localCofactor α f p z) =
          fun z ↦ localCofactor α f a z * ∏ p ∈ s, localCofactor α f p z :=
        funext fun z ↦ Finset.prod_insert ha
      rw [hfun]
      have hsub : {z : ℂ | (1 / 2 : ℝ) < z.re} ⊆ {z : ℂ | (0 : ℝ) < z.re} := fun z hz ↦ by
        change (0 : ℝ) < z.re; change (1 / 2 : ℝ) < z.re at hz; linarith
      have hloc :=
        (differentiableOn_localCofactor hk hf hα (hS a (Finset.mem_insert_self a s))).mono hsub
      exact hloc.mul (ih fun p hp ↦ hS p (Finset.mem_insert_of_mem hp))
  exact hprod (Nat.primesLE N) fun p hp ↦ (Nat.mem_primesLE.mp hp).2

/-- Faà di Bruno formula for iterated derivatives of $\exp \circ L$ on an open set $U \subseteq
\mathbb{C}$. -/
theorem iteratedDeriv_comp_exp {U : Set ℂ} (hU : IsOpen U) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L U) :
    ∀ (n : ℕ) {s : ℂ}, s ∈ U →
      iteratedDeriv n (fun z ↦ Complex.exp (L z)) s =
        expDerivSeq (fun j ↦ iteratedDeriv j L s) n * Complex.exp (L s)
  | 0, s, _ => by simp
  | n + 1, s, hs => by
    have hcdL : ContDiffOn ℂ (⊤ : WithTop ℕ∞) L U := hL.contDiffOn hU
    have hcdExp : ContDiffOn ℂ (⊤ : WithTop ℕ∞) (fun z ↦ Complex.exp (L z)) U :=
      Complex.contDiff_exp.comp_contDiffOn hcdL
    have hstep : iteratedDeriv (n + 1) (fun z ↦ Complex.exp (L z)) s =
        iteratedDeriv n (fun z ↦ deriv L z * Complex.exp (L z)) s := by
      rw [iteratedDeriv_succ']
      refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
      filter_upwards [hU.mem_nhds hs] with z hz
      have hd : HasDerivAt L (deriv L z) z :=
        (hL.differentiableAt (hU.mem_nhds hz)).hasDerivAt
      simpa [mul_comm] using hd.cexp.deriv
    rw [hstep]
    have hcd1 : ContDiffAt ℂ (n : WithTop ℕ∞) (deriv L) s := by
      have h1 : ContDiffOn ℂ (⊤ : WithTop ℕ∞) (deriv L) U :=
        (hL.deriv hU).contDiffOn hU
      exact (h1.contDiffAt (hU.mem_nhds hs)).of_le le_top
    have hcd2 : ContDiffAt ℂ (n : WithTop ℕ∞) (fun z ↦ Complex.exp (L z)) s :=
      (hcdExp.contDiffAt (hU.mem_nhds hs)).of_le le_top
    change iteratedDeriv n ((deriv L) * (fun z ↦ Complex.exp (L z))) s = _
    rw [iteratedDeriv_mul hcd1 hcd2]
    simp only [expDerivSeq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← iteratedDeriv_succ', iteratedDeriv_comp_exp hU hL (n - k) hs]
    ring

/-- Uniform polynomial bound for `expDerivSeq v n` under $\|v_j\| \le M$ ($1 \le j \le n$,
$M \ge 1$). -/
theorem exists_expDerivSeq_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℕ → ℂ) (M : ℝ), 1 ≤ M →
      (∀ j : ℕ, 1 ≤ j → j ≤ n → ‖v j‖ ≤ M) → ‖expDerivSeq v n‖ ≤ C * M ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simp⟩
    · choose C_sub hC_pos hC_bd using fun (m : ℕ) (hm : m < n + 1) ↦ ih m hm
      let C_max : ℝ := 1 + ∑ m ∈ Finset.range (n + 1),
        if h : m < n + 1 then C_sub m h else 0
      have hC_max_pos : 0 < C_max := by
        refine add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun m _ ↦ ?_)
        split_ifs with h
        · exact (hC_pos m h).le
        · exact le_rfl
      have hC_le : ∀ m (hm : m < n + 1), C_sub m hm ≤ C_max := fun m hm ↦ by
        have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr hm
        have hsingle : C_sub m hm ≤
            ∑ i ∈ Finset.range (n + 1), if h : i < n + 1 then C_sub i h else 0 := by
          have hterm : (if h : m < n + 1 then C_sub m h else 0) = C_sub m hm := by simp [hm]
          rw [← hterm]
          refine Finset.single_le_sum
            (f := fun i ↦ if h : i < n + 1 then C_sub i h else 0) (fun i _ ↦ ?_) hmem
          split_ifs with hi
          · exact (hC_pos i hi).le
          · exact le_rfl
        linarith
      refine ⟨(2 : ℝ) ^ n * C_max, by positivity, fun v M hM hv ↦ ?_⟩
      simp only [expDerivSeq]
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
      calc ‖∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * v (k + 1) * expDerivSeq v (n - k)‖
        _ ≤ ∑ k ∈ Finset.range (n + 1),
              ‖(n.choose k : ℂ) * v (k + 1) * expDerivSeq v (n - k)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℝ) * (C_max * M ^ (n + 1)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hlt : n - k < n + 1 := by omega
            have hvk : ‖v (k + 1)‖ ≤ M := hv (k + 1) (by omega) (by omega)
            have hrec : ‖expDerivSeq v (n - k)‖ ≤ C_sub (n - k) hlt * M ^ (n - k) :=
              hC_bd (n - k) hlt v M hM (fun j hj1 hj2 ↦ hv j hj1 (by omega))
            have hpow : M ^ (n - k) ≤ M ^ n := pow_le_pow_right₀ hM (by omega)
            rw [norm_mul, norm_mul, Complex.norm_natCast]
            calc (n.choose k : ℝ) * ‖v (k + 1)‖ * ‖expDerivSeq v (n - k)‖
              _ ≤ (n.choose k : ℝ) * M * (C_max * M ^ n) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hvk (Nat.cast_nonneg _))
                    (hrec.trans (mul_le_mul (hC_le _ hlt) hpow (by positivity) hC_max_pos.le))
                    (norm_nonneg _) (by positivity)
              _ = (n.choose k : ℝ) * (C_max * M ^ (n + 1)) := by rw [pow_succ]; ring
        _ = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) * (C_max * M ^ (n + 1)) := by
            rw [← Finset.sum_mul]
        _ = (2 : ℝ) ^ n * C_max * M ^ (n + 1) := by
            have hbin : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n := by
              exact_mod_cast Nat.sum_range_choose n
            rw [hbin]; ring

/-- Uniform Lipschitz bound for `expDerivSeq` under $\|v_j\|, \|w_j\| \le M$ and
$\|v_j - w_j\| \le \varepsilon$ ($1 \le j \le n$, $M \ge 1$). -/
theorem exists_expDerivSeq_sub_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v w : ℕ → ℂ) (M ε : ℝ), 1 ≤ M → 0 ≤ ε →
      (∀ j : ℕ, 1 ≤ j → j ≤ n → ‖v j‖ ≤ M ∧ ‖w j‖ ≤ M ∧ ‖v j - w j‖ ≤ ε) →
      ‖expDerivSeq v n - expDerivSeq w n‖ ≤ C * M ^ n * ε := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · exact ⟨1, zero_lt_one, fun _ _ _ _ _ hε _ ↦ by
        simp only [expDerivSeq, sub_self, norm_zero, pow_zero, mul_one, one_mul]
        exact hε⟩
    · choose C_lip hClip_pos hClip_bd using fun (m : ℕ) (hm : m < n + 1) ↦ ih m hm
      choose C_val hCval_pos hCval_bd using fun (m : ℕ) (_ : m < n + 1) ↦ exists_expDerivSeq_bound m
      let C_tot : ℝ := 1 + ∑ m ∈ Finset.range (n + 1),
        if h : m < n + 1 then C_lip m h + C_val m h else 0
      have hCtot_pos : 0 < C_tot := by
        refine add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun m _ ↦ ?_)
        split_ifs with h
        · linarith [hClip_pos m h, hCval_pos m h]
        · exact le_rfl
      have hC_le : ∀ m (hm : m < n + 1), C_lip m hm + C_val m hm ≤ C_tot := fun m hm ↦ by
        have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr hm
        have hsingle : C_lip m hm + C_val m hm ≤
            ∑ i ∈ Finset.range (n + 1),
              if h : i < n + 1 then C_lip i h + C_val i h else 0 := by
          have hterm :
              (if h : m < n + 1 then C_lip m h + C_val m h else 0) = C_lip m hm + C_val m hm := by
            simp [hm]
          rw [← hterm]
          refine Finset.single_le_sum
            (f := fun i ↦ if h : i < n + 1 then C_lip i h + C_val i h else 0) (fun i _ ↦ ?_) hmem
          split_ifs with hi
          · linarith [hClip_pos i hi, hCval_pos i hi]
          · exact le_rfl
        linarith
      refine ⟨(2 : ℝ) ^ n * C_tot, by positivity, fun v w M ε hM hε hvw ↦ ?_⟩
      simp only [expDerivSeq]
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ k ∈ Finset.range (n + 1),
              ((n.choose k : ℂ) * v (k + 1) * expDerivSeq v (n - k) -
               (n.choose k : ℂ) * w (k + 1) * expDerivSeq w (n - k))‖
        _ ≤ ∑ k ∈ Finset.range (n + 1),
              ‖(n.choose k : ℂ) * v (k + 1) * expDerivSeq v (n - k) -
               (n.choose k : ℂ) * w (k + 1) * expDerivSeq w (n - k)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℝ) * (C_tot * M ^ (n + 1) * ε) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hlt : n - k < n + 1 := by omega
            have hsplit : (n.choose k : ℂ) * v (k + 1) * expDerivSeq v (n - k) -
                (n.choose k : ℂ) * w (k + 1) * expDerivSeq w (n - k) =
                (n.choose k : ℂ) * ((v (k + 1) - w (k + 1)) * expDerivSeq v (n - k) +
                  w (k + 1) * (expDerivSeq v (n - k) - expDerivSeq w (n - k))) := by ring
            rw [hsplit, norm_mul, Complex.norm_natCast]
            have h1 := hvw (k + 1) (by omega) (by omega)
            have hval := hCval_bd (n - k) hlt v M hM (fun j hj1 hj2 ↦ (hvw j hj1 (by omega)).1)
            have hlip := hClip_bd (n - k) hlt v w M ε hM hε
              (fun j hj1 hj2 ↦ hvw j hj1 (by omega))
            have hpow_le : M ^ (n - k) ≤ M ^ n := pow_le_pow_right₀ hM (by omega)
            have hpow_le1 : M ^ (n - k) ≤ M ^ (n + 1) :=
              hpow_le.trans (pow_le_pow_right₀ hM (Nat.le_succ n))
            have hsum_le :
                ‖(v (k + 1) - w (k + 1)) * expDerivSeq v (n - k) +
                  w (k + 1) * (expDerivSeq v (n - k) - expDerivSeq w (n - k))‖ ≤
                C_tot * M ^ (n + 1) * ε := by
              calc ‖(v (k + 1) - w (k + 1)) * expDerivSeq v (n - k) +
                      w (k + 1) * (expDerivSeq v (n - k) - expDerivSeq w (n - k))‖
                _ ≤ ‖v (k + 1) - w (k + 1)‖ * ‖expDerivSeq v (n - k)‖ +
                    ‖w (k + 1)‖ * ‖expDerivSeq v (n - k) - expDerivSeq w (n - k)‖ := by
                    simpa [norm_mul] using norm_add_le
                      ((v (k + 1) - w (k + 1)) * expDerivSeq v (n - k))
                      (w (k + 1) * (expDerivSeq v (n - k) - expDerivSeq w (n - k)))
                _ ≤ ε * (C_val (n - k) hlt * M ^ (n + 1)) +
                    M * (C_lip (n - k) hlt * M ^ n * ε) := by
                    refine add_le_add ?_ ?_
                    · exact mul_le_mul h1.2.2
                        (hval.trans (mul_le_mul_of_nonneg_left hpow_le1 (hCval_pos _ hlt).le))
                        (norm_nonneg _) hε
                    · exact mul_le_mul h1.2.1
                        (hlip.trans (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hpow_le (hClip_pos _ hlt).le) hε))
                        (norm_nonneg _) (by positivity)
                _ = (C_lip (n - k) hlt + C_val (n - k) hlt) * M ^ (n + 1) * ε := by
                    rw [pow_succ]; ring
                _ ≤ C_tot * M ^ (n + 1) * ε := by
                    refine mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (hC_le _ hlt) (by positivity)) hε
            exact mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
        _ = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) * (C_tot * M ^ (n + 1) * ε) := by
            rw [← Finset.sum_mul]
        _ = (2 : ℝ) ^ n * C_tot * M ^ (n + 1) * ε := by
            have hbin : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n := by
              exact_mod_cast Nat.sum_range_choose n
            rw [hbin]; ring

/-- Lipschitz bound $\|\exp(z) - \exp(w)\| \le e^R \|z - w\|$ on the closed ball of radius $R$. -/
theorem norm_exp_sub_exp_le {z w : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖Complex.exp z - Complex.exp w‖ ≤ Real.exp R * ‖z - w‖ := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) R) := convex_closedBall 0 R
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) R := by simpa [Metric.mem_closedBall] using hz
  have hw_mem : w ∈ Metric.closedBall (0 : ℂ) R := by simpa [Metric.mem_closedBall] using hw
  have hbd : ∀ u ∈ Metric.closedBall (0 : ℂ) R, ‖deriv Complex.exp u‖ ≤ Real.exp R := fun u hu ↦ by
    rw [Complex.deriv_exp, Complex.norm_exp]
    have hu_re : u.re ≤ R :=
      (Complex.re_le_norm u).trans (by simpa [Metric.mem_closedBall] using hu)
    exact Real.exp_le_exp.mpr hu_re
  exact hconv.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ Complex.differentiable_exp u)
    hbd hw_mem hz_mem

private lemma sum_Ioc_rpow_neg_five_fourths_le {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) :
    ∑ n ∈ Finset.Ioc N₁ N₂, (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 4 * (N₁ : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hterm : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        4 * ((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - 4 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro n hn
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      positivity
    let φ : ℝ → ℝ := fun t ↦ -4 * t ^ (-(1 / 4 : ℝ))
    have hderiv : ∀ t ∈ Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ),
        HasDerivAt φ (t ^ (-(5 / 4 : ℝ))) t := by
      intro t ht
      have ht_pos : 0 < t := hn1_pos.trans_le ht.1
      have h1 :=
        (Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl ht_pos.ne')).const_mul (-4)
      refine h1.congr_deriv ?_
      rw [show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num]; ring
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hdiff_eq : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    have hlo : ∀ t ∈ Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ),
        (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ t ^ (-(5 / 4 : ℝ)) := fun t ht ↦
      Real.rpow_le_rpow_of_nonpos (hn1_pos.trans_le ht.1) ht.2 (by norm_num)
    let ψ : ℝ → ℝ := fun u ↦ φ u - (n : ℝ) ^ (-(5 / 4 : ℝ)) * u
    have hψ_deriv : ∀ t ∈ Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ),
        HasDerivAt ψ (t ^ (-(5 / 4 : ℝ)) - (n : ℝ) ^ (-(5 / 4 : ℝ))) t := by
      intro t ht
      have hd1 : HasDerivAt (fun u : ℝ ↦ (n : ℝ) ^ (-(5 / 4 : ℝ)) * u)
          ((n : ℝ) ^ (-(5 / 4 : ℝ))) t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul ((n : ℝ) ^ (-(5 / 4 : ℝ)))
      exact (hderiv t ht).fun_sub hd1
    have hmono : ∀ t ∈ Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ), 0 ≤ deriv ψ t := by
      intro t ht
      rw [(hψ_deriv t ht).deriv]
      linarith [hlo t ht]
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ hmono t (interior_subset ht))
    have hineq := hm (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
    dsimp only [ψ, φ] at hineq
    have hmul1 : (n : ℝ) ^ (-(5 / 4 : ℝ)) * ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) =
        (n : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [hdiff_eq, mul_one]
    linarith
  rcases le_or_gt N₂ N₁ with hle | hlt
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hle), Finset.sum_empty]
    positivity
  · have hsum_le : ∑ n ∈ Finset.Ioc N₁ N₂, (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        ∑ n ∈ Finset.Ioc N₁ N₂,
          (4 * ((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - 4 * (n : ℝ) ^ (-(1 / 4 : ℝ))) :=
      Finset.sum_le_sum fun n hn ↦ hterm n (by have := (Finset.mem_Ioc.mp hn).1; omega)
    have htele : ∀ m : ℕ, N₁ ≤ m →
        ∑ n ∈ Finset.Ioc N₁ m,
          (4 * ((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - 4 * (n : ℝ) ^ (-(1 / 4 : ℝ))) =
          4 * (N₁ : ℝ) ^ (-(1 / 4 : ℝ)) - 4 * (m : ℝ) ^ (-(1 / 4 : ℝ)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIoc : Finset.Ioc N₁ (m + 1) = insert (m + 1) (Finset.Ioc N₁ m) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
    have h1 := hsum_le.trans_eq (htele N₂ hlt.le)
    have hnn : 0 ≤ 4 * (N₂ : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    linarith

/-- Tail prime sum bound $\sum_{N_1 < p \le N_2} p^{-5/4} \le 4 N_1^{-1/4}$ for $N_1 \ge 1$. -/
theorem sum_primes_sdiff_rpow_neg_five_fourths_le {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) :
    ∑ p ∈ Nat.primesLE N₂ \ Nat.primesLE N₁, (p : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      4 * (N₁ : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hsub : Nat.primesLE N₂ \ Nat.primesLE N₁ ⊆ Finset.Ioc N₁ N₂ := by
    intro p hp
    have h1 := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    have h2 := (Finset.mem_sdiff.mp hp).2
    refine Finset.mem_Ioc.mpr ⟨?_, h1.1⟩
    by_contra hle
    exact h2 (Nat.mem_primesLE.mpr ⟨not_lt.mp hle, h1.2⟩)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (sum_Ioc_rpow_neg_five_fourths_le hN₁)

/-! ### Exact Small-Prime Derivative Bounds -/

private lemma exists_eulerProdSmall_norm_bound {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : ℝ}, 2 < Q →
      ∀ (f : ArithmeticFunction ℂ) (α : ℂ),
        f.IsMultiplicative →
        (∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) →
        ‖α‖ ≤ k →
        ∀ s : ℂ, 1 - 1 / Real.log (qEff k Q) ≤ s.re →
          ‖eulerProdSmall α f ⌊qEff k Q⌋₊ s‖ ≤ C * (Real.log Q) ^ (2 * k) := by
  obtain ⟨C_M, hCM_pos, hCM⟩ := ArithmeticFunction.exists_abs_sum_primesLE_inv_sub_log_log_le
  obtain ⟨C_M1, hCM1_pos, hCM1⟩ := exists_sum_primesLE_log_div_le
  let N_min : ℕ := ⌊pMin k⌋₊
  let C_tiny : ℝ := ∏ p ∈ Nat.primesLE N_min, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * k))
  have hCtiny_pos : 0 < C_tiny := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hlt1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    exact Real.rpow_pos_of_pos (by linarith) _
  let C_scale : ℝ := max 2 (Real.log (pMin k) / Real.log 2)
  have hCscale_pos : 0 < C_scale := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C_exp : ℝ := Real.exp (2 * k * (C_M + 2 * C_M1) + 24 * (2 * k + 1) ^ 2)
  refine ⟨C_tiny * C_exp * C_scale ^ (2 * k), by positivity,
    fun {Q} hQ f α hmul hf hα s hs_re ↦ ?_⟩
  have hQeff_ge : pMin k ≤ qEff k Q := le_max_right _ _
  have hN_le : N_min ≤ ⌊qEff k Q⌋₊ := Nat.floor_mono hQeff_ge
  have hlogQeff4 : (4 : ℝ) ≤ Real.log (qEff k Q) := log_qEff_ge_four k Q
  have hs34 : (3 / 4 : ℝ) ≤ s.re := by
    have h1 : 1 / Real.log (qEff k Q) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  rw [eulerProdSmall_eq_mul_tail α f hN_le s, norm_mul]
  -- Part 1: tiny primes `p ≤ ⌊pMin k⌋₊`
  have htiny : ‖eulerProdSmall α f N_min s‖ ≤ C_tiny := by
    rw [eulerProdSmall_def, norm_prod]
    have hpt : ∀ p : ℕ, p.Prime →
        ‖localCofactor α f p s‖ ≤ (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * k)) := by
      intro p hp_prime
      have h1 := norm_localCofactor_le_rpow hk hf hα hp_prime (by linarith)
      refine h1.trans ?_
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hsub_pos : 0 < 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num))
      have hsub_le : 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 - (p : ℝ) ^ (-s.re) := by
        have := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith : -s.re ≤ -(1 / 2 : ℝ))
        linarith
      exact Real.rpow_le_rpow_of_nonpos hsub_pos hsub_le (by linarith)
    have hprod_le : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        ∏ p ∈ S, ‖localCofactor α f p s‖ ≤
          ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * k)) := by
      intro S hS
      induction S using Finset.induction with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_prime : a.Prime := hS a (Finset.mem_insert_self a T)
        have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_prime.two_le
        have hsub_pos : 0 < 1 - (a : ℝ) ^ (-(1 / 2 : ℝ)) :=
          sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num))
        exact mul_le_mul (hpt a ha_prime)
          (ih fun p hp ↦ hS p (Finset.mem_insert_of_mem hp))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (Real.rpow_pos_of_pos hsub_pos _).le
    exact hprod_le (Nat.primesLE N_min) fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  -- Part 2: medium primes `⌊pMin k⌋₊ < p ≤ ⌊qEff k Q⌋₊`
  have hmed : ‖eulerProdTail α f N_min ⌊qEff k Q⌋₊ s‖ ≤
      C_exp * (Real.log (qEff k Q)) ^ (2 * k) := by
    rw [eulerProdTail_eq_exp_tailLogSum hk hmul hf hα le_rfl (by linarith), Complex.norm_exp]
    have hre_le : (tailLogSum α f N_min ⌊qEff k Q⌋₊ s).re ≤
        2 * k * (Real.log (Real.log (qEff k Q)) + C_M + 2 * C_M1) + 24 * (2 * k + 1) ^ 2 := by
      have htri : (tailLogSum α f N_min ⌊qEff k Q⌋₊ s).re ≤
          ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min,
            (2 * k * (p : ℝ) ^ (-s.re) + 6 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(5 / 4 : ℝ))) := by
        rw [tailLogSum, Complex.re_sum]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_mem := (Finset.mem_sdiff.mp hp).1
        have hp_not := (Finset.mem_sdiff.mp hp).2
        have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp_mem).2
        have hp_gt : N_min < p := by
          by_contra hle; exact hp_not (Nat.mem_primesLE.mpr ⟨not_lt.mp hle, hp_prime⟩)
        have hp_real_gt : pMin k < (p : ℝ) :=
          (Nat.lt_floor_add_one (pMin k)).trans_le (by exact_mod_cast hp_gt)
        have hp_large : (4 * (2 * k + 1)) ^ 2 ≤ (p : ℝ) := by linarith [pMin_ge_sq k]
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
        have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
        have hsmall : (2 * k + 1) * (p : ℝ) ^ (-s.re) ≤ 1 / 4 := by
          have h1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hp_one (by linarith)
          have hsqrt : 4 * (2 * k + 1) ≤ Real.sqrt (p : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (2 * k + 1))]
            exact Real.sqrt_le_sqrt hp_large
          have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (p : ℝ))⁻¹ := by
            rw [Real.rpow_neg hp_pos.le, Real.sqrt_eq_rpow]
          have h3 : (2 * k + 1) * (Real.sqrt (p : ℝ))⁻¹ ≤ 1 / 4 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hp_pos)]; linarith
          exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (h2 ▸ h3)
        have hre_pt := Complex.re_le_norm
          (ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-s) +
            localCofactorLogRem α f p s)
        refine hre_pt.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        · rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp_prime.pos, Complex.neg_re]
          have hg_bd : ‖ArithmeticFunction.selbergDelangeCofactor α f p‖ ≤ 2 * k := by
            have := norm_selbergDelangeCofactor_le_divisorPow hk hf hα p
            rwa [ArithmeticFunction.divisorPow_prime _ hp_prime] at this
          exact mul_le_mul_of_nonneg_right hg_bd (by positivity)
        · exact (norm_localCofactorLogRem_le hk hmul hf hα hp_prime (by linarith) hsmall).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hp_one (by linarith)) (by positivity))
      -- Bound each `p ^ (-s.re) ≤ 1/p + (2 / log qEff) * (log p / p)`
      have hterm_p : ∀ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min,
          (p : ℝ) ^ (-s.re) ≤
            1 / (p : ℝ) + (2 / Real.log (qEff k Q)) * (Real.log (p : ℝ) / (p : ℝ)) := by
        intro p hp
        have hp_mem := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_mem.2.pos
        have hp_le : (p : ℝ) ≤ qEff k Q :=
          (Nat.cast_le.mpr hp_mem.1).trans
            (Nat.floor_le (by linarith [Real.exp_pos 4, pMin_ge_exp4 k]))
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_mem.2.one_le)
        rcases le_or_gt 1 s.re with hs1 | hs1
        · have h1 : (p : ℝ) ^ (-s.re) ≤ 1 / (p : ℝ) := by
            rw [one_div, ← Real.rpow_neg_one (p : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_mem.2.one_le) (by linarith)
          have h2 : 0 ≤ (2 / Real.log (qEff k Q)) * (Real.log (p : ℝ) / (p : ℝ)) := by positivity
          linarith
        · let u : ℝ := (1 - s.re) * Real.log (p : ℝ)
          have hu_nn : 0 ≤ u := mul_nonneg (by linarith) hlogp_nn
          have hu_le1 : u ≤ 1 := by
            have hlog_le : Real.log (p : ℝ) ≤ Real.log (qEff k Q) := Real.log_le_log hp_pos hp_le
            calc (1 - s.re) * Real.log (p : ℝ)
              _ ≤ (1 / Real.log (qEff k Q)) * Real.log (qEff k Q) :=
                  mul_le_mul (by linarith) hlog_le hlogp_nn (by positivity)
              _ = 1 := one_div_mul_cancel (by linarith)
          have hexp_u : Real.exp u ≤ 1 + 2 * u := by
            have hb := Real.exp_bound' hu_nn hu_le1 (n := 1) zero_lt_one
            simp at hb
            linarith
          have hpow_eq : (p : ℝ) ^ (-s.re) = Real.exp u / (p : ℝ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one (p : ℝ),
              show Real.exp u = (p : ℝ) ^ (1 - s.re) by
                rw [Real.rpow_def_of_pos hp_pos]; congr 1; dsimp only [u]; ring,
              ← Real.rpow_add hp_pos]
            congr 1; ring
          rw [hpow_eq]
          calc Real.exp u / (p : ℝ)
            _ ≤ (1 + 2 * u) / (p : ℝ) := div_le_div_of_nonneg_right hexp_u hp_pos.le
            _ = 1 / (p : ℝ) + 2 * (1 - s.re) * (Real.log (p : ℝ) / (p : ℝ)) := by
                dsimp only [u]; ring
            _ ≤ 1 / (p : ℝ) + (2 / Real.log (qEff k Q)) * (Real.log (p : ℝ) / (p : ℝ)) := by
                have h1 : 2 * (1 - s.re) ≤ 2 / Real.log (qEff k Q) := by
                  rw [show 2 / Real.log (qEff k Q) = 2 * (1 / Real.log (qEff k Q)) by ring]
                  linarith
                have h2 : 0 ≤ Real.log (p : ℝ) / (p : ℝ) := by positivity
                nlinarith
      -- Bound the three finite sums
      have h4 : (4 : ℝ) ≤ qEff k Q := by
        have : (4 : ℝ) ≤ Real.exp 4 := by
          have := Real.add_one_le_exp (4 : ℝ); linarith
        exact this.trans ((pMin_ge_exp4 k).trans hQeff_ge)
      have hN_ge2 : 2 ≤ ⌊qEff k Q⌋₊ :=
        Nat.le_floor (by norm_num; linarith)
      have hsum_inv : ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min, (1 / (p : ℝ)) ≤
          Real.log (Real.log (qEff k Q)) + C_M := by
        have hsub : Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min ⊆ Nat.primesLE ⌊qEff k Q⌋₊ :=
          Finset.sdiff_subset
        have h1 : ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min, (1 / (p : ℝ)) ≤
            ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊, ((p : ℝ)⁻¹) := by
          simpa [one_div] using Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        have h2 := (abs_le.mp (hCM (qEff k Q) (by linarith))).2
        linarith
      have hsum_log : ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min,
            (Real.log (p : ℝ) / (p : ℝ)) ≤ C_M1 * Real.log (qEff k Q) := by
        have h1 : ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min,
              (Real.log (p : ℝ) / (p : ℝ)) ≤
            ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊, (Real.log (p : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ ↦ by
            have := (Nat.mem_primesLE.mp hp).2.one_le
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast this)) (Nat.cast_nonneg _)
        have h2 := hCM1 ⌊qEff k Q⌋₊ hN_ge2
        have hfl_le : (⌊qEff k Q⌋₊ : ℝ) ≤ qEff k Q :=
          Nat.floor_le (by linarith [Real.exp_pos 4, pMin_ge_exp4 k])
        have hlog_le : Real.log (⌊qEff k Q⌋₊ : ℝ) ≤ Real.log (qEff k Q) :=
          Real.log_le_log (by positivity) hfl_le
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hlog_le hCM1_pos.le))
      have hNmin_ge1 : 1 ≤ N_min := by
        have h1 : ((1 : ℕ) : ℝ) ≤ pMin k := by
          have := Real.add_one_le_exp (4 : ℝ); push_cast; linarith [pMin_ge_exp4 k]
        exact Nat.le_floor h1
      have hsum_54 : ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min,
            (p : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 4 := by
        have h1 := sum_primes_sdiff_rpow_neg_five_fourths_le (N₂ := ⌊qEff k Q⌋₊) hNmin_ge1
        have h2 : (N_min : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hNmin_ge1) (by norm_num)
        linarith
      refine htri.trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hmain1 : ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min, (p : ℝ) ^ (-s.re) ≤
          Real.log (Real.log (qEff k Q)) + C_M + 2 * C_M1 := by
        calc ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min, (p : ℝ) ^ (-s.re)
          _ ≤ ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min,
                (1 / (p : ℝ) + (2 / Real.log (qEff k Q)) * (Real.log (p : ℝ) / (p : ℝ))) :=
              Finset.sum_le_sum hterm_p
          _ = (∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min, 1 / (p : ℝ)) +
              (2 / Real.log (qEff k Q)) *
                ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min,
                  Real.log (p : ℝ) / (p : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ ≤ (Real.log (Real.log (qEff k Q)) + C_M) +
              (2 / Real.log (qEff k Q)) * (C_M1 * Real.log (qEff k Q)) :=
              add_le_add hsum_inv (mul_le_mul_of_nonneg_left hsum_log (by positivity))
          _ = Real.log (Real.log (qEff k Q)) + C_M + 2 * C_M1 := by
              field_simp [show Real.log (qEff k Q) ≠ 0 by linarith]
      have hpart1 :
          2 * k * ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min, (p : ℝ) ^ (-s.re) ≤
          2 * k * (Real.log (Real.log (qEff k Q)) + C_M + 2 * C_M1) :=
        mul_le_mul_of_nonneg_left hmain1 (by positivity)
      have hpart2 : 6 * (2 * k + 1) ^ 2 *
            ∑ p ∈ Nat.primesLE ⌊qEff k Q⌋₊ \ Nat.primesLE N_min, (p : ℝ) ^ (-(5 / 4 : ℝ)) ≤
          24 * (2 * k + 1) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsum_54 (by positivity : (0 : ℝ) ≤ 6 * (2 * k + 1) ^ 2)
        linarith
      linarith
    calc Real.exp (tailLogSum α f N_min ⌊qEff k Q⌋₊ s).re
      _ ≤ Real.exp (2 * k * (Real.log (Real.log (qEff k Q)) + C_M + 2 * C_M1) +
            24 * (2 * k + 1) ^ 2) := Real.exp_le_exp.mpr hre_le
      _ = C_exp * Real.exp (Real.log (Real.log (qEff k Q)) * (2 * k)) := by
          dsimp only [C_exp]; rw [← Real.exp_add]; congr 1; ring
      _ = C_exp * (Real.log (qEff k Q)) ^ (2 * k) := by
          rw [Real.rpow_def_of_pos (by linarith)]
  -- Combine Parts 1 and 2 and replace `log qEff` by `C_scale * log Q`
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (one_lt_two.trans hQ)
  have hQpow : (Real.log (qEff k Q)) ^ (2 * k) ≤ C_scale ^ (2 * k) * (Real.log Q) ^ (2 * k) := by
    calc (Real.log (qEff k Q)) ^ (2 * k)
      _ ≤ (C_scale * Real.log Q) ^ (2 * k) :=
          Real.rpow_le_rpow (by linarith) (log_qEff_le_mul_log hQ) (by positivity)
      _ = C_scale ^ (2 * k) * (Real.log Q) ^ (2 * k) :=
          Real.mul_rpow hCscale_pos.le hlogQ_pos.le
  calc ‖eulerProdSmall α f N_min s‖ * ‖eulerProdTail α f N_min ⌊qEff k Q⌋₊ s‖
    _ ≤ C_tiny * (C_exp * (Real.log (qEff k Q)) ^ (2 * k)) :=
        mul_le_mul htiny hmed (norm_nonneg _) hCtiny_pos.le
    _ ≤ C_tiny * (C_exp * (C_scale ^ (2 * k) * (Real.log Q) ^ (2 * k))) := by gcongr
    _ = C_tiny * C_exp * C_scale ^ (2 * k) * (Real.log Q) ^ (2 * k) := by ring

/-- Uniform Cauchy derivative bound for the small-prime Euler product `eulerProdSmall α f ⌊qEff⌋₊`
on $\mathrm{Re}(s) \ge 1 - 1 / (2 \log Q_{\mathrm{eff}}(k, Q))$. -/
theorem exists_eulerProdSmall_deriv_bound {k : ℝ} (hk : 0 < k) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : ℝ}, 2 < Q →
      ∀ (f : ArithmeticFunction ℂ) (α : ℂ),
        f.IsMultiplicative →
        (∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) →
        ‖α‖ ≤ k →
        ∀ s : ℂ, 1 - 1 / (2 * Real.log (qEff k Q)) ≤ s.re →
          ‖iteratedDeriv a (eulerProdSmall α f ⌊qEff k Q⌋₊) s‖ ≤
            C * (Real.log Q) ^ (2 * k + (a : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_eulerProdSmall_norm_bound hk
  let C_scale : ℝ := max 2 (Real.log (pMin k) / Real.log 2)
  have hCscale_pos : 0 < C_scale := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨(a.factorial : ℝ) * C₀ * (2 * C_scale) ^ a, by positivity,
    fun {Q} hQ f α hmul hf hα s hs_re ↦ ?_⟩
  have hlogQeff4 : (4 : ℝ) ≤ Real.log (qEff k Q) := log_qEff_ge_four k Q
  let R : ℝ := 1 / (2 * Real.log (qEff k Q))
  have hR_pos : 0 < R := by positivity
  have hsub : Metric.closedBall s R ⊆ {w : ℂ | (1 / 2 : ℝ) < w.re} := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (w - s)).trans hw)).1
    rw [Complex.sub_re] at hre
    have hR_le : R ≤ 1 / 8 := by
      dsimp only [R]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    change (1 / 2 : ℝ) < w.re
    linarith
  have hdiff_cl : DiffContOnCl ℂ (eulerProdSmall α f ⌊qEff k Q⌋₊) (Metric.ball s R) := by
    have hd := (differentiableOn_eulerProdSmall hk hf hα ⌊qEff k Q⌋₊).mono hsub
    exact ⟨hd.mono Metric.ball_subset_closedBall,
      by rw [closure_ball s hR_pos.ne']; exact hd.continuousOn⟩
  have hbd_sph : ∀ w ∈ Metric.sphere s R,
      ‖eulerProdSmall α f ⌊qEff k Q⌋₊ w‖ ≤ C₀ * (Real.log Q) ^ (2 * k) := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (w - s)).trans hw.le)).1
    rw [Complex.sub_re] at hre
    have hw_re : 1 - 1 / Real.log (qEff k Q) ≤ w.re := by
      have : 2 * R = 1 / Real.log (qEff k Q) := by dsimp only [R]; ring
      linarith
    exact hC₀ hQ f α hmul hf hα w hw_re
  have hcauchy :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le a hR_pos hdiff_cl hbd_sph
  have hinvR : R⁻¹ = 2 * Real.log (qEff k Q) := by dsimp only [R]; rw [one_div, inv_inv]
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (one_lt_two.trans hQ)
  calc ‖iteratedDeriv a (eulerProdSmall α f ⌊qEff k Q⌋₊) s‖
    _ ≤ (a.factorial : ℝ) * (C₀ * (Real.log Q) ^ (2 * k)) / R ^ a := hcauchy
    _ = (a.factorial : ℝ) * C₀ * (Real.log Q) ^ (2 * k) * (2 * Real.log (qEff k Q)) ^ a := by
        rw [div_eq_mul_inv, ← inv_pow, hinvR]; ring
    _ ≤ (a.factorial : ℝ) * C₀ * (Real.log Q) ^ (2 * k) * (2 * (C_scale * Real.log Q)) ^ a := by
        have h1 : 2 * Real.log (qEff k Q) ≤ 2 * (C_scale * Real.log Q) := by
          linarith [log_qEff_le_mul_log (k := k) hQ]
        gcongr
    _ = (a.factorial : ℝ) * C₀ * (2 * C_scale) ^ a * (Real.log Q) ^ (2 * k + (a : ℝ)) := by
        rw [Real.rpow_add hlogQ_pos, Real.rpow_natCast, mul_pow, mul_pow]; ring

/-! ### Uniform Derivative Bounds for `zetaFactor` -/

/-- Uniform analyticity and derivative bounds for `zetaFactor α r` on a fixed closed disk around $1$
for all $\|\alpha\| \le k$ and all derivatives $j \le N$. -/
theorem exists_zetaFactor_deriv_bound {k : ℝ} (hk : 0 < k) (r N : ℕ) :
    ∃ ρ₁ C : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ {α : ℂ}, ‖α‖ ≤ k →
        AnalyticOnNhd ℂ (zetaFactor α r) (Metric.closedBall (1 : ℂ) ρ₁) ∧
        (∀ s ∈ Metric.closedBall (1 : ℂ) ρ₁, ∀ j ≤ N,
          ‖iteratedDeriv j (zetaFactor α r) s‖ ≤ C) := by
  obtain ⟨ρ₀, c₀, C_ζ, hρ₀, hρ₀_le, _, _, hanal_log, _⟩ := exists_norm_logZetaOne_le
  have hcomp : IsCompact (Metric.closedBall (1 : ℂ) ρ₀) := isCompact_closedBall 1 ρ₀
  obtain ⟨M_raw, hM_raw⟩ := hcomp.bddAbove_image hanal_log.continuousOn.norm
  let M_log : ℝ := max M_raw 0
  have hMlog : ∀ w ∈ Metric.closedBall (1 : ℂ) ρ₀, ‖logZetaOne w‖ ≤ M_log := fun w hw ↦
    (hM_raw ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  set ρ₁ : ℝ := ρ₀ / 2 with hρ₁_def
  have hρ₁_pos : 0 < ρ₁ := half_pos hρ₀
  have hρ₁_le : ρ₁ ≤ 1 / 32 := by linarith
  let M_z : ℝ := Real.exp (k * M_log) * 2 ^ (r + 1)
  let C_max : ℝ := (N.factorial : ℝ) * M_z * (max 1 ρ₁⁻¹) ^ N
  have hCmax_pos : 0 < C_max := by
    have : 0 < max 1 ρ₁⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  refine ⟨ρ₁, C_max, hρ₁_pos, hρ₁_le, hCmax_pos, fun {α} hα ↦ ?_⟩
  have hdenom_ne : ∀ w ∈ Metric.closedBall (1 : ℂ) ρ₀,
      ∏ j ∈ Finset.range (r + 1), (w + (j : ℂ)) ≠ 0 := by
    intro w hw
    rw [Finset.prod_ne_zero_iff]
    intro j _ h0
    have hw_re : (1 / 2 : ℝ) ≤ w.re := by
      have hd : ‖w - 1‖ ≤ ρ₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have hre := (abs_le.mp ((Complex.abs_re_le_norm (w - 1)).trans hd)).1
      rw [Complex.sub_re, Complex.one_re] at hre; linarith
    have hre0 : (w + (j : ℂ)).re = 0 := by rw [h0]; simp
    simp only [Complex.add_re, Complex.natCast_re] at hre0
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hanal_big : AnalyticOnNhd ℂ (zetaFactor α r) (Metric.closedBall (1 : ℂ) ρ₀) := by
    have heq : zetaFactor α r = fun w ↦
        Complex.exp (α * logZetaOne w) / ∏ j ∈ Finset.range (r + 1), (w + (j : ℂ)) :=
      funext fun w ↦ zetaFactor_def α r w
    rw [heq]
    refine AnalyticOnNhd.div ?_ ?_ hdenom_ne
    · intro w hw
      exact (analyticAt_id.cexp.comp ((analyticAt_const.mul (hanal_log w hw))))
    · have hprod_anal : ∀ m : ℕ, AnalyticOnNhd ℂ
          (fun w : ℂ ↦ ∏ j ∈ Finset.range m, (w + (j : ℂ))) (Metric.closedBall (1 : ℂ) ρ₀) := by
        intro m
        induction m with
        | zero =>
          simpa using analyticOnNhd_const (v := (1 : ℂ))
        | succ m ih =>
          have hf : (fun w : ℂ ↦ ∏ j ∈ Finset.range (m + 1), (w + (j : ℂ))) =
              fun w ↦ (∏ j ∈ Finset.range m, (w + (j : ℂ))) * (w + (m : ℂ)) :=
            funext fun w ↦ Finset.prod_range_succ _ m
          rw [hf]
          exact ih.mul (analyticOnNhd_id.add analyticOnNhd_const)
      exact hprod_anal (r + 1)
  refine ⟨hanal_big.mono (Metric.closedBall_subset_closedBall (by linarith)), fun s hs j hj ↦ ?_⟩
  have hsub : Metric.closedBall s ρ₁ ⊆ Metric.closedBall (1 : ℂ) ρ₀ := fun w hw ↦ by
    rw [Metric.mem_closedBall] at hw hs ⊢
    exact (dist_triangle w s 1).trans (by linarith)
  have hdiff_cl : DiffContOnCl ℂ (zetaFactor α r) (Metric.ball s ρ₁) := by
    have hd := (hanal_big.mono hsub).differentiableOn
    exact ⟨hd.mono Metric.ball_subset_closedBall,
      by rw [closure_ball s hρ₁_pos.ne']; exact hd.continuousOn⟩
  have hbd_sph : ∀ w ∈ Metric.sphere s ρ₁, ‖zetaFactor α r w‖ ≤ M_z := by
    intro w hw
    have hw_big : w ∈ Metric.closedBall (1 : ℂ) ρ₀ := hsub (Metric.sphere_subset_closedBall hw)
    rw [zetaFactor_def, norm_div, Complex.norm_exp, norm_prod]
    have hnum : Real.exp (α * logZetaOne w).re ≤ Real.exp (k * M_log) := by
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul]
      exact mul_le_mul hα (hMlog w hw_big) (norm_nonneg _) hk.le
    have hden : (1 / 2 : ℝ) ^ (r + 1) ≤ ∏ i ∈ Finset.range (r + 1), ‖w + (i : ℂ)‖ := by
      have hfactor : ∀ i : ℕ, (1 / 2 : ℝ) ≤ ‖w + (i : ℂ)‖ := fun i ↦ by
        have hd : ‖w - 1‖ ≤ ρ₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw_big
        have hre := (abs_le.mp ((Complex.abs_re_le_norm (w - 1)).trans hd)).1
        rw [Complex.sub_re, Complex.one_re] at hre
        have hre_i : (1 / 2 : ℝ) ≤ (w + (i : ℂ)).re := by
          simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) i]
        exact hre_i.trans (Complex.re_le_norm _)
      have hprod_ge : ∀ m : ℕ, (1 / 2 : ℝ) ^ m ≤ ∏ i ∈ Finset.range m, ‖w + (i : ℂ)‖ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Finset.prod_range_succ]
          exact mul_le_mul ih (hfactor m) (by norm_num) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      exact hprod_ge (r + 1)
    calc Real.exp (α * logZetaOne w).re / ∏ i ∈ Finset.range (r + 1), ‖w + (i : ℂ)‖
      _ ≤ Real.exp (k * M_log) / (1 / 2 : ℝ) ^ (r + 1) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = M_z := by dsimp only [M_z]; rw [one_div, inv_pow, div_inv_eq_mul]
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ₁_pos hdiff_cl
    hbd_sph
  have hfac_le : (j.factorial : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hj
  have hpow_le : (ρ₁⁻¹) ^ j ≤ (max 1 ρ₁⁻¹) ^ N := by
    calc (ρ₁⁻¹) ^ j
      _ ≤ (max 1 ρ₁⁻¹) ^ j := pow_le_pow_left₀ (by positivity) (le_max_right _ _) j
      _ ≤ (max 1 ρ₁⁻¹) ^ N := pow_le_pow_right₀ (le_max_left _ _) hj
  calc ‖iteratedDeriv j (zetaFactor α r) s‖
    _ ≤ (j.factorial : ℝ) * M_z / ρ₁ ^ j := hcauchy
    _ = (j.factorial : ℝ) * M_z * (ρ₁⁻¹) ^ j := by rw [div_eq_mul_inv, inv_pow]
    _ ≤ (N.factorial : ℝ) * M_z * (max 1 ρ₁⁻¹) ^ N := by gcongr

/-! ### Derivative Formula and Uniform Bounds for `tailLogSum` -/

private lemma iteratedDeriv_cpow_neg_nat {p : ℕ} (hp : p.Prime) (b : ℕ) (s : ℂ) :
    iteratedDeriv b (fun z : ℂ ↦ (p : ℂ) ^ (-z)) s =
      (-(Real.log (p : ℝ) : ℂ)) ^ b * (p : ℂ) ^ (-s) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have heq : (fun z : ℂ ↦ (p : ℂ) ^ (-z)) =
      fun z : ℂ ↦ Complex.exp ((-(Real.log (p : ℝ) : ℂ)) * z) := by
    ext z
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    congr 1; ring
  have hexp : ∀ n : ℕ, ∀ z : ℂ,
      iteratedDeriv n (fun w : ℂ ↦ Complex.exp ((-(Real.log (p : ℝ) : ℂ)) * w)) z =
        (-(Real.log (p : ℝ) : ℂ)) ^ n * Complex.exp ((-(Real.log (p : ℝ) : ℂ)) * z) := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [iteratedDeriv_succ']
      have hd : deriv (fun w : ℂ ↦ Complex.exp ((-(Real.log (p : ℝ) : ℂ)) * w)) =
          fun w : ℂ ↦ (-(Real.log (p : ℝ) : ℂ)) * Complex.exp ((-(Real.log (p : ℝ) : ℂ)) * w) := by
        ext w
        have h1 : HasDerivAt (fun u : ℂ ↦ (-(Real.log (p : ℝ) : ℂ)) * u)
            (-(Real.log (p : ℝ) : ℂ)) w := by
          simpa using (hasDerivAt_id w).const_mul (-(Real.log (p : ℝ) : ℂ))
        rw [h1.cexp.deriv, mul_comm]
      rw [hd, iteratedDeriv_const_mul_field, ih z, pow_succ]
      ring
  have hpt : Complex.exp ((-(Real.log (p : ℝ) : ℂ)) * s) = (p : ℂ) ^ (-s) :=
    (congrFun heq s).symm
  rw [heq, hexp b s, hpt]

/-- Holomorphicity of `tailLogSum α f N₀ N₁` on $\mathrm{Re}(s) > 1/2$ for $N_0 \ge \lfloor
P_{\min}(k) \rfloor$. -/
theorem differentiableOn_tailLogSum {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) (hα : ‖α‖ ≤ k)
    {N₀ N₁ : ℕ} (hN₀ : ⌊pMin k⌋₊ ≤ N₀) :
    DifferentiableOn ℂ (tailLogSum α f N₀ N₁) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  have heq : tailLogSum α f N₀ N₁ = fun s ↦ ∑ p ∈ Nat.primesLE N₁ \ Nat.primesLE N₀,
      (ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-s) +
        localCofactorLogRem α f p s) := rfl
  rw [heq]
  refine DifferentiableOn.fun_sum fun p hp ↦ ?_
  have hp_mem := (Finset.mem_sdiff.mp hp).1
  have hp_not := (Finset.mem_sdiff.mp hp).2
  have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp_mem).2
  have hp_gt : N₀ < p := by
    by_contra hle; exact hp_not (Nat.mem_primesLE.mpr ⟨not_lt.mp hle, hp_prime⟩)
  have hp_real_gt : pMin k < (p : ℝ) :=
    (Nat.lt_floor_add_one (pMin k)).trans_le (by exact_mod_cast (hN₀.trans_lt hp_gt))
  have hp_large : (4 * (2 * k + 1)) ^ 2 ≤ (p : ℝ) := by linarith [pMin_ge_sq k]
  have hd1 : DifferentiableOn ℂ
      (fun s : ℂ ↦ ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-s))
      {s : ℂ | (1 / 2 : ℝ) < s.re} := by
    refine (differentiable_const _).differentiableOn.mul ?_
    intro s _
    exact (DifferentiableAt.const_cpow differentiableAt_id.neg
      (Or.inl (Nat.cast_ne_zero.mpr hp_prime.ne_zero))).differentiableWithinAt
  exact hd1.add (differentiableOn_localCofactorLogRem hk hmul hf hα hp_prime hp_large)

private lemma iteratedDeriv_tailLogSum_eq {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) (hα : ‖α‖ ≤ k)
    {N₀ N₁ : ℕ} (hN₀ : ⌊pMin k⌋₊ ≤ N₀) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (b : ℕ) :
    iteratedDeriv b (tailLogSum α f N₀ N₁) s =
      (∑ p ∈ Nat.primesLE N₁ \ Nat.primesLE N₀,
        ArithmeticFunction.selbergDelangeCofactor α f p *
          (-(Real.log (p : ℝ) : ℂ)) ^ b * (p : ℂ) ^ (-s)) +
      ∑ p ∈ Nat.primesLE N₁ \ Nat.primesLE N₀,
        iteratedDeriv b (localCofactorLogRem α f p) s := by
  let U : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ U := hs
  have heq : tailLogSum α f N₀ N₁ = fun z ↦ ∑ p ∈ Nat.primesLE N₁ \ Nat.primesLE N₀,
      (ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-z) +
        localCofactorLogRem α f p z) := rfl
  rw [heq, iteratedDeriv_fun_sum, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_mem := (Finset.mem_sdiff.mp hp).1
    have hp_not := (Finset.mem_sdiff.mp hp).2
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp_mem).2
    have hp_gt : N₀ < p := by
      by_contra hle; exact hp_not (Nat.mem_primesLE.mpr ⟨not_lt.mp hle, hp_prime⟩)
    have hp_real_gt : pMin k < (p : ℝ) :=
      (Nat.lt_floor_add_one (pMin k)).trans_le (by exact_mod_cast (hN₀.trans_lt hp_gt))
    have hp_large : (4 * (2 * k + 1)) ^ 2 ≤ (p : ℝ) := by linarith [pMin_ge_sq k]
    have hcd1 : ContDiffAt ℂ (b : WithTop ℕ∞)
        (fun z : ℂ ↦ ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-z)) s := by
      have hd : DifferentiableOn ℂ
          (fun z : ℂ ↦ ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-z)) U :=
        (differentiable_const _).differentiableOn.mul fun z _ ↦
          (DifferentiableAt.const_cpow differentiableAt_id.neg
            (Or.inl (Nat.cast_ne_zero.mpr hp_prime.ne_zero))).differentiableWithinAt
      exact ((hd.contDiffOn hU_open).contDiffAt (hU_open.mem_nhds hsU)).of_le le_top
    have hcd2 : ContDiffAt ℂ (b : WithTop ℕ∞) (localCofactorLogRem α f p) s :=
      (((differentiableOn_localCofactorLogRem hk hmul hf hα hp_prime hp_large).contDiffOn
        hU_open).contDiffAt (hU_open.mem_nhds hsU)).of_le le_top
    rw [iteratedDeriv_fun_add hcd1 hcd2, iteratedDeriv_const_mul_field,
      iteratedDeriv_cpow_neg_nat hp_prime b s, mul_assoc]
  · intro p hp
    have hp_mem := (Finset.mem_sdiff.mp hp).1
    have hp_not := (Finset.mem_sdiff.mp hp).2
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp_mem).2
    have hp_gt : N₀ < p := by
      by_contra hle; exact hp_not (Nat.mem_primesLE.mpr ⟨not_lt.mp hle, hp_prime⟩)
    have hp_real_gt : pMin k < (p : ℝ) :=
      (Nat.lt_floor_add_one (pMin k)).trans_le (by exact_mod_cast (hN₀.trans_lt hp_gt))
    have hp_large : (4 * (2 * k + 1)) ^ 2 ≤ (p : ℝ) := by linarith [pMin_ge_sq k]
    have hd : DifferentiableOn ℂ
        (fun z : ℂ ↦ ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-z) +
          localCofactorLogRem α f p z) U :=
      ((differentiable_const _).differentiableOn.mul fun z _ ↦
        (DifferentiableAt.const_cpow differentiableAt_id.neg
          (Or.inl (Nat.cast_ne_zero.mpr hp_prime.ne_zero))).differentiableWithinAt).add
        (differentiableOn_localCofactorLogRem hk hmul hf hα hp_prime hp_large)
    exact ((hd.contDiffOn hU_open).contDiffAt (hU_open.mem_nhds hsU)).of_le le_top

/-- Uniform Abel-summation and remainder derivative bound for `tailLogSum α f N₁ N₂` on
$\mathrm{Re}(s) \ge 3/4$. -/
theorem norm_iteratedDeriv_tailLogSum_le {k B₁ A₀ : ℝ} (hk : 0 < k) (hB₁ : 0 ≤ B₁)
    {b : ℕ} (hA₀ : (b : ℝ) + 2 ≤ A₀)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) (hα : ‖α‖ ≤ k)
    {N₁ N₂ : ℕ} (hN₁_min : ⌊pMin k⌋₊ ≤ N₁) (hN : N₁ ≤ N₂)
    (hE : ∀ n : ℕ, N₁ ≤ n → n ≤ N₂ →
      ‖∑ p ∈ Nat.primesLE n,
          ArithmeticFunction.selbergDelangeCofactor α f p * (Real.log p : ℂ)‖ ≤
        B₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ A₀)
    {s : ℂ} (hs : (3 / 4 : ℝ) ≤ s.re) :
    ‖iteratedDeriv b (tailLogSum α f N₁ N₂) s‖ ≤
      B₁ * (1 + 2 ^ b + 2 ^ b * ((b : ℝ) + 1 + ‖s‖)) *
        ((N₂ : ℝ) ^ (max 0 (1 - s.re))) / (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) +
      (b.factorial : ℝ) * 8 ^ b * (24 * (2 * k + 1) ^ 2) * (N₁ : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hN₁_ge3 : 3 ≤ N₁ := by
    have h4 : (4 : ℝ) ≤ pMin k := by
      have := Real.add_one_le_exp (4 : ℝ); linarith [pMin_ge_exp4 k]
    exact (Nat.le_floor (by linarith : (3 : ℝ) ≤ pMin k)).trans hN₁_min
  rw [iteratedDeriv_tailLogSum_eq hk hmul hf hα hN₁_min (by linarith) b]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_sum_primes_cofactor_cpow_le hB₁ hA₀ hN₁_ge3 hN hE (by linarith)
  · calc ‖∑ p ∈ Nat.primesLE N₂ \ Nat.primesLE N₁,
            iteratedDeriv b (localCofactorLogRem α f p) s‖
      _ ≤ ∑ p ∈ Nat.primesLE N₂ \ Nat.primesLE N₁,
            ‖iteratedDeriv b (localCofactorLogRem α f p) s‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Nat.primesLE N₂ \ Nat.primesLE N₁,
            (b.factorial : ℝ) * 8 ^ b * (6 * (2 * k + 1) ^ 2) * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_mem := (Finset.mem_sdiff.mp hp).1
          have hp_not := (Finset.mem_sdiff.mp hp).2
          have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp_mem).2
          have hp_gt : N₁ < p := by
            by_contra hle; exact hp_not (Nat.mem_primesLE.mpr ⟨not_lt.mp hle, hp_prime⟩)
          have hp_real_gt : pMin k < (p : ℝ) :=
            (Nat.lt_floor_add_one (pMin k)).trans_le (by exact_mod_cast (hN₁_min.trans_lt hp_gt))
          exact norm_iteratedDeriv_localCofactorLogRem_le hk hmul hf hα hp_prime
            (by linarith [pMin_ge_sq k]) hs b
      _ = (b.factorial : ℝ) * 8 ^ b * (6 * (2 * k + 1) ^ 2) *
            ∑ p ∈ Nat.primesLE N₂ \ Nat.primesLE N₁, (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (b.factorial : ℝ) * 8 ^ b * (6 * (2 * k + 1) ^ 2) * (4 * (N₁ : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (sum_primes_sdiff_rpow_neg_five_fourths_le (by omega)) (by positivity)
      _ = (b.factorial : ℝ) * 8 ^ b * (24 * (2 * k + 1) ^ 2) * (N₁ : ℝ) ^ (-(1 / 4 : ℝ)) := by
          ring

/-- Additive splitting of `tailLogSum` at an intermediate prime cutoff $N_0 \le N_1 \le N_2$. -/
theorem tailLogSum_split {α : ℂ} {f : ArithmeticFunction ℂ} {N₀ N₁ N₂ : ℕ}
    (h01 : N₀ ≤ N₁) (h12 : N₁ ≤ N₂) (s : ℂ) :
    tailLogSum α f N₀ N₂ s = tailLogSum α f N₀ N₁ s + tailLogSum α f N₁ N₂ s := by
  have hsub01 : Nat.primesLE N₀ ⊆ Nat.primesLE N₁ := fun p hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans h01, (Nat.mem_primesLE.mp hp).2⟩
  have hsub12 : Nat.primesLE N₁ ⊆ Nat.primesLE N₂ := fun p hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans h12, (Nat.mem_primesLE.mp hp).2⟩
  have hunion : Nat.primesLE N₂ \ Nat.primesLE N₀ =
      (Nat.primesLE N₁ \ Nat.primesLE N₀) ∪ (Nat.primesLE N₂ \ Nat.primesLE N₁) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro ⟨h2, hnot0⟩
      by_cases h1 : p ∈ Nat.primesLE N₁
      · exact Or.inl ⟨h1, hnot0⟩
      · exact Or.inr ⟨h2, h1⟩
    · rintro (⟨h1, hnot0⟩ | ⟨h2, hnot1⟩)
      · exact ⟨hsub12 h1, hnot0⟩
      · exact ⟨h2, fun h0 ↦ hnot1 (hsub01 h0)⟩
  have hdisj : Disjoint (Nat.primesLE N₁ \ Nat.primesLE N₀)
      (Nat.primesLE N₂ \ Nat.primesLE N₁) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_sdiff.mp hp2).2 (Finset.mem_sdiff.mp hp1).1
  rw [tailLogSum, tailLogSum, tailLogSum, hunion, Finset.sum_union hdisj]

/-- Threshold $X_{\min}$ ensuring the intermediate prime split
$V = \exp(\log X / (C_0 \log \log X))$ satisfies $Q_{\mathrm{eff}}(k, Q) \le V \le X$,
$\log V \ge (\log X)^{1/2}$, and
$\delta = C_0 \log \log X / \log X \le \min(\rho_1 / 2, 1 / 16, 1 / (2 \log Q_{\mathrm{eff}}))$. -/
theorem exists_X_threshold_for_split {k ε C₀ : ℝ} (hε : 0 < ε)
    (hC₀ : 0 < C₀) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) :
    ∃ X_min : ℝ, Real.exp 4 ≤ X_min ∧
      ∀ {Q X : ℝ}, 2 < Q → max X_min (Real.exp ((Real.log Q) ^ (1 + ε))) ≤ X →
        let δ := C₀ * Real.log (Real.log X) / Real.log X
        let V := Real.exp (Real.log X / (C₀ * Real.log (Real.log X)))
        4 ≤ Real.log X ∧ 1 ≤ Real.log (Real.log X) ∧
        0 < δ ∧ δ ≤ min (ρ₁ / 2) (1 / 16) ∧
        δ ≤ 1 / (2 * Real.log (qEff k Q)) ∧
        qEff k Q ≤ V ∧ V ≤ X ∧
        (Real.log X) ^ (1 / 2 : ℝ) ≤ Real.log V ∧
        Real.log (qEff k Q) ≤ Real.log X / 4 := by
  let C_scale : ℝ := max 2 (Real.log (pMin k) / Real.log 2)
  have hCscale_pos : 0 < C_scale := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let η : ℝ := ε / (2 * (1 + ε))
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < 1 / 2 := by
    dsimp only [η]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlim1 : Tendsto (fun u : ℝ ↦ Real.log u / u ^ η) atTop (𝓝 0) :=
    isLittleO_log_rpow_atTop hη_pos |>.tendsto_div_nhds_zero
  have hlim2 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
    isLittleO_log_rpow_atTop zero_lt_one |>.tendsto_div_nhds_zero.congr fun u ↦ by
      rw [Real.rpow_one]
  let ε_thr : ℝ := min (min (1 / (4 * C₀ * C_scale)) (1 / (4 * C₀)))
    (min (min (ρ₁ / (2 * C₀)) (1 / (16 * C₀))) (1 / (2 * C₀ * Real.log (pMin k))))
  have hε_thr_pos : 0 < ε_thr := by
    have hlogP : 0 < Real.log (pMin k) := by linarith [log_pMin_ge_four k]
    positivity
  obtain ⟨U₁, hU₁⟩ := Metric.tendsto_atTop.mp hlim1 ε_thr hε_thr_pos
  obtain ⟨U₂, hU₂⟩ := Metric.tendsto_atTop.mp hlim2 ε_thr hε_thr_pos
  let U_min : ℝ := max (max (max U₁ U₂) (max (Real.exp 2) (Real.exp (1 / C₀))))
    (max (4 * Real.log (pMin k)) ((4 * C_scale) ^ ((1 + ε) / ε)))
  have hUmin_ge : Real.exp 2 ≤ U_min :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hUmin_ge_C0 : Real.exp (1 / C₀) ≤ U_min :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  let X_min : ℝ := Real.exp U_min
  have hXmin_ge : Real.exp 4 ≤ X_min := by
    refine Real.exp_le_exp.mpr ?_
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    exact this.trans hUmin_ge
  refine ⟨X_min, hXmin_ge, fun {Q X} hQ hX ↦ ?_⟩
  have hX_ge_min : X_min ≤ X := (le_max_left _ _).trans hX
  have hX_ge_Q : Real.exp ((Real.log Q) ^ (1 + ε)) ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := (Real.exp_pos 4).trans_le (hXmin_ge.trans hX_ge_min)
  let u : ℝ := Real.log X
  have hu_ge : U_min ≤ u := by
    rw [← Real.log_exp U_min]
    exact Real.log_le_log (Real.exp_pos _) hX_ge_min
  have hu_ge_exp2 : Real.exp 2 ≤ u := hUmin_ge.trans hu_ge
  have hu_ge4 : 4 ≤ u := by
    have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h2
    linarith
  have hlogu_ge2 : 2 ≤ Real.log u := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hu_ge_exp2
  have hu_pos : 0 < u := by linarith
  have hlogu_pos : 0 < Real.log u := by linarith
  have h1 : Real.log u / u ^ η < ε_thr := by
    have hmem := hU₁ u (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
      |>.trans hu_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
    exact hmem
  have h2 : Real.log u / u < ε_thr := by
    have hmem := hU₂ u (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
      |>.trans hu_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
    exact hmem
  have hδ_pos : 0 < C₀ * Real.log u / u := by positivity
  have hδ_le_ρ : C₀ * Real.log u / u ≤ min (ρ₁ / 2) (1 / 16) := by
    refine le_min ?_ ?_
    · have ht : ε_thr ≤ ρ₁ / (2 * C₀) :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      have : Real.log u / u ≤ ρ₁ / (2 * C₀) := h2.le.trans ht
      rw [mul_div_assoc]
      calc C₀ * (Real.log u / u) ≤ C₀ * (ρ₁ / (2 * C₀)) := by gcongr
        _ = ρ₁ / 2 := by field_simp [hC₀.ne']
    · have ht : ε_thr ≤ 1 / (16 * C₀) :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      have : Real.log u / u ≤ 1 / (16 * C₀) := h2.le.trans ht
      rw [mul_div_assoc]
      calc C₀ * (Real.log u / u) ≤ C₀ * (1 / (16 * C₀)) := by gcongr
        _ = 1 / 16 := by field_simp [hC₀.ne']
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (one_lt_two.trans hQ)
  have hlogQ_pow : (Real.log Q) ^ (1 + ε) ≤ u := by
    rw [← Real.log_exp ((Real.log Q) ^ (1 + ε))]
    exact Real.log_le_log (Real.exp_pos _) hX_ge_Q
  have hlogQ_le : Real.log Q ≤ u ^ (1 / (1 + ε)) := by
    have hpow := Real.rpow_le_rpow (by positivity) hlogQ_pow
      (by positivity : (0 : ℝ) ≤ 1 / (1 + ε))
    rw [← Real.rpow_mul hlogQ_pos.le, mul_one_div_cancel (by positivity : 1 + ε ≠ 0),
      Real.rpow_one] at hpow
    exact hpow
  have hC0_logu_le : C₀ * Real.log u ≤ u ^ η / (4 * C_scale) := by
    have ht : ε_thr ≤ 1 / (4 * C₀ * C_scale) := (min_le_left _ _).trans (min_le_left _ _)
    have hle : Real.log u / u ^ η ≤ 1 / (4 * C₀ * C_scale) := h1.le.trans ht
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlogV_eq : Real.log (Real.exp (u / (C₀ * Real.log u))) = u / (C₀ * Real.log u) :=
    Real.log_exp _
  have hlogV_ge : 4 * C_scale * u ^ (1 - η) ≤ u / (C₀ * Real.log u) := by
    rw [le_div_iff₀ (by positivity)]
    calc 4 * C_scale * u ^ (1 - η) * (C₀ * Real.log u)
      _ ≤ 4 * C_scale * u ^ (1 - η) * (u ^ η / (4 * C_scale)) := by gcongr
      _ = u ^ (1 - η) * u ^ η := by field_simp [hCscale_pos.ne']
      _ = u := by rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
  have hu_ge1 : (1 : ℝ) ≤ u := by linarith
  have hexp_cmp : 1 / (1 + ε) ≤ 1 - η := by
    dsimp only [η]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + ε)]
    have : (1 - ε / (2 * (1 + ε))) * (1 + ε) = 1 + ε / 2 := by field_simp; ring
    linarith
  have hQeff_le_V_log : Real.log (qEff k Q) ≤ u / (C₀ * Real.log u) / 4 := by
    calc Real.log (qEff k Q)
      _ ≤ C_scale * Real.log Q := log_qEff_le_mul_log hQ
      _ ≤ C_scale * u ^ (1 / (1 + ε)) := mul_le_mul_of_nonneg_left hlogQ_le hCscale_pos.le
      _ ≤ C_scale * u ^ (1 - η) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu_ge1 hexp_cmp)
            hCscale_pos.le
      _ ≤ (u / (C₀ * Real.log u)) / 4 := by linarith
  have hδ_le_Qeff : C₀ * Real.log u / u ≤ 1 / (2 * Real.log (qEff k Q)) := by
    have hlogQeff_pos : 0 < Real.log (qEff k Q) := by linarith [log_qEff_ge_four k Q]
    rw [div_le_div_iff₀ hu_pos (by positivity)]
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < C₀ * Real.log u)).mp
      (by linarith : 4 * Real.log (qEff k Q) ≤ u / (C₀ * Real.log u))
    linarith
  have hQeff_le_V : qEff k Q ≤ Real.exp (u / (C₀ * Real.log u)) := by
    have hpos : 0 < qEff k Q :=
      (Real.exp_pos 4).trans_le ((pMin_ge_exp4 k).trans (le_max_right _ _))
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith [div_pos hu_pos (mul_pos hC₀ hlogu_pos)])
  have hV_le_X : Real.exp (u / (C₀ * Real.log u)) ≤ X := by
    rw [← Real.exp_log hX_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlogu_ge_inv : 1 / C₀ ≤ Real.log u := by
      rw [← Real.log_exp (1 / C₀)]
      exact Real.log_le_log (Real.exp_pos _) (hUmin_ge_C0.trans hu_ge)
    have hC0_ge : 1 ≤ C₀ * Real.log u := by
      have := mul_le_mul_of_nonneg_left hlogu_ge_inv hC₀.le
      rwa [mul_one_div_cancel hC₀.ne'] at this
    exact div_le_self hu_pos.le hC0_ge
  have hlogV_half : u ^ (1 / 2 : ℝ) ≤ u / (C₀ * Real.log u) := by
    calc u ^ (1 / 2 : ℝ)
      _ ≤ u ^ (1 - η) := Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)
      _ ≤ 4 * C_scale * u ^ (1 - η) := by
          have : 1 ≤ 4 * C_scale := by
            linarith [le_max_left (2 : ℝ) (Real.log (pMin k) / Real.log 2)]
          nlinarith [Real.rpow_pos_of_pos hu_pos (1 - η)]
      _ ≤ u / (C₀ * Real.log u) := hlogV_ge
  have hQeff_le_u4 : Real.log (qEff k Q) ≤ u / 4 := by
    have hu_pow : (4 * C_scale) ^ ((1 + ε) / ε) ≤ u :=
      (le_max_right _ _).trans (le_max_right _ _) |>.trans hu_ge
    have hpow_le : 4 * C_scale ≤ u ^ (ε / (1 + ε)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hu_pow
        (by positivity : (0 : ℝ) ≤ ε / (1 + ε))
      rw [← Real.rpow_mul (by positivity),
        show (1 + ε) / ε * (ε / (1 + ε)) = 1 by field_simp [hε.ne', (by positivity : 1 + ε ≠ 0)],
        Real.rpow_one] at h1
      exact h1
    calc Real.log (qEff k Q)
      _ ≤ C_scale * u ^ (1 / (1 + ε)) :=
          (log_qEff_le_mul_log hQ).trans (mul_le_mul_of_nonneg_left hlogQ_le hCscale_pos.le)
      _ = (4 * C_scale * u ^ (1 / (1 + ε))) / 4 := by ring
      _ ≤ (u ^ (ε / (1 + ε)) * u ^ (1 / (1 + ε))) / 4 := by gcongr
      _ = u / 4 := by
          rw [← Real.rpow_add hu_pos,
            show ε / (1 + ε) + 1 / (1 + ε) = 1 by field_simp; ring, Real.rpow_one]
  exact ⟨hu_ge4, by linarith, hδ_pos, hδ_le_ρ, hδ_le_Qeff, hQeff_le_V, hV_le_X,
    by rwa [hlogV_eq], hQeff_le_u4⟩

/-- Elementary lower bound $\log x / 2 \le \log \lfloor x \rfloor$ for $x \ge 4$. -/
theorem log_floor_ge_half_log {x : ℝ} (hx : 4 ≤ x) :
    Real.log x / 2 ≤ Real.log (⌊x⌋₊ : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hfl_ge : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one x
    linarith
  have hsqrt_le : x ^ (1 / 2 : ℝ) ≤ x / 2 := by
    have h1 : (2 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; exact Real.sqrt_le_sqrt hx
    have h2 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add hx_pos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hx_pos (1 / 2 : ℝ)]
  have hlog_sqrt : Real.log x / 2 = Real.log (x ^ (1 / 2 : ℝ)) := by
    rw [Real.log_rpow hx_pos]; ring
  rw [hlog_sqrt]
  exact Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) (hsqrt_le.trans hfl_ge)

/-- Exponent-lifting bound $(\log Q)^{2k + a} \le \max(1, (\log 2)^{-1})^j (\log Q)^{2k + j}$
valid for all $Q > 2$ and $a \le j$ (even when $\log Q < 1$). -/
theorem rpow_log_Q_mono_up {k Q : ℝ} (hQ : 2 < Q) {a j : ℕ} (haj : a ≤ j) :
    (Real.log Q) ^ (2 * k + (a : ℝ)) ≤
      (max 1 (Real.log 2)⁻¹) ^ j * (Real.log Q) ^ (2 * k + (j : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogQ_gt : Real.log 2 < Real.log Q := Real.log_lt_log zero_lt_two hQ
  have hlogQ_pos : 0 < Real.log Q := hlog2_pos.trans hlogQ_gt
  have hC_ge1 : (1 : ℝ) ≤ max 1 (Real.log 2)⁻¹ := le_max_left _ _
  have h1 : (Real.log Q) ^ ((a : ℝ) - (j : ℝ)) ≤ (max 1 (Real.log 2)⁻¹) ^ j := by
    rw [show (a : ℝ) - (j : ℝ) = -((j - a : ℕ) : ℝ) by
      rw [Nat.cast_sub haj]; ring, Real.rpow_neg hlogQ_pos.le, Real.rpow_natCast, ← inv_pow]
    calc ((Real.log Q)⁻¹) ^ (j - a)
      _ ≤ ((Real.log 2)⁻¹) ^ (j - a) :=
          pow_le_pow_left₀ (by positivity) (inv_anti₀ hlog2_pos hlogQ_gt.le) _
      _ ≤ (max 1 (Real.log 2)⁻¹) ^ (j - a) :=
          pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
      _ ≤ (max 1 (Real.log 2)⁻¹) ^ j := pow_le_pow_right₀ hC_ge1 (Nat.sub_le j a)
  calc (Real.log Q) ^ (2 * k + (a : ℝ))
    _ = (Real.log Q) ^ ((a : ℝ) - (j : ℝ)) * (Real.log Q) ^ (2 * k + (j : ℝ)) := by
        rw [← Real.rpow_add hlogQ_pos]; congr 1; ring
    _ ≤ (max 1 (Real.log 2)⁻¹) ^ j * (Real.log Q) ^ (2 * k + (j : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)

end PaperLib

