module

public import PaperLib.NumberTheory.LFunctions.SiegelZeroPrimes.Hyperbola

import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LFunctions.LandauSiegel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Siegel-Zero Existence Hypothesis and Heath-Brown / Germán–Kátai Prime-Sum Bound

Building on `PaperLib.NumberTheory.LFunctions.SiegelZeroPrimes.Hyperbola`, this module
formulates the open Landau–Siegel zero existence hypothesis
(`DirichletCharacter.ExistsSiegelZerosHypothesis`) and proves the Heath-Brown / Germán–Kátai upper
bound on the prime sum $\sum_{p \le x,\, \chi(p) = 1} (\log p) / p$ under a Siegel zero
$\beta = 1 - 1 / (\eta \log q)$ with $\eta > \exp(\exp(30))$:

1. **Nonprincipality at a Siegel zero and the Landau–Siegel existence hypothesis**:
   `DirichletCharacter.ExistsSiegelZerosHypothesis` (with `_def` and `@[simp] _iff`), together with
   `DirichletCharacter.ne_one_of_isPrimitive_of_LFunction_siegel_eq_zero` showing that any
   primitive character $\chi$ modulo $q \ge 1$ satisfying $L(1 - 1/(\eta\log q), \chi) = 0$ is
   necessarily nonprincipal ($\chi \neq 1$) with $q \ge 3$.
2. **Annular ratio bound, Chebyshev bound, and prime-sum bounds under a Siegel zero**: combining
   the hyperbola asymptotic `abs_convBetaSum_sub_main_le` at $Y_1 = q^{10}$ and $Y_2 = Y_1 x^r$
   with Siegel's ineffective bound $\eta \le C_S \sqrt{q}$ (`exists_siegel_eta_le_mul_sqrt`),
   $r$-fold prime-product extraction at $z = q^{(\log \eta)^{-1/2}}$ and
   $r = \lceil 11 (\log \eta)^{1/2} \rceil$, and the Chebyshev Abel-summation bound
   $\sum_{p \le z} (\log p)/p \le 6 \log z$ yields
   `DirichletCharacter.exists_sum_primes_eq_one_le_of_siegel_zero_sharp` and
   `DirichletCharacter.exists_sum_primes_eq_one_le_of_siegel_zero` under standard Lean axioms.

## Main declarations

* `DirichletCharacter.ExistsSiegelZerosHypothesis`,
  `DirichletCharacter.existsSiegelZerosHypothesis_def`,
  `DirichletCharacter.existsSiegelZerosHypothesis_iff`:
  canonical open Landau–Siegel zero existence hypothesis (`Prop`).
* `DirichletCharacter.ne_one_of_isPrimitive_of_LFunction_siegel_eq_zero`:
  primitivity and $L(1 - 1/(\eta\log q), \chi) = 0$ imply $\chi \neq 1$ and $3 \le q$.
* `DirichletCharacter.exists_sum_primes_eq_one_le_of_siegel_zero_sharp`:
  sharp bound $\sum_{p \le x,\, \chi(p) = 1} (\log p)/p \le C (\log q)(\log \eta)^{-1/2}$
  uniformly for $x \in [q^{10}, q^{(\log\log\eta)/3}]$ and $\eta > \exp(\exp 30)$.
* `DirichletCharacter.exists_sum_primes_eq_one_le_of_siegel_zero`:
  the Germán–Kátai / Heath-Brown prime-sum bound
  $\sum_{p \le x,\, \chi(p) = 1} (\log p)/p \le C \exp(\log x / \log q)(\log q)(\log \eta)^{-1/2}$.
-/

@[expose] public section

open Real Finset

namespace DirichletCharacter

/-! ### 1. Landau–Siegel zero existence hypothesis and nonprincipality at a Siegel zero -/

/-- **Landau–Siegel zero existence hypothesis** (the negation of an effective global Landau–Page
zero-free region for real primitive Dirichlet $L$-functions; see E. Landau, *Gött. Nachr.* 1918,
285–295; C. L. Siegel, *Acta Arith.* 1, 1935, 83–86; D. R. Heath-Brown, *Quart. J. Math.* 34, 1983,
257–306; D. Koukoulopoulos, *The Distribution of Prime Numbers*, AMS, 2019, Chapter 12):
for every real constant `c > 0`, there exist a modulus `q ≥ 3`, a real primitive nonprincipal
Dirichlet character `χ` modulo `q`, and a real zero `β ∈ [1 - c / Real.log q, 1)` of
`χ.LFunction`. -/
def ExistsSiegelZerosHypothesis : Prop :=
  ∀ c > (0 : ℝ), ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (β : ℝ),
    3 ≤ q ∧ χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧
    1 - c / Real.log (q : ℝ) ≤ β ∧ β < 1 ∧ χ.LFunction (β : ℂ) = 0

/-- Definitional unfolding of `ExistsSiegelZerosHypothesis`. -/
theorem existsSiegelZerosHypothesis_def :
    ExistsSiegelZerosHypothesis =
      ∀ c > (0 : ℝ), ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (β : ℝ),
        3 ≤ q ∧ χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧
        1 - c / Real.log (q : ℝ) ≤ β ∧ β < 1 ∧ χ.LFunction (β : ℂ) = 0 :=
  rfl

@[simp]
theorem existsSiegelZerosHypothesis_iff :
    ExistsSiegelZerosHypothesis ↔
      ∀ c > (0 : ℝ), ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (β : ℝ),
        3 ≤ q ∧ χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧
        1 - c / Real.log (q : ℝ) ≤ β ∧ β < 1 ∧ χ.LFunction (β : ℂ) = 0 :=
  Iff.rfl

/-- Any primitive Dirichlet character `χ` modulo `q ≥ 1` (`[NeZero q]`) whose $L$-function vanishes
at `1 - 1 / (η * Real.log q)` is necessarily nonprincipal (`χ ≠ 1`) and has modulus `3 ≤ q`:
if `χ = 1`, primitivity forces `q = 1`, where `Real.log 1 = 0` and `L(1, 1) = riemannZeta 1 ≠ 0`. -/
theorem ne_one_of_isPrimitive_of_LFunction_siegel_eq_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) {η : ℝ}
    (hzero : χ.LFunction ((1 - 1 / (η * Real.log (q : ℝ)) : ℝ) : ℂ) = 0) :
    χ ≠ 1 ∧ 3 ≤ q := by
  have hne : χ ≠ 1 := by
    rintro rfl
    have hq1 : q = 1 := by
      have hcond := (isPrimitive_def (1 : DirichletCharacter ℂ q)).mp hprim
      rw [conductor_one] at hcond
      exact hcond.symm
    subst hq1
    rw [LFunction_modOne_eq] at hzero
    simp only [Nat.cast_one, Real.log_one, mul_zero, div_zero, sub_zero, Complex.ofReal_one]
      at hzero
    exact riemannZeta_one_ne_zero hzero
  exact ⟨hne, three_le_level_of_ne_one_dirichlet_bounds hne⟩

/-! ### 2. Annular ratio bound, Chebyshev bound, and $r$-fold prime-product extraction -/

private lemma convBetaSum_sub_le_of_error_small {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ_prim : χ.IsPrimitive) (hχ_quad : χ.IsQuadratic)
    (hχ_ne : χ ≠ 1) {η : ℝ} (hη : 10 ≤ η)
    (hzero : χ.LFunction ((1 - 1 / (η * Real.log (q : ℝ)) : ℝ) : ℂ) = 0)
    {Y₁ Y₂ : ℝ} (hY₁ : 4 ≤ Y₁) (hY₁₂ : Y₁ ≤ Y₂)
    (hY₂_le : Real.log Y₂ ≤ η * Real.log (q : ℝ))
    (hE₁ : 24 * (Real.sqrt q * (1 + Real.log q)) *
        (Y₁ ^ (1 / (η * Real.log (q : ℝ))) / (1 / (η * Real.log (q : ℝ)))) *
        Y₁ ^ (-(1 / 2 : ℝ)) + 4 * Y₁ ^ (1 / 2 - (1 - 1 / (η * Real.log (q : ℝ)))) ≤
        1 / (8 * η * Real.log (q : ℝ))) :
    convBetaSum χ (1 - 1 / (η * Real.log (q : ℝ))) Y₂ -
      convBetaSum χ (1 - 1 / (η * Real.log (q : ℝ))) Y₁ ≤
      (16 * Real.log Y₂ / (η * Real.log (q : ℝ))) *
        convBetaSum χ (1 - 1 / (η * Real.log (q : ℝ))) Y₁ := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogq_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  set δ : ℝ := 1 / (η * Real.log (q : ℝ))
  set β : ℝ := 1 - δ
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 10 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hβ_lo : 1 / 2 < β := by dsimp [β]; linarith
  have hβ_hi : β < 1 := by dsimp [β]; linarith
  have h1mβ : 1 - β = δ := by dsimp [β]; ring
  have hY₁_pos : 0 < Y₁ := by linarith
  have hY₂_pos : 0 < Y₂ := by linarith
  have hlogY₂_ge1 : (1 : ℝ) ≤ Real.log Y₂ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  have hA₁ := abs_le.mp (abs_convBetaSum_sub_main_le hq hχ_prim hχ_quad hχ_ne hβ_lo hβ_hi hzero hY₁)
  have hA₂ := abs_le.mp (abs_convBetaSum_sub_main_le hq hχ_prim hχ_quad hχ_ne hβ_lo hβ_hi hzero
    (hY₁.trans hY₁₂))
  rw [h1mβ] at hA₁ hA₂
  set P : ℝ := Real.sqrt q * (1 + Real.log q)
  have hE₁' : 24 * P * (Y₁ ^ δ / δ) * Y₁ ^ (-(1 / 2 : ℝ)) + 4 * Y₁ ^ (1 / 2 - β) ≤ δ / 8 := by
    convert hE₁ using 1; dsimp [δ]; ring
  have hE₂ : 24 * P * (Y₂ ^ δ / δ) * Y₂ ^ (-(1 / 2 : ℝ)) + 4 * Y₂ ^ (1 / 2 - β) ≤ δ / 8 := by
    have hdec : Y₂ ^ δ * Y₂ ^ (-(1 / 2 : ℝ)) ≤ Y₁ ^ δ * Y₁ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hY₂_pos, ← Real.rpow_add hY₁_pos]
      exact Real.rpow_le_rpow_of_nonpos hY₁_pos hY₁₂ (by linarith)
    have hdec2 : Y₂ ^ (1 / 2 - β) ≤ Y₁ ^ (1 / 2 - β) :=
      Real.rpow_le_rpow_of_nonpos hY₁_pos hY₁₂ (by linarith)
    have h1 : 24 * P * (Y₂ ^ δ / δ) * Y₂ ^ (-(1 / 2 : ℝ)) ≤
        24 * P * (Y₁ ^ δ / δ) * Y₁ ^ (-(1 / 2 : ℝ)) := by
      rw [show 24 * P * (Y₂ ^ δ / δ) * Y₂ ^ (-(1 / 2 : ℝ)) =
          (24 * P / δ) * (Y₂ ^ δ * Y₂ ^ (-(1 / 2 : ℝ))) by ring,
        show 24 * P * (Y₁ ^ δ / δ) * Y₁ ^ (-(1 / 2 : ℝ)) =
          (24 * P / δ) * (Y₁ ^ δ * Y₁ ^ (-(1 / 2 : ℝ))) by ring]
      exact mul_le_mul_of_nonneg_left hdec (by positivity)
    linarith
  have hS₁_ge1 : 1 ≤ convBetaSum χ β Y₁ := one_le_convBetaSum hχ_quad β (by linarith)
  have hY₂_rpow_le : Y₂ ^ δ ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hY₂_pos]; refine Real.exp_le_exp.mpr ?_
    dsimp [δ]; rw [mul_one_div, div_le_one (by positivity)]; exact hY₂_le
  have hY₁_rpow_le : Y₁ ^ δ ≤ Real.exp 1 :=
    (Real.rpow_le_rpow hY₁_pos.le hY₁₂ hδ_pos.le).trans hY₂_rpow_le
  have hY₁_rpow_ge1 : 1 ≤ Y₁ ^ δ := Real.one_le_rpow (by linarith) hδ_pos.le
  have hL1_pos : δ / 4 ≤ (χ.LFunction 1).re := by
    have h78 : (7 / 8 : ℝ) ≤ Y₁ ^ δ / δ * (χ.LFunction 1).re := by
      linarith [hA₁.2, hE₁', hS₁_ge1, hδ_le]
    have hL1_nn : 0 ≤ (χ.LFunction 1).re := by
      by_contra hlt; push Not at hlt
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ Y₁ ^ δ / δ) hlt.le]
    have h3 : Y₁ ^ δ / δ * (χ.LFunction 1).re ≤ 3 / δ * (χ.LFunction 1).re :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (hY₁_rpow_le.trans (Real.exp_one_lt_d9.le.trans (by norm_num))) hδ_pos.le) hL1_nn
    have h5 : 7 / 8 * δ ≤ 3 * (χ.LFunction 1).re := by
      have h4 := h78.trans h3
      rwa [div_mul_eq_mul_div, le_div_iff₀ hδ_pos] at h4
    linarith
  have hL1_nn : 0 ≤ (χ.LFunction 1).re := by linarith
  have hY_diff : Y₂ ^ δ - Y₁ ^ δ ≤ 3 * δ * Real.log Y₂ := by
    rw [Real.rpow_def_of_pos hY₂_pos, Real.rpow_def_of_pos hY₁_pos]
    set a : ℝ := Real.log Y₁ * δ
    set b : ℝ := Real.log Y₂ * δ
    have hab : a ≤ b := mul_le_mul_of_nonneg_right (Real.log_le_log hY₁_pos hY₁₂) hδ_pos.le
    have hb_le1 : b ≤ 1 := by
      dsimp [b, δ]; rw [mul_one_div, div_le_one (by positivity)]; exact hY₂_le
    rcases eq_or_lt_of_le hab with heq | hlt
    · rw [heq, sub_self]; positivity
    · obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
        Real.continuous_exp.continuousOn fun t _ ↦ Real.hasDerivAt_exp t
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmc
      have hce : Real.exp c ≤ 3 :=
        (Real.exp_le_exp.mpr (hc.2.le.trans hb_le1)).trans
          (Real.exp_one_lt_d9.le.trans (by norm_num))
      have hba : b - a ≤ δ * Real.log Y₂ := by
        dsimp [a, b]
        have : 0 ≤ Real.log Y₁ * δ := mul_nonneg (Real.log_nonneg (by linarith)) hδ_pos.le
        linarith
      calc Real.exp b - Real.exp a = Real.exp c * (b - a) := hmc.symm
        _ ≤ 3 * (δ * Real.log Y₂) := mul_le_mul hce hba (sub_nonneg.mpr hab) (by norm_num)
        _ = 3 * δ * Real.log Y₂ := by ring
  have hdiff_upper : convBetaSum χ β Y₂ - convBetaSum χ β Y₁ ≤
      4 * Real.log Y₂ * (χ.LFunction 1).re := by
    have h1 : convBetaSum χ β Y₂ - convBetaSum χ β Y₁ ≤
        (Y₂ ^ δ - Y₁ ^ δ) / δ * (χ.LFunction 1).re + δ / 4 := by
      have hrw : Y₂ ^ δ / δ * (χ.LFunction 1).re - Y₁ ^ δ / δ * (χ.LFunction 1).re =
          (Y₂ ^ δ - Y₁ ^ δ) / δ * (χ.LFunction 1).re := by ring
      linarith [hA₂.2, hA₁.1, hE₁', hE₂, hrw]
    have h2 : (Y₂ ^ δ - Y₁ ^ δ) / δ * (χ.LFunction 1).re ≤
        3 * Real.log Y₂ * (χ.LFunction 1).re :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ_pos).mpr (by linarith [hY_diff])) hL1_nn
    have h3 : δ / 4 ≤ Real.log Y₂ * (χ.LFunction 1).re := by
      simpa using mul_le_mul hlogY₂_ge1 hL1_pos (by positivity) (by linarith)
    linarith
  have hS₁_lower : (1 / (2 * δ)) * (χ.LFunction 1).re ≤ convBetaSum χ β Y₁ := by
    have h1 : (1 / δ) * (χ.LFunction 1).re ≤ Y₁ ^ δ / δ * (χ.LFunction 1).re :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hY₁_rpow_ge1 hδ_pos.le) hL1_nn
    have h2 : δ / 8 ≤ (1 / (2 * δ)) * (χ.LFunction 1).re := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      calc δ / 8 * (2 * δ) = (δ / 4) * δ := by ring
        _ ≤ (δ / 4) * 1 := mul_le_mul_of_nonneg_left (hδ_le.trans (by norm_num)) (by positivity)
        _ ≤ (χ.LFunction 1).re := by rwa [mul_one]
    have hsplit : (1 / δ) * (χ.LFunction 1).re =
        (1 / (2 * δ)) * (χ.LFunction 1).re + (1 / (2 * δ)) * (χ.LFunction 1).re := by
      field_simp [hδ_pos.ne']; ring
    linarith [hA₁.1, hE₁', h1, h2, hsplit]
  rw [show 16 * Real.log Y₂ / (η * Real.log (q : ℝ)) = 16 * Real.log Y₂ * δ by dsimp [δ]; ring]
  have hS₁_nn : 0 ≤ convBetaSum χ β Y₁ := by linarith
  have hfac_nn : 0 ≤ Real.log Y₂ * δ * convBetaSum χ β Y₁ :=
    mul_nonneg (mul_nonneg (by linarith) hδ_pos.le) hS₁_nn
  calc convBetaSum χ β Y₂ - convBetaSum χ β Y₁
      ≤ 4 * Real.log Y₂ * (χ.LFunction 1).re := hdiff_upper
    _ = 8 * Real.log Y₂ * δ * ((1 / (2 * δ)) * (χ.LFunction 1).re) := by
        field_simp [hδ_pos.ne']; ring
    _ ≤ 8 * Real.log Y₂ * δ * convBetaSum χ β Y₁ :=
        mul_le_mul_of_nonneg_left hS₁_lower (by positivity)
    _ ≤ 16 * Real.log Y₂ * δ * convBetaSum χ β Y₁ := by linarith [hfac_nn]

/-- Elementary upper bound $\sum_{p \le z} (\log p) / p \le 6 \log z$ for $z \ge 1$, proved from
Mathlib's `Chebyshev.theta_le_log4_mul_x` via Abel summation. -/
private lemma sum_primes_log_div_le {z : ℝ} (hz : 1 ≤ z) :
    ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      6 * Real.log z := by
  set N : ℕ := ⌊z⌋₊
  have hz_pos : 0 < z := by linarith
  by_cases hN2 : N < 2
  · have hempty : (Finset.Icc 1 N).filter Nat.Prime = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp; simp only [mem_filter, mem_Icc] at hp
      have := hp.2.two_le; omega
    rw [hempty, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Real.log_nonneg hz)
  · push Not at hN2
    have hN1 : 1 ≤ N := by omega
    let a : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
    let T : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.Icc 1 k, a n
    have hT_le (k : ℕ) : T k ≤ Real.log 4 * (k : ℝ) := by
      have hIoc_eq : Finset.Ioc 0 k = Finset.Icc 1 k := by
        ext p; simp only [mem_Ioc, mem_Icc]; omega
      have hT_eq : T k = Chebyshev.theta (k : ℝ) := by
        rw [Chebyshev.theta, Nat.floor_natCast, hIoc_eq, Finset.sum_filter]
      rw [hT_eq]; exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg k)
    have hsum_eq : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, a n / (n : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp only [a]; split_ifs <;> simp
    have habel (M : ℕ) (hM1 : 1 ≤ M) : ∑ n ∈ Finset.Icc 1 M, a n / (n : ℝ) =
        T M / (M : ℝ) + ∑ k ∈ Finset.Icc 1 (M - 1), T k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
      induction M, hM1 using Nat.le_induction with
      | base => simp [T]
      | succ m hm ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hTm1 : T (m + 1) = T m + a (m + 1) := by
          dsimp only [T]; rw [hIcc, sum_insert (by simp), add_comm]
        rw [hIcc, sum_insert (by simp), ih, Nat.add_sub_cancel, hIcc_m,
          sum_insert (by simp only [mem_Icc]; omega), hTm1]
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hm_ne, hm1_ne]; ring
    have hharm (m : ℕ) (hm : 1 ≤ m) :
        ∑ k ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (m : ℝ) := by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [Nat.add_sub_cancel, hIcc, sum_insert (by simp only [mem_Icc]; omega)]
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_step :
            1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
          have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
          have hinv : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
          linarith [h1, hinv]
        linarith
    have hlog4_le : Real.log 4 ≤ 2 := by
      rw [← Real.log_exp 2]; refine Real.log_le_log (by norm_num) ?_
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      nlinarith
    have hlogN_le_z : Real.log (N : ℝ) ≤ Real.log z :=
      Real.log_le_log (Nat.cast_pos.mpr hN1) (Nat.floor_le hz_pos.le)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log z := by
      have hz2 : (2 : ℝ) ≤ z := (by exact_mod_cast hN2 : (2 : ℝ) ≤ N).trans (Nat.floor_le hz_pos.le)
      have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) he
        _ ≤ Real.log z := Real.log_le_log (by norm_num) hz2
    have hsum_bound : ∑ k ∈ Finset.Icc 1 (N - 1), T k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) ≤
        Real.log 4 * Real.log (N : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 (N - 1), T k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)
          ≤ ∑ k ∈ Finset.Icc 1 (N - 1),
              (Real.log 4 * (k : ℝ)) * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (mem_Icc.mp hk).1
            exact mul_le_mul_of_nonneg_right (hT_le k)
              (sub_nonneg.mpr (inv_anti₀ hk_pos (by exact_mod_cast Nat.le_succ k)))
        _ = Real.log 4 * ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hk).1; omega)
            push_cast; field_simp [hk_ne, (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
        _ ≤ Real.log 4 * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_left (hharm N hN1) (Real.log_nonneg (by norm_num))
    have hTN : T N / (N : ℝ) ≤ Real.log 4 := (div_le_iff₀ (Nat.cast_pos.mpr hN1)).mpr (hT_le N)
    rw [hsum_eq, habel N hN1]
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith

private lemma sum_primeFactors_log_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ n.primeFactors, Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  rw [← Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero]
  have hle : (∏ p ∈ n.primeFactors, p) ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  refine Real.log_le_log
    (Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos) ?_
  rw [← Nat.cast_prod]; exact Nat.cast_le.mpr hle

private lemma dirichletConvOne_le_prod_mul {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ_quad : χ.IsQuadratic) {r : ℕ} {p : Fin r → ℕ}
    (hp : ∀ i, (p i).Prime ∧ χ (p i) = 1) {m : ℕ} (hm : 1 ≤ m) :
    (dirichletConvOne q χ m).re ≤ (dirichletConvOne q χ ((∏ i : Fin r, p i) * m)).re := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, mul_assoc]
    exact (ih (fun i ↦ hp i.succ)).trans (dirichletConvOne_le_mul_prime_of_apply_eq_one
      hχ_quad (hp 0).1 (hp 0).2 (Nat.mul_pos (Finset.prod_pos fun i _ ↦ (hp i.succ).1.pos) hm))

private lemma pow_sum_eq_sum_piFinset (P : Finset ℕ) (g : ℕ → ℝ) (r : ℕ) :
    (∑ p ∈ P, g p) ^ r =
      ∑ t ∈ Fintype.piFinset (fun _ : Fin r ↦ P), ∏ i : Fin r, g (t i) := by
  have h1 : (∑ p ∈ P, g p) ^ r = ∏ _i : Fin r, ∑ p ∈ P, g p := by
    rw [Finset.prod_const, Finset.card_fin]
  rw [h1, Finset.prod_univ_sum]

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    ∏ i ∈ s, f i ^ y = (∏ i ∈ s, f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma pow_sum_primes_Ioc_mul_convBetaSum_le {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ_quad : χ.IsQuadratic) {β z x Y₁ Y₂ : ℝ} (hz : 1 ≤ z) (hzx : z ≤ x)
    (hY₁ : 1 ≤ Y₁) {r : ℕ} (hzr : Y₁ < z ^ r) (hY₂ : Y₁ * x ^ r ≤ Y₂) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ z < (p : ℝ) ∧ χ p = 1),
        Real.log (p : ℝ) * (p : ℝ) ^ (-β)) ^ r * convBetaSum χ β Y₁ ≤
      (Real.log Y₂) ^ r * (convBetaSum χ β Y₂ - convBetaSum χ β Y₁) := by
  set P : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ z < (p : ℝ) ∧ χ p = 1)
  set M₁ : ℕ := ⌊Y₁⌋₊
  set M₂ : ℕ := ⌊Y₂⌋₊
  have hY₁_pos : 0 < Y₁ := by linarith
  have hY₂_ge_Y₁ : Y₁ ≤ Y₂ := by have hxr : 1 ≤ x ^ r := one_le_pow₀ (hz.trans hzx); nlinarith
  have hdiff_eq : convBetaSum χ β Y₂ - convBetaSum χ β Y₁ =
      ∑ n ∈ Finset.Ioc M₁ M₂, (dirichletConvOne q χ n).re * (n : ℝ) ^ (-β) := by
    rw [convBetaSum_def, convBetaSum_def]
    have hM₁₂ : M₁ ≤ M₂ := Nat.floor_mono hY₂_ge_Y₁
    have hunion : Finset.Icc 1 M₂ = Finset.Icc 1 M₁ ∪ Finset.Ioc M₁ M₂ := by
      ext n; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 M₁) (Finset.Ioc M₁ M₂) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hdiff_eq]
  set Tuples : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r ↦ P
  rw [pow_sum_eq_sum_piFinset, convBetaSum_def, Finset.sum_mul_sum]
  change ∑ t ∈ Tuples, ∑ m ∈ Finset.Icc 1 M₁, _ ≤ _
  rw [← Finset.sum_product']
  have hmem_Ioc : ∀ tm ∈ Tuples ×ˢ Finset.Icc 1 M₁,
      (∏ i : Fin r, tm.1 i) * tm.2 ∈ Finset.Ioc M₁ M₂ := by
    rintro ⟨t, m⟩ htm
    simp only [mem_product, Tuples, Fintype.mem_piFinset, mem_Icc] at htm
    rcases htm with ⟨ht, hm1, hmM₁⟩
    have htP (i : Fin r) : (t i).Prime ∧ z < (t i : ℝ) ∧ (t i : ℝ) ≤ x := by
      have hi := ht i; simp only [P, mem_filter, mem_Icc] at hi
      exact ⟨hi.2.1, hi.2.2.1, (Nat.cast_le.mpr hi.1.2).trans (Nat.floor_le (by linarith))⟩
    have hprod_gt : z ^ r < ((∏ i : Fin r, t i : ℕ) : ℝ) := by
      rw [Nat.cast_prod, show z ^ r = ∏ _i : Fin r, z by rw [Finset.prod_const, Finset.card_fin]]
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · exfalso; simp at hzr; linarith
      · exact Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ by linarith)
          (fun i _ ↦ (htP i).2.1) ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
    have hprod_le : ((∏ i : Fin r, t i : ℕ) : ℝ) ≤ x ^ r := by
      rw [Nat.cast_prod, show x ^ r = ∏ _i : Fin r, x by rw [Finset.prod_const, Finset.card_fin]]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ (htP i).2.2
    have hlower : M₁ < (∏ i : Fin r, t i) * m := by
      have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hgt : Y₁ < ((∏ i : Fin r, t i : ℕ) : ℝ) := hzr.trans hprod_gt
      have hM₁_le : (M₁ : ℝ) ≤ Y₁ := Nat.floor_le hY₁_pos.le
      exact_mod_cast (by nlinarith : (M₁ : ℝ) < ((∏ i : Fin r, t i : ℕ) : ℝ) * (m : ℝ))
    have hupper : (∏ i : Fin r, t i) * m ≤ M₂ := by
      refine Nat.le_floor ?_
      have hm_le : (m : ℝ) ≤ Y₁ := (Nat.cast_le.mpr hmM₁).trans (Nat.floor_le hY₁_pos.le)
      calc (((∏ i : Fin r, t i) * m : ℕ) : ℝ)
          = ((∏ i : Fin r, t i : ℕ) : ℝ) * (m : ℝ) := by push_cast; rfl
        _ ≤ x ^ r * Y₁ := mul_le_mul hprod_le hm_le (Nat.cast_nonneg m) (pow_nonneg (by linarith) r)
        _ ≤ Y₂ := by linarith
    exact Finset.mem_Ioc.mpr ⟨hlower, hupper⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmem_Ioc (fun tm : (Fin r → ℕ) × ℕ ↦
      (∏ i : Fin r, Real.log (tm.1 i : ℝ) * (tm.1 i : ℝ) ^ (-β)) *
        ((dirichletConvOne q χ tm.2).re * (tm.2 : ℝ) ^ (-β))), Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn1 : 1 ≤ n := by have := Nat.floor_pos.mpr hY₁; have := (mem_Ioc.mp hn).1; omega
  have hn_le_Y₂ : (n : ℝ) ≤ Y₂ :=
    (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))
  have hfn_nn : 0 ≤ (dirichletConvOne q χ n).re * (n : ℝ) ^ (-β) :=
    mul_nonneg (dirichletConvOne_nonneg_of_isQuadratic hχ_quad n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hstep1 : ∑ tm ∈ (Tuples ×ˢ Finset.Icc 1 M₁).filter
        (fun tm ↦ (∏ i : Fin r, tm.1 i) * tm.2 = n),
        (∏ i : Fin r, Real.log (tm.1 i : ℝ) * (tm.1 i : ℝ) ^ (-β)) *
          ((dirichletConvOne q χ tm.2).re * (tm.2 : ℝ) ^ (-β)) ≤
      ∑ tm ∈ (Tuples ×ˢ Finset.Icc 1 M₁).filter
        (fun tm ↦ (∏ i : Fin r, tm.1 i) * tm.2 = n),
        (∏ i : Fin r, Real.log (tm.1 i : ℝ)) *
          ((dirichletConvOne q χ n).re * (n : ℝ) ^ (-β)) := by
    refine Finset.sum_le_sum fun ⟨t, m⟩ htm ↦ ?_
    simp only [mem_filter, mem_product, Tuples, Fintype.mem_piFinset, mem_Icc] at htm
    rcases htm with ⟨⟨ht, hm1, _⟩, hprod_eq⟩
    have ht_props (i : Fin r) : (t i).Prime ∧ χ (t i) = 1 := by
      have hi := ht i; simp only [P, mem_filter] at hi; exact ⟨hi.2.1, hi.2.2.2⟩
    have hlog_nn : 0 ≤ ∏ i : Fin r, Real.log (t i : ℝ) :=
      Finset.prod_nonneg fun i _ ↦ Real.log_nonneg (by exact_mod_cast (ht_props i).1.one_le)
    have hrpow_prod : (∏ i : Fin r, (t i : ℝ) ^ (-β)) * (m : ℝ) ^ (-β) = (n : ℝ) ^ (-β) := by
      have hp_nn (i : Fin r) : (0 : ℝ) ≤ (t i : ℝ) := Nat.cast_nonneg _
      rw [finset_prod_rpow_of_nonneg Finset.univ (fun i ↦ (t i : ℝ)) (fun i _ ↦ hp_nn i) (-β),
        ← Real.mul_rpow (Finset.prod_nonneg fun i _ ↦ hp_nn i) (Nat.cast_nonneg m)]
      congr 1
      have : ((∏ i : Fin r, t i : ℕ) : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hprod_eq
      rwa [Nat.cast_prod] at this
    rw [Finset.prod_mul_distrib,
      show (∏ i : Fin r, Real.log (t i : ℝ)) * (∏ i : Fin r, (t i : ℝ) ^ (-β)) *
          ((dirichletConvOne q χ m).re * (m : ℝ) ^ (-β)) =
          (∏ i : Fin r, Real.log (t i : ℝ)) * ((dirichletConvOne q χ m).re *
            ((∏ i : Fin r, (t i : ℝ) ^ (-β)) * (m : ℝ) ^ (-β))) by ring, hrpow_prod]
    have hmono := dirichletConvOne_le_prod_mul hχ_quad ht_props hm1
    rw [hprod_eq] at hmono
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hlog_nn
  have hstep2 : ∑ tm ∈ (Tuples ×ˢ Finset.Icc 1 M₁).filter
        (fun tm ↦ (∏ i : Fin r, tm.1 i) * tm.2 = n),
        (∏ i : Fin r, Real.log (tm.1 i : ℝ)) ≤ (Real.log Y₂) ^ r := by
    let S_fib := (Tuples ×ˢ Finset.Icc 1 M₁).filter
      (fun tm ↦ (∏ i : Fin r, tm.1 i) * tm.2 = n)
    have hinj : Set.InjOn (fun tm : (Fin r → ℕ) × ℕ ↦ tm.1) S_fib := by
      intro tm₁ htm₁ tm₂ htm₂ heq
      dsimp only at heq
      simp only [S_fib, mem_coe, mem_filter, mem_product, Tuples, Fintype.mem_piFinset] at htm₁ htm₂
      have hprod_pos : 0 < ∏ i : Fin r, tm₁.1 i := Finset.prod_pos fun i _ ↦ by
        have hi := htm₁.1.1 i; simp only [P, mem_filter] at hi; exact hi.2.1.pos
      exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hprod_pos (by rw [htm₁.2, ← htm₂.2, heq]))
    have hmap_sub : S_fib.image (fun tm : (Fin r → ℕ) × ℕ ↦ tm.1) ⊆
        Fintype.piFinset (fun _ : Fin r ↦ n.primeFactors) := by
      intro t ht; rw [Finset.mem_image] at ht; rcases ht with ⟨tm, htm, rfl⟩
      simp only [S_fib, mem_filter, mem_product, Tuples, Fintype.mem_piFinset] at htm ⊢
      intro i; have hi := htm.1.1 i; simp only [P, mem_filter] at hi
      exact Nat.mem_primeFactors.mpr ⟨hi.2.1,
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans ⟨tm.2, htm.2.symm⟩, by omega⟩
    have h1 : ∑ tm ∈ S_fib, ∏ i : Fin r, Real.log (tm.1 i : ℝ) =
        ∑ t ∈ S_fib.image (fun tm : (Fin r → ℕ) × ℕ ↦ tm.1), ∏ i : Fin r, Real.log (t i : ℝ) := by
      rw [Finset.sum_image hinj]
    have h2 : ∑ t ∈ S_fib.image (fun tm : (Fin r → ℕ) × ℕ ↦ tm.1),
          ∏ i : Fin r, Real.log (t i : ℝ) ≤
        ∑ t ∈ Fintype.piFinset (fun _ : Fin r ↦ n.primeFactors),
          ∏ i : Fin r, Real.log (t i : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun t ht _ ↦ ?_
      rw [Fintype.mem_piFinset] at ht
      exact Finset.prod_nonneg fun i _ ↦
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (ht i)).one_le)
    refine (h1.trans_le h2).trans ?_
    rw [← pow_sum_eq_sum_piFinset n.primeFactors (fun p : ℕ ↦ Real.log (p : ℝ)) r]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun p hp ↦
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
      ((sum_primeFactors_log_le hn1).trans (Real.log_le_log (Nat.cast_pos.mpr hn1) hn_le_Y₂)) r
  calc ∑ tm ∈ (Tuples ×ˢ Finset.Icc 1 M₁).filter (fun tm ↦ (∏ i : Fin r, tm.1 i) * tm.2 = n),
          (∏ i : Fin r, Real.log (tm.1 i : ℝ) * (tm.1 i : ℝ) ^ (-β)) *
            ((dirichletConvOne q χ tm.2).re * (tm.2 : ℝ) ^ (-β))
      ≤ (∑ tm ∈ (Tuples ×ˢ Finset.Icc 1 M₁).filter (fun tm ↦ (∏ i : Fin r, tm.1 i) * tm.2 = n),
          ∏ i : Fin r, Real.log (tm.1 i : ℝ)) *
          ((dirichletConvOne q χ n).re * (n : ℝ) ^ (-β)) :=
        hstep1.trans_eq (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.log Y₂) ^ r * ((dirichletConvOne q χ n).re * (n : ℝ) ^ (-β)) :=
        mul_le_mul_of_nonneg_right hstep2 hfn_nn

/-! ### Section 6: Elementary exponential/logarithmic inequalities and main theorems -/

private lemma cube_mul_exp_neg_div_le {t : ℝ} (ht : 0 ≤ t) :
    t ^ 3 * Real.exp (-(t / 24)) ≤ 6 * 24 ^ 3 := by
  have h1 : (t / 24) ^ 3 / 6 ≤ Real.exp (t / 24) := by
    have := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t / 24) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at this
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num] at this
    have hnn : 0 ≤ (t / 24) ^ 2 / 2 := by positivity
    linarith
  have h3 : t ^ 3 / (6 * 24 ^ 3) ≤ Real.exp (t / 24) := by convert h1 using 1; ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 6 * 24 ^ 3)).mp h3]

private lemma log_poly_le_exp_half {u : ℝ} (hu : 30 ≤ u) :
    128 * u ^ (1 / 2 : ℝ) * Real.log u ≤ Real.exp (u / 2) := by
  have hu_pos : 0 < u := by linarith
  have hlog_le : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have hsqrt_le : u ^ (1 / 2 : ℝ) ≤ u :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one u)
  have hpoly : 128 * u ^ (1 / 2 : ℝ) * Real.log u ≤ 128 * u ^ 2 := by
    have := mul_le_mul hsqrt_le hlog_le (Real.log_nonneg (by linarith)) (by linarith)
    nlinarith
  set v : ℝ := u / 2
  have hv : 15 ≤ v := by dsimp [v]; linarith
  have he3 : (20 : ℝ) ≤ Real.exp 3 := by
    have h1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (2.718 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
    linarith [show (20 : ℝ) ≤ (2.718 : ℝ) ^ 3 by norm_num]
  have he15 : (3200000 : ℝ) ≤ Real.exp 15 := by
    rw [show Real.exp 15 = Real.exp 3 ^ 5 by rw [← Real.exp_nat_mul]; norm_num]
    linarith [pow_le_pow_left₀ (by norm_num) he3 5, show (20 : ℝ) ^ 5 = 3200000 by norm_num]
  have hshift : 1 + (v - 15) ^ 2 / 2 ≤ Real.exp (v - 15) := by
    have := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ v - 15) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at this
    linarith
  have hexp_v : 3200000 * (1 + (v - 15) ^ 2 / 2) ≤ Real.exp v := by
    conv_rhs => rw [show v = 15 + (v - 15) by ring, Real.exp_add]
    exact mul_le_mul he15 hshift (by positivity) (by positivity)
  have hquad : 128 * u ^ 2 ≤ 3200000 * (1 + (v - 15) ^ 2 / 2) := by
    rw [show u = 2 * v by dsimp [v]; ring]; nlinarith [sq_nonneg (v - 16)]
  linarith

private lemma log_poly_le_exp_u {u : ℝ} (hu : 30 ≤ u) :
    10 + 12 * u ^ (1 / 2 : ℝ) * Real.log u ≤ Real.exp u := by
  have h1 := log_poly_le_exp_half hu
  have h2 : Real.exp (u / 2) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  have h3 : 1 ≤ u ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h4 : 1 ≤ Real.log u := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  nlinarith

private lemma pow_ten_error_bound {q : ℕ} (hq3 : 3 ≤ q) {Cs η : ℝ} (hη10 : 10 ≤ η)
    (hη_siegel : η ≤ Cs * Real.sqrt (q : ℝ))
    (hq_large : (25000 * max 1 Cs ^ 2) ^ (1 / 2 : ℝ) ≤ (q : ℝ)) :
    24 * (Real.sqrt q * (1 + Real.log q)) *
        (((q : ℝ) ^ (10 : ℝ)) ^ (1 / (η * Real.log (q : ℝ))) / (1 / (η * Real.log (q : ℝ)))) *
        ((q : ℝ) ^ (10 : ℝ)) ^ (-(1 / 2 : ℝ)) +
      4 * ((q : ℝ) ^ (10 : ℝ)) ^ (1 / 2 - (1 - 1 / (η * Real.log (q : ℝ)))) ≤
      1 / (8 * η * Real.log (q : ℝ)) := by
  have hq3R : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < q := by linarith
  have hη_pos : 0 < η := by linarith
  have hlogq_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  set δ : ℝ := 1 / (η * Real.log (q : ℝ))
  set Y₁ : ℝ := (q : ℝ) ^ (10 : ℝ)
  have hY₁_pos : 0 < Y₁ := by positivity
  have hsq_log : Real.log (q : ℝ) = 2 * Real.log (Real.sqrt (q : ℝ)) := by
    conv_lhs => rw [← Real.mul_self_sqrt hq_pos.le]
    rw [Real.log_mul (Real.sqrt_pos.mpr hq_pos).ne' (Real.sqrt_pos.mpr hq_pos).ne']; ring
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := (Real.one_le_sqrt).mpr (by linarith)
  have hlog_sqrt := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq_pos)
  have hlogq_le_sqrt : 1 + Real.log (q : ℝ) ≤ 3 * Real.sqrt (q : ℝ) := by linarith
  have hlogq_le_2sqrt : Real.log (q : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by linarith
  have hP_le : Real.sqrt q * (1 + Real.log q) ≤ 3 * (q : ℝ) :=
    (mul_le_mul_of_nonneg_left hlogq_le_sqrt (Real.sqrt_nonneg _)).trans_eq
      (by rw [← mul_assoc, mul_comm (Real.sqrt q) 3, mul_assoc, Real.mul_self_sqrt hq_pos.le])
  have hY₁δ : Y₁ ^ δ ≤ 3 := by
    rw [Real.rpow_def_of_pos hY₁_pos]
    have h1 : Real.log Y₁ * δ ≤ 1 := by
      dsimp [Y₁, δ]; rw [Real.log_rpow hq_pos]
      have : 10 * Real.log (q : ℝ) * (1 / (η * Real.log (q : ℝ))) = 10 / η := by
        field_simp [(by linarith : Real.log (q : ℝ) ≠ 0), hη_pos.ne']
      rwa [this, div_le_one hη_pos]
    exact (Real.exp_le_exp.mpr h1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hY₁_mhalf : Y₁ ^ (-(1 / 2 : ℝ)) = ((q : ℝ) ^ 5)⁻¹ := by
    dsimp [Y₁]; rw [← Real.rpow_mul hq_pos.le, show (10 : ℝ) * -(1 / 2 : ℝ) = -5 by norm_num,
      Real.rpow_neg hq_pos.le, Real.rpow_ofNat]
  have hY₁_halfβ : Y₁ ^ (1 / 2 - (1 - δ)) ≤ 3 * ((q : ℝ) ^ 5)⁻¹ := by
    rw [show (1 / 2 : ℝ) - (1 - δ) = δ + -(1 / 2 : ℝ) by ring, Real.rpow_add hY₁_pos, hY₁_mhalf]
    exact mul_le_mul_of_nonneg_right hY₁δ (by positivity)
  set M : ℝ := max 1 Cs
  have hM1 : 1 ≤ M := le_max_left _ _
  have hηlog_le : η * Real.log (q : ℝ) ≤ 2 * M * (q : ℝ) := by
    calc η * Real.log (q : ℝ)
        ≤ (M * Real.sqrt (q : ℝ)) * (2 * Real.sqrt (q : ℝ)) :=
          mul_le_mul (hη_siegel.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.sqrt_nonneg _))) hlogq_le_2sqrt (by positivity) (by positivity)
      _ = 2 * M * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) := by ring
      _ = 2 * M * (q : ℝ) := by rw [Real.mul_self_sqrt hq_pos.le]
  have hq_sq_ge : 25000 * M ^ 2 ≤ (q : ℝ) ^ 2 := by
    have h2 := pow_le_pow_left₀ (by positivity) hq_large 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    simpa [M] using h2
  have hLHS_le : 24 * (Real.sqrt q * (1 + Real.log q)) * (Y₁ ^ δ / δ) * Y₁ ^ (-(1 / 2 : ℝ)) +
        4 * Y₁ ^ (1 / 2 - (1 - δ)) ≤
      (216 * (q : ℝ) * (η * Real.log (q : ℝ)) + 12) * ((q : ℝ) ^ 5)⁻¹ := by
    have h1 : 24 * (Real.sqrt q * (1 + Real.log q)) * (Y₁ ^ δ / δ) * Y₁ ^ (-(1 / 2 : ℝ)) ≤
        24 * (3 * (q : ℝ)) * (3 * (η * Real.log (q : ℝ))) * ((q : ℝ) ^ 5)⁻¹ := by
      rw [hY₁_mhalf, div_eq_mul_inv, show δ⁻¹ = η * Real.log (q : ℝ) by dsimp [δ]; simp]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
        (mul_le_mul_of_nonneg_right hY₁δ (by positivity)) (by positivity) (by positivity))
        (by positivity)
    linarith [hY₁_halfβ]
  refine hLHS_le.trans ((le_div_iff₀ (by positivity)).mpr ?_)
  rw [show (216 * (q : ℝ) * (η * Real.log (q : ℝ)) + 12) * ((q : ℝ) ^ 5)⁻¹ *
      (8 * η * Real.log (q : ℝ)) =
      (1728 * (q : ℝ) * (η * Real.log (q : ℝ)) ^ 2 + 96 * (η * Real.log (q : ℝ))) / (q : ℝ) ^ 5 by
    ring, div_le_one (pow_pos hq_pos 5)]
  have hsq_η : (η * Real.log (q : ℝ)) ^ 2 ≤ 4 * M ^ 2 * (q : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hηlog_le 2).trans_eq (by ring)
  have hterm1 : 1728 * (q : ℝ) * (η * Real.log (q : ℝ)) ^ 2 ≤ 6912 * M ^ 2 * (q : ℝ) ^ 3 :=
    (mul_le_mul_of_nonneg_left hsq_η (by positivity)).trans_eq (by ring)
  have hterm2 : 96 * (η * Real.log (q : ℝ)) ≤ 192 * M ^ 2 * (q : ℝ) ^ 3 := by
    have hMq : M * (q : ℝ) ≤ M ^ 2 * (q : ℝ) ^ 3 := by
      have hM2 : M ≤ M ^ 2 := by simpa [sq] using le_mul_of_one_le_right (by positivity) hM1
      have hq3' : (q : ℝ) ≤ (q : ℝ) ^ 3 := by
        calc (q : ℝ) = (q : ℝ) * 1 := (mul_one _).symm
          _ ≤ (q : ℝ) * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hq_pos.le
          _ = (q : ℝ) ^ 3 := by ring
      exact mul_le_mul hM2 hq3' hq_pos.le (by positivity)
    calc 96 * (η * Real.log (q : ℝ)) ≤ 96 * (2 * M * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hηlog_le (by norm_num)
      _ = 192 * (M * (q : ℝ)) := by ring
      _ ≤ 192 * (M ^ 2 * (q : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hMq (by norm_num)
      _ = 192 * M ^ 2 * (q : ℝ) ^ 3 := by ring
  have hfinal : 25000 * M ^ 2 * (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 5 :=
    (mul_le_mul_of_nonneg_right hq_sq_ge (by positivity)).trans_eq (by ring)
  have hMq_nn : 0 ≤ M ^ 2 * (q : ℝ) ^ 3 := by positivity
  linarith

/-- **Sharp Heath-Brown / Germán–Kátai prime-sum bound under a Siegel zero**:
there exists an absolute constant `C > 0` such that for every `q : ℕ` (`[NeZero q]`), every real
primitive Dirichlet character `χ : DirichletCharacter ℂ q`, every real `η > Real.exp (Real.exp 30)`
with `χ.LFunction ((1 - 1 / (η * Real.log q) : ℝ) : ℂ) = 0`, and every real `x` with
`(q : ℝ) ^ (10 : ℝ) ≤ x ≤ (q : ℝ) ^ (Real.log (Real.log η) / 3)`,
$\sum_{p \le x,\, \chi(p) = 1} (\log p) / p \le C (\log q)(\log \eta)^{-1/2}$. -/
theorem exists_sum_primes_eq_one_le_of_siegel_zero_sharp :
    ∃ C > (0 : ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ^ 2 = 1 → χ.IsPrimitive →
      ∀ {η : ℝ}, Real.exp (Real.exp 30) < η →
        χ.LFunction ((1 - 1 / (η * Real.log (q : ℝ)) : ℝ) : ℂ) = 0 →
      ∀ {x : ℝ}, (q : ℝ) ^ (10 : ℝ) ≤ x →
        x ≤ (q : ℝ) ^ (Real.log (Real.log η) / 3) →
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ χ p = 1),
            Real.log (p : ℝ) / (p : ℝ) ≤
          C * Real.log (q : ℝ) * (Real.log η) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨Cs, hCs_pos, hSiegel⟩ := exists_siegel_eta_le_mul_sqrt
  set Q₀ : ℝ := max 3 ((25000 * max 1 Cs ^ 2) ^ (1 / 2 : ℝ))
  set C_small : ℝ :=
    2 * Real.log (Real.log (max (Real.exp (Real.exp 30) + 1) (Cs * Real.sqrt Q₀))) *
      (Real.log (max (Real.exp (Real.exp 30) + 1) (Cs * Real.sqrt Q₀))) ^ (1 / 2 : ℝ)
  set C : ℝ := max 1500000 C_small
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {q} _ χ hsq hprim {η} hη hzero {x} hx_lo hx_hi ↦ ?_⟩
  obtain ⟨hne, hq3⟩ := ne_one_of_isPrimitive_of_LFunction_siegel_eq_zero hprim hzero
  have hq3R : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < q := by linarith
  have hquad : χ.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr hsq
  have hlogq_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  have hη_gt1 : 1 < η := (Real.one_lt_exp_iff.mpr (Real.exp_pos 30)).trans hη
  have hη_pos : 0 < η := by linarith
  have hlogη_gt : Real.exp 30 < Real.log η := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hη
  have hlogη_ge30 : 30 < Real.log η :=
    lt_trans (by linarith [Real.add_one_le_exp (30 : ℝ)]) hlogη_gt
  have hloglogη_gt30 : 30 < Real.log (Real.log η) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 30) hlogη_gt
  have hη_ge10 : 10 ≤ η := by
    have : (10 : ℝ) ≤ Real.log η := by linarith
    exact this.trans ((Real.log_le_sub_one_of_pos hη_pos).trans (by linarith))
  have hη_siegel : η ≤ Cs * Real.sqrt (q : ℝ) := hSiegel hq3 χ hsq hne hη_pos hzero
  have hx_ge4 : 4 ≤ x := by
    have h1 : (3 : ℝ) ^ (10 : ℝ) ≤ (q : ℝ) ^ (10 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hq3R (by norm_num)
    rw [Real.rpow_ofNat] at h1
    linarith [show (4 : ℝ) ≤ 3 ^ 10 by norm_num]
  have hlogx_le : Real.log x ≤ (Real.log (Real.log η) / 3) * Real.log (q : ℝ) :=
    (Real.log_le_log (by linarith) hx_hi).trans_eq (Real.log_rpow hq_pos _)
  by_cases hq_small : (q : ℝ) < Q₀
  · set H : ℝ := max (Real.exp (Real.exp 30) + 1) (Cs * Real.sqrt Q₀)
    have hη_le_H : η ≤ H :=
      (hη_siegel.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq_small.le) hCs_pos.le)).trans
        (le_max_right _ _)
    have hH_gt : Real.exp (Real.exp 30) < H := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hlogH_gt : Real.exp 30 < Real.log H := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hH_gt
    have hlogH_pos : 0 < Real.log H := (Real.exp_pos 30).trans hlogH_gt
    have hlogη_le_H : Real.log η ≤ Real.log H := Real.log_le_log hη_pos hη_le_H
    have hloglogη_le : Real.log (Real.log η) ≤ Real.log (Real.log H) :=
      Real.log_le_log (by linarith) hlogη_le_H
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ χ p = 1) ⊆
        (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := fun p hp ↦ by
      simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
    have htriv : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ χ p = 1),
          Real.log (p : ℝ) / (p : ℝ) ≤ 6 * Real.log x := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_).trans
        (sum_primes_log_div_le (by linarith))
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le))
        (Nat.cast_nonneg p)
    have hpow_neg : (Real.log H) ^ (-(1 / 2 : ℝ)) ≤ (Real.log η) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hlogη_le_H (by norm_num)
    have hC_small_le : C_small ≤ C := le_max_right _ _
    have hcancel : (Real.log H) ^ (1 / 2 : ℝ) * (Real.log H) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hlogH_pos]; norm_num
    have hloglogH_nn : 0 ≤ Real.log (Real.log H) := by linarith
    calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ χ p = 1),
            Real.log (p : ℝ) / (p : ℝ)
        ≤ 6 * ((Real.log (Real.log η) / 3) * Real.log (q : ℝ)) := htriv.trans (by gcongr)
      _ = 2 * Real.log (Real.log η) * Real.log (q : ℝ) := by ring
      _ ≤ 2 * Real.log (Real.log H) * Real.log (q : ℝ) := by gcongr
      _ = C_small * Real.log (q : ℝ) * (Real.log H) ^ (-(1 / 2 : ℝ)) := by
          dsimp [C_small]
          calc 2 * Real.log (Real.log H) * Real.log (q : ℝ)
              = 2 * Real.log (Real.log H) * Real.log (q : ℝ) *
                  ((Real.log H) ^ (1 / 2 : ℝ) * (Real.log H) ^ (-(1 / 2 : ℝ))) := by
                rw [hcancel, mul_one]
            _ = _ := by ring
      _ ≤ C * Real.log (q : ℝ) * (Real.log H) ^ (-(1 / 2 : ℝ)) := by gcongr
      _ ≤ C * Real.log (q : ℝ) * (Real.log η) ^ (-(1 / 2 : ℝ)) := by gcongr
  · push Not at hq_small
    set u : ℝ := Real.log η
    set L : ℝ := u ^ (1 / 2 : ℝ)
    set z : ℝ := (q : ℝ) ^ (u ^ (-(1 / 2 : ℝ)))
    set r : ℕ := ⌈11 * L⌉₊
    set δ : ℝ := 1 / (η * Real.log (q : ℝ))
    set β : ℝ := 1 - δ
    set Y₁ : ℝ := (q : ℝ) ^ (10 : ℝ)
    set Y₂ : ℝ := Y₁ * x ^ r
    have hu_ge30 : 30 ≤ u := hlogη_ge30.le
    have hu_pos : 0 < u := by linarith
    have hL_ge5 : 5 ≤ L := by
      have h25 : (5 : ℝ) = (25 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h25]; exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have hL_pos : 0 < L := by linarith
    have hr_ge : 11 * L ≤ (r : ℝ) := Nat.le_ceil _
    have hr_le : (r : ℝ) ≤ 12 * L := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 11 * L); linarith
    have hr_pos : r ≠ 0 := by
      have h1 : (0 : ℝ) < (r : ℝ) := by linarith
      exact Nat.cast_ne_zero.mp h1.ne'
    have hL_inv : L * u ^ (-(1 / 2 : ℝ)) = 1 := by
      dsimp [L]; rw [← Real.rpow_add hu_pos]; norm_num
    have hz_ge1 : 1 ≤ z := Real.one_le_rpow (by linarith) (Real.rpow_nonneg hu_pos.le _)
    have hz_le_x : z ≤ x := by
      have h1 : u ^ (-(1 / 2 : ℝ)) ≤ 10 :=
        (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by norm_num)).trans (by norm_num)
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) h1).trans hx_lo
    have hY₁_ge4 : 4 ≤ Y₁ := by
      have h1 : (3 : ℝ) ^ (10 : ℝ) ≤ Y₁ := Real.rpow_le_rpow (by norm_num) hq3R (by norm_num)
      rw [Real.rpow_ofNat] at h1; linarith [show (4 : ℝ) ≤ 3 ^ 10 by norm_num]
    have hzr : Y₁ < z ^ r := by
      rw [show z ^ r = z ^ (r : ℝ) from (Real.rpow_natCast z r).symm,
        show z ^ (r : ℝ) = (q : ℝ) ^ (u ^ (-(1 / 2 : ℝ)) * (r : ℝ)) from
          (Real.rpow_mul hq_pos.le _ _).symm]
      refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
      have h11 : 11 ≤ u ^ (-(1 / 2 : ℝ)) * (r : ℝ) := by
        calc (11 : ℝ) = 11 * (L * u ^ (-(1 / 2 : ℝ))) := by rw [hL_inv, mul_one]
          _ = u ^ (-(1 / 2 : ℝ)) * (11 * L) := by ring
          _ ≤ u ^ (-(1 / 2 : ℝ)) * (r : ℝ) :=
              mul_le_mul_of_nonneg_left hr_ge (Real.rpow_nonneg hu_pos.le _)
      linarith
    have hY₁_pos : 0 < Y₁ := by linarith
    have hY₂_ge1 : 1 ≤ Y₂ := by have : 1 ≤ x ^ r := one_le_pow₀ (by linarith); dsimp [Y₂]; nlinarith
    have hlogY₂_nn : 0 ≤ Real.log Y₂ := Real.log_nonneg hY₂_ge1
    have hlogY₂_le : Real.log Y₂ ≤ (10 + 4 * L * Real.log u) * Real.log (q : ℝ) := by
      rw [show Y₂ = Y₁ * x ^ r from rfl, Real.log_mul hY₁_pos.ne' (pow_pos (by linarith) r).ne',
        Real.log_pow, Real.log_rpow hq_pos]
      have hrx : (r : ℝ) * Real.log x ≤ (4 * L * Real.log u) * Real.log (q : ℝ) := by
        calc (r : ℝ) * Real.log x ≤ (12 * L) * ((Real.log u / 3) * Real.log (q : ℝ)) :=
              mul_le_mul hr_le hlogx_le (Real.log_nonneg (by linarith)) (by positivity)
          _ = (4 * L * Real.log u) * Real.log (q : ℝ) := by ring
      linarith
    have hlogY₂_le2 : Real.log Y₂ ≤ 8 * L * Real.log u * Real.log (q : ℝ) := by
      have h1 : (10 : ℝ) ≤ 4 * L * Real.log u := by nlinarith [hL_ge5, hloglogη_gt30]
      exact hlogY₂_le.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have hY₂_le_ηq : Real.log Y₂ ≤ η * Real.log (q : ℝ) := by
      rw [show η = Real.exp u from (Real.exp_log hη_pos).symm]
      refine hlogY₂_le.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      have h := log_poly_le_exp_u hu_ge30
      have hLu_nn : 0 ≤ L * Real.log u := mul_nonneg hL_pos.le (by linarith)
      linarith
    have hE₁ := pow_ten_error_bound hq3 hη_ge10 hη_siegel ((le_max_right _ _).trans hq_small)
    have hratio := convBetaSum_sub_le_of_error_small hq3 hprim hquad hne hη_ge10 hzero hY₁_ge4
      (by have : 1 ≤ x ^ r := one_le_pow₀ (by linarith); dsimp [Y₂]; nlinarith) hY₂_le_ηq hE₁
    have hextract := pow_sum_primes_Ioc_mul_convBetaSum_le hquad (β := β) hz_ge1 hz_le_x
      (by linarith : 1 ≤ Y₁) hzr le_rfl
    have hS₁_pos : 0 < convBetaSum χ β Y₁ :=
      zero_lt_one.trans_le (one_le_convBetaSum hquad β (by linarith))
    set S_hi : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ z < (p : ℝ) ∧ χ p = 1),
      Real.log (p : ℝ) * (p : ℝ) ^ (-β)
    have hpow_bound :
        S_hi ^ r ≤ (Real.log Y₂) ^ r * (16 * Real.log Y₂ / (η * Real.log (q : ℝ))) := by
      refine le_of_mul_le_mul_right ?_ hS₁_pos
      calc S_hi ^ r * convBetaSum χ β Y₁
          ≤ (Real.log Y₂) ^ r * (convBetaSum χ β Y₂ - convBetaSum χ β Y₁) := hextract
        _ ≤ (Real.log Y₂) ^ r *
              ((16 * Real.log Y₂ / (η * Real.log (q : ℝ))) * convBetaSum χ β Y₁) :=
            mul_le_mul_of_nonneg_left hratio (pow_nonneg hlogY₂_nn r)
        _ = (Real.log Y₂) ^ r * (16 * Real.log Y₂ / (η * Real.log (q : ℝ))) *
              convBetaSum χ β Y₁ := by ring
    have hfac_le : 16 * Real.log Y₂ / (η * Real.log (q : ℝ)) ≤ Real.exp (-(u / 2)) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos _), one_mul]
      have hη_split : η = Real.exp (u / 2) * Real.exp (u / 2) := by
        rw [← Real.exp_add, add_halves, Real.exp_log hη_pos]
      calc 16 * Real.log Y₂ * Real.exp (u / 2)
          ≤ (128 * L * Real.log u * Real.log (q : ℝ)) * Real.exp (u / 2) :=
            mul_le_mul_of_nonneg_right (by linarith [hlogY₂_le2]) (Real.exp_pos _).le
        _ ≤ (Real.exp (u / 2) * Real.log (q : ℝ)) * Real.exp (u / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (log_poly_le_exp_half hu_ge30) (by linarith))
              (Real.exp_pos _).le
        _ = η * Real.log (q : ℝ) := by rw [hη_split]; ring
    have hS_hi_le : S_hi ≤ Real.log Y₂ * Real.exp (-(L / 24)) := by
      refine le_of_pow_le_pow_left₀ hr_pos (mul_nonneg hlogY₂_nn (Real.exp_pos _).le) ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      refine hpow_bound.trans (mul_le_mul_of_nonneg_left (hfac_le.trans (Real.exp_le_exp.mpr ?_))
        (pow_nonneg hlogY₂_nn r))
      have hL2 : L * L = u := by dsimp [L]; rw [← Real.rpow_add hu_pos]; norm_num
      have h1 : (r : ℝ) * (L / 24) ≤ u / 2 := by
        calc (r : ℝ) * (L / 24) ≤ (12 * L) * (L / 24) :=
              mul_le_mul_of_nonneg_right hr_le (by positivity)
          _ = L * L / 2 := by ring
          _ = u / 2 := by rw [hL2]
      linarith
    have hS_hi_final : S_hi ≤ 1400000 * Real.log (q : ℝ) * u ^ (-(1 / 2 : ℝ)) := by
      have hlogu_le_2L : Real.log u ≤ 2 * L := by
        have h1 : Real.log u = 2 * Real.log L := by dsimp [L]; rw [Real.log_rpow hu_pos]; ring
        linarith [Real.log_le_sub_one_of_pos hL_pos]
      have hcore : 8 * L * Real.log u * Real.exp (-(L / 24)) ≤ 1400000 * u ^ (-(1 / 2 : ℝ)) := by
        have h1 : 8 * L * Real.log u * Real.exp (-(L / 24)) ≤
            16 * L ^ 2 * Real.exp (-(L / 24)) := by
          calc 8 * L * Real.log u * Real.exp (-(L / 24))
              ≤ (8 * L * (2 * L)) * Real.exp (-(L / 24)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogu_le_2L (by positivity))
                  (Real.exp_pos _).le
            _ = 16 * L ^ 2 * Real.exp (-(L / 24)) := by ring
        have h2 : 16 * L ^ 2 * Real.exp (-(L / 24)) =
            16 * (L ^ 3 * Real.exp (-(L / 24))) * u ^ (-(1 / 2 : ℝ)) := by
          calc 16 * L ^ 2 * Real.exp (-(L / 24))
              = 16 * L ^ 2 * Real.exp (-(L / 24)) * (L * u ^ (-(1 / 2 : ℝ))) := by
                rw [hL_inv, mul_one]
            _ = _ := by ring
        have h3 : 16 * (L ^ 3 * Real.exp (-(L / 24))) ≤ 1400000 := by
          linarith [cube_mul_exp_neg_div_le hL_pos.le,
            show (16 : ℝ) * (6 * 24 ^ 3) = 1327104 by norm_num]
        exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hu_pos.le _)))
      calc S_hi ≤ (8 * L * Real.log u * Real.log (q : ℝ)) * Real.exp (-(L / 24)) :=
            hS_hi_le.trans (mul_le_mul_of_nonneg_right hlogY₂_le2 (Real.exp_pos _).le)
        _ = (8 * L * Real.log u * Real.exp (-(L / 24))) * Real.log (q : ℝ) := by ring
        _ ≤ (1400000 * u ^ (-(1 / 2 : ℝ))) * Real.log (q : ℝ) :=
            mul_le_mul_of_nonneg_right hcore (by linarith)
        _ = 1400000 * Real.log (q : ℝ) * u ^ (-(1 / 2 : ℝ)) := by ring
    set A_all : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ χ p = 1)
    set A_lo : Finset ℕ := A_all.filter (fun p : ℕ ↦ (p : ℝ) ≤ z)
    set A_hi : Finset ℕ := A_all.filter (fun p : ℕ ↦ z < (p : ℝ))
    have hsplit_set : A_all = A_lo ∪ A_hi := by
      ext p; simp only [A_lo, A_hi, mem_union, mem_filter]
      exact ⟨fun hp ↦ if h : (p : ℝ) ≤ z then Or.inl ⟨hp, h⟩ else Or.inr ⟨hp, not_le.mp h⟩,
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint A_lo A_hi := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [A_lo, A_hi, mem_filter] at h1 h2; linarith
    have hlo_sub : A_lo ⊆ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime := fun p hp ↦ by
      simp only [A_lo, A_all, mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1.1, Nat.le_floor hp.2⟩, hp.1.2.1⟩
    have hlo_bound : ∑ p ∈ A_lo, Real.log (p : ℝ) / (p : ℝ) ≤
        6 * Real.log (q : ℝ) * u ^ (-(1 / 2 : ℝ)) := by
      have h1 : ∑ p ∈ A_lo, Real.log (p : ℝ) / (p : ℝ) ≤ 6 * Real.log z := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hlo_sub fun p hp _ ↦ ?_).trans
          (sum_primes_log_div_le hz_ge1)
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le))
          (Nat.cast_nonneg p)
      have hlogz : Real.log z = Real.log (q : ℝ) * u ^ (-(1 / 2 : ℝ)) := by
        dsimp [z]; rw [Real.log_rpow hq_pos]; ring
      linarith
    have hhi_eq :
        A_hi = (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ z < (p : ℝ) ∧ χ p = 1) := by
      ext p; simp only [A_hi, A_all, mem_filter]; tauto
    have hhi_bound : ∑ p ∈ A_hi, Real.log (p : ℝ) / (p : ℝ) ≤ S_hi := by
      rw [hhi_eq]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1.one_le
      have hβ_le1 : β ≤ 1 := sub_le_self 1 (by positivity)
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) (Real.log_nonneg hp1)
    have hC_ge : 1500000 ≤ C := le_max_left _ _
    have hqu_nn : 0 ≤ Real.log (q : ℝ) * u ^ (-(1 / 2 : ℝ)) := by positivity
    calc ∑ p ∈ A_all, Real.log (p : ℝ) / (p : ℝ)
        = (∑ p ∈ A_lo, Real.log (p : ℝ) / (p : ℝ)) + ∑ p ∈ A_hi, Real.log (p : ℝ) / (p : ℝ) := by
          rw [hsplit_set, Finset.sum_union hdisj]
      _ ≤ 1400006 * Real.log (q : ℝ) * u ^ (-(1 / 2 : ℝ)) := by
          linarith [hlo_bound, hhi_bound.trans hS_hi_final]
      _ ≤ C * Real.log (q : ℝ) * u ^ (-(1 / 2 : ℝ)) := by
          have h1 : (1400006 : ℝ) ≤ C := by linarith
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 hqu_nn

/-- **Heath-Brown / Germán–Kátai prime-sum bound under a Siegel zero**:
there exists an absolute constant `C > 0` such that for every `q : ℕ` (`[NeZero q]`), every real
primitive Dirichlet character `χ : DirichletCharacter ℂ q`, every real `η > Real.exp (Real.exp 30)`
with `χ.LFunction ((1 - 1 / (η * Real.log q) : ℝ) : ℂ) = 0`, and every real `x` with
`(q : ℝ) ^ (10 : ℝ) ≤ x ≤ (q : ℝ) ^ (Real.log (Real.log η) / 3)`,
$\sum_{p \le x,\, \chi(p) = 1} (\log p) / p \le
C \exp(\log x / \log q) (\log q) (\log \eta)^{-1/2}$. -/
theorem exists_sum_primes_eq_one_le_of_siegel_zero :
    ∃ C > (0 : ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ^ 2 = 1 → χ.IsPrimitive →
      ∀ {η : ℝ}, Real.exp (Real.exp 30) < η →
        χ.LFunction ((1 - 1 / (η * Real.log (q : ℝ)) : ℝ) : ℂ) = 0 →
      ∀ {x : ℝ}, (q : ℝ) ^ (10 : ℝ) ≤ x →
        x ≤ (q : ℝ) ^ (Real.log (Real.log η) / 3) →
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ χ p = 1),
            Real.log (p : ℝ) / (p : ℝ) ≤
          C * Real.exp (Real.log x / Real.log (q : ℝ)) * Real.log (q : ℝ) *
            (Real.log η) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hsharp⟩ := exists_sum_primes_eq_one_le_of_siegel_zero_sharp
  refine ⟨C, hC, fun {q} _ χ hsq hprim {η} hη hzero {x} hx_lo hx_hi ↦ ?_⟩
  have hq3 : (3 : ℝ) ≤ q :=
    by exact_mod_cast (ne_one_of_isPrimitive_of_LFunction_siegel_eq_zero hprim hzero).2
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hx_ge1 : 1 ≤ x := (Real.one_le_rpow (by linarith) (by norm_num)).trans hx_lo
  have hexp_ge1 : 1 ≤ Real.exp (Real.log x / Real.log (q : ℝ)) :=
    Real.one_le_exp (div_nonneg (Real.log_nonneg hx_ge1) hlogq_pos.le)
  have hlogη_pos : 0 < Real.log η :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr (Real.exp_pos 30)).trans hη)
  calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ χ p = 1),
          Real.log (p : ℝ) / (p : ℝ)
      ≤ C * Real.log (q : ℝ) * (Real.log η) ^ (-(1 / 2 : ℝ)) * 1 := by
        rw [mul_one]; exact hsharp χ hsq hprim hη hzero hx_lo hx_hi
    _ ≤ C * Real.log (q : ℝ) * (Real.log η) ^ (-(1 / 2 : ℝ)) *
          Real.exp (Real.log x / Real.log (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
    _ = C * Real.exp (Real.log x / Real.log (q : ℝ)) * Real.log (q : ℝ) *
          (Real.log η) ^ (-(1 / 2 : ℝ)) := by ring

end DirichletCharacter
