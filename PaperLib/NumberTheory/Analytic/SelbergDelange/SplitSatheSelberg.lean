module

public import PaperLib.NumberTheory.Analytic.SelbergDelange.SplitPrimeMertens
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.NumberTheory.Analytic.SelbergDelange.SplitPrimeSaddle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Squarefree

/-!
# Uniform Sathe–Selberg Asymptotics for Split-Prime Squarefree Numbers

Canonical definitions, Euler-product convergence and continuity, Stirling asymptotics, and the
uniform Sathe–Selberg asymptotic for squarefree positive integers all of whose prime divisors
satisfy $p \equiv 1 \pmod 4$, proved unconditionally under standard Lean axioms:

- `PaperLib.AnalyticNumberTheory.splitPrimeSquarefreeOmegaSet`,
  `PaperLib.AnalyticNumberTheory.splitPrimeSquarefreeOmegaCount`,
  `PaperLib.AnalyticNumberTheory.splitPrimeSquarefreeOmegaIntervalSet`,
  `PaperLib.AnalyticNumberTheory.splitPrimeSquarefreeOmegaIntervalCount`: set and cardinality of
  integers $1 \le n \le x$ (or $x_1 \le n \le x_2$) satisfying `IsSplitPrimeSquarefree n` and
  `ω(n) = k`.
- `PaperLib.AnalyticNumberTheory.splitPrimeEulerFactor`,
  `PaperLib.AnalyticNumberTheory.splitPrimeSelbergProfile`: the convergent Selberg–Delange Euler
  product profile $G_{\mathcal{A}}(r) > 0$ on $r \ge 0$, proved continuous, positive, and bounded on
  every $[0, R]$ under standard Lean axioms.
- `PaperLib.AnalyticNumberTheory.splitPrime_satheSelberg_asymptotic`: uniform Sathe–Selberg
  asymptotic in the regime $1 \le k \le R \cdot \frac{1}{2}\log_2 x$, derived from
  `SplitPrimeSaddle` under standard Lean axioms.
- `PaperLib.AnalyticNumberTheory.stirling_splitPrimeOmega_asymp`: two-sided Stirling asymptotic for
  the factorial main term in the linear regime $k = \lfloor \lambda \log_2 y \rfloor$.
- `PaperLib.AnalyticNumberTheory.splitPrimeSquarefreeOmegaCount_interval_bounds`: two-sided bounds
  on $[c_1^2 \alpha^2, c_2^2 \alpha^2]$ used in resonance optimization.
- `PaperLib.AnalyticNumberTheory.splitPrimeSquarefreeOmegaCount_interval_eq_zero_of_eq` and
  `PaperLib.AnalyticNumberTheory.tendsto_splitPrimeProfileFactor_zero_of_fast_k`: sharpness
  witnesses for degenerate intervals and super-linear $k / \log_2 x \to \infty$.
-/

public section

open Filter Finset
open scoped Topology

namespace PaperLib.AnalyticNumberTheory

/-! ### 1. Counting Functions and Euler Product Profile -/

/-- The finite set of integers `1 ≤ n ≤ x` that are split-prime squarefree with `ω(n) = k`. -/
noncomputable def splitPrimeSquarefreeOmegaSet (k : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊x⌋₊).filter
    fun n ↦ IsSplitPrimeSquarefree n ∧ ArithmeticFunction.cardDistinctFactors n = k

/-- Definitional characterization of `PaperLib.AnalyticNumberTheory.splitPrimeSquarefreeOmegaSet`
for any supplied decidable predicate instance. -/
theorem splitPrimeSquarefreeOmegaSet_def (k : ℕ) (x : ℝ)
    [DecidablePred fun n ↦
      IsSplitPrimeSquarefree n ∧ ArithmeticFunction.cardDistinctFactors n = k] :
    splitPrimeSquarefreeOmegaSet k x =
      (Finset.Icc 1 ⌊x⌋₊).filter
        fun n ↦ IsSplitPrimeSquarefree n ∧ ArithmeticFunction.cardDistinctFactors n = k := by
  classical
  ext n
  simp only [splitPrimeSquarefreeOmegaSet, Finset.mem_filter, Finset.mem_Icc]

/-- Membership criterion for `PaperLib.AnalyticNumberTheory.splitPrimeSquarefreeOmegaSet`. -/
@[simp, grind =]
theorem mem_splitPrimeSquarefreeOmegaSet {k : ℕ} {x : ℝ} {n : ℕ} :
    n ∈ splitPrimeSquarefreeOmegaSet k x ↔
      1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧ IsSplitPrimeSquarefree n ∧
        ArithmeticFunction.cardDistinctFactors n = k := by
  classical
  simp only [splitPrimeSquarefreeOmegaSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The count `# {1 ≤ n ≤ x : IsSplitPrimeSquarefree n ∧ ω(n) = k}`. -/
noncomputable def splitPrimeSquarefreeOmegaCount (k : ℕ) (x : ℝ) : ℕ :=
  (splitPrimeSquarefreeOmegaSet k x).card

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.splitPrimeSquarefreeOmegaCount`. -/
theorem splitPrimeSquarefreeOmegaCount_def (k : ℕ) (x : ℝ) :
    splitPrimeSquarefreeOmegaCount k x = (splitPrimeSquarefreeOmegaSet k x).card := by
  rw [splitPrimeSquarefreeOmegaCount]

/-- The finite set of split-prime squarefree integers `n ∈ [max 1 x₁, x₂]` with `ω(n) = k`. -/
noncomputable def splitPrimeSquarefreeOmegaIntervalSet (k : ℕ) (x₁ x₂ : ℝ) : Finset ℕ :=
  (splitPrimeSquarefreeOmegaSet k x₂).filter fun n ↦ x₁ ≤ (n : ℝ)

/-- Membership criterion for
`PaperLib.AnalyticNumberTheory.splitPrimeSquarefreeOmegaIntervalSet`. -/
@[simp, grind =]
theorem mem_splitPrimeSquarefreeOmegaIntervalSet {k : ℕ} {x₁ x₂ : ℝ} {n : ℕ} :
    n ∈ splitPrimeSquarefreeOmegaIntervalSet k x₁ x₂ ↔
      n ∈ splitPrimeSquarefreeOmegaSet k x₂ ∧ x₁ ≤ (n : ℝ) := by
  simp only [splitPrimeSquarefreeOmegaIntervalSet, Finset.mem_filter]

/-- The count `# {1 ≤ n ≤ x₂ : x₁ ≤ n ∧ IsSplitPrimeSquarefree n ∧ ω(n) = k}`. -/
noncomputable def splitPrimeSquarefreeOmegaIntervalCount (k : ℕ) (x₁ x₂ : ℝ) : ℕ :=
  (splitPrimeSquarefreeOmegaIntervalSet k x₁ x₂).card

/-- Definitional unfolding of
`PaperLib.AnalyticNumberTheory.splitPrimeSquarefreeOmegaIntervalCount`. -/
theorem splitPrimeSquarefreeOmegaIntervalCount_def (k : ℕ) (x₁ x₂ : ℝ) :
    splitPrimeSquarefreeOmegaIntervalCount k x₁ x₂ =
      (splitPrimeSquarefreeOmegaIntervalSet k x₁ x₂).card := by
  rw [splitPrimeSquarefreeOmegaIntervalCount]

/-- Local Euler factor `(1 + z / p) * (1 - p⁻¹) ^ z` at a split prime `p ≡ 1 (mod 4)`. -/
noncomputable def splitPrimeEulerFactor (z : ℝ) (p : ℕ) : ℝ :=
  (1 + z / (p : ℝ)) * (1 - (p : ℝ)⁻¹) ^ z

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.splitPrimeEulerFactor`. -/
theorem splitPrimeEulerFactor_def (z : ℝ) (p : ℕ) :
    splitPrimeEulerFactor z p = (1 + z / (p : ℝ)) * (1 - (p : ℝ)⁻¹) ^ z := by
  rw [splitPrimeEulerFactor]

/-- The split-prime Sathe–Selberg leading profile `G_A(r)` evaluated at `r = (k-1)/(½ log₂ x)`. -/
noncomputable def splitPrimeSelbergProfile (r : ℝ) : ℝ :=
  (2 * Real.Gamma (r / 2 + 1))⁻¹ * (Real.pi / 8) ^ (r / 2) *
    (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1}, splitPrimeEulerFactor r p.1) *
    (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3}, (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (r / 2))

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.splitPrimeSelbergProfile`. -/
theorem splitPrimeSelbergProfile_def (r : ℝ) :
    splitPrimeSelbergProfile r =
      (2 * Real.Gamma (r / 2 + 1))⁻¹ * (Real.pi / 8) ^ (r / 2) *
        (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1}, splitPrimeEulerFactor r p.1) *
        (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3}, (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (r / 2)) := by
  rw [splitPrimeSelbergProfile]

/-! ### 2. Convergence, Continuity, Positivity, and Concrete Witnesses -/

private lemma abs_log_one_add_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have h1 : 0 < 1 + x := by linarith
  have hle : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos h1]
  have hinv : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hinv
  have hge : x - x ^ 2 ≤ Real.log (1 + x) := by
    have hdiff : x - x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
      have h1_ge : (1 : ℝ) ≤ 1 + x := by linarith
      have hsq : x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (sq_nonneg x) h1_ge
      have hid : 1 - (1 + x)⁻¹ = x - x ^ 2 / (1 + x) := by field_simp [h1.ne']; ring
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_log_one_sub_add_le {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |Real.log (1 - u) + u| ≤ 2 * u ^ 2 := by
  have h1 : 0 < 1 - u := by linarith
  have hle : Real.log (1 - u) ≤ -u := by linarith [Real.log_le_sub_one_of_pos h1]
  have hinv : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hinv
  have hge : -u - 2 * u ^ 2 ≤ Real.log (1 - u) := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - u := by linarith
    have hsq : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ h1]; nlinarith [sq_nonneg u]
    have hid : (1 - u)⁻¹ - 1 = u + u ^ 2 / (1 - u) := by field_simp [h1.ne']; ring
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma splitPrimeEulerFactor_pos {r : ℝ} (hr : 0 ≤ r) {p : ℕ} (hp : 2 ≤ p) :
    0 < splitPrimeEulerFactor r p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) hp
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) hp
  have h1 : 0 < 1 + r / (p : ℝ) := by positivity
  have h2 : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp_gt1)
  exact mul_pos h1 (Real.rpow_pos_of_pos h2 r)

private lemma abs_log_splitPrimeEulerFactor_le {r : ℝ} (hr : 0 ≤ r) {p : ℕ} (hp : 3 ≤ p) :
    |Real.log (splitPrimeEulerFactor r p)| ≤ (r ^ 2 + 2 * r) * ((p : ℝ) ^ 2)⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) hp
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : 0 < 1 + r / (p : ℝ) := by positivity
  have h2 : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  rw [splitPrimeEulerFactor_def, Real.log_mul h1.ne' (Real.rpow_pos_of_pos h2 r).ne',
    Real.log_rpow h2]
  have ha := abs_log_one_add_sub_le (div_nonneg hr hp_pos.le)
  have hb := abs_log_one_sub_add_le (inv_nonneg.mpr hp_pos.le)
    (inv_le_of_inv_le₀ (by norm_num) (by linarith))
  have hid : Real.log (1 + r / (p : ℝ)) + r * Real.log (1 - (p : ℝ)⁻¹) =
      (Real.log (1 + r / (p : ℝ)) - r / (p : ℝ)) + r * (Real.log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹) := by
    ring
  rw [hid]
  calc |(Real.log (1 + r / (p : ℝ)) - r / (p : ℝ)) +
          r * (Real.log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹)|
      ≤ |Real.log (1 + r / (p : ℝ)) - r / (p : ℝ)| +
          |r * (Real.log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹)| := abs_add_le _ _
    _ = |Real.log (1 + r / (p : ℝ)) - r / (p : ℝ)| +
          r * |Real.log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹| := by rw [abs_mul, abs_of_nonneg hr]
    _ ≤ (r / (p : ℝ)) ^ 2 + r * (2 * ((p : ℝ)⁻¹) ^ 2) := by gcongr
    _ = (r ^ 2 + 2 * r) * ((p : ℝ) ^ 2)⁻¹ := by ring

private lemma abs_log_nonResidueFactor_le {r : ℝ} (hr : 0 ≤ r) {p : ℕ} (hp : 3 ≤ p) :
    |Real.log ((1 - ((p : ℝ) ^ 2)⁻¹) ^ (r / 2))| ≤ r * ((p : ℝ) ^ 2)⁻¹ := by
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hu0 : 0 ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
  have hu1 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by nlinarith)
  have hpos : 0 < 1 - ((p : ℝ) ^ 2)⁻¹ := by linarith
  rw [Real.log_rpow hpos]
  have hb := abs_log_one_sub_add_le hu0 hu1
  have hlog_np : Real.log (1 - ((p : ℝ) ^ 2)⁻¹) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  have hle : |Real.log (1 - ((p : ℝ) ^ 2)⁻¹)| ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
    rw [abs_le] at hb ⊢
    constructor
    · have h2 : 2 * (((p : ℝ) ^ 2)⁻¹) ^ 2 ≤ ((p : ℝ) ^ 2)⁻¹ := by
        have h1 : 2 * ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by linarith
        nlinarith [sq_nonneg ((p : ℝ) ^ 2)⁻¹]
      linarith [hb.1]
    · linarith
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r / 2)]
  calc r / 2 * |Real.log (1 - ((p : ℝ) ^ 2)⁻¹)| ≤ r / 2 * (2 * ((p : ℝ) ^ 2)⁻¹) := by gcongr
    _ = r * ((p : ℝ) ^ 2)⁻¹ := by ring

private lemma summable_log_splitPrimeEulerFactor {r : ℝ} (hr : 0 ≤ r) :
    Summable fun p : {p : ℕ // p.Prime ∧ p % 4 = 1} ↦
      Real.log (splitPrimeEulerFactor r p.1) := by
  have hsum_nat : Summable fun n : ℕ ↦ (r ^ 2 + 2 * r) * ((n : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _
  have hsum_sub : Summable fun p : {p : ℕ // p.Prime ∧ p % 4 = 1} ↦
      (r ^ 2 + 2 * r) * ((p.1 : ℝ) ^ 2)⁻¹ :=
    hsum_nat.comp_injective Subtype.val_injective
  refine Summable.of_norm_bounded hsum_sub fun p ↦ ?_
  have hp3 : 3 ≤ p.1 := by
    have := p.2.1.two_le; have := p.2.2; omega
  simpa [Real.norm_eq_abs] using abs_log_splitPrimeEulerFactor_le hr hp3

private lemma summable_log_nonResidueFactor {r : ℝ} (hr : 0 ≤ r) :
    Summable fun p : {p : ℕ // p.Prime ∧ p % 4 = 3} ↦
      Real.log ((1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (r / 2)) := by
  have hsum_nat : Summable fun n : ℕ ↦ r * ((n : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _
  have hsum_sub : Summable fun p : {p : ℕ // p.Prime ∧ p % 4 = 3} ↦
      r * ((p.1 : ℝ) ^ 2)⁻¹ :=
    hsum_nat.comp_injective Subtype.val_injective
  refine Summable.of_norm_bounded hsum_sub fun p ↦ ?_
  have hp3 : 3 ≤ p.1 := by
    have := p.2.1.two_le; have := p.2.2; omega
  simpa [Real.norm_eq_abs] using abs_log_nonResidueFactor_le hr hp3

/-- Absolute convergence of the split-prime Euler product `∏'_{p ≡ 1 (4)} E_A(r, p)` for `r ≥ 0`. -/
theorem multipliable_splitPrimeEulerFactor {r : ℝ} (hr : 0 ≤ r) :
    Multipliable fun p : {p : ℕ // p.Prime ∧ p % 4 = 1} ↦ splitPrimeEulerFactor r p.1 :=
  Real.multipliable_of_summable_log
    (fun p ↦ splitPrimeEulerFactor_pos hr p.2.1.two_le)
    (summable_log_splitPrimeEulerFactor hr)

/-- Absolute convergence of the companion non-residue Euler product over `p ≡ 3 (mod 4)`. -/
theorem multipliable_splitPrimeNonResidueFactor {r : ℝ} (hr : 0 ≤ r) :
    Multipliable fun p : {p : ℕ // p.Prime ∧ p % 4 = 3} ↦
      (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (r / 2) :=
  Real.multipliable_of_summable_log
    (fun p ↦ Real.rpow_pos_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by
      have := p.2.1.two_le; exact_mod_cast (by nlinarith : 1 < p.1 ^ 2)))) _)
    (summable_log_nonResidueFactor hr)

/-- Positivity of `PaperLib.AnalyticNumberTheory.splitPrimeSelbergProfile r` for every `r ≥ 0`. -/
theorem splitPrimeSelbergProfile_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < splitPrimeSelbergProfile r := by
  rw [splitPrimeSelbergProfile_def]
  have hgam : 0 < (2 * Real.Gamma (r / 2 + 1))⁻¹ :=
    inv_pos.mpr (mul_pos zero_lt_two (Real.Gamma_pos_of_pos (by linarith)))
  have hpi : 0 < (Real.pi / 8) ^ (r / 2) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos (by norm_num)) _
  have hprod1 : 0 < ∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1}, splitPrimeEulerFactor r p.1 := by
    have h1 := (Real.hasProd_of_hasSum_log
      (fun p : {p : ℕ // p.Prime ∧ p % 4 = 1} ↦ splitPrimeEulerFactor_pos hr p.2.1.two_le)
      (summable_log_splitPrimeEulerFactor hr).hasSum).tprod_eq
    rw [h1]; exact Real.exp_pos _
  have hprod2 : 0 < ∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3},
      (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (r / 2) := by
    have h2 := (Real.hasProd_of_hasSum_log
      (fun p : {p : ℕ // p.Prime ∧ p % 4 = 3} ↦
        Real.rpow_pos_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by
          have := p.2.1.two_le; exact_mod_cast (by nlinarith : 1 < p.1 ^ 2)))) _)
      (summable_log_nonResidueFactor hr).hasSum).tprod_eq
    rw [h2]; exact Real.exp_pos _
  exact mul_pos (mul_pos (mul_pos hgam hpi) hprod1) hprod2

/-- Exact normalization `splitPrimeSelbergProfile 0 = 1 / 2`, matching
`π(x; 4, 1) ~ ½ x / log x`. -/
@[simp]
theorem splitPrimeSelbergProfile_zero : splitPrimeSelbergProfile 0 = 1 / 2 := by
  rw [splitPrimeSelbergProfile_def]
  simp [splitPrimeEulerFactor_def]

/-- Continuity of `PaperLib.AnalyticNumberTheory.splitPrimeSelbergProfile` on `[0, R]` for any
`R ≥ 0`. -/
theorem continuousOn_splitPrimeSelbergProfile (R : ℝ) :
    ContinuousOn splitPrimeSelbergProfile (Set.Icc 0 R) := by
  have hgam : ContinuousOn (fun r : ℝ ↦ (2 * Real.Gamma (r / 2 + 1))⁻¹) (Set.Icc 0 R) := by
    intro r hr
    have hdiff : DifferentiableAt ℝ Real.Gamma (r / 2 + 1) :=
      Real.differentiableAt_Gamma fun m h ↦ by
        linarith [hr.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hsub : ContinuousAt (fun x : ℝ ↦ x / 2 + 1) r :=
      (continuousAt_id.div_const 2).add continuousAt_const
    have hcomp : ContinuousAt (fun x : ℝ ↦ Real.Gamma (x / 2 + 1)) r :=
      ContinuousAt.comp (g := Real.Gamma) (f := fun x : ℝ ↦ x / 2 + 1)
        hdiff.continuousAt hsub
    have hcont : ContinuousAt (fun x : ℝ ↦ 2 * Real.Gamma (x / 2 + 1)) r :=
      continuousAt_const.mul hcomp
    exact (hcont.inv₀ (mul_ne_zero two_ne_zero
      (Real.Gamma_pos_of_pos (by linarith [hr.1])).ne')).continuousWithinAt
  have hpi : ContinuousOn (fun r : ℝ ↦ (Real.pi / 8) ^ (r / 2)) (Set.Icc 0 R) :=
    (Continuous.rpow continuous_const (continuous_id.div_const 2)
      (fun _ ↦ Or.inl (div_pos Real.pi_pos (by norm_num)).ne')).continuousOn
  have heq1 : ∀ r ∈ Set.Icc (0 : ℝ) R,
      (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1}, splitPrimeEulerFactor r p.1) =
        Real.exp (∑' p : {p : ℕ // p.Prime ∧ p % 4 = 1},
          Real.log (splitPrimeEulerFactor r p.1)) := fun r hr ↦
    (Real.hasProd_of_hasSum_log
      (fun p ↦ splitPrimeEulerFactor_pos hr.1 p.2.1.two_le)
      (summable_log_splitPrimeEulerFactor hr.1).hasSum).tprod_eq
  have heq2 : ∀ r ∈ Set.Icc (0 : ℝ) R,
      (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3}, (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (r / 2)) =
        Real.exp (∑' p : {p : ℕ // p.Prime ∧ p % 4 = 3},
          Real.log ((1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (r / 2))) := fun r hr ↦
    (Real.hasProd_of_hasSum_log
      (fun p ↦ Real.rpow_pos_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by
        have := p.2.1.two_le; exact_mod_cast (by nlinarith : 1 < p.1 ^ 2)))) _)
      (summable_log_nonResidueFactor hr.1).hasSum).tprod_eq
  have hcont_tsum1 : ContinuousOn (fun r : ℝ ↦
      ∑' p : {p : ℕ // p.Prime ∧ p % 4 = 1}, Real.log (splitPrimeEulerFactor r p.1))
      (Set.Icc 0 R) := by
    refine continuousOn_tsum (u := fun p : {p : ℕ // p.Prime ∧ p % 4 = 1} ↦
        (max R 0 ^ 2 + 2 * max R 0) * ((p.1 : ℝ) ^ 2)⁻¹) ?_ ?_ ?_
    · intro p r hr
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.1.pos
      have hp_gt1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.1.one_lt
      have h2 : 0 < 1 - (p.1 : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp_gt1)
      have hlog_eq : ∀ x ∈ Set.Icc (0 : ℝ) R,
          Real.log (splitPrimeEulerFactor x p.1) =
            Real.log (1 + x / (p.1 : ℝ)) + x * Real.log (1 - (p.1 : ℝ)⁻¹) := fun x hx ↦ by
        rw [splitPrimeEulerFactor_def, Real.log_mul (by have := hx.1; positivity)
          (Real.rpow_pos_of_pos h2 _).ne', Real.log_rpow h2]
      refine ContinuousOn.congr (f := fun x ↦
          Real.log (1 + x / (p.1 : ℝ)) + x * Real.log (1 - (p.1 : ℝ)⁻¹)) ?_ hlog_eq r hr
      refine (ContinuousOn.log ?_ fun x hx ↦ by have := hx.1; positivity).add
        (continuousOn_id.mul continuousOn_const)
      exact continuousOn_const.add (continuousOn_id.div_const _)
    · exact ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _).comp_injective
        Subtype.val_injective
    · intro p r hr
      have hp3 : 3 ≤ p.1 := by have := p.2.1.two_le; have := p.2.2; omega
      have hle := abs_log_splitPrimeEulerFactor_le hr.1 hp3
      have hr_le : r ≤ max R 0 := hr.2.trans (le_max_left R 0)
      have hcoeff : r ^ 2 + 2 * r ≤ max R 0 ^ 2 + 2 * max R 0 := by
        have := hr.1; gcongr
      simpa [Real.norm_eq_abs] using hle.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
  have hcont_tsum2 : ContinuousOn (fun r : ℝ ↦
      ∑' p : {p : ℕ // p.Prime ∧ p % 4 = 3}, Real.log ((1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (r / 2)))
      (Set.Icc 0 R) := by
    refine continuousOn_tsum (u := fun p : {p : ℕ // p.Prime ∧ p % 4 = 3} ↦
        max R 0 * ((p.1 : ℝ) ^ 2)⁻¹) ?_ ?_ ?_
    · intro p r hr
      have hp_gt1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.1.one_lt
      have hpos : 0 < 1 - ((p.1 : ℝ) ^ 2)⁻¹ :=
        sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith))
      refine ContinuousOn.congr (f := fun x ↦ (x / 2) * Real.log (1 - ((p.1 : ℝ) ^ 2)⁻¹))
        ((continuousOn_id.div_const 2).mul continuousOn_const)
        (fun x _ ↦ Real.log_rpow hpos (x / 2)) r hr
    · exact ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _).comp_injective
        Subtype.val_injective
    · intro p r hr
      have hp3 : 3 ≤ p.1 := by have := p.2.1.two_le; have := p.2.2; omega
      have hle := abs_log_nonResidueFactor_le hr.1 hp3
      simpa [Real.norm_eq_abs] using
        hle.trans (mul_le_mul_of_nonneg_right (hr.2.trans (le_max_left R 0)) (by positivity))
  have hcont_p1 : ContinuousOn
      (fun r ↦ ∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1}, splitPrimeEulerFactor r p.1)
      (Set.Icc 0 R) :=
    (Real.continuous_exp.comp_continuousOn hcont_tsum1).congr fun r hr ↦ heq1 r hr
  have hcont_p2 : ContinuousOn
      (fun r ↦ ∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3}, (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (r / 2))
      (Set.Icc 0 R) :=
    (Real.continuous_exp.comp_continuousOn hcont_tsum2).congr fun r hr ↦ heq2 r hr
  exact (((hgam.mul hpi).mul hcont_p1).mul hcont_p2).congr fun _ _ ↦ splitPrimeSelbergProfile_def _

/-- Uniform positive lower and upper bounds for
`PaperLib.AnalyticNumberTheory.splitPrimeSelbergProfile` on any compact interval `[0, R]`
(`0 ≤ R`). -/
theorem exists_bounds_splitPrimeSelbergProfile {R : ℝ} (hR : 0 ≤ R) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧
      ∀ r ∈ Set.Icc 0 R, c_lo ≤ splitPrimeSelbergProfile r ∧ splitPrimeSelbergProfile r ≤ c_hi := by
  have hne : (Set.Icc (0 : ℝ) R).Nonempty := ⟨0, ⟨le_rfl, hR⟩⟩
  obtain ⟨r_min, hr_min_mem, hr_min⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuousOn_splitPrimeSelbergProfile R)
  obtain ⟨r_max, _, hr_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuousOn_splitPrimeSelbergProfile R)
  refine ⟨splitPrimeSelbergProfile r_min, splitPrimeSelbergProfile r_max,
    splitPrimeSelbergProfile_pos hr_min_mem.1, hr_max hr_min_mem, fun r hr ↦
      ⟨hr_min hr, hr_max hr⟩⟩

/-- Concrete witness: `splitPrimeSquarefreeOmegaCount 1 10 = 1` (unique element `5`). -/
theorem splitPrimeSquarefreeOmegaCount_one_ten : splitPrimeSquarefreeOmegaCount 1 10 = 1 := by
  have hset : splitPrimeSquarefreeOmegaSet 1 10 = {5} := by
    ext n
    rw [mem_splitPrimeSquarefreeOmegaSet, Finset.mem_singleton]
    have hfl : ⌊(10 : ℝ)⌋₊ = 10 := Nat.floor_natCast 10
    rw [hfl]
    constructor
    · rintro ⟨hn1, hn10, hsp, hω⟩
      interval_cases n
      · rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
          Nat.primeFactors_one, Finset.card_empty] at hω
        omega
      · exact absurd (hsp.mod_four (by decide) dvd_rfl) (by decide)
      · exact absurd (hsp.mod_four (by decide) dvd_rfl) (by decide)
      · exact absurd ((Nat.squarefree_iff_prime_squarefree.mp hsp.squarefree) 2 (by decide)
          (by decide)) (by decide)
      · rfl
      · exact absurd (hsp.mod_four (by decide : Nat.Prime 2) (by decide)) (by decide)
      · exact absurd (hsp.mod_four (by decide) dvd_rfl) (by decide)
      · exact absurd ((Nat.squarefree_iff_prime_squarefree.mp hsp.squarefree) 2 (by decide)
          (by decide)) (by decide)
      · exact absurd ((Nat.squarefree_iff_prime_squarefree.mp hsp.squarefree) 3 (by decide)
          (by decide)) (by decide)
      · exact absurd (hsp.mod_four (by decide : Nat.Prime 2) (by decide)) (by decide)
    · rintro rfl
      refine ⟨by decide, by decide, ?_, ?_⟩
      · refine (isSplitPrimeSquarefree_iff 5).mpr
          ⟨by decide, (by decide : Nat.Prime 5).squarefree, fun p hp hd ↦ ?_⟩
        have hle : p ≤ 5 := Nat.le_of_dvd (by decide) hd
        interval_cases p <;> first | contradiction | rfl
      · rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
          (by decide : Nat.Prime 5).primeFactors, Finset.card_singleton]
  rw [splitPrimeSquarefreeOmegaCount_def, hset, Finset.card_singleton]

/-- Concrete witness: `splitPrimeSquarefreeOmegaCount 2 70 = 1` (unique element `65 = 5 * 13`). -/
theorem splitPrimeSquarefreeOmegaCount_two_70 : splitPrimeSquarefreeOmegaCount 2 70 = 1 := by
  have hset : splitPrimeSquarefreeOmegaSet 2 70 = {65} := by
    ext n
    rw [mem_splitPrimeSquarefreeOmegaSet, Finset.mem_singleton]
    have hfl : ⌊(70 : ℝ)⌋₊ = 70 := Nat.floor_natCast 70
    rw [hfl]
    constructor
    · rintro ⟨hn1, hn70, hsp, hω⟩
      rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hω
      rcases Finset.card_eq_two.mp hω with ⟨a, b, hab, hset'⟩
      have hn_eq : n = a * b := by
        rw [← Nat.prod_primeFactors_of_squarefree hsp.squarefree, hset', Finset.prod_pair hab]
      let p := min a b
      let q := max a b
      have hpq : p < q := by dsimp only [p, q]; omega
      have hnpq : n = p * q := by
        dsimp only [p, q]
        rcases le_total a b with h | h
        · rwa [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, mul_comm, hn_eq]
      have hp_mem : p ∈ n.primeFactors := by
        rw [hset']; rcases min_choice a b with h | h <;> simp [p, h]
      have hq_mem : q ∈ n.primeFactors := by
        rw [hset']; rcases max_choice a b with h | h <;> simp [q, h]
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hp4 : p % 4 = 1 := hsp.mod_four hp_pr (Nat.dvd_of_mem_primeFactors hp_mem)
      have hq4 : q % 4 = 1 := hsp.mod_four hq_pr (Nat.dvd_of_mem_primeFactors hq_mem)
      have hp5 : 5 ≤ p := by
        by_contra hlt
        have hp_lt : p ≤ 4 := by omega
        interval_cases p <;> contradiction
      have hp8 : p ≤ 8 := by nlinarith
      have hp_eq : p = 5 := by interval_cases p <;> first | rfl | contradiction
      have hq14 : q ≤ 14 := by nlinarith
      have hq6 : 6 ≤ q := by omega
      have hq_eq : q = 13 := by interval_cases q <;> first | rfl | contradiction
      rw [hnpq, hp_eq, hq_eq]
    · rintro rfl
      refine ⟨by decide, by decide, isSplitPrimeSquarefree_65, ?_⟩
      rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
      have hpf : (65 : ℕ).primeFactors = {5, 13} := by
        have h1 : (5 * 13 : ℕ).primeFactors = (5 : ℕ).primeFactors ∪ (13 : ℕ).primeFactors :=
          Nat.primeFactors_mul (by decide) (by decide)
        rw [show (65 : ℕ) = 5 * 13 by decide, h1, (by decide : Nat.Prime 5).primeFactors,
          (by decide : Nat.Prime 13).primeFactors]
        rfl
      rw [hpf, Finset.card_pair (by decide)]
  rw [splitPrimeSquarefreeOmegaCount_def, hset, Finset.card_singleton]

/-! ### 3. Sathe–Selberg Theorem for Split-Prime Squarefree Numbers -/

private lemma hasProd_ofReal_tprod {ι : Type*} {f : ι → ℝ} (hf : Multipliable f) :
    ((∏' i : ι, f i : ℝ) : ℂ) = ∏' i : ι, ((f i : ℝ) : ℂ) := by
  have hp : HasProd (fun i : ι ↦ ((f i : ℝ) : ℂ)) ((∏' i : ι, f i : ℝ) : ℂ) := by
    change Tendsto (fun s : Finset ι ↦ ∏ i ∈ s, ((f i : ℝ) : ℂ)) atTop
      (𝓝 ((∏' i : ι, f i : ℝ) : ℂ))
    have ht : Tendsto (fun s : Finset ι ↦ ((∏ i ∈ s, f i : ℝ) : ℂ)) atTop
        (𝓝 ((∏' i : ι, f i : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hf.hasProd
    simpa [Complex.ofReal_prod] using ht
  exact hp.tprod_eq.symm

private lemma splitPrimeSelbergProfileComplex_ofReal_eq {r : ℝ} (hr : 0 ≤ r) :
    splitPrimeSelbergProfileComplex (r : ℂ) = (splitPrimeSelbergProfile r : ℂ) := by
  rw [splitPrimeSelbergProfileComplex_def, splitPrimeSelbergProfile_def]
  have hgam : (2 * Complex.Gamma ((r : ℂ) / 2 + 1))⁻¹ =
      ((2 * Real.Gamma (r / 2 + 1))⁻¹ : ℝ) := by
    have harg : (r : ℂ) / 2 + 1 = ((r / 2 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.Gamma_ofReal]
    push_cast; rfl
  have hpi : ((Real.pi / 8 : ℝ) : ℂ) ^ ((r : ℂ) / 2) = (((Real.pi / 8) ^ (r / 2) : ℝ) : ℂ) := by
    have harg : (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.ofReal_cpow (div_pos Real.pi_pos (by norm_num)).le]
  have hp1 :
      (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1},
        (1 + (r : ℂ) / (p : ℂ)) * Complex.exp ((r : ℂ) * Complex.log (1 - (p : ℂ)⁻¹))) =
      ((∏' p : {p : ℕ // p.Prime ∧ p % 4 = 1}, splitPrimeEulerFactor r p.1 : ℝ) : ℂ) := by
    rw [hasProd_ofReal_tprod (multipliable_splitPrimeEulerFactor hr)]
    refine tprod_congr fun p ↦ ?_
    have hp_gt1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.1.one_lt
    have hpos : 0 < 1 - (p.1 : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp_gt1)
    have hpow : Complex.exp ((r : ℂ) * Complex.log (1 - (p : ℂ)⁻¹)) =
        (((1 - (p.1 : ℝ)⁻¹) ^ r : ℝ) : ℂ) := by
      have harg : (1 : ℂ) - (p : ℂ)⁻¹ = ((1 - (p.1 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.ofReal_cpow hpos.le, Complex.cpow_def_of_ne_zero
        (Complex.ofReal_ne_zero.mpr hpos.ne'), ← harg, mul_comm]
    rw [hpow, splitPrimeEulerFactor_def]
    push_cast; rfl
  have hp3 :
      (∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3},
        Complex.exp (((r : ℂ) / 2) * Complex.log (1 - ((p.1 : ℂ) ^ 2)⁻¹))) =
      ((∏' p : {p : ℕ // p.Prime ∧ p % 4 = 3}, (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (r / 2) : ℝ) : ℂ) := by
    rw [hasProd_ofReal_tprod (multipliable_splitPrimeNonResidueFactor hr)]
    refine tprod_congr fun p ↦ ?_
    have hp_gt1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.1.one_lt
    have hsq_gt1 : (1 : ℝ) < (p.1 : ℝ) ^ 2 := by nlinarith
    have hpos : 0 < 1 - ((p.1 : ℝ) ^ 2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hsq_gt1)
    have hpow : Complex.exp (((r : ℂ) / 2) * Complex.log (1 - ((p.1 : ℂ) ^ 2)⁻¹)) =
        (((1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (r / 2) : ℝ) : ℂ) := by
      have hre : (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) := by push_cast; ring
      have harg : (1 : ℂ) - ((p.1 : ℂ) ^ 2)⁻¹ = ((1 - ((p.1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hre, Complex.ofReal_cpow hpos.le, Complex.cpow_def_of_ne_zero
        (Complex.ofReal_ne_zero.mpr hpos.ne'), ← harg, mul_comm]
    exact hpow
  rw [hgam, hpi, hp1, hp3]
  push_cast; rfl

/-- **Uniform Sathe–Selberg asymptotic for split-prime squarefree numbers** (Sathe 1954,
J. Indian Math. Soc. 18, 27–42; Selberg 1954, J. Indian Math. Soc. 18, 83–87; Tenenbaum 2015,
Introduction to Analytic and Probabilistic Number Theory, Amer. Math. Soc., Ch. II.6, Thm. 6.5).
For `R > 0`, uniformly for `x ≥ x₀` and `1 ≤ k ≤ R * (½ log₂ x)`, `N_A(x, k) / ((x / log x) *
(½ log₂ x)^(k-1) / (k-1)!) = G_A((k-1) / (½ log₂ x)) + O_R(1 / log₂ x)`. -/
theorem splitPrime_satheSelberg_asymptotic (R : ℝ) (hR : 0 < R) :
    ∃ C > 0, ∃ x₀ ≥ Real.exp (Real.exp 1) + 1,
      ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, 1 ≤ k →
        (k : ℝ) ≤ R * ((1 / 2 : ℝ) * Real.log (Real.log x)) →
          |(splitPrimeSquarefreeOmegaCount k x : ℝ) /
              (x / Real.log x * ((1 / 2 : ℝ) * Real.log (Real.log x)) ^ (k - 1) /
                ((k - 1).factorial : ℝ)) -
            splitPrimeSelbergProfile
              (((k : ℝ) - 1) / ((1 / 2 : ℝ) * Real.log (Real.log x)))| ≤
            C / Real.log (Real.log x) := by
  classical
  obtain ⟨C₁, hC₁, x₁, hx₁, h₁⟩ := splitPrime_satheSelberg_one
  obtain ⟨C₂, hC₂, x₂, hx₂, h₂⟩ := splitPrime_satheSelberg_two_le R hR
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), max x₁ x₂,
    le_trans hx₁ (le_max_left _ _), fun x hx k hk hkR ↦ ?_⟩
  have hlog2_pos : 0 < Real.log (Real.log x) := by
    have hgt : Real.exp (Real.exp 1) < x :=
      lt_of_lt_of_le (by linarith) (le_trans (le_trans hx₁ (le_max_left _ _)) hx)
    have hlog1 : Real.exp 1 < Real.log x := (Real.lt_log_iff_exp_lt (by
      exact lt_trans (Real.exp_pos _) hgt)).mpr hgt
    have hlog2 : 1 < Real.log (Real.log x) := (Real.lt_log_iff_exp_lt (by
      exact lt_trans (Real.exp_pos 1) hlog1)).mpr hlog1
    linarith
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h1 := h₁ x (le_trans (le_max_left _ _) hx)
    rw [splitPrimeSquarefreeOmegaCount_def, splitPrimeSquarefreeOmegaSet_def]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      sub_self, zero_div, splitPrimeSelbergProfile_zero]
    convert h1.trans (div_le_div_of_nonneg_right (le_max_left C₁ C₂) hlog2_pos.le) using 2
  · have hr_nn : 0 ≤ ((k : ℝ) - 1) / ((1 / 2 : ℝ) * Real.log (Real.log x)) := by
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      exact div_nonneg (by linarith) (by linarith)
    have h2 := h₂ x (le_trans (le_max_right _ _) hx) k hk2 hkR
    rw [splitPrimeSquarefreeOmegaCount_def, splitPrimeSquarefreeOmegaSet_def]
    have hprof : (splitPrimeSelbergProfileComplex
        ((((k : ℝ) : ℂ) - 1) / (((1 / 2 : ℝ) : ℂ) * (Real.log (Real.log x) : ℂ)))).re =
        splitPrimeSelbergProfile (((k : ℝ) - 1) / ((1 / 2 : ℝ) * Real.log (Real.log x))) := by
      let r : ℝ := ((k : ℝ) - 1) / ((1 / 2 : ℝ) * Real.log (Real.log x))
      have harg : ((((k : ℝ) : ℂ) - 1) / (((1 / 2 : ℝ) : ℂ) * (Real.log (Real.log x) : ℂ))) =
          (r : ℂ) := by
        dsimp only [r]; push_cast; rfl
      rw [harg, splitPrimeSelbergProfileComplex_ofReal_eq hr_nn, Complex.ofReal_re]
    rw [← hprof]
    convert h2.trans (div_le_div_of_nonneg_right (le_max_right C₁ C₂) hlog2_pos.le) using 2

/-! ### 4. Stirling Asymptotic and Interval Corollary -/

private lemma factorial_le_stirling_upper {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
  have hant : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
    simpa [Nat.sub_add_cancel hm] using h
  rw [Stirling.stirlingSeq_one] at hant
  have hlog_eq := Stirling.log_stirlingSeq_formula m
  have hseq_pos : 0 < Stirling.stirlingSeq m := by
    simpa [Nat.sub_add_cancel hm] using Stirling.stirlingSeq'_pos (m - 1)
  have h2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hbase_pos : 0 < ((m : ℝ) / Real.exp 1) ^ m := by positivity
  have hseq_eq : Stirling.stirlingSeq m =
      (m.factorial : ℝ) / (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
    rw [← Real.exp_log hseq_pos, hlog_eq, Real.exp_sub, Real.exp_sub,
      Real.exp_log (by exact_mod_cast Nat.factorial_pos m),
      show (1 / 2 : ℝ) * Real.log (2 * (m : ℝ)) = Real.log (Real.sqrt (2 * (m : ℝ))) by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity), mul_comm],
      Real.exp_log h2m_pos,
      show (m : ℝ) * Real.log ((m : ℝ) / Real.exp 1) =
        Real.log (((m : ℝ) / Real.exp 1) ^ m) by
        rw [← Real.log_pow],
      Real.exp_log hbase_pos, div_div]
  rw [hseq_eq, div_le_iff₀ (mul_pos h2m_pos hbase_pos)] at hant
  have hsqrt2 : Real.sqrt (2 * (m : ℝ)) / Real.sqrt 2 = Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_mul zero_le_two, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
  calc (m.factorial : ℝ) ≤ Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * (m : ℝ)) *
        ((m : ℝ) / Real.exp 1) ^ m) := hant
    _ = Real.exp 1 * (Real.sqrt (2 * (m : ℝ)) / Real.sqrt 2) * ((m : ℝ) / Real.exp 1) ^ m := by
        ring
    _ = Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by rw [hsqrt2]

private lemma one_sub_div_rpow_neg_bounds {θ L : ℝ} (hθ₁ : 1 ≤ θ) (hθ₂ : θ < 2) (hL : 8 ≤ L)
    {m : ℕ} (hm_eq : (m : ℝ) = L - θ) :
    Real.exp (1 / 2) ≤ (1 - θ / L) ^ (-(m : ℝ)) ∧
      (1 - θ / L) ^ (-(m : ℝ)) ≤ Real.exp 3 := by
  have hL_pos : 0 < L := by linarith only [hL]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_eq, hL, hθ₂]
  have hm_le_L : (m : ℝ) ≤ L := by linarith only [hm_eq, hθ₁]
  have hu0 : 0 ≤ θ / L := div_nonneg (by linarith only [hθ₁]) hL_pos.le
  have hu_le : θ / L ≤ 1 / 4 := (div_le_iff₀ hL_pos).mpr (by linarith only [hθ₂, hL])
  have h1sub_pos : 0 < 1 - θ / L := by linarith only [hu_le]
  rw [Real.rpow_def_of_pos h1sub_pos]
  have hlog_u := abs_log_one_sub_add_le hu0 (by linarith only [hu_le])
  rw [abs_le] at hlog_u
  have hlog_le : Real.log (1 - θ / L) ≤ -(θ / L) := by
    linarith only [Real.log_le_sub_one_of_pos h1sub_pos]
  have hθ_sq4 : θ ^ 2 ≤ 4 := by nlinarith only [hθ₁, hθ₂]
  have hlo_exp : 1 / 2 ≤ Real.log (1 - θ / L) * -(m : ℝ) := by
    have h1 : (m : ℝ) * (θ / L) ≤ Real.log (1 - θ / L) * -(m : ℝ) := by
      nlinarith only [hm_pos, hlog_le]
    have hmu : (m : ℝ) * (θ / L) = θ - θ ^ 2 / L := by
      rw [hm_eq]; field_simp [hL_pos.ne']
    have hth_sq : θ ^ 2 / L ≤ 1 / 2 :=
      (div_le_iff₀ hL_pos).mpr (by linarith only [hθ_sq4, hL])
    linarith only [h1, hmu, hth_sq, hθ₁]
  have hhi_exp : Real.log (1 - θ / L) * -(m : ℝ) ≤ 3 := by
    have h1 : Real.log (1 - θ / L) * -(m : ℝ) ≤ (m : ℝ) * (θ / L + 2 * (θ / L) ^ 2) := by
      nlinarith only [hm_pos, hlog_u.1]
    have h2 : (m : ℝ) * (θ / L + 2 * (θ / L) ^ 2) ≤ L * (θ / L + 2 * (θ / L) ^ 2) :=
      mul_le_mul_of_nonneg_right hm_le_L (by positivity)
    have h3 : L * (θ / L + 2 * (θ / L) ^ 2) = θ + 2 * θ ^ 2 / L := by
      field_simp [hL_pos.ne']
    have h4 : 2 * θ ^ 2 / L ≤ 1 :=
      (div_le_one hL_pos).mpr (by linarith only [hθ_sq4, hL])
    linarith only [h1, h2, h3, h4, hθ₂]
  exact ⟨Real.exp_le_exp.mpr hlo_exp, Real.exp_le_exp.mpr hhi_exp⟩

/-- Exact two-sided Stirling asymptotic for the factorial main term
`(y / log y) * (½ log₂ y)^(k-1) / (k-1)!` at `k = ⌊λ log₂ y⌋` (`λ > 0`), proved entirely under
standard Lean axioms. -/
theorem stirling_splitPrimeOmega_asymp {lam : ℝ} (hlam : 0 < lam) :
    ∃ c₁ c₂ y₀ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ Real.exp (Real.exp (Real.exp 1)) + 1 ≤ y₀ ∧
      ∀ y : ℝ, y₀ ≤ y →
        let k := Nat.floor (lam * Real.log (Real.log y))
        let main := y / Real.sqrt (Real.log (Real.log y)) *
          Real.log y ^ (lam - 1 - lam * Real.log lam - lam * Real.log 2)
        1 ≤ k ∧
          c₁ * main ≤
            y / Real.log y * ((1 / 2 : ℝ) * Real.log (Real.log y)) ^ (k - 1) /
              ((k - 1).factorial : ℝ) ∧
          y / Real.log y * ((1 / 2 : ℝ) * Real.log (Real.log y)) ^ (k - 1) /
            ((k - 1).factorial : ℝ) ≤ c₂ * main := by
  let y₀ : ℝ := max (Real.exp (Real.exp (Real.exp 1)) + 1)
    (Real.exp (Real.exp (max (8 / lam) 8)))
  let q : ℝ := Real.exp 1 / (2 * lam)
  have hq_pos : 0 < q := by positivity
  let q_lo : ℝ := min (q ^ (-1 : ℝ)) (q ^ (-2 : ℝ))
  let q_hi : ℝ := max (q ^ (-1 : ℝ)) (q ^ (-2 : ℝ))
  let c₁ : ℝ := Real.exp (1 / 2) * q_lo / (Real.exp 1 * Real.sqrt lam)
  let c₂ : ℝ := Real.exp 3 * q_hi / (Real.sqrt (2 * Real.pi) * Real.sqrt (lam / 2))
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁, q_lo]; positivity
  have hc₁_le : c₁ ≤ c₂ := by
    have hq_le : q_lo ≤ q_hi := min_le_max
    have hexp_le : Real.exp (1 / 2) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
    have hden_le : Real.sqrt (2 * Real.pi) * Real.sqrt (lam / 2) ≤ Real.exp 1 * Real.sqrt lam := by
      have h1 : Real.sqrt (2 * Real.pi) * Real.sqrt (lam / 2) =
          Real.sqrt Real.pi * Real.sqrt lam := by
        rw [← Real.sqrt_mul (by positivity), show (2 * Real.pi) * (lam / 2) = Real.pi * lam by ring,
          Real.sqrt_mul Real.pi_pos.le]
      have h2 : Real.sqrt Real.pi ≤ Real.exp 1 := by
        nlinarith [Real.pi_lt_four, Real.exp_one_gt_d9, Real.sq_sqrt Real.pi_pos.le,
          Real.sqrt_nonneg Real.pi]
      rw [h1]; gcongr
    dsimp only [c₁, c₂]
    exact div_le_div₀ (by dsimp only [q_hi]; positivity) (mul_le_mul hexp_le hq_le
      (by dsimp only [q_lo]; positivity) (Real.exp_pos _).le)
      (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))) hden_le
  refine ⟨c₁, c₂, y₀, hc₁_pos, hc₁_le, le_max_left _ _, fun y hy ↦ ?_⟩
  have hy_gt1 : Real.exp (Real.exp (Real.exp 1)) < y := by
    have h1 : Real.exp (Real.exp (Real.exp 1)) + 1 ≤ y₀ := le_max_left _ _
    linarith only [h1, hy]
  have hy_pos : 0 < y := lt_trans (Real.exp_pos _) hy_gt1
  have hL_ge : Real.exp (max (8 / lam) 8) ≤ Real.log y :=
    (Real.le_log_iff_exp_le hy_pos).mpr (le_trans (le_max_right _ _) hy)
  have hL_pos : 0 < Real.log y := lt_of_lt_of_le (Real.exp_pos (max (8 / lam) 8)) hL_ge
  have hL₂_ge : max (8 / lam) 8 ≤ Real.log (Real.log y) :=
    (Real.le_log_iff_exp_le hL_pos).mpr hL_ge
  have hlamL₂_ge8 : 8 ≤ lam * Real.log (Real.log y) := by
    have h1 := le_trans (le_max_left (8 / lam) 8) hL₂_ge
    calc (8 : ℝ) = lam * (8 / lam) := (mul_div_cancel₀ 8 hlam.ne').symm
      _ ≤ lam * Real.log (Real.log y) := mul_le_mul_of_nonneg_left h1 hlam.le
  have hL₂_ge8 : 8 ≤ Real.log (Real.log y) := le_trans (le_max_right _ _) hL₂_ge
  have hL₂_pos : 0 < Real.log (Real.log y) := by linarith only [hL₂_ge8]
  set k : ℕ := Nat.floor (lam * Real.log (Real.log y))
  have hk_ge8 : 8 ≤ k := Nat.le_floor hlamL₂_ge8
  set m : ℕ := k - 1
  have hm_ge1 : 1 ≤ m := by omega
  have hm_add : m + 1 = k := by omega
  have hk_gt : lam * Real.log (Real.log y) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_le : (k : ℝ) ≤ lam * Real.log (Real.log y) := Nat.floor_le (by linarith only [hlamL₂_ge8])
  have hm_real : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hm_add
  set θ : ℝ := lam * Real.log (Real.log y) - (m : ℝ)
  have hθ_lo : 1 ≤ θ := by dsimp only [θ]; linarith only [hk_le, hm_real]
  have hθ_hi : θ < 2 := by dsimp only [θ]; linarith only [hk_gt, hm_real]
  have hm_ge_half : lam * Real.log (Real.log y) / 2 ≤ (m : ℝ) := by
    linarith only [hθ_hi, hlamL₂_ge8, (show (m : ℝ) = lam * Real.log (Real.log y) - θ by ring)]
  have hm_le_lam : (m : ℝ) ≤ lam * Real.log (Real.log y) := by
    linarith only [hθ_lo, (show (m : ℝ) = lam * Real.log (Real.log y) - θ by ring)]
  have hstirling_lo :
      Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) :=
    Stirling.le_factorial_stirling m
  have hstirling_hi : (m.factorial : ℝ) ≤
      Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m :=
    factorial_le_stirling_upper hm_ge1
  set u : ℝ := θ / (lam * Real.log (Real.log y))
  have h1sub_pos : 0 < 1 - u := by
    have hu_le : u ≤ 1 / 4 := (div_le_iff₀ (by linarith only [hlamL₂_ge8])).mpr
      (by linarith only [hθ_hi, hlamL₂_ge8])
    linarith only [hu_le]
  have hm_sub_θ : (m : ℝ) = lam * Real.log (Real.log y) - θ := by dsimp only [θ]; ring
  have h1sub_eq : (m : ℝ) = lam * Real.log (Real.log y) * (1 - u) := by
    dsimp only [u, θ]; field_simp [(by positivity : lam * Real.log (Real.log y) ≠ 0)]; ring
  have hratio_eq : ((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m / ((m : ℝ) / Real.exp 1) ^ m =
      q ^ (m : ℝ) * (1 - u) ^ (-(m : ℝ)) := by
    have hbase : ((1 / 2 : ℝ) * Real.log (Real.log y)) / ((m : ℝ) / Real.exp 1) =
        q * (1 - u)⁻¹ := by
      rw [h1sub_eq]; dsimp only [q]; field_simp [hlam.ne', hL₂_pos.ne', h1sub_pos.ne']
    rw [← div_pow, hbase, mul_pow, ← Real.rpow_natCast q m, ← Real.rpow_natCast ((1 - u)⁻¹) m,
      Real.inv_rpow h1sub_pos.le, Real.rpow_neg h1sub_pos.le]
  have hq_pow_eq : q ^ (m : ℝ) =
      q ^ (-θ) * Real.log y ^ (lam - lam * Real.log lam - lam * Real.log 2) := by
    rw [hm_sub_θ, Real.rpow_sub hq_pos, Real.rpow_neg hq_pos.le, div_eq_mul_inv,
      mul_comm _ (q ^ θ)⁻¹]
    congr 1
    rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hL_pos]
    congr 1
    have hlogq : Real.log q = 1 - Real.log lam - Real.log 2 := by
      dsimp only [q]
      rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
        Real.log_mul zero_lt_two.ne' hlam.ne']
      ring
    rw [hlogq]; ring
  have hq_theta_bounds : q_lo ≤ q ^ (-θ) ∧ q ^ (-θ) ≤ q_hi := by
    rcases le_or_gt q 1 with hq1 | hq1
    · exact ⟨le_trans (min_le_left _ _)
          (Real.rpow_le_rpow_of_exponent_ge hq_pos hq1 (by linarith only [hθ_lo])),
        le_trans (Real.rpow_le_rpow_of_exponent_ge hq_pos hq1 (by linarith only [hθ_hi]))
          (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _)
          (Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith only [hθ_hi])),
        le_trans (Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith only [hθ_lo]))
          (le_max_left _ _)⟩
  have h1sub_bounds := one_sub_div_rpow_neg_bounds hθ_lo hθ_hi hlamL₂_ge8 hm_sub_θ
  have hsqrt_m_lo :
      Real.sqrt (lam / 2) * Real.sqrt (Real.log (Real.log y)) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith only [hm_ge_half])
  have hsqrt_m_hi : Real.sqrt (m : ℝ) ≤ Real.sqrt lam * Real.sqrt (Real.log (Real.log y)) := by
    rw [← Real.sqrt_mul hlam.le]
    exact Real.sqrt_le_sqrt hm_le_lam
  have hL_rpow_eq : (Real.log y)⁻¹ * Real.log y ^ (lam - lam * Real.log lam - lam * Real.log 2) =
      Real.log y ^ (lam - 1 - lam * Real.log lam - lam * Real.log 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hL_pos]
    congr 1; ring
  refine ⟨by omega, ?_, ?_⟩
  · have hstep1 :
        (Real.exp (1 / 2) * q_lo / (Real.exp 1 * Real.sqrt lam)) *
          (Real.sqrt (Real.log (Real.log y)))⁻¹ *
          Real.log y ^ (lam - lam * Real.log lam - lam * Real.log 2) ≤
          ((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m / (m.factorial : ℝ) := by
      have hinv_m : (Real.exp 1 * Real.sqrt lam * Real.sqrt (Real.log (Real.log y)))⁻¹ ≤
          (Real.exp 1 * Real.sqrt (m : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith only [Real.exp_pos 1, hsqrt_m_hi])
      have hfac_inv : ((Real.exp 1 * Real.sqrt (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m)⁻¹ ≤
          (m.factorial : ℝ)⁻¹ :=
        inv_anti₀ (by exact_mod_cast Nat.factorial_pos m) hstirling_hi
      calc (Real.exp (1 / 2) * q_lo / (Real.exp 1 * Real.sqrt lam)) *
            (Real.sqrt (Real.log (Real.log y)))⁻¹ *
            Real.log y ^ (lam - lam * Real.log lam - lam * Real.log 2)
          = (Real.exp 1 * Real.sqrt lam * Real.sqrt (Real.log (Real.log y)))⁻¹ *
              ((q_lo * Real.log y ^ (lam - lam * Real.log lam - lam * Real.log 2)) *
                Real.exp (1 / 2)) := by ring
        _ ≤ (Real.exp 1 * Real.sqrt (m : ℝ))⁻¹ *
              ((q ^ (-θ) * Real.log y ^ (lam - lam * Real.log lam - lam * Real.log 2)) *
                (1 - u) ^ (-(m : ℝ))) := by
            refine mul_le_mul hinv_m (mul_le_mul (mul_le_mul_of_nonneg_right hq_theta_bounds.1
              (by positivity)) h1sub_bounds.1 (Real.exp_pos _).le (by positivity))
              (by positivity) (by positivity)
        _ = (Real.exp 1 * Real.sqrt (m : ℝ))⁻¹ *
              (((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m / ((m : ℝ) / Real.exp 1) ^ m) := by
            rw [← hq_pow_eq, ← hratio_eq]
        _ = ((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m *
              ((Real.exp 1 * Real.sqrt (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m)⁻¹ := by
            rw [mul_inv]; ring
        _ ≤ ((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m * (m.factorial : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hfac_inv (by positivity)
        _ = ((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m / (m.factorial : ℝ) :=
            (div_eq_mul_inv _ _).symm
    calc c₁ * (y / Real.sqrt (Real.log (Real.log y)) *
          Real.log y ^ (lam - 1 - lam * Real.log lam - lam * Real.log 2))
        = y * (Real.log y)⁻¹ * ((Real.exp (1 / 2) * q_lo / (Real.exp 1 * Real.sqrt lam)) *
            (Real.sqrt (Real.log (Real.log y)))⁻¹ *
            Real.log y ^ (lam - lam * Real.log lam - lam * Real.log 2)) := by
          rw [← hL_rpow_eq]; dsimp only [c₁]; ring
      _ ≤ y * (Real.log y)⁻¹ * (((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m / (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep1 (mul_nonneg hy_pos.le (inv_nonneg.mpr hL_pos.le))
      _ = y / Real.log y * ((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m / (m.factorial : ℝ) := by ring
  · have hstep2 : ((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m / (m.factorial : ℝ) ≤
        (Real.exp 3 * q_hi / (Real.sqrt (2 * Real.pi) * Real.sqrt (lam / 2))) *
          (Real.sqrt (Real.log (Real.log y)))⁻¹ *
          Real.log y ^ (lam - lam * Real.log lam - lam * Real.log 2) := by
      have hfac_inv : (m.factorial : ℝ)⁻¹ ≤
          (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m)⁻¹ :=
        inv_anti₀ (by positivity) hstirling_lo
      have hsqrt_inv : (Real.sqrt (2 * Real.pi * m))⁻¹ ≤
          (Real.sqrt (2 * Real.pi) *
            (Real.sqrt (lam / 2) * Real.sqrt (Real.log (Real.log y))))⁻¹ := by
        rw [Real.sqrt_mul (by positivity)]
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsqrt_m_lo (Real.sqrt_nonneg _))
      calc ((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m / (m.factorial : ℝ)
          = ((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m * (m.factorial : ℝ)⁻¹ := div_eq_mul_inv _ _
        _ ≤ ((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m *
              (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m)⁻¹ :=
            mul_le_mul_of_nonneg_left hfac_inv (by positivity)
        _ = (Real.sqrt (2 * Real.pi * m))⁻¹ *
              (((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m / ((m : ℝ) / Real.exp 1) ^ m) := by
            rw [mul_inv]; ring
        _ = (Real.sqrt (2 * Real.pi * m))⁻¹ *
              ((q ^ (-θ) * Real.log y ^ (lam - lam * Real.log lam - lam * Real.log 2)) *
                (1 - u) ^ (-(m : ℝ))) := by rw [hratio_eq, hq_pow_eq]
        _ ≤ (Real.sqrt (2 * Real.pi) *
              (Real.sqrt (lam / 2) * Real.sqrt (Real.log (Real.log y))))⁻¹ *
              ((q_hi * Real.log y ^ (lam - lam * Real.log lam - lam * Real.log 2)) *
                Real.exp 3) := by
            refine mul_le_mul hsqrt_inv (mul_le_mul (mul_le_mul_of_nonneg_right hq_theta_bounds.2
              (by positivity)) h1sub_bounds.2 (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (Real.exp 3 * q_hi / (Real.sqrt (2 * Real.pi) * Real.sqrt (lam / 2))) *
              (Real.sqrt (Real.log (Real.log y)))⁻¹ *
              Real.log y ^ (lam - lam * Real.log lam - lam * Real.log 2) := by ring
    calc y / Real.log y * ((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m / (m.factorial : ℝ)
        = y * (Real.log y)⁻¹ * (((1 / 2 : ℝ) * Real.log (Real.log y)) ^ m / (m.factorial : ℝ)) := by
          ring
      _ ≤ y * (Real.log y)⁻¹ *
            ((Real.exp 3 * q_hi / (Real.sqrt (2 * Real.pi) * Real.sqrt (lam / 2))) *
              (Real.sqrt (Real.log (Real.log y)))⁻¹ *
              Real.log y ^ (lam - lam * Real.log lam - lam * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hstep2 (mul_nonneg hy_pos.le (inv_nonneg.mpr hL_pos.le))
      _ = c₂ * (y / Real.sqrt (Real.log (Real.log y)) *
            Real.log y ^ (lam - 1 - lam * Real.log lam - lam * Real.log 2)) := by
          rw [← hL_rpow_eq]; dsimp only [c₂]; ring

private lemma tendsto_splitPrimeOmegaCount_div_alpha_main
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) {C_ss x₀_ss : ℝ}
    (h_ss : ∀ x : ℝ, x₀_ss ≤ x → ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ≤ (2 * lam + 1) * ((1 / 2 : ℝ) * Real.log (Real.log x)) →
        |(splitPrimeSquarefreeOmegaCount k x : ℝ) /
            (x / Real.log x * ((1 / 2 : ℝ) * Real.log (Real.log x)) ^ (k - 1) /
              ((k - 1).factorial : ℝ)) -
          splitPrimeSelbergProfile
            (((k : ℝ) - 1) / ((1 / 2 : ℝ) * Real.log (Real.log x)))| ≤
          C_ss / Real.log (Real.log x)) :
    Tendsto (fun α : ℝ ↦
      let Λ := Nat.floor (lam * Real.log (Real.log α))
      (splitPrimeSquarefreeOmegaCount Λ (c ^ 2 * α ^ 2) : ℝ) /
        (α * (α / Real.log α * ((1 / 2 : ℝ) * Real.log (Real.log α)) ^ (Λ - 1) /
          ((Λ - 1).factorial : ℝ))))
      atTop (𝓝 (splitPrimeSelbergProfile (2 * lam) * (c ^ 2 / 2) * (2 : ℝ) ^ lam)) := by
  let R : ℝ := 2 * lam + 1
  let Λ : ℝ → ℕ := fun α ↦ Nat.floor (lam * Real.log (Real.log α))
  let x : ℝ → ℝ := fun α ↦ c ^ 2 * α ^ 2
  have hlogα : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hlog2α : Tendsto (fun α : ℝ ↦ Real.log (Real.log α)) atTop atTop := hlogα.comp hlogα
  have hx_tend : Tendsto x atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by positivity)
  have hlogx_tend : Tendsto (fun α : ℝ ↦ Real.log (x α)) atTop atTop := hlogα.comp hx_tend
  have hlog2x_tend : Tendsto (fun α : ℝ ↦ Real.log (Real.log (x α))) atTop atTop :=
    hlogα.comp hlogx_tend
  have hlogc_ratio : Tendsto (fun α : ℝ ↦ Real.log (x α) / (2 * Real.log α)) atTop (𝓝 1) := by
    have hev : ∀ᶠ α : ℝ in atTop,
        Real.log (x α) / (2 * Real.log α) = 1 + Real.log (c ^ 2) / (2 * Real.log α) := by
      filter_upwards [hlogα.eventually_gt_atTop 1, eventually_gt_atTop (1 : ℝ)]
        with α hlog1 hα1
      dsimp only [x]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow α 2, Nat.cast_ofNat]
      field_simp [hlog1.ne']
      ring
    have hlim : Tendsto (fun α : ℝ ↦ 1 + Real.log (c ^ 2) / (2 * Real.log α)) atTop (𝓝 1) := by
      have h1 := ((tendsto_const_nhds (x := Real.log (c ^ 2))).div_atTop
        (hlogα.const_mul_atTop zero_lt_two)).const_add (1 : ℝ)
      rwa [add_zero] at h1
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  have hlogc_inv : Tendsto (fun α : ℝ ↦ 2 * Real.log α / Real.log (x α)) atTop (𝓝 1) := by
    have hev : ∀ᶠ α : ℝ in atTop,
        2 * Real.log α / Real.log (x α) = (Real.log (x α) / (2 * Real.log α))⁻¹ := by
      filter_upwards [hlogα.eventually_gt_atTop 0, hlogx_tend.eventually_gt_atTop 0]
        with α ha hb
      field_simp [ha.ne', hb.ne']
    exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
      (by simpa using hlogc_ratio.inv₀ one_ne_zero)
  let w : ℝ → ℝ := fun α ↦ Real.log (Real.log (x α)) - Real.log (Real.log α)
  have hw_tend : Tendsto w atTop (𝓝 (Real.log 2)) := by
    have hev : ∀ᶠ α : ℝ in atTop,
        w α = Real.log 2 + Real.log (Real.log (x α) / (2 * Real.log α)) := by
      filter_upwards [hx_tend.eventually_gt_atTop 1, hlogα.eventually_gt_atTop 1]
        with α hx1 hlogα1
      have hpos1 : 0 < Real.log (x α) := Real.log_pos hx1
      have hpos2 : 0 < Real.log α := by linarith
      dsimp only [w]
      rw [← Real.log_div hpos1.ne' hpos2.ne',
        ← Real.log_mul zero_lt_two.ne' (div_pos hpos1 (mul_pos zero_lt_two hpos2)).ne']
      congr 1; field_simp [hpos2.ne']
    exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm) (by
      simpa using tendsto_const_nhds.add
        ((Real.continuousAt_log one_ne_zero).tendsto.comp hlogc_ratio))
  have hlog2_quot : Tendsto (fun α : ℝ ↦
      Real.log (Real.log α) / Real.log (Real.log (x α))) atTop (𝓝 1) := by
    have hev : ∀ᶠ α : ℝ in atTop,
        Real.log (Real.log α) / Real.log (Real.log (x α)) =
          (1 + w α / Real.log (Real.log α))⁻¹ := by
      filter_upwards [hlog2α.eventually_gt_atTop 0, hlog2x_tend.eventually_gt_atTop 0]
        with α ha hb
      dsimp only [w]
      field_simp [ha.ne', hb.ne']
      ring
    exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm) (by
      simpa using (tendsto_const_nhds.add (hw_tend.div_atTop hlog2α)).inv₀
        (by norm_num : (1 : ℝ) + 0 ≠ 0))
  have hfl_quot0 : Tendsto (fun α : ℝ ↦ (Λ α : ℝ) / Real.log (Real.log α)) atTop (𝓝 lam) := by
    have hdiff : Tendsto (fun α : ℝ ↦
        (Λ α : ℝ) / Real.log (Real.log α) - lam) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hlog2α :
        Tendsto (fun α : ℝ ↦ (1 : ℝ) / Real.log (Real.log α)) atTop (𝓝 0))
      filter_upwards [hlog2α.eventually_gt_atTop 0] with α hL₂
      have hnn : 0 ≤ lam * Real.log (Real.log α) := by positivity
      have hfl_le : (Λ α : ℝ) ≤ lam * Real.log (Real.log α) := Nat.floor_le hnn
      have hfl_lt : lam * Real.log (Real.log α) < (Λ α : ℝ) + 1 := Nat.lt_floor_add_one _
      have hid : (Λ α : ℝ) / Real.log (Real.log α) - lam =
          -((lam * Real.log (Real.log α) - (Λ α : ℝ)) / Real.log (Real.log α)) := by
        field_simp [hL₂.ne']; ring
      rw [Real.norm_eq_abs, hid, abs_neg, abs_div, abs_of_pos hL₂, abs_of_nonneg (by linarith)]
      gcongr; linarith
    simpa using hdiff.add_const lam
  have hfl_quot : Tendsto (fun α : ℝ ↦
      ((Λ α : ℝ) - 1) / Real.log (Real.log α)) atTop (𝓝 lam) := by
    have hdiff : Tendsto (fun α : ℝ ↦
        (Λ α : ℝ) / Real.log (Real.log α) - 1 / Real.log (Real.log α)) atTop (𝓝 lam) := by
      simpa using hfl_quot0.sub (tendsto_const_nhds.div_atTop hlog2α :
        Tendsto (fun α : ℝ ↦ (1 : ℝ) / Real.log (Real.log α)) atTop (𝓝 0))
    exact hdiff.congr' (by
      filter_upwards [hlog2α.eventually_gt_atTop 0] with α _
      rw [sub_div])
  let r : ℝ → ℝ := fun α ↦ ((Λ α : ℝ) - 1) / ((1 / 2 : ℝ) * Real.log (Real.log (x α)))
  have hr_tend : Tendsto r atTop (𝓝 (2 * lam)) := by
    have hev : ∀ᶠ α : ℝ in atTop,
        r α = 2 * (((Λ α : ℝ) - 1) / Real.log (Real.log α)) *
          (Real.log (Real.log α) / Real.log (Real.log (x α))) := by
      filter_upwards [hlog2α.eventually_gt_atTop 0, hlog2x_tend.eventually_gt_atTop 0]
        with α h1 h2
      dsimp only [r]; field_simp [h1.ne', h2.ne']
    exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm) (by
      simpa [mul_assoc] using (tendsto_const_nhds.mul hfl_quot).mul hlog2_quot)
  have hr0_tend : Tendsto (fun α : ℝ ↦
      (Λ α : ℝ) / ((1 / 2 : ℝ) * Real.log (Real.log (x α)))) atTop (𝓝 (2 * lam)) := by
    have hev : ∀ᶠ α : ℝ in atTop,
        (Λ α : ℝ) / ((1 / 2 : ℝ) * Real.log (Real.log (x α))) =
          2 * ((Λ α : ℝ) / Real.log (Real.log α)) *
            (Real.log (Real.log α) / Real.log (Real.log (x α))) := by
      filter_upwards [hlog2α.eventually_gt_atTop 0, hlog2x_tend.eventually_gt_atTop 0]
        with α h1 h2
      field_simp [h1.ne', h2.ne']
    exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm) (by
      simpa [mul_assoc] using (tendsto_const_nhds.mul hfl_quot0).mul hlog2_quot)
  have hG_cont : ContinuousWithinAt splitPrimeSelbergProfile (Set.Icc 0 R) (2 * lam) :=
    continuousOn_splitPrimeSelbergProfile R (2 * lam) ⟨by positivity, by dsimp only [R]; linarith⟩
  have hG_tend : Tendsto (fun α ↦ splitPrimeSelbergProfile (r α)) atTop
      (𝓝 (splitPrimeSelbergProfile (2 * lam))) := by
    have hr_mem : ∀ᶠ α in atTop, r α ∈ Set.Icc (0 : ℝ) R := by
      filter_upwards [hlog2α.eventually_gt_atTop (1 / lam),
        hlog2x_tend.eventually_gt_atTop 0,
        hr_tend.eventually (Iio_mem_nhds (by dsimp only [R]; linarith : 2 * lam < R))]
        with α hL₂ hx₂ hr_lt
      have h1_le : 1 ≤ Λ α := Nat.le_floor ((div_le_iff₀' hlam).mp (by linarith))
      have hnn : 0 ≤ r α := by
        dsimp only [r]
        have hsub : 0 ≤ (Λ α : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast h1_le)
        exact div_nonneg hsub (by positivity)
      exact ⟨hnn, hr_lt.le⟩
    exact hG_cont.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_tend hr_mem)
  let M₁ : ℝ → ℝ := fun α ↦
    x α / Real.log (x α) * ((1 / 2 : ℝ) * Real.log (Real.log (x α))) ^ (Λ α - 1) /
      ((Λ α - 1).factorial : ℝ)
  let M₀ : ℝ → ℝ := fun α ↦
    α / Real.log α * ((1 / 2 : ℝ) * Real.log (Real.log α)) ^ (Λ α - 1) /
      ((Λ α - 1).factorial : ℝ)
  have hSS_ratio : Tendsto (fun α : ℝ ↦
      (splitPrimeSquarefreeOmegaCount (Λ α) (x α) : ℝ) / M₁ α) atTop
      (𝓝 (splitPrimeSelbergProfile (2 * lam))) := by
    have hdiff_zero : Tendsto (fun α : ℝ ↦
        (splitPrimeSquarefreeOmegaCount (Λ α) (x α) : ℝ) / M₁ α -
          splitPrimeSelbergProfile (r α)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C_ss)).div_atTop hlog2x_tend)
      filter_upwards [hx_tend.eventually_ge_atTop x₀_ss, hlog2α.eventually_gt_atTop (1 / lam),
        hlog2x_tend.eventually_gt_atTop 0,
        hr0_tend.eventually (Iio_mem_nhds (by dsimp only [R]; linarith : 2 * lam < R))]
        with α hx_ge hL₂ hx₂ hrat_lt
      have h1_le : 1 ≤ Λ α := Nat.le_floor ((div_le_iff₀' hlam).mp (by linarith))
      have hk_le : (Λ α : ℝ) ≤ R * ((1 / 2 : ℝ) * Real.log (Real.log (x α))) :=
        (div_lt_iff₀ (by positivity : 0 < (1 / 2 : ℝ) * Real.log (Real.log (x α)))).mp hrat_lt |>.le
      rw [Real.norm_eq_abs]
      exact h_ss (x α) hx_ge (Λ α) h1_le hk_le
    simpa using hdiff_zero.add hG_tend
  have hpow_ratio : Tendsto (fun α : ℝ ↦
      (Real.log (Real.log (x α)) / Real.log (Real.log α)) ^ (Λ α - 1)) atTop
      (𝓝 ((2 : ℝ) ^ lam)) := by
    have hinner : Tendsto (fun α : ℝ ↦
        Real.log (Real.log α) * Real.log (1 + w α / Real.log (Real.log α))) atTop
        (𝓝 (Real.log 2)) := by
      have hdiff : Tendsto (fun α : ℝ ↦
          Real.log (Real.log α) * Real.log (1 + w α / Real.log (Real.log α)) - w α) atTop
          (𝓝 0) := by
        refine squeeze_zero_norm' ?_ ((hw_tend.pow 2).div_atTop hlog2α)
        filter_upwards [hw_tend.eventually (Ioi_mem_nhds (Real.log_pos one_lt_two)),
          hlog2α.eventually_gt_atTop 0] with α hw_pos hL₂
        have hw_pos' : 0 < w α := hw_pos
        have hu_nn : 0 ≤ w α / Real.log (Real.log α) := div_nonneg hw_pos'.le hL₂.le
        have hbd := abs_log_one_add_sub_le hu_nn
        have hid : Real.log (Real.log α) * Real.log (1 + w α / Real.log (Real.log α)) - w α =
            Real.log (Real.log α) *
              (Real.log (1 + w α / Real.log (Real.log α)) - w α / Real.log (Real.log α)) := by
          field_simp [hL₂.ne']
        rw [Real.norm_eq_abs, hid, abs_mul, abs_of_pos hL₂]
        calc Real.log (Real.log α) *
              |Real.log (1 + w α / Real.log (Real.log α)) - w α / Real.log (Real.log α)|
            ≤ Real.log (Real.log α) * (w α / Real.log (Real.log α)) ^ 2 :=
              mul_le_mul_of_nonneg_left hbd hL₂.le
          _ = w α ^ 2 / Real.log (Real.log α) := by field_simp [hL₂.ne']
      simpa using hdiff.add hw_tend
    have hexp_arg : Tendsto (fun α : ℝ ↦
        ((Λ α : ℝ) - 1) * Real.log (1 + w α / Real.log (Real.log α))) atTop
        (𝓝 (lam * Real.log 2)) := by
      have hev : ∀ᶠ α : ℝ in atTop,
          ((Λ α : ℝ) - 1) * Real.log (1 + w α / Real.log (Real.log α)) =
            (((Λ α : ℝ) - 1) / Real.log (Real.log α)) *
              (Real.log (Real.log α) * Real.log (1 + w α / Real.log (Real.log α))) := by
        filter_upwards [hlog2α.eventually_gt_atTop 0] with α hL₂
        field_simp [hL₂.ne']
      exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm) (hfl_quot.mul hinner)
    have hexp_tend : Tendsto (fun α : ℝ ↦
        Real.exp (((Λ α : ℝ) - 1) * Real.log (1 + w α / Real.log (Real.log α)))) atTop
        (𝓝 ((2 : ℝ) ^ lam)) := by
      rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) lam]
      exact (Real.continuous_exp.tendsto _).comp hexp_arg
    refine hexp_tend.congr' ?_
    filter_upwards [hw_tend.eventually (Ioi_mem_nhds (Real.log_pos one_lt_two)),
      hlog2α.eventually_gt_atTop (max ((1 : ℝ) / lam) 0), hlog2x_tend.eventually_gt_atTop 0]
      with α hw_pos hL₂ hx₂
    have hw_pos' : 0 < w α := hw_pos
    have hL₂_pos : 0 < Real.log (Real.log α) := lt_of_le_of_lt (le_max_right _ _) hL₂
    have hL₂_ge : (1 : ℝ) / lam ≤ Real.log (Real.log α) :=
      (lt_of_le_of_lt (le_max_left ((1 : ℝ) / lam) 0) hL₂).le
    have h1_le : 1 ≤ Λ α := Nat.le_floor (by
      have h1 : (1 : ℝ) ≤ lam * Real.log (Real.log α) := by
        rw [div_le_iff₀ hlam] at hL₂_ge; linarith
      exact_mod_cast h1)
    have hrat_eq : Real.log (Real.log (x α)) / Real.log (Real.log α) =
        1 + w α / Real.log (Real.log α) := by
      dsimp only [w]; field_simp [hL₂_pos.ne']; ring
    have hpos_rat : 0 < 1 + w α / Real.log (Real.log α) :=
      add_pos zero_lt_one (div_pos hw_pos' hL₂_pos)
    rw [hrat_eq, ← Real.rpow_natCast (1 + w α / Real.log (Real.log α)) (Λ α - 1),
      Real.rpow_def_of_pos hpos_rat, Nat.cast_sub h1_le, Nat.cast_one, mul_comm]
  have hM_ratio : Tendsto (fun α : ℝ ↦ M₁ α / (α * M₀ α)) atTop
      (𝓝 ((c ^ 2 / 2) * (2 : ℝ) ^ lam)) := by
    have hprod := ((tendsto_const_nhds (x := c ^ 2 / 2)).mul hlogc_inv).mul hpow_ratio
    have hev : ∀ᶠ α : ℝ in atTop,
        (c ^ 2 / 2) * (2 * Real.log α / Real.log (x α)) *
          (Real.log (Real.log (x α)) / Real.log (Real.log α)) ^ (Λ α - 1) =
          M₁ α / (α * M₀ α) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hlogα.eventually_gt_atTop 0,
        hlogx_tend.eventually_gt_atTop 0, hlog2α.eventually_gt_atTop 0,
        hlog2x_tend.eventually_gt_atTop 0] with α hα hLα hLx hL₂α hL₂x
      dsimp only [M₁, M₀, x]
      have hfac_ne : (((Λ α - 1).factorial : ℝ)) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (Λ α - 1)).ne'
      rw [div_pow, mul_pow, mul_pow]
      field_simp [hα.ne', hLα.ne', hLx.ne', hL₂α.ne', hL₂x.ne', hfac_ne]
    simpa [mul_one] using hprod.congr' hev
  have hfinal := hSS_ratio.mul hM_ratio
  rw [← mul_assoc] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlogα.eventually_gt_atTop 0,
    hlogx_tend.eventually_gt_atTop 0, hlog2α.eventually_gt_atTop 0,
    hlog2x_tend.eventually_gt_atTop 0] with α hα hLα hLx hL₂α hL₂x
  have hM₁_pos : 0 < M₁ α := by
    dsimp only [M₁, x]
    exact div_pos (mul_pos (div_pos (mul_pos (pow_pos hc 2) (pow_pos hα 2)) hLx)
      (pow_pos (mul_pos (by norm_num) hL₂x) _)) (by exact_mod_cast Nat.factorial_pos _)
  rw [div_mul_div_cancel₀ hM₁_pos.ne']

/-- Two-sided interval bounds on `[c₁² α², c₂² α²]` for `splitPrimeSquarefreeOmegaIntervalCount`
at `Λ(α) = ⌊λ log₂ α⌋`, derived from `splitPrime_satheSelberg_asymptotic` and Stirling's
asymptotic. -/
theorem splitPrimeSquarefreeOmegaCount_interval_bounds
    {c₁ c₂ lam : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hlam : 0 < lam) :
    ∃ c_lo c_hi α₀ : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧
      Real.exp (Real.exp (Real.exp 1)) + 1 ≤ α₀ ∧
      ∀ α : ℝ, α₀ ≤ α →
        let Λ := Nat.floor (lam * Real.log (Real.log α))
        let main := α ^ 2 / Real.sqrt (Real.log (Real.log α)) *
          Real.log α ^ (lam - 1 - lam * Real.log lam - lam * Real.log 2)
        c_lo * main ≤
          (splitPrimeSquarefreeOmegaIntervalCount Λ (c₁ ^ 2 * α ^ 2) (c₂ ^ 2 * α ^ 2) : ℝ) ∧
        (splitPrimeSquarefreeOmegaIntervalCount Λ (c₁ ^ 2 * α ^ 2) (c₂ ^ 2 * α ^ 2) : ℝ) ≤
          c_hi * main := by
  have hc₂ : 0 < c₂ := lt_trans hc₁ hc₁₂
  let R : ℝ := 2 * lam + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨C_ss, _, x₀_ss, _, h_ss⟩ := splitPrime_satheSelberg_asymptotic R hR_pos
  obtain ⟨s₁, s₂, y₀, hs₁, hs₁₂, hy₀, hstirling⟩ := stirling_splitPrimeOmega_asymp hlam
  have h_lim₁ := tendsto_splitPrimeOmegaCount_div_alpha_main hc₁ hlam h_ss
  have h_lim₂ := tendsto_splitPrimeOmegaCount_div_alpha_main hc₂ hlam h_ss
  let G : ℝ := splitPrimeSelbergProfile (2 * lam)
  have hG_pos : 0 < G := splitPrimeSelbergProfile_pos (by positivity)
  let L₁ : ℝ := G * (c₁ ^ 2 / 2) * (2 : ℝ) ^ lam
  let L₂ : ℝ := G * (c₂ ^ 2 / 2) * (2 : ℝ) ^ lam
  have hL₁_pos : 0 < L₁ := by dsimp only [L₁]; positivity
  have hL₁₂ : L₁ < L₂ := by
    dsimp only [L₁, L₂]
    have hsq : c₁ ^ 2 < c₂ ^ 2 := by nlinarith
    gcongr
  let ε : ℝ := (L₂ - L₁) / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hev1 : ∀ᶠ α : ℝ in atTop,
      (splitPrimeSquarefreeOmegaCount (Nat.floor (lam * Real.log (Real.log α)))
        (c₁ ^ 2 * α ^ 2) : ℝ) /
        (α * (α / Real.log α * ((1 / 2 : ℝ) * Real.log (Real.log α)) ^
          (Nat.floor (lam * Real.log (Real.log α)) - 1) /
          ((Nat.floor (lam * Real.log (Real.log α)) - 1).factorial : ℝ))) < L₁ + ε :=
    h_lim₁.eventually (Iio_mem_nhds (lt_add_of_pos_right L₁ hε_pos))
  have hev2_lo : ∀ᶠ α : ℝ in atTop, L₂ - ε <
      (splitPrimeSquarefreeOmegaCount (Nat.floor (lam * Real.log (Real.log α)))
        (c₂ ^ 2 * α ^ 2) : ℝ) /
        (α * (α / Real.log α * ((1 / 2 : ℝ) * Real.log (Real.log α)) ^
          (Nat.floor (lam * Real.log (Real.log α)) - 1) /
          ((Nat.floor (lam * Real.log (Real.log α)) - 1).factorial : ℝ))) :=
    h_lim₂.eventually (Ioi_mem_nhds (sub_lt_self L₂ hε_pos))
  have hev2_hi : ∀ᶠ α : ℝ in atTop,
      (splitPrimeSquarefreeOmegaCount (Nat.floor (lam * Real.log (Real.log α)))
        (c₂ ^ 2 * α ^ 2) : ℝ) /
        (α * (α / Real.log α * ((1 / 2 : ℝ) * Real.log (Real.log α)) ^
          (Nat.floor (lam * Real.log (Real.log α)) - 1) /
          ((Nat.floor (lam * Real.log (Real.log α)) - 1).factorial : ℝ))) < L₂ + ε :=
    h_lim₂.eventually (Iio_mem_nhds (lt_add_of_pos_right L₂ hε_pos))
  have hev_all : ∀ᶠ α : ℝ in atTop,
      y₀ ≤ α ∧
      (splitPrimeSquarefreeOmegaCount (Nat.floor (lam * Real.log (Real.log α)))
        (c₁ ^ 2 * α ^ 2) : ℝ) /
        (α * (α / Real.log α * ((1 / 2 : ℝ) * Real.log (Real.log α)) ^
          (Nat.floor (lam * Real.log (Real.log α)) - 1) /
          ((Nat.floor (lam * Real.log (Real.log α)) - 1).factorial : ℝ))) < L₁ + ε ∧
      L₂ - ε <
      (splitPrimeSquarefreeOmegaCount (Nat.floor (lam * Real.log (Real.log α)))
        (c₂ ^ 2 * α ^ 2) : ℝ) /
        (α * (α / Real.log α * ((1 / 2 : ℝ) * Real.log (Real.log α)) ^
          (Nat.floor (lam * Real.log (Real.log α)) - 1) /
          ((Nat.floor (lam * Real.log (Real.log α)) - 1).factorial : ℝ))) ∧
      (splitPrimeSquarefreeOmegaCount (Nat.floor (lam * Real.log (Real.log α)))
        (c₂ ^ 2 * α ^ 2) : ℝ) /
        (α * (α / Real.log α * ((1 / 2 : ℝ) * Real.log (Real.log α)) ^
          (Nat.floor (lam * Real.log (Real.log α)) - 1) /
          ((Nat.floor (lam * Real.log (Real.log α)) - 1).factorial : ℝ))) < L₂ + ε :=
    (eventually_ge_atTop y₀).and (hev1.and (hev2_lo.and hev2_hi))
  obtain ⟨α₁, hα₁⟩ := eventually_atTop.mp hev_all
  let α₀ : ℝ := max (Real.exp (Real.exp (Real.exp 1)) + 1) (max y₀ α₁)
  let c_lo : ℝ := ((L₂ - L₁) / 2) * s₁
  let c_hi : ℝ := (L₂ + ε) * s₂
  have hc_lo_pos : 0 < c_lo := by dsimp only [c_lo]; positivity
  have hc_lo_le : c_lo ≤ c_hi := by
    dsimp only [c_lo, c_hi]
    exact mul_le_mul (by linarith) hs₁₂ hs₁.le (by linarith)
  refine ⟨c_lo, c_hi, α₀, hc_lo_pos, hc_lo_le, le_max_left _ _, fun α hα ↦ ?_⟩
  have hα_ge_y₀ : y₀ ≤ α := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hα
  have hα_ge_α₁ : α₁ ≤ α := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hα
  obtain ⟨_, h1_lt, h2_gt, h2_lt⟩ := hα₁ α hα_ge_α₁
  obtain ⟨_, hst_lo, hst_hi⟩ := hstirling α hα_ge_y₀
  let Λ := Nat.floor (lam * Real.log (Real.log α))
  let M₀ : ℝ := α / Real.log α * ((1 / 2 : ℝ) * Real.log (Real.log α)) ^ (Λ - 1) /
    ((Λ - 1).factorial : ℝ)
  let main0 : ℝ := α / Real.sqrt (Real.log (Real.log α)) *
    Real.log α ^ (lam - 1 - lam * Real.log lam - lam * Real.log 2)
  let main : ℝ := α ^ 2 / Real.sqrt (Real.log (Real.log α)) *
    Real.log α ^ (lam - 1 - lam * Real.log lam - lam * Real.log 2)
  have hy_gt1 : Real.exp (Real.exp (Real.exp 1)) < α := by
    linarith [le_max_left (Real.exp (Real.exp (Real.exp 1)) + 1) (max y₀ α₁)]
  have hα_pos : 0 < α := lt_trans (Real.exp_pos _) hy_gt1
  have hlogα_pos : 0 < Real.log α := by
    have h1 : Real.exp (Real.exp 1) < Real.log α := (Real.lt_log_iff_exp_lt hα_pos).mpr hy_gt1
    linarith [Real.exp_pos (Real.exp 1)]
  have hlog2α_pos : 0 < Real.log (Real.log α) := by
    have hy2 : Real.exp (Real.exp 1) < Real.log α := (Real.lt_log_iff_exp_lt hα_pos).mpr hy_gt1
    have h2 : Real.exp 1 < Real.log (Real.log α) := (Real.lt_log_iff_exp_lt hlogα_pos).mpr hy2
    linarith [Real.exp_pos 1]
  have hM₀_pos : 0 < α * M₀ := by
    dsimp only [M₀]
    exact mul_pos hα_pos (div_pos (mul_pos (div_pos hα_pos hlogα_pos)
      (pow_pos (mul_pos (by norm_num) hlog2α_pos) _)) (by exact_mod_cast Nat.factorial_pos _))
  have hmain_eq : α * main0 = main := by dsimp only [main0, main]; ring
  have hN₁_hi : (splitPrimeSquarefreeOmegaCount Λ (c₁ ^ 2 * α ^ 2) : ℝ) < (L₁ + ε) * (α * M₀) :=
    (div_lt_iff₀ hM₀_pos).mp h1_lt
  have hN₂_lo : (L₂ - ε) * (α * M₀) < (splitPrimeSquarefreeOmegaCount Λ (c₂ ^ 2 * α ^ 2) : ℝ) :=
    (lt_div_iff₀ hM₀_pos).mp h2_gt
  have hN₂_hi : (splitPrimeSquarefreeOmegaCount Λ (c₂ ^ 2 * α ^ 2) : ℝ) < (L₂ + ε) * (α * M₀) :=
    (div_lt_iff₀ hM₀_pos).mp h2_lt
  have hI_le : splitPrimeSquarefreeOmegaIntervalCount Λ (c₁ ^ 2 * α ^ 2) (c₂ ^ 2 * α ^ 2) ≤
      splitPrimeSquarefreeOmegaCount Λ (c₂ ^ 2 * α ^ 2) := by
    rw [splitPrimeSquarefreeOmegaIntervalCount_def, splitPrimeSquarefreeOmegaCount_def]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hS₂_sub : splitPrimeSquarefreeOmegaSet Λ (c₂ ^ 2 * α ^ 2) ⊆
      splitPrimeSquarefreeOmegaIntervalSet Λ (c₁ ^ 2 * α ^ 2) (c₂ ^ 2 * α ^ 2) ∪
        splitPrimeSquarefreeOmegaSet Λ (c₁ ^ 2 * α ^ 2) := by
    intro n hn
    rw [Finset.mem_union, mem_splitPrimeSquarefreeOmegaIntervalSet]
    by_cases hle : c₁ ^ 2 * α ^ 2 ≤ (n : ℝ)
    · exact Or.inl ⟨hn, hle⟩
    · right
      rw [mem_splitPrimeSquarefreeOmegaSet] at hn ⊢
      refine ⟨hn.1, Nat.le_floor (le_of_lt (not_le.mp hle)), hn.2.2⟩
  have hS₂_le_add : splitPrimeSquarefreeOmegaCount Λ (c₂ ^ 2 * α ^ 2) ≤
      splitPrimeSquarefreeOmegaIntervalCount Λ (c₁ ^ 2 * α ^ 2) (c₂ ^ 2 * α ^ 2) +
        splitPrimeSquarefreeOmegaCount Λ (c₁ ^ 2 * α ^ 2) := by
    rw [splitPrimeSquarefreeOmegaCount_def, splitPrimeSquarefreeOmegaIntervalCount_def,
      splitPrimeSquarefreeOmegaCount_def]
    exact (Finset.card_le_card hS₂_sub).trans (Finset.card_union_le _ _)
  have hI_ge_real : (splitPrimeSquarefreeOmegaCount Λ (c₂ ^ 2 * α ^ 2) : ℝ) -
      (splitPrimeSquarefreeOmegaCount Λ (c₁ ^ 2 * α ^ 2) : ℝ) ≤
      (splitPrimeSquarefreeOmegaIntervalCount Λ (c₁ ^ 2 * α ^ 2) (c₂ ^ 2 * α ^ 2) : ℝ) := by
    have hcast : (splitPrimeSquarefreeOmegaCount Λ (c₂ ^ 2 * α ^ 2) : ℝ) ≤
        (splitPrimeSquarefreeOmegaIntervalCount Λ (c₁ ^ 2 * α ^ 2) (c₂ ^ 2 * α ^ 2) : ℝ) +
          (splitPrimeSquarefreeOmegaCount Λ (c₁ ^ 2 * α ^ 2) : ℝ) := by
      exact_mod_cast hS₂_le_add
    linarith
  have hI_le_real :
      (splitPrimeSquarefreeOmegaIntervalCount Λ (c₁ ^ 2 * α ^ 2) (c₂ ^ 2 * α ^ 2) : ℝ) ≤
        (splitPrimeSquarefreeOmegaCount Λ (c₂ ^ 2 * α ^ 2) : ℝ) := by
    exact_mod_cast hI_le
  have hmain_lo : s₁ * main ≤ α * M₀ := by
    rw [← hmain_eq]
    calc s₁ * (α * main0) = α * (s₁ * main0) := by ring
      _ ≤ α * M₀ := mul_le_mul_of_nonneg_left hst_lo hα_pos.le
  have hmain_hi : α * M₀ ≤ s₂ * main := by
    rw [← hmain_eq]
    calc α * M₀ ≤ α * (s₂ * main0) := mul_le_mul_of_nonneg_left hst_hi hα_pos.le
      _ = s₂ * (α * main0) := by ring
  constructor
  · calc c_lo * main = ((L₂ - L₁) / 2) * (s₁ * main) := by dsimp only [c_lo]; ring
      _ ≤ ((L₂ - L₁) / 2) * (α * M₀) := mul_le_mul_of_nonneg_left hmain_lo (by linarith)
      _ = ((L₂ - ε) - (L₁ + ε)) * (α * M₀) := by dsimp only [ε]; ring
      _ ≤ (splitPrimeSquarefreeOmegaCount Λ (c₂ ^ 2 * α ^ 2) : ℝ) -
            (splitPrimeSquarefreeOmegaCount Λ (c₁ ^ 2 * α ^ 2) : ℝ) := by linarith
      _ ≤ (splitPrimeSquarefreeOmegaIntervalCount Λ (c₁ ^ 2 * α ^ 2) (c₂ ^ 2 * α ^ 2) : ℝ) :=
          hI_ge_real
  · calc (splitPrimeSquarefreeOmegaIntervalCount Λ (c₁ ^ 2 * α ^ 2) (c₂ ^ 2 * α ^ 2) : ℝ)
        ≤ (splitPrimeSquarefreeOmegaCount Λ (c₂ ^ 2 * α ^ 2) : ℝ) := hI_le_real
      _ ≤ (L₂ + ε) * (α * M₀) := hN₂_hi.le
      _ ≤ (L₂ + ε) * (s₂ * main) := mul_le_mul_of_nonneg_left hmain_hi (by linarith)
      _ = c_hi * main := by dsimp only [c_hi]; ring

/-! ### 5. Unmarked Sharpness Witnesses Under Standard Lean Axioms -/

/-- Degenerate-interval sharpness (unmarked): if `c₁ = c₂`, the half-open interval difference
`splitPrimeSquarefreeOmegaCount k (c₂² α²) - splitPrimeSquarefreeOmegaCount k (c₁² α²)` vanishes. -/
theorem splitPrimeSquarefreeOmegaCount_interval_eq_zero_of_eq
    {c₁ c₂ : ℝ} (h : c₁ = c₂) (k : ℕ) (α : ℝ) :
    splitPrimeSquarefreeOmegaCount k (c₂ ^ 2 * α ^ 2) -
      splitPrimeSquarefreeOmegaCount k (c₁ ^ 2 * α ^ 2) = 0 := by
  subst h; exact Nat.sub_self _

/-- Super-linear `ω`-cutoff sharpness (unmarked): if `x n → ∞` and `k n / log₂ (x n) → ∞`,
the Sathe–Selberg factorial factor `(½ log₂ (x n))^(k n - 1) / (k n - 1)!` converges to `0`. -/
theorem tendsto_splitPrimeProfileFactor_zero_of_fast_k
    {x : ℕ → ℝ} {k : ℕ → ℕ}
    (hx : Tendsto x atTop atTop)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.log (Real.log (x n))) atTop atTop) :
    Tendsto (fun n : ℕ ↦
        ((1 / 2 : ℝ) * Real.log (Real.log (x n))) ^ (k n - 1) / ((k n - 1).factorial : ℝ))
      atTop (𝓝 0) := by
  have hx₂ : Tendsto (fun n ↦ Real.log (Real.log (x n))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hx)
  have hev : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((1 / 2 : ℝ) * Real.log (Real.log (x n))) ^ (k n - 1) / ((k n - 1).factorial : ℝ) ∧
      ((1 / 2 : ℝ) * Real.log (Real.log (x n))) ^ (k n - 1) / ((k n - 1).factorial : ℝ) ≤
        ((1 / 2 : ℝ) ^ (k n - 1)) := by
    filter_upwards [hx₂.eventually_gt_atTop 2, hk.eventually_gt_atTop (4 * Real.exp 1)]
      with n hL₂ hratio
    have hk_ge : 4 * Real.exp 1 * Real.log (Real.log (x n)) < (k n : ℝ) :=
      (lt_div_iff₀ (by linarith)).mp hratio
    have hk_ge4 : (4 : ℝ) < (k n : ℝ) := by
      nlinarith [Real.exp_one_gt_d9]
    have hm_pos : 1 ≤ k n - 1 := by
      have hk3 : 3 < k n := (Nat.cast_lt (α := ℝ)).mp (by
        calc ((3 : ℕ) : ℝ) = 3 := by norm_num
          _ < 4 := by norm_num
          _ < (k n : ℝ) := hk_ge4)
      omega
    have hm_ge_half : (k n : ℝ) / 2 ≤ ((k n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k n), Nat.cast_one]
      linarith
    have hm_stirl := Stirling.le_factorial_stirling (k n - 1)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (2 * Real.pi * (k n - 1 : ℕ)) := by
      refine Real.one_le_sqrt.mpr ?_
      have : (1 : ℝ) ≤ ((k n - 1 : ℕ) : ℝ) := by exact_mod_cast hm_pos
      nlinarith [Real.pi_gt_three]
    have hpow_fac :
        (((k n - 1 : ℕ) : ℝ) / Real.exp 1) ^ (k n - 1) ≤ ((k n - 1).factorial : ℝ) :=
      le_trans (le_mul_of_one_le_left (by positivity) hsqrt_ge1) hm_stirl
    have hbase_le : (1 / 2 : ℝ) * Real.log (Real.log (x n)) ≤
        (1 / 2 : ℝ) * (((k n - 1 : ℕ) : ℝ) / Real.exp 1) := by
      have hdiv : Real.log (Real.log (x n)) ≤ ((k n - 1 : ℕ) : ℝ) / Real.exp 1 := by
        rw [le_div_iff₀ (Real.exp_pos 1)]
        nlinarith
      nlinarith
    refine ⟨by positivity, ?_⟩
    calc ((1 / 2 : ℝ) * Real.log (Real.log (x n))) ^ (k n - 1) / ((k n - 1).factorial : ℝ)
        ≤ ((1 / 2 : ℝ) * (((k n - 1 : ℕ) : ℝ) / Real.exp 1)) ^ (k n - 1) /
            (((k n - 1 : ℕ) : ℝ) / Real.exp 1) ^ (k n - 1) :=
          div_le_div₀ (pow_nonneg (by positivity) _) (pow_le_pow_left₀ (by positivity) hbase_le _)
            (by positivity) hpow_fac
      _ = (1 / 2 : ℝ) ^ (k n - 1) := by
          rw [mul_pow, mul_div_cancel_right₀ _ (by positivity)]
  have hk_tend : Tendsto (fun n : ℕ ↦ k n - 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun N ↦ ?_
    have hev_N : ∀ᶠ n : ℕ in atTop,
        1 < Real.log (Real.log (x n)) ∧
          (N + 1 : ℝ) < (k n : ℝ) / Real.log (Real.log (x n)) :=
      (hx₂.eventually_gt_atTop 1).and (hk.eventually_gt_atTop ((N : ℝ) + 1))
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev_N
    refine ⟨n₀, fun n hn ↦ ?_⟩
    obtain ⟨hL₂, hrat⟩ := hn₀ n hn
    have hk_gt : (N + 1 : ℝ) < (k n : ℝ) := by
      have h1 : (N + 1 : ℝ) * Real.log (Real.log (x n)) < (k n : ℝ) :=
        (lt_div_iff₀ (by linarith)).mp hrat
      nlinarith [(by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
    have hk_nat : N + 1 ≤ k n := by
      have : (N : ℕ) + 1 < k n + 1 := by exact_mod_cast (by linarith : (N + 1 : ℝ) < k n + 1)
      omega
    omega
  have hhalf_tend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (k n - 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hk_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf_tend
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

end PaperLib.AnalyticNumberTheory
