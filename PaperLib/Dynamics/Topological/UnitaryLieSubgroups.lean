module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.Star.Unitary

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Closed Subgroups of Unitary Groups and One-Parameter Subgroups

Self-contained Banach-algebraic Lie theory for closed subgroups of the unitary group
$\mathcal{U}(V)$ on a finite-dimensional complex Hilbert space $V$:

1. **Lie--Trotter product formula**: for any $A, B$ in a complete real normed algebra with
   $\|1\| \le 1$, $\lim_{n \to \infty} (\exp(\tfrac{1}{n} A)\exp(\tfrac{1}{n} B))^n = \exp(A + B)$.
2. **Closed subgroup theorem in $\mathcal{U}(V)$**: for any closed subgroup $L \le \mathcal{U}(V)$,
   its tangent subspace $\mathfrak{l}(L) = \{A \in \mathfrak{u}(V) : \forall t \in \mathbb{R},
   \exp(t A) \in L\}$ is a real Lie subalgebra of $\mathfrak{u}(V)$ whose exponential image
   contains an open neighborhood of $1$ in $L$, and every continuous one-parameter subgroup
   $(\mathbb{R}, +) \to \mathcal{U}(V)$ is $t \mapsto \exp(t A)$ for a unique $A \in
   \mathfrak{u}(V)$.
3. **Hilbert--Schmidt real inner product**: Ad-invariant inner product and orthogonal complements on
   real subspaces of $\mathrm{End}_{\mathbb{C}}(V)$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.Topological.skewAdjointSubmodule`
- `PaperLib.Dynamics.Topological.closedSubgroupLieSubmodule`
- `PaperLib.Dynamics.Topological.opRealInner`
- `PaperLib.Dynamics.Topological.opOrthComp`

## Main results

- `PaperLib.Dynamics.Topological.tendsto_exp_div_mul_exp_div_pow`
- `PaperLib.Dynamics.Topological.commutator_mem_closedSubgroupLieSubmodule`
- `PaperLib.Dynamics.Topological.exp_closedSubgroupLieSubmodule_mem_nhds_one`
- `PaperLib.Dynamics.Topological.exists_eq_exp_smul_of_continuous_hom`

## References

- B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Graduate Texts in
  Mathematics **222**, Springer, 2015, Chapters 2--3, DOI: `10.1007/978-3-319-13467-3`.
- K. H. Hofmann and S. A. Morris, *The Structure of Compact Groups*, 4th ed., de Gruyter Studies
  in Mathematics **25**, De Gruyter, 2020, DOI: `10.1515/9783110695991`.
-/

public section

open Filter Function Set Topology NormedSpace
open scoped BigOperators InnerProductSpace Matrix Real

namespace PaperLib.Dynamics.Topological

/-! ### Section 1: Lie--Trotter Product Formula in a Complete Real Normed Algebra -/

section LieTrotter

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

private lemma exp_nsmul_eq_pow (x : 𝔸) :
    ∀ n : ℕ, NormedSpace.exp ((n : ℝ) • x) = NormedSpace.exp x ^ n
  | 0 => by simp
  | n + 1 => by
      let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul,
        NormedSpace.exp_add_of_commute ((Commute.refl x).smul_left _),
        exp_nsmul_eq_pow x n, pow_succ]

omit [CompleteSpace 𝔸] in
private lemma norm_exp_le_of_norm_one_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hterm : ∀ n : ℕ, ‖((n.factorial : ℝ)⁻¹) • x ^ n‖ ≤
      ‖x‖ ^ n / (n.factorial : ℝ) := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), inv_mul_eq_div]
    rcases n with _ | n
    · simpa using h1
    · exact div_le_div_of_nonneg_right (norm_pow_le' x (Nat.succ_pos n)) (Nat.cast_nonneg _)
  have hsum : Summable (fun n : ℕ ↦ ‖((n.factorial : ℝ)⁻¹) • x ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (Real.summable_pow_div_factorial ‖x‖)
  rw [NormedSpace.exp_eq_tsum ℝ]
  calc ‖∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • x ^ n‖
      ≤ ∑' n : ℕ, ‖((n.factorial : ℝ)⁻¹) • x ^ n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, ‖x‖ ^ n / (n.factorial : ℝ) :=
        hsum.tsum_le_tsum hterm (Real.summable_pow_div_factorial ‖x‖)
    _ = Real.exp ‖x‖ := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
        simp [smul_eq_mul, inv_mul_eq_div]

private lemma norm_exp_sub_one_sub_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hsum : Summable (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • x ^ n) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), inv_mul_eq_div]
    rcases n with _ | n
    · simpa using h1
    · exact div_le_div_of_nonneg_right (norm_pow_le' x (Nat.succ_pos n)) (Nat.cast_nonneg _)
  have hsplit : NormedSpace.exp x =
      (1 + x) + ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    change ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • x ^ n = _
    rw [← hsum.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  rw [hsplit, add_sub_cancel_left]
  have hbound : ∀ k : ℕ,
      ‖(((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2)‖ ≤
        ‖x‖ ^ 2 * (‖x‖ ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
    have hpow : ‖x ^ (k + 2)‖ ≤ ‖x‖ ^ (k + 2) := norm_pow_le' x (by omega)
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hinv : (((k + 2).factorial : ℝ)⁻¹) ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hfac
    calc (((k + 2).factorial : ℝ)⁻¹) * ‖x ^ (k + 2)‖
        ≤ (k.factorial : ℝ)⁻¹ * ‖x‖ ^ (k + 2) :=
          mul_le_mul hinv hpow (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ‖x‖ ^ 2 * (‖x‖ ^ k / (k.factorial : ℝ)) := by
          rw [pow_add]; ring
  have hsum2 : Summable (fun k : ℕ ↦ ‖(((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
      ((Real.summable_pow_div_factorial ‖x‖).mul_left (‖x‖ ^ 2))
  calc ‖∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2)‖
      ≤ ∑' k : ℕ, ‖(((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2)‖ := norm_tsum_le_tsum_norm hsum2
    _ ≤ ∑' k : ℕ, ‖x‖ ^ 2 * (‖x‖ ^ k / (k.factorial : ℝ)) :=
        hsum2.tsum_le_tsum hbound ((Real.summable_pow_div_factorial ‖x‖).mul_left (‖x‖ ^ 2))
    _ = ‖x‖ ^ 2 * Real.exp ‖x‖ := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
        simp [smul_eq_mul, inv_mul_eq_div]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private lemma norm_pow_sub_pow_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) {x y : 𝔸} {M : ℝ} (hx : ‖x‖ ≤ M)
    (hy : ‖y‖ ≤ M) (hM : 1 ≤ M) :
    ∀ n : ℕ, ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * M ^ n * ‖x - y‖
  | 0 => by simp
  | n + 1 => by
    have hsplit : x ^ (n + 1) - y ^ (n + 1) = (x - y) * x ^ n + y * (x ^ n - y ^ n) := by
      simp only [pow_succ', sub_mul, mul_sub]; abel
    have hM0 : 0 ≤ M := by linarith
    have hxn : ‖x ^ n‖ ≤ M ^ (n + 1) := by
      rcases n with _ | n
      · simpa using h1.trans hM
      · calc ‖x ^ (n + 1)‖ ≤ ‖x‖ ^ (n + 1) := norm_pow_le' x (Nat.succ_pos n)
          _ ≤ M ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hx (n + 1)
          _ ≤ M ^ (n + 1) * M := le_mul_of_one_le_right (pow_nonneg hM0 (n + 1)) hM
          _ = M ^ (n + 2) := (pow_succ M (n + 1)).symm
    have h1' : ‖(x - y) * x ^ n‖ ≤ M ^ (n + 1) * ‖x - y‖ := by
      calc ‖(x - y) * x ^ n‖ ≤ ‖x - y‖ * ‖x ^ n‖ := norm_mul_le _ _
        _ ≤ ‖x - y‖ * M ^ (n + 1) := mul_le_mul_of_nonneg_left hxn (norm_nonneg _)
        _ = M ^ (n + 1) * ‖x - y‖ := mul_comm _ _
    have h2 : ‖y * (x ^ n - y ^ n)‖ ≤ (n : ℝ) * M ^ (n + 1) * ‖x - y‖ := by
      calc ‖y * (x ^ n - y ^ n)‖ ≤ ‖y‖ * ‖x ^ n - y ^ n‖ := norm_mul_le _ _
        _ ≤ M * ((n : ℝ) * M ^ n * ‖x - y‖) :=
            mul_le_mul hy (norm_pow_sub_pow_le h1 hx hy hM n) (norm_nonneg _) hM0
        _ = (n : ℝ) * M ^ (n + 1) * ‖x - y‖ := by rw [pow_succ']; ring
    calc ‖x ^ (n + 1) - y ^ (n + 1)‖
        ≤ ‖(x - y) * x ^ n‖ + ‖y * (x ^ n - y ^ n)‖ := hsplit ▸ norm_add_le _ _
      _ ≤ M ^ (n + 1) * ‖x - y‖ + (n : ℝ) * M ^ (n + 1) * ‖x - y‖ := add_le_add h1' h2
      _ = ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * ‖x - y‖ := by push_cast; ring

/-- **Lie--Trotter product formula** in a complete real normed algebra with `‖1‖ ≤ 1`: for any
$A, B \in \mathcal{A}$, $\lim_{n \to \infty} (\exp(\frac{1}{n} A)\exp(\frac{1}{n} B))^n =
\exp(A + B)$. -/
theorem tendsto_exp_div_mul_exp_div_pow (h1 : ‖(1 : 𝔸)‖ ≤ 1) (A B : 𝔸) :
    Tendsto
      (fun n : ℕ ↦
        (NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B)) ^ n)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  let R : ℝ := ‖A‖ + ‖B‖
  have hR0 : 0 ≤ R := by positivity
  let C : ℝ := Real.exp R * (‖A‖ * ‖B‖ + (1 + ‖A‖) * ‖B‖ ^ 2 * Real.exp ‖B‖ +
    ‖A‖ ^ 2 * Real.exp ‖A‖ * (1 + ‖B‖) +
    ‖A‖ ^ 2 * Real.exp ‖A‖ * (‖B‖ ^ 2 * Real.exp ‖B‖) +
    (‖A‖ + ‖B‖) ^ 2 * Real.exp R)
  have hlim : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hinv_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
  let a : 𝔸 := ((n : ℝ)⁻¹) • A
  let b : 𝔸 := ((n : ℝ)⁻¹) • B
  let X : 𝔸 := NormedSpace.exp a * NormedSpace.exp b
  let Y : 𝔸 := NormedSpace.exp (a + b)
  have hYn : Y ^ n = NormedSpace.exp (A + B) := by
    change (NormedSpace.exp (a + b)) ^ n = NormedSpace.exp (A + B)
    rw [← exp_nsmul_eq_pow]
    congr 1
    rw [← smul_add, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  rw [← hYn]
  let M : ℝ := Real.exp (R / (n : ℝ))
  have hM1 : 1 ≤ M := Real.one_le_exp (div_nonneg hR0 hn_pos.le)
  have hMn : M ^ n = Real.exp R := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne']
  have ha_norm : ‖a‖ = (n : ℝ)⁻¹ * ‖A‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv_nonneg]
  have hb_norm : ‖b‖ = (n : ℝ)⁻¹ * ‖B‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv_nonneg]
  have hX_le : ‖X‖ ≤ M := by
    calc ‖X‖ ≤ ‖NormedSpace.exp a‖ * ‖NormedSpace.exp b‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖a‖ * Real.exp ‖b‖ :=
          mul_le_mul (norm_exp_le_of_norm_one_le h1 a) (norm_exp_le_of_norm_one_le h1 b)
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (‖a‖ + ‖b‖) := (Real.exp_add _ _).symm
      _ = M := by congr 1; rw [ha_norm, hb_norm]; ring
  have hY_le : ‖Y‖ ≤ M := by
    refine (norm_exp_le_of_norm_one_le h1 (a + b)).trans (Real.exp_le_exp.mpr ?_)
    calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ = R / (n : ℝ) := by rw [ha_norm, hb_norm]; ring
  have hpow_le := norm_pow_sub_pow_le h1 hX_le hY_le hM1 n
  rw [hMn] at hpow_le
  let ra : 𝔸 := NormedSpace.exp a - (1 + a)
  let rb : 𝔸 := NormedSpace.exp b - (1 + b)
  let rab : 𝔸 := NormedSpace.exp (a + b) - (1 + (a + b))
  have hXY_eq : X - Y =
      a * b + ((1 : 𝔸) + a) * rb + ra * ((1 : 𝔸) + b) + ra * rb - rab := by
    have h1a : NormedSpace.exp a = 1 + a + ra := by simp [ra]
    have h2b : NormedSpace.exp b = 1 + b + rb := by simp [rb]
    have h3ab : NormedSpace.exp (a + b) = 1 + (a + b) + rab := by simp [rab]
    change NormedSpace.exp a * NormedSpace.exp b - NormedSpace.exp (a + b) = _
    rw [h1a, h2b, h3ab]
    noncomm_ring
  have hra_le : ‖ra‖ ≤ (n : ℝ)⁻¹ ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖) := by
    refine (norm_exp_sub_one_sub_le h1 a).trans ?_
    rw [ha_norm, mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_of_le_one_left (norm_nonneg _) hinv_le1)) (by positivity))
      (by positivity)
  have hrb_le : ‖rb‖ ≤ (n : ℝ)⁻¹ ^ 2 * (‖B‖ ^ 2 * Real.exp ‖B‖) := by
    refine (norm_exp_sub_one_sub_le h1 b).trans ?_
    rw [hb_norm, mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_of_le_one_left (norm_nonneg _) hinv_le1)) (by positivity))
      (by positivity)
  have hrab_le : ‖rab‖ ≤ (n : ℝ)⁻¹ ^ 2 * ((‖A‖ + ‖B‖) ^ 2 * Real.exp R) := by
    refine (norm_exp_sub_one_sub_le h1 (a + b)).trans ?_
    have hab_norm : ‖a + b‖ ≤ (n : ℝ)⁻¹ * (‖A‖ + ‖B‖) := by
      calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
        _ = (n : ℝ)⁻¹ * (‖A‖ + ‖B‖) := by rw [ha_norm, hb_norm]; ring
    have hab_leR : ‖a + b‖ ≤ R := hab_norm.trans (mul_le_of_le_one_left hR0 hinv_le1)
    calc ‖a + b‖ ^ 2 * Real.exp ‖a + b‖
        ≤ ((n : ℝ)⁻¹ * (‖A‖ + ‖B‖)) ^ 2 * Real.exp R :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hab_norm 2) (Real.exp_le_exp.mpr hab_leR)
            (Real.exp_pos _).le (by positivity)
      _ = (n : ℝ)⁻¹ ^ 2 * ((‖A‖ + ‖B‖) ^ 2 * Real.exp R) := by ring
  have h1a : ‖(1 : 𝔸) + a‖ ≤ 1 + ‖A‖ := by
    calc ‖(1 : 𝔸) + a‖ ≤ ‖(1 : 𝔸)‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 1 + ‖A‖ := by
          rw [ha_norm]
          exact add_le_add h1 (mul_le_of_le_one_left (norm_nonneg _) hinv_le1)
  have h1b : ‖(1 : 𝔸) + b‖ ≤ 1 + ‖B‖ := by
    calc ‖(1 : 𝔸) + b‖ ≤ ‖(1 : 𝔸)‖ + ‖b‖ := norm_add_le _ _
      _ ≤ 1 + ‖B‖ := by
          rw [hb_norm]
          exact add_le_add h1 (mul_le_of_le_one_left (norm_nonneg _) hinv_le1)
  have hXY_norm : ‖X - Y‖ ≤ (n : ℝ)⁻¹ ^ 2 *
      (‖A‖ * ‖B‖ + (1 + ‖A‖) * ‖B‖ ^ 2 * Real.exp ‖B‖ +
        ‖A‖ ^ 2 * Real.exp ‖A‖ * (1 + ‖B‖) +
        ‖A‖ ^ 2 * Real.exp ‖A‖ * (‖B‖ ^ 2 * Real.exp ‖B‖) +
        (‖A‖ + ‖B‖) ^ 2 * Real.exp R) := by
    rw [hXY_eq]
    have t1 : ‖a * b‖ ≤ (n : ℝ)⁻¹ ^ 2 * (‖A‖ * ‖B‖) := by
      calc ‖a * b‖ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
        _ = (n : ℝ)⁻¹ ^ 2 * (‖A‖ * ‖B‖) := by rw [ha_norm, hb_norm]; ring
    have t2 : ‖((1 : 𝔸) + a) * rb‖ ≤ (n : ℝ)⁻¹ ^ 2 * ((1 + ‖A‖) * ‖B‖ ^ 2 * Real.exp ‖B‖) := by
      calc ‖((1 : 𝔸) + a) * rb‖ ≤ ‖(1 : 𝔸) + a‖ * ‖rb‖ := norm_mul_le _ _
        _ ≤ (1 + ‖A‖) * ((n : ℝ)⁻¹ ^ 2 * (‖B‖ ^ 2 * Real.exp ‖B‖)) :=
            mul_le_mul h1a hrb_le (norm_nonneg _) (by positivity)
        _ = (n : ℝ)⁻¹ ^ 2 * ((1 + ‖A‖) * ‖B‖ ^ 2 * Real.exp ‖B‖) := by ring
    have t3 : ‖ra * ((1 : 𝔸) + b)‖ ≤ (n : ℝ)⁻¹ ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖ * (1 + ‖B‖)) := by
      calc ‖ra * ((1 : 𝔸) + b)‖ ≤ ‖ra‖ * ‖(1 : 𝔸) + b‖ := norm_mul_le _ _
        _ ≤ ((n : ℝ)⁻¹ ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖)) * (1 + ‖B‖) :=
            mul_le_mul hra_le h1b (norm_nonneg _) (by positivity)
        _ = (n : ℝ)⁻¹ ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖ * (1 + ‖B‖)) := by ring
    have t4 : ‖ra * rb‖ ≤
        (n : ℝ)⁻¹ ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖ * (‖B‖ ^ 2 * Real.exp ‖B‖)) := by
      have hsq : (n : ℝ)⁻¹ ^ 2 ≤ 1 := by nlinarith
      calc ‖ra * rb‖ ≤ ‖ra‖ * ‖rb‖ := norm_mul_le _ _
        _ ≤ ((n : ℝ)⁻¹ ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖)) *
              ((n : ℝ)⁻¹ ^ 2 * (‖B‖ ^ 2 * Real.exp ‖B‖)) :=
            mul_le_mul hra_le hrb_le (norm_nonneg _) (by positivity)
        _ ≤ ((n : ℝ)⁻¹ ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖)) * (1 * (‖B‖ ^ 2 * Real.exp ‖B‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = (n : ℝ)⁻¹ ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖ * (‖B‖ ^ 2 * Real.exp ‖B‖)) := by ring
    have htri1 := norm_sub_le (a * b + ((1 : 𝔸) + a) * rb + ra * ((1 : 𝔸) + b) + ra * rb) rab
    have htri2 := norm_add_le (a * b + ((1 : 𝔸) + a) * rb + ra * ((1 : 𝔸) + b)) (ra * rb)
    have htri3 := norm_add_le (a * b + ((1 : 𝔸) + a) * rb) (ra * ((1 : 𝔸) + b))
    have htri4 := norm_add_le (a * b) (((1 : 𝔸) + a) * rb)
    linarith
  calc ‖X ^ n - Y ^ n‖
      ≤ (n : ℝ) * Real.exp R * ‖X - Y‖ := hpow_le
    _ ≤ (n : ℝ) * Real.exp R * ((n : ℝ)⁻¹ ^ 2 *
          (‖A‖ * ‖B‖ + (1 + ‖A‖) * ‖B‖ ^ 2 * Real.exp ‖B‖ +
            ‖A‖ ^ 2 * Real.exp ‖A‖ * (1 + ‖B‖) +
            ‖A‖ ^ 2 * Real.exp ‖A‖ * (‖B‖ ^ 2 * Real.exp ‖B‖) +
            (‖A‖ + ‖B‖) ^ 2 * Real.exp R)) :=
        mul_le_mul_of_nonneg_left hXY_norm (by positivity)
    _ = C / (n : ℝ) := by
        dsimp only [C]
        field_simp [hn_pos.ne']

end LieTrotter

/-! ### Section 2: Skew-Adjoint Operators, Closed Subgroup Theorem, and One-Parameter Subgroups -/

section ClosedUnitarySubgroup

private lemma star_real_smul_op {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (t : ℝ) (A : V →L[ℂ] V) :
    star (t • A) = t • star A := by
  have h : (t • A : V →L[ℂ] V) = ((t : ℂ) • A) := rfl
  rw [h, star_smul, Complex.star_def, Complex.conj_ofReal]
  rfl

private lemma exp_mem_unitary_of_star_neg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {A : V →L[ℂ] V} (hA : star A = -A) :
    NormedSpace.exp A ∈ unitary (V →L[ℂ] V) := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hA)

/-- The real subspace $\mathfrak{u}(V) = \{A \in \mathrm{End}_{\mathbb{C}}(V) : A^\dagger = -A\}$
of skew-adjoint continuous linear operators on a complex Hilbert space $V$. -/
def skewAdjointSubmodule (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] : Submodule ℝ (V →L[ℂ] V) where
  carrier := {A : V →L[ℂ] V | star A = -A}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change star (a + b) = -(a + b)
    have ha' : star a = -a := ha
    have hb' : star b = -b := hb
    rw [star_add, ha', hb']; abel
  smul_mem' c A hA := by
    change star (c • A) = -(c • A)
    have hA' : star A = -A := hA
    rw [star_real_smul_op, hA', smul_neg]

/-- Membership characterization for `skewAdjointSubmodule`. -/
@[simp]
theorem mem_skewAdjointSubmodule_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {A : V →L[ℂ] V} :
    A ∈ skewAdjointSubmodule V ↔ star A = -A := Iff.rfl

private def selfAdjointSubmodule (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] : Submodule ℝ (V →L[ℂ] V) where
  carrier := {H : V →L[ℂ] V | star H = H}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change star (a + b) = a + b
    have ha' : star a = a := ha
    have hb' : star b = b := hb
    rw [star_add, ha', hb']
  smul_mem' c H hH := by
    change star (c • H) = c • H
    have hH' : star H = H := hH
    rw [star_real_smul_op, hH']

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

omit [FiniteDimensional ℂ V] in
private lemma isClosed_val_image_subgroup (L : Subgroup (unitary (V →L[ℂ] V)))
    (hL : IsClosed (L : Set (unitary (V →L[ℂ] V)))) :
    IsClosed ((Subtype.val : unitary (V →L[ℂ] V) → (V →L[ℂ] V)) '' (L : Set _)) := by
  have hun : IsClosed (unitary (V →L[ℂ] V) : Set (V →L[ℂ] V)) := by
    have heq : (unitary (V →L[ℂ] V) : Set (V →L[ℂ] V)) =
        {U | star U * U = 1} ∩ {U | U * star U = 1} := by
      ext U; simp [Unitary.mem_iff]
    rw [heq]
    exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  exact hun.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hL

/-- The tangent Lie algebra
$\mathfrak{l}(L) = \{A \in \mathfrak{u}(V) : \forall t \in \mathbb{R},\; \exp(t A) \in L\}$
of a closed subgroup $L \le \mathcal{U}(V)$. -/
def closedSubgroupLieSubmodule (L : Subgroup (unitary (V →L[ℂ] V)))
    (hL : IsClosed (L : Set (unitary (V →L[ℂ] V)))) : Submodule ℝ (V →L[ℂ] V) where
  carrier := {A : V →L[ℂ] V |
    star A = -A ∧ ∀ t : ℝ, NormedSpace.exp (t • A) ∈
      (Subtype.val : unitary (V →L[ℂ] V) → (V →L[ℂ] V)) '' (L : Set _)}
  zero_mem' := ⟨by simp, fun t ↦ ⟨1, L.one_mem, by simp⟩⟩
  add_mem' {A B} hA hB := by
    refine ⟨by rw [star_add, hA.1, hB.1]; abel, fun t ↦ ?_⟩
    have hcl := isClosed_val_image_subgroup L hL
    have hlim := tendsto_exp_div_mul_exp_div_pow
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := V)) (t • A) (t • B)
    rw [← smul_add] at hlim
    refine hcl.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    obtain ⟨uA, huAL, huAeq⟩ := hA.2 ((n : ℝ)⁻¹ * t)
    obtain ⟨uB, huBL, huBeq⟩ := hB.2 ((n : ℝ)⁻¹ * t)
    refine ⟨(uA * uB) ^ n, L.pow_mem (L.mul_mem huAL huBL) n, ?_⟩
    simp only [SubmonoidClass.coe_pow, Submonoid.coe_mul, huAeq, huBeq, smul_smul]
  smul_mem' c A hA := by
    refine ⟨by rw [star_real_smul_op, hA.1, smul_neg], fun t ↦ ?_⟩
    rw [smul_smul]
    exact hA.2 (t * c)

omit [FiniteDimensional ℂ V] in
/-- Membership characterization for `closedSubgroupLieSubmodule`. -/
theorem mem_closedSubgroupLieSubmodule_iff {L : Subgroup (unitary (V →L[ℂ] V))}
    (hL : IsClosed (L : Set (unitary (V →L[ℂ] V)))) {A : V →L[ℂ] V} :
    A ∈ closedSubgroupLieSubmodule L hL ↔
      star A = -A ∧ ∀ t : ℝ, NormedSpace.exp (t • A) ∈
        (Subtype.val : unitary (V →L[ℂ] V) → (V →L[ℂ] V)) '' (L : Set _) :=
  Iff.rfl

/-- The tangent space `closedSubgroupLieSubmodule L hL` is closed under the operator commutator
$[A, B] = A B - B A$. -/
theorem commutator_mem_closedSubgroupLieSubmodule {L : Subgroup (unitary (V →L[ℂ] V))}
    (hL : IsClosed (L : Set (unitary (V →L[ℂ] V)))) {A B : V →L[ℂ] V}
    (hA : A ∈ closedSubgroupLieSubmodule L hL) (hB : B ∈ closedSubgroupLieSubmodule L hL) :
    A * B - B * A ∈ closedSubgroupLieSubmodule L hL := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  have _ : FiniteDimensional ℝ (V →L[ℂ] V) := FiniteDimensional.trans ℝ ℂ (V →L[ℂ] V)
  let 𝔏 := closedSubgroupLieSubmodule L hL
  have hconj : ∀ s : ℝ, NormedSpace.exp (s • A) * B * NormedSpace.exp ((-s) • A) ∈ 𝔏 := fun s ↦ by
    have hinv : NormedSpace.exp (s • A) * NormedSpace.exp ((-s) • A) = 1 := by
      rw [← NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left _ |>.smul_right _),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    have hinv' : NormedSpace.exp ((-s) • A) * NormedSpace.exp (s • A) = 1 := by
      rw [← NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left _ |>.smul_right _),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    have hstar : star (NormedSpace.exp (s • A) * B * NormedSpace.exp ((-s) • A)) =
        -(NormedSpace.exp (s • A) * B * NormedSpace.exp ((-s) • A)) := by
      rw [star_mul, star_mul, NormedSpace.star_exp, NormedSpace.star_exp,
        star_real_smul_op, star_real_smul_op, hA.1, hB.1, smul_neg, smul_neg,
        neg_smul, neg_neg]
      noncomm_ring
    refine ⟨hstar, fun t ↦ ?_⟩
    let uA_unit : (V →L[ℂ] V)ˣ :=
      ⟨NormedSpace.exp (s • A), NormedSpace.exp ((-s) • A), hinv, hinv'⟩
    have hexp_conj :
        NormedSpace.exp (t • (NormedSpace.exp (s • A) * B * NormedSpace.exp ((-s) • A))) =
          NormedSpace.exp (s • A) * NormedSpace.exp (t • B) * NormedSpace.exp ((-s) • A) := by
      have hsmul : t • (NormedSpace.exp (s • A) * B * NormedSpace.exp ((-s) • A)) =
          (uA_unit : V →L[ℂ] V) * (t • B) * (↑uA_unit⁻¹ : V →L[ℂ] V) := by
        simp [uA_unit, mul_assoc]
      rw [hsmul]
      exact NormedSpace.exp_units_conj uA_unit (t • B)
    rw [hexp_conj]
    obtain ⟨u1, hu1L, hu1eq⟩ := hA.2 s
    obtain ⟨u2, hu2L, hu2eq⟩ := hB.2 t
    obtain ⟨u3, hu3L, hu3eq⟩ := hA.2 (-s)
    exact ⟨u1 * u2 * u3, L.mul_mem (L.mul_mem hu1L hu2L) hu3L, by
      simp [Submonoid.coe_mul, hu1eq, hu2eq, hu3eq]⟩
  have hderiv : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) * B * NormedSpace.exp ((-s) • A))
      (A * B - B * A) 0 := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) A 0 := by
      simpa using hasDerivAt_exp_smul_const A (0 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A)) (-A) 0 := by
      have := hasDerivAt_exp_smul_const (-A) (0 : ℝ)
      simpa [neg_smul, smul_neg] using this
    have hd := (hd1.mul_const B).mul hd2
    have hfun : ((fun s : ℝ ↦ NormedSpace.exp (s • A) * B) *
        (fun s : ℝ ↦ NormedSpace.exp ((-s) • A))) =
        (fun s : ℝ ↦ NormedSpace.exp (s • A) * B * NormedSpace.exp ((-s) • A)) := rfl
    rw [hfun] at hd
    simpa [sub_eq_add_neg] using hd
  have hslope : Tendsto
      (fun s : ℝ ↦ s⁻¹ • (NormedSpace.exp (s • A) * B * NormedSpace.exp ((-s) • A) - B))
      (𝓝[≠] 0) (𝓝 (A * B - B * A)) := by
    have := hderiv.tendsto_slope_zero
    simpa [slope_def_module] using this
  have hcl : IsClosed (𝔏 : Set (V →L[ℂ] V)) := Submodule.isClosed_of_finiteDimensional 𝔏
  exact hcl.mem_of_tendsto hslope (Eventually.of_forall fun s ↦
    𝔏.smul_mem s⁻¹ (𝔏.sub_mem (hconj s) hB))

/-! #### Ad-invariant inner product and orthogonal complements on `V →L[ℂ] V` -/

/-- The Hilbert--Schmidt real inner product
$\langle A, B \rangle = \mathrm{Re}\,\mathrm{Tr}(A^\dagger B)$ on $\mathrm{End}_{\mathbb{C}}(V)$. -/
noncomputable def opRealInner (A B : V →L[ℂ] V) : ℝ :=
  RCLike.re (LinearMap.trace ℂ V (ContinuousLinearMap.toLinearMap (star A * B)))

/-- Basis formula for `opRealInner`:
$\langle A, B \rangle = \sum_i \mathrm{Re}\langle A b_i, B b_i \rangle$. -/
theorem opRealInner_eq_sum_stdOrthonormalBasis (A B : V →L[ℂ] V) :
    opRealInner A B =
      ∑ i : Fin (Module.finrank ℂ V),
        RCLike.re ⟪A (stdOrthonormalBasis ℂ V i), B (stdOrthonormalBasis ℂ V i)⟫_ℂ := by
  let b := stdOrthonormalBasis ℂ V
  rw [opRealInner, LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, b.repr_apply_apply]
  change RCLike.re ⟪b i, (ContinuousLinearMap.adjoint A) (B (b i))⟫_ℂ =
    RCLike.re ⟪A (b i), B (b i)⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- Symmetry of the Hilbert--Schmidt real inner product `opRealInner`. -/
theorem opRealInner_symm (A B : V →L[ℂ] V) : opRealInner A B = opRealInner B A := by
  rw [opRealInner_eq_sum_stdOrthonormalBasis, opRealInner_eq_sum_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ ↦ inner_re_symm _ _

omit [FiniteDimensional ℂ V] in
/-- Right additivity of `opRealInner`. -/
theorem opRealInner_add_right (A B C : V →L[ℂ] V) :
    opRealInner A (B + C) = opRealInner A B + opRealInner A C := by
  simp only [opRealInner, mul_add]
  change RCLike.re (LinearMap.trace ℂ V ((star A * B).toLinearMap + (star A * C).toLinearMap)) = _
  rw [map_add, map_add]

/-- Right real homogeneity of `opRealInner`. -/
theorem opRealInner_smul_right (c : ℝ) (A B : V →L[ℂ] V) :
    opRealInner A (c • B) = c * opRealInner A B := by
  rw [opRealInner_eq_sum_stdOrthonormalBasis, opRealInner_eq_sum_stdOrthonormalBasis,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change RCLike.re ⟪A (stdOrthonormalBasis ℂ V i), (c : ℂ) • B (stdOrthonormalBasis ℂ V i)⟫_ℂ = _
  rw [inner_smul_right]
  exact Complex.re_ofReal_mul c _

omit [FiniteDimensional ℂ V] [CompleteSpace V] in
private lemma re_inner_self_eq_norm_sq (v : V) : RCLike.re ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]

/-- Nonnegativity of `opRealInner A A`. -/
theorem opRealInner_self_nonneg (A : V →L[ℂ] V) : 0 ≤ opRealInner A A := by
  rw [opRealInner_eq_sum_stdOrthonormalBasis]
  exact Finset.sum_nonneg fun i _ ↦ by rw [re_inner_self_eq_norm_sq]; exact sq_nonneg _

/-- Positive definiteness of `opRealInner`. -/
theorem opRealInner_self_eq_zero_iff (A : V →L[ℂ] V) : opRealInner A A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, opRealInner]⟩
  rw [opRealInner_eq_sum_stdOrthonormalBasis] at h
  have h0 : ∀ i, ‖A (stdOrthonormalBasis ℂ V i)‖ ^ 2 = 0 := fun i ↦ by
    have hnonneg : ∀ j ∈ Finset.univ,
        0 ≤ RCLike.re ⟪A (stdOrthonormalBasis ℂ V j), A (stdOrthonormalBasis ℂ V j)⟫_ℂ :=
      fun j _ ↦ by rw [re_inner_self_eq_norm_sq]; exact sq_nonneg _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    rwa [re_inner_self_eq_norm_sq] at hi
  ext v
  have hv := (stdOrthonormalBasis ℂ V).sum_repr v
  rw [← hv, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 i)), smul_zero]

omit [FiniteDimensional ℂ V] in
/-- $\mathrm{ad}$-invariance of `opRealInner` for skew-adjoint operators:
$\langle [A, B], C \rangle + \langle B, [A, C] \rangle = 0$. -/
theorem opRealInner_commutator_skew {A B C : V →L[ℂ] V}
    (hA : star A = -A) (hB : star B = -B) :
    opRealInner (A * B - B * A) C + opRealInner B (A * C - C * A) = 0 := by
  simp only [opRealInner]
  have h1 : star (A * B - B * A) = -(A * B - B * A) := by
    rw [star_sub, star_mul, star_mul, hA, hB]; noncomm_ring
  rw [h1, hB]
  have htr : LinearMap.trace ℂ V (ContinuousLinearMap.toLinearMap (-(A * B - B * A) * C)) +
      LinearMap.trace ℂ V (ContinuousLinearMap.toLinearMap (-B * (A * C - C * A))) = 0 := by
    rw [← map_add]
    have hsplit : ContinuousLinearMap.toLinearMap (-(A * B - B * A) * C) +
        ContinuousLinearMap.toLinearMap (-B * (A * C - C * A)) =
        (B.toLinearMap * C.toLinearMap) * A.toLinearMap -
          A.toLinearMap * (B.toLinearMap * C.toLinearMap) := by
      ext v; simp [sub_eq_add_neg]; abel
    rw [hsplit, map_sub, LinearMap.trace_mul_comm, sub_self]
  rw [← map_add, htr, map_zero]

/-- Orthogonal complement of `K` inside `M` with respect to `opRealInner`. -/
noncomputable def opOrthComp (K M : Submodule ℝ (V →L[ℂ] V)) : Submodule ℝ (V →L[ℂ] V) where
  carrier := {B | B ∈ M ∧ ∀ A ∈ K, opRealInner A B = 0}
  zero_mem' := ⟨M.zero_mem, fun _ _ ↦ by simp [opRealInner]⟩
  add_mem' hB₁ hB₂ := ⟨M.add_mem hB₁.1 hB₂.1, fun A hA ↦ by
    rw [opRealInner_add_right, hB₁.2 A hA, hB₂.2 A hA, add_zero]⟩
  smul_mem' c B hB := ⟨M.smul_mem c hB.1, fun A hA ↦ by
    rw [opRealInner_smul_right, hB.2 A hA, mul_zero]⟩

/-- Membership characterization of `opOrthComp K M`. -/
theorem mem_opOrthComp_iff {K M : Submodule ℝ (V →L[ℂ] V)} {B : V →L[ℂ] V} :
    B ∈ opOrthComp K M ↔ B ∈ M ∧ ∀ A ∈ K, opRealInner A B = 0 :=
  Iff.rfl

/-- `K` and `opOrthComp K M` intersect trivially. -/
theorem inf_opOrthComp_eq_bot {K M : Submodule ℝ (V →L[ℂ] V)} :
    K ⊓ opOrthComp K M = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  exact (opRealInner_self_eq_zero_iff A).mp (hA.2.2 A hA.1)

/-- Orthogonal decomposition `K ⊔ opOrthComp K M = M` when `K ≤ M`. -/
theorem sup_opOrthComp_eq {K M : Submodule ℝ (V →L[ℂ] V)} (hKM : K ≤ M) :
    K ⊔ opOrthComp K M = M := by
  have _ : FiniteDimensional ℝ (V →L[ℂ] V) := FiniteDimensional.trans ℝ ℂ (V →L[ℂ] V)
  let φ : M →ₗ[ℝ] Module.Dual ℝ K :=
    { toFun := fun B ↦
        { toFun := fun A ↦ opRealInner A.1 B.1
          map_add' := fun A₁ A₂ ↦ by
            rw [Submodule.coe_add, opRealInner_symm, opRealInner_add_right,
              opRealInner_symm B.1 A₁.1, opRealInner_symm B.1 A₂.1]
          map_smul' := fun c A ↦ by
            rw [SetLike.val_smul, opRealInner_symm, opRealInner_smul_right,
              opRealInner_symm]; rfl }
      map_add' := fun B₁ B₂ ↦ by ext A; exact opRealInner_add_right A.1 B₁.1 B₂.1
      map_smul' := fun c B ↦ by ext A; exact opRealInner_smul_right c A.1 B.1 }
  have hker_le : Module.finrank ℝ (LinearMap.ker φ) ≤ Module.finrank ℝ (opOrthComp K M) := by
    let incl : LinearMap.ker φ →ₗ[ℝ] opOrthComp K M :=
      { toFun := fun B ↦ ⟨B.1.1, B.1.2, fun A hA ↦ LinearMap.congr_fun B.2 ⟨A, hA⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective incl := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : opOrthComp K M → V →L[ℂ] V) hxy))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hrange_le : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ K := by
    calc Module.finrank ℝ (LinearMap.range φ)
        ≤ Module.finrank ℝ (Module.Dual ℝ K) := Submodule.finrank_le _
      _ = Module.finrank ℝ K := Subspace.dual_finrank_eq
  have hsum_rk := LinearMap.finrank_range_add_finrank_ker φ
  have hle_M : K ⊔ opOrthComp K M ≤ M := sup_le hKM fun _ h ↦ h.1
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq K (opOrthComp K M)
  rw [inf_opOrthComp_eq_bot, finrank_bot, add_zero] at hinf
  exact Submodule.eq_of_le_of_finrank_le hle_M (by omega)

/-! #### Local exponential-log homeomorphism and Cartan's Closed Subgroup Theorem -/

omit [FiniteDimensional ℂ V] in
private noncomputable def expLocalHomeo :
    OpenPartialHomeomorph (V →L[ℂ] V) (V →L[ℂ] V) :=
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := V →L[ℂ] V)).toOpenPartialHomeomorph
    NormedSpace.exp (f' := ContinuousLinearEquiv.refl ℝ (V →L[ℂ] V))

omit [FiniteDimensional ℂ V] in
private lemma expLocalHomeo_coe :
    (expLocalHomeo (V := V) : (V →L[ℂ] V) → (V →L[ℂ] V)) = NormedSpace.exp := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := V →L[ℂ] V)).toOpenPartialHomeomorph_coe
    (f := NormedSpace.exp) (f' := ContinuousLinearEquiv.refl ℝ (V →L[ℂ] V))

omit [FiniteDimensional ℂ V] in
private lemma zero_mem_expLocalHomeo_source :
    (0 : V →L[ℂ] V) ∈ (expLocalHomeo (V := V)).source := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := V →L[ℂ] V)).mem_toOpenPartialHomeomorph_source
    (f := NormedSpace.exp) (f' := ContinuousLinearEquiv.refl ℝ (V →L[ℂ] V))

omit [FiniteDimensional ℂ V] in
private lemma one_mem_expLocalHomeo_target :
    (1 : V →L[ℂ] V) ∈ (expLocalHomeo (V := V)).target := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  dsimp only [expLocalHomeo]
  have h :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := V →L[ℂ] V)).image_mem_toOpenPartialHomeomorph_target
      (f := NormedSpace.exp) (f' := ContinuousLinearEquiv.refl ℝ (V →L[ℂ] V))
  simpa [NormedSpace.exp_zero] using h

omit [FiniteDimensional ℂ V] in
private lemma hasStrictFDerivAt_exp_comp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E →L[ℝ] (V →L[ℂ] V)) :
    HasStrictFDerivAt (fun x : E ↦ NormedSpace.exp (p x)) p 0 := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  have h0 : p 0 = 0 := map_zero p
  have hexp : HasStrictFDerivAt (NormedSpace.exp (𝔸 := V →L[ℂ] V))
      (1 : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V)) (p 0) :=
    h0 ▸ hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := V →L[ℂ] V)
  have hc := hexp.comp (0 : E) p.hasStrictFDerivAt
  have h1p : (1 : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V)).comp p = p :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rwa [h1p] at hc

omit [FiniteDimensional ℂ V] [CompleteSpace V] in
private lemma hasStrictFDerivAt_mul_of_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → (V →L[ℂ] V)} {f' g' : E →L[ℝ] (V →L[ℂ] V)} {x : E}
    (hf : HasStrictFDerivAt f f' x) (hg : HasStrictFDerivAt g g' x)
    (hf1 : f x = 1) (hg1 : g x = 1) :
    HasStrictFDerivAt (fun y ↦ f y * g y) (f' + g') x := by
  have hc := (ContinuousLinearMap.mul ℝ (V →L[ℂ] V)).hasStrictFDerivAt_of_bilinear hf hg
  refine hc.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [hf1, hg1, add_comm]

omit [FiniteDimensional ℂ V] in
private lemma hasStrictFDerivAt_mul_triple (A B C : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (iA : A →L[ℝ] (V →L[ℂ] V)) (iB : B →L[ℝ] (V →L[ℂ] V)) (iC : C →L[ℝ] (V →L[ℂ] V)) :
    HasStrictFDerivAt
      (fun p : A × B × C ↦
        NormedSpace.exp (iA p.1) * NormedSpace.exp (iB p.2.1) * NormedSpace.exp (iC p.2.2))
      (iA.comp (ContinuousLinearMap.fst ℝ A (B × C)) +
        iB.comp ((ContinuousLinearMap.fst ℝ B C).comp (ContinuousLinearMap.snd ℝ A (B × C))) +
        iC.comp ((ContinuousLinearMap.snd ℝ B C).comp (ContinuousLinearMap.snd ℝ A (B × C))))
      (0, 0, 0) := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  let pA : (A × B × C) →L[ℝ] (V →L[ℂ] V) := iA.comp (ContinuousLinearMap.fst ℝ A (B × C))
  let pB : (A × B × C) →L[ℝ] (V →L[ℂ] V) :=
    iB.comp ((ContinuousLinearMap.fst ℝ B C).comp (ContinuousLinearMap.snd ℝ A (B × C)))
  let pC : (A × B × C) →L[ℝ] (V →L[ℂ] V) :=
    iC.comp ((ContinuousLinearMap.snd ℝ B C).comp (ContinuousLinearMap.snd ℝ A (B × C)))
  have hEA : HasStrictFDerivAt (fun p : A × B × C ↦ NormedSpace.exp (pA p)) pA (0, 0, 0) :=
    hasStrictFDerivAt_exp_comp_clm pA
  have hEB : HasStrictFDerivAt (fun p : A × B × C ↦ NormedSpace.exp (pB p)) pB (0, 0, 0) :=
    hasStrictFDerivAt_exp_comp_clm pB
  have hEC : HasStrictFDerivAt (fun p : A × B × C ↦ NormedSpace.exp (pC p)) pC (0, 0, 0) :=
    hasStrictFDerivAt_exp_comp_clm pC
  have hA0 : NormedSpace.exp (pA (0, 0, 0)) = 1 := by
    rw [show pA (0, 0, 0) = 0 from map_zero pA, NormedSpace.exp_zero]
  have hB0 : NormedSpace.exp (pB (0, 0, 0)) = 1 := by
    rw [show pB (0, 0, 0) = 0 from map_zero pB, NormedSpace.exp_zero]
  have hC0 : NormedSpace.exp (pC (0, 0, 0)) = 1 := by
    rw [show pC (0, 0, 0) = 0 from map_zero pC, NormedSpace.exp_zero]
  have hmulAB := hasStrictFDerivAt_mul_of_eq_one hEA hEB hA0 hB0
  have hAB0 : NormedSpace.exp (pA (0, 0, 0)) * NormedSpace.exp (pB (0, 0, 0)) = 1 := by
    rw [hA0, hB0, one_mul]
  exact hasStrictFDerivAt_mul_of_eq_one hmulAB hEC hAB0 hC0

/-- **Cartan's closed subgroup theorem in $\mathcal{U}(V)$**: for any closed subgroup
$L \le \mathcal{U}(V)$, the exponential image of its tangent Lie algebra
`closedSubgroupLieSubmodule L hL` contains an open neighborhood of $1$ in $L$. -/
theorem exp_closedSubgroupLieSubmodule_mem_nhds_one (L : Subgroup (unitary (V →L[ℂ] V)))
    (hL : IsClosed (L : Set (unitary (V →L[ℂ] V)))) :
    {u : L | ∃ A ∈ closedSubgroupLieSubmodule L hL, NormedSpace.exp A = (u.1 : V →L[ℂ] V)} ∈
      𝓝 (1 : L) := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  have _ : FiniteDimensional ℝ (V →L[ℂ] V) := FiniteDimensional.trans ℝ ℂ (V →L[ℂ] V)
  let 𝔏 := closedSubgroupLieSubmodule L hL
  let 𝔮 := skewAdjointSubmodule V
  let 𝔪 := opOrthComp 𝔏 𝔮
  let 𝔥 := selfAdjointSubmodule V
  have h𝔏_le : 𝔏 ≤ 𝔮 := fun _ h ↦ h.1
  let sumLin : (𝔏 × 𝔪 × 𝔥) →ₗ[ℝ] (V →L[ℂ] V) :=
    { toFun := fun p ↦ p.1.1 + p.2.1.1 + p.2.2.1
      map_add' := fun _ _ ↦ by simp; abel
      map_smul' := fun c _ ↦ by simp [smul_add] }
  have hbij : Function.Bijective sumLin := by
    refine ⟨fun p₁ p₂ hp ↦ ?_, fun T ↦ ?_⟩
    · have h0 : (p₁.1.1 - p₂.1.1) + (p₁.2.1.1 - p₂.2.1.1) + (p₁.2.2.1 - p₂.2.2.1) = 0 := by
        have := sub_eq_zero.mpr hp
        simpa [sumLin, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      have hskew_diff : star ((p₁.1.1 - p₂.1.1) + (p₁.2.1.1 - p₂.2.1.1)) =
          -((p₁.1.1 - p₂.1.1) + (p₁.2.1.1 - p₂.2.1.1)) := by
        have ha1 : star p₁.1.1 = -p₁.1.1 := p₁.1.2.1
        have ha2 : star p₂.1.1 = -p₂.1.1 := p₂.1.2.1
        have hb1 : star p₁.2.1.1 = -p₁.2.1.1 := p₁.2.1.2.1
        have hb2 : star p₂.2.1.1 = -p₂.2.1.1 := p₂.2.1.2.1
        rw [star_add, star_sub, star_sub, ha1, ha2, hb1, hb2]; abel
      have hself_diff : star (p₁.2.2.1 - p₂.2.2.1) = p₁.2.2.1 - p₂.2.2.1 := by
        have hc1 : star p₁.2.2.1 = p₁.2.2.1 := p₁.2.2.2
        have hc2 : star p₂.2.2.1 = p₂.2.2.1 := p₂.2.2.2
        rw [star_sub, hc1, hc2]
      have hstar0 :
          -((p₁.1.1 - p₂.1.1) + (p₁.2.1.1 - p₂.2.1.1)) + (p₁.2.2.1 - p₂.2.2.1) = 0 := by
        have := congrArg star h0
        simpa [star_add, hskew_diff, hself_diff] using this
      have hH0 : p₁.2.2.1 - p₂.2.2.1 = 0 := by
        have hadd := congrArg₂ (· + ·) h0 hstar0
        have h2 : (2 : ℝ) • (p₁.2.2.1 - p₂.2.2.1) = 0 := by
          rw [two_smul]
          calc (p₁.2.2.1 - p₂.2.2.1) + (p₁.2.2.1 - p₂.2.2.1)
              = ((p₁.1.1 - p₂.1.1) + (p₁.2.1.1 - p₂.2.1.1) + (p₁.2.2.1 - p₂.2.2.1)) +
                  (-((p₁.1.1 - p₂.1.1) + (p₁.2.1.1 - p₂.2.1.1)) + (p₁.2.2.1 - p₂.2.2.1)) := by
                abel
            _ = 0 + 0 := hadd
            _ = 0 := add_zero 0
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      have hAB0 : (p₁.1.1 - p₂.1.1) + (p₁.2.1.1 - p₂.2.1.1) = 0 := by
        simpa [hH0] using h0
      have hmem : p₁.1.1 - p₂.1.1 ∈ 𝔏 ⊓ 𝔪 := by
        refine ⟨𝔏.sub_mem p₁.1.2 p₂.1.2, ?_⟩
        rw [show p₁.1.1 - p₂.1.1 = -(p₁.2.1.1 - p₂.2.1.1) by
          exact eq_neg_of_add_eq_zero_left hAB0]
        exact 𝔪.neg_mem (𝔪.sub_mem p₁.2.1.2 p₂.2.1.2)
      rw [inf_opOrthComp_eq_bot, Submodule.mem_bot] at hmem
      have hB0 : p₁.2.1.1 - p₂.2.1.1 = 0 := by simpa [hmem] using hAB0
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp hmem))
        (Prod.ext (Subtype.ext (sub_eq_zero.mp hB0)) (Subtype.ext (sub_eq_zero.mp hH0)))
    · let S : V →L[ℂ] V := (2⁻¹ : ℝ) • (T - star T)
      let H : V →L[ℂ] V := (2⁻¹ : ℝ) • (T + star T)
      have hS : S ∈ 𝔮 := by
        change star S = -S
        rw [star_real_smul_op, star_sub, star_star, ← smul_neg, neg_sub]
      have hH : H ∈ 𝔥 := by
        change star H = H
        rw [star_real_smul_op, star_add, star_star, add_comm]
      have hS_sup : S ∈ 𝔏 ⊔ 𝔪 := (sup_opOrthComp_eq h𝔏_le).symm ▸ hS
      obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp hS_sup
      refine ⟨(⟨A, hA⟩, ⟨B, hB⟩, ⟨H, hH⟩), ?_⟩
      change A + B + H = T
      rw [hAB]
      dsimp only [S, H]
      rw [← smul_add]
      have : T - star T + (T + star T) = (2 : ℝ) • T := by
        rw [two_smul]; abel
      rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  let sumCLE : (𝔏 × 𝔪 × 𝔥) ≃L[ℝ] (V →L[ℂ] V) :=
    (LinearEquiv.ofBijective sumLin hbij).toContinuousLinearEquiv
  let Φ : 𝔏 × 𝔪 × 𝔥 → (V →L[ℂ] V) := fun p ↦
    NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1.1 * NormedSpace.exp p.2.2.1
  have hΦ_fderiv :
      HasStrictFDerivAt Φ (sumCLE : (𝔏 × 𝔪 × 𝔥) →L[ℝ] (V →L[ℂ] V)) (0, 0, 0) := by
    have htr := hasStrictFDerivAt_mul_triple 𝔏 𝔪 𝔥 𝔏.subtypeL 𝔪.subtypeL 𝔥.subtypeL
    have heq : (sumCLE : (𝔏 × 𝔪 × 𝔥) →L[ℝ] (V →L[ℂ] V)) =
        𝔏.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔏 (𝔪 × 𝔥)) +
          𝔪.subtypeL.comp ((ContinuousLinearMap.fst ℝ 𝔪 𝔥).comp
            (ContinuousLinearMap.snd ℝ 𝔏 (𝔪 × 𝔥))) +
          𝔥.subtypeL.comp ((ContinuousLinearMap.snd ℝ 𝔪 𝔥).comp
            (ContinuousLinearMap.snd ℝ 𝔏 (𝔪 × 𝔥))) := by
      apply ContinuousLinearMap.ext
      intro ⟨a, b, c⟩
      rfl
    rw [heq]
    exact htr
  let eΦ := hΦ_fderiv.toOpenPartialHomeomorph Φ
  have heΦ_coe : (eΦ : 𝔏 × 𝔪 × 𝔥 → (V →L[ℂ] V)) = Φ :=
    hΦ_fderiv.toOpenPartialHomeomorph_coe
  have h0_src : ((0 : 𝔏), (0 : 𝔪), (0 : 𝔥)) ∈ eΦ.source :=
    hΦ_fderiv.mem_toOpenPartialHomeomorph_source
  have h1_tgt : (1 : V →L[ℂ] V) ∈ eΦ.target := by
    simpa [Φ] using hΦ_fderiv.image_mem_toOpenPartialHomeomorph_target
  have h2H_open : IsOpen {H : 𝔥 | (2 : ℝ) • H.1 ∈ (expLocalHomeo (V := V)).source} :=
    (expLocalHomeo (V := V)).open_source.preimage
      ((continuous_const_smul (2 : ℝ)).comp continuous_subtype_val)
  have h2H_zero : (0 : 𝔥) ∈ {H : 𝔥 | (2 : ℝ) • H.1 ∈ (expLocalHomeo (V := V)).source} := by
    simpa using zero_mem_expLocalHomeo_source (V := V)
  by_contra hnot
  have hseq : ∀ n : ℕ, ∃ u : L,
      ‖(u.1 : V →L[ℂ] V) - 1‖ < ((n + 1 : ℕ) : ℝ)⁻¹ ∧
      ¬ ∃ A ∈ 𝔏, NormedSpace.exp A = (u.1 : V →L[ℂ] V) := fun n ↦ by
    by_contra hno
    push Not at hno
    apply hnot
    have hball : Metric.ball (1 : V →L[ℂ] V) ((n + 1 : ℕ) : ℝ)⁻¹ ∈ 𝓝 (1 : V →L[ℂ] V) :=
      Metric.ball_mem_nhds 1 (by positivity)
    have hpre : (fun u : L ↦ (u.1 : V →L[ℂ] V)) ⁻¹' Metric.ball 1 ((n + 1 : ℕ) : ℝ)⁻¹ ∈
        𝓝 (1 : L) :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hball
    exact Filter.mem_of_superset hpre fun u hu ↦
      hno u (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
  choose u hu_norm hu_not using hseq
  have hu_tendsto : Tendsto (fun n ↦ (u n).1.1) atTop (𝓝 (1 : V →L[ℂ] V)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_norm n).le)
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsymm_tendsto :
      Tendsto (fun n ↦ eΦ.symm (u n).1.1) atTop (𝓝 ((0 : 𝔏), (0 : 𝔪), (0 : 𝔥))) := by
    have h0eq : eΦ.symm (1 : V →L[ℂ] V) = (0, 0, 0) := by
      have hli := eΦ.left_inv h0_src
      rw [heΦ_coe] at hli
      simpa [Φ] using hli
    rw [← h0eq]
    exact (eΦ.continuousAt_symm h1_tgt).tendsto.comp hu_tendsto
  have hev_tgt : ∀ᶠ n in atTop, (u n).1.1 ∈ eΦ.target :=
    hu_tendsto.eventually (eΦ.open_target.mem_nhds h1_tgt)
  have hev_2H :
      ∀ᶠ n in atTop, (2 : ℝ) • (eΦ.symm (u n).1.1).2.2.1 ∈ (expLocalHomeo (V := V)).source :=
    ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hsymm_tendsto).eventually
      (h2H_open.mem_nhds h2H_zero)
  have hB_ev : ∀ᶠ n in atTop,
      let p := eΦ.symm (u n).1.1
      p.2.1.1 ≠ 0 ∧ NormedSpace.exp p.2.1.1 ∈
        (Subtype.val : unitary (V →L[ℂ] V) → (V →L[ℂ] V)) '' (L : Set _) := by
    filter_upwards [hev_tgt, hev_2H] with n hnt hn2H
    set p := eΦ.symm (u n).1.1
    have hΦp : NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1.1 * NormedSpace.exp p.2.2.1 =
        (u n).1.1 := by
      have hri := eΦ.right_inv hnt
      rwa [heΦ_coe] at hri
    have hstarA : star (NormedSpace.exp p.1.1) * NormedSpace.exp p.1.1 = 1 :=
      Unitary.star_mul_self_of_mem (exp_mem_unitary_of_star_neg p.1.2.1)
    have hstarB : star (NormedSpace.exp p.2.1.1) * NormedSpace.exp p.2.1.1 = 1 :=
      Unitary.star_mul_self_of_mem (exp_mem_unitary_of_star_neg p.2.1.2.1)
    have hstarU : star (u n).1.1 * (u n).1.1 = 1 := Unitary.star_mul_self_of_mem (u n).1.2
    have hstarH : star (NormedSpace.exp p.2.2.1) = NormedSpace.exp p.2.2.1 := by
      rw [NormedSpace.star_exp, p.2.2.2]
    have hexp2H : NormedSpace.exp ((2 : ℝ) • p.2.2.1) = 1 := by
      rw [show (2 : ℝ) • p.2.2.1 = p.2.2.1 + p.2.2.1 by rw [two_smul],
        NormedSpace.exp_add_of_commute (Commute.refl _)]
      calc NormedSpace.exp p.2.2.1 * NormedSpace.exp p.2.2.1
          = star (NormedSpace.exp p.2.2.1) * NormedSpace.exp p.2.2.1 := by rw [hstarH]
        _ = star (NormedSpace.exp p.2.2.1) *
              (star (NormedSpace.exp p.2.1.1) * (star (NormedSpace.exp p.1.1) *
                NormedSpace.exp p.1.1) * NormedSpace.exp p.2.1.1) *
              NormedSpace.exp p.2.2.1 := by rw [hstarA, mul_one, hstarB, mul_one]
        _ = star (NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1.1 * NormedSpace.exp p.2.2.1) *
              (NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1.1 * NormedSpace.exp p.2.2.1) := by
            simp only [star_mul, mul_assoc]
        _ = 1 := by rw [hΦp, hstarU]
    have h2H0 : (2 : ℝ) • p.2.2.1 = 0 := by
      have hinj := (expLocalHomeo (V := V)).injOn hn2H zero_mem_expLocalHomeo_source
      exact hinj (by rw [expLocalHomeo_coe]; simpa [NormedSpace.exp_zero] using hexp2H)
    have hH0 : p.2.2.1 = 0 := (smul_eq_zero.mp h2H0).resolve_left two_ne_zero
    have hAB : NormedSpace.exp p.1.1 * NormedSpace.exp p.2.1.1 = (u n).1.1 := by
      simpa [hH0] using hΦp
    have hB_ne : p.2.1.1 ≠ 0 := by
      intro hB0
      apply hu_not n
      exact ⟨p.1.1, p.1.2, by simpa [hB0] using hAB⟩
    refine ⟨hB_ne, ?_⟩
    obtain ⟨vA, hvAL, hvAeq⟩ := p.1.2.2 (-1)
    refine ⟨vA * (u n).1, L.mul_mem hvAL (u n).2, ?_⟩
    simp only [Submonoid.coe_mul, hvAeq, ← hAB, neg_one_smul, ← mul_assoc]
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, NormedSpace.exp_zero, one_mul]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hB_ev
  let Bseq : ℕ → 𝔪 := fun n ↦ (eΦ.symm (u (n + N₀)).1.1).2.1
  have hB_tendsto : Tendsto Bseq atTop (𝓝 0) :=
    ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hsymm_tendsto).comp
      (tendsto_add_atTop_nat N₀)
  have hB_ne : ∀ n, (Bseq n).1 ≠ 0 := fun n ↦ (hN₀ (n + N₀) (by omega)).1
  have hB_exp : ∀ n, NormedSpace.exp (Bseq n).1 ∈
      (Subtype.val : unitary (V →L[ℂ] V) → (V →L[ℂ] V)) '' (L : Set _) :=
    fun n ↦ (hN₀ (n + N₀) (by omega)).2
  let Cseq : ℕ → 𝔪 := fun n ↦ (‖(Bseq n).1‖⁻¹) • Bseq n
  have hC_mem : ∀ n, Cseq n ∈ Metric.sphere (0 : 𝔪) 1 := fun n ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖(‖(Bseq n).1‖⁻¹) • (Bseq n).1‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hB_ne n))]
  have hcomp : IsCompact (Metric.sphere (0 : 𝔪) 1) := isCompact_sphere 0 1
  obtain ⟨C, hC_sph, φ, hφ_mono, hC_lim⟩ := hcomp.tendsto_subseq hC_mem
  have hC_norm : ‖C.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hC_sph
  have hC_in_L : C.1 ∈ 𝔏 := by
    refine ⟨C.2.1, fun t ↦ ?_⟩
    let m : ℕ → ℤ := fun k ↦ ⌊t / ‖(Bseq (φ k)).1‖⌋
    have hBφ_pos : ∀ k, 0 < ‖(Bseq (φ k)).1‖ := fun k ↦ norm_pos_iff.mpr (hB_ne (φ k))
    have hBφ_zero : Tendsto (fun k ↦ ‖(Bseq (φ k)).1‖) atTop (𝓝 0) := by
      have := (hB_tendsto.comp hφ_mono.tendsto_atTop).norm
      simpa using this
    have hmB_lim : Tendsto (fun k ↦ (m k : ℝ) • (Bseq (φ k)).1) atTop (𝓝 (t • C.1)) := by
      have hscale : Tendsto (fun k ↦ ((m k : ℝ) * ‖(Bseq (φ k)).1‖)) atTop (𝓝 t) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hBφ_zero
        have hfl := Int.floor_le (t / ‖(Bseq (φ k)).1‖)
        have hlt := Int.lt_floor_add_one (t / ‖(Bseq (φ k)).1‖)
        have hpos := hBφ_pos k
        have h1 : (m k : ℝ) * ‖(Bseq (φ k)).1‖ ≤ t := (le_div_iff₀ hpos).mp hfl
        have h2 : t - ‖(Bseq (φ k)).1‖ < (m k : ℝ) * ‖(Bseq (φ k)).1‖ := by
          have := (div_lt_iff₀ hpos).mp hlt
          linarith
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have hCφ : Tendsto (fun k ↦ (Cseq (φ k)).1) atTop (𝓝 C.1) :=
        continuous_subtype_val.continuousAt.tendsto.comp hC_lim
      have hprod := hscale.smul hCφ
      refine hprod.congr fun k ↦ ?_
      change ((m k : ℝ) * ‖(Bseq (φ k)).1‖) • (‖(Bseq (φ k)).1‖⁻¹ • (Bseq (φ k)).1) = _
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hBφ_pos k).ne', mul_one]
    have hexp_lim : Tendsto (fun k ↦ NormedSpace.exp ((m k : ℝ) • (Bseq (φ k)).1))
        atTop (𝓝 (NormedSpace.exp (t • C.1))) :=
      (NormedSpace.exp_continuous).continuousAt.tendsto.comp hmB_lim
    refine (isClosed_val_image_subgroup L hL).mem_of_tendsto hexp_lim
      (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨w, hwL, hweq⟩ := hB_exp (φ k)
    refine ⟨w ^ m k, L.zpow_mem hwL (m k), ?_⟩
    cases hmk : m k with
    | ofNat j =>
        simp only [zpow_natCast, SubmonoidClass.coe_pow, hweq, Int.ofNat_eq_natCast,
          Int.cast_natCast]
        exact (exp_nsmul_eq_pow (Bseq (φ k)).1 j).symm
    | negSucc j =>
        have hcast : ((Int.negSucc j : ℤ) : ℝ) • (Bseq (φ k)).1 =
            -(((j + 1 : ℕ) : ℝ) • (Bseq (φ k)).1) := by
          rw [Int.cast_negSucc, neg_smul]
        rw [hcast, zpow_negSucc]
        have hunit : (w ^ (j + 1))⁻¹.1 * (w ^ (j + 1)).1 = 1 := by
          rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
        have hmul' : ((w ^ (j + 1) : unitary (V →L[ℂ] V)) : V →L[ℂ] V) *
            NormedSpace.exp (-(((j + 1 : ℕ) : ℝ) • (Bseq (φ k)).1)) = 1 := by
          simp only [SubmonoidClass.coe_pow, hweq, ← exp_nsmul_eq_pow]
          rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
            add_neg_cancel, NormedSpace.exp_zero]
        calc ((w ^ (j + 1))⁻¹ : unitary (V →L[ℂ] V)).1
            = ((w ^ (j + 1))⁻¹ : unitary (V →L[ℂ] V)).1 * 1 := (mul_one _).symm
          _ = ((w ^ (j + 1))⁻¹ : unitary (V →L[ℂ] V)).1 *
                ((w ^ (j + 1) : unitary (V →L[ℂ] V)).1 *
                  NormedSpace.exp (-(((j + 1 : ℕ) : ℝ) • (Bseq (φ k)).1))) := by rw [hmul']
          _ = NormedSpace.exp (-(((j + 1 : ℕ) : ℝ) • (Bseq (φ k)).1)) := by
              rw [← mul_assoc, hunit, one_mul]
  have hC0 : C.1 = 0 := by
    have hmem : C.1 ∈ 𝔏 ⊓ 𝔪 := ⟨hC_in_L, C.2⟩
    rwa [inf_opOrthComp_eq_bot, Submodule.mem_bot] at hmem
  rw [hC0, norm_zero] at hC_norm
  exact zero_ne_one hC_norm

omit [FiniteDimensional ℂ V] in
/-- Every continuous one-parameter subgroup $\gamma : (\mathbb{R}, +) \to \mathcal{U}(V)$ has the
form $\gamma(t) = \exp(t A)$ for a unique skew-adjoint operator $A \in \mathfrak{u}(V)$. -/
theorem exists_eq_exp_smul_of_continuous_hom
    (γ : ContinuousMonoidHom (Multiplicative ℝ) (unitary (V →L[ℂ] V))) :
    ∃! A : V →L[ℂ] V, star A = -A ∧ ∀ t : ℝ, (γ (Multiplicative.ofAdd t) : V →L[ℂ] V) =
      NormedSpace.exp (t • A) := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  have huniq : ∀ A₁ A₂ : V →L[ℂ] V,
      (∀ t : ℝ, NormedSpace.exp (t • A₁) = NormedSpace.exp (t • A₂)) → A₁ = A₂ := fun A₁ A₂ h ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A₁)) A₁ 0 := by
      simpa using hasDerivAt_exp_smul_const A₁ (0 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A₂)) A₂ 0 := by
      simpa using hasDerivAt_exp_smul_const A₂ (0 : ℝ)
    have hfun : (fun t : ℝ ↦ NormedSpace.exp (t • A₁)) =
        (fun t : ℝ ↦ NormedSpace.exp (t • A₂)) := funext h
    rw [hfun] at hd1
    exact hd1.unique hd2
  let e := expLocalHomeo (V := V)
  have he_coe : (e : (V →L[ℂ] V) → (V →L[ℂ] V)) = NormedSpace.exp := expLocalHomeo_coe
  have h0_src : (0 : V →L[ℂ] V) ∈ e.source := zero_mem_expLocalHomeo_source
  have h1_tgt : (1 : V →L[ℂ] V) ∈ e.target := one_mem_expLocalHomeo_target
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp e.open_source 0 h0_src
  have hcont_g : Continuous (fun t : ℝ ↦ (γ (Multiplicative.ofAdd t) : V →L[ℂ] V)) :=
    continuous_subtype_val.comp (γ.continuous.comp continuous_ofAdd)
  have hsymm_zero : e.symm (1 : V →L[ℂ] V) = 0 := by
    have hli := e.left_inv h0_src
    rw [he_coe] at hli
    simpa [NormedSpace.exp_zero] using hli
  have hsmall_nhds : {t : ℝ | (γ (Multiplicative.ofAdd t) : V →L[ℂ] V) ∈ e.target ∧
      ‖e.symm (γ (Multiplicative.ofAdd t) : V →L[ℂ] V)‖ < r / 2} ∈ 𝓝 (0 : ℝ) := by
    have h1 : {t : ℝ | (γ (Multiplicative.ofAdd t) : V →L[ℂ] V) ∈ e.target} ∈ 𝓝 (0 : ℝ) :=
      hcont_g.continuousAt.preimage_mem_nhds (by simpa using e.open_target.mem_nhds h1_tgt)
    have hcont_symm : ContinuousAt
        (fun t : ℝ ↦ e.symm (γ (Multiplicative.ofAdd t) : V →L[ℂ] V)) 0 :=
      (e.continuousAt_symm h1_tgt).comp_of_eq hcont_g.continuousAt (by simp)
    have h2 : {t : ℝ | ‖e.symm (γ (Multiplicative.ofAdd t) : V →L[ℂ] V)‖ < r / 2} ∈ 𝓝 (0 : ℝ) := by
      have hpre := hcont_symm.preimage_mem_nhds
        (show Metric.ball (0 : V →L[ℂ] V) (r / 2) ∈
            𝓝 (e.symm (γ (Multiplicative.ofAdd 0) : V →L[ℂ] V)) by
          simpa [hsymm_zero] using Metric.ball_mem_nhds (0 : V →L[ℂ] V) (half_pos hr))
      exact Filter.mem_of_superset hpre fun t ht ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using ht
    exact Filter.inter_mem h1 h2
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hsmall_nhds
  set d : ℝ := δ / 2
  have hd_pos : 0 < d := half_pos hδ
  have hd_small : ∀ t : ℝ, |t| ≤ d →
      (γ (Multiplicative.ofAdd t) : V →L[ℂ] V) ∈ e.target ∧
      ‖e.symm (γ (Multiplicative.ofAdd t) : V →L[ℂ] V)‖ < r / 2 := fun t ht ↦
    hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      have hd_eq : d = δ / 2 := rfl
      linarith)
  set A : V →L[ℂ] V := d⁻¹ • e.symm (γ (Multiplicative.ofAdd d) : V →L[ℂ] V)
  have hA_norm : ‖d • A‖ < r / 2 := by
    have h1 := (hd_small d (by simp [abs_of_pos hd_pos])).2
    have h2 : d • A = e.symm (γ (Multiplicative.ofAdd d) : V →L[ℂ] V) := by
      simp [A, smul_smul, mul_inv_cancel₀ hd_pos.ne']
    rwa [h2]
  have hdyadic : ∀ k : ℕ, (γ (Multiplicative.ofAdd (d / (2 : ℝ) ^ k)) : V →L[ℂ] V) =
      NormedSpace.exp ((d / (2 : ℝ) ^ k) • A) := by
    intro k
    induction k with
    | zero =>
        have hd_tgt := (hd_small d (by simp [abs_of_pos hd_pos])).1
        have hri := e.right_inv hd_tgt
        rw [he_coe] at hri
        have hdA : (d / (2 : ℝ) ^ 0) • A = e.symm (γ (Multiplicative.ofAdd d) : V →L[ℂ] V) := by
          simp [A, smul_smul, mul_inv_cancel₀ hd_pos.ne']
        rw [hdA, pow_zero, div_one, hri]
    | succ k ih =>
        have hle_d : |d / (2 : ℝ) ^ (k + 1)| ≤ d := by
          rw [abs_of_pos (by positivity)]
          exact div_le_self hd_pos.le (by exact_mod_cast Nat.one_le_pow (k + 1) 2 (by omega))
        have hsmall := hd_small (d / (2 : ℝ) ^ (k + 1)) hle_d
        set B := e.symm (γ (Multiplicative.ofAdd (d / (2 : ℝ) ^ (k + 1))) : V →L[ℂ] V)
        have hB_exp : NormedSpace.exp B =
            (γ (Multiplicative.ofAdd (d / (2 : ℝ) ^ (k + 1))) : V →L[ℂ] V) := by
          have hri := e.right_inv hsmall.1
          rwa [he_coe] at hri
        have h2B_exp :
            NormedSpace.exp ((2 : ℝ) • B) = NormedSpace.exp ((d / (2 : ℝ) ^ k) • A) := by
          rw [two_smul, NormedSpace.exp_add_of_commute (Commute.refl B), hB_exp, ← ih]
          have hadd : d / (2 : ℝ) ^ (k + 1) + d / (2 : ℝ) ^ (k + 1) = d / (2 : ℝ) ^ k := by
            rw [pow_succ]; ring
          have := congrArg Subtype.val
            (map_mul γ (Multiplicative.ofAdd (d / (2 : ℝ) ^ (k + 1)))
              (Multiplicative.ofAdd (d / (2 : ℝ) ^ (k + 1))))
          simpa [Submonoid.coe_mul, ← ofAdd_add, hadd] using this.symm
        have h2B_src : (2 : ℝ) • B ∈ e.source := hr_sub <| by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
          linarith [hsmall.2]
        have hA_src : (d / (2 : ℝ) ^ k) • A ∈ e.source := hr_sub <| by
          have hrew : (d / (2 : ℝ) ^ k) • A = ((2 : ℝ) ^ k)⁻¹ • (d • A) := by
            rw [div_eq_inv_mul, mul_smul]
          rw [Metric.mem_ball, dist_zero_right, hrew, norm_smul,
            Real.norm_of_nonneg (by positivity)]
          have hpow1 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow k 2 (by omega))
          nlinarith [norm_nonneg (d • A)]
        have h2B_eq : (2 : ℝ) • B = (d / (2 : ℝ) ^ k) • A := by
          have hinj := e.injOn h2B_src hA_src
          rw [he_coe] at hinj
          exact hinj h2B_exp
        have hB_eq : B = (d / (2 : ℝ) ^ (k + 1)) • A := by
          have := congrArg ((2 : ℝ)⁻¹ • ·) h2B_eq
          rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, smul_smul] at this
          rw [this]; congr 1; rw [pow_succ]; ring
        rw [← hB_exp, hB_eq]
  have hmul_dyadic : ∀ (m : ℤ) (k : ℕ),
      (γ (Multiplicative.ofAdd ((m : ℝ) * (d / (2 : ℝ) ^ k))) : V →L[ℂ] V) =
        NormedSpace.exp (((m : ℝ) * (d / (2 : ℝ) ^ k)) • A) := fun m k ↦ by
    have hpow := congrArg Subtype.val
      (map_zpow γ (Multiplicative.ofAdd (d / (2 : ℝ) ^ k)) m)
    have hofAdd : (Multiplicative.ofAdd (d / (2 : ℝ) ^ k)) ^ m =
        Multiplicative.ofAdd ((m : ℝ) * (d / (2 : ℝ) ^ k)) := by
      rw [← ofAdd_zsmul, zsmul_eq_mul]
    rw [hofAdd] at hpow
    rw [hpow]
    cases m with
    | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, SubmonoidClass.coe_pow, hdyadic k,
          ← exp_nsmul_eq_pow, ← mul_smul, Int.cast_natCast]
    | negSucc n =>
        rw [zpow_negSucc]
        have hcast : (((Int.negSucc n : ℤ) : ℝ) * (d / (2 : ℝ) ^ k)) • A =
            -(((n + 1 : ℕ) : ℝ) • ((d / (2 : ℝ) ^ k) • A)) := by
          rw [Int.cast_negSucc, neg_mul, neg_smul, mul_smul]
        rw [hcast]
        have hu : ((γ (Multiplicative.ofAdd (d / (2 : ℝ) ^ k)) ^ (n + 1))⁻¹ :
            unitary (V →L[ℂ] V)).1 *
            ((γ (Multiplicative.ofAdd (d / (2 : ℝ) ^ k)) ^ (n + 1) :
              unitary (V →L[ℂ] V)) : V →L[ℂ] V) = 1 := by
          rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
        have hpos_val : ((γ (Multiplicative.ofAdd (d / (2 : ℝ) ^ k)) ^ (n + 1) :
            unitary (V →L[ℂ] V)) : V →L[ℂ] V) =
            NormedSpace.exp (((n + 1 : ℕ) : ℝ) • ((d / (2 : ℝ) ^ k) • A)) := by
          rw [SubmonoidClass.coe_pow, hdyadic k, ← exp_nsmul_eq_pow]
        have hmul1 : NormedSpace.exp (((n + 1 : ℕ) : ℝ) • ((d / (2 : ℝ) ^ k) • A)) *
            NormedSpace.exp (-(((n + 1 : ℕ) : ℝ) • ((d / (2 : ℝ) ^ k) • A))) = 1 := by
          rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
            add_neg_cancel, NormedSpace.exp_zero]
        calc ((γ (Multiplicative.ofAdd (d / (2 : ℝ) ^ k)) ^ (n + 1))⁻¹ :
              unitary (V →L[ℂ] V)).1
            = ((γ (Multiplicative.ofAdd (d / (2 : ℝ) ^ k)) ^ (n + 1))⁻¹ :
                unitary (V →L[ℂ] V)).1 * 1 := (mul_one _).symm
          _ = ((γ (Multiplicative.ofAdd (d / (2 : ℝ) ^ k)) ^ (n + 1))⁻¹ :
                unitary (V →L[ℂ] V)).1 *
                (((γ (Multiplicative.ofAdd (d / (2 : ℝ) ^ k)) ^ (n + 1) :
                    unitary (V →L[ℂ] V)) : V →L[ℂ] V) *
                  NormedSpace.exp (-(((n + 1 : ℕ) : ℝ) • ((d / (2 : ℝ) ^ k) • A)))) := by
              rw [hpos_val, hmul1]
          _ = NormedSpace.exp (-(((n + 1 : ℕ) : ℝ) • ((d / (2 : ℝ) ^ k) • A))) := by
              rw [← mul_assoc, hu, one_mul]
  have hall : ∀ t : ℝ,
      (γ (Multiplicative.ofAdd t) : V →L[ℂ] V) = NormedSpace.exp (t • A) := fun t ↦ by
    let seq : ℕ → ℝ := fun k ↦ (⌊t / (d / (2 : ℝ) ^ k)⌋ : ℝ) * (d / (2 : ℝ) ^ k)
    have hseq_lim : Tendsto seq atTop (𝓝 t) := by
      have hstep : Tendsto (fun k : ℕ ↦ d / (2 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul d
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hstep
      have hpos : 0 < d / (2 : ℝ) ^ k := by positivity
      have h1 : seq k ≤ t := (le_div_iff₀ hpos).mp (Int.floor_le _)
      have h2 : t - d / (2 : ℝ) ^ k < seq k := by
        have := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (t / (d / (2 : ℝ) ^ k)))
        dsimp only [seq]; linarith
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hlhs : Tendsto (fun k ↦ (γ (Multiplicative.ofAdd (seq k)) : V →L[ℂ] V))
        atTop (𝓝 (γ (Multiplicative.ofAdd t) : V →L[ℂ] V)) :=
      hcont_g.continuousAt.tendsto.comp hseq_lim
    have hrhs : Tendsto (fun k ↦ NormedSpace.exp (seq k • A))
        atTop (𝓝 (NormedSpace.exp (t • A))) :=
      (NormedSpace.exp_continuous.comp
        (continuous_id.smul continuous_const)).continuousAt.tendsto.comp hseq_lim
    have heq_seq : (fun k ↦ (γ (Multiplicative.ofAdd (seq k)) : V →L[ℂ] V)) =
        (fun k ↦ NormedSpace.exp (seq k • A)) := funext fun k ↦ hmul_dyadic _ k
    rw [heq_seq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hstarA : star A = -A := by
    refine huniq (star A) (-A) fun t ↦ ?_
    rw [← star_real_smul_op, ← NormedSpace.star_exp]
    have hstar_mul : star (NormedSpace.exp (t • A)) * NormedSpace.exp (t • A) = 1 := by
      rw [← hall t]
      exact Unitary.star_mul_self_of_mem (γ (Multiplicative.ofAdd t)).2
    have hmul_neg : NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) = 1 := by
      rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
        add_neg_cancel, NormedSpace.exp_zero]
    exact left_inv_eq_right_inv hstar_mul hmul_neg
  exact ⟨A, ⟨hstarA, hall⟩, fun A' ⟨_, hA'⟩ ↦ huniq A' A fun t ↦ (hA' t).symm.trans (hall t)⟩

end ClosedUnitarySubgroup

end PaperLib.Dynamics.Topological
