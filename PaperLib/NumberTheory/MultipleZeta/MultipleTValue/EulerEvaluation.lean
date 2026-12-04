module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.MultipleZeta.MultipleTValue.Alternating
public import PaperLib.NumberTheory.MultipleZeta.MultipleTValue.Basic
public import PaperLib.NumberTheory.MultipleZeta.MultipleTValue.HarmonicStar

import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# Generating Product Identities and Euler-Number Evaluations for Multiple $t$-Star Values

This module develops finite interval and infinite tail generating product identities for multiple
$t$-harmonic star sums and multiple $t$-star values on blocks of twos $\{2\}^a$, evaluates the
cosine generating series $\sum_{a=0}^\infty t^\star(\{2\}^a)\,q^{2a} = \sec(\pi q / 2)$, and
proves Euler's closed-form evaluations in terms of `eulerNumber`, following:
* $t^\star(\{2\}^a) = \frac{(-1)^a \pi^{2a} E_{2a}}{4^a (2a)!}$;
* $t(\overline{2a+1}) = -\frac{(-1)^a \pi^{2a+1} E_{2a}}{4^{a+1} (2a)!}$ (via
  `PaperLib.DirichletBeta.dirichletBeta_two_mul_add_one_re`).

## Main declarations

- `PaperLib.MultipleTValue.summable_norm_multipleTHarmonicStarIcc_replicate_two`,
  `PaperLib.MultipleTValue.hasSum_multipleTHarmonicStarIcc_replicate_two`: finite interval
  generating product
  $\sum_{l=0}^\infty t_{n,m}^\star(\{2\}^l)\,z^{2l} = \prod_{k=m}^n (1 - z^2 / (2k-1)^2)^{-1}$
- `PaperLib.MultipleTValue.multipliable_one_sub_div_odd_sq`,
  `PaperLib.MultipleTValue.tprod_one_sub_div_odd_sq_ne_zero`,
  `PaperLib.MultipleTValue.hasSum_multipleTValueStarFrom_replicate_two`: infinite tail generating
  product
- `PaperLib.MultipleTValue.tendsto_prod_one_sub_sq_div_odd_sq`,
  `PaperLib.MultipleTValue.hasSum_multipleTValueStar_replicate_two_cos`: real cosine product and
  generating series $\sum_{a=0}^\infty t^\star(\{2\}^a)\,q^{2a} = 1 / \cos(\pi q / 2)$
- `PaperLib.MultipleTValue.multipleTValueStar_replicate_two`,
  `PaperLib.MultipleTValue.altMultipleTValue_neg_two_mul_add_one`: closed-form evaluations of
  $t^\star(\{2\}^a)$ and $t(\overline{2a+1})$ via `eulerNumber`

## References

- M. Lalín, F. Rodrigue, and M. Rogers, *Secant zeta functions*, J. Math. Anal. Appl. **409**
  (2013), no. 1, 197--204, doi:10.1016/j.jmaa.2013.06.071.
- M. E. Hoffman, *An odd variant of multiple zeta values*, Commun. Number Theory Phys. **13**
  (2019), no. 3, 529--567, doi:10.4310/cntp.2019.v13.n3.a2.
- D. Foata and G.-N. Han, *The $q$-tangent and $q$-secant numbers via basic Eulerian polynomials*,
  Proc. Amer. Math. Soc. **138** (2009), no. 2, 385--393, doi:10.1090/s0002-9939-09-10144-2.
- J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*, World
  Scientific, 2015, doi:10.1142/9634.
- G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  doi:10.1017/cbo9781107325937.
-/

public section

namespace PaperLib.MultipleTValue

section GeneratingProducts

open Filter Finset MultipleZeta
open scoped Topology

private lemma one_le_mem_replicate_two (l : ℕ) : ∀ c ∈ List.replicate l 2, 1 ≤ c := by
  intro c hc
  rw [List.eq_of_mem_replicate hc]
  omega

private lemma two_le_head_replicate_two (l : ℕ) (hne : List.replicate l 2 ≠ []) :
    2 ≤ (List.replicate l 2).head hne := by
  cases l with
  | zero => exact (hne rfl).elim
  | succ _ => simp

private lemma norm_sq_div_odd_sq_lt_one {m n : ℕ} (hm : 1 ≤ m) (hle : m ≤ n + 1)
    {z : ℂ} (hz : ‖z‖ < 2 * (m : ℝ) - 1) :
    ‖z ^ 2 / ((2 * ((n + 1 : ℕ) : ℂ) - 1) ^ 2)‖ < 1 := by
  rw [norm_div, norm_pow, norm_pow]
  have hm_le : (m : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hle
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden_eq : (2 * ((n + 1 : ℕ) : ℂ) - 1) = ((2 * ((n + 1 : ℕ) : ℝ) - 1 : ℝ) : ℂ) := by
    push_cast; rfl
  have hden_pos : 0 < 2 * ((n + 1 : ℕ) : ℝ) - 1 := by linarith
  rw [hden_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
  have hz_lt : ‖z‖ < 2 * ((n + 1 : ℕ) : ℝ) - 1 := by linarith
  exact (div_lt_one (pow_pos hden_pos 2)).mpr (pow_lt_pow_left₀ hz_lt (norm_nonneg z) (by decide))

private lemma multipleTHarmonicStarIcc_replicate_two_mul_pow {m n : ℕ} (hm : 1 ≤ m)
    (hle : m ≤ n + 1) (z : ℂ) (l : ℕ) :
    (multipleTHarmonicStarIcc m (n + 1) (List.replicate l 2) : ℂ) * z ^ (2 * l) =
      ∑ k ∈ Finset.range (l + 1),
        ((multipleTHarmonicStarIcc m n (List.replicate k 2) : ℂ) * z ^ (2 * k)) *
          (z ^ 2 / (2 * ((n + 1 : ℕ) : ℂ) - 1) ^ 2) ^ (l - k) := by
  rw [multipleTHarmonicStarIcc_replicate_two hm hle l, Nat.add_sub_cancel, Complex.ofReal_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hexp : 2 * k + 2 * (l - k) = 2 * l := by
    have := Finset.mem_range.mp hk
    omega
  rw [div_pow, ← pow_mul, ← pow_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, Complex.ofReal_one, ← hexp, pow_add, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Absolute summability of the finite interval generating series
$\sum_{l=0}^\infty t_{n, m}^\star(\{2\}^l)\,z^{2l}$ when $m \ge 1$ and $\|z\| < 2m - 1$. -/
theorem summable_norm_multipleTHarmonicStarIcc_replicate_two {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ < 2 * (m : ℝ) - 1) :
    Summable (fun l : ℕ ↦
      ‖(multipleTHarmonicStarIcc m n (List.replicate l 2) : ℂ) * z ^ (2 * l)‖) := by
  have hlt_case : ∀ k : ℕ, k < m → Summable (fun l : ℕ ↦
      ‖(multipleTHarmonicStarIcc m k (List.replicate l 2) : ℂ) * z ^ (2 * l)‖) := by
    intro k hkm
    refine (hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun l ↦ ?_
    rcases eq_or_ne l 0 with rfl | hl
    · simp
    · have hne : List.replicate l 2 ≠ [] := by simp [hl]
      simp [hl, multipleTHarmonicStarIcc_of_lt_of_ne_nil hkm hne]
  induction n with
  | zero => exact hlt_case 0 (by omega)
  | succ n ih =>
    by_cases hlt : n + 1 < m
    · exact hlt_case (n + 1) hlt
    · have hle : m ≤ n + 1 := Nat.not_lt.mp hlt
      have hg : Summable (fun j : ℕ ↦ ‖(z ^ 2 / (2 * ((n + 1 : ℕ) : ℂ) - 1) ^ 2) ^ j‖) :=
        (summable_geometric_of_lt_one (norm_nonneg _)
          (norm_sq_div_odd_sq_lt_one hm hle hz)).congr fun j ↦ (norm_pow _ j).symm
      refine (summable_norm_sum_mul_range_of_summable_norm ih hg).congr fun l ↦ ?_
      rw [← multipleTHarmonicStarIcc_replicate_two_mul_pow hm hle z l]

/-- Finite interval product generating identity for blocks of twos ($m \ge 1$, $\|z\| < 2m - 1$):
$\sum_{l=0}^\infty t_{n, m}^\star(\{2\}^l)\,z^{2l} = \prod_{k=m}^n (1 - z^2 / (2k - 1)^2)^{-1}.$ -/
theorem hasSum_multipleTHarmonicStarIcc_replicate_two {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ < 2 * (m : ℝ) - 1) :
    HasSum
      (fun l : ℕ ↦ (multipleTHarmonicStarIcc m n (List.replicate l 2) : ℂ) * z ^ (2 * l))
      (∏ k ∈ Finset.Icc m n, (1 - z ^ 2 / (2 * (k : ℂ) - 1) ^ 2)⁻¹) := by
  have hlt_case : ∀ k : ℕ, k < m → HasSum
      (fun l : ℕ ↦ (multipleTHarmonicStarIcc m k (List.replicate l 2) : ℂ) * z ^ (2 * l))
      (∏ j ∈ Finset.Icc m k, (1 - z ^ 2 / (2 * (j : ℂ) - 1) ^ 2)⁻¹) := by
    intro k hkm
    rw [Finset.Icc_eq_empty_of_lt hkm, Finset.prod_empty]
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun l ↦ ?_
    rcases eq_or_ne l 0 with rfl | hl
    · simp
    · have hne : List.replicate l 2 ≠ [] := by simp [hl]
      simp [hl, multipleTHarmonicStarIcc_of_lt_of_ne_nil hkm hne]
  induction n with
  | zero => exact hlt_case 0 (by omega)
  | succ n ih =>
    by_cases hlt : n + 1 < m
    · exact hlt_case (n + 1) hlt
    · have hle : m ≤ n + 1 := Nat.not_lt.mp hlt
      have hnorm := norm_sq_div_odd_sq_lt_one hm hle hz
      have hf_norm := summable_norm_multipleTHarmonicStarIcc_replicate_two hm n hz
      have hg_norm : Summable (fun j : ℕ ↦ ‖(z ^ 2 / (2 * ((n + 1 : ℕ) : ℂ) - 1) ^ 2) ^ j‖) :=
        (summable_geometric_of_lt_one (norm_nonneg _) hnorm).congr fun j ↦ (norm_pow _ j).symm
      have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
      rw [ih.tsum_eq, (hasSum_geometric_of_norm_lt_one hnorm).tsum_eq,
        ← Finset.prod_Icc_succ_top hle (fun k : ℕ ↦ (1 - z ^ 2 / (2 * (k : ℂ) - 1) ^ 2)⁻¹)]
        at hcauchy
      exact hcauchy.congr_fun fun l ↦
        multipleTHarmonicStarIcc_replicate_two_mul_pow hm hle z l

/-- Convergence of the infinite tail product
$\prod_{k=0}^\infty \left(1 - \frac{z^2}{(2(k + m) - 1)^2}\right)$ for $m \ge 1$ and
$z \in \mathbb{C}$. -/
theorem multipliable_one_sub_div_odd_sq {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    Multipliable (fun k : ℕ ↦ 1 - z ^ 2 / (2 * ((k + m : ℕ) : ℂ) - 1) ^ 2) := by
  refine multipliable_one_sub_of_summable ?_
  have hp : Summable (fun k : ℕ ↦ ‖z‖ ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left
      (‖z‖ ^ 2)).congr fun k ↦ by simp [one_div]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden_eq : 2 * ((k + m : ℕ) : ℂ) - 1 = ((2 * ((k + m : ℕ) : ℝ) - 1 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [norm_div, norm_pow, norm_pow, hden_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by push_cast; linarith), div_eq_mul_inv, ← one_div]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ‖z‖)
  have hle : ((k + 1 : ℕ) : ℝ) ≤ 2 * ((k + m : ℕ) : ℝ) - 1 := by
    push_cast; linarith
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)

/-- Nonvanishing of $\prod_{k=0}^\infty \left(1 - \frac{z^2}{(2(k + m) - 1)^2}\right)$ when
$m \ge 1$ and $\|z\| < 2m - 1$. -/
theorem tprod_one_sub_div_odd_sq_ne_zero {m : ℕ} (hm : 1 ≤ m)
    {z : ℂ} (hz : ‖z‖ < 2 * (m : ℝ) - 1) :
    ∏' k : ℕ, (1 - z ^ 2 / (2 * ((k + m : ℕ) : ℂ) - 1) ^ 2) ≠ 0 := by
  have heq : (fun k : ℕ ↦ 1 - z ^ 2 / (2 * ((k + m : ℕ) : ℂ) - 1) ^ 2) =
      fun k : ℕ ↦ 1 + (-(z ^ 2 / (2 * ((k + m : ℕ) : ℂ) - 1) ^ 2)) := by
    ext k; ring
  rw [heq]
  refine tprod_one_add_ne_zero_of_summable (fun k ↦ ?_) ?_
  · intro h0
    have h1 : z ^ 2 / (2 * ((k + m : ℕ) : ℂ) - 1) ^ 2 = 1 := by linear_combination -h0
    have hn : ‖z ^ 2 / (2 * ((k + m : ℕ) : ℂ) - 1) ^ 2‖ = 1 := by rw [h1, norm_one]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hden_eq : 2 * ((k + m : ℕ) : ℂ) - 1 = ((2 * ((k + m : ℕ) : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [norm_div, norm_pow, norm_pow, hden_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by push_cast; linarith)] at hn
    have hkm_pos : (0 : ℝ) < 2 * ((k + m : ℕ) : ℝ) - 1 := by push_cast; linarith
    have hlt : ‖z‖ < 2 * ((k + m : ℕ) : ℝ) - 1 := by
      have : (m : ℝ) ≤ (k + m : ℕ) := by exact_mod_cast Nat.le_add_left m k
      linarith
    have hdiv : ‖z‖ ^ 2 / (2 * ((k + m : ℕ) : ℝ) - 1) ^ 2 < 1 :=
      (div_lt_one (pow_pos hkm_pos 2)).mpr (pow_lt_pow_left₀ hlt (norm_nonneg z) (by decide))
    linarith
  · have hp : Summable (fun k : ℕ ↦ ‖z‖ ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left (‖z‖ ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hp
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hden_eq : 2 * ((k + m : ℕ) : ℂ) - 1 = ((2 * ((k + m : ℕ) : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [norm_neg, norm_div, norm_pow, norm_pow, hden_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by push_cast; linarith), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ‖z‖)
    have hle : ((k + 1 : ℕ) : ℝ) ≤ 2 * ((k + m : ℕ) : ℝ) - 1 := by push_cast; linarith
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)

/-- Infinite tail product generating identity for blocks of twos ($m \ge 1$, $\|z\| < 2m - 1$):
$\sum_{l=0}^\infty t_{\infty, m}^\star(\{2\}^l)\,z^{2l}
  = \left(\prod_{k=0}^\infty \left(1 - \frac{z^2}{(2(k + m) - 1)^2}\right)\right)^{-1}.$ -/
theorem hasSum_multipleTValueStarFrom_replicate_two {m : ℕ} (hm : 1 ≤ m)
    {z : ℂ} (hz : ‖z‖ < 2 * (m : ℝ) - 1) :
    HasSum
      (fun l : ℕ ↦ (multipleTValueStarFrom m (List.replicate l 2) : ℂ) * z ^ (2 * l))
      ((∏' k : ℕ, (1 - z ^ 2 / (2 * ((k + m : ℕ) : ℂ) - 1) ^ 2))⁻¹) := by
  have hprod_tendsto : ∀ w : ℂ, ‖w‖ < 2 * (m : ℝ) - 1 →
      Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.Icc m n, (1 - w ^ 2 / (2 * (k : ℂ) - 1) ^ 2)⁻¹) atTop
        (𝓝 ((∏' k : ℕ, (1 - w ^ 2 / (2 * ((k + m : ℕ) : ℂ) - 1) ^ 2))⁻¹)) := by
    intro w hw
    have hinv := ((multipliable_one_sub_div_odd_sq hm w).hasProd.inv₀
      (tprod_one_sub_div_odd_sq_ne_zero hm hw)).tendsto_prod_nat
    have hidx : Tendsto (fun n : ℕ ↦ n + 1 - m) atTop atTop :=
      tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N + m, fun n hn ↦ by omega⟩
    refine (hinv.comp hidx).congr' ?_
    filter_upwards [eventually_ge_atTop m] with n _hn
    dsimp only [Function.comp_apply]
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [add_comm m k]
  let bound : ℕ → ℝ := fun l ↦ multipleTValueStarFrom m (List.replicate l 2) * ‖z‖ ^ (2 * l)
  have hbound_nonneg : ∀ l : ℕ, 0 ≤ bound l := fun l ↦
    mul_nonneg (multipleTValueStarFrom_nonneg hm _) (by positivity)
  have hcast_prod : ∀ n : ℕ,
      (∏ k ∈ Finset.Icc m n, (1 - (‖z‖ : ℂ) ^ 2 / (2 * (k : ℂ) - 1) ^ 2)⁻¹) =
        ((∏ k ∈ Finset.Icc m n, (1 - ‖z‖ ^ 2 / (2 * (k : ℝ) - 1) ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro n; push_cast; rfl
  have hbound_sum : Summable bound := by
    have hw_lt : ‖(‖z‖ : ℂ)‖ < 2 * (m : ℝ) - 1 := by simpa using hz
    have hreal_lim : Tendsto
        (fun n : ℕ ↦ ∏ k ∈ Finset.Icc m n, (1 - ‖z‖ ^ 2 / (2 * (k : ℝ) - 1) ^ 2)⁻¹) atTop
        (𝓝 (Complex.re
          ((∏' k : ℕ, (1 - (‖z‖ : ℂ) ^ 2 / (2 * ((k + m : ℕ) : ℂ) - 1) ^ 2))⁻¹))) := by
      refine ((Complex.continuous_re.tendsto _).comp (hprod_tendsto (‖z‖ : ℂ) hw_lt)).congr
        fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hcast_prod n, Complex.ofReal_re]
    refine summable_of_sum_range_le hbound_nonneg
      (c := Complex.re
        ((∏' k : ℕ, (1 - (‖z‖ : ℂ) ^ 2 / (2 * ((k + m : ℕ) : ℂ) - 1) ^ 2))⁻¹)) fun N ↦ ?_
    have hpt : Tendsto
        (fun n : ℕ ↦ ∑ l ∈ Finset.range N,
          multipleTHarmonicStarIcc m n (List.replicate l 2) * ‖z‖ ^ (2 * l))
        atTop (𝓝 (∑ l ∈ Finset.range N, bound l)) :=
      tendsto_finsetSum _ fun l _ ↦
        (tendsto_multipleTHarmonicStarIcc hm (one_le_mem_replicate_two l)
          (two_le_head_replicate_two l)).mul_const _
    have hle_partial : ∀ n : ℕ,
        (∑ l ∈ Finset.range N, multipleTHarmonicStarIcc m n (List.replicate l 2) * ‖z‖ ^ (2 * l)) ≤
          ∏ k ∈ Finset.Icc m n, (1 - ‖z‖ ^ 2 / (2 * (k : ℝ) - 1) ^ 2)⁻¹ := by
      intro n
      have hhas := hasSum_multipleTHarmonicStarIcc_replicate_two hm n hw_lt
      have hhas_re := (Complex.reCLM.hasSum hhas).congr_fun fun l ↦ by
        have hc : (multipleTHarmonicStarIcc m n (List.replicate l 2) : ℂ) *
              (‖z‖ : ℂ) ^ (2 * l) =
            ((multipleTHarmonicStarIcc m n (List.replicate l 2) * ‖z‖ ^ (2 * l) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hc, Complex.reCLM_apply, Complex.ofReal_re]
      rw [hcast_prod n, Complex.reCLM_apply, Complex.ofReal_re] at hhas_re
      exact hhas_re.summable.sum_le_tsum (Finset.range N)
        (fun l _ ↦ mul_nonneg (multipleTHarmonicStarIcc_nonneg hm n _) (by positivity))
        |>.trans_eq hhas_re.tsum_eq
    exact le_of_tendsto_of_tendsto' hpt hreal_lim hle_partial
  have hnorm_bound : ∀ (n l : ℕ),
      ‖(multipleTHarmonicStarIcc m n (List.replicate l 2) : ℂ) * z ^ (2 * l)‖ ≤ bound l := by
    intro n l
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (multipleTHarmonicStarIcc_nonneg hm n _), norm_pow]
    exact mul_le_mul_of_nonneg_right
      (multipleTHarmonicStarIcc_le_multipleTValueStarFrom hm (one_le_mem_replicate_two l)
        (two_le_head_replicate_two l) n)
      (by positivity)
  have h_tendsto_term : ∀ l : ℕ,
      Tendsto (fun n : ℕ ↦ (multipleTHarmonicStarIcc m n (List.replicate l 2) : ℂ) * z ^ (2 * l))
        atTop (𝓝 ((multipleTValueStarFrom m (List.replicate l 2) : ℂ) * z ^ (2 * l))) := by
    intro l
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_multipleTHarmonicStarIcc hm (one_le_mem_replicate_two l)
        (two_le_head_replicate_two l))).mul_const _
  have htannery : Tendsto
      (fun n : ℕ ↦ ∑' l : ℕ, (multipleTHarmonicStarIcc m n (List.replicate l 2) : ℂ) * z ^ (2 * l))
      atTop (𝓝 (∑' l : ℕ, (multipleTValueStarFrom m (List.replicate l 2) : ℂ) * z ^ (2 * l))) :=
    tendsto_tsum_of_dominated_convergence hbound_sum h_tendsto_term
      (by filter_upwards with n l; exact hnorm_bound n l)
  have htsum_eq : ∀ n : ℕ,
      (∑' l : ℕ, (multipleTHarmonicStarIcc m n (List.replicate l 2) : ℂ) * z ^ (2 * l)) =
        ∏ k ∈ Finset.Icc m n, (1 - z ^ 2 / (2 * (k : ℂ) - 1) ^ 2)⁻¹ :=
    fun n ↦ (hasSum_multipleTHarmonicStarIcc_replicate_two hm n hz).tsum_eq
  simp_rw [htsum_eq] at htannery
  have hlim_eq := tendsto_nhds_unique htannery (hprod_tendsto z hz)
  have hsummable_lim : Summable
      (fun l : ℕ ↦ (multipleTValueStarFrom m (List.replicate l 2) : ℂ) * z ^ (2 * l)) :=
    hbound_sum.of_norm_bounded fun l ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (multipleTValueStarFrom_nonneg hm _), norm_pow]
  exact hlim_eq ▸ hsummable_lim.hasSum

end GeneratingProducts

section EulerNumberEvaluations

open Filter Finset MultipleZeta
open scoped Topology

/-- Real Euler cosine infinite product $\prod_{k=0}^\infty \left(1 - \frac{q^2}{(2k+1)^2}\right) =
\cos(\pi q / 2)$ for $0 < q < 1$. -/
theorem tendsto_prod_one_sub_sq_div_odd_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - q ^ 2 / (2 * (k : ℝ) + 1) ^ 2)) atTop
      (𝓝 (Real.cos (Real.pi * q / 2))) := by
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hsin_num : Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range (2 * N), (1 - q ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)) atTop
      (𝓝 (Real.sin (Real.pi * q) / (Real.pi * q))) := by
    have hpiq : Real.pi * q ≠ 0 := mul_ne_zero Real.pi_ne_zero hq0.ne'
    refine (((Real.tendsto_euler_sin_prod q).div_const (Real.pi * q)).comp h2N).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [mul_div_cancel_left₀ _ hpiq]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    push_cast; rfl
  have hsin_den : Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - (q / 2) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)) atTop
      (𝓝 (Real.sin (Real.pi * (q / 2)) / (Real.pi * (q / 2)))) := by
    have hpiq2 : Real.pi * (q / 2) ≠ 0 := mul_ne_zero Real.pi_ne_zero (half_pos hq0).ne'
    refine ((Real.tendsto_euler_sin_prod (q / 2)).div_const (Real.pi * (q / 2))).congr fun N ↦ ?_
    rw [mul_div_cancel_left₀ _ hpiq2]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    push_cast; rfl
  have hden_ne : Real.sin (Real.pi * (q / 2)) / (Real.pi * (q / 2)) ≠ 0 := by
    refine div_ne_zero (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (half_pos hq0)) ?_).ne'
      (mul_ne_zero Real.pi_ne_zero (half_pos hq0).ne')
    nlinarith [Real.pi_pos]
  have hcos_eq : (Real.sin (Real.pi * q) / (Real.pi * q)) /
      (Real.sin (Real.pi * (q / 2)) / (Real.pi * (q / 2))) = Real.cos (Real.pi * q / 2) := by
    have h2 : Real.pi * q = 2 * (Real.pi * q / 2) := by ring
    have h2' : Real.pi * (q / 2) = Real.pi * q / 2 := by ring
    have hsin2 : Real.sin (Real.pi * q / 2) ≠ 0 := by
      rw [← h2']
      exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (half_pos hq0))
        (by nlinarith [Real.pi_pos])).ne'
    rw [h2', h2, Real.sin_two_mul]
    field_simp [hsin2, Real.pi_ne_zero, hq0.ne']
  have hsplit : ∀ N : ℕ,
      (∏ k ∈ Finset.range (2 * N), (1 - q ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)) /
        (∏ k ∈ Finset.range N, (1 - (q / 2) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)) =
      ∏ k ∈ Finset.range N, (1 - q ^ 2 / (2 * (k : ℝ) + 1) ^ 2) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h2N1 : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
      rw [h2N1, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ (n := N),
        Finset.prod_range_succ (n := N)]
      have hden_ne' : 1 - (q / 2) ^ 2 / ((N + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by
        have h1 : (q / 2) ^ 2 / ((N + 1 : ℕ) : ℝ) ^ 2 < 1 := by
          have hlt : q / 2 < ((N + 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.succ_pos N
            linarith
          exact (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hlt (by positivity) (by decide))
        linarith
      have hmatch_even : (1 - q ^ 2 / (((2 * N + 1 + 1 : ℕ) : ℝ)) ^ 2) =
          1 - (q / 2) ^ 2 / ((N + 1 : ℕ) : ℝ) ^ 2 := by
        have hcast : ((2 * N + 1 + 1 : ℕ) : ℝ) = 2 * ((N + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, mul_pow, div_pow, div_mul_eq_div_div_swap]
        ring
      have hmatch_odd : (1 - q ^ 2 / (((2 * N + 1 : ℕ) : ℝ)) ^ 2) =
          1 - q ^ 2 / (2 * (N : ℝ) + 1) ^ 2 := by
        push_cast; ring
      rw [hmatch_even, hmatch_odd]
      set A := ∏ x ∈ range (2 * N), (1 - q ^ 2 / ((x + 1 : ℕ) : ℝ) ^ 2)
      set B := ∏ x ∈ range N, (1 - (q / 2) ^ 2 / ((x + 1 : ℕ) : ℝ) ^ 2)
      set C := 1 - q ^ 2 / (2 * (N : ℝ) + 1) ^ 2
      set D := 1 - (q / 2) ^ 2 / ((N + 1 : ℕ) : ℝ) ^ 2
      change A * C * D / (B * D) = (∏ k ∈ range N, (1 - q ^ 2 / (2 * (k : ℝ) + 1) ^ 2)) * C
      rw [← ih]
      field_simp [hden_ne']
  rw [← hcos_eq]
  exact (hsin_num.div hsin_den hden_ne).congr hsplit

/-- Real secant generating series for `PaperLib.MultipleTValue.multipleTValueStar` on blocks of
twos $\{2\}^a$ ($0 < q < 1$):
$\sum_{a=0}^\infty t^\star(\{2\}^a)\,q^{2a} = \frac{1}{\cos(\pi q / 2)}$. -/
theorem hasSum_multipleTValueStar_replicate_two_cos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun a : ℕ ↦ multipleTValueStar (List.replicate a 2) * q ^ (2 * a))
      (1 / Real.cos (Real.pi * q / 2)) := by
  have hz_lt : ‖(q : ℂ)‖ < 2 * ((1 : ℕ) : ℝ) - 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    norm_num; exact hq1
  have hC := hasSum_multipleTValueStarFrom_replicate_two (m := 1) le_rfl (z := (q : ℂ)) hz_lt
  have hprod_C := (multipliable_one_sub_div_odd_sq (m := 1) le_rfl (q : ℂ)).hasProd.tendsto_prod_nat
  have hprod_re : Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - q ^ 2 / (2 * (k : ℝ) + 1) ^ 2)) atTop
      (𝓝 (Complex.re (∏' k : ℕ, (1 - (q : ℂ) ^ 2 / (2 * ((k + 1 : ℕ) : ℂ) - 1) ^ 2)))) := by
    refine ((Complex.continuous_re.tendsto _).comp hprod_C).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    have hc : (∏ i ∈ range N, (1 - (q : ℂ) ^ 2 / (2 * ((i + 1 : ℕ) : ℂ) - 1) ^ 2)) =
        ((∏ k ∈ range N, (1 - q ^ 2 / (2 * (k : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      ring
    rw [hc, Complex.ofReal_re]
  have hprod_im :
      Complex.im (∏' k : ℕ, (1 - (q : ℂ) ^ 2 / (2 * ((k + 1 : ℕ) : ℂ) - 1) ^ 2)) = 0 := by
    have him : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
        (𝓝 (Complex.im (∏' k : ℕ, (1 - (q : ℂ) ^ 2 / (2 * ((k + 1 : ℕ) : ℂ) - 1) ^ 2)))) := by
      refine ((Complex.continuous_im.tendsto _).comp hprod_C).congr fun N ↦ ?_
      dsimp only [Function.comp_apply]
      have hc : (∏ i ∈ range N, (1 - (q : ℂ) ^ 2 / (2 * ((i + 1 : ℕ) : ℂ) - 1) ^ 2)) =
          ((∏ k ∈ range N, (1 - q ^ 2 / (2 * (k : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
        push_cast
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        ring
      rw [hc, Complex.ofReal_im]
    exact (tendsto_nhds_unique tendsto_const_nhds him).symm
  have hre_eq : Complex.re (∏' k : ℕ, (1 - (q : ℂ) ^ 2 / (2 * ((k + 1 : ℕ) : ℂ) - 1) ^ 2)) =
      Real.cos (Real.pi * q / 2) :=
    tendsto_nhds_unique hprod_re (tendsto_prod_one_sub_sq_div_odd_sq hq0 hq1)
  have htprod_eq : (∏' k : ℕ, (1 - (q : ℂ) ^ 2 / (2 * ((k + 1 : ℕ) : ℂ) - 1) ^ 2)) =
      ((Real.cos (Real.pi * q / 2) : ℝ) : ℂ) :=
    Complex.ext hre_eq hprod_im
  have hre_inv : Complex.re ((∏' k : ℕ, (1 - (q : ℂ) ^ 2 / (2 * ((k + 1 : ℕ) : ℂ) - 1) ^ 2))⁻¹) =
      1 / Real.cos (Real.pi * q / 2) := by
    rw [htprod_eq, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  rw [← hre_inv]
  refine (Complex.reCLM.hasSum hC).congr_fun fun a ↦ ?_
  have hc : (multipleTValueStarFrom 1 (List.replicate a 2) : ℂ) * (q : ℂ) ^ (2 * a) =
      ((multipleTValueStar (List.replicate a 2) * q ^ (2 * a) : ℝ) : ℂ) := by
    rw [multipleTValueStarFrom_one]; push_cast; rfl
  rw [hc, Complex.reCLM_apply, Complex.ofReal_re]

private lemma hasSum_eulerNumber_cos_series {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun a : ℕ ↦
      ((-1 : ℝ) ^ a * Real.pi ^ (2 * a) * (eulerNumber (2 * a) : ℝ) /
        ((4 : ℝ) ^ a * ((2 * a).factorial : ℝ))) * q ^ (2 * a))
      (1 / Real.cos (Real.pi * q / 2)) := by
  have hz : ‖Complex.I * Real.pi * (q : ℂ)‖ < Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hq0]
    nlinarith [Real.pi_pos]
  have hgen := hasSum_aeval_euler_mul_pow_div_factorial (1 / 2 : ℂ) hz
  have hker : eulerGenKernel (1 / 2 : ℂ) (Complex.I * Real.pi * (q : ℂ)) =
      ((1 / Real.cos (Real.pi * q / 2) : ℝ) : ℂ) := by
    rw [eulerGenKernel_def]
    have hcos_C : ((Real.cos (Real.pi * q / 2) : ℝ) : ℂ) =
        (Complex.exp (Complex.I * (Real.pi * (q : ℂ) / 2)) +
          Complex.exp (-(Complex.I * (Real.pi * (q : ℂ) / 2)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      congr 1; congr 1 <;> push_cast <;> ring_nf
    have hexp_half : Complex.exp (1 / 2 * (Complex.I * Real.pi * (q : ℂ))) =
        Complex.exp (Complex.I * (Real.pi * (q : ℂ) / 2)) := by congr 1; ring
    have hexp_full : Complex.exp (Complex.I * Real.pi * (q : ℂ)) =
        Complex.exp (Complex.I * (Real.pi * (q : ℂ) / 2)) *
          Complex.exp (Complex.I * (Real.pi * (q : ℂ) / 2)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp_ne : Complex.exp (Complex.I * (Real.pi * (q : ℂ) / 2)) ≠ 0 := Complex.exp_ne_zero _
    have hexp_neg : Complex.exp (-(Complex.I * (Real.pi * (q : ℂ) / 2))) =
        (Complex.exp (Complex.I * (Real.pi * (q : ℂ) / 2)))⁻¹ := Complex.exp_neg _
    rw [hexp_half, hexp_full]
    have hden : Complex.exp (Complex.I * (Real.pi * (q : ℂ) / 2)) *
          Complex.exp (Complex.I * (Real.pi * (q : ℂ) / 2)) + 1 ≠ 0 := by
      have := Complex.exp_add_one_ne_zero_of_norm_lt_pi hz
      rwa [← hexp_full]
    rw [Complex.ofReal_div, Complex.ofReal_one, hcos_C, hexp_neg]
    field_simp [hexp_ne, hden]
  rw [hker] at hgen
  have hsum := hgen.summable
  let f : ℕ → ℂ := fun n ↦
    Polynomial.aeval (1 / 2 : ℂ) (Polynomial.euler n) *
      (Complex.I * Real.pi * (q : ℂ)) ^ n / (n.factorial : ℂ)
  have hev : Summable (fun a : ℕ ↦ f (2 * a)) :=
    hsum.comp_injective fun _ _ h ↦ by omega
  have hod : Summable (fun a : ℕ ↦ f (2 * a + 1)) :=
    hsum.comp_injective fun _ _ h ↦ by omega
  have h12 : (1 / 2 : ℂ) = algebraMap ℚ ℂ (1 / 2 : ℚ) := by norm_num
  have htsum : (∑' a : ℕ, f (2 * a)) = ((1 / Real.cos (Real.pi * q / 2) : ℝ) : ℂ) := by
    have hsplit : (∑' a : ℕ, f (2 * a)) + (∑' a : ℕ, f (2 * a + 1)) = ∑' n : ℕ, f n :=
      tsum_even_add_odd hev hod
    have hodd_zero : (∑' a : ℕ, f (2 * a + 1)) = 0 := by
      refine (tsum_congr fun a ↦ ?_).trans tsum_zero
      dsimp only [f]
      have heval : Polynomial.aeval (1 / 2 : ℂ) (Polynomial.euler (2 * a + 1)) = 0 := by
        rw [h12, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
        have hE : (Polynomial.euler (2 * a + 1)).eval (1 / 2 : ℚ) = 0 := by
          have hzero := eulerNumber_two_mul_add_one a
          rw [eulerNumber_def] at hzero
          exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ two_ne_zero)
        rw [hE, map_zero]
      rw [heval, zero_mul, zero_div]
    rw [hodd_zero, add_zero] at hsplit
    exact hsplit.trans hgen.tsum_eq
  have hhas_even : HasSum (fun a : ℕ ↦ f (2 * a)) ((1 / Real.cos (Real.pi * q / 2) : ℝ) : ℂ) := by
    rw [← htsum]
    exact hev.hasSum
  refine (Complex.reCLM.hasSum hhas_even).congr_fun fun a ↦ ?_
  dsimp only [f]
  have heval : Polynomial.aeval (1 / 2 : ℂ) (Polynomial.euler (2 * a)) =
      ((eulerNumber (2 * a) : ℝ) : ℂ) / (4 : ℂ) ^ a := by
    rw [h12, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    have hE : (Polynomial.euler (2 * a)).eval (1 / 2 : ℚ) = (eulerNumber (2 * a) : ℚ) / 4 ^ a := by
      have hpow4 : (4 : ℚ) ^ a = 2 ^ (2 * a) := by rw [pow_mul]; norm_num
      rw [eulerNumber_def, hpow4, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]
    rw [hE, map_div₀]
    norm_num [map_pow, eq_ratCast]
  have hI : (Complex.I * Real.pi * (q : ℂ)) ^ (2 * a) =
      ((-1 : ℝ) ^ a * Real.pi ^ (2 * a) * q ^ (2 * a) : ℝ) := by
    rw [mul_pow, mul_pow, pow_mul, Complex.I_sq]
    push_cast; ring
  have hterm : Polynomial.aeval (1 / 2 : ℂ) (Polynomial.euler (2 * a)) *
        (Complex.I * Real.pi * (q : ℂ)) ^ (2 * a) / ((2 * a).factorial : ℂ) =
      ((((-1 : ℝ) ^ a * Real.pi ^ (2 * a) * (eulerNumber (2 * a) : ℝ) /
          ((4 : ℝ) ^ a * ((2 * a).factorial : ℝ))) * q ^ (2 * a) : ℝ) : ℂ) := by
    rw [heval, hI]
    push_cast; ring
  rw [hterm, Complex.reCLM_apply, Complex.ofReal_re]

/-- Closed-form evaluation of multiple $t$-star values on blocks of twos $\{2\}^a$ for all
$a \in \mathbb{N}$:
$t^\star(\{2\}^a) = \frac{(-1)^a \pi^{2a} E_{2a}}{4^a (2a)!}.$ -/
theorem multipleTValueStar_replicate_two (a : ℕ) :
    multipleTValueStar (List.replicate a 2) =
      (-1 : ℝ) ^ a * Real.pi ^ (2 * a) * (eulerNumber (2 * a) : ℝ) /
        ((4 : ℝ) ^ a * ((2 * a).factorial : ℝ)) :=
  eq_of_hasSum_mul_pow_two_mul
    (fun hq0 hq1 ↦ hasSum_multipleTValueStar_replicate_two_cos hq0 hq1)
    (fun hq0 hq1 ↦ hasSum_eulerNumber_cos_series hq0 hq1) a

/-- Euler's closed-form evaluation of the depth-$1$ alternating multiple $t$-value
$t(\overline{2a+1})$ for all $a \in \mathbb{N}$:
$t(\overline{2a+1}) = -\frac{(-1)^a \pi^{2a+1} E_{2a}}{4^{a+1} (2a)!}.$ -/
theorem altMultipleTValue_neg_two_mul_add_one (a : ℕ) :
    altMultipleTValue [SignedIndex.ofNeg (by omega : 1 ≤ 2 * a + 1)] =
      -((-1 : ℝ) ^ a * Real.pi ^ (2 * a + 1) * (eulerNumber (2 * a) : ℝ) /
        ((4 : ℝ) ^ (a + 1) * ((2 * a).factorial : ℝ))) := by
  rw [altMultipleTValue_neg_eq_neg_dirichletBeta (by omega : 1 ≤ 2 * a + 1),
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    PaperLib.DirichletBeta.dirichletBeta_two_mul_add_one_re a,
    show (2 : ℝ) ^ (2 * a + 2) = (4 : ℝ) ^ (a + 1) by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_add, mul_one]]
  ring

end EulerNumberEvaluations

end PaperLib.MultipleTValue
