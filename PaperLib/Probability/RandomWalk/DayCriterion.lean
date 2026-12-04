module

public import PaperLib.GroupTheory.Amenable.Kesten
public import PaperLib.Probability.RandomWalk.GroupConvolution
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.GroupTheory.Amenable.FreeGroup

/-!
# Day's Non-Symmetric Contraction Criterion for Group Random Walks

This module formalizes Day's non-symmetric contraction theorem (Day, 1964) for arbitrary
(possibly infinitely supported, non-symmetric) random walks $\mu \in \mathcal{P}(G)$ (`PMF G`):

1. **$\ell^2$ Markov averaging operator**: `PMF.markovOp`, an $\ell^2$-convergent operator
   $M_\mu \xi = \sum_{s \in G} \mu(s) \lambda_G(s) \xi$ on `Lp ℝ 2 (count : Measure G)` with
   $\lVert M_\mu \rVert \le 1$, convolution homomorphism $M_{\mu * \nu} = M_\mu M_\nu$, and
   spectral-radius bound $\lambda(G, \mu) \le \lVert M_\mu \rVert$.
2. **Lazy walk spectral amplification**: `PMF.lazyWalk`, satisfying the binomial expansion
   $\mu_L^{* n} = 2^{-n} \sum_{j=0}^n \binom{n}{j} \mu^{* j}$, lower bound
   $\mu_L^{* (2k)}(1) \ge (2k + 1)^{-1} \mu^{* k}(1)$, and $\lambda(G, \mu_L) = 1$ whenever
   $\lambda(G, \mu) = 1$.
3. **Day's non-symmetric contraction theorem**:
   `PMF.hasFoelnerSets_of_isNonDegenerate_spectralRadius_eq_one`,
   `PMF.spectralRadius_lt_one_of_not_hasFoelnerSets`, and
   `PMF.spectralRadius_lt_one_of_not_amenable`, proving via the parallelogram identity on
   $\frac{1}{2}(\lambda_G(s)\xi + \xi)$ and the Hulanicki–Reiter theorem that if $\mu$ is
   non-degenerate and $G$ does not admit Følner sets (equivalently, is non-amenable as a discrete
   group), then $\lambda(G, \mu) < 1$.
4. **Concrete free-group contraction example**: `PMF.freeGroupUniformWalk` on
   `FreeGroup (Fin 2)` satisfies `PMF.spectralRadius_freeGroupUniformWalk_lt_one`.

## Main declarations

- `PMF.markovOp`, `PMF.markovOp_apply`, `PMF.norm_markovOp_le_one`,
  `PMF.markovOp_mulConv`, `PMF.markovOp_mulConvPow`,
  `PMF.inner_unitMassOne_markovOp_unitMassOne`, `PMF.spectralRadius_le_norm_markovOp`.
- `PMF.hasFoelnerSets_of_isNonDegenerate_spectralRadius_eq_one`,
  `PMF.spectralRadius_lt_one_of_not_hasFoelnerSets`,
  `PMF.spectralRadius_lt_one_of_not_amenable`.
- `PMF.freeGroupUniformWalk`, `PMF.isNonDegenerate_freeGroupUniformWalk`,
  `PMF.spectralRadius_freeGroupUniformWalk_lt_one`.
-/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Finset InnerProductSpace Pointwise Topology

namespace PMF

section LazyWalk

variable {G : Type*} [Group G]

/-- The lazy random walk `(1/2) δ_1 + (1/2) μ` associated to `μ : PMF G`. -/
@[expose]
public def lazyWalk (μ : PMF G) : PMF G :=
  ⟨fun g : G ↦ (2⁻¹ : ℝ≥0∞) * (PMF.pure (1 : G) g + μ g), by
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    rw [ENNReal.tsum_mul_left, tsum_add, (PMF.pure (1 : G)).tsum_coe, μ.tsum_coe,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- Pointwise evaluation of `PMF.lazyWalk` in `ℝ≥0∞`. -/
@[simp]
public theorem lazyWalk_apply (μ : PMF G) (g : G) :
    lazyWalk μ g = (2⁻¹ : ℝ≥0∞) * (PMF.pure (1 : G) g + μ g) := rfl

/-- Real singleton weight of `lazyWalk μ`. -/
public theorem toReal_lazyWalk_apply (μ : PMF G) (g : G) :
    (lazyWalk μ g).toReal = (2⁻¹ : ℝ) * ((PMF.pure (1 : G) g).toReal + (μ g).toReal) := by
  rw [lazyWalk_apply, ENNReal.toReal_mul,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (μ.apply_ne_top g)]
  norm_num

private lemma mulConv_left_lazyWalk_toReal (μ ν : PMF G) (g : G) :
    ((ν.mulConv (lazyWalk μ)) g).toReal =
      (2⁻¹ : ℝ) * ((ν g).toReal + ((ν.mulConv μ) g).toReal) := by
  rw [toReal_mulConv_apply]
  have hterm (s : G) :
      (ν s).toReal * (lazyWalk μ (s⁻¹ * g)).toReal =
        (2⁻¹ : ℝ) * ((ν s).toReal * (PMF.pure (1 : G) (s⁻¹ * g)).toReal +
          (ν s).toReal * (μ (s⁻¹ * g)).toReal) := by
    rw [toReal_lazyWalk_apply]; ring
  have hs1 : Summable fun s : G ↦ (ν s).toReal * (PMF.pure (1 : G) (s⁻¹ * g)).toReal :=
    ν.summable_toReal_mulConv (PMF.pure 1) g
  have hs2 : Summable fun s : G ↦ (ν s).toReal * (μ (s⁻¹ * g)).toReal :=
    ν.summable_toReal_mulConv μ g
  simp_rw [hterm]
  rw [tsum_mul_left, hs1.tsum_add hs2, ← toReal_mulConv_apply, ← toReal_mulConv_apply,
    mulConv_pure_one]

/-- Exact binomial expansion for convolution powers of `lazyWalk μ`. -/
public theorem toReal_mulConvPow_lazyWalk (μ : PMF G) :
    ∀ (n : ℕ) (g : G),
      ((lazyWalk μ).mulConvPow n g).toReal =
        (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (μ.mulConvPow j g).toReal
  | 0, g => by simp
  | n + 1, g => by
    rw [mulConvPow_succ, mulConv_left_lazyWalk_toReal]
    have hsplit (s : G) :
        ((lazyWalk μ).mulConvPow n s).toReal * (μ (s⁻¹ * g)).toReal =
          (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * ((μ.mulConvPow j s).toReal * (μ (s⁻¹ * g)).toReal) := by
      rw [toReal_mulConvPow_lazyWalk μ n s, mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    have hsj (j : ℕ) : Summable fun s : G ↦
        (n.choose j : ℝ) * ((μ.mulConvPow j s).toReal * (μ (s⁻¹ * g)).toReal) :=
      ((μ.mulConvPow j).summable_toReal_mulConv μ g).mul_left _
    have hconv : (((lazyWalk μ).mulConvPow n).mulConv μ g).toReal =
        (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (μ.mulConvPow (j + 1) g).toReal := by
      rw [toReal_mulConv_apply]
      simp_rw [hsplit]
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ ↦ hsj j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [tsum_mul_left, ← toReal_mulConv_apply, ← mulConvPow_succ]
    rw [toReal_mulConvPow_lazyWalk μ n g, hconv]
    have hexp : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (μ.mulConvPow j g).toReal +
        (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (μ.mulConvPow (j + 1) g).toReal) =
        (2 : ℝ)⁻¹ ^ (n + 1) * (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (μ.mulConvPow j g).toReal +
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (μ.mulConvPow (j + 1) g).toReal) := by
      rw [pow_succ']; ring
    rw [hexp]
    congr 1
    have hA := Finset.sum_range_succ' (fun j ↦ (n.choose j : ℝ) * (μ.mulConvPow j g).toReal) n
    have hB := Finset.sum_range_succ (fun j ↦ (n.choose j : ℝ) * (μ.mulConvPow (j + 1) g).toReal) n
    have hC := Finset.sum_range_succ'
      (fun j ↦ ((n + 1).choose j : ℝ) * (μ.mulConvPow j g).toReal) (n + 1)
    have hD := Finset.sum_range_succ
      (fun k ↦ ((n + 1).choose (k + 1) : ℝ) * (μ.mulConvPow (k + 1) g).toReal) n
    have hpascal :
        (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * (μ.mulConvPow (k + 1) g).toReal) +
          ∑ k ∈ Finset.range n, (n.choose k : ℝ) * (μ.mulConvPow (k + 1) g).toReal =
          ∑ k ∈ Finset.range n,
            ((n + 1).choose (k + 1) : ℝ) * (μ.mulConvPow (k + 1) g).toReal := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_mul, add_comm, ← Nat.cast_add, ← Nat.choose_succ_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul] at hA hB hC hD
    linarith

private lemma mulConvPow_lazyWalk_even_ge (μ : PMF G) (k : ℕ) :
    (2 * k + 1 : ℝ)⁻¹ * (μ.mulConvPow k 1).toReal ≤
      ((lazyWalk μ).mulConvPow (2 * k) 1).toReal := by
  rw [toReal_mulConvPow_lazyWalk]
  have hk_mem : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
  have hsingle : ((2 * k).choose k : ℝ) * (μ.mulConvPow k 1).toReal ≤
      ∑ j ∈ Finset.range (2 * k + 1), ((2 * k).choose j : ℝ) * (μ.mulConvPow j 1).toReal :=
    Finset.single_le_sum
      (f := fun j ↦ ((2 * k).choose j : ℝ) * (μ.mulConvPow j 1).toReal)
      (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hk_mem
  have hbinom_max : (2 : ℝ) ^ (2 * k) ≤ (2 * k + 1 : ℝ) * ((2 * k).choose k : ℝ) := by
    have hsum : (2 : ℝ) ^ (2 * k) = ∑ j ∈ Finset.range (2 * k + 1), ((2 * k).choose j : ℝ) := by
      exact_mod_cast (Nat.sum_range_choose (2 * k)).symm
    have hdiv : 2 * k / 2 = k := by omega
    rw [hsum]
    calc ∑ j ∈ Finset.range (2 * k + 1), ((2 * k).choose j : ℝ)
        ≤ ∑ _ ∈ Finset.range (2 * k + 1), ((2 * k).choose k : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hle := Nat.choose_le_middle j (2 * k)
            rw [hdiv] at hle
            exact Nat.cast_le.mpr hle
      _ = (2 * k + 1 : ℝ) * ((2 * k).choose k : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hchoose_ge : (2 * k + 1 : ℝ)⁻¹ * (2 : ℝ) ^ (2 * k) ≤ ((2 * k).choose k : ℝ) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hbinom_max
  calc (2 * k + 1 : ℝ)⁻¹ * (μ.mulConvPow k 1).toReal
      = (2 : ℝ)⁻¹ ^ (2 * k) * (((2 * k + 1 : ℝ)⁻¹ * (2 : ℝ) ^ (2 * k)) *
          (μ.mulConvPow k 1).toReal) := by
        have hpow2 : (2 : ℝ)⁻¹ ^ (2 * k) * (2 : ℝ) ^ (2 * k) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
        calc (2 * k + 1 : ℝ)⁻¹ * (μ.mulConvPow k 1).toReal
            = 1 * ((2 * k + 1 : ℝ)⁻¹ * (μ.mulConvPow k 1).toReal) := (one_mul _).symm
          _ = ((2 : ℝ)⁻¹ ^ (2 * k) * (2 : ℝ) ^ (2 * k)) *
                ((2 * k + 1 : ℝ)⁻¹ * (μ.mulConvPow k 1).toReal) := by rw [hpow2]
          _ = _ := by ring
    _ ≤ (2 : ℝ)⁻¹ ^ (2 * k) * (((2 * k).choose k : ℝ) * (μ.mulConvPow k 1).toReal) := by
        gcongr
    _ ≤ (2 : ℝ)⁻¹ ^ (2 * k) * ∑ j ∈ Finset.range (2 * k + 1),
          ((2 * k).choose j : ℝ) * (μ.mulConvPow j 1).toReal := by
        gcongr

private lemma tendsto_two_mul_add_one_inv_rpow :
    Tendsto (fun k : ℕ ↦ ((2 * (k : ℝ) + 1)⁻¹) ^ ((2 * (k : ℝ))⁻¹)) atTop (𝓝 1) := by
  have hfun : (fun k : ℕ ↦ ((2 * (k : ℝ) + 1)⁻¹) ^ ((2 * (k : ℝ))⁻¹)) =ᶠ[atTop]
      fun k : ℕ ↦ Real.exp (-(Real.log (2 * (k : ℝ) + 1) / (2 * (k : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    rw [Real.rpow_def_of_pos (inv_pos.mpr hpos), Real.log_inv]
    congr 1
    ring
  refine Tendsto.congr' hfun.symm ?_
  have hlim0 : Tendsto (fun k : ℕ ↦ Real.log (2 * (k : ℝ) + 1) / (2 * (k : ℝ))) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun k : ℕ ↦ 2 * (Real.sqrt (k : ℝ))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ)⁻¹)) atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp h1
      rw [Real.sqrt_zero] at h2
      have h3 := h2.const_mul 2
      rw [mul_zero] at h3
      exact h3.congr fun k ↦ by rw [Real.sqrt_inv]
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < k := by positivity
    have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hlog_nn : 0 ≤ Real.log (2 * (k : ℝ) + 1) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (div_nonneg hlog_nn (by positivity))]
    have hsqrt_pos : 0 < Real.sqrt (2 * (k : ℝ) + 1) := Real.sqrt_pos.mpr h2k1_pos
    have hlog_le : Real.log (2 * (k : ℝ) + 1) ≤ 4 * Real.sqrt (k : ℝ) := by
      have hsq : Real.sqrt (2 * (k : ℝ) + 1) ^ 2 = 2 * (k : ℝ) + 1 := Real.sq_sqrt h2k1_pos.le
      have hlog_sq : Real.log (2 * (k : ℝ) + 1) =
          2 * Real.log (Real.sqrt (2 * (k : ℝ) + 1)) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; push_cast; rfl
      have hle_self : Real.log (Real.sqrt (2 * (k : ℝ) + 1)) ≤ Real.sqrt (2 * (k : ℝ) + 1) :=
        (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
      have hsqrt_4k : Real.sqrt (2 * (k : ℝ) + 1) ≤ 2 * Real.sqrt (k : ℝ) := by
        have h4 : (2 : ℝ) * Real.sqrt (k : ℝ) = Real.sqrt (4 * (k : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two]
        rw [h4]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    calc Real.log (2 * (k : ℝ) + 1) / (2 * (k : ℝ))
        ≤ (4 * Real.sqrt (k : ℝ)) / (2 * (k : ℝ)) := by gcongr
      _ = 2 * (Real.sqrt (k : ℝ) / (k : ℝ)) := by ring
      _ = 2 * (Real.sqrt (k : ℝ))⁻¹ := by
          congr 1
          rw [div_eq_mul_inv]
          nth_rw 2 [← Real.mul_self_sqrt hk_pos.le]
          field_simp
  have hneg0 : Tendsto (fun k : ℕ ↦ -(Real.log (2 * (k : ℝ) + 1) / (2 * (k : ℝ))))
      atTop (𝓝 0) := by
    simpa using hlim0.neg
  have hexp : Tendsto Real.exp (𝓝 0) (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto
  rw [Real.exp_zero] at hexp
  exact hexp.comp hneg0

/-- **Lazy-Walk Spectral Amplification**: if `μ.spectralRadius = 1`, then
`(lazyWalk μ).spectralRadius = 1`. -/
public theorem spectralRadius_lazyWalk_eq_one (μ : PMF G) (h1 : μ.spectralRadius = 1) :
    (lazyWalk μ).spectralRadius = 1 := by
  refine le_antisymm (lazyWalk μ).spectralRadius_le_one ?_
  have hle : ∀ u < (1 : ℝ), u ≤ (lazyWalk μ).spectralRadius := by
    intro u hu
    by_cases hu0 : u ≤ 0
    · exact hu0.trans (lazyWalk μ).spectralRadius_nonneg
    push Not at hu0
    let b : ℝ := (u + 1) / 2
    have hb_def : b = (u + 1) / 2 := rfl
    have hb_pos : 0 < b := by linarith
    have hb_lt1 : b < 1 := by linarith
    have hbu : u < Real.sqrt b := Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hfreq : ∃ᶠ k : ℕ in atTop, b < ((μ.mulConvPow k 1).toReal) ^ ((k : ℝ)⁻¹) := by
      have hb_lt : b < μ.spectralRadius := h1.symm ▸ hb_lt1
      exact frequently_lt_of_lt_limsup μ.isCoboundedUnder_returnProb_rpow_inv hb_lt
    have hev_prod : ∀ᶠ k : ℕ in atTop,
        u < ((2 * (k : ℝ) + 1)⁻¹) ^ ((2 * (k : ℝ))⁻¹) * Real.sqrt b := by
      have hmul := tendsto_two_mul_add_one_inv_rpow.mul_const (Real.sqrt b)
      rw [one_mul] at hmul
      exact hmul.eventually (Ioi_mem_nhds hbu)
    have hfreq_lazy : ∃ᶠ n : ℕ in atTop,
        u ≤ (((lazyWalk μ).mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹) := by
      rw [frequently_atTop]
      intro N
      obtain ⟨k, hk_ge, hbk⟩ := (frequently_atTop.mp (hfreq.and_eventually hev_prod)) (max N 1)
      rcases hbk with ⟨hb_k, hu_k⟩
      have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk_ge
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      refine ⟨2 * k, by omega, ?_⟩
      have hpow_ge : b ^ k ≤ (μ.mulConvPow k 1).toReal := by
        have h1' := pow_le_pow_left₀ hb_pos.le hb_k.le k
        have h2' : (((μ.mulConvPow k 1).toReal) ^ ((k : ℝ)⁻¹)) ^ k =
            (μ.mulConvPow k 1).toReal := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
            inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
        exact h2' ▸ h1'
      have h2k_ge : (2 * (k : ℝ) + 1)⁻¹ * b ^ k ≤ ((lazyWalk μ).mulConvPow (2 * k) 1).toReal :=
        le_trans (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
          (mulConvPow_lazyWalk_even_ge μ k)
      have hrpow_le : ((2 * (k : ℝ) + 1)⁻¹ * b ^ k) ^ ((2 * (k : ℝ))⁻¹) ≤
          (((lazyWalk μ).mulConvPow (2 * k) 1).toReal) ^ (((2 * k : ℕ) : ℝ)⁻¹) := by
        have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
        rw [hcast]
        exact Real.rpow_le_rpow (mul_nonneg (by positivity) (pow_nonneg hb_pos.le _)) h2k_ge
          (by positivity)
      have hsplit : ((2 * (k : ℝ) + 1)⁻¹ * b ^ k) ^ ((2 * (k : ℝ))⁻¹) =
          ((2 * (k : ℝ) + 1)⁻¹) ^ ((2 * (k : ℝ))⁻¹) * Real.sqrt b := by
        rw [Real.mul_rpow (by positivity) (pow_nonneg hb_pos.le _), ← Real.rpow_natCast b k,
          ← Real.rpow_mul hb_pos.le, Real.sqrt_eq_rpow]
        congr 2
        field_simp
      exact le_trans hu_k.le (hsplit ▸ hrpow_le)
    exact le_limsup_of_frequently_le hfreq_lazy (lazyWalk μ).isBoundedUnder_returnProb_rpow_inv
  exact le_of_forall_sub_le fun ε hε ↦ by
    have hlt : 1 - ε < 1 := by linarith
    linarith [hle (1 - ε) hlt]

end LazyWalk

section MarkovOperatorAndDaysCriterion

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

private lemma summable_markovOp_term (μ : PMF G) (ξ : Lp ℝ 2 (count : Measure G)) :
    Summable fun s : G ↦ (μ s).toReal • (count : Measure G).leftRegular ℝ ℝ 2 s ξ :=
  Summable.of_norm_bounded (μ.summable_toReal.mul_right ‖ξ‖) fun s ↦ by
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_leftRegular_apply]

/-- The $\ell^2(G, \mathbb{R})$ **Markov averaging operator** $M_\mu \in \mathcal{B}(\ell^2(G,
\mathbb{R}))$ of an arbitrary (possibly infinitely supported, non-symmetric) `μ : PMF G`,
defined as the $\ell^2$-convergent series $\sum_{s \in G} \mu(s)\,\lambda_G(s)$. -/
@[expose]
public def markovOp (μ : PMF G) :
    Lp ℝ 2 (count : Measure G) →L[ℝ] Lp ℝ 2 (count : Measure G) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∑' s : G, (μ s).toReal • (count : Measure G).leftRegular ℝ ℝ 2 s ξ
      map_add' := fun ξ η ↦ by
        simp_rw [map_add, smul_add]
        exact (summable_markovOp_term μ ξ).tsum_add (summable_markovOp_term μ η)
      map_smul' := fun r ξ ↦ by
        simp only [RingHom.id_apply, map_smul]
        have heq (s : G) :
            (μ s).toReal • (r • (count : Measure G).leftRegular ℝ ℝ 2 s ξ) =
              r • ((μ s).toReal • (count : Measure G).leftRegular ℝ ℝ 2 s ξ) :=
          smul_comm _ r _
        simp_rw [heq]
        exact (summable_markovOp_term μ ξ).tsum_const_smul r }
    1 (fun ξ ↦ by
      have hs : Summable fun s : G ↦
          ‖(μ s).toReal • (count : Measure G).leftRegular ℝ ℝ 2 s ξ‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ by
          rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_leftRegular_apply])
          (μ.summable_toReal.mul_right ‖ξ‖)
      calc ‖∑' s : G, (μ s).toReal • (count : Measure G).leftRegular ℝ ℝ 2 s ξ‖
          ≤ ∑' s : G, ‖(μ s).toReal • (count : Measure G).leftRegular ℝ ℝ 2 s ξ‖ :=
            norm_tsum_le_tsum_norm hs
        _ = ∑' s : G, (μ s).toReal * ‖ξ‖ := tsum_congr fun s ↦ by
            rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_leftRegular_apply]
        _ = (∑' s : G, (μ s).toReal) * ‖ξ‖ := tsum_mul_right
        _ = 1 * ‖ξ‖ := by rw [tsum_toReal_eq_one])

/-- Application formula for `PMF.markovOp`. -/
public theorem markovOp_apply (μ : PMF G) (ξ : Lp ℝ 2 (count : Measure G)) :
    markovOp μ ξ = ∑' s : G, (μ s).toReal • (count : Measure G).leftRegular ℝ ℝ 2 s ξ := by
  simp [markovOp]

/-- The operator norm of `PMF.markovOp μ` is at most `1`. -/
public theorem norm_markovOp_le_one (μ : PMF G) : ‖markovOp μ‖ ≤ 1 := by
  unfold markovOp
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Exact `mulConv` compatibility for `markovOp`:
`markovOp (μ.mulConv ν) = (markovOp μ).comp (markovOp ν)`. -/
public theorem markovOp_mulConv (μ ν : PMF G) :
    markovOp (μ.mulConv ν) = (markovOp μ).comp (markovOp ν) := by
  ext1 ξ
  rw [ContinuousLinearMap.comp_apply, markovOp_apply, markovOp_apply, markovOp_apply]
  have h1s : Summable fun s : G ↦ ‖(μ s).toReal‖ :=
    μ.summable_toReal.congr fun s ↦ (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm
  have h2s : Summable fun t : G ↦ ‖(ν t).toReal‖ :=
    ν.summable_toReal.congr fun t ↦ (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm
  have hprod_nn : Summable fun p : G × G ↦ (μ p.1).toReal * (ν p.2).toReal :=
    summable_mul_of_summable_norm h1s h2s
  have hprod_sum : Summable fun p : G × G ↦
      ((μ p.1).toReal * (ν p.2).toReal) • (count : Measure G).leftRegular ℝ ℝ 2 (p.1 * p.2) ξ :=
    Summable.of_norm_bounded (hprod_nn.mul_right ‖ξ‖) fun p ↦ by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        norm_leftRegular_apply]
  let e : G × G ≃ G × G :=
    { toFun := fun p ↦ (p.1, p.1 * p.2)
      invFun := fun q ↦ (q.1, q.1⁻¹ * q.2)
      left_inv := fun ⟨s, t⟩ ↦ Prod.ext rfl (inv_mul_cancel_left s t)
      right_inv := fun ⟨s, g⟩ ↦ Prod.ext rfl (mul_inv_cancel_left s g) }
  have hsum2 : Summable fun q : G × G ↦
      ((μ q.1).toReal * (ν (q.1⁻¹ * q.2)).toReal) • (count : Measure G).leftRegular ℝ ℝ 2 q.2 ξ :=
    e.summable_iff.mp (hprod_sum.congr fun ⟨s, t⟩ ↦ by simp [e, inv_mul_cancel_left])
  have hstep_g (g : G) :
      ((μ.mulConv ν) g).toReal • (count : Measure G).leftRegular ℝ ℝ 2 g ξ =
        ∑' s : G, ((μ s).toReal * (ν (s⁻¹ * g)).toReal) •
          (count : Measure G).leftRegular ℝ ℝ 2 g ξ := by
    rw [toReal_mulConv_apply]
    exact (((μ.summable_toReal_mulConv ν g).hasSum.smul_const
      ((count : Measure G).leftRegular ℝ ℝ 2 g ξ)).tsum_eq).symm
  have h1 : (∑' g : G, ((μ.mulConv ν) g).toReal • (count : Measure G).leftRegular ℝ ℝ 2 g ξ) =
      ∑' g : G, ∑' s : G, ((μ s).toReal * (ν (s⁻¹ * g)).toReal) •
        (count : Measure G).leftRegular ℝ ℝ 2 g ξ := tsum_congr hstep_g
  have h2 : (∑' q : G × G, ((μ q.1).toReal * (ν (q.1⁻¹ * q.2)).toReal) •
      (count : Measure G).leftRegular ℝ ℝ 2 q.2 ξ) =
      ∑' g : G, ∑' s : G, ((μ s).toReal * (ν (s⁻¹ * g)).toReal) •
        (count : Measure G).leftRegular ℝ ℝ 2 g ξ := by
    let eswap := Equiv.prodComm G G
    have hswap : Summable fun p : G × G ↦
        ((μ p.2).toReal * (ν (p.2⁻¹ * p.1)).toReal) •
          (count : Measure G).leftRegular ℝ ℝ 2 p.1 ξ :=
      eswap.summable_iff.mp hsum2
    rw [← Equiv.tsum_eq eswap]
    exact hswap.tsum_prod' fun g ↦
      (μ.summable_toReal_mulConv ν g).smul_const ((count : Measure G).leftRegular ℝ ℝ 2 g ξ)
  have h3 : (∑' q : G × G, ((μ q.1).toReal * (ν (q.1⁻¹ * q.2)).toReal) •
      (count : Measure G).leftRegular ℝ ℝ 2 q.2 ξ) =
      ∑' p : G × G, ((μ p.1).toReal * (ν p.2).toReal) •
        (count : Measure G).leftRegular ℝ ℝ 2 (p.1 * p.2) ξ := by
    rw [← Equiv.tsum_eq e]
    exact tsum_congr fun ⟨s, t⟩ ↦ by simp [e]
  have h4 : (∑' p : G × G, ((μ p.1).toReal * (ν p.2).toReal) •
      (count : Measure G).leftRegular ℝ ℝ 2 (p.1 * p.2) ξ) =
      ∑' s : G, ∑' t : G, ((μ s).toReal * (ν t).toReal) •
        (count : Measure G).leftRegular ℝ ℝ 2 (s * t) ξ :=
    hprod_sum.tsum_prod' fun s ↦
      Summable.of_norm_bounded ((ν.summable_toReal.mul_left (μ s).toReal).mul_right ‖ξ‖) fun t ↦ by
        rw [norm_smul,
          Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
          norm_leftRegular_apply]
  rw [h1, ← h2, h3, h4]
  refine tsum_congr fun s ↦ ?_
  have hmap := (summable_markovOp_term ν ξ).hasSum.map
    ((count : Measure G).leftRegular ℝ ℝ 2 s).toLinearMap.toAddMonoidHom
    ((count : Measure G).leftRegular ℝ ℝ 2 s).continuous
  have hmap_eq : ((count : Measure G).leftRegular ℝ ℝ 2 s)
      (∑' t : G, (ν t).toReal • (count : Measure G).leftRegular ℝ ℝ 2 t ξ) =
      ∑' t : G, ((count : Measure G).leftRegular ℝ ℝ 2 s)
        ((ν t).toReal • (count : Measure G).leftRegular ℝ ℝ 2 t ξ) :=
    hmap.tsum_eq.symm
  have hsum_img : Summable fun t : G ↦
      ((count : Measure G).leftRegular ℝ ℝ 2 s)
        ((ν t).toReal • (count : Measure G).leftRegular ℝ ℝ 2 t ξ) :=
    hmap.summable
  rw [hmap_eq, ← hsum_img.tsum_const_smul (μ s).toReal]
  refine tsum_congr fun t ↦ ?_
  rw [map_smul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_smul]

/-- Convolution powers map to operator powers under `markovOp`. -/
public theorem markovOp_mulConvPow (μ : PMF G) :
    ∀ n : ℕ, markovOp (μ.mulConvPow n) = (markovOp μ) ^ n
  | 0 => by
    ext1 ξ
    rw [mulConvPow_zero, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      markovOp_apply, tsum_eq_single (1 : G)]
    · simp
    · intro s hs
      have hp : (PMF.pure (1 : G) s).toReal = 0 := by
        rw [PMF.pure_apply, ite_eq_right hs, ENNReal.toReal_zero]
      rw [hp, zero_smul]
  | n + 1 => by
    rw [mulConvPow_succ, markovOp_mulConv, markovOp_mulConvPow μ n, pow_succ,
      ContinuousLinearMap.mul_def]

/-- The Markov operator of `PMF.pure 1` is the identity continuous linear map. -/
@[simp]
public theorem markovOp_pure_one :
    markovOp (PMF.pure (1 : G)) = ContinuousLinearMap.id ℝ (Lp ℝ 2 (count : Measure G)) := by
  simpa [ContinuousLinearMap.one_def] using markovOp_mulConvPow (PMF.pure (1 : G)) 0

/-- Matrix coefficient of `markovOp ν` at `unitMassOne G` recovers `(ν 1).toReal`. -/
public theorem inner_unitMassOne_markovOp_unitMassOne (ν : PMF G) :
    ⟪unitMassOne G, markovOp ν (unitMassOne G)⟫_ℝ = (ν 1).toReal := by
  classical
  let hlin : Lp ℝ 2 (count : Measure G) →+ ℝ :=
    { toFun := fun η ↦ ⟪unitMassOne G, η⟫_ℝ
      map_zero' := inner_zero_right _
      map_add' := fun x y ↦ inner_add_right _ x y }
  have hc : Continuous hlin := continuous_const.inner continuous_id
  have hmap := (summable_markovOp_term ν (unitMassOne G)).hasSum.map hlin hc
  have htsum : ⟪unitMassOne G, markovOp ν (unitMassOne G)⟫_ℝ =
      ∑' s : G, ⟪unitMassOne G,
        (ν s).toReal • (count : Measure G).leftRegular ℝ ℝ 2 s (unitMassOne G)⟫_ℝ := by
    rw [markovOp_apply]
    exact hmap.tsum_eq.symm
  rw [htsum]
  simp only [real_inner_smul_right, inner_unitMassOne_left]
  have hpt (s : G) :
      ((count : Measure G).leftRegular ℝ ℝ 2 s (unitMassOne G) : G → ℝ) 1 =
        if s = 1 then 1 else 0 := by
    have hae := ae_count_iff.mp (coeFn_leftRegular (𝕜 := ℝ) count 2 s (unitMassOne G)) 1
    rw [hae]
    change (unitMassOne G : G → ℝ) (s⁻¹ * 1) = _
    rw [coeFn_unitMassOne_apply]
    simp [inv_eq_one]
  simp_rw [hpt]
  rw [tsum_eq_single (1 : G)]
  · simp
  · intro s hs
    simp [hs]

/-- Spectral radius upper bound by Markov operator norm: `μ.spectralRadius ≤ ‖markovOp μ‖`. -/
public theorem spectralRadius_le_norm_markovOp (μ : PMF G) :
    μ.spectralRadius ≤ ‖markovOp μ‖ := by
  have hpow_bound (n : ℕ) (ξ : Lp ℝ 2 (count : Measure G)) :
      ‖(markovOp μ ^ n) ξ‖ ≤ ‖markovOp μ‖ ^ n * ‖ξ‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, pow_succ',
        mul_assoc]
      exact ((markovOp μ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ih (norm_nonneg (markovOp μ)))
  have hret (n : ℕ) (hn : 1 ≤ n) :
      ((μ.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹) ≤ ‖markovOp μ‖ := by
    have hle : (μ.mulConvPow n 1).toReal ≤ ‖markovOp μ‖ ^ n := by
      rw [← inner_unitMassOne_markovOp_unitMassOne, markovOp_mulConvPow]
      calc ⟪unitMassOne G, (markovOp μ ^ n) (unitMassOne G)⟫_ℝ
          ≤ ‖unitMassOne G‖ * ‖(markovOp μ ^ n) (unitMassOne G)‖ := real_inner_le_norm _ _
        _ = ‖(markovOp μ ^ n) (unitMassOne G)‖ := by rw [norm_unitMassOne, one_mul]
        _ ≤ ‖markovOp μ‖ ^ n * ‖unitMassOne G‖ := hpow_bound n (unitMassOne G)
        _ = ‖markovOp μ‖ ^ n := by rw [norm_unitMassOne, mul_one]
    have hpos : (0 : ℝ) < n := by positivity
    calc ((μ.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹)
        ≤ (‖markovOp μ‖ ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hle (by positivity)
      _ = ‖markovOp μ‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpos.ne',
            Real.rpow_one]
  exact limsup_le_of_le μ.isCoboundedUnder_returnProb_rpow_inv <|
    (eventually_ge_atTop 1).mono hret

private lemma norm_leftRegular_list_prod_sub_le' (ξ : Lp ℝ 2 (count : Measure G)) {c : ℝ}
    (hc : 0 ≤ c) :
    ∀ l : List G, (∀ s ∈ l, ‖(count : Measure G).leftRegular ℝ ℝ 2 s ξ - ξ‖ ≤ c) →
      ‖(count : Measure G).leftRegular ℝ ℝ 2 l.prod ξ - ξ‖ ≤ (l.length : ℝ) * c
  | [], _ => by simp
  | s :: t, hl => by
    have hs : ‖(count : Measure G).leftRegular ℝ ℝ 2 s ξ - ξ‖ ≤ c :=
      hl s List.mem_cons_self
    have ht : ‖(count : Measure G).leftRegular ℝ ℝ 2 t.prod ξ - ξ‖ ≤ (t.length : ℝ) * c :=
      norm_leftRegular_list_prod_sub_le' ξ hc t fun x hx ↦ hl x (List.mem_cons_of_mem s hx)
    rw [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    set ρ := (count : Measure G).leftRegular ℝ ℝ 2
    have hsplit : ρ (s * t.prod) ξ - ξ = ρ s (ρ t.prod ξ - ξ) + (ρ s ξ - ξ) := by
      rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_sub]; abel
    calc ‖ρ (s * t.prod) ξ - ξ‖
        ≤ ‖ρ s (ρ t.prod ξ - ξ)‖ + ‖ρ s ξ - ξ‖ := hsplit ▸ norm_add_le _ _
      _ = ‖ρ t.prod ξ - ξ‖ + ‖ρ s ξ - ξ‖ := by rw [norm_leftRegular_apply]
      _ ≤ (t.length : ℝ) * c + c := add_le_add ht hs

/-- **Day's Non-Symmetric Contraction Theorem (Følner consequence)**: if `μ : PMF G` is
non-degenerate and has `μ.spectralRadius = 1`, then `G` admits Følner sets. -/
public theorem hasFoelnerSets_of_isNonDegenerate_spectralRadius_eq_one {μ : PMF G}
    (hμ : μ.IsNonDegenerate) (h1 : μ.spectralRadius = 1) :
    TauCeti.HasFoelnerSets G := by
  classical
  have hlazy_spec : (lazyWalk μ).spectralRadius = 1 := spectralRadius_lazyWalk_eq_one μ h1
  have hlazy_norm : ‖markovOp (lazyWalk μ)‖ = 1 :=
    le_antisymm (lazyWalk μ).norm_markovOp_le_one
      (hlazy_spec ▸ (lazyWalk μ).spectralRadius_le_norm_markovOp)
  rw [← MeasureTheory.Measure.hasAlmostInvariantVectors_count_leftRegular_iff (G := G) (𝕜 := ℝ),
    ContRepresentation.hasAlmostInvariantVectors_def]
  have hwords : ∀ g : G, ∃ l : List G, (∀ s ∈ l, s ∈ μ.support) ∧ l.prod = g := fun g ↦ by
    have hg : g ∈ Subsemigroup.closure μ.support := by rw [hμ]; trivial
    induction hg using Subsemigroup.closure_induction with
    | mem x hx => exact ⟨[x], List.forall_mem_singleton.mpr hx, List.prod_singleton⟩
    | mul _ _ _ _ ihx ihy =>
      rcases ihx with ⟨lx, hlx, hpx⟩
      rcases ihy with ⟨ly, hly, hpy⟩
      exact ⟨lx ++ ly, fun s hs ↦ (List.mem_append.mp hs).elim (hlx s) (hly s),
        by rw [List.prod_append, hpx, hpy]⟩
  choose l hl_mem hl_prod using hwords
  intro K ε hε
  let R : ℕ := K.sup (fun g ↦ (l g).length) + 1
  have hR_pos : (0 : ℝ) < R := by positivity
  let c : ℝ := ε / (2 * (R : ℝ))
  have hc_pos : 0 < c := by positivity
  let S_K : Finset G := K.biUnion fun g ↦ (l g).toFinset
  by_cases hSK : S_K.Nonempty
  · let a_min : ℝ := S_K.inf' hSK fun s ↦ (μ s).toReal
    have ha_min_pos : 0 < a_min := by
      rw [Finset.lt_inf'_iff]
      intro s hs
      rw [Finset.mem_biUnion] at hs
      rcases hs with ⟨g, _, hsg⟩
      exact (μ.toReal_apply_pos_iff s).mpr (hl_mem g s (List.mem_toFinset.mp hsg))
    let δ : ℝ := (a_min * c ^ 2) / 8
    have hδ_pos : 0 < δ := by positivity
    have hmin_pos : 0 < min δ (1 / 2) := lt_min hδ_pos (by norm_num)
    have hmin_le : min δ (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hlt_norm : 1 - min δ (1 / 2) < ‖markovOp (lazyWalk μ)‖ := by
      rw [hlazy_norm]; linarith
    obtain ⟨v, hv_lt⟩ := (markovOp (lazyWalk μ)).exists_mul_lt_of_lt_opNorm
      (by linarith : 0 ≤ 1 - min δ (1 / 2)) hlt_norm
    have hv_ne : v ≠ 0 := by
      intro hv0
      rw [hv0, map_zero, norm_zero, mul_zero] at hv_lt
      exact lt_irrefl (0 : ℝ) hv_lt
    let ξ : Lp ℝ 2 (count : Measure G) := ‖v‖⁻¹ • v
    have hξ1 : ‖ξ‖ = 1 := norm_smul_inv_norm hv_ne
    have hMξ : 1 - min δ (1 / 2) < ‖markovOp (lazyWalk μ) ξ‖ := by
      dsimp only [ξ]
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        lt_inv_mul_iff₀ (norm_pos_iff.mpr hv_ne), mul_comm]
      exact hv_lt
    have hlazy_rep :
        markovOp (lazyWalk μ) ξ =
          ∑' s : G, (μ s).toReal •
            ((2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ)) := by
      rw [markovOp_apply]
      have hterm (s : G) :
          ((lazyWalk μ s).toReal) • (count : Measure G).leftRegular ℝ ℝ 2 s ξ =
            ((2⁻¹ : ℝ) * (PMF.pure (1 : G) s).toReal) •
                (count : Measure G).leftRegular ℝ ℝ 2 s ξ +
              (μ s).toReal • ((2⁻¹ : ℝ) • (count : Measure G).leftRegular ℝ ℝ 2 s ξ) := by
        rw [toReal_lazyWalk_apply, mul_add, add_smul, smul_smul]
        congr 2; ring
      have hs1 : Summable fun s : G ↦
          ((2⁻¹ : ℝ) * (PMF.pure (1 : G) s).toReal) • (count : Measure G).leftRegular ℝ ℝ 2 s ξ :=
        Summable.of_norm_bounded
          (((PMF.pure (1 : G)).summable_toReal.mul_left (2⁻¹ : ℝ)).mul_right ‖ξ‖) fun s ↦ by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg),
              norm_leftRegular_apply]
      have hs2 : Summable fun s : G ↦
          (μ s).toReal • ((2⁻¹ : ℝ) • (count : Measure G).leftRegular ℝ ℝ 2 s ξ) :=
        Summable.of_norm_bounded ((μ.summable_toReal.mul_left (2⁻¹ : ℝ)).mul_right ‖ξ‖) fun s ↦ by
          rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_smul,
            Real.norm_of_nonneg (by positivity), norm_leftRegular_apply]
          exact le_of_eq (by ring)
      have hs3 : Summable fun s : G ↦ (μ s).toReal • ((2⁻¹ : ℝ) • ξ) :=
        μ.summable_toReal.smul_const ((2⁻¹ : ℝ) • ξ)
      have hhalf_left :
          ∑' s : G, ((2⁻¹ : ℝ) * (PMF.pure (1 : G) s).toReal) •
            (count : Measure G).leftRegular ℝ ℝ 2 s ξ =
            (2⁻¹ : ℝ) • ξ := by
        rw [tsum_eq_single (1 : G)]
        · simp
        · intro s hs
          have h0 : (PMF.pure (1 : G) s).toReal = 0 := by
            rw [PMF.pure_apply, ite_eq_right hs, ENNReal.toReal_zero]
          rw [h0, mul_zero, zero_smul]
      have hhalf_right : ∑' s : G, (μ s).toReal • ((2⁻¹ : ℝ) • ξ) = (2⁻¹ : ℝ) • ξ := by
        simpa using (μ.hasSum_toReal.smul_const ((2⁻¹ : ℝ) • ξ)).tsum_eq
      simp_rw [hterm]
      rw [hs1.tsum_add hs2, hhalf_left]
      have hcomb : ∑' s : G, (μ s).toReal • ((2⁻¹ : ℝ) •
          ((count : Measure G).leftRegular ℝ ℝ 2 s ξ + ξ)) =
          (∑' s : G, (μ s).toReal • ((2⁻¹ : ℝ) •
            (count : Measure G).leftRegular ℝ ℝ 2 s ξ)) +
            ∑' s : G, (μ s).toReal • ((2⁻¹ : ℝ) • ξ) := by
        have hpt (s : G) :
            (μ s).toReal • ((2⁻¹ : ℝ) • ((count : Measure G).leftRegular ℝ ℝ 2 s ξ + ξ)) =
              (μ s).toReal • ((2⁻¹ : ℝ) • (count : Measure G).leftRegular ℝ ℝ 2 s ξ) +
                (μ s).toReal • ((2⁻¹ : ℝ) • ξ) := by
          rw [smul_add, smul_add]
        simp_rw [hpt]
        exact hs2.tsum_add hs3
      rw [hcomb, hhalf_right, add_comm]
    have hs_avg : Summable fun s : G ↦
        (μ s).toReal * ‖(2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
        (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have htri := norm_add_le ((count : Measure G).leftRegular ℝ ℝ 2 s ξ) ξ
          rw [norm_leftRegular_apply, hξ1] at htri
          linarith))
        μ.summable_toReal
    have hnorm_le : ‖markovOp (lazyWalk μ) ξ‖ ≤
        ∑' s : G, (μ s).toReal *
          ‖(2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ)‖ := by
      rw [hlazy_rep]
      have hs_vec : Summable fun s : G ↦
          ‖(μ s).toReal • ((2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ))‖ :=
        hs_avg.congr fun s ↦ by
          rw [norm_smul ((μ s).toReal), Real.norm_of_nonneg ENNReal.toReal_nonneg]
      calc ‖∑' s : G, (μ s).toReal •
            ((2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ))‖
          ≤ ∑' s : G, ‖(μ s).toReal •
              ((2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ))‖ :=
            norm_tsum_le_tsum_norm hs_vec
        _ = _ := tsum_congr fun s ↦ by
            rw [norm_smul ((μ s).toReal), Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hdef_sum :
        ∑' s : G, (μ s).toReal *
          (1 - ‖(2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ)‖) =
          1 - ∑' s : G, (μ s).toReal *
            ‖(2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ)‖ := by
      have hsplit : (fun s : G ↦ (μ s).toReal *
          (1 - ‖(2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ)‖)) =
          fun s ↦ (μ s).toReal - (μ s).toReal *
            ‖(2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ)‖ :=
        funext fun s ↦ by ring
      rw [hsplit, μ.summable_toReal.tsum_sub hs_avg, tsum_toReal_eq_one]
    have hsingle_def (s : G) (hs : s ∈ S_K) :
        1 - ‖(2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ)‖ < δ / a_min := by
      have hterm_le :
          (μ s).toReal * (1 - ‖(2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ)‖) ≤
            1 - ‖markovOp (lazyWalk μ) ξ‖ := by
        have hnn (t : G) :
            0 ≤ (μ t).toReal *
              (1 - ‖(2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 t ξ) + ξ)‖) := by
          refine mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr ?_)
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have htri := norm_add_le ((count : Measure G).leftRegular ℝ ℝ 2 t ξ) ξ
          rw [norm_leftRegular_apply, hξ1] at htri
          linarith
        have hle1 := ((μ.summable_toReal.sub hs_avg).congr fun t ↦ by ring).le_tsum s
          fun t _ ↦ hnn t
        linarith [hdef_sum, hnorm_le]
      have hlt_d : (μ s).toReal *
          (1 - ‖(2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ)‖) < δ := by
        linarith [min_le_left δ (1 / 2), hMξ, hterm_le]
      have hamin_le : a_min ≤ (μ s).toReal := Finset.inf'_le _ hs
      have hnn_rhs : 0 ≤ 1 - ‖(2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ)‖ := by
        refine sub_nonneg.mpr ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have htri := norm_add_le ((count : Measure G).leftRegular ℝ ℝ 2 s ξ) ξ
        rw [norm_leftRegular_apply, hξ1] at htri
        linarith
      have ha_mul : a_min * (1 - ‖(2⁻¹ : ℝ) • (((count : Measure G).leftRegular ℝ ℝ 2 s ξ) + ξ)‖) <
          δ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hamin_le hnn_rhs) hlt_d
      rwa [lt_div_iff₀' ha_min_pos]
    have hdisp_supp (s : G) (hs : s ∈ S_K) :
        ‖(count : Measure G).leftRegular ℝ ℝ 2 s ξ - ξ‖ ≤ c := by
      let Lξ := (count : Measure G).leftRegular ℝ ℝ 2 s ξ
      have hpar : ‖Lξ + ξ‖ ^ 2 + ‖Lξ - ξ‖ ^ 2 = 2 * (‖Lξ‖ ^ 2 + ‖ξ‖ ^ 2) :=
        parallelogram_law_with_norm ℝ Lξ ξ
      have hunit : ‖Lξ‖ = 1 := by rw [norm_leftRegular_apply, hξ1]
      have hhalf_norm : ‖(2⁻¹ : ℝ) • (Lξ + ξ)‖ = (2⁻¹ : ℝ) * ‖Lξ + ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1sub_nn : 0 ≤ 1 - (2⁻¹ : ℝ) * ‖Lξ + ξ‖ := by
        have htri := norm_add_le Lξ ξ
        rw [hunit, hξ1] at htri
        linarith
      have hsq_id : ‖Lξ - ξ‖ ^ 2 =
          4 * (1 - (2⁻¹ : ℝ) * ‖Lξ + ξ‖) * (1 + (2⁻¹ : ℝ) * ‖Lξ + ξ‖) := by
        rw [hunit, hξ1] at hpar
        linarith
      have hle1 : 1 + (2⁻¹ : ℝ) * ‖Lξ + ξ‖ ≤ 2 := by
        have htri := norm_add_le Lξ ξ
        rw [hunit, hξ1] at htri
        linarith
      have hlt_c2 : ‖Lξ - ξ‖ ^ 2 < c ^ 2 := by
        have hlt_gap : 1 - (2⁻¹ : ℝ) * ‖Lξ + ξ‖ < δ / a_min := by
          have hsdef := hsingle_def s hs
          change 1 - ‖(2⁻¹ : ℝ) • (Lξ + ξ)‖ < δ / a_min at hsdef
          rwa [hhalf_norm] at hsdef
        have h8 : δ / a_min = c ^ 2 / 8 := by
          change (a_min * c ^ 2) / 8 / a_min = c ^ 2 / 8
          field_simp
        calc ‖Lξ - ξ‖ ^ 2
            = 4 * (1 - (2⁻¹ : ℝ) * ‖Lξ + ξ‖) * (1 + (2⁻¹ : ℝ) * ‖Lξ + ξ‖) := hsq_id
          _ ≤ 4 * (1 - (2⁻¹ : ℝ) * ‖Lξ + ξ‖) * 2 :=
              mul_le_mul_of_nonneg_left hle1 (mul_nonneg (by positivity) h1sub_nn)
          _ = 8 * (1 - (2⁻¹ : ℝ) * ‖Lξ + ξ‖) := by ring
          _ < 8 * (c ^ 2 / 8) := by linarith [h8 ▸ hlt_gap]
          _ = c ^ 2 := by ring
      exact ((sq_lt_sq₀ (norm_nonneg _) hc_pos.le).mp hlt_c2).le
    refine ⟨ξ, hξ1, fun g hg ↦ ?_⟩
    have hlen_le : ((l g).length : ℝ) ≤ R := by
      exact_mod_cast Nat.le_succ_of_le (Finset.le_sup (f := fun k ↦ (l k).length) hg)
    calc ‖(count : Measure G).leftRegular ℝ ℝ 2 g ξ - ξ‖
        = ‖(count : Measure G).leftRegular ℝ ℝ 2 (l g).prod ξ - ξ‖ := by rw [hl_prod g]
      _ ≤ ((l g).length : ℝ) * c :=
          norm_leftRegular_list_prod_sub_le' ξ hc_pos.le (l g) fun s hs ↦
            hdisp_supp s (Finset.mem_biUnion.mpr ⟨g, hg, List.mem_toFinset.mpr hs⟩)
      _ ≤ (R : ℝ) * c := mul_le_mul_of_nonneg_right hlen_le hc_pos.le
      _ = ε / 2 := by
          change (R : ℝ) * (ε / (2 * (R : ℝ))) = ε / 2
          field_simp
      _ < ε := half_lt_self hε
  · refine ⟨unitMassOne G, norm_unitMassOne G, fun g hg ↦ ?_⟩
    have hlg : l g = [] := by
      by_contra hne
      rcases List.exists_mem_of_ne_nil (l g) hne with ⟨s, hs⟩
      exact hSK ⟨s, Finset.mem_biUnion.mpr ⟨g, hg, List.mem_toFinset.mpr hs⟩⟩
    have hg1 : g = 1 := by rw [← hl_prod g, hlg, List.prod_nil]
    subst hg1
    simpa using hε

end MarkovOperatorAndDaysCriterion

section DaysCriterionMeasurableFree

variable {G : Type*} [Group G]

/-- **Day's Non-Symmetric Contraction Theorem (Følner form)**: for an arbitrary group `G`
and non-degenerate `μ : PMF G`, if `¬ TauCeti.HasFoelnerSets G`, then `μ.spectralRadius < 1`. -/
theorem spectralRadius_lt_one_of_not_hasFoelnerSets {μ : PMF G} (hμ : μ.IsNonDegenerate)
    (hnG : ¬ TauCeti.HasFoelnerSets G) : μ.spectralRadius < 1 := by
  refine lt_of_le_of_ne μ.spectralRadius_le_one fun h1 ↦ hnG ?_
  let : MeasurableSpace G := ⊤
  exact hasFoelnerSets_of_isNonDegenerate_spectralRadius_eq_one hμ h1

/-- **Day's Non-Symmetric Contraction Theorem (discrete amenability form)**: if `G` is a discrete
non-amenable group and `μ : PMF G` is non-degenerate, then `μ.spectralRadius < 1`. -/
theorem spectralRadius_lt_one_of_not_amenable [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] {μ : PMF G} (hμ : μ.IsNonDegenerate) (hnG : ¬ TauCeti.Amenable G) :
    μ.spectralRadius < 1 :=
  spectralRadius_lt_one_of_not_hasFoelnerSets hμ
    (fun hF ↦ hnG (TauCeti.amenable_iff_hasFoelnerSets.mpr hF))

end DaysCriterionMeasurableFree

section FreeGroupWitness

private lemma inv_mem_subsemigroupClosure {G : Type*} [Group G] {S : Set G}
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S) {x : G} (hx : x ∈ Subsemigroup.closure S) :
    x⁻¹ ∈ Subsemigroup.closure S := by
  induction hx using Subsemigroup.closure_induction with
  | mem y hy => exact Subsemigroup.subset_closure (hinv y hy)
  | mul _ _ _ _ iha ihb =>
    rw [mul_inv_rev]
    exact (Subsemigroup.closure S).mul_mem ihb iha

/-- Enumeration of the four symmetric generators `{a₀, a₀⁻¹, a₁, a₁⁻¹}` of `FreeGroup (Fin 2)`. -/
def freeGroupGenStep : Fin 4 → FreeGroup (Fin 2)
  | 0 => FreeGroup.of (0 : Fin 2)
  | 1 => (FreeGroup.of (0 : Fin 2))⁻¹
  | 2 => FreeGroup.of (1 : Fin 2)
  | 3 => (FreeGroup.of (1 : Fin 2))⁻¹

/-- Uniform symmetric nearest-neighbor random walk on the free group `FreeGroup (Fin 2)`. -/
def freeGroupUniformWalk : PMF (FreeGroup (Fin 2)) :=
  PMF.map freeGroupGenStep
    (PMF.ofFintype (fun _ : Fin 4 ↦ (4⁻¹ : ℝ≥0∞))
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)))

/-- `freeGroupUniformWalk` is non-degenerate on `FreeGroup (Fin 2)`. -/
theorem isNonDegenerate_freeGroupUniformWalk : freeGroupUniformWalk.IsNonDegenerate := by
  rw [isNonDegenerate_iff, Subsemigroup.eq_top_iff']
  intro g
  have hmem_idx (idx : Fin 4) : freeGroupGenStep idx ∈ freeGroupUniformWalk.support := by
    rw [freeGroupUniformWalk, PMF.mem_support_map_iff]
    refine ⟨idx, ?_, rfl⟩
    rw [PMF.mem_support_iff, PMF.ofFintype_apply]
    simp
  have hsub_gp : Subgroup.closure freeGroupUniformWalk.support = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of (Fin 2)]
    refine Subgroup.closure_mono ?_
    rintro x ⟨a, rfl⟩
    fin_cases a
    · exact hmem_idx 0
    · exact hmem_idx 2
  have hinv : ∀ s ∈ freeGroupUniformWalk.support, s⁻¹ ∈ freeGroupUniformWalk.support := by
    intro s hs
    rw [freeGroupUniformWalk, PMF.mem_support_map_iff] at hs
    rcases hs with ⟨idx, _, rfl⟩
    fin_cases idx
    · simpa [freeGroupGenStep] using hmem_idx 1
    · simpa [freeGroupGenStep] using hmem_idx 0
    · simpa [freeGroupGenStep] using hmem_idx 3
    · simpa [freeGroupGenStep] using hmem_idx 2
  have hg : g ∈ Subgroup.closure freeGroupUniformWalk.support := by rw [hsub_gp]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact Subsemigroup.subset_closure hx
  | one =>
    simpa [freeGroupGenStep] using (Subsemigroup.closure freeGroupUniformWalk.support).mul_mem
      (Subsemigroup.subset_closure (hmem_idx 0)) (Subsemigroup.subset_closure (hmem_idx 1))
  | mul _ _ _ _ hx hy => exact (Subsemigroup.closure freeGroupUniformWalk.support).mul_mem hx hy
  | inv _ _ ih => exact inv_mem_subsemigroupClosure hinv ih

/-- Day's theorem in action on `[Nontrivial]`: `freeGroupUniformWalk.spectralRadius < 1`. -/
theorem spectralRadius_freeGroupUniformWalk_lt_one :
    freeGroupUniformWalk.spectralRadius < 1 := by
  let : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
  have : DiscreteTopology (FreeGroup (Fin 2)) := ⟨rfl⟩
  have : IsTopologicalGroup (FreeGroup (Fin 2)) := {}
  exact spectralRadius_lt_one_of_not_amenable isNonDegenerate_freeGroupUniformWalk
    TauCeti.not_amenable_freeGroup

end FreeGroupWitness

end PMF
