module

public import PaperLib.Probability.Martingale.BurkholderDavisGundy

import PaperLib.Probability.Martingale.SteinDualDoob
import PaperLib.Probability.Martingale.Transform.Isometry

/-!
# Discrete Predictable Telescoping and Dyadic Burkholder–Rosenthal Inequality

This module develops discrete predictable telescoping moment bounds, natural-even-exponent discrete
Burkholder inequalities, and the dyadic $p = 2^r$ Burkholder–Rosenthal maximal inequality for
real-valued martingales and martingale-difference partial sums on finite measure spaces:

1. **Discrete predictable telescoping dual Doob / Lenglart-moment bound**:
   `ProbabilityTheory.DiscreteHeat.integral_sum_condExp_pow_le` and
   `ProbabilityTheory.DiscreteHeat.integral_sum_condExp_pow_le_of_integrable_sum` bound
   $\mathbb{E}[(\sum_{j < n} \mathbb{E}[a_j \mid \mathcal{F}_j])^p] \le p^p
   \mathbb{E}[(\sum_{j < n} a_j)^p]$ for nonnegative random variables $a_j \in L^p(\mu)$ without
   requiring $a_j$ to be $\mathcal{F}_j$-adapted.
2. **Maximum increment process and discrete Burkholder ($2p$)**:
   `ProbabilityTheory.DiscreteHeat.maxIncrementAbs` records $\max_{j < n} |X_{j+1} - X_j|$, and
   `ProbabilityTheory.DiscreteHeat.integral_partialSups_pow_two_mul_le_quadraticVariation` proves
   the natural-power discrete BDG bound at exponent $2p$ solely under $2p$-integrability of the
   increments.
3. **Dyadic $p = 2^r$ Burkholder–Rosenthal inequality and martingale-difference partial sums**:
   `ProbabilityTheory.DiscreteHeat.integral_quadraticVariation_dyadic_pow_le_rosenthal` and
   `ProbabilityTheory.DiscreteHeat.integral_partialSups_dyadic_pow_le_rosenthal` control the
   $2^r$-th moment of optional quadratic variation and the $(2 \cdot 2^r)$-th maximal moment of any
   zero-initial real martingale in terms of predictable quadratic variation and maximum increment
   moments, with ready-to-use martingale-difference partial-sum corollaries and nontrivial fair-coin
   witnesses.

## Main declarations

* `ProbabilityTheory.DiscreteHeat.integral_sum_condExp_pow_le`,
  `ProbabilityTheory.DiscreteHeat.integral_sum_condExp_pow_le_of_integrable_sum`: discrete
  predictable telescoping dual Doob moment inequality for natural exponents $p \ge 1$.
* `ProbabilityTheory.DiscreteHeat.maxIncrementAbs`,
  `ProbabilityTheory.DiscreteHeat.memLp_maxIncrementAbs`: pathwise maximum increment magnitude
  $\max_{j < n} |X_{j+1}(\omega) - X_j(\omega)|$ and its $L^p$ integrability.
* `ProbabilityTheory.DiscreteHeat.partialSups_abs_eq_sup'_Iic`,
  `ProbabilityTheory.DiscreteHeat.integral_partialSups_pow_two_mul_le_quadraticVariation`:
  `Finset.sup'` representation of running maxima and natural-even-power discrete Burkholder bound.
* `ProbabilityTheory.DiscreteHeat.discreteQuadRosenthalConst`,
  `ProbabilityTheory.DiscreteHeat.discreteRosenthalConst`,
  `ProbabilityTheory.DiscreteHeat.integral_quadraticVariation_dyadic_pow_le_rosenthal`,
  `ProbabilityTheory.DiscreteHeat.integral_partialSups_dyadic_pow_le_rosenthal`: explicit constants
  and dyadic $p = 2^r$ Burkholder–Rosenthal inequalities.
* `ProbabilityTheory.DiscreteHeat.martingaleDiffPartialSum`,
  `ProbabilityTheory.DiscreteHeat.martingale_martingaleDiffPartialSum`,
  `ProbabilityTheory.DiscreteHeat.integral_partialSups_martingaleDiffPartialSum_dyadic_pow_le`,
  `ProbabilityTheory.DiscreteHeat.integral_partialSups_sum_martingaleDiff_dyadic_pow_le_rosenthal`:
  stopped partial-sum martingale associated with martingale differences and its dyadic
  Burkholder–Rosenthal maximal bounds.
* `ProbabilityTheory.DiscreteHeat.exists_nontrivial_integral_sum_condExp_pow_le`,
  `ProbabilityTheory.DiscreteHeat.exists_nontrivial_martingale_dyadic_rosenthal`: concrete
  nontrivial fair-coin non-vacuity witnesses.
-/

public section

open Filter Set MeasureTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace ProbabilityTheory.DiscreteHeat

/-! ### Part 1: Discrete predictable telescoping dual Doob / Lenglart-moment bound -/

section PredictableTelescoping

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Discrete predictable telescoping dual Doob inequality** (natural-exponent $L^p$ hypothesis):
for any filtration $\mathcal{F}$ on a finite measure space $(\Omega, m, \mu)$, integer $p \ge 1$,
and family $a : \mathbb{N} \to \Omega \to \mathbb{R}$ satisfying $0 \le_{\text{a.e.}} a_j$ and
$a_j \in L^p(\mu)$ for all $j < n$ (without assuming $a_j$ is $\mathcal{F}_j$-measurable),
\[
  \int_\Omega \Bigl(\sum_{j=0}^{n-1} \mathbb{E}_\mu[a_j \mid \mathcal{F}_j](\omega)\Bigr)^p
  \, d\mu(\omega)
  \le p^p \int_\Omega \Bigl(\sum_{j=0}^{n-1} a_j(\omega)\Bigr)^p \, d\mu(\omega).
\] -/
theorem integral_sum_condExp_pow_le [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m} {a : ℕ → Ω → ℝ} {n p : ℕ} (hp : 1 ≤ p)
    (ha_nn : ∀ j < n, 0 ≤ᵐ[μ] a j)
    (ha_lp : ∀ j < n, MemLp (a j) p μ) :
    ∫ ω, (∑ j ∈ Finset.range n, (μ[a j | ℱ j]) ω) ^ p ∂μ ≤
      (p : ℝ) ^ p * ∫ ω, (∑ j ∈ Finset.range n, a j ω) ^ p ∂μ := by
  have hp_ne : p ≠ 0 := by omega
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  let A : ℕ → Ω → ℝ := fun j ω ↦ max (a j ω) 0
  have hA_ae : ∀ j < n, A j =ᵐ[μ] a j := fun j hj ↦ (ha_nn j hj).mono fun _ hω ↦ max_eq_left hω
  have hA_nn : ∀ j < n, 0 ≤ᵐ[μ] A j := fun _ _ ↦ .of_forall fun _ ↦ le_max_right _ _
  have hA_lp : ∀ j < n, MemLp (A j) p μ := fun j hj ↦ (ha_lp j hj).ae_eq (hA_ae j hj).symm
  have hsumA_lp : MemLp (fun ω ↦ ∑ j ∈ Finset.range n, A j ω) p μ :=
    memLp_finsetSum (Finset.range n) fun j hj ↦ hA_lp j (Finset.mem_range.mp hj)
  have hsumA_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range n, A j ω) ^ (p : ℝ)) μ := by
    refine (hsumA_lp.integrable_norm_pow hp_ne).congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _), Real.rpow_natCast]
  have hstein := MeasureTheory.integral_sum_condExp_rpow_le (ℱ := ℱ) hp_real n
    (fun j hj ↦ (hA_lp j hj).aestronglyMeasurable) hA_nn hsumA_int
  have hce_sum_ae : (fun ω ↦ (∑ j ∈ Finset.range n, (μ[a j | ℱ j]) ω) ^ p) =ᵐ[μ]
      fun ω ↦ (∑ j ∈ Finset.range n, (μ[A j | ℱ j]) ω) ^ (p : ℝ) := by
    have hterm : ∀ j ∈ Finset.range n, μ[a j | ℱ j] =ᵐ[μ] μ[A j | ℱ j] := fun j hj ↦
      condExp_congr_ae (hA_ae j (Finset.mem_range.mp hj)).symm
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hterm] with ω hω
    rw [Real.rpow_natCast]
    exact congrArg (· ^ p) (Finset.sum_congr rfl fun j hj ↦ hω j hj)
  have hsum_ae : (fun ω ↦ (∑ j ∈ Finset.range n, a j ω) ^ p) =ᵐ[μ]
      fun ω ↦ (∑ j ∈ Finset.range n, A j ω) ^ (p : ℝ) := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦
      hA_ae j (Finset.mem_range.mp hj)] with ω hω
    rw [Real.rpow_natCast]
    exact congrArg (· ^ p) (Finset.sum_congr rfl fun j hj ↦ (hω j hj).symm)
  rw [integral_congr_ae hce_sum_ae, integral_congr_ae hsum_ae, ← Real.rpow_natCast (p : ℝ) p]
  exact hstein

/-- Companion to `integral_sum_condExp_pow_le` under integrability of the $p$-th power of the
total sum $\sum_{j < n} a_j$ together with a.e. strong measurability and a.e. nonnegativity of
each summand. -/
theorem integral_sum_condExp_pow_le_of_integrable_sum [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m} {a : ℕ → Ω → ℝ} {n p : ℕ} (hp : 1 ≤ p)
    (ha_meas : ∀ j < n, AEStronglyMeasurable (a j) μ)
    (ha_nn : ∀ j < n, 0 ≤ᵐ[μ] a j)
    (hsum_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range n, a j ω) ^ p) μ) :
    ∫ ω, (∑ j ∈ Finset.range n, (μ[a j | ℱ j]) ω) ^ p ∂μ ≤
      (p : ℝ) ^ p * ∫ ω, (∑ j ∈ Finset.range n, a j ω) ^ p ∂μ := by
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hall_nn : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range n, 0 ≤ a j ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦ ha_nn j (Finset.mem_range.mp hj)
  have hS_meas : AEStronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range n, a j ω) μ := by
    rw [show (fun ω ↦ ∑ j ∈ Finset.range n, a j ω) = ∑ j ∈ Finset.range n, a j by ext; simp]
    exact Finset.aestronglyMeasurable_sum _ fun j hj ↦ ha_meas j (Finset.mem_range.mp hj)
  have hS_lp : MemLp (fun ω ↦ ∑ j ∈ Finset.range n, a j ω) p μ := by
    refine (integrable_norm_rpow_iff hS_meas hp_ne (ENNReal.natCast_ne_top p)).mp ?_
    rw [ENNReal.toReal_natCast]
    exact hsum_int.congr (hall_nn.mono fun ω hω ↦ by
      dsimp only
      rw [Real.norm_of_nonneg (Finset.sum_nonneg hω), Real.rpow_natCast])
  have ha_lp : ∀ j < n, MemLp (a j) p μ := fun j hj ↦
    hS_lp.mono' (ha_meas j hj) (hall_nn.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (hω j (Finset.mem_range.mpr hj))]
      exact Finset.single_le_sum hω (Finset.mem_range.mpr hj))
  exact integral_sum_condExp_pow_le hp ha_nn ha_lp

end PredictableTelescoping

/-! ### Part 2A: Maximum increment magnitude and natural-even discrete Burkholder inequality -/

section MaximumIncrementAndBurkholder

variable {Ω : Type*}

/-- Pathwise maximum absolute increment $\max_{0 \le j < n} |X_{j+1}(\omega) - X_j(\omega)|$
of a real-valued discrete-time process $X : \mathbb{N} \to \Omega \to \mathbb{R}$, equal to $0$
when $n = 0$. -/
def maxIncrementAbs (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (((Finset.range n).sup fun j ↦ ‖X (j + 1) ω - X j ω‖₊) : ℝ≥0)

/-- Definitional equation for `maxIncrementAbs`. -/
theorem maxIncrementAbs_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    maxIncrementAbs X n ω = (((Finset.range n).sup fun j ↦ ‖X (j + 1) ω - X j ω‖₊) : ℝ≥0) :=
  (rfl)

/-- At horizon $n = 0$, `maxIncrementAbs` vanishes identically. -/
@[simp, grind =]
theorem maxIncrementAbs_zero (X : ℕ → Ω → ℝ) (ω : Ω) :
    maxIncrementAbs X 0 ω = 0 := by
  simp [maxIncrementAbs_def]

/-- One-step recurrence for `maxIncrementAbs` at horizon $n + 1$. -/
@[simp, grind =]
theorem maxIncrementAbs_succ (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    maxIncrementAbs X (n + 1) ω = max (maxIncrementAbs X n ω) |X (n + 1) ω - X n ω| := by
  rw [maxIncrementAbs_def, Finset.range_add_one, Finset.sup_insert, max_comm, NNReal.coe_max,
    ← maxIncrementAbs_def, coe_nnNorm, Real.norm_eq_abs]

/-- Pointwise nonnegativity of `maxIncrementAbs`. -/
theorem maxIncrementAbs_nonneg (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ maxIncrementAbs X n ω :=
  NNReal.coe_nonneg _

/-- Every single step $|X_{j+1}(\omega) - X_j(\omega)|$ with $j < n$ is bounded by
`maxIncrementAbs X n ω`. -/
theorem abs_sub_le_maxIncrementAbs (X : ℕ → Ω → ℝ) {j n : ℕ} (hj : j < n) (ω : Ω) :
    |X (j + 1) ω - X j ω| ≤ maxIncrementAbs X n ω := by
  rw [maxIncrementAbs_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun i ↦ ‖X (i + 1) ω - X i ω‖₊) (Finset.mem_range.mpr hj))

/-- Characterization of upper bounds on `maxIncrementAbs X n ω`: for $c \in \mathbb{R}$,
`maxIncrementAbs X n ω ≤ c` holds if and only if $0 \le c$ and every increment magnitude for
$j < n$ is at most $c$. -/
theorem maxIncrementAbs_le_iff (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {c : ℝ} :
    maxIncrementAbs X n ω ≤ c ↔ 0 ≤ c ∧ ∀ j < n, |X (j + 1) ω - X j ω| ≤ c := by
  refine ⟨fun h ↦ ⟨(maxIncrementAbs_nonneg X n ω).trans h,
    fun j hj ↦ (abs_sub_le_maxIncrementAbs X hj ω).trans h⟩, ?_⟩
  rintro ⟨hc, hstep⟩
  induction n with
  | zero => simp [hc]
  | succ k ih =>
    rw [maxIncrementAbs_succ]
    exact max_le (ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) (hstep k (Nat.lt_succ_self k))

/-- Pathwise monotonicity of `maxIncrementAbs X · ω` in the horizon $n$. -/
theorem monotone_maxIncrementAbs (X : ℕ → Ω → ℝ) (ω : Ω) :
    Monotone (fun n ↦ maxIncrementAbs X n ω) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [maxIncrementAbs_succ]
    exact le_max_left _ _

/-- Negating a process leaves `maxIncrementAbs` unchanged. -/
@[simp]
theorem maxIncrementAbs_neg (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    maxIncrementAbs (-X) n ω = maxIncrementAbs X n ω := by
  simp only [maxIncrementAbs_def, Pi.neg_apply, neg_sub_neg]
  have hfn : (fun j ↦ ‖X j ω - X (j + 1) ω‖₊) = fun j ↦ ‖X (j + 1) ω - X j ω‖₊ := by
    funext j; exact NNReal.eq (norm_sub_rev (X j ω) (X (j + 1) ω))
  rw [hfn]

/-- Pointwise reformulation of `partialSups (fun k ω' ↦ |S k ω'|) n ω` as a nonempty finite
supremum `(Finset.Iic n).sup'` for ergonomic pointwise dominance. -/
theorem partialSups_abs_eq_sup'_Iic (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSups (fun k ω' ↦ |S k ω'|) n ω =
      (Finset.Iic n).sup' Finset.nonempty_Iic (fun k ↦ |S k ω|) := by
  rw [Pi.partialSups_apply, partialSups_apply]

section MeasureProps

variable {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- If every increment $X_{j+1} - X_j$ ($j < n$) belongs to $L^p(\mu)$, then
`maxIncrementAbs X n` belongs to $L^p(\mu)$. -/
theorem memLp_maxIncrementAbs {X : ℕ → Ω → ℝ} {n : ℕ} {p : ℝ≥0∞}
    (hd : ∀ j < n, MemLp (fun ω ↦ X (j + 1) ω - X j ω) p μ) :
    MemLp (maxIncrementAbs X n) p μ := by
  induction n with
  | zero =>
    have h0 : maxIncrementAbs X 0 = 0 := by ext ω; simp
    exact h0 ▸ MemLp.zero
  | succ k ih =>
    have hfn : maxIncrementAbs X (k + 1) =
        fun ω ↦ max (maxIncrementAbs X k ω) ‖X (k + 1) ω - X k ω‖ := by
      ext ω; rw [maxIncrementAbs_succ, Real.norm_eq_abs]
    rw [hfn]
    exact (ih fun j hj ↦ hd j (Nat.lt_succ_of_lt hj)).sup (hd k (Nat.lt_succ_self k)).norm

private lemma memLp_pow_of_memLp_mul {f : Ω → ℝ} {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    (hf : MemLp f (k * p : ℕ) μ) :
    MemLp (fun ω ↦ ‖f ω‖ ^ k) p μ := by
  have hp_ne : p ≠ 0 := by omega
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖f ω‖ ^ k) μ := hf.aestronglyMeasurable.norm.pow k
  refine (integrable_norm_rpow_iff hmeas (Nat.cast_ne_zero.mpr hp_ne)
    (ENNReal.natCast_ne_top p)).mp ?_
  rw [ENNReal.toReal_natCast]
  refine (hf.integrable_norm_pow (Nat.mul_ne_zero (by omega) hp_ne)).congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k), Real.rpow_natCast, ← pow_mul]

private lemma integrable_quadraticVariation_pow {S : ℕ → Ω → ℝ} {n p : ℕ} (hp : 1 ≤ p)
    (hd : ∀ j < n, MemLp (fun ω ↦ S (j + 1) ω - S j ω) (2 * p : ℕ) μ) :
    Integrable (fun ω ↦ MeasureTheory.quadraticVariation S n ω ^ p) μ := by
  have hqv_lp : MemLp (MeasureTheory.quadraticVariation S n) p μ := by
    have hfn : MeasureTheory.quadraticVariation S n =
        fun ω ↦ ∑ j ∈ Finset.range n, ‖S (j + 1) ω - S j ω‖ ^ 2 := by
      ext ω; exact MeasureTheory.quadraticVariation_def S n ω
    rw [hfn]
    exact memLp_finsetSum (Finset.range n) fun j hj ↦
      memLp_pow_of_memLp_mul (by norm_num : 1 ≤ 2) hp (hd j (Finset.mem_range.mp hj))
  refine (hqv_lp.integrable_norm_pow (by omega)).congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (MeasureTheory.quadraticVariation_nonneg S n ω)]

/-- **Natural-even-power discrete Burkholder inequality**: for any integer $p \ge 1$ and any
real-valued martingale $S$ on a finite measure space with $S_0 =_{\text{a.e.}} 0$ whose increments
up to horizon $n$ belong to $L^{2p}(\mu)$,
\[
  \int_\Omega \Bigl(\sup_{k \le n} |S_k(\omega)|\Bigr)^{2p} \, d\mu(\omega)
  \le C_{2p} \int_\Omega [S]_n(\omega)^p \, d\mu(\omega).
\] -/
theorem integral_partialSups_pow_two_mul_le_quadraticVariation [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m} {S : ℕ → Ω → ℝ} (hS : MeasureTheory.Martingale S ℱ μ)
    (hS0 : S 0 =ᵐ[μ] 0) {n p : ℕ} (hp : 1 ≤ p)
    (hd : ∀ j < n, MemLp (fun ω ↦ S (j + 1) ω - S j ω) (2 * p) μ) :
    ∫ ω, partialSups (fun k ω' ↦ |S k ω'|) n ω ^ (2 * p) ∂μ ≤
      MeasureTheory.discreteBdgConst (2 * (p : ℝ)) *
        ∫ ω, MeasureTheory.quadraticVariation S n ω ^ p ∂μ := by
  have h2p_ge1 : (1 : ℝ) ≤ 2 * (p : ℝ) := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hhalf : (2 * (p : ℝ)) / 2 = (p : ℝ) := by ring
  have hquad_pow := integrable_quadraticVariation_pow hp fun j hj ↦ by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hd j hj
  have hquad_rpow :
      Integrable (fun ω ↦ MeasureTheory.quadraticVariation S n ω ^ ((2 * (p : ℝ)) / 2)) μ := by
    rw [hhalf]
    exact hquad_pow.congr (.of_forall fun ω ↦ (Real.rpow_natCast _ p).symm)
  have hbdg := hS.integral_partialSups_abs_rpow_le_quadraticVariation hS0 h2p_ge1 n hquad_rpow
  have hL : (fun ω ↦ partialSups (fun k ω' ↦ |S k ω'|) n ω ^ (2 * p)) =
      fun ω ↦ partialSups (fun k ω' ↦ |S k ω'|) n ω ^ (2 * (p : ℝ)) := by
    ext ω; rw [show (2 * (p : ℝ)) = ((2 * p : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hR : (fun ω ↦ MeasureTheory.quadraticVariation S n ω ^ p) =
      fun ω ↦ MeasureTheory.quadraticVariation S n ω ^ ((2 * (p : ℝ)) / 2) := by
    ext ω; rw [hhalf, Real.rpow_natCast]
  rw [hL, hR]
  exact hbdg

end MeasureProps

end MaximumIncrementAndBurkholder

/-! ### Part 2B: Dyadic $p = 2^r$ Burkholder–Rosenthal inequality -/

section DyadicRosenthal

/-- Explicit strictly positive constant $K_r$ in the dyadic $p = 2^r$ quadratic-variation
Burkholder–Rosenthal inequality
$\mathbb{E}[[S]_n^{2^r}] \le K_r \mathbb{E}[\langle S \rangle_n^{2^r}] +
K_r \mathbb{E}[(\max_{j < n} |S_{j+1} - S_j|)^{2 \cdot 2^r}]$. -/
noncomputable def discreteQuadRosenthalConst : ℕ → ℝ
  | 0 => 1
  | r + 1 =>
      let q : ℕ := 2 ^ r
      let B : ℝ := MeasureTheory.discreteBdgConst (2 * (q : ℝ)) * discreteQuadRosenthalConst r
      (2 : ℝ) ^ (2 * q) * (1 + B + (2 : ℝ) ^ (2 * q - 1) * B ^ 2 * ((q : ℝ) ^ q) ^ 2)

/-- Definitional equation for `discreteQuadRosenthalConst`. -/
theorem discreteQuadRosenthalConst_def (r : ℕ) :
    discreteQuadRosenthalConst r =
      match r with
      | 0 => 1
      | k + 1 =>
          let q : ℕ := 2 ^ k
          let B : ℝ := MeasureTheory.discreteBdgConst (2 * (q : ℝ)) * discreteQuadRosenthalConst k
          (2 : ℝ) ^ (2 * q) * (1 + B + (2 : ℝ) ^ (2 * q - 1) * B ^ 2 * ((q : ℝ) ^ q) ^ 2) := by
  cases r <;> rfl

/-- At base level $r = 0$ ($2^0 = 1$), `discreteQuadRosenthalConst 0 = 1`. -/
@[simp, grind =]
theorem discreteQuadRosenthalConst_zero : discreteQuadRosenthalConst 0 = 1 :=
  (rfl)

/-- Recursive formula for `discreteQuadRosenthalConst (r + 1)`. -/
theorem discreteQuadRosenthalConst_succ (r : ℕ) :
    discreteQuadRosenthalConst (r + 1) =
      let q : ℕ := 2 ^ r
      let B : ℝ := MeasureTheory.discreteBdgConst (2 * (q : ℝ)) * discreteQuadRosenthalConst r
      (2 : ℝ) ^ (2 * q) * (1 + B + (2 : ℝ) ^ (2 * q - 1) * B ^ 2 * ((q : ℝ) ^ q) ^ 2) :=
  (rfl)

/-- For every $r \in \mathbb{N}$, `discreteQuadRosenthalConst r` is strictly positive. -/
theorem discreteQuadRosenthalConst_pos (r : ℕ) : 0 < discreteQuadRosenthalConst r := by
  induction r with
  | zero => norm_num
  | succ k ih =>
    rw [discreteQuadRosenthalConst_succ]
    have hbdg := MeasureTheory.discreteBdgConst_pos (2 * ((2 ^ k : ℕ) : ℝ))
    positivity

/-- Explicit strictly positive constant in the dyadic $p = 2^r$ maximal Burkholder–Rosenthal
inequality, given by $C_{2 \cdot 2^r} K_r$. -/
noncomputable def discreteRosenthalConst (r : ℕ) : ℝ :=
  MeasureTheory.discreteBdgConst (2 * ((2 ^ r : ℕ) : ℝ)) * discreteQuadRosenthalConst r

/-- Definitional equation for `discreteRosenthalConst`. -/
theorem discreteRosenthalConst_def (r : ℕ) :
    discreteRosenthalConst r =
      MeasureTheory.discreteBdgConst (2 * ((2 ^ r : ℕ) : ℝ)) * discreteQuadRosenthalConst r :=
  (rfl)

/-- For every $r \in \mathbb{N}$, `discreteRosenthalConst r` is strictly positive. -/
theorem discreteRosenthalConst_pos (r : ℕ) : 0 < discreteRosenthalConst r :=
  mul_pos (MeasureTheory.discreteBdgConst_pos _) (discreteQuadRosenthalConst_pos r)

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    (a + b) ^ m ≤ (2 : ℝ) ^ (m - 1) * (a ^ m + b ^ m) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hconv := (convexOn_rpow hm_real).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.rpow_natCast] at hconv
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring, div_pow] at hconv
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne', show (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]] at hmul
  linarith

section MeasureSpace

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

private lemma memLp_predictableQuadVariation_pow
    {ℱ : Filtration ℕ m} {S : ℕ → Ω → ℝ} {n p : ℕ} (hp : 1 ≤ p)
    (hd : ∀ j < n, MemLp (fun ω ↦ S (j + 1) ω - S j ω) (2 * p : ℕ) μ) :
    MemLp (MeasureTheory.predictableQuadVariation S ℱ μ n) p μ := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  rw [show MeasureTheory.predictableQuadVariation S ℱ μ n =
      fun ω ↦ ∑ j ∈ Finset.range n, μ[fun ω' ↦ ‖S (j + 1) ω' - S j ω'‖ ^ 2 | ℱ j] ω by
    ext ω; exact MeasureTheory.predictableQuadVariation_def S ℱ μ n ω]
  exact memLp_finsetSum (Finset.range n) fun j hj ↦
    (memLp_pow_of_memLp_mul (by norm_num : 1 ≤ 2) hp (hd j (Finset.mem_range.mp hj))).condExp hp_ge1

private lemma condExp_sub_condExp_sq_le_condExp_pow_four [IsFiniteMeasure μ]
    {m0 : MeasurableSpace Ω} (hm0 : m0 ≤ m) {d : Ω → ℝ} (hd4 : MemLp d (4 : ℕ) μ) :
    μ[fun ω ↦ (d ω ^ 2 - (μ[fun ω' ↦ d ω' ^ 2 | m0]) ω) ^ 2 | m0] ≤ᵐ[μ]
      μ[fun ω ↦ d ω ^ 4 | m0] := by
  let X : Ω → ℝ := fun ω ↦ d ω ^ 2
  let Y : Ω → ℝ := μ[X | m0]
  have hX_lp2 : MemLp X 2 μ := by
    have h : MemLp X (2 : ℕ) μ := (memLp_pow_of_memLp_mul (by norm_num : 1 ≤ 2)
      (by norm_num : 1 ≤ 2) (by simpa using hd4)).ae_eq (.of_forall fun ω ↦ by
        dsimp only [X]; rw [Real.norm_eq_abs, sq_abs])
    simpa using h
  have hY_lp2 : MemLp Y 2 μ := hX_lp2.condExp one_le_two
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) μ := hX_lp2.integrable_sq
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ := hY_lp2.integrable_sq
  have hXY_int : Integrable (fun ω ↦ Y ω * X ω) μ := hY_lp2.integrable_mul hX_lp2
  have hpull : μ[fun ω ↦ Y ω * X ω | m0] =ᵐ[μ] fun ω ↦ Y ω * Y ω :=
    condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hXY_int
      (hX_lp2.integrable one_le_two)
  have hY2_ce : μ[fun ω ↦ Y ω ^ 2 | m0] = fun ω ↦ Y ω ^ 2 :=
    condExp_of_stronglyMeasurable hm0 (stronglyMeasurable_condExp.pow 2) hY2_int
  have hce3 : μ[fun ω ↦ 2 * (Y ω * X ω) | m0] =ᵐ[μ] fun ω ↦ 2 * Y ω ^ 2 := by
    rw [show (fun ω ↦ 2 * (Y ω * X ω)) = (2 : ℝ) • fun ω ↦ Y ω * X ω by ext; simp [smul_eq_mul]]
    exact (condExp_smul (2 : ℝ) (fun ω ↦ Y ω * X ω) m0).trans
      (hpull.mono fun ω hω ↦ by simp only [Pi.smul_apply, smul_eq_mul, hω, pow_two])
  filter_upwards [condExp_add (hX2_int.sub (hXY_int.const_mul 2)) hY2_int m0,
    condExp_sub hX2_int (hXY_int.const_mul 2) m0, hce3] with ω h1 h2 h3
  change μ[fun ω' ↦ (X ω' - Y ω') ^ 2 | m0] ω ≤ μ[fun ω' ↦ d ω' ^ 4 | m0] ω
  rw [show (fun ω ↦ (X ω - Y ω) ^ 2) =
      ((fun ω ↦ X ω ^ 2) - fun ω ↦ 2 * (Y ω * X ω)) + fun ω ↦ Y ω ^ 2 by
        ext; simp only [Pi.add_apply, Pi.sub_apply]; ring,
    ← show (fun ω ↦ X ω ^ 2) = fun ω ↦ d ω ^ 4 by ext; dsimp only [X]; ring]
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  rw [h1, h2, h3, hY2_ce]
  linarith [sq_nonneg (Y ω)]

/-- Stopped partial-sum process $S_k(\omega) = \sum_{j=0}^{\min(k, n) - 1} d_j(\omega)$ associated
with a discrete difference sequence $d : \mathbb{N} \to \Omega \to \mathbb{R}$ and horizon
$n \in \mathbb{N}$. -/
def martingaleDiffPartialSum (d : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (min k n), d j ω

/-- Definitional equation for `martingaleDiffPartialSum`. -/
theorem martingaleDiffPartialSum_def (d : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    martingaleDiffPartialSum d n k ω = ∑ j ∈ Finset.range (min k n), d j ω :=
  (rfl)

/-- At time $k = 0$, `martingaleDiffPartialSum` vanishes identically. -/
@[simp, grind =]
theorem martingaleDiffPartialSum_zero (d : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleDiffPartialSum d n 0 ω = 0 := by
  simp [martingaleDiffPartialSum_def]

/-- For $k \le n$, `martingaleDiffPartialSum d n k ω` equals the unstopped sum
$\sum_{j < k} d_j(\omega)$. -/
theorem martingaleDiffPartialSum_of_le (d : ℕ → Ω → ℝ) {n k : ℕ} (hk : k ≤ n) (ω : Ω) :
    martingaleDiffPartialSum d n k ω = ∑ j ∈ Finset.range k, d j ω := by
  rw [martingaleDiffPartialSum_def, min_eq_left hk]

/-- One-step increment formula for `martingaleDiffPartialSum`: equals $d_k(\omega)$ when $k < n$
and $0$ when $n \le k$. -/
@[simp]
theorem martingaleDiffPartialSum_succ_sub (d : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    martingaleDiffPartialSum d n (k + 1) ω - martingaleDiffPartialSum d n k ω =
      if k < n then d k ω else 0 := by
  simp only [martingaleDiffPartialSum_def]
  split_ifs with hkn
  · rw [min_eq_left (Nat.succ_le_of_lt hkn), min_eq_left hkn.le, Finset.sum_range_succ,
      add_sub_cancel_left]
  · have hle : n ≤ k := not_lt.mp hkn
    rw [min_eq_right (hle.trans (Nat.le_succ k)), min_eq_right hle, sub_self]

/-- If $d_0, \dots, d_{n-1}$ are integrable $\mathcal{F}_{j+1}$-strongly measurable martingale
differences ($\mathbb{E}_\mu[d_j \mid \mathcal{F}_j] =_{\text{a.e.}} 0$), then the stopped
partial-sum process `martingaleDiffPartialSum d n` is a real-valued $\mathcal{F}$-martingale. -/
theorem martingale_martingaleDiffPartialSum {ℱ : Filtration ℕ m} [SigmaFiniteFiltration μ ℱ]
    {d : ℕ → Ω → ℝ} {n : ℕ}
    (hd_sm : ∀ j < n, StronglyMeasurable[ℱ (j + 1)] (d j))
    (hd_int : ∀ j < n, Integrable (d j) μ)
    (hd_ce : ∀ j < n, μ[d j | ℱ j] =ᵐ[μ] 0) :
    MeasureTheory.Martingale (martingaleDiffPartialSum d n) ℱ μ := by
  have hadp : StronglyAdapted ℱ (martingaleDiffPartialSum d n) := fun k ↦ by
    rw [show martingaleDiffPartialSum d n k = ∑ j ∈ Finset.range (min k n), d j by
      ext ω; simp [martingaleDiffPartialSum_def]]
    exact Finset.stronglyMeasurable_sum _ fun j hj ↦
      (hd_sm j ((Finset.mem_range.mp hj).trans_le (min_le_right k n))).mono
        (ℱ.mono (Nat.succ_le_of_lt ((Finset.mem_range.mp hj).trans_le (min_le_left k n))))
  have hint : ∀ k, Integrable (martingaleDiffPartialSum d n k) μ := fun k ↦ by
    rw [show martingaleDiffPartialSum d n k = ∑ j ∈ Finset.range (min k n), d j by
      ext ω; simp [martingaleDiffPartialSum_def]]
    exact integrable_finsetSum' _ fun j hj ↦
      hd_int j ((Finset.mem_range.mp hj).trans_le (min_le_right k n))
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  induction t, hst using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)).eventuallyEq
  | succ k hsk ih =>
    by_cases hkn : k < n
    · rw [show martingaleDiffPartialSum d n (k + 1) = martingaleDiffPartialSum d n k + d k by
        ext ω; have hsub := martingaleDiffPartialSum_succ_sub d n k ω
        rw [ite_eq_left_iff.mpr fun h ↦ (h hkn).elim] at hsub; simp only [Pi.add_apply]; linarith]
      have htower : μ[d k | ℱ s] =ᵐ[μ] 0 :=
        (ℱ.condExp_condExp (d k) hsk).symm.trans
          ((condExp_congr_ae (hd_ce k hkn)).trans (by simp only [condExp_zero]; rfl))
      filter_upwards [condExp_add (hint k) (hd_int k hkn) (ℱ s), ih, htower] with ω hadd h1 h2
      simp only [Pi.add_apply, Pi.zero_apply] at hadd h1 h2 ⊢
      rw [hadd, h1, h2, add_zero]
    · rw [show martingaleDiffPartialSum d n (k + 1) = martingaleDiffPartialSum d n k by
        ext ω; have hsub := martingaleDiffPartialSum_succ_sub d n k ω
        rw [ite_eq_right_iff.mpr fun h ↦ (hkn h).elim] at hsub; linarith]
      exact ih

private lemma integrable_pow_of_memLp_even {f : Ω → ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hf : MemLp f (2 * p : ℕ) μ) :
    Integrable (fun ω ↦ f ω ^ (2 * p)) μ :=
  (hf.integrable_norm_pow (by omega)).congr (.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_eq_abs, Even.pow_abs (even_two_mul p)])

private lemma compensatedQuadVar_props [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m} {S : ℕ → Ω → ℝ} (hS : MeasureTheory.Martingale S ℱ μ)
    {n q : ℕ} (hq1 : 1 ≤ q)
    (hd_4q : ∀ j < n, MemLp (fun ω ↦ S (j + 1) ω - S j ω) (4 * q : ℕ) μ) :
    let D : ℕ → Ω → ℝ := fun j ω ↦
      ‖S (j + 1) ω - S j ω‖ ^ 2 - (μ[fun u ↦ ‖S (j + 1) u - S j u‖ ^ 2 | ℱ j]) ω
    let N : ℕ → Ω → ℝ := martingaleDiffPartialSum D n
    MeasureTheory.Martingale N ℱ μ ∧
      (∀ j < n, MemLp (D j) (2 * q : ℕ) μ) ∧
      (∀ ω, N n ω = MeasureTheory.quadraticVariation S n ω -
        MeasureTheory.predictableQuadVariation S ℱ μ n ω) := by
  intro D N
  have hdsq_2q : ∀ j < n, MemLp (fun ω ↦ ‖S (j + 1) ω - S j ω‖ ^ 2) (2 * q : ℕ) μ := fun j hj ↦
    memLp_pow_of_memLp_mul (by norm_num : 1 ≤ 2) (by omega : 1 ≤ 2 * q)
      (by simpa only [show 2 * (2 * q) = 4 * q by ring] using hd_4q j hj)
  have hD_2q : ∀ j < n, MemLp (D j) (2 * q : ℕ) μ := fun j hj ↦
    (hdsq_2q j hj).sub ((hdsq_2q j hj).condExp (by exact_mod_cast (by omega : 1 ≤ 2 * q)))
  have hD_sm : ∀ j < n, StronglyMeasurable[ℱ (j + 1)] (D j) := fun j _ ↦
    (((hS.stronglyMeasurable (j + 1)).sub
      ((hS.stronglyMeasurable j).mono (ℱ.mono (Nat.le_succ j)))).norm.pow 2).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ j)))
  have hD_int : ∀ j < n, Integrable (D j) μ := fun j hj ↦
    (hD_2q j hj).integrable (by exact_mod_cast (by omega : 1 ≤ 2 * q))
  have hD_ce : ∀ j < n, μ[D j | ℱ j] =ᵐ[μ] 0 := fun j hj ↦ by
    have hdsq_int := (hdsq_2q j hj).integrable (by exact_mod_cast (by omega : 1 ≤ 2 * q))
    refine (condExp_sub hdsq_int integrable_condExp (ℱ j)).trans ?_
    have hce : μ[μ[fun ω ↦ ‖S (j + 1) ω - S j ω‖ ^ 2 | ℱ j] | ℱ j] =
        μ[fun ω ↦ ‖S (j + 1) ω - S j ω‖ ^ 2 | ℱ j] :=
      condExp_of_stronglyMeasurable (ℱ.le j) stronglyMeasurable_condExp integrable_condExp
    exact .of_forall fun ω ↦ by rw [Pi.sub_apply, hce, sub_self, Pi.zero_apply]
  refine ⟨martingale_martingaleDiffPartialSum hD_sm hD_int hD_ce, hD_2q, fun ω ↦ ?_⟩
  simp only [N, D, martingaleDiffPartialSum_of_le D le_rfl ω,
    MeasureTheory.quadraticVariation_def, MeasureTheory.predictableQuadVariation_def,
    Finset.sum_sub_distrib]

private lemma integral_maxIncrementAbs_compensated_le
    {ℱ : Filtration ℕ m} {S : ℕ → Ω → ℝ} {n q : ℕ} (hq1 : 1 ≤ q)
    (hd_4q : ∀ j < n, MemLp (fun ω ↦ S (j + 1) ω - S j ω) (4 * q : ℕ) μ)
    (hD_2q : ∀ j < n, MemLp (fun ω ↦ ‖S (j + 1) ω - S j ω‖ ^ 2 -
      (μ[fun u ↦ ‖S (j + 1) u - S j u‖ ^ 2 | ℱ j]) ω) (2 * q : ℕ) μ) :
    let D : ℕ → Ω → ℝ := fun j ω ↦
      ‖S (j + 1) ω - S j ω‖ ^ 2 - (μ[fun u ↦ ‖S (j + 1) u - S j u‖ ^ 2 | ℱ j]) ω
    ∫ ω, maxIncrementAbs (martingaleDiffPartialSum D n) n ω ^ (2 * q) ∂μ ≤
      ∫ ω, maxIncrementAbs S n ω ^ (4 * q) ∂μ +
        ∫ ω, MeasureTheory.predictableQuadVariation S ℱ μ n ω ^ (2 * q) ∂μ := by
  intro D
  let N : ℕ → Ω → ℝ := martingaleDiffPartialSum D n
  let V : Ω → ℝ := MeasureTheory.predictableQuadVariation S ℱ μ n
  let Mmax : Ω → ℝ := maxIncrementAbs S n
  have hV_2q_int : Integrable (fun ω ↦ V ω ^ (2 * q)) μ :=
    integrable_pow_of_memLp_even hq1 (memLp_predictableQuadVariation_pow (ℱ := ℱ) (by omega)
      fun j hj ↦ by simpa only [show 2 * (2 * q) = 4 * q by ring] using hd_4q j hj)
  have hMmax_4q_int : Integrable (fun ω ↦ Mmax ω ^ (4 * q)) μ := by
    simpa only [show 2 * (2 * q) = 4 * q by ring] using
      integrable_pow_of_memLp_even (by omega : 1 ≤ 2 * q)
        (by simpa only [show 2 * (2 * q) = 4 * q by ring] using memLp_maxIncrementAbs hd_4q)
  have hNmax_int : Integrable (fun ω ↦ maxIncrementAbs N n ω ^ (2 * q)) μ :=
    integrable_pow_of_memLp_even hq1 (memLp_maxIncrementAbs fun j hj ↦ by
      have hfn : (fun ω ↦ N (j + 1) ω - N j ω) = D j := by ext ω; simp [N, hj]
      rw [hfn]; exact hD_2q j hj)
  have hce_nn_all : ∀ᵐ ω ∂μ, ∀ j < n,
      0 ≤ (μ[fun u ↦ ‖S (j + 1) u - S j u‖ ^ 2 | ℱ j]) ω := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j _ ↦
      condExp_nonneg (m := ℱ j) (.of_forall fun u ↦ sq_nonneg ‖S (j + 1) u - S j u‖)] with
      ω hω j hj
    exact hω j (Finset.mem_range.mpr hj)
  have hpt : ∀ᵐ ω ∂μ, maxIncrementAbs N n ω ^ (2 * q) ≤ Mmax ω ^ (4 * q) + V ω ^ (2 * q) := by
    filter_upwards [hce_nn_all, MeasureTheory.ae_nonneg_predictableQuadVariation S ℱ μ] with
      ω hceω hVω
    have hNmax_le_max : maxIncrementAbs N n ω ≤ max (Mmax ω ^ 2) (V ω) := by
      rw [maxIncrementAbs_le_iff]
      refine ⟨le_max_of_le_left (sq_nonneg _), fun j hj ↦ ?_⟩
      rw [show N (j + 1) ω - N j ω = D j ω by simp [N, hj]]
      have hdsq_le : ‖S (j + 1) ω - S j ω‖ ^ 2 ≤ Mmax ω ^ 2 := by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_maxIncrementAbs S hj ω) 2
      have hce_le : (μ[fun u ↦ ‖S (j + 1) u - S j u‖ ^ 2 | ℱ j]) ω ≤ V ω := by
        dsimp only [V]; rw [MeasureTheory.predictableQuadVariation_def]
        exact Finset.single_le_sum (fun i hi ↦ hceω i (Finset.mem_range.mp hi))
          (Finset.mem_range.mpr hj)
      have habs : |D j ω| ≤
          max (‖S (j + 1) ω - S j ω‖ ^ 2) ((μ[fun u ↦ ‖S (j + 1) u - S j u‖ ^ 2 | ℱ j]) ω) :=
        abs_sub_le_iff.mpr
          ⟨by linarith [hceω j hj, le_max_left (‖S (j + 1) ω - S j ω‖ ^ 2)
                ((μ[fun u ↦ ‖S (j + 1) u - S j u‖ ^ 2 | ℱ j]) ω)],
           by linarith [sq_nonneg ‖S (j + 1) ω - S j ω‖, le_max_right (‖S (j + 1) ω - S j ω‖ ^ 2)
                ((μ[fun u ↦ ‖S (j + 1) u - S j u‖ ^ 2 | ℱ j]) ω)]⟩
      exact habs.trans (max_le_max hdsq_le hce_le)
    have hpow := pow_le_pow_left₀ (maxIncrementAbs_nonneg N n ω) hNmax_le_max (2 * q)
    rcases le_total (Mmax ω ^ 2) (V ω) with hle | hge
    · rw [max_eq_right hle] at hpow
      linarith [pow_nonneg (maxIncrementAbs_nonneg S n ω) (4 * q)]
    · rw [max_eq_left hge, ← pow_mul, show 2 * (2 * q) = 4 * q by ring] at hpow
      linarith [pow_nonneg (hVω n) (2 * q)]
  have hint_sum : Integrable (fun ω ↦ Mmax ω ^ (4 * q) + V ω ^ (2 * q)) μ :=
    Integrable.add hMmax_4q_int hV_2q_int
  exact (integral_mono_ae hNmax_int hint_sum hpt).trans_eq (integral_add hMmax_4q_int hV_2q_int)

private lemma integral_predictableQuadVariation_compensated_le [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m} {S : ℕ → Ω → ℝ} {n q : ℕ} (hq1 : 1 ≤ q) {η : ℝ} (hη_pos : 0 < η)
    (hd_4q : ∀ j < n, MemLp (fun ω ↦ S (j + 1) ω - S j ω) (4 * q : ℕ) μ)
    (hD_2q : ∀ j < n, MemLp (fun ω ↦ ‖S (j + 1) ω - S j ω‖ ^ 2 -
      (μ[fun u ↦ ‖S (j + 1) u - S j u‖ ^ 2 | ℱ j]) ω) (2 * q : ℕ) μ) :
    let D : ℕ → Ω → ℝ := fun j ω ↦
      ‖S (j + 1) ω - S j ω‖ ^ 2 - (μ[fun u ↦ ‖S (j + 1) u - S j u‖ ^ 2 | ℱ j]) ω
    ∫ ω, MeasureTheory.predictableQuadVariation (martingaleDiffPartialSum D n) ℱ μ n ω ^ q ∂μ ≤
      (q : ℝ) ^ q * ((η / 2) * ∫ ω, MeasureTheory.quadraticVariation S n ω ^ (2 * q) ∂μ +
        (1 / (2 * η)) * ∫ ω, maxIncrementAbs S n ω ^ (4 * q) ∂μ) := by
  intro D
  let N : ℕ → Ω → ℝ := martingaleDiffPartialSum D n
  let Q : Ω → ℝ := MeasureTheory.quadraticVariation S n
  let Mmax : Ω → ℝ := maxIncrementAbs S n
  let d4 : ℕ → Ω → ℝ := fun j ω ↦ (S (j + 1) ω - S j ω) ^ 4
  have hq_ne : q ≠ 0 := by omega
  have hd_4 : ∀ j < n, MemLp (fun ω ↦ S (j + 1) ω - S j ω) (4 : ℕ) μ := fun j hj ↦
    (hd_4q j hj).mono_exponent (by exact_mod_cast (by omega : 4 ≤ 4 * q))
  have hd4_nn : ∀ j < n, 0 ≤ᵐ[μ] d4 j := fun _ _ ↦ .of_forall fun ω ↦ by dsimp only [d4]; positivity
  have hd4_lp : ∀ j < n, MemLp (d4 j) q μ := fun j hj ↦
    (memLp_pow_of_memLp_mul (by norm_num : 1 ≤ 4) hq1 (hd_4q j hj)).ae_eq (.of_forall fun ω ↦ by
      dsimp only [d4]; rw [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)])
  have hpredN_int : Integrable
      (fun ω ↦ MeasureTheory.predictableQuadVariation N ℱ μ n ω ^ q) μ := by
    have hlp := memLp_predictableQuadVariation_pow (ℱ := ℱ) (n := n) hq1 fun j hj ↦ by
      have hfn : (fun ω ↦ N (j + 1) ω - N j ω) = D j := by ext ω; simp [N, hj]
      rw [hfn]; exact hD_2q j hj
    exact (hlp.integrable_norm_pow hq_ne).congr
      ((MeasureTheory.ae_nonneg_predictableQuadVariation N ℱ μ).mono fun ω hω ↦ by
        dsimp only; rw [Real.norm_of_nonneg (hω n)])
  have hsum_ce_d4_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range n, (μ[d4 j | ℱ j]) ω) ^ q) μ := by
    have hsum_lp : MemLp (fun ω ↦ ∑ j ∈ Finset.range n, (μ[d4 j | ℱ j]) ω) q μ :=
      memLp_finsetSum (Finset.range n) fun j hj ↦
        (hd4_lp j (Finset.mem_range.mp hj)).condExp (by exact_mod_cast hq1)
    have hsum_nn : 0 ≤ᵐ[μ] fun ω ↦ ∑ j ∈ Finset.range n, (μ[d4 j | ℱ j]) ω := by
      filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j hj ↦
        condExp_nonneg (hd4_nn j (Finset.mem_range.mp hj))] with ω hω
      exact Finset.sum_nonneg hω
    exact (hsum_lp.integrable_norm_pow hq_ne).congr (hsum_nn.mono fun ω hω ↦ by
      dsimp only; rw [Real.norm_of_nonneg hω])
  have hpredN_le_ce_d4 : ∫ ω, MeasureTheory.predictableQuadVariation N ℱ μ n ω ^ q ∂μ ≤
      ∫ ω, (∑ j ∈ Finset.range n, (μ[d4 j | ℱ j]) ω) ^ q ∂μ := by
    have hterm_le : ∀ j ∈ Finset.range n,
        μ[fun ω' ↦ ‖N (j + 1) ω' - N j ω'‖ ^ 2 | ℱ j] ≤ᵐ[μ] μ[d4 j | ℱ j] := fun j hj ↦ by
      have hjn : j < n := Finset.mem_range.mp hj
      rw [show (fun ω' ↦ ‖N (j + 1) ω' - N j ω'‖ ^ 2) = fun ω' ↦ ((S (j + 1) ω' - S j ω') ^ 2 -
          (μ[fun u ↦ (S (j + 1) u - S j u) ^ 2 | ℱ j]) ω') ^ 2 by
        ext ω'; simp [N, D, hjn, Real.norm_eq_abs, sq_abs]]
      exact condExp_sub_condExp_sq_le_condExp_pow_four (ℱ.le j) (hd_4 j hjn)
    refine integral_mono_ae hpredN_int hsum_ce_d4_int ?_
    filter_upwards [MeasureTheory.ae_nonneg_predictableQuadVariation N ℱ μ,
      (ae_ball_iff (Finset.countable_toSet _)).mpr hterm_le] with ω hnn hle
    refine pow_le_pow_left₀ (hnn n) ?_ q
    rw [MeasureTheory.predictableQuadVariation_def]
    exact Finset.sum_le_sum hle
  have hsum_d4_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range n, d4 j ω) ^ q) μ :=
    ((memLp_finsetSum (Finset.range n) fun j hj ↦
      hd4_lp j (Finset.mem_range.mp hj)).integrable_norm_pow hq_ne).congr (.of_forall fun ω ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by dsimp only [d4]; positivity)])
  have hQ_2q_int : Integrable (fun ω ↦ Q ω ^ (2 * q)) μ :=
    integrable_quadraticVariation_pow (by omega : 1 ≤ 2 * q)
      fun j hj ↦ by simpa only [show 2 * (2 * q) = 4 * q by ring] using hd_4q j hj
  have hMmax_4q_int : Integrable (fun ω ↦ Mmax ω ^ (4 * q)) μ := by
    simpa only [show 2 * (2 * q) = 4 * q by ring] using
      integrable_pow_of_memLp_even (by omega : 1 ≤ 2 * q)
        (by simpa only [show 2 * (2 * q) = 4 * q by ring] using memLp_maxIncrementAbs hd_4q)
  have hsum_d4_le_young : ∫ ω, (∑ j ∈ Finset.range n, d4 j ω) ^ q ∂μ ≤
      (η / 2) * ∫ ω, Q ω ^ (2 * q) ∂μ + (1 / (2 * η)) * ∫ ω, Mmax ω ^ (4 * q) ∂μ := by
    have hpt : ∀ ω, (∑ j ∈ Finset.range n, d4 j ω) ^ q ≤
        (η / 2) * Q ω ^ (2 * q) + (1 / (2 * η)) * Mmax ω ^ (4 * q) := fun ω ↦ by
      have hstep_d4 : ∑ j ∈ Finset.range n, d4 j ω ≤ Mmax ω ^ 2 * Q ω := by
        rw [show Q ω = ∑ j ∈ Finset.range n, ‖S (j + 1) ω - S j ω‖ ^ 2 from
          MeasureTheory.quadraticVariation_def S n ω, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        dsimp only [d4, Mmax]
        rw [show (S (j + 1) ω - S j ω) ^ 4 =
            |S (j + 1) ω - S j ω| ^ 2 * ‖S (j + 1) ω - S j ω‖ ^ 2 by
          rw [Real.norm_eq_abs, sq_abs]; ring]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _)
            (abs_sub_le_maxIncrementAbs S (Finset.mem_range.mp hj) ω) 2) (sq_nonneg _)
      have hpow_le : (∑ j ∈ Finset.range n, d4 j ω) ^ q ≤ Mmax ω ^ (2 * q) * Q ω ^ q :=
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by dsimp only [d4]; positivity)
          hstep_d4 q).trans_eq (by rw [mul_pow, ← pow_mul])
      have hmul_amgm : 2 * η * (Mmax ω ^ (2 * q) * Q ω ^ q) ≤
          η ^ 2 * Q ω ^ (2 * q) + Mmax ω ^ (4 * q) := by
        have hQ2 : (Q ω ^ q) ^ 2 = Q ω ^ (2 * q) := by rw [← pow_mul, mul_comm q 2]
        have hM2 : (Mmax ω ^ (2 * q)) ^ 2 = Mmax ω ^ (4 * q) := by rw [← pow_mul]; congr 1; ring
        nlinarith [sq_nonneg (η * Q ω ^ q - Mmax ω ^ (2 * q)), hQ2, hM2]
      have hdiv := div_le_div_of_nonneg_right hmul_amgm (by positivity : (0 : ℝ) ≤ 2 * η)
      have hL : 2 * η * (Mmax ω ^ (2 * q) * Q ω ^ q) / (2 * η) = Mmax ω ^ (2 * q) * Q ω ^ q := by
        field_simp [hη_pos.ne']
      have hR : (η ^ 2 * Q ω ^ (2 * q) + Mmax ω ^ (4 * q)) / (2 * η) =
          (η / 2) * Q ω ^ (2 * q) + (1 / (2 * η)) * Mmax ω ^ (4 * q) := by
        field_simp [hη_pos.ne']
      linarith
    have h1_int := hQ_2q_int.const_mul (η / 2)
    have h2_int := hMmax_4q_int.const_mul (1 / (2 * η))
    have hint_rhs : Integrable (fun ω ↦ (η / 2) * Q ω ^ (2 * q) +
        (1 / (2 * η)) * Mmax ω ^ (4 * q)) μ := Integrable.add h1_int h2_int
    refine (integral_mono hsum_d4_int hint_rhs hpt).trans_eq ?_
    rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul]
  exact (hpredN_le_ce_d4.trans (integral_sum_condExp_pow_le (ℱ := ℱ) hq1 hd4_nn hd4_lp)).trans
    (mul_le_mul_of_nonneg_left hsum_d4_le_young (by positivity))

private lemma rosenthal_step_absorb {q : ℕ} (hq1 : 1 ≤ q) {B IQ IV IM : ℝ} (hB : 0 < B)
    (hIV : 0 ≤ IV) (hIM : 0 ≤ IM)
    (hcomb : IQ ≤ (1 / 2) * IQ + (2 : ℝ) ^ (2 * q - 1) * (1 + B) * IV +
      ((2 : ℝ) ^ (2 * q - 1) * B +
        ((2 : ℝ) ^ (2 * q - 1)) ^ 2 * B ^ 2 * ((q : ℝ) ^ q) ^ 2 / 2) * IM) :
    let K : ℝ := (2 : ℝ) ^ (2 * q) * (1 + B + (2 : ℝ) ^ (2 * q - 1) * B ^ 2 * ((q : ℝ) ^ q) ^ 2)
    IQ ≤ K * IV + K * IM := by
  intro K
  have h2x : IQ ≤ (2 * (2 : ℝ) ^ (2 * q - 1)) * (1 + B) * IV +
      (2 * (2 : ℝ) ^ (2 * q - 1)) *
        (B + (2 : ℝ) ^ (2 * q - 1) * B ^ 2 * ((q : ℝ) ^ q) ^ 2 / 2) * IM := by linarith
  rw [show 2 * (2 : ℝ) ^ (2 * q - 1) = (2 : ℝ) ^ (2 * q) by
    conv_rhs => rw [show 2 * q = (2 * q - 1) + 1 by omega, pow_succ, mul_comm]] at h2x
  have hX_nn : 0 ≤ (2 : ℝ) ^ (2 * q - 1) * B ^ 2 * ((q : ℝ) ^ q) ^ 2 := by positivity
  exact h2x.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hIV)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hIM))

/-- **Dyadic $p = 2^r$ quadratic-variation Burkholder–Rosenthal inequality**: for any real-valued
martingale $S$ on a finite measure space whose increments up to horizon $n$ belong to
$L^{2 \cdot 2^r}(\mu)$,
\[
  \int_\Omega [S]_n(\omega)^{2^r} \, d\mu(\omega)
  \le K_r \int_\Omega \langle S \rangle_n(\omega)^{2^r} \, d\mu(\omega)
    + K_r \int_\Omega (\max_{j < n} |S_{j+1}(\omega) - S_j(\omega)|)^{2 \cdot 2^r} \, d\mu(\omega).
\] -/
theorem integral_quadraticVariation_dyadic_pow_le_rosenthal [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m} {S : ℕ → Ω → ℝ} (hS : MeasureTheory.Martingale S ℱ μ)
    (r n : ℕ)
    (hd : ∀ j < n, MemLp (fun ω ↦ S (j + 1) ω - S j ω) (2 * 2 ^ r) μ) :
    ∫ ω, MeasureTheory.quadraticVariation S n ω ^ (2 ^ r) ∂μ ≤
      discreteQuadRosenthalConst r *
        ∫ ω, MeasureTheory.predictableQuadVariation S ℱ μ n ω ^ (2 ^ r) ∂μ +
      discreteQuadRosenthalConst r *
        ∫ ω, maxIncrementAbs S n ω ^ (2 * 2 ^ r) ∂μ := by
  induction r generalizing S with
  | zero =>
    simp only [pow_zero, pow_one, mul_one, discreteQuadRosenthalConst_zero, one_mul]
    have hd2 : ∀ j < n, Integrable (fun ω ↦ ‖S (j + 1) ω - S j ω‖ ^ 2) μ := fun j hj ↦
      (by simpa using hd j hj : MemLp (fun ω ↦ S (j + 1) ω - S j ω) (2 : ℕ) μ).integrable_norm_pow
        (by norm_num)
    have hqv_eq : ∫ ω, MeasureTheory.quadraticVariation S n ω ∂μ =
        ∫ ω, MeasureTheory.predictableQuadVariation S ℱ μ n ω ∂μ := by
      simp_rw [MeasureTheory.quadraticVariation_def, MeasureTheory.predictableQuadVariation_def]
      rw [integral_finsetSum _ fun j hj ↦ hd2 j (Finset.mem_range.mp hj),
        integral_finsetSum _ fun _ _ ↦ integrable_condExp]
      exact Finset.sum_congr rfl fun j _ ↦ (integral_condExp (ℱ.le j)).symm
    have hmax_nn : 0 ≤ ∫ ω, maxIncrementAbs S n ω ^ 2 ∂μ :=
      integral_nonneg fun ω ↦ sq_nonneg (maxIncrementAbs S n ω)
    linarith
  | succ r ih =>
    set q : ℕ := 2 ^ r
    have hq1 : 1 ≤ q := Nat.one_le_pow r 2 (by norm_num)
    have h2q_eq : 2 ^ (r + 1) = 2 * q := by dsimp only [q]; rw [pow_succ, mul_comm]
    have h4q_eq : 2 * 2 ^ (r + 1) = 4 * q := by rw [h2q_eq]; ring
    have hd_4q : ∀ j < n, MemLp (fun ω ↦ S (j + 1) ω - S j ω) (4 * q : ℕ) μ := fun j hj ↦ by
      have hcast : ((4 * q : ℕ) : ℝ≥0∞) = 2 * 2 ^ (r + 1) := by rw [← h4q_eq]; push_cast; ring
      simpa only [hcast] using hd j hj
    let D : ℕ → Ω → ℝ := fun j ω ↦
      ‖S (j + 1) ω - S j ω‖ ^ 2 - (μ[fun u ↦ ‖S (j + 1) u - S j u‖ ^ 2 | ℱ j]) ω
    let N : ℕ → Ω → ℝ := martingaleDiffPartialSum D n
    obtain ⟨hN_mg, hD_2q, hNn_eq⟩ := compensatedQuadVar_props hS hq1 hd_4q
    let Q : Ω → ℝ := MeasureTheory.quadraticVariation S n
    let V : Ω → ℝ := MeasureTheory.predictableQuadVariation S ℱ μ n
    let Mmax : Ω → ℝ := maxIncrementAbs S n
    have hQ_2q_int : Integrable (fun ω ↦ Q ω ^ (2 * q)) μ :=
      integrable_quadraticVariation_pow (by omega : 1 ≤ 2 * q)
        fun j hj ↦ by simpa only [show 2 * (2 * q) = 4 * q by ring] using hd_4q j hj
    have hV_2q_int : Integrable (fun ω ↦ V ω ^ (2 * q)) μ :=
      integrable_pow_of_memLp_even hq1 (memLp_predictableQuadVariation_pow (by omega) fun j hj ↦ by
        simpa only [show 2 * (2 * q) = 4 * q by ring] using hd_4q j hj)
    have hNk_lp : ∀ k ≤ n, MemLp (N k) (2 * q : ℕ) μ := fun k _ ↦
      memLp_finsetSum _ fun j hj ↦ hD_2q j ((Finset.mem_range.mp hj).trans_le (min_le_right k n))
    have hNn_2q_int : Integrable (fun ω ↦ |N n ω| ^ (2 * q)) μ :=
      (integrable_pow_of_memLp_even hq1 (hNk_lp n le_rfl)).congr (.of_forall fun ω ↦ by
        dsimp only; rw [Even.pow_abs (even_two_mul q)])
    have hQ_le_NV : ∫ ω, Q ω ^ (2 * q) ∂μ ≤
        (2 : ℝ) ^ (2 * q - 1) * (∫ ω, |N n ω| ^ (2 * q) ∂μ + ∫ ω, V ω ^ (2 * q) ∂μ) := by
      have hpt : ∀ᵐ ω ∂μ, Q ω ^ (2 * q) ≤
          (2 : ℝ) ^ (2 * q - 1) * (|N n ω| ^ (2 * q) + V ω ^ (2 * q)) := by
        filter_upwards [MeasureTheory.ae_nonneg_predictableQuadVariation S ℱ μ] with ω hVω
        have hle_sum : Q ω ≤ |N n ω| + V ω := by linarith [hNn_eq ω, le_abs_self (N n ω)]
        have hQ_nn : 0 ≤ Q ω := MeasureTheory.quadraticVariation_nonneg S n ω
        exact (pow_le_pow_left₀ hQ_nn hle_sum (2 * q)).trans
          (add_pow_le_two_pow_mul (abs_nonneg _) (hVω n) (by omega))
      have hint_sum : Integrable (fun ω ↦ |N n ω| ^ (2 * q) + V ω ^ (2 * q)) μ :=
        Integrable.add hNn_2q_int hV_2q_int
      have hmono := integral_mono_ae hQ_2q_int (hint_sum.const_mul ((2 : ℝ) ^ (2 * q - 1))) hpt
      rwa [integral_const_mul, integral_add hNn_2q_int hV_2q_int] at hmono
    set B : ℝ := MeasureTheory.discreteBdgConst (2 * (q : ℝ)) * discreteQuadRosenthalConst r
    have hB_pos : 0 < B :=
      mul_pos (MeasureTheory.discreteBdgConst_pos _) (discreteQuadRosenthalConst_pos r)
    have hN_inc_lp : ∀ j < n, MemLp (fun ω ↦ N (j + 1) ω - N j ω) (2 * q) μ := fun j hj ↦ by
      have hfn : (fun ω ↦ N (j + 1) ω - N j ω) = D j := by ext ω; simp [N, hj]
      rw [hfn]; simpa only [Nat.cast_mul, Nat.cast_ofNat] using hD_2q j hj
    have hN_sup_int : Integrable (fun ω ↦ partialSups (fun k ω' ↦ |N k ω'|) n ω ^ (2 * q)) μ := by
      refine integrable_pow_of_memLp_even hq1 ?_
      rw [show partialSups (fun k ω' ↦ |N k ω'|) n =
          (Finset.Iic n).sup' Finset.nonempty_Iic (fun k ω' ↦ ‖N k ω'‖) by
        ext ω; simp [partialSups_abs_eq_sup'_Iic, Real.norm_eq_abs]]
      exact Finset.sup'_induction _ _ (p := fun g : Ω → ℝ ↦ MemLp g (2 * q : ℕ) μ)
        (fun _ hf _ hg ↦ hf.sup hg) fun k hk ↦ (hNk_lp k (Finset.mem_Iic.mp hk)).norm
    have hNn_bound : ∫ ω, |N n ω| ^ (2 * q) ∂μ ≤
        B * ∫ ω, MeasureTheory.predictableQuadVariation N ℱ μ n ω ^ q ∂μ +
        B * ∫ ω, maxIncrementAbs N n ω ^ (2 * q) ∂μ := by
      have hNn_le_sup : ∫ ω, |N n ω| ^ (2 * q) ∂μ ≤
          ∫ ω, partialSups (fun k ω' ↦ |N k ω'|) n ω ^ (2 * q) ∂μ :=
        integral_mono hNn_2q_int hN_sup_int fun ω ↦
          pow_le_pow_left₀ (abs_nonneg _)
            (le_partialSups_of_le (fun k ω' ↦ |N k ω'|) le_rfl ω) (2 * q)
      have h1 := hNn_le_sup.trans (integral_partialSups_pow_two_mul_le_quadraticVariation hN_mg
        (.of_forall fun ω ↦ martingaleDiffPartialSum_zero D n ω) hq1 hN_inc_lp)
      have hN_ih := ih hN_mg fun j hj ↦ by
        have hcast : ((2 * q : ℕ) : ℝ≥0∞) = 2 * 2 ^ r := by dsimp only [q]; push_cast; ring
        have hfn : (fun ω ↦ N (j + 1) ω - N j ω) = D j := by ext ω; simp [N, hj]
        rw [hfn, ← hcast]; exact hD_2q j hj
      have h2 := mul_le_mul_of_nonneg_left hN_ih
        (MeasureTheory.discreteBdgConst_pos (2 * (q : ℝ))).le
      dsimp only [q] at h1; dsimp only [B, q]; linarith
    set η : ℝ := 1 / ((2 : ℝ) ^ (2 * q - 1) * B * (q : ℝ) ^ q)
    have hη_pos : 0 < η := by positivity
    have hNmax_le := integral_maxIncrementAbs_compensated_le hq1 hd_4q hD_2q
    have hpredN_final := integral_predictableQuadVariation_compensated_le hq1 hη_pos hd_4q hD_2q
    set IQ := ∫ ω, Q ω ^ (2 * q) ∂μ
    set IV := ∫ ω, V ω ^ (2 * q) ∂μ
    set IM := ∫ ω, Mmax ω ^ (4 * q) ∂μ
    have hIV_nn : 0 ≤ IV := integral_nonneg fun ω ↦ by
      rw [← Even.pow_abs (even_two_mul q)]; positivity
    have hIM_nn : 0 ≤ IM := integral_nonneg fun ω ↦
      pow_nonneg (maxIncrementAbs_nonneg S n ω) (4 * q)
    have hden_ne : ((2 : ℝ) ^ (2 * q - 1) * B * (q : ℝ) ^ q) ≠ 0 := by positivity
    have hcoeff_Q : (2 : ℝ) ^ (2 * q - 1) * (B * ((q : ℝ) ^ q * (η / 2))) = 1 / 2 := by
      dsimp only [η]; field_simp [hden_ne]
    have hcoeff_M : (2 : ℝ) ^ (2 * q - 1) * (B * ((q : ℝ) ^ q * (1 / (2 * η)))) =
        ((2 : ℝ) ^ (2 * q - 1)) ^ 2 * B ^ 2 * ((q : ℝ) ^ q) ^ 2 / 2 := by
      dsimp only [η]; field_simp [hden_ne]
    have hcombined : IQ ≤ (1 / 2) * IQ + (2 : ℝ) ^ (2 * q - 1) * (1 + B) * IV +
        ((2 : ℝ) ^ (2 * q - 1) * B +
          ((2 : ℝ) ^ (2 * q - 1)) ^ 2 * B ^ 2 * ((q : ℝ) ^ q) ^ 2 / 2) * IM := by
      have hN1 : ∫ ω, |N n ω| ^ (2 * q) ∂μ ≤
          B * ((q : ℝ) ^ q * ((η / 2) * IQ + (1 / (2 * η)) * IM)) + B * (IM + IV) :=
        hNn_bound.trans (add_le_add (mul_le_mul_of_nonneg_left hpredN_final hB_pos.le)
          (mul_le_mul_of_nonneg_left hNmax_le hB_pos.le))
      have hQ_step := hQ_le_NV.trans (mul_le_mul_of_nonneg_left
        (add_le_add_left hN1 IV) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * q - 1)))
      linear_combination hQ_step + hcoeff_Q * IQ + hcoeff_M * IM
    rw [discreteQuadRosenthalConst_succ, h4q_eq, h2q_eq]
    exact rosenthal_step_absorb hq1 hB_pos hIV_nn hIM_nn hcombined

/-- **Dyadic $p = 2^r$ maximal Burkholder–Rosenthal inequality**: for any real-valued martingale
$S$ on a finite measure space with $S_0 =_{\text{a.e.}} 0$ whose increments up to horizon $n$
belong to $L^{2 \cdot 2^r}(\mu)$,
\[
  \int_\Omega \Bigl(\sup_{k \le n} |S_k(\omega)|\Bigr)^{2 \cdot 2^r} \, d\mu(\omega)
  \le R_r \int_\Omega \langle S \rangle_n(\omega)^{2^r} \, d\mu(\omega)
    + R_r \int_\Omega (\max_{j < n} |S_{j+1}(\omega) - S_j(\omega)|)^{2 \cdot 2^r} \, d\mu(\omega).
\] -/
theorem integral_partialSups_dyadic_pow_le_rosenthal [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m} {S : ℕ → Ω → ℝ} (hS : MeasureTheory.Martingale S ℱ μ)
    (hS0 : S 0 =ᵐ[μ] 0) (r n : ℕ)
    (hd : ∀ j < n, MemLp (fun ω ↦ S (j + 1) ω - S j ω) (2 * 2 ^ r) μ) :
    ∫ ω, partialSups (fun k ω' ↦ |S k ω'|) n ω ^ (2 * 2 ^ r) ∂μ ≤
      discreteRosenthalConst r *
        ∫ ω, MeasureTheory.predictableQuadVariation S ℱ μ n ω ^ (2 ^ r) ∂μ +
      discreteRosenthalConst r *
        ∫ ω, maxIncrementAbs S n ω ^ (2 * 2 ^ r) ∂μ := by
  have hp1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
  have hbdg := integral_partialSups_pow_two_mul_le_quadraticVariation hS hS0 hp1
    (fun j hj ↦ by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hd j hj)
  have hqv := integral_quadraticVariation_dyadic_pow_le_rosenthal hS r n hd
  have hmul := mul_le_mul_of_nonneg_left hqv
    (MeasureTheory.discreteBdgConst_pos (2 * ((2 ^ r : ℕ) : ℝ))).le
  rw [discreteRosenthalConst_def]
  linarith

/-- **Martingale-difference partial-sum dyadic Burkholder–Rosenthal inequality** (in terms of
`martingaleDiffPartialSum`): for any martingale-difference sequence $d_0, \dots, d_{n-1}$ in
$L^{2 \cdot 2^r}(\mu)$ on a finite measure space, the stopped partial-sum martingale
$S_k = \sum_{j < \min(k, n)} d_j$ satisfies the dyadic Burkholder–Rosenthal bound with explicit
predictable quadratic variation $\sum_{j < n} \mathbb{E}_\mu[d_j^2 \mid \mathcal{F}_j]$ and
maximum jump $\max_{j < n} |d_j|$. -/
theorem integral_partialSups_martingaleDiffPartialSum_dyadic_pow_le [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m} {d : ℕ → Ω → ℝ} (r n : ℕ)
    (hd_sm : ∀ j < n, StronglyMeasurable[ℱ (j + 1)] (d j))
    (hd_lp : ∀ j < n, MemLp (d j) (2 * 2 ^ r) μ)
    (hd_ce : ∀ j < n, μ[d j | ℱ j] =ᵐ[μ] 0) :
    ∫ ω, partialSups (fun k ω' ↦ |martingaleDiffPartialSum d n k ω'|) n ω ^ (2 * 2 ^ r) ∂μ ≤
      discreteRosenthalConst r *
        ∫ ω, (∑ j ∈ Finset.range n, (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j]) ω) ^ (2 ^ r) ∂μ +
      discreteRosenthalConst r *
        ∫ ω, (((Finset.range n).sup fun j ↦ ‖d j ω‖₊ : ℝ≥0) : ℝ) ^ (2 * 2 ^ r) ∂μ := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ 2 * 2 ^ r := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (by norm_num) (Nat.two_pow_pos r))
  let S : ℕ → Ω → ℝ := martingaleDiffPartialSum d n
  have hS : MeasureTheory.Martingale S ℱ μ :=
    martingale_martingaleDiffPartialSum hd_sm (fun j hj ↦ (hd_lp j hj).integrable hp_ge1) hd_ce
  have hS_inc : ∀ j < n, MemLp (fun ω ↦ S (j + 1) ω - S j ω) (2 * 2 ^ r) μ := fun j hj ↦ by
    have hfn : (fun ω ↦ S (j + 1) ω - S j ω) = d j := by ext ω; simp [S, hj]
    exact hfn ▸ hd_lp j hj
  have hros := integral_partialSups_dyadic_pow_le_rosenthal hS
    (.of_forall fun ω ↦ martingaleDiffPartialSum_zero d n ω) r n hS_inc
  have hpred_eq : ∀ ω, MeasureTheory.predictableQuadVariation S ℱ μ n ω =
      ∑ j ∈ Finset.range n, (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j]) ω := fun ω ↦ by
    rw [MeasureTheory.predictableQuadVariation_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show (fun ω' ↦ ‖S (j + 1) ω' - S j ω'‖ ^ 2) = fun ω' ↦ d j ω' ^ 2 by
      ext ω'; simp [S, Finset.mem_range.mp hj, Real.norm_eq_abs, sq_abs]]
  have hmax_eq : ∀ ω, maxIncrementAbs S n ω =
      (((Finset.range n).sup fun j ↦ ‖d j ω‖₊ : ℝ≥0) : ℝ) := fun ω ↦ by
    rw [maxIncrementAbs_def]; congr 1
    exact Finset.sup_congr rfl fun j hj ↦ by simp [S, Finset.mem_range.mp hj]
  simpa only [S, hpred_eq, hmax_eq] using hros

/-- **Unstopped finite-horizon martingale-difference dyadic Burkholder–Rosenthal inequality**:
identical to `integral_partialSups_martingaleDiffPartialSum_dyadic_pow_le`, written directly for
$\sup_{k \le n} |\sum_{j < k} d_j(\omega)|$. -/
theorem integral_partialSups_sum_martingaleDiff_dyadic_pow_le_rosenthal [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m} {d : ℕ → Ω → ℝ} (r n : ℕ)
    (hd_sm : ∀ j < n, StronglyMeasurable[ℱ (j + 1)] (d j))
    (hd_lp : ∀ j < n, MemLp (d j) (2 * 2 ^ r) μ)
    (hd_ce : ∀ j < n, μ[d j | ℱ j] =ᵐ[μ] 0) :
    ∫ ω, partialSups (fun k ω' ↦ |∑ j ∈ Finset.range k, d j ω'|) n ω ^ (2 * 2 ^ r) ∂μ ≤
      discreteRosenthalConst r *
        ∫ ω, (∑ j ∈ Finset.range n, (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j]) ω) ^ (2 ^ r) ∂μ +
      discreteRosenthalConst r *
        ∫ ω, (((Finset.range n).sup fun j ↦ ‖d j ω‖₊ : ℝ≥0) : ℝ) ^ (2 * 2 ^ r) ∂μ := by
  have hsup_eq : ∀ ω,
      partialSups (fun k ω' ↦ |∑ j ∈ Finset.range k, d j ω'|) n ω =
        partialSups (fun k ω' ↦ |martingaleDiffPartialSum d n k ω'|) n ω := fun ω ↦ by
    simp only [partialSups_abs_eq_sup'_Iic]
    exact Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦ by
      rw [martingaleDiffPartialSum_of_le d (Finset.mem_Iic.mp hk) ω]
  simp_rw [hsup_eq]
  exact integral_partialSups_martingaleDiffPartialSum_dyadic_pow_le r n hd_sm hd_lp hd_ce

end MeasureSpace

end DyadicRosenthal

/-! ### Part 3: Concrete nontrivial non-vacuity witnesses on `Bool` -/

section Witnesses

/-- Non-vacuity witness for `integral_sum_condExp_pow_le` on the nontrivial fair-coin probability
space over `Bool`: at $n = 1$ and $p = 2$, the non-$\mathcal{F}_0$-measurable nonnegative random
variable $a_0(b) = \text{if } b \text{ then } 2 \text{ else } 1$ satisfies the predictable
telescoping inequality with strictly positive left- and right-hand sides. -/
theorem exists_nontrivial_integral_sum_condExp_pow_le :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (a : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ j < 1, 0 ≤ᵐ[μ] a j) ∧
      (∀ j < 1, MemLp (a j) 2 μ) ∧
      ¬ StronglyMeasurable[ℱ 0] (a 0) ∧
      0 < ∫ ω, (∑ j ∈ Finset.range 1, (μ[a j | ℱ j]) ω) ^ 2 ∂μ ∧
      ∫ ω, (∑ j ∈ Finset.range 1, (μ[a j | ℱ j]) ω) ^ 2 ∂μ ≤
        (2 : ℝ) ^ 2 * ∫ ω, (∑ j ∈ Finset.range 1, a j ω) ^ 2 ∂μ := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let a : ℕ → Bool → ℝ := fun _ b ↦ if b then 2 else 1
  have ha_nn : ∀ j < 1, 0 ≤ᵐ[μ] a j := fun _ _ ↦ .of_forall fun b ↦ by cases b <;> norm_num [a]
  have ha_lp : ∀ j < 1, MemLp (a j) 2 μ := fun _ _ ↦
    MemLp.of_bound (Measurable.of_discrete (f := a 0)).aestronglyMeasurable 2
      (.of_forall fun b ↦ by cases b <;> norm_num [a])
  refine ⟨μ, MeasureTheory.fairCoinFiltration, a, inferInstance, ha_nn, ha_lp, ?_, ?_,
    integral_sum_condExp_pow_le (by norm_num : 1 ≤ 2) ha_nn ha_lp⟩
  · intro hsm
    rw [MeasureTheory.fairCoinFiltration_zero] at hsm
    have hset : MeasurableSet[(⊥ : MeasurableSpace Bool)] ((a 0) ⁻¹' ({2} : Set ℝ)) :=
      hsm.measurable (measurableSet_singleton 2)
    have hpre : (a 0) ⁻¹' ({2} : Set ℝ) = {true} := by
      ext b; cases b <;> simp [a]
    rw [hpre, MeasurableSpace.measurableSet_bot_iff] at hset
    rcases hset with h_empty | h_univ
    · exact Set.singleton_ne_empty true h_empty
    · exact Bool.false_ne_true (Set.mem_singleton_iff.mp (h_univ.symm ▸ Set.mem_univ false))
  · have hce_bot : μ[a 0 | MeasureTheory.fairCoinFiltration 0] = fun _ ↦ (3 / 2 : ℝ) := by
      rw [MeasureTheory.fairCoinFiltration_zero, condExp_bot (a 0)]
      ext b
      simp only [μ, a, ProbabilityTheory.integral_bernoulliMeasure]
      norm_num
    simp only [Finset.range_one, Finset.sum_singleton, hce_bot]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    norm_num

/-- Non-vacuity witness for `integral_partialSups_dyadic_pow_le_rosenthal` on the nontrivial
fair-coin probability space over `Bool`: at horizon $n = 2$ and every dyadic level
$r \in \mathbb{N}$, `fairCoinWalk` is a zero-initial martingale whose maximal moment, predictable
quadratic variation moment, and maximum-increment moment are all strictly positive. -/
theorem exists_nontrivial_martingale_dyadic_rosenthal :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (S : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ MeasureTheory.Martingale S ℱ μ ∧ S 0 =ᵐ[μ] 0 ∧
      ∀ r : ℕ,
        0 < ∫ ω, partialSups (fun k ω' ↦ |S k ω'|) 2 ω ^ (2 * 2 ^ r) ∂μ ∧
        0 < ∫ ω, MeasureTheory.predictableQuadVariation S ℱ μ 2 ω ^ (2 ^ r) ∂μ ∧
        0 < ∫ ω, maxIncrementAbs S 2 ω ^ (2 * 2 ^ r) ∂μ ∧
        ∫ ω, partialSups (fun k ω' ↦ |S k ω'|) 2 ω ^ (2 * 2 ^ r) ∂μ ≤
          discreteRosenthalConst r *
            ∫ ω, MeasureTheory.predictableQuadVariation S ℱ μ 2 ω ^ (2 ^ r) ∂μ +
          discreteRosenthalConst r *
            ∫ ω, maxIncrementAbs S 2 ω ^ (2 * 2 ^ r) ∂μ := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨μ, MeasureTheory.fairCoinFiltration, MeasureTheory.fairCoinWalk, inferInstance,
    MeasureTheory.martingale_fairCoinWalk, .of_forall MeasureTheory.fairCoinWalk_zero,
    fun r ↦ ?_⟩
  have hsup_one : ∀ b : Bool,
      partialSups (fun k ω' ↦ |MeasureTheory.fairCoinWalk k ω'|) 2 b = 1 := fun b ↦ by
    rw [partialSups_abs_eq_sup'_Iic]
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by
      cases k with
      | zero => simp [MeasureTheory.fairCoinWalk_zero]
      | succ k => cases b <;> simp [MeasureTheory.fairCoinWalk_succ]) ?_
    have h1 : |MeasureTheory.fairCoinWalk 1 b| ≤
        (Finset.Iic 2).sup' Finset.nonempty_Iic fun k ↦ |MeasureTheory.fairCoinWalk k b| :=
      Finset.le_sup' (fun k ↦ |MeasureTheory.fairCoinWalk k b|) (by decide : (1 : ℕ) ∈ Finset.Iic 2)
    cases b <;> simpa [MeasureTheory.fairCoinWalk_succ] using h1
  have hpred_one : ∀ b : Bool, MeasureTheory.predictableQuadVariation
      MeasureTheory.fairCoinWalk MeasureTheory.fairCoinFiltration μ 2 b = 1 := fun b ↦ by
    rw [MeasureTheory.predictableQuadVariation_def, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (fun ω' ↦ ‖MeasureTheory.fairCoinWalk 1 ω' - MeasureTheory.fairCoinWalk 0 ω'‖ ^ 2) =
        fun _ ↦ (1 : ℝ) := by
      ext x; cases x <;> simp [MeasureTheory.fairCoinWalk_zero, MeasureTheory.fairCoinWalk_succ]
    have h1 : (fun ω' ↦ ‖MeasureTheory.fairCoinWalk 2 ω' - MeasureTheory.fairCoinWalk 1 ω'‖ ^ 2) =
        (0 : Bool → ℝ) := by
      ext x; cases x <;> simp [MeasureTheory.fairCoinWalk_succ]
    rw [h0, h1, MeasureTheory.fairCoinFiltration_zero, condExp_bot, condExp_zero]
    simp [μ]
  have hmax_one : ∀ b : Bool, maxIncrementAbs MeasureTheory.fairCoinWalk 2 b = 1 := fun b ↦ by
    cases b <;>
      simp [maxIncrementAbs_succ, maxIncrementAbs_zero, MeasureTheory.fairCoinWalk_zero,
        MeasureTheory.fairCoinWalk_succ]
  have hd_lp : ∀ j < 2, MemLp
      (fun ω ↦ MeasureTheory.fairCoinWalk (j + 1) ω - MeasureTheory.fairCoinWalk j ω)
      (2 * 2 ^ r) μ := fun j _ ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 2 (.of_forall fun b ↦ by
      cases j <;> cases b <;>
        simp [MeasureTheory.fairCoinWalk_zero, MeasureTheory.fairCoinWalk_succ])
  refine ⟨?_, ?_, ?_, integral_partialSups_dyadic_pow_le_rosenthal
    MeasureTheory.martingale_fairCoinWalk (.of_forall MeasureTheory.fairCoinWalk_zero) r 2 hd_lp⟩
  · simp_rw [hsup_one, one_pow]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num
  · simp_rw [hpred_one, one_pow]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num
  · simp_rw [hmax_one, one_pow]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num

end Witnesses

end ProbabilityTheory.DiscreteHeat
