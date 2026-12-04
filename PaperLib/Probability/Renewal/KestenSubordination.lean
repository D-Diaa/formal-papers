module

public import PaperLib.Probability.Renewal.DiscreteKernel

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Kesten Power-Law Convolutions, Geometric Domination, and Shifted-Geometric Subordination

This module formalizes shifted power-law weights (`ProbabilityTheory.shiftedPowerWeight`),
discrete Cauchy sequence convolutions (`ProbabilityTheory.natSeqConv`), iterated convolution powers
(`ProbabilityTheory.natSeqConvPow`), compound subordinated sequences
(`ProbabilityTheory.compoundSubordSeq`), Kesten's subexponential power-law convolution asymptotics
and uniform geometric domination bound, and tail asymptotics under shifted-geometric subordination.

## Main declarations

- `ProbabilityTheory.shiftedPowerWeight`, `ProbabilityTheory.shiftedPowerWeight_pos`,
  `ProbabilityTheory.isEquivalent_shiftedPowerWeight`: shifted power-law comparison weight
  $b_\alpha(t) = (t + 1)^{-\alpha}$, strict positivity, and asymptotic equivalence
  $b_\alpha(t) \sim t^{-\alpha}$ as $t \to \infty$.
- `ProbabilityTheory.isProbWeightSeq_iff_tsum_eq_one`,
  `ProbabilityTheory.isProbWeightSeq_shiftedGeometricSeq`,
  `ProbabilityTheory.isProbWeightSeq_ite_eq`, `ProbabilityTheory.not_isProbWeightSeq_zero`,
  `ProbabilityTheory.not_isProbWeightSeq_const_one`: direct series-sum characterization and
  shifted-geometric, Dirac, and counterexample witnesses for `ProbabilityTheory.IsProbWeightSeq`.
- `ProbabilityTheory.natSeqConv`, `ProbabilityTheory.natSeqConvPow`,
  `ProbabilityTheory.compoundSubordSeq`, `ProbabilityTheory.natSeqConvPow_eq_discreteRenewalConv`:
  discrete Cauchy convolution, $n$-fold convolution power, compound subordination, closure of
  `ProbabilityTheory.IsProbWeightSeq`, and agreement with
  `ProbabilityTheory.discreteRenewalConv` when $q(0) = 0$.
- `ProbabilityTheory.IsProbWeightSeq.tendsto_natSeqConv_div_shiftedPowerWeight`,
  `ProbabilityTheory.IsProbWeightSeq.tendsto_natSeqConvPow_div_shiftedPowerWeight`,
  `ProbabilityTheory.IsProbWeightSeq.isEquivalent_natSeqConvPow`: power-law tail additivity
  under discrete convolution and $n$-fold convolution power asymptotics.
- `ProbabilityTheory.IsProbWeightSeq.exists_natSeqConvPow_le_shiftedPowerWeight`: Kesten's
  uniform geometric domination bound $q^{\star n}(t) \le C_0 (1 + \delta)^n b_\alpha(t)$.
- `ProbabilityTheory.IsProbWeightSeq.tendsto_compoundSubordSeq_shiftedGeometricSeq_div`,
  `ProbabilityTheory.IsProbWeightSeq.isEquivalent_compoundSubordSeq_shiftedGeometricSeq`:
  shifted-geometric compound subordination tail asymptotics via Kesten domination and Tannery's
  dominated convergence theorem.
-/

public section

open Filter
open scoped Asymptotics BigOperators Topology

namespace ProbabilityTheory

/-! ### Shifted power-law weight, countable probability sequences, and discrete convolutions -/

/-- The shifted power-law comparison weight $b_\alpha(t) = (t + 1)^{-\alpha}$ on $\mathbb{N}$ for
real exponent $\alpha \in \mathbb{R}$. -/
noncomputable def shiftedPowerWeight (α : ℝ) (t : ℕ) : ℝ := ((t : ℝ) + 1) ^ (-α)

/-- Pointwise evaluation of `ProbabilityTheory.shiftedPowerWeight`. -/
@[simp, grind =] lemma shiftedPowerWeight_apply (α : ℝ) (t : ℕ) :
    shiftedPowerWeight α t = ((t : ℝ) + 1) ^ (-α) := (rfl)

/-- The shifted power-law comparison weight $b_\alpha(t) = (t + 1)^{-\alpha}$ is strictly positive
for all $\alpha \in \mathbb{R}$ and $t \in \mathbb{N}$. -/
theorem shiftedPowerWeight_pos (α : ℝ) (t : ℕ) : 0 < shiftedPowerWeight α t := by
  rw [shiftedPowerWeight_apply]; exact Real.rpow_pos_of_pos (by positivity) (-α)

/-- Nonnegativity of `ProbabilityTheory.shiftedPowerWeight`. -/
lemma shiftedPowerWeight_nonneg (α : ℝ) (t : ℕ) : 0 ≤ shiftedPowerWeight α t :=
  (shiftedPowerWeight_pos α t).le

/-- Nonvanishing of `ProbabilityTheory.shiftedPowerWeight`. -/
lemma shiftedPowerWeight_ne_zero (α : ℝ) (t : ℕ) : shiftedPowerWeight α t ≠ 0 :=
  (shiftedPowerWeight_pos α t).ne'

/-- Characterization of `ProbabilityTheory.IsProbWeightSeq` directly by pointwise nonnegativity,
summability, and unit series sum. -/
theorem isProbWeightSeq_iff_tsum_eq_one {q : ℕ → ℝ} :
    IsProbWeightSeq q ↔ (∀ n, 0 ≤ q n) ∧ Summable q ∧ ∑' n, q n = 1 := by
  rw [isProbWeightSeq_iff, isSubProbWeightSeq_iff]
  exact ⟨fun ⟨⟨hnn, hs, _⟩, ht⟩ ↦ ⟨hnn, hs, ht⟩,
    fun ⟨hnn, hs, ht⟩ ↦ ⟨⟨hnn, hs, ht.le⟩, ht⟩⟩

/-- Every probability weight sequence is nonnegative at every $n \in \mathbb{N}$. -/
lemma IsProbWeightSeq.nonneg {q : ℕ → ℝ} (hq : IsProbWeightSeq q) (n : ℕ) : 0 ≤ q n :=
  hq.isSubProbWeightSeq.nonneg n

/-- Every probability weight sequence is summable. -/
lemma IsProbWeightSeq.summable {q : ℕ → ℝ} (hq : IsProbWeightSeq q) : Summable q :=
  hq.isSubProbWeightSeq.summable

/-- Every entry of a probability weight sequence is at most $1$. -/
lemma IsProbWeightSeq.le_one {q : ℕ → ℝ} (hq : IsProbWeightSeq q) (n : ℕ) : q n ≤ 1 :=
  hq.isSubProbWeightSeq.le_one n

/-- For $p \in (0, 1)$, the shifted geometric sequence $g_p$ is a probability weight sequence on
$\mathbb{N}$. -/
theorem isProbWeightSeq_shiftedGeometricSeq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsProbWeightSeq (shiftedGeometricSeq p) :=
  (isProperDiscreteRenewalKernel_shiftedGeometricSeq hp).isProbWeightSeq

/-- The zero sequence on $\mathbb{N}$ is not a probability weight sequence. -/
theorem not_isProbWeightSeq_zero : ¬ IsProbWeightSeq 0 := by
  rw [isProbWeightSeq_iff_tsum_eq_one]; simp

/-- The constant-one sequence on $\mathbb{N}$ is not a probability weight sequence. -/
theorem not_isProbWeightSeq_const_one : ¬ IsProbWeightSeq (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [isProbWeightSeq_iff_tsum_eq_one]; norm_num

/-- Every Dirac indicator sequence $n \mapsto \mathbf{1}_{\{n = m\}}$ is a probability weight
sequence on $\mathbb{N}$. -/
theorem isProbWeightSeq_ite_eq (m : ℕ) :
    IsProbWeightSeq (fun n : ℕ ↦ if n = m then (1 : ℝ) else 0) := by
  have hhas : HasSum (fun n : ℕ ↦ if n = m then (1 : ℝ) else 0) 1 := by
    simpa using hasSum_ite_eq m (1 : ℝ)
  exact isProbWeightSeq_iff_tsum_eq_one.mpr
    ⟨fun n ↦ by split_ifs <;> norm_num, hhas.summable, hhas.tsum_eq⟩

/-- Discrete Cauchy convolution $(q_1 \star q_2)(t) = \sum_{j=0}^t q_1(j)\,q_2(t - j)$ of two
sequences $q_1, q_2 : \mathbb{N} \to \mathbb{R}$. -/
def natSeqConv (q₁ q₂ : ℕ → ℝ) (t : ℕ) : ℝ := ∑ j ∈ Finset.range (t + 1), q₁ j * q₂ (t - j)

/-- Pointwise evaluation of `ProbabilityTheory.natSeqConv`. -/
@[simp, grind =] lemma natSeqConv_apply (q₁ q₂ : ℕ → ℝ) (t : ℕ) :
    natSeqConv q₁ q₂ t = ∑ j ∈ Finset.range (t + 1), q₁ j * q₂ (t - j) := (rfl)

/-- Pointwise commutativity $(q_1 \star q_2)(t) = (q_2 \star q_1)(t)$ of discrete Cauchy
convolution. -/
lemma natSeqConv_comm_apply (q₁ q₂ : ℕ → ℝ) (t : ℕ) :
    natSeqConv q₁ q₂ t = natSeqConv q₂ q₁ t := by
  rw [natSeqConv_apply, natSeqConv_apply, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_comm]

/-- Commutativity $q_1 \star q_2 = q_2 \star q_1$ of discrete Cauchy sequence convolution on
$\mathbb{N}$. -/
theorem natSeqConv_comm (q₁ q₂ : ℕ → ℝ) : natSeqConv q₁ q₂ = natSeqConv q₂ q₁ :=
  funext (natSeqConv_comm_apply q₁ q₂)

/-- Pointwise nonnegativity is preserved by `ProbabilityTheory.natSeqConv`. -/
theorem natSeqConv_nonneg {q₁ q₂ : ℕ → ℝ} (hq₁ : ∀ n, 0 ≤ q₁ n) (hq₂ : ∀ n, 0 ≤ q₂ n)
    (t : ℕ) : 0 ≤ natSeqConv q₁ q₂ t := by
  rw [natSeqConv_apply]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq₁ j) (hq₂ (t - j))

/-- Cauchy product `HasSum` identity for `ProbabilityTheory.natSeqConv` of two summable real
sequences. -/
theorem hasSum_natSeqConv {q₁ q₂ : ℕ → ℝ} (hq₁ : Summable q₁) (hq₂ : Summable q₂) :
    HasSum (natSeqConv q₁ q₂) ((∑' n, q₁ n) * ∑' n, q₂ n) :=
  hasSum_sum_range_mul_of_summable_norm hq₁.norm hq₂.norm

/-- The discrete Cauchy convolution of two summable real sequences is summable. -/
theorem summable_natSeqConv {q₁ q₂ : ℕ → ℝ} (hq₁ : Summable q₁) (hq₂ : Summable q₂) :
    Summable (natSeqConv q₁ q₂) := (hasSum_natSeqConv hq₁ hq₂).summable

/-- Total mass multiplication identity
$\sum_{t=0}^\infty (q_1 \star q_2)(t) = (\sum_{n=0}^\infty q_1(n))(\sum_{n=0}^\infty q_2(n))$ for
summable real sequences. -/
theorem tsum_natSeqConv {q₁ q₂ : ℕ → ℝ} (hq₁ : Summable q₁) (hq₂ : Summable q₂) :
    ∑' t, natSeqConv q₁ q₂ t = (∑' n, q₁ n) * ∑' n, q₂ n := (hasSum_natSeqConv hq₁ hq₂).tsum_eq

/-- Probability weight sequences are closed under discrete Cauchy convolution. -/
theorem IsProbWeightSeq.natSeqConv {q₁ q₂ : ℕ → ℝ} (hq₁ : IsProbWeightSeq q₁)
    (hq₂ : IsProbWeightSeq q₂) :
    IsProbWeightSeq (ProbabilityTheory.natSeqConv q₁ q₂) :=
  isProbWeightSeq_iff_tsum_eq_one.mpr
    ⟨natSeqConv_nonneg hq₁.nonneg hq₂.nonneg, summable_natSeqConv hq₁.summable hq₂.summable, by
      rw [tsum_natSeqConv hq₁.summable hq₂.summable, hq₁.tsum_eq_one, hq₂.tsum_eq_one, mul_one]⟩

/-- The $n$-fold discrete convolution power $q^{\star n} : \mathbb{N} \to \mathbb{R}$, defined
recursively by $q^{\star 0}(t) = \mathbf{1}_{\{t = 0\}}$ and
$q^{\star(n+1)} = q^{\star n} \star q$. -/
def natSeqConvPow (q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, t => if t = 0 then 1 else 0
  | n + 1, t => natSeqConv (natSeqConvPow q n) q t

/-- Base case $q^{\star 0}(t) = \mathbf{1}_{\{t = 0\}}$ of `ProbabilityTheory.natSeqConvPow`. -/
@[simp, grind =] lemma natSeqConvPow_zero (q : ℕ → ℝ) (t : ℕ) :
    natSeqConvPow q 0 t = if t = 0 then 1 else 0 := (rfl)

/-- Recursive step $q^{\star(n+1)}(t) = (q^{\star n} \star q)(t)$ of
`ProbabilityTheory.natSeqConvPow`. -/
@[simp, grind =] lemma natSeqConvPow_succ (q : ℕ → ℝ) (n t : ℕ) :
    natSeqConvPow q (n + 1) t = natSeqConv (natSeqConvPow q n) q t := (rfl)

/-- First convolution power identity $q^{\star 1}(t) = q(t)$. -/
theorem natSeqConvPow_one (q : ℕ → ℝ) (t : ℕ) : natSeqConvPow q 1 t = q t := by
  rw [natSeqConvPow_succ, natSeqConv_apply, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0; simp [hj0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ t)) h0

/-- Pointwise nonnegativity of all convolution powers $q^{\star n}(t)$ for $q \ge 0$. -/
theorem natSeqConvPow_nonneg {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n) (n t : ℕ) :
    0 ≤ natSeqConvPow q n t := by
  induction n generalizing t with
  | zero => rw [natSeqConvPow_zero]; split_ifs <;> norm_num
  | succ n ih => exact natSeqConv_nonneg ih hq t

/-- If $q$ is a countable probability mass sequence on $\mathbb{N}$, then every convolution power
$q^{\star n}$ is also a countable probability mass sequence on $\mathbb{N}$. -/
theorem IsProbWeightSeq.natSeqConvPow {q : ℕ → ℝ} (hq : IsProbWeightSeq q) (n : ℕ) :
    IsProbWeightSeq (ProbabilityTheory.natSeqConvPow q n) := by
  induction n with
  | zero => exact isProbWeightSeq_ite_eq 0
  | succ n ih => exact ih.natSeqConv hq

/-- When $q(0) = 0$, the $n$-fold discrete convolution power $q^{\star n}(t)$ agrees with the
discrete renewal convolution $q^{*n}(t)$ (`ProbabilityTheory.discreteRenewalConv`). -/
theorem natSeqConvPow_eq_discreteRenewalConv {q : ℕ → ℝ} (hq0 : q 0 = 0) (n t : ℕ) :
    natSeqConvPow q n t = discreteRenewalConv q n t := by
  induction n generalizing t with
  | zero => rw [natSeqConvPow_zero, discreteRenewalConv_zero]
  | succ n ih =>
    rw [natSeqConvPow_succ, natSeqConv_comm_apply, natSeqConv_apply, discreteRenewalConv_succ]
    have hsub : Finset.Icc 1 t ⊆ Finset.range (t + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [ih (t - j)]
    · intro j hj hnot
      have hj0 : j = 0 := by
        simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc, not_and] at hnot; omega
      subst hj0; simp [hq0]

/-- The compound subordinated sequence $(g \circ q)(t) = \sum_{n=0}^\infty g(n)\,q^{\star n}(t)$
of a compounding sequence $g : \mathbb{N} \to \mathbb{R}$ and step sequence
$q : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def compoundSubordSeq (g q : ℕ → ℝ) (t : ℕ) : ℝ := ∑' n : ℕ, g n * natSeqConvPow q n t

/-- Pointwise evaluation of `ProbabilityTheory.compoundSubordSeq`. -/
@[simp, grind =] lemma compoundSubordSeq_apply (g q : ℕ → ℝ) (t : ℕ) :
    compoundSubordSeq g q t = ∑' n : ℕ, g n * natSeqConvPow q n t := (rfl)

/-- Pointwise nonnegativity of the compound subordinated sequence $g \circ q$ when $g \ge 0$ and
$q \ge 0$. -/
theorem compoundSubordSeq_nonneg {g q : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (hq : ∀ n, 0 ≤ q n) (t : ℕ) :
    0 ≤ compoundSubordSeq g q t :=
  tsum_nonneg fun n ↦ mul_nonneg (hg n) (natSeqConvPow_nonneg hq n t)

/-- Countable probability mass sequences are closed under compound subordination $g \circ q$. -/
theorem IsProbWeightSeq.compoundSubordSeq {g q : ℕ → ℝ} (hg : IsProbWeightSeq g)
    (hq : IsProbWeightSeq q) :
    IsProbWeightSeq (ProbabilityTheory.compoundSubordSeq g q) := by
  have hF_nn : ∀ x : ℕ × ℕ, 0 ≤ g x.1 * ProbabilityTheory.natSeqConvPow q x.1 x.2 :=
    fun x ↦ mul_nonneg (hg.nonneg x.1) ((hq.natSeqConvPow x.1).nonneg x.2)
  have hrow (n : ℕ) : Summable fun t ↦ g n * ProbabilityTheory.natSeqConvPow q n t :=
    (hq.natSeqConvPow n).summable.mul_left (g n)
  have hrow_tsum (n : ℕ) : (∑' t, g n * ProbabilityTheory.natSeqConvPow q n t) = g n := by
    rw [tsum_mul_left, (hq.natSeqConvPow n).tsum_eq_one, mul_one]
  have hF_sum : Summable fun x : ℕ × ℕ ↦ g x.1 * ProbabilityTheory.natSeqConvPow q x.1 x.2 :=
    (summable_prod_of_nonneg hF_nn).mpr ⟨hrow, by simpa only [hrow_tsum] using hg.summable⟩
  have hswap := (summable_prod_of_nonneg fun x : ℕ × ℕ ↦ hF_nn (x.2, x.1)).mp hF_sum.prod_symm
  refine isProbWeightSeq_iff_tsum_eq_one.mpr ⟨compoundSubordSeq_nonneg hg.nonneg hq.nonneg,
    by simpa only [← compoundSubordSeq_apply] using hswap.2, ?_⟩
  simp_rw [compoundSubordSeq_apply]
  rw [Summable.tsum_comm' hF_sum hrow hswap.1]; simpa only [hrow_tsum] using hg.tsum_eq_one

/-! ### Kesten power-law convolution asymptotics, geometric domination, and subordination -/

private lemma tendsto_inv_natCast_add (c : ℝ) :
    Tendsto (fun t : ℕ ↦ ((t : ℝ) + c)⁻¹) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    (tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop)

private lemma tendsto_shiftedPowerWeight_div_rpow (α : ℝ) :
    Tendsto (fun t : ℕ ↦ shiftedPowerWeight α t / (t : ℝ) ^ (-α)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_natCast_add 0
  have h1 : Tendsto (fun t : ℕ ↦ (1 : ℝ) + (t : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hrpow : Tendsto (fun t : ℕ ↦ ((1 : ℝ) + (t : ℝ)⁻¹) ^ (-α)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp h1
  refine hrpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  rw [shiftedPowerWeight_apply, ← Real.div_rpow (by positivity) ht_pos.le (-α)]
  congr 1; have := ht_pos.ne'; field_simp

/-- For every $\alpha \in \mathbb{R}$, the shifted power-law weight
$b_\alpha(t) = (t + 1)^{-\alpha}$ is asymptotically equivalent to $t^{-\alpha}$ as $t \to \infty$
in $\mathbb{N}$. -/
theorem isEquivalent_shiftedPowerWeight (α : ℝ) :
    shiftedPowerWeight α ~[Filter.atTop] fun t : ℕ ↦ (t : ℝ) ^ (-α) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_shiftedPowerWeight_div_rpow α)

/-- For any nonzero constant $K \ne 0$ and exponent $\alpha \in \mathbb{R}$, asymptotic equivalence
$f(t) \sim K\,t^{-\alpha}$ as $t \to \infty$ in $\mathbb{N}$ is equivalent to
$\lim_{t \to \infty} f(t) / b_\alpha(t) = K$. -/
theorem isEquivalent_rpow_iff_tendsto_div_shiftedPowerWeight {f : ℕ → ℝ} {α K : ℝ} (hK : K ≠ 0) :
    (f ~[Filter.atTop] fun t : ℕ ↦ K * (t : ℝ) ^ (-α)) ↔
      Tendsto (fun t ↦ f t / shiftedPowerWeight α t) atTop (𝓝 K) := by
  have hKb_eq :
      (fun t : ℕ ↦ K * shiftedPowerWeight α t) ~[Filter.atTop] fun t : ℕ ↦ K * (t : ℝ) ^ (-α) :=
    Asymptotics.IsEquivalent.refl.mul (isEquivalent_shiftedPowerWeight α)
  have hKb_nz : ∀ᶠ t : ℕ in atTop, K * shiftedPowerWeight α t ≠ 0 :=
    Eventually.of_forall fun t ↦ mul_ne_zero hK (shiftedPowerWeight_ne_zero α t)
  constructor
  · intro hf
    have hmul := ((Asymptotics.isEquivalent_iff_tendsto_one hKb_nz).mp
      (hf.trans hKb_eq.symm)).const_mul K
    rw [mul_one] at hmul
    refine hmul.congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.div_apply]; field_simp [hK, shiftedPowerWeight_ne_zero α t]
  · intro ht
    have hdiv := ht.div_const K; rw [div_self hK] at hdiv
    have h1 : Tendsto (fun t ↦ f t / (K * shiftedPowerWeight α t)) atTop (𝓝 1) :=
      hdiv.congr' (Eventually.of_forall fun t ↦ by
        dsimp only; rw [div_div, mul_comm (shiftedPowerWeight α t) K])
    exact (Asymptotics.isEquivalent_of_tendsto_one h1).trans hKb_eq

private lemma isEquivalent_rpow_sub_one_iff_tendsto_div {f : ℕ → ℝ} {lam K : ℝ} (hK : K ≠ 0) :
    (f ~[Filter.atTop] fun t : ℕ ↦ K * (t : ℝ) ^ (-lam - 1)) ↔
      Tendsto (fun t ↦ f t / shiftedPowerWeight (lam + 1) t) atTop (𝓝 K) := by
  have hexp : -(lam + 1) = -lam - 1 := by ring
  simpa only [hexp] using
    isEquivalent_rpow_iff_tendsto_div_shiftedPowerWeight (f := f) (α := lam + 1) hK

/-- If $q$ is a countable probability mass sequence and
$\lim_{t \to \infty} q(t) / b_\alpha(t) = C$, then $C \ge 0$. -/
theorem IsProbWeightSeq.nonneg_of_tendsto_div_shiftedPowerWeight {q : ℕ → ℝ}
    (hq : IsProbWeightSeq q) {α C : ℝ}
    (ht : Tendsto (fun t ↦ q t / shiftedPowerWeight α t) atTop (𝓝 C)) : 0 ≤ C :=
  ge_of_tendsto' ht fun t ↦ div_nonneg (hq.nonneg t) (shiftedPowerWeight_nonneg α t)

private lemma shiftedPowerWeight_antitone {α : ℝ} (hα : 0 ≤ α) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    shiftedPowerWeight α m₂ ≤ shiftedPowerWeight α m₁ := by
  rw [shiftedPowerWeight_apply, shiftedPowerWeight_apply]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hm 1) (neg_nonpos.mpr hα)

private lemma shiftedPowerWeight_le_two_rpow_mul {α : ℝ} (hα : 0 ≤ α) {m t : ℕ}
    (htm : t ≤ 2 * m) : shiftedPowerWeight α m ≤ (2 : ℝ) ^ α * shiftedPowerWeight α t := by
  rw [shiftedPowerWeight_apply, shiftedPowerWeight_apply]
  have htm_real : (t : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast htm
  calc
    ((m : ℝ) + 1) ^ (-α) ≤ (((t : ℝ) + 1) / 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hα)
    _ = ((t : ℝ) + 1) ^ (-α) / (2 : ℝ) ^ (-α) := Real.div_rpow (by positivity) zero_le_two (-α)
    _ = (2 : ℝ) ^ α * ((t : ℝ) + 1) ^ (-α) := by
      rw [Real.rpow_neg zero_le_two α, div_inv_eq_mul, mul_comm]

private lemma tendsto_shiftedPowerWeight_sub_div (α : ℝ) (k : ℕ) :
    Tendsto (fun t : ℕ ↦ shiftedPowerWeight α (t - k) / shiftedPowerWeight α t) atTop (𝓝 1) := by
  have hbase : Tendsto (fun t : ℕ ↦ (1 : ℝ) - (k : ℝ) * ((t : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_inv_natCast_add 1).const_mul (k : ℝ))
  have hrpow : Tendsto (fun t : ℕ ↦ ((1 : ℝ) - (k : ℝ) * ((t : ℝ) + 1)⁻¹) ^ (-α)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp hbase
  refine hrpow.congr' ?_
  filter_upwards [eventually_ge_atTop k] with t htk
  have ht1_ne : (t : ℝ) + 1 ≠ 0 := by positivity
  rw [shiftedPowerWeight_apply, shiftedPowerWeight_apply,
    ← Real.div_rpow (by positivity) (by positivity) (-α)]
  congr 1; rw [Nat.cast_sub htk]; field_simp; ring

private lemma exists_pos_le_mul_shiftedPowerWeight {q : ℕ → ℝ} {α C : ℝ}
    (ht : Tendsto (fun t ↦ q t / shiftedPowerWeight α t) atTop (𝓝 C)) :
    ∃ M > 0, ∀ t : ℕ, q t ≤ M * shiftedPowerWeight α t := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
  let B : ℝ := ∑ s ∈ Finset.range N₀, |q s / shiftedPowerWeight α s|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun s _ ↦ abs_nonneg _
  refine ⟨max (|C| + 1) (B + 1), by positivity, fun t ↦ ?_⟩
  rw [← div_le_iff₀ (shiftedPowerWeight_pos α t)]
  by_cases htN : N₀ ≤ t
  · have hdist := hN₀ t htN; rw [Real.dist_eq] at hdist
    exact (show q t / shiftedPowerWeight α t < |C| + 1 by
      linarith [abs_lt.mp hdist, le_abs_self C]).le.trans (le_max_left _ _)
  · have hmem : t ∈ Finset.range N₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge htN)
    have hleB : |q t / shiftedPowerWeight α t| ≤ B :=
      Finset.single_le_sum (f := fun s ↦ |q s / shiftedPowerWeight α s|)
        (fun _ _ ↦ abs_nonneg _) hmem
    exact ((le_abs_self _).trans (hleB.trans (by linarith))).trans (le_max_right _ _)

private lemma sum_le_one_sub_sum_of_disjoint {q : ℕ → ℝ} (hq : IsProbWeightSeq q)
    {r s : Finset ℕ} (hdisj : Disjoint r s) :
    ∑ j ∈ s, q j ≤ 1 - ∑ j ∈ r, q j := by
  have hle := hq.summable.sum_le_tsum (r ∪ s) fun j _ ↦ hq.nonneg j
  rw [Finset.sum_union hdisj, hq.tsum_eq_one] at hle; linarith

private lemma sum_sub_le_one_sub_sum_of_disjoint {q : ℕ → ℝ} (hq : IsProbWeightSeq q) (t : ℕ)
    {r s : Finset ℕ} (hst : ∀ j ∈ s, j ≤ t) (hdisj : ∀ j ∈ s, t - j ∉ r) :
    ∑ j ∈ s, q (t - j) ≤ 1 - ∑ k ∈ r, q k := by
  have hinj : ∀ j₁ ∈ s, ∀ j₂ ∈ s, t - j₁ = t - j₂ → j₁ = j₂ := fun j₁ h₁ j₂ h₂ _ ↦ by
    have := hst j₁ h₁; have := hst j₂ h₂; omega
  rw [← Finset.sum_image hinj]
  refine sum_le_one_sub_sum_of_disjoint hq (Finset.disjoint_right.mpr fun k hk ↦ ?_)
  rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact hdisj j hj

private lemma one_sub_sum_range_nonneg {q : ℕ → ℝ} (hq : IsProbWeightSeq q) (L : ℕ) :
    0 ≤ 1 - ∑ j ∈ Finset.range (L + 1), q j := by
  simpa using sum_le_one_sub_sum_of_disjoint hq (r := Finset.range (L + 1)) (s := ∅)
    (Finset.disjoint_empty_right _)

private lemma tendsto_one_sub_sum_range {q : ℕ → ℝ} (hq : IsProbWeightSeq q) :
    Tendsto (fun L : ℕ ↦ 1 - ∑ j ∈ Finset.range (L + 1), q j) atTop (𝓝 0) := by
  have h := (hq.tsum_eq_one ▸ hq.summable.hasSum).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

private lemma tendsto_sum_range_shifted_div (q₁ q₂ : ℕ → ℝ) {α C₂ : ℝ}
    (ht₂ : Tendsto (fun t ↦ q₂ t / shiftedPowerWeight α t) atTop (𝓝 C₂)) (L : ℕ) :
    Tendsto (fun t ↦ ∑ j ∈ Finset.range (L + 1), q₁ j * (q₂ (t - j) / shiftedPowerWeight α t))
      atTop (𝓝 ((∑ j ∈ Finset.range (L + 1), q₁ j) * C₂)) := by
  rw [Finset.sum_mul]
  refine tendsto_finsetSum _ fun j _ ↦ Tendsto.const_mul (q₁ j) ?_
  have hsub : Tendsto (fun t : ℕ ↦ t - j) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + j, fun t ht ↦ by omega⟩
  have hmul := (ht₂.comp hsub).mul (tendsto_shiftedPowerWeight_sub_div α j)
  rw [mul_one] at hmul
  refine hmul.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]; have hne := shiftedPowerWeight_ne_zero α (t - j); field_simp

private lemma middle_sum_natSeqConv_le {q₁ q₂ : ℕ → ℝ}
    (hq₁ : IsProbWeightSeq q₁) (hq₂ : IsProbWeightSeq q₂)
    {α M : ℝ} (hα : 0 < α) (hM_pos : 0 < M)
    (hq₁_le : ∀ t, q₁ t ≤ M * shiftedPowerWeight α t)
    (hq₂_le : ∀ t, q₂ t ≤ M * shiftedPowerWeight α t) (L t : ℕ) :
    (∑ j ∈ Finset.Ioo L (t - L), q₁ j * q₂ (t - j)) / shiftedPowerWeight α t ≤
      M * (2 : ℝ) ^ α *
        ((1 - ∑ j ∈ Finset.range (L + 1), q₁ j) + (1 - ∑ k ∈ Finset.range (L + 1), q₂ k)) := by
  have hbt_pos : 0 < shiftedPowerWeight α t := shiftedPowerWeight_pos α t
  rw [div_le_iff₀ hbt_pos]
  have hpt : ∀ j ∈ Finset.Ioo L (t - L),
      q₁ j * q₂ (t - j) ≤
        M * (2 : ℝ) ^ α * shiftedPowerWeight α t * (q₁ j + q₂ (t - j)) := fun j hj ↦ by
    have hjt : j ≤ t := by simp only [Finset.mem_Ioo] at hj; omega
    have hc_nn : 0 ≤ M * (2 : ℝ) ^ α * shiftedPowerWeight α t := by positivity
    by_cases h2j : 2 * j ≤ t
    · have hb := shiftedPowerWeight_le_two_rpow_mul hα.le (show t ≤ 2 * (t - j) by omega)
      have hbd := mul_le_mul_of_nonneg_left
        ((hq₂_le (t - j)).trans (mul_le_mul_of_nonneg_left hb hM_pos.le)) (hq₁.nonneg j)
      have := hq₂.nonneg (t - j); nlinarith
    · have hb := shiftedPowerWeight_le_two_rpow_mul hα.le (show t ≤ 2 * j by omega)
      have hbd := mul_le_mul_of_nonneg_right
        ((hq₁_le j).trans (mul_le_mul_of_nonneg_left hb hM_pos.le)) (hq₂.nonneg (t - j))
      have := hq₁.nonneg j; nlinarith
  have hsum1 := sum_le_one_sub_sum_of_disjoint hq₁ (r := Finset.range (L + 1))
    (s := Finset.Ioo L (t - L)) (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ioo] at hj1 hj2; omega)
  have hsum2 := sum_sub_le_one_sub_sum_of_disjoint hq₂ t (r := Finset.range (L + 1))
    (s := Finset.Ioo L (t - L))
    (fun j hj ↦ by simp only [Finset.mem_Ioo] at hj; omega)
    (fun j hj ↦ by simp only [Finset.mem_Ioo, Finset.mem_range] at hj ⊢; omega)
  calc
    ∑ j ∈ Finset.Ioo L (t - L), q₁ j * q₂ (t - j)
      ≤ M * (2 : ℝ) ^ α * shiftedPowerWeight α t *
          ((∑ j ∈ Finset.Ioo L (t - L), q₁ j) + ∑ j ∈ Finset.Ioo L (t - L), q₂ (t - j)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum hpt
    _ ≤ M * (2 : ℝ) ^ α *
          ((1 - ∑ j ∈ Finset.range (L + 1), q₁ j) + (1 - ∑ k ∈ Finset.range (L + 1), q₂ k)) *
          shiftedPowerWeight α t :=
        (mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)).trans_eq (by ring)

/-- Power-law tail additivity under discrete convolution: if $q_1$ and $q_2$ are countable
probability mass sequences on $\mathbb{N}$, $\alpha > 0$,
$\lim_{t \to \infty} q_1(t) / b_\alpha(t) = C_1$, and
$\lim_{t \to \infty} q_2(t) / b_\alpha(t) = C_2$ (note $C_1, C_2 \ge 0$ automatically), then
$\lim_{t \to \infty} (q_1 \star q_2)(t) / b_\alpha(t) = C_1 + C_2$. -/
theorem IsProbWeightSeq.tendsto_natSeqConv_div_shiftedPowerWeight {q₁ q₂ : ℕ → ℝ}
    (hq₁ : IsProbWeightSeq q₁) (hq₂ : IsProbWeightSeq q₂) {α C₁ C₂ : ℝ} (hα : 0 < α)
    (ht₁ : Tendsto (fun t ↦ q₁ t / shiftedPowerWeight α t) atTop (𝓝 C₁))
    (ht₂ : Tendsto (fun t ↦ q₂ t / shiftedPowerWeight α t) atTop (𝓝 C₂)) :
    Tendsto (fun t ↦ ProbabilityTheory.natSeqConv q₁ q₂ t / shiftedPowerWeight α t)
      atTop (𝓝 (C₁ + C₂)) := by
  have hC₁ : 0 ≤ C₁ := hq₁.nonneg_of_tendsto_div_shiftedPowerWeight ht₁
  have hC₂ : 0 ≤ C₂ := hq₂.nonneg_of_tendsto_div_shiftedPowerWeight ht₂
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_pos_le_mul_shiftedPowerWeight ht₁
  obtain ⟨M₂, _, hM₂⟩ := exists_pos_le_mul_shiftedPowerWeight ht₂
  let M : ℝ := max M₁ M₂
  have hM_pos : 0 < M := lt_max_of_lt_left hM₁_pos
  have hq₁_le (t : ℕ) : q₁ t ≤ M * shiftedPowerWeight α t :=
    (hM₁ t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (shiftedPowerWeight_nonneg α t))
  have hq₂_le (t : ℕ) : q₂ t ≤ M * shiftedPowerWeight α t :=
    (hM₂ t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (shiftedPowerWeight_nonneg α t))
  rw [Metric.tendsto_nhds]; intro ε hε
  let K : ℝ := M * (2 : ℝ) ^ α + C₁ + C₂ + 1
  have hK_pos : 0 < K := by positivity
  have htail_lim : Tendsto
      (fun L : ℕ ↦ (1 - ∑ j ∈ Finset.range (L + 1), q₁ j) +
        (1 - ∑ k ∈ Finset.range (L + 1), q₂ k)) atTop (𝓝 0) := by
    simpa using (tendsto_one_sub_sum_range hq₁).add (tendsto_one_sub_sum_range hq₂)
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp htail_lim (ε / (3 * K)) (by positivity)
  let δ₁ : ℝ := 1 - ∑ j ∈ Finset.range (L + 1), q₁ j
  let δ₂ : ℝ := 1 - ∑ k ∈ Finset.range (L + 1), q₂ k
  have hδ₁_nn : 0 ≤ δ₁ := one_sub_sum_range_nonneg hq₁ L
  have hδ₂_nn : 0 ≤ δ₂ := one_sub_sum_range_nonneg hq₂ L
  have hδ_lt : K * (δ₁ + δ₂) < ε / 3 := by
    have hdist := hL L le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg hδ₁_nn hδ₂_nn)] at hdist
    exact (mul_lt_mul_of_pos_left hdist hK_pos).trans_eq (by field_simp)
  have hleft := Metric.tendsto_nhds.mp (tendsto_sum_range_shifted_div q₁ q₂ ht₂ L)
    (ε / 3) (by positivity)
  have hright := Metric.tendsto_nhds.mp (tendsto_sum_range_shifted_div q₂ q₁ ht₁ L)
    (ε / 3) (by positivity)
  filter_upwards [eventually_ge_atTop (2 * L + 2), hleft, hright] with t ht hlt_l hlt_r
  have hdisj1 : Disjoint (Finset.range (L + 1)) (Finset.Ioo L (t - L) ∪ Finset.Icc (t - L) t) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_range] at hj1
      simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_Icc] at hj2; omega
  have hdisj2 : Disjoint (Finset.Ioo L (t - L)) (Finset.Icc (t - L) t) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_Ioo] at hj1; simp only [Finset.mem_Icc] at hj2; omega
  have hunion : Finset.range (t + 1) =
      Finset.range (L + 1) ∪ (Finset.Ioo L (t - L) ∪ Finset.Icc (t - L) t) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioo, Finset.mem_Icc]; omega
  have hreidx :
      (∑ j ∈ Finset.Icc (t - L) t, q₁ j * q₂ (t - j)) / shiftedPowerWeight α t =
        ∑ k ∈ Finset.range (L + 1), q₂ k * (q₁ (t - k) / shiftedPowerWeight α t) := by
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun j _ ↦ t - j)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨t - k, by simp only [Finset.mem_range] at hk; simp [Finset.mem_Icc]; omega,
        by simp only [Finset.mem_range] at hk; omega⟩)
      fun j hj ↦ ?_
    rw [Nat.sub_sub_self (Finset.mem_Icc.mp hj).2, mul_comm (q₁ j), mul_div_assoc]
  have hmid_nn : 0 ≤ (∑ j ∈ Finset.Ioo L (t - L), q₁ j * q₂ (t - j)) / shiftedPowerWeight α t :=
    div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq₁.nonneg j) (hq₂.nonneg (t - j)))
      (shiftedPowerWeight_nonneg α t)
  have hmid_le := middle_sum_natSeqConv_le hq₁ hq₂ hα hM_pos hq₁_le hq₂_le L t
  have hdecomp :
      ProbabilityTheory.natSeqConv q₁ q₂ t / shiftedPowerWeight α t - (C₁ + C₂) =
        ((∑ j ∈ Finset.range (L + 1), q₁ j * (q₂ (t - j) / shiftedPowerWeight α t)) -
          (1 - δ₁) * C₂) +
        ((∑ k ∈ Finset.range (L + 1), q₂ k * (q₁ (t - k) / shiftedPowerWeight α t)) -
          (1 - δ₂) * C₁) +
        ((∑ j ∈ Finset.Ioo L (t - L), q₁ j * q₂ (t - j)) / shiftedPowerWeight α t -
          δ₁ * C₂ - δ₂ * C₁) := by
    rw [natSeqConv_apply, hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
      add_div, add_div, hreidx, Finset.sum_div]
    have hleft_eq :
        ∑ j ∈ Finset.range (L + 1), q₁ j * q₂ (t - j) / shiftedPowerWeight α t =
          ∑ j ∈ Finset.range (L + 1), q₁ j * (q₂ (t - j) / shiftedPowerWeight α t) :=
      Finset.sum_congr rfl fun j _ ↦ mul_div_assoc _ _ _
    rw [hleft_eq]; ring
  rw [Real.dist_eq] at hlt_l hlt_r ⊢
  rw [show ∑ j ∈ Finset.range (L + 1), q₁ j = 1 - δ₁ by simp [δ₁]] at hlt_l
  rw [show ∑ k ∈ Finset.range (L + 1), q₂ k = 1 - δ₂ by simp [δ₂]] at hlt_r
  have hrem_abs :
      |(∑ j ∈ Finset.Ioo L (t - L), q₁ j * q₂ (t - j)) / shiftedPowerWeight α t -
          δ₁ * C₂ - δ₂ * C₁| < ε / 3 := by
    refine (abs_le.mpr ?_).trans_lt hδ_lt
    have h1 : δ₁ * C₂ ≤ C₂ * (δ₁ + δ₂) := by nlinarith
    have h2 : δ₂ * C₁ ≤ C₁ * (δ₁ + δ₂) := by nlinarith
    have h3 : 0 ≤ δ₁ * C₂ := mul_nonneg hδ₁_nn hC₂
    have h4 : 0 ≤ δ₂ * C₁ := mul_nonneg hδ₂_nn hC₁
    have h5 : 0 ≤ M * (2 : ℝ) ^ α * (δ₁ + δ₂) := by positivity
    have hK_def : K * (δ₁ + δ₂) =
        M * (2 : ℝ) ^ α * (δ₁ + δ₂) + C₁ * (δ₁ + δ₂) + C₂ * (δ₁ + δ₂) + (δ₁ + δ₂) := by
      dsimp only [K]; ring
    exact ⟨by linarith, by linarith⟩
  rw [hdecomp]
  have htri1 := abs_add_le
    (((∑ j ∈ Finset.range (L + 1), q₁ j * (q₂ (t - j) / shiftedPowerWeight α t)) -
        (1 - δ₁) * C₂) +
      ((∑ k ∈ Finset.range (L + 1), q₂ k * (q₁ (t - k) / shiftedPowerWeight α t)) -
        (1 - δ₂) * C₁))
    ((∑ j ∈ Finset.Ioo L (t - L), q₁ j * q₂ (t - j)) / shiftedPowerWeight α t - δ₁ * C₂ - δ₂ * C₁)
  have htri2 := abs_add_le
    ((∑ j ∈ Finset.range (L + 1), q₁ j * (q₂ (t - j) / shiftedPowerWeight α t)) - (1 - δ₁) * C₂)
    ((∑ k ∈ Finset.range (L + 1), q₂ k * (q₁ (t - k) / shiftedPowerWeight α t)) - (1 - δ₂) * C₁)
  linarith

/-- Iterated power-law convolution asymptotics: if $q$ is a countable probability mass sequence on
$\mathbb{N}$, $\alpha > 0$, and $\lim_{t \to \infty} q(t) / b_\alpha(t) = C$, then
$\lim_{t \to \infty} q^{\star n}(t) / b_\alpha(t) = n C$ for every $n \in \mathbb{N}$. -/
theorem IsProbWeightSeq.tendsto_natSeqConvPow_div_shiftedPowerWeight {q : ℕ → ℝ}
    (hq : IsProbWeightSeq q) {α C : ℝ} (hα : 0 < α)
    (ht : Tendsto (fun t ↦ q t / shiftedPowerWeight α t) atTop (𝓝 C)) (n : ℕ) :
    Tendsto (fun t ↦ ProbabilityTheory.natSeqConvPow q n t / shiftedPowerWeight α t)
      atTop (𝓝 ((n : ℝ) * C)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht1; simp [show t ≠ 0 by omega]
  | succ n ih =>
    have hstep := (hq.natSeqConvPow n).tendsto_natSeqConv_div_shiftedPowerWeight hq hα ih ht
    simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hstep

/-- Power-law asymptotic equivalence for $n$-fold convolution powers: if $q$ is a countable
probability mass sequence on $\mathbb{N}$ satisfying $q(t) \sim c\,t^{-\lambda - 1}$ with
$\lambda > 0$ and $c > 0$, then $q^{\star n}(t) \sim n c\,t^{-\lambda - 1}$ for every integer
$n \ge 1$. -/
theorem IsProbWeightSeq.isEquivalent_natSeqConvPow {q : ℕ → ℝ} (hq : IsProbWeightSeq q)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hq_eq : q ~[Filter.atTop] fun t : ℕ ↦ c * (t : ℝ) ^ (-lam - 1)) {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.natSeqConvPow q n ~[Filter.atTop]
      fun t : ℕ ↦ (n : ℝ) * c * (t : ℝ) ^ (-lam - 1) :=
  (isEquivalent_rpow_sub_one_iff_tendsto_div (mul_pos (by exact_mod_cast hn) hc).ne').mpr <|
    hq.tendsto_natSeqConvPow_div_shiftedPowerWeight (by linarith)
      ((isEquivalent_rpow_sub_one_iff_tendsto_div hc.ne').mp hq_eq) n

private lemma kesten_inductive_step {q : ℕ → ℝ} (hq : IsProbWeightSeq q)
    {α δ M C₀ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hM_pos : 0 < M) (hC₀_pos : 0 < C₀)
    (hM : ∀ t, q t ≤ M * shiftedPowerWeight α t)
    {L T₀ : ℕ} (hL : (2 : ℝ) ^ α * (1 - ∑ k ∈ Finset.range (L + 1), q k) ≤ δ / 4)
    (hT₀ : ∀ t, T₀ ≤ t → shiftedPowerWeight α (t - L) ≤ (1 + δ / 2) * shiftedPowerWeight α t)
    (hC₀_M : 4 * (2 : ℝ) ^ α * M / δ ≤ C₀) {n t : ℕ} (htT₀ : T₀ ≤ t)
    (ih : ∀ j, natSeqConvPow q n j ≤ C₀ * (1 + δ) ^ n * shiftedPowerWeight α j) :
    natSeqConvPow q (n + 1) t ≤ C₀ * (1 + δ) ^ (n + 1) * shiftedPowerWeight α t := by
  have hbt_pos : 0 < shiftedPowerWeight α t := shiftedPowerWeight_pos α t
  let S_all := Finset.range (t + 1)
  let S₁ := S_all.filter (fun j : ℕ ↦ 2 * j ≤ t)
  let S₂₃ := S_all.filter (fun j : ℕ ↦ ¬ 2 * j ≤ t)
  let S₂ := S₂₃.filter (fun j : ℕ ↦ t - j ≤ L)
  let S₃ := S₂₃.filter (fun j : ℕ ↦ ¬ t - j ≤ L)
  have hsplit :
      natSeqConvPow q (n + 1) t =
        (∑ j ∈ S₁, natSeqConvPow q n j * q (t - j)) +
        (∑ j ∈ S₂, natSeqConvPow q n j * q (t - j)) +
        (∑ j ∈ S₃, natSeqConvPow q n j * q (t - j)) := by
    rw [natSeqConvPow_succ, natSeqConv_apply,
      ← Finset.sum_filter_add_sum_filter_not S_all (fun j : ℕ ↦ 2 * j ≤ t),
      ← Finset.sum_filter_add_sum_filter_not S₂₃ (fun j : ℕ ↦ t - j ≤ L), add_assoc]
  have hI :
      ∑ j ∈ S₁, natSeqConvPow q n j * q (t - j) ≤
        C₀ * (1 + δ) ^ n * (δ / 4) * shiftedPowerWeight α t := by
    have hpt : ∀ j ∈ S₁,
        natSeqConvPow q n j * q (t - j) ≤
          natSeqConvPow q n j * (M * (2 : ℝ) ^ α * shiftedPowerWeight α t) := fun j hj ↦ by
      have hmem := Finset.mem_filter.mp hj
      have hjt := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
      have hb := shiftedPowerWeight_le_two_rpow_mul hα.le (show t ≤ 2 * (t - j) by omega)
      have hq_bd : q (t - j) ≤ M * (2 : ℝ) ^ α * shiftedPowerWeight α t :=
        (hM (t - j)).trans
          ((mul_le_mul_of_nonneg_left hb hM_pos.le).trans_eq (mul_assoc _ _ _).symm)
      exact mul_le_mul_of_nonneg_left hq_bd ((hq.natSeqConvPow n).nonneg j)
    have hsum_le_one : ∑ j ∈ S₁, natSeqConvPow q n j ≤ 1 := by
      simpa using
        sum_le_one_sub_sum_of_disjoint (hq.natSeqConvPow n) (Finset.disjoint_empty_left S₁)
    have hMC₀ : M * (2 : ℝ) ^ α ≤ C₀ * (1 + δ) ^ n * (δ / 4) := by
      have h2 : M * (2 : ℝ) ^ α ≤ C₀ * (δ / 4) := by
        have := mul_le_mul_of_nonneg_right hC₀_M (show 0 ≤ δ / 4 by positivity)
        have hδ_ne : δ ≠ 0 := hδ.ne'
        have heq : 4 * (2 : ℝ) ^ α * M / δ * (δ / 4) = M * (2 : ℝ) ^ α := by field_simp
        linarith
      exact (show M * (2 : ℝ) ^ α ≤ C₀ * 1 * (δ / 4) by simpa using h2).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hC₀_pos.le) (by positivity))
    calc
      ∑ j ∈ S₁, natSeqConvPow q n j * q (t - j)
        ≤ (∑ j ∈ S₁, natSeqConvPow q n j) * (M * (2 : ℝ) ^ α * shiftedPowerWeight α t) :=
          (Finset.sum_le_sum hpt).trans_eq (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (M * (2 : ℝ) ^ α * shiftedPowerWeight α t) :=
          mul_le_mul_of_nonneg_right hsum_le_one (by positivity)
      _ ≤ C₀ * (1 + δ) ^ n * (δ / 4) * shiftedPowerWeight α t := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hMC₀ hbt_pos.le
  have hII :
      ∑ j ∈ S₂, natSeqConvPow q n j * q (t - j) ≤
        C₀ * (1 + δ) ^ n * (1 + δ / 2) * shiftedPowerWeight α t := by
    have hpt : ∀ j ∈ S₂,
        natSeqConvPow q n j * q (t - j) ≤
          C₀ * (1 + δ) ^ n * (1 + δ / 2) * shiftedPowerWeight α t * q (t - j) := fun j hj ↦ by
      have hmem1 := Finset.mem_filter.mp hj
      have hjt := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem1.1).1)
      have hb := (shiftedPowerWeight_antitone hα.le (show t - L ≤ j by omega)).trans (hT₀ t htT₀)
      calc
        natSeqConvPow q n j * q (t - j)
          ≤ (C₀ * (1 + δ) ^ n * shiftedPowerWeight α j) * q (t - j) :=
            mul_le_mul_of_nonneg_right (ih j) (hq.nonneg (t - j))
        _ ≤ C₀ * (1 + δ) ^ n * (1 + δ / 2) * shiftedPowerWeight α t * q (t - j) :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
              (hq.nonneg (t - j))).trans_eq (by ring)
    have hsum_q_le : ∑ j ∈ S₂, q (t - j) ≤ 1 := by
      simpa using sum_sub_le_one_sub_sum_of_disjoint hq t (r := ∅) (s := S₂)
        (fun j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)) (by simp)
    calc
      ∑ j ∈ S₂, natSeqConvPow q n j * q (t - j)
        ≤ C₀ * (1 + δ) ^ n * (1 + δ / 2) * shiftedPowerWeight α t * ∑ j ∈ S₂, q (t - j) :=
          (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ C₀ * (1 + δ) ^ n * (1 + δ / 2) * shiftedPowerWeight α t := by
          simpa using mul_le_mul_of_nonneg_left hsum_q_le (by positivity)
  have hIII :
      ∑ j ∈ S₃, natSeqConvPow q n j * q (t - j) ≤
        C₀ * (1 + δ) ^ n * (δ / 4) * shiftedPowerWeight α t := by
    have hpt : ∀ j ∈ S₃,
        natSeqConvPow q n j * q (t - j) ≤
          C₀ * (1 + δ) ^ n * shiftedPowerWeight α t * ((2 : ℝ) ^ α * q (t - j)) := fun j hj ↦ by
      have hmem2 := Finset.mem_filter.mp (Finset.mem_filter.mp hj).1
      have hb := shiftedPowerWeight_le_two_rpow_mul hα.le (show t ≤ 2 * j by omega)
      calc
        natSeqConvPow q n j * q (t - j)
          ≤ (C₀ * (1 + δ) ^ n * shiftedPowerWeight α j) * q (t - j) :=
            mul_le_mul_of_nonneg_right (ih j) (hq.nonneg (t - j))
        _ ≤ C₀ * (1 + δ) ^ n * shiftedPowerWeight α t * ((2 : ℝ) ^ α * q (t - j)) :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
              (hq.nonneg (t - j))).trans_eq (by ring)
    have htail_le : (2 : ℝ) ^ α * ∑ j ∈ S₃, q (t - j) ≤ δ / 4 :=
      (mul_le_mul_of_nonneg_left (sum_sub_le_one_sub_sum_of_disjoint hq t
        (r := Finset.range (L + 1))
        (fun j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1))
        (fun j hj ↦ by
          have := (Finset.mem_filter.mp hj).2; simp only [Finset.mem_range]; omega))
        (by positivity)).trans hL
    calc
      ∑ j ∈ S₃, natSeqConvPow q n j * q (t - j)
        ≤ C₀ * (1 + δ) ^ n * shiftedPowerWeight α t * ((2 : ℝ) ^ α * ∑ j ∈ S₃, q (t - j)) := by
          refine (Finset.sum_le_sum hpt).trans_eq ?_; rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ C₀ * (1 + δ) ^ n * (δ / 4) * shiftedPowerWeight α t :=
          (mul_le_mul_of_nonneg_left htail_le (by positivity)).trans_eq (by ring)
  have hcomb :
      C₀ * (1 + δ) ^ n * (δ / 4) * shiftedPowerWeight α t +
        C₀ * (1 + δ) ^ n * (1 + δ / 2) * shiftedPowerWeight α t +
        C₀ * (1 + δ) ^ n * (δ / 4) * shiftedPowerWeight α t =
      C₀ * (1 + δ) ^ (n + 1) * shiftedPowerWeight α t := by rw [pow_succ]; ring
  linarith

/-- Kesten's uniform geometric domination bound: if $q$ is a countable probability mass sequence on
$\mathbb{N}$, $\alpha > 0$, $\delta > 0$, and $\lim_{t \to \infty} q(t) / b_\alpha(t) = C$, then
there exists $C_0 > 0$ such that $q^{\star n}(t) \le C_0 (1 + \delta)^n b_\alpha(t)$ for all
$n, t \in \mathbb{N}$. -/
theorem IsProbWeightSeq.exists_natSeqConvPow_le_shiftedPowerWeight {q : ℕ → ℝ}
    (hq : IsProbWeightSeq q) {α δ C : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (ht : Tendsto (fun t ↦ q t / shiftedPowerWeight α t) atTop (𝓝 C)) :
    ∃ C₀ > 0, ∀ n t : ℕ,
      ProbabilityTheory.natSeqConvPow q n t ≤ C₀ * (1 + δ) ^ n * shiftedPowerWeight α t := by
  obtain ⟨M, hM_pos, hM⟩ := exists_pos_le_mul_shiftedPowerWeight ht
  have hS : Tendsto (fun L : ℕ ↦ (2 : ℝ) ^ α * (1 - ∑ k ∈ Finset.range (L + 1), q k))
      atTop (𝓝 0) := by simpa using (tendsto_one_sub_sum_range hq).const_mul ((2 : ℝ) ^ α)
  obtain ⟨L, hL_raw⟩ := Metric.tendsto_atTop.mp hS (δ / 4) (by positivity)
  have hL : (2 : ℝ) ^ α * (1 - ∑ k ∈ Finset.range (L + 1), q k) ≤ δ / 4 := by
    have hd := hL_raw L le_rfl
    have hnn := mul_nonneg (show 0 ≤ (2 : ℝ) ^ α by positivity) (one_sub_sum_range_nonneg hq L)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd.le
  obtain ⟨T₀, hT₀_raw⟩ := Metric.tendsto_atTop.mp (tendsto_shiftedPowerWeight_sub_div α L)
    (δ / 2) (by positivity)
  have hT₀ (t : ℕ) (htT : T₀ ≤ t) :
      shiftedPowerWeight α (t - L) ≤ (1 + δ / 2) * shiftedPowerWeight α t := by
    have hd := hT₀_raw t htT; rw [Real.dist_eq] at hd
    exact (div_le_iff₀ (shiftedPowerWeight_pos α t)).mp (by linarith [abs_lt.mp hd])
  let T₁ : ℕ := max T₀ (2 * L + 2)
  let C₀ : ℝ := max (1 + 4 * (2 : ℝ) ^ α * M / δ) (((T₁ : ℝ) + 1) ^ α)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hC₀_M : 4 * (2 : ℝ) ^ α * M / δ ≤ C₀ := by
    have := le_max_left (1 + 4 * (2 : ℝ) ^ α * M / δ) (((T₁ : ℝ) + 1) ^ α); linarith
  refine ⟨C₀, hC₀_pos, fun n ↦ ?_⟩
  have hsmall (m t : ℕ) (ht_le : t ≤ T₁) :
      ProbabilityTheory.natSeqConvPow q m t ≤ C₀ * (1 + δ) ^ m * shiftedPowerWeight α t := by
    have ht_rpow : ((t : ℝ) + 1) ^ α ≤ C₀ :=
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right ht_le 1)
        hα.le).trans (le_max_right _ _)
    have h1_eq : (1 : ℝ) = ((t : ℝ) + 1) ^ α * shiftedPowerWeight α t := by
      rw [shiftedPowerWeight_apply, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    calc
      ProbabilityTheory.natSeqConvPow q m t ≤ 1 := (hq.natSeqConvPow m).le_one t
      _ ≤ C₀ * 1 * shiftedPowerWeight α t := by
          rw [mul_one, h1_eq]
          exact mul_le_mul_of_nonneg_right ht_rpow (shiftedPowerWeight_nonneg α t)
      _ ≤ C₀ * (1 + δ) ^ m * shiftedPowerWeight α t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hC₀_pos.le)
            (shiftedPowerWeight_nonneg α t)
  induction n with
  | zero =>
    intro t
    by_cases ht0 : t = 0
    · subst ht0; exact hsmall 0 0 (Nat.zero_le T₁)
    · rw [natSeqConvPow_zero]; simp only [ht0, ↓reduceIte]
      exact mul_nonneg (mul_nonneg hC₀_pos.le (pow_nonneg (by linarith) 0))
        (shiftedPowerWeight_nonneg α t)
  | succ n ih =>
    intro t
    by_cases ht_le : t ≤ T₁
    · exact hsmall (n + 1) t ht_le
    · push Not at ht_le
      exact kesten_inductive_step hq hα hδ hM_pos hC₀_pos hM hL hT₀ hC₀_M
        ((le_max_left T₀ (2 * L + 2)).trans ht_le.le) ih

private lemma tsum_shiftedGeometricSeq_mul_natCast {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (C : ℝ) :
    (∑' n : ℕ, shiftedGeometricSeq p n * ((n : ℝ) * C)) = C / p := by
  have hr_norm : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [hp.2])]; linarith [hp.1]
  have hchoose := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hr_norm).mul_left (p * C)
  have hsucc : HasSum (fun k : ℕ ↦ shiftedGeometricSeq p (k + 1) * (((k + 1 : ℕ) : ℝ) * C))
      (C / p) := by
    convert hchoose using 1
    · ext k; rw [shiftedGeometricSeq_succ, Nat.choose_one_right]; push_cast; ring
    · have hp_ne : p ≠ 0 := hp.1.ne'; rw [show 1 - (1 - p) = p by ring]; field_simp
  have hsum : Summable (fun n : ℕ ↦ shiftedGeometricSeq p n * ((n : ℝ) * C)) :=
    (_root_.summable_nat_add_iff 1).mp hsucc.summable
  rw [hsum.tsum_eq_zero_add, shiftedGeometricSeq_zero, zero_mul, zero_add, hsucc.tsum_eq]

/-- Shifted-geometric compound subordination tail limit: for $p \in (0, 1)$, any countable
probability mass sequence $q$ on $\mathbb{N}$, $\alpha > 0$, and
$\lim_{t \to \infty} q(t) / b_\alpha(t) = C$ (with $C \ge 0$ automatic), one has
$\lim_{t \to \infty} (g_p \circ q)(t) / b_\alpha(t) = C / p$. -/
theorem IsProbWeightSeq.tendsto_compoundSubordSeq_shiftedGeometricSeq_div {q : ℕ → ℝ}
    (hq : IsProbWeightSeq q) {p α C : ℝ} (hp : p ∈ Set.Ioo 0 1) (hα : 0 < α)
    (ht : Tendsto (fun t ↦ q t / shiftedPowerWeight α t) atTop (𝓝 C)) :
    Tendsto (fun t ↦ ProbabilityTheory.compoundSubordSeq (shiftedGeometricSeq p) q t /
      shiftedPowerWeight α t) atTop (𝓝 (C / p)) := by
  have hp1_pos : 0 < 1 - p := by linarith [hp.2]
  let δ : ℝ := p / (2 * (1 - p))
  have hδ_pos : 0 < δ := div_pos hp.1 (by positivity)
  obtain ⟨C₀, hC₀_pos, hKesten⟩ := hq.exists_natSeqConvPow_le_shiftedPowerWeight hα hδ_pos ht
  let r : ℝ := 1 - p / 2
  have hr_eq : (1 - p) * (1 + δ) = r := by
    have h1p_ne : 1 - p ≠ 0 := hp1_pos.ne'; dsimp only [δ, r]; field_simp; ring
  let bound : ℕ → ℝ := fun n ↦ shiftedGeometricSeq p n * (C₀ * (1 + δ) ^ n)
  have hbound_succ : (fun k : ℕ ↦ bound (k + 1)) = fun k : ℕ ↦ C₀ * p * (1 + δ) * r ^ k := by
    ext k; dsimp only [bound]; rw [shiftedGeometricSeq_succ, pow_succ, ← hr_eq, mul_pow]; ring
  have hbound_sum : Summable bound := by
    refine (_root_.summable_nat_add_iff 1).mp ?_
    rw [hbound_succ]
    exact (summable_geometric_of_lt_one (by dsimp only [r]; linarith [hp.2])
      (by dsimp only [r]; linarith [hp.1])).mul_left (C₀ * p * (1 + δ))
  let f : ℕ → ℕ → ℝ := fun t n ↦
    shiftedGeometricSeq p n * (ProbabilityTheory.natSeqConvPow q n t / shiftedPowerWeight α t)
  have hf_lim (n : ℕ) :
      Tendsto (fun t ↦ f t n) atTop (𝓝 (shiftedGeometricSeq p n * ((n : ℝ) * C))) :=
    (hq.tendsto_natSeqConvPow_div_shiftedPowerWeight hα ht n).const_mul (shiftedGeometricSeq p n)
  have hgp_nn := (isProbWeightSeq_shiftedGeometricSeq hp).nonneg
  have hf_bd : ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, ‖f t n‖ ≤ bound n := by
    refine Eventually.of_forall fun t n ↦ ?_
    have hf_nn : 0 ≤ f t n := mul_nonneg (hgp_nn n)
      (div_nonneg ((hq.natSeqConvPow n).nonneg t) (shiftedPowerWeight_nonneg α t))
    rw [Real.norm_of_nonneg hf_nn]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (shiftedPowerWeight_pos α t)).mpr (hKesten n t)) (hgp_nn n)
  have htannery := tendsto_tsum_of_dominated_convergence hbound_sum hf_lim hf_bd
  rw [tsum_shiftedGeometricSeq_mul_natCast hp C] at htannery
  refine htannery.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only [f]; rw [compoundSubordSeq_apply, div_eq_mul_inv, ← tsum_mul_right]
  exact tsum_congr fun n ↦ by rw [div_eq_mul_inv, mul_assoc]

/-- Shifted-geometric compound subordination power-law asymptotic equivalence: for $p \in (0, 1)$,
if $q$ is a countable probability mass sequence on $\mathbb{N}$ satisfying
$q(t) \sim c\,t^{-\lambda - 1}$ with $\lambda > 0$ and $c > 0$, then
$(g_p \circ q)(t) \sim (c / p)\,t^{-\lambda - 1}$ as $t \to \infty$. -/
theorem IsProbWeightSeq.isEquivalent_compoundSubordSeq_shiftedGeometricSeq {q : ℕ → ℝ}
    (hq : IsProbWeightSeq q) {p lam c : ℝ} (hp : p ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hc : 0 < c) (hq_eq : q ~[Filter.atTop] fun t : ℕ ↦ c * (t : ℝ) ^ (-lam - 1)) :
    ProbabilityTheory.compoundSubordSeq (shiftedGeometricSeq p) q ~[Filter.atTop]
      fun t : ℕ ↦ (c / p) * (t : ℝ) ^ (-lam - 1) :=
  (isEquivalent_rpow_sub_one_iff_tendsto_div (div_pos hc hp.1).ne').mpr <|
    hq.tendsto_compoundSubordSeq_shiftedGeometricSeq_div hp (by linarith)
      ((isEquivalent_rpow_sub_one_iff_tendsto_div hc.ne').mp hq_eq)

/-- Non-vacuity witness for power-law probability mass sequences: the telescoping sequence
$q(t) = \frac{1}{(t + 1)(t + 2)}$ is a countable probability mass sequence on $\mathbb{N}$
satisfying $q(t) \sim t^{-2}$ ($\lambda = 1$, $c = 1$). -/
theorem exists_isProbWeightSeq_powerLaw :
    ∃ q : ℕ → ℝ, IsProbWeightSeq q ∧
      (q ~[Filter.atTop] fun t : ℕ ↦ (1 : ℝ) * (t : ℝ) ^ (-(1 : ℝ) - 1)) := by
  let q : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1)⁻¹ - ((t : ℝ) + 2)⁻¹
  have hsum_range (N : ℕ) : ∑ t ∈ Finset.range N, q t = 1 - ((N : ℝ) + 1)⁻¹ := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; dsimp only [q]; push_cast; ring
  have hlim : Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, q t) atTop (𝓝 1) := by
    simp_rw [hsum_range]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_natCast_add 1)
  have hhas : HasSum q 1 := (hasSum_iff_tendsto_nat_of_nonneg
    (fun t ↦ sub_nonneg.mpr <| inv_anti₀ (by positivity) (by linarith)) 1).mpr hlim
  refine ⟨q, isProbWeightSeq_iff_tsum_eq_one.mpr
    ⟨fun t ↦ sub_nonneg.mpr <| inv_anti₀ (by positivity) (by linarith),
      hhas.summable, hhas.tsum_eq⟩, ?_⟩
  have hqt : Tendsto (fun t ↦ q t / shiftedPowerWeight 2 t) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℕ ↦ (1 : ℝ) - ((t : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_natCast_add 2)
    refine h1.congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp only [q]
    rw [shiftedPowerWeight_apply, Real.rpow_neg (by positivity), Real.rpow_two]
    have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
    have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  exact (isEquivalent_rpow_sub_one_iff_tendsto_div one_ne_zero).mpr <| by
    rwa [show (1 : ℝ) + 1 = 2 by norm_num]

end ProbabilityTheory
end
