module

public import PaperLib.GroupTheory.FreeGroup.WittFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Logarithmic Exponential Growth of Natural-Number Sequences and Subsequence Lower Limits

This module develops finite subsequence coverings of `Filter.liminf`, bounded-step natural-number
covering families, logarithmic exponential growth and upper growth predicates on sequences
`t : ℕ → ℕ`, sharp finite-sum lower- and upper-limit comparison principles (including an
alternating plateau-tower counterexample for monotone sequences), and coprime modular congruence
and Witt prime-square divisibility helpers.

## Main declarations

* `Filter.exists_disjoint_subset_eventually_mem_iUnion`,
  `Filter.liminf_eq_iInf_liminf_subseq`, `Filter.liminf_eq_inf'_liminf_subseq`,
  `Filter.le_liminf_of_le_liminf_subseq`, `Filter.lt_liminf_of_lt_liminf_subseq`,
  `Filter.exists_shift_eq_of_step_le`, `Filter.eventually_exists_shift_eq_of_step_le`:
  disjointification of eventually-covering index subsets, finite subsequence covering formulas and
  comparison criteria for `Filter.liminf`, and bounded-step shift coverings of `ℕ`.
* `Asymptotics.logGrowthRatio`, `Asymptotics.HasExpLogGrowth`,
  `Asymptotics.HasAtMostExpLogGrowth`, `Asymptotics.HasExpGap`,
  `Asymptotics.HasExpGap.hasExpLogGrowth`, `Asymptotics.HasExpLogGrowth.exists_hasExpGap`:
  normalized logarithmic growth ratio $\frac{\log t_n}{n} \in \overline{\mathbb{R}}$, strict lower
  exponential growth, finite upper exponential growth, and equivalence with eventual geometric gaps
  $t_n \ge C^n$ ($C > 1$).
* `Asymptotics.HasExpLogGrowth.mono`, `Asymptotics.HasExpLogGrowth.eventually_pos`,
  `Asymptotics.HasExpLogGrowth.eventually_two_le`, `Asymptotics.HasExpLogGrowth.tendsto_atTop`,
  `Asymptotics.HasExpLogGrowth.shift_add`, `Asymptotics.HasExpLogGrowth.shift_sub`,
  `Asymptotics.HasExpLogGrowth.of_subseq_geom`, `Asymptotics.HasExpLogGrowth.of_subseq_two_pow`,
  `Asymptotics.HasAtMostExpLogGrowth.of_geom_bound`, `Asymptotics.HasAtMostExpLogGrowth.mono`,
  `Asymptotics.HasAtMostExpLogGrowth.shift_add`,
  `Asymptotics.HasAtMostExpLogGrowth.of_eventually_le_const`: monotonicity, shift invariance,
  linear geometric subsequence criteria, and geometric upper-bound criteria.
* `Asymptotics.exists_monotone_sum_hasExpLogGrowth_and_not`,
  `Asymptotics.exists_hasExpLogGrowth_of_dominant_term`,
  `Asymptotics.hasExpLogGrowth_single_of_sum`,
  `Asymptotics.exists_limsup_pos_of_sum_hasExpLogGrowth`: sharp $\liminf$ vs. $\limsup$ behavior
  under finite sums of sequences.
* `Nat.exists_ge_modEq_of_coprime`, `FreeGroup.four_dvd_wittNecklace_two_prime_sq`,
  `FreeGroup.four_le_wittNecklace_two_prime_sq`: coprime modular congruence existence above a
  threshold and divisibility $4 \mid M_{p^2}(2)$ at odd primes $p$.
-/

@[expose] public section

open Filter Set

/-! ### 1. Finite Subsequence Coverings of `Filter.liminf` and Bounded-Step Shifts -/

namespace Filter

section DisjointificationAndSubseqLiminf

/-- Disjointification of an eventually-covering finite family of subsets $S : \iota \to
\mathcal{P}(\mathbb{N})$ into pairwise disjoint subsets $T_i \subseteq S_i$ that cover all
sufficiently large natural numbers. -/
theorem exists_disjoint_subset_eventually_mem_iUnion {ι : Type*} [Finite ι] (S : ι → Set ℕ)
    (hcov : ∀ᶠ n in atTop, ∃ i, n ∈ S i) :
    ∃ T : ι → Set ℕ, (∀ i, T i ⊆ S i) ∧ Pairwise (Disjoint.onFun T) ∧
      ∀ᶠ n in atTop, n ∈ ⋃ i, T i := by
  classical
  cases nonempty_fintype ι
  obtain ⟨T, hTS, hsup, hdisj⟩ := Fintype.exists_disjointed_le S
  refine ⟨T, hTS, hdisj, hcov.mono fun n ⟨i, hi⟩ ↦ ?_⟩
  have hmem : n ∈ (Finset.univ : Finset ι).sup S := by
    rw [Finset.sup_eq_iSup]
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_univ i, hi⟩⟩
  rw [← hsup, Finset.sup_eq_iSup] at hmem
  rcases mem_iUnion.mp hmem with ⟨j, hj⟩
  rcases mem_iUnion.mp hj with ⟨_, hnj⟩
  exact mem_iUnion.mpr ⟨j, hnj⟩

section CompleteLinearOrder

variable {α : Type*} [CompleteLinearOrder α]

/-- **Finite Subsequence Covering Identity for `Filter.liminf`**: if $\alpha$ is a complete linear
order and $c : \iota \to \mathbb{N} \to \mathbb{N}$ is a finite family of index sequences tending
to $\infty$ whose ranges eventually cover $\mathbb{N}$, then
$$\liminf_{n \to \infty} f(n) = \inf_{i \in \iota} \liminf_{m \to \infty} f(c_i(m)).$$ -/
theorem liminf_eq_iInf_liminf_subseq {ι : Type*} [Finite ι] (f : ℕ → α) (c : ι → ℕ → ℕ)
    (hc : ∀ i, Tendsto (c i) atTop atTop) (hcov : ∀ᶠ n in atTop, ∃ i m, c i m = n) :
    liminf f atTop = ⨅ i, liminf (fun m ↦ f (c i m)) atTop := by
  refine le_antisymm (le_iInf fun i ↦ (hc i).liminf_le_liminf_comp) ?_
  rw [le_liminf_iff]
  intro y hy
  have hyi : ∀ i, ∀ᶠ m in atTop, y < f (c i m) :=
    fun i ↦ eventually_lt_of_lt_liminf (hy.trans_le (iInf_le _ i))
  have hN : ∀ i, ∃ N : ℕ, ∀ m ≥ N, y < f (c i m) :=
    fun i ↦ (hyi i).exists_forall_of_atTop
  choose M hM using hN
  have h_avoid : ∀ i, ∀ᶠ n in atTop, ∀ m < M i, c i m ≠ n := by
    intro i
    have hall : ∀ m : Fin (M i), ∀ᶠ n in atTop, c i m.1 ≠ n :=
      fun m ↦ (eventually_ne_atTop (c i m.1)).mono fun n hn ↦ hn.symm
    exact (eventually_all.mpr hall).mono fun n hn m hm ↦ hn ⟨m, hm⟩
  have h_avoid_all : ∀ᶠ n in atTop, ∀ i, ∀ m < M i, c i m ≠ n :=
    eventually_all.mpr h_avoid
  filter_upwards [hcov, h_avoid_all] with n ⟨i, m, him⟩ hn
  rw [← him]
  refine hM i m ?_
  by_contra! hm
  exact hn i m hm him

/-- `Finset.inf'` variant of `Filter.liminf_eq_iInf_liminf_subseq` for a nonempty finite set $s$ of
subsequences eventually covering $\mathbb{N}$. -/
theorem liminf_eq_inf'_liminf_subseq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ℕ → α)
    (c : ι → ℕ → ℕ) (hc : ∀ i ∈ s, Tendsto (c i) atTop atTop)
    (hcov : ∀ᶠ n in atTop, ∃ i ∈ s, ∃ m, c i m = n) :
    liminf f atTop = s.inf' hs (fun i ↦ liminf (fun m ↦ f (c i m)) atTop) := by
  have hcov' : ∀ᶠ n in atTop, ∃ i : s, ∃ m, c i.1 m = n :=
    hcov.mono fun n ⟨i, his, m, hm⟩ ↦ ⟨⟨i, his⟩, m, hm⟩
  rw [liminf_eq_iInf_liminf_subseq f (fun i : s ↦ c i.1) (fun i ↦ hc i.1 i.2) hcov',
    Finset.inf'_eq_inf, Finset.inf_eq_iInf]
  exact iInf_subtype (p := (· ∈ s)) (f := fun i ↦ liminf (fun m ↦ f (c i m)) atTop)

/-- Lower bound on `Filter.liminf f atTop` from a uniform lower bound across a finite
eventually-covering family of subsequences. -/
theorem le_liminf_of_le_liminf_subseq {ι : Type*} [Finite ι] {f : ℕ → α} {c : ι → ℕ → ℕ} {b : α}
    (hc : ∀ i, Tendsto (c i) atTop atTop) (hcov : ∀ᶠ n in atTop, ∃ i m, c i m = n)
    (hb : ∀ i, b ≤ liminf (fun m ↦ f (c i m)) atTop) :
    b ≤ liminf f atTop := by
  rw [liminf_eq_iInf_liminf_subseq f c hc hcov]
  exact le_iInf hb

/-- Strict lower bound on `Filter.liminf f atTop` from strict lower bounds across a finite
eventually-covering family of subsequences. Note that the `∃ i m` witness inside `hcov` forces
`Nonempty ι` automatically because `atTop` on `ℕ` is nontrivial. -/
theorem lt_liminf_of_lt_liminf_subseq {ι : Type*} [Finite ι] {f : ℕ → α} {c : ι → ℕ → ℕ} {b : α}
    (hc : ∀ i, Tendsto (c i) atTop atTop) (hcov : ∀ᶠ n in atTop, ∃ i m, c i m = n)
    (hb : ∀ i, b < liminf (fun m ↦ f (c i m)) atTop) :
    b < liminf f atTop := by
  classical
  cases nonempty_fintype ι
  rcases hcov.exists with ⟨_, i₀, _, _⟩
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  rw [liminf_eq_inf'_liminf_subseq hne f c (fun i _ ↦ hc i)
    (hcov.mono fun n ⟨i, m, hm⟩ ↦ ⟨i, Finset.mem_univ i, m, hm⟩)]
  exact (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hb i

end CompleteLinearOrder

/-- **Bounded-Step Shift Covering**: if $a : \mathbb{N} \to \mathbb{N}$ satisfies the step bound
$a(m + 1) \le a(m) + D$ and tends to $\infty$, then every natural number $n \ge a(0)$ is of the
form $a(m) + r$ for some $m \in \mathbb{N}$ and remainder $r < D$. (Note that $a(m) \to \infty$
automatically forces $D \ge 1$.) -/
theorem exists_shift_eq_of_step_le {a : ℕ → ℕ} {D : ℕ}
    (hstep : ∀ m, a (m + 1) ≤ a m + D) (htend : Tendsto a atTop atTop) {n : ℕ} (hn : a 0 ≤ n) :
    ∃ r < D, ∃ m, a m + r = n := by
  classical
  have hex : ∃ k, n < a k := (htend.eventually_gt_atTop n).exists
  let k := Nat.find hex
  have hk_spec : n < a k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra! hk0
    have hk0' : k = 0 := Nat.le_zero.mp hk0
    rw [hk0'] at hk_spec
    omega
  have hprev : a (k - 1) ≤ n := by
    by_contra! hlt
    exact Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos) hlt
  have hstep_prev : a k ≤ a (k - 1) + D := by
    have h1 := hstep (k - 1)
    rwa [Nat.sub_add_cancel hk_pos] at h1
  exact ⟨n - a (k - 1), by omega, k - 1, Nat.add_sub_of_le hprev⟩

/-- Eventual version of `Filter.exists_shift_eq_of_step_le` indexed by `Fin D`: if
$a(m + 1) \le a(m) + D$ and $a(m) \to \infty$, then all sufficiently large natural numbers belong
to the ranges of the $D$ shifted sequences $m \mapsto a(m) + r$ ($r \in \mathrm{Fin}\,D$). -/
theorem eventually_exists_shift_eq_of_step_le {a : ℕ → ℕ} {D : ℕ}
    (hstep : ∀ m, a (m + 1) ≤ a m + D) (htend : Tendsto a atTop atTop) :
    ∀ᶠ n in atTop, ∃ r : Fin D, ∃ m, a m + r.1 = n := by
  filter_upwards [eventually_ge_atTop (a 0)] with n hn
  rcases exists_shift_eq_of_step_le hstep htend hn with ⟨r, hr, m, hm⟩
  exact ⟨⟨r, hr⟩, m, hm⟩

end DisjointificationAndSubseqLiminf

end Filter

/-! ### 2. Logarithmic Exponential Growth of Natural-Number Sequences -/

namespace Asymptotics

/-- Normalized logarithmic growth ratio $\frac{\log t_n}{n} \in \overline{\mathbb{R}}$ (`EReal`) of
a natural-number sequence $t : \mathbb{N} \to \mathbb{N}$. At $n = 0$ or $t_n \le 1$, Mathlib's
totalized logarithm and division evaluate $\frac{\log t_n}{n}$ to $0$, which does not affect
`atTop` asymptotic limits. -/
noncomputable def logGrowthRatio (t : ℕ → ℕ) (n : ℕ) : EReal :=
  ((Real.log (t n : ℝ) / (n : ℝ) : ℝ) : EReal)

/-- Definitional unfolding of `Asymptotics.logGrowthRatio` as a function of $n$. -/
theorem logGrowthRatio_def (t : ℕ → ℕ) :
    logGrowthRatio t = fun n ↦ ((Real.log (t n : ℝ) / (n : ℝ) : ℝ) : EReal) :=
  rfl

/-- Coordinatewise evaluation of `Asymptotics.logGrowthRatio`. -/
@[simp, grind =]
theorem logGrowthRatio_apply (t : ℕ → ℕ) (n : ℕ) :
    logGrowthRatio t n = ((Real.log (t n : ℝ) / (n : ℝ) : ℝ) : EReal) :=
  rfl

/-- For every natural-number sequence $t : \mathbb{N} \to \mathbb{N}$ and index $n \in \mathbb{N}$,
`logGrowthRatio t n` is nonnegative: when $t_n = 0$, $\log 0 = 0$; when $t_n \ge 1$,
$\log t_n \ge 0$ and $n \ge 0$. -/
theorem logGrowthRatio_nonneg (t : ℕ → ℕ) (n : ℕ) : (0 : EReal) ≤ logGrowthRatio t n := by
  rw [logGrowthRatio_apply, EReal.coe_nonneg]
  rcases Nat.eq_zero_or_pos (t n) with ht0 | ht_pos
  · simp [ht0]
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast ht_pos)) (Nat.cast_nonneg n)

/-- Pointwise monotonicity of `Asymptotics.logGrowthRatio`: if $t_1(n) \le t_2(n)$, then
$\frac{\log t_1(n)}{n} \le \frac{\log t_2(n)}{n}$. -/
theorem logGrowthRatio_mono {t₁ t₂ : ℕ → ℕ} {n : ℕ} (hle : t₁ n ≤ t₂ n) :
    logGrowthRatio t₁ n ≤ logGrowthRatio t₂ n := by
  rw [logGrowthRatio_apply, logGrowthRatio_apply, EReal.coe_le_coe_iff]
  rcases Nat.eq_zero_or_pos (t₁ n) with ht0 | ht_pos
  · rw [ht0, Nat.cast_zero, Real.log_zero, zero_div]
    rcases Nat.eq_zero_or_pos (t₂ n) with ht20 | ht2_pos
    · simp [ht20]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast ht2_pos)) (Nat.cast_nonneg n)
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    exact Real.log_le_log (by exact_mod_cast ht_pos) (by exact_mod_cast hle)

/-- A natural-number sequence $t : \mathbb{N} \to \mathbb{N}$ has *strict lower logarithmic
exponential growth* if $\liminf_{n \to \infty} \frac{\log t_n}{n} > 0$ in $\overline{\mathbb{R}}$.
-/
def HasExpLogGrowth (t : ℕ → ℕ) : Prop :=
  0 < liminf (logGrowthRatio t) atTop

/-- Definitional unfolding of `Asymptotics.HasExpLogGrowth`. -/
theorem hasExpLogGrowth_def (t : ℕ → ℕ) :
    HasExpLogGrowth t ↔ 0 < liminf (logGrowthRatio t) atTop :=
  Iff.rfl

/-- Characterization of `Asymptotics.HasExpLogGrowth` via `Filter.liminf`. -/
@[simp, grind =]
theorem hasExpLogGrowth_iff {t : ℕ → ℕ} :
    HasExpLogGrowth t ↔ 0 < liminf (logGrowthRatio t) atTop :=
  Iff.rfl

/-- A natural-number sequence $t : \mathbb{N} \to \mathbb{N}$ has *at most exponential logarithmic
growth* if $\limsup_{n \to \infty} \frac{\log t_n}{n} < \infty$ in $\overline{\mathbb{R}}$. -/
def HasAtMostExpLogGrowth (t : ℕ → ℕ) : Prop :=
  limsup (logGrowthRatio t) atTop < ⊤

/-- Definitional unfolding of `Asymptotics.HasAtMostExpLogGrowth`. -/
theorem hasAtMostExpLogGrowth_def (t : ℕ → ℕ) :
    HasAtMostExpLogGrowth t ↔ limsup (logGrowthRatio t) atTop < ⊤ :=
  Iff.rfl

/-- Characterization of `Asymptotics.HasAtMostExpLogGrowth` via `Filter.limsup`. -/
@[simp, grind =]
theorem hasAtMostExpLogGrowth_iff {t : ℕ → ℕ} :
    HasAtMostExpLogGrowth t ↔ limsup (logGrowthRatio t) atTop < ⊤ :=
  Iff.rfl

/-- A natural-number sequence $t : \mathbb{N} \to \mathbb{N}$ has an *eventual exponential gap* of
base $C \in \mathbb{R}$ if $1 < C$ and $C^n \le t_n$ for all sufficiently large $n \in \mathbb{N}$.
-/
def HasExpGap (t : ℕ → ℕ) (C : ℝ) : Prop :=
  1 < C ∧ ∃ N, ∀ n ≥ N, C ^ n ≤ (t n : ℝ)

/-- Definitional unfolding of `Asymptotics.HasExpGap`. -/
theorem hasExpGap_def (t : ℕ → ℕ) (C : ℝ) :
    HasExpGap t C ↔ 1 < C ∧ ∃ N, ∀ n ≥ N, C ^ n ≤ (t n : ℝ) :=
  Iff.rfl

/-- Characterization of `Asymptotics.HasExpGap`. -/
@[simp, grind =]
theorem hasExpGap_iff {t : ℕ → ℕ} {C : ℝ} :
    HasExpGap t C ↔ 1 < C ∧ ∃ N, ∀ n ≥ N, C ^ n ≤ (t n : ℝ) :=
  Iff.rfl

private lemma exists_real_pos_lt_of_ereal_pos {x : EReal} (hx : (0 : EReal) < x) :
    ∃ c : ℝ, 0 < c ∧ (c : EReal) < x := by
  induction x with
  | bot => exact absurd hx (not_lt_of_ge bot_le)
  | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
  | coe r =>
    have hr := EReal.coe_pos.mp hx
    exact ⟨r / 2, half_pos hr, EReal.coe_lt_coe_iff.mpr (half_lt_self hr)⟩

private lemma ereal_le_coe_of_forall_pos_le_add {x : EReal} {L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((L + ε : ℝ) : EReal)) : x ≤ (L : EReal) := by
  induction x with
  | bot => exact bot_le
  | top => exact absurd (lt_of_le_of_lt (h 1 zero_lt_one) (EReal.coe_lt_top _)) not_top_lt
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra! hlt
    have hle := EReal.coe_le_coe_iff.mp (h ((r - L) / 2) (by linarith))
    linarith

private lemma coe_le_ereal_of_forall_pos_sub_le {x : EReal} {L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ((L - ε : ℝ) : EReal) ≤ x) : (L : EReal) ≤ x := by
  induction x with
  | top => exact le_top
  | bot => exact absurd (lt_of_lt_of_le (EReal.bot_lt_coe _) (h 1 zero_lt_one)) not_lt_bot
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra! hlt
    have hle := EReal.coe_le_coe_iff.mp (h ((L - r) / 2) (by linarith))
    linarith

/-- If $t$ satisfies an eventual geometric lower bound $C^n \le t_n$ ($C > 1$), then
$\log C \le \liminf_{n \to \infty} \frac{\log t_n}{n}$. -/
theorem HasExpGap.log_le_liminf_logGrowthRatio {t : ℕ → ℕ} {C : ℝ} (h : HasExpGap t C) :
    (Real.log C : EReal) ≤ liminf (logGrowthRatio t) atTop := by
  rcases h with ⟨hC, N, hN⟩
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  rw [logGrowthRatio_apply, EReal.coe_le_coe_iff]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_of_max_le_right hn : 1 ≤ n)
  have hlog : (n : ℝ) * Real.log C ≤ Real.log (t n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (zero_lt_one.trans hC) n) (hN n (le_of_max_le_left hn))
  exact (le_div_iff₀ hn_pos).mpr (by linarith)

/-- Any sequence with an eventual exponential gap (`HasExpGap t C`) has strict lower logarithmic
exponential growth (`HasExpLogGrowth t`). -/
theorem HasExpGap.hasExpLogGrowth {t : ℕ → ℕ} {C : ℝ} (h : HasExpGap t C) :
    HasExpLogGrowth t :=
  lt_of_lt_of_le (EReal.coe_pos.mpr (Real.log_pos h.1)) h.log_le_liminf_logGrowthRatio

/-- Conversely, every sequence $t : \mathbb{N} \to \mathbb{N}$ with strict lower logarithmic
exponential growth (`HasExpLogGrowth t`) admits an eventual exponential gap `HasExpGap t C` for
some $C > 1$. -/
theorem HasExpLogGrowth.exists_hasExpGap {t : ℕ → ℕ} (ht : HasExpLogGrowth t) :
    ∃ C : ℝ, HasExpGap t C := by
  rcases exists_real_pos_lt_of_ereal_pos ht with ⟨c, hc_pos, hc_lt⟩
  rcases (eventually_lt_of_lt_liminf hc_lt).exists_forall_of_atTop with ⟨N, hN⟩
  refine ⟨Real.exp c, Real.one_lt_exp_iff.mpr hc_pos, max N 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_of_max_le_right hn : 1 ≤ n)
  have hlt := EReal.coe_lt_coe_iff.mp (hN n (le_of_max_le_left hn))
  have hmul : (n : ℝ) * c < Real.log (t n : ℝ) := by have := (lt_div_iff₀ hn_pos).mp hlt; linarith
  have htn_pos : 0 < (t n : ℝ) := by
    by_contra! h0
    have ht0 : t n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast h0)
    rw [ht0, Nat.cast_zero, Real.log_zero] at hmul; nlinarith
  rw [← Real.exp_nat_mul]
  exact (Real.exp_log htn_pos ▸ Real.exp_lt_exp.mpr hmul).le

/-- Equivalence between `Asymptotics.HasExpLogGrowth` and existence of an eventual geometric lower
bound $t_n \ge C^n$ ($C > 1$). -/
theorem hasExpLogGrowth_iff_exists_hasExpGap {t : ℕ → ℕ} :
    HasExpLogGrowth t ↔ ∃ C : ℝ, HasExpGap t C :=
  ⟨HasExpLogGrowth.exists_hasExpGap, fun ⟨_, h⟩ ↦ h.hasExpLogGrowth⟩

/-- Upward eventual monotonicity of `Asymptotics.HasExpLogGrowth`: if $t_1(n) \le t_2(n)$
eventually and $t_1$ has exponential growth, then $t_2$ has exponential growth. -/
theorem HasExpLogGrowth.mono {t₁ t₂ : ℕ → ℕ} (ht₁ : HasExpLogGrowth t₁)
    (hle : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) : HasExpLogGrowth t₂ :=
  lt_of_lt_of_le ht₁ (liminf_le_liminf (hle.mono fun _ hn ↦ logGrowthRatio_mono hn))

/-- Every sequence with `HasExpLogGrowth` is eventually at least $2$. -/
theorem HasExpLogGrowth.eventually_two_le {t : ℕ → ℕ} (ht : HasExpLogGrowth t) :
    ∀ᶠ n in atTop, 2 ≤ t n := by
  rcases ht.exists_hasExpGap with ⟨C, hC, N, hN⟩
  filter_upwards [eventually_ge_atTop N,
    (tendsto_pow_atTop_atTop_of_one_lt hC).eventually_ge_atTop (2 : ℝ)] with n hn1 hn2
  exact_mod_cast hn2.trans (hN n hn1)

/-- Every sequence with `HasExpLogGrowth` is eventually strictly positive. -/
theorem HasExpLogGrowth.eventually_pos {t : ℕ → ℕ} (ht : HasExpLogGrowth t) :
    ∀ᶠ n in atTop, 0 < t n :=
  ht.eventually_two_le.mono fun _ hn ↦ by omega

/-- Every sequence with `HasExpLogGrowth` tends to $+\infty$ as $n \to \infty$. -/
theorem HasExpLogGrowth.tendsto_atTop {t : ℕ → ℕ} (ht : HasExpLogGrowth t) :
    Tendsto t atTop atTop := by
  rcases ht.exists_hasExpGap with ⟨C, hC, N, hN⟩
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [eventually_ge_atTop N,
    (tendsto_pow_atTop_atTop_of_one_lt hC).eventually_ge_atTop (B : ℝ)] with n hn1 hn2
  exact_mod_cast hn2.trans (hN n hn1)

/-- Forward index-shift invariance of `Asymptotics.HasExpLogGrowth`: if $t$ has exponential growth,
then $n \mapsto t(n + k)$ has exponential growth for every $k \in \mathbb{N}$. -/
theorem HasExpLogGrowth.shift_add {t : ℕ → ℕ} (ht : HasExpLogGrowth t) (k : ℕ) :
    HasExpLogGrowth (fun n ↦ t (n + k)) := by
  rcases ht.exists_hasExpGap with ⟨C, hC, N, hN⟩
  exact HasExpGap.hasExpLogGrowth (C := C) ⟨hC, N, fun n hn ↦
    (pow_le_pow_right₀ hC.le (Nat.le_add_right n k)).trans (hN (n + k) (by omega))⟩

/-- Backward index-shift invariance of `Asymptotics.HasExpLogGrowth`: if $t$ has exponential
growth, then $n \mapsto t(n - k)$ has exponential growth for every $k \in \mathbb{N}$. -/
theorem HasExpLogGrowth.shift_sub {t : ℕ → ℕ} (ht : HasExpLogGrowth t) (k : ℕ) :
    HasExpLogGrowth (fun n ↦ t (n - k)) := by
  rcases ht.exists_hasExpGap with ⟨C, hC, N, hN⟩
  have hsqrt : 1 < Real.sqrt C := by rw [Real.lt_sqrt zero_le_one, one_pow]; exact hC
  refine HasExpGap.hasExpLogGrowth (C := Real.sqrt C) ⟨hsqrt, max (N + k) (2 * k), fun n hn ↦ ?_⟩
  have h2k : 2 * k ≤ n := le_of_max_le_right hn
  calc Real.sqrt C ^ n ≤ Real.sqrt C ^ (2 * (n - k)) := pow_le_pow_right₀ hsqrt.le (by omega)
    _ = (Real.sqrt C ^ 2) ^ (n - k) := pow_mul _ 2 _
    _ = C ^ (n - k) := by rw [Real.sq_sqrt (zero_le_one.trans hC.le)]
    _ ≤ (t (n - k) : ℝ) := hN (n - k) (by have := le_of_max_le_left hn; omega)

/-- Equivalence of `Asymptotics.HasExpLogGrowth` under forward index shift $n \mapsto n + k$. -/
theorem hasExpLogGrowth_shift_add_iff {t : ℕ → ℕ} (k : ℕ) :
    HasExpLogGrowth (fun n ↦ t (n + k)) ↔ HasExpLogGrowth t :=
  ⟨fun h ↦ (h.shift_sub k).mono (by
      filter_upwards [eventually_ge_atTop k] with n hn; rw [Nat.sub_add_cancel hn]),
    fun h ↦ h.shift_add k⟩

/-- **Geometric Lower Bound Along a Linear Subsequence**: suppose $t : \mathbb{N} \to \mathbb{N}$
is monotone and $a : \mathbb{N} \to \mathbb{N}$ satisfies $a(s) \le A s + B$ eventually with
$A > 0$, while $C^s \le t(a(s))$ eventually with $C > 1$. Then
$$\frac{\log C}{A} \le \liminf_{n \to \infty} \frac{\log t_n}{n}.$$ -/
theorem liminf_logGrowthRatio_ge_of_subseq_geom {t a : ℕ → ℕ} {A B C : ℝ}
    (ht_mono : Monotone t) (hA : 0 < A) (hC : 1 < C)
    (hlin : ∀ᶠ s in atTop, (a s : ℝ) ≤ A * (s : ℝ) + B)
    (hgeom : ∀ᶠ s in atTop, C ^ s ≤ (t (a s) : ℝ)) :
    ((Real.log C / A : ℝ) : EReal) ≤ liminf (logGrowthRatio t) atTop := by
  rcases hlin.exists_forall_of_atTop with ⟨S₁, hS₁⟩
  rcases hgeom.exists_forall_of_atTop with ⟨S₂, hS₂⟩
  set S₀ := max S₁ S₂
  refine coe_le_ereal_of_forall_pos_sub_le fun ε hε ↦ ?_
  by_cases hε_hi : Real.log C / A ≤ ε
  · exact le_trans (EReal.coe_nonpos.mpr (by linarith))
      (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall (logGrowthRatio_nonneg t)))
  · have hN_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) - B) / A) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-B) tendsto_natCast_atTop_atTop).atTop_div_const hA
    rcases exists_nat_gt ((Real.log C * (A + |B|) / A) / ε) with ⟨N₀, hN₀⟩
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hN_tend.eventually_ge_atTop (S₀ : ℝ), eventually_ge_atTop (max N₀ 1)]
      with n hn_S hn_N
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_of_max_le_right hn_N : 1 ≤ n)
    set s : ℕ := Nat.floor (((n : ℝ) - B) / A)
    have hs_ge : S₀ ≤ s := Nat.le_floor hn_S
    have hs_le_real : (s : ℝ) ≤ ((n : ℝ) - B) / A :=
      Nat.floor_le (le_trans (Nat.cast_nonneg _) hn_S)
    have hq_lt_succ : ((n : ℝ) - B) / A < (s : ℝ) + 1 := Nat.lt_floor_add_one _
    have has_le_n : a s ≤ n := by
      have h1 := hS₁ s (le_trans (le_max_left _ _) hs_ge)
      have h2 := (le_div_iff₀ hA).mp hs_le_real
      exact_mod_cast (by linarith : (a s : ℝ) ≤ (n : ℝ))
    have hlog_tn : (s : ℝ) * Real.log C ≤ Real.log (t n : ℝ) := by
      rw [← Real.log_pow]
      refine Real.log_le_log (pow_pos (zero_lt_one.trans hC) s) ?_
      exact (hS₂ s (le_trans (le_max_right _ _) hs_ge)).trans (by exact_mod_cast ht_mono has_le_n)
    have hs_lower : (n : ℝ) / A - (|B| / A + 1) ≤ (s : ℝ) := by
      have := le_abs_self B
      have hdiv := div_le_div_of_nonneg_right (by linarith : (n : ℝ) - |B| ≤ (n : ℝ) - B) hA.le
      have : ((n : ℝ) - |B|) / A - 1 = (n : ℝ) / A - (|B| / A + 1) := by ring
      linarith
    have hmul_lower : (Real.log C / A) * (n : ℝ) - Real.log C * (A + |B|) / A ≤
        (s : ℝ) * Real.log C := by
      have h1 := mul_le_mul_of_nonneg_right hs_lower (Real.log_pos hC).le
      have : ((n : ℝ) / A - (|B| / A + 1)) * Real.log C =
          (Real.log C / A) * (n : ℝ) - Real.log C * (A + |B|) / A := by
        field_simp [hA.ne']; ring
      linarith
    have hrem : Real.log C * (A + |B|) / A ≤ ε * (n : ℝ) := by
      have h1 := (div_lt_iff₀ hε).mp hN₀
      have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_left hn_N
      nlinarith
    rw [logGrowthRatio_apply, EReal.coe_le_coe_iff, le_div_iff₀ hn_pos]; linarith

/-- Strict lower exponential growth from a geometric lower bound along a linear-growth subsequence
for a monotone sequence $t : \mathbb{N} \to \mathbb{N}$. -/
theorem HasExpLogGrowth.of_subseq_geom {t a : ℕ → ℕ} {A B C : ℝ}
    (ht_mono : Monotone t) (hA : 0 < A) (hC : 1 < C)
    (hlin : ∀ᶠ s in atTop, (a s : ℝ) ≤ A * (s : ℝ) + B)
    (hgeom : ∀ᶠ s in atTop, C ^ s ≤ (t (a s) : ℝ)) : HasExpLogGrowth t :=
  lt_of_lt_of_le (EReal.coe_pos.mpr (div_pos (Real.log_pos hC) hA))
    (liminf_logGrowthRatio_ge_of_subseq_geom ht_mono hA hC hlin hgeom)

/-- **Binary-Power Lower Bound Along a Linear Subsequence**: if $t : \mathbb{N} \to \mathbb{N}$ is
monotone and $2^s \le t(a(s))$ along $a(s) \le A s + B$ with $1 \le A$, then
$\frac{\log 2}{A} \le \liminf_{n \to \infty} \frac{\log t_n}{n}$. -/
theorem liminf_logGrowthRatio_ge_of_subseq_two_pow {t a : ℕ → ℕ} {A B : ℕ}
    (ht_mono : Monotone t) (hA : 1 ≤ A)
    (hlin : ∀ᶠ s in atTop, a s ≤ A * s + B)
    (hpow : ∀ᶠ s in atTop, 2 ^ s ≤ t (a s)) :
    ((Real.log 2 / (A : ℝ) : ℝ) : EReal) ≤ liminf (logGrowthRatio t) atTop :=
  liminf_logGrowthRatio_ge_of_subseq_geom (a := a) (B := (B : ℝ)) ht_mono
    (by exact_mod_cast hA) (by norm_num)
    (hlin.mono fun _ hs ↦ by exact_mod_cast hs)
    (hpow.mono fun _ hs ↦ by exact_mod_cast hs)

/-- Strict lower exponential growth from a $2^s$ lower bound along a linear-growth subsequence
$a(s) \le A s + B$ ($A \ge 1$) for a monotone sequence $t : \mathbb{N} \to \mathbb{N}$. -/
theorem HasExpLogGrowth.of_subseq_two_pow {t a : ℕ → ℕ} {A B : ℕ}
    (ht_mono : Monotone t) (hA : 1 ≤ A)
    (hlin : ∀ᶠ s in atTop, a s ≤ A * s + B)
    (hpow : ∀ᶠ s in atTop, 2 ^ s ≤ t (a s)) : HasExpLogGrowth t :=
  lt_of_lt_of_le
    (EReal.coe_pos.mpr (div_pos (Real.log_pos (by norm_num)) (by exact_mod_cast hA)))
    (liminf_logGrowthRatio_ge_of_subseq_two_pow ht_mono hA hlin hpow)

/-- **Geometric Upper Bound on `Filter.limsup`**: if $t_n \le C \cdot B^n$ eventually for some
$C > 0$ and $B \ge 1$, then
$$\limsup_{n \to \infty} \frac{\log t_n}{n} \le \log B.$$ -/
theorem limsup_logGrowthRatio_le_of_geom_bound {t : ℕ → ℕ} {C B : ℝ}
    (hC : 0 < C) (hB : 1 ≤ B) (hbound : ∀ᶠ n in atTop, (t n : ℝ) ≤ C * B ^ n) :
    limsup (logGrowthRatio t) atTop ≤ (Real.log B : EReal) := by
  refine ereal_le_coe_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases exists_nat_gt (|Real.log C| / ε) with ⟨N₀, hN₀⟩
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hbound, eventually_ge_atTop (max N₀ 1)] with n htn hn
  rw [logGrowthRatio_apply, EReal.coe_le_coe_iff]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_of_max_le_right hn : 1 ≤ n)
  rcases Nat.eq_zero_or_pos (t n) with ht0 | ht_pos
  · rw [ht0, Nat.cast_zero, Real.log_zero, zero_div]; linarith [Real.log_nonneg hB]
  · have hBn_pos : 0 < B ^ n := pow_pos (lt_of_lt_of_le zero_lt_one hB) n
    have hlog_le : Real.log (t n : ℝ) ≤ Real.log C + (n : ℝ) * Real.log B := by
      calc Real.log (t n : ℝ) ≤ Real.log (C * B ^ n) :=
            Real.log_le_log (by exact_mod_cast ht_pos) htn
        _ = Real.log C + (n : ℝ) * Real.log B := by
            rw [Real.log_mul hC.ne' hBn_pos.ne', Real.log_pow]
    have h1 := (div_lt_iff₀ hε).mp hN₀
    have hN₀_le : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_left hn
    have h2 : Real.log C ≤ |Real.log C| := le_abs_self _
    rw [div_le_iff₀ hn_pos]; nlinarith

/-- Any sequence satisfying an eventual geometric upper bound $t_n \le C B^n$ ($C > 0$, $B \ge 1$)
has at most exponential logarithmic growth (`HasAtMostExpLogGrowth t`). -/
theorem HasAtMostExpLogGrowth.of_geom_bound {t : ℕ → ℕ} {C B : ℝ}
    (hC : 0 < C) (hB : 1 ≤ B) (hbound : ∀ᶠ n in atTop, (t n : ℝ) ≤ C * B ^ n) :
    HasAtMostExpLogGrowth t :=
  lt_of_le_of_lt (limsup_logGrowthRatio_le_of_geom_bound hC hB hbound) (EReal.coe_lt_top _)

/-- Downward eventual monotonicity of `Asymptotics.HasAtMostExpLogGrowth`: if $t_1(n) \le t_2(n)$
eventually and $t_2$ has at most exponential growth, then $t_1$ has at most exponential growth. -/
theorem HasAtMostExpLogGrowth.mono {t₁ t₂ : ℕ → ℕ} (ht₂ : HasAtMostExpLogGrowth t₂)
    (hle : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) : HasAtMostExpLogGrowth t₁ :=
  lt_of_le_of_lt (limsup_le_limsup (hle.mono fun _ hn ↦ logGrowthRatio_mono hn)) ht₂

/-- Forward index-shift invariance of `Asymptotics.HasAtMostExpLogGrowth`: if $t$ has at most
exponential growth, then $n \mapsto t(n + k)$ has at most exponential growth for every
$k \in \mathbb{N}$. -/
theorem HasAtMostExpLogGrowth.shift_add {t : ℕ → ℕ} (ht : HasAtMostExpLogGrowth t) (k : ℕ) :
    HasAtMostExpLogGrowth (fun n ↦ t (n + k)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, limsup (logGrowthRatio t) atTop < (M : EReal) := by
    induction h : limsup (logGrowthRatio t) atTop with
    | bot => exact ⟨1, EReal.bot_lt_coe 1⟩
    | top => exact absurd h ht.ne
    | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.mpr (lt_add_one r)⟩
  set M' := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM'_lt : limsup (logGrowthRatio t) atTop < (M' : EReal) :=
    lt_of_lt_of_le hM (EReal.coe_le_coe_iff.mpr (le_max_left M 1))
  rcases (eventually_lt_of_limsup_lt hM'_lt).exists_forall_of_atTop with ⟨N, hN⟩
  refine HasAtMostExpLogGrowth.of_geom_bound (C := Real.exp (M' * (k : ℝ)))
    (B := Real.exp M') (Real.exp_pos _) (Real.one_le_exp hM'_pos.le) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  rcases Nat.eq_zero_or_pos (t (n + k)) with ht0 | ht_pos
  · rw [ht0, Nat.cast_zero]; positivity
  · have hlt := EReal.coe_lt_coe_iff.mp (hN (n + k) (by have := le_of_max_le_left hn; omega))
    have hnk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by
      have := le_of_max_le_right hn; exact_mod_cast (by omega : 0 < n + k)
    have hlog_lt : Real.log (t (n + k) : ℝ) < M' * ((n + k : ℕ) : ℝ) := by
      have := (div_lt_iff₀ hnk_pos).mp hlt; linarith
    have hexp_lt := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by exact_mod_cast ht_pos), Nat.cast_add, mul_add, Real.exp_add,
      mul_comm M' (n : ℝ), Real.exp_nat_mul, mul_comm (Real.exp M' ^ n)] at hexp_lt
    exact hexp_lt.le

/-- Any sequence eventually bounded above by a constant $M \in \mathbb{N}$ has at most exponential
logarithmic growth. -/
theorem HasAtMostExpLogGrowth.of_eventually_le_const {t : ℕ → ℕ} {M : ℕ}
    (h : ∀ᶠ n in atTop, t n ≤ M) : HasAtMostExpLogGrowth t :=
  HasAtMostExpLogGrowth.of_geom_bound (C := (M : ℝ) + 1) (B := 1) (by positivity) le_rfl
    (h.mono fun _ hn ↦ by simp only [one_pow, mul_one]; exact_mod_cast Nat.le_succ_of_le hn)

/-! ### Concrete Witnesses -/

/-- Positive witness: the exponential sequence $n \mapsto 2^n$ satisfies `HasExpLogGrowth`. -/
theorem hasExpLogGrowth_two_pow : HasExpLogGrowth (fun n ↦ 2 ^ n) :=
  HasExpGap.hasExpLogGrowth (C := 2) ⟨by norm_num, 0, fun _ _ ↦ by exact_mod_cast le_rfl⟩

/-- Contrast witness: the linear sequence $n \mapsto n + 1$ does not satisfy `HasExpLogGrowth`. -/
theorem not_hasExpLogGrowth_add_one : ¬ HasExpLogGrowth (fun n ↦ n + 1) := by
  rw [hasExpLogGrowth_iff, not_lt]
  have hlimsup : limsup (logGrowthRatio (fun n ↦ n + 1)) atTop ≤ 0 := by
    refine ereal_le_coe_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add, ← Real.log_exp ε]
    refine limsup_logGrowthRatio_le_of_geom_bound (C := 1 / ε + 1) (B := Real.exp ε)
      (by positivity) (Real.one_le_exp hε.le) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hexp : 1 + (n : ℝ) * ε ≤ Real.exp ε ^ n := by
      rw [← Real.exp_nat_mul]
      linarith [Real.add_one_le_exp ((n : ℝ) * ε)]
    have hmul_id : (1 / ε) * ((n : ℝ) * ε) = (n : ℝ) := by field_simp [hε.ne']
    have hineq : ((n + 1 : ℕ) : ℝ) ≤ (1 / ε + 1) * (1 + (n : ℝ) * ε) := by
      push_cast; nlinarith [div_nonneg zero_le_one hε.le, mul_nonneg (Nat.cast_nonneg n) hε.le]
    exact hineq.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  exact le_trans liminf_le_limsup hlimsup

/-- Positive witness: the exponential sequence $n \mapsto 3^n$ satisfies `HasAtMostExpLogGrowth`. -/
theorem hasAtMostExpLogGrowth_three_pow : HasAtMostExpLogGrowth (fun n ↦ 3 ^ n) :=
  HasAtMostExpLogGrowth.of_geom_bound (C := 1) (B := 3) zero_lt_one (by norm_num)
    (Eventually.of_forall fun _ ↦ by simp)

/-- Contrast witness: the super-exponential sequence $n \mapsto 2^{n^2}$ does not satisfy
`HasAtMostExpLogGrowth`. -/
theorem not_hasAtMostExpLogGrowth_pow_sq : ¬ HasAtMostExpLogGrowth (fun n ↦ 2 ^ (n ^ 2)) := by
  rw [hasAtMostExpLogGrowth_iff, not_lt, top_le_iff, eq_top_iff, le_limsup_iff]
  intro y hy
  induction y with
  | bot =>
    exact (Eventually.of_forall fun n ↦ lt_of_lt_of_le (EReal.bot_lt_coe 0)
      (logGrowthRatio_nonneg _ n)).frequently
  | top => exact absurd hy (lt_irrefl _)
  | coe r =>
    rcases exists_nat_gt (r / Real.log 2) with ⟨N, hN⟩
    refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    rw [logGrowthRatio_apply, EReal.coe_lt_coe_iff]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_of_max_le_right hn : 1 ≤ n)
    have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_left hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hr_lt : r < (N : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hN
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, sq, mul_assoc,
      mul_div_cancel_left₀ _ hn_pos.ne']
    nlinarith

/-! ### 3. Sum of Sequences and Sharp `liminf` vs. `limsup` Behavior -/

private def plateauTower : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 ^ plateauTower k

private lemma two_le_plateauTower (k : ℕ) : 2 ≤ plateauTower k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change 2 ≤ 2 ^ plateauTower k
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))

private lemma strictMono_plateauTower : StrictMono plateauTower :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_two_pow_self

private def plateauStage (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun k ↦ plateauTower k ≤ m)).card

private lemma plateauStage_eq_of_mem_Ico {k m : ℕ} (hlo : plateauTower k ≤ m)
    (hhi : m < plateauTower (k + 1)) : plateauStage m = k + 1 := by
  rw [plateauStage]
  have heq : (Finset.range (m + 1)).filter (fun j ↦ plateauTower j ≤ m) = Finset.range (k + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hjm⟩
      by_contra! hj; have := strictMono_plateauTower.monotone hj; omega
    · intro hj
      have hj_le := strictMono_plateauTower.monotone (by omega : j ≤ k)
      have hj_id : j ≤ plateauTower j := strictMono_plateauTower.id_le j
      exact ⟨by omega, hj_le.trans hlo⟩
  rw [heq, Finset.card_range]

private def alternatingPlateauSeq (parity : ℕ) (n : ℕ) : ℕ :=
  1 + ∑ m ∈ Finset.range (n + 1), if plateauStage m % 2 = parity then 2 ^ m else 0

private lemma monotone_alternatingPlateauSeq (parity : ℕ) :
    Monotone (alternatingPlateauSeq parity) := fun _ _ hab ↦
  Nat.add_le_add_left
    (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hab 1))) 1

private lemma one_add_sum_two_pow_range (N : ℕ) :
    1 + ∑ m ∈ Finset.range N, 2 ^ m = 2 ^ N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]; omega

private lemma alternatingPlateauSeq_plateauTower_le (parity d k : ℕ)
    (hpar : (2 * k + d + 1) % 2 ≠ parity) :
    alternatingPlateauSeq parity (plateauTower (2 * k + d + 1) - 1) ≤
      2 ^ plateauTower (2 * k + d) := by
  unfold alternatingPlateauSeq
  have hpos : 1 ≤ plateauTower (2 * k + d + 1) := le_trans (by decide) (two_le_plateauTower _)
  rw [Nat.sub_add_cancel hpos, ← one_add_sum_two_pow_range (plateauTower (2 * k + d))]
  refine Nat.add_le_add_left ?_ 1
  rw [← Finset.sum_range_add_sum_Ico _ (strictMono_plateauTower.monotone (Nat.le_succ _))]
  have hzero : (∑ m ∈ Finset.Ico (plateauTower (2 * k + d)) (plateauTower (2 * k + d + 1)),
      if plateauStage m % 2 = parity then 2 ^ m else 0) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      rw [plateauStage_eq_of_mem_Ico hm.1 hm.2]; simp [hpar]
  rw [hzero, add_zero]
  exact Finset.sum_le_sum fun _ _ ↦ by split_ifs; exacts [le_rfl, Nat.zero_le _]

private lemma not_hasExpLogGrowth_of_plateauTower_bound {t : ℕ → ℕ} (d : ℕ)
    (ht : ∀ k, t (plateauTower (2 * k + d + 1) - 1) ≤ 2 ^ plateauTower (2 * k + d)) :
    ¬ HasExpLogGrowth t := by
  rw [hasExpLogGrowth_iff, not_lt]
  let φ : ℕ → ℕ := fun k ↦ plateauTower (2 * k + d + 1) - 1
  have hφ : StrictMono φ := fun a b hab ↦ by
    dsimp [φ]
    have hlt := strictMono_plateauTower (by omega : 2 * a + d + 1 < 2 * b + d + 1)
    have hpos := two_le_plateauTower (2 * a + d + 1); omega
  refine le_trans (hφ.tendsto_atTop.liminf_le_liminf_comp)
    (ereal_le_coe_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  rcases exists_nat_gt (2 * Real.log 2 / ε) with ⟨K, hK⟩
  filter_upwards [eventually_ge_atTop (max K 2)] with k hk
  dsimp [φ]
  refine (logGrowthRatio_mono (t₂ := fun _ ↦ 2 ^ plateauTower (2 * k + d)) (ht k)).trans ?_
  rw [logGrowthRatio_apply, EReal.coe_le_coe_iff]
  set N := plateauTower (2 * k + d)
  have hN_ge : 4 ≤ N :=
    le_trans (by decide : 4 ≤ plateauTower 1)
      (strictMono_plateauTower.monotone (by have := le_of_max_le_right hk; omega))
  have hN_ge_K : K ≤ N :=
    le_trans (by have := le_of_max_le_left hk; omega : K ≤ 2 * k + d)
      (strictMono_plateauTower.id_le (2 * k + d))
  have hsq_le : N * N ≤ 2 ^ N := by
    have haux : ∀ m ≥ 4, m * m ≤ 2 ^ m := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        calc (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by rw [pow_succ']
    exact haux N hN_ge
  have hden_ge : N * N ≤ 2 * (plateauTower (2 * k + d + 1) - 1) := by
    change N * N ≤ 2 * (2 ^ N - 1)
    have h2N : 16 ≤ 2 ^ N := by nlinarith
    omega
  have hden_pos : (0 : ℝ) < ((plateauTower (2 * k + d + 1) - 1 : ℕ) : ℝ) := by
    have := two_le_plateauTower (2 * k + d + 1); exact_mod_cast (by omega : 0 < _ - 1)
  rw [div_le_iff₀ hden_pos, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hden_real : (N : ℝ) * (N : ℝ) ≤ 2 * ((plateauTower (2 * k + d + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast hden_ge
  have hK_lt := (div_lt_iff₀ hε).mp hK
  have hK_le_N : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_K
  have hstep1 : (N : ℝ) * (2 * Real.log 2) ≤ (N : ℝ) * ((N : ℝ) * ε) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg N)
  have hstep2 := mul_le_mul_of_nonneg_right hden_real hε.le
  linarith

/-- **Sharp `liminf` Counterexample for Finite Sums**: there exist two monotone non-decreasing
sequences $u, v : \mathbb{N} \to \mathbb{N}$ whose pointwise sum $n \mapsto u(n) + v(n)$ has
strict lower logarithmic exponential growth (`HasExpLogGrowth`), while neither $u$ nor $v$ has
`HasExpLogGrowth`. Constructed via alternating stagnant plateaus along the exponential tower
$N_0 = 2$, $N_{k+1} = 2^{N_k}$. -/
theorem exists_monotone_sum_hasExpLogGrowth_and_not :
    ∃ u v : ℕ → ℕ,
      Monotone u ∧ Monotone v ∧
        HasExpLogGrowth (fun n ↦ u n + v n) ∧
          ¬ HasExpLogGrowth u ∧ ¬ HasExpLogGrowth v := by
  refine ⟨alternatingPlateauSeq 0, alternatingPlateauSeq 1,
    monotone_alternatingPlateauSeq 0, monotone_alternatingPlateauSeq 1, ?_,
    not_hasExpLogGrowth_of_plateauTower_bound 0
      (fun k ↦ alternatingPlateauSeq_plateauTower_le 0 0 k (by omega)),
    not_hasExpLogGrowth_of_plateauTower_bound 1
      (fun k ↦ alternatingPlateauSeq_plateauTower_le 1 1 k (by omega))⟩
  refine hasExpLogGrowth_two_pow.mono (Eventually.of_forall fun n ↦ ?_)
  have hsingle : ∀ p, (if plateauStage n % 2 = p then 2 ^ n else 0) ≤
      alternatingPlateauSeq p n := fun p ↦ by
    unfold alternatingPlateauSeq
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have h1 := Finset.single_le_sum
      (f := fun m ↦ if plateauStage m % 2 = p then 2 ^ m else 0) (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  have h0 := hsingle 0; have h1 := hsingle 1
  rcases Nat.mod_two_eq_zero_or_one (plateauStage n) with hmod | hmod
  · simp only [hmod, ↓reduceIte] at h0; omega
  · simp only [hmod, ↓reduceIte] at h1; omega

/-- **Dominant-Term Transfer of `HasExpLogGrowth`**: if $u : \mathrm{Fin}\,R \to \mathbb{N} \to
\mathbb{N}$ is a finite family of sequences, $i_0 \in \mathrm{Fin}\,R$ eventually accounts for at
least a positive real fraction $c > 0$ of the sum $\sum_i u_i(n)$, and the sum has
`HasExpLogGrowth`, then $u_{i_0}$ has `HasExpLogGrowth`. -/
theorem hasExpLogGrowth_of_dominant_term {R : ℕ} {u : Fin R → ℕ → ℕ} {i₀ : Fin R} {c : ℝ}
    (hc : 0 < c)
    (hdom : ∀ᶠ n in atTop, c * ((∑ i, u i n : ℕ) : ℝ) ≤ (u i₀ n : ℝ))
    (hsum : HasExpLogGrowth (fun n ↦ ∑ i, u i n)) :
    HasExpLogGrowth (u i₀) := by
  rcases hsum.exists_hasExpGap with ⟨C, hC, N, hN⟩
  have hsqrt : 1 < Real.sqrt C := by rw [Real.lt_sqrt zero_le_one, one_pow]; exact hC
  rcases ((hdom.and ((tendsto_pow_atTop_atTop_of_one_lt hsqrt).eventually_ge_atTop (1 / c))).and
    (eventually_ge_atTop N)).exists_forall_of_atTop with ⟨M, hM⟩
  refine HasExpGap.hasExpLogGrowth (C := Real.sqrt C) ⟨hsqrt, M, fun n hn ↦ ?_⟩
  rcases hM n hn with ⟨⟨hdom_n, hpow_n⟩, hnN⟩
  have hC_eq : C ^ n = (Real.sqrt C) ^ n * (Real.sqrt C) ^ n := by
    rw [← mul_pow, Real.mul_self_sqrt (zero_le_one.trans hC.le)]
  have h1 : 1 ≤ c * (Real.sqrt C) ^ n := by
    have := mul_le_mul_of_nonneg_left hpow_n hc.le; rwa [mul_one_div_cancel hc.ne'] at this
  calc (Real.sqrt C) ^ n = 1 * (Real.sqrt C) ^ n := (one_mul _).symm
    _ ≤ (c * (Real.sqrt C) ^ n) * (Real.sqrt C) ^ n :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (Real.sqrt_nonneg C) n)
    _ = c * C ^ n := by rw [hC_eq, mul_assoc]
    _ ≤ c * ((∑ i, u i n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (hN n hnN) hc.le
    _ ≤ (u i₀ n : ℝ) := hdom_n

/-- Existential dominant-term transfer: if some term $i_0 \in \mathrm{Fin}\,R$ eventually accounts
for a positive constant fraction of $\sum_i u_i(n)$ and the sum has `HasExpLogGrowth`, then
$u_{i_0}$ has `HasExpLogGrowth`. -/
theorem exists_hasExpLogGrowth_of_dominant_term {R : ℕ} {u : Fin R → ℕ → ℕ}
    (hdom : ∃ i₀ : Fin R, ∃ c > 0, ∀ᶠ n in atTop, c * ((∑ i, u i n : ℕ) : ℝ) ≤ (u i₀ n : ℝ))
    (hsum : HasExpLogGrowth (fun n ↦ ∑ i, u i n)) :
    ∃ i₀ : Fin R, HasExpLogGrowth (u i₀) := by
  rcases hdom with ⟨i₀, c, hc, hdom_i₀⟩
  exact ⟨i₀, hasExpLogGrowth_of_dominant_term hc hdom_i₀ hsum⟩

/-- Specialization of `Asymptotics.hasExpLogGrowth_of_dominant_term` to a single-term sum
($R = 1$): if `fun n ↦ ∑ i : Fin 1, u i n` has `HasExpLogGrowth`, then `u 0` has
`HasExpLogGrowth`. -/
theorem hasExpLogGrowth_single_of_sum {u : Fin 1 → ℕ → ℕ}
    (hsum : HasExpLogGrowth (fun n ↦ ∑ i : Fin 1, u i n)) :
    HasExpLogGrowth (u 0) :=
  hasExpLogGrowth_of_dominant_term zero_lt_one (Eventually.of_forall fun _ ↦ by simp) hsum

/-- **Unconditional `limsup` Pigeonhole Principle for Finite Sums**: for $R \ge 1$ and any finite
family $u : \mathrm{Fin}\,R \to \mathbb{N} \to \mathbb{N}$, if the sum $n \mapsto \sum_i u_i(n)$
satisfies `HasExpLogGrowth`, then there exists an index $i \in \mathrm{Fin}\,R$ whose upper
logarithmic growth rate is strictly positive:
$$0 < \limsup_{n \to \infty} \frac{\log u_i(n)}{n}.$$ -/
theorem exists_limsup_pos_of_sum_hasExpLogGrowth {R : ℕ} (hR : 1 ≤ R) {u : Fin R → ℕ → ℕ}
    (hsum : HasExpLogGrowth (fun n ↦ ∑ i, u i n)) :
    ∃ i : Fin R, (0 : EReal) < limsup (logGrowthRatio (u i)) atTop := by
  by_contra! hle
  rcases exists_real_pos_lt_of_ereal_pos (lt_of_lt_of_le hsum liminf_le_limsup) with
    ⟨c, hc_pos, hc_lt⟩
  have hall : ∀ᶠ n in atTop, ∀ i : Fin R, logGrowthRatio (u i) n < ((c / 2 : ℝ) : EReal) :=
    eventually_all.mpr fun i ↦ eventually_lt_of_limsup_lt
      (lt_of_le_of_lt (hle i) (EReal.coe_pos.mpr (half_pos hc_pos)))
  rcases exists_nat_gt (4 * Real.log (R : ℝ) / c) with ⟨N₀, hN₀⟩
  have hbound : limsup (logGrowthRatio (fun n ↦ ∑ i, u i n)) atTop ≤ ((3 * c / 4 : ℝ) : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hall, eventually_ge_atTop (max N₀ 1)] with n hn_all hn
    rw [logGrowthRatio_apply, EReal.coe_le_coe_iff]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_of_max_le_right hn : 1 ≤ n)
    rcases Nat.eq_zero_or_pos (∑ i, u i n) with hS0 | hS_pos
    · rw [hS0, Nat.cast_zero, Real.log_zero, zero_div]; linarith
    · rcases Finset.exists_max_image Finset.univ (fun i : Fin R ↦ u i n)
        ⟨⟨0, hR⟩, Finset.mem_univ _⟩ with ⟨i₀, _, hmax⟩
      have hsum_le : ∑ i : Fin R, u i n ≤ R * u i₀ n :=
        (Finset.sum_le_sum fun i _ ↦ hmax i (Finset.mem_univ i)).trans (by simp)
      have hui_pos : 0 < u i₀ n := by
        by_contra! hu0; rw [Nat.le_zero.mp hu0, mul_zero] at hsum_le; omega
      have hlog_le : Real.log ((∑ i, u i n : ℕ) : ℝ) ≤
          Real.log (R : ℝ) + Real.log (u i₀ n : ℝ) := by
        calc Real.log ((∑ i, u i n : ℕ) : ℝ) ≤ Real.log ((R : ℝ) * (u i₀ n : ℝ)) :=
              Real.log_le_log (by exact_mod_cast hS_pos) (by exact_mod_cast hsum_le)
          _ = Real.log (R : ℝ) + Real.log (u i₀ n : ℝ) :=
              Real.log_mul (by exact_mod_cast (by omega : R ≠ 0)) (by exact_mod_cast hui_pos.ne')
      have hui_lt := EReal.coe_lt_coe_iff.mp (hn_all i₀)
      have hRn : Real.log (R : ℝ) / (n : ℝ) ≤ c / 4 := by
        rw [div_le_iff₀ hn_pos]
        have hN_le : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_left hn
        have h1 := (div_lt_iff₀ hc_pos).mp hN₀; nlinarith
      have hdiv : Real.log ((∑ i, u i n : ℕ) : ℝ) / (n : ℝ) ≤
          Real.log (R : ℝ) / (n : ℝ) + Real.log (u i₀ n : ℝ) / (n : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hlog_le hn_pos.le
      linarith
  have := EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le hc_lt hbound); linarith

end Asymptotics

/-! ### 4. Coprime Modular Congruences and Odd-Prime-Square Witt Divisibility -/

namespace Nat

/-- **Coprime Modular Congruence Above a Threshold**: if $\gcd(a, b) = 1$ and $b \ge 1$, then for
every target residue $r \in \mathbb{N}$ and threshold $N \in \mathbb{N}$, there exists $k \ge N$
such that $k a \equiv r \pmod{b}$. -/
theorem exists_ge_modEq_of_coprime {a b : ℕ} (hcop : a.Coprime b) (hb : 1 ≤ b) (r N : ℕ) :
    ∃ k ≥ N, k * a ≡ r [MOD b] := by
  have hinv : gcdA a b * (a : ℤ) + gcdB a b * (b : ℤ) = 1 := by
    have h := gcd_eq_gcd_ab a b; rw [hcop.gcd_eq_one, Nat.cast_one] at h; linarith
  set u : ℕ := ((r : ℤ) * gcdA a b % (b : ℤ)).toNat
  have hu_mod : ((u : ℤ)) = (r : ℤ) * gcdA a b % (b : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (by omega : b ≠ 0)))
  have hu_cong : ((u * a : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (b : ℤ)] := by
    rw [Nat.cast_mul, hu_mod, Int.ModEq]
    calc ((r : ℤ) * gcdA a b % (b : ℤ) * (a : ℤ)) % (b : ℤ)
        = ((r : ℤ) * gcdA a b * (a : ℤ)) % (b : ℤ) := by
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      _ = ((r : ℤ) * (1 - gcdB a b * (b : ℤ))) % (b : ℤ) := by
          congr 1; rw [mul_assoc, show gcdA a b * (a : ℤ) = 1 - gcdB a b * (b : ℤ) by linarith]
      _ = ((r : ℤ) + (-(r : ℤ) * gcdB a b) * (b : ℤ)) % (b : ℤ) := by congr 1; ring
      _ = (r : ℤ) % (b : ℤ) := Int.add_mul_emod_self_right _ _ _
  refine ⟨u + N * b, by nlinarith, ?_⟩
  have hshift : (u + N * b) * a ≡ u * a [MOD b] := by
    rw [add_mul, Nat.ModEq, mul_right_comm, mul_comm (N * a) b, Nat.add_mul_mod_self_left]
  exact hshift.trans (Int.natCast_modEq_iff.mp hu_cong)

end Nat

namespace FreeGroup

/-- **Odd-Prime-Square Witt Divisibility**: for every odd prime $p$ ($p \ne 2$), Witt's binary
necklace count $M_{p^2}(2) = \frac{1}{p^2}(2^{p^2} - 2^p)$ is divisible by $4$. -/
theorem four_dvd_wittNecklace_two_prime_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    4 ∣ wittNecklace 2 (p ^ 2) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hdiv : Nat.divisors (p ^ 2) = {1, p, p ^ 2} := by
    rw [Nat.divisors_prime_pow hp]
    ext d
    simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, by simp⟩
      · exact ⟨1, by decide, by simp⟩
      · exact ⟨2, by decide, by simp⟩
  have hnot_sqf : ¬ Squarefree (p ^ 2) := fun hsq ↦
    hp.ne_one (Nat.isUnit_iff.mp (hsq p (by rw [sq])))
  have hwittSum : wittSum 2 (p ^ 2) = (2 : ℤ) ^ (p ^ 2) - (2 : ℤ) ^ p := by
    have hp2_ne_one : p ^ 2 ≠ 1 := by nlinarith
    have hp2_ne_p : p ^ 2 ≠ p := by nlinarith
    rw [wittSum_def, hdiv, Finset.sum_insert (by simp [hp.ne_one.symm, hp2_ne_one.symm]),
      Finset.sum_pair hp2_ne_p.symm, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sqf,
      Nat.div_one, show p ^ 2 / p = p by rw [sq, Nat.mul_div_cancel _ hp.pos]]
    ring
  have hmul : (p ^ 2 : ℤ) * (wittNecklace 2 (p ^ 2) : ℤ) = (2 : ℤ) ^ (p ^ 2) - (2 : ℤ) ^ p := by
    have h := wittSum_eq_mul_wittNecklace 2 (p ^ 2)
    rw [hwittSum, Nat.cast_pow] at h; exact h.symm
  have hdvd_rhs : (4 : ℤ) ∣ (2 : ℤ) ^ (p ^ 2) - (2 : ℤ) ^ p :=
    dvd_sub
      ⟨(2 : ℤ) ^ (p ^ 2 - 2), by
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add,
          Nat.add_sub_of_le (by nlinarith : 2 ≤ p ^ 2)]⟩
      ⟨(2 : ℤ) ^ (p - 2), by
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add,
          Nat.add_sub_of_le (by omega : 2 ≤ p)]⟩
  have hdvd_nat : 4 ∣ p ^ 2 * wittNecklace 2 (p ^ 2) := by
    have hprod : (4 : ℤ) ∣ (p ^ 2 : ℤ) * (wittNecklace 2 (p ^ 2) : ℤ) := by rwa [hmul]
    exact_mod_cast hprod
  have hcop : Nat.Coprime 4 (p ^ 2) := by
    have hndvd : ¬ 2 ∣ p := fun h ↦ by omega
    simpa using (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hndvd).pow_left 2).pow_right 2
  exact hcop.dvd_of_dvd_mul_left hdvd_nat

/-- For every odd prime $p \ne 2$, Witt's binary necklace count at $p^2$ satisfies
$4 \le M_{p^2}(2)$. -/
theorem four_le_wittNecklace_two_prime_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    4 ≤ wittNecklace 2 (p ^ 2) := by
  have h1 : 1 ≤ wittNecklace 2 (p ^ 2) := one_le_wittNecklace le_rfl (pow_pos hp.pos 2)
  rcases four_dvd_wittNecklace_two_prime_sq hp hp2 with ⟨k, hk⟩
  omega

end FreeGroup
