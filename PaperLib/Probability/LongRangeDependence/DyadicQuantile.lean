module

public import PaperLib.Probability.SkorokhodSpace.CompactifiedReal

/-!
# Dehling–Taqqu Dyadic Quantile Partitions and Multi-Level Chaining on $D([-\infty, \infty])$

This module develops the Dehling–Taqqu dyadic quantile partition and multi-level chaining
framework on the compactified extended-real càdlàg space `ProbabilityTheory.CadlagEReal`
($D([-\infty, \infty])$). Given any monotone control function $\Lambda \in D([-\infty, \infty])$
with $\Lambda(-\infty) = 0$ and $\Lambda(\infty) \ge 0$, the level-$k$ dyadic quantile grid
$-\infty = x_{k, 0} \le x_{k, 1} \le \dots \le x_{k, 2^k} = \infty$ refines cleanly across levels,
bounds every half-open cell mass $\Lambda(x_{k, i+1}-) - \Lambda(x_{k, i})$ by
$\Lambda(\infty) / 2^k$, and yields a telescoping multi-level chaining decomposition and uniform
norm bound for arbitrary elements of `ProbabilityTheory.CadlagEReal`.

## Main declarations

- `ProbabilityTheory.dyadicQuantileEReal`, `ProbabilityTheory.dyadicQuantileEReal_def`,
  `ProbabilityTheory.dyadicQuantileEReal_zero`, `ProbabilityTheory.dyadicQuantileEReal_two_pow`,
  `ProbabilityTheory.dyadicQuantileEReal_of_ge`,
  `ProbabilityTheory.monotone_dyadicQuantileEReal`,
  `ProbabilityTheory.dyadicQuantileEReal_refine`:
  dyadic quantile partition points $x_{k, i} \in [-\infty, \infty]$ associated with a control
  function $\Lambda \in D([-\infty, \infty])$.
- `ProbabilityTheory.le_apply_dyadicQuantileEReal`,
  `ProbabilityTheory.leftLim_dyadicQuantileEReal_le`,
  `ProbabilityTheory.leftLim_sub_apply_dyadicQuantileEReal_le`,
  `ProbabilityTheory.apply_sub_apply_dyadicQuantileEReal_le`:
  right-continuity lower bound, left-limit upper bound, and $\Lambda(\infty) / 2^k$ cell-mass
  bounds for monotone controls $\Lambda$.
- `ProbabilityTheory.dyadicChainingIndex`, `ProbabilityTheory.dyadicChainingIndex_def`,
  `ProbabilityTheory.dyadicChainingIndex_lt`,
  `ProbabilityTheory.dyadicQuantileEReal_dyadicChainingIndex_le`,
  `ProbabilityTheory.lt_dyadicQuantileEReal_dyadicChainingIndex_succ`,
  `ProbabilityTheory.dyadicChainingIndex_succ_eq_or`,
  `ProbabilityTheory.dyadicQuantileEReal_chaining_mono`,
  `ProbabilityTheory.abs_dyadicChaining_step_le_sup`:
  chaining index $i_k(x) < 2^k$, binary refinement $i_{k+1}(x) \in \{2 i_k(x), 2 i_k(x) + 1\}$,
  and single-step chaining increment bound.
- `ProbabilityTheory.dyadicCellLeftIncrement`,
  `ProbabilityTheory.dyadicCellLeftIncrement_def`,
  `ProbabilityTheory.dyadicCellLeftIncrement_add`,
  `ProbabilityTheory.dyadicCellLeftIncrement_sub`,
  `ProbabilityTheory.dyadicCellLeftIncrement_smul`,
  `ProbabilityTheory.dyadicCellLeftIncrement_nonneg_of_monotone`,
  `ProbabilityTheory.sub_le_dyadicCellLeftIncrement_of_monotone`,
  `ProbabilityTheory.dyadicCellLeftIncrement_le_apply_sub`,
  `ProbabilityTheory.sum_dyadicCellLeftIncrement_le`,
  `ProbabilityTheory.dyadicCellLeftIncrement_control_le`:
  left-limit cell increments $f(x_{k, i+1}-) - f(x_{k, i})$ on non-empty half-open cells
  $[x_{k, i}, x_{k, i+1})$, linearity, monotonicity bounds, telescoping sum bound, and
  $\Lambda(\infty) / 2^k$ control-mass bound.
- `ProbabilityTheory.apply_eq_sum_dyadicChainingIndex_add_sub`,
  `ProbabilityTheory.norm_le_of_dyadicChaining`:
  multi-level telescoping chaining identity and uniform norm bound on `CadlagEReal`.
- `ProbabilityTheory.unitRampCadlagEReal`,
  `ProbabilityTheory.dyadicQuantileEReal_unitRamp_eq`,
  `ProbabilityTheory.dyadicCellLeftIncrement_unitRamp_eq`,
  `ProbabilityTheory.not_apply_sub_apply_dyadicQuantileEReal_le_without_monotone`:
  nontrivial witnesses on the continuous unit-ramp CDF and a counterexample showing failure of
  the cell-mass bound without monotonicity.
-/

@[expose] public section

namespace ProbabilityTheory

open Filter Set Topology

/-! ### 1. Dyadic Quantile Partition on `[-\infty, \infty]` -/

section DyadicQuantile

/-- The $i$-th level-$k$ dyadic quantile point $x_{k, i} \in [-\infty, \infty]$ associated with
a control function $\Lambda \in D([-\infty, \infty])$: $-\infty$ for $i = 0$, $+\infty$ for
$i \ge 2^k$, and $\inf \{x \in [-\infty, \infty] \mid (i / 2^k) \Lambda(\infty) \le \Lambda(x)\}$
for $0 < i < 2^k$. -/
noncomputable def dyadicQuantileEReal (Λ : CadlagEReal) (k i : ℕ) : EReal :=
  if i = 0 then ⊥
  else if 2 ^ k ≤ i then ⊤
  else sInf {x : EReal | (i : ℝ) / (2 : ℝ) ^ k * Λ ⊤ ≤ Λ x}

lemma dyadicQuantileEReal_def (Λ : CadlagEReal) (k i : ℕ) :
    dyadicQuantileEReal Λ k i =
      if i = 0 then ⊥
      else if 2 ^ k ≤ i then ⊤
      else sInf {x : EReal | (i : ℝ) / (2 : ℝ) ^ k * Λ ⊤ ≤ Λ x} :=
  rfl

@[simp, grind =]
lemma dyadicQuantileEReal_zero (Λ : CadlagEReal) (k : ℕ) :
    dyadicQuantileEReal Λ k 0 = ⊥ := by
  simp [dyadicQuantileEReal]

lemma dyadicQuantileEReal_of_ge (Λ : CadlagEReal) {k i : ℕ} (hi : 2 ^ k ≤ i) :
    dyadicQuantileEReal Λ k i = ⊤ := by
  have hi0 : i ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos k) hi)
  simp [dyadicQuantileEReal, hi0, hi]

@[simp, grind =]
lemma dyadicQuantileEReal_two_pow (Λ : CadlagEReal) (k : ℕ) :
    dyadicQuantileEReal Λ k (2 ^ k) = ⊤ :=
  dyadicQuantileEReal_of_ge Λ le_rfl

lemma dyadicQuantileEReal_of_pos_of_lt (Λ : CadlagEReal) {k i : ℕ} (hi0 : 0 < i)
    (hi : i < 2 ^ k) :
    dyadicQuantileEReal Λ k i = sInf {x : EReal | (i : ℝ) / (2 : ℝ) ^ k * Λ ⊤ ≤ Λ x} := by
  simp [dyadicQuantileEReal, hi0.ne', not_le.mpr hi]

/-- For a control function $\Lambda \in D([-\infty, \infty])$ with $\Lambda(\infty) \ge 0$, the
level-$k$ dyadic quantile grid $i \mapsto x_{k, i}$ is monotone on $\mathbb{N}$. -/
theorem monotone_dyadicQuantileEReal (Λ : CadlagEReal) (hΛtop : 0 ≤ Λ ⊤) (k : ℕ) :
    Monotone (dyadicQuantileEReal Λ k) := by
  intro i j hij
  by_cases hi0 : i = 0
  · subst hi0; simp
  by_cases hj : 2 ^ k ≤ j
  · simp [dyadicQuantileEReal_of_ge Λ hj]
  have hjlt : j < 2 ^ k := not_le.mp hj
  have hilt : i < 2 ^ k := lt_of_le_of_lt hij hjlt
  have hj0 : 0 < j := lt_of_lt_of_le (Nat.pos_of_ne_zero hi0) hij
  rw [dyadicQuantileEReal_of_pos_of_lt Λ (Nat.pos_of_ne_zero hi0) hilt,
    dyadicQuantileEReal_of_pos_of_lt Λ hj0 hjlt]
  refine sInf_le_sInf fun x hx ↦ ?_
  have hratio : (i : ℝ) / (2 : ℝ) ^ k ≤ (j : ℝ) / (2 : ℝ) ^ k :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_right hratio hΛtop) hx

/-- Dyadic refinement identity: level $k + 1$ at even index $2 i$ coincides with level $k$ at
index $i$. -/
@[simp, grind =]
theorem dyadicQuantileEReal_refine (Λ : CadlagEReal) (k i : ℕ) :
    dyadicQuantileEReal Λ (k + 1) (2 * i) = dyadicQuantileEReal Λ k i := by
  by_cases hi0 : i = 0
  · subst hi0; simp
  by_cases hi : 2 ^ k ≤ i
  · have h2 : 2 ^ (k + 1) ≤ 2 * i := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hi
    rw [dyadicQuantileEReal_of_ge Λ h2, dyadicQuantileEReal_of_ge Λ hi]
  · have hilt : i < 2 ^ k := not_le.mp hi
    have h2lt : 2 * i < 2 ^ (k + 1) := by rw [pow_succ']; omega
    have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
    have h2_pos : 0 < 2 * i := by omega
    rw [dyadicQuantileEReal_of_pos_of_lt Λ h2_pos h2lt,
      dyadicQuantileEReal_of_pos_of_lt Λ hi_pos hilt]
    congr 1
    ext x
    simp only [mem_ofPred_eq]
    have hfrac : ((2 * i : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) = (i : ℝ) / (2 : ℝ) ^ k := by
      push_cast
      rw [pow_succ']
      field_simp
    rw [hfrac]

private lemma nhdsGT_neBot_ereal {x : EReal} (hx : x ≠ ⊤) : (𝓝[>] x).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hmem : (∅ : Set EReal) ∈ 𝓝[>] x := by rw [hbot]; trivial
  rcases (mem_nhdsGT_iff_exists_Ioo_subset' (lt_top_iff_ne_top.mpr hx)).mp hmem with ⟨b, hxb, hb⟩
  obtain ⟨y, hxy, hyb⟩ := exists_between (mem_Ioi.mp hxb)
  exact hb ⟨hxy, hyb⟩

private lemma nhdsLT_neBot_ereal {x : EReal} (hx : x ≠ ⊥) : (𝓝[<] x).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hmem : (∅ : Set EReal) ∈ 𝓝[<] x := by rw [hbot]; trivial
  rcases (mem_nhdsLT_iff_exists_Ioo_subset' (bot_lt_iff_ne_bot.mpr hx)).mp hmem with ⟨a, hax, ha⟩
  obtain ⟨y, hay, hyx⟩ := exists_between (mem_Iio.mp hax)
  exact ha ⟨hay, hyx⟩

private lemma apply_le_leftLim_of_monotone {f : CadlagEReal} (hf : Monotone f) {x y : EReal}
    (hxy : x < y) : f x ≤ f.leftLim y := by
  have hy : y ≠ ⊥ := ne_bot_of_gt hxy
  have hne : (𝓝[<] y).NeBot := nhdsLT_neBot_ereal hy
  refine ge_of_tendsto (f.tendsto_leftLim hy) ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hxy)] with z hz
  exact hf (le_of_lt (mem_Ioi.mp hz))

/-- Right-continuity lower bound at every dyadic quantile point: for monotone
$\Lambda \in D([-\infty, \infty])$ with $\Lambda(-\infty) = 0$ and $\Lambda(\infty) \ge 0$,
$(i / 2^k) \Lambda(\infty) \le \Lambda(x_{k, i})$ whenever $i \le 2^k$. -/
theorem le_apply_dyadicQuantileEReal {Λ : CadlagEReal} (hmono : Monotone Λ)
    (hbot : Λ ⊥ = 0) (htop : 0 ≤ Λ ⊤) {k i : ℕ} (hi : i ≤ 2 ^ k) :
    (i : ℝ) / (2 : ℝ) ^ k * Λ ⊤ ≤ Λ (dyadicQuantileEReal Λ k i) := by
  by_cases hi0 : i = 0
  · subst hi0; simp [hbot]
  by_cases hieq : i = 2 ^ k
  · subst hieq
    rw [dyadicQuantileEReal_two_pow, show ((2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k = 1 by
      push_cast; exact div_self (by positivity), one_mul]
  rw [dyadicQuantileEReal_of_pos_of_lt Λ (Nat.pos_of_ne_zero hi0) (lt_of_le_of_ne hi hieq)]
  set q : EReal := sInf {x : EReal | (i : ℝ) / (2 : ℝ) ^ k * Λ ⊤ ≤ Λ x}
  by_cases hqtop : q = ⊤
  · rw [hqtop]
    exact mul_le_of_le_one_left htop (by rw [div_le_one (by positivity)]; exact_mod_cast hi)
  · have hne : (𝓝[>] q).NeBot := nhdsGT_neBot_ereal hqtop
    refine ge_of_tendsto (Λ.isCadlag.tendsto_nhdsGT hqtop) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨z, hzS, hzy⟩ := sInf_lt_iff.mp (mem_Ioi.mp hy)
    exact le_trans hzS (hmono hzy.le)

/-- Left-limit upper bound at every dyadic quantile point: for monotone
$\Lambda \in D([-\infty, \infty])$ with $\Lambda(-\infty) = 0$ and $\Lambda(\infty) \ge 0$,
$\Lambda(x_{k, i}-) \le (i / 2^k) \Lambda(\infty)$ for all $k, i \in \mathbb{N}$. -/
theorem leftLim_dyadicQuantileEReal_le {Λ : CadlagEReal} (hmono : Monotone Λ)
    (hbot : Λ ⊥ = 0) (htop : 0 ≤ Λ ⊤) (k i : ℕ) :
    Λ.leftLim (dyadicQuantileEReal Λ k i) ≤ (i : ℝ) / (2 : ℝ) ^ k * Λ ⊤ := by
  by_cases hi0 : i = 0
  · subst hi0; simp [hbot]
  by_cases hi : 2 ^ k ≤ i
  · rw [dyadicQuantileEReal_of_ge Λ hi]
    exact (Λ.leftLim_le_apply hmono ⊤).trans
      (le_mul_of_one_le_left htop (by rw [one_le_div (by positivity)]; exact_mod_cast hi))
  rw [dyadicQuantileEReal_of_pos_of_lt Λ (Nat.pos_of_ne_zero hi0) (not_le.mp hi)]
  set q : EReal := sInf {x : EReal | (i : ℝ) / (2 : ℝ) ^ k * Λ ⊤ ≤ Λ x}
  by_cases hqbot : q = ⊥
  · rw [hqbot, CadlagEReal.leftLim_bot, hbot]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg i) (by positivity)) htop
  · have hne : (𝓝[<] q).NeBot := nhdsLT_neBot_ereal hqbot
    refine le_of_tendsto (Λ.tendsto_leftLim hqbot) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    by_contra hnot
    exact not_le_of_gt (mem_Iio.mp hy) (sInf_le (le_of_lt (not_le.mp hnot)))

/-- Cell-mass bound at left limits (Dehling–Taqqu / Tewes): for monotone
$\Lambda \in D([-\infty, \infty])$ with $\Lambda(-\infty) = 0$ and $\Lambda(\infty) \ge 0$,
$\Lambda(x_{k, i+1}-) - \Lambda(x_{k, i}) \le \Lambda(\infty) / 2^k$ for all $i < 2^k$. -/
theorem leftLim_sub_apply_dyadicQuantileEReal_le {Λ : CadlagEReal} (hmono : Monotone Λ)
    (hbot : Λ ⊥ = 0) (htop : 0 ≤ Λ ⊤) {k i : ℕ} (hi : i < 2 ^ k) :
    Λ.leftLim (dyadicQuantileEReal Λ k (i + 1)) - Λ (dyadicQuantileEReal Λ k i) ≤
      Λ ⊤ / (2 : ℝ) ^ k := by
  have h1 := leftLim_dyadicQuantileEReal_le hmono hbot htop k (i + 1)
  have h2 := le_apply_dyadicQuantileEReal hmono hbot htop hi.le
  have hsub : ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k * Λ ⊤ - (i : ℝ) / (2 : ℝ) ^ k * Λ ⊤ =
      Λ ⊤ / (2 : ℝ) ^ k := by push_cast; ring
  linarith

/-- Pointwise cell-mass bound inside each half-open dyadic cell $[x_{k, i}, x_{k, i+1})$:
for monotone $\Lambda \in D([-\infty, \infty])$ with $\Lambda(-\infty) = 0$ and
$\Lambda(\infty) \ge 0$, every $x < x_{k, i+1}$ satisfies
$\Lambda(x) - \Lambda(x_{k, i}) \le \Lambda(\infty) / 2^k$. -/
theorem apply_sub_apply_dyadicQuantileEReal_le {Λ : CadlagEReal} (hmono : Monotone Λ)
    (hbot : Λ ⊥ = 0) (htop : 0 ≤ Λ ⊤) {k i : ℕ} (hi : i < 2 ^ k) {x : EReal}
    (hx_lt : x < dyadicQuantileEReal Λ k (i + 1)) :
    Λ x - Λ (dyadicQuantileEReal Λ k i) ≤ Λ ⊤ / (2 : ℝ) ^ k := by
  linarith [apply_le_leftLim_of_monotone hmono hx_lt,
    leftLim_sub_apply_dyadicQuantileEReal_le hmono hbot htop hi]

end DyadicQuantile

/-! ### 2. Dyadic Chaining Index and Binary Refinement -/

section DyadicChainingIndex

/-- The level-$k$ dyadic chaining index $i_k(x) \in \{0, \dots, 2^k - 1\}$: the largest index
$i < 2^k$ satisfying $x_{k, i} \le x$. -/
noncomputable def dyadicChainingIndex (Λ : CadlagEReal) (k : ℕ) (x : EReal) : ℕ := by
  classical
  exact ((Finset.range (2 ^ k)).filter (fun i ↦ dyadicQuantileEReal Λ k i ≤ x)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.two_pow_pos k), by simp⟩⟩

lemma dyadicChainingIndex_def (Λ : CadlagEReal) (k : ℕ) (x : EReal) :
    dyadicChainingIndex Λ k x =
      @Finset.max' ℕ _ ((Finset.range (2 ^ k)).filter (fun i ↦ dyadicQuantileEReal Λ k i ≤ x))
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.two_pow_pos k), by simp⟩⟩ := by
  classical
  rfl

/-- Every level-$k$ chaining index satisfies $i_k(x) < 2^k$. -/
lemma dyadicChainingIndex_lt (Λ : CadlagEReal) (k : ℕ) (x : EReal) :
    dyadicChainingIndex Λ k x < 2 ^ k := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.range (2 ^ k)).filter (fun i ↦ dyadicQuantileEReal Λ k i ≤ x))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.two_pow_pos k), by simp⟩⟩
  exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1

@[simp, grind =]
lemma dyadicChainingIndex_zero (Λ : CadlagEReal) (x : EReal) :
    dyadicChainingIndex Λ 0 x = 0 :=
  Nat.lt_one_iff.mp (by simpa using dyadicChainingIndex_lt Λ 0 x)

/-- Lower bracket of the level-$k$ chaining cell: $x_{k, i_k(x)} \le x$ for all
$x \in [-\infty, \infty]$. -/
lemma dyadicQuantileEReal_dyadicChainingIndex_le (Λ : CadlagEReal) (k : ℕ) (x : EReal) :
    dyadicQuantileEReal Λ k (dyadicChainingIndex Λ k x) ≤ x := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.range (2 ^ k)).filter (fun i ↦ dyadicQuantileEReal Λ k i ≤ x))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.two_pow_pos k), by simp⟩⟩
  exact (Finset.mem_filter.mp hmem).2

/-- Maximality of the level-$k$ chaining index: any $i < 2^k$ with $x_{k, i} \le x$ satisfies
$i \le i_k(x)$. -/
lemma le_dyadicChainingIndex_of_le (Λ : CadlagEReal) {k i : ℕ} (hi : i < 2 ^ k) {x : EReal}
    (hx : dyadicQuantileEReal Λ k i ≤ x) :
    i ≤ dyadicChainingIndex Λ k x := by
  classical
  exact Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hx⟩)

/-- Upper bracket of the level-$k$ chaining cell: for every $x \neq \infty$,
$x < x_{k, i_k(x) + 1}$. -/
lemma lt_dyadicQuantileEReal_dyadicChainingIndex_succ (Λ : CadlagEReal) (k : ℕ) {x : EReal}
    (hx : x ≠ ⊤) :
    x < dyadicQuantileEReal Λ k (dyadicChainingIndex Λ k x + 1) := by
  set r := dyadicChainingIndex Λ k x
  by_cases hlt : r + 1 < 2 ^ k
  · by_contra hnot
    have hle : dyadicQuantileEReal Λ k (r + 1) ≤ x := le_of_not_gt hnot
    have hge : r + 1 ≤ r := le_dyadicChainingIndex_of_le Λ hlt hle
    omega
  · have hge : 2 ^ k ≤ r + 1 := not_lt.mp hlt
    rw [dyadicQuantileEReal_of_ge Λ hge]
    exact lt_top_iff_ne_top.mpr hx

/-- Characterization of the level-$k$ chaining index for $x \neq \infty$ when
$\Lambda(\infty) \ge 0$: $i = i_k(x)$ iff $i < 2^k$ and $x_{k, i} \le x < x_{k, i + 1}$. -/
lemma dyadicChainingIndex_eq_iff {Λ : CadlagEReal} (hΛtop : 0 ≤ Λ ⊤) (k i : ℕ) {x : EReal}
    (hx : x ≠ ⊤) :
    dyadicChainingIndex Λ k x = i ↔
      i < 2 ^ k ∧ dyadicQuantileEReal Λ k i ≤ x ∧ x < dyadicQuantileEReal Λ k (i + 1) := by
  constructor
  · rintro rfl
    exact ⟨dyadicChainingIndex_lt Λ k x,
      dyadicQuantileEReal_dyadicChainingIndex_le Λ k x,
      lt_dyadicQuantileEReal_dyadicChainingIndex_succ Λ k hx⟩
  · rintro ⟨hi, hlo, hhi⟩
    have h1 : i ≤ dyadicChainingIndex Λ k x := le_dyadicChainingIndex_of_le Λ hi hlo
    have h2 : dyadicChainingIndex Λ k x ≤ i := by
      by_contra hnot
      have hsucc : i + 1 ≤ dyadicChainingIndex Λ k x := Nat.succ_le_of_lt (not_le.mp hnot)
      have hle : dyadicQuantileEReal Λ k (i + 1) ≤ x :=
        (monotone_dyadicQuantileEReal Λ hΛtop k hsucc).trans
          (dyadicQuantileEReal_dyadicChainingIndex_le Λ k x)
      exact not_le_of_gt hhi hle
    exact le_antisymm h2 h1

/-- Binary refinement relation between consecutive levels: for every $x \in [-\infty, \infty]$
and every control with $\Lambda(\infty) \ge 0$,
$i_{k+1}(x) \in \{2 i_k(x), 2 i_k(x) + 1\}$. -/
theorem dyadicChainingIndex_succ_eq_or {Λ : CadlagEReal} (hΛtop : 0 ≤ Λ ⊤) (k : ℕ) (x : EReal) :
    dyadicChainingIndex Λ (k + 1) x = 2 * dyadicChainingIndex Λ k x ∨
      dyadicChainingIndex Λ (k + 1) x = 2 * dyadicChainingIndex Λ k x + 1 := by
  set r := dyadicChainingIndex Λ k x
  have hr_lt : r < 2 ^ k := dyadicChainingIndex_lt Λ k x
  have h2r_lt : 2 * r < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have hlo : 2 * r ≤ dyadicChainingIndex Λ (k + 1) x := by
    refine le_dyadicChainingIndex_of_le Λ h2r_lt ?_
    rw [dyadicQuantileEReal_refine]
    exact dyadicQuantileEReal_dyadicChainingIndex_le Λ k x
  have hhi : dyadicChainingIndex Λ (k + 1) x ≤ 2 * r + 1 := by
    by_cases hx : x = ⊤
    · subst hx
      have hrt : r = 2 ^ k - 1 := by
        have hlt_pow : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos
        have hge : 2 ^ k - 1 ≤ r := le_dyadicChainingIndex_of_le Λ hlt_pow le_top
        omega
      have hsucc_lt : dyadicChainingIndex Λ (k + 1) ⊤ < 2 ^ (k + 1) :=
        dyadicChainingIndex_lt Λ (k + 1) ⊤
      rw [pow_succ'] at hsucc_lt
      omega
    · by_contra hnot
      have h2r2 : 2 * (r + 1) ≤ dyadicChainingIndex Λ (k + 1) x := by omega
      have hle : dyadicQuantileEReal Λ k (r + 1) ≤ x := by
        rw [← dyadicQuantileEReal_refine Λ k (r + 1)]
        exact (monotone_dyadicQuantileEReal Λ hΛtop (k + 1) h2r2).trans
          (dyadicQuantileEReal_dyadicChainingIndex_le Λ (k + 1) x)
      exact not_le_of_gt (lt_dyadicQuantileEReal_dyadicChainingIndex_succ Λ k hx) hle
  omega

/-- Monotonicity of the chained quantile sequence $k \mapsto x_{k, i_k(x)}$. -/
lemma dyadicQuantileEReal_chaining_mono {Λ : CadlagEReal} (hΛtop : 0 ≤ Λ ⊤) (x : EReal) :
    Monotone (fun k ↦ dyadicQuantileEReal Λ k (dyadicChainingIndex Λ k x)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases dyadicChainingIndex_succ_eq_or hΛtop k x with h | h
  · rw [h, dyadicQuantileEReal_refine]
  · rw [h]
    have hstep := monotone_dyadicQuantileEReal Λ hΛtop (k + 1)
      (Nat.le_succ (2 * dyadicChainingIndex Λ k x))
    rwa [dyadicQuantileEReal_refine] at hstep

/-- Each level-$k$ chaining step $f(x_{k+1, i_{k+1}(x)}) - f(x_{k, i_k(x)})$ is either $0$ or
an adjacent level-$(k+1)$ increment $f(x_{k+1, 2r+1}) - f(x_{k+1, 2r})$ with $r = i_k(x) < 2^k$. -/
lemma dyadicChaining_step_eq_zero_or {Λ : CadlagEReal} (hΛtop : 0 ≤ Λ ⊤) (f : CadlagEReal)
    (k : ℕ) (x : EReal) :
    f (dyadicQuantileEReal Λ (k + 1) (dyadicChainingIndex Λ (k + 1) x)) -
        f (dyadicQuantileEReal Λ k (dyadicChainingIndex Λ k x)) = 0 ∨
      f (dyadicQuantileEReal Λ (k + 1) (dyadicChainingIndex Λ (k + 1) x)) -
        f (dyadicQuantileEReal Λ k (dyadicChainingIndex Λ k x)) =
      f (dyadicQuantileEReal Λ (k + 1) (2 * dyadicChainingIndex Λ k x + 1)) -
        f (dyadicQuantileEReal Λ (k + 1) (2 * dyadicChainingIndex Λ k x)) := by
  rcases dyadicChainingIndex_succ_eq_or hΛtop k x with h | h
  · left; rw [h, dyadicQuantileEReal_refine, sub_self]
  · right; rw [h, dyadicQuantileEReal_refine]

/-- Pointwise bound on a level-$k$ chaining step by the maximum over even-indexed level-$(k+1)$
adjacent increments. -/
theorem abs_dyadicChaining_step_le_sup {Λ : CadlagEReal} (hΛtop : 0 ≤ Λ ⊤) (f : CadlagEReal)
    (k : ℕ) (x : EReal) :
    |f (dyadicQuantileEReal Λ (k + 1) (dyadicChainingIndex Λ (k + 1) x)) -
        f (dyadicQuantileEReal Λ k (dyadicChainingIndex Λ k x))| ≤
      (Finset.range (2 ^ k)).sup' (Finset.nonempty_range_iff.mpr (Nat.two_pow_pos k).ne')
        (fun r ↦ |f (dyadicQuantileEReal Λ (k + 1) (2 * r + 1)) -
          f (dyadicQuantileEReal Λ (k + 1) (2 * r))|) := by
  have hmem : dyadicChainingIndex Λ k x ∈ Finset.range (2 ^ k) :=
    Finset.mem_range.mpr (dyadicChainingIndex_lt Λ k x)
  rcases dyadicChaining_step_eq_zero_or hΛtop f k x with h | h
  · rw [h, abs_zero]
    exact le_trans (abs_nonneg _) (Finset.le_sup'
      (f := fun r ↦ |f (dyadicQuantileEReal Λ (k + 1) (2 * r + 1)) -
        f (dyadicQuantileEReal Λ (k + 1) (2 * r))|) hmem)
  · rw [h]
    exact Finset.le_sup'
      (f := fun r ↦ |f (dyadicQuantileEReal Λ (k + 1) (2 * r + 1)) -
        f (dyadicQuantileEReal Λ (k + 1) (2 * r))|) hmem

end DyadicChainingIndex

/-! ### 3. Dyadic Cell Left-Limit Increments -/

section DyadicCellLeftIncrement

/-- The left-limit increment of $f \in D([-\infty, \infty])$ across the $i$-th level-$k$ dyadic
cell $[x_{k, i}, x_{k, i+1})$: equal to $f(x_{k, i+1}-) - f(x_{k, i})$ when $x_{k, i} < x_{k, i+1}$,
and $0$ on degenerate (empty) cells where $x_{k, i} \ge x_{k, i+1}$. -/
noncomputable def dyadicCellLeftIncrement (Λ f : CadlagEReal) (k i : ℕ) : ℝ :=
  if dyadicQuantileEReal Λ k i < dyadicQuantileEReal Λ k (i + 1) then
    f.leftLim (dyadicQuantileEReal Λ k (i + 1)) - f (dyadicQuantileEReal Λ k i)
  else 0

lemma dyadicCellLeftIncrement_def (Λ f : CadlagEReal) (k i : ℕ) :
    dyadicCellLeftIncrement Λ f k i =
      if dyadicQuantileEReal Λ k i < dyadicQuantileEReal Λ k (i + 1) then
        f.leftLim (dyadicQuantileEReal Λ k (i + 1)) - f (dyadicQuantileEReal Λ k i)
      else 0 :=
  rfl

@[simp, grind =]
lemma dyadicCellLeftIncrement_zero (Λ : CadlagEReal) (k i : ℕ) :
    dyadicCellLeftIncrement Λ 0 k i = 0 := by
  simp [dyadicCellLeftIncrement]

@[simp, grind =]
lemma dyadicCellLeftIncrement_const (Λ : CadlagEReal) (c : ℝ) (k i : ℕ) :
    dyadicCellLeftIncrement Λ (CadlagEReal.const c) k i = 0 := by
  simp [dyadicCellLeftIncrement]

lemma dyadicCellLeftIncrement_of_lt (Λ f : CadlagEReal) {k i : ℕ}
    (hlt : dyadicQuantileEReal Λ k i < dyadicQuantileEReal Λ k (i + 1)) :
    dyadicCellLeftIncrement Λ f k i =
      f.leftLim (dyadicQuantileEReal Λ k (i + 1)) - f (dyadicQuantileEReal Λ k i) := by
  simp [dyadicCellLeftIncrement, hlt]

lemma dyadicCellLeftIncrement_of_ge (Λ f : CadlagEReal) {k i : ℕ}
    (hge : dyadicQuantileEReal Λ k (i + 1) ≤ dyadicQuantileEReal Λ k i) :
    dyadicCellLeftIncrement Λ f k i = 0 := by
  simp [dyadicCellLeftIncrement, not_lt.mpr hge]

/-- Additivity of `dyadicCellLeftIncrement` in the function argument. -/
lemma dyadicCellLeftIncrement_add (Λ f g : CadlagEReal) (k i : ℕ) :
    dyadicCellLeftIncrement Λ (f + g) k i =
      dyadicCellLeftIncrement Λ f k i + dyadicCellLeftIncrement Λ g k i := by
  unfold dyadicCellLeftIncrement
  split_ifs
  · rw [CadlagEReal.leftLim_add, CadlagEReal.coe_add, Pi.add_apply]
    ring
  · ring

/-- Subtraction law for `dyadicCellLeftIncrement` in the function argument. -/
lemma dyadicCellLeftIncrement_sub (Λ f g : CadlagEReal) (k i : ℕ) :
    dyadicCellLeftIncrement Λ (f - g) k i =
      dyadicCellLeftIncrement Λ f k i - dyadicCellLeftIncrement Λ g k i := by
  unfold dyadicCellLeftIncrement
  split_ifs
  · rw [CadlagEReal.leftLim_sub, CadlagEReal.coe_sub, Pi.sub_apply]
    ring
  · ring

/-- Scalar multiplication law for `dyadicCellLeftIncrement` in the function argument. -/
lemma dyadicCellLeftIncrement_smul (Λ : CadlagEReal) (c : ℝ) (f : CadlagEReal) (k i : ℕ) :
    dyadicCellLeftIncrement Λ (c • f) k i = c * dyadicCellLeftIncrement Λ f k i := by
  unfold dyadicCellLeftIncrement
  split_ifs
  · rw [CadlagEReal.leftLim_smul, CadlagEReal.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · ring

/-- For any monotone $f \in D([-\infty, \infty])$ and any point $x \in [x_{k, i}, x_{k, i+1})$,
$f(x) - f(x_{k, i}) \le \mathrm{dyadicCellLeftIncrement}\,\Lambda\,f\,k\,i$. -/
theorem sub_le_dyadicCellLeftIncrement_of_monotone (Λ : CadlagEReal) {f : CadlagEReal}
    (hf : Monotone f) {k i : ℕ} {x : EReal}
    (hx_ge : dyadicQuantileEReal Λ k i ≤ x)
    (hx_lt : x < dyadicQuantileEReal Λ k (i + 1)) :
    f x - f (dyadicQuantileEReal Λ k i) ≤ dyadicCellLeftIncrement Λ f k i := by
  rw [dyadicCellLeftIncrement_of_lt Λ f (lt_of_le_of_lt hx_ge hx_lt)]
  linarith [apply_le_leftLim_of_monotone hf hx_lt]

/-- Nonnegativity of `dyadicCellLeftIncrement` for any monotone $f \in D([-\infty, \infty])$. -/
theorem dyadicCellLeftIncrement_nonneg_of_monotone (Λ : CadlagEReal) {f : CadlagEReal}
    (hf : Monotone f) (k i : ℕ) :
    0 ≤ dyadicCellLeftIncrement Λ f k i := by
  by_cases hlt : dyadicQuantileEReal Λ k i < dyadicQuantileEReal Λ k (i + 1)
  · linarith [sub_le_dyadicCellLeftIncrement_of_monotone Λ hf le_rfl hlt]
  · rw [dyadicCellLeftIncrement_of_ge Λ f (not_lt.mp hlt)]

/-- For monotone $f \in D([-\infty, \infty])$ and $\Lambda(\infty) \ge 0$, every cell left-limit
increment is bounded above by the full cell increment $f(x_{k, i+1}) - f(x_{k, i})$. -/
theorem dyadicCellLeftIncrement_le_apply_sub {Λ : CadlagEReal} (hΛtop : 0 ≤ Λ ⊤)
    {f : CadlagEReal} (hf : Monotone f) (k i : ℕ) :
    dyadicCellLeftIncrement Λ f k i ≤
      f (dyadicQuantileEReal Λ k (i + 1)) - f (dyadicQuantileEReal Λ k i) := by
  by_cases hlt : dyadicQuantileEReal Λ k i < dyadicQuantileEReal Λ k (i + 1)
  · rw [dyadicCellLeftIncrement_of_lt Λ f hlt]
    linarith [f.leftLim_le_apply hf (dyadicQuantileEReal Λ k (i + 1))]
  · rw [dyadicCellLeftIncrement_of_ge Λ f (not_lt.mp hlt)]
    exact sub_nonneg.mpr (hf (monotone_dyadicQuantileEReal Λ hΛtop k (Nat.le_succ i)))

/-- Telescoping total-mass bound: for monotone $f \in D([-\infty, \infty])$ and
$\Lambda(\infty) \ge 0$, the sum of all level-$k$ cell left-limit increments is bounded above by
$f(\infty) - f(-\infty)$. -/
theorem sum_dyadicCellLeftIncrement_le {Λ : CadlagEReal} (hΛtop : 0 ≤ Λ ⊤)
    {f : CadlagEReal} (hf : Monotone f) (k : ℕ) :
    ∑ i ∈ Finset.range (2 ^ k), dyadicCellLeftIncrement Λ f k i ≤ f ⊤ - f ⊥ := by
  calc
    ∑ i ∈ Finset.range (2 ^ k), dyadicCellLeftIncrement Λ f k i
        ≤ ∑ i ∈ Finset.range (2 ^ k),
            (f (dyadicQuantileEReal Λ k (i + 1)) - f (dyadicQuantileEReal Λ k i)) :=
      Finset.sum_le_sum fun i _ ↦ dyadicCellLeftIncrement_le_apply_sub hΛtop hf k i
    _ = f (dyadicQuantileEReal Λ k (2 ^ k)) - f (dyadicQuantileEReal Λ k 0) :=
      Finset.sum_range_sub (fun i ↦ f (dyadicQuantileEReal Λ k i)) (2 ^ k)
    _ = f ⊤ - f ⊥ := by simp

/-- Self-control cell-mass bound: for monotone $\Lambda \in D([-\infty, \infty])$ with
$\Lambda(-\infty) = 0$ and $\Lambda(\infty) \ge 0$, every level-$k$ cell has
$\mathrm{dyadicCellLeftIncrement}\,\Lambda\,\Lambda\,k\,i \le \Lambda(\infty) / 2^k$. -/
theorem dyadicCellLeftIncrement_control_le {Λ : CadlagEReal} (hmono : Monotone Λ)
    (hbot : Λ ⊥ = 0) (htop : 0 ≤ Λ ⊤) {k i : ℕ} (hi : i < 2 ^ k) :
    dyadicCellLeftIncrement Λ Λ k i ≤ Λ ⊤ / (2 : ℝ) ^ k := by
  by_cases hlt : dyadicQuantileEReal Λ k i < dyadicQuantileEReal Λ k (i + 1)
  · rw [dyadicCellLeftIncrement_of_lt Λ Λ hlt]
    exact leftLim_sub_apply_dyadicQuantileEReal_le hmono hbot htop hi
  · rw [dyadicCellLeftIncrement_of_ge Λ Λ (not_lt.mp hlt)]
    exact div_nonneg htop (by positivity)

end DyadicCellLeftIncrement

/-! ### 4. Multi-Level Telescoping Decomposition and Uniform Norm Bound -/

section MultiLevelChaining

/-- Multi-level telescoping identity on `CadlagEReal` (Dehling–Taqqu / Tewes): for any
$f, \Lambda \in D([-\infty, \infty])$, any depth $K \in \mathbb{N}$, and any
$x \in [-\infty, \infty]$,
$f(x) = f(-\infty) + \sum_{k < K} (f(x_{k+1, i_{k+1}(x)}) - f(x_{k, i_k(x)}))
  + (f(x) - f(x_{K, i_K(x)}))$. -/
theorem apply_eq_sum_dyadicChainingIndex_add_sub (Λ f : CadlagEReal) (K : ℕ) (x : EReal) :
    f x = f ⊥ +
      (∑ k ∈ Finset.range K,
        (f (dyadicQuantileEReal Λ (k + 1) (dyadicChainingIndex Λ (k + 1) x)) -
          f (dyadicQuantileEReal Λ k (dyadicChainingIndex Λ k x)))) +
      (f x - f (dyadicQuantileEReal Λ K (dyadicChainingIndex Λ K x))) := by
  rw [Finset.sum_range_sub (fun k ↦ f (dyadicQuantileEReal Λ k (dyadicChainingIndex Λ k x))) K,
    dyadicChainingIndex_zero, dyadicQuantileEReal_zero]
  ring

/-- Uniform norm bound via multi-level dyadic chaining: if $f \in D([-\infty, \infty])$ vanishes
at $-\infty$ and $+\infty$, $\Lambda(\infty) \ge 0$, and $R \ge 0$ dominates the terminal-cell
oscillation $|f(x) - f(x_{K, i})|$ on every half-open cell $[x_{K, i}, x_{K, i+1})$ ($i < 2^K$),
then $\|f\|_\infty$ is bounded by the sum of level-wise adjacent-increment maxima plus $R$. -/
theorem norm_le_of_dyadicChaining {Λ f : CadlagEReal} (hΛtop : 0 ≤ Λ ⊤)
    (hfbot : f ⊥ = 0) (hftop : f ⊤ = 0) (K : ℕ) {R : ℝ} (hR_nonneg : 0 ≤ R)
    (hR : ∀ i < 2 ^ K, ∀ x : EReal,
      dyadicQuantileEReal Λ K i ≤ x → x < dyadicQuantileEReal Λ K (i + 1) →
        |f x - f (dyadicQuantileEReal Λ K i)| ≤ R) :
    ‖f‖ ≤
      (∑ k ∈ Finset.range K,
        (Finset.range (2 ^ k)).sup' (Finset.nonempty_range_iff.mpr (Nat.two_pow_pos k).ne')
          (fun r ↦ |f (dyadicQuantileEReal Λ (k + 1) (2 * r + 1)) -
            f (dyadicQuantileEReal Λ (k + 1) (2 * r))|)) + R := by
  rw [CadlagEReal.norm_le_iff]
  intro x
  by_cases hx : x = ⊤
  · subst hx
    rw [hftop, abs_zero]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K,
        (Finset.range (2 ^ k)).sup' (Finset.nonempty_range_iff.mpr (Nat.two_pow_pos k).ne')
          (fun r ↦ |f (dyadicQuantileEReal Λ (k + 1) (2 * r + 1)) -
            f (dyadicQuantileEReal Λ (k + 1) (2 * r))|) :=
      Finset.sum_nonneg fun k _ ↦ le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun r ↦ |f (dyadicQuantileEReal Λ (k + 1) (2 * r + 1)) -
          f (dyadicQuantileEReal Λ (k + 1) (2 * r))|) (Finset.mem_range.mpr (Nat.two_pow_pos k)))
    linarith
  · have hdecomp := apply_eq_sum_dyadicChainingIndex_add_sub Λ f K x
    rw [hfbot, zero_add] at hdecomp
    rw [hdecomp]
    have hsum_le := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦
        abs_dyadicChaining_step_le_sup hΛtop f k x)
    have hrem := hR (dyadicChainingIndex Λ K x) (dyadicChainingIndex_lt Λ K x) x
      (dyadicQuantileEReal_dyadicChainingIndex_le Λ K x)
      (lt_dyadicQuantileEReal_dyadicChainingIndex_succ Λ K hx)
    exact (abs_add_le _ _).trans (add_le_add hsum_le hrem)

end MultiLevelChaining

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

private lemma tendsto_unitRamp_coe (r : ℝ) :
    Tendsto (fun x : EReal ↦ match x with | ⊥ => (0 : ℝ) | ⊤ => 1 | (t : ℝ) => max 0 (min t 1))
      (𝓝 (r : EReal)) (𝓝 (max 0 (min r 1))) := by
  have hcont : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min t 1)) :=
    continuous_const.max (continuous_id.min continuous_const)
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases Metric.continuousAt_iff.mp (hcont.continuousAt (x := r)) ε hε with ⟨δ, hδ, hball⟩
  have hmem : (r : EReal) ∈ Set.Ioo ((r - δ : ℝ) : EReal) ((r + δ : ℝ) : EReal) :=
    ⟨EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
  cases y with
  | bot => exact absurd hy.1 (not_lt_of_ge bot_le)
  | top => exact absurd hy.2 (not_lt_of_ge le_top)
  | coe s =>
    have hs1 : r - δ < s := EReal.coe_lt_coe_iff.mp hy.1
    have hs2 : s < r + δ := EReal.coe_lt_coe_iff.mp hy.2
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)

/-- Continuous piecewise-linear uniform CDF on $[0, 1]$,
$x \mapsto \max(0, \min(x, 1))$, as a concrete monotone control in `CadlagEReal`. -/
def unitRampCadlagEReal : CadlagEReal :=
  CadlagEReal.ofMonoBounded
    (fun x ↦ match x with | ⊥ => 0 | ⊤ => 1 | (r : ℝ) => max 0 (min r 1))
    (fun x y hxy ↦ by
      cases x <;> cases y
      · exact le_rfl
      · exact le_max_left 0 _
      · exact zero_le_one
      · exact absurd hxy (not_le_of_gt (EReal.bot_lt_coe _))
      · exact max_le_max_left 0 (min_le_min_right 1 (EReal.coe_le_coe_iff.mp hxy))
      · exact max_le zero_le_one (min_le_right _ 1)
      · exact absurd hxy (not_le_of_gt (bot_lt_top (α := EReal)))
      · exact absurd hxy (not_le_of_gt (EReal.coe_lt_top _))
      · exact le_rfl)
    (fun x hx ↦ by
      cases x with
      | top => exact absurd rfl hx
      | bot =>
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (EReal.bot_lt_coe (0 : ℝ)))]
          with y hy
        cases y with
        | bot => rfl
        | coe r =>
          have hr : r ≤ 0 := le_of_lt (EReal.coe_lt_coe_iff.mp (mem_Iio.mp hy))
          change 0 = max 0 (min r 1)
          rw [min_eq_left (hr.trans zero_le_one), max_eq_left hr]
        | top => exact absurd (mem_Iio.mp hy) (not_lt_of_ge le_top)
      | coe r => exact (tendsto_unitRamp_coe r).mono_left nhdsWithin_le_nhds)

@[simp, grind =]
lemma unitRampCadlagEReal_bot : unitRampCadlagEReal ⊥ = 0 := rfl

@[simp, grind =]
lemma unitRampCadlagEReal_top : unitRampCadlagEReal ⊤ = 1 := rfl

@[simp, grind =]
lemma unitRampCadlagEReal_coe (r : ℝ) : unitRampCadlagEReal (r : EReal) = max 0 (min r 1) := rfl

@[simp, grind =]
lemma unitRampCadlagEReal_leftLim (x : EReal) :
    unitRampCadlagEReal.leftLim x = unitRampCadlagEReal x := by
  cases x with
  | bot => exact unitRampCadlagEReal.leftLim_bot
  | top =>
    refine unitRampCadlagEReal.leftLim_eq_of_tendsto top_ne_bot (tendsto_const_nhds.congr' ?_)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (EReal.coe_lt_top (1 : ℝ)))] with y hy
    cases y with
    | bot => exact absurd (mem_Ioi.mp hy) (not_lt_of_ge bot_le)
    | top => rfl
    | coe r =>
      have hr : 1 ≤ r := le_of_lt (EReal.coe_lt_coe_iff.mp (mem_Ioi.mp hy))
      simp [unitRampCadlagEReal_coe, min_eq_right hr]
  | coe r =>
    exact unitRampCadlagEReal.leftLim_eq_of_tendsto (EReal.coe_ne_bot r)
      ((tendsto_unitRamp_coe r).mono_left nhdsWithin_le_nhds)

/-- Exact dyadic quantiles of the uniform $[0, 1]$ ramp: for $0 < i < 2^k$,
$x_{k, i} = (i / 2^k : \mathrm{EReal})$. -/
theorem dyadicQuantileEReal_unitRamp_eq {k i : ℕ} (hi0 : 0 < i) (hi : i < 2 ^ k) :
    dyadicQuantileEReal unitRampCadlagEReal k i = (((i : ℝ) / (2 : ℝ) ^ k : ℝ) : EReal) := by
  rw [dyadicQuantileEReal_of_pos_of_lt unitRampCadlagEReal hi0 hi]
  set q : ℝ := (i : ℝ) / (2 : ℝ) ^ k
  have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr hi0) (by positivity)
  have hq1 : q < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hi
  apply le_antisymm
  · refine sInf_le ?_
    simp only [mem_ofPred_eq, unitRampCadlagEReal_top, mul_one, unitRampCadlagEReal_coe]
    rw [min_eq_left hq1.le, max_eq_right hq0.le]
  · refine le_sInf fun x hx ↦ ?_
    simp only [mem_ofPred_eq, unitRampCadlagEReal_top, mul_one] at hx
    cases x with
    | bot => simp only [unitRampCadlagEReal_bot] at hx; linarith
    | top => exact le_top
    | coe r =>
      simp only [unitRampCadlagEReal_coe] at hx
      refine EReal.coe_le_coe_iff.mpr (by_contra fun hlt ↦ ?_)
      have hr : r < q := not_le.mp hlt
      rw [min_eq_left (hr.le.trans hq1.le)] at hx
      rcases max_cases (0 : ℝ) r with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Exact cell-mass witness on `unitRampCadlagEReal`: for every $k$ and every $i < 2^k$, the
cell left-limit increment equals $2^{-k}$ (achieving equality in
`dyadicCellLeftIncrement_control_le`). -/
theorem dyadicCellLeftIncrement_unitRamp_eq {k i : ℕ} (hi : i < 2 ^ k) :
    dyadicCellLeftIncrement unitRampCadlagEReal unitRampCadlagEReal k i = 1 / (2 : ℝ) ^ k := by
  have hlt : dyadicQuantileEReal unitRampCadlagEReal k i <
      dyadicQuantileEReal unitRampCadlagEReal k (i + 1) := by
    by_cases hi0 : i = 0
    · subst hi0
      rw [dyadicQuantileEReal_zero]
      by_cases h1 : 1 < 2 ^ k
      · rw [dyadicQuantileEReal_unitRamp_eq Nat.one_pos h1]; exact EReal.bot_lt_coe _
      · rw [dyadicQuantileEReal_of_ge unitRampCadlagEReal (not_lt.mp h1)]
        exact bot_lt_top (α := EReal)
    · rw [dyadicQuantileEReal_unitRamp_eq (Nat.pos_of_ne_zero hi0) hi]
      by_cases hsucc : i + 1 < 2 ^ k
      · rw [dyadicQuantileEReal_unitRamp_eq (Nat.succ_pos i) hsucc, EReal.coe_lt_coe_iff]
        exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) (by positivity)
      · rw [dyadicQuantileEReal_of_ge unitRampCadlagEReal (not_lt.mp hsucc)]
        exact EReal.coe_lt_top _
  rw [dyadicCellLeftIncrement_of_lt _ _ hlt, unitRampCadlagEReal_leftLim]
  have hval : ∀ j ≤ 2 ^ k,
      unitRampCadlagEReal (dyadicQuantileEReal unitRampCadlagEReal k j) =
        (j : ℝ) / (2 : ℝ) ^ k := fun j hj ↦ by
    by_cases hj0 : j = 0
    · subst hj0; simp
    by_cases hjeq : j = 2 ^ k
    · subst hjeq
      rw [dyadicQuantileEReal_two_pow, unitRampCadlagEReal_top]
      push_cast; exact (div_self (by positivity)).symm
    · rw [dyadicQuantileEReal_unitRamp_eq (Nat.pos_of_ne_zero hj0) (lt_of_le_of_ne hj hjeq),
        unitRampCadlagEReal_coe,
        min_eq_left (by rw [div_le_one (by positivity)]; exact_mod_cast hj),
        max_eq_right (div_nonneg (Nat.cast_nonneg j) (by positivity))]
  rw [hval (i + 1) hi, hval i hi.le]
  push_cast
  ring

/-- Sharpness witness for monotonicity in `apply_sub_apply_dyadicQuantileEReal_le`: the
non-monotone càdlàg function
$\Lambda = \mathbf{1}_{[0, \infty]} + \mathbf{1}_{[1, \infty]} - \mathbf{1}_{[2, \infty]}$
satisfies $\Lambda(-\infty) = 0$ and $\Lambda(\infty) = 1$, yet at level $k = 2$, $i = 3$ and
$x = 1 \in [x_{2, 3}, x_{2, 4}) = [0, \infty)$ we have
$\Lambda(1) - \Lambda(x_{2, 3}) = 1 > 1/4 = \Lambda(\infty) / 2^2$. -/
theorem not_apply_sub_apply_dyadicQuantileEReal_le_without_monotone :
    ∃ Λ : CadlagEReal, Λ ⊥ = 0 ∧ 0 ≤ Λ ⊤ ∧
      ∃ x : EReal, dyadicQuantileEReal Λ 2 3 ≤ x ∧ x < dyadicQuantileEReal Λ 2 4 ∧
        Λ ⊤ / (2 : ℝ) ^ 2 < Λ x - Λ (dyadicQuantileEReal Λ 2 3) := by
  let Λ : CadlagEReal :=
    CadlagEReal.indicatorIic 0 + CadlagEReal.indicatorIic 1 - CadlagEReal.indicatorIic 2
  have hbot : Λ ⊥ = 0 := by
    simp only [Λ, CadlagEReal.coe_sub, CadlagEReal.coe_add, Pi.sub_apply, Pi.add_apply,
      CadlagEReal.indicatorIic_bot]
    norm_num
  have htop : Λ ⊤ = 1 := by
    simp only [Λ, CadlagEReal.coe_sub, CadlagEReal.coe_add, Pi.sub_apply, Pi.add_apply,
      CadlagEReal.indicatorIic_top]
    norm_num
  have h0 : Λ ((0 : ℝ) : EReal) = 1 := by
    simp only [Λ, CadlagEReal.coe_sub, CadlagEReal.coe_add, Pi.sub_apply, Pi.add_apply,
      CadlagEReal.indicatorIic_coe]
    norm_num
  have h1 : Λ ((1 : ℝ) : EReal) = 2 := by
    simp only [Λ, CadlagEReal.coe_sub, CadlagEReal.coe_add, Pi.sub_apply, Pi.add_apply,
      CadlagEReal.indicatorIic_coe]
    norm_num
  have hq3 : dyadicQuantileEReal Λ 2 3 = ((0 : ℝ) : EReal) := by
    rw [dyadicQuantileEReal_of_pos_of_lt Λ (by omega) (by norm_num)]
    apply le_antisymm
    · refine sInf_le ?_
      simp only [mem_ofPred_eq, htop, mul_one, h0]
      norm_num
    · refine le_sInf fun y hy ↦ ?_
      simp only [mem_ofPred_eq, htop, mul_one] at hy
      by_contra hlt
      have hy0 : y < ((0 : ℝ) : EReal) := not_le.mp hlt
      have hΛy : Λ y = 0 := by
        have hnot0 : ¬ ((0 : ℝ) : EReal) ≤ y := not_le.mpr hy0
        have hnot1 : ¬ ((1 : ℝ) : EReal) ≤ y :=
          not_le.mpr (hy0.trans (EReal.coe_lt_coe_iff.mpr zero_lt_one))
        have hnot2 : ¬ ((2 : ℝ) : EReal) ≤ y :=
          not_le.mpr (hy0.trans (EReal.coe_lt_coe_iff.mpr zero_lt_two))
        simp only [Λ, CadlagEReal.coe_sub, CadlagEReal.coe_add, Pi.sub_apply, Pi.add_apply,
          CadlagEReal.indicatorIic_apply, hnot0, hnot1, hnot2, ↓reduceIte]
        norm_num
      rw [hΛy] at hy
      norm_num at hy
  refine ⟨Λ, hbot, by rw [htop]; exact zero_le_one, ((1 : ℝ) : EReal), ?_, ?_, ?_⟩
  · rw [hq3]; exact EReal.coe_le_coe_iff.mpr zero_le_one
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, dyadicQuantileEReal_two_pow]; exact EReal.coe_lt_top 1
  · rw [hq3, htop, h0, h1]; norm_num

end Witnesses

end ProbabilityTheory
