module

public import Mathlib.Analysis.Subadditive

/-!
# Positive-Index Subadditive Sequences and Linear-Combination Limits

In combinatorics, ergodic theory, and asymptotic geometry, real sequences $a : \mathbb{N} \to
\mathbb{R}$ are frequently defined or subadditive only for positive indices $m, n \ge 1$, while
coupled asymptotic densities $(l_n, c_n)$ obey Fekete subadditivity only after passing to linearly
independent combinations $n (\alpha_i l_n + \beta_i c_n)$. This module develops:

1. **Positive-index subadditivity and zero extension**: `Subadditive.PosSubadditive`, its
   algebraic cone closure (`zero`, `add`, `smul_of_nonneg`, `max`), the zero extension
   `Subadditive.posZeroExtend`, and the exact equivalence
   `Subadditive.subadditive_posZeroExtend_iff`.
2. **Bounded Fekete convergence for global and positive-index sequences**:
   `Subadditive.tendsto_div_of_nonneg_of_le`, `Subadditive.tendsto_div_of_bdd`,
   `Subadditive.tendsto_div_of_pos`, `Subadditive.tendsto_div_of_pos_of_bdd`, and the rescaled
   variant `Subadditive.tendsto_of_posSubadditive_natCast_mul`.
3. **Invertible linear-combination limits and separation witnesses**: general $2 \times 2$
   simultaneous convergence `Subadditive.tendsto_pair_of_posSubadditive_linear_comb`, the $[0, 1]$
   coupled specialization `Subadditive.tendsto_of_subadditive_linear_combinations` (and ordered
   limit form `Subadditive.tendsto_of_subadditive_linear_combinations_le`), and positive, negative,
   and active separation witnesses (`Subadditive.natCast_posSubadditive_witness`,
   `Subadditive.not_posSubadditive_sq`, `Subadditive.exists_posSubadditive_not_subadditive`,
   `Subadditive.subadditive_linear_comb_witness`).

## Main declarations

* `Subadditive.PosSubadditive`: positive-index subadditivity $u(m + n) \le u(m) + u(n)$ for
  $1 \le m, 1 \le n$.
* `Subadditive.posZeroExtend`, `Subadditive.subadditive_posZeroExtend_iff`: canonical extension by
  $0 \mapsto 0$ reducing positive-index subadditivity on $\mathbb{N}$ to `Subadditive`.
* `Subadditive.tendsto_div_of_nonneg_of_le`, `Subadditive.tendsto_div_of_bdd`: Fekete convergence
  of $a(n) / n$ into $[0, C]$ or $[c, C]$ under linear growth bounds on $n \ge 1$.
* `Subadditive.tendsto_div_of_pos`, `Subadditive.tendsto_div_of_pos_of_bdd`,
  `Subadditive.tendsto_of_posSubadditive_natCast_mul`: positive-index Fekete convergence via zero
  extension.
* `Subadditive.tendsto_pair_of_posSubadditive_linear_comb`,
  `Subadditive.tendsto_of_subadditive_linear_combinations`,
  `Subadditive.tendsto_of_subadditive_linear_combinations_le`: simultaneous convergence of coupled
  sequences from invertible linear combinations with positive-index subadditive rescalings.
* `Subadditive.natCast_posSubadditive_witness`, `Subadditive.not_posSubadditive_sq`,
  `Subadditive.exists_posSubadditive_not_subadditive`,
  `Subadditive.subadditive_linear_comb_witness`: positive, negative, separation, and active
  non-vacuity witnesses.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Subadditive

/-! ### 1. Positive-index subadditivity and zero extension -/

section PosSubadditive

/-- A function $u : \alpha \to \beta$ is *positive-index subadditive* if
$u(m + n) \le u(m) + u(n)$ for all $m, n$ satisfying $1 \le m$ and $1 \le n$. -/
def PosSubadditive {α β : Type*} [Add α] [One α] [LE α] [Add β] [LE β] (u : α → β) : Prop :=
  ∀ m n, 1 ≤ m → 1 ≤ n → u (m + n) ≤ u m + u n

/-- Definitional equality expanding `Subadditive.PosSubadditive u`. -/
theorem posSubadditive_def {α β : Type*} [Add α] [One α] [LE α] [Add β] [LE β] (u : α → β) :
    PosSubadditive u = (∀ m n, 1 ≤ m → 1 ≤ n → u (m + n) ≤ u m + u n) := rfl

/-- Unfolding equivalence for `Subadditive.PosSubadditive u`. -/
@[simp, grind =] theorem posSubadditive_iff {α β : Type*} [Add α] [One α] [LE α] [Add β] [LE β]
    {u : α → β} : PosSubadditive u ↔ ∀ m n, 1 ≤ m → 1 ≤ n → u (m + n) ≤ u m + u n := Iff.rfl

/-- Every globally subadditive function is positive-index subadditive. -/
theorem posSubadditive {α β : Type*} [Add α] [One α] [LE α] [Add β] [LE β] {u : α → β}
    (hu : Subadditive u) : PosSubadditive u :=
  fun m n _ _ ↦ hu m n

/-- The identically zero map $0 : \alpha \to \beta$ is positive-index subadditive. -/
theorem PosSubadditive.zero {α β : Type*} [Add α] [One α] [LE α] [AddZeroClass β] [Preorder β] :
    PosSubadditive (0 : α → β) :=
  fun _ _ _ _ ↦ (add_zero (0 : β)).symm.le

/-- Pointwise sum of two positive-index subadditive maps is positive-index subadditive. -/
theorem PosSubadditive.add {α β : Type*} [Add α] [One α] [LE α] [AddCommSemigroup β] [Preorder β]
    [AddLeftMono β] {u v : α → β} (hu : PosSubadditive u) (hv : PosSubadditive v) :
    PosSubadditive (u + v) :=
  fun m n hm hn ↦ by
    simpa only [Pi.add_apply, add_add_add_comm] using add_le_add (hu m n hm hn) (hv m n hm hn)

/-- Nonnegative scalar multiple of a positive-index subadditive map is positive-index
subadditive. -/
theorem PosSubadditive.smul_of_nonneg {R α β : Type*} [Semiring R] [PartialOrder R] [Add α]
    [One α] [LE α] [AddCommMonoid β] [Preorder β] [Module R β] [PosSMulMono R β] {u : α → β}
    (hu : PosSubadditive u) {c : R} (hc : 0 ≤ c) : PosSubadditive (c • u) :=
  fun m n hm hn ↦ by
    simpa only [Pi.smul_apply, smul_add] using smul_le_smul_of_nonneg_left (hu m n hm hn) hc

/-- Pointwise maximum of two positive-index subadditive maps into a linearly ordered semigroup is
positive-index subadditive. -/
protected theorem PosSubadditive.max {α β : Type*} [Add α] [One α] [LE α] [AddCommSemigroup β]
    [LinearOrder β] [AddLeftMono β] {u v : α → β} (hu : PosSubadditive u)
    (hv : PosSubadditive v) : PosSubadditive (fun x ↦ max (u x) (v x)) :=
  fun m n hm hn ↦
    max_le ((hu m n hm hn).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((hv m n hm hn).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Positive natural-multiple bound $u(k n) \le k u(n)$ for $1 \le k, 1 \le n$ and a
positive-index subadditive sequence $u : \mathbb{N} \to \mathbb{R}$. -/
theorem PosSubadditive.apply_mul_le {u : ℕ → ℝ} (hu : PosSubadditive u) {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) : u (k * n) ≤ (k : ℝ) * u n := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
    calc u ((m + 1) * n) = u (m * n + n) := by rw [Nat.add_one_mul]
      _ ≤ u (m * n) + u n := hu (m * n) n hmn hn
      _ ≤ (m : ℝ) * u n + u n := by linarith
      _ = ((m + 1 : ℕ) : ℝ) * u n := by push_cast; ring

/-- Canonical zero extension of a sequence $a : \mathbb{N} \to \beta$ from positive indices
$n \ge 1$ to $\mathbb{N}$ by setting $0 \mapsto 0$. -/
def posZeroExtend {β : Type*} [Zero β] (a : ℕ → β) (n : ℕ) : β :=
  if n = 0 then 0 else a n

/-- Definitional equality expanding `Subadditive.posZeroExtend a n`. -/
theorem posZeroExtend_def {β : Type*} [Zero β] (a : ℕ → β) (n : ℕ) :
    posZeroExtend a n = if n = 0 then 0 else a n := rfl

/-- Evaluating `Subadditive.posZeroExtend a` at $0$ gives $0$. -/
@[simp, grind =] theorem posZeroExtend_zero {β : Type*} [Zero β] (a : ℕ → β) :
    posZeroExtend a 0 = 0 := rfl

/-- On positive indices $n \ge 1$, `Subadditive.posZeroExtend a n` agrees with `a n`. -/
@[simp] theorem posZeroExtend_of_pos {β : Type*} [Zero β] (a : ℕ → β) {n : ℕ} (hn : 1 ≤ n) :
    posZeroExtend a n = a n :=
  ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.ne_of_gt hn)

/-- Normalized quotients `posZeroExtend a n / n` and `a n / n` agree eventually as
$n \to \infty$. -/
theorem posZeroExtend_div_eventuallyEq (a : ℕ → ℝ) :
    (fun n : ℕ ↦ posZeroExtend a n / (n : ℝ)) =ᶠ[atTop] (fun n : ℕ ↦ a n / (n : ℝ)) :=
  (eventually_ge_atTop 1).mono fun _ hn ↦ by dsimp only; rw [posZeroExtend_of_pos a hn]

/-- The zero extension `Subadditive.posZeroExtend a` is globally subadditive on $\mathbb{N}$ if
and only if `a` is positive-index subadditive. -/
@[grind =] theorem subadditive_posZeroExtend_iff {β : Type*} [AddZeroClass β] [Preorder β]
    {a : ℕ → β} : Subadditive (posZeroExtend a) ↔ PosSubadditive a := by
  refine ⟨fun h m n hm hn ↦ ?_, fun h m n ↦ ?_⟩
  · simpa only [posZeroExtend_of_pos _ hm, posZeroExtend_of_pos _ hn,
      posZeroExtend_of_pos _ (le_add_right hm)] using h m n
  · rcases Nat.eq_zero_or_pos m with rfl | hm <;> rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [posZeroExtend_of_pos a hn]
    · simp [posZeroExtend_of_pos a hm]
    · rw [posZeroExtend_of_pos a hm, posZeroExtend_of_pos a hn,
        posZeroExtend_of_pos a (le_add_right hm)]
      exact h m n hm hn

end PosSubadditive

/-! ### 2. Bounded Fekete convergence for global and positive-index sequences -/

section PositiveFekete

/-- Bounded Fekete convergence for globally subadditive nonnegative sequences: if
$a : \mathbb{N} \to \mathbb{R}$ is subadditive and satisfies $0 \le a(n) \le C n$ for all
$n \ge 1$, then $a(n) / n$ converges to a limit $L \in [0, C]$. -/
theorem tendsto_div_of_nonneg_of_le {a : ℕ → ℝ} {C : ℝ} (ha : Subadditive a)
    (hbdd : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n ∧ a n ≤ C * (n : ℝ)) :
    ∃ L ∈ Set.Icc (0 : ℝ) C, Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 L) := by
  have hbdd_below : BddBelow (range fun n : ℕ ↦ a n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact div_nonneg (hbdd n hn).1 (Nat.cast_nonneg n)
  have hlim : Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 ha.lim) :=
    ha.tendsto_lim hbdd_below
  have h_nonneg : 0 ≤ ha.lim := by
    refine ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    exact div_nonneg (hbdd n hn).1 (Nat.cast_nonneg n)
  have h_le : ha.lim ≤ C := by
    refine le_of_tendsto hlim ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (hbdd n hn).2
  exact ⟨ha.lim, ⟨h_nonneg, h_le⟩, hlim⟩

/-- Two-sided bounded Fekete convergence for globally subadditive sequences: if
$a : \mathbb{N} \to \mathbb{R}$ is subadditive and satisfies $c n \le a(n) \le C n$ for all
$n \ge 1$, then $a(n) / n$ converges to a limit $L \in [c, C]$. -/
theorem tendsto_div_of_bdd {a : ℕ → ℝ} {c C : ℝ} (ha : Subadditive a)
    (hbdd : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ a n ∧ a n ≤ C * (n : ℝ)) :
    ∃ L ∈ Set.Icc c C, Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 L) := by
  let b : ℕ → ℝ := fun n ↦ a n - c * (n : ℝ)
  have hb_sub : Subadditive b := fun m n ↦ by
    dsimp only [b]; push_cast; linarith [ha m n]
  have hb_bdd : ∀ n : ℕ, 1 ≤ n → 0 ≤ b n ∧ b n ≤ (C - c) * (n : ℝ) := fun n hn ↦ by
    dsimp only [b]; constructor <;> linarith [hbdd n hn]
  obtain ⟨L', hL'_mem, hL'_tend⟩ := tendsto_div_of_nonneg_of_le hb_sub hb_bdd
  refine ⟨L' + c, ⟨by linarith [hL'_mem.1], by linarith [hL'_mem.2]⟩, ?_⟩
  refine (hL'_tend.add_const c).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  dsimp only [b]; field_simp [hn_ne]; ring

/-- Positive-index Fekete convergence for nonnegative sequences: if $a : \mathbb{N} \to
\mathbb{R}$ is positive-index subadditive and satisfies $0 \le a(n) \le C n$ for all
$n \ge 1$, then $a(n) / n$ converges to a limit $L \in [0, C]$. -/
theorem tendsto_div_of_pos {a : ℕ → ℝ} {C : ℝ} (ha : PosSubadditive a)
    (hbdd : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n ∧ a n ≤ C * (n : ℝ)) :
    ∃ L ∈ Set.Icc (0 : ℝ) C, Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 L) := by
  have ha₀ : Subadditive (posZeroExtend a) := subadditive_posZeroExtend_iff.mpr ha
  have hbdd₀ : ∀ n : ℕ, 1 ≤ n → 0 ≤ posZeroExtend a n ∧ posZeroExtend a n ≤ C * (n : ℝ) :=
    fun n hn ↦ by simpa [posZeroExtend_of_pos a hn] using hbdd n hn
  obtain ⟨L, hL_mem, hL_tend⟩ := tendsto_div_of_nonneg_of_le ha₀ hbdd₀
  exact ⟨L, hL_mem, hL_tend.congr' (posZeroExtend_div_eventuallyEq a)⟩

/-- Positive-index Fekete convergence under two-sided linear bounds: if $a : \mathbb{N} \to
\mathbb{R}$ is positive-index subadditive and satisfies $c n \le a(n) \le C n$ for all
$n \ge 1$, then $a(n) / n$ converges to a limit $L \in [c, C]$. -/
theorem tendsto_div_of_pos_of_bdd {a : ℕ → ℝ} {c C : ℝ} (ha : PosSubadditive a)
    (hbdd : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ a n ∧ a n ≤ C * (n : ℝ)) :
    ∃ L ∈ Set.Icc c C, Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 L) := by
  have ha₀ : Subadditive (posZeroExtend a) := subadditive_posZeroExtend_iff.mpr ha
  have hbdd₀ : ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ≤ posZeroExtend a n ∧ posZeroExtend a n ≤ C * (n : ℝ) :=
    fun n hn ↦ by simpa [posZeroExtend_of_pos a hn] using hbdd n hn
  obtain ⟨L, hL_mem, hL_tend⟩ := tendsto_div_of_bdd ha₀ hbdd₀
  exact ⟨L, hL_mem, hL_tend.congr' (posZeroExtend_div_eventuallyEq a)⟩

/-- Rescaled positive-index Fekete convergence: if $x : \mathbb{N} \to \mathbb{R}$ satisfies
$x(n) \in [a, b]$ for all $n \ge 1$ and $n \mapsto n x(n)$ is positive-index subadditive, then
$x(n)$ converges to a limit $L \in [a, b]$. -/
theorem tendsto_of_posSubadditive_natCast_mul {x : ℕ → ℝ} {a b : ℝ}
    (hx_sub : PosSubadditive (fun n : ℕ ↦ (n : ℝ) * x n))
    (hx_bdd : ∀ n : ℕ, 1 ≤ n → x n ∈ Set.Icc a b) :
    ∃ L ∈ Set.Icc a b, Tendsto x atTop (𝓝 L) := by
  have hmul_bdd : ∀ n : ℕ, 1 ≤ n →
      a * (n : ℝ) ≤ (n : ℝ) * x n ∧ (n : ℝ) * x n ≤ b * (n : ℝ) := by
    intro n hn
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hx := hx_bdd n hn
    exact ⟨(mul_le_mul_of_nonneg_right hx.1 hn_nonneg).trans_eq (mul_comm _ _),
      (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hx.2 hn_nonneg)⟩
  obtain ⟨L, hL_mem, hL_tend⟩ := tendsto_div_of_pos_of_bdd hx_sub hmul_bdd
  refine ⟨L, hL_mem, hL_tend.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne]

end PositiveFekete

/-! ### 3. Invertible linear-combination limits and separation witnesses -/

section LinearCombinations

/-- Simultaneous convergence from two linearly independent positive-index subadditive linear
combinations: if $\alpha_1 \beta_2 - \alpha_2 \beta_1 \ne 0$, and the combinations
$\alpha_i u_n + \beta_i v_n \in [a_i, b_i]$ ($n \ge 1$, $i = 1, 2$) have positive-index
subadditive rescalings $n (\alpha_i u_n + \beta_i v_n)$, then $u$ and $v$ both converge to finite
limits. -/
theorem tendsto_pair_of_posSubadditive_linear_comb {u v : ℕ → ℝ}
    {α₁ β₁ α₂ β₂ a₁ b₁ a₂ b₂ : ℝ} (hdet : α₁ * β₂ - α₂ * β₁ ≠ 0)
    (h1_sub : PosSubadditive (fun n : ℕ ↦ (n : ℝ) * (α₁ * u n + β₁ * v n)))
    (h2_sub : PosSubadditive (fun n : ℕ ↦ (n : ℝ) * (α₂ * u n + β₂ * v n)))
    (h1_bdd : ∀ n : ℕ, 1 ≤ n → α₁ * u n + β₁ * v n ∈ Set.Icc a₁ b₁)
    (h2_bdd : ∀ n : ℕ, 1 ≤ n → α₂ * u n + β₂ * v n ∈ Set.Icc a₂ b₂) :
    ∃ u_lim v_lim : ℝ, Tendsto u atTop (𝓝 u_lim) ∧ Tendsto v atTop (𝓝 v_lim) := by
  obtain ⟨L₁, -, hL₁⟩ := tendsto_of_posSubadditive_natCast_mul h1_sub h1_bdd
  obtain ⟨L₂, -, hL₂⟩ := tendsto_of_posSubadditive_natCast_mul h2_sub h2_bdd
  set Δ : ℝ := α₁ * β₂ - α₂ * β₁
  refine ⟨(β₂ * L₁ - β₁ * L₂) / Δ, (α₁ * L₂ - α₂ * L₁) / Δ, ?_, ?_⟩
  · have hu_eq : (fun n : ℕ ↦
        (β₂ * (α₁ * u n + β₁ * v n) - β₁ * (α₂ * u n + β₂ * v n)) / Δ) = u := by
      ext n
      rw [show β₂ * (α₁ * u n + β₁ * v n) - β₁ * (α₂ * u n + β₂ * v n) = u n * Δ by
        dsimp only [Δ]; ring]
      exact mul_div_cancel_right₀ (u n) hdet
    rw [← hu_eq]
    exact ((hL₁.const_mul β₂).sub (hL₂.const_mul β₁)).div_const Δ
  · have hv_eq : (fun n : ℕ ↦
        (α₁ * (α₂ * u n + β₂ * v n) - α₂ * (α₁ * u n + β₁ * v n)) / Δ) = v := by
      ext n
      rw [show α₁ * (α₂ * u n + β₂ * v n) - α₂ * (α₁ * u n + β₁ * v n) = v n * Δ by
        dsimp only [Δ]; ring]
      exact mul_div_cancel_right₀ (v n) hdet
    rw [← hv_eq]
    exact ((hL₂.const_mul α₁).sub (hL₁.const_mul α₂)).div_const Δ

/-- Coupled convergence for $[0, 1]$-valued sequences $l, c : \mathbb{N} \to \mathbb{R}$ with
$c_n \le l_n$ ($n \ge 1$) whose combinations $n(2 l_n - c_n)$ and $n(l_n - c_n)$ are
positive-index subadditive: $l_n \to l_{\lim} \in [0, 1]$ and $c_n \to c_{\lim} \in [0, 1]$. -/
theorem tendsto_of_subadditive_linear_combinations {l c : ℕ → ℝ}
    (hl : ∀ n : ℕ, 1 ≤ n → l n ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ n : ℕ, 1 ≤ n → c n ∈ Set.Icc (0 : ℝ) 1)
    (hcl : ∀ n : ℕ, 1 ≤ n → c n ≤ l n)
    (h2lc : PosSubadditive (fun n : ℕ ↦ (n : ℝ) * (2 * l n - c n)))
    (hlc : PosSubadditive (fun n : ℕ ↦ (n : ℝ) * (l n - c n))) :
    ∃ l_lim ∈ Set.Icc (0 : ℝ) 1, ∃ c_lim ∈ Set.Icc (0 : ℝ) 1,
      Tendsto l atTop (𝓝 l_lim) ∧ Tendsto c atTop (𝓝 c_lim) := by
  have h1_bdd : ∀ n : ℕ, 1 ≤ n →
      0 ≤ (n : ℝ) * (2 * l n - c n) ∧ (n : ℝ) * (2 * l n - c n) ≤ 2 * (n : ℝ) := fun n hn ↦ by
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨mul_nonneg hn_nonneg (by linarith [(hl n hn).1, hcl n hn]),
      (mul_le_mul_of_nonneg_left (by linarith [(hl n hn).2, (hc n hn).1]) hn_nonneg).trans_eq
        (mul_comm _ _)⟩
  have h2_bdd : ∀ n : ℕ, 1 ≤ n →
      0 ≤ (n : ℝ) * (l n - c n) ∧ (n : ℝ) * (l n - c n) ≤ 1 * (n : ℝ) := fun n hn ↦ by
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨mul_nonneg hn_nonneg (sub_nonneg.mpr (hcl n hn)),
      (mul_le_mul_of_nonneg_left (by linarith [(hl n hn).2, (hc n hn).1]) hn_nonneg).trans_eq
        (mul_comm _ _)⟩
  obtain ⟨A, -, hA⟩ := tendsto_div_of_pos h2lc h1_bdd
  obtain ⟨B, -, hB⟩ := tendsto_div_of_pos hlc h2_bdd
  have hA' : Tendsto (fun n : ℕ ↦ 2 * l n - c n) atTop (𝓝 A) :=
    hA.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp)
  have hB' : Tendsto (fun n : ℕ ↦ l n - c n) atTop (𝓝 B) :=
    hB.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp)
  have hl_tend : Tendsto l atTop (𝓝 (A - B)) := by
    simpa only [sub_sub_sub_cancel_right, two_mul, add_sub_cancel_right] using hA'.sub hB'
  have hc_tend : Tendsto c atTop (𝓝 (A - 2 * B)) := by
    have heq : (fun n : ℕ ↦ (2 * l n - c n) - 2 * (l n - c n)) = c := by ext n; ring
    simpa only [heq] using hA'.sub (hB'.const_mul 2)
  exact ⟨A - B, isClosed_Icc.mem_of_tendsto hl_tend ((eventually_ge_atTop 1).mono hl),
    A - 2 * B, isClosed_Icc.mem_of_tendsto hc_tend ((eventually_ge_atTop 1).mono hc),
    hl_tend, hc_tend⟩

/-- Ordered limit corollary of `Subadditive.tendsto_of_subadditive_linear_combinations`: the
limiting values also satisfy $c_{\lim} \le l_{\lim}$. -/
theorem tendsto_of_subadditive_linear_combinations_le {l c : ℕ → ℝ}
    (hl : ∀ n : ℕ, 1 ≤ n → l n ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ n : ℕ, 1 ≤ n → c n ∈ Set.Icc (0 : ℝ) 1)
    (hcl : ∀ n : ℕ, 1 ≤ n → c n ≤ l n)
    (h2lc : PosSubadditive (fun n : ℕ ↦ (n : ℝ) * (2 * l n - c n)))
    (hlc : PosSubadditive (fun n : ℕ ↦ (n : ℝ) * (l n - c n))) :
    ∃ l_lim ∈ Set.Icc (0 : ℝ) 1, ∃ c_lim ∈ Set.Icc (0 : ℝ) 1,
      c_lim ≤ l_lim ∧ Tendsto l atTop (𝓝 l_lim) ∧ Tendsto c atTop (𝓝 c_lim) := by
  obtain ⟨l_lim, hl_mem, c_lim, hc_mem, hl_t, hc_t⟩ :=
    tendsto_of_subadditive_linear_combinations hl hc hcl h2lc hlc
  exact ⟨l_lim, hl_mem, c_lim, hc_mem,
    le_of_tendsto_of_tendsto hc_t hl_t ((eventually_ge_atTop 1).mono hcl), hl_t, hc_t⟩

end LinearCombinations

/-! ### 4. Separation and active non-vacuity witnesses -/

section Witnesses

/-- Positive concrete witness: the linear sequence $n \mapsto n$ is positive-index subadditive,
satisfies $0 \le n \le 1 \cdot n$ for all $n \ge 1$, and has normalized limit $1$. -/
theorem natCast_posSubadditive_witness :
    PosSubadditive (fun n : ℕ ↦ (n : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n → 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 1 * (n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
  refine ⟨fun m n _ _ ↦ by push_cast; linarith, fun n _ ↦ ⟨Nat.cast_nonneg n, by linarith⟩, ?_⟩
  exact tendsto_const_nhds.congr'
    ((eventually_ge_atTop 1).mono fun n hn ↦ (div_self (Nat.cast_ne_zero.mpr (by omega))).symm)

/-- Negative witness: the quadratic sequence $n \mapsto n^2$ fails positive-index subadditivity
because $(1 + 1)^2 = 4 > 1^2 + 1^2$. -/
theorem not_posSubadditive_sq : ¬ PosSubadditive (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  intro h
  have h1 := h 1 1 le_rfl le_rfl
  norm_num at h1

/-- The sequence $n \mapsto \mathbf{1}_{n = 0} \cdot (-1) + \mathbf{1}_{n \ge 1} \cdot n$ is
positive-index subadditive. -/
theorem posSubadditive_negOneAtZero :
    PosSubadditive (fun n : ℕ ↦ if n = 0 then (-1 : ℝ) else (n : ℝ)) := by
  intro m n hm hn
  have hmn : 1 ≤ m + n := le_add_right hm
  simp only [Nat.ne_of_gt hmn, Nat.ne_of_gt hm, Nat.ne_of_gt hn, ↓reduceIte]
  push_cast; linarith

/-- The sequence $n \mapsto \mathbf{1}_{n = 0} \cdot (-1) + \mathbf{1}_{n \ge 1} \cdot n$ is not
globally subadditive on $\mathbb{N}$, since $a(0 + 1) = 1 > -1 + 1 = a(0) + a(1)$. -/
theorem not_subadditive_negOneAtZero :
    ¬ Subadditive (fun n : ℕ ↦ if n = 0 then (-1 : ℝ) else (n : ℝ)) := by
  intro h
  have h01 := h 0 1
  norm_num at h01

/-- Separation witness: there exists a sequence $a : \mathbb{N} \to \mathbb{R}$ that is
positive-index subadditive without being globally subadditive on $\mathbb{N}$. -/
theorem exists_posSubadditive_not_subadditive :
    ∃ a : ℕ → ℝ, PosSubadditive a ∧ ¬ Subadditive a :=
  ⟨fun n ↦ if n = 0 then (-1 : ℝ) else (n : ℝ),
    posSubadditive_negOneAtZero, not_subadditive_negOneAtZero⟩

/-- Non-tautology witness: there exists a sequence $a : \mathbb{N} \to \mathbb{R}$ failing
`Subadditive.PosSubadditive`. -/
theorem exists_not_posSubadditive : ∃ a : ℕ → ℝ, ¬ PosSubadditive a :=
  ⟨fun n ↦ (n : ℝ) ^ 2, not_posSubadditive_sq⟩

/-- Active non-vacuity witness for `Subadditive.tendsto_of_subadditive_linear_combinations`: the
strictly subadditive pair $l_n = 1/2 + 1/(2n)$ and $c_n = 1/(4n)$ satisfies all five hypotheses
jointly and converges to $(l_{\lim}, c_{\lim}) = (1/2, 0)$. -/
theorem subadditive_linear_comb_witness :
    let l : ℕ → ℝ := fun n ↦ 1 / 2 + 1 / (2 * (n : ℝ))
    let c : ℕ → ℝ := fun n ↦ 1 / (4 * (n : ℝ))
    (∀ n : ℕ, 1 ≤ n → l n ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ n : ℕ, 1 ≤ n → c n ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ n : ℕ, 1 ≤ n → c n ≤ l n) ∧
    PosSubadditive (fun n : ℕ ↦ (n : ℝ) * (2 * l n - c n)) ∧
    PosSubadditive (fun n : ℕ ↦ (n : ℝ) * (l n - c n)) ∧
    Tendsto l atTop (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto c atTop (𝓝 (0 : ℝ)) := by
  intro l c
  have hl_mem : ∀ n : ℕ, 1 ≤ n → l n ∈ Set.Icc (0 : ℝ) 1 := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hdiv : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    exact ⟨by dsimp only [l]; positivity, by dsimp only [l]; linarith⟩
  have hc_mem : ∀ n : ℕ, 1 ≤ n → c n ∈ Set.Icc (0 : ℝ) 1 := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    exact ⟨by dsimp only [c]; positivity,
      by dsimp only [c]; exact div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hcl : ∀ n : ℕ, 1 ≤ n → c n ≤ l n := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hdiv : 1 / (4 * (n : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hnonneg : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    dsimp only [l, c]; linarith
  have h2_eq : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * (2 * l k - c k) = (k : ℝ) + 3 / 4 := fun k hk ↦ by
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    dsimp only [l, c]; field_simp [hk_ne]; ring
  have h1_eq : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * (l k - c k) = (k : ℝ) / 2 + 1 / 4 := fun k hk ↦ by
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    dsimp only [l, c]; field_simp [hk_ne]; ring
  have h2lc : PosSubadditive (fun n : ℕ ↦ (n : ℝ) * (2 * l n - c n)) := fun m n hm hn ↦ by
    dsimp only; rw [h2_eq (m + n) (le_add_right hm), h2_eq m hm, h2_eq n hn]; push_cast; linarith
  have hlc : PosSubadditive (fun n : ℕ ↦ (n : ℝ) * (l n - c n)) := fun m n hm hn ↦ by
    dsimp only; rw [h1_eq (m + n) (le_add_right hm), h1_eq m hm, h1_eq n hn]; push_cast; linarith
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl_tend : Tendsto l atTop (𝓝 (1 / 2 : ℝ)) := by
    have h_eq : l = fun n : ℕ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * ((n : ℝ))⁻¹ :=
      funext fun n ↦ by dsimp only [l]; ring
    rw [h_eq]
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hinv.const_mul (1 / 2 : ℝ))
  have hc_tend : Tendsto c atTop (𝓝 (0 : ℝ)) := by
    have h_eq : c = fun n : ℕ ↦ (1 / 4 : ℝ) * ((n : ℝ))⁻¹ :=
      funext fun n ↦ by dsimp only [c]; ring
    rw [h_eq]
    simpa using hinv.const_mul (1 / 4 : ℝ)
  exact ⟨hl_mem, hc_mem, hcl, h2lc, hlc, hl_tend, hc_tend⟩

end Witnesses

end Subadditive
