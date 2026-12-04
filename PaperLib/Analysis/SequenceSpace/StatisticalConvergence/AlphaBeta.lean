module

public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# $\alpha\beta$-Windows, $\alpha\beta$-Density, and $\alpha\beta$-Statistical Convergence

This module develops $\alpha\beta$-windowed asymptotic densities and $\alpha\beta$-statistical
convergence and divergence for sequences in pseudo-metric, metric, and normed spaces, proved under
standard Lean axioms.

## Main declarations

* `PaperLib.Filter.AlphaBetaWindow`, `PaperLib.Filter.AlphaBetaWindow.natWindow`,
  `PaperLib.Filter.AlphaBetaWindow.sqWindow`, `PaperLib.Filter.AlphaBetaWindow.dyadicEvenWindow`,
  `PaperLib.Filter.AlphaBetaWindow.windowLen`, `PaperLib.Filter.AlphaBetaWindow.windowCard`:
  monotone diverging integer window pairs $[\alpha(n), \beta(n)]$ with $\beta(n) - \alpha(n) \to
  \infty$, canonical windows, window lengths, and window counts.
* `PaperLib.Filter.HasAlphaBetaDensity`, `PaperLib.Filter.alphaBetaUpperDensity`,
  `PaperLib.Filter.exists_nat_ge_mem_of_alphaBetaUpperDensity_pos`: exact and upper
  $\alpha\beta$-densities, unit-interval bounds, complementation, subset/union permanence,
  finite-set vanishing, and unbounded-index extraction from positive upper $\alpha\beta$-density
  against density-zero sets.
* `PaperLib.Filter.hasAlphaBetaDensity_pow_two_zero_of_log_tendsto`,
  `PaperLib.Filter.hasAlphaBetaDensity_sqWindow_pow_two_zero`,
  `PaperLib.Filter.hasAlphaBetaDensity_sqWindow_sq_zero`,
  `PaperLib.Filter.exists_infinite_hasAlphaBetaDensity_zero`: sparse density-zero theorems for
  powers of $2$, squares, and arbitrary $\alpha\beta$-windows.
* `PaperLib.Filter.IsAlphaBetaStatConvergentTo`,
  `PaperLib.Filter.isAlphaBetaStatConvergentTo_natWindow_iff`,
  `PaperLib.Filter.isAlphaBetaStatConvergentTo_sqWindow_iff`, `PaperLib.Filter.powTwoSpikeSeq`,
  `PaperLib.Filter.dyadicGapSpikeSeq`: $\alpha\beta$-statistical convergence in pseudo-metric and
  normed spaces, bridges to classical statistical convergence for `natWindow` and `sqWindow`, and
  concrete separating witnesses against ordinary convergence and classical statistical convergence.
* `PaperLib.Filter.IsAlphaBetaStatDivergentAtTop`,
  `PaperLib.Filter.isAlphaBetaStatDivergentAtTop_iff_le`,
  `PaperLib.Filter.Tendsto.isAlphaBetaStatDivergentAtTop`,
  `PaperLib.Filter.not_isAlphaBetaStatDivergentAtTop_of_bddAbove`,
  `PaperLib.Filter.not_isAlphaBetaStatDivergentAtTop_const`: $\alpha\beta$-statistical divergence
  to $+\infty$.

## References

* H. Aktuğlu, *Korovkin type approximation theorems proved via $\alpha\beta$-statistical
  convergence*, J. Comput. Appl. Math. **259** (2014), 173–181,
  `doi:10.1016/j.cam.2013.05.012`.
-/

public section

namespace PaperLib.Filter

open _root_.Filter Set
open scoped Topology

/-! ### $\alpha\beta$-Windows, Lengths, and Window Counts -/

/-- A pair of monotone natural-number sequences $(\alpha, \beta)$ with
$1 \le \alpha(n) \le \beta(n)$ and $\beta(n) - \alpha(n) \to \infty$ as $n \to \infty$, defining
moving sampling windows $[\alpha(n), \beta(n)] \subseteq \mathbb{N}$. -/
@[ext]
structure AlphaBetaWindow where
  /-- Left endpoint sequence $\alpha : \mathbb{N} \to \mathbb{N}$. -/
  α : ℕ → ℕ
  /-- Right endpoint sequence $\beta : \mathbb{N} \to \mathbb{N}$. -/
  β : ℕ → ℕ
  /-- Every left endpoint is at least $1$. -/
  pos_left : ∀ n, 1 ≤ α n
  /-- The left endpoint sequence is monotone nondecreasing. -/
  mono_left : Monotone α
  /-- The right endpoint sequence is monotone nondecreasing. -/
  mono_right : Monotone β
  /-- Every window $[\alpha(n), \beta(n)]$ is nonempty ($\alpha(n) \le \beta(n)$). -/
  le : ∀ n, α n ≤ β n
  /-- The window span $\beta(n) - \alpha(n)$ diverges to $+\infty$. -/
  tendsto_sub : Tendsto (fun n ↦ β n - α n) atTop atTop

namespace AlphaBetaWindow

/-- The classical natural-density window $\alpha(n) = 1$, $\beta(n) = n + 1$. -/
@[expose] def natWindow : AlphaBetaWindow where
  α := fun _ ↦ 1
  β := fun n ↦ n + 1
  pos_left := fun _ ↦ le_rfl
  mono_left := monotone_const
  mono_right := fun _ _ h ↦ Nat.add_le_add_right h 1
  le := fun n ↦ Nat.le_add_left 1 n
  tendsto_sub := tendsto_id

/-- Left endpoint evaluation for `AlphaBetaWindow.natWindow`. -/
@[simp]
lemma natWindow_alpha (n : ℕ) : natWindow.α n = 1 := rfl

/-- Right endpoint evaluation for `AlphaBetaWindow.natWindow`. -/
@[simp]
lemma natWindow_beta (n : ℕ) : natWindow.β n = n + 1 := rfl

/-- The quadratic-horizon window $\alpha(n) = 1$, $\beta(n) = (n + 1)^2$. -/
@[expose] def sqWindow : AlphaBetaWindow where
  α := fun _ ↦ 1
  β := fun n ↦ (n + 1) ^ 2
  pos_left := fun _ ↦ le_rfl
  mono_left := monotone_const
  mono_right := fun _ _ h ↦ Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2
  le := fun n ↦ Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
  tendsto_sub := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
    change n ≤ (n + 1) ^ 2 - 1
    have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
    have h2 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    omega

/-- Left endpoint evaluation for `AlphaBetaWindow.sqWindow`. -/
@[simp]
lemma sqWindow_alpha (n : ℕ) : sqWindow.α n = 1 := rfl

/-- Right endpoint evaluation for `AlphaBetaWindow.sqWindow`. -/
@[simp]
lemma sqWindow_beta (n : ℕ) : sqWindow.β n = (n + 1) ^ 2 := rfl

/-- The lacunary dyadic window $\alpha(n) = 2^{2n}$, $\beta(n) = 2^{2n + 1}$. -/
@[expose] def dyadicEvenWindow : AlphaBetaWindow where
  α := fun n ↦ 2 ^ (2 * n)
  β := fun n ↦ 2 ^ (2 * n + 1)
  pos_left := fun n ↦ Nat.one_le_pow (2 * n) 2 (by decide)
  mono_left := fun _ _ h ↦ Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 h)
  mono_right := fun _ _ h ↦
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1)
  le := fun n ↦ Nat.pow_le_pow_right (by decide) (Nat.le_succ (2 * n))
  tendsto_sub := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
    change n ≤ 2 ^ (2 * n + 1) - 2 ^ (2 * n)
    have hpow : 2 ^ (2 * n + 1) = 2 ^ (2 * n) + 2 ^ (2 * n) := by rw [pow_succ]; ring
    have hle : n ≤ 2 ^ (2 * n) :=
      le_trans (by omega : n ≤ 2 * n) (Nat.lt_two_pow_self (n := 2 * n)).le
    omega

/-- Left endpoint evaluation for `AlphaBetaWindow.dyadicEvenWindow`. -/
@[simp]
lemma dyadicEvenWindow_alpha (n : ℕ) : dyadicEvenWindow.α n = 2 ^ (2 * n) := rfl

/-- Right endpoint evaluation for `AlphaBetaWindow.dyadicEvenWindow`. -/
@[simp]
lemma dyadicEvenWindow_beta (n : ℕ) : dyadicEvenWindow.β n = 2 ^ (2 * n + 1) := rfl

/-- The integer length $\beta(n) - \alpha(n) + 1$ of the $n$-th window $[\alpha(n), \beta(n)]$. -/
@[expose] def windowLen (w : AlphaBetaWindow) (n : ℕ) : ℕ := w.β n - w.α n + 1

/-- Definitional unfolding of `AlphaBetaWindow.windowLen`. -/
lemma windowLen_def (w : AlphaBetaWindow) (n : ℕ) : w.windowLen n = w.β n - w.α n + 1 := rfl

/-- Every window $[\alpha(n), \beta(n)]$ has strictly positive length. -/
lemma windowLen_pos (w : AlphaBetaWindow) (n : ℕ) : 0 < w.windowLen n := by
  rw [windowLen_def]
  exact Nat.succ_pos _

/-- The real-valued window length `(w.windowLen n : ℝ)` diverges to $+\infty$ as $n \to \infty$. -/
theorem tendsto_windowLen (w : AlphaBetaWindow) :
    Tendsto (fun n ↦ (w.windowLen n : ℝ)) atTop atTop := by
  have hnat : Tendsto w.windowLen atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ (w.β n - w.α n)) w.tendsto_sub
  exact tendsto_natCast_atTop_atTop.comp hnat

/-- The number of elements of $K \subseteq \mathbb{N}$ in the $n$-th window
$[\alpha(n), \beta(n)]$, defined without decidability assumptions as `.ncard`. -/
@[expose] noncomputable def windowCard (w : AlphaBetaWindow) (K : Set ℕ) (n : ℕ) : ℕ :=
  (K ∩ Set.Icc (w.α n) (w.β n)).ncard

/-- Definitional unfolding of `AlphaBetaWindow.windowCard`. -/
lemma windowCard_def (w : AlphaBetaWindow) (K : Set ℕ) (n : ℕ) :
    w.windowCard K n = (K ∩ Set.Icc (w.α n) (w.β n)).ncard := rfl

/-- The empty set has window count $0$ in every window. -/
@[simp]
lemma windowCard_empty (w : AlphaBetaWindow) (n : ℕ) : w.windowCard ∅ n = 0 := by
  simp [windowCard_def]

/-- The full set $\mathbb{N}$ has window count equal to `w.windowLen n`. -/
@[simp]
lemma windowCard_univ (w : AlphaBetaWindow) (n : ℕ) :
    w.windowCard Set.univ n = w.windowLen n := by
  rw [windowCard_def, Set.univ_inter, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc,
    windowLen_def]
  have hle := w.le n
  omega

/-- Every window count `w.windowCard K n` is bounded above by `w.windowLen n`. -/
lemma windowCard_le (w : AlphaBetaWindow) (K : Set ℕ) (n : ℕ) :
    w.windowCard K n ≤ w.windowLen n := by
  calc w.windowCard K n = (K ∩ Set.Icc (w.α n) (w.β n)).ncard := rfl
    _ ≤ (Set.Icc (w.α n) (w.β n)).ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc (w.α n) (w.β n))
    _ = w.windowCard Set.univ n := by rw [windowCard_def, Set.univ_inter]
    _ = w.windowLen n := w.windowCard_univ n

/-- Monotonicity of `AlphaBetaWindow.windowCard` under set inclusion $A \subseteq B$. -/
lemma windowCard_mono (w : AlphaBetaWindow) {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) :
    w.windowCard A n ≤ w.windowCard B n :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
    ((Set.finite_Icc (w.α n) (w.β n)).subset Set.inter_subset_right)

/-- Complementary subsets partition $[\alpha(n), \beta(n)]$, so their window counts sum to
`w.windowLen n`. -/
lemma windowCard_add_windowCard_compl (w : AlphaBetaWindow) (K : Set ℕ) (n : ℕ) :
    w.windowCard K n + w.windowCard Kᶜ n = w.windowLen n := by
  have hdisj : Disjoint (K ∩ Set.Icc (w.α n) (w.β n)) (Kᶜ ∩ Set.Icc (w.α n) (w.β n)) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
  have hunion : (K ∩ Set.Icc (w.α n) (w.β n)) ∪ (Kᶜ ∩ Set.Icc (w.α n) (w.β n)) =
      Set.Icc (w.α n) (w.β n) := by
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  rw [windowCard_def, windowCard_def, ← Set.ncard_union_eq hdisj
    ((Set.finite_Icc (w.α n) (w.β n)).subset Set.inter_subset_right)
    ((Set.finite_Icc (w.α n) (w.β n)).subset Set.inter_subset_right), hunion,
    ← Set.univ_inter (Set.Icc (w.α n) (w.β n)), ← windowCard_def, windowCard_univ]

/-- Finite-union subadditivity for `AlphaBetaWindow.windowCard`. -/
lemma windowCard_union_le (w : AlphaBetaWindow) (A B : Set ℕ) (n : ℕ) :
    w.windowCard (A ∪ B) n ≤ w.windowCard A n + w.windowCard B n := by
  have hunion : (A ∪ B) ∩ Set.Icc (w.α n) (w.β n) =
      (A ∩ Set.Icc (w.α n) (w.β n)) ∪ (B ∩ Set.Icc (w.α n) (w.β n)) :=
    Set.union_inter_distrib_right A B (Set.Icc (w.α n) (w.β n))
  rw [windowCard_def, windowCard_def, windowCard_def, hunion]
  exact Set.ncard_union_le _ _

/-- Every window density ratio `w.windowCard K n / w.windowLen n` is nonnegative. -/
lemma windowCard_div_nonneg (w : AlphaBetaWindow) (K : Set ℕ) (n : ℕ) :
    0 ≤ (w.windowCard K n : ℝ) / (w.windowLen n : ℝ) := by
  positivity

/-- Every window density ratio `w.windowCard K n / w.windowLen n` is at most $1$. -/
lemma windowCard_div_le_one (w : AlphaBetaWindow) (K : Set ℕ) (n : ℕ) :
    (w.windowCard K n : ℝ) / (w.windowLen n : ℝ) ≤ 1 := by
  have hpos : (0 : ℝ) < (w.windowLen n : ℝ) := Nat.cast_pos.mpr (w.windowLen_pos n)
  rw [div_le_one hpos]
  exact Nat.cast_le.mpr (w.windowCard_le K n)

/-- Upper-boundedness guard for `Filter.limsup` of window density ratios on `ℝ`. -/
lemma isBoundedUnder_windowCard_div (w : AlphaBetaWindow) (K : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ (w.windowCard K n : ℝ) / (w.windowLen n : ℝ)) :=
  Filter.isBoundedUnder_of ⟨1, w.windowCard_div_le_one K⟩

/-- Coboundedness guard for `Filter.limsup` of window density ratios on `ℝ`. -/
lemma isCoboundedUnder_windowCard_div (w : AlphaBetaWindow) (K : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n ↦ (w.windowCard K n : ℝ) / (w.windowLen n : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le atTop (w.windowCard_div_nonneg K)

end AlphaBetaWindow

/-! ### $\alpha\beta$-Density and Upper $\alpha\beta$-Density -/

section AlphaBetaDensity

/-- A subset $K \subseteq \mathbb{N}$ has $\alpha\beta$-density $d \in \mathbb{R}$ with respect to
`w : AlphaBetaWindow` if $|K \cap [\alpha(n), \beta(n)]| / (\beta(n) - \alpha(n) + 1) \to d$ as
$n \to \infty$. -/
@[expose] def HasAlphaBetaDensity (w : AlphaBetaWindow) (K : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun n ↦ (w.windowCard K n : ℝ) / (w.windowLen n : ℝ)) atTop (𝓝 d)

/-- Definitional unfolding of `PaperLib.Filter.HasAlphaBetaDensity`. -/
lemma hasAlphaBetaDensity_def (w : AlphaBetaWindow) (K : Set ℕ) (d : ℝ) :
    HasAlphaBetaDensity w K d =
      Tendsto (fun n ↦ (w.windowCard K n : ℝ) / (w.windowLen n : ℝ)) atTop (𝓝 d) :=
  rfl

/-- Characterization of `PaperLib.Filter.HasAlphaBetaDensity`. -/
@[simp, grind =]
lemma hasAlphaBetaDensity_iff {w : AlphaBetaWindow} {K : Set ℕ} {d : ℝ} :
    HasAlphaBetaDensity w K d ↔
      Tendsto (fun n ↦ (w.windowCard K n : ℝ) / (w.windowLen n : ℝ)) atTop (𝓝 d) :=
  Iff.rfl

/-- Uniqueness of the $\alpha\beta$-density of a subset $K \subseteq \mathbb{N}$. -/
theorem HasAlphaBetaDensity.unique {w : AlphaBetaWindow} {K : Set ℕ} {d₁ d₂ : ℝ}
    (h₁ : HasAlphaBetaDensity w K d₁) (h₂ : HasAlphaBetaDensity w K d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Any $\alpha\beta$-density $d$ of $K \subseteq \mathbb{N}$ satisfies $0 \le d$. -/
theorem HasAlphaBetaDensity.nonneg {w : AlphaBetaWindow} {K : Set ℕ} {d : ℝ}
    (h : HasAlphaBetaDensity w K d) : 0 ≤ d :=
  ge_of_tendsto' h (w.windowCard_div_nonneg K)

/-- Any $\alpha\beta$-density $d$ of $K \subseteq \mathbb{N}$ satisfies $d \le 1$. -/
theorem HasAlphaBetaDensity.le_one {w : AlphaBetaWindow} {K : Set ℕ} {d : ℝ}
    (h : HasAlphaBetaDensity w K d) : d ≤ 1 :=
  le_of_tendsto' h (w.windowCard_div_le_one K)

/-- The empty set $\emptyset \subseteq \mathbb{N}$ has $\alpha\beta$-density $0$ for every window
`w`. -/
theorem hasAlphaBetaDensity_empty (w : AlphaBetaWindow) : HasAlphaBetaDensity w ∅ 0 := by
  simp [hasAlphaBetaDensity_iff]

/-- The full set $\mathbb{N}$ has $\alpha\beta$-density $1$ for every window `w`. -/
theorem hasAlphaBetaDensity_univ (w : AlphaBetaWindow) : HasAlphaBetaDensity w Set.univ 1 := by
  rw [hasAlphaBetaDensity_iff]
  have hcongr : (fun n ↦ (w.windowCard Set.univ n : ℝ) / (w.windowLen n : ℝ)) = fun _ ↦ 1 := by
    ext n
    have hpos : (0 : ℝ) < (w.windowLen n : ℝ) := Nat.cast_pos.mpr (w.windowLen_pos n)
    rw [w.windowCard_univ, div_self hpos.ne']
  rw [hcongr]
  exact tendsto_const_nhds

/-- Complementation rule for $\alpha\beta$-density: if $K$ has $\alpha\beta$-density $d$, then
$K^c$ has $\alpha\beta$-density $1 - d$. -/
theorem HasAlphaBetaDensity.compl {w : AlphaBetaWindow} {K : Set ℕ} {d : ℝ}
    (h : HasAlphaBetaDensity w K d) : HasAlphaBetaDensity w Kᶜ (1 - d) := by
  rw [hasAlphaBetaDensity_iff] at h ⊢
  have hcongr : (fun n ↦ (w.windowCard Kᶜ n : ℝ) / (w.windowLen n : ℝ)) =
      (fun n ↦ 1 - (w.windowCard K n : ℝ) / (w.windowLen n : ℝ)) := by
    ext n
    have hpos : (0 : ℝ) < (w.windowLen n : ℝ) := Nat.cast_pos.mpr (w.windowLen_pos n)
    have hsum : (w.windowCard K n : ℝ) + (w.windowCard Kᶜ n : ℝ) = (w.windowLen n : ℝ) := by
      exact_mod_cast w.windowCard_add_windowCard_compl K n
    rw [eq_sub_iff_add_eq, add_comm, ← add_div, hsum, div_self hpos.ne']
  rw [hcongr]
  exact tendsto_const_nhds.sub h

/-- Monotonicity of $\alpha\beta$-density $0$: any subset $A \subseteq B$ of a set of
$\alpha\beta$-density $0$ also has $\alpha\beta$-density $0$. -/
theorem HasAlphaBetaDensity.mono_zero {w : AlphaBetaWindow} {A B : Set ℕ} (hsub : A ⊆ B)
    (hB : HasAlphaBetaDensity w B 0) : HasAlphaBetaDensity w A 0 := by
  rw [hasAlphaBetaDensity_iff] at hB ⊢
  exact squeeze_zero (w.windowCard_div_nonneg A)
    (fun n ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (w.windowCard_mono hsub n))
      (Nat.cast_nonneg _))
    hB

/-- Monotonicity of $\alpha\beta$-density $1$: any superset $B \supseteq A$ of a set of
$\alpha\beta$-density $1$ also has $\alpha\beta$-density $1$. -/
theorem HasAlphaBetaDensity.mono_one {w : AlphaBetaWindow} {A B : Set ℕ} (hsub : A ⊆ B)
    (hA : HasAlphaBetaDensity w A 1) : HasAlphaBetaDensity w B 1 := by
  have hAc : HasAlphaBetaDensity w Aᶜ 0 := by simpa only [sub_self] using hA.compl
  have hBc : HasAlphaBetaDensity w Bᶜ 0 := hAc.mono_zero (Set.compl_subset_compl.mpr hsub)
  simpa only [compl_compl, sub_zero] using hBc.compl

/-- Finite-union permanence for $\alpha\beta$-density $0$: if $A$ and $B$ have $\alpha\beta$-density
$0$, then $A \cup B$ has $\alpha\beta$-density $0$. -/
theorem HasAlphaBetaDensity.union_zero {w : AlphaBetaWindow} {A B : Set ℕ}
    (hA : HasAlphaBetaDensity w A 0) (hB : HasAlphaBetaDensity w B 0) :
    HasAlphaBetaDensity w (A ∪ B) 0 := by
  rw [hasAlphaBetaDensity_iff] at hA hB ⊢
  refine squeeze_zero (w.windowCard_div_nonneg (A ∪ B)) (fun n ↦ ?_)
    (by simpa only [add_zero] using hA.add hB)
  have hle : (w.windowCard (A ∪ B) n : ℝ) ≤ (w.windowCard A n : ℝ) + (w.windowCard B n : ℝ) := by
    exact_mod_cast w.windowCard_union_le A B n
  rw [← add_div]
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-- Finite-intersection permanence for $\alpha\beta$-density $1$: if $A$ and $B$ have
$\alpha\beta$-density $1$, then $A \cap B$ has $\alpha\beta$-density $1$. -/
theorem HasAlphaBetaDensity.inter_one {w : AlphaBetaWindow} {A B : Set ℕ}
    (hA : HasAlphaBetaDensity w A 1) (hB : HasAlphaBetaDensity w B 1) :
    HasAlphaBetaDensity w (A ∩ B) 1 := by
  have hAc : HasAlphaBetaDensity w Aᶜ 0 := by simpa only [sub_self] using hA.compl
  have hBc : HasAlphaBetaDensity w Bᶜ 0 := by simpa only [sub_self] using hB.compl
  have hU : HasAlphaBetaDensity w (A ∩ B)ᶜ 0 := by
    rw [Set.compl_inter]
    exact hAc.union_zero hBc
  simpa only [compl_compl, sub_zero] using hU.compl

/-- Every finite subset $K \subseteq \mathbb{N}$ has $\alpha\beta$-density $0$ for every window
`w`. -/
theorem hasAlphaBetaDensity_eq_zero_of_finite (w : AlphaBetaWindow) {K : Set ℕ} (hK : K.Finite) :
    HasAlphaBetaDensity w K 0 := by
  rw [hasAlphaBetaDensity_iff]
  refine squeeze_zero (w.windowCard_div_nonneg K) (fun n ↦ ?_)
    ((tendsto_const_nhds (x := (K.ncard : ℝ))).div_atTop w.tendsto_windowLen)
  have hle : w.windowCard K n ≤ K.ncard := Set.ncard_le_ncard Set.inter_subset_left hK
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)

/-- Every subset $K \subseteq \mathbb{N}$ of strictly positive $\alpha\beta$-density $d > 0$ is
infinite. -/
theorem HasAlphaBetaDensity.infinite_of_pos {w : AlphaBetaWindow} {K : Set ℕ} {d : ℝ}
    (h : HasAlphaBetaDensity w K d) (hd : 0 < d) : K.Infinite :=
  fun hfin ↦ hd.ne' (h.unique (hasAlphaBetaDensity_eq_zero_of_finite w hfin))

/-- The upper $\alpha\beta$-density $\overline{d}_{\alpha,\beta}(K)$ of $K \subseteq \mathbb{N}$,
defined as $\limsup_{n \to \infty} |K \cap [\alpha(n), \beta(n)]| / (\beta(n) - \alpha(n) + 1)$. -/
@[expose] noncomputable def alphaBetaUpperDensity (w : AlphaBetaWindow) (K : Set ℕ) : ℝ :=
  limsup (fun n ↦ (w.windowCard K n : ℝ) / (w.windowLen n : ℝ)) atTop

/-- Dot-notation projection for `PaperLib.Filter.alphaBetaUpperDensity`. -/
noncomputable abbrev AlphaBetaWindow.alphaBetaUpperDensity (w : AlphaBetaWindow) (K : Set ℕ) : ℝ :=
  PaperLib.Filter.alphaBetaUpperDensity w K

/-- Definitional unfolding of `PaperLib.Filter.alphaBetaUpperDensity`. -/
lemma alphaBetaUpperDensity_def (w : AlphaBetaWindow) (K : Set ℕ) :
    alphaBetaUpperDensity w K =
      limsup (fun n ↦ (w.windowCard K n : ℝ) / (w.windowLen n : ℝ)) atTop :=
  rfl

/-- Upper $\alpha\beta$-density is nonnegative for every $K \subseteq \mathbb{N}$. -/
theorem alphaBetaUpperDensity_nonneg (w : AlphaBetaWindow) (K : Set ℕ) :
    0 ≤ alphaBetaUpperDensity w K :=
  Filter.le_limsup_of_frequently_le (Frequently.of_forall (w.windowCard_div_nonneg K))
    (w.isBoundedUnder_windowCard_div K)

/-- Upper $\alpha\beta$-density is at most $1$ for every $K \subseteq \mathbb{N}$. -/
theorem alphaBetaUpperDensity_le_one (w : AlphaBetaWindow) (K : Set ℕ) :
    alphaBetaUpperDensity w K ≤ 1 :=
  Filter.limsup_le_of_le (w.isCoboundedUnder_windowCard_div K)
    (Eventually.of_forall (w.windowCard_div_le_one K))

/-- If $K \subseteq \mathbb{N}$ has $\alpha\beta$-density $d$, then its upper
$\alpha\beta$-density equals $d$. -/
theorem HasAlphaBetaDensity.alphaBetaUpperDensity_eq {w : AlphaBetaWindow} {K : Set ℕ} {d : ℝ}
    (h : HasAlphaBetaDensity w K d) : alphaBetaUpperDensity w K = d :=
  h.limsup_eq

/-- A subset $K \subseteq \mathbb{N}$ has upper $\alpha\beta$-density $0$ if and only if it has
$\alpha\beta$-density $0$. -/
theorem alphaBetaUpperDensity_eq_zero_iff_hasAlphaBetaDensity_zero
    (w : AlphaBetaWindow) (K : Set ℕ) :
    alphaBetaUpperDensity w K = 0 ↔ HasAlphaBetaDensity w K 0 := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h.alphaBetaUpperDensity_eq⟩
  rw [hasAlphaBetaDensity_iff, Metric.tendsto_nhds]
  intro ε hε
  have hlt : limsup (fun n ↦ (w.windowCard K n : ℝ) / (w.windowLen n : ℝ)) atTop < ε := by
    rw [← alphaBetaUpperDensity_def, hzero]
    exact hε
  filter_upwards [Filter.eventually_lt_of_limsup_lt hlt (w.isBoundedUnder_windowCard_div K)]
    with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (w.windowCard_div_nonneg K n)]
  exact hn

/-- A subset $K \subseteq \mathbb{N}$ has strictly positive upper $\alpha\beta$-density if and
only if it does not have $\alpha\beta$-density $0$. -/
theorem alphaBetaUpperDensity_pos_iff (w : AlphaBetaWindow) (K : Set ℕ) :
    0 < alphaBetaUpperDensity w K ↔ ¬ HasAlphaBetaDensity w K 0 := by
  rw [← alphaBetaUpperDensity_eq_zero_iff_hasAlphaBetaDensity_zero]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (alphaBetaUpperDensity_nonneg w K) (Ne.symm hne)⟩

/-- Monotonicity of upper $\alpha\beta$-density under set inclusion $A \subseteq B$. -/
theorem alphaBetaUpperDensity_mono (w : AlphaBetaWindow) {A B : Set ℕ} (h : A ⊆ B) :
    alphaBetaUpperDensity w A ≤ alphaBetaUpperDensity w B := by
  refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    (w.isCoboundedUnder_windowCard_div A) (w.isBoundedUnder_windowCard_div B)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (w.windowCard_mono h n)) (Nat.cast_nonneg _)

/-- Finite-union subadditivity for upper $\alpha\beta$-density. -/
theorem alphaBetaUpperDensity_union_le (w : AlphaBetaWindow) (A B : Set ℕ) :
    alphaBetaUpperDensity w (A ∪ B) ≤ alphaBetaUpperDensity w A + alphaBetaUpperDensity w B := by
  let u : ℕ → ℝ := fun n ↦ (w.windowCard A n : ℝ) / (w.windowLen n : ℝ)
  let v : ℕ → ℝ := fun n ↦ (w.windowCard B n : ℝ) / (w.windowLen n : ℝ)
  calc alphaBetaUpperDensity w (A ∪ B)
      ≤ limsup (u + v) atTop := by
        refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
          (w.isCoboundedUnder_windowCard_div (A ∪ B))
          (Filter.isBoundedUnder_le_add (w.isBoundedUnder_windowCard_div A)
            (w.isBoundedUnder_windowCard_div B))
        change (w.windowCard (A ∪ B) n : ℝ) / (w.windowLen n : ℝ) ≤ u n + v n
        dsimp only [u, v]
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast w.windowCard_union_le A B n)
          (Nat.cast_nonneg _)
    _ ≤ limsup u atTop + limsup v atTop :=
        limsup_add_le (Filter.isBoundedUnder_of ⟨0, w.windowCard_div_nonneg A⟩)
          (w.isBoundedUnder_windowCard_div A) (w.isCoboundedUnder_windowCard_div B)
          (w.isBoundedUnder_windowCard_div B)
    _ = alphaBetaUpperDensity w A + alphaBetaUpperDensity w B := rfl

/-- Key extraction principle: if $S \subseteq \mathbb{N}$ has strictly positive upper
$\alpha\beta$-density and $A \subseteq \mathbb{N}$ has $\alpha\beta$-density $0$, then
$S \setminus A$ is unbounded (for every $N \in \mathbb{N}$, there exists $k \ge N$ with
$k \in S$ and $k \notin A$). -/
theorem exists_nat_ge_mem_of_alphaBetaUpperDensity_pos {w : AlphaBetaWindow} {S A : Set ℕ}
    (hS : 0 < w.alphaBetaUpperDensity S) (hA : HasAlphaBetaDensity w A 0) :
    ∀ N : ℕ, ∃ k ≥ N, k ∈ S ∧ k ∉ A := by
  have hle : w.alphaBetaUpperDensity S ≤ w.alphaBetaUpperDensity (S \ A) := by
    calc w.alphaBetaUpperDensity S
        ≤ w.alphaBetaUpperDensity ((S \ A) ∪ A) :=
          alphaBetaUpperDensity_mono w (Set.subset_sdiff_union S A)
      _ ≤ w.alphaBetaUpperDensity (S \ A) + w.alphaBetaUpperDensity A :=
          alphaBetaUpperDensity_union_le w (S \ A) A
      _ = w.alphaBetaUpperDensity (S \ A) := by
          dsimp only [AlphaBetaWindow.alphaBetaUpperDensity]
          rw [hA.alphaBetaUpperDensity_eq, add_zero]
  have hpos : 0 < w.alphaBetaUpperDensity (S \ A) := lt_of_lt_of_le hS hle
  have hnot_zero : ¬ HasAlphaBetaDensity w (S \ A) 0 :=
    (alphaBetaUpperDensity_pos_iff w (S \ A)).mp hpos
  intro N
  by_contra! hbound
  have hsub : S \ A ⊆ Set.Iio N :=
    fun k ⟨hkS, hkA⟩ ↦ lt_of_not_ge fun hge ↦ hkA (hbound k hge hkS)
  exact hnot_zero (hasAlphaBetaDensity_eq_zero_of_finite w ((Set.finite_Iio N).subset hsub))

end AlphaBetaDensity

/-! ### Sparse Density-Zero Sets for $\alpha\beta$-Windows -/

section SparseDensityZero

/-- If $\log \beta(n) / (\beta(n) - \alpha(n) + 1) \to 0$ as $n \to \infty$, then the powers of $2$
have $\alpha\beta$-density $0$ with respect to `w`. -/
theorem hasAlphaBetaDensity_pow_two_zero_of_log_tendsto {w : AlphaBetaWindow}
    (hlog : Tendsto (fun n ↦ Real.log (w.β n : ℝ) / (w.windowLen n : ℝ)) atTop (𝓝 0)) :
    HasAlphaBetaDensity w {k : ℕ | ∃ m : ℕ, k = 2 ^ m} 0 := by
  rw [hasAlphaBetaDensity_iff]
  have hrhs : Tendsto
      (fun n ↦ (1 / Real.log 2) * (Real.log (w.β n : ℝ) / (w.windowLen n : ℝ)) +
        1 / (w.windowLen n : ℝ))
      atTop (𝓝 0) := by
    have h1 := hlog.const_mul (1 / Real.log 2)
    have h2 : Tendsto (fun n ↦ (1 : ℝ) / (w.windowLen n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop w.tendsto_windowLen
    simpa only [mul_zero, add_zero] using h1.add h2
  refine squeeze_zero (w.windowCard_div_nonneg _) (fun n ↦ ?_) hrhs
  have hβ_pos : 1 ≤ w.β n := le_trans (w.pos_left n) (w.le n)
  have hβ_real : (1 : ℝ) ≤ (w.β n : ℝ) := by exact_mod_cast hβ_pos
  have hlog_nonneg : 0 ≤ Real.log (w.β n : ℝ) := Real.log_nonneg hβ_real
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℕ := Nat.floor (Real.log (w.β n : ℝ) / Real.log 2)
  have hsub : ({k : ℕ | ∃ m : ℕ, k = 2 ^ m} ∩ Set.Icc (w.α n) (w.β n)) ⊆
      (((Finset.range (M + 1)).image (fun m ↦ 2 ^ m) : Finset ℕ) : Set ℕ) := by
    rintro k ⟨⟨m, rfl⟩, _, hkβ⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), rfl⟩
    have h2m_le : (2 : ℝ) ^ m ≤ (w.β n : ℝ) := by exact_mod_cast hkβ
    have hlog_pow : (m : ℝ) * Real.log 2 ≤ Real.log (w.β n : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h2m_le
    exact (le_div_iff₀ hlog2_pos).mpr hlog_pow
  have hcard : w.windowCard {k : ℕ | ∃ m : ℕ, k = 2 ^ m} n ≤ M + 1 := by
    calc w.windowCard {k : ℕ | ∃ m : ℕ, k = 2 ^ m} n
        ≤ (((Finset.range (M + 1)).image (fun m ↦ 2 ^ m) : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((Finset.range (M + 1)).image (fun m ↦ 2 ^ m)).card := Set.ncard_coe_finset _
      _ ≤ (Finset.range (M + 1)).card := Finset.card_image_le
      _ = M + 1 := Finset.card_range (M + 1)
  have hM_le : (M : ℝ) ≤ Real.log (w.β n : ℝ) / Real.log 2 :=
    Nat.floor_le (div_nonneg hlog_nonneg hlog2_pos.le)
  have hnum : (w.windowCard {k : ℕ | ∃ m : ℕ, k = 2 ^ m} n : ℝ) ≤
      (1 / Real.log 2) * Real.log (w.β n : ℝ) + 1 := by
    have hcard_r : (w.windowCard {k : ℕ | ∃ m : ℕ, k = 2 ^ m} n : ℝ) ≤ (M : ℝ) + 1 := by
      exact_mod_cast hcard
    linarith [show (1 / Real.log 2) * Real.log (w.β n : ℝ) = Real.log (w.β n : ℝ) / Real.log 2
      from by ring]
  have hlen_pos : (0 : ℝ) < (w.windowLen n : ℝ) := Nat.cast_pos.mpr (w.windowLen_pos n)
  calc (w.windowCard {k : ℕ | ∃ m : ℕ, k = 2 ^ m} n : ℝ) / (w.windowLen n : ℝ)
      ≤ ((1 / Real.log 2) * Real.log (w.β n : ℝ) + 1) / (w.windowLen n : ℝ) :=
        div_le_div_of_nonneg_right hnum hlen_pos.le
    _ = (1 / Real.log 2) * (Real.log (w.β n : ℝ) / (w.windowLen n : ℝ)) +
          1 / (w.windowLen n : ℝ) := by ring

/-- The set of powers of $2$ has $\alpha\beta$-density $0$ with respect to
`AlphaBetaWindow.sqWindow`. -/
theorem hasAlphaBetaDensity_sqWindow_pow_two_zero :
    HasAlphaBetaDensity AlphaBetaWindow.sqWindow {k : ℕ | ∃ m : ℕ, k = 2 ^ m} 0 := by
  refine hasAlphaBetaDensity_pow_two_zero_of_log_tendsto ?_
  have hrhs : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hrhs
  have hlen : (AlphaBetaWindow.sqWindow.windowLen n : ℝ) = ((n : ℝ) + 1) ^ 2 := by
    rw [AlphaBetaWindow.windowLen_def, AlphaBetaWindow.sqWindow_alpha,
      AlphaBetaWindow.sqWindow_beta]
    have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
    rw [Nat.sub_add_cancel h1]
    push_cast
    ring
  have hβ : (AlphaBetaWindow.sqWindow.β n : ℝ) = ((n : ℝ) + 1) ^ 2 := by
    rw [AlphaBetaWindow.sqWindow_beta]
    push_cast
    ring
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog_le : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
    (Real.log_le_sub_one_of_pos hn1_pos).trans (by linarith)
  rw [hβ, hlen, Real.log_pow]
  push_cast
  calc (2 : ℝ) * Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2
      ≤ (2 : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 := by gcongr
    _ = (2 : ℝ) / ((n : ℝ) + 1) := by field_simp

/-- The set of perfect squares $\{m^2 \mid m \in \mathbb{N}\}$ has $\alpha\beta$-density $0$ with
respect to `AlphaBetaWindow.sqWindow`. -/
theorem hasAlphaBetaDensity_sqWindow_sq_zero :
    HasAlphaBetaDensity AlphaBetaWindow.sqWindow {k : ℕ | ∃ m : ℕ, k = m ^ 2} 0 := by
  rw [hasAlphaBetaDensity_iff]
  refine squeeze_zero (AlphaBetaWindow.sqWindow.windowCard_div_nonneg _) (fun n ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsub : ({k : ℕ | ∃ m : ℕ, k = m ^ 2} ∩
      Set.Icc (AlphaBetaWindow.sqWindow.α n) (AlphaBetaWindow.sqWindow.β n)) ⊆
      (((Finset.Icc 1 (n + 1)).image (fun m ↦ m ^ 2) : Finset ℕ) : Set ℕ) := by
    rintro k ⟨⟨m, rfl⟩, hk1, hk2⟩
    rw [AlphaBetaWindow.sqWindow_alpha] at hk1
    rw [AlphaBetaWindow.sqWindow_beta] at hk2
    rw [Finset.mem_coe, Finset.mem_image]
    have hm1 : 1 ≤ m := by nlinarith
    have hm2 : m ≤ n + 1 := by nlinarith
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩, rfl⟩
  have hcard : AlphaBetaWindow.sqWindow.windowCard {k : ℕ | ∃ m : ℕ, k = m ^ 2} n ≤ n + 1 := by
    calc AlphaBetaWindow.sqWindow.windowCard {k : ℕ | ∃ m : ℕ, k = m ^ 2} n
        ≤ (((Finset.Icc 1 (n + 1)).image (fun m ↦ m ^ 2) : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((Finset.Icc 1 (n + 1)).image (fun m ↦ m ^ 2)).card := Set.ncard_coe_finset _
      _ ≤ (Finset.Icc 1 (n + 1)).card := Finset.card_image_le
      _ = n + 1 := by rw [Nat.card_Icc]; omega
  have hlen : (AlphaBetaWindow.sqWindow.windowLen n : ℝ) = ((n : ℝ) + 1) ^ 2 := by
    rw [AlphaBetaWindow.windowLen_def, AlphaBetaWindow.sqWindow_alpha,
      AlphaBetaWindow.sqWindow_beta]
    have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
    rw [Nat.sub_add_cancel h1]
    push_cast
    ring
  have hnum : (AlphaBetaWindow.sqWindow.windowCard {k : ℕ | ∃ m : ℕ, k = m ^ 2} n : ℝ) ≤
      (n : ℝ) + 1 := by
    exact_mod_cast hcard
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [hlen]
  calc (AlphaBetaWindow.sqWindow.windowCard {k : ℕ | ∃ m : ℕ, k = m ^ 2} n : ℝ) /
        ((n : ℝ) + 1) ^ 2
      ≤ ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / ((n : ℝ) + 1) := by field_simp

private lemma exists_mem_Ico_of_strictMono_ab {v : ℕ → ℕ} (hv : StrictMono v) :
    ∀ {n : ℕ}, v 0 ≤ n → ∃ j : ℕ, v j ≤ n ∧ n < v (j + 1) := by
  intro n hn
  induction n with
  | zero =>
    have hv0 : v 0 = 0 := Nat.le_zero.mp hn
    exact ⟨0, hn, lt_of_eq_of_lt hv0.symm (hv (Nat.zero_lt_succ 0))⟩
  | succ n ih =>
    rcases eq_or_lt_of_le hn with heq | hlt
    · exact ⟨0, heq.le, lt_of_eq_of_lt heq.symm (hv (Nat.zero_lt_succ 0))⟩
    · obtain ⟨j, hj1, hj2⟩ := ih (Nat.lt_succ_iff.mp hlt)
      rcases lt_or_ge (n + 1) (v (j + 1)) with hlt' | hge'
      · exact ⟨j, le_trans hj1 (Nat.le_succ n), hlt'⟩
      · have heq : v (j + 1) = n + 1 := le_antisymm hge' hj2
        exact ⟨j + 1, hge', lt_of_eq_of_lt heq.symm (hv (Nat.lt_succ_self (j + 1)))⟩

/-- Every $\alpha\beta$-window `w` admits an infinite subset $S \subseteq \mathbb{N}$ of
$\alpha\beta$-density $0$. -/
theorem exists_infinite_hasAlphaBetaDensity_zero (w : AlphaBetaWindow) :
    ∃ S : Set ℕ, S.Infinite ∧ HasAlphaBetaDensity w S 0 := by
  have hlen_nat : Tendsto w.windowLen atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ (w.β n - w.α n)) w.tendsto_sub
  have hex : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, (k + 1) ^ 2 ≤ w.windowLen n :=
    fun k ↦ eventually_atTop.mp (hlen_nat.eventually_ge_atTop ((k + 1) ^ 2))
  choose N₀ hN₀ using hex
  let M : ℕ → ℕ := fun k ↦
    Nat.rec (motive := fun _ ↦ ℕ) (N₀ 0) (fun m prev ↦ max (prev + 1) (N₀ (m + 1))) k
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun m ↦ by
    change M m < max (M m + 1) (N₀ (m + 1))
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (M m)) (le_max_left _ _)
  have hM_ge : ∀ k : ℕ, N₀ k ≤ M k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hM_len : ∀ k n : ℕ, M k ≤ n → (k + 1) ^ 2 ≤ w.windowLen n :=
    fun k n hn ↦ hN₀ k n ((hM_ge k).trans hn)
  let s : ℕ → ℕ := fun k ↦
    Nat.rec (motive := fun _ ↦ ℕ) (w.β (M 0) + 1)
      (fun m prev ↦ max (prev + 1) (w.β (M (m + 1)) + 1)) k
  have hs_strict : StrictMono s := strictMono_nat_of_lt_succ fun m ↦ by
    change s m < max (s m + 1) (w.β (M (m + 1)) + 1)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (s m)) (le_max_left _ _)
  have hs_gt_beta : ∀ k : ℕ, w.β (M k) < s k := fun k ↦ by
    cases k with
    | zero => exact Nat.lt_succ_self (w.β (M 0))
    | succ m => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  refine ⟨Set.range s, Set.infinite_range_of_injective hs_strict.injective, ?_⟩
  rw [hasAlphaBetaDensity_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
  rw [eventually_atTop]
  refine ⟨M J, fun n hn ↦ ?_⟩
  obtain ⟨j, hMjn, hnMj1⟩ :=
    exists_mem_Ico_of_strictMono_ab hM_strict ((hM_strict.monotone (Nat.zero_le J)).trans hn)
  have hJj : J ≤ j :=
    Nat.lt_succ_iff.mp (hM_strict.lt_iff_lt.mp (lt_of_le_of_lt hn hnMj1))
  have hsub : (Set.range s ∩ Set.Icc (w.α n) (w.β n)) ⊆
      (((Finset.range (j + 1)).image s : Finset ℕ) : Set ℕ) := by
    rintro m ⟨⟨k, rfl⟩, _, hkβ⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
    by_contra! hge
    have hnMk : n ≤ M k := (le_of_lt hnMj1).trans (hM_strict.monotone hge)
    have hlt : w.β n < s k := (w.mono_right hnMk).trans_lt (hs_gt_beta k)
    exact not_lt_of_ge hkβ hlt
  have hcard : w.windowCard (Set.range s) n ≤ j + 1 := by
    calc w.windowCard (Set.range s) n
        ≤ (((Finset.range (j + 1)).image s : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((Finset.range (j + 1)).image s).card := Set.ncard_coe_finset _
      _ ≤ (Finset.range (j + 1)).card := Finset.card_image_le
      _ = j + 1 := Finset.card_range (j + 1)
  have hlen_ge : (j + 1) ^ 2 ≤ w.windowLen n := hM_len j n hMjn
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hnum : (w.windowCard (Set.range s) n : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hcard
  have hden : ((j : ℝ) + 1) ^ 2 ≤ (w.windowLen n : ℝ) := by exact_mod_cast hlen_ge
  have hratio : (w.windowCard (Set.range s) n : ℝ) / (w.windowLen n : ℝ) ≤
      1 / ((j : ℝ) + 1) := by
    calc (w.windowCard (Set.range s) n : ℝ) / (w.windowLen n : ℝ)
        ≤ ((j : ℝ) + 1) / ((j : ℝ) + 1) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 1 / ((j : ℝ) + 1) := by field_simp
  have hjJ_inv : 1 / ((j : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (w.windowCard_div_nonneg (Set.range s) n)]
  exact hratio.trans_lt (hjJ_inv.trans_lt hJ)

end SparseDensityZero

/-! ### $\alpha\beta$-Statistical Convergence, Classical Bridges, and Separating Witnesses -/

section AlphaBetaStatConv

/-- A sequence `x : ℕ → X` in a pseudo-metric space is *$\alpha\beta$-statistically convergent*
to `a : X` with respect to `w : AlphaBetaWindow` if for every $\varepsilon > 0$, the set
$\{k \in \mathbb{N} \mid \varepsilon \le \mathrm{dist}(x_k, a)\}$ has $\alpha\beta$-density $0$. -/
@[expose] def IsAlphaBetaStatConvergentTo {X : Type*} [PseudoMetricSpace X] (w : AlphaBetaWindow)
    (x : ℕ → X) (a : X) : Prop :=
  ∀ ε > 0, HasAlphaBetaDensity w {k : ℕ | ε ≤ dist (x k) a} 0

/-- Definitional unfolding of `PaperLib.Filter.IsAlphaBetaStatConvergentTo`. -/
lemma isAlphaBetaStatConvergentTo_def {X : Type*} [PseudoMetricSpace X] (w : AlphaBetaWindow)
    (x : ℕ → X) (a : X) :
    IsAlphaBetaStatConvergentTo w x a =
      ∀ ε > 0, HasAlphaBetaDensity w {k : ℕ | ε ≤ dist (x k) a} 0 :=
  rfl

/-- Characterization of `PaperLib.Filter.IsAlphaBetaStatConvergentTo`. -/
@[grind =]
lemma isAlphaBetaStatConvergentTo_iff {X : Type*} [PseudoMetricSpace X] {w : AlphaBetaWindow}
    {x : ℕ → X} {a : X} :
    IsAlphaBetaStatConvergentTo w x a ↔
      ∀ ε > 0, HasAlphaBetaDensity w {k : ℕ | ε ≤ dist (x k) a} 0 :=
  Iff.rfl

/-- Density-$1$ neighborhood characterization of `PaperLib.Filter.IsAlphaBetaStatConvergentTo`. -/
theorem isAlphaBetaStatConvergentTo_iff_lt {X : Type*} [PseudoMetricSpace X]
    {w : AlphaBetaWindow} {x : ℕ → X} {a : X} :
    IsAlphaBetaStatConvergentTo w x a ↔
      ∀ ε > 0, HasAlphaBetaDensity w {k : ℕ | dist (x k) a < ε} 1 := by
  rw [isAlphaBetaStatConvergentTo_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  have hcompl1 : ({k : ℕ | ε ≤ dist (x k) a} : Set ℕ)ᶜ = {k : ℕ | dist (x k) a < ε} := by
    ext k
    simp [not_le]
  have hcompl2 : ({k : ℕ | dist (x k) a < ε} : Set ℕ)ᶜ = {k : ℕ | ε ≤ dist (x k) a} := by
    ext k
    simp [not_lt]
  constructor
  · intro h
    simpa only [hcompl1, sub_zero] using h.compl
  · intro h
    simpa only [hcompl2, sub_self] using h.compl

/-- Every constant sequence $k \mapsto a$ is $\alpha\beta$-statistically convergent to $a$. -/
@[simp]
theorem isAlphaBetaStatConvergentTo_const {X : Type*} [PseudoMetricSpace X]
    (w : AlphaBetaWindow) (a : X) :
    IsAlphaBetaStatConvergentTo w (fun _ : ℕ ↦ a) a := by
  intro ε hε
  have hnot : ¬ ε ≤ (0 : ℝ) := not_le_of_gt hε
  simpa only [dist_self, hnot, Set.ofPred_false] using hasAlphaBetaDensity_empty w

/-- Ordinary convergence implies $\alpha\beta$-statistical convergence for every window `w`. -/
theorem Tendsto.isAlphaBetaStatConvergentTo {X : Type*} [PseudoMetricSpace X]
    {w : AlphaBetaWindow} {x : ℕ → X} {a : X} (hx : Tendsto x atTop (𝓝 a)) :
    IsAlphaBetaStatConvergentTo w x a := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx ε hε)
  refine hasAlphaBetaDensity_eq_zero_of_finite w ((Set.finite_Iio N).subset fun k hk ↦ ?_)
  rw [Set.mem_ofPred_eq] at hk
  rw [Set.mem_Iio]
  by_contra! hle
  exact not_lt_of_ge hk (hN k hle)

/-- Any two $\alpha\beta$-statistical limits $a, b$ of the same sequence in a pseudo-metric space
satisfy $\mathrm{dist}(a, b) = 0$. -/
theorem IsAlphaBetaStatConvergentTo.dist_eq_zero {X : Type*} [PseudoMetricSpace X]
    {w : AlphaBetaWindow} {x : ℕ → X} {a b : X}
    (ha : IsAlphaBetaStatConvergentTo w x a) (hb : IsAlphaBetaStatConvergentTo w x b) :
    dist a b = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
  have hinter : HasAlphaBetaDensity w
      ({k : ℕ | dist (x k) a < ε / 2} ∩ {k : ℕ | dist (x k) b < ε / 2}) 1 :=
    ((isAlphaBetaStatConvergentTo_iff_lt.mp ha) (ε / 2) (half_pos hε)).inter_one
      ((isAlphaBetaStatConvergentTo_iff_lt.mp hb) (ε / 2) (half_pos hε))
  obtain ⟨k, hka, hkb⟩ := (hinter.infinite_of_pos one_pos).nonempty
  rw [Set.mem_ofPred_eq] at hka hkb
  have hle : dist a b < ε := by
    calc dist a b
        ≤ dist a (x k) + dist (x k) b := dist_triangle _ _ _
      _ = dist (x k) a + dist (x k) b := by rw [dist_comm a (x k)]
      _ < ε / 2 + ε / 2 := add_lt_add hka hkb
      _ = ε := add_halves ε
  linarith

/-- Uniqueness of the $\alpha\beta$-statistical limit in any metric space. -/
theorem IsAlphaBetaStatConvergentTo.unique {X : Type*} [MetricSpace X] {w : AlphaBetaWindow}
    {x : ℕ → X} {a b : X} (ha : IsAlphaBetaStatConvergentTo w x a)
    (hb : IsAlphaBetaStatConvergentTo w x b) : a = b :=
  _root_.dist_eq_zero.mp (ha.dist_eq_zero hb)

/-- Linearity of $\alpha\beta$-statistical convergence under addition in a normed group. -/
theorem IsAlphaBetaStatConvergentTo.add {X : Type*} [NormedAddCommGroup X]
    {w : AlphaBetaWindow} {x y : ℕ → X} {a b : X}
    (hx : IsAlphaBetaStatConvergentTo w x a) (hy : IsAlphaBetaStatConvergentTo w y b) :
    IsAlphaBetaStatConvergentTo w (x + y) (a + b) := by
  intro ε hε
  have hsub : {k : ℕ | ε ≤ dist ((x + y) k) (a + b)} ⊆
      {k : ℕ | ε / 2 ≤ dist (x k) a} ∪ {k : ℕ | ε / 2 ≤ dist (y k) b} := by
    intro k hk
    rw [Set.mem_ofPred_eq] at hk
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra! hlt
    have htri : dist ((x + y) k) (a + b) ≤ dist (x k) a + dist (y k) b := by
      simpa only [Pi.add_apply, dist_eq_norm, add_sub_add_comm] using
        norm_add_le (x k - a) (y k - b)
    linarith [hlt.1, hlt.2]
  exact ((hx (ε / 2) (half_pos hε)).union_zero (hy (ε / 2) (half_pos hε))).mono_zero hsub

/-- If $\{k \in \mathbb{N} \mid x_k \ne a\}$ has $\alpha\beta$-density $0$, then $x$ converges
$\alpha\beta$-statistically to $a$. -/
theorem IsAlphaBetaStatConvergentTo.of_density_zero_ne {X : Type*} [PseudoMetricSpace X]
    {w : AlphaBetaWindow} {x : ℕ → X} {a : X}
    (h : HasAlphaBetaDensity w {k : ℕ | x k ≠ a} 0) :
    IsAlphaBetaStatConvergentTo w x a := by
  intro ε hε
  refine h.mono_zero fun k hk ↦ ?_
  rw [Set.mem_ofPred_eq] at hk ⊢
  intro heq
  rw [heq, dist_self] at hk
  exact not_lt_of_ge hk hε

/-- Norm comparison criterion for $\alpha\beta$-statistical convergence: if
$\|x_k - a\| \le \|y_k\|$ for all $k \in \mathbb{N}$ and $y$ converges
$\alpha\beta$-statistically to $0$, then $x$ converges $\alpha\beta$-statistically to $a$. -/
theorem IsAlphaBetaStatConvergentTo.of_norm_le {X E : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup E] {w : AlphaBetaWindow} {x : ℕ → X} {y : ℕ → E} {a : X}
    (hle : ∀ k : ℕ, ‖x k - a‖ ≤ ‖y k‖) (hy : IsAlphaBetaStatConvergentTo w y 0) :
    IsAlphaBetaStatConvergentTo w x a := by
  intro ε hε
  refine (hy ε hε).mono_zero fun k hk ↦ ?_
  rw [Set.mem_ofPred_eq] at hk ⊢
  rw [dist_eq_norm] at hk
  rw [dist_zero_right]
  exact hk.trans (hle k)

/-- Exact bridge between $\alpha\beta$-density with respect to `AlphaBetaWindow.natWindow` and
classical asymptotic natural density `ProbabilityTheory.HasAsymptoticDensity`. -/
theorem hasAlphaBetaDensity_natWindow_iff {B : Set ℕ} {d : ℝ} :
    HasAlphaBetaDensity AlphaBetaWindow.natWindow B d ↔
      ProbabilityTheory.HasAsymptoticDensity B d := by
  rw [hasAlphaBetaDensity_iff,
    PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc]
  have hfun :
      (fun n : ℕ ↦ (AlphaBetaWindow.natWindow.windowCard B n : ℝ) /
        (AlphaBetaWindow.natWindow.windowLen n : ℝ)) =
      fun n : ℕ ↦ (Dynamics.prefixCardIcc B (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    ext n
    have hcard : AlphaBetaWindow.natWindow.windowCard B n = Dynamics.prefixCardIcc B (n + 1) := by
      rw [AlphaBetaWindow.windowCard_def, Dynamics.prefixCardIcc_def,
        AlphaBetaWindow.natWindow_alpha, AlphaBetaWindow.natWindow_beta]
    have hlen : AlphaBetaWindow.natWindow.windowLen n = n + 1 := by
      rw [AlphaBetaWindow.windowLen_def, AlphaBetaWindow.natWindow_alpha,
        AlphaBetaWindow.natWindow_beta]
      omega
    rw [hcard, hlen]
  rw [hfun]
  exact tendsto_add_atTop_iff_nat (f := fun N : ℕ ↦ (Dynamics.prefixCardIcc B N : ℝ) / (N : ℝ)) 1

/-- Equivalence between `AlphaBetaWindow.natWindow`-statistical convergence and classical
statistical convergence `PaperLib.Filter.IsStatisticallyConvergentTo`. -/
theorem isAlphaBetaStatConvergentTo_natWindow_iff {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} {a : X} :
    IsAlphaBetaStatConvergentTo AlphaBetaWindow.natWindow x a ↔
      PaperLib.Filter.IsStatisticallyConvergentTo x a := by
  rw [isAlphaBetaStatConvergentTo_iff,
    PaperLib.Filter.isStatisticallyConvergentTo_iff_compl_zero]
  exact forall₂_congr fun _ _ ↦ hasAlphaBetaDensity_natWindow_iff

private lemma hasAlphaBetaDensity_sqWindow_zero_iff {B : Set ℕ} :
    HasAlphaBetaDensity AlphaBetaWindow.sqWindow B 0 ↔
      ProbabilityTheory.HasAsymptoticDensity B 0 := by
  rw [hasAlphaBetaDensity_iff,
    PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc]
  have hterm : ∀ n : ℕ,
      (AlphaBetaWindow.sqWindow.windowCard B n : ℝ) /
        (AlphaBetaWindow.sqWindow.windowLen n : ℝ) =
      (Dynamics.prefixCardIcc B ((n + 1) ^ 2) : ℝ) / (((n + 1) ^ 2 : ℕ) : ℝ) := fun n ↦ by
    have hcard : AlphaBetaWindow.sqWindow.windowCard B n =
        Dynamics.prefixCardIcc B ((n + 1) ^ 2) := by
      rw [AlphaBetaWindow.windowCard_def, Dynamics.prefixCardIcc_def,
        AlphaBetaWindow.sqWindow_alpha, AlphaBetaWindow.sqWindow_beta]
    have hlen : AlphaBetaWindow.sqWindow.windowLen n = (n + 1) ^ 2 := by
      rw [AlphaBetaWindow.windowLen_def, AlphaBetaWindow.sqWindow_alpha,
        AlphaBetaWindow.sqWindow_beta]
      have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
      exact Nat.sub_add_cancel h1
    rw [hcard, hlen]
  constructor
  · intro hsq
    have hsq' : Tendsto
        (fun n : ℕ ↦ (Dynamics.prefixCardIcc B ((n + 1) ^ 2) : ℝ) / (((n + 1) ^ 2 : ℕ) : ℝ))
        atTop (𝓝 0) :=
      hsq.congr hterm
    have hsqrt : Tendsto (fun N : ℕ ↦ Nat.sqrt N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨M ^ 2, fun N hN ↦ Nat.le_sqrt'.mpr hN⟩
    have hcomp : Tendsto
        (fun N : ℕ ↦ (Dynamics.prefixCardIcc B ((Nat.sqrt N + 1) ^ 2) : ℝ) /
          (((Nat.sqrt N + 1) ^ 2 : ℕ) : ℝ))
        atTop (𝓝 0) :=
      hsq'.comp hsqrt
    have hratio : Tendsto
        (fun N : ℕ ↦ (((Nat.sqrt N + 1) ^ 2 : ℕ) : ℝ) / (((Nat.sqrt N) ^ 2 : ℕ) : ℝ))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 + 1 / (m : ℝ)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
        (tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).pow 2
      have h2 : Tendsto (fun N : ℕ ↦ (1 + 1 / (Nat.sqrt N : ℝ)) ^ 2) atTop (𝓝 1) := by
        have hc := h1.comp hsqrt
        have heq : ((fun m : ℕ ↦ (1 + 1 / (m : ℝ)) ^ 2) ∘ fun N : ℕ ↦ Nat.sqrt N) =
            fun N : ℕ ↦ (1 + 1 / (Nat.sqrt N : ℝ)) ^ 2 := rfl
        rw [heq] at hc
        simpa only [add_zero, one_pow] using hc
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hm_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hN)
      push_cast
      field_simp
    have hprod : Tendsto
        (fun N : ℕ ↦
          ((Dynamics.prefixCardIcc B ((Nat.sqrt N + 1) ^ 2) : ℝ) /
            (((Nat.sqrt N + 1) ^ 2 : ℕ) : ℝ)) *
          ((((Nat.sqrt N + 1) ^ 2 : ℕ) : ℝ) / (((Nat.sqrt N) ^ 2 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have hm := hcomp.mul hratio
      rw [zero_mul] at hm
      exact hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
      (Eventually.of_forall (Dynamics.prefixCardIcc_div_nonneg B)) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hm_pos : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr hN
    have hm_sq_pos : (0 : ℝ) < (((Nat.sqrt N) ^ 2 : ℕ) : ℝ) := by positivity
    have hle_N : (Nat.sqrt N) ^ 2 ≤ N := Nat.sqrt_le' N
    have hN_lt : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
    have hcard_le : Dynamics.prefixCardIcc B N ≤
        Dynamics.prefixCardIcc B ((Nat.sqrt N + 1) ^ 2) := by
      rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
      exact Set.ncard_le_ncard
        (Set.inter_subset_inter_right B (Set.Icc_subset_Icc_right hN_lt.le))
        ((Set.finite_Icc 1 ((Nat.sqrt N + 1) ^ 2)).subset Set.inter_subset_right)
    have hmul_eq :
        ((Dynamics.prefixCardIcc B ((Nat.sqrt N + 1) ^ 2) : ℝ) /
          (((Nat.sqrt N + 1) ^ 2 : ℕ) : ℝ)) *
        ((((Nat.sqrt N + 1) ^ 2 : ℕ) : ℝ) / (((Nat.sqrt N) ^ 2 : ℕ) : ℝ)) =
        (Dynamics.prefixCardIcc B ((Nat.sqrt N + 1) ^ 2) : ℝ) /
          (((Nat.sqrt N) ^ 2 : ℕ) : ℝ) := by
      have hden_pos : (((Nat.sqrt N + 1) ^ 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hmul_eq]
    exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard_le) hm_sq_pos
      (Nat.cast_le.mpr hle_N)
  · intro hcl
    have hsub : Tendsto (fun n : ℕ ↦ (n + 1) ^ 2) atTop atTop := by
      refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
      change n ≤ (n + 1) ^ 2
      nlinarith
    exact (hcl.comp hsub).congr fun n ↦ (hterm n).symm

/-- Equivalence between `AlphaBetaWindow.sqWindow`-statistical convergence and classical
statistical convergence `PaperLib.Filter.IsStatisticallyConvergentTo`. -/
theorem isAlphaBetaStatConvergentTo_sqWindow_iff {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} {a : X} :
    IsAlphaBetaStatConvergentTo AlphaBetaWindow.sqWindow x a ↔
      PaperLib.Filter.IsStatisticallyConvergentTo x a := by
  rw [isAlphaBetaStatConvergentTo_iff,
    PaperLib.Filter.isStatisticallyConvergentTo_iff_compl_zero]
  exact forall₂_congr fun _ _ ↦ hasAlphaBetaDensity_sqWindow_zero_iff

/-- Unbounded dyadic-spike real sequence: `k` when `k = 2^m` for some `m : ℕ`, and `0`
otherwise. -/
@[expose] noncomputable def powTwoSpikeSeq (k : ℕ) : ℝ := by
  classical exact if ∃ m : ℕ, k = 2 ^ m then (k : ℝ) else 0

/-- Definitional unfolding of `PaperLib.Filter.powTwoSpikeSeq`. -/
lemma powTwoSpikeSeq_def (k : ℕ) :
    powTwoSpikeSeq k = by classical exact if ∃ m : ℕ, k = 2 ^ m then (k : ℝ) else 0 :=
  rfl

/-- Evaluation of `PaperLib.Filter.powTwoSpikeSeq` at powers of $2$. -/
@[simp]
theorem powTwoSpikeSeq_pow_two (m : ℕ) : powTwoSpikeSeq (2 ^ m) = (2 : ℝ) ^ m := by
  rw [powTwoSpikeSeq_def]
  split_ifs with h
  · push_cast; rfl
  · exact absurd ⟨m, rfl⟩ h

/-- `PaperLib.Filter.powTwoSpikeSeq` converges $\alpha\beta$-statistically to $0$ with respect to
`AlphaBetaWindow.sqWindow`. -/
theorem isAlphaBetaStatConvergentTo_sqWindow_powTwoSpikeSeq_zero :
    IsAlphaBetaStatConvergentTo AlphaBetaWindow.sqWindow powTwoSpikeSeq 0 := by
  refine IsAlphaBetaStatConvergentTo.of_density_zero_ne ?_
  refine hasAlphaBetaDensity_sqWindow_pow_two_zero.mono_zero fun k hk ↦ ?_
  rw [Set.mem_ofPred_eq] at hk ⊢
  rw [powTwoSpikeSeq_def] at hk
  split_ifs at hk with hex
  · exact hex
  · exact absurd rfl hk

/-- `PaperLib.Filter.squareIndicatorSeq` converges $\alpha\beta$-statistically to $0$ with
respect to `AlphaBetaWindow.sqWindow`. -/
theorem isAlphaBetaStatConvergentTo_sqWindow_squareIndicatorSeq_zero :
    IsAlphaBetaStatConvergentTo AlphaBetaWindow.sqWindow
      PaperLib.Filter.squareIndicatorSeq 0 :=
  isAlphaBetaStatConvergentTo_sqWindow_iff.mpr
    PaperLib.Filter.isStatisticallyConvergentTo_squareIndicatorSeq_zero

/-- `PaperLib.Filter.powTwoSpikeSeq` does not converge ordinarily to any real number
$a \in \mathbb{R}$. -/
theorem not_exists_tendsto_powTwoSpikeSeq :
    ¬ ∃ a : ℝ, Tendsto powTwoSpikeSeq atTop (𝓝 a) := by
  rintro ⟨a, ha⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ha 1 one_pos)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) (|a| + 1))
  have hmN : N ≤ 2 ^ m := by
    have h1 : (N : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    have h2 : N < m := Nat.cast_lt.mp h1
    exact h2.le.trans (Nat.lt_two_pow_self (n := m)).le
  have hdist := hN (2 ^ m) hmN
  rw [powTwoSpikeSeq_pow_two, Real.dist_eq, abs_lt] at hdist
  have hma : |a| + 1 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hm2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  linarith [le_abs_self a]

/-- Unbounded dyadic-gap real sequence: `k` when $2^{2m+1} < k < 2^{2m+2}$ for some
$m \in \mathbb{N}$, and `0` otherwise. -/
@[expose] noncomputable def dyadicGapSpikeSeq (k : ℕ) : ℝ := by
  classical exact
    if ∃ m : ℕ, 2 ^ (2 * m + 1) < k ∧ k < 2 ^ (2 * (m + 1)) then (k : ℝ) else 0

/-- Definitional unfolding of `PaperLib.Filter.dyadicGapSpikeSeq`. -/
lemma dyadicGapSpikeSeq_def (k : ℕ) :
    dyadicGapSpikeSeq k = by
      classical exact
        if ∃ m : ℕ, 2 ^ (2 * m + 1) < k ∧ k < 2 ^ (2 * (m + 1)) then (k : ℝ) else 0 :=
  rfl

/-- `PaperLib.Filter.dyadicGapSpikeSeq` vanishes on every window $[2^{2n}, 2^{2n+1}]$ of
`AlphaBetaWindow.dyadicEvenWindow`. -/
lemma dyadicGapSpikeSeq_eq_zero_of_mem_dyadicEvenWindow {n k : ℕ}
    (hk : k ∈ Set.Icc (AlphaBetaWindow.dyadicEvenWindow.α n)
      (AlphaBetaWindow.dyadicEvenWindow.β n)) :
    dyadicGapSpikeSeq k = 0 := by
  classical
  rw [AlphaBetaWindow.dyadicEvenWindow_alpha, AlphaBetaWindow.dyadicEvenWindow_beta,
    Set.mem_Icc] at hk
  rw [dyadicGapSpikeSeq_def, ite_eq_right_iff]
  rintro ⟨m, hm1, hm2⟩
  rcases lt_or_ge m n with hlt | hge
  · have hpow : 2 ^ (2 * (m + 1)) ≤ 2 ^ (2 * n) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hpow : 2 ^ (2 * n + 1) ≤ 2 ^ (2 * m + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- `PaperLib.Filter.dyadicGapSpikeSeq` converges $\alpha\beta$-statistically to $0$ with respect to
`AlphaBetaWindow.dyadicEvenWindow`. -/
theorem isAlphaBetaStatConvergentTo_dyadicEvenWindow_dyadicGapSpikeSeq_zero :
    IsAlphaBetaStatConvergentTo AlphaBetaWindow.dyadicEvenWindow dyadicGapSpikeSeq 0 := by
  intro ε hε
  have hzero : ∀ n : ℕ,
      (AlphaBetaWindow.dyadicEvenWindow.windowCard
        {k : ℕ | ε ≤ dist (dyadicGapSpikeSeq k) 0} n : ℝ) /
      (AlphaBetaWindow.dyadicEvenWindow.windowLen n : ℝ) = 0 := fun n ↦ by
    have he : {k : ℕ | ε ≤ dist (dyadicGapSpikeSeq k) 0} ∩
        Set.Icc (AlphaBetaWindow.dyadicEvenWindow.α n) (AlphaBetaWindow.dyadicEvenWindow.β n) =
        ∅ := by
      ext k
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hk hIcc
      rw [dyadicGapSpikeSeq_eq_zero_of_mem_dyadicEvenWindow hIcc, dist_self] at hk
      exact not_lt_of_ge hk hε
    rw [AlphaBetaWindow.windowCard_def, he, Set.ncard_empty, Nat.cast_zero, zero_div]
  rw [hasAlphaBetaDensity_iff, funext hzero]
  exact tendsto_const_nhds

/-- `PaperLib.Filter.dyadicGapSpikeSeq` does not converge ordinarily to any real number
$a \in \mathbb{R}$. -/
theorem not_exists_tendsto_dyadicGapSpikeSeq :
    ¬ ∃ a : ℝ, Tendsto dyadicGapSpikeSeq atTop (𝓝 a) := by
  classical
  rintro ⟨a, ha⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ha 1 one_pos)
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((N + 1 : ℕ) : ℝ) (|a| + 1))
  have hm1 : 1 ≤ m := by
    have hlt : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt
      (le_trans (by linarith [abs_nonneg a] : (1 : ℝ) ≤ |a| + 1) (le_max_right _ _)) hm
    have hlt_nat : 1 < m := by exact_mod_cast hlt
    exact hlt_nat.le
  let k : ℕ := 2 ^ (2 * m + 1) + 1
  have hpow_pos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by decide)
  have hpow1 : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [pow_succ]; ring
  have hpow2 : 2 ^ (2 * (m + 1)) = 2 * 2 ^ (2 * m + 1) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
    ring
  have hk_gt : 2 ^ (2 * m + 1) < k := Nat.lt_succ_self _
  have hk_lt : k < 2 ^ (2 * (m + 1)) := by dsimp only [k]; omega
  have hk_val : dyadicGapSpikeSeq k = (k : ℝ) := by
    rw [dyadicGapSpikeSeq_def, ite_eq_left_iff]
    exact fun h ↦ absurd ⟨m, hk_gt, hk_lt⟩ h
  have h2m : m ≤ 2 ^ (2 * m + 1) :=
    (by omega : m ≤ 2 * m + 1).trans (Nat.lt_two_pow_self (n := 2 * m + 1)).le
  have hk_ge_N : N ≤ k := by
    have h1 : ((N + 1 : ℕ) : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    have h2 : N + 1 < m := (Nat.cast_lt (α := ℝ)).mp h1
    omega
  have hdist := hN k hk_ge_N
  rw [hk_val, Real.dist_eq, abs_lt] at hdist
  have hma : |a| + 1 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hmk : (m : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : m < k)
  linarith [le_abs_self a]

/-- `PaperLib.Filter.dyadicGapSpikeSeq` does not converge classically statistically to any real
number $a \in \mathbb{R}$. -/
theorem not_exists_isStatisticallyConvergentTo_dyadicGapSpikeSeq :
    ¬ ∃ a : ℝ, PaperLib.Filter.IsStatisticallyConvergentTo dyadicGapSpikeSeq a := by
  classical
  rintro ⟨a, ha⟩
  rw [PaperLib.Filter.isStatisticallyConvergentTo_iff_compl_zero] at ha
  rcases eq_or_ne a 0 with rfl | ha0
  · have hdens := (PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc).mp
      (ha 1 one_pos)
    have hsub_seq : Tendsto (fun m : ℕ ↦ 2 ^ (2 * (m + 1))) atTop atTop := by
      refine tendsto_atTop_mono (fun m ↦ ?_) tendsto_id
      change m ≤ 2 ^ (2 * (m + 1))
      exact (by omega : m ≤ 2 * (m + 1)).trans (Nat.lt_two_pow_self (n := 2 * (m + 1))).le
    have hlim : Tendsto
        (fun m : ℕ ↦ (Dynamics.prefixCardIcc
          {k : ℕ | 1 ≤ dist (dyadicGapSpikeSeq k) 0} (2 ^ (2 * (m + 1))) : ℝ) /
          ((2 ^ (2 * (m + 1)) : ℕ) : ℝ))
        atTop (𝓝 0) :=
      hdens.comp hsub_seq
    have hge : ∀ᶠ m : ℕ in atTop,
        (1 / 4 : ℝ) ≤ (Dynamics.prefixCardIcc
          {k : ℕ | 1 ≤ dist (dyadicGapSpikeSeq k) 0} (2 ^ (2 * (m + 1))) : ℝ) /
          ((2 ^ (2 * (m + 1)) : ℕ) : ℝ) := by
      refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
      let lo : ℕ := 2 ^ (2 * m + 1) + 1
      let hi : ℕ := 2 ^ (2 * (m + 1)) - 1
      have hpow_ge : 8 ≤ 2 ^ (2 * m + 1) :=
        (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hpow2 : 2 ^ (2 * (m + 1)) = 2 * 2 ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
        ring
      have hsub : (((Finset.Icc lo hi : Finset ℕ) : Set ℕ)) ⊆
          {k : ℕ | 1 ≤ dist (dyadicGapSpikeSeq k) 0} ∩ Set.Icc 1 (2 ^ (2 * (m + 1))) := by
        intro k hk
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        have hk_gt : 2 ^ (2 * m + 1) < k := by dsimp only [lo] at hk; omega
        have hk_lt : k < 2 ^ (2 * (m + 1)) := by dsimp only [hi] at hk; omega
        have hk_val : dyadicGapSpikeSeq k = (k : ℝ) := by
          rw [dyadicGapSpikeSeq_def, ite_eq_left_iff]
          exact fun h ↦ absurd ⟨m, hk_gt, hk_lt⟩ h
        refine ⟨?_, by omega, by omega⟩
        rw [Set.mem_ofPred_eq, hk_val, dist_zero_right, Real.norm_of_nonneg (Nat.cast_nonneg k)]
        exact_mod_cast (by omega : 1 ≤ k)
      have hcard : 2 ^ (2 * m + 1) ≤
          Dynamics.prefixCardIcc
            {k : ℕ | 1 ≤ dist (dyadicGapSpikeSeq k) 0} (2 ^ (2 * (m + 1))) + 1 := by
        calc 2 ^ (2 * m + 1) ≤ (hi + 1 - lo) + 1 := by dsimp only [lo, hi]; omega
          _ = (Finset.Icc lo hi).card + 1 := by rw [Nat.card_Icc]
          _ = (((Finset.Icc lo hi : Finset ℕ) : Set ℕ)).ncard + 1 := by
              rw [Set.ncard_coe_finset]
          _ ≤ Dynamics.prefixCardIcc
                {k : ℕ | 1 ≤ dist (dyadicGapSpikeSeq k) 0} (2 ^ (2 * (m + 1))) + 1 :=
              Nat.add_le_add_right
                (Set.ncard_le_ncard hsub
                  ((Set.finite_Icc 1 (2 ^ (2 * (m + 1)))).subset Set.inter_subset_right))
                1
      have hden_pos : (0 : ℝ) < ((2 ^ (2 * (m + 1)) : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hden_pos]
      have h1 : ((2 ^ (2 * (m + 1)) : ℕ) : ℝ) = 2 * ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by
        exact_mod_cast hpow2
      have h2 : (4 : ℝ) ≤ ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 4 ≤ 2 ^ (2 * m + 1))
      have h3 : ((2 ^ (2 * m + 1) : ℕ) : ℝ) ≤
          (Dynamics.prefixCardIcc {k : ℕ | 1 ≤ dist (dyadicGapSpikeSeq k) 0}
            (2 ^ (2 * (m + 1))) : ℝ) + 1 := by
        exact_mod_cast hcard
      linarith
    have hle0 : (1 / 4 : ℝ) ≤ 0 := by
      calc (1 / 4 : ℝ)
          ≤ limsup
              (fun m : ℕ ↦ (Dynamics.prefixCardIcc
                {k : ℕ | 1 ≤ dist (dyadicGapSpikeSeq k) 0} (2 ^ (2 * (m + 1))) : ℝ) /
                ((2 ^ (2 * (m + 1)) : ℕ) : ℝ))
              atTop :=
            Filter.le_limsup_of_frequently_le hge.frequently hlim.isBoundedUnder_le
        _ = 0 := hlim.limsup_eq
    norm_num at hle0
  · have hε : 0 < |a| / 2 := half_pos (abs_pos.mpr ha0)
    have hdens :=
      (PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc).mp
        (ha (|a| / 2) hε)
    have hsub_seq : Tendsto (fun m : ℕ ↦ 2 ^ (2 * m + 1)) atTop atTop := by
      refine tendsto_atTop_mono (fun m ↦ ?_) tendsto_id
      change m ≤ 2 ^ (2 * m + 1)
      exact (by omega : m ≤ 2 * m + 1).trans (Nat.lt_two_pow_self (n := 2 * m + 1)).le
    have hlim : Tendsto
        (fun m : ℕ ↦ (Dynamics.prefixCardIcc
          {k : ℕ | |a| / 2 ≤ dist (dyadicGapSpikeSeq k) a} (2 ^ (2 * m + 1)) : ℝ) /
          ((2 ^ (2 * m + 1) : ℕ) : ℝ))
        atTop (𝓝 0) :=
      hdens.comp hsub_seq
    have hge : ∀ᶠ m : ℕ in atTop,
        (1 / 2 : ℝ) ≤ (Dynamics.prefixCardIcc
          {k : ℕ | |a| / 2 ≤ dist (dyadicGapSpikeSeq k) a} (2 ^ (2 * m + 1)) : ℝ) /
          ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by
      refine eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩
      let lo : ℕ := 2 ^ (2 * m)
      let hi : ℕ := 2 ^ (2 * m + 1)
      have hpow_le : lo ≤ hi := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow1 : hi = 2 * lo := by dsimp only [lo, hi]; rw [pow_succ]; ring
      have hsub : (((Finset.Icc lo hi : Finset ℕ) : Set ℕ)) ⊆
          {k : ℕ | |a| / 2 ≤ dist (dyadicGapSpikeSeq k) a} ∩ Set.Icc 1 hi := by
        intro k hk
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        have hk0 : dyadicGapSpikeSeq k = 0 :=
          dyadicGapSpikeSeq_eq_zero_of_mem_dyadicEvenWindow hk
        have hlo_pos : 1 ≤ lo := Nat.one_le_pow (2 * m) 2 (by decide)
        refine ⟨?_, by omega, hk.2⟩
        rw [Set.mem_ofPred_eq, hk0, dist_zero_left, Real.norm_eq_abs]
        linarith [abs_pos.mpr ha0]
      have hcard : lo ≤ Dynamics.prefixCardIcc
          {k : ℕ | |a| / 2 ≤ dist (dyadicGapSpikeSeq k) a} hi := by
        calc lo ≤ hi + 1 - lo := by omega
          _ = (Finset.Icc lo hi).card := (Nat.card_Icc lo hi).symm
          _ = (((Finset.Icc lo hi : Finset ℕ) : Set ℕ)).ncard := (Set.ncard_coe_finset _).symm
          _ ≤ Dynamics.prefixCardIcc {k : ℕ | |a| / 2 ≤ dist (dyadicGapSpikeSeq k) a} hi :=
              Set.ncard_le_ncard hsub ((Set.finite_Icc 1 hi).subset Set.inter_subset_right)
      have hden_pos : (0 : ℝ) < (hi : ℝ) := by positivity
      rw [le_div_iff₀ hden_pos]
      have h1 : (hi : ℝ) = 2 * (lo : ℝ) := by exact_mod_cast hpow1
      have h2 : (lo : ℝ) ≤ (Dynamics.prefixCardIcc
          {k : ℕ | |a| / 2 ≤ dist (dyadicGapSpikeSeq k) a} hi : ℝ) := by
        exact_mod_cast hcard
      linarith
    have hle0 : (1 / 2 : ℝ) ≤ 0 := by
      calc (1 / 2 : ℝ)
          ≤ limsup
              (fun m : ℕ ↦ (Dynamics.prefixCardIcc
                {k : ℕ | |a| / 2 ≤ dist (dyadicGapSpikeSeq k) a} (2 ^ (2 * m + 1)) : ℝ) /
                ((2 ^ (2 * m + 1) : ℕ) : ℝ))
              atTop :=
            Filter.le_limsup_of_frequently_le hge.frequently hlim.isBoundedUnder_le
        _ = 0 := hlim.limsup_eq
    norm_num at hle0

end AlphaBetaStatConv

/-! ### $\alpha\beta$-Statistical Divergence to $+\infty$ -/

section AlphaBetaStatDiv

/-- A real sequence `x : ℕ → ℝ` is *$\alpha\beta$-statistically divergent to $+\infty$* with
respect to `w : AlphaBetaWindow` if for every $M > 0$, the sublevel set
$\{k \in \mathbb{N} \mid x_k < M\}$ has $\alpha\beta$-density $0$. -/
@[expose] def IsAlphaBetaStatDivergentAtTop (w : AlphaBetaWindow) (x : ℕ → ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → HasAlphaBetaDensity w {k : ℕ | x k < M} 0

/-- Definitional unfolding of `PaperLib.Filter.IsAlphaBetaStatDivergentAtTop`. -/
lemma isAlphaBetaStatDivergentAtTop_def (w : AlphaBetaWindow) (x : ℕ → ℝ) :
    IsAlphaBetaStatDivergentAtTop w x =
      ∀ M : ℝ, 0 < M → HasAlphaBetaDensity w {k : ℕ | x k < M} 0 :=
  rfl

/-- Characterization of `PaperLib.Filter.IsAlphaBetaStatDivergentAtTop`. -/
@[grind =]
lemma isAlphaBetaStatDivergentAtTop_iff {w : AlphaBetaWindow} {x : ℕ → ℝ} :
    IsAlphaBetaStatDivergentAtTop w x ↔
      ∀ M : ℝ, 0 < M → HasAlphaBetaDensity w {k : ℕ | x k < M} 0 :=
  Iff.rfl

/-- Non-strict sublevel characterization of `PaperLib.Filter.IsAlphaBetaStatDivergentAtTop`. -/
theorem isAlphaBetaStatDivergentAtTop_iff_le {w : AlphaBetaWindow} {x : ℕ → ℝ} :
    IsAlphaBetaStatDivergentAtTop w x ↔
      ∀ M : ℝ, 0 < M → HasAlphaBetaDensity w {k : ℕ | x k ≤ M} 0 := by
  rw [isAlphaBetaStatDivergentAtTop_iff]
  refine ⟨fun h M hM ↦ ?_, fun h M hM ↦ ?_⟩
  · exact (h (M + 1) (by linarith)).mono_zero fun k hk ↦ by
      rw [Set.mem_ofPred_eq] at hk ⊢
      linarith
  · exact (h M hM).mono_zero fun k hk ↦ by
      rw [Set.mem_ofPred_eq] at hk ⊢
      exact hk.le

/-- Ordinary divergence to $+\infty$ implies $\alpha\beta$-statistical divergence to $+\infty$ for
every window `w`. -/
theorem Tendsto.isAlphaBetaStatDivergentAtTop {w : AlphaBetaWindow} {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop) : IsAlphaBetaStatDivergentAtTop w x := by
  intro M _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually_ge_atTop M)
  refine hasAlphaBetaDensity_eq_zero_of_finite w ((Set.finite_Iio N).subset fun k hk ↦ ?_)
  rw [Set.mem_ofPred_eq] at hk
  rw [Set.mem_Iio]
  by_contra! hle
  exact not_lt_of_ge (hN k hle) hk

/-- No sequence bounded above can be $\alpha\beta$-statistically divergent to $+\infty$. -/
theorem not_isAlphaBetaStatDivergentAtTop_of_bddAbove {w : AlphaBetaWindow} {x : ℕ → ℝ}
    (hx : BddAbove (Set.range x)) : ¬ IsAlphaBetaStatDivergentAtTop w x := by
  intro hdiv
  obtain ⟨B, hB⟩ := hx
  let M : ℝ := max B 0 + 1
  have hM : 0 < M := by positivity
  have huniv : {k : ℕ | x k < M} = Set.univ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hkB : x k ≤ B := hB ⟨k, rfl⟩
    have hBM : B < M := by dsimp only [M]; linarith [le_max_left B 0]
    exact hkB.trans_lt hBM
  have h0 : HasAlphaBetaDensity w Set.univ 0 := huniv ▸ hdiv M hM
  exact zero_ne_one (h0.unique (hasAlphaBetaDensity_univ w))

/-- No constant sequence is $\alpha\beta$-statistically divergent to $+\infty$. -/
theorem not_isAlphaBetaStatDivergentAtTop_const (w : AlphaBetaWindow) (c : ℝ) :
    ¬ IsAlphaBetaStatDivergentAtTop w (fun _ : ℕ ↦ c) :=
  not_isAlphaBetaStatDivergentAtTop_of_bddAbove ⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

end AlphaBetaStatDiv

end PaperLib.Filter
