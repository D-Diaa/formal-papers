module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.PiLex
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.Dynamics.IntervalMap.AffineCantorSet

/-!
# Symmetric Cantor Sets and Newhouse Thickness

This module formalizes symmetric Cantor sets $C = \bigcap_{n=0}^{\infty} C_n \subseteq [0, 1]$
parametrized by generation interval lengths $\ell_n$ and removed middle open gap lengths
$d_n > \ell_n$ satisfying $\ell_0 = 1$ and $\ell_{n-1} = 2\ell_n + d_n$ for $n \ge 1$, together with
their Newhouse thickness $\inf_{n \ge 1} \ell_n / d_n$.

## Main definitions

- `PaperLib.MeasureTheory.SymmetricCantorSet`: structure bundling $\ell_n$, $d_n$, positivity,
  $\ell_n < d_n$, and the generation recurrence $\ell_{n-1} = 2\ell_n + d_n$.
- `PaperLib.MeasureTheory.SymmetricCantorSet.ratio`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.ofRatio`: contraction ratios
  $r_n = \ell_n / \ell_{n-1} < 1/3$ and reconstruction from a sequence of ratios in $(0, 1/3)$.
- `PaperLib.MeasureTheory.SymmetricCantorSet.intervalLeft`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.intervalRight`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.stageSet`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.leftEndpoints`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.rightEndpoints`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.boundary`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.carrier`: nested interval tree, finite approximation
  stages, endpoint sets, and carrier set $C = \bigcap_{n=0}^{\infty} C_n$.
- `PaperLib.MeasureTheory.SymmetricCantorSet.newhouseThickness`: Newhouse thickness
  $\inf_{n \ge 1} \ell_n / d_n$.
- `PaperLib.MeasureTheory.SymmetricCantorSet.middleFourthCantor`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.invAddThreeCantor`: concrete positive-thickness ($1/2$)
  and zero-thickness ($0$) symmetric Cantor set witnesses.

## Main results

- `PaperLib.MeasureTheory.SymmetricCantorSet.intervalRight_add_gap_le_intervalLeft`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.disjoint_interval`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.intervalLeft_strictMono_lex`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.intervalRight_strictMono_lex`: gap separation,
  disjointness, and lexicographic monotonicity of generation intervals.
- `PaperLib.MeasureTheory.SymmetricCantorSet.intervalLeft_add_intervalRight_rev`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.one_sub_mem_carrier_iff`: reflection symmetry
  $x \mapsto 1 - x$.
- `PaperLib.MeasureTheory.SymmetricCantorSet.ncard_leftEndpoints_eq_two_pow`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.ncard_boundary_eq_two_pow_succ`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.isCompact_carrier`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.uncountable_carrier`: exact endpoint counts $2^n$ and
  $2^{n+1}$, compactness, and uncountability.
- `PaperLib.MeasureTheory.SymmetricCantorSet.newhouseThickness_eq_zero_of_tendsto_zero`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.newhouseThickness_middleFourthCantor`,
  `PaperLib.MeasureTheory.SymmetricCantorSet.newhouseThickness_invAddThreeCantor`: vanishing
  criterion and explicit Newhouse thickness calculations.

## References

- S. E. Newhouse, *The abundance of wild hyperbolic sets and non-smooth stable sets for
  diffeomorphisms*, Publ. Math. IHÉS **50** (1979), 101–151,
  `doi:10.1007/bf02684771`.
- K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed.,
  John Wiley & Sons, 2003, `doi:10.1002/0470013850`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in
  Advanced Mathematics **44**, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511623813`.
-/

public section

open Filter Topology

namespace PaperLib.MeasureTheory

/-- A symmetric Cantor set $C = \bigcap_{n=0}^{\infty} C_n \subseteq [0, 1]$, specified by its
generation-$n$ interval length $\ell_n$ and the middle open gap length $d_n > \ell_n$ removed at
step $n \ge 1$, subject to $\ell_0 = 1$ and $\ell_{n-1} = 2\ell_n + d_n$. -/
@[ext]
structure SymmetricCantorSet where
  /-- Interval length $\ell_n$ at generation $n \in \mathbb{N}$. -/
  len : ℕ → ℝ
  /-- Middle open gap length $d_n$ removed at generation step $n \ge 1$. -/
  gap : ℕ → ℝ
  /-- The initial interval $[0, 1]$ has length $\ell_0 = 1$. -/
  len_zero : len 0 = 1
  /-- Every generation interval has strictly positive length $\ell_n > 0$. -/
  len_pos : ∀ n : ℕ, 0 < len n
  /-- At every step $n \ge 1$, the removed middle gap exceeds the child length:
  $\ell_n < d_n$. -/
  lt_gap : ∀ n : ℕ, 1 ≤ n → len n < gap n
  /-- Generation length recurrence at step $n \ge 1$: $\ell_{n-1} = 2\ell_n + d_n$. -/
  recurrence : ∀ n : ℕ, 1 ≤ n → len (n - 1) = 2 * len n + gap n

namespace SymmetricCantorSet

attribute [simp] len_zero len_pos

section LengthAndRatio

/-- At every step $n \ge 1$, the middle open gap length $d_n$ is strictly positive. -/
@[simp]
lemma gap_pos (C : SymmetricCantorSet) {n : ℕ} (hn : 1 ≤ n) : 0 < C.gap n :=
  (C.len_pos n).trans (C.lt_gap n hn)

/-- The generation length sequence $\ell_n$ is strictly decreasing. -/
lemma len_strictAnti (C : SymmetricCantorSet) : StrictAnti C.len := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have hrec := C.recurrence (n + 1) (Nat.succ_pos n)
  simp only [Nat.add_sub_cancel] at hrec
  have hgap := C.gap_pos (Nat.succ_pos n)
  have hpos := C.len_pos (n + 1)
  linarith

/-- Any generation length $\ell_m$ with $m \ge j \ge 1$ is strictly smaller than the gap $d_j$. -/
lemma len_le_gap (C : SymmetricCantorSet) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    C.len m < C.gap j :=
  (C.len_strictAnti.antitone hjm).trans_lt (C.lt_gap j hj)

/-- For $1 \le j \le m$, the removed middle gap sequence satisfies $d_m \le d_j$. -/
lemma gap_le_of_le (C : SymmetricCantorSet) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    C.gap m ≤ C.gap j := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hjm with rfl | hlt
    · exact le_rfl
    · have hm1 : 1 ≤ m := by omega
      have hrec := C.recurrence (m + 1) (Nat.succ_pos m)
      simp only [Nat.add_sub_cancel] at hrec
      have hstep : C.gap (m + 1) < C.gap m := by
        linarith [C.lt_gap m hm1, C.len_pos (m + 1)]
      exact hstep.le.trans (ih (Nat.lt_succ_iff.mp hlt))

/-- The $n$-th contraction ratio $r_n = \ell_n / \ell_{n-1}$. -/
noncomputable def ratio (C : SymmetricCantorSet) (n : ℕ) : ℝ :=
  C.len n / C.len (n - 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.SymmetricCantorSet.ratio`. -/
lemma ratio_def (C : SymmetricCantorSet) (n : ℕ) :
    C.ratio n = C.len n / C.len (n - 1) := by
  rw [ratio]

/-- Every contraction ratio $r_n$ is strictly positive. -/
lemma ratio_pos (C : SymmetricCantorSet) (n : ℕ) : 0 < C.ratio n :=
  div_pos (C.len_pos n) (C.len_pos (n - 1))

/-- For $n \ge 1$, the contraction ratio satisfies $r_n < 1 / 3$. -/
lemma ratio_lt_one_third (C : SymmetricCantorSet) {n : ℕ} (hn : 1 ≤ n) :
    C.ratio n < 1 / 3 := by
  have hrec := C.recurrence n hn
  have hlt := C.lt_gap n hn
  rw [ratio_def, div_lt_div_iff₀ (C.len_pos (n - 1)) (by norm_num)]
  linarith

/-- Product formula for the generation length: $\ell_n = \prod_{k=1}^n r_k$. -/
lemma len_eq_prod_ratio (C : SymmetricCantorSet) (n : ℕ) :
    C.len n = ∏ k ∈ Finset.Icc 1 n, C.ratio k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ← ih, ratio_def, Nat.add_sub_cancel]
    exact (mul_div_cancel₀ _ (C.len_pos n).ne').symm

/-- Upper bound on the generation length: $\ell_n \le (1 / 3)^n$ for all $n \in \mathbb{N}$. -/
lemma len_le_pow_one_third (C : SymmetricCantorSet) (n : ℕ) :
    C.len n ≤ (1 / 3 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := C.recurrence (n + 1) (Nat.succ_pos n)
    simp only [Nat.add_sub_cancel] at hrec
    have hlt := C.lt_gap (n + 1) (Nat.succ_pos n)
    have hstep : C.len (n + 1) ≤ (1 / 3 : ℝ) * C.len n := by linarith
    calc
      C.len (n + 1) ≤ (1 / 3 : ℝ) * C.len n := hstep
      _ ≤ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := by gcongr
      _ = (1 / 3 : ℝ) ^ (n + 1) := by ring

/-- The generation lengths $\ell_n$ converge to $0$ as $n \to \infty$. -/
lemma tendsto_len_zero (C : SymmetricCantorSet) : Tendsto C.len atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (fun n ↦ (C.len_pos n).le) C.len_le_pow_one_third

private lemma prod_Icc_succ_sub (r : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∏ k ∈ Finset.Icc 1 n, r k = (∏ k ∈ Finset.Icc 1 (n - 1), r k) * r n := by
  conv_lhs => rw [← Nat.sub_add_cancel hn, Finset.prod_Icc_succ_top (by omega)]
  simp [Nat.sub_add_cancel hn]

/-- Construct a `SymmetricCantorSet` from a sequence of ratios $r_n \in (0, 1/3)$ for $n \ge 1$. -/
@[expose]
noncomputable def ofRatio (r : ℕ → ℝ) (hr₀ : ∀ n, 1 ≤ n → 0 < r n)
    (hr₁ : ∀ n, 1 ≤ n → r n < 1 / 3) : SymmetricCantorSet where
  len n := ∏ k ∈ Finset.Icc 1 n, r k
  gap n := if 1 ≤ n then (1 - 2 * r n) * ∏ k ∈ Finset.Icc 1 (n - 1), r k else 0
  len_zero := by simp
  len_pos n := by exact Finset.prod_pos fun k hk ↦ hr₀ k (Finset.mem_Icc.mp hk).1
  lt_gap n hn := by
    simp only [hn, ↓reduceIte, prod_Icc_succ_sub r hn]
    have hprod_pos : 0 < ∏ k ∈ Finset.Icc 1 (n - 1), r k :=
      Finset.prod_pos fun k hk ↦ hr₀ k (Finset.mem_Icc.mp hk).1
    have hrn : r n < 1 - 2 * r n := by linarith [hr₁ n hn]
    nlinarith
  recurrence n hn := by
    simp only [hn, ↓reduceIte, prod_Icc_succ_sub r hn]
    ring

/-- Evaluation of generation length on `SymmetricCantorSet.ofRatio`. -/
@[simp]
lemma ofRatio_len (r : ℕ → ℝ) (hr₀ : ∀ n, 1 ≤ n → 0 < r n)
    (hr₁ : ∀ n, 1 ≤ n → r n < 1 / 3) (n : ℕ) :
    (ofRatio r hr₀ hr₁).len n = ∏ k ∈ Finset.Icc 1 n, r k := by
  rw [ofRatio]

/-- Evaluation of contraction ratio at $n \ge 1$ on `SymmetricCantorSet.ofRatio`. -/
@[simp]
lemma ofRatio_ratio (r : ℕ → ℝ) (hr₀ : ∀ n, 1 ≤ n → 0 < r n)
    (hr₁ : ∀ n, 1 ≤ n → r n < 1 / 3) {n : ℕ} (hn : 1 ≤ n) :
    (ofRatio r hr₀ hr₁).ratio n = r n := by
  rw [ratio_def, ofRatio_len, ofRatio_len, prod_Icc_succ_sub r hn]
  have hprod_pos : 0 < ∏ k ∈ Finset.Icc 1 (n - 1), r k :=
    Finset.prod_pos fun k hk ↦ hr₀ k (Finset.mem_Icc.mp hk).1
  rw [mul_div_cancel_left₀ _ hprod_pos.ne']

/-- Evaluation of gap length at $n \ge 1$ on `SymmetricCantorSet.ofRatio`. -/
@[simp]
lemma ofRatio_gap (r : ℕ → ℝ) (hr₀ : ∀ n, 1 ≤ n → 0 < r n)
    (hr₁ : ∀ n, 1 ≤ n → r n < 1 / 3) {n : ℕ} (hn : 1 ≤ n) :
    (ofRatio r hr₀ hr₁).gap n = (1 - 2 * r n) * ∏ k ∈ Finset.Icc 1 (n - 1), r k := by
  simp only [ofRatio, hn, ↓reduceIte]

end LengthAndRatio

section CantorTree

/-- Left endpoint of the generation-$n$ Cantor interval indexed by `w : Fin n → Bool`. -/
@[expose]
noncomputable def intervalLeft (C : SymmetricCantorSet) : ∀ n : ℕ, (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n + 1, w =>
    let base := C.intervalLeft n (Fin.init w)
    if w (Fin.last n) then base + C.len (n + 1) + C.gap (n + 1) else base

/-- Right endpoint of the generation-$n$ Cantor interval indexed by `w : Fin n → Bool`. -/
noncomputable def intervalRight (C : SymmetricCantorSet) (n : ℕ) (w : Fin n → Bool) : ℝ :=
  C.intervalLeft n w + C.len n

/-- At generation $0$, the unique interval has left endpoint $0$. -/
@[simp]
lemma intervalLeft_zero (C : SymmetricCantorSet) (w : Fin 0 → Bool) :
    C.intervalLeft 0 w = 0 := by
  simp [intervalLeft]

/-- Definitional unfolding of `PaperLib.MeasureTheory.SymmetricCantorSet.intervalRight`. -/
lemma intervalRight_def (C : SymmetricCantorSet) (n : ℕ) (w : Fin n → Bool) :
    C.intervalRight n w = C.intervalLeft n w + C.len n := by
  rw [intervalRight]

/-- At generation $0$, the unique interval has right endpoint $1$. -/
@[simp]
lemma intervalRight_zero (C : SymmetricCantorSet) (w : Fin 0 → Bool) :
    C.intervalRight 0 w = 1 := by
  simp [intervalRight_def]

/-- Left endpoint of the left child (`false`) of `w`. -/
@[simp]
lemma intervalLeft_snoc_false (C : SymmetricCantorSet) {n : ℕ} (w : Fin n → Bool) :
    C.intervalLeft (n + 1) (Fin.snoc w false) = C.intervalLeft n w := by
  simp [intervalLeft]

/-- Left endpoint of the right child (`true`) of `w`. -/
@[simp]
lemma intervalLeft_snoc_true (C : SymmetricCantorSet) {n : ℕ} (w : Fin n → Bool) :
    C.intervalLeft (n + 1) (Fin.snoc w true) =
      C.intervalLeft n w + C.len (n + 1) + C.gap (n + 1) := by
  simp [intervalLeft]

/-- Right endpoint of the left child (`false`) of `w`. -/
@[simp]
lemma intervalRight_snoc_false (C : SymmetricCantorSet) {n : ℕ} (w : Fin n → Bool) :
    C.intervalRight (n + 1) (Fin.snoc w false) = C.intervalLeft n w + C.len (n + 1) := by
  simp [intervalRight_def]

/-- Right endpoint of the right child (`true`) of `w` equals the parent right endpoint. -/
@[simp]
lemma intervalRight_snoc_true (C : SymmetricCantorSet) {n : ℕ} (w : Fin n → Bool) :
    C.intervalRight (n + 1) (Fin.snoc w true) = C.intervalRight n w := by
  have hrec := C.recurrence (n + 1) (Nat.succ_pos n)
  simp only [Nat.add_sub_cancel] at hrec
  simp only [intervalRight_def, intervalLeft_snoc_true]
  linarith

/-- Left endpoints increase along branches: parent left endpoint is at most child left endpoint. -/
lemma intervalLeft_init_le (C : SymmetricCantorSet) {n : ℕ} (w : Fin (n + 1) → Bool) :
    C.intervalLeft n (Fin.init w) ≤ C.intervalLeft (n + 1) w := by
  rw [intervalLeft]
  split_ifs
  · linarith [C.len_pos (n + 1), C.gap_pos (Nat.succ_pos n)]
  · exact le_rfl

/-- Right endpoints decrease along branches: child right endpoint is at most parent right
endpoint. -/
lemma intervalRight_le_init (C : SymmetricCantorSet) {n : ℕ} (w : Fin (n + 1) → Bool) :
    C.intervalRight (n + 1) w ≤ C.intervalRight n (Fin.init w) := by
  have hrec := C.recurrence (n + 1) (Nat.succ_pos n)
  simp only [Nat.add_sub_cancel] at hrec
  rw [intervalRight_def, intervalRight_def, intervalLeft]
  split_ifs <;> linarith [C.len_pos (n + 1), C.gap_pos (Nat.succ_pos n)]

/-- Each generation-$(n+1)$ interval is contained in its parent generation-$n$ interval. -/
lemma interval_subset_init (C : SymmetricCantorSet) {n : ℕ} (w : Fin (n + 1) → Bool) :
    Set.Icc (C.intervalLeft (n + 1) w) (C.intervalRight (n + 1) w) ⊆
      Set.Icc (C.intervalLeft n (Fin.init w)) (C.intervalRight n (Fin.init w)) :=
  Set.Icc_subset_Icc (C.intervalLeft_init_le w) (C.intervalRight_le_init w)

/-- Every generation interval is nondegenerate: left endpoint is strictly less than right
endpoint. -/
lemma intervalLeft_lt_intervalRight (C : SymmetricCantorSet) (n : ℕ) (w : Fin n → Bool) :
    C.intervalLeft n w < C.intervalRight n w := by
  rw [intervalRight_def]
  linarith [C.len_pos n]

/-- Every generation interval has nonnegative left endpoint. -/
lemma intervalLeft_nonneg (C : SymmetricCantorSet) (n : ℕ) (w : Fin n → Bool) :
    0 ≤ C.intervalLeft n w := by
  induction n with
  | zero => simp
  | succ n ih => exact (ih (Fin.init w)).trans (C.intervalLeft_init_le w)

/-- Every generation interval has right endpoint at most $1$. -/
lemma intervalRight_le_one (C : SymmetricCantorSet) (n : ℕ) (w : Fin n → Bool) :
    C.intervalRight n w ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => exact (C.intervalRight_le_init w).trans (ih (Fin.init w))

/-- Gap separation lemma: if `w₁` and `w₂` first differ at index `k` with `w₁ k = false` and
`w₂ k = true`, then the distance between their generation-$n$ intervals is at least `C.gap (k + 1)`.
-/
theorem intervalRight_add_gap_le_intervalLeft (C : SymmetricCantorSet) {n : ℕ}
    {w₁ w₂ : Fin n → Bool} {k : Fin n} (hagree : ∀ i < k, w₁ i = w₂ i)
    (hw₁ : w₁ k = false) (hw₂ : w₂ k = true) :
    C.intervalRight n w₁ + C.gap (k.1 + 1) ≤ C.intervalLeft n w₂ := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rcases eq_or_lt_of_le (Fin.le_last k) with rfl | hlt
    · have hinit : Fin.init w₁ = Fin.init w₂ := by
        ext i
        exact hagree i.castSucc (Fin.castSucc_lt_last i)
      have hw₁' : w₁ = Fin.snoc (Fin.init w₁) false := by
        rw [← hw₁]
        exact (Fin.snoc_init_self w₁).symm
      have hw₂' : w₂ = Fin.snoc (Fin.init w₁) true := by
        rw [hinit, ← hw₂]
        exact (Fin.snoc_init_self w₂).symm
      rw [hw₁', hw₂', intervalRight_snoc_false, intervalLeft_snoc_true]
      simp only [Fin.val_last]
      linarith
    · let k' : Fin n := ⟨k.1, hlt⟩
      have hk'_eq : k'.castSucc = k := Fin.ext rfl
      have hagree' : ∀ i < k', Fin.init w₁ i = Fin.init w₂ i := fun i hi ↦
        hagree i.castSucc (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; exact Fin.lt_def.mp hi))
      have hw₁' : Fin.init w₁ k' = false :=
        (congrArg w₁ hk'_eq : w₁ k'.castSucc = w₁ k).trans hw₁
      have hw₂' : Fin.init w₂ k' = true :=
        (congrArg w₂ hk'_eq : w₂ k'.castSucc = w₂ k).trans hw₂
      have hrec := ih hagree' hw₁' hw₂'
      have hR := C.intervalRight_le_init w₁
      have hL := C.intervalLeft_init_le w₂
      change C.intervalRight n (Fin.init w₁) + C.gap (k.1 + 1) ≤
        C.intervalLeft n (Fin.init w₂) at hrec
      linarith

/-- Strict separation by more than `C.len n` whenever `w₁` precedes `w₂` lexicographically. -/
lemma intervalRight_add_len_lt_intervalLeft (C : SymmetricCantorSet) {n : ℕ}
    {w₁ w₂ : Fin n → Bool} {k : Fin n} (hagree : ∀ i < k, w₁ i = w₂ i)
    (hw₁ : w₁ k = false) (hw₂ : w₂ k = true) :
    C.intervalRight n w₁ + C.len n < C.intervalLeft n w₂ := by
  have hsep := C.intervalRight_add_gap_le_intervalLeft hagree hw₁ hw₂
  have hgap := C.len_le_gap (Nat.succ_pos k.1) k.isLt
  linarith

/-- Minimum separation $\ell_n + d_n$ between distinct left endpoints at generation $n$. -/
lemma intervalLeft_add_len_add_gap_le (C : SymmetricCantorSet) {n : ℕ} {w₁ w₂ : Fin n → Bool}
    {k : Fin n} (hagree : ∀ i < k, w₁ i = w₂ i) (hw₁ : w₁ k = false) (hw₂ : w₂ k = true) :
    C.intervalLeft n w₁ + C.len n + C.gap n ≤ C.intervalLeft n w₂ := by
  have hsep := C.intervalRight_add_gap_le_intervalLeft hagree hw₁ hw₂
  have hgap := C.gap_le_of_le (Nat.succ_pos k.1) k.isLt
  rw [intervalRight_def] at hsep
  linarith

private lemma exists_first_diff {n : ℕ} {w₁ w₂ : Fin n → Bool} (hne : w₁ ≠ w₂) :
    ∃ k : Fin n, (∀ i < k, w₁ i = w₂ i) ∧ w₁ k ≠ w₂ k := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i ↦ w₁ i ≠ w₂ i
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k := s.min' hs
  refine ⟨k, fun i hi ↦ ?_, (Finset.mem_filter.mp (s.min'_mem hs)).2⟩
  by_contra hdiff
  exact (not_lt_of_ge (s.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdiff⟩))) hi

private lemma bool_lt_cases {a b : Bool} (h : a < b) : a = false ∧ b = true := by
  cases a <;> cases b
  · exact absurd h (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd h (by decide)
  · exact absurd h (lt_irrefl _)

/-- Distinct symbolic words of length $n$ yield disjoint generation-$n$ closed intervals. -/
theorem disjoint_interval (C : SymmetricCantorSet) {n : ℕ} {w₁ w₂ : Fin n → Bool}
    (hne : w₁ ≠ w₂) :
    Disjoint (Set.Icc (C.intervalLeft n w₁) (C.intervalRight n w₁))
      (Set.Icc (C.intervalLeft n w₂) (C.intervalRight n w₂)) := by
  obtain ⟨k, hagree, hk⟩ := exists_first_diff hne
  rw [Set.disjoint_iff]
  intro x ⟨hx₁, hx₂⟩
  cases h₁ : w₁ k <;> cases h₂ : w₂ k
  · exact hk (h₁.trans h₂.symm)
  · have hlt := C.intervalRight_add_len_lt_intervalLeft hagree h₁ h₂
    linarith [hx₁.2, hx₂.1, C.len_pos n]
  · have hlt := C.intervalRight_add_len_lt_intervalLeft (fun i hi ↦ (hagree i hi).symm) h₂ h₁
    linarith [hx₂.2, hx₁.1, C.len_pos n]
  · exact hk (h₁.trans h₂.symm)

/-- The left endpoint map on `Lex (Fin n → Bool)` is strictly monotone. -/
theorem intervalLeft_strictMono_lex (C : SymmetricCantorSet) (n : ℕ) :
    StrictMono (fun w : Lex (Fin n → Bool) ↦ C.intervalLeft n (ofLex w)) := by
  intro w₁ w₂ hlt
  obtain ⟨k, hagree, hk⟩ := hlt
  obtain ⟨h₁, h₂⟩ := bool_lt_cases hk
  calc
    C.intervalLeft n (ofLex w₁) < C.intervalRight n (ofLex w₁) :=
      C.intervalLeft_lt_intervalRight n (ofLex w₁)
    _ < C.intervalRight n (ofLex w₁) + C.gap (k.1 + 1) :=
      lt_add_of_pos_right _ (C.gap_pos (Nat.succ_pos k.1))
    _ ≤ C.intervalLeft n (ofLex w₂) :=
      C.intervalRight_add_gap_le_intervalLeft hagree h₁ h₂

/-- The right endpoint map on `Lex (Fin n → Bool)` is strictly monotone. -/
theorem intervalRight_strictMono_lex (C : SymmetricCantorSet) (n : ℕ) :
    StrictMono (fun w : Lex (Fin n → Bool) ↦ C.intervalRight n (ofLex w)) := by
  intro w₁ w₂ hlt
  obtain ⟨k, hagree, hk⟩ := hlt
  obtain ⟨h₁, h₂⟩ := bool_lt_cases hk
  calc
    C.intervalRight n (ofLex w₁) < C.intervalRight n (ofLex w₁) + C.gap (k.1 + 1) :=
      lt_add_of_pos_right _ (C.gap_pos (Nat.succ_pos k.1))
    _ ≤ C.intervalLeft n (ofLex w₂) :=
      C.intervalRight_add_gap_le_intervalLeft hagree h₁ h₂
    _ < C.intervalRight n (ofLex w₂) :=
      C.intervalLeft_lt_intervalRight n (ofLex w₂)

/-- Order characterization of left endpoints: `intervalLeft n w₁ < intervalLeft n w₂` if and only
if `w₁` precedes `w₂` lexicographically. -/
lemma intervalLeft_lt_iff (C : SymmetricCantorSet) {n : ℕ} {w₁ w₂ : Fin n → Bool} :
    C.intervalLeft n w₁ < C.intervalLeft n w₂ ↔
      ∃ k : Fin n, (∀ i < k, w₁ i = w₂ i) ∧ w₁ k = false ∧ w₂ k = true := by
  rw [show C.intervalLeft n w₁ < C.intervalLeft n w₂ ↔ toLex w₁ < toLex w₂ from
    (C.intervalLeft_strictMono_lex n).lt_iff_lt]
  constructor
  · rintro ⟨k, hagree, hk⟩
    obtain ⟨h₁, h₂⟩ := bool_lt_cases hk
    exact ⟨k, hagree, h₁, h₂⟩
  · rintro ⟨k, hagree, h₁, h₂⟩
    exact ⟨k, hagree, by simp [h₁, h₂]⟩

/-- The generation-$n$ left endpoint map is injective. -/
lemma intervalLeft_injective (C : SymmetricCantorSet) (n : ℕ) :
    Function.Injective (C.intervalLeft n) := by
  intro w₁ w₂ h
  exact toLex_inj.mp ((C.intervalLeft_strictMono_lex n).injective h)

/-- The generation-$n$ right endpoint map is injective. -/
lemma intervalRight_injective (C : SymmetricCantorSet) (n : ℕ) :
    Function.Injective (C.intervalRight n) := by
  intro w₁ w₂ h
  exact toLex_inj.mp ((C.intervalRight_strictMono_lex n).injective h)

/-- Reflection symmetry of Cantor intervals around $1 / 2$:
`C.intervalLeft n (fun i ↦ !(w i)) + C.intervalRight n w = 1`. -/
theorem intervalLeft_add_intervalRight_rev (C : SymmetricCantorSet) (n : ℕ)
    (w : Fin n → Bool) :
    C.intervalLeft n (fun i ↦ !(w i)) + C.intervalRight n w = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let u : Fin n → Bool := Fin.init w
    have hw : w = Fin.snoc u (w (Fin.last n)) := (Fin.snoc_init_self w).symm
    have hw_rev : (fun i ↦ !(w i)) = Fin.snoc (fun i ↦ !(u i)) (!(w (Fin.last n))) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · simp [u, Fin.init_def]
    have hih := ih u
    have hrec := C.recurrence (n + 1) (Nat.succ_pos n)
    simp only [Nat.add_sub_cancel] at hrec
    rw [hw_rev]
    conv_lhs => arg 2; rw [hw]
    cases hb : w (Fin.last n)
    · simp only [Bool.not_false, intervalLeft_snoc_true, intervalRight_snoc_false]
      rw [intervalRight_def] at hih
      linarith
    · simp only [Bool.not_true, intervalLeft_snoc_false, intervalRight_snoc_true]
      exact hih

end CantorTree

section StagesAndCarrier

/-- The $n$-th approximation stage $C_n \subseteq [0, 1]$ of a symmetric Cantor set: the union
of the $2^n$ closed generation-$n$ intervals. -/
noncomputable def stageSet (C : SymmetricCantorSet) (n : ℕ) : Set ℝ :=
  ⋃ w : Fin n → Bool, Set.Icc (C.intervalLeft n w) (C.intervalRight n w)

/-- Definitional unfolding of `PaperLib.MeasureTheory.SymmetricCantorSet.stageSet`. -/
lemma stageSet_def (C : SymmetricCantorSet) (n : ℕ) :
    C.stageSet n = ⋃ w : Fin n → Bool, Set.Icc (C.intervalLeft n w) (C.intervalRight n w) := by
  rw [stageSet]

/-- At stage $0$, $C_0 = [0, 1]$. -/
@[simp]
lemma stageSet_zero (C : SymmetricCantorSet) : C.stageSet 0 = Set.Icc 0 1 := by
  rw [stageSet_def]
  ext x
  simp

/-- The approximation stages $C_n$ are nested: $C_m \subseteq C_n$ for $n \le m$. -/
lemma stageSet_antitone (C : SymmetricCantorSet) : Antitone C.stageSet := by
  refine antitone_nat_of_succ_le fun n x hx ↦ ?_
  rw [stageSet_def, Set.mem_iUnion] at hx ⊢
  obtain ⟨w, hw⟩ := hx
  exact ⟨Fin.init w, C.interval_subset_init w hw⟩

/-- Every stage $C_n$ is closed in $\mathbb{R}$. -/
lemma isClosed_stageSet (C : SymmetricCantorSet) (n : ℕ) : IsClosed (C.stageSet n) :=
  isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc

/-- Every stage $C_n$ is compact in $\mathbb{R}$. -/
lemma isCompact_stageSet (C : SymmetricCantorSet) (n : ℕ) : IsCompact (C.stageSet n) :=
  isCompact_iUnion fun _ ↦ isCompact_Icc

/-- Every stage $C_n$ is contained in $[0, 1]$. -/
lemma stageSet_subset_Icc_zero_one (C : SymmetricCantorSet) (n : ℕ) :
    C.stageSet n ⊆ Set.Icc 0 1 :=
  (C.stageSet_antitone (Nat.zero_le n)).trans_eq C.stageSet_zero

/-- Reflection symmetry of each stage $C_n$: $1 - x \in C_n \iff x \in C_n$. -/
lemma one_sub_mem_stageSet_iff (C : SymmetricCantorSet) (n : ℕ) (x : ℝ) :
    1 - x ∈ C.stageSet n ↔ x ∈ C.stageSet n := by
  have himp : ∀ y : ℝ, y ∈ C.stageSet n → 1 - y ∈ C.stageSet n := by
    intro y hy
    rw [stageSet_def, Set.mem_iUnion] at hy ⊢
    obtain ⟨w, hy_left, hy_right⟩ := hy
    refine ⟨fun i ↦ !(w i), ?_⟩
    have hsym := C.intervalLeft_add_intervalRight_rev n w
    have hR : C.intervalRight n (fun i ↦ !(w i)) =
        C.intervalLeft n (fun i ↦ !(w i)) + C.len n := rfl
    have hRw : C.intervalRight n w = C.intervalLeft n w + C.len n := rfl
    constructor <;> linarith
  refine ⟨fun h ↦ ?_, himp x⟩
  simpa using himp (1 - x) h

/-- The set $L_n$ of left endpoints of the intervals of $C_n$. -/
noncomputable def leftEndpoints (C : SymmetricCantorSet) (n : ℕ) : Set ℝ :=
  Set.range (C.intervalLeft n)

/-- Definitional unfolding of `PaperLib.MeasureTheory.SymmetricCantorSet.leftEndpoints`. -/
lemma leftEndpoints_def (C : SymmetricCantorSet) (n : ℕ) :
    C.leftEndpoints n = Set.range (C.intervalLeft n) := by
  rw [leftEndpoints]

/-- The set $R_n$ of right endpoints of the intervals of $C_n$. -/
noncomputable def rightEndpoints (C : SymmetricCantorSet) (n : ℕ) : Set ℝ :=
  Set.range (C.intervalRight n)

/-- Definitional unfolding of `PaperLib.MeasureTheory.SymmetricCantorSet.rightEndpoints`. -/
lemma rightEndpoints_def (C : SymmetricCantorSet) (n : ℕ) :
    C.rightEndpoints n = Set.range (C.intervalRight n) := by
  rw [rightEndpoints]

/-- The endpoint boundary $\partial C_n = L_n \cup R_n$ of the intervals of $C_n$. -/
noncomputable def boundary (C : SymmetricCantorSet) (n : ℕ) : Set ℝ :=
  C.leftEndpoints n ∪ C.rightEndpoints n

/-- Definitional unfolding of `PaperLib.MeasureTheory.SymmetricCantorSet.boundary`. -/
lemma boundary_def (C : SymmetricCantorSet) (n : ℕ) :
    C.boundary n = C.leftEndpoints n ∪ C.rightEndpoints n := by
  rw [boundary]

/-- Left endpoints are nested: $L_n \subseteq L_{n+1}$. -/
lemma leftEndpoints_subset_succ (C : SymmetricCantorSet) (n : ℕ) :
    C.leftEndpoints n ⊆ C.leftEndpoints (n + 1) := by
  rintro _ ⟨w, rfl⟩
  exact ⟨Fin.snoc w false, C.intervalLeft_snoc_false w⟩

/-- Right endpoints are nested: $R_n \subseteq R_{n+1}$. -/
lemma rightEndpoints_subset_succ (C : SymmetricCantorSet) (n : ℕ) :
    C.rightEndpoints n ⊆ C.rightEndpoints (n + 1) := by
  rintro _ ⟨w, rfl⟩
  exact ⟨Fin.snoc w true, C.intervalRight_snoc_true w⟩

/-- Endpoint boundaries are nested: $\partial C_n \subseteq \partial C_{n+1}$. -/
lemma boundary_subset_succ (C : SymmetricCantorSet) (n : ℕ) :
    C.boundary n ⊆ C.boundary (n + 1) :=
  Set.union_subset_union (C.leftEndpoints_subset_succ n) (C.rightEndpoints_subset_succ n)

/-- Every left endpoint of $C_n$ belongs to $C_n$. -/
lemma leftEndpoints_subset_stageSet (C : SymmetricCantorSet) (n : ℕ) :
    C.leftEndpoints n ⊆ C.stageSet n := by
  rintro _ ⟨w, rfl⟩
  exact Set.mem_iUnion.mpr ⟨w, le_rfl, (C.intervalLeft_lt_intervalRight n w).le⟩

/-- Every right endpoint of $C_n$ belongs to $C_n$. -/
lemma rightEndpoints_subset_stageSet (C : SymmetricCantorSet) (n : ℕ) :
    C.rightEndpoints n ⊆ C.stageSet n := by
  rintro _ ⟨w, rfl⟩
  exact Set.mem_iUnion.mpr ⟨w, (C.intervalLeft_lt_intervalRight n w).le, le_rfl⟩

/-- Every boundary endpoint of $C_n$ belongs to $C_n$. -/
lemma boundary_subset_stageSet (C : SymmetricCantorSet) (n : ℕ) :
    C.boundary n ⊆ C.stageSet n :=
  Set.union_subset (C.leftEndpoints_subset_stageSet n) (C.rightEndpoints_subset_stageSet n)

/-- Left and right endpoint sets $L_n$ and $R_n$ are disjoint. -/
lemma disjoint_leftEndpoints_rightEndpoints (C : SymmetricCantorSet) (n : ℕ) :
    Disjoint (C.leftEndpoints n) (C.rightEndpoints n) := by
  rw [Set.disjoint_iff]
  rintro x ⟨⟨w₁, rfl⟩, ⟨w₂, hw₂⟩⟩
  rcases eq_or_ne w₁ w₂ with rfl | hne
  · exact (C.intervalLeft_lt_intervalRight n w₁).ne hw₂.symm
  · have hdisj := C.disjoint_interval hne
    have hm₁ : C.intervalLeft n w₁ ∈
        Set.Icc (C.intervalLeft n w₁) (C.intervalRight n w₁) :=
      ⟨le_rfl, (C.intervalLeft_lt_intervalRight n w₁).le⟩
    have hm₂ : C.intervalLeft n w₁ ∈
        Set.Icc (C.intervalLeft n w₂) (C.intervalRight n w₂) := by
      rw [← hw₂]
      exact ⟨(C.intervalLeft_lt_intervalRight n w₂).le, le_rfl⟩
    exact Set.disjoint_left.mp hdisj hm₁ hm₂

/-- Exact cardinality of the left endpoint set: $|L_n| = 2^n$. -/
lemma ncard_leftEndpoints_eq_two_pow (C : SymmetricCantorSet) (n : ℕ) :
    (C.leftEndpoints n).ncard = 2 ^ n := by
  rw [leftEndpoints_def, Set.ncard_range_of_injective (C.intervalLeft_injective n), Nat.card_fun,
    Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Exact cardinality of the right endpoint set: $|R_n| = 2^n$. -/
lemma ncard_rightEndpoints_eq_two_pow (C : SymmetricCantorSet) (n : ℕ) :
    (C.rightEndpoints n).ncard = 2 ^ n := by
  rw [rightEndpoints_def, Set.ncard_range_of_injective (C.intervalRight_injective n),
    Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Exact cardinality of the boundary endpoint set: $|\partial C_n| = 2^{n+1}$. -/
lemma ncard_boundary_eq_two_pow_succ (C : SymmetricCantorSet) (n : ℕ) :
    (C.boundary n).ncard = 2 ^ (n + 1) := by
  rw [boundary_def, Set.ncard_union_eq (C.disjoint_leftEndpoints_rightEndpoints n)
    (Set.finite_range _) (Set.finite_range _), C.ncard_leftEndpoints_eq_two_pow n,
    C.ncard_rightEndpoints_eq_two_pow n]
  ring

/-- The carrier set $C = \bigcap_{n=0}^{\infty} C_n \subseteq [0, 1]$ of a symmetric Cantor set. -/
noncomputable def carrier (C : SymmetricCantorSet) : Set ℝ :=
  ⋂ n : ℕ, C.stageSet n

/-- Definitional unfolding of `PaperLib.MeasureTheory.SymmetricCantorSet.carrier`. -/
lemma carrier_def (C : SymmetricCantorSet) :
    C.carrier = ⋂ n : ℕ, C.stageSet n := by
  rw [carrier]

/-- Membership characterization for `PaperLib.MeasureTheory.SymmetricCantorSet.carrier`. -/
@[grind =]
lemma mem_carrier_iff (C : SymmetricCantorSet) {x : ℝ} :
    x ∈ C.carrier ↔ ∀ n : ℕ, x ∈ C.stageSet n :=
  Set.mem_iInter

/-- The carrier $C$ is closed in $\mathbb{R}$. -/
lemma isClosed_carrier (C : SymmetricCantorSet) : IsClosed C.carrier :=
  isClosed_iInter C.isClosed_stageSet

/-- The carrier $C$ is contained in $[0, 1]$. -/
lemma carrier_subset_Icc_zero_one (C : SymmetricCantorSet) :
    C.carrier ⊆ Set.Icc 0 1 :=
  (Set.iInter_subset C.stageSet 0).trans (C.stageSet_subset_Icc_zero_one 0)

/-- The carrier $C$ is compact in $\mathbb{R}$. -/
lemma isCompact_carrier (C : SymmetricCantorSet) : IsCompact C.carrier :=
  isCompact_Icc.of_isClosed_subset C.isClosed_carrier C.carrier_subset_Icc_zero_one

private lemma leftEndpoints_subset_of_le (C : SymmetricCantorSet) {n m : ℕ} (hnm : n ≤ m) :
    C.leftEndpoints n ⊆ C.leftEndpoints m := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp hnm
    exact Set.Subset.rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (C.leftEndpoints_subset_succ m)

private lemma rightEndpoints_subset_of_le (C : SymmetricCantorSet) {n m : ℕ} (hnm : n ≤ m) :
    C.rightEndpoints n ⊆ C.rightEndpoints m := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp hnm
    exact Set.Subset.rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (C.rightEndpoints_subset_succ m)

/-- Every generation-$n$ left endpoint lies in the Cantor set $C$. -/
lemma leftEndpoints_subset_carrier (C : SymmetricCantorSet) (n : ℕ) :
    C.leftEndpoints n ⊆ C.carrier := by
  intro x hx
  rw [mem_carrier_iff]
  intro m
  rcases le_total n m with hnm | hmn
  · exact C.leftEndpoints_subset_stageSet m (C.leftEndpoints_subset_of_le hnm hx)
  · exact C.stageSet_antitone hmn (C.leftEndpoints_subset_stageSet n hx)

/-- Every generation-$n$ right endpoint lies in the Cantor set $C$. -/
lemma rightEndpoints_subset_carrier (C : SymmetricCantorSet) (n : ℕ) :
    C.rightEndpoints n ⊆ C.carrier := by
  intro x hx
  rw [mem_carrier_iff]
  intro m
  rcases le_total n m with hnm | hmn
  · exact C.rightEndpoints_subset_stageSet m (C.rightEndpoints_subset_of_le hnm hx)
  · exact C.stageSet_antitone hmn (C.rightEndpoints_subset_stageSet n hx)

/-- Every generation-$n$ boundary point lies in the Cantor set $C$. -/
lemma boundary_subset_carrier (C : SymmetricCantorSet) (n : ℕ) :
    C.boundary n ⊆ C.carrier :=
  Set.union_subset (C.leftEndpoints_subset_carrier n) (C.rightEndpoints_subset_carrier n)

/-- $0$ belongs to the Cantor set $C$. -/
lemma zero_mem_carrier (C : SymmetricCantorSet) : (0 : ℝ) ∈ C.carrier :=
  C.leftEndpoints_subset_carrier 0 ⟨Fin.elim0, rfl⟩

/-- $1$ belongs to the Cantor set $C$. -/
lemma one_mem_carrier (C : SymmetricCantorSet) : (1 : ℝ) ∈ C.carrier :=
  C.rightEndpoints_subset_carrier 0 ⟨Fin.elim0, C.intervalRight_zero Fin.elim0⟩

/-- Reflection symmetry of the Cantor set $C$: $1 - x \in C \iff x \in C$. -/
lemma one_sub_mem_carrier_iff (C : SymmetricCantorSet) (x : ℝ) :
    1 - x ∈ C.carrier ↔ x ∈ C.carrier := by
  simp only [mem_carrier_iff, one_sub_mem_stageSet_iff]

/-- The Cantor set $C$ is uncountable, witnessed by an injection from $\mathbb{N} \to
\mathrm{Bool}$ via `Dynamics.iSup_mem_Icc_of_nested`. -/
theorem uncountable_carrier (C : SymmetricCantorSet) : ¬ C.carrier.Countable := by
  let prefixWord (α : ℕ → Bool) (n : ℕ) : Fin n → Bool := fun i ↦ α i.1
  let f : (ℕ → Bool) → ℝ := fun α ↦ ⨆ n : ℕ, C.intervalLeft n (prefixWord α n)
  have hf_mem : ∀ (α : ℕ → Bool) (m : ℕ),
      f α ∈ Set.Icc (C.intervalLeft m (prefixWord α m))
        (C.intervalRight m (prefixWord α m)) := fun α m ↦ by
    refine Dynamics.iSup_mem_Icc_of_nested
      (fun n ↦ (C.intervalLeft_lt_intervalRight n (prefixWord α n)).le)
      (fun n ↦ ?_) (fun n ↦ ?_) m
    · have hinit : Fin.init (prefixWord α (n + 1)) = prefixWord α n := rfl
      simpa only [hinit] using C.intervalLeft_init_le (prefixWord α (n + 1))
    · have hinit : Fin.init (prefixWord α (n + 1)) = prefixWord α n := rfl
      simpa only [hinit] using C.intervalRight_le_init (prefixWord α (n + 1))
  have hf_carrier : ∀ α : ℕ → Bool, f α ∈ C.carrier := fun α ↦
    (C.mem_carrier_iff).mpr fun m ↦ Set.mem_iUnion.mpr ⟨prefixWord α m, hf_mem α m⟩
  have hf_inj : Function.Injective f := by
    intro α β h
    by_contra hne
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    have hword_ne : prefixWord α (k + 1) ≠ prefixWord β (k + 1) := by
      intro heq
      exact hk (congrFun heq (Fin.last k))
    exact Set.disjoint_left.mp (C.disjoint_interval hword_ne)
      (hf_mem α (k + 1)) (h ▸ hf_mem β (k + 1))
  intro hcnt
  have hcb : Countable (ℕ → Bool) := by
    have hsub : Countable C.carrier := hcnt.to_subtype
    exact Function.Injective.countable fun α β h ↦
      hf_inj (congrArg Subtype.val h :
        (⟨f α, hf_carrier α⟩ : C.carrier).1 = (⟨f β, hf_carrier β⟩ : C.carrier).1)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := he (fun k ↦ !(e k k))
  have hdiag : e n n = !(e n n) := congrFun hn n
  cases hval : e n n <;> simp_all

/-- Type-level `Uncountable` instance for the carrier of a symmetric Cantor set. -/
instance instUncountableCarrier (C : SymmetricCantorSet) : Uncountable C.carrier :=
  not_countable_iff.mp C.uncountable_carrier

end StagesAndCarrier

section NewhouseThickness

/-- The Newhouse thickness of a symmetric Cantor set:
$\tau(C) = \inf_{n \ge 1} \frac{\ell_n}{d_n}$. -/
noncomputable def newhouseThickness (C : SymmetricCantorSet) : ℝ :=
  sInf ((fun n : ℕ+ ↦ C.len n / C.gap n) '' Set.univ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.SymmetricCantorSet.newhouseThickness`. -/
lemma newhouseThickness_def (C : SymmetricCantorSet) :
    C.newhouseThickness = sInf ((fun n : ℕ+ ↦ C.len n / C.gap n) '' Set.univ) := by
  rw [newhouseThickness]

/-- Newhouse thickness is nonnegative. -/
lemma newhouseThickness_nonneg (C : SymmetricCantorSet) : 0 ≤ C.newhouseThickness := by
  refine Real.sInf_nonneg fun x hx ↦ ?_
  rcases hx with ⟨n, -, rfl⟩
  exact (div_pos (C.len_pos n) (C.gap_pos (Nat.succ_le_of_lt n.pos))).le

/-- Newhouse thickness is bounded above by $\ell_n / d_n$ for every $n \ge 1$. -/
lemma newhouseThickness_le (C : SymmetricCantorSet) {n : ℕ} (hn : 1 ≤ n) :
    C.newhouseThickness ≤ C.len n / C.gap n := by
  have hbdd : BddBelow ((fun m : ℕ+ ↦ C.len m / C.gap m) '' Set.univ) :=
    ⟨0, fun x ⟨m, _, hx⟩ ↦ hx ▸
      (div_pos (C.len_pos m) (C.gap_pos (Nat.succ_le_of_lt m.pos))).le⟩
  exact csInf_le hbdd ⟨⟨n, hn⟩, Set.mem_univ _, rfl⟩

/-- Any lower bound on $\ell_n / d_n$ for all $n \ge 1$ is a lower bound on Newhouse thickness. -/
lemma le_newhouseThickness (C : SymmetricCantorSet) {t : ℝ}
    (ht : ∀ n : ℕ, 1 ≤ n → t ≤ C.len n / C.gap n) :
    t ≤ C.newhouseThickness := by
  have hne : ((fun m : ℕ+ ↦ C.len m / C.gap m) '' Set.univ).Nonempty :=
    ⟨_, ⟨1, Set.mem_univ _, rfl⟩⟩
  refine le_csInf hne ?_
  rintro x ⟨m, -, rfl⟩
  exact ht m (Nat.succ_le_of_lt m.pos)

/-- If $\ell_n / d_n \to 0$ as $n \to \infty$, then the Newhouse thickness is $0$. -/
theorem newhouseThickness_eq_zero_of_tendsto_zero (C : SymmetricCantorSet)
    (htend : Tendsto (fun n : ℕ ↦ C.len n / C.gap n) atTop (𝓝 0)) :
    C.newhouseThickness = 0 := by
  refine le_antisymm ?_ C.newhouseThickness_nonneg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ C.len n / C.gap n < ε :=
    (eventually_ge_atTop 1).and (htend.eventually (gt_mem_nhds hε))
  obtain ⟨n, hn1, hnlt⟩ := hev.exists
  exact (C.newhouseThickness_le hn1).trans hnlt.le

/-- Express $\ell_n / d_n$ in terms of the contraction ratio $r_n$:
$\ell_n / d_n = r_n / (1 - 2 r_n)$ for $n \ge 1$. -/
lemma len_div_gap_eq_ratio (C : SymmetricCantorSet) {n : ℕ} (hn : 1 ≤ n) :
    C.len n / C.gap n = C.ratio n / (1 - 2 * C.ratio n) := by
  have hrec := C.recurrence n hn
  have hL : C.len (n - 1) ≠ 0 := (C.len_pos (n - 1)).ne'
  have hsub : 1 - 2 * (C.len n / C.len (n - 1)) = C.gap n / C.len (n - 1) := by
    field_simp
    linarith
  rw [ratio_def, hsub, div_div_div_cancel_right₀ hL]

/-- For every symmetric Cantor set with $\ell_n < d_n$, the Newhouse thickness is strictly less
than $1$. -/
lemma newhouseThickness_lt_one (C : SymmetricCantorSet) : C.newhouseThickness < 1 := by
  have h1 : C.len 1 / C.gap 1 < 1 := (div_lt_one (C.gap_pos le_rfl)).mpr (C.lt_gap 1 le_rfl)
  exact (C.newhouseThickness_le le_rfl).trans_lt h1

end NewhouseThickness

section ConcreteWitnesses

/-- The middle-fourth symmetric Cantor set with constant ratio $r_n = 1 / 4$. -/
@[expose]
noncomputable def middleFourthCantor : SymmetricCantorSet :=
  ofRatio (fun _ ↦ 1 / 4) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)

/-- `middleFourthCantor` is a positive Newhouse thickness witness with thickness $1 / 2$. -/
theorem newhouseThickness_middleFourthCantor :
    middleFourthCantor.newhouseThickness = 1 / 2 := by
  have hconst : ∀ n : ℕ, 1 ≤ n → middleFourthCantor.len n / middleFourthCantor.gap n = 1 / 2 := by
    intro n hn
    rw [middleFourthCantor.len_div_gap_eq_ratio hn, middleFourthCantor, ofRatio_ratio _ _ _ hn]
    norm_num
  refine le_antisymm ?_ (middleFourthCantor.le_newhouseThickness fun n hn ↦ (hconst n hn).ge)
  calc
    middleFourthCantor.newhouseThickness ≤
        middleFourthCantor.len 1 / middleFourthCantor.gap 1 :=
      middleFourthCantor.newhouseThickness_le le_rfl
    _ = 1 / 2 := hconst 1 le_rfl

/-- The thinning symmetric Cantor set with ratio $r_n = 1 / (n + 3)$. -/
@[expose]
noncomputable def invAddThreeCantor : SymmetricCantorSet :=
  ofRatio (fun n ↦ 1 / ((n : ℝ) + 3))
    (fun n _ ↦ by positivity)
    (fun n hn ↦ by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith)

/-- `invAddThreeCantor` is a zero Newhouse thickness witness: $\tau = 0$. -/
theorem newhouseThickness_invAddThreeCantor :
    invAddThreeCantor.newhouseThickness = 0 := by
  refine invAddThreeCantor.newhouseThickness_eq_zero_of_tendsto_zero ?_
  have hev : (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) =ᶠ[atTop]
      fun n : ℕ ↦ invAddThreeCantor.len n / invAddThreeCantor.gap n := by
    refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    dsimp only
    rw [invAddThreeCantor.len_div_gap_eq_ratio hn, invAddThreeCantor, ofRatio_ratio _ _ _ hn]
    have h1 : (n : ℝ) + 3 ≠ 0 := by positivity
    have hden : 1 - 2 * (1 / ((n : ℝ) + 3)) = ((n : ℝ) + 1) / ((n : ℝ) + 3) := by
      field_simp
      ring
    rw [hden, div_div_div_cancel_right₀ h1]
  have htend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact htend.congr' hev

end ConcreteWitnesses

end SymmetricCantorSet

end PaperLib.MeasureTheory
