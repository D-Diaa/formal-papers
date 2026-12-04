module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Hom.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Marcus–Tardos Theorem and Füredi–Hajnal Limits

This module formalizes permutation pattern containment and avoidance in $0$-$1$ matrices, the
extremal function $\mathrm{ex}(n, \pi)$ counting the maximum number of $1$-entries in an
$n \times n$ matrix avoiding a permutation $\pi \in S_k$, Cibulka's superadditivity inequality
$\mathrm{ex}(m, \pi) + \mathrm{ex}(n, \pi) \le \mathrm{ex}(m + n, \pi)$ for $k \ge 2$, the
Marcus–Tardos linear upper bound
$\mathrm{ex}(n, \pi) \le 2 k^4 \binom{k^2}{k} n$ for $k \ge 1$, the Füredi–Hajnal limit
$c(\pi) = \sup_{n \ge 1} \mathrm{ex}(n, \pi) / n$, and the rectangular containment criterion
for $m \times n$ matrices with more than $c(\pi)\max(m, n)$ ones.

## Main declarations

- `Matrix.ContainsPermPattern`, `Matrix.AvoidsPermPattern`, `Matrix.countTrue`: permutation
  pattern containment and avoidance in Boolean matrices and true-entry counts.
- `Equiv.Perm.exPattern`, `Equiv.Perm.countTrue_le_exPattern`,
  `Equiv.Perm.exists_avoidsPermPattern_countTrue_eq_exPattern`, `Equiv.Perm.exPattern_zero`,
  `Equiv.Perm.exPattern_one_perm`, `Equiv.Perm.exPattern_mono`: the extremal function
  $\mathrm{ex}(n, \pi)$ and its basic properties.
- `Equiv.Perm.exPattern_superadditive`: superadditivity of $\mathrm{ex}(n, \pi)$ for $k \ge 2$
  via the direct-sum / skew-sum indecomposability dichotomy.
- `Equiv.Perm.marcus_tardos_bound`: the Marcus–Tardos bound
  $\mathrm{ex}(n, \pi) \le 2 k^4 \binom{k^2}{k} n$ via $k^2 \times k^2$ block contraction.
- `Equiv.Perm.furediHajnalLimit`, `Equiv.Perm.exPattern_le_furediHajnalLimit_mul`,
  `Equiv.Perm.one_le_furediHajnalLimit`, `Equiv.Perm.furediHajnalLimit_le_marcus_tardos`,
  `Matrix.containsPermPattern_of_furediHajnalLimit_lt`: the Füredi–Hajnal limit $c(\pi)$ and
  non-square matrix pattern forcing.
-/

@[expose] public section

namespace Matrix

/-- A Boolean matrix `M : Matrix (Fin m) (Fin n) Bool` contains a permutation pattern
`π : Equiv.Perm (Fin k)` if there exist strictly increasing row and column embeddings
`row : Fin k ↪o Fin m` and `col : Fin k ↪o Fin n` such that `M (row (π i)) (col i) = true`
for every `i : Fin k`. -/
def ContainsPermPattern {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (π : Equiv.Perm (Fin k)) : Prop :=
  ∃ (row : Fin k ↪o Fin m) (col : Fin k ↪o Fin n), ∀ i : Fin k, M (row (π i)) (col i) = true

/-- Definitional expansion of `Matrix.ContainsPermPattern`. -/
lemma containsPermPattern_def {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (π : Equiv.Perm (Fin k)) :
    M.ContainsPermPattern π =
      ∃ (row : Fin k ↪o Fin m) (col : Fin k ↪o Fin n), ∀ i : Fin k, M (row (π i)) (col i) = true :=
  rfl

/-- Characterization of `Matrix.ContainsPermPattern`. -/
@[simp, grind =]
lemma containsPermPattern_iff {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {π : Equiv.Perm (Fin k)} :
    M.ContainsPermPattern π ↔
      ∃ (row : Fin k ↪o Fin m) (col : Fin k ↪o Fin n), ∀ i : Fin k, M (row (π i)) (col i) = true :=
  Iff.rfl

/-- A Boolean matrix `M : Matrix (Fin m) (Fin n) Bool` avoids a permutation pattern
`π : Equiv.Perm (Fin k)` if it does not contain `π`. -/
def AvoidsPermPattern {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (π : Equiv.Perm (Fin k)) : Prop :=
  ¬ M.ContainsPermPattern π

/-- Definitional expansion of `Matrix.AvoidsPermPattern`. -/
lemma avoidsPermPattern_def {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (π : Equiv.Perm (Fin k)) :
    M.AvoidsPermPattern π = ¬ M.ContainsPermPattern π :=
  rfl

/-- Characterization of `Matrix.AvoidsPermPattern`. -/
@[simp, grind =]
lemma avoidsPermPattern_iff {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {π : Equiv.Perm (Fin k)} :
    M.AvoidsPermPattern π ↔ ¬ M.ContainsPermPattern π :=
  Iff.rfl

/-- If an order-preserving submatrix `M.submatrix r c` contains a permutation pattern `π`, then so
does the ambient matrix `M`. -/
theorem ContainsPermPattern.of_submatrix {m n m' n' k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {π : Equiv.Perm (Fin k)} {r : Fin m' ↪o Fin m} {c : Fin n' ↪o Fin n}
    (h : (M.submatrix r c).ContainsPermPattern π) : M.ContainsPermPattern π := by
  rcases h with ⟨row, col, hM⟩
  exact ⟨row.trans r, col.trans c, fun i ↦ hM i⟩

/-- Pattern avoidance is preserved under order-preserving submatrices `M.submatrix r c`. -/
theorem AvoidsPermPattern.submatrix {m n m' n' k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {π : Equiv.Perm (Fin k)} (h : M.AvoidsPermPattern π) (r : Fin m' ↪o Fin m)
    (c : Fin n' ↪o Fin n) : (M.submatrix r c).AvoidsPermPattern π :=
  fun hsub ↦ h hsub.of_submatrix

/-- Pattern containment is monotone under entrywise implication `M₁ i j ≤ M₂ i j`. -/
theorem ContainsPermPattern.mono {m n k : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin n) Bool}
    {π : Equiv.Perm (Fin k)} (h : M₁.ContainsPermPattern π)
    (hle : ∀ i j, M₁ i j ≤ M₂ i j) : M₂.ContainsPermPattern π := by
  rcases h with ⟨row, col, hM⟩
  refine ⟨row, col, fun i ↦ ?_⟩
  have hle' := hle (row (π i)) (col i)
  rw [hM i] at hle'
  exact Bool.eq_true_of_true_le hle'

/-- Pattern avoidance is antitone under entrywise order `M₁ ≤ M₂`. -/
theorem AvoidsPermPattern.mono {m n k : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin n) Bool}
    {π : Equiv.Perm (Fin k)} (h : M₂.AvoidsPermPattern π) (hle : ∀ i j, M₁ i j ≤ M₂ i j) :
    M₁.AvoidsPermPattern π :=
  fun h₁ ↦ h (h₁.mono hle)

/-- Every matrix contains the unique permutation on `Fin 0`. -/
theorem containsPermPattern_zero_size {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (π : Equiv.Perm (Fin 0)) : M.ContainsPermPattern π :=
  ⟨OrderEmbedding.ofIsEmpty, OrderEmbedding.ofIsEmpty, fun i ↦ Fin.elim0 i⟩

/-- The all-`false` matrix avoids every permutation pattern of length `k ≥ 1`. -/
theorem falseMatrix_avoidsPermPattern {m n k : ℕ} (hk : 1 ≤ k) (π : Equiv.Perm (Fin k)) :
    (Matrix.of (fun (_ : Fin m) (_ : Fin n) ↦ false)).AvoidsPermPattern π := by
  rintro ⟨row, col, hM⟩
  have h0 := hM ⟨0, by omega⟩
  exact Bool.false_ne_true h0

/-- Number of `true` entries in a Boolean matrix `M : Matrix (Fin m) (Fin n) Bool`. -/
def countTrue {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  (Finset.univ.filter (fun p : Fin m × Fin n ↦ M p.1 p.2 = true)).card

/-- Definitional expansion of `Matrix.countTrue`. -/
lemma countTrue_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    M.countTrue = (Finset.univ.filter (fun p : Fin m × Fin n ↦ M p.1 p.2 = true)).card :=
  rfl

/-- The all-`false` matrix has zero `true` entries. -/
@[simp, grind =]
lemma countTrue_falseMatrix (m n : ℕ) :
    (Matrix.of (fun (_ : Fin m) (_ : Fin n) ↦ false)).countTrue = 0 := by
  simp [countTrue]

/-- The number of `true` entries in an `m × n` Boolean matrix is at most `m * n`. -/
theorem countTrue_le_mul {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : M.countTrue ≤ m * n := by
  calc M.countTrue
      ≤ (Finset.univ : Finset (Fin m × Fin n)).card := Finset.card_filter_le _ _
    _ = m * n := by simp

/-- `Matrix.countTrue` is monotone with respect to entrywise order. -/
theorem countTrue_mono {m n : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin n) Bool}
    (hle : ∀ i j, M₁ i j ≤ M₂ i j) : M₁.countTrue ≤ M₂.countTrue := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have hle' := hle p.1 p.2
  rw [hp] at hle'
  exact Bool.eq_true_of_true_le hle'

private lemma countTrue_eq_sum {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    M.countTrue = ∑ i : Fin m, ∑ j : Fin n, (M i j).toNat := by
  rw [countTrue, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  cases M i j <;> simp

private def finEmbOfLt {k N M : ℕ} (f : Fin k ↪o Fin N) (hf : ∀ i, (f i).val < M) :
    Fin k ↪o Fin M :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val, hf i⟩)
    (fun _ _ hab ↦ Fin.lt_def.mpr (f.lt_iff_lt.mpr hab))

@[simp]
private lemma finEmbOfLt_apply {k N M : ℕ} (f : Fin k ↪o Fin N) (hf : ∀ i, (f i).val < M)
    (i : Fin k) : finEmbOfLt f hf i = ⟨(f i).val, hf i⟩ :=
  rfl

private def padFalse {m n m' n' : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    Matrix (Fin m') (Fin n') Bool :=
  fun i j ↦
    if hi : i.val < m then
      if hj : j.val < n then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
    else false

private lemma padFalse_countTrue {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (M : Matrix (Fin m) (Fin n) Bool) :
    (padFalse M : Matrix (Fin m') (Fin n') Bool).countTrue = M.countTrue := by
  refine Finset.card_bij
    (fun (p : Fin m' × Fin n') (hp : p ∈ Finset.univ.filter
      (fun q : Fin m' × Fin n' ↦ (padFalse M : Matrix (Fin m') (Fin n') Bool) q.1 q.2 = true)) ↦
      have h1 : p.1.val < m := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        dsimp only [padFalse] at hp
        split_ifs at hp
        assumption
      have h2 : p.2.val < n := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        dsimp only [padFalse] at hp
        split_ifs at hp
        assumption
      (⟨p.1.val, h1⟩, ⟨p.2.val, h2⟩)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp only [padFalse] at hp
    split_ifs at hp
    exact hp
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (Fin.ext (congrArg (fun q ↦ q.1.val) heq))
      (Fin.ext (congrArg (fun q ↦ q.2.val) heq))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    refine ⟨(⟨q.1.val, lt_of_lt_of_le q.1.isLt hm⟩, ⟨q.2.val, lt_of_lt_of_le q.2.isLt hn⟩), ?_, ?_⟩
    · dsimp only [padFalse]
      split_ifs <;> simp_all [q.1.isLt, q.2.isLt]
    · ext <;> rfl

private lemma padFalse_avoidsPermPattern {m n m' n' k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {π : Equiv.Perm (Fin k)} (h : M.AvoidsPermPattern π) :
    (padFalse M : Matrix (Fin m') (Fin n') Bool).AvoidsPermPattern π := by
  rintro ⟨row, col, hM⟩
  have hrow : ∀ i : Fin k, (row i).val < m := by
    intro i
    have h1 := hM (π.symm i)
    simp only [Equiv.apply_symm_apply] at h1
    dsimp only [padFalse] at h1
    split_ifs at h1
    assumption
  have hcol : ∀ i : Fin k, (col i).val < n := by
    intro i
    have h1 := hM i
    dsimp only [padFalse] at h1
    split_ifs at h1
    assumption
  refine h ⟨finEmbOfLt row hrow, finEmbOfLt col hcol, fun i ↦ ?_⟩
  have h1 := hM i
  simp only [finEmbOfLt_apply]
  dsimp only [padFalse] at h1
  split_ifs at h1
  exact h1

end Matrix

namespace Equiv.Perm

/-- The extremal function `π.exPattern n` is the maximum number of `true` entries in an `n × n`
Boolean matrix avoiding the permutation pattern `π : Equiv.Perm (Fin k)`. -/
noncomputable def exPattern {k : ℕ} (π : Equiv.Perm (Fin k)) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).filter
    (fun M ↦ M.AvoidsPermPattern π)).sup Matrix.countTrue

/-- Definitional expansion of `Equiv.Perm.exPattern`. -/
lemma exPattern_def {k : ℕ} (π : Equiv.Perm (Fin k)) (n : ℕ) :
    π.exPattern n = by
      classical
      exact ((Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).filter
        (fun M ↦ M.AvoidsPermPattern π)).sup Matrix.countTrue :=
  rfl

/-- Any `n × n` Boolean matrix avoiding `π` has at most `π.exPattern n` true entries. -/
theorem countTrue_le_exPattern {k n : ℕ} {M : Matrix (Fin n) (Fin n) Bool}
    {π : Equiv.Perm (Fin k)} (h : M.AvoidsPermPattern π) :
    M.countTrue ≤ π.exPattern n := by
  classical
  rw [exPattern]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ M, h⟩)

/-- For `k ≥ 1`, there exists an `n × n` Boolean matrix avoiding `π` with exactly
`π.exPattern n` true entries. -/
theorem exists_avoidsPermPattern_countTrue_eq_exPattern {k : ℕ} (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin k)) (n : ℕ) :
    ∃ M : Matrix (Fin n) (Fin n) Bool, M.AvoidsPermPattern π ∧ M.countTrue = π.exPattern n := by
  classical
  let Z : Matrix (Fin n) (Fin n) Bool := Matrix.of (fun _ _ ↦ false)
  have hne : ((Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).filter
      (fun M ↦ M.AvoidsPermPattern π)).Nonempty :=
    ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_univ Z, Matrix.falseMatrix_avoidsPermPattern hk π⟩⟩
  rcases Finset.exists_mem_eq_sup _ hne Matrix.countTrue with ⟨M, hM, hsup⟩
  exact ⟨M, (Finset.mem_filter.mp hM).2, hsup.symm⟩

/-- On the `0 × 0` grid, `π.exPattern 0 = 0`. -/
@[simp, grind =]
theorem exPattern_zero {k : ℕ} (π : Equiv.Perm (Fin k)) : π.exPattern 0 = 0 := by
  classical
  apply Nat.le_zero.mp
  rw [exPattern]
  refine Finset.sup_le fun M _ ↦ ?_
  simpa using M.countTrue_le_mul

/-- Every `1`-permutation is contained in any matrix with a `true` entry, so `π.exPattern n = 0`
whenever `k = 1`. -/
theorem exPattern_one_perm {k : ℕ} (hk : k = 1) (π : Equiv.Perm (Fin k)) (n : ℕ) :
    π.exPattern n = 0 := by
  subst hk
  classical
  apply Nat.le_zero.mp
  rw [exPattern]
  refine Finset.sup_le fun M hM ↦ ?_
  have hav : M.AvoidsPermPattern π := (Finset.mem_filter.mp hM).2
  rw [Matrix.countTrue]
  refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ hrc ↦ ?_))
  exact hav ⟨OrderEmbedding.ofStrictMono (fun _ ↦ p.1)
      (fun a b hab ↦ absurd (Fin.lt_def.mp hab) (by omega)),
    OrderEmbedding.ofStrictMono (fun _ ↦ p.2)
      (fun a b hab ↦ absurd (Fin.lt_def.mp hab) (by omega)),
    fun _ ↦ hrc⟩

/-- The extremal function `π.exPattern n` is monotone nondecreasing in `n`. -/
theorem exPattern_mono {k : ℕ} (π : Equiv.Perm (Fin k)) {m n : ℕ} (hmn : m ≤ n) :
    π.exPattern m ≤ π.exPattern n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · classical
    have h0 : π.exPattern m = 0 := by
      apply Nat.le_zero.mp
      rw [exPattern_def π m]
      refine Finset.sup_le fun M hM ↦ ?_
      exfalso
      exact (Finset.mem_filter.mp hM).2 (M.containsPermPattern_zero_size π)
    omega
  · have hk1 : 1 ≤ k := hk0
    rcases exists_avoidsPermPattern_countTrue_eq_exPattern hk1 π m with ⟨M, hav, hcnt⟩
    rw [← hcnt, ← Matrix.padFalse_countTrue hmn hmn M]
    exact countTrue_le_exPattern (Matrix.padFalse_avoidsPermPattern hav)

/-! ### Superadditivity via Direct-Sum / Skew-Sum Indecomposability -/

private def finEmbOfLt' {k N M : ℕ} (f : Fin k ↪o Fin N) (hf : ∀ i, (f i).val < M) :
    Fin k ↪o Fin M :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val, hf i⟩)
    (fun _ _ hab ↦ Fin.lt_def.mpr (f.lt_iff_lt.mpr hab))

@[simp]
private lemma finEmbOfLt'_apply {k N M : ℕ} (f : Fin k ↪o Fin N) (hf : ∀ i, (f i).val < M)
    (i : Fin k) : finEmbOfLt' f hf i = ⟨(f i).val, hf i⟩ :=
  rfl

private def finEmbOfSub {k N M d : ℕ} (f : Fin k ↪o Fin N)
    (hge : ∀ i, d ≤ (f i).val) (hlt : ∀ i, (f i).val - d < M) :
    Fin k ↪o Fin M :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val - d, hlt i⟩)
    (fun a b hab ↦ by
      have ha := hge a
      have hlt' : (f a).val < (f b).val := f.lt_iff_lt.mpr hab
      exact Fin.lt_def.mpr (by dsimp; omega))

@[simp]
private lemma finEmbOfSub_apply {k N M d : ℕ} (f : Fin k ↪o Fin N)
    (hge : ∀ i, d ≤ (f i).val) (hlt : ∀ i, (f i).val - d < M) (i : Fin k) :
    finEmbOfSub f hge hlt i = ⟨(f i).val - d, hlt i⟩ :=
  rfl

private lemma card_filter_lt_eq {k r : ℕ} (hr : r ≤ k) :
    (Finset.univ.filter (fun i : Fin k ↦ i.val < r)).card = r := by
  have h := Finset.card_bij
    (s := Finset.univ.filter (fun i : Fin k ↦ i.val < r))
    (t := Finset.range r)
    (fun (i : Fin k) _ ↦ i.val)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi)
    (fun _ _ _ _ heq ↦ Fin.ext heq)
    (fun x hx ↦ by
      have hxr : x < r := Finset.mem_range.mp hx
      exact ⟨⟨x, lt_of_lt_of_le hxr hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxr⟩, rfl⟩)
  rw [Finset.card_range] at h
  exact h

private lemma card_filter_ge_eq {k r : ℕ} (hr : r ≤ k) :
    (Finset.univ.filter (fun j : Fin k ↦ k - r ≤ j.val)).card = r := by
  have h := Finset.card_bij
    (s := Finset.univ.filter (fun j : Fin k ↦ k - r ≤ j.val))
    (t := Finset.range r)
    (fun (j : Fin k) _ ↦ j.val - (k - r))
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr (by omega))
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact Fin.ext (by omega))
    (fun x hx ↦ by
      have hxr : x < r := Finset.mem_range.mp hx
      exact ⟨⟨k - r + x, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
  rw [Finset.card_range] at h
  exact h

private lemma downward_closed_fin_iff_lt_card {k : ℕ} (S : Finset (Fin k))
    (hdown : ∀ ⦃i j : Fin k⦄, i ≤ j → j ∈ S → i ∈ S) (i : Fin k) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin k ↦ j.val < i.val + 1) ⊆ S := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hdown (Fin.le_iff_val_le_val.mpr (by omega)) hi
    have hcard := Finset.card_le_card hsub
    rw [card_filter_lt_eq (by omega)] at hcard
    omega
  · intro hlt
    by_contra hi
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin k ↦ j.val < i.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hle
      exact hi (hdown (Fin.le_iff_val_le_val.mpr (by omega)) hj)
    have hcard := Finset.card_le_card hsub
    rw [card_filter_lt_eq (by omega)] at hcard
    omega

private lemma orderEmb_lt_iff_lt_card {k N : ℕ} (f : Fin k ↪o Fin N) (m : ℕ) (i : Fin k) :
    (f i).val < m ↔ i.val < (Finset.univ.filter (fun j : Fin k ↦ (f j).val < m)).card := by
  let S := Finset.univ.filter (fun j : Fin k ↦ (f j).val < m)
  have hmem : (f i).val < m ↔ i ∈ S := by simp [S]
  rw [hmem]
  exact downward_closed_fin_iff_lt_card S (fun a b hab hb ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact lt_of_le_of_lt (f.monotone hab) hb) i

private lemma perm_cut_dichotomy {k : ℕ} (hk : 2 ≤ k) (π : Equiv.Perm (Fin k)) :
    (∀ r : ℕ, 0 < r → r < k → ∃ i : Fin k, i.val < r ∧ r ≤ (π i).val) ∨
    (∀ r : ℕ, 0 < r → r < k → ∃ i : Fin k, i.val < r ∧ (π i).val < k - r) := by
  by_cases hdir : ∀ r : ℕ, 0 < r → r < k → ∃ i : Fin k, i.val < r ∧ r ≤ (π i).val
  · exact Or.inl hdir
  · right
    push Not at hdir
    rcases hdir with ⟨r₁, hr₁0, hr₁k, hdir₁⟩
    by_contra hskew
    push Not at hskew
    rcases hskew with ⟨r₂, hr₂0, hr₂k, hskew₂⟩
    have hdir₁_ge : ∀ i : Fin k, r₁ ≤ i.val → r₁ ≤ (π i).val := by
      let A := Finset.univ.filter (fun i : Fin k ↦ i.val < r₁)
      have hsub : A.image π ⊆ A := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hdir₁ x hx
      have heq : A.image π = A :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ π.injective])
      intro i hi
      by_contra hlt
      have hmem : π i ∈ A.image π := by
        rw [heq]
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
      have hix : x = i := π.injective hxeq
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hix] at hx
      omega
    have hskew₂_ge : ∀ i : Fin k, r₂ ≤ i.val → (π i).val < k - r₂ := by
      let A := Finset.univ.filter (fun i : Fin k ↦ i.val < r₂)
      let B := Finset.univ.filter (fun j : Fin k ↦ k - r₂ ≤ j.val)
      have hA : A.card = r₂ := card_filter_lt_eq (by omega)
      have hB : B.card = r₂ := card_filter_ge_eq (by omega)
      have hsub : A.image π ⊆ B := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hskew₂ x hx
      have heq : A.image π = B :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_image_of_injective _ π.injective, hA, hB])
      intro i hi
      by_contra hge
      have hmem : π i ∈ A.image π := by
        rw [heq]
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
      have hix : x = i := π.injective hxeq
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hix] at hx
      omega
    have h0a := hdir₁ ⟨0, by omega⟩ hr₁0
    have h0b := hskew₂ ⟨0, by omega⟩ hr₂0
    let m := max r₁ r₂
    have hm_lt : m < k := max_lt hr₁k hr₂k
    have hma := hdir₁_ge ⟨m, hm_lt⟩ (le_max_left r₁ r₂)
    have hmb := hskew₂_ge ⟨m, hm_lt⟩ (le_max_right r₁ r₂)
    omega

private def blockDiagBool {m n : ℕ} (A : Matrix (Fin m) (Fin m) Bool)
    (B : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin (m + n)) (Fin (m + n)) Bool :=
  fun i j ↦
    if hi : i.val < m then
      if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
    else
      if hj : m ≤ j.val then B ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ else false

private lemma sum_fin_add_split {m n : ℕ} (f : Fin (m + n) → ℕ) :
    ∑ i : Fin (m + n), f i =
      (∑ i : Fin m, f ⟨i.val, by omega⟩) + (∑ i : Fin n, f ⟨m + i.val, by omega⟩) := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun i ↦ ⟨m + i.val, by omega⟩)
      invFun := fun i ↦ if hi : i.val < m then Sum.inl ⟨i.val, hi⟩
        else Sum.inr ⟨i.val - m, by omega⟩
      left_inv := fun x ↦ by
        cases x with
        | inl i => simp [i.isLt]
        | inr i =>
          have h : ¬ m + i.val < m := by omega
          simp [h]
      right_inv := fun i ↦ by
        by_cases hi : i.val < m
        · simp [hi]
        · simp only [hi, ↓reduceDIte, Sum.elim_inr]
          ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  rfl

private lemma blockDiagBool_countTrue {m n : ℕ} (A : Matrix (Fin m) (Fin m) Bool)
    (B : Matrix (Fin n) (Fin n) Bool) :
    (blockDiagBool A B).countTrue = A.countTrue + B.countTrue := by
  rw [Matrix.countTrue_eq_sum, Matrix.countTrue_eq_sum, Matrix.countTrue_eq_sum,
    sum_fin_add_split]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_fin_add_split]
    have h1 : ∑ j : Fin m, (blockDiagBool A B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).toNat =
        ∑ j : Fin m, (A i j).toNat := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [blockDiagBool, i.isLt, j.isLt]
    have h2 : ∑ j : Fin n, (blockDiagBool A B ⟨i.val, by omega⟩ ⟨m + j.val, by omega⟩).toNat =
        0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : ¬ m + j.val < m := by omega
      simp [blockDiagBool, i.isLt, hj]
    rw [h1, h2, Nat.add_zero]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_fin_add_split]
    have h1 : ∑ j : Fin m, (blockDiagBool A B ⟨m + i.val, by omega⟩ ⟨j.val, by omega⟩).toNat =
        0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hi : ¬ m + i.val < m := by omega
      have hj : ¬ m ≤ j.val := by omega
      simp [blockDiagBool, hi, hj]
    have h2 : ∑ j : Fin n, (blockDiagBool A B ⟨m + i.val, by omega⟩ ⟨m + j.val, by omega⟩).toNat =
        ∑ j : Fin n, (B i j).toNat := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hi : ¬ m + i.val < m := by omega
      have hj : m ≤ m + j.val := by omega
      simp [blockDiagBool, hi, hj]
    rw [h1, h2, Nat.zero_add]

private lemma blockDiagBool_avoidsPermPattern {m n k : ℕ} {A : Matrix (Fin m) (Fin m) Bool}
    {B : Matrix (Fin n) (Fin n) Bool} {π : Equiv.Perm (Fin k)}
    (hA : A.AvoidsPermPattern π) (hB : B.AvoidsPermPattern π)
    (hdir : ∀ r : ℕ, 0 < r → r < k → ∃ i : Fin k, i.val < r ∧ r ≤ (π i).val) :
    (blockDiagBool A B).AvoidsPermPattern π := by
  rintro ⟨row, col, hM⟩
  let S := Finset.univ.filter (fun i : Fin k ↦ (col i).val < m)
  let R := Finset.univ.filter (fun j : Fin k ↦ (row j).val < m)
  have hrow_col_iff : ∀ i : Fin k, (row (π i)).val < m ↔ (col i).val < m := by
    intro i
    have h1 := hM i
    simp only [blockDiagBool] at h1
    split_ifs at h1 with hr hc hc'
    · exact ⟨fun _ ↦ hc, fun _ ↦ hr⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  have hRS_card : R.card = S.card := by
    refine Finset.card_bij (fun (j : Fin k) _ ↦ π.symm j) ?_ ?_ ?_
    · intro j hj
      simp only [R, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hrow_col_iff (π.symm j)).mp (by simpa using hj)
    · intro j₁ _ j₂ _ heq
      exact π.symm.injective heq
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨π i, ?_, Equiv.symm_apply_apply π i⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hrow_col_iff i).mpr hi
  have hcol_iff : ∀ i : Fin k, (col i).val < m ↔ i.val < S.card :=
    fun i ↦ orderEmb_lt_iff_lt_card col m i
  have hrow_iff : ∀ j : Fin k, (row j).val < m ↔ j.val < S.card := by
    intro j
    rw [← hRS_card]
    exact orderEmb_lt_iff_lt_card row m j
  have hScard_le : S.card ≤ k := by
    calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ S
      _ = k := Fintype.card_fin k
  rcases Nat.eq_zero_or_pos S.card with hr0 | hrpos
  · have hcol_ge : ∀ i : Fin k, m ≤ (col i).val := fun i ↦ by
      have hnot := (hcol_iff i).not.mpr (by omega); omega
    have hrow_ge : ∀ j : Fin k, m ≤ (row j).val := fun j ↦ by
      have hnot := (hrow_iff j).not.mpr (by omega); omega
    have hrow_sub : ∀ j : Fin k, (row j).val - m < n := fun j ↦
      Nat.sub_lt_left_of_lt_add (hrow_ge j) (row j).2
    have hcol_sub : ∀ i : Fin k, (col i).val - m < n := fun i ↦
      Nat.sub_lt_left_of_lt_add (hcol_ge i) (col i).2
    refine hB ⟨finEmbOfSub row hrow_ge hrow_sub, finEmbOfSub col hcol_ge hcol_sub, fun i ↦ ?_⟩
    have h1 := hM i
    have hr := hrow_ge (π i); have hc := hcol_ge i
    simp only [finEmbOfSub_apply]
    dsimp only [blockDiagBool] at h1
    split_ifs at h1 <;> first | exact h1 | omega
  · rcases lt_or_eq_of_le hScard_le with hrk | hrk
    · rcases hdir S.card hrpos hrk with ⟨i, hi_lt, hpi_ge⟩
      have hcol_lt : (col i).val < m := (hcol_iff i).mpr hi_lt
      have hrow_ge : m ≤ (row (π i)).val := by
        have hnot := (hrow_iff (π i)).not.mpr (by omega); omega
      have h1 := hM i
      simp only [blockDiagBool, not_lt.mpr hrow_ge, not_le.mpr hcol_lt, ↓reduceDIte] at h1
      exact Bool.false_ne_true h1
    · have hcol_lt : ∀ i : Fin k, (col i).val < m := fun i ↦ (hcol_iff i).mpr (by omega)
      have hrow_lt : ∀ j : Fin k, (row j).val < m := fun j ↦ (hrow_iff j).mpr (by omega)
      refine hA ⟨finEmbOfLt' row hrow_lt, finEmbOfLt' col hcol_lt, fun i ↦ ?_⟩
      have h1 := hM i
      have hr := hrow_lt (π i); have hc := hcol_lt i
      simp only [finEmbOfLt'_apply]
      dsimp only [blockDiagBool] at h1
      split_ifs at h1
      exact h1

private def antiDiagBool {m n : ℕ} (A : Matrix (Fin m) (Fin m) Bool)
    (B : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin (m + n)) (Fin (m + n)) Bool :=
  fun i j ↦
    if hi : i.val < n then
      if hj : m ≤ j.val then B ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩ else false
    else
      if hj : j.val < m then A ⟨i.val - n, by omega⟩ ⟨j.val, hj⟩ else false

private lemma antiDiagBool_countTrue {m n : ℕ} (A : Matrix (Fin m) (Fin m) Bool)
    (B : Matrix (Fin n) (Fin n) Bool) :
    (antiDiagBool A B).countTrue = A.countTrue + B.countTrue := by
  rw [Nat.add_comm A.countTrue B.countTrue, Matrix.countTrue_eq_sum, Matrix.countTrue_eq_sum,
    Matrix.countTrue_eq_sum]
  let e : Fin (n + m) ≃ Fin (m + n) := finCongr (Nat.add_comm n m)
  rw [← Equiv.sum_comp e, sum_fin_add_split]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun (i : Fin n) _ ↦ ?_
    rw [sum_fin_add_split]
    have h1 : ∑ j : Fin m, (antiDiagBool A B (e ⟨i.val, by omega⟩) ⟨j.val, by omega⟩).toNat =
        0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hi : (e ⟨i.val, by omega⟩).val < n := i.isLt
      have hj : ¬ m ≤ j.val := by omega
      simp [antiDiagBool, hi, hj]
    have h2 : ∑ j : Fin n, (antiDiagBool A B (e ⟨i.val, by omega⟩) ⟨m + j.val, by omega⟩).toNat =
        ∑ j : Fin n, (B i j).toNat := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : m ≤ m + j.val := by omega
      simp [antiDiagBool, e, hj]
    rw [h1, h2, Nat.zero_add]
  · refine Finset.sum_congr rfl fun (i : Fin m) _ ↦ ?_
    rw [sum_fin_add_split]
    have h1 : ∑ j : Fin m, (antiDiagBool A B (e ⟨n + i.val, by omega⟩) ⟨j.val, by omega⟩).toNat =
        ∑ j : Fin m, (A i j).toNat := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [antiDiagBool, e, j.isLt]
    have h2 : ∑ j : Fin n,
        (antiDiagBool A B (e ⟨n + i.val, by omega⟩) ⟨m + j.val, by omega⟩).toNat = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hi : ¬ (e ⟨n + i.val, by omega⟩).val < n := by dsimp [e]; omega
      have hj : ¬ m + j.val < m := by omega
      simp [antiDiagBool, hi, hj]
    rw [h1, h2, Nat.add_zero]

private lemma antiDiagBool_avoidsPermPattern {m n k : ℕ} {A : Matrix (Fin m) (Fin m) Bool}
    {B : Matrix (Fin n) (Fin n) Bool} {π : Equiv.Perm (Fin k)}
    (hA : A.AvoidsPermPattern π) (hB : B.AvoidsPermPattern π)
    (hskew : ∀ r : ℕ, 0 < r → r < k → ∃ i : Fin k, i.val < r ∧ (π i).val < k - r) :
    (antiDiagBool A B).AvoidsPermPattern π := by
  rintro ⟨row, col, hM⟩
  let S := Finset.univ.filter (fun i : Fin k ↦ (col i).val < m)
  let R := Finset.univ.filter (fun j : Fin k ↦ (row j).val < n)
  have hrow_col_iff : ∀ i : Fin k, (row (π i)).val < n ↔ ¬ (col i).val < m := by
    intro i
    have h1 := hM i
    simp only [antiDiagBool] at h1
    split_ifs at h1 with hr hc hc'
    · exact ⟨fun _ ↦ by omega, fun _ ↦ hr⟩
    · exact ⟨fun h ↦ absurd h hr, fun h ↦ absurd hc' h⟩
  have hRS_card : R.card + S.card = k := by
    have hR : R.card = (Finset.univ.filter (fun i : Fin k ↦ m ≤ (col i).val)).card := by
      refine Finset.card_bij (fun (j : Fin k) _ ↦ π.symm j) ?_ ?_ ?_
      · intro j hj
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hnot := (hrow_col_iff (π.symm j)).mp (by simpa using hj)
        omega
      · intro j₁ _ j₂ _ heq
        exact π.symm.injective heq
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨π i, ?_, Equiv.symm_apply_apply π i⟩
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hrow_col_iff i).mpr (by omega)
    have hS_lt : S.card ≤ k := by
      calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ S
        _ = k := Fintype.card_fin k
    have hcol_iff' : ∀ i : Fin k, (col i).val < m ↔ i.val < S.card :=
      fun i ↦ orderEmb_lt_iff_lt_card col m i
    have hR_eq : (Finset.univ.filter (fun i : Fin k ↦ m ≤ (col i).val)).card =
        (Finset.univ.filter (fun i : Fin k ↦ k - (k - S.card) ≤ i.val)).card := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hiff := hcol_iff' i
      omega
    rw [hR, hR_eq, card_filter_ge_eq (by omega)]
    omega
  have hcol_iff : ∀ i : Fin k, (col i).val < m ↔ i.val < S.card :=
    fun i ↦ orderEmb_lt_iff_lt_card col m i
  have hrow_iff : ∀ j : Fin k, (row j).val < n ↔ j.val < k - S.card := by
    intro j
    have hR : R.card = k - S.card := by omega
    rw [← hR]
    exact orderEmb_lt_iff_lt_card row n j
  have hScard_le : S.card ≤ k := by
    calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ S
      _ = k := Fintype.card_fin k
  rcases Nat.eq_zero_or_pos S.card with hr0 | hrpos
  · have hcol_ge : ∀ i : Fin k, m ≤ (col i).val := fun i ↦ by
      have hnot := (hcol_iff i).not.mpr (by omega); omega
    have hcol_sub : ∀ i : Fin k, (col i).val - m < n := fun i ↦
      Nat.sub_lt_left_of_lt_add (hcol_ge i) (col i).2
    have hrow_lt : ∀ j : Fin k, (row j).val < n := fun j ↦ (hrow_iff j).mpr (by omega)
    refine hB ⟨finEmbOfLt' row hrow_lt, finEmbOfSub col hcol_ge hcol_sub, fun i ↦ ?_⟩
    have h1 := hM i
    have hr := hrow_lt (π i); have hc := hcol_ge i
    simp only [finEmbOfLt'_apply, finEmbOfSub_apply]
    dsimp only [antiDiagBool] at h1
    split_ifs at h1
    exact h1
  · rcases lt_or_eq_of_le hScard_le with hrk | hrk
    · rcases hskew S.card hrpos hrk with ⟨i, hi_lt, hpi_lt⟩
      have hcol_lt : (col i).val < m := (hcol_iff i).mpr hi_lt
      have hrow_lt : (row (π i)).val < n := (hrow_iff (π i)).mpr hpi_lt
      have h1 := hM i
      simp only [antiDiagBool, hrow_lt, not_le.mpr hcol_lt, ↓reduceDIte] at h1
      exact Bool.false_ne_true h1
    · have hcol_lt : ∀ i : Fin k, (col i).val < m := fun i ↦ (hcol_iff i).mpr (by omega)
      have hrow_ge : ∀ j : Fin k, n ≤ (row j).val := fun j ↦ by
        have hnot := (hrow_iff j).not.mpr (by omega); omega
      have hrow_sub : ∀ j : Fin k, (row j).val - n < m := fun j ↦
        Nat.sub_lt_left_of_lt_add (hrow_ge j) (lt_of_lt_of_eq (row j).2 (Nat.add_comm m n))
      refine hA ⟨finEmbOfSub row hrow_ge hrow_sub, finEmbOfLt' col hcol_lt, fun i ↦ ?_⟩
      have h1 := hM i
      have hr := hrow_ge (π i); have hc := hcol_lt i
      simp only [finEmbOfSub_apply, finEmbOfLt'_apply]
      dsimp only [antiDiagBool] at h1
      split_ifs at h1 <;> first | exact h1 | omega

/-- **Superadditivity of `exPattern` (Cibulka 2009)**: for every permutation
`π : Equiv.Perm (Fin k)` with `2 ≤ k` and all `m, n : ℕ`,
`π.exPattern m + π.exPattern n ≤ π.exPattern (m + n)`. -/
theorem exPattern_superadditive {k : ℕ} (hk : 2 ≤ k) (π : Equiv.Perm (Fin k)) (m n : ℕ) :
    π.exPattern m + π.exPattern n ≤ π.exPattern (m + n) := by
  have hk1 : 1 ≤ k := by omega
  rcases exists_avoidsPermPattern_countTrue_eq_exPattern hk1 π m with ⟨A, hA_av, hA_cnt⟩
  rcases exists_avoidsPermPattern_countTrue_eq_exPattern hk1 π n with ⟨B, hB_av, hB_cnt⟩
  rw [← hA_cnt, ← hB_cnt]
  rcases perm_cut_dichotomy hk π with hdir | hskew
  · rw [← blockDiagBool_countTrue A B]
    exact countTrue_le_exPattern (blockDiagBool_avoidsPermPattern hA_av hB_av hdir)
  · rw [← antiDiagBool_countTrue A B]
    exact countTrue_le_exPattern (antiDiagBool_avoidsPermPattern hA_av hB_av hskew)

/-! ### The Marcus–Tardos Linear Upper Bound -/

private def blockCoordEquiv (n' B : ℕ) : Fin n' × Fin B ≃ Fin (n' * B) where
  toFun p := ⟨p.1.val * B + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun i :=
    have hB : 0 < B := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 i)
    (⟨i.val / B, (Nat.div_lt_iff_lt_mul hB).mpr i.isLt⟩, ⟨i.val % B, Nat.mod_lt i.val hB⟩)
  left_inv p := by
    have hB : 0 < B := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 p.2)
    ext
    · dsimp
      rw [Nat.mul_comm p.1.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp
      rw [Nat.mul_comm p.1.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv i := by
    ext
    dsimp
    rw [Nat.mul_comm (i.val / B) B, Nat.div_add_mod]

private def finEmbBlock {k n' B : ℕ} (a : Fin k ↪o Fin n') (r : Fin k → Fin B) :
    Fin k ↪o Fin (n' * B) :=
  OrderEmbedding.ofStrictMono (fun j ↦ blockCoordEquiv n' B (a j, r j)) (fun u v huv ↦ by
    have ha_lt : (a u).val < (a v).val := a.lt_iff_lt.mpr huv
    exact Fin.lt_def.mpr (by dsimp [blockCoordEquiv]; nlinarith [(r u).isLt]))

@[simp]
private lemma finEmbBlock_apply {k n' B : ℕ} (a : Fin k ↪o Fin n') (r : Fin k → Fin B) (j : Fin k) :
    finEmbBlock a r j = blockCoordEquiv n' B (a j, r j) :=
  rfl

private def finEmbSameBlock {k n' B : ℕ} (b : Fin n') (c : Fin k ↪o Fin B) :
    Fin k ↪o Fin (n' * B) :=
  OrderEmbedding.ofStrictMono (fun i ↦ blockCoordEquiv n' B (b, c i)) (fun u v huv ↦ by
    have hc_lt : (c u).val < (c v).val := c.lt_iff_lt.mpr huv
    exact Fin.lt_def.mpr (by dsimp [blockCoordEquiv]; omega))

@[simp]
private lemma finEmbSameBlock_apply {k n' B : ℕ} (b : Fin n') (c : Fin k ↪o Fin B) (i : Fin k) :
    finEmbSameBlock b c i = blockCoordEquiv n' B (b, c i) :=
  rfl

private def blockOf {n' B : ℕ} (M' : Matrix (Fin (n' * B)) (Fin (n' * B)) Bool)
    (a b : Fin n') : Matrix (Fin B) (Fin B) Bool :=
  fun r c ↦ M' (blockCoordEquiv n' B (a, r)) (blockCoordEquiv n' B (b, c))

private lemma countTrue_eq_sum_blocks {n' B : ℕ}
    (M' : Matrix (Fin (n' * B)) (Fin (n' * B)) Bool) :
    M'.countTrue = ∑ a : Fin n', ∑ b : Fin n', (blockOf M' a b).countTrue := by
  rw [Matrix.countTrue_eq_sum, ← Equiv.sum_comp (blockCoordEquiv n' B), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcol : ∀ r : Fin B,
      ∑ j : Fin (n' * B), (M' (blockCoordEquiv n' B (a, r)) j).toNat =
      ∑ b : Fin n', ∑ c : Fin B, (blockOf M' a b r c).toNat := by
    intro r
    rw [← Equiv.sum_comp (blockCoordEquiv n' B), Fintype.sum_prod_type]
    rfl
  simp_rw [hcol, Matrix.countTrue_eq_sum]
  rw [Finset.sum_comm]

private noncomputable def activeCols {B : ℕ} (X : Matrix (Fin B) (Fin B) Bool) :
    Finset (Fin B) := by
  classical
  exact Finset.univ.filter (fun c : Fin B ↦ ∃ r : Fin B, X r c = true)

private noncomputable def activeRows {B : ℕ} (X : Matrix (Fin B) (Fin B) Bool) :
    Finset (Fin B) := by
  classical
  exact Finset.univ.filter (fun r : Fin B ↦ ∃ c : Fin B, X r c = true)

private lemma sparse_block_countTrue_le {B k : ℕ} (X : Matrix (Fin B) (Fin B) Bool)
    (hr : (activeRows X).card < k) (hc : (activeCols X).card < k) :
    X.countTrue ≤ (k - 1) * (k - 1) := by
  classical
  have hsub : Finset.univ.filter (fun p : Fin B × Fin B ↦ X p.1 p.2 = true) ⊆
      activeRows X ×ˢ activeCols X := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, activeRows, activeCols, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨⟨p.2, hp⟩, ⟨p.1, hp⟩⟩
  calc X.countTrue
      ≤ (activeRows X ×ˢ activeCols X).card := Finset.card_le_card hsub
    _ = (activeRows X).card * (activeCols X).card := Finset.card_product _ _
    _ ≤ (k - 1) * (k - 1) := Nat.mul_le_mul (by omega) (by omega)

private lemma wide_blocks_per_col_le {n' B k : ℕ} (hk : 1 ≤ k)
    {M' : Matrix (Fin (n' * B)) (Fin (n' * B)) Bool} {π : Equiv.Perm (Fin k)}
    (hav : M'.AvoidsPermPattern π) (b : Fin n') :
    (Finset.univ.filter (fun a : Fin n' ↦ k ≤ (activeCols (blockOf M' a b)).card)).card ≤
      Nat.choose B k * (k - 1) := by
  classical
  let W := Finset.univ.filter (fun a : Fin n' ↦ k ≤ (activeCols (blockOf M' a b)).card)
  let P := (Finset.univ : Finset (Fin B)).powersetCard k
  have hW_sub : W ⊆ P.biUnion (fun S ↦ Finset.univ.filter (fun a : Fin n' ↦
      S ⊆ activeCols (blockOf M' a b))) := by
    intro a ha
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases Finset.exists_subset_card_eq ha with ⟨S, hS_sub, hS_card⟩
    refine Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩
    · simp [P, hS_card]
    · simp [hS_sub]
  have hslice : ∀ S ∈ P, (Finset.univ.filter (fun a : Fin n' ↦
      S ⊆ activeCols (blockOf M' a b))).card ≤ k - 1 := by
    intro S hS
    simp only [P, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    by_contra hgt
    have hk_le : k ≤ (Finset.univ.filter (fun a : Fin n' ↦
        S ⊆ activeCols (blockOf M' a b))).card := by omega
    rcases Finset.exists_subset_card_eq hk_le with ⟨T, hT_sub, hT_card⟩
    let aEmb : Fin k ↪o Fin n' := T.orderEmbOfFin hT_card
    let cEmb : Fin k ↪o Fin B := S.orderEmbOfFin hS
    have hex_r : ∀ i : Fin k, ∃ r : Fin B, blockOf M' (aEmb (π i)) b r (cEmb i) = true := by
      intro i
      have haT : aEmb (π i) ∈ T := Finset.orderEmbOfFin_mem T hT_card (π i)
      have haF := hT_sub haT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at haF
      have hcS : cEmb i ∈ S := Finset.orderEmbOfFin_mem S hS i
      have hcAct := haF hcS
      simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and] at hcAct
      exact hcAct
    choose r hr using hex_r
    refine hav ⟨finEmbBlock aEmb (fun j ↦ r (π.symm j)), finEmbSameBlock b cEmb, fun i ↦ ?_⟩
    simp only [finEmbBlock_apply, finEmbSameBlock_apply, Equiv.symm_apply_apply]
    exact hr i
  calc W.card
      ≤ (P.biUnion (fun S ↦ Finset.univ.filter (fun a : Fin n' ↦
          S ⊆ activeCols (blockOf M' a b)))).card := Finset.card_le_card hW_sub
    _ ≤ ∑ S ∈ P, (Finset.univ.filter (fun a : Fin n' ↦
          S ⊆ activeCols (blockOf M' a b))).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ P, (k - 1) := Finset.sum_le_sum hslice
    _ = P.card * (k - 1) := by simp
    _ = Nat.choose B k * (k - 1) := by simp [P, Finset.card_powersetCard]

private lemma tall_blocks_per_row_le {n' B k : ℕ} (hk : 1 ≤ k)
    {M' : Matrix (Fin (n' * B)) (Fin (n' * B)) Bool} {π : Equiv.Perm (Fin k)}
    (hav : M'.AvoidsPermPattern π) (a : Fin n') :
    (Finset.univ.filter (fun b : Fin n' ↦ k ≤ (activeRows (blockOf M' a b)).card)).card ≤
      Nat.choose B k * (k - 1) := by
  classical
  let T := Finset.univ.filter (fun b : Fin n' ↦ k ≤ (activeRows (blockOf M' a b)).card)
  let P := (Finset.univ : Finset (Fin B)).powersetCard k
  have hT_sub : T ⊆ P.biUnion (fun S ↦ Finset.univ.filter (fun b : Fin n' ↦
      S ⊆ activeRows (blockOf M' a b))) := by
    intro b hb
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases Finset.exists_subset_card_eq hb with ⟨S, hS_sub, hS_card⟩
    refine Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩
    · simp [P, hS_card]
    · simp [hS_sub]
  have hslice : ∀ S ∈ P, (Finset.univ.filter (fun b : Fin n' ↦
      S ⊆ activeRows (blockOf M' a b))).card ≤ k - 1 := by
    intro S hS
    simp only [P, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    by_contra hgt
    have hk_le : k ≤ (Finset.univ.filter (fun b : Fin n' ↦
        S ⊆ activeRows (blockOf M' a b))).card := by omega
    rcases Finset.exists_subset_card_eq hk_le with ⟨U, hU_sub, hU_card⟩
    let bEmb : Fin k ↪o Fin n' := U.orderEmbOfFin hU_card
    let rEmb : Fin k ↪o Fin B := S.orderEmbOfFin hS
    have hex_c : ∀ i : Fin k, ∃ c : Fin B, blockOf M' a (bEmb i) (rEmb (π i)) c = true := by
      intro i
      have hbU : bEmb i ∈ U := Finset.orderEmbOfFin_mem U hU_card i
      have hbG := hU_sub hbU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbG
      have hrS : rEmb (π i) ∈ S := Finset.orderEmbOfFin_mem S hS (π i)
      have hrAct := hbG hrS
      simp only [activeRows, Finset.mem_filter, Finset.mem_univ, true_and] at hrAct
      exact hrAct
    choose c hc using hex_c
    refine hav ⟨finEmbSameBlock a rEmb, finEmbBlock bEmb c, fun i ↦ ?_⟩
    exact hc i
  calc T.card
      ≤ (P.biUnion (fun S ↦ Finset.univ.filter (fun b : Fin n' ↦
          S ⊆ activeRows (blockOf M' a b)))).card := Finset.card_le_card hT_sub
    _ ≤ ∑ S ∈ P, (Finset.univ.filter (fun b : Fin n' ↦
          S ⊆ activeRows (blockOf M' a b))).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ P, (k - 1) := Finset.sum_le_sum hslice
    _ = P.card * (k - 1) := by simp
    _ = Nat.choose B k * (k - 1) := by simp [P, Finset.card_powersetCard]

private lemma contracted_avoidsPermPattern {n' B k : ℕ}
    {M' : Matrix (Fin (n' * B)) (Fin (n' * B)) Bool} {π : Equiv.Perm (Fin k)}
    (hav : M'.AvoidsPermPattern π) (P : Matrix (Fin n') (Fin n') Bool)
    (hP_spec : ∀ a b, P a b = true ↔ ∃ r c : Fin B, blockOf M' a b r c = true) :
    P.AvoidsPermPattern π := by
  rintro ⟨row, col, hP⟩
  have hex : ∀ i : Fin k, ∃ p : Fin B × Fin B, blockOf M' (row (π i)) (col i) p.1 p.2 = true := by
    intro i
    rcases (hP_spec (row (π i)) (col i)).mp (hP i) with ⟨r, c, hrc⟩
    exact ⟨(r, c), hrc⟩
  choose p hp using hex
  refine hav ⟨finEmbBlock row (fun j ↦ (p (π.symm j)).1),
    finEmbBlock col (fun i ↦ (p i).2), fun i ↦ ?_⟩
  simp only [finEmbBlock_apply, Equiv.symm_apply_apply]
  exact hp i

private lemma exPattern_block_recurrence {k : ℕ} (hk : 1 ≤ k) (π : Equiv.Perm (Fin k)) (n : ℕ) :
    let B := k ^ 2
    let n' := n / B + 1
    π.exPattern n ≤
      2 * k ^ 4 * (k - 1) * Nat.choose B k * n' + (k - 1) ^ 2 * π.exPattern n' := by
  intro B n'
  classical
  rw [exPattern]
  refine Finset.sup_le fun M hM ↦ ?_
  have hav : M.AvoidsPermPattern π := (Finset.mem_filter.mp hM).2
  have hB_pos : 0 < B := by positivity
  have hn_le : n ≤ n' * B := by
    have hlt : n < B * (n / B + 1) := Nat.lt_mul_div_succ n hB_pos
    dsimp [n']
    nlinarith
  let M' : Matrix (Fin (n' * B)) (Fin (n' * B)) Bool := Matrix.padFalse M
  have hav' : M'.AvoidsPermPattern π := Matrix.padFalse_avoidsPermPattern hav
  rw [← Matrix.padFalse_countTrue hn_le hn_le M, countTrue_eq_sum_blocks M']
  have hblk_bound : ∀ a b : Fin n', (blockOf M' a b).countTrue ≤
      (if k ≤ (activeCols (blockOf M' a b)).card then B * B else 0) +
      (if k ≤ (activeRows (blockOf M' a b)).card then B * B else 0) +
      (if ∃ r c : Fin B, blockOf M' a b r c = true then (k - 1) * (k - 1) else 0) := by
    intro a b
    by_cases hne : ∃ r c : Fin B, blockOf M' a b r c = true
    · by_cases hw : k ≤ (activeCols (blockOf M' a b)).card
      · have hle := (blockOf M' a b).countTrue_le_mul
        simp only [hw, ↓reduceIte]
        omega
      · by_cases ht : k ≤ (activeRows (blockOf M' a b)).card
        · have hle := (blockOf M' a b).countTrue_le_mul
          simp only [ht, ↓reduceIte]
          omega
        · have hsp := sparse_block_countTrue_le (blockOf M' a b) (not_le.mp ht) (not_le.mp hw)
          simp only [hw, ht, hne, ↓reduceIte]
          omega
    · have hzero : (blockOf M' a b).countTrue = 0 := by
        rw [Matrix.countTrue_eq_sum]
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        cases hrc : blockOf M' a b r c with
        | false => rfl
        | true => exfalso; exact hne ⟨r, c, hrc⟩
      omega
  have hsum_le : ∑ a : Fin n', ∑ b : Fin n', (blockOf M' a b).countTrue ≤
      (∑ a : Fin n', ∑ b : Fin n',
        if k ≤ (activeCols (blockOf M' a b)).card then B * B else 0) +
      (∑ a : Fin n', ∑ b : Fin n',
        if k ≤ (activeRows (blockOf M' a b)).card then B * B else 0) +
      (∑ a : Fin n', ∑ b : Fin n',
        if ∃ r c : Fin B, blockOf M' a b r c = true then (k - 1) * (k - 1) else 0) := by
    calc ∑ a : Fin n', ∑ b : Fin n', (blockOf M' a b).countTrue
        ≤ ∑ a : Fin n', ∑ b : Fin n',
            ((if k ≤ (activeCols (blockOf M' a b)).card then B * B else 0) +
             (if k ≤ (activeRows (blockOf M' a b)).card then B * B else 0) +
             (if ∃ r c : Fin B, blockOf M' a b r c = true then (k - 1) * (k - 1) else 0)) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hblk_bound a b
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hwide_sum : (∑ a : Fin n', ∑ b : Fin n',
      if k ≤ (activeCols (blockOf M' a b)).card then B * B else 0) ≤
      k ^ 4 * (k - 1) * Nat.choose B k * n' := by
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin n', (∑ a : Fin n',
        if k ≤ (activeCols (blockOf M' a b)).card then B * B else 0) ≤
        Nat.choose B k * (k - 1) * (B * B) := by
      intro b
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (wide_blocks_per_col_le hk hav' b)
    calc ∑ b : Fin n', ∑ a : Fin n',
          (if k ≤ (activeCols (blockOf M' a b)).card then B * B else 0)
        ≤ ∑ _b : Fin n', Nat.choose B k * (k - 1) * (B * B) := Finset.sum_le_sum fun b _ ↦ hinner b
      _ = n' * (Nat.choose B k * (k - 1) * (B * B)) := by simp
      _ = k ^ 4 * (k - 1) * Nat.choose B k * n' := by dsimp [B]; ring
  have htall_sum : (∑ a : Fin n', ∑ b : Fin n',
      if k ≤ (activeRows (blockOf M' a b)).card then B * B else 0) ≤
      k ^ 4 * (k - 1) * Nat.choose B k * n' := by
    have hinner : ∀ a : Fin n', (∑ b : Fin n',
        if k ≤ (activeRows (blockOf M' a b)).card then B * B else 0) ≤
        Nat.choose B k * (k - 1) * (B * B) := by
      intro a
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (tall_blocks_per_row_le hk hav' a)
    calc ∑ a : Fin n', ∑ b : Fin n',
          (if k ≤ (activeRows (blockOf M' a b)).card then B * B else 0)
        ≤ ∑ _a : Fin n', Nat.choose B k * (k - 1) * (B * B) := Finset.sum_le_sum fun a _ ↦ hinner a
      _ = n' * (Nat.choose B k * (k - 1) * (B * B)) := by simp
      _ = k ^ 4 * (k - 1) * Nat.choose B k * n' := by dsimp [B]; ring
  let P : Matrix (Fin n') (Fin n') Bool :=
    fun a b ↦ decide (∃ r c : Fin B, blockOf M' a b r c = true)
  have hP_av : P.AvoidsPermPattern π :=
    contracted_avoidsPermPattern hav' P (fun _ _ ↦ decide_eq_true_iff)
  have hsparse_sum : (∑ a : Fin n', ∑ b : Fin n',
      if ∃ r c : Fin B, blockOf M' a b r c = true then (k - 1) * (k - 1) else 0) ≤
      (k - 1) ^ 2 * π.exPattern n' := by
    have hcnt : P.countTrue = ∑ a : Fin n', ∑ b : Fin n',
        if ∃ r c : Fin B, blockOf M' a b r c = true then 1 else 0 := by
      rw [Matrix.countTrue_eq_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases h : ∃ r c : Fin B, blockOf M' a b r c = true <;> simp [P, h]
    have hmul : (∑ a : Fin n', ∑ b : Fin n',
        if ∃ r c : Fin B, blockOf M' a b r c = true then (k - 1) * (k - 1) else 0) =
        (k - 1) ^ 2 * P.countTrue := by
      rw [hcnt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> ring
    rw [hmul]
    exact Nat.mul_le_mul_left _ (countTrue_le_exPattern hP_av)
  calc ∑ a : Fin n', ∑ b : Fin n', (blockOf M' a b).countTrue
      ≤ k ^ 4 * (k - 1) * Nat.choose B k * n' + k ^ 4 * (k - 1) * Nat.choose B k * n' +
          (k - 1) ^ 2 * π.exPattern n' := by omega
    _ = 2 * k ^ 4 * (k - 1) * Nat.choose B k * n' + (k - 1) ^ 2 * π.exPattern n' := by ring

/-- **The Marcus–Tardos Theorem (2004)**: for every `k ≥ 1`, every permutation
`π : Equiv.Perm (Fin k)`, and every `n : ℕ`, the maximum number of `1`-entries in a
`π`-avoiding `n × n` matrix satisfies `π.exPattern n ≤ 2 * k ^ 4 * Nat.choose (k ^ 2) k * n`. -/
theorem marcus_tardos_bound {k : ℕ} (hk : 1 ≤ k) (π : Equiv.Perm (Fin k)) (n : ℕ) :
    π.exPattern n ≤ 2 * k ^ 4 * Nat.choose (k ^ 2) k * n := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [exPattern_one_perm rfl π n]
    exact Nat.zero_le _
  · set D := 2 * k ^ 4 * Nat.choose (k ^ 2) k
    have hchoose_pos : 1 ≤ Nat.choose (k ^ 2) k :=
      Nat.choose_pos (by nlinarith)
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hsmall : n ≤ k ^ 3
      · classical
        have hle_mul : π.exPattern n ≤ n * n := by
          rw [exPattern]
          exact Finset.sup_le fun M _ ↦ M.countTrue_le_mul
        have hk3_le_D : k ^ 3 ≤ D := by
          dsimp [D]
          have hk4 : k ^ 3 ≤ k ^ 4 := by nlinarith
          nlinarith
        calc π.exPattern n
            ≤ n * n := hle_mul
          _ ≤ k ^ 3 * n := Nat.mul_le_mul_right n hsmall
          _ ≤ D * n := Nat.mul_le_mul_right n hk3_le_D
      · push Not at hsmall
        let B := k ^ 2
        let n' := n / B + 1
        have hk4 : 4 ≤ k ^ 2 := by nlinarith
        have hn'_lt : n' < n := by
          have hdiv : k ^ 2 * (n / k ^ 2) ≤ n := Nat.mul_div_le n (k ^ 2)
          dsimp [n', B] at hsmall ⊢
          nlinarith
        have hrec := exPattern_block_recurrence hk π n
        dsimp only at hrec
        have hih := ih n' hn'_lt
        have hstep : 2 * k ^ 4 * (k - 1) * Nat.choose B k * n' + (k - 1) ^ 2 * π.exPattern n' ≤
            D * (k * (k - 1) * n') := by
          calc 2 * k ^ 4 * (k - 1) * Nat.choose B k * n' + (k - 1) ^ 2 * π.exPattern n'
              ≤ 2 * k ^ 4 * (k - 1) * Nat.choose B k * n' + (k - 1) ^ 2 * (D * n') :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ hih) _
            _ = D * ((k - 1) + (k - 1) ^ 2) * n' := by dsimp [D, B]; ring
            _ = D * (k * (k - 1) * n') := by
                have hkk : (k - 1) + (k - 1) ^ 2 = k * (k - 1) := by
                  zify [show 1 ≤ k by omega]
                  ring
                rw [hkk]; ring
        have hkn'_le_n : k * (k - 1) * n' ≤ n := by
          have hdiv : B * (n / B) ≤ n := Nat.mul_div_le n B
          have hmul_k : k * (k * (k - 1) * n') ≤ k * n := by
            have hid : k * (k * (k - 1) * n') = (k - 1) * (B * (n / B) + B) := by
              dsimp [n', B]; ring
            rw [hid]
            have h1 : (k - 1) * (B * (n / B) + B) ≤ (k - 1) * (n + B) :=
              Nat.mul_le_mul_left _ (by omega)
            have h2 : (k - 1) * (n + B) ≤ k * n := by
              zify [show 1 ≤ k by omega] at hsmall ⊢
              dsimp [B] at hsmall ⊢
              nlinarith
            exact le_trans h1 h2
          exact Nat.le_of_mul_le_mul_left hmul_k (by omega)
        calc π.exPattern n
            ≤ 2 * k ^ 4 * (k - 1) * Nat.choose B k * n' + (k - 1) ^ 2 * π.exPattern n' := hrec
          _ ≤ D * (k * (k - 1) * n') := hstep
          _ ≤ D * n := Nat.mul_le_mul_left D hkn'_le_n

/-! ### The Füredi–Hajnal Limit and Rectangular Pattern Containment -/

/-- The Füredi–Hajnal limit `c(π) = sup_{n ≥ 1} ex(n, π) / n` of a permutation
`π : Equiv.Perm (Fin k)` (defined to be `0` when `k = 0`). -/
noncomputable def furediHajnalLimit {k : ℕ} (π : Equiv.Perm (Fin k)) : ℝ :=
  if 1 ≤ k then
    sSup { x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (π.exPattern n : ℝ) / (n : ℝ) }
  else 0

/-- Definitional expansion of `Equiv.Perm.furediHajnalLimit`. -/
lemma furediHajnalLimit_def {k : ℕ} (π : Equiv.Perm (Fin k)) :
    π.furediHajnalLimit =
      if 1 ≤ k then
        sSup { x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (π.exPattern n : ℝ) / (n : ℝ) }
      else 0 :=
  rfl

private lemma furediHajnalSet_bddAbove {k : ℕ} (hk : 1 ≤ k) (π : Equiv.Perm (Fin k)) :
    BddAbove { x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (π.exPattern n : ℝ) / (n : ℝ) } := by
  refine ⟨(2 * k ^ 4 * Nat.choose (k ^ 2) k : ℝ), ?_⟩
  rintro x ⟨n, hn, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos]
  exact_mod_cast π.marcus_tardos_bound hk n

private lemma furediHajnalSet_nonempty {k : ℕ} (π : Equiv.Perm (Fin k)) :
    { x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (π.exPattern n : ℝ) / (n : ℝ) }.Nonempty :=
  ⟨(π.exPattern 1 : ℝ) / ((1 : ℕ) : ℝ), ⟨1, le_rfl, rfl⟩⟩

/-- For every `k, n : ℕ`, `π.exPattern n ≤ π.furediHajnalLimit * n`. -/
theorem exPattern_le_furediHajnalLimit_mul {k : ℕ} (π : Equiv.Perm (Fin k)) (n : ℕ) :
    (π.exPattern n : ℝ) ≤ π.furediHajnalLimit * (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · classical
      have h0 : π.exPattern n = 0 := by
        apply Nat.le_zero.mp
        rw [exPattern]
        refine Finset.sup_le fun M hM ↦ ?_
        exfalso
        exact (Finset.mem_filter.mp hM).2 (M.containsPermPattern_zero_size π)
      have hlim : π.furediHajnalLimit = 0 := by simp [furediHajnalLimit]
      simp [h0, hlim]
    · have hk1 : 1 ≤ k := hk
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [← div_le_iff₀ hn_pos, furediHajnalLimit, ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h)]
      exact le_csSup (furediHajnalSet_bddAbove hk1 π) ⟨n, hn, rfl⟩

/-- For every permutation `π : Equiv.Perm (Fin k)` of length `k ≥ 2`, `1 ≤ π.furediHajnalLimit`. -/
theorem one_le_furediHajnalLimit {k : ℕ} (hk : 2 ≤ k) (π : Equiv.Perm (Fin k)) :
    1 ≤ π.furediHajnalLimit := by
  have hk1 : 1 ≤ k := by omega
  let M1 : Matrix (Fin 1) (Fin 1) Bool := fun _ _ ↦ true
  have hav : M1.AvoidsPermPattern π := by
    rintro ⟨row, _, _⟩
    have hcard := Fintype.card_le_of_injective row row.injective
    simp only [Fintype.card_fin] at hcard
    omega
  have hex1 : 1 ≤ π.exPattern 1 := by
    have hcnt : M1.countTrue = 1 := by simp [M1, Matrix.countTrue]
    rw [← hcnt]
    exact countTrue_le_exPattern hav
  rw [furediHajnalLimit, ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h)]
  have h1 : (1 : ℝ) ≤ (π.exPattern 1 : ℝ) / ((1 : ℕ) : ℝ) := by
    simp only [Nat.cast_one, div_one]
    exact_mod_cast hex1
  exact le_trans h1 (le_csSup (furediHajnalSet_bddAbove hk1 π) ⟨1, le_rfl, rfl⟩)

/-- Upper bound on the Füredi–Hajnal limit from the Marcus–Tardos theorem:
`π.furediHajnalLimit ≤ 2 * k ^ 4 * Nat.choose (k ^ 2) k` for `k ≥ 1`. -/
theorem furediHajnalLimit_le_marcus_tardos {k : ℕ} (hk : 1 ≤ k) (π : Equiv.Perm (Fin k)) :
    π.furediHajnalLimit ≤ (2 * k ^ 4 * Nat.choose (k ^ 2) k : ℝ) := by
  rw [furediHajnalLimit, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  refine csSup_le (furediHajnalSet_nonempty π) ?_
  rintro x ⟨n, hn, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos]
  exact_mod_cast π.marcus_tardos_bound hk n

end Equiv.Perm

namespace Matrix

/-- **Rectangular pattern forcing**: any `m × n` Boolean matrix with strictly more than
`π.furediHajnalLimit * max m n` `true` entries contains the permutation pattern `π`. -/
theorem containsPermPattern_of_furediHajnalLimit_lt {m n k : ℕ} (_hk : 1 ≤ k)
    (M : Matrix (Fin m) (Fin n) Bool) (π : Equiv.Perm (Fin k))
    (h : π.furediHajnalLimit * (max m n : ℝ) < (M.countTrue : ℝ)) :
    M.ContainsPermPattern π := by
  by_contra hnot
  have hav : M.AvoidsPermPattern π := hnot
  let N := max m n
  let M' : Matrix (Fin N) (Fin N) Bool := padFalse M
  have hav' : M'.AvoidsPermPattern π := padFalse_avoidsPermPattern hav
  have hcnt' : M'.countTrue = M.countTrue :=
    padFalse_countTrue (le_max_left m n) (le_max_right m n) M
  have hle_ex : M.countTrue ≤ π.exPattern N := by
    rw [← hcnt']
    exact π.countTrue_le_exPattern hav'
  have hle_real : (M.countTrue : ℝ) ≤ π.furediHajnalLimit * (N : ℝ) :=
    le_trans (by exact_mod_cast hle_ex) (π.exPattern_le_furediHajnalLimit_mul N)
  rw [Nat.cast_max] at hle_real
  linarith

end Matrix
