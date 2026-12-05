module

public import PaperLib.Algebra.YangBaxter.SetTheoretic

import Mathlib.Tactic.FinCases

/-!
# Multi-Index Matrices and Set-Theoretic $n$-Simplex Equations

Foundational combinatorics of multi-index matrices $MI_n$ and set-theoretic / partial solutions
of the $n$-simplex equation ($n$-SE), together with low-dimensional specializations for
$n = 1, 2, 3, 4$ and equivalence at $n = 2$ with `YangBaxter.IsQYBESolution`.

## Main declarations

- `PaperLib.SimplexEquation.edgeCount`, `PaperLib.SimplexEquation.two_mul_edgeCount`,
  `PaperLib.SimplexEquation.edgeCount_succ`, `PaperLib.SimplexEquation.edgeIndex`,
  `PaperLib.SimplexEquation.edgeIndex_succ`, `PaperLib.SimplexEquation.edgeIndex_lt`,
  `PaperLib.SimplexEquation.edgeIndex_inj`: edge counts $N = \frac{n(n+1)}{2}$ and lexicographic
  edge indexing.
- `PaperLib.SimplexEquation.mi`, `PaperLib.SimplexEquation.mi_eq_edgeIndex_succAbove`,
  `PaperLib.SimplexEquation.mi_symm`, `PaperLib.SimplexEquation.mi_eq_iff`,
  `PaperLib.SimplexEquation.mi_row_injective`, `PaperLib.SimplexEquation.miRowEmb`,
  `PaperLib.SimplexEquation.mi_unique_occurrence`, `PaperLib.SimplexEquation.mi_surjective`,
  `PaperLib.SimplexEquation.mi_succ_top`, `PaperLib.SimplexEquation.mi_succ_left`,
  `PaperLib.SimplexEquation.mi_succ_succ`, `PaperLib.SimplexEquation.miSlot`: multi-index matrix
  $MI_n$, double-occurrence property, inductive block decomposition, and local slot lookup.
- `PaperLib.SimplexEquation.legAction`, `PaperLib.SimplexEquation.forwardPrefix`,
  `PaperLib.SimplexEquation.backwardPrefix`, `PaperLib.SimplexEquation.forwardProduct`,
  `PaperLib.SimplexEquation.backwardProduct`, `PaperLib.SimplexEquation.IsSolution`,
  `PaperLib.SimplexEquation.IsPartialSolution`: leg actions, forward/backward chains,
  set-theoretic $n$-SE, and partial $n$-SE.
- `PaperLib.SimplexEquation.isSolution_one`, `PaperLib.SimplexEquation.isSolution_two_iff`,
  `PaperLib.SimplexEquation.isSolution_two_iff_isQYBESolution`,
  `PaperLib.SimplexEquation.isQYBESolution_iff_isSolution_two`,
  `PaperLib.SimplexEquation.isSolution_three_iff`, `PaperLib.SimplexEquation.isSolution_four_iff`:
  low-dimensional specializations for $n = 1, 2, 3, 4$.

## References

- A. B. Zamolodchikov, *Tetrahedra equations and integrable systems in three-dimensional space*,
  Soviet Physics JETP **52** (1980), 325–336.
- J. M. Maillet and F. W. Nijhoff, *The tetrahedron equation and the four-simplex equation*,
  Physics Letters A **134** (1989), 221–228, DOI:10.1016/0375-9601(89)90400-3.
- J. Hietarinta, *Permutation-type solutions to the Yang–Baxter and other $n$-simplex equations*,
  J. Phys. A **30** (1997), no. 13, 4757–4771, DOI:10.1088/0305-4470/30/13/024.
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics **155**, Springer-Verlag, New York,
  1995, ISBN 0-387-94370-6, DOI:10.1007/978-1-4612-0783-2.
-/

public section

namespace PaperLib.SimplexEquation

/-! ### Section 1: Multi-Index Matrices $MI_n$ -/

/-- Number of edges $N = \binom{n+1}{2} = \frac{n(n+1)}{2}$ of the standard $n$-simplex. -/
abbrev edgeCount (n : ℕ) : ℕ := n * (n + 1) / 2

lemma edgeCount_def (n : ℕ) : edgeCount n = n * (n + 1) / 2 := rfl

@[simp] lemma edgeCount_zero : edgeCount 0 = 0 := rfl

@[simp] lemma edgeCount_one : edgeCount 1 = 1 := rfl

@[simp] lemma edgeCount_two : edgeCount 2 = 3 := rfl

@[simp] lemma edgeCount_three : edgeCount 3 = 6 := rfl

@[simp] lemma edgeCount_four : edgeCount 4 = 10 := rfl

/-- Doubling identity $2 \cdot \mathrm{edgeCount}(n) = n(n + 1)$. -/
theorem two_mul_edgeCount (n : ℕ) : 2 * edgeCount n = n * (n + 1) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  rw [edgeCount, hk, ← two_mul, Nat.mul_div_cancel_left _ (by decide)]

/-- Recurrence $\mathrm{edgeCount}(n + 1) = (n + 1) + \mathrm{edgeCount}(n)$. -/
theorem edgeCount_succ (n : ℕ) : edgeCount (n + 1) = (n + 1) + edgeCount n := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc 2 * edgeCount (n + 1) = (n + 1) * (n + 2) := two_mul_edgeCount (n + 1)
    _ = 2 * (n + 1) + 2 * edgeCount n := by rw [two_mul_edgeCount]; ring
    _ = 2 * ((n + 1) + edgeCount n) := by ring

private lemma le_edgeCount_self (n : ℕ) : n ≤ edgeCount n := by
  have h2 : 2 * n ≤ 2 * edgeCount n := by
    rw [two_mul_edgeCount]
    cases n with
    | zero => simp
    | succ k =>
      have h : 2 * (k + 1) ≤ (k + 1) * (k + 2) := by
        calc 2 * (k + 1) = (k + 1) * 2 := Nat.mul_comm _ _
          _ ≤ (k + 1) * (k + 2) := Nat.mul_le_mul_left (k + 1) (by omega)
      exact h
  omega

instance instNeZeroEdgeCountSucc (n : ℕ) : NeZero (edgeCount (n + 1)) :=
  ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_succ n) (le_edgeCount_self (n + 1)))⟩

/-- Lexicographic edge index $\mathrm{edge}_n(a, b) = an - \frac{a(a+1)}{2} + (b - 1)$. -/
def edgeIndex (n a b : ℕ) : ℕ := a * n - a * (a + 1) / 2 + (b - 1)

lemma edgeIndex_def (n a b : ℕ) : edgeIndex n a b = a * n - a * (a + 1) / 2 + (b - 1) := by rfl

@[simp] lemma edgeIndex_zero (n b : ℕ) : edgeIndex n 0 b = b - 1 := by simp [edgeIndex]

/-- Inductive shift formula $\mathrm{edge}_{n+1}(a + 1, b + 1) = (n + 1) +
\mathrm{edge}_n(a, b)$. -/
theorem edgeIndex_succ {n a b : ℕ} (ha : a ≤ n) (hb : 1 ≤ b) :
    edgeIndex (n + 1) (a + 1) (b + 1) = (n + 1) + edgeIndex n a b := by
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self a
  have ht2 : 2 * t = a * (a + 1) := by rw [two_mul, ← ht]
  have hdiv1 : a * (a + 1) / 2 = t := by rw [← ht2, Nat.mul_div_cancel_left _ (by decide)]
  have hdiv2 : (a + 1) * (a + 2) / 2 = t + a + 1 := by
    rw [show (a + 1) * (a + 2) = 2 * (t + a + 1) by
      calc (a + 1) * (a + 2) = a * (a + 1) + 2 * (a + 1) := by ring
        _ = 2 * t + 2 * (a + 1) := by rw [← ht2]
        _ = 2 * (t + a + 1) := by ring]
    exact Nat.mul_div_cancel_left _ (by decide)
  have hle : t ≤ a * n := by
    rcases Nat.eq_zero_or_pos a with rfl | _
    · simp at ht2; omega
    · have hmul : a * (a + 1) ≤ a * (2 * n) :=
        Nat.mul_le_mul_left a (by omega)
      rw [← ht2] at hmul
      have hmul' : 2 * t ≤ 2 * (a * n) := by
        calc 2 * t ≤ a * (2 * n) := hmul
          _ = 2 * (a * n) := by ring
      omega
  have hprod : (a + 1) * (n + 1) = a * n + n + a + 1 := by ring
  rw [edgeIndex, edgeIndex, hdiv1, hdiv2, hprod]; generalize a * n = m at hle ⊢; omega

/-- Strict upper bound $\mathrm{edge}_n(a, b) < \mathrm{edgeCount}(n)$ for $a < b \le n$. -/
theorem edgeIndex_lt {n a b : ℕ} (hab : a < b) (hbn : b ≤ n) :
    edgeIndex n a b < edgeCount n := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [edgeIndex_zero]; have := le_edgeCount_self (n + 1); omega
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      rw [edgeIndex_succ (by omega) (by omega), edgeCount_succ]
      have := ih (by omega : a' < b') (by omega : b' ≤ n); omega

/-- Injectivity of $\mathrm{edge}_n$ on pairs $(a, b)$ with $a < b \le n$. -/
theorem edgeIndex_inj {n a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ < b₁) (hb₁ : b₁ ≤ n)
    (h₂ : a₂ < b₂) (hb₂ : b₂ ≤ n)
    (heq : edgeIndex n a₁ b₁ = edgeIndex n a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  induction n generalizing a₁ b₁ a₂ b₂ with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos a₁ with rfl | ha₁ <;>
      rcases Nat.eq_zero_or_pos a₂ with rfl | ha₂
    · simp only [edgeIndex_zero] at heq; omega
    · obtain ⟨a₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha₂)
      obtain ⟨b₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b₂ ≠ 0)
      rw [edgeIndex_zero, edgeIndex_succ (by omega) (by omega)] at heq; omega
    · obtain ⟨a₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha₁)
      obtain ⟨b₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b₁ ≠ 0)
      rw [edgeIndex_succ (by omega) (by omega), edgeIndex_zero] at heq; omega
    · obtain ⟨a₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha₁)
      obtain ⟨b₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b₁ ≠ 0)
      obtain ⟨a₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha₂)
      obtain ⟨b₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b₂ ≠ 0)
      rw [edgeIndex_succ (by omega) (by omega), edgeIndex_succ (by omega) (by omega)] at heq
      have := ih (by omega : a₁' < b₁') (by omega : b₁' ≤ n)
        (by omega : a₂' < b₂') (by omega : b₂' ≤ n) (by omega)
      omega

private lemma exists_edgeIndex_eq {n e : ℕ} (he : e < edgeCount n) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧ edgeIndex n a b = e := by
  induction n generalizing e with
  | zero => simp at he
  | succ n ih =>
    rw [edgeCount_succ] at he
    by_cases hlt : e < n + 1
    · exact ⟨0, e + 1, by omega, by omega, by simp [edgeIndex_zero]⟩
    · obtain ⟨a', b', hab, hbn, heq⟩ := ih (by omega : e - (n + 1) < edgeCount n)
      exact ⟨a' + 1, b' + 1, by omega, by omega,
        by rw [edgeIndex_succ (by omega) (by omega), heq]; omega⟩

/-- The $(n + 1) \times n$ multi-index matrix $MI_n$. -/
def mi (n : ℕ) (i : Fin (n + 1)) (j : Fin n) : Fin (edgeCount n) :=
  if h : i.val ≤ j.val then
    ⟨edgeIndex n i.val (j.val + 1), edgeIndex_lt (Nat.lt_succ_of_le h) j.isLt⟩
  else ⟨edgeIndex n j.val i.val, edgeIndex_lt (Nat.lt_of_not_le h) (Nat.lt_succ_iff.mp i.isLt)⟩

lemma mi_def (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    mi n i j = if h : i.val ≤ j.val then
      ⟨edgeIndex n i.val (j.val + 1), edgeIndex_lt (Nat.lt_succ_of_le h) j.isLt⟩
    else ⟨edgeIndex n j.val i.val,
      edgeIndex_lt (Nat.lt_of_not_le h) (Nat.lt_succ_iff.mp i.isLt)⟩ := by rfl

/-- Expression of $MI_n(i, j)$ via `Fin.succAbove`. -/
theorem mi_eq_edgeIndex_succAbove (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    (mi n i j).val =
      edgeIndex n (min i.val (i.succAbove j).val) (max i.val (i.succAbove j).val) := by
  by_cases h : i.val ≤ j.val
  · rw [mi, dite_eq_left h, Fin.succAbove_of_le_castSucc i j h, Fin.val_succ,
      Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
  · rw [mi, dite_eq_right h, Fin.succAbove_of_castSucc_lt i j (Nat.lt_of_not_le h),
      Fin.val_castSucc, Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]

/-- Symmetric edge pairing: for $0 \le i \le j < n$, $MI_n(i, j) = MI_n(j + 1, i)$. -/
theorem mi_symm {n : ℕ} {i j : Fin n} (hij : i ≤ j) : mi n i.castSucc j = mi n j.succ i := by
  ext; have h1 : i.castSucc.val ≤ j.val := hij
  have h2 : ¬ (j.succ.val ≤ i.val) := by simp only [Fin.val_succ]; omega
  rw [mi, dite_eq_left h1, mi, dite_eq_right h2]; rfl

private lemma mi_castSucc_eq_edgeIndex {n : ℕ} {i j : Fin n} (hij : i ≤ j) :
    (mi n i.castSucc j).val = edgeIndex n i.val (j.val + 1) := by
  rw [mi, dite_eq_left (show i.castSucc.val ≤ j.val from hij)]; rfl

/-- Characterization of equal entries in $MI_n$. -/
theorem mi_eq_iff {n : ℕ} {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin n} :
    mi n i₁ j₁ = mi n i₂ j₂ ↔
      (i₁ = i₂ ∧ j₁ = j₂) ∨
        (∃ a b : Fin n, a ≤ b ∧
          ((i₁ = a.castSucc ∧ j₁ = b ∧ i₂ = b.succ ∧ j₂ = a) ∨
           (i₂ = a.castSucc ∧ j₂ = b ∧ i₁ = b.succ ∧ j₁ = a))) := by
  constructor
  · intro heq; have hval := congrArg Fin.val heq
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt; have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    by_cases h1 : i₁.val ≤ j₁.val <;> by_cases h2 : i₂.val ≤ j₂.val
    · rw [mi, dite_eq_left h1, mi, dite_eq_left h2] at hval
      obtain ⟨ha, hb⟩ := edgeIndex_inj (by omega) hj₁ (by omega) hj₂ hval
      exact Or.inl ⟨Fin.ext ha, Fin.ext (by omega)⟩
    · rw [mi, dite_eq_left h1, mi, dite_eq_right h2] at hval
      obtain ⟨ha, hb⟩ := edgeIndex_inj (by omega) hj₁ (by omega) (by omega) hval
      exact Or.inr ⟨⟨i₁.val, by omega⟩, j₁, h1,
        Or.inl ⟨Fin.ext rfl, rfl, Fin.ext hb.symm, Fin.ext ha.symm⟩⟩
    · rw [mi, dite_eq_right h1, mi, dite_eq_left h2] at hval
      obtain ⟨ha, hb⟩ := edgeIndex_inj (by omega) (by omega) (by omega) hj₂ hval
      exact Or.inr ⟨⟨i₂.val, by omega⟩, j₂, h2,
        Or.inr ⟨Fin.ext rfl, rfl, Fin.ext hb, Fin.ext ha⟩⟩
    · rw [mi, dite_eq_right h1, mi, dite_eq_right h2] at hval
      obtain ⟨ha, hb⟩ := edgeIndex_inj (by omega) (by omega) (by omega) (by omega) hval
      exact Or.inl ⟨Fin.ext hb, Fin.ext ha⟩
  · rintro (⟨rfl, rfl⟩ | ⟨a, b, hab, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩)
    · rfl
    · exact mi_symm hab
    · exact (mi_symm hab).symm

/-- Every row $j \mapsto MI_n(i, j)$ of $MI_n$ is injective. -/
theorem mi_row_injective (n : ℕ) (i : Fin (n + 1)) : Function.Injective (mi n i) := by
  intro j₁ j₂ h
  rcases mi_eq_iff.mp h with ⟨_, hj⟩ | ⟨a, b, _, ⟨h1, _, h2, _⟩ | ⟨h2, _, h1, _⟩⟩
  · exact hj
  · have := congrArg Fin.val (h1.symm.trans h2); simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  · have := congrArg Fin.val (h2.symm.trans h1); simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega

/-- Row $i$ of $MI_n$ bundled as an embedding `Fin n ↪ Fin (edgeCount n)`. -/
def miRowEmb (n : ℕ) (i : Fin (n + 1)) : Fin n ↪ Fin (edgeCount n) :=
  ⟨mi n i, mi_row_injective n i⟩

@[simp]
lemma miRowEmb_apply (n : ℕ) (i : Fin (n + 1)) (j : Fin n) : miRowEmb n i j = mi n i j := by rfl

/-- Double-occurrence property of $MI_n$. -/
theorem mi_unique_occurrence (n : ℕ) (e : Fin (edgeCount n)) :
    ∃ i j : Fin n, i ≤ j ∧
      ∀ (i' : Fin (n + 1)) (j' : Fin n),
        mi n i' j' = e ↔ (i' = i.castSucc ∧ j' = j) ∨ (i' = j.succ ∧ j' = i) := by
  obtain ⟨a, b, hab, hbn, heq⟩ := exists_edgeIndex_eq e.isLt
  refine ⟨⟨a, by omega⟩, ⟨b - 1, by omega⟩, by change a ≤ b - 1; omega, fun i' j' ↦ ?_⟩
  have he_eq : e = mi n (⟨a, by omega⟩ : Fin n).castSucc ⟨b - 1, by omega⟩ := by
    ext
    rw [mi_castSucc_eq_edgeIndex (by change a ≤ b - 1; omega),
      show b - 1 + 1 = b by omega, heq]
  rw [he_eq, mi_eq_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨a', b', hab', ⟨_, _, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · have h3' := congrArg Fin.val h3
      have h4' := congrArg Fin.val h4
      have _hab'' : a'.val ≤ b'.val := hab'
      simp only [Fin.val_castSucc, Fin.val_succ] at h3' h4'
      omega
    · have ha' : a' = ⟨a, by omega⟩ := by
        ext; simpa [Fin.val_castSucc] using (congrArg Fin.val h1).symm
      have hb' : b' = ⟨b - 1, by omega⟩ := by
        ext; simpa using (congrArg Fin.val h2).symm
      exact Or.inr ⟨h3.trans (congrArg Fin.succ hb'), h4.trans ha'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨⟨a, by omega⟩, ⟨b - 1, by omega⟩, by change a ≤ b - 1; omega,
        Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Every edge index $e < \mathrm{edgeCount}(n)$ occurs in $MI_n$. -/
theorem mi_surjective (n : ℕ) : Function.Surjective (Function.uncurry (mi n)) := by
  intro e; obtain ⟨i, j, _, h⟩ := mi_unique_occurrence n e
  exact ⟨(i.castSucc, j), (h i.castSucc j).mpr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Top row of $MI_{n+1}$: $MI_{n+1}(0, j) = j$. -/
theorem mi_succ_top (n : ℕ) (j : Fin (n + 1)) :
    mi (n + 1) 0 j = (Fin.castAdd (edgeCount n) j).cast (edgeCount_succ n).symm := by
  ext; rw [mi]; split_ifs with h <;> [simp [edgeIndex_zero]; simp at h]

@[simp] theorem val_mi_succ_top (n : ℕ) (j : Fin (n + 1)) : (mi (n + 1) 0 j).val = j.val := by
  rw [mi_succ_top]; simp

/-- Left column of $MI_{n+1}$ below row $0$: $MI_{n+1}(i + 1, 0) = i$. -/
theorem mi_succ_left (n : ℕ) (i : Fin (n + 1)) :
    mi (n + 1) i.succ 0 = (Fin.castAdd (edgeCount n) i).cast (edgeCount_succ n).symm := by
  ext; rw [mi, dite_eq_right (by simp)]; simp [edgeIndex_zero]

@[simp] theorem val_mi_succ_left (n : ℕ) (i : Fin (n + 1)) : (mi (n + 1) i.succ 0).val = i.val := by
  rw [mi_succ_left]; simp

/-- Lower-right $(n + 1) \times n$ block of $MI_{n+1}$: $MI_{n+1}(i + 1, j + 1) = (n + 1) +
MI_n(i, j)$. -/
theorem mi_succ_succ (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    mi (n + 1) i.succ j.succ = (Fin.natAdd (n + 1) (mi n i j)).cast (edgeCount_succ n).symm := by
  ext; simp only [Fin.val_cast, Fin.val_natAdd]
  by_cases h : i.val ≤ j.val
  · have hs : (i.succ : Fin (n + 2)).val ≤ (j.succ : Fin (n + 1)).val := by
      simp only [Fin.val_succ]; omega
    rw [mi, dite_eq_left hs, mi, dite_eq_left h]
    exact edgeIndex_succ (Nat.lt_succ_iff.mp i.isLt) (Nat.succ_le_of_lt (Nat.succ_pos j.val))
  · have hs : ¬ ((i.succ : Fin (n + 2)).val ≤ (j.succ : Fin (n + 1)).val) := by
      simp only [Fin.val_succ]; omega
    rw [mi, dite_eq_right hs, mi, dite_eq_right h]
    exact edgeIndex_succ (le_of_lt j.isLt) (by omega)

@[simp] theorem val_mi_succ_succ (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    (mi (n + 1) i.succ j.succ).val = (n + 1) + (mi n i j).val := by
  rw [mi_succ_succ]; simp

/-- Computable local slot lookup: returns `some j` when `mi n i j = e`, and `none` otherwise. -/
def miSlot (n : ℕ) (i : Fin (n + 1)) (e : Fin (edgeCount n)) : Option (Fin n) :=
  (List.finRange n).find? (fun j ↦ decide (mi n i j = e))

lemma miSlot_def (n : ℕ) (i : Fin (n + 1)) (e : Fin (edgeCount n)) :
    miSlot n i e = (List.finRange n).find? (fun j ↦ decide (mi n i j = e)) := by rfl

theorem miSlot_eq_some_iff (n : ℕ) (i : Fin (n + 1)) (e : Fin (edgeCount n)) (j : Fin n) :
    miSlot n i e = some j ↔ mi n i j = e := by
  rw [miSlot_def, List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hdec, _⟩; exact of_decide_eq_true hdec
  · intro heq; obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem (List.mem_finRange j)
    refine ⟨decide_eq_true heq, l₁, l₂, hsplit, fun k hk ↦ ?_⟩
    by_contra hcon
    have hkj : k = j := mi_row_injective n i ((by simpa using hcon : mi n i k = e).trans heq.symm)
    subst hkj; have hnd := List.nodup_finRange n; rw [hsplit, List.nodup_append] at hnd
    exact hnd.2.2 k hk k List.mem_cons_self rfl

@[simp] theorem miSlot_mi (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    miSlot n i (mi n i j) = some j := (miSlot_eq_some_iff n i (mi n i j) j).mpr rfl

theorem miSlot_eq_none_iff (n : ℕ) (i : Fin (n + 1)) (e : Fin (edgeCount n)) :
    miSlot n i e = none ↔ ∀ j : Fin n, mi n i j ≠ e := by
  rw [miSlot_def, List.find?_eq_none]; simp [List.mem_finRange]

/-! ### Section 2: Set-Theoretic and Partial $n$-Simplex Equations -/

section SetTheoretic

variable {X : Type*}

/-- Action $R_{\overline{i}} : X^N \to X^N$ of $R : X^n \to X^n$ on edges incident to $i$. -/
def legAction (n : ℕ) (R : (Fin n → X) → (Fin n → X)) (i : Fin (n + 1))
    (x : Fin (edgeCount n) → X) (e : Fin (edgeCount n)) : X :=
  match miSlot n i e with | some j => R (fun k ↦ x (mi n i k)) j | none => x e

lemma legAction_def (n : ℕ) (R : (Fin n → X) → (Fin n → X)) (i : Fin (n + 1))
    (x : Fin (edgeCount n) → X) (e : Fin (edgeCount n)) :
    legAction n R i x e =
      match miSlot n i e with | some j => R (fun k ↦ x (mi n i k)) j | none => x e := by rfl

@[simp, grind =]
lemma legAction_mi (n : ℕ) (R : (Fin n → X) → (Fin n → X)) (i : Fin (n + 1))
    (x : Fin (edgeCount n) → X) (j : Fin n) :
    legAction n R i x (mi n i j) = R (fun k ↦ x (mi n i k)) j := by simp [legAction_def]

@[simp]
lemma legAction_of_ne (n : ℕ) (R : (Fin n → X) → (Fin n → X)) (i : Fin (n + 1))
    (x : Fin (edgeCount n) → X) (e : Fin (edgeCount n))
    (he : ∀ j : Fin n, mi n i j ≠ e) : legAction n R i x e = x e := by
  rw [legAction_def, (miSlot_eq_none_iff n i e).mpr he]

@[simp]
theorem legAction_id (n : ℕ) (i : Fin (n + 1)) :
    legAction n (id : (Fin n → X) → (Fin n → X)) i = id := by
  ext x e; rw [legAction_def]
  cases h : miSlot n i e with | none => rfl | some j => simp [(miSlot_eq_some_iff n i e j).mp h]

theorem legAction_comp (n : ℕ) (R S : (Fin n → X) → (Fin n → X)) (i : Fin (n + 1)) :
    legAction n (R ∘ S) i = legAction n R i ∘ legAction n S i := by
  ext x e; simp only [Function.comp_apply]; rw [legAction_def, legAction_def]
  cases h : miSlot n i e with | none => simp [legAction_def, h] | some j => simp

/-- Prefix of the forward chain $R_{\overline{n}}, \dots, R_{\overline{0}}$ after $k$ steps. -/
def forwardPrefix (n : ℕ) (R : (Fin n → X) → (Fin n → X)) :
    ℕ → (Fin (edgeCount n) → X) → (Fin (edgeCount n) → X)
  | 0 => id
  | k + 1 =>
    if h : k < n + 1 then legAction n R ⟨n - k, by omega⟩ ∘ forwardPrefix n R k
    else forwardPrefix n R k

/-- Prefix of the backward chain $R_{\overline{0}}, \dots, R_{\overline{n}}$ after $k$ steps. -/
def backwardPrefix (n : ℕ) (R : (Fin n → X) → (Fin n → X)) :
    ℕ → (Fin (edgeCount n) → X) → (Fin (edgeCount n) → X)
  | 0 => id
  | k + 1 =>
    if h : k < n + 1 then legAction n R ⟨k, h⟩ ∘ backwardPrefix n R k else backwardPrefix n R k

/-- Forward composite $R_{\overline{0}} \circ \cdots \circ R_{\overline{n}}$. -/
def forwardProduct (n : ℕ) (R : (Fin n → X) → (Fin n → X))
    (x : Fin (edgeCount n) → X) : Fin (edgeCount n) → X :=
  Fin.foldr (n + 1) (fun i x ↦ legAction n R i x) x

/-- Backward composite $R_{\overline{n}} \circ \cdots \circ R_{\overline{0}}$. -/
def backwardProduct (n : ℕ) (R : (Fin n → X) → (Fin n → X))
    (x : Fin (edgeCount n) → X) : Fin (edgeCount n) → X :=
  Fin.foldl (n + 1) (fun x i ↦ legAction n R i x) x

@[simp] lemma forwardPrefix_zero (n : ℕ) (R : (Fin n → X) → (Fin n → X)) :
    forwardPrefix n R 0 = id := by rfl

lemma forwardPrefix_succ {n k : ℕ} (R : (Fin n → X) → (Fin n → X)) (hk : k < n + 1) :
    forwardPrefix n R (k + 1) = legAction n R ⟨n - k, by omega⟩ ∘ forwardPrefix n R k :=
  dite_eq_left hk

lemma forwardPrefix_succ_rev {n : ℕ} (R : (Fin n → X) → (Fin n → X)) (k : Fin (n + 1)) :
    forwardPrefix n R (k.val + 1) = legAction n R (Fin.rev k) ∘ forwardPrefix n R k.val := by
  rw [forwardPrefix_succ R k.isLt]; congr 2; ext; simp [Fin.val_rev]

lemma forwardPrefix_eq_of_le {n k : ℕ} (R : (Fin n → X) → (Fin n → X)) (hk : n + 1 ≤ k) :
    forwardPrefix n R k = forwardPrefix n R (n + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with heq | _
    · obtain rfl : k = n := by omega
      rfl
    · exact (dite_eq_right (by omega : ¬ (k < n + 1))).trans (ih (by omega))

@[simp] lemma backwardPrefix_zero (n : ℕ) (R : (Fin n → X) → (Fin n → X)) :
    backwardPrefix n R 0 = id := by rfl

lemma backwardPrefix_succ {n k : ℕ} (R : (Fin n → X) → (Fin n → X)) (hk : k < n + 1) :
    backwardPrefix n R (k + 1) = legAction n R ⟨k, hk⟩ ∘ backwardPrefix n R k :=
  dite_eq_left hk

lemma backwardPrefix_succ_fin {n : ℕ} (R : (Fin n → X) → (Fin n → X)) (k : Fin (n + 1)) :
    backwardPrefix n R (k.val + 1) = legAction n R k ∘ backwardPrefix n R k.val :=
  dite_eq_left k.isLt

lemma backwardPrefix_eq_of_le {n k : ℕ} (R : (Fin n → X) → (Fin n → X)) (hk : n + 1 ≤ k) :
    backwardPrefix n R k = backwardPrefix n R (n + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with heq | _
    · obtain rfl : k = n := by omega
      rfl
    · exact (dite_eq_right (by omega : ¬ (k < n + 1))).trans (ih (by omega))

private def foldrPrefix {α : Type*} (m : ℕ) (f : Fin m → α → α) : ℕ → α → α
  | 0 => id
  | k + 1 => if h : k < m then f ⟨m - 1 - k, by omega⟩ ∘ foldrPrefix m f k else foldrPrefix m f k

private lemma foldrPrefix_eq_foldr {α : Type*} (m : ℕ) (f : Fin m → α → α) (x : α) :
    foldrPrefix m f m x = Fin.foldr m f x := by
  have hsub : ∀ (m : ℕ) (f : Fin (m + 1) → α → α) (k : ℕ), k ≤ m →
      foldrPrefix (m + 1) f k = foldrPrefix m (fun i y ↦ f i.succ y) k := by
    intro m f k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [foldrPrefix, foldrPrefix]; split_ifs <;> try omega
      rw [ih (by omega)]; congr 1; ext y; congr 1; ext; simp only [Fin.val_succ]; omega
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [foldrPrefix]; split_ifs <;> try omega
    rw [Function.comp_apply, hsub m f m le_rfl, ih (fun i y ↦ f i.succ y) x, Fin.foldr_succ]
    congr 1; ext; simp

@[simp]
theorem forwardPrefix_self (n : ℕ) (R : (Fin n → X) → (Fin n → X)) :
    forwardPrefix n R (n + 1) = forwardProduct n R := by
  funext x
  have h : ∀ k ≤ n + 1, forwardPrefix n R k x =
      foldrPrefix (n + 1) (fun i y ↦ legAction n R i y) k x := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [forwardPrefix, foldrPrefix]
      simp only [show k < n + 1 by omega, ↓reduceDIte, Function.comp_apply, ih (by omega)]
      congr 2
  exact (h (n + 1) le_rfl).trans (foldrPrefix_eq_foldr (n + 1) (fun i y ↦ legAction n R i y) x)

private def foldlPrefix {α : Type*} (m : ℕ) (g : α → Fin m → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => if h : k < m then g (foldlPrefix m g k x) ⟨k, h⟩ else foldlPrefix m g k x

private lemma foldlPrefix_eq_foldl {α : Type*} (m : ℕ) (g : α → Fin m → α) (x : α) :
    foldlPrefix m g m x = Fin.foldl m g x := by
  have hsub : ∀ (m : ℕ) (g : α → Fin (m + 1) → α) (k : ℕ), k ≤ m → ∀ y,
      foldlPrefix (m + 1) g (k + 1) y = foldlPrefix m (fun z i ↦ g z i.succ) k (g y 0) := by
    intro m g k hk; induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      have h1 : foldlPrefix (m + 1) g (k + 2) y =
          g (foldlPrefix (m + 1) g (k + 1) y) ⟨k + 1, by omega⟩ := by
        rw [foldlPrefix]; split_ifs <;> [rfl; omega]
      have h2 : foldlPrefix m (fun z i ↦ g z i.succ) (k + 1) (g y 0) =
          g (foldlPrefix m (fun z i ↦ g z i.succ) k (g y 0)) ⟨k + 1, by omega⟩ := by
        rw [foldlPrefix]; split_ifs <;> [rfl; omega]
      rw [h1, ih (by omega) y, h2]
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [hsub m g m le_rfl x, ih (fun y i ↦ g y i.succ) (g x 0), Fin.foldl_succ]

@[simp]
theorem backwardPrefix_self (n : ℕ) (R : (Fin n → X) → (Fin n → X)) :
    backwardPrefix n R (n + 1) = backwardProduct n R := by
  funext x
  have h : ∀ k ≤ n + 1, backwardPrefix n R k x =
      foldlPrefix (n + 1) (fun y i ↦ legAction n R i y) k x := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [backwardPrefix, foldlPrefix]
      simp only [show k < n + 1 by omega, ↓reduceDIte, Function.comp_apply, ih (by omega)]
  exact (h (n + 1) le_rfl).trans (foldlPrefix_eq_foldl (n + 1) (fun y i ↦ legAction n R i y) x)

@[simp]
theorem forwardProduct_id (n : ℕ) :
    forwardProduct n (id : (Fin n → X) → (Fin n → X)) = id := by
  rw [← forwardPrefix_self]
  have h : ∀ k ≤ n + 1, forwardPrefix n (id : (Fin n → X) → (Fin n → X)) k = id := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih => rw [forwardPrefix_succ _ hk, ih (by omega), legAction_id, Function.id_comp]
  exact h (n + 1) le_rfl

@[simp]
theorem backwardProduct_id (n : ℕ) :
    backwardProduct n (id : (Fin n → X) → (Fin n → X)) = id := by
  rw [← backwardPrefix_self]
  have h : ∀ k ≤ n + 1, backwardPrefix n (id : (Fin n → X) → (Fin n → X)) k = id := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih => rw [backwardPrefix_succ _ hk, ih (by omega), legAction_id, Function.id_comp]
  exact h (n + 1) le_rfl

/-- Set-theoretic solution of the quantum $n$-simplex equation ($n$-SE). -/
def IsSolution (n : ℕ) (R : (Fin n → X) → (Fin n → X)) : Prop :=
  forwardProduct n R = backwardProduct n R

lemma isSolution_def (n : ℕ) (R : (Fin n → X) → (Fin n → X)) :
    IsSolution n R = (forwardProduct n R = backwardProduct n R) := by rfl

@[simp, grind =]
lemma isSolution_iff (n : ℕ) (R : (Fin n → X) → (Fin n → X)) :
    IsSolution n R ↔ forwardProduct n R = backwardProduct n R := Iff.rfl

theorem isSolution_iff_forall (n : ℕ) (R : (Fin n → X) → (Fin n → X)) :
    IsSolution n R ↔ ∀ x : Fin (edgeCount n) → X, forwardProduct n R x = backwardProduct n R x :=
  funext_iff

theorem isSolution_id (n : ℕ) : IsSolution n (id : (Fin n → X) → (Fin n → X)) := by
  simp [IsSolution]

private lemma legAction_eq_of_eval {n : ℕ} (R : (Fin n → X) → (Fin n → X))
    (i : Fin (n + 1)) (x : Fin (edgeCount n) → X) (u : Fin n → X)
    (hu : (fun k ↦ x (mi n i k)) = u) (f : Fin (edgeCount n) → X)
    (res : Fin (edgeCount n) → Option (Fin n)) (hres : ∀ e, miSlot n i e = res e)
    (hf : ∀ e, (match res e with | some j => R u j | none => x e) = f e) :
    legAction n R i x = f := funext fun e ↦ by rw [legAction_def, hu, hres e]; exact hf e

/-- Every unary map $R : X^1 \to X^1$ satisfies the $1$-SE. -/
theorem isSolution_one (R : (Fin 1 → X) → (Fin 1 → X)) : IsSolution 1 R := by
  have h0 : ∀ x : Fin 1 → X, legAction 1 R 0 x = ![R ![x 0] 0] := fun x ↦
    legAction_eq_of_eval R 0 x ![x 0] (by ext k; fin_cases k; rfl) _ ![some 0]
      (fun e ↦ by fin_cases e; rfl) (fun e ↦ by fin_cases e; simp)
  have h1 : ∀ x : Fin 1 → X, legAction 1 R 1 x = ![R ![x 0] 0] := fun x ↦
    legAction_eq_of_eval R 1 x ![x 0] (by ext k; fin_cases k; rfl) _ ![some 0]
      (fun e ↦ by fin_cases e; rfl) (fun e ↦ by fin_cases e; simp)
  rw [isSolution_iff, ← forwardPrefix_self, ← backwardPrefix_self,
    forwardPrefix_succ _ (by decide), forwardPrefix_succ _ (by decide), forwardPrefix_zero,
    backwardPrefix_succ _ (by decide), backwardPrefix_succ _ (by decide), backwardPrefix_zero]
  ext x e; simp [Function.comp_apply, h0, h1]

/-- A binary map $R : X^2 \to X^2$ satisfies the $2$-SE if and only if it satisfies the
quantum Yang--Baxter equation on $X^3$. -/
theorem isSolution_two_iff (R : (Fin 2 → X) → (Fin 2 → X)) :
    IsSolution 2 R ↔
      (fun x : Fin 3 → X ↦ ![R ![x 0, x 1] 0, R ![x 0, x 1] 1, x 2]) ∘
      (fun x : Fin 3 → X ↦ ![R ![x 0, x 2] 0, x 1, R ![x 0, x 2] 1]) ∘
      (fun x : Fin 3 → X ↦ ![x 0, R ![x 1, x 2] 0, R ![x 1, x 2] 1]) =
      (fun x : Fin 3 → X ↦ ![x 0, R ![x 1, x 2] 0, R ![x 1, x 2] 1]) ∘
      (fun x : Fin 3 → X ↦ ![R ![x 0, x 2] 0, x 1, R ![x 0, x 2] 1]) ∘
      (fun x : Fin 3 → X ↦ ![R ![x 0, x 1] 0, R ![x 0, x 1] 1, x 2]) := by
  have h0 : ∀ x : Fin 3 → X, legAction 2 R 0 x = ![R ![x 0, x 1] 0, R ![x 0, x 1] 1, x 2] :=
    fun x ↦ legAction_eq_of_eval R 0 x ![x 0, x 1] (by ext k; fin_cases k <;> rfl) _
      ![some 0, some 1, none] (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> simp)
  have h1 : ∀ x : Fin 3 → X, legAction 2 R 1 x = ![R ![x 0, x 2] 0, x 1, R ![x 0, x 2] 1] :=
    fun x ↦ legAction_eq_of_eval R 1 x ![x 0, x 2] (by ext k; fin_cases k <;> rfl) _
      ![some 0, none, some 1] (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> simp)
  have h2 : ∀ x : Fin 3 → X, legAction 2 R 2 x = ![x 0, R ![x 1, x 2] 0, R ![x 1, x 2] 1] :=
    fun x ↦ legAction_eq_of_eval R 2 x ![x 1, x 2] (by ext k; fin_cases k <;> rfl) _
      ![none, some 0, some 1] (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> simp)
  have hL : forwardProduct 2 R =
      (fun x : Fin 3 → X ↦ ![R ![x 0, x 1] 0, R ![x 0, x 1] 1, x 2]) ∘
      (fun x : Fin 3 → X ↦ ![R ![x 0, x 2] 0, x 1, R ![x 0, x 2] 1]) ∘
      (fun x : Fin 3 → X ↦ ![x 0, R ![x 1, x 2] 0, R ![x 1, x 2] 1]) := by
    rw [← forwardPrefix_self, forwardPrefix_succ _ (by decide), forwardPrefix_succ _ (by decide),
      forwardPrefix_succ _ (by decide), forwardPrefix_zero]
    ext x e; simp [Function.comp_apply, h0, h1, h2]
  have hR : backwardProduct 2 R =
      (fun x : Fin 3 → X ↦ ![x 0, R ![x 1, x 2] 0, R ![x 1, x 2] 1]) ∘
      (fun x : Fin 3 → X ↦ ![R ![x 0, x 2] 0, x 1, R ![x 0, x 2] 1]) ∘
      (fun x : Fin 3 → X ↦ ![R ![x 0, x 1] 0, R ![x 0, x 1] 1, x 2]) := by
    rw [← backwardPrefix_self, backwardPrefix_succ _ (by decide),
      backwardPrefix_succ _ (by decide), backwardPrefix_succ _ (by decide), backwardPrefix_zero]
    ext x e; simp [Function.comp_apply, h0, h1, h2]
  rw [isSolution_iff, hL, hR]

/-- Equivalence between `PaperLib.SimplexEquation.IsSolution 2` and `YangBaxter.IsQYBESolution`. -/
theorem isSolution_two_iff_isQYBESolution (R : (Fin 2 → X) → (Fin 2 → X)) :
    IsSolution 2 R ↔
      YangBaxter.IsQYBESolution (fun p : X × X ↦ (R ![p.1, p.2] 0, R ![p.1, p.2] 1)) := by
  rw [isSolution_two_iff, YangBaxter.isQYBESolution_iff_forall]
  constructor
  · intro h a b c; have hx := congr_fun h ![a, b, c]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hx
    have h0 := congr_fun hx 0; have h1 := congr_fun hx 1; have h2 := congr_fun hx 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply]
    exact Prod.ext h0 (Prod.ext h1 h2)
  · intro h; ext x e; have habc := h (x 0) (x 1) (x 2)
    simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply,
      Prod.mk.injEq] at habc
    fin_cases e <;> [exact habc.1; exact habc.2.1; exact habc.2.2]

/-- Equivalence between `YangBaxter.IsQYBESolution` and `PaperLib.SimplexEquation.IsSolution 2`. -/
theorem isQYBESolution_iff_isSolution_two (r : X × X → X × X) :
    YangBaxter.IsQYBESolution r ↔
      IsSolution 2 (fun x : Fin 2 → X ↦ ![(r (x 0, x 1)).1, (r (x 0, x 1)).2]) := by
  rw [isSolution_two_iff_isQYBESolution]
  have hr : (fun p : X × X ↦ ((r (p.1, p.2)).1, (r (p.1, p.2)).2)) = r := by ext ⟨a, b⟩ <;> rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hr]

/-- A ternary map $R : X^3 \to X^3$ satisfies the $3$-SE if and only if it satisfies the
Zamolodchikov tetrahedron equation on $X^6$. -/
theorem isSolution_three_iff (R : (Fin 3 → X) → (Fin 3 → X)) :
    IsSolution 3 R ↔
      (fun x : Fin 6 → X ↦
        ![R ![x 0, x 1, x 2] 0, R ![x 0, x 1, x 2] 1, R ![x 0, x 1, x 2] 2, x 3, x 4, x 5]) ∘
      (fun x : Fin 6 → X ↦
        ![R ![x 0, x 3, x 4] 0, x 1, x 2, R ![x 0, x 3, x 4] 1, R ![x 0, x 3, x 4] 2, x 5]) ∘
      (fun x : Fin 6 → X ↦
        ![x 0, R ![x 1, x 3, x 5] 0, x 2, R ![x 1, x 3, x 5] 1, x 4, R ![x 1, x 3, x 5] 2]) ∘
      (fun x : Fin 6 → X ↦
        ![x 0, x 1, R ![x 2, x 4, x 5] 0, x 3, R ![x 2, x 4, x 5] 1, R ![x 2, x 4, x 5] 2]) =
      (fun x : Fin 6 → X ↦
        ![x 0, x 1, R ![x 2, x 4, x 5] 0, x 3, R ![x 2, x 4, x 5] 1, R ![x 2, x 4, x 5] 2]) ∘
      (fun x : Fin 6 → X ↦
        ![x 0, R ![x 1, x 3, x 5] 0, x 2, R ![x 1, x 3, x 5] 1, x 4, R ![x 1, x 3, x 5] 2]) ∘
      (fun x : Fin 6 → X ↦
        ![R ![x 0, x 3, x 4] 0, x 1, x 2, R ![x 0, x 3, x 4] 1, R ![x 0, x 3, x 4] 2, x 5]) ∘
      (fun x : Fin 6 → X ↦
        ![R ![x 0, x 1, x 2] 0, R ![x 0, x 1, x 2] 1, R ![x 0, x 1, x 2] 2, x 3, x 4, x 5]) := by
  have h0 : ∀ x : Fin 6 → X, legAction 3 R 0 x =
      ![R ![x 0, x 1, x 2] 0, R ![x 0, x 1, x 2] 1, R ![x 0, x 1, x 2] 2, x 3, x 4, x 5] :=
    fun x ↦ legAction_eq_of_eval R 0 x ![x 0, x 1, x 2] (by ext k; fin_cases k <;> rfl) _
      ![some 0, some 1, some 2, none, none, none]
      (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> simp)
  have h1 : ∀ x : Fin 6 → X, legAction 3 R 1 x =
      ![R ![x 0, x 3, x 4] 0, x 1, x 2, R ![x 0, x 3, x 4] 1, R ![x 0, x 3, x 4] 2, x 5] :=
    fun x ↦ legAction_eq_of_eval R 1 x ![x 0, x 3, x 4] (by ext k; fin_cases k <;> rfl) _
      ![some 0, none, none, some 1, some 2, none]
      (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> simp)
  have h2 : ∀ x : Fin 6 → X, legAction 3 R 2 x =
      ![x 0, R ![x 1, x 3, x 5] 0, x 2, R ![x 1, x 3, x 5] 1, x 4, R ![x 1, x 3, x 5] 2] :=
    fun x ↦ legAction_eq_of_eval R 2 x ![x 1, x 3, x 5] (by ext k; fin_cases k <;> rfl) _
      ![none, some 0, none, some 1, none, some 2]
      (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> simp)
  have h3 : ∀ x : Fin 6 → X, legAction 3 R 3 x =
      ![x 0, x 1, R ![x 2, x 4, x 5] 0, x 3, R ![x 2, x 4, x 5] 1, R ![x 2, x 4, x 5] 2] :=
    fun x ↦ legAction_eq_of_eval R 3 x ![x 2, x 4, x 5] (by ext k; fin_cases k <;> rfl) _
      ![none, none, some 0, none, some 1, some 2]
      (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> simp)
  have hL : forwardProduct 3 R =
      (fun x : Fin 6 → X ↦
        ![R ![x 0, x 1, x 2] 0, R ![x 0, x 1, x 2] 1, R ![x 0, x 1, x 2] 2, x 3, x 4, x 5]) ∘
      (fun x : Fin 6 → X ↦
        ![R ![x 0, x 3, x 4] 0, x 1, x 2, R ![x 0, x 3, x 4] 1, R ![x 0, x 3, x 4] 2, x 5]) ∘
      (fun x : Fin 6 → X ↦
        ![x 0, R ![x 1, x 3, x 5] 0, x 2, R ![x 1, x 3, x 5] 1, x 4, R ![x 1, x 3, x 5] 2]) ∘
      (fun x : Fin 6 → X ↦
        ![x 0, x 1, R ![x 2, x 4, x 5] 0, x 3, R ![x 2, x 4, x 5] 1, R ![x 2, x 4, x 5] 2]) := by
    rw [← forwardPrefix_self, forwardPrefix_succ _ (by decide), forwardPrefix_succ _ (by decide),
      forwardPrefix_succ _ (by decide), forwardPrefix_succ _ (by decide), forwardPrefix_zero]
    ext x e; simp [Function.comp_apply, h0, h1, h2, h3]
  have hR : backwardProduct 3 R =
      (fun x : Fin 6 → X ↦
        ![x 0, x 1, R ![x 2, x 4, x 5] 0, x 3, R ![x 2, x 4, x 5] 1, R ![x 2, x 4, x 5] 2]) ∘
      (fun x : Fin 6 → X ↦
        ![x 0, R ![x 1, x 3, x 5] 0, x 2, R ![x 1, x 3, x 5] 1, x 4, R ![x 1, x 3, x 5] 2]) ∘
      (fun x : Fin 6 → X ↦
        ![R ![x 0, x 3, x 4] 0, x 1, x 2, R ![x 0, x 3, x 4] 1, R ![x 0, x 3, x 4] 2, x 5]) ∘
      (fun x : Fin 6 → X ↦
        ![R ![x 0, x 1, x 2] 0, R ![x 0, x 1, x 2] 1, R ![x 0, x 1, x 2] 2, x 3, x 4, x 5]) := by
    rw [← backwardPrefix_self, backwardPrefix_succ _ (by decide),
      backwardPrefix_succ _ (by decide), backwardPrefix_succ _ (by decide),
      backwardPrefix_succ _ (by decide), backwardPrefix_zero]
    ext x e; simp [Function.comp_apply, h0, h1, h2, h3]
  rw [isSolution_iff, hL, hR]

/-- A $4$-ary map $R : X^4 \to X^4$ satisfies the $4$-SE if and only if
$R_{0123} \circ R_{0456} \circ R_{1478} \circ R_{2579} \circ R_{3689} =
R_{3689} \circ R_{2579} \circ R_{1478} \circ R_{0456} \circ R_{0123}$ on $X^{10}$. -/
theorem isSolution_four_iff (R : (Fin 4 → X) → (Fin 4 → X)) :
    IsSolution 4 R ↔
      (fun x : Fin 10 → X ↦
        ![R ![x 0, x 1, x 2, x 3] 0, R ![x 0, x 1, x 2, x 3] 1, R ![x 0, x 1, x 2, x 3] 2,
          R ![x 0, x 1, x 2, x 3] 3, x 4, x 5, x 6, x 7, x 8, x 9]) ∘
      (fun x : Fin 10 → X ↦
        ![R ![x 0, x 4, x 5, x 6] 0, x 1, x 2, x 3, R ![x 0, x 4, x 5, x 6] 1,
          R ![x 0, x 4, x 5, x 6] 2, R ![x 0, x 4, x 5, x 6] 3, x 7, x 8, x 9]) ∘
      (fun x : Fin 10 → X ↦
        ![x 0, R ![x 1, x 4, x 7, x 8] 0, x 2, x 3, R ![x 1, x 4, x 7, x 8] 1, x 5, x 6,
          R ![x 1, x 4, x 7, x 8] 2, R ![x 1, x 4, x 7, x 8] 3, x 9]) ∘
      (fun x : Fin 10 → X ↦
        ![x 0, x 1, R ![x 2, x 5, x 7, x 9] 0, x 3, x 4, R ![x 2, x 5, x 7, x 9] 1, x 6,
          R ![x 2, x 5, x 7, x 9] 2, x 8, R ![x 2, x 5, x 7, x 9] 3]) ∘
      (fun x : Fin 10 → X ↦
        ![x 0, x 1, x 2, R ![x 3, x 6, x 8, x 9] 0, x 4, x 5, R ![x 3, x 6, x 8, x 9] 1,
          x 7, R ![x 3, x 6, x 8, x 9] 2, R ![x 3, x 6, x 8, x 9] 3]) =
      (fun x : Fin 10 → X ↦
        ![x 0, x 1, x 2, R ![x 3, x 6, x 8, x 9] 0, x 4, x 5, R ![x 3, x 6, x 8, x 9] 1,
          x 7, R ![x 3, x 6, x 8, x 9] 2, R ![x 3, x 6, x 8, x 9] 3]) ∘
      (fun x : Fin 10 → X ↦
        ![x 0, x 1, R ![x 2, x 5, x 7, x 9] 0, x 3, x 4, R ![x 2, x 5, x 7, x 9] 1, x 6,
          R ![x 2, x 5, x 7, x 9] 2, x 8, R ![x 2, x 5, x 7, x 9] 3]) ∘
      (fun x : Fin 10 → X ↦
        ![x 0, R ![x 1, x 4, x 7, x 8] 0, x 2, x 3, R ![x 1, x 4, x 7, x 8] 1, x 5, x 6,
          R ![x 1, x 4, x 7, x 8] 2, R ![x 1, x 4, x 7, x 8] 3, x 9]) ∘
      (fun x : Fin 10 → X ↦
        ![R ![x 0, x 4, x 5, x 6] 0, x 1, x 2, x 3, R ![x 0, x 4, x 5, x 6] 1,
          R ![x 0, x 4, x 5, x 6] 2, R ![x 0, x 4, x 5, x 6] 3, x 7, x 8, x 9]) ∘
      (fun x : Fin 10 → X ↦
        ![R ![x 0, x 1, x 2, x 3] 0, R ![x 0, x 1, x 2, x 3] 1, R ![x 0, x 1, x 2, x 3] 2,
          R ![x 0, x 1, x 2, x 3] 3, x 4, x 5, x 6, x 7, x 8, x 9]) := by
  have h0 : ∀ x : Fin 10 → X, legAction 4 R 0 x =
      ![R ![x 0, x 1, x 2, x 3] 0, R ![x 0, x 1, x 2, x 3] 1, R ![x 0, x 1, x 2, x 3] 2,
        R ![x 0, x 1, x 2, x 3] 3, x 4, x 5, x 6, x 7, x 8, x 9] :=
    fun x ↦ legAction_eq_of_eval R 0 x ![x 0, x 1, x 2, x 3] (by ext k; fin_cases k <;> rfl) _
      ![some 0, some 1, some 2, some 3, none, none, none, none, none, none]
      (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> simp)
  have h1 : ∀ x : Fin 10 → X, legAction 4 R 1 x =
      ![R ![x 0, x 4, x 5, x 6] 0, x 1, x 2, x 3, R ![x 0, x 4, x 5, x 6] 1,
        R ![x 0, x 4, x 5, x 6] 2, R ![x 0, x 4, x 5, x 6] 3, x 7, x 8, x 9] :=
    fun x ↦ legAction_eq_of_eval R 1 x ![x 0, x 4, x 5, x 6] (by ext k; fin_cases k <;> rfl) _
      ![some 0, none, none, none, some 1, some 2, some 3, none, none, none]
      (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> simp)
  have h2 : ∀ x : Fin 10 → X, legAction 4 R 2 x =
      ![x 0, R ![x 1, x 4, x 7, x 8] 0, x 2, x 3, R ![x 1, x 4, x 7, x 8] 1, x 5, x 6,
        R ![x 1, x 4, x 7, x 8] 2, R ![x 1, x 4, x 7, x 8] 3, x 9] :=
    fun x ↦ legAction_eq_of_eval R 2 x ![x 1, x 4, x 7, x 8] (by ext k; fin_cases k <;> rfl) _
      ![none, some 0, none, none, some 1, none, none, some 2, some 3, none]
      (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> simp)
  have h3 : ∀ x : Fin 10 → X, legAction 4 R 3 x =
      ![x 0, x 1, R ![x 2, x 5, x 7, x 9] 0, x 3, x 4, R ![x 2, x 5, x 7, x 9] 1, x 6,
        R ![x 2, x 5, x 7, x 9] 2, x 8, R ![x 2, x 5, x 7, x 9] 3] :=
    fun x ↦ legAction_eq_of_eval R 3 x ![x 2, x 5, x 7, x 9] (by ext k; fin_cases k <;> rfl) _
      ![none, none, some 0, none, none, some 1, none, some 2, none, some 3]
      (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> simp)
  have h4 : ∀ x : Fin 10 → X, legAction 4 R 4 x =
      ![x 0, x 1, x 2, R ![x 3, x 6, x 8, x 9] 0, x 4, x 5, R ![x 3, x 6, x 8, x 9] 1,
        x 7, R ![x 3, x 6, x 8, x 9] 2, R ![x 3, x 6, x 8, x 9] 3] :=
    fun x ↦ legAction_eq_of_eval R 4 x ![x 3, x 6, x 8, x 9] (by ext k; fin_cases k <;> rfl) _
      ![none, none, none, some 0, none, none, some 1, none, some 2, some 3]
      (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> simp)
  have hL : forwardProduct 4 R =
      (fun x : Fin 10 → X ↦
        ![R ![x 0, x 1, x 2, x 3] 0, R ![x 0, x 1, x 2, x 3] 1, R ![x 0, x 1, x 2, x 3] 2,
          R ![x 0, x 1, x 2, x 3] 3, x 4, x 5, x 6, x 7, x 8, x 9]) ∘
      (fun x : Fin 10 → X ↦
        ![R ![x 0, x 4, x 5, x 6] 0, x 1, x 2, x 3, R ![x 0, x 4, x 5, x 6] 1,
          R ![x 0, x 4, x 5, x 6] 2, R ![x 0, x 4, x 5, x 6] 3, x 7, x 8, x 9]) ∘
      (fun x : Fin 10 → X ↦
        ![x 0, R ![x 1, x 4, x 7, x 8] 0, x 2, x 3, R ![x 1, x 4, x 7, x 8] 1, x 5, x 6,
          R ![x 1, x 4, x 7, x 8] 2, R ![x 1, x 4, x 7, x 8] 3, x 9]) ∘
      (fun x : Fin 10 → X ↦
        ![x 0, x 1, R ![x 2, x 5, x 7, x 9] 0, x 3, x 4, R ![x 2, x 5, x 7, x 9] 1, x 6,
          R ![x 2, x 5, x 7, x 9] 2, x 8, R ![x 2, x 5, x 7, x 9] 3]) ∘
      (fun x : Fin 10 → X ↦
        ![x 0, x 1, x 2, R ![x 3, x 6, x 8, x 9] 0, x 4, x 5, R ![x 3, x 6, x 8, x 9] 1,
          x 7, R ![x 3, x 6, x 8, x 9] 2, R ![x 3, x 6, x 8, x 9] 3]) := by
    rw [← forwardPrefix_self, forwardPrefix_succ _ (by decide), forwardPrefix_succ _ (by decide),
      forwardPrefix_succ _ (by decide), forwardPrefix_succ _ (by decide),
      forwardPrefix_succ _ (by decide), forwardPrefix_zero]
    ext x e; simp [Function.comp_apply, h0, h1, h2, h3, h4]
  have hR : backwardProduct 4 R =
      (fun x : Fin 10 → X ↦
        ![x 0, x 1, x 2, R ![x 3, x 6, x 8, x 9] 0, x 4, x 5, R ![x 3, x 6, x 8, x 9] 1,
          x 7, R ![x 3, x 6, x 8, x 9] 2, R ![x 3, x 6, x 8, x 9] 3]) ∘
      (fun x : Fin 10 → X ↦
        ![x 0, x 1, R ![x 2, x 5, x 7, x 9] 0, x 3, x 4, R ![x 2, x 5, x 7, x 9] 1, x 6,
          R ![x 2, x 5, x 7, x 9] 2, x 8, R ![x 2, x 5, x 7, x 9] 3]) ∘
      (fun x : Fin 10 → X ↦
        ![x 0, R ![x 1, x 4, x 7, x 8] 0, x 2, x 3, R ![x 1, x 4, x 7, x 8] 1, x 5, x 6,
          R ![x 1, x 4, x 7, x 8] 2, R ![x 1, x 4, x 7, x 8] 3, x 9]) ∘
      (fun x : Fin 10 → X ↦
        ![R ![x 0, x 4, x 5, x 6] 0, x 1, x 2, x 3, R ![x 0, x 4, x 5, x 6] 1,
          R ![x 0, x 4, x 5, x 6] 2, R ![x 0, x 4, x 5, x 6] 3, x 7, x 8, x 9]) ∘
      (fun x : Fin 10 → X ↦
        ![R ![x 0, x 1, x 2, x 3] 0, R ![x 0, x 1, x 2, x 3] 1, R ![x 0, x 1, x 2, x 3] 2,
          R ![x 0, x 1, x 2, x 3] 3, x 4, x 5, x 6, x 7, x 8, x 9]) := by
    rw [← backwardPrefix_self, backwardPrefix_succ _ (by decide),
      backwardPrefix_succ _ (by decide), backwardPrefix_succ _ (by decide),
      backwardPrefix_succ _ (by decide), backwardPrefix_succ _ (by decide), backwardPrefix_zero]
    ext x e; simp [Function.comp_apply, h0, h1, h2, h3, h4]
  rw [isSolution_iff, hL, hR]

/-- Partial solution of the $n$-SE on $D \subseteq X^n$. -/
def IsPartialSolution (n : ℕ) (D : Set (Fin n → X))
    (R : (Fin n → X) → (Fin n → X)) : Prop :=
  ∀ x : Fin (edgeCount n) → X,
    (∀ k : Fin (n + 1), (fun j : Fin n ↦ forwardPrefix n R k.val x (mi n (Fin.rev k) j)) ∈ D) →
    (∀ k : Fin (n + 1), (fun j : Fin n ↦ backwardPrefix n R k.val x (mi n k j)) ∈ D) →
    forwardProduct n R x = backwardProduct n R x

lemma isPartialSolution_def (n : ℕ) (D : Set (Fin n → X)) (R : (Fin n → X) → (Fin n → X)) :
    IsPartialSolution n D R =
      (∀ x : Fin (edgeCount n) → X,
        (∀ k : Fin (n + 1),
          (fun j : Fin n ↦ forwardPrefix n R k.val x (mi n (Fin.rev k) j)) ∈ D) →
        (∀ k : Fin (n + 1), (fun j : Fin n ↦ backwardPrefix n R k.val x (mi n k j)) ∈ D) →
        forwardProduct n R x = backwardProduct n R x) := by rfl

@[grind =]
lemma isPartialSolution_iff (n : ℕ) (D : Set (Fin n → X)) (R : (Fin n → X) → (Fin n → X)) :
    IsPartialSolution n D R ↔
      ∀ x : Fin (edgeCount n) → X,
        (∀ k : Fin (n + 1),
          (fun j : Fin n ↦ forwardPrefix n R k.val x (mi n (Fin.rev k) j)) ∈ D) →
        (∀ k : Fin (n + 1), (fun j : Fin n ↦ backwardPrefix n R k.val x (mi n k j)) ∈ D) →
        forwardProduct n R x = backwardProduct n R x := Iff.rfl

@[grind =]
theorem isPartialSolution_univ_iff (n : ℕ) (R : (Fin n → X) → (Fin n → X)) :
    IsPartialSolution n Set.univ R ↔ IsSolution n R := by
  simp only [IsPartialSolution, Set.mem_univ, implies_true, forall_true_left,
    isSolution_iff_forall]

theorem IsSolution.isPartialSolution {n : ℕ} {D : Set (Fin n → X)}
    {R : (Fin n → X) → (Fin n → X)} (hR : IsSolution n R) :
    IsPartialSolution n D R := fun x _ _ ↦ congr_fun hR x

theorem IsPartialSolution.mono {n : ℕ} {D₁ D₂ : Set (Fin n → X)}
    {R : (Fin n → X) → (Fin n → X)} (hsub : D₁ ⊆ D₂) (hR : IsPartialSolution n D₂ R) :
    IsPartialSolution n D₁ R := fun x hf hb ↦ hR x (fun k ↦ hsub (hf k)) (fun k ↦ hsub (hb k))

theorem isPartialSolution_empty (n : ℕ) (R : (Fin n → X) → (Fin n → X)) :
    IsPartialSolution n (∅ : Set (Fin n → X)) R := fun _ hf _ ↦ False.elim (hf 0)

private lemma legAction_congr_on {n : ℕ} {D : Set (Fin n → X)}
    {R S : (Fin n → X) → (Fin n → X)} (hRS : ∀ u ∈ D, R u = S u)
    {i : Fin (n + 1)} {x : Fin (edgeCount n) → X}
    (hx : (fun j : Fin n ↦ x (mi n i j)) ∈ D) : legAction n R i x = legAction n S i x := by
  ext e; rw [legAction_def, legAction_def]
  cases miSlot n i e with | none => rfl | some j => exact congr_fun (hRS _ hx) j

theorem IsPartialSolution.congr_on {n : ℕ} {D : Set (Fin n → X)}
    {R S : (Fin n → X) → (Fin n → X)} (hRS : ∀ u ∈ D, R u = S u)
    (hR : IsPartialSolution n D R) : IsPartialSolution n D S := by
  intro x hfS hbS
  have hfwd : ∀ k ≤ n + 1, forwardPrefix n R k x = forwardPrefix n S k x := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < n + 1 := by omega
      rw [forwardPrefix_succ _ hk', forwardPrefix_succ _ hk']
      have hrev : (⟨n - k, by omega⟩ : Fin (n + 1)) = Fin.rev ⟨k, hk'⟩ :=
        Fin.ext (by simp [Fin.val_rev])
      have hslice : (fun j : Fin n ↦ forwardPrefix n S k x (mi n ⟨n - k, by omega⟩ j)) ∈ D := by
        rw [hrev]; exact hfS ⟨k, hk'⟩
      rw [Function.comp_apply, Function.comp_apply, ih (by omega)]
      exact legAction_congr_on hRS hslice
  have hbwd : ∀ k ≤ n + 1, backwardPrefix n R k x = backwardPrefix n S k x := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < n + 1 := by omega
      rw [backwardPrefix_succ _ hk', backwardPrefix_succ _ hk']
      rw [Function.comp_apply, Function.comp_apply, ih (by omega)]
      exact legAction_congr_on hRS (hbS ⟨k, hk'⟩)
  rw [← forwardPrefix_self, ← hfwd (n + 1) le_rfl, forwardPrefix_self,
    ← backwardPrefix_self, ← hbwd (n + 1) le_rfl, backwardPrefix_self]
  exact hR x (fun k ↦ by rw [hfwd k.val (by omega)]; exact hfS k)
    (fun k ↦ by rw [hbwd k.val (by omega)]; exact hbS k)

end SetTheoretic

end PaperLib.SimplexEquation
