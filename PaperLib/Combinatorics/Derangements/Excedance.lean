module

public import Mathlib.GroupTheory.Perm.Fin

/-!
# Permutation Excedances, Descents, and MacMahon's Equidistribution Theorem

This module develops the classical permutation statistics of excedances, weak excedances,
deficiencies (anti-excedances), and descents on the symmetric group `Equiv.Perm (Fin n)`, defines
the Eulerian numbers `Nat.eulerianNumber` and the homogeneous bivariate `(q, t)`-Eulerian
polynomial `Equiv.Perm.eulerianPoly`, and proves MacMahon's equidistribution theorem equating the
distributions of excedances and descents across all `n : ℕ`.

## Main declarations

* `Nat.eulerianNumber`, `Nat.eulerianNumber_eq_zero_of_le`, `Nat.eulerianNumber_sub`: recursive
  definition of the Eulerian numbers `E(n, k)`, upper vanishing for `1 ≤ n ≤ k`, and palindromic
  symmetry `E(n, n - 1 - k) = E(n, k)` for `1 ≤ n` and `k < n`.
* `Equiv.Perm.IsExcedanceAt`, `Equiv.Perm.excedanceSet`, `Equiv.Perm.excedanceCount`,
  `Equiv.Perm.excedanceCount_le_pred`: strict excedance predicate `i < σ i`, excedance finset,
  excedance count, and sharp upper bound `σ.excedanceCount ≤ n - 1`.
* `Equiv.Perm.IsWeakExcedanceAt`, `Equiv.Perm.weakExcedanceSet`, `Equiv.Perm.weakExcedanceCount`:
  weak excedance predicate `i ≤ σ i`, weak excedance finset, and weak excedance count.
* `Equiv.Perm.IsDeficiencyAt`, `Equiv.Perm.deficiencySet`, `Equiv.Perm.deficiencyCount`,
  `Equiv.Perm.excedanceSet_inv_eq_map_deficiencySet`,
  `Equiv.Perm.deficiencySet_inv_eq_map_excedanceSet`, `Equiv.Perm.excedanceCount_inv`,
  `Equiv.Perm.deficiencyCount_inv`: deficiency predicate `σ i < i`, deficiency finset and count,
  and group-inversion duality exchanging excedances and deficiencies.
* `Equiv.Perm.IsDescentAt`, `Equiv.Perm.descentSet`, `Equiv.Perm.descentCount`,
  `Equiv.Perm.descentCount_le_pred`, `Equiv.Perm.descentCount_mul_revPerm_add`: descent predicate,
  descent finset, descent count, upper bound `σ.descentCount ≤ n - 1`, and reversal complementation
  `(σ * Fin.revPerm).descentCount + σ.descentCount = n` on `Fin (n + 1)`.
* `Equiv.Perm.sum_perm_succ_excedanceCount`, `Equiv.Perm.sum_perm_succ_descentCount`: step
  summation recurrences over `Perm (Fin (n + 1))` valued in any `AddCommMonoid`.
* `Equiv.Perm.sum_perm_excedanceCount_eq_sum_perm_descentCount`,
  `Equiv.Perm.card_filter_excedanceCount_eq_eulerianNumber`,
  `Equiv.Perm.card_filter_descentCount_eq_eulerianNumber`,
  `Equiv.Perm.card_filter_excedanceCount_eq_card_filter_descentCount`: MacMahon's equidistribution
  of excedance and descent counts and fiberwise identification with `Nat.eulerianNumber`.
* `Equiv.Perm.eulerianPoly`, `Equiv.Perm.eulerianPoly_eq_sum_eulerianNumber`,
  `Equiv.Perm.sum_perm_excedanceCount_eq_eulerianPoly`, `Equiv.Perm.eulerianPoly_comm`: homogeneous
  bivariate `(q, t)`-Eulerian polynomial, expansion in Eulerian numbers, excedance generating
  identity, and `(q, t)`-symmetry.
-/

@[expose] public section

/-! ### Eulerian numbers -/

namespace Nat

/-- The Eulerian number $E(n, k)$, counting permutations of $\{0, \dots, n - 1\}$ with $k$ descents
(equivalently, $k$ excedances), defined recursively by $E(0, 0) = 1$, $E(0, k + 1) = 0$,
$E(m + 1, 0) = 1$, and $E(m + 1, k + 1) = (k + 2) E(m, k + 1) + (m - k) E(m, k)$. -/
def eulerianNumber : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, k + 1 => (k + 2) * eulerianNumber m (k + 1) + (m - k) * eulerianNumber m k

/-- Base evaluation $E(0, 0) = 1$. -/
@[simp, grind =] theorem eulerianNumber_zero_zero : eulerianNumber 0 0 = 1 := rfl

/-- Boundary vanishing $E(0, k + 1) = 0$ for every $k \in \mathbb{N}$. -/
@[simp, grind =] theorem eulerianNumber_zero_succ (k : ℕ) : eulerianNumber 0 (k + 1) = 0 := rfl

/-- Boundary evaluation $E(m + 1, 0) = 1$ for every $m \in \mathbb{N}$. -/
@[simp, grind =] theorem eulerianNumber_succ_zero (m : ℕ) : eulerianNumber (m + 1) 0 = 1 := rfl

/-- Two-term linear recurrence $E(m + 1, k + 1) = (k + 2) E(m, k + 1) + (m - k) E(m, k)$ for
Eulerian numbers. -/
theorem eulerianNumber_succ_succ (m k : ℕ) :
    eulerianNumber (m + 1) (k + 1) =
      (k + 2) * eulerianNumber m (k + 1) + (m - k) * eulerianNumber m k := rfl

/-- For $1 \le n \le k$, the Eulerian number $E(n, k)$ vanishes. -/
theorem eulerianNumber_eq_zero_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    eulerianNumber n k = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    rcases k with _ | k
    · omega
    · rw [eulerianNumber_succ_succ]
      have hmk : m ≤ k := Nat.le_of_succ_le_succ hk
      rw [Nat.sub_eq_zero_of_le hmk, zero_mul, add_zero]
      rcases m with _ | m'
      · simp
      · rw [ih (Nat.succ_pos m') (Nat.le_succ_of_le hmk), mul_zero]

end Nat

namespace Equiv.Perm

/-! ### Excedance statistics -/

section Excedance

variable {n : ℕ}

/-- A permutation $\sigma \in \mathfrak{S}_n$ has a strict excedance at position
$i \in \mathrm{Fin}\ n$ if $i < \sigma(i)$. -/
def IsExcedanceAt (σ : Perm (Fin n)) (i : Fin n) : Prop := i < σ i

/-- Definitional characterization of `IsExcedanceAt`: `σ.IsExcedanceAt i` holds iff `i < σ i`. -/
@[simp, grind =] theorem isExcedanceAt_iff (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsExcedanceAt i ↔ i < σ i := Iff.rfl

/-- Decidability of `IsExcedanceAt` on `Fin n`. -/
@[instance_reducible]
def instDecidablePredIsExcedanceAt (σ : Perm (Fin n)) : DecidablePred σ.IsExcedanceAt :=
  fun i ↦ inferInstanceAs (Decidable (i < σ i))

attribute [local instance] instDecidablePredIsExcedanceAt

/-- The strict excedance finset
$\mathrm{Exc}(\sigma) = \{i \in \mathrm{Fin}\ n \mid i < \sigma(i)\}$ of a permutation
$\sigma \in \mathfrak{S}_n$. -/
def excedanceSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred σ.IsExcedanceAt := instDecidablePredIsExcedanceAt σ
  Finset.univ.filter σ.IsExcedanceAt

/-- Filtering representation of `excedanceSet`. -/
theorem excedanceSet_def (σ : Perm (Fin n)) :
    σ.excedanceSet = Finset.univ.filter σ.IsExcedanceAt := rfl

/-- Membership in `σ.excedanceSet` holds if and only if `i < σ i`. -/
@[simp, grind =] theorem mem_excedanceSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.excedanceSet ↔ i < σ i := by simp [excedanceSet_def]

/-- Every permutation on `Fin 0` has empty excedance finset. -/
@[simp, grind =]
theorem excedanceSet_zero (σ : Perm (Fin 0)) : σ.excedanceSet = ∅ := Finset.eq_empty_of_isEmpty _

variable (n) in
/-- The identity permutation on `Fin n` has empty excedance finset. -/
@[simp, grind =] theorem excedanceSet_one : (1 : Perm (Fin n)).excedanceSet = ∅ := by ext i; simp

/-- The maximum element `Fin.last n` is never a strict excedance of `σ : Perm (Fin (n + 1))`. -/
theorem not_mem_excedanceSet_last (σ : Perm (Fin (n + 1))) :
    Fin.last n ∉ σ.excedanceSet := by simp [not_lt_of_ge (Fin.le_last _)]

/-- The strict excedance count $\mathrm{exc}(\sigma) = \lvert\mathrm{Exc}(\sigma)\rvert$ of a
permutation $\sigma \in \mathfrak{S}_n$. -/
def excedanceCount (σ : Perm (Fin n)) : ℕ := σ.excedanceSet.card

/-- Definitional equality `σ.excedanceCount = σ.excedanceSet.card`. -/
theorem excedanceCount_def (σ : Perm (Fin n)) :
    σ.excedanceCount = σ.excedanceSet.card := rfl

/-- Filter-cardinality expression for `excedanceCount`. -/
theorem excedanceCount_eq_card_filter (σ : Perm (Fin n)) :
    σ.excedanceCount = (Finset.univ.filter fun i : Fin n ↦ i < σ i).card := rfl

/-- Every permutation on `Fin 0` has excedance count `0`. -/
@[simp, grind =] theorem excedanceCount_zero (σ : Perm (Fin 0)) : σ.excedanceCount = 0 := by
  simp [excedanceCount_def]

variable (n) in
/-- The identity permutation on `Fin n` has excedance count `0`. -/
@[simp, grind =]
theorem excedanceCount_one : (1 : Perm (Fin n)).excedanceCount = 0 := by simp [excedanceCount_def]

/-- Every permutation $\sigma \in \mathfrak{S}_n$ has at most $n - 1$ strict excedances. -/
theorem excedanceCount_le_pred (σ : Perm (Fin n)) : σ.excedanceCount ≤ n - 1 := by
  rcases n with _ | m
  · simp
  · have hsub : σ.excedanceSet ⊆ (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m) := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun h ↦ not_mem_excedanceSet_last σ (h ▸ hi), Finset.mem_univ i⟩
    calc
      σ.excedanceCount ≤ ((Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m)).card :=
        Finset.card_le_card hsub
      _ = m := by simp

end Excedance

/-! ### Weak excedance statistics -/

section WeakExcedance

variable {n : ℕ}

/-- A permutation $\sigma \in \mathfrak{S}_n$ has a weak excedance at position
$i \in \mathrm{Fin}\ n$ if $i \le \sigma(i)$. -/
def IsWeakExcedanceAt (σ : Perm (Fin n)) (i : Fin n) : Prop := i ≤ σ i

/-- Definitional characterization of `IsWeakExcedanceAt`: `σ.IsWeakExcedanceAt i` iff `i ≤ σ i`. -/
@[simp, grind =] theorem isWeakExcedanceAt_iff (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsWeakExcedanceAt i ↔ i ≤ σ i := Iff.rfl

/-- Decidability of `IsWeakExcedanceAt` on `Fin n`. -/
@[instance_reducible] def instDecidablePredIsWeakExcedanceAt (σ : Perm (Fin n)) :
    DecidablePred σ.IsWeakExcedanceAt :=
  fun i ↦ inferInstanceAs (Decidable (i ≤ σ i))

attribute [local instance] instDecidablePredIsWeakExcedanceAt

/-- The weak excedance finset
$\mathrm{WExc}(\sigma) = \{i \in \mathrm{Fin}\ n \mid i \le \sigma(i)\}$ of a permutation
$\sigma \in \mathfrak{S}_n$. -/
def weakExcedanceSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred σ.IsWeakExcedanceAt := instDecidablePredIsWeakExcedanceAt σ
  Finset.univ.filter σ.IsWeakExcedanceAt

/-- Filtering representation of `weakExcedanceSet`. -/
theorem weakExcedanceSet_def (σ : Perm (Fin n)) :
    σ.weakExcedanceSet = Finset.univ.filter σ.IsWeakExcedanceAt := rfl

/-- Membership in `σ.weakExcedanceSet` holds if and only if `i ≤ σ i`. -/
@[simp, grind =] theorem mem_weakExcedanceSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.weakExcedanceSet ↔ i ≤ σ i := by simp [weakExcedanceSet_def]

/-- Every permutation on `Fin 0` has empty weak excedance finset. -/
@[simp, grind =] theorem weakExcedanceSet_zero (σ : Perm (Fin 0)) : σ.weakExcedanceSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

variable (n) in
/-- Every position of `Fin n` is a weak excedance of the identity permutation `1`. -/
@[simp, grind =]
theorem weakExcedanceSet_one : (1 : Perm (Fin n)).weakExcedanceSet = Finset.univ := by ext i; simp

/-- The maximum element `Fin.last n` belongs to `σ.weakExcedanceSet` if and only if `σ` fixes
`Fin.last n`. -/
theorem mem_weakExcedanceSet_last_iff (σ : Perm (Fin (n + 1))) :
    Fin.last n ∈ σ.weakExcedanceSet ↔ σ (Fin.last n) = Fin.last n := by
  rw [mem_weakExcedanceSet_iff]
  exact ⟨fun h ↦ le_antisymm (Fin.le_last _) h, fun h ↦ h.ge⟩

/-- The weak excedance count $\mathrm{wexc}(\sigma) = \lvert\mathrm{WExc}(\sigma)\rvert$ of a
permutation $\sigma \in \mathfrak{S}_n$. -/
def weakExcedanceCount (σ : Perm (Fin n)) : ℕ := σ.weakExcedanceSet.card

/-- Definitional equality `σ.weakExcedanceCount = σ.weakExcedanceSet.card`. -/
theorem weakExcedanceCount_def (σ : Perm (Fin n)) :
    σ.weakExcedanceCount = σ.weakExcedanceSet.card := rfl

/-- Every permutation on `Fin 0` has weak excedance count `0`. -/
@[simp, grind =] theorem weakExcedanceCount_zero (σ : Perm (Fin 0)) : σ.weakExcedanceCount = 0 := by
  simp [weakExcedanceCount_def]

variable (n) in
/-- The identity permutation on `Fin n` has weak excedance count `n`. -/
@[simp, grind =] theorem weakExcedanceCount_one : (1 : Perm (Fin n)).weakExcedanceCount = n := by
  simp [weakExcedanceCount_def]

end WeakExcedance

/-! ### Deficiency (anti-excedance) statistics and group-inversion duality -/

section Deficiency

variable {n : ℕ}

/-- A permutation $\sigma \in \mathfrak{S}_n$ has a deficiency (strict anti-excedance) at position
$i \in \mathrm{Fin}\ n$ if $\sigma(i) < i$. -/
def IsDeficiencyAt (σ : Perm (Fin n)) (i : Fin n) : Prop := σ i < i

/-- Definitional characterization of `IsDeficiencyAt`: `σ.IsDeficiencyAt i` iff `σ i < i`. -/
@[simp, grind =] theorem isDeficiencyAt_iff (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsDeficiencyAt i ↔ σ i < i := Iff.rfl

/-- Decidability of `IsDeficiencyAt` on `Fin n`. -/
@[instance_reducible]
def instDecidablePredIsDeficiencyAt (σ : Perm (Fin n)) : DecidablePred σ.IsDeficiencyAt :=
  fun i ↦ inferInstanceAs (Decidable (σ i < i))

attribute [local instance] instDecidablePredIsDeficiencyAt

/-- The deficiency finset $\mathrm{Def}(\sigma) = \{i \in \mathrm{Fin}\ n \mid \sigma(i) < i\}$ of a
permutation $\sigma \in \mathfrak{S}_n$. -/
def deficiencySet (σ : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred σ.IsDeficiencyAt := instDecidablePredIsDeficiencyAt σ
  Finset.univ.filter σ.IsDeficiencyAt

/-- Filtering representation of `deficiencySet`. -/
theorem deficiencySet_def (σ : Perm (Fin n)) :
    σ.deficiencySet = Finset.univ.filter σ.IsDeficiencyAt := rfl

/-- Membership in `σ.deficiencySet` holds if and only if `σ i < i`. -/
@[simp, grind =] theorem mem_deficiencySet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.deficiencySet ↔ σ i < i := by simp [deficiencySet_def]

/-- Every permutation on `Fin 0` has empty deficiency finset. -/
@[simp, grind =]
theorem deficiencySet_zero (σ : Perm (Fin 0)) : σ.deficiencySet = ∅ := Finset.eq_empty_of_isEmpty _

variable (n) in
/-- The identity permutation on `Fin n` has empty deficiency finset. -/
@[simp, grind =] theorem deficiencySet_one : (1 : Perm (Fin n)).deficiencySet = ∅ := by ext i; simp

/-- The minimum index `0` is never a deficiency of `σ : Perm (Fin (n + 1))`. -/
theorem zero_not_mem_deficiencySet (σ : Perm (Fin (n + 1))) :
    (0 : Fin (n + 1)) ∉ σ.deficiencySet := by simp

/-- The deficiency count $\mathrm{def}(\sigma) = \lvert\mathrm{Def}(\sigma)\rvert$ of a permutation
$\sigma \in \mathfrak{S}_n$. -/
def deficiencyCount (σ : Perm (Fin n)) : ℕ := σ.deficiencySet.card

/-- Definitional equality `σ.deficiencyCount = σ.deficiencySet.card`. -/
theorem deficiencyCount_def (σ : Perm (Fin n)) :
    σ.deficiencyCount = σ.deficiencySet.card := rfl

/-- Every permutation on `Fin 0` has deficiency count `0`. -/
@[simp, grind =] theorem deficiencyCount_zero (σ : Perm (Fin 0)) : σ.deficiencyCount = 0 := by
  simp [deficiencyCount_def]

variable (n) in
/-- The identity permutation on `Fin n` has deficiency count `0`. -/
@[simp, grind =] theorem deficiencyCount_one : (1 : Perm (Fin n)).deficiencyCount = 0 := by
  simp [deficiencyCount_def]

/-- Every permutation $\sigma \in \mathfrak{S}_n$ has at most $n - 1$ deficiencies. -/
theorem deficiencyCount_le_pred (σ : Perm (Fin n)) : σ.deficiencyCount ≤ n - 1 := by
  rcases n with _ | m
  · simp
  · have hsub : σ.deficiencySet ⊆ (Finset.univ : Finset (Fin (m + 1))).erase 0 := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun h ↦ zero_not_mem_deficiencySet σ (h ▸ hi), Finset.mem_univ i⟩
    calc
      σ.deficiencyCount ≤ ((Finset.univ : Finset (Fin (m + 1))).erase 0).card :=
        Finset.card_le_card hsub
      _ = m := by simp

/-- Group inversion maps the deficiency finset of `σ` bijectively onto the excedance finset of
`σ⁻¹` via `σ`. -/
theorem excedanceSet_inv_eq_map_deficiencySet (σ : Perm (Fin n)) :
    σ⁻¹.excedanceSet = σ.deficiencySet.map σ.toEmbedding := by
  ext j
  simp only [mem_excedanceSet_iff, Finset.mem_map, mem_deficiencySet_iff, Equiv.toEmbedding_apply]
  exact ⟨fun hj ↦ ⟨σ⁻¹ j, by simpa using hj, by simp⟩,
    by rintro ⟨i, hi, rfl⟩; simpa using hi⟩

/-- Group inversion maps the excedance finset of `σ` bijectively onto the deficiency finset of
`σ⁻¹` via `σ`. -/
theorem deficiencySet_inv_eq_map_excedanceSet (σ : Perm (Fin n)) :
    σ⁻¹.deficiencySet = σ.excedanceSet.map σ.toEmbedding := by
  ext j
  simp only [mem_deficiencySet_iff, Finset.mem_map, mem_excedanceSet_iff, Equiv.toEmbedding_apply]
  exact ⟨fun hj ↦ ⟨σ⁻¹ j, by simpa using hj, by simp⟩,
    by rintro ⟨i, hi, rfl⟩; simpa using hi⟩

/-- The excedance count of `σ⁻¹` equals the deficiency count of `σ`. -/
@[simp] theorem excedanceCount_inv (σ : Perm (Fin n)) :
    σ⁻¹.excedanceCount = σ.deficiencyCount := by
  rw [excedanceCount_def, excedanceSet_inv_eq_map_deficiencySet, Finset.card_map,
    ← deficiencyCount_def]

/-- The deficiency count of `σ⁻¹` equals the excedance count of `σ`. -/
@[simp] theorem deficiencyCount_inv (σ : Perm (Fin n)) :
    σ⁻¹.deficiencyCount = σ.excedanceCount := by
  rw [deficiencyCount_def, deficiencySet_inv_eq_map_excedanceSet, Finset.card_map,
    ← excedanceCount_def]

end Deficiency

/-! ### Descent statistics and reversal complementation -/

section Descent

variable {n : ℕ}

/-- A permutation $\sigma \in \mathfrak{S}_n$ has a descent at position $i \in \mathrm{Fin}\ n$ if
$i + 1 < n$ and $\sigma(i + 1) < \sigma(i)$. -/
def IsDescentAt (σ : Perm (Fin n)) (i : Fin n) : Prop :=
  ∃ h : (i : ℕ) + 1 < n, σ ⟨(i : ℕ) + 1, h⟩ < σ i

/-- Definitional characterization of `IsDescentAt`. -/
@[simp, grind =] theorem isDescentAt_iff (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsDescentAt i ↔ ∃ h : (i : ℕ) + 1 < n, σ ⟨(i : ℕ) + 1, h⟩ < σ i := Iff.rfl

/-- Decidability of `IsDescentAt` on `Fin n`. -/
@[instance_reducible]
def instDecidablePredIsDescentAt (σ : Perm (Fin n)) : DecidablePred σ.IsDescentAt :=
  fun i ↦ inferInstanceAs (Decidable (∃ h : (i : ℕ) + 1 < n, σ ⟨(i : ℕ) + 1, h⟩ < σ i))

attribute [local instance] instDecidablePredIsDescentAt

/-- The descent finset $\mathrm{Des}(\sigma) = \{i \in \mathrm{Fin}\ n \mid i + 1 < n \text{ and }
\sigma(i + 1) < \sigma(i)\}$ of a permutation $\sigma \in \mathfrak{S}_n$. -/
def descentSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred σ.IsDescentAt := instDecidablePredIsDescentAt σ
  Finset.univ.filter σ.IsDescentAt

/-- Filtering representation of `descentSet`. -/
theorem descentSet_def (σ : Perm (Fin n)) :
    σ.descentSet = Finset.univ.filter σ.IsDescentAt := rfl

/-- Membership in `σ.descentSet` holds if and only if `σ.IsDescentAt i`. -/
@[simp, grind =] theorem mem_descentSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.descentSet ↔ σ.IsDescentAt i := by simp [descentSet_def]

/-- For `σ : Perm (Fin (n + 1))` and `j : Fin n`, `j.castSucc` belongs to `σ.descentSet` if and
only if `σ j.succ < σ j.castSucc`. -/
theorem castSucc_mem_descentSet_iff (σ : Perm (Fin (n + 1))) (j : Fin n) :
    j.castSucc ∈ σ.descentSet ↔ σ j.succ < σ j.castSucc := by
  simp only [mem_descentSet_iff, isDescentAt_iff, Fin.val_castSucc]
  exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨Nat.succ_lt_succ j.isLt, hlt⟩⟩

/-- The final index `Fin.last n` is never a descent of `σ : Perm (Fin (n + 1))`. -/
theorem not_mem_descentSet_last (σ : Perm (Fin (n + 1))) :
    Fin.last n ∉ σ.descentSet := by simp [Fin.val_last]

/-- On `Fin (n + 1)`, `σ.descentSet` is the `Fin.castSuccEmb` image of
`{j : Fin n | σ j.succ < σ j.castSucc}`. -/
theorem descentSet_succ_eq_map (σ : Perm (Fin (n + 1))) :
    σ.descentSet =
      (Finset.univ.filter fun j : Fin n ↦ σ j.succ < σ j.castSucc).map Fin.castSuccEmb := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.val_last]
  · rw [castSucc_mem_descentSet_iff]; simp

/-- Every permutation on `Fin 0` has empty descent finset. -/
@[simp, grind =]
theorem descentSet_zero (σ : Perm (Fin 0)) : σ.descentSet = ∅ := Finset.eq_empty_of_isEmpty _

/-- Every permutation on `Fin 1` has empty descent finset. -/
@[simp, grind =] theorem descentSet_one (σ : Perm (Fin 1)) : σ.descentSet = ∅ := by
  rw [descentSet_succ_eq_map, Finset.map_eq_empty]; exact Finset.eq_empty_of_isEmpty _

variable (n) in
/-- The identity permutation on `Fin n` has empty descent finset. -/
@[simp, grind =] theorem descentSet_perm_one : (1 : Perm (Fin n)).descentSet = ∅ := by
  ext i
  simp only [mem_descentSet_iff, isDescentAt_iff, Perm.one_apply, Finset.notMem_empty, iff_false,
    not_exists]
  intro _
  exact not_lt_of_ge (Fin.le_def.mpr (Nat.le_succ _))

/-- The descent count $\mathrm{des}(\sigma) = \lvert\mathrm{Des}(\sigma)\rvert$ of a permutation
$\sigma \in \mathfrak{S}_n$. -/
def descentCount (σ : Perm (Fin n)) : ℕ := σ.descentSet.card

/-- Definitional equality `σ.descentCount = σ.descentSet.card`. -/
theorem descentCount_def (σ : Perm (Fin n)) :
    σ.descentCount = σ.descentSet.card := rfl

/-- On `Fin (n + 1)`, `σ.descentCount` equals the cardinality of
`{j : Fin n | σ j.succ < σ j.castSucc}`. -/
theorem descentCount_succ_eq_card_filter (σ : Perm (Fin (n + 1))) :
    σ.descentCount = (Finset.univ.filter fun j : Fin n ↦ σ j.succ < σ j.castSucc).card := by
  rw [descentCount_def, descentSet_succ_eq_map, Finset.card_map]

/-- Every permutation on `Fin 0` has descent count `0`. -/
@[simp, grind =]
theorem descentCount_zero (σ : Perm (Fin 0)) : σ.descentCount = 0 := by simp [descentCount_def]

/-- Every permutation on `Fin 1` has descent count `0`. -/
@[simp, grind =]
theorem descentCount_one (σ : Perm (Fin 1)) : σ.descentCount = 0 := by simp [descentCount_def]

variable (n) in
/-- The identity permutation on `Fin n` has descent count `0`. -/
@[simp, grind =]
theorem descentCount_perm_one : (1 : Perm (Fin n)).descentCount = 0 := by simp [descentCount_def]

/-- Every permutation $\sigma \in \mathfrak{S}_n$ has at most $n - 1$ descents. -/
theorem descentCount_le_pred (σ : Perm (Fin n)) : σ.descentCount ≤ n - 1 := by
  rcases n with _ | m
  · simp
  · rw [descentCount_succ_eq_card_filter, Nat.add_sub_cancel]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- Reversal duality on `Fin (n + 1)`: precomposing `σ : Perm (Fin (n + 1))` with the
order-reversing involution `Fin.revPerm` complements descents and ascents, so
`(σ * Fin.revPerm).descentCount + σ.descentCount = n`. -/
theorem descentCount_mul_revPerm_add (σ : Perm (Fin (n + 1))) :
    (σ * Fin.revPerm).descentCount + σ.descentCount = n := by
  rw [descentCount_succ_eq_card_filter, descentCount_succ_eq_card_filter]
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ σ j.succ < σ j.castSucc
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    (σ * Fin.revPerm : Perm (Fin (n + 1))) j.succ <
      (σ * Fin.revPerm : Perm (Fin (n + 1))) j.castSucc
  have hrev : T = Sᶜ.map Fin.revPerm.toEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.mul_apply, Fin.revPerm_apply,
      Finset.mem_map, Finset.mem_compl, Equiv.toEmbedding_apply, S, T]
    refine ⟨fun hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩, ?_⟩
    · simp only [Fin.rev_castSucc, Fin.rev_succ, not_lt] at hj ⊢; exact le_of_lt hj
    · rintro ⟨k, hk, rfl⟩
      simp only [not_lt] at hk
      rw [Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
      exact lt_of_le_of_ne hk fun h ↦ Fin.castSucc_lt_succ.ne (σ.injective h)
  change T.card + S.card = n
  rw [hrev, Finset.card_map, Finset.card_compl_add_card, Fintype.card_fin]

end Descent

/-! ### Non-vacuity and non-tautology witnesses on nontrivial symmetric groups -/

section Witnesses

/-- Non-vacuity witness for `IsExcedanceAt` on the nontrivial carrier `Fin 2`. -/
theorem exists_isExcedanceAt : ∃ (σ : Perm (Fin 2)) (i : Fin 2), σ.IsExcedanceAt i :=
  ⟨Equiv.swap 0 1, 0, by rw [isExcedanceAt_iff]; decide⟩

/-- Non-tautology witness for `IsExcedanceAt` on the nontrivial carrier `Fin 2`. -/
theorem exists_not_isExcedanceAt : ∃ (σ : Perm (Fin 2)) (i : Fin 2), ¬ σ.IsExcedanceAt i :=
  ⟨Equiv.swap 0 1, 1, by rw [isExcedanceAt_iff]; decide⟩

/-- Non-vacuity witness for `IsWeakExcedanceAt` on the nontrivial carrier `Fin 2`. -/
theorem exists_isWeakExcedanceAt : ∃ (σ : Perm (Fin 2)) (i : Fin 2), σ.IsWeakExcedanceAt i :=
  ⟨Equiv.swap 0 1, 0, by rw [isWeakExcedanceAt_iff]; decide⟩

/-- Non-tautology witness for `IsWeakExcedanceAt` on the nontrivial carrier `Fin 2`. -/
theorem exists_not_isWeakExcedanceAt :
    ∃ (σ : Perm (Fin 2)) (i : Fin 2), ¬ σ.IsWeakExcedanceAt i :=
  ⟨Equiv.swap 0 1, 1, by rw [isWeakExcedanceAt_iff]; decide⟩

/-- Non-vacuity witness for `IsDeficiencyAt` on the nontrivial carrier `Fin 2`. -/
theorem exists_isDeficiencyAt : ∃ (σ : Perm (Fin 2)) (i : Fin 2), σ.IsDeficiencyAt i :=
  ⟨Equiv.swap 0 1, 1, by rw [isDeficiencyAt_iff]; decide⟩

/-- Non-tautology witness for `IsDeficiencyAt` on the nontrivial carrier `Fin 2`. -/
theorem exists_not_isDeficiencyAt : ∃ (σ : Perm (Fin 2)) (i : Fin 2), ¬ σ.IsDeficiencyAt i :=
  ⟨Equiv.swap 0 1, 0, by rw [isDeficiencyAt_iff]; decide⟩

/-- Non-vacuity witness for `IsDescentAt` on the nontrivial carrier `Fin 3`. -/
theorem exists_isDescentAt : ∃ (σ : Perm (Fin 3)) (i : Fin 3), σ.IsDescentAt i :=
  ⟨Equiv.swap 0 1, 0, ⟨by decide, by decide⟩⟩

/-- Non-tautology witness for `IsDescentAt` on the nontrivial carrier `Fin 3`. -/
theorem exists_not_isDescentAt : ∃ (σ : Perm (Fin 3)) (i : Fin 3), ¬ σ.IsDescentAt i :=
  ⟨1, 0, by simp⟩

end Witnesses

/-! ### Step summation recurrences for excedances and descents -/

section StepRecurrences

attribute [local instance] instDecidablePredIsExcedanceAt
attribute [local instance] instDecidablePredIsDescentAt

/-- Under `Equiv.Perm.decomposeFin.symm`, fixing `0` shifts the excedance finset of `e` along
`Fin.succEmb n`. -/
@[simp] theorem excedanceSet_decomposeFin_symm_zero {n : ℕ} (e : Perm (Fin n)) :
    (decomposeFin.symm (0, e)).excedanceSet = e.excedanceSet.map (Fin.succEmb n) := by
  ext i
  refine Fin.cases (by simp) (fun x ↦ by simp [decomposeFin_symm_apply_succ]) i

/-- Under `Equiv.Perm.decomposeFin.symm`, fixing `0` preserves the excedance count. -/
@[simp, grind =] theorem excedanceCount_decomposeFin_symm_zero {n : ℕ} (e : Perm (Fin n)) :
    (decomposeFin.symm (0, e)).excedanceCount = e.excedanceCount := by simp [excedanceCount_def]

/-- Under `Equiv.Perm.decomposeFin.symm`, sending `0` to `(e x₀).succ` inserts `0` as a new
excedance and removes `x₀` from `e.excedanceSet` before shifting along `Fin.succEmb n`. -/
theorem excedanceSet_decomposeFin_symm_succ {n : ℕ} (e : Perm (Fin n)) (x₀ : Fin n) :
    (decomposeFin.symm ((e x₀).succ, e)).excedanceSet =
      insert 0 ((e.excedanceSet.erase x₀).map (Fin.succEmb n)) := by
  ext i
  refine Fin.cases (by simp [Fin.succ_pos]) (fun x ↦ ?_) i
  simp only [mem_excedanceSet_iff, decomposeFin_symm_apply_succ, Finset.mem_insert,
    Fin.succ_ne_zero, false_or, Finset.mem_map, Finset.mem_erase, Fin.coe_succEmb, Fin.succ_inj,
    exists_eq_right]
  by_cases hx : x = x₀
  · subst hx; simp
  have hne1 : (e x).succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero _
  have hne2 : (e x).succ ≠ (e x₀).succ := fun h ↦ hx (e.injective (Fin.succ_inj.mp h))
  rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Fin.succ_lt_succ_iff]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- Under `Equiv.Perm.decomposeFin.symm`, sending `0` to `(e x₀).succ` leaves `excedanceCount`
unchanged when `x₀ ∈ e.excedanceSet` and increments it by `1` otherwise. -/
theorem excedanceCount_decomposeFin_symm_succ {n : ℕ} (e : Perm (Fin n)) (x₀ : Fin n) :
    (decomposeFin.symm ((e x₀).succ, e)).excedanceCount =
      if x₀ ∈ e.excedanceSet then e.excedanceCount else e.excedanceCount + 1 := by
  rw [excedanceCount_def, excedanceSet_decomposeFin_symm_succ,
    Finset.card_insert_of_notMem (by simp), Finset.card_map]
  split_ifs with hx₀
  · rw [Finset.card_erase_of_mem hx₀, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x₀, hx₀⟩),
      ← excedanceCount_def]
  · rw [Finset.erase_eq_of_notMem hx₀, ← excedanceCount_def]

/-- Step summation recurrence for any additive-monoid-valued function of `excedanceCount` over
`Perm (Fin (n + 1))`. -/
theorem sum_perm_succ_excedanceCount {M : Type*} [AddCommMonoid M] {n : ℕ} (f : ℕ → M) :
    ∑ σ : Perm (Fin (n + 1)), f σ.excedanceCount =
      ∑ e : Perm (Fin n),
        ((e.excedanceCount + 1) • f e.excedanceCount +
          (n - e.excedanceCount) • f (e.excedanceCount + 1)) := by
  rw [← decomposeFin.symm.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_succ, excedanceCount_decomposeFin_symm_zero,
    ← Equiv.sum_comp (e : Fin n ≃ Fin n)
      (fun y : Fin n ↦ f (decomposeFin.symm (y.succ, e)).excedanceCount)]
  have hinner : ∑ x₀ : Fin n, f (decomposeFin.symm ((e x₀).succ, e)).excedanceCount =
      ∑ x₀ : Fin n,
        (if x₀ ∈ e.excedanceSet then f e.excedanceCount else f (e.excedanceCount + 1)) := by
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    rw [excedanceCount_decomposeFin_symm_succ]
    split_ifs <;> rfl
  rw [hinner, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, Finset.sum_const, ← excedanceCount_def]
  have hcompl : (Finset.univ.filter fun x : Fin n ↦ x ∉ e.excedanceSet) = e.excedanceSetᶜ := by
    ext x; simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin, ← excedanceCount_def, ← add_assoc, add_nsmul,
    one_nsmul, add_comm (f e.excedanceCount)]

private noncomputable def insertLastPerm {m : ℕ} (p : Fin (m + 2)) (e : Perm (Fin (m + 1))) :
    Perm (Fin (m + 2)) :=
  Equiv.ofBijective
    (p.insertNth (α := fun _ ↦ Fin (m + 2)) (Fin.last (m + 1)) (Fin.castSucc ∘ e)) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun i j h ↦ ?_, rfl⟩
    induction i using Fin.succAboveCases p with
    | x =>
      induction j using Fin.succAboveCases p with
      | x => rfl
      | p j =>
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          Function.comp_apply] at h
        exact absurd h.symm (Fin.castSucc_lt_last (e j)).ne
    | p i =>
      induction j using Fin.succAboveCases p with
      | x =>
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          Function.comp_apply] at h
        exact absurd h (Fin.castSucc_lt_last (e i)).ne
      | p j =>
        simp only [Fin.insertNth_apply_succAbove, Function.comp_apply, Fin.castSucc_inj,
          EmbeddingLike.apply_eq_iff_eq] at h; rw [h]

private lemma insertLastPerm_apply {m : ℕ} (p : Fin (m + 2)) (e : Perm (Fin (m + 1)))
    (i : Fin (m + 2)) :
    insertLastPerm p e i =
      p.insertNth (α := fun _ ↦ Fin (m + 2)) (Fin.last (m + 1)) (Fin.castSucc ∘ e) i := rfl

private noncomputable def insertLastPermEquiv (m : ℕ) :
    Fin (m + 2) × Perm (Fin (m + 1)) ≃ Perm (Fin (m + 2)) :=
  Equiv.ofBijective (Function.uncurry insertLastPerm) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun ⟨p, e⟩ ⟨p', e'⟩ h ↦ ?_, ?_⟩
    · have hp : p = p' := by
        have h1 := congr($h p)
        simp only [Function.uncurry_apply_pair, insertLastPerm_apply,
          Fin.insertNth_apply_same] at h1
        by_contra hne
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
        rw [← hj, Fin.insertNth_apply_succAbove, Function.comp_apply] at h1
        exact (Fin.castSucc_lt_last (e' j)).ne h1.symm
      subst hp
      refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
      have hj := congr($h (p.succAbove j))
      simpa only [Function.uncurry_apply_pair, insertLastPerm_apply,
        Fin.insertNth_apply_succAbove, Function.comp_apply, Fin.castSucc_inj] using hj
    · rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
        Nat.factorial_succ (m + 1)]

private lemma insertLastPerm_descentCount_last {m : ℕ} (e : Perm (Fin (m + 1))) :
    (insertLastPerm (Fin.last (m + 1)) e).descentCount = e.descentCount := by
  rw [descentCount_succ_eq_card_filter, descentCount_def, descentSet_succ_eq_map, Finset.card_map]
  have hset : (Finset.univ.filter fun j : Fin (m + 1) ↦
      insertLastPerm (Fin.last (m + 1)) e j.succ <
        insertLastPerm (Fin.last (m + 1)) e j.castSucc) =
      (Finset.univ.filter fun i : Fin m ↦ e i.succ < e i.castSucc).map Fin.castSuccEmb := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [insertLastPerm_apply, Fin.succ_last, not_lt_of_ge (Fin.le_last _)]
    · simp [insertLastPerm_apply, Fin.snoc_castSucc, ← Fin.castSucc_succ]
  rw [hset, Finset.card_map]

private lemma insertLastPerm_descentCount_zero {m : ℕ} (e : Perm (Fin (m + 1))) :
    (insertLastPerm 0 e).descentCount = e.descentCount + 1 := by
  rw [descentCount_succ_eq_card_filter, descentCount_def, descentSet_succ_eq_map, Finset.card_map]
  have hset : (Finset.univ.filter fun j : Fin (m + 1) ↦
      insertLastPerm 0 e j.succ < insertLastPerm 0 e j.castSucc) =
      insert 0
        ((Finset.univ.filter fun i : Fin m ↦ e i.succ < e i.castSucc).map (Fin.succEmb m)) := by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [insertLastPerm_apply, Fin.castSucc_lt_last]
    · simp [insertLastPerm_apply]
  rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_map]

private lemma insertLastPerm_descentCount_succ_castSucc {m : ℕ} (k : Fin m)
    (e : Perm (Fin (m + 1))) :
    (insertLastPerm k.succ.castSucc e).descentCount =
      if e k.succ < e k.castSucc then e.descentCount else e.descentCount + 1 := by
  rw [descentCount_succ_eq_card_filter, descentCount_succ_eq_card_filter]
  let D : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ e i.succ < e i.castSucc
  have hset : (Finset.univ.filter fun j : Fin (m + 1) ↦
      insertLastPerm k.succ.castSucc e j.succ <
        insertLastPerm k.succ.castSucc e j.castSucc) =
      insert k.succ ((D.erase k).map k.succ.succAboveEmb) := by
    ext j
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ j),
      insertLastPerm_apply, insertLastPerm_apply]
    induction j using Fin.succAboveCases k.succ with
    | x =>
      simp only [Finset.mem_insert, true_or, iff_true, Fin.insertNth_apply_same]
      have hsa : k.succ.castSucc.succAbove k.succ = k.succ.succ :=
        Fin.succAbove_of_le_castSucc _ _ le_rfl
      rw [← hsa, Fin.insertNth_apply_succAbove, Function.comp_apply]
      exact Fin.castSucc_lt_last _
    | p i =>
      simp only [Finset.mem_insert, Fin.succAbove_ne, false_or, Finset.mem_map,
        Finset.mem_erase, Fin.coe_succAboveEmb, Fin.succAbove_right_inj, exists_eq_right,
        Finset.mem_filter, Finset.mem_univ, true_and, D]
      rw [← Fin.castSucc_succAbove_castSucc, Fin.insertNth_apply_succAbove, Function.comp_apply]
      rcases lt_trichotomy i k with hik | heq | hki
      · have hsa_i : k.succ.succAbove i = i.castSucc :=
          Fin.succAbove_of_castSucc_lt k.succ i (Fin.castSucc_lt_succ_iff.mpr hik.le)
        have hsa_next : k.succ.castSucc.succAbove i.succ = (k.succ.succAbove i).succ := by
          rw [hsa_i, Fin.succAbove_of_castSucc_lt k.succ.castSucc i.succ
            (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hik))]
          rfl
        rw [← hsa_next, Fin.insertNth_apply_succAbove, Function.comp_apply,
          Fin.castSucc_lt_castSucc_iff]
        exact ⟨fun h ↦ ⟨hik.ne, h⟩, fun h ↦ h.2⟩
      · subst heq
        have hsa_i : i.succ.succAbove i = i.castSucc :=
          Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ
        rw [hsa_i, Fin.succ_castSucc, Fin.insertNth_apply_same]
        simp [not_lt_of_ge (Fin.le_last _)]
      · have hsa_i : k.succ.succAbove i = i.succ :=
          Fin.succAbove_of_le_castSucc k.succ i (Fin.succ_le_castSucc_iff.mpr hki)
        have hsa_next : k.succ.castSucc.succAbove i.succ = (k.succ.succAbove i).succ := by
          rw [hsa_i, Fin.succAbove_of_le_castSucc k.succ.castSucc i.succ
            (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hki.le))]
        rw [← hsa_next, Fin.insertNth_apply_succAbove, Function.comp_apply,
          Fin.castSucc_lt_castSucc_iff]
        exact ⟨fun h ↦ ⟨hki.ne', h⟩, fun h ↦ h.2⟩
  rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_map]
  by_cases hk : k ∈ D
  · have hlt : e k.succ < e k.castSucc := (Finset.mem_filter.mp hk).2
    rw [ite_eq_left hlt, Finset.card_erase_of_mem hk,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨k, hk⟩)]
  · have hlt : ¬ e k.succ < e k.castSucc :=
      fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    rw [ite_eq_right hlt, Finset.erase_eq_of_notMem hk]

/-- Step summation recurrence for any additive-monoid-valued function of `descentCount` over
`Perm (Fin (n + 1))`, proved via maximum-value insertion. -/
theorem sum_perm_succ_descentCount {M : Type*} [AddCommMonoid M] {n : ℕ} (f : ℕ → M) :
    ∑ σ : Perm (Fin (n + 1)), f σ.descentCount =
      ∑ e : Perm (Fin n),
        ((e.descentCount + 1) • f e.descentCount +
          (n - e.descentCount) • f (e.descentCount + 1)) := by
  rcases n with _ | m
  · simp [Finset.univ_unique]
  · rw [← (insertLastPermEquiv m).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [insertLastPermEquiv, Equiv.coe_ofBijective, Function.uncurry_apply_pair]
    rw [Fin.sum_univ_castSucc, insertLastPerm_descentCount_last, Fin.sum_univ_succ,
      Fin.castSucc_zero, insertLastPerm_descentCount_zero]
    let D : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ e k.succ < e k.castSucc
    have hD : e.descentCount = D.card := descentCount_succ_eq_card_filter e
    have hinner : ∑ k : Fin m, f (insertLastPerm k.succ.castSucc e).descentCount =
        ∑ k : Fin m, (if k ∈ D then f e.descentCount else f (e.descentCount + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [insertLastPerm_descentCount_succ_castSucc]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D]
      split_ifs <;> rfl
    rw [hinner, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, Finset.sum_const, ← hD]
    have hcompl : (Finset.univ.filter fun k : Fin m ↦ k ∉ D) = Dᶜ := by ext k; simp
    have hle : e.descentCount ≤ m := by
      rw [hD]
      exact (Finset.card_le_univ D).trans_eq (Fintype.card_fin m)
    have hsub : m + 1 - e.descentCount = 1 + (m - e.descentCount) := by omega
    rw [hcompl, Finset.card_compl, Fintype.card_fin, ← hD, hsub, add_nsmul, add_nsmul,
      one_nsmul, one_nsmul]
    ac_rfl

end StepRecurrences

/-! ### MacMahon's equidistribution theorem and the homogeneous Eulerian polynomial -/

section Equidistribution

/-- **MacMahon's equidistribution theorem** (additive-monoid summation form): for every $n \in
\mathbb{N}$ and every function $f : \mathbb{N} \to M$ into an additive commutative monoid $M$,
$\sum_{\sigma \in \mathfrak{S}_n} f(\mathrm{exc}(\sigma)) =
\sum_{\sigma \in \mathfrak{S}_n} f(\mathrm{des}(\sigma))$. -/
theorem sum_perm_excedanceCount_eq_sum_perm_descentCount {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → M) :
    ∑ σ : Perm (Fin n), f σ.excedanceCount = ∑ σ : Perm (Fin n), f σ.descentCount := by
  induction n generalizing M with
  | zero => simp [Finset.univ_unique]
  | succ m ih =>
    rw [sum_perm_succ_excedanceCount, sum_perm_succ_descentCount]
    exact ih fun c ↦ (c + 1) • f c + (m - c) • f (c + 1)

/-- The number of permutations in `Perm (Fin n)` with `k` excedances equals `n.eulerianNumber k`. -/
theorem card_filter_excedanceCount_eq_eulerianNumber (n k : ℕ) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.excedanceCount = k).card =
      n.eulerianNumber k := by
  have hsum : ∀ m c : ℕ,
      (Finset.univ.filter fun σ : Perm (Fin m) ↦ σ.excedanceCount = c).card =
        ∑ σ : Perm (Fin m), (fun d ↦ if d = c then 1 else 0) σ.excedanceCount :=
    fun m c ↦ by simp [Finset.sum_boole]
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · decide
    · rw [Nat.eulerianNumber_zero_succ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _; simp
  | succ m ih =>
    rw [hsum (m + 1) k, sum_perm_succ_excedanceCount (fun d ↦ if d = k then 1 else 0)]
    simp only [smul_eq_mul]
    rcases k with _ | k
    · have h1 : (1 : ℕ) =
          ∑ e : Perm (Fin m), (fun d ↦ if d = 0 then 1 else 0) e.excedanceCount := by
        rw [← hsum m 0, ih 0]
        rcases m with _ | m <;> rfl
      conv_rhs => rw [Nat.eulerianNumber_succ_zero, h1]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero _), mul_zero, add_zero]
      split_ifs with h0
      · rw [h0]
      · rw [mul_zero]
    · conv_rhs =>
        rw [Nat.eulerianNumber_succ_succ, ← ih (k + 1), ← ih k, hsum m (k + 1), hsum m k,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only
      split_ifs <;> omega

/-- The number of permutations in `Perm (Fin n)` with `k` descents equals `n.eulerianNumber k`. -/
theorem card_filter_descentCount_eq_eulerianNumber (n k : ℕ) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.descentCount = k).card =
      n.eulerianNumber k := by
  calc (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.descentCount = k).card
      = ∑ σ : Perm (Fin n), (fun d ↦ if d = k then 1 else 0) σ.descentCount := by
        simp [Finset.sum_boole]
    _ = ∑ σ : Perm (Fin n), (fun d ↦ if d = k then 1 else 0) σ.excedanceCount :=
        (sum_perm_excedanceCount_eq_sum_perm_descentCount n fun d ↦ if d = k then 1 else 0).symm
    _ = (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.excedanceCount = k).card := by
        simp [Finset.sum_boole]
    _ = n.eulerianNumber k := card_filter_excedanceCount_eq_eulerianNumber n k

/-- **MacMahon's equidistribution theorem** (fiberwise cardinality form): for all $n, k \in
\mathbb{N}$, the number of permutations in `Perm (Fin n)` with `k` excedances equals the number of
permutations with `k` descents. -/
theorem card_filter_excedanceCount_eq_card_filter_descentCount (n k : ℕ) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.excedanceCount = k).card =
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.descentCount = k).card := by
  rw [card_filter_excedanceCount_eq_eulerianNumber, card_filter_descentCount_eq_eulerianNumber]

/-- The homogeneous bivariate `(q, t)`-Eulerian polynomial
$A_n(q, t) = \sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{des}(\sigma)}
t^{n - 1 - \mathrm{des}(\sigma)}$. -/
def eulerianPoly {R : Type*} [CommSemiring R] (q t : R) (n : ℕ) : R :=
  ∑ σ : Perm (Fin n), q ^ σ.descentCount * t ^ (n - 1 - σ.descentCount)

/-- Definitional expansion of `eulerianPoly`. -/
theorem eulerianPoly_def {R : Type*} [CommSemiring R] (q t : R) (n : ℕ) :
    eulerianPoly q t n = ∑ σ : Perm (Fin n), q ^ σ.descentCount * t ^ (n - 1 - σ.descentCount) :=
  rfl

/-- At `n = 0`, the `(q, t)`-Eulerian polynomial evaluates to `1`. -/
@[simp, grind =] theorem eulerianPoly_zero {R : Type*} [CommSemiring R] (q t : R) :
    eulerianPoly q t 0 = 1 := by simp [eulerianPoly_def, Finset.univ_unique]

/-- At `n = 1`, the `(q, t)`-Eulerian polynomial evaluates to `1`. -/
@[simp, grind =] theorem eulerianPoly_one {R : Type*} [CommSemiring R] (q t : R) :
    eulerianPoly q t 1 = 1 := by simp [eulerianPoly_def, Finset.univ_unique]

/-- Specializing `(q, t) = (1, 1)` in `eulerianPoly` recovers `n.factorial`. -/
@[simp, grind =] theorem eulerianPoly_one_one {R : Type*} [CommSemiring R] (n : ℕ) :
    eulerianPoly (1 : R) 1 n = n.factorial := by simp [eulerianPoly_def, Fintype.card_perm]

/-- For `1 ≤ n`, the homogeneous `(q, t)`-Eulerian polynomial expands over `k ∈ Finset.range n`
with coefficients `n.eulerianNumber k`. -/
theorem eulerianPoly_eq_sum_eulerianNumber {R : Type*} [CommSemiring R] (q t : R) {n : ℕ}
    (hn : 1 ≤ n) :
    eulerianPoly q t n =
      ∑ k ∈ Finset.range n, (n.eulerianNumber k : R) * q ^ k * t ^ (n - 1 - k) := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Perm (Fin n))), σ.descentCount ∈ Finset.range n := by
    intro σ _
    have hle := σ.descentCount_le_pred
    exact Finset.mem_range.mpr (by omega)
  rw [eulerianPoly_def, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ q ^ k * t ^ (n - 1 - k))
    (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]), Finset.sum_const, nsmul_eq_mul,
    card_filter_descentCount_eq_eulerianNumber, mul_assoc]

/-- Generating-polynomial form of MacMahon's equidistribution: summing
`q ^ σ.excedanceCount * t ^ (n - 1 - σ.excedanceCount)` over `Perm (Fin n)` equals
`eulerianPoly q t n`. -/
theorem sum_perm_excedanceCount_eq_eulerianPoly {R : Type*} [CommSemiring R] (q t : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ σ.excedanceCount * t ^ (n - 1 - σ.excedanceCount)) =
      eulerianPoly q t n :=
  sum_perm_excedanceCount_eq_sum_perm_descentCount n fun k ↦ q ^ k * t ^ (n - 1 - k)

/-- Parameter symmetry of the homogeneous `(q, t)`-Eulerian polynomial:
`eulerianPoly q t n = eulerianPoly t q n` for all `n : ℕ`. -/
theorem eulerianPoly_comm {R : Type*} [CommSemiring R] (q t : R) (n : ℕ) :
    eulerianPoly q t n = eulerianPoly t q n := by
  rcases n with _ | m
  · simp
  · rw [eulerianPoly_def, eulerianPoly_def]
    refine Equiv.sum_comp (Equiv.mulRight Fin.revPerm)
      (fun σ : Perm (Fin (m + 1)) ↦
        q ^ σ.descentCount * t ^ (m + 1 - 1 - σ.descentCount)) |>.symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hrev := descentCount_mul_revPerm_add σ
    have h1 : (σ * Fin.revPerm).descentCount = m - σ.descentCount := by omega
    have h2 : m - (σ * Fin.revPerm).descentCount = σ.descentCount := by omega
    change q ^ (σ * Fin.revPerm).descentCount * t ^ (m + 1 - 1 - (σ * Fin.revPerm).descentCount) =
      t ^ σ.descentCount * q ^ (m + 1 - 1 - σ.descentCount)
    rw [Nat.add_sub_cancel, h2, h1, mul_comm]

end Equidistribution

end Equiv.Perm

namespace Nat

/-- Palindromic symmetry of the Eulerian numbers: for $1 \le n$ and $k < n$,
$E(n, n - 1 - k) = E(n, k)$. -/
theorem eulerianNumber_sub {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    n.eulerianNumber (n - 1 - k) = n.eulerianNumber k := by
  rcases n with _ | m
  · omega
  · rw [← Equiv.Perm.card_filter_descentCount_eq_eulerianNumber,
      ← Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]
    refine Finset.card_bij (fun σ _ ↦ σ * Fin.revPerm) ?_ ?_ ?_
    · intro σ hσ
      have hrev := Equiv.Perm.descentCount_mul_revPerm_add σ
      have hdes : σ.descentCount = m + 1 - 1 - k := (Finset.mem_filter.mp hσ).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * Fin.revPerm, ?_, ?_⟩
      · have hrev := Equiv.Perm.descentCount_mul_revPerm_add τ
        have hdes : τ.descentCount = k := (Finset.mem_filter.mp hτ).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · ext i; simp [Equiv.Perm.mul_apply]

end Nat

