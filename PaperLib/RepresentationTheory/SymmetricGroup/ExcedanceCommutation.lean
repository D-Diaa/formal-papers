module

public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.Algebra.MonoidAlgebra.Basic

import Mathlib.Tactic.FinCases

/-!
# Excedance–Antiexcedance Sums in the Symmetric Group Algebra

For integers $a, b \in \mathbb{N}$ and a semiring $R$, the **excedance–antiexcedance sum**
$\mathbf{X}_{a, b} \in R[\mathfrak{S}_n]$ is the sum in the group algebra $R[\mathfrak{S}_n]$
of all permutations $w \in \mathfrak{S}_n$ having exactly $a$ strict excedances
($\mathrm{exc}(w) = a$) and $b$ deficiencies / strict antiexcedances ($\mathrm{def}(w) = b$).
The pairwise commutation conjecture $\mathbf{X}_{a, b}\mathbf{X}_{c, d} = \mathbf{X}_{c, d}
\mathbf{X}_{a, b}$ was posed by Darij Grinberg (*An introduction to the symmetric group algebra*,
2025), inspired by Theo Douvropoulos, and verified computationally for $n \le 8$.

## Main declarations

* `Equiv.Perm.excedanceDeficiencySum`, `Equiv.Perm.excedanceDeficiencySum_def`,
  `Equiv.Perm.coeff_excedanceDeficiencySum`: the group-algebra element
  $\mathbf{X}_{a, b} \in R[\mathfrak{S}_n]$ and its coefficient evaluation.
* `Equiv.Perm.excedanceCount_eq_zero_and_deficiencyCount_eq_zero_iff`,
  `Equiv.Perm.excedanceDeficiencySum_zero_zero`,
  `Equiv.Perm.excedanceDeficiencySum_eq_zero_of_le_excedance`,
  `Equiv.Perm.excedanceDeficiencySum_eq_zero_of_le_deficiency`,
  `Equiv.Perm.excedanceCount_add_deficiencyCount_le`,
  `Equiv.Perm.excedanceDeficiencySum_eq_zero_of_add_gt`: identity characterization
  $\mathbf{X}_{0, 0} = 1$ and sharp vanishing criteria.
* `Equiv.Perm.excedanceCount_revPerm_conj`, `Equiv.Perm.deficiencyCount_revPerm_conj`: conjugation
  by order reversal exchanges excedance and deficiency counts.
* `Equiv.Perm.excedanceDeficiencySum_two_one_one`,
  `Equiv.Perm.excedanceDeficiencySum_three_one_one`,
  `Equiv.Perm.excedanceDeficiencySum_three_one_two`,
  `Equiv.Perm.excedanceDeficiencySum_three_two_one`,
  `Equiv.Perm.excedanceDeficiencySum_three_one_two_ne_two_one`,
  `Equiv.Perm.excedanceDeficiencySum_three_cases`: explicit evaluations on $\mathfrak{S}_2$ and
  $\mathfrak{S}_3$, vanishing outside $\{(0, 0), (1, 1), (1, 2), (2, 1)\}$, and non-equality
  contrast $\mathbf{X}_{1,2} \ne \mathbf{X}_{2,1}$.
* `Equiv.Perm.ExcedanceDeficiencySumCommConjectureFor`,
  `Equiv.Perm.excedanceDeficiencySumCommConjectureFor_iff`,
  `Equiv.Perm.ExcedanceDeficiencySumCommConjecture`,
  `Equiv.Perm.excedanceDeficiencySumCommConjecture_def`,
  `Equiv.Perm.ExcedanceDeficiencySumCommConjectureAll`,
  `Equiv.Perm.excedanceDeficiencySumCommConjectureAll_iff`,
  `Equiv.Perm.excedanceDeficiencySumCommConjecture_iff_card_eq`,
  `Equiv.Perm.ExcedanceDeficiencySumCommConjecture.for_semiring`: the open commutation conjecture
  $\mathbf{X}_{a,b}\mathbf{X}_{c,d} = \mathbf{X}_{c,d}\mathbf{X}_{a,b}$, its fiberwise
  combinatorial equivalence, and base-change lifting to arbitrary semirings.
* `Equiv.Perm.excedanceDeficiencySumCommConjecture_zero`,
  `Equiv.Perm.excedanceDeficiencySumCommConjecture_one`,
  `Equiv.Perm.excedanceDeficiencySumCommConjecture_two`,
  `Equiv.Perm.excedanceDeficiencySumCommConjecture_three`: unconditional proofs of the conjecture
  for $n \in \{0, 1, 2, 3\}$.
-/

public section

namespace Equiv.Perm

section Definitions

variable (R : Type*) [Semiring R]

/-- The group-algebra element
$\mathbf{X}_{a, b} = \sum_{w \in \mathfrak{S}_n,\, \mathrm{exc}(w) = a,\, \mathrm{def}(w) = b} w$
in $R[\mathfrak{S}_n]$. -/
noncomputable def excedanceDeficiencySum (n a b : ℕ) :
    MonoidAlgebra R (Perm (Fin n)) :=
  ∑ w ∈ Finset.univ.filter (fun w : Perm (Fin n) ↦
    w.excedanceCount = a ∧ w.deficiencyCount = b), MonoidAlgebra.single w 1

/-- Definitional sum expansion of `Equiv.Perm.excedanceDeficiencySum`. -/
theorem excedanceDeficiencySum_def (n a b : ℕ) :
    excedanceDeficiencySum R n a b =
      ∑ w ∈ Finset.univ.filter (fun w : Perm (Fin n) ↦
        w.excedanceCount = a ∧ w.deficiencyCount = b), MonoidAlgebra.single w 1 := by
  rfl

/-- Coefficient evaluation of `Equiv.Perm.excedanceDeficiencySum` at a permutation `w`. -/
@[simp]
theorem coeff_excedanceDeficiencySum (n a b : ℕ) (w : Perm (Fin n)) :
    (excedanceDeficiencySum R n a b).coeff w =
      if w.excedanceCount = a ∧ w.deficiencyCount = b then (1 : R) else 0 := by
  classical
  rw [excedanceDeficiencySum_def, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases h : w.excedanceCount = a ∧ w.deficiencyCount = b <;> simp [h]

end Definitions

section StructuralBounds

/-- A permutation `w : Perm (Fin n)` has zero excedance count and zero deficiency count if and
only if it is the identity permutation `1`. -/
theorem excedanceCount_eq_zero_and_deficiencyCount_eq_zero_iff {n : ℕ} (w : Perm (Fin n)) :
    w.excedanceCount = 0 ∧ w.deficiencyCount = 0 ↔ w = 1 := by
  refine ⟨fun ⟨he, hd⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  ext i
  rw [excedanceCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at he
  rw [deficiencyCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hd
  have h1 : ¬ i < w i := by simpa using he i
  have h2 : ¬ w i < i := by simpa using hd i
  exact le_antisymm (not_lt.mp h1) (not_lt.mp h2)

/-- For every `n : ℕ` and semiring `R`, $\mathbf{X}_{0, 0} = 1$ in $R[\mathfrak{S}_n]$. -/
@[simp]
theorem excedanceDeficiencySum_zero_zero (R : Type*) [Semiring R] (n : ℕ) :
    excedanceDeficiencySum R n 0 0 = 1 := by
  ext w
  rw [coeff_excedanceDeficiencySum, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases hw : w = 1
  · simp [hw]
  · have hnot : ¬ (w.excedanceCount = 0 ∧ w.deficiencyCount = 0) :=
      (excedanceCount_eq_zero_and_deficiencyCount_eq_zero_iff w).not.mpr hw
    simp [Ne.symm hw, hnot]

/-- When $1 \le n \le a$, the sum $\mathbf{X}_{a, b}$ vanishes. -/
theorem excedanceDeficiencySum_eq_zero_of_le_excedance (R : Type*) [Semiring R]
    {n a b : ℕ} (hn : 1 ≤ n) (ha : n ≤ a) :
    excedanceDeficiencySum R n a b = 0 := by
  ext w
  rw [coeff_excedanceDeficiencySum, MonoidAlgebra.coeff_zero]
  have hlt : w.excedanceCount < a := by
    have hle := w.excedanceCount_le_pred
    omega
  simp [hlt.ne]

/-- When $1 \le n \le b$, the sum $\mathbf{X}_{a, b}$ vanishes. -/
theorem excedanceDeficiencySum_eq_zero_of_le_deficiency (R : Type*) [Semiring R]
    {n a b : ℕ} (hn : 1 ≤ n) (hb : n ≤ b) :
    excedanceDeficiencySum R n a b = 0 := by
  ext w
  rw [coeff_excedanceDeficiencySum, MonoidAlgebra.coeff_zero]
  have hlt : w.deficiencyCount < b := by
    have hle := w.deficiencyCount_le_pred
    omega
  simp [hlt.ne]

/-- Excedances and deficiencies of `w : Perm (Fin n)` partition disjoint subsets of `Fin n`, so
`w.excedanceCount + w.deficiencyCount ≤ n`. -/
theorem excedanceCount_add_deficiencyCount_le {n : ℕ} (w : Perm (Fin n)) :
    w.excedanceCount + w.deficiencyCount ≤ n := by
  have hdisj : _root_.Disjoint w.excedanceSet w.deficiencySet := by
    rw [Finset.disjoint_left]
    intro i hi hdi
    rw [mem_excedanceSet_iff] at hi
    rw [mem_deficiencySet_iff] at hdi
    exact absurd (hi.trans hdi) (lt_irrefl i)
  rw [excedanceCount_def, deficiencyCount_def, ← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- When $n < a + b$, the sum $\mathbf{X}_{a, b}$ vanishes. -/
theorem excedanceDeficiencySum_eq_zero_of_add_gt (R : Type*) [Semiring R]
    {n a b : ℕ} (hab : n < a + b) :
    excedanceDeficiencySum R n a b = 0 := by
  ext w
  rw [coeff_excedanceDeficiencySum, MonoidAlgebra.coeff_zero]
  have hle := w.excedanceCount_add_deficiencyCount_le
  split_ifs with h
  · omega
  · rfl

/-- Conjugating `w : Perm (Fin n)` by order reversal `Fin.revPerm` transforms its excedance count
into its deficiency count. -/
theorem excedanceCount_revPerm_conj {n : ℕ} (w : Perm (Fin n)) :
    (Fin.revPerm * w * Fin.revPerm).excedanceCount = w.deficiencyCount := by
  rw [excedanceCount_def, deficiencyCount_def]
  refine Finset.card_bij (fun i _ ↦ Fin.rev i) ?_ ?_ ?_
  · intro i hi
    simp only [mem_excedanceSet_iff, mem_deficiencySet_iff, mul_apply, Fin.revPerm_apply] at hi ⊢
    exact Fin.rev_lt_rev.mp (by simpa using hi)
  · intro i₁ _ i₂ _ h
    exact Fin.rev_injective h
  · intro j hj
    refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
    simp only [mem_excedanceSet_iff, mem_deficiencySet_iff, mul_apply, Fin.revPerm_apply] at hj ⊢
    simpa [Fin.rev_lt_rev] using hj

/-- Conjugating `w : Perm (Fin n)` by order reversal `Fin.revPerm` transforms its deficiency count
into its excedance count. -/
theorem deficiencyCount_revPerm_conj {n : ℕ} (w : Perm (Fin n)) :
    (Fin.revPerm * w * Fin.revPerm).deficiencyCount = w.excedanceCount := by
  have hrev : Fin.revPerm * (Fin.revPerm * w * Fin.revPerm) * Fin.revPerm = w := by
    ext i; simp [mul_apply]
  have h := (excedanceCount_revPerm_conj (Fin.revPerm * w * Fin.revPerm)).symm
  rwa [hrev] at h

end StructuralBounds

section Conjecture

/-- The **excedance–antiexcedance commutation property** over a fixed semiring `R` and degree `n`:
all elements $\mathbf{X}_{a, b}$ pairwise commute in $R[\mathfrak{S}_n]$. -/
def ExcedanceDeficiencySumCommConjectureFor (R : Type*) [Semiring R] (n : ℕ) : Prop :=
  ∀ a b c d : ℕ, Commute (excedanceDeficiencySum R n a b) (excedanceDeficiencySum R n c d)

/-- Definitional characterization of `Equiv.Perm.ExcedanceDeficiencySumCommConjectureFor`. -/
theorem excedanceDeficiencySumCommConjectureFor_iff (R : Type*) [Semiring R] (n : ℕ) :
    ExcedanceDeficiencySumCommConjectureFor R n ↔
      ∀ a b c d : ℕ,
        excedanceDeficiencySum R n a b * excedanceDeficiencySum R n c d =
          excedanceDeficiencySum R n c d * excedanceDeficiencySum R n a b :=
  Iff.rfl

/-- The **excedance–antiexcedance commutation conjecture** at degree `n` (formulated over `ℤ`,
equivalent to all semirings via base change). Posed by Darij Grinberg (*An introduction to the
symmetric group algebra*, 2025), inspired by Theo Douvropoulos, and verified up to $n \le 8$. -/
def ExcedanceDeficiencySumCommConjecture (n : ℕ) : Prop :=
  ExcedanceDeficiencySumCommConjectureFor ℤ n

/-- Definitional characterization of `Equiv.Perm.ExcedanceDeficiencySumCommConjecture`. -/
theorem excedanceDeficiencySumCommConjecture_def (n : ℕ) :
    ExcedanceDeficiencySumCommConjecture n ↔
      ∀ a b c d : ℕ,
        excedanceDeficiencySum ℤ n a b * excedanceDeficiencySum ℤ n c d =
          excedanceDeficiencySum ℤ n c d * excedanceDeficiencySum ℤ n a b :=
  Iff.rfl

/-- The universal **excedance–antiexcedance commutation conjecture** across all degrees `n : ℕ`
(Darij Grinberg, *An introduction to the symmetric group algebra*, 2025, inspired by Theo
Douvropoulos). -/
def ExcedanceDeficiencySumCommConjectureAll : Prop :=
  ∀ n : ℕ, ExcedanceDeficiencySumCommConjecture n

/-- Definitional characterization of `Equiv.Perm.ExcedanceDeficiencySumCommConjectureAll`. -/
theorem excedanceDeficiencySumCommConjectureAll_iff :
    ExcedanceDeficiencySumCommConjectureAll ↔
      ∀ n : ℕ, ExcedanceDeficiencySumCommConjecture n :=
  Iff.rfl

private theorem coeff_mul_excedanceDeficiencySum (R : Type*) [Semiring R]
    (n a b c d : ℕ) (w : Perm (Fin n)) :
    (excedanceDeficiencySum R n a b * excedanceDeficiencySum R n c d).coeff w =
      (((Finset.univ : Finset (Perm (Fin n) × Perm (Fin n))).filter fun uv ↦
        uv.1 * uv.2 = w ∧
          uv.1.excedanceCount = a ∧ uv.1.deficiencyCount = b ∧
          uv.2.excedanceCount = c ∧ uv.2.deficiencyCount = d).card : R) := by
  classical
  rw [excedanceDeficiencySum_def, excedanceDeficiencySum_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [MonoidAlgebra.coeff_sum, Finset.sum_apply', MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [← Finset.sum_product', Finset.sum_boole]
  congr 2
  ext ⟨u, v⟩
  simp [and_comm, and_left_comm, and_assoc]

/-- Combinatorial fiber-counting equivalence for `Equiv.Perm.ExcedanceDeficiencySumCommConjecture`:
the commutation $\mathbf{X}_{a, b}\mathbf{X}_{c, d} = \mathbf{X}_{c, d}\mathbf{X}_{a, b}$ in
$\mathbb{Z}[\mathfrak{S}_n]$ holds if and only if for every $w \in \mathfrak{S}_n$ and
$a, b, c, d \in \mathbb{N}$, the number of factorizations $w = uv$ with
$\mathrm{exc}(u) = a, \mathrm{def}(u) = b, \mathrm{exc}(v) = c, \mathrm{def}(v) = d$ equals the
number of factorizations $w = vu$ with the same statistics. -/
theorem excedanceDeficiencySumCommConjecture_iff_card_eq (n : ℕ) :
    ExcedanceDeficiencySumCommConjecture n ↔
      ∀ (w : Perm (Fin n)) (a b c d : ℕ),
        ((Finset.univ : Finset (Perm (Fin n) × Perm (Fin n))).filter fun uv ↦
          uv.1 * uv.2 = w ∧
            uv.1.excedanceCount = a ∧ uv.1.deficiencyCount = b ∧
            uv.2.excedanceCount = c ∧ uv.2.deficiencyCount = d).card =
          ((Finset.univ : Finset (Perm (Fin n) × Perm (Fin n))).filter fun uv ↦
            uv.2 * uv.1 = w ∧
              uv.1.excedanceCount = a ∧ uv.1.deficiencyCount = b ∧
              uv.2.excedanceCount = c ∧ uv.2.deficiencyCount = d).card := by
  rw [excedanceDeficiencySumCommConjecture_def]
  constructor
  · intro h w a b c d
    have hcoeff := congrArg (fun x ↦ x.coeff w) (h a b c d)
    rw [coeff_mul_excedanceDeficiencySum, coeff_mul_excedanceDeficiencySum] at hcoeff
    have hnat : _ = _ := Int.ofNat.inj hcoeff
    rw [hnat]
    refine Finset.card_bij (fun uv _ ↦ (uv.2, uv.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      exact ⟨huv.1, huv.2.2.2.1, huv.2.2.2.2, huv.2.1, huv.2.2.1⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h'
      cases h'; rfl
    · intro ⟨v, u⟩ hvu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvu ⊢
      exact ⟨(u, v), ⟨hvu.1, hvu.2.2.2.1, hvu.2.2.2.2, hvu.2.1, hvu.2.2.1⟩, rfl⟩
  · intro h a b c d
    ext w
    rw [coeff_mul_excedanceDeficiencySum, coeff_mul_excedanceDeficiencySum]
    congr 1
    rw [h w a b c d]
    refine Finset.card_bij (fun uv _ ↦ (uv.2, uv.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      exact ⟨huv.1, huv.2.2.2.1, huv.2.2.2.2, huv.2.1, huv.2.2.1⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h'
      cases h'; rfl
    · intro ⟨v, u⟩ hvu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvu ⊢
      exact ⟨(u, v), ⟨hvu.1, hvu.2.2.2.1, hvu.2.2.2.2, hvu.2.1, hvu.2.2.1⟩, rfl⟩

/-- Base-change lifting: if `ExcedanceDeficiencySumCommConjecture n` holds (over `ℤ`), then
`ExcedanceDeficiencySumCommConjectureFor R n` holds over any semiring `R`. -/
theorem ExcedanceDeficiencySumCommConjecture.for_semiring {n : ℕ}
    (h : ExcedanceDeficiencySumCommConjecture n) (R : Type*) [Semiring R] :
    ExcedanceDeficiencySumCommConjectureFor R n := by
  rw [excedanceDeficiencySumCommConjecture_iff_card_eq] at h
  rw [excedanceDeficiencySumCommConjectureFor_iff]
  intro a b c d
  ext w
  rw [coeff_mul_excedanceDeficiencySum, coeff_mul_excedanceDeficiencySum]
  congr 1
  rw [h w a b c d]
  refine Finset.card_bij (fun uv _ ↦ (uv.2, uv.1)) ?_ ?_ ?_
  · intro ⟨u, v⟩ huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
    exact ⟨huv.1, huv.2.2.2.1, huv.2.2.2.2, huv.2.1, huv.2.2.1⟩
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h'
    cases h'; rfl
  · intro ⟨v, u⟩ hvu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvu ⊢
    exact ⟨(u, v), ⟨hvu.1, hvu.2.2.2.1, hvu.2.2.2.2, hvu.2.1, hvu.2.2.1⟩, rfl⟩

end Conjecture

section SmallCases

private theorem perm_fin_two_cases (w : Perm (Fin 2)) :
    w = 1 ∨ w = Equiv.swap 0 1 := by
  by_cases h0 : w 0 = 0
  · left
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · exact h0
    · have h1 : w 1 ≠ w 0 := w.injective.ne (by decide)
      rw [h0] at h1
      change w 1 = 1
      omega
  · right
    have hw0 : w 0 = 1 := by omega
    have h1 : w 1 ≠ w 0 := w.injective.ne (by decide)
    rw [hw0] at h1
    have hw1 : w 1 = 0 := by omega
    refine Equiv.ext fun i ↦ ?_
    fin_cases i <;> simp [hw0, hw1]

private theorem perm_fin_two_mul_comm (u v : Perm (Fin 2)) : u * v = v * u := by
  rcases perm_fin_two_cases u with rfl | rfl <;>
    rcases perm_fin_two_cases v with rfl | rfl <;>
    simp

/-- For $n = 2$, $\mathbf{X}_{1, 1} = (0\, 1)$ in $R[\mathfrak{S}_2]$. -/
theorem excedanceDeficiencySum_two_one_one (R : Type*) [Semiring R] :
    excedanceDeficiencySum R 2 1 1 = MonoidAlgebra.single (Equiv.swap 0 1) 1 := by
  ext w
  rw [coeff_excedanceDeficiencySum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rcases perm_fin_two_cases w with rfl | rfl
  · have hne : (1 : Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    simp [hne.symm]
  · have hex : (Equiv.swap (0 : Fin 2) 1).excedanceCount = 1 := by
      rw [excedanceCount_eq_card_filter]; decide
    have hdf : (Equiv.swap (0 : Fin 2) 1).deficiencyCount = 1 := by
      rw [deficiencyCount_def, deficiencySet_def]; decide
    simp [hex, hdf]

private theorem perm_fin_three_cases (w : Perm (Fin 3)) :
    w = 1 ∨ w = Equiv.swap 0 1 ∨ w = Equiv.swap 0 2 ∨ w = Equiv.swap 1 2 ∨
      w = ([0, 1, 2] : List (Fin 3)).formPerm ∨
      w = ([0, 2, 1] : List (Fin 3)).formPerm := by
  have h01 : w 0 ≠ w 1 := w.injective.ne (by decide)
  have h02 : w 0 ≠ w 2 := w.injective.ne (by decide)
  have h12 : w 1 ≠ w 2 := w.injective.ne (by decide)
  obtain ⟨a, ha⟩ : ∃ a : Fin 3, w 0 = a := ⟨w 0, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 3, w 1 = b := ⟨w 1, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin 3, w 2 = c := ⟨w 2, rfl⟩
  rw [ha] at h01 h02
  rw [hb] at h01 h12
  rw [hc] at h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all only [ne_eq, Fin.isValue, not_false_eq_true, not_true_eq_false]
  · left; refine Equiv.ext fun i ↦ ?_
    fin_cases i <;> first | exact ha.trans (by decide) | exact hb.trans (by decide) |
      exact hc.trans (by decide)
  · right; right; right; left; refine Equiv.ext fun i ↦ ?_
    fin_cases i <;> first | exact ha.trans (by decide) | exact hb.trans (by decide) |
      exact hc.trans (by decide)
  · right; left; refine Equiv.ext fun i ↦ ?_
    fin_cases i <;> first | exact ha.trans (by decide) | exact hb.trans (by decide) |
      exact hc.trans (by decide)
  · right; right; right; right; left; refine Equiv.ext fun i ↦ ?_
    fin_cases i <;> first | exact ha.trans (by decide) | exact hb.trans (by decide) |
      exact hc.trans (by decide)
  · right; right; right; right; right; refine Equiv.ext fun i ↦ ?_
    fin_cases i <;> first | exact ha.trans (by decide) | exact hb.trans (by decide) |
      exact hc.trans (by decide)
  · right; right; left; refine Equiv.ext fun i ↦ ?_
    fin_cases i <;> first | exact ha.trans (by decide) | exact hb.trans (by decide) |
      exact hc.trans (by decide)

private theorem perm_fin_three_univ :
    (Finset.univ : Finset (Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        ([0, 1, 2] : List (Fin 3)).formPerm,
        ([0, 2, 1] : List (Fin 3)).formPerm} := by
  ext w
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact perm_fin_three_cases w

private lemma exc_def_s3_one :
    (1 : Perm (Fin 3)).excedanceCount = 0 ∧ (1 : Perm (Fin 3)).deficiencyCount = 0 := by
  simp

private lemma exc_def_s3_swap01 :
    (Equiv.swap (0 : Fin 3) 1).excedanceCount = 1 ∧
      (Equiv.swap (0 : Fin 3) 1).deficiencyCount = 1 := by
  rw [excedanceCount_eq_card_filter, deficiencyCount_def, deficiencySet_def]
  constructor <;> decide

private lemma exc_def_s3_swap02 :
    (Equiv.swap (0 : Fin 3) 2).excedanceCount = 1 ∧
      (Equiv.swap (0 : Fin 3) 2).deficiencyCount = 1 := by
  rw [excedanceCount_eq_card_filter, deficiencyCount_def, deficiencySet_def]
  constructor <;> decide

private lemma exc_def_s3_swap12 :
    (Equiv.swap (1 : Fin 3) 2).excedanceCount = 1 ∧
      (Equiv.swap (1 : Fin 3) 2).deficiencyCount = 1 := by
  rw [excedanceCount_eq_card_filter, deficiencyCount_def, deficiencySet_def]
  constructor <;> decide

private lemma exc_def_s3_cyc012 :
    (([0, 1, 2] : List (Fin 3)).formPerm).excedanceCount = 2 ∧
      (([0, 1, 2] : List (Fin 3)).formPerm).deficiencyCount = 1 := by
  rw [excedanceCount_eq_card_filter, deficiencyCount_def, deficiencySet_def]
  constructor <;> decide

private lemma exc_def_s3_cyc021 :
    (([0, 2, 1] : List (Fin 3)).formPerm).excedanceCount = 1 ∧
      (([0, 2, 1] : List (Fin 3)).formPerm).deficiencyCount = 2 := by
  rw [excedanceCount_eq_card_filter, deficiencyCount_def, deficiencySet_def]
  constructor <;> decide

private theorem excedanceDeficiencySum_three_eq (R : Type*) [Semiring R] (a b : ℕ) :
    excedanceDeficiencySum R 3 a b =
      (if 0 = a ∧ 0 = b then MonoidAlgebra.single (1 : Perm (Fin 3)) (1 : R) else 0) +
      (if 1 = a ∧ 1 = b then
        MonoidAlgebra.single (Equiv.swap 0 1) 1 + MonoidAlgebra.single (Equiv.swap 0 2) 1 +
          MonoidAlgebra.single (Equiv.swap 1 2) 1 else 0) +
      (if 2 = a ∧ 1 = b then
        MonoidAlgebra.single (([0, 1, 2] : List (Fin 3)).formPerm) 1 else 0) +
      (if 1 = a ∧ 2 = b then
        MonoidAlgebra.single (([0, 2, 1] : List (Fin 3)).formPerm) 1 else 0) := by
  rw [excedanceDeficiencySum_def, Finset.sum_filter, perm_fin_three_univ]
  have h1 : (1 : Perm (Fin 3)) ∉ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
      ([0, 1, 2] : List (Fin 3)).formPerm,
      ([0, 2, 1] : List (Fin 3)).formPerm} : Finset (Perm (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; decide
  have h2 : Equiv.swap (0 : Fin 3) 1 ∉ ({Equiv.swap 0 2, Equiv.swap 1 2,
      ([0, 1, 2] : List (Fin 3)).formPerm,
      ([0, 2, 1] : List (Fin 3)).formPerm} : Finset (Perm (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; decide
  have h3 : Equiv.swap (0 : Fin 3) 2 ∉ ({Equiv.swap 1 2,
      ([0, 1, 2] : List (Fin 3)).formPerm,
      ([0, 2, 1] : List (Fin 3)).formPerm} : Finset (Perm (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; decide
  have h4 : Equiv.swap (1 : Fin 3) 2 ∉ ({([0, 1, 2] : List (Fin 3)).formPerm,
      ([0, 2, 1] : List (Fin 3)).formPerm} : Finset (Perm (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; decide
  have h5 : ([0, 1, 2] : List (Fin 3)).formPerm ∉
      ({([0, 2, 1] : List (Fin 3)).formPerm} : Finset (Perm (Fin 3))) := by
    simp only [Finset.mem_singleton]; decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  rw [exc_def_s3_one.1, exc_def_s3_one.2,
    exc_def_s3_swap01.1, exc_def_s3_swap01.2,
    exc_def_s3_swap02.1, exc_def_s3_swap02.2,
    exc_def_s3_swap12.1, exc_def_s3_swap12.2,
    exc_def_s3_cyc012.1, exc_def_s3_cyc012.2,
    exc_def_s3_cyc021.1, exc_def_s3_cyc021.2]
  by_cases h11 : 1 = a ∧ 1 = b
  · simp only [eq_true h11, ite_true, add_assoc]
  · simp only [eq_false h11, ite_false, add_zero, zero_add, add_assoc]

/-- For $n = 3$, $\mathbf{X}_{1, 1} = t_{0, 1} + t_{0, 2} + t_{1, 2}$ in
$R[\mathfrak{S}_3]$. -/
theorem excedanceDeficiencySum_three_one_one (R : Type*) [Semiring R] :
    excedanceDeficiencySum R 3 1 1 =
      MonoidAlgebra.single (Equiv.swap 0 1) 1 +
        MonoidAlgebra.single (Equiv.swap 0 2) 1 +
        MonoidAlgebra.single (Equiv.swap 1 2) 1 := by
  rw [excedanceDeficiencySum_three_eq]
  norm_num

/-- For $n = 3$, $\mathbf{X}_{1, 2} = \mathrm{cyc}_{0, 2, 1}$ in $R[\mathfrak{S}_3]$. -/
theorem excedanceDeficiencySum_three_one_two (R : Type*) [Semiring R] :
    excedanceDeficiencySum R 3 1 2 =
      MonoidAlgebra.single (([0, 2, 1] : List (Fin 3)).formPerm) 1 := by
  rw [excedanceDeficiencySum_three_eq]
  norm_num

/-- For $n = 3$, $\mathbf{X}_{2, 1} = \mathrm{cyc}_{0, 1, 2}$ in $R[\mathfrak{S}_3]$. -/
theorem excedanceDeficiencySum_three_two_one (R : Type*) [Semiring R] :
    excedanceDeficiencySum R 3 2 1 =
      MonoidAlgebra.single (([0, 1, 2] : List (Fin 3)).formPerm) 1 := by
  rw [excedanceDeficiencySum_three_eq]
  norm_num

/-- Sharpness / non-symmetry contrast at $n = 3$: over any nontrivial semiring $R$,
$\mathbf{X}_{1, 2} \neq \mathbf{X}_{2, 1}$ even though they commute. -/
theorem excedanceDeficiencySum_three_one_two_ne_two_one (R : Type*) [Semiring R] [Nontrivial R] :
    excedanceDeficiencySum R 3 1 2 ≠ excedanceDeficiencySum R 3 2 1 := by
  intro h
  have hcoeff := congrArg (fun x ↦ x.coeff (([0, 2, 1] : List (Fin 3)).formPerm)) h
  rw [excedanceDeficiencySum_three_one_two, excedanceDeficiencySum_three_two_one] at hcoeff
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hcoeff
  have hne : ([0, 1, 2] : List (Fin 3)).formPerm ≠ ([0, 2, 1] : List (Fin 3)).formPerm := by
    decide
  rw [ite_true, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)] at hcoeff
  exact one_ne_zero hcoeff

/-- Dichotomy for $\mathbf{X}_{a, b}$ at $n = 3$: either $\mathbf{X}_{a, b} = 0$ or
$(a, b) \in \{(0, 0), (1, 1), (1, 2), (2, 1)\}$. -/
theorem excedanceDeficiencySum_three_cases (R : Type*) [Semiring R] (a b : ℕ) :
    excedanceDeficiencySum R 3 a b = 0 ∨
      (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  by_cases ha : 3 ≤ a
  · exact Or.inl (excedanceDeficiencySum_eq_zero_of_le_excedance R (by decide) ha)
  by_cases hb : 3 ≤ b
  · exact Or.inl (excedanceDeficiencySum_eq_zero_of_le_deficiency R (by decide) hb)
  rcases a with _ | _ | _ | a <;> [skip; skip; skip; omega]
  · rcases b with _ | _ | _ | b <;> [skip; skip; skip; omega]
    · right; left; exact ⟨rfl, rfl⟩
    · left; rw [excedanceDeficiencySum_three_eq]; norm_num
    · left; rw [excedanceDeficiencySum_three_eq]; norm_num
  · rcases b with _ | _ | _ | b <;> [skip; skip; skip; omega]
    · left; rw [excedanceDeficiencySum_three_eq]; norm_num
    · right; right; left; exact ⟨rfl, rfl⟩
    · right; right; right; left; exact ⟨rfl, rfl⟩
  · rcases b with _ | _ | _ | b <;> [skip; skip; skip; omega]
    · left; rw [excedanceDeficiencySum_three_eq]; norm_num
    · right; right; right; right; exact ⟨rfl, rfl⟩
    · exact Or.inl (excedanceDeficiencySum_eq_zero_of_add_gt R (by decide))

/-- The conjecture `ExcedanceDeficiencySumCommConjecture 0` holds unconditionally. -/
theorem excedanceDeficiencySumCommConjecture_zero :
    ExcedanceDeficiencySumCommConjecture 0 := by
  intro a b c d
  change excedanceDeficiencySum ℤ 0 a b * excedanceDeficiencySum ℤ 0 c d =
    excedanceDeficiencySum ℤ 0 c d * excedanceDeficiencySum ℤ 0 a b
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · rcases Nat.eq_zero_or_pos (c + d) with hcd | hcd
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hab
      obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hcd
      rfl
    · rw [excedanceDeficiencySum_eq_zero_of_add_gt ℤ hcd, mul_zero, zero_mul]
  · rw [excedanceDeficiencySum_eq_zero_of_add_gt ℤ hab, zero_mul, mul_zero]

/-- The conjecture `ExcedanceDeficiencySumCommConjecture 1` holds unconditionally. -/
theorem excedanceDeficiencySumCommConjecture_one :
    ExcedanceDeficiencySumCommConjecture 1 := by
  intro a b c d
  change excedanceDeficiencySum ℤ 1 a b * excedanceDeficiencySum ℤ 1 c d =
    excedanceDeficiencySum ℤ 1 c d * excedanceDeficiencySum ℤ 1 a b
  by_cases ha : 1 ≤ a
  · rw [excedanceDeficiencySum_eq_zero_of_le_excedance ℤ le_rfl ha, zero_mul, mul_zero]
  by_cases hb : 1 ≤ b
  · rw [excedanceDeficiencySum_eq_zero_of_le_deficiency ℤ le_rfl hb, zero_mul, mul_zero]
  by_cases hc : 1 ≤ c
  · rw [excedanceDeficiencySum_eq_zero_of_le_excedance ℤ le_rfl hc, mul_zero, zero_mul]
  by_cases hd : 1 ≤ d
  · rw [excedanceDeficiencySum_eq_zero_of_le_deficiency ℤ le_rfl hd, mul_zero, zero_mul]
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  have hc0 : c = 0 := by omega
  have hd0 : d = 0 := by omega
  subst ha0 hb0 hc0 hd0
  rfl

/-- The conjecture `ExcedanceDeficiencySumCommConjecture 2` holds unconditionally. -/
theorem excedanceDeficiencySumCommConjecture_two :
    ExcedanceDeficiencySumCommConjecture 2 := by
  rw [excedanceDeficiencySumCommConjecture_iff_card_eq]
  intro w a b c d
  congr 1
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, perm_fin_two_mul_comm]

/-- The conjecture `ExcedanceDeficiencySumCommConjecture 3` holds unconditionally. -/
theorem excedanceDeficiencySumCommConjecture_three :
    ExcedanceDeficiencySumCommConjecture 3 := by
  intro a b c d
  change excedanceDeficiencySum ℤ 3 a b * excedanceDeficiencySum ℤ 3 c d =
    excedanceDeficiencySum ℤ 3 c d * excedanceDeficiencySum ℤ 3 a b
  have hcomm11_12 :
      Commute (excedanceDeficiencySum ℤ 3 1 1) (excedanceDeficiencySum ℤ 3 1 2) := by
    rw [excedanceDeficiencySum_three_one_one, excedanceDeficiencySum_three_one_two]
    simp only [Commute, SemiconjBy, add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul]
    have h01 : Equiv.swap (0 : Fin 3) 1 * ([0, 2, 1] : List (Fin 3)).formPerm =
        ([0, 2, 1] : List (Fin 3)).formPerm * Equiv.swap 1 2 := by decide
    have h02 : Equiv.swap (0 : Fin 3) 2 * ([0, 2, 1] : List (Fin 3)).formPerm =
        ([0, 2, 1] : List (Fin 3)).formPerm * Equiv.swap 0 1 := by decide
    have h12 : Equiv.swap (1 : Fin 3) 2 * ([0, 2, 1] : List (Fin 3)).formPerm =
        ([0, 2, 1] : List (Fin 3)).formPerm * Equiv.swap 0 2 := by decide
    rw [h01, h02, h12]
    ac_rfl
  have hcomm11_21 :
      Commute (excedanceDeficiencySum ℤ 3 1 1) (excedanceDeficiencySum ℤ 3 2 1) := by
    rw [excedanceDeficiencySum_three_one_one, excedanceDeficiencySum_three_two_one]
    simp only [Commute, SemiconjBy, add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul]
    have h01 : Equiv.swap (0 : Fin 3) 1 * ([0, 1, 2] : List (Fin 3)).formPerm =
        ([0, 1, 2] : List (Fin 3)).formPerm * Equiv.swap 0 2 := by decide
    have h02 : Equiv.swap (0 : Fin 3) 2 * ([0, 1, 2] : List (Fin 3)).formPerm =
        ([0, 1, 2] : List (Fin 3)).formPerm * Equiv.swap 1 2 := by decide
    have h12 : Equiv.swap (1 : Fin 3) 2 * ([0, 1, 2] : List (Fin 3)).formPerm =
        ([0, 1, 2] : List (Fin 3)).formPerm * Equiv.swap 0 1 := by decide
    rw [h01, h02, h12]
    ac_rfl
  have hcomm12_21 :
      Commute (excedanceDeficiencySum ℤ 3 1 2) (excedanceDeficiencySum ℤ 3 2 1) := by
    rw [excedanceDeficiencySum_three_one_two, excedanceDeficiencySum_three_two_one]
    simp only [Commute, SemiconjBy, MonoidAlgebra.single_mul_single, one_mul]
    have hcyc : ([0, 2, 1] : List (Fin 3)).formPerm * ([0, 1, 2] : List (Fin 3)).formPerm =
        ([0, 1, 2] : List (Fin 3)).formPerm * ([0, 2, 1] : List (Fin 3)).formPerm := by decide
    rw [hcyc]
  rcases excedanceDeficiencySum_three_cases ℤ a b with
      hab0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases excedanceDeficiencySum_three_cases ℤ c d with
      hcd0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    first
    | (rw [hab0]; simp)
    | (rw [hcd0]; simp)
    | simp only [excedanceDeficiencySum_zero_zero, one_mul, mul_one]
    | exact hcomm11_12
    | exact hcomm11_12.symm
    | exact hcomm11_21
    | exact hcomm11_21.symm
    | exact hcomm12_21
    | exact hcomm12_21.symm

end SmallCases

end Equiv.Perm
