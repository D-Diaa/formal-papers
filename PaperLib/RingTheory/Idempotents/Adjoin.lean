module

public import PaperLib.RingTheory.Localization.RationalExtension
public import Mathlib.Algebra.Ring.Subring.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Adjoining Idempotents to a Subring

This module develops the subring $A[S] \le B$ generated over a subring $A \le B$ by a subset
$S \subseteq B$ (`Subring.adjoinIdempotents A S`) and its specialization $A[E(B)]$ to the set
$E(B) = \{e \in B \mid e^2 = e\}$ of all idempotents of $B$ (`Subring.adjoinAllIdempotents A`):

1. **Basic closure and lattice API**: containment `A ≤ A[S]`, `S ⊆ A[S]`, monotonicity in both
   arguments, fixed-point characterizations (`A[S] = A ↔ S ⊆ A`, `A[E(B)] = A ↔ E(B) ⊆ A`),
   idempotence of `adjoinIdempotents` and `adjoinAllIdempotents`, and stability when $B$ has no
   zero divisors.
2. **Orthogonal idempotent partition decomposition**: over a commutative ring $B$, if
   $S \subseteq E(B)$, every element $x \in A[S]$ is a finite orthogonal idempotent sum
   $x = \sum_{i=1}^n a_i f_i$ with $a_i \in A$ and pairwise orthogonal idempotents $f_i \in A[S]$
   summing to $1$ (`Subring.mem_adjoinIdempotents_iff_exists_orthogonal_sum`), and
   $A[E(B)] = \{\sum_{i=1}^n a_i e_i \mid n \in \mathbb{N},\; a_i \in A,\; e_i \in E(B)\}$
   (`Subring.mem_adjoinAllIdempotents_iff`).
3. **Concrete non-Baer example on $\mathbb{Z} \times \mathbb{Z}$**: the parity subring
   $P = \{(m, n) \in \mathbb{Z} \times \mathbb{Z} \mid 2 \mid m - n\}$ (`Subring.intProdParity`)
   is proper (`P ≠ ⊤`) and non-Baer (`¬ PaperLib.CommRing.IsBaer P`), yet adjoining all
   idempotents of $\mathbb{Z} \times \mathbb{Z}$ yields
   `Subring.adjoinAllIdempotents intProdParity = ⊤`, strictly enlarging $P$ to
   $\mathbb{Z} \times \mathbb{Z}$.

## Main declarations

- `Subring.adjoinIdempotents`, `Subring.adjoinIdempotents_def`,
  `Subring.adjoinAllIdempotents`, `Subring.adjoinAllIdempotents_def`.
- `Subring.le_adjoinIdempotents`, `Subring.subset_adjoinIdempotents`,
  `Subring.le_adjoinAllIdempotents`, `Subring.isIdempotentElem_mem_adjoinAllIdempotents`,
  `Subring.adjoinIdempotents_mono_left`, `Subring.adjoinIdempotents_mono_right`,
  `Subring.adjoinAllIdempotents_mono`, `Subring.adjoinIdempotents_eq_self`,
  `Subring.adjoinIdempotents_eq_self_iff`, `Subring.adjoinIdempotents_adjoinIdempotents`,
  `Subring.adjoinAllIdempotents_eq_self`, `Subring.adjoinAllIdempotents_eq_self_iff`,
  `Subring.adjoinAllIdempotents_adjoinAllIdempotents`, `Subring.adjoinAllIdempotents_top`,
  `Subring.adjoinAllIdempotents_eq_self_of_noZeroDivisors`.
- `Subring.mem_adjoinIdempotents_iff_exists_orthogonal_sum`,
  `Subring.mem_adjoinAllIdempotents_iff`.
- `Subring.intProdParity`, `Subring.intProdParity_def`, `Subring.mem_intProdParity_iff`,
  `Subring.intProdParity_ne_top`, `Subring.not_isBaer_intProdParity`,
  `Subring.adjoinAllIdempotents_intProdParity`, `Subring.lt_adjoinAllIdempotents_intProdParity`.
-/

@[expose] public section

namespace Subring

section General

variable {B : Type*} [Ring B]

/-- The subring $A[S] \le B$ generated over a subring $A \le B$ by a subset $S \subseteq B$
(equivalently, `A ⊔ Subring.closure S`). Although named for its primary use with sets of
idempotents, the definition places no idempotency restriction on $S$. -/
def adjoinIdempotents (A : Subring B) (S : Set B) : Subring B :=
  Subring.closure ((A : Set B) ∪ S)

/-- Definitional unfolding of `Subring.adjoinIdempotents`. -/
theorem adjoinIdempotents_def (A : Subring B) (S : Set B) :
    adjoinIdempotents A S = Subring.closure ((A : Set B) ∪ S) :=
  rfl

/-- The subring $A[E(B)] \le B$ generated over $A \le B$ by all idempotents of $B$. -/
def adjoinAllIdempotents (A : Subring B) : Subring B :=
  adjoinIdempotents A {e : B | IsIdempotentElem e}

/-- Definitional unfolding of `Subring.adjoinAllIdempotents`. -/
theorem adjoinAllIdempotents_def (A : Subring B) :
    adjoinAllIdempotents A = adjoinIdempotents A {e : B | IsIdempotentElem e} :=
  rfl

/-- Any subring $A \le B$ is contained in $A[S]$. -/
theorem le_adjoinIdempotents (A : Subring B) (S : Set B) : A ≤ adjoinIdempotents A S :=
  fun _ ha ↦ Subring.subset_closure (Or.inl ha)

/-- The adjoined subset $S \subseteq B$ is contained in $A[S]$. -/
theorem subset_adjoinIdempotents (A : Subring B) (S : Set B) :
    S ⊆ (adjoinIdempotents A S : Set B) :=
  fun _ hs ↦ Subring.subset_closure (Or.inr hs)

/-- Any subring $A \le B$ is contained in $A[E(B)]$. -/
theorem le_adjoinAllIdempotents (A : Subring B) : A ≤ adjoinAllIdempotents A :=
  le_adjoinIdempotents A _

/-- Every idempotent $e \in B$ belongs to $A[E(B)]$. -/
theorem isIdempotentElem_mem_adjoinAllIdempotents (A : Subring B) {e : B}
    (he : IsIdempotentElem e) : e ∈ adjoinAllIdempotents A :=
  subset_adjoinIdempotents A _ he

/-- Monotonicity of `adjoinIdempotents` in the base subring $A$. -/
theorem adjoinIdempotents_mono_left {A₁ A₂ : Subring B} (h : A₁ ≤ A₂) (S : Set B) :
    adjoinIdempotents A₁ S ≤ adjoinIdempotents A₂ S :=
  Subring.closure_mono (Set.union_subset_union_left S h)

/-- Monotonicity of `adjoinIdempotents` in the adjoined set $S$. -/
theorem adjoinIdempotents_mono_right (A : Subring B) {S₁ S₂ : Set B} (h : S₁ ⊆ S₂) :
    adjoinIdempotents A S₁ ≤ adjoinIdempotents A S₂ :=
  Subring.closure_mono (Set.union_subset_union_right (A : Set B) h)

/-- Monotonicity of `adjoinAllIdempotents` in the base subring $A$. -/
theorem adjoinAllIdempotents_mono {A₁ A₂ : Subring B} (h : A₁ ≤ A₂) :
    adjoinAllIdempotents A₁ ≤ adjoinAllIdempotents A₂ :=
  adjoinIdempotents_mono_left h _

/-- If $S \subseteq A$, then $A[S] = A$. -/
theorem adjoinIdempotents_eq_self {A : Subring B} {S : Set B} (hS : S ⊆ (A : Set B)) :
    adjoinIdempotents A S = A :=
  le_antisymm (Subring.closure_le.mpr (Set.union_subset subset_rfl hS))
    (le_adjoinIdempotents A S)

/-- $A[S] = A$ if and only if $S \subseteq A$. -/
theorem adjoinIdempotents_eq_self_iff (A : Subring B) (S : Set B) :
    adjoinIdempotents A S = A ↔ S ⊆ (A : Set B) :=
  ⟨fun h ↦ h ▸ subset_adjoinIdempotents A S, adjoinIdempotents_eq_self⟩

/-- Adjoining $S$ twice yields $A[S][S] = A[S]$. -/
theorem adjoinIdempotents_adjoinIdempotents (A : Subring B) (S : Set B) :
    adjoinIdempotents (adjoinIdempotents A S) S = adjoinIdempotents A S :=
  adjoinIdempotents_eq_self (subset_adjoinIdempotents A S)

/-- If every idempotent of $B$ already lies in $A$, then $A[E(B)] = A$. -/
theorem adjoinAllIdempotents_eq_self {A : Subring B}
    (h : ∀ e : B, IsIdempotentElem e → e ∈ A) : adjoinAllIdempotents A = A :=
  adjoinIdempotents_eq_self fun _ he ↦ h _ he

/-- $A[E(B)] = A$ if and only if every idempotent of $B$ lies in $A$. -/
theorem adjoinAllIdempotents_eq_self_iff (A : Subring B) :
    adjoinAllIdempotents A = A ↔ ∀ e : B, IsIdempotentElem e → e ∈ A :=
  adjoinIdempotents_eq_self_iff A _

/-- Adjoining all idempotents of $B$ is idempotent: $A[E(B)][E(B)] = A[E(B)]$. -/
theorem adjoinAllIdempotents_adjoinAllIdempotents (A : Subring B) :
    adjoinAllIdempotents (adjoinAllIdempotents A) = adjoinAllIdempotents A :=
  adjoinIdempotents_adjoinIdempotents A _

/-- The top subring $\top \le B$ is fixed by `adjoinAllIdempotents`. -/
@[simp]
theorem adjoinAllIdempotents_top : adjoinAllIdempotents (⊤ : Subring B) = ⊤ :=
  adjoinAllIdempotents_eq_self fun _ _ ↦ trivial

/-- In a ring with no zero divisors, every subring satisfies $A[E(B)] = A$. -/
theorem adjoinAllIdempotents_eq_self_of_noZeroDivisors [NoZeroDivisors B] (A : Subring B) :
    adjoinAllIdempotents A = A := by
  refine adjoinAllIdempotents_eq_self fun e he ↦ ?_
  have h0 : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rcases mul_eq_zero.mp h0 with rfl | h1
  · exact A.zero_mem
  · rw [sub_eq_zero.mp h1]
    exact A.one_mem

end General

section Commutative

variable {B : Type*} [CommRing B]

/-- For a subset $S \subseteq E(B)$ of idempotents in a commutative ring $B$, an element
$x \in B$ lies in $A[S]$ if and only if $x = \sum_{i=1}^n a_i f_i$ for some $a_i \in A$ and
pairwise orthogonal idempotents $f_i \in A[S]$ summing to $1$. -/
theorem mem_adjoinIdempotents_iff_exists_orthogonal_sum (A : Subring B) {S : Set B}
    (hS : ∀ e ∈ S, IsIdempotentElem e) {x : B} :
    x ∈ adjoinIdempotents A S ↔
      ∃ (n : ℕ) (a : Fin n → A) (f : Fin n → adjoinIdempotents A S),
        (∀ i, IsIdempotentElem (f i)) ∧
        (∀ i j, i ≠ j → f i * f j = 0) ∧
        (∑ i : Fin n, f i = 1) ∧
        x = ∑ i : Fin n, (a i : B) * (f i : B) := by
  classical
  let C := adjoinIdempotents A S
  let T : Subring B :=
    { carrier := {y : B | ∃ (n : ℕ) (a : Fin n → A) (f : Fin n → C),
        (∀ i, IsIdempotentElem (f i)) ∧
        (∀ i j, i ≠ j → f i * f j = 0) ∧
        (∑ i : Fin n, f i = 1) ∧
        y = ∑ i : Fin n, (a i : B) * (f i : B)}
      zero_mem' := ⟨1, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ IsIdempotentElem.one,
        fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, by simp, by simp⟩
      one_mem' := ⟨1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ IsIdempotentElem.one,
        fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, by simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨n, a, f, hf, horth, hsum, rfl⟩
        refine ⟨n, fun i ↦ -a i, f, hf, horth, hsum, ?_⟩
        simp [Finset.sum_neg_distrib]
      add_mem' := by
        rintro _ _ ⟨n₁, a₁, f₁, hf₁, horth₁, hsum₁, rfl⟩
          ⟨n₂, a₂, f₂, hf₂, horth₂, hsum₂, rfl⟩
        let e := finProdFinEquiv (m := n₁) (n := n₂)
        refine ⟨n₁ * n₂, fun k ↦ a₁ (e.symm k).1 + a₂ (e.symm k).2,
          fun k ↦ f₁ (e.symm k).1 * f₂ (e.symm k).2, ?_, ?_, ?_, ?_⟩
        · intro k
          exact (hf₁ _).mul_of_commute (Commute.all _ _) (hf₂ _)
        · intro k₁ k₂ hne
          have hpair : e.symm k₁ ≠ e.symm k₂ := fun h ↦ hne (e.symm.injective h)
          by_cases h1 : (e.symm k₁).1 = (e.symm k₂).1
          · have h2 : (e.symm k₁).2 ≠ (e.symm k₂).2 := fun h ↦ hpair (Prod.ext h1 h)
            calc f₁ (e.symm k₁).1 * f₂ (e.symm k₁).2 * (f₁ (e.symm k₂).1 * f₂ (e.symm k₂).2)
                = (f₁ (e.symm k₁).1 * f₁ (e.symm k₂).1) *
                    (f₂ (e.symm k₁).2 * f₂ (e.symm k₂).2) := by ring
              _ = 0 := by rw [horth₂ _ _ h2, mul_zero]
          · calc f₁ (e.symm k₁).1 * f₂ (e.symm k₁).2 * (f₁ (e.symm k₂).1 * f₂ (e.symm k₂).2)
                = (f₁ (e.symm k₁).1 * f₁ (e.symm k₂).1) *
                    (f₂ (e.symm k₁).2 * f₂ (e.symm k₂).2) := by ring
              _ = 0 := by rw [horth₁ _ _ h1, zero_mul]
        · rw [Equiv.sum_comp e.symm (fun p : Fin n₁ × Fin n₂ ↦ f₁ p.1 * f₂ p.2)]
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, hsum₂, mul_one]
          exact hsum₁
        · rw [Equiv.sum_comp e.symm (fun p : Fin n₁ × Fin n₂ ↦
            ((a₁ p.1 + a₂ p.2 : A) : B) * ((f₁ p.1 * f₂ p.2 : C) : B))]
          rw [Fintype.sum_prod_type]
          have hsum₁B : ∑ i : Fin n₁, (f₁ i : B) = 1 := by
            have := congrArg Subtype.val hsum₁; simpa using this
          have hsum₂B : ∑ j : Fin n₂, (f₂ j : B) = 1 := by
            have := congrArg Subtype.val hsum₂; simpa using this
          calc (∑ i : Fin n₁, (a₁ i : B) * (f₁ i : B)) +
                (∑ j : Fin n₂, (a₂ j : B) * (f₂ j : B))
              = (∑ i : Fin n₁, (a₁ i : B) * (f₁ i : B)) * (∑ j : Fin n₂, (f₂ j : B)) +
                (∑ i : Fin n₁, (f₁ i : B)) * (∑ j : Fin n₂, (a₂ j : B) * (f₂ j : B)) := by
                  rw [hsum₁B, hsum₂B, mul_one, one_mul]
            _ = (∑ i : Fin n₁, ∑ j : Fin n₂, (a₁ i : B) * (f₁ i : B) * (f₂ j : B)) +
                (∑ i : Fin n₁, ∑ j : Fin n₂, (f₁ i : B) * ((a₂ j : B) * (f₂ j : B))) := by
                  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
            _ = ∑ i : Fin n₁, ∑ j : Fin n₂,
                  ((a₁ i : B) + (a₂ j : B)) * ((f₁ i : B) * (f₂ j : B)) := by
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro i _
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
      mul_mem' := by
        rintro _ _ ⟨n₁, a₁, f₁, hf₁, horth₁, hsum₁, rfl⟩
          ⟨n₂, a₂, f₂, hf₂, horth₂, hsum₂, rfl⟩
        let e := finProdFinEquiv (m := n₁) (n := n₂)
        refine ⟨n₁ * n₂, fun k ↦ a₁ (e.symm k).1 * a₂ (e.symm k).2,
          fun k ↦ f₁ (e.symm k).1 * f₂ (e.symm k).2, ?_, ?_, ?_, ?_⟩
        · intro k
          exact (hf₁ _).mul_of_commute (Commute.all _ _) (hf₂ _)
        · intro k₁ k₂ hne
          have hpair : e.symm k₁ ≠ e.symm k₂ := fun h ↦ hne (e.symm.injective h)
          by_cases h1 : (e.symm k₁).1 = (e.symm k₂).1
          · have h2 : (e.symm k₁).2 ≠ (e.symm k₂).2 := fun h ↦ hpair (Prod.ext h1 h)
            calc f₁ (e.symm k₁).1 * f₂ (e.symm k₁).2 * (f₁ (e.symm k₂).1 * f₂ (e.symm k₂).2)
                = (f₁ (e.symm k₁).1 * f₁ (e.symm k₂).1) *
                    (f₂ (e.symm k₁).2 * f₂ (e.symm k₂).2) := by ring
              _ = 0 := by rw [horth₂ _ _ h2, mul_zero]
          · calc f₁ (e.symm k₁).1 * f₂ (e.symm k₁).2 * (f₁ (e.symm k₂).1 * f₂ (e.symm k₂).2)
                = (f₁ (e.symm k₁).1 * f₁ (e.symm k₂).1) *
                    (f₂ (e.symm k₁).2 * f₂ (e.symm k₂).2) := by ring
              _ = 0 := by rw [horth₁ _ _ h1, zero_mul]
        · rw [Equiv.sum_comp e.symm (fun p : Fin n₁ × Fin n₂ ↦ f₁ p.1 * f₂ p.2)]
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, hsum₂, mul_one]
          exact hsum₁
        · rw [Equiv.sum_comp e.symm (fun p : Fin n₁ × Fin n₂ ↦
            ((a₁ p.1 * a₂ p.2 : A) : B) * ((f₁ p.1 * f₂ p.2 : C) : B))]
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          simp only [Subring.coe_mul]
          ring }
  constructor
  · intro hx
    have hle : C ≤ T := by
      dsimp only [C]
      rw [adjoinIdempotents_def, Subring.closure_le]
      rintro y (hyA | hyS)
      · exact ⟨1, fun _ ↦ ⟨y, hyA⟩, fun _ ↦ 1, fun _ ↦ IsIdempotentElem.one,
          fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, by simp, by simp⟩
      · let eC : C := ⟨y, subset_adjoinIdempotents A S hyS⟩
        have heC : IsIdempotentElem eC := Subtype.ext (hS y hyS)
        refine ⟨2, ![1, 0], ![eC, 1 - eC], ?_, ?_, ?_, ?_⟩
        · intro i
          fin_cases i
          · exact heC
          · exact heC.one_sub
        · intro i j hij
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · simp [mul_sub, heC.eq]
          · simp [sub_mul, heC.eq]
          · exact (hij rfl).elim
        · simp [Fin.sum_univ_two]
        · simp [Fin.sum_univ_two, eC]
    exact hle hx
  · rintro ⟨n, a, f, -, -, -, rfl⟩
    exact sum_mem fun i _ ↦ C.mul_mem (le_adjoinIdempotents A S (a i).2) (f i).2

/-- Characterization of `Subring.adjoinAllIdempotents A` over a commutative ring $B$: an element
$x \in B$ belongs to $A[E(B)]$ if and only if $x = \sum_{i=1}^n a_i e_i$ for some
$n \in \mathbb{N}$, $a_i \in A$, and idempotents $e_i \in E(B)$. -/
theorem mem_adjoinAllIdempotents_iff (A : Subring B) {x : B} :
    x ∈ adjoinAllIdempotents A ↔
      ∃ (n : ℕ) (a : Fin n → A) (e : Fin n → B),
        (∀ i, IsIdempotentElem (e i)) ∧ x = ∑ i : Fin n, (a i : B) * e i := by
  constructor
  · intro hx
    obtain ⟨n, a, f, hf, -, -, rfl⟩ :=
      (mem_adjoinIdempotents_iff_exists_orthogonal_sum A (fun _ he ↦ he)).mp hx
    exact ⟨n, a, fun i ↦ (f i : B), fun i ↦ congrArg Subtype.val (hf i), rfl⟩
  · rintro ⟨n, a, e, he, rfl⟩
    exact sum_mem fun i _ ↦
      (adjoinAllIdempotents A).mul_mem (le_adjoinIdempotents A _ (a i).2)
        (subset_adjoinIdempotents A _ (he i))

end Commutative

section ParityWitness

/-- The parity subring $\{(m, n) \in \mathbb{Z} \times \mathbb{Z} \mid 2 \mid m - n\}$ of
$\mathbb{Z} \times \mathbb{Z}$. -/
def intProdParity : Subring (ℤ × ℤ) where
  carrier := {p : ℤ × ℤ | 2 ∣ p.1 - p.2}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by
    rintro ⟨m, n⟩ h
    change 2 ∣ -m - -n
    simpa [show -m - -n = -(m - n) by ring] using h.neg_right
  add_mem' := by
    rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h₁ h₂
    change 2 ∣ m₁ + m₂ - (n₁ + n₂)
    rw [show m₁ + m₂ - (n₁ + n₂) = (m₁ - n₁) + (m₂ - n₂) by ring]
    exact dvd_add h₁ h₂
  mul_mem' := by
    rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h₁ h₂
    change 2 ∣ m₁ * m₂ - n₁ * n₂
    rw [show m₁ * m₂ - n₁ * n₂ = (m₁ - n₁) * m₂ + n₁ * (m₂ - n₂) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h₁ m₂) (dvd_mul_of_dvd_right h₂ n₁)

/-- Definitional carrier equality for `Subring.intProdParity`. -/
theorem intProdParity_def :
    (intProdParity : Set (ℤ × ℤ)) = {p : ℤ × ℤ | 2 ∣ p.1 - p.2} :=
  rfl

/-- Membership characterization for `Subring.intProdParity`. -/
@[simp, grind =]
theorem mem_intProdParity_iff {p : ℤ × ℤ} : p ∈ intProdParity ↔ 2 ∣ p.1 - p.2 :=
  Iff.rfl

/-- `Subring.intProdParity` is a proper subring of $\mathbb{Z} \times \mathbb{Z}$. -/
theorem intProdParity_ne_top : intProdParity ≠ ⊤ := by
  intro h
  have hmem : ((1, 0) : ℤ × ℤ) ∈ intProdParity := h ▸ trivial
  rw [mem_intProdParity_iff] at hmem
  norm_num at hmem

/-- `Subring.intProdParity` is not a commutative Baer ring. -/
theorem not_isBaer_intProdParity : ¬ PaperLib.CommRing.IsBaer intProdParity := by
  intro hbaer
  let x₂₀ : intProdParity := ⟨(2, 0), by simp⟩
  obtain ⟨e, he_idem, he_char⟩ := (PaperLib.CommRing.isBaer_iff.mp hbaer) {x₂₀}
  have he1 : (e : ℤ × ℤ).1 = 0 ∨ (e : ℤ × ℤ).1 = 1 := by
    have hmul : (e : ℤ × ℤ).1 * ((e : ℤ × ℤ).1 - 1) = 0 := by
      have hsq : (e : ℤ × ℤ).1 * (e : ℤ × ℤ).1 = (e : ℤ × ℤ).1 :=
        congrArg (fun p : ℤ × ℤ ↦ p.1) (congrArg Subtype.val he_idem.eq)
      linear_combination hsq
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have he2 : (e : ℤ × ℤ).2 = 0 ∨ (e : ℤ × ℤ).2 = 1 := by
    have hmul : (e : ℤ × ℤ).2 * ((e : ℤ × ℤ).2 - 1) = 0 := by
      have hsq : (e : ℤ × ℤ).2 * (e : ℤ × ℤ).2 = (e : ℤ × ℤ).2 :=
        congrArg (fun p : ℤ × ℤ ↦ p.2) (congrArg Subtype.val he_idem.eq)
      linear_combination hsq
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have he_par : 2 ∣ (e : ℤ × ℤ).1 - (e : ℤ × ℤ).2 := mem_intProdParity_iff.mp e.2
  rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
  · let y₀₂ : intProdParity := ⟨(0, 2), by simp⟩
    have hy_ann : ∀ s ∈ ({x₂₀} : Set intProdParity), y₀₂ * s = 0 := by
      rintro s rfl
      ext <;> simp [y₀₂, x₂₀]
    have hye : y₀₂ * e = y₀₂ := (he_char y₀₂).mp hy_ann
    have h02 : (0 : ℤ) = 2 := by
      simpa [y₀₂, h2] using congrArg (fun p : intProdParity ↦ (p : ℤ × ℤ).2) hye
    norm_num at h02
  · rw [h1, h2] at he_par
    norm_num at he_par
  · rw [h1, h2] at he_par
    norm_num at he_par
  · have h1_ann : ∀ s ∈ ({x₂₀} : Set intProdParity), (1 : intProdParity) * s = 0 :=
      (he_char 1).mpr (by
        ext
        · simpa using h1
        · simpa using h2)
    have hx0 := h1_ann x₂₀ (Set.mem_singleton x₂₀)
    have h20 : (2 : ℤ) = 0 := by
      simpa [x₂₀] using congrArg (fun p : intProdParity ↦ (p : ℤ × ℤ).1) hx0
    norm_num at h20

/-- Adjoining all idempotents of $\mathbb{Z} \times \mathbb{Z}$ to `Subring.intProdParity` yields
the whole ring $\mathbb{Z} \times \mathbb{Z}$. -/
theorem adjoinAllIdempotents_intProdParity : adjoinAllIdempotents intProdParity = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨m, n⟩ _
  have hmm : ((m, m) : ℤ × ℤ) ∈ adjoinAllIdempotents intProdParity :=
    le_adjoinAllIdempotents intProdParity (by simp)
  have hnn : ((n, n) : ℤ × ℤ) ∈ adjoinAllIdempotents intProdParity :=
    le_adjoinAllIdempotents intProdParity (by simp)
  have he1 : ((1, 0) : ℤ × ℤ) ∈ adjoinAllIdempotents intProdParity :=
    isIdempotentElem_mem_adjoinAllIdempotents intProdParity (by ext <;> norm_num)
  have he2 : ((0, 1) : ℤ × ℤ) ∈ adjoinAllIdempotents intProdParity :=
    isIdempotentElem_mem_adjoinAllIdempotents intProdParity (by ext <;> norm_num)
  have hsum : ((m, m) : ℤ × ℤ) * (1, 0) + (n, n) * (0, 1) = (m, n) := by
    ext <;> simp
  exact hsum ▸ (adjoinAllIdempotents intProdParity).add_mem
    ((adjoinAllIdempotents intProdParity).mul_mem hmm he1)
    ((adjoinAllIdempotents intProdParity).mul_mem hnn he2)

/-- `Subring.adjoinAllIdempotents` strictly enlarges `Subring.intProdParity`. -/
theorem lt_adjoinAllIdempotents_intProdParity :
    intProdParity < adjoinAllIdempotents intProdParity :=
  lt_of_le_of_ne (le_adjoinAllIdempotents intProdParity) fun h ↦
    intProdParity_ne_top (h.trans adjoinAllIdempotents_intProdParity)

end ParityWitness

end Subring
