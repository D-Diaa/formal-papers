module

public import PaperLib.NumberTheory.LocalField.IwahoriSymmetricOrbit

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Combinatorial Invariants for Iwahori Local Stabilizer Densities

This module defines the combinatorial invariants appearing in the Hironaka--Sato formula for local
stabilizer densities on monomial symmetric representatives $S(\sigma, h, \varepsilon)$ over a
nonarchimedean local field $F$:

1. **Involution and inversion counts**: fixed-point count $c_1(\sigma)$, transposition-pair count
   $c_2(\sigma)$, exponent inversion count $\tau(h)$, permutation inversion count $t(\sigma, h)$,
   and the total density exponent $c(\sigma, h)$.
2. **Sorted level-set partition**: distinct sorted exponent values $\lambda_0 < \cdots < \lambda_r$,
   level sets $I_l$, tail sets $I^{(l)}$, triangular counts $n(l)$, level steps $\nu_l$, the
   telescoping identity $\sum_l \nu_l n(l) = \sum_{i \le j} \min(h_i, h_j)$, and the
   level-partition decomposition of $c(\sigma, h)$.
3. **Shift and block-reduction recurrences**: behavior of $c(\sigma, h)$ under uniform constant
   shifts $h \mapsto h + c$ and under erasing either a maximal zero fixed point $p$ or a maximal
   zero transposition pair $\{\sigma(p), p\}$.

All results are proved under standard Lean axioms.
-/

public section

open scoped ValuativeRel

namespace IsNonarchimedeanLocalField

section InvariantsAndLevelPartition

/-- Number of fixed points $c_1(\sigma) = \#\{i \in \mathrm{Fin}\,n \mid \sigma(i) = i\}$ of an
involution $\sigma \in \mathfrak{S}_n$. -/
def iwahoriFixedCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = i).card

theorem iwahoriFixedCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    iwahoriFixedCount σ = (Finset.univ.filter fun i : Fin n ↦ σ i = i).card := by rfl

@[simp]
theorem iwahoriFixedCount_one (n : ℕ) : iwahoriFixedCount (1 : Equiv.Perm (Fin n)) = n := by
  simp [iwahoriFixedCount_def]

/-- Number of transposition pairs $c_2(\sigma) = \frac{1}{2} \#\{i \in \mathrm{Fin}\,n \mid
\sigma(i) \neq i\}$ of an involution $\sigma \in \mathfrak{S}_n$. -/
def iwahoriPairCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i).card / 2

theorem iwahoriPairCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    iwahoriPairCount σ = (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i).card / 2 := by rfl

@[simp]
theorem iwahoriPairCount_one (n : ℕ) : iwahoriPairCount (1 : Equiv.Perm (Fin n)) = 0 := by
  simp [iwahoriPairCount_def]

private theorem perm_invol_apply {α : Type*} {σ : Equiv.Perm α} (hσ : σ * σ = 1) (i : α) :
    σ (σ i) = i := Equiv.Perm.ext_iff.mp hσ i

private theorem card_ne_eq_two_mul_card_lt {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ * σ = 1) :
    (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i).card =
      2 * (Finset.univ.filter fun i : Fin n ↦ i < σ i).card := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ i < σ i)
      (Finset.univ.filter fun i : Fin n ↦ σ i < i) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i) =
      (Finset.univ.filter fun i : Fin n ↦ i < σ i) ∪
        (Finset.univ.filter fun i : Fin n ↦ σ i < i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [ne_comm]; exact ne_iff_lt_or_gt (a := i) (b := σ i)
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i < σ i).card =
      (Finset.univ.filter fun i : Fin n ↦ σ i < i).card :=
    Finset.card_bij (fun i _ ↦ σ i)
      (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [perm_invol_apply hσ i]; exact (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [perm_invol_apply hσ j]; exact (Finset.mem_filter.mp hj).2⟩,
        perm_invol_apply hσ j⟩)
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← hbij, two_mul]

theorem iwahoriPairCount_eq_card_lt {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ * σ = 1) :
    iwahoriPairCount σ = (Finset.univ.filter fun i : Fin n ↦ i < σ i).card := by
  rw [iwahoriPairCount_def, card_ne_eq_two_mul_card_lt hσ, Nat.mul_div_right _ zero_lt_two]

theorem two_mul_iwahoriPairCount_eq_card_ne {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ * σ = 1) :
    2 * iwahoriPairCount σ = (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i).card := by
  rw [iwahoriPairCount_eq_card_lt hσ, card_ne_eq_two_mul_card_lt hσ]

theorem iwahoriFixedCount_add_two_mul_iwahoriPairCount {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ * σ = 1) : iwahoriFixedCount σ + 2 * iwahoriPairCount σ = n := by
  rw [iwahoriFixedCount_def, two_mul_iwahoriPairCount_eq_card_ne hσ]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
    show (Finset.univ.filter fun i : Fin n ↦ σ i = i) ∪
      (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i) = Finset.univ by ext i; simp [em],
    Finset.card_fin]

/-- Exponent inversion count $\tau(h) = \#\{(i, j) \in (\mathrm{Fin}\,n)^2 \mid j < i \land
h_j < h_i\}$. -/
def iwahoriExpInvCount {n : ℕ} (h : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1 ∧ h p.2 < h p.1).card

theorem iwahoriExpInvCount_def {n : ℕ} (h : Fin n → ℤ) :
    iwahoriExpInvCount h =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1 ∧ h p.2 < h p.1).card := by rfl

@[simp]
theorem iwahoriExpInvCount_const {n : ℕ} (c : ℤ) :
    iwahoriExpInvCount (fun _ : Fin n ↦ c) = 0 := by simp [iwahoriExpInvCount_def]

/-- Permutation inversion count $t(\sigma, h) = \#\{(i, j) \in (\mathrm{Fin}\,n)^2 \mid
h_i = h_j \land i < j < \sigma(i) \land \sigma(j) < \sigma(i)\}$. -/
def iwahoriPermInvCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦
    h p.1 = h p.2 ∧ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card

theorem iwahoriPermInvCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) :
    iwahoriPermInvCount σ h =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        h p.1 = h p.2 ∧ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card := by rfl

@[simp]
theorem iwahoriPermInvCount_one {n : ℕ} (h : Fin n → ℤ) :
    iwahoriPermInvCount (1 : Equiv.Perm (Fin n)) h = 0 := by
  rw [iwahoriPermInvCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ _ ⟨_, h1, h2, _⟩; exact lt_asymm h1 (by simpa using h2)

/-- Exponent $c(\sigma, h) = -\frac{n(n-1)}{2} + \tau(h) + t(\sigma, h) + c_2(\sigma) +
\sum_{i \le j} \min(h_i, h_j)$ in the Hironaka--Sato local density formula. -/
def iwahoriDensityExponent {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) : ℤ :=
  -((n * (n - 1) / 2 : ℕ) : ℤ) + (iwahoriExpInvCount h : ℤ) +
    (iwahoriPermInvCount σ h : ℤ) + (iwahoriPairCount σ : ℤ) +
    ∑ p : UpperIdx n, min (h p.1.1) (h p.1.2)

theorem iwahoriDensityExponent_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) :
    iwahoriDensityExponent σ h =
      -((n * (n - 1) / 2 : ℕ) : ℤ) + (iwahoriExpInvCount h : ℤ) +
        (iwahoriPermInvCount σ h : ℤ) + (iwahoriPairCount σ : ℤ) +
        ∑ p : UpperIdx n, min (h p.1.1) (h p.1.2) := by rfl

@[simp]
theorem iwahoriDensityExponent_zero (σ : Equiv.Perm (Fin 0)) (h : Fin 0 → ℤ) :
    iwahoriDensityExponent σ h = 0 := by
  have : IsEmpty (UpperIdx 0) := Fintype.card_eq_zero_iff.mp (card_upperIdx 0)
  have h1 : σ = 1 := Subsingleton.elim _ _; subst h1
  rw [iwahoriDensityExponent_def, iwahoriExpInvCount_def]; simp [Finset.univ_eq_empty]

/-- Shifting `h` by a constant `c : ℤ` adds `c * (n * (n + 1) / 2)` to
`iwahoriDensityExponent σ h`. -/
theorem iwahoriDensityExponent_add_const {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ)
    (c : ℤ) :
    iwahoriDensityExponent σ (fun i ↦ h i + c) =
      iwahoriDensityExponent σ h + c * ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  have hexp : iwahoriExpInvCount (fun i ↦ h i + c) = iwahoriExpInvCount h := by
    simp [iwahoriExpInvCount_def]
  have hperm : iwahoriPermInvCount σ (fun i ↦ h i + c) = iwahoriPermInvCount σ h := by
    simp [iwahoriPermInvCount_def]
  have hmin : ∀ p : UpperIdx n, min (h p.1.1 + c) (h p.1.2 + c) = min (h p.1.1) (h p.1.2) + c :=
    fun p ↦ by omega
  rw [iwahoriDensityExponent_def, iwahoriDensityExponent_def, hexp, hperm]
  simp_rw [hmin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_upperIdx,
    nsmul_eq_mul]
  ring

/-- Distinct sorted exponent values $\lambda_0 < \lambda_1 < \cdots < \lambda_r$ of $h$. -/
noncomputable def iwahoriSortedValues {n : ℕ} (h : Fin n → ℤ) :
    Fin (Finset.univ.image h).card ↪o ℤ := (Finset.univ.image h).orderEmbOfFin rfl

theorem iwahoriSortedValues_def {n : ℕ} (h : Fin n → ℤ) :
    iwahoriSortedValues h = (Finset.univ.image h).orderEmbOfFin rfl := by rfl

/-- Level set $I_l = \{i \in \mathrm{Fin}\,n \mid h_i = \lambda_l\}$. -/
noncomputable def iwahoriLevelPart {n : ℕ} (h : Fin n → ℤ)
    (l : Fin (Finset.univ.image h).card) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ h i = iwahoriSortedValues h l

theorem iwahoriLevelPart_def {n : ℕ} (h : Fin n → ℤ) (l : Fin (Finset.univ.image h).card) :
    iwahoriLevelPart h l = Finset.univ.filter fun i : Fin n ↦ h i = iwahoriSortedValues h l := by
  rfl

@[simp, grind =]
theorem mem_iwahoriLevelPart_iff {n : ℕ} {h : Fin n → ℤ}
    {l : Fin (Finset.univ.image h).card} {i : Fin n} :
    i ∈ iwahoriLevelPart h l ↔ h i = iwahoriSortedValues h l := by simp [iwahoriLevelPart_def]

/-- Tail set $I^{(l)} = \{i \in \mathrm{Fin}\,n \mid \lambda_l \le h_i\}$. -/
noncomputable def iwahoriTailPart {n : ℕ} (h : Fin n → ℤ)
    (l : Fin (Finset.univ.image h).card) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ iwahoriSortedValues h l ≤ h i

theorem iwahoriTailPart_def {n : ℕ} (h : Fin n → ℤ) (l : Fin (Finset.univ.image h).card) :
    iwahoriTailPart h l = Finset.univ.filter fun i : Fin n ↦ iwahoriSortedValues h l ≤ h i := by
  rfl

@[simp, grind =]
theorem mem_iwahoriTailPart_iff {n : ℕ} {h : Fin n → ℤ}
    {l : Fin (Finset.univ.image h).card} {i : Fin n} :
    i ∈ iwahoriTailPart h l ↔ iwahoriSortedValues h l ≤ h i := by simp [iwahoriTailPart_def]

/-- Tail triangular number $n(l) = n^{(l)}(n^{(l)} + 1)/2$ where $n^{(l)} = |I^{(l)}|$. -/
noncomputable def iwahoriTailTriangular {n : ℕ} (h : Fin n → ℤ)
    (l : Fin (Finset.univ.image h).card) : ℕ :=
  (iwahoriTailPart h l).card * ((iwahoriTailPart h l).card + 1) / 2

theorem iwahoriTailTriangular_def {n : ℕ} (h : Fin n → ℤ) (l : Fin (Finset.univ.image h).card) :
    iwahoriTailTriangular h l =
      (iwahoriTailPart h l).card * ((iwahoriTailPart h l).card + 1) / 2 := by rfl

/-- Level step $\nu_0 = \lambda_0$, $\nu_l = \lambda_l - \lambda_{l-1}$ ($l \ge 1$). -/
noncomputable def iwahoriLevelStep {n : ℕ} (h : Fin n → ℤ)
    (l : Fin (Finset.univ.image h).card) : ℤ :=
  if l.val = 0 then iwahoriSortedValues h l
  else iwahoriSortedValues h l - iwahoriSortedValues h ⟨l.val - 1, by omega⟩

theorem iwahoriLevelStep_def {n : ℕ} (h : Fin n → ℤ) (l : Fin (Finset.univ.image h).card) :
    iwahoriLevelStep h l = if l.val = 0 then iwahoriSortedValues h l
      else iwahoriSortedValues h l - iwahoriSortedValues h ⟨l.val - 1, by omega⟩ := by rfl

@[simp]
theorem iwahoriLevelStep_zero {n : ℕ} (h : Fin n → ℤ) (h0 : 0 < (Finset.univ.image h).card) :
    iwahoriLevelStep h ⟨0, h0⟩ = iwahoriSortedValues h ⟨0, h0⟩ := by simp [iwahoriLevelStep_def]

private theorem exists_iwahoriSortedValues_eq {n : ℕ} {h : Fin n → ℤ} {x : ℤ}
    (hx : x ∈ Finset.univ.image h) : ∃ l, iwahoriSortedValues h l = x := by
  have hsurj : Finset.univ.image (iwahoriSortedValues h) = Finset.univ.image h :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun l _ ↦ Finset.orderEmbOfFin_mem _ rfl l)
      (by rw [Finset.card_image_of_injective _ (iwahoriSortedValues h).injective, Finset.card_fin])
  rw [← hsurj] at hx; obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hx; exact ⟨l, hl⟩

theorem iwahoriExpInvCount_eq_level_sum {n : ℕ} (h : Fin n → ℤ) :
    iwahoriExpInvCount h =
      ∑ l : Fin (Finset.univ.image h).card,
        ((iwahoriLevelPart h l ×ˢ
          (Finset.univ.filter fun j : Fin n ↦ ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
            fun p : Fin n × Fin n ↦ p.2 < p.1).card := by
  have hpart : (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 < p.1 ∧ h p.2 < h p.1) =
      Finset.univ.biUnion fun l : Fin (Finset.univ.image h).card ↦
        (iwahoriLevelPart h l ×ˢ
          (Finset.univ.filter fun j : Fin n ↦ ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
            fun p : Fin n × Fin n ↦ p.2 < p.1 := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product,
      iwahoriLevelPart]
    refine ⟨fun ⟨hji, hlt⟩ ↦ ?_, fun ⟨l, ⟨⟨hi, k, hkl, hj⟩, hji⟩⟩ ↦
      ⟨hji, by rw [hj, hi]; exact (iwahoriSortedValues h).strictMono hkl⟩⟩
    obtain ⟨li, hli⟩ := exists_iwahoriSortedValues_eq
      (Finset.mem_image_of_mem h (Finset.mem_univ i))
    obtain ⟨lj, hlj⟩ := exists_iwahoriSortedValues_eq
      (Finset.mem_image_of_mem h (Finset.mem_univ j))
    exact ⟨li, ⟨⟨hli.symm, lj, (iwahoriSortedValues h).lt_iff_lt.mp (by rw [hlj, hli]; exact hlt),
      hlj.symm⟩, hji⟩⟩
  rw [iwahoriExpInvCount_def, hpart, Finset.card_biUnion fun l₁ _ l₂ _ hne ↦
    Finset.disjoint_left.mpr fun ⟨i, j⟩ h₁ h₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, iwahoriLevelPart] at h₁ h₂
      exact hne ((iwahoriSortedValues h).injective (h₁.1.1.2.symm.trans h₂.1.1.2))]

theorem iwahoriPermInvCount_eq_level_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) :
    iwahoriPermInvCount σ h =
      ∑ l : Fin (Finset.univ.image h).card,
        ((iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
          fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card := by
  have hpart : (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ h p.1 = h p.2 ∧ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1) =
      Finset.univ.biUnion fun l : Fin (Finset.univ.image h).card ↦
        (iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
          fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1 := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product,
      iwahoriLevelPart]
    refine ⟨fun ⟨heq, h1, h2, h3⟩ ↦ ?_, fun ⟨l, ⟨⟨hi, hj⟩, h1, h2, h3⟩⟩ ↦
      ⟨hi.trans hj.symm, h1, h2, h3⟩⟩
    obtain ⟨l, hl⟩ := exists_iwahoriSortedValues_eq (Finset.mem_image_of_mem h (Finset.mem_univ i))
    exact ⟨l, ⟨⟨hl.symm, heq ▸ hl.symm⟩, h1, h2, h3⟩⟩
  rw [iwahoriPermInvCount_def, hpart, Finset.card_biUnion fun l₁ _ l₂ _ hne ↦
    Finset.disjoint_left.mpr fun ⟨i, j⟩ h₁ h₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, iwahoriLevelPart] at h₁ h₂
      exact hne ((iwahoriSortedValues h).injective (h₁.1.1.2.symm.trans h₂.1.1.2))]

private theorem card_upperIdx_filter (n : ℕ) (S : Finset (Fin n)) :
    (Finset.univ.filter fun p : UpperIdx n ↦ p.1.1 ∈ S ∧ p.1.2 ∈ S).card =
      S.card * (S.card + 1) / 2 := by
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  rw [← card_upperIdx S.card]
  refine (Finset.card_bij (fun p _ ↦ ⟨((e p.1.1).1, (e p.1.2).1), e.monotone p.2⟩)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e p.1.1).2, (e p.1.2).2⟩)
    (fun a _ b _ hab ↦ Subtype.ext (Prod.ext
      (e.injective (Subtype.ext (congrArg (fun x : UpperIdx n ↦ x.1.1) hab)))
      (e.injective (Subtype.ext (congrArg (fun x : UpperIdx n ↦ x.1.2) hab)))))
    (fun q hq ↦ let hq' := (Finset.mem_filter.mp hq).2
      ⟨⟨(e.symm ⟨q.1.1, hq'.1⟩, e.symm ⟨q.1.2, hq'.2⟩), e.symm.monotone q.2⟩,
        Finset.mem_univ _, by ext <;> simp⟩)).symm

private theorem sum_iwahoriLevelStep_prefix {n : ℕ} (h : Fin n → ℤ)
    (l₀ : Fin (Finset.univ.image h).card) :
    (∑ l : Fin (Finset.univ.image h).card,
      if l ≤ l₀ then iwahoriLevelStep h l else 0) = iwahoriSortedValues h l₀ := by
  rcases l₀ with ⟨k, hk⟩; induction k with
  | zero =>
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp [iwahoriLevelStep]
    · intro b _ hb
      have hlt : (⟨0, hk⟩ : Fin _) < b :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hb (Fin.ext h0))
      simp [Fin.not_le.mpr hlt]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  | succ k ih =>
    have hk0 : k < (Finset.univ.image h).card := by omega
    have hsplit : ∀ l : Fin (Finset.univ.image h).card,
        (if l ≤ ⟨k + 1, hk⟩ then iwahoriLevelStep h l else 0) =
        (if l ≤ ⟨k, hk0⟩ then iwahoriLevelStep h l else 0) +
          (if l = ⟨k + 1, hk⟩ then iwahoriLevelStep h l else 0) := fun l ↦ by
      by_cases hle : l ≤ ⟨k, hk0⟩ <;> by_cases heq : l = ⟨k + 1, hk⟩
      · have : l.val ≤ k := hle; rw [heq] at this; dsimp at this; omega
      · simp [hle, heq, le_trans hle (Fin.mk_le_mk.mpr (Nat.le_succ k))]
      · subst heq; simp [hle]
      · have hnot : ¬ (l ≤ ⟨k + 1, hk⟩) := fun h1 ↦ heq (Fin.ext (by
          have h1' : l.val ≤ k + 1 := h1
          have hle' : ¬ (l.val ≤ k) := hle
          change l.val = k + 1; omega))
        simp [hle, heq, hnot]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih hk0, Finset.sum_ite_eq']
    simp [iwahoriLevelStep]

theorem sum_nu_mul_tailTriangular_eq_sum_min {n : ℕ} (h : Fin n → ℤ) :
    (∑ l : Fin (Finset.univ.image h).card,
      iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ)) =
      ∑ p : UpperIdx n, min (h p.1.1) (h p.1.2) := by
  have htri : ∀ l : Fin (Finset.univ.image h).card,
      (iwahoriTailTriangular h l : ℤ) =
        ∑ p : UpperIdx n,
          if iwahoriSortedValues h l ≤ min (h p.1.1) (h p.1.2) then (1 : ℤ) else 0 := fun l ↦ by
    rw [iwahoriTailTriangular, ← card_upperIdx_filter n (iwahoriTailPart h l)]
    simp only [Finset.sum_boole]; congr 2; ext p; simp [le_min_iff]
  simp_rw [htri, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hmin_mem : min (h p.1.1) (h p.1.2) ∈ Finset.univ.image h := by
    rcases le_total (h p.1.1) (h p.1.2) with h1 | h2
    · rw [min_eq_left h1]; exact Finset.mem_image_of_mem h (Finset.mem_univ _)
    · rw [min_eq_right h2]; exact Finset.mem_image_of_mem h (Finset.mem_univ _)
  obtain ⟨l₀, hl₀⟩ := exists_iwahoriSortedValues_eq hmin_mem
  rw [← hl₀]; simp_rw [(iwahoriSortedValues h).le_iff_le]
  exact sum_iwahoriLevelStep_prefix h l₀

theorem iwahoriDensityExponent_eq_level_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) :
    iwahoriDensityExponent σ h =
      -((n * (n - 1) / 2 : ℕ) : ℤ) +
        (∑ l : Fin (Finset.univ.image h).card,
          ((iwahoriLevelPart h l ×ˢ
            (Finset.univ.filter fun j : Fin n ↦ ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
              fun p : Fin n × Fin n ↦ p.2 < p.1).card : ℤ) +
        (∑ l : Fin (Finset.univ.image h).card,
          ((iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
            fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card : ℤ) +
        (iwahoriPairCount σ : ℤ) +
        ∑ l : Fin (Finset.univ.image h).card,
          iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ) := by
  rw [iwahoriDensityExponent_def, iwahoriExpInvCount_eq_level_sum, iwahoriPermInvCount_eq_level_sum,
    sum_nu_mul_tailTriangular_eq_sum_min]
  push_cast; rfl

end InvariantsAndLevelPartition

section RestrictionAndStepRecurrences

/-- Restriction of a `σ`-stable involution `σ : Perm (Fin n)` to `U : Finset (Fin n)` along
`eU : Fin m ≃o U`. -/
def restrictPerm {n m : ℕ} {U : Finset (Fin n)} (eU : Fin m ≃o U)
    (σ : Equiv.Perm (Fin n)) (hσ : σ * σ = 1) (hU : ∀ x ∈ U, σ x ∈ U) : Equiv.Perm (Fin m) where
  toFun i := eU.symm ⟨σ (eU i).1, hU (eU i).1 (eU i).2⟩
  invFun i := eU.symm ⟨σ (eU i).1, hU (eU i).1 (eU i).2⟩
  left_inv i := by apply eU.injective; apply Subtype.ext; simp [perm_invol_apply hσ]
  right_inv i := by apply eU.injective; apply Subtype.ext; simp [perm_invol_apply hσ]

@[simp]
theorem restrictPerm_coe {n m : ℕ} {U : Finset (Fin n)} (eU : Fin m ≃o U)
    (σ : Equiv.Perm (Fin n)) (hσ : σ * σ = 1) (hU : ∀ x ∈ U, σ x ∈ U) (i : Fin m) :
    (eU (restrictPerm eU σ hσ hU i)).1 = σ (eU i).1 := by
  simp [restrictPerm]

theorem restrictPerm_invol {n m : ℕ} {U : Finset (Fin n)} (eU : Fin m ≃o U)
    (σ : Equiv.Perm (Fin n)) (hσ : σ * σ = 1) (hU : ∀ x ∈ U, σ x ∈ U) :
    restrictPerm eU σ hσ hU * restrictPerm eU σ hσ hU = 1 := by
  ext i; simp [restrictPerm, perm_invol_apply hσ]

theorem isIwahoriRepIndex_restrict {F : Type*} [Field F] [ValuativeRel F] {n m : ℕ}
    {δ : 𝒪[F]ˣ} {U : Finset (Fin n)} (eU : Fin m ≃o U) {σ : Equiv.Perm (Fin n)}
    {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ} (h_idx : IsIwahoriRepIndex δ σ h ε)
    (hU : ∀ x ∈ U, σ x ∈ U) :
    IsIwahoriRepIndex δ (restrictPerm eU σ (isIwahoriRepIndex_iff.mp h_idx).1 hU)
      (fun i ↦ h (eU i).1) (fun i ↦ ε (eU i).1) := by
  obtain ⟨hσ, hh, hε_mem, hε_one⟩ := isIwahoriRepIndex_iff.mp h_idx
  refine isIwahoriRepIndex_iff.mpr
    ⟨restrictPerm_invol eU σ hσ hU, ?_, fun i ↦ hε_mem _, fun i hi ↦ ?_⟩
  · intro i; simp [hh]
  · refine hε_one _ fun heq ↦ hi ?_
    apply eU.injective; apply Subtype.ext; simpa [restrictPerm] using heq

private theorem upperIdx_sum_erase_zero {n m : ℕ} {U : Finset (Fin n)} (eU : Fin m ≃o U)
    {h : Fin n → ℤ} (h0 : ∀ x ∉ U, h x = 0) (hh : ∀ i, 0 ≤ h i) :
    ∑ q : UpperIdx n, min (h q.1.1) (h q.1.2) =
      ∑ q : UpperIdx m, min (h (eU q.1.1).1) (h (eU q.1.2).1) := by
  let f : UpperIdx m → UpperIdx n := fun q ↦ ⟨((eU q.1.1).1, (eU q.1.2).1), eU.monotone q.2⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    Subtype.ext (Prod.ext
      (eU.injective (Subtype.ext (congrArg (fun x : UpperIdx n ↦ x.1.1) hab)))
      (eU.injective (Subtype.ext (congrArg (fun x : UpperIdx n ↦ x.1.2) hab))))
  symm
  refine (Finset.sum_image (f := fun q : UpperIdx n ↦ min (h q.1.1) (h q.1.2)) (g := f)
    (fun a _ b _ hab ↦ hf_inj hab)).symm.trans ?_
  exact Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ by
    have hnot : ¬ (q.1.1 ∈ U ∧ q.1.2 ∈ U) := fun ⟨h1, h2⟩ ↦ hq (Finset.mem_image.mpr
      ⟨⟨(eU.symm ⟨q.1.1, h1⟩, eU.symm ⟨q.1.2, h2⟩), eU.symm.monotone q.2⟩,
        Finset.mem_univ _, Subtype.ext (Prod.ext
          (congrArg Subtype.val (eU.apply_symm_apply ⟨q.1.1, h1⟩))
          (congrArg Subtype.val (eU.apply_symm_apply ⟨q.1.2, h2⟩)))⟩)
    rcases not_and_or.mp hnot with h1 | h2
    · rw [h0 _ h1, min_eq_left (hh _)]
    · rw [h0 _ h2, min_eq_right (hh _)]

private theorem card_filter_prod_mem_U {n m : ℕ} {U : Finset (Fin n)} (eU : Fin m ≃o U)
    (P : Fin n → Fin n → Prop) [DecidablePred fun r : Fin n × Fin n ↦ P r.1 r.2]
    [DecidablePred fun r : Fin m × Fin m ↦ P (eU r.1).1 (eU r.2).1] :
    ((Finset.univ.filter fun r : Fin n × Fin n ↦ P r.1 r.2).filter
        fun r ↦ r.1 ∈ U ∧ r.2 ∈ U).card =
      (Finset.univ.filter fun r : Fin m × Fin m ↦ P (eU r.1).1 (eU r.2).1).card :=
  Finset.card_bij (fun r hr ↦
      let hr' := (Finset.mem_filter.mp hr).2
      (eU.symm ⟨r.1, hr'.1⟩, eU.symm ⟨r.2, hr'.2⟩))
    (fun r hr ↦ by
      have hp : P r.1 r.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only; simp only [eU.apply_symm_apply]; exact hp)
    (fun a _ b _ hab ↦ by
      have h1 := congrArg (fun x : Fin m × Fin m ↦ (eU x.1).1) hab
      have h2 := congrArg (fun x : Fin m × Fin m ↦ (eU x.2).1) hab
      simp only [eU.apply_symm_apply] at h1 h2; exact Prod.ext h1 h2)
    (fun r hr ↦ ⟨((eU r.1).1, (eU r.2).1), Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩,
        (eU r.1).2, (eU r.2).2⟩, by simp⟩)

theorem tri_succ_one {n : ℕ} (hn : 1 ≤ n) :
    n * (n - 1) / 2 = (n - 1) * (n - 1 - 1) / 2 + (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases m with
  | zero => simp
  | succ k =>
    change (k + 2) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1)
    rw [show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ zero_lt_two]

theorem tri_succ_two {n : ℕ} (hn : 2 ≤ n) :
    n * (n - 1) / 2 = (n - 2) * (n - 2 - 1) / 2 + (2 * n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  cases m with
  | zero => simp
  | succ k =>
    change (k + 3) * (k + 2) / 2 = (k + 1) * k / 2 + (2 * k + 3)
    rw [show (k + 3) * (k + 2) = (k + 1) * k + 2 * (2 * k + 3) by ring,
      Nat.add_mul_div_left _ _ zero_lt_two]

theorem iwahoriFixedCount_restrictPerm_fixed {n : ℕ} (_hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ * σ = 1) {p : Fin n} (hσp : σ p = p) {U : Finset (Fin n)}
    (hU_eq : U = Finset.univ.erase p) (eU : Fin (n - 1) ≃o U) (hU : ∀ x ∈ U, σ x ∈ U) :
    iwahoriFixedCount σ = iwahoriFixedCount (restrictPerm eU σ hσ hU) + 1 := by
  rw [iwahoriFixedCount_def, iwahoriFixedCount_def, ← Finset.card_erase_add_one
    (s := Finset.univ.filter fun i : Fin n ↦ σ i = i) (a := p)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσp⟩)]
  congr 1
  refine (Finset.card_bij (fun i _ ↦ (eU i).1)
    (fun i hi ↦ Finset.mem_erase.mpr ⟨fun hp ↦ by
        have := (eU i).2; rw [hp, hU_eq] at this; exact (Finset.notMem_erase _ _) this,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← restrictPerm_coe eU σ hσ hU i, (Finset.mem_filter.mp hi).2]⟩⟩)
    (fun a _ b _ hab ↦ eU.injective (Subtype.ext hab))
    (fun x hx ↦ by
      obtain ⟨hxne, hxfix⟩ := Finset.mem_erase.mp hx
      have hxf : σ x = x := (Finset.mem_filter.mp hxfix).2
      refine ⟨eU.symm ⟨x, hU_eq ▸ Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ _⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, eU.injective (Subtype.ext (by
          simp [restrictPerm, hxf]))⟩, by simp⟩)).symm

theorem iwahoriPairCount_restrictPerm_fixed {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ * σ = 1) {p : Fin n} (hσp : σ p = p) {U : Finset (Fin n)}
    (hU_eq : U = Finset.univ.erase p) (eU : Fin (n - 1) ≃o U) (hU : ∀ x ∈ U, σ x ∈ U) :
    iwahoriPairCount σ = iwahoriPairCount (restrictPerm eU σ hσ hU) := by
  let σU := restrictPerm eU σ hσ hU
  have hσU : σU * σU = 1 := restrictPerm_invol eU σ hσ hU
  rw [iwahoriPairCount_eq_card_lt hσ, iwahoriPairCount_eq_card_lt hσU]
  refine (Finset.card_bij (fun i _ ↦ (eU i).1)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← restrictPerm_coe eU σ hσ hU i]; exact eU.strictMono (Finset.mem_filter.mp hi).2⟩)
    (fun a _ b _ hab ↦ eU.injective (Subtype.ext hab))
    (fun x hx ↦ by
      have hxlt : x < σ x := (Finset.mem_filter.mp hx).2
      have hxU : x ∈ U := hU_eq ▸ Finset.mem_erase.mpr
        ⟨fun heq ↦ by rw [heq, hσp] at hxlt; exact lt_irrefl _ hxlt, Finset.mem_univ _⟩
      refine ⟨eU.symm ⟨x, hxU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [← eU.strictMono.lt_iff_lt]; simpa [σU, restrictPerm] using hxlt)).symm

theorem iwahoriFixedCount_restrictPerm_swap {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ * σ = 1) {p : Fin n} (hσp : σ p < p) {U : Finset (Fin n)}
    (hU_eq : U = (Finset.univ.erase p).erase (σ p)) (eU : Fin (n - 2) ≃o U)
    (hU : ∀ x ∈ U, σ x ∈ U) :
    iwahoriFixedCount σ = iwahoriFixedCount (restrictPerm eU σ hσ hU) := by
  rw [iwahoriFixedCount_def, iwahoriFixedCount_def]
  refine (Finset.card_bij (fun i _ ↦ (eU i).1)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← restrictPerm_coe eU σ hσ hU i, (Finset.mem_filter.mp hi).2]⟩)
    (fun a _ b _ hab ↦ eU.injective (Subtype.ext hab))
    (fun x hx ↦ by
      have hxf : σ x = x := (Finset.mem_filter.mp hx).2
      have hxp : x ≠ p := fun h ↦ hσp.ne (h ▸ hxf)
      have hxq : x ≠ σ p := fun h ↦ by
        have hx2 := congrArg σ h; rw [perm_invol_apply hσ p] at hx2
        exact hxp (hxf.symm.trans hx2)
      have hxU : x ∈ U := hU_eq ▸ Finset.mem_erase.mpr
        ⟨hxq, Finset.mem_erase.mpr ⟨hxp, Finset.mem_univ _⟩⟩
      refine ⟨eU.symm ⟨x, hxU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        eU.injective (Subtype.ext (by simp [restrictPerm, hxf]))⟩, by simp⟩)).symm

theorem iwahoriPairCount_restrictPerm_swap {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ * σ = 1) {p : Fin n} (hσp : σ p < p) {U : Finset (Fin n)}
    (hU_eq : U = (Finset.univ.erase p).erase (σ p)) (eU : Fin (n - 2) ≃o U)
    (hU : ∀ x ∈ U, σ x ∈ U) :
    iwahoriPairCount σ = iwahoriPairCount (restrictPerm eU σ hσ hU) + 1 := by
  let q₀ := σ p; let σU := restrictPerm eU σ hσ hU
  have hσq₀ : σ q₀ = p := perm_invol_apply hσ p
  have hσU : σU * σU = 1 := restrictPerm_invol eU σ hσ hU
  rw [iwahoriPairCount_eq_card_lt hσ, iwahoriPairCount_eq_card_lt hσU]
  rw [← Finset.card_erase_add_one (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [hσq₀]; exact hσp⟩)]; congr 1
  refine (Finset.card_bij (fun i _ ↦ (eU i).1)
    (fun i hi ↦ Finset.mem_erase.mpr ⟨fun hq ↦ by
        have := (eU i).2; rw [hq, hU_eq] at this; exact (Finset.notMem_erase _ _) this,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← restrictPerm_coe eU σ hσ hU i]; exact eU.strictMono (Finset.mem_filter.mp hi).2⟩⟩)
    (fun a _ b _ hab ↦ eU.injective (Subtype.ext hab))
    (fun x hx ↦ by
      obtain ⟨hxne, hxA⟩ := Finset.mem_erase.mp hx
      have hxlt : x < σ x := (Finset.mem_filter.mp hxA).2
      have hxU : x ∈ U := hU_eq ▸ Finset.mem_erase.mpr
        ⟨hxne, Finset.mem_erase.mpr ⟨fun heq ↦ lt_asymm hσp (heq ▸ hxlt), Finset.mem_univ _⟩⟩
      refine ⟨eU.symm ⟨x, hxU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [← eU.strictMono.lt_iff_lt]; simpa [σU, restrictPerm] using hxlt)).symm

theorem densityExponent_step_fixed {n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ * σ = 1) {h : Fin n → ℤ} (hh : ∀ i, 0 ≤ h i) (hσh : ∀ i, h (σ i) = h i)
    {p : Fin n} (hp0 : h p = 0) (hp_max : ∀ i, h i = 0 → i ≤ p) (hσp : σ p = p)
    {U : Finset (Fin n)} (hU_eq : U = Finset.univ.erase p) (eU : Fin (n - 1) ≃o U)
    (hU : ∀ x ∈ U, σ x ∈ U) :
    iwahoriDensityExponent σ h =
      iwahoriDensityExponent (restrictPerm eU σ hσ hU) (fun i ↦ h (eU i).1) - (p.val : ℤ) := by
  let σU := restrictPerm eU σ hσ hU
  have hσU_coe : ∀ i, (eU (σU i)).1 = σ (eU i).1 := fun i ↦ restrictPerm_coe eU σ hσ hU i
  have hlt_coe : ∀ a b : Fin (n - 1), (eU a).1 < (eU b).1 ↔ a < b :=
    fun _ _ ↦ eU.strictMono.lt_iff_lt
  have hmemU : ∀ {x : Fin n}, x ≠ p → x ∈ U := fun hx ↦
    hU_eq ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
  have hpair := iwahoriPairCount_restrictPerm_fixed hσ hσp hU_eq eU hU
  have hexp : iwahoriExpInvCount h =
      iwahoriExpInvCount (fun i ↦ h (eU i).1) + (n - 1 - p.val) := by
    let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.2 < q.1 ∧ h q.2 < h q.1
    have hS₁ : (S.filter fun q ↦ q.1 ∈ U ∧ q.2 ∈ U).card =
        iwahoriExpInvCount (fun i ↦ h (eU i).1) := by
      rw [iwahoriExpInvCount_def]
      refine (card_filter_prod_mem_U eU (fun a b ↦ b < a ∧ h b < h a)).trans ?_
      congr 2; ext ⟨a, b⟩; simp only [hlt_coe]
    have hS₂_eq : ∀ q ∈ S.filter (fun q ↦ ¬ (q.1 ∈ U ∧ q.2 ∈ U)), q.2 = p := fun q hq ↦ by
      have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have h1 : q.1 ≠ p := fun heq ↦ by have := hh q.2; rw [heq, hp0] at hq'; omega
      by_contra h2; exact (Finset.mem_filter.mp hq).2 ⟨hmemU h1, hmemU h2⟩
    have hS₂ : (S.filter fun q ↦ ¬ (q.1 ∈ U ∧ q.2 ∈ U)).card = n - 1 - p.val := by
      rw [← Fin.card_Ioi p]
      refine Finset.card_bij (fun q _ ↦ q.1)
        (fun q hq ↦ Finset.mem_Ioi.mpr
          ((hS₂_eq q hq) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1))
        (fun a ha b hb hab ↦ Prod.ext hab ((hS₂_eq a ha).trans (hS₂_eq b hb).symm))
        (fun x hx ↦ by
          have hpx : p < x := Finset.mem_Ioi.mp hx
          have : h x ≠ 0 := fun h0 ↦ not_le_of_gt hpx (hp_max x h0)
          have hlt : h p < h x := by have := hh x; rw [hp0]; omega
          refine ⟨(x, p), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hpx, hlt⟩, fun hnot ↦ ?_⟩, rfl⟩
          rw [hU_eq] at hnot; exact (Finset.notMem_erase p _) hnot.2)
    rw [iwahoriExpInvCount_def]; change S.card = _
    rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun q ↦ q.1 ∈ U ∧ q.2 ∈ U),
      hS₁, hS₂]
  have hperm : iwahoriPermInvCount σ h =
      iwahoriPermInvCount (restrictPerm eU σ hσ hU) (fun i ↦ h (eU i).1) := by
    let T := (Finset.univ : Finset (Fin n × Fin n)).filter
      fun q ↦ h q.1 = h q.2 ∧ q.1 < q.2 ∧ q.2 < σ q.1 ∧ σ q.2 < σ q.1
    have hsub : T = T.filter (fun q ↦ q.1 ∈ U ∧ q.2 ∈ U) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
      refine ⟨fun hq ↦ ⟨hq, hmemU fun h1 ↦ ?_, hmemU fun h2 ↦ ?_⟩, fun hq ↦ hq.1⟩
      · have := hq.2.2.1; rw [h1, hσp] at this; exact lt_asymm hq.2.1 (h1 ▸ this)
      · exact not_lt_of_ge (hp_max (σ q.1) ((hσh q.1).trans (hq.1.trans (by rw [h2, hp0]))))
          (h2 ▸ hq.2.2.1)
    rw [iwahoriPermInvCount_def, iwahoriPermInvCount_def]; change T.card = _; rw [hsub]
    refine (card_filter_prod_mem_U eU
      (fun a b ↦ h a = h b ∧ a < b ∧ b < σ a ∧ σ b < σ a)).trans ?_
    congr 2; ext ⟨a, b⟩
    change (h (eU a).1 = h (eU b).1 ∧ (eU a).1 < (eU b).1 ∧
        (eU b).1 < σ (eU a).1 ∧ σ (eU b).1 < σ (eU a).1) ↔
      (h (eU a).1 = h (eU b).1 ∧ a < b ∧ b < σU a ∧ σU b < σU a)
    rw [← hσU_coe a, ← hσU_coe b]; simp only [hlt_coe]
  have hsum := upperIdx_sum_erase_zero eU (fun x hx ↦ by
    have : x = p := by by_contra hne; exact hx (hmemU hne)
    rw [this, hp0]) hh
  rw [iwahoriDensityExponent_def, iwahoriDensityExponent_def, tri_succ_one hn, hexp, hperm, hpair,
    hsum]
  have := p.isLt; omega

theorem densityExponent_step_swap {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ * σ = 1) {h : Fin n → ℤ} (hh : ∀ i, 0 ≤ h i) (hσh : ∀ i, h (σ i) = h i)
    {p : Fin n} (hp0 : h p = 0) (hp_max : ∀ i, h i = 0 → i ≤ p) (hσp : σ p < p)
    {U : Finset (Fin n)} (hU_eq : U = (Finset.univ.erase p).erase (σ p))
    (eU : Fin (n - 2) ≃o U) (hU : ∀ x ∈ U, σ x ∈ U) :
    iwahoriDensityExponent σ h =
      iwahoriDensityExponent (restrictPerm eU σ hσ hU) (fun i ↦ h (eU i).1) +
        (1 - (p.val : ℤ) - ((σ p).val : ℤ)) := by
  let q₀ := σ p; let σU := restrictPerm eU σ hσ hU
  have hσU_coe : ∀ i, (eU (σU i)).1 = σ (eU i).1 := fun i ↦ restrictPerm_coe eU σ hσ hU i
  have hlt_coe : ∀ a b : Fin (n - 2), (eU a).1 < (eU b).1 ↔ a < b :=
    fun _ _ ↦ eU.strictMono.lt_iff_lt
  have hq₀0 : h q₀ = 0 := (hσh p).trans hp0
  have hσq₀ : σ q₀ = p := perm_invol_apply hσ p
  have hmemU : ∀ {x : Fin n}, x ≠ p → x ≠ q₀ → x ∈ U := fun h1 h2 ↦
    hU_eq ▸ Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩
  have hpair := iwahoriPairCount_restrictPerm_swap hσ hσp hU_eq eU hU
  let Z := Finset.univ.filter fun j : Fin n ↦ q₀ < j ∧ j < p ∧ h j = 0
  have hZ_le : Z.card ≤ n - 2 - q₀.val := calc
    Z.card ≤ (Finset.Ioo q₀ p).card := Finset.card_le_card fun j hj ↦
      Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2.1⟩
    _ = p.val - q₀.val - 1 := Fin.card_Ioo q₀ p
    _ ≤ n - 2 - q₀.val := by have := p.isLt; omega
  have hexp : iwahoriExpInvCount h =
      iwahoriExpInvCount (fun i ↦ h (eU i).1) + (2 * n - 3 - p.val - q₀.val - Z.card) := by
    let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun r ↦ r.2 < r.1 ∧ h r.2 < h r.1
    let S₂ := S.filter fun r ↦ ¬ (r.1 ∈ U ∧ r.2 ∈ U)
    have hS₁ : (S.filter fun r ↦ r.1 ∈ U ∧ r.2 ∈ U).card =
        iwahoriExpInvCount (fun i ↦ h (eU i).1) := by
      rw [iwahoriExpInvCount_def]
      refine (card_filter_prod_mem_U eU (fun a b ↦ b < a ∧ h b < h a)).trans ?_
      congr 2; ext ⟨a, b⟩; simp only [hlt_coe]
    have hS₂_r1 : ∀ r ∈ S₂, r.1 ∈ U := fun r hr ↦ by
      have hrS' := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      refine hmemU (fun h1 ↦ ?_) (fun h1 ↦ ?_) <;>
        [have := hh r.2; have := hh r.2] <;> [rw [h1, hp0] at hrS'; rw [h1, hq₀0] at hrS'] <;> omega
    let S₂p := S₂.filter fun r ↦ r.2 = p; let S₂q := S₂.filter fun r ↦ r.2 = q₀
    have hS₂_eq : S₂ = S₂p ∪ S₂q := by
      ext r; simp only [S₂p, S₂q, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hr ↦ ?_, fun hr ↦ hr.elim And.left And.left⟩
      rcases eq_or_ne r.2 p with h2p | h2p
      · exact Or.inl ⟨hr, h2p⟩
      · refine Or.inr ⟨hr, ?_⟩; by_contra h2q
        exact (Finset.mem_filter.mp hr).2 ⟨hS₂_r1 r hr, hmemU h2p h2q⟩
    have hS₂p_card : S₂p.card = n - 1 - p.val := by
      rw [← Fin.card_Ioi p]
      refine Finset.card_bij (fun r _ ↦ r.1)
        (fun r hr ↦ Finset.mem_Ioi.mpr
          ((Finset.mem_filter.mp hr).2 ▸
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).2.1))
        (fun a ha b hb hab ↦ Prod.ext hab
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
        (fun x hx ↦ by
          have hpx : p < x := Finset.mem_Ioi.mp hx
          have : h x ≠ 0 := fun h0 ↦ not_le_of_gt hpx (hp_max x h0)
          have hlt : h p < h x := by have := hh x; rw [hp0]; omega
          refine ⟨(x, p), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hpx, hlt⟩, fun hnot ↦ ?_⟩, rfl⟩, rfl⟩
          rw [hU_eq] at hnot; exact (Finset.notMem_erase p _) (Finset.erase_subset _ _ hnot.2))
    have hS₂q_card : S₂q.card = n - 2 - q₀.val - Z.card := by
      have hsub : insert p Z ⊆ Finset.Ioi q₀ := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxZ
        · exact Finset.mem_Ioi.mpr hσp
        · exact Finset.mem_Ioi.mpr (Finset.mem_filter.mp hxZ).2.1
      have hpZ : p ∉ Z := fun hmem ↦ lt_irrefl p (Finset.mem_filter.mp hmem).2.2.1
      have hcard_sd : (Finset.Ioi q₀ \ insert p Z).card = n - 2 - q₀.val - Z.card := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hpZ, Fin.card_Ioi]
        omega
      rw [← hcard_sd]
      refine Finset.card_bij (fun r _ ↦ r.1)
        (fun r hr ↦ by
          obtain ⟨hr2, hrq⟩ := Finset.mem_filter.mp hr
          have hrS' := (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).2
          have hrU := hS₂_r1 r hr2; rw [hU_eq] at hrU
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_Ioi.mpr (hrq ▸ hrS'.1), fun hmem ↦ ?_⟩
          rcases Finset.mem_insert.mp hmem with h1 | h1
          · exact (Finset.notMem_erase p _) (Finset.erase_subset _ _ (h1 ▸ hrU))
          · have hz := (Finset.mem_filter.mp h1).2.2.2
            have := hrS'.2; rw [hrq, hq₀0, hz] at this; exact lt_irrefl 0 this)
        (fun a ha b hb hab ↦ Prod.ext hab
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
        (fun x hx ↦ by
          obtain ⟨hxIoi, hnot⟩ := Finset.mem_sdiff.mp hx
          have hqx : q₀ < x := Finset.mem_Ioi.mp hxIoi
          have hxp : x ≠ p := fun heq ↦ hnot (heq ▸ Finset.mem_insert_self p Z)
          have hx0 : h x ≠ 0 := fun h0 ↦ hnot (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqx,
              lt_of_le_of_ne (hp_max x h0) hxp, h0⟩))
          have hlt : h q₀ < h x := by have := hh x; rw [hq₀0]; omega
          refine ⟨(x, q₀), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hqx, hlt⟩, fun hnot' ↦ ?_⟩, rfl⟩, rfl⟩
          rw [hU_eq] at hnot'; exact (Finset.notMem_erase q₀ _) hnot'.2)
    rw [iwahoriExpInvCount_def]; change S.card = _
    rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun r ↦ r.1 ∈ U ∧ r.2 ∈ U)]
    change _ + S₂.card = _
    rw [hS₁, hS₂_eq, Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hσp.ne' (h1.symm.trans h2)),
      hS₂p_card, hS₂q_card]
    have := p.isLt; have := q₀.isLt; omega
  have hperm : iwahoriPermInvCount σ h =
      iwahoriPermInvCount (restrictPerm eU σ hσ hU) (fun i ↦ h (eU i).1) + Z.card := by
    let T := (Finset.univ : Finset (Fin n × Fin n)).filter
      fun r ↦ h r.1 = h r.2 ∧ r.1 < r.2 ∧ r.2 < σ r.1 ∧ σ r.2 < σ r.1
    let T₂ := T.filter fun r ↦ ¬ (r.1 ∈ U ∧ r.2 ∈ U)
    have hT₁ : (T.filter fun r ↦ r.1 ∈ U ∧ r.2 ∈ U).card =
        iwahoriPermInvCount (restrictPerm eU σ hσ hU) (fun i ↦ h (eU i).1) := by
      rw [iwahoriPermInvCount_def]
      refine (card_filter_prod_mem_U eU
        (fun a b ↦ h a = h b ∧ a < b ∧ b < σ a ∧ σ b < σ a)).trans ?_
      congr 2; ext ⟨a, b⟩
      change (h (eU a).1 = h (eU b).1 ∧ (eU a).1 < (eU b).1 ∧
          (eU b).1 < σ (eU a).1 ∧ σ (eU b).1 < σ (eU a).1) ↔
        (h (eU a).1 = h (eU b).1 ∧ a < b ∧ b < σU a ∧ σU b < σU a)
      rw [← hσU_coe a, ← hσU_coe b]; simp only [hlt_coe]
    have hT₂_r1 : ∀ r ∈ T₂, r.1 = q₀ := fun r hr ↦ by
      have hr' := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      have h2p : r.2 ≠ p := fun heq ↦
        not_lt_of_ge (hp_max (σ r.1) ((hσh r.1).trans (hr'.1.trans (by rw [heq, hp0]))))
          (heq ▸ hr'.2.2.1)
      have h2q : r.2 ≠ q₀ := fun heq ↦ by
        have hσle := hp_max (σ r.1) ((hσh r.1).trans (hr'.1.trans (by rw [heq, hq₀0])))
        exact not_le_of_gt (by rw [← hσq₀, ← heq]; exact hr'.2.2.2) hσle
      have h1p : r.1 ≠ p := fun heq ↦
        lt_asymm (lt_trans (heq ▸ hr'.2.1) (heq ▸ hr'.2.2.1)) hσp
      by_contra h1q; exact (Finset.mem_filter.mp hr).2 ⟨hmemU h1p h1q, hmemU h2p h2q⟩
    have hT₂ : T₂.card = Z.card := Finset.card_bij (fun r _ ↦ r.2)
      (fun r hr ↦ by
        have hr' := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
        have h1 := hT₂_r1 r hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ hr'.2.1,
          by simpa [h1, hσq₀] using hr'.2.2.1, by rw [← hr'.1, h1, hq₀0]⟩)
      (fun a ha b hb hab ↦ Prod.ext ((hT₂_r1 a ha).trans (hT₂_r1 b hb).symm) hab)
      (fun j hj ↦ by
        obtain ⟨_, hqj, hjp, hj0⟩ := Finset.mem_filter.mp hj
        have hσjp : σ j < p := lt_of_le_of_ne (hp_max (σ j) ((hσh j).trans hj0)) fun heq ↦
          hqj.ne' (by simpa [perm_invol_apply hσ j] using congrArg σ heq)
        refine ⟨(q₀, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hq₀0.trans hj0.symm, hqj, by simpa [hσq₀] using hjp, by simpa [hσq₀] using hσjp⟩,
          fun hnot ↦ ?_⟩, rfl⟩
        rw [hU_eq] at hnot; exact (Finset.notMem_erase q₀ _) hnot.1)
    rw [iwahoriPermInvCount_def]; change T.card = _
    rw [← Finset.card_filter_add_card_filter_not (s := T) (p := fun r ↦ r.1 ∈ U ∧ r.2 ∈ U)]
    change _ + T₂.card = _; rw [hT₁, hT₂]
  have hsum := upperIdx_sum_erase_zero eU (fun x hx ↦ by
    have : x = p ∨ x = q₀ := by
      by_contra hne; push Not at hne; exact hx (hmemU hne.1 hne.2)
    rcases this with rfl | rfl <;> assumption) hh
  rw [iwahoriDensityExponent_def, iwahoriDensityExponent_def, tri_succ_two hn, hexp, hperm, hpair,
    hsum]
  have := p.isLt; have := q₀.isLt; omega

end RestrictionAndStepRecurrences

end IsNonarchimedeanLocalField
