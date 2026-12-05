module

public import PaperLib.Combinatorics.KeyPolynomial.Basic

/-!
# Composition Pattern Containment and Avoidance

This module develops the theory of composition pattern containment and avoidance on weak
compositions `Fin n → ℕ` (in the sense of Hodges--Yong and Fan--Guo), with complete
characterizations and canonical extremal witness selectors for the `(0, 2)` pattern.

## Main declarations

- `KeyPolynomial.ContainsCompPattern`, `KeyPolynomial.AvoidsCompPattern`,
  `KeyPolynomial.containsCompPattern_def`, `KeyPolynomial.containsCompPattern_iff`,
  `KeyPolynomial.avoidsCompPattern_def`, `KeyPolynomial.avoidsCompPattern_iff`,
  `KeyPolynomial.instDecidableContainsCompPattern`,
  `KeyPolynomial.instDecidableAvoidsCompPattern`: composition pattern containment and avoidance,
  with computable decidability.
- `KeyPolynomial.containsCompPattern_self`, `KeyPolynomial.avoidsCompPattern_of_lt`,
  `KeyPolynomial.ContainsCompPattern.trans`, `KeyPolynomial.AvoidsCompPattern.of_contains`,
  `KeyPolynomial.AvoidsCompPattern.of_contained`,
  `KeyPolynomial.containsCompPattern_compShiftRight_iff`,
  `KeyPolynomial.avoidsCompPattern_compShiftRight_iff`: preorder, heredity, and uniform-shift
  invariance properties.
- `KeyPolynomial.compPat02`, `KeyPolynomial.compPat012`, `KeyPolynomial.compPat0022`,
  `KeyPolynomial.compPat0021`, `KeyPolynomial.compPat1032`, `KeyPolynomial.compPat1022`:
  the canonical `(0, 2)` pattern and the five Hodges--Yong multiplicity-free key-polynomial
  patterns.
- `KeyPolynomial.containsCompPattern_compPat02_iff`,
  `KeyPolynomial.avoidsCompPattern_compPat02_iff`,
  `KeyPolynomial.avoidsCompPattern_compPat02_iff_forall_sub_le_one`,
  `KeyPolynomial.avoidsCompPattern_compPat02_iff_not_exists_two_le_sub`,
  `KeyPolynomial.avoidsCompPattern_compPat02_of_antitone`: complete characterizations of `(0, 2)`
  containment and avoidance.
- `KeyPolynomial.compPat02FirstCandidates`, `KeyPolynomial.extremalCompPat02First`,
  `KeyPolynomial.compPat02SecondCandidates`, `KeyPolynomial.extremalCompPat02Second`,
  `KeyPolynomial.extremalCompPat02First_lt_second`, `KeyPolynomial.le_extremalCompPat02First`,
  `KeyPolynomial.extremalCompPat02Second_le`,
  `KeyPolynomial.add_two_le_apply_extremalCompPat02Second`,
  `KeyPolynomial.apply_eq_add_one_of_between_extremalCompPat02`,
  `KeyPolynomial.exists_extremal_compPat02_witness`: canonical extremal `(0, 2)` witness selectors
  and their intermediate-entry rigidity property.
- `KeyPolynomial.containsCompPattern_compPat02_iff_of_zero_pad`,
  `KeyPolynomial.avoidsCompPattern_compPat02_iff_of_zero_pad`: invariance of `(0, 2)` containment
  and avoidance under trailing zero-padding.
- `KeyPolynomial.exists_containsCompPattern`, `KeyPolynomial.exists_not_containsCompPattern`,
  `KeyPolynomial.exists_avoidsCompPattern`, `KeyPolynomial.exists_not_avoidsCompPattern`:
  non-vacuity and sharpness witnesses.
-/

@[expose] public section

namespace KeyPolynomial

/-! ### Composition Pattern Containment and Avoidance -/

section PatternContainment

/-- A weak composition `α : Fin n → ℕ` contains the composition pattern `β : Fin m → ℕ` if
there exists a strictly increasing subsequence `c : Fin m → Fin n` preserving weak relative order
(`α (c s) ≤ α (c t) ↔ β s ≤ β t`) and weakly expanding pairwise absolute differences
(`|(β s : ℤ) - (β t : ℤ)| ≤ |(α (c s) : ℤ) - (α (c t) : ℤ)|`). -/
def ContainsCompPattern {n m : ℕ} (α : Fin n → ℕ) (β : Fin m → ℕ) : Prop :=
  ∃ c : Fin m → Fin n, StrictMono c ∧
    (∀ s t, α (c s) ≤ α (c t) ↔ β s ≤ β t) ∧
    (∀ s t, |(β s : ℤ) - (β t : ℤ)| ≤ |(α (c s) : ℤ) - (α (c t) : ℤ)|)

/-- A weak composition `α : Fin n → ℕ` avoids the composition pattern `β : Fin m → ℕ` if
`α` does not contain `β`. -/
def AvoidsCompPattern {n m : ℕ} (α : Fin n → ℕ) (β : Fin m → ℕ) : Prop :=
  ¬ ContainsCompPattern α β

/-- Defining equality for `ContainsCompPattern`. -/
theorem containsCompPattern_def {n m : ℕ} (α : Fin n → ℕ) (β : Fin m → ℕ) :
    ContainsCompPattern α β =
      (∃ c : Fin m → Fin n, StrictMono c ∧
        (∀ s t, α (c s) ≤ α (c t) ↔ β s ≤ β t) ∧
        (∀ s t, |(β s : ℤ) - (β t : ℤ)| ≤ |(α (c s) : ℤ) - (α (c t) : ℤ)|)) :=
  rfl

/-- Equivalence characterization of `ContainsCompPattern`. -/
theorem containsCompPattern_iff {n m : ℕ} (α : Fin n → ℕ) (β : Fin m → ℕ) :
    ContainsCompPattern α β ↔
      ∃ c : Fin m → Fin n, StrictMono c ∧
        (∀ s t, α (c s) ≤ α (c t) ↔ β s ≤ β t) ∧
        (∀ s t, |(β s : ℤ) - (β t : ℤ)| ≤ |(α (c s) : ℤ) - (α (c t) : ℤ)|) :=
  Iff.rfl

/-- Defining equality for `AvoidsCompPattern`. -/
theorem avoidsCompPattern_def {n m : ℕ} (α : Fin n → ℕ) (β : Fin m → ℕ) :
    AvoidsCompPattern α β = ¬ ContainsCompPattern α β :=
  rfl

/-- Equivalence characterization of `AvoidsCompPattern`. -/
theorem avoidsCompPattern_iff {n m : ℕ} (α : Fin n → ℕ) (β : Fin m → ℕ) :
    AvoidsCompPattern α β ↔ ¬ ContainsCompPattern α β :=
  Iff.rfl

/-- Computable decidability of composition pattern containment. -/
instance instDecidableContainsCompPattern {n m : ℕ} (α : Fin n → ℕ) (β : Fin m → ℕ) :
    Decidable (ContainsCompPattern α β) :=
  decidable_of_iff'
    (∃ c : Fin m → Fin n, (∀ s t : Fin m, s < t → c s < c t) ∧
      (∀ s t : Fin m, α (c s) ≤ α (c t) ↔ β s ≤ β t) ∧
      (∀ s t : Fin m, |(β s : ℤ) - (β t : ℤ)| ≤ |(α (c s) : ℤ) - (α (c t) : ℤ)|))
    Iff.rfl

/-- Computable decidability of composition pattern avoidance. -/
instance instDecidableAvoidsCompPattern {n m : ℕ} (α : Fin n → ℕ) (β : Fin m → ℕ) :
    Decidable (AvoidsCompPattern α β) :=
  inferInstanceAs (Decidable (¬ ContainsCompPattern α β))

/-- Every weak composition contains itself as a composition pattern. -/
theorem containsCompPattern_self {n : ℕ} (α : Fin n → ℕ) : ContainsCompPattern α α :=
  ⟨id, strictMono_id, fun _ _ ↦ Iff.rfl, fun _ _ ↦ le_rfl⟩

/-- Any weak composition of length `n` avoids every composition pattern of length `m > n`. -/
theorem avoidsCompPattern_of_lt {n m : ℕ} (α : Fin n → ℕ) (β : Fin m → ℕ) (h : n < m) :
    AvoidsCompPattern α β := by
  rw [avoidsCompPattern_iff, containsCompPattern_iff]
  rintro ⟨c, hc, _, _⟩
  have hcard : m ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective c hc.injective
  omega

/-- Composition pattern containment is transitive. -/
theorem ContainsCompPattern.trans {n m k : ℕ} {α : Fin n → ℕ} {β : Fin m → ℕ}
    {γ : Fin k → ℕ} (h₁ : ContainsCompPattern α β) (h₂ : ContainsCompPattern β γ) :
    ContainsCompPattern α γ := by
  rcases h₁ with ⟨c₁, hc₁, hord₁, hgap₁⟩
  rcases h₂ with ⟨c₂, hc₂, hord₂, hgap₂⟩
  exact ⟨c₁ ∘ c₂, hc₁.comp hc₂,
    fun s t ↦ (hord₁ (c₂ s) (c₂ t)).trans (hord₂ s t),
    fun s t ↦ (hgap₂ s t).trans (hgap₁ (c₂ s) (c₂ t))⟩

/-- If `α` avoids `γ` and `β` contains `γ`, then `α` avoids `β`. -/
theorem AvoidsCompPattern.of_contains {n m k : ℕ} {α : Fin n → ℕ} {β : Fin m → ℕ}
    {γ : Fin k → ℕ} (h : AvoidsCompPattern α γ) (hβγ : ContainsCompPattern β γ) :
    AvoidsCompPattern α β :=
  fun hαβ ↦ h (hαβ.trans hβγ)

/-- Pattern avoidance is hereditary: if `α` avoids `β` and `α` contains `γ`, then `γ` avoids
`β`. -/
theorem AvoidsCompPattern.of_contained {n m k : ℕ} {α : Fin n → ℕ} {β : Fin m → ℕ}
    {γ : Fin k → ℕ} (h : AvoidsCompPattern α β) (hαγ : ContainsCompPattern α γ) :
    AvoidsCompPattern γ β :=
  fun hγβ ↦ h (hαγ.trans hγβ)

/-- Uniform right-shifting of `α` preserves and reflects composition pattern containment. -/
theorem containsCompPattern_compShiftRight_iff {n m : ℕ} (α : Fin n → ℕ) (β : Fin m → ℕ)
    (k : ℕ) :
    ContainsCompPattern (compShiftRight α k) β ↔ ContainsCompPattern α β := by
  simp only [containsCompPattern_iff, compShiftRight_apply, Nat.add_le_add_iff_right,
    Nat.cast_add, add_sub_add_right_eq_sub]

/-- Uniform right-shifting of the pattern `β` preserves and reflects composition pattern
containment. -/
theorem containsCompPattern_compShiftRight_right_iff {n m : ℕ} (α : Fin n → ℕ)
    (β : Fin m → ℕ) (k : ℕ) :
    ContainsCompPattern α (compShiftRight β k) ↔ ContainsCompPattern α β := by
  simp only [containsCompPattern_iff, compShiftRight_apply, Nat.add_le_add_iff_right,
    Nat.cast_add, add_sub_add_right_eq_sub]

/-- Uniform right-shifting of `α` preserves and reflects composition pattern avoidance. -/
theorem avoidsCompPattern_compShiftRight_iff {n m : ℕ} (α : Fin n → ℕ) (β : Fin m → ℕ)
    (k : ℕ) :
    AvoidsCompPattern (compShiftRight α k) β ↔ AvoidsCompPattern α β := by
  rw [avoidsCompPattern_iff, avoidsCompPattern_iff, containsCompPattern_compShiftRight_iff]

end PatternContainment

/-! ### Canonical Composition Patterns -/

section CanonicalPatterns

/-- The canonical `(0, 2)` composition pattern. -/
def compPat02 : Fin 2 → ℕ := ![0, 2]

/-- Defining equality for `compPat02`. -/
theorem compPat02_def : compPat02 = ![0, 2] := rfl

@[simp] lemma compPat02_zero : compPat02 0 = 0 := rfl

@[simp] lemma compPat02_one : compPat02 1 = 2 := rfl

/-- The Hodges--Yong multiplicity-free composition pattern `(0, 1, 2)`. -/
def compPat012 : Fin 3 → ℕ := ![0, 1, 2]

/-- Defining equality for `compPat012`. -/
theorem compPat012_def : compPat012 = ![0, 1, 2] := rfl

@[simp] lemma compPat012_zero : compPat012 0 = 0 := rfl

@[simp] lemma compPat012_one : compPat012 1 = 1 := rfl

@[simp] lemma compPat012_two : compPat012 2 = 2 := rfl

/-- The Hodges--Yong multiplicity-free composition pattern `(0, 0, 2, 2)`. -/
def compPat0022 : Fin 4 → ℕ := ![0, 0, 2, 2]

/-- Defining equality for `compPat0022`. -/
theorem compPat0022_def : compPat0022 = ![0, 0, 2, 2] := rfl

@[simp] lemma compPat0022_zero : compPat0022 0 = 0 := rfl

@[simp] lemma compPat0022_one : compPat0022 1 = 0 := rfl

@[simp] lemma compPat0022_two : compPat0022 2 = 2 := rfl

@[simp] lemma compPat0022_three : compPat0022 3 = 2 := rfl

/-- The Hodges--Yong multiplicity-free composition pattern `(0, 0, 2, 1)`. -/
def compPat0021 : Fin 4 → ℕ := ![0, 0, 2, 1]

/-- Defining equality for `compPat0021`. -/
theorem compPat0021_def : compPat0021 = ![0, 0, 2, 1] := rfl

@[simp] lemma compPat0021_zero : compPat0021 0 = 0 := rfl

@[simp] lemma compPat0021_one : compPat0021 1 = 0 := rfl

@[simp] lemma compPat0021_two : compPat0021 2 = 2 := rfl

@[simp] lemma compPat0021_three : compPat0021 3 = 1 := rfl

/-- The Hodges--Yong multiplicity-free composition pattern `(1, 0, 3, 2)`. -/
def compPat1032 : Fin 4 → ℕ := ![1, 0, 3, 2]

/-- Defining equality for `compPat1032`. -/
theorem compPat1032_def : compPat1032 = ![1, 0, 3, 2] := rfl

@[simp] lemma compPat1032_zero : compPat1032 0 = 1 := rfl

@[simp] lemma compPat1032_one : compPat1032 1 = 0 := rfl

@[simp] lemma compPat1032_two : compPat1032 2 = 3 := rfl

@[simp] lemma compPat1032_three : compPat1032 3 = 2 := rfl

/-- The Hodges--Yong multiplicity-free composition pattern `(1, 0, 2, 2)`. -/
def compPat1022 : Fin 4 → ℕ := ![1, 0, 2, 2]

/-- Defining equality for `compPat1022`. -/
theorem compPat1022_def : compPat1022 = ![1, 0, 2, 2] := rfl

@[simp] lemma compPat1022_zero : compPat1022 0 = 1 := rfl

@[simp] lemma compPat1022_one : compPat1022 1 = 0 := rfl

@[simp] lemma compPat1022_two : compPat1022 2 = 2 := rfl

@[simp] lemma compPat1022_three : compPat1022 3 = 2 := rfl

end CanonicalPatterns

/-! ### Characterizations of `(0, 2)` Containment and Avoidance -/

section Pattern02Characterizations

variable {n : ℕ}

/-- A weak composition `α` contains `(0, 2)` if and only if there exist indices `i < j` with
`α i + 2 ≤ α j`. -/
theorem containsCompPattern_compPat02_iff (α : Fin n → ℕ) :
    ContainsCompPattern α compPat02 ↔ ∃ i j : Fin n, i < j ∧ α i + 2 ≤ α j := by
  rw [containsCompPattern_iff]
  constructor
  · rintro ⟨c, hc, hord, hgap⟩
    refine ⟨c 0, c 1, hc (by decide), ?_⟩
    have hle : α (c 0) ≤ α (c 1) := (hord 0 1).mpr (by decide)
    have hdiff := hgap 0 1
    simp only [compPat02_zero, compPat02_one, Nat.cast_zero, Nat.cast_ofNat] at hdiff
    have h2 : |(0 : ℤ) - 2| = 2 := by decide
    have hneg : (α (c 0) : ℤ) - (α (c 1) : ℤ) ≤ 0 := by omega
    rw [h2, abs_of_nonpos hneg] at hdiff
    omega
  · rintro ⟨i, j, hij, hgap⟩
    refine ⟨![i, j], ?_, ?_, ?_⟩
    · intro s t hst
      fin_cases s <;> fin_cases t
      · exact absurd hst (lt_irrefl _)
      · exact hij
      · exact absurd hst (by decide)
      · exact absurd hst (lt_irrefl _)
    · intro s t
      fin_cases s <;> fin_cases t
      · simp
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          compPat02_zero, compPat02_one]
        omega
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          compPat02_zero, compPat02_one]
        omega
      · simp
    · intro s t
      fin_cases s <;> fin_cases t
      · simp
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          compPat02_zero, compPat02_one, Nat.cast_zero, Nat.cast_ofNat]
        have h2 : |(0 : ℤ) - 2| = 2 := by decide
        have hneg : (α i : ℤ) - (α j : ℤ) ≤ 0 := by omega
        rw [h2, abs_of_nonpos hneg]
        omega
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          compPat02_zero, compPat02_one, Nat.cast_zero, Nat.cast_ofNat]
        have h2 : |(2 : ℤ) - 0| = 2 := by decide
        have hpos : 0 ≤ (α j : ℤ) - (α i : ℤ) := by omega
        rw [h2, abs_of_nonneg hpos]
        omega
      · simp

/-- A weak composition `α` avoids `(0, 2)` if and only if `α j ≤ α i + 1` for all `i < j`. -/
theorem avoidsCompPattern_compPat02_iff (α : Fin n → ℕ) :
    AvoidsCompPattern α compPat02 ↔ ∀ i j : Fin n, i < j → α j ≤ α i + 1 := by
  rw [avoidsCompPattern_iff, containsCompPattern_compPat02_iff]
  push Not
  constructor
  · intro h i j hij
    have hlt := h i j hij
    omega
  · intro h i j hij
    have hle := h i j hij
    omega

/-- Integer-difference characterization of `(0, 2)` avoidance: `α` avoids `(0, 2)` if and only if
`(α j : ℤ) - (α i : ℤ) ≤ 1` for all `i < j`. -/
theorem avoidsCompPattern_compPat02_iff_forall_sub_le_one (α : Fin n → ℕ) :
    AvoidsCompPattern α compPat02 ↔
      ∀ i j : Fin n, i < j → (α j : ℤ) - (α i : ℤ) ≤ 1 := by
  rw [avoidsCompPattern_compPat02_iff]
  constructor
  · intro h i j hij
    have hle := h i j hij
    omega
  · intro h i j hij
    have hle := h i j hij
    omega

/-- Negated-existence characterization of `(0, 2)` avoidance in integer arithmetic: `α` avoids
`(0, 2)` if and only if there do not exist `i < j` with `2 ≤ (α j : ℤ) - (α i : ℤ)`. -/
theorem avoidsCompPattern_compPat02_iff_not_exists_two_le_sub (α : Fin n → ℕ) :
    AvoidsCompPattern α compPat02 ↔
      ¬ ∃ i j : Fin n, i < j ∧ 2 ≤ (α j : ℤ) - (α i : ℤ) := by
  rw [avoidsCompPattern_iff, containsCompPattern_compPat02_iff]
  refine not_congr ?_
  constructor
  · rintro ⟨i, j, hij, h⟩
    exact ⟨i, j, hij, by omega⟩
  · rintro ⟨i, j, hij, h⟩
    exact ⟨i, j, hij, by omega⟩

/-- Every weakly decreasing (antitone) composition (i.e., partition) avoids `(0, 2)`. -/
theorem avoidsCompPattern_compPat02_of_antitone {α : Fin n → ℕ} (hα : Antitone α) :
    AvoidsCompPattern α compPat02 := by
  rw [avoidsCompPattern_compPat02_iff]
  intro i j hij
  exact (hα hij.le).trans (Nat.le_succ _)

/-- Zero-padding invariance of `(0, 2)` containment: if `β : Fin m → ℕ` extends
`α : Fin n → ℕ` (`n ≤ m`) by zeros for indices `≥ n`, then `β` contains `(0, 2)` iff `α`
does. -/
theorem containsCompPattern_compPat02_iff_of_zero_pad {m : ℕ} {α : Fin n → ℕ}
    {β : Fin m → ℕ} (hnm : n ≤ m) (hext : ∀ i : Fin n, β (Fin.castLE hnm i) = α i)
    (hzero : ∀ j : Fin m, n ≤ j.1 → β j = 0) :
    ContainsCompPattern β compPat02 ↔ ContainsCompPattern α compPat02 := by
  rw [containsCompPattern_compPat02_iff, containsCompPattern_compPat02_iff]
  constructor
  · rintro ⟨i, j, hij, hgap⟩
    have hj_lt : j.1 < n := by
      by_contra hge
      push Not at hge
      have hβj : β j = 0 := hzero j hge
      omega
    have hi_lt : i.1 < n := lt_trans hij hj_lt
    refine ⟨⟨i.1, hi_lt⟩, ⟨j.1, hj_lt⟩, hij, ?_⟩
    have hi_eq : β (Fin.castLE hnm ⟨i.1, hi_lt⟩) = α ⟨i.1, hi_lt⟩ := hext ⟨i.1, hi_lt⟩
    have hj_eq : β (Fin.castLE hnm ⟨j.1, hj_lt⟩) = α ⟨j.1, hj_lt⟩ := hext ⟨j.1, hj_lt⟩
    have hci : Fin.castLE hnm ⟨i.1, hi_lt⟩ = i := Fin.ext rfl
    have hcj : Fin.castLE hnm ⟨j.1, hj_lt⟩ = j := Fin.ext rfl
    rw [hci] at hi_eq
    rw [hcj] at hj_eq
    omega
  · rintro ⟨i, j, hij, hgap⟩
    refine ⟨Fin.castLE hnm i, Fin.castLE hnm j, hij, ?_⟩
    rw [hext i, hext j]
    exact hgap

/-- Zero-padding invariance of `(0, 2)` avoidance: if `β : Fin m → ℕ` extends
`α : Fin n → ℕ` (`n ≤ m`) by zeros for indices `≥ n`, then `β` avoids `(0, 2)` iff `α`
does. -/
theorem avoidsCompPattern_compPat02_iff_of_zero_pad {m : ℕ} {α : Fin n → ℕ}
    {β : Fin m → ℕ} (hnm : n ≤ m) (hext : ∀ i : Fin n, β (Fin.castLE hnm i) = α i)
    (hzero : ∀ j : Fin m, n ≤ j.1 → β j = 0) :
    AvoidsCompPattern β compPat02 ↔ AvoidsCompPattern α compPat02 := by
  rw [avoidsCompPattern_iff, avoidsCompPattern_iff,
    containsCompPattern_compPat02_iff_of_zero_pad hnm hext hzero]

end Pattern02Characterizations

/-! ### Canonical Extremal `(0, 2)` Witness Selectors -/

section ExtremalPattern02

variable {n : ℕ}

/-- The finite set of indices `i : Fin n` serving as the first entry of a `(0, 2)` pattern in `α`,
that is, indices `i` for which there exists `k > i` with `α i + 2 ≤ α k`. -/
def compPat02FirstCandidates (α : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∃ k : Fin n, i < k ∧ α i + 2 ≤ α k

/-- Defining equality for `compPat02FirstCandidates`. -/
theorem compPat02FirstCandidates_def (α : Fin n → ℕ) :
    compPat02FirstCandidates α =
      Finset.univ.filter fun i ↦ ∃ k : Fin n, i < k ∧ α i + 2 ≤ α k :=
  rfl

@[simp]
lemma mem_compPat02FirstCandidates {α : Fin n → ℕ} {i : Fin n} :
    i ∈ compPat02FirstCandidates α ↔ ∃ k : Fin n, i < k ∧ α i + 2 ≤ α k := by
  simp [compPat02FirstCandidates]

/-- `compPat02FirstCandidates α` is nonempty if and only if `α` contains `(0, 2)`. -/
theorem compPat02FirstCandidates_nonempty_iff (α : Fin n → ℕ) :
    (compPat02FirstCandidates α).Nonempty ↔ ContainsCompPattern α compPat02 := by
  rw [containsCompPattern_compPat02_iff]
  constructor
  · rintro ⟨i, hi⟩
    rcases mem_compPat02FirstCandidates.mp hi with ⟨k, hik, hgap⟩
    exact ⟨i, k, hik, hgap⟩
  · rintro ⟨i, k, hik, hgap⟩
    exact ⟨i, mem_compPat02FirstCandidates.mpr ⟨k, hik, hgap⟩⟩

/-- The largest first index `i₀` of a `(0, 2)` pattern in `α`. -/
def extremalCompPat02First {α : Fin n → ℕ} (hα : ContainsCompPattern α compPat02) : Fin n :=
  (compPat02FirstCandidates α).max' ((compPat02FirstCandidates_nonempty_iff α).mpr hα)

/-- Defining equality for `extremalCompPat02First`. -/
theorem extremalCompPat02First_def {α : Fin n → ℕ} (hα : ContainsCompPattern α compPat02) :
    extremalCompPat02First hα =
      (compPat02FirstCandidates α).max' ((compPat02FirstCandidates_nonempty_iff α).mpr hα) :=
  rfl

/-- `extremalCompPat02First hα` belongs to `compPat02FirstCandidates α`. -/
theorem extremalCompPat02First_mem {α : Fin n → ℕ} (hα : ContainsCompPattern α compPat02) :
    extremalCompPat02First hα ∈ compPat02FirstCandidates α :=
  Finset.max'_mem _ _

/-- Maximality of `extremalCompPat02First hα`: every first index `i` of a `(0, 2)` witness
`(i, k)` in `α` satisfies `i ≤ extremalCompPat02First hα`. -/
theorem le_extremalCompPat02First {α : Fin n → ℕ} (hα : ContainsCompPattern α compPat02)
    {i k : Fin n} (hik : i < k) (hgap : α i + 2 ≤ α k) :
    i ≤ extremalCompPat02First hα :=
  Finset.le_max' _ i (mem_compPat02FirstCandidates.mpr ⟨k, hik, hgap⟩)

/-- The finite set of second indices `k > extremalCompPat02First hα` forming a `(0, 2)` pattern
with `extremalCompPat02First hα`. -/
def compPat02SecondCandidates {α : Fin n → ℕ} (hα : ContainsCompPattern α compPat02) :
    Finset (Fin n) :=
  Finset.univ.filter fun k ↦
    extremalCompPat02First hα < k ∧ α (extremalCompPat02First hα) + 2 ≤ α k

/-- Defining equality for `compPat02SecondCandidates`. -/
theorem compPat02SecondCandidates_def {α : Fin n → ℕ}
    (hα : ContainsCompPattern α compPat02) :
    compPat02SecondCandidates hα =
      Finset.univ.filter fun k ↦
        extremalCompPat02First hα < k ∧ α (extremalCompPat02First hα) + 2 ≤ α k :=
  rfl

@[simp]
lemma mem_compPat02SecondCandidates {α : Fin n → ℕ} (hα : ContainsCompPattern α compPat02)
    {k : Fin n} :
    k ∈ compPat02SecondCandidates hα ↔
      extremalCompPat02First hα < k ∧ α (extremalCompPat02First hα) + 2 ≤ α k := by
  simp [compPat02SecondCandidates]

/-- `compPat02SecondCandidates hα` is always nonempty. -/
theorem compPat02SecondCandidates_nonempty {α : Fin n → ℕ}
    (hα : ContainsCompPattern α compPat02) :
    (compPat02SecondCandidates hα).Nonempty := by
  rcases mem_compPat02FirstCandidates.mp (extremalCompPat02First_mem hα) with ⟨k, hik, hgap⟩
  exact ⟨k, mem_compPat02SecondCandidates hα |>.mpr ⟨hik, hgap⟩⟩

/-- The smallest second index `k₀ > extremalCompPat02First hα` forming a `(0, 2)` pattern
with `extremalCompPat02First hα`. -/
def extremalCompPat02Second {α : Fin n → ℕ} (hα : ContainsCompPattern α compPat02) : Fin n :=
  (compPat02SecondCandidates hα).min' (compPat02SecondCandidates_nonempty hα)

/-- Defining equality for `extremalCompPat02Second`. -/
theorem extremalCompPat02Second_def {α : Fin n → ℕ} (hα : ContainsCompPattern α compPat02) :
    extremalCompPat02Second hα =
      (compPat02SecondCandidates hα).min' (compPat02SecondCandidates_nonempty hα) :=
  rfl

/-- `extremalCompPat02Second hα` belongs to `compPat02SecondCandidates hα`. -/
theorem extremalCompPat02Second_mem {α : Fin n → ℕ} (hα : ContainsCompPattern α compPat02) :
    extremalCompPat02Second hα ∈ compPat02SecondCandidates hα :=
  Finset.min'_mem _ _

/-- The canonical extremal `(0, 2)` indices satisfy `i₀ < k₀`. -/
theorem extremalCompPat02First_lt_second {α : Fin n → ℕ}
    (hα : ContainsCompPattern α compPat02) :
    extremalCompPat02First hα < extremalCompPat02Second hα :=
  ((mem_compPat02SecondCandidates hα).mp (extremalCompPat02Second_mem hα)).1

/-- The canonical extremal `(0, 2)` indices satisfy `α i₀ + 2 ≤ α k₀`. -/
theorem add_two_le_apply_extremalCompPat02Second {α : Fin n → ℕ}
    (hα : ContainsCompPattern α compPat02) :
    α (extremalCompPat02First hα) + 2 ≤ α (extremalCompPat02Second hα) :=
  ((mem_compPat02SecondCandidates hα).mp (extremalCompPat02Second_mem hα)).2

/-- Minimality of `extremalCompPat02Second hα`: every second index `k > i₀` with
`α i₀ + 2 ≤ α k` satisfies `extremalCompPat02Second hα ≤ k`. -/
theorem extremalCompPat02Second_le {α : Fin n → ℕ} (hα : ContainsCompPattern α compPat02)
    {k : Fin n} (hik : extremalCompPat02First hα < k)
    (hgap : α (extremalCompPat02First hα) + 2 ≤ α k) :
    extremalCompPat02Second hα ≤ k :=
  Finset.min'_le _ k ((mem_compPat02SecondCandidates hα).mpr ⟨hik, hgap⟩)

/-- Intermediate-entry rigidity for the canonical extremal `(0, 2)` witness `(i₀, k₀)`:
every index `i` strictly between `i₀` and `k₀` satisfies `α i = α i₀ + 1`. -/
theorem apply_eq_add_one_of_between_extremalCompPat02 {α : Fin n → ℕ}
    (hα : ContainsCompPattern α compPat02) {i : Fin n}
    (hlo : extremalCompPat02First hα < i) (hhi : i < extremalCompPat02Second hα) :
    α i = α (extremalCompPat02First hα) + 1 := by
  have hupper : α i ≤ α (extremalCompPat02First hα) + 1 := by
    by_contra hgt
    have hle : extremalCompPat02Second hα ≤ i :=
      extremalCompPat02Second_le hα hlo (by omega)
    exact not_lt_of_ge hle hhi
  have hlower : α (extremalCompPat02First hα) + 1 ≤ α i := by
    by_contra hlt
    have hgap_i : α i + 2 ≤ α (extremalCompPat02Second hα) := by
      have hgap0 := add_two_le_apply_extremalCompPat02Second hα
      omega
    have hle : i ≤ extremalCompPat02First hα :=
      le_extremalCompPat02First hα hhi hgap_i
    exact not_lt_of_ge hle hlo
  omega

/-- Existential packaging of the canonical extremal `(0, 2)` witness `(i₀, k₀)`:
`i₀ < k₀`, `α i₀ + 2 ≤ α k₀`, every intermediate index `i₀ < i < k₀` satisfies
`α i = α i₀ + 1`, `i₀` is maximal among all `(0, 2)` first indices, and `k₀` is minimal
among all second indices paired with `i₀`. -/
theorem exists_extremal_compPat02_witness {α : Fin n → ℕ}
    (hα : ContainsCompPattern α compPat02) :
    ∃ i₀ k₀ : Fin n,
      i₀ < k₀ ∧
      α i₀ + 2 ≤ α k₀ ∧
      (∀ i : Fin n, i₀ < i → i < k₀ → α i = α i₀ + 1) ∧
      (∀ i k : Fin n, i < k → α i + 2 ≤ α k → i ≤ i₀) ∧
      (∀ k : Fin n, i₀ < k → α i₀ + 2 ≤ α k → k₀ ≤ k) :=
  ⟨extremalCompPat02First hα, extremalCompPat02Second hα,
    extremalCompPat02First_lt_second hα,
    add_two_le_apply_extremalCompPat02Second hα,
    fun _ hlo hhi ↦ apply_eq_add_one_of_between_extremalCompPat02 hα hlo hhi,
    fun _ _ hik hgap ↦ le_extremalCompPat02First hα hik hgap,
    fun _ hik hgap ↦ extremalCompPat02Second_le hα hik hgap⟩

end ExtremalPattern02

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: `(0, 1, 2)` contains `(0, 2)`. -/
theorem containsCompPattern_compPat012_compPat02 :
    ContainsCompPattern compPat012 compPat02 := by
  rw [containsCompPattern_compPat02_iff]
  exact ⟨0, 2, by decide, by decide⟩

/-- The Hodges--Yong pattern `(0, 0, 2, 2)` contains `(0, 2)`. -/
theorem containsCompPattern_compPat0022_compPat02 :
    ContainsCompPattern compPat0022 compPat02 := by
  rw [containsCompPattern_compPat02_iff]
  exact ⟨0, 2, by decide, by decide⟩

/-- The Hodges--Yong pattern `(0, 0, 2, 1)` contains `(0, 2)`. -/
theorem containsCompPattern_compPat0021_compPat02 :
    ContainsCompPattern compPat0021 compPat02 := by
  rw [containsCompPattern_compPat02_iff]
  exact ⟨0, 2, by decide, by decide⟩

/-- The Hodges--Yong pattern `(1, 0, 3, 2)` contains `(0, 2)`. -/
theorem containsCompPattern_compPat1032_compPat02 :
    ContainsCompPattern compPat1032 compPat02 := by
  rw [containsCompPattern_compPat02_iff]
  exact ⟨0, 2, by decide, by decide⟩

/-- The Hodges--Yong pattern `(1, 0, 2, 2)` contains `(0, 2)`. -/
theorem containsCompPattern_compPat1022_compPat02 :
    ContainsCompPattern compPat1022 compPat02 := by
  rw [containsCompPattern_compPat02_iff]
  exact ⟨1, 2, by decide, by decide⟩

/-- Non-vacuity witness for `ContainsCompPattern` on `Fin 3 → ℕ` and `Fin 2 → ℕ`. -/
theorem exists_containsCompPattern :
    ∃ (α : Fin 3 → ℕ) (β : Fin 2 → ℕ), ContainsCompPattern α β :=
  ⟨compPat012, compPat02, containsCompPattern_compPat012_compPat02⟩

/-- Negative witness for `ContainsCompPattern` on `Fin 3 → ℕ` and `Fin 2 → ℕ`. -/
theorem exists_not_containsCompPattern :
    ∃ (α : Fin 3 → ℕ) (β : Fin 2 → ℕ), ¬ ContainsCompPattern α β := by
  refine ⟨![2, 1, 0], compPat02, ?_⟩
  rw [← avoidsCompPattern_iff]
  exact avoidsCompPattern_compPat02_of_antitone (by decide)

/-- Non-vacuity witness for `AvoidsCompPattern` on `Fin 3 → ℕ` and `Fin 2 → ℕ`. -/
theorem exists_avoidsCompPattern :
    ∃ (α : Fin 3 → ℕ) (β : Fin 2 → ℕ), AvoidsCompPattern α β := by
  refine ⟨![2, 1, 0], compPat02, ?_⟩
  exact avoidsCompPattern_compPat02_of_antitone (by decide)

/-- Negative witness for `AvoidsCompPattern` on `Fin 3 → ℕ` and `Fin 2 → ℕ`. -/
theorem exists_not_avoidsCompPattern :
    ∃ (α : Fin 3 → ℕ) (β : Fin 2 → ℕ), ¬ AvoidsCompPattern α β :=
  ⟨compPat012, compPat02, not_not.mpr containsCompPattern_compPat012_compPat02⟩

/-- Sharpness witness: `(0, 1)` avoids `(0, 2)` even though it is not weakly decreasing. -/
theorem avoidsCompPattern_finTwo_zero_one_compPat02 :
    AvoidsCompPattern (![0, 1] : Fin 2 → ℕ) compPat02 := by
  decide

end Witnesses

end KeyPolynomial
