module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.NegOnePow

/-!
# $L_\infty$-Algebras, Unshuffles, Koszul Signs, and Maurer--Cartan Elements

This module develops strongly homotopy Lie algebras ($L_\infty$-algebras) over commutative rings,
using graded skew-symmetric multilinear operations `l k` of degree `2 - k` on an internally
`ℤ`-graded `R`-module `(L, ℒ)`:

1. **Unshuffles and graded Koszul signs**: `PaperLib.Equiv.Perm.IsUnshuffle`,
   `PaperLib.Equiv.Perm.unshuffleFinset`, `PaperLib.LInfty.koszulSign` (symmetric Koszul sign for
   degree tuples `d : Fin k → ℤ`), and `PaperLib.LInfty.antisymmKoszulSign`
   (`Equiv.Perm.sign σ * koszulSign σ d`), including the composition cocycle identity
   `PaperLib.LInfty.koszulSign_mul` and adjacent-transposition formulas.
2. **$L_\infty$-algebra structure (`PaperLib.LInfty.IsLInftyAlgebra`)**: multilinear brackets
   `l k` with `l 0 = 0`, degree shift `2 - k`, graded skew-symmetry under `Equiv.Perm (Fin k)`,
   and the full higher homotopy Jacobi identities for all `n ≥ 1`. Includes
   `PaperLib.LInfty.isLInftyAlgebra_of_three` reducing the infinite Jacobi hierarchy for
   `3`-bracket $L_\infty$-algebras (`l k = 0` for `k ≥ 4`) to `n ∈ {1, 2, 3, 4, 5}`, and
   `PaperLib.LInfty.skew_of_adjacent_swap` reducing full `Equiv.Perm (Fin k)` skew-symmetry to
   adjacent transpositions.
3. **Maurer--Cartan locus (`PaperLib.LInfty.IsLInftyMC`)**: Maurer--Cartan curvature via
   finite-support sums of `((k.factorial : R)⁻¹) • l k (fun _ ↦ α)` (and invertible-`2, 3`
   specialization `PaperLib.LInfty.linftyMCCurvatureThree`).
4. **Nontrivial witnesses**: positive and negative witnesses on `ℤ`-graded `ℚ`-modules.

## Main declarations

- `PaperLib.Equiv.Perm.IsUnshuffle`, `PaperLib.Equiv.Perm.unshuffleFinset`,
  `PaperLib.Equiv.Perm.unshuffleFinset_zero`, `PaperLib.Equiv.Perm.unshuffleFinset_self`,
  `PaperLib.Equiv.Perm.unshuffleFinset_one_two`
- `PaperLib.LInfty.koszulSign`, `PaperLib.LInfty.antisymmKoszulSign`,
  `PaperLib.LInfty.koszulSign_mul`, `PaperLib.LInfty.antisymmKoszulSign_mul`,
  `PaperLib.LInfty.koszulSign_swap_castSucc_succ`,
  `PaperLib.LInfty.antisymmKoszulSign_swap_castSucc_succ`
- `PaperLib.LInfty.linftyJacobiSummand`, `PaperLib.LInfty.linftyJacobiSummand_def`,
  `PaperLib.LInfty.linftyJacobiTerm`, `PaperLib.LInfty.linftyJacobiTerm_def`,
  `PaperLib.LInfty.IsLInftyAlgebra`, `PaperLib.LInfty.skew_of_adjacent_swap`,
  `PaperLib.LInfty.isLInftyAlgebra_of_three`, `PaperLib.LInfty.linftyMCCurvature`,
  `PaperLib.LInfty.linftyMCCurvatureThree`, `PaperLib.LInfty.IsLInftyMC`
- `PaperLib.LInfty.not_isLInftyAlgebra_nonSkew`
-/

public section

open scoped BigOperators

/-! ### 1. Unshuffles on `Fin n` -/

namespace PaperLib.Equiv.Perm

/-- A permutation `σ : Equiv.Perm (Fin n)` is an `(i, n - i)`-unshuffle if it is strictly
increasing on the first `i` indices (`a < i`) and strictly increasing on the remaining indices
(`i ≤ a`). When `i = 0` or `n ≤ i`, only the identity permutation is an unshuffle. -/
def IsUnshuffle (i n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ ⦃a b : Fin n⦄, (a : ℕ) < i → (b : ℕ) < i → a < b → σ a < σ b) ∧
    (∀ ⦃a b : Fin n⦄, i ≤ (a : ℕ) → i ≤ (b : ℕ) → a < b → σ a < σ b)

/-- Definitional unfolding of `PaperLib.Equiv.Perm.IsUnshuffle`. -/
theorem isUnshuffle_def (i n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsUnshuffle i n σ =
      ((∀ ⦃a b : Fin n⦄, (a : ℕ) < i → (b : ℕ) < i → a < b → σ a < σ b) ∧
        (∀ ⦃a b : Fin n⦄, i ≤ (a : ℕ) → i ≤ (b : ℕ) → a < b → σ a < σ b)) :=
  by rfl

/-- Characterization of `PaperLib.Equiv.Perm.IsUnshuffle`. -/
@[grind =]
theorem isUnshuffle_iff {i n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsUnshuffle i n σ ↔
      (∀ ⦃a b : Fin n⦄, (a : ℕ) < i → (b : ℕ) < i → a < b → σ a < σ b) ∧
        (∀ ⦃a b : Fin n⦄, i ≤ (a : ℕ) → i ≤ (b : ℕ) → a < b → σ a < σ b) :=
  Iff.rfl

/-- The identity permutation is always an `(i, n - i)`-unshuffle. -/
@[simp, grind .]
theorem isUnshuffle_one (i n : ℕ) : IsUnshuffle i n (1 : Equiv.Perm (Fin n)) :=
  ⟨fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ h⟩

private lemma strictMono_perm_eq_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : StrictMono σ) :
    σ = 1 := by
  ext a
  have hcard1 : Finset.card (Finset.Iio a) = (a : ℕ) := Fin.card_Iio a
  have hcard2 : Finset.card (Finset.Iio (σ a)) = (σ a : ℕ) := Fin.card_Iio (σ a)
  have hbij : (Finset.Iio a).image σ = Finset.Iio (σ a) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Iio]
    refine ⟨?_, fun hx ↦ ⟨σ⁻¹ x, ?_, by simp⟩⟩
    · rintro ⟨y, hy, rfl⟩; exact h hy
    · by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with hEq | hlt
      · have hσ : σ a = x := by simpa using congrArg σ hEq
        exact (ne_of_lt hx) hσ.symm
      · have hσ : σ a < x := by simpa using h hlt
        exact lt_asymm hx hσ
  have hlen : Finset.card ((Finset.Iio a).image σ) = Finset.card (Finset.Iio a) :=
    Finset.card_image_of_injective _ σ.injective
  rw [hbij, hcard2, hcard1] at hlen
  exact hlen

/-- A `(0, n)`-unshuffle is necessarily the identity permutation. -/
@[simp, grind =]
theorem isUnshuffle_zero_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsUnshuffle 0 n σ ↔ σ = 1 := by
  refine ⟨fun ⟨_, h₂⟩ ↦ strictMono_perm_eq_one fun a b hab ↦ h₂ (Nat.zero_le _) (Nat.zero_le _) hab,
    fun h ↦ h ▸ isUnshuffle_one 0 n⟩

/-- An `(n, 0)`-unshuffle (or `(i, -)` with `n ≤ i`) is necessarily the identity permutation. -/
theorem isUnshuffle_of_le_iff {i n : ℕ} (hi : n ≤ i) {σ : Equiv.Perm (Fin n)} :
    IsUnshuffle i n σ ↔ σ = 1 := by
  refine ⟨fun ⟨h₁, _⟩ ↦ strictMono_perm_eq_one fun a b hab ↦
    h₁ (lt_of_lt_of_le a.2 hi) (lt_of_lt_of_le b.2 hi) hab,
    fun h ↦ h ▸ isUnshuffle_one i n⟩

/-- The `Finset` of all `(i, n - i)`-unshuffles in `Equiv.Perm (Fin n)`. -/
noncomputable def unshuffleFinset (i n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (IsUnshuffle i n)

/-- Membership in `unshuffleFinset i n` is equivalent to `IsUnshuffle i n`. -/
@[simp, grind =]
theorem mem_unshuffleFinset {i n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ unshuffleFinset i n ↔ IsUnshuffle i n σ := by
  classical
  simp [unshuffleFinset]

/-- The set of `(0, n)`-unshuffles is the singleton `{1}`. -/
@[simp]
theorem unshuffleFinset_zero (n : ℕ) :
    unshuffleFinset 0 n = {1} := by
  ext σ; rw [Finset.mem_singleton, mem_unshuffleFinset, isUnshuffle_zero_iff]

/-- The set of `(n, 0)`-unshuffles is the singleton `{1}`. -/
@[simp]
theorem unshuffleFinset_self (n : ℕ) :
    unshuffleFinset n n = {1} := by
  ext σ; rw [Finset.mem_singleton, mem_unshuffleFinset, isUnshuffle_of_le_iff le_rfl]

/-- For `n = 2`, the `(1, 1)`-unshuffles are precisely `{1, Equiv.swap 0 1}`. -/
theorem unshuffleFinset_one_two :
    unshuffleFinset 1 2 = ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by
  ext σ
  simp only [mem_unshuffleFinset, isUnshuffle_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _
    rcases Nat.lt_or_ge (σ 0 : ℕ) 1 with h0' | h0' <;>
      rcases Nat.lt_or_ge (σ 1 : ℕ) 1 with h1' | h1'
    · have h0 : σ 0 = 0 := Fin.ext (by omega)
      have h1 : σ 1 = 0 := Fin.ext (by omega)
      exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · have h0 : σ 0 = 0 := Fin.ext (by omega)
      have h1 : σ 1 = 1 := Fin.ext (by omega)
      left; refine Equiv.ext fun i ↦ ?_; fin_cases i <;> [exact h0; exact h1]
    · have h0 : σ 0 = 1 := Fin.ext (by omega)
      have h1 : σ 1 = 0 := Fin.ext (by omega)
      right; refine Equiv.ext fun i ↦ ?_; fin_cases i <;> simp [h0, h1]
    · have h0 : σ 0 = 1 := Fin.ext (by omega)
      have h1 : σ 1 = 1 := Fin.ext (by omega)
      exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  · intro _
    refine ⟨fun a b ha hb hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
    · have _ : (a : ℕ) < (b : ℕ) := hab; omega
    · have _ : (a : ℕ) < (b : ℕ) := hab; omega

end PaperLib.Equiv.Perm

/-! ### 2. Graded Koszul signs -/

namespace PaperLib.LInfty

/-- The symmetric graded Koszul sign `∏_{a < b, σ⁻¹ b < σ⁻¹ a} (-1)^{d a * d b}` associated to a
permutation `σ : Equiv.Perm (Fin k)` and a degree assignment `d : Fin k → ℤ`. -/
def koszulSign {k : ℕ} (σ : Equiv.Perm (Fin k)) (d : Fin k → ℤ) : ℤˣ :=
  ∏ a : Fin k, ∏ b ∈ Finset.univ.filter (fun b : Fin k ↦ a < b),
    if σ⁻¹ b < σ⁻¹ a then (d a * d b).negOnePow else 1

/-- Definitional unfolding of `PaperLib.LInfty.koszulSign`. -/
theorem koszulSign_def {k : ℕ} (σ : Equiv.Perm (Fin k)) (d : Fin k → ℤ) :
    koszulSign σ d =
      ∏ a : Fin k, ∏ b ∈ Finset.univ.filter (fun b : Fin k ↦ a < b),
        if σ⁻¹ b < σ⁻¹ a then (d a * d b).negOnePow else 1 :=
  by rfl

/-- The symmetric Koszul sign of the identity permutation is `1`. -/
@[simp, grind =]
theorem koszulSign_one {k : ℕ} (d : Fin k → ℤ) :
    koszulSign (1 : Equiv.Perm (Fin k)) d = 1 := by
  refine Finset.prod_eq_one fun a _ ↦ Finset.prod_eq_one fun b hb ↦ ?_
  have hab : a < b := (Finset.mem_filter.mp hb).2
  simp [not_lt.mpr hab.le]

/-- Every Koszul sign squares to `1`. -/
theorem koszulSign_mul_self {k : ℕ} (σ : Equiv.Perm (Fin k)) (d : Fin k → ℤ) :
    koszulSign σ d * koszulSign σ d = 1 :=
  Int.units_mul_self _

/-- When all degrees are `0`, `koszulSign σ d = 1`. -/
theorem koszulSign_zero {k : ℕ} (σ : Equiv.Perm (Fin k)) (d : Fin k → ℤ)
    (hd : ∀ i, d i = 0) : koszulSign σ d = 1 := by
  refine Finset.prod_eq_one fun a _ ↦ Finset.prod_eq_one fun b _ ↦ ?_
  split_ifs <;> simp [hd a]

/-- When all degrees are `1` (`odd`), `koszulSign σ (fun _ ↦ 1) = Equiv.Perm.sign σ`. -/
@[simp]
theorem koszulSign_const_one {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    koszulSign σ (fun _ ↦ 1) = Equiv.Perm.sign σ := by
  rw [← Equiv.Perm.sign_inv σ, Equiv.Perm.sign_eq_prod_prod_Ioi]
  simp only [koszulSign_def, one_mul, Int.negOnePow_one]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hset : Finset.univ.filter (fun b : Fin k ↦ a < b) = Finset.Ioi a := by
    ext b; simp [Finset.mem_Ioi]
  rw [hset]
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  have hab : a < b := Finset.mem_Ioi.mp hb
  have hne : σ⁻¹ a ≠ σ⁻¹ b := σ⁻¹.injective.ne hab.ne
  change (if (σ⁻¹ b) < (σ⁻¹ a) then (-1 : ℤˣ) else 1) =
    if (σ⁻¹ a) < (σ⁻¹ b) then 1 else -1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_right hlt.not_gt, ite_eq_left hlt]
  · rw [ite_eq_left hgt, ite_eq_right hgt.not_gt]

private lemma koszulSign_eq_prod_ordered {k : ℕ} (σ : Equiv.Perm (Fin k)) (d : Fin k → ℤ) :
    koszulSign σ d =
      ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        if σ⁻¹ p.2 < σ⁻¹ p.1 then (d p.1 * d p.2).negOnePow else 1 := by
  rw [koszulSign_def, Finset.prod_sigma']
  refine Finset.prod_bij (fun (p : Σ _ : Fin k, Fin k) _ ↦ (p.1, p.2)) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
    exact hp
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    cases h.1; cases h.2; rfl
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    exact ⟨⟨a, b⟩, by simp [hab], rfl⟩
  · intro ⟨a, b⟩ _; rfl

/-- Composition cocycle law for `PaperLib.LInfty.koszulSign`:
`koszulSign (σ * τ) d = koszulSign σ d * koszulSign τ (d ∘ σ)`. -/
theorem koszulSign_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (d : Fin k → ℤ) :
    koszulSign (σ * τ) d = koszulSign σ d * koszulSign τ (d ∘ σ) := by
  rw [koszulSign_eq_prod_ordered, koszulSign_eq_prod_ordered, koszulSign_eq_prod_ordered]
  let S := Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)
  have hsplit :
      (∏ p ∈ S, if (σ * τ)⁻¹ p.2 < (σ * τ)⁻¹ p.1 then (d p.1 * d p.2).negOnePow else 1) =
        (∏ p ∈ S, if σ⁻¹ p.2 < σ⁻¹ p.1 then (d p.1 * d p.2).negOnePow else 1) *
          (∏ p ∈ S,
            if (σ⁻¹ p.1 < σ⁻¹ p.2 ∧ τ⁻¹ (σ⁻¹ p.2) < τ⁻¹ (σ⁻¹ p.1)) ∨
                (σ⁻¹ p.2 < σ⁻¹ p.1 ∧ τ⁻¹ (σ⁻¹ p.1) < τ⁻¹ (σ⁻¹ p.2))
            then (d p.1 * d p.2).negOnePow else 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : σ⁻¹ p.1 ≠ σ⁻¹ p.2 := σ⁻¹.injective.ne (ne_of_lt hlt)
    have hne' : τ⁻¹ (σ⁻¹ p.1) ≠ τ⁻¹ (σ⁻¹ p.2) := τ⁻¹.injective.ne hne
    have hinv : (σ * τ)⁻¹ = τ⁻¹ * σ⁻¹ := mul_inv_rev σ τ
    rw [hinv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rcases lt_or_gt_of_ne hne with hab | hba <;> rcases lt_or_gt_of_ne hne' with hta | htb
    · rw [ite_eq_right hta.not_gt, ite_eq_right hab.not_gt, ite_eq_right ?_, one_mul]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact hta.not_gt h
      · exact hab.not_gt h
    · rw [ite_eq_left htb, ite_eq_right hab.not_gt, ite_eq_left (Or.inl ⟨hab, htb⟩), one_mul]
    · rw [ite_eq_right hta.not_gt, ite_eq_left hba, ite_eq_left (Or.inr ⟨hba, hta⟩),
        Int.units_mul_self]
    · refine Eq.trans (ite_eq_left htb) ?_
      rw [ite_eq_left hba, ite_eq_right ?_, mul_one]
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hba.not_gt h
      · exact htb.not_gt h
  rw [hsplit]
  congr 1
  refine Finset.prod_bij
    (fun p _ ↦ if σ⁻¹ p.1 < σ⁻¹ p.2 then (σ⁻¹ p.1, σ⁻¹ p.2) else (σ⁻¹ p.2, σ⁻¹ p.1))
    ?_ ?_ ?_ ?_
  · intro p hp
    have hne : σ⁻¹ p.1 ≠ σ⁻¹ p.2 := σ⁻¹.injective.ne (ne_of_lt (Finset.mem_filter.mp hp).2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne hne with hab | hba
    · rw [ite_eq_left hab]; exact hab
    · rw [ite_eq_right hba.not_gt]; exact hba
  · intro p₁ hp₁ p₂ hp₂ h
    have hp₁' : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
    have hp₂' : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
    have hne₁ : σ⁻¹ p₁.1 ≠ σ⁻¹ p₁.2 := σ⁻¹.injective.ne (ne_of_lt hp₁')
    have hne₂ : σ⁻¹ p₂.1 ≠ σ⁻¹ p₂.2 := σ⁻¹.injective.ne (ne_of_lt hp₂')
    rcases lt_or_gt_of_ne hne₁ with h₁ | h₁ <;> rcases lt_or_gt_of_ne hne₂ with h₂ | h₂
    · simp only [h₁, h₂, ↓reduceIte, Prod.mk.injEq] at h
      exact Prod.ext (σ⁻¹.injective h.1) (σ⁻¹.injective h.2)
    · simp only [h₁, h₂.not_gt, ↓reduceIte, Prod.mk.injEq] at h
      have h12 : p₁.1 = p₂.2 := σ⁻¹.injective h.1
      have h21 : p₁.2 = p₂.1 := σ⁻¹.injective h.2
      omega
    · simp only [h₁.not_gt, h₂, ↓reduceIte, Prod.mk.injEq] at h
      have h12 : p₁.2 = p₂.1 := σ⁻¹.injective h.1
      have h21 : p₁.1 = p₂.2 := σ⁻¹.injective h.2
      omega
    · simp only [h₁.not_gt, h₂.not_gt, ↓reduceIte, Prod.mk.injEq] at h
      exact Prod.ext (σ⁻¹.injective h.2) (σ⁻¹.injective h.1)
  · intro q hq
    have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hne : σ q.1 ≠ σ q.2 := σ.injective.ne (ne_of_lt hq')
    rcases lt_or_gt_of_ne hne with h₁ | h₁
    · refine ⟨(σ q.1, σ q.2), by simp [S, h₁], ?_⟩
      simp [hq']
    · refine ⟨(σ q.2, σ q.1), by simp [S, h₁], ?_⟩
      simp [hq'.not_gt]
  · intro p hp
    have hne : σ⁻¹ p.1 ≠ σ⁻¹ p.2 := σ⁻¹.injective.ne (ne_of_lt (Finset.mem_filter.mp hp).2)
    rcases lt_or_gt_of_ne hne with h₁ | h₁
    · rw [ite_eq_left (c := σ⁻¹ p.1 < σ⁻¹ p.2) h₁]
      dsimp only
      simp only [Equiv.Perm.coe_inv, Function.comp_apply, Equiv.apply_symm_apply]
      refine ite_congr (propext ⟨?_, fun h ↦ Or.inl ⟨h₁, h⟩⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · exact absurd h h₁.not_gt
    · rw [ite_eq_right (c := σ⁻¹ p.1 < σ⁻¹ p.2) h₁.not_gt]
      dsimp only
      simp only [Equiv.Perm.coe_inv, Function.comp_apply, Equiv.apply_symm_apply]
      refine ite_congr (propext ⟨?_, fun h ↦ Or.inr ⟨h₁, h⟩⟩)
        (fun _ ↦ by rw [mul_comm]) (fun _ ↦ rfl)
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h h₁.not_gt
      · exact h

/-- Antisymmetric Koszul sign `χ(σ) = (-1)^σ koszulSign(σ, d)` appearing in graded skew-symmetry
`l_k(v_{σ(0)}, …, v_{σ(k-1)}) = χ(σ) l_k(v_0, …, v_{k-1})`. -/
def antisymmKoszulSign {k : ℕ} (σ : Equiv.Perm (Fin k)) (d : Fin k → ℤ) : ℤˣ :=
  Equiv.Perm.sign σ * koszulSign σ d

/-- Definitional unfolding of `PaperLib.LInfty.antisymmKoszulSign`. -/
theorem antisymmKoszulSign_def {k : ℕ} (σ : Equiv.Perm (Fin k)) (d : Fin k → ℤ) :
    antisymmKoszulSign σ d = Equiv.Perm.sign σ * koszulSign σ d :=
  by rfl

/-- Antisymmetric Koszul sign of the identity permutation is `1`. -/
@[simp, grind =]
theorem antisymmKoszulSign_one {k : ℕ} (d : Fin k → ℤ) :
    antisymmKoszulSign (1 : Equiv.Perm (Fin k)) d = 1 := by
  simp [antisymmKoszulSign_def]

/-- Every antisymmetric Koszul sign squares to `1`. -/
theorem antisymmKoszulSign_mul_self {k : ℕ} (σ : Equiv.Perm (Fin k)) (d : Fin k → ℤ) :
    antisymmKoszulSign σ d * antisymmKoszulSign σ d = 1 :=
  Int.units_mul_self _

/-- Composition cocycle law for `PaperLib.LInfty.antisymmKoszulSign`:
`antisymmKoszulSign (σ * τ) d = antisymmKoszulSign σ d * antisymmKoszulSign τ (d ∘ σ)`. -/
theorem antisymmKoszulSign_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (d : Fin k → ℤ) :
    antisymmKoszulSign (σ * τ) d =
      antisymmKoszulSign σ d * antisymmKoszulSign τ (d ∘ σ) := by
  simp only [antisymmKoszulSign_def, Equiv.Perm.sign_mul, koszulSign_mul]
  rw [mul_mul_mul_comm]

/-- When all degrees are `1`, `antisymmKoszulSign σ (fun _ ↦ 1) = 1`. -/
@[simp]
theorem antisymmKoszulSign_const_one {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    antisymmKoszulSign σ (fun _ ↦ 1) = 1 := by
  simp [antisymmKoszulSign_def]

/-- Symmetric Koszul sign of an adjacent transposition `Equiv.swap i.castSucc i.succ`. -/
@[simp]
theorem koszulSign_swap_castSucc_succ {k : ℕ} (i : Fin k) (d : Fin (k + 1) → ℤ) :
    koszulSign (Equiv.swap i.castSucc i.succ) d = (d i.castSucc * d i.succ).negOnePow := by
  rw [koszulSign_eq_prod_ordered]
  let p₀ : Fin (k + 1) × Fin (k + 1) := (i.castSucc, i.succ)
  have hlt₀ : i.castSucc < i.succ := Fin.castSucc_lt_succ (i := i)
  have hp₀ : p₀ ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2) := by
    simp [p₀, hlt₀]
  rw [Finset.prod_eq_single p₀]
  · simp [p₀, hlt₀]
  · intro p hp hpne
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    change (if (Equiv.swap i.castSucc i.succ).symm p.2 <
        (Equiv.swap i.castSucc i.succ).symm p.1 then (d p.1 * d p.2).negOnePow else 1) = 1
    rw [Equiv.symm_swap]
    suffices hnot : ¬ Equiv.swap i.castSucc i.succ p.2 < Equiv.swap i.castSucc i.succ p.1 by
      simp [hnot]
    have hne : p.1 ≠ i.castSucc ∨ p.2 ≠ i.succ := by
      by_contra h; push Not at h; exact hpne (Prod.ext h.1 h.2)
    by_cases h1 : p.1 = i.castSucc
    · have h2 : p.2 ≠ i.succ := by
        cases hne with
        | inl ha => exact absurd h1 ha
        | inr hb => exact hb
      have hgt : i.succ < p.2 := by
        have hlt1 : (i.castSucc : ℕ) < (p.2 : ℕ) := h1 ▸ hlt
        have hne2 : (p.2 : ℕ) ≠ (i.succ : ℕ) := fun heq ↦ h2 (Fin.ext heq)
        exact Fin.lt_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc] at *; omega)
      rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne]
      · exact not_lt.mpr hgt.le
      · exact ne_of_gt (lt_trans hlt₀ hgt)
      · exact h2
    · by_cases h1' : p.1 = i.succ
      · have hgt : i.succ < p.2 := h1' ▸ hlt
        rw [h1', Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
        · exact not_lt.mpr (lt_trans hlt₀ hgt).le
        · exact ne_of_gt (lt_trans hlt₀ hgt)
        · exact hgt.ne'
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h1']
        by_cases h2 : p.2 = i.castSucc
        · have hlt' : p.1 < i.castSucc := h2 ▸ hlt
          rw [h2, Equiv.swap_apply_left]
          exact not_lt.mpr (lt_trans hlt' hlt₀).le
        · by_cases h2' : p.2 = i.succ
          · have hlt' : p.1 < i.castSucc := by
              have hlt2 : (p.1 : ℕ) < (i.succ : ℕ) := h2' ▸ hlt
              have hne1 : (p.1 : ℕ) ≠ (i.castSucc : ℕ) := fun heq ↦ h1 (Fin.ext heq)
              exact Fin.lt_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc] at *; omega)
            rw [h2', Equiv.swap_apply_right]
            exact not_lt.mpr hlt'.le
          · rw [Equiv.swap_apply_of_ne_of_ne h2 h2']
            exact not_lt.mpr hlt.le
  · intro h; exact absurd hp₀ h

/-- Antisymmetric Koszul sign of an adjacent transposition `Equiv.swap i.castSucc i.succ`. -/
@[simp]
theorem antisymmKoszulSign_swap_castSucc_succ {k : ℕ} (i : Fin k) (d : Fin (k + 1) → ℤ) :
    antisymmKoszulSign (Equiv.swap i.castSucc i.succ) d =
      -(d i.castSucc * d i.succ).negOnePow := by
  rw [antisymmKoszulSign_def, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne,
    koszulSign_swap_castSucc_succ]
  exact neg_one_mul _

/-! ### 3. $L_\infty$-algebras and Maurer--Cartan elements -/

private lemma perm_closure_adjacent_swaps {k : ℕ} :
    Subgroup.closure {σ : Equiv.Perm (Fin (k + 1)) |
      ∃ i : Fin k, σ = Equiv.swap i.castSucc i.succ} = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact Subgroup.one_mem _
  | @swap_mul f x y hne ih =>
    refine Subgroup.mul_mem _ ?_ ih
    clear f ih
    wlog hlt : x < y generalizing x y
    · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      rw [Equiv.swap_comm]
      exact this y x hne.symm hgt
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hlt)
    induction m generalizing x y with
    | zero =>
      have hy : y = ⟨(x : ℕ) + 1, by omega⟩ := Fin.ext (by omega)
      have hx : (x : ℕ) < k := by omega
      refine Subgroup.subset_closure ⟨⟨x, hx⟩, ?_⟩
      congr 1
    | succ m ihm =>
      have hx1 : (x : ℕ) + 1 < k + 1 := by omega
      let x₁ : Fin (k + 1) := ⟨(x : ℕ) + 1, hx1⟩
      have hxx1 : x < x₁ := Fin.lt_def.mpr (by simp [x₁])
      have hx1y : x₁ < y := Fin.lt_def.mpr (by simp only [x₁]; omega)
      have h1 : Equiv.swap x x₁ ∈ Subgroup.closure
          {σ : Equiv.Perm (Fin (k + 1)) | ∃ i : Fin k, σ = Equiv.swap i.castSucc i.succ} := by
        refine Subgroup.subset_closure ⟨⟨x, by omega⟩, ?_⟩
        congr 1
      have h2 : Equiv.swap x₁ y ∈ Subgroup.closure
          {σ : Equiv.Perm (Fin (k + 1)) | ∃ i : Fin k, σ = Equiv.swap i.castSucc i.succ} :=
        ihm x₁ y hx1y.ne hx1y (by simp only [x₁]; omega)
      have hconj : Equiv.swap x y = Equiv.swap x x₁ * Equiv.swap x₁ y * Equiv.swap x x₁ := by
        ext z
        by_cases hzx : z = x <;> by_cases hzy : z = y <;> by_cases hzx1 : z = x₁
        all_goals simp_all [Equiv.swap_apply_def, hxx1.ne, hxx1.ne.symm, hx1y.ne, hx1y.ne.symm,
          hlt.ne, hlt.ne.symm]
      rw [hconj]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) h1

/-- To prove full `Equiv.Perm (Fin k)` graded skew-symmetry for an `R`-multilinear map
`f : MultilinearMap R (fun _ : Fin k ↦ L) L`, it suffices to prove it for `k ≥ 2` on adjacent
transpositions `Equiv.swap i.castSucc i.succ`. -/
theorem skew_of_adjacent_swap {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ℤ → Submodule R L} {k : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L)
    (hadj : ∀ {m : ℕ} (hk : k = m + 1) (i : Fin m) ⦃d : Fin k → ℤ⦄ ⦃x : Fin k → L⦄,
      (∀ a, x a ∈ ℒ (d a)) →
      f (x ∘ (Equiv.swap (hk ▸ i.castSucc) (hk ▸ i.succ))) =
        antisymmKoszulSign (Equiv.swap (hk ▸ i.castSucc) (hk ▸ i.succ)) d • f x) :
    ∀ (σ : Equiv.Perm (Fin k)) ⦃d : Fin k → ℤ⦄ ⦃x : Fin k → L⦄,
      (∀ a, x a ∈ ℒ (d a)) → f (x ∘ σ) = antisymmKoszulSign σ d • f x := by
  cases k with
  | zero =>
    intro σ d x _
    have hσ : σ = 1 := Subsingleton.elim σ 1
    subst hσ; simp
  | succ m =>
    let H : Subgroup (Equiv.Perm (Fin (m + 1))) :=
      { carrier := {σ | ∀ ⦃d : Fin (m + 1) → ℤ⦄ ⦃x : Fin (m + 1) → L⦄,
          (∀ a, x a ∈ ℒ (d a)) → f (x ∘ σ) = antisymmKoszulSign σ d • f x}
        one_mem' := fun d x _ ↦ by simp
        mul_mem' := fun {σ τ} hσ hτ d x hx ↦ by
          have hcomp : x ∘ ⇑(σ * τ) = (x ∘ ⇑σ) ∘ ⇑τ := rfl
          rw [hcomp, hτ (d := d ∘ ⇑σ) (x := x ∘ ⇑σ) (fun a ↦ hx (σ a)), hσ hx, smul_smul,
            antisymmKoszulSign_mul, mul_comm (antisymmKoszulSign σ d)]
        inv_mem' := fun {σ} hσ d x hx ↦ by
          have h := hσ (d := d ∘ ⇑(σ⁻¹)) (x := x ∘ ⇑(σ⁻¹)) (fun a ↦ hx (σ⁻¹ a))
          have hcomp : (x ∘ ⇑(σ⁻¹)) ∘ ⇑σ = x := by ext a; simp
          rw [hcomp] at h
          have h1 : antisymmKoszulSign σ (d ∘ ⇑(σ⁻¹)) • f (x ∘ ⇑(σ⁻¹)) = f x := h.symm
          have hmul := congrArg (antisymmKoszulSign σ⁻¹ d • ·) h1
          simp only [smul_smul] at hmul
          have hsign : antisymmKoszulSign σ⁻¹ d * antisymmKoszulSign σ (d ∘ ⇑(σ⁻¹)) = 1 := by
            rw [← antisymmKoszulSign_mul, inv_mul_cancel, antisymmKoszulSign_one]
          rw [hsign, one_smul] at hmul
          exact hmul }
    have htop : Subgroup.closure {σ : Equiv.Perm (Fin (m + 1)) |
        ∃ i : Fin m, σ = Equiv.swap i.castSucc i.succ} ≤ H :=
      (Subgroup.closure_le H).mpr fun σ ⟨i, hσ⟩ d x hx ↦ hσ ▸ hadj rfl i hx
    rw [perm_closure_adjacent_swaps] at htop
    intro σ d x hx
    exact htop (Subgroup.mem_top σ) hx

section LInfinityAlgebra

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Split a `(Fin n → L)` tuple along an `(i, n - i)`-unshuffle `σ`, apply `l i` to the first
`i` entries, and feed the result together with the remaining `n - i` entries into
`l (n + 1 - i)`. -/
def linftyJacobiSummand (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L)
    {n : ℕ} (i : ℕ) (hi : i ≤ n) (σ : Equiv.Perm (Fin n)) (x : Fin n → L) : L :=
  let first : Fin i → L := fun a ↦ x (σ ⟨a.1, lt_of_lt_of_le a.2 hi⟩)
  let rest : Fin (n - i) → L := fun b ↦ x (σ ⟨i + b.1, by omega⟩)
  l (n + 1 - i) (Fin.cons (l i first) (fun b : Fin (n - i) ↦ rest b) ∘
    Fin.cast (by omega))

/-- Definitional formula for `PaperLib.LInfty.linftyJacobiSummand`. -/
theorem linftyJacobiSummand_def (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L)
    {n : ℕ} (i : ℕ) (hi : i ≤ n) (σ : Equiv.Perm (Fin n)) (x : Fin n → L) :
    linftyJacobiSummand l i hi σ x =
      l (n + 1 - i)
        (Fin.cons (l i (fun a : Fin i ↦ x (σ ⟨a.1, lt_of_lt_of_le a.2 hi⟩)))
          (fun b : Fin (n - i) ↦ x (σ ⟨i + b.1, by omega⟩)) ∘ Fin.cast (by omega)) :=
  by rfl

/-- The signed `n`-ary higher Jacobi sum
`∑_{i=1}^n (-1)^i ∑_{σ ∈ S_{(i, n-i)}} χ(σ) l_{n+1-i}(l_i(x_{σ(1)}, …, x_{σ(i)}), …)`. -/
noncomputable def linftyJacobiTerm
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L)
    (n : ℕ) (d : Fin n → ℤ) (x : Fin n → L) : L :=
  ∑ i : Fin n, (-1 : ℤ) ^ (i.1 + 1) •
    ∑ σ ∈ Equiv.Perm.unshuffleFinset (i.1 + 1) n,
      antisymmKoszulSign σ d • linftyJacobiSummand l (i.1 + 1) (by omega) σ x

/-- Definitional formula for `PaperLib.LInfty.linftyJacobiTerm`. -/
theorem linftyJacobiTerm_def
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L)
    (n : ℕ) (d : Fin n → ℤ) (x : Fin n → L) :
    linftyJacobiTerm l n d x =
      ∑ i : Fin n, (-1 : ℤ) ^ (i.1 + 1) •
        ∑ σ ∈ Equiv.Perm.unshuffleFinset (i.1 + 1) n,
          antisymmKoszulSign σ d • linftyJacobiSummand l (i.1 + 1) (by omega) σ x :=
  by rfl

/-- An **`L∞`-algebra** structure on an internally `ℤ`-graded `R`-module `(L, ℒ)` consists of
multilinear operations `l k : MultilinearMap R (fun _ : Fin k ↦ L) L` (`k : ℕ`) of degree `2 - k`
(`l 0 = 0`) that are graded skew-symmetric and satisfy the higher homotopy Jacobi identity
`linftyJacobiTerm l n d x = 0` for all `n ≥ 1` and all homogeneous tuples `x`. -/
class IsLInftyAlgebra (ℒ : ℤ → Submodule R L)
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L) : Prop where
  /-- Zero-arity bracket vanishes (uncurved $L_\infty$-algebra). -/
  zero_arity : l 0 = 0
  /-- Each `l k` (`k ≥ 1`) has degree `2 - k`. -/
  bracket_mem : ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃d : Fin k → ℤ⦄ ⦃x : Fin k → L⦄,
    (∀ a, x a ∈ ℒ (d a)) → l k x ∈ ℒ ((∑ a : Fin k, d a) + (2 - (k : ℤ)))
  /-- Graded skew-symmetry of `l k` under `Equiv.Perm (Fin k)`. -/
  skew : ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (σ : Equiv.Perm (Fin k)) ⦃d : Fin k → ℤ⦄ ⦃x : Fin k → L⦄,
    (∀ a, x a ∈ ℒ (d a)) → l k (x ∘ σ) = antisymmKoszulSign σ d • l k x
  /-- Higher homotopy Jacobi identity for all arities `n ≥ 1`. -/
  jacobi : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃d : Fin n → ℤ⦄ ⦃x : Fin n → L⦄,
    (∀ a, x a ∈ ℒ (d a)) → linftyJacobiTerm l n d x = 0

/-- Characterization of `PaperLib.LInfty.IsLInftyAlgebra`. -/
theorem isLInftyAlgebra_iff (ℒ : ℤ → Submodule R L)
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L) :
    IsLInftyAlgebra ℒ l ↔
      l 0 = 0 ∧
      (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃d : Fin k → ℤ⦄ ⦃x : Fin k → L⦄,
        (∀ a, x a ∈ ℒ (d a)) → l k x ∈ ℒ ((∑ a : Fin k, d a) + (2 - (k : ℤ)))) ∧
      (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (σ : Equiv.Perm (Fin k)) ⦃d : Fin k → ℤ⦄ ⦃x : Fin k → L⦄,
        (∀ a, x a ∈ ℒ (d a)) → l k (x ∘ σ) = antisymmKoszulSign σ d • l k x) ∧
      (∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃d : Fin n → ℤ⦄ ⦃x : Fin n → L⦄,
        (∀ a, x a ∈ ℒ (d a)) → linftyJacobiTerm l n d x = 0) :=
  ⟨fun h ↦ ⟨h.zero_arity, h.bracket_mem, h.skew, h.jacobi⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, h1, h2, h3⟩⟩

/-- For a `3`-bracket $L_\infty$-algebra (`l k = 0` for `k ≥ 4`), the infinite higher Jacobi
hierarchy reduces to the five arities `n ∈ {1, 2, 3, 4, 5}`. -/
theorem isLInftyAlgebra_of_three (ℒ : ℤ → Submodule R L)
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L)
    (h0 : l 0 = 0)
    (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0)
    (hmem : ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ 3 → ∀ ⦃d : Fin k → ℤ⦄ ⦃x : Fin k → L⦄,
      (∀ a, x a ∈ ℒ (d a)) → l k x ∈ ℒ ((∑ a : Fin k, d a) + (2 - (k : ℤ))))
    (hskew : ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ 3 → ∀ (σ : Equiv.Perm (Fin k)) ⦃d : Fin k → ℤ⦄
      ⦃x : Fin k → L⦄, (∀ a, x a ∈ ℒ (d a)) → l k (x ∘ σ) = antisymmKoszulSign σ d • l k x)
    (hj : ∀ ⦃n : ℕ⦄, 1 ≤ n → n ≤ 5 → ∀ ⦃d : Fin n → ℤ⦄ ⦃x : Fin n → L⦄,
      (∀ a, x a ∈ ℒ (d a)) → linftyJacobiTerm l n d x = 0) :
    IsLInftyAlgebra ℒ l where
  zero_arity := h0
  bracket_mem {k} hk d x hx := by
    by_cases hk3 : k ≤ 3
    · exact hmem hk hk3 hx
    · rw [hge4 (by omega), zero_apply]; exact zero_mem _
  skew {k} hk σ d x hx := by
    by_cases hk3 : k ≤ 3
    · exact hskew hk hk3 σ hx
    · rw [hge4 (by omega)]; simp
  jacobi {n} hn d x hx := by
    by_cases hn5 : n ≤ 5
    · exact hj hn hn5 hx
    · refine Finset.sum_eq_zero fun i _ ↦ smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
      refine smul_eq_zero_of_right _ ?_
      dsimp only [linftyJacobiSummand]
      by_cases hi3 : i.1 + 1 ≤ 3
      · have hge : 4 ≤ n + 1 - (i.1 + 1) := by omega
        rw [hge4 hge, zero_apply]
      · have hge : 4 ≤ i.1 + 1 := by omega
        rw [hge4 hge, zero_apply, MultilinearMap.map_coord_zero _
          ((0 : Fin (1 + (n - (i.1 + 1)))).cast (by omega)) (by simp)]

end LInfinityAlgebra

section MaurerCartan

/-- **Maurer--Cartan curvature** `∑ᶠ_{k ≥ 1} (1 / k!) l_k(α, …, α)` of an element `α : L`. -/
noncomputable def linftyMCCurvature (R : Type*) [Field R] {L : Type*} [AddCommGroup L]
    [Module R L] (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L) (α : L) : L :=
  ∑ᶠ k : ℕ, if 1 ≤ k then ((k.factorial : R)⁻¹) • l k (fun _ ↦ α) else 0

/-- Definitional formula for `PaperLib.LInfty.linftyMCCurvature`. -/
theorem linftyMCCurvature_def (R : Type*) [Field R] {L : Type*} [AddCommGroup L]
    [Module R L] (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L) (α : L) :
    linftyMCCurvature R l α =
      ∑ᶠ k : ℕ, if 1 ≤ k then ((k.factorial : R)⁻¹) • l k (fun _ ↦ α) else 0 :=
  by rfl

/-- Explicit `3`-term Maurer--Cartan curvature `l₁ α + ⅟2 • l₂(α, α) + ⅟6 • l₃(α, α, α)` over
any commutative ring in which `2` and `3` are invertible. -/
def linftyMCCurvatureThree {R L : Type*} [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    [AddCommGroup L] [Module R L] (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L)
    (α : L) : L :=
  l 1 (fun _ ↦ α) + ⅟(2 : R) • l 2 (fun _ ↦ α) + (⅟(2 : R) * ⅟(3 : R)) • l 3 (fun _ ↦ α)

/-- Definitional formula for `PaperLib.LInfty.linftyMCCurvatureThree`. -/
theorem linftyMCCurvatureThree_def {R L : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] [AddCommGroup L] [Module R L]
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L) (α : L) :
    linftyMCCurvatureThree l α =
      l 1 (fun _ ↦ α) + ⅟(2 : R) • l 2 (fun _ ↦ α) +
        (⅟(2 : R) * ⅟(3 : R)) • l 3 (fun _ ↦ α) :=
  by rfl

/-- Over a field `K`, for any `3`-bracket $L_\infty$ operations (`l k = 0` for `k ≥ 4`),
`linftyMCCurvature` agrees with the `3`-term sum. -/
theorem linftyMCCurvature_eq_three {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (l : ∀ k : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ L) L)
    (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0) (α : L) :
    linftyMCCurvature K l α =
      l 1 (fun _ ↦ α) + (2 : K)⁻¹ • l 2 (fun _ ↦ α) + (6 : K)⁻¹ • l 3 (fun _ ↦ α) := by
  rw [linftyMCCurvature_def, finsum_eq_sum_of_support_subset _ (s := Finset.Icc 1 3)]
  · have hsum : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    rw [hsum]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceEqDiff,
      Nat.factorial_one, Nat.cast_one, inv_one, one_smul, Nat.factorial_two,
      Nat.cast_ofNat, show (3 : ℕ).factorial = 6 by decide]
    simp only [Nat.one_le_ofNat, le_rfl, ↓reduceIte]
    rw [add_assoc]
  · intro k hk
    rw [Function.mem_support] at hk
    simp only [Finset.coe_Icc, Set.mem_Icc]
    by_contra hnot
    by_cases hk1 : 1 ≤ k
    · have hk4 : 4 ≤ k := by omega
      apply hk; simp [hk1, hge4 hk4]
    · apply hk; simp [hk1]

/-- An element `α : L` is a **Maurer--Cartan element** of an $L_\infty$-algebra `(L, ℒ, l)` if
`α ∈ ℒ 1`, the curvature series has finite support, and `linftyMCCurvature K l α = 0`. -/
def IsLInftyMC (K : Type*) [Field K] {L : Type*} [AddCommGroup L] [Module K L]
    (ℒ : ℤ → Submodule K L) (l : ∀ k : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ L) L)
    (α : L) : Prop :=
  α ∈ ℒ 1 ∧
    (Function.support fun k : ℕ ↦
      if 1 ≤ k then ((k.factorial : K)⁻¹) • l k (fun _ ↦ α) else 0).Finite ∧
    linftyMCCurvature K l α = 0

/-- Definitional unfolding of `PaperLib.LInfty.IsLInftyMC`. -/
theorem isLInftyMC_def (K : Type*) [Field K] {L : Type*} [AddCommGroup L] [Module K L]
    (ℒ : ℤ → Submodule K L) (l : ∀ k : ℕ,
      MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ L) L) (α : L) :
    IsLInftyMC K ℒ l α =
      (α ∈ ℒ 1 ∧
        (Function.support fun k : ℕ ↦
          if 1 ≤ k then ((k.factorial : K)⁻¹) • l k (fun _ ↦ α) else 0).Finite ∧
        linftyMCCurvature K l α = 0) :=
  by rfl

/-- Characterization of `IsLInftyMC` for `3`-bracket operations over any field `K`. -/
theorem isLInftyMC_iff_three {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    {ℒ : ℤ → Submodule K L} {l : ∀ k : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ L) L}
    (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0) (α : L) :
    IsLInftyMC K ℒ l α ↔
      α ∈ ℒ 1 ∧
        l 1 (fun _ ↦ α) + (2 : K)⁻¹ • l 2 (fun _ ↦ α) + (6 : K)⁻¹ • l 3 (fun _ ↦ α) = 0 := by
  rw [isLInftyMC_def, linftyMCCurvature_eq_three l hge4 α]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  refine (Finset.Icc 1 3).finite_toSet.subset fun k hk ↦ ?_
  rw [Function.mem_support] at hk
  simp only [Finset.coe_Icc, Set.mem_Icc]
  by_contra hnot
  by_cases hk1 : 1 ≤ k
  · have hk4 : 4 ≤ k := by omega
    apply hk; simp [hk1, hge4 hk4]
  · apply hk; simp [hk1]

/-- `0` is always a Maurer--Cartan element when `l 1 0 = 0` (automatic for all
$L_\infty$-algebras). -/
@[simp]
theorem isLInftyMC_zero (K : Type*) [Field K] {L : Type*} [AddCommGroup L] [Module K L]
    (ℒ : ℤ → Submodule K L) (l : ∀ k : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ L) L) :
    IsLInftyMC K ℒ l 0 := by
  refine ⟨zero_mem _, ?_, ?_⟩
  · refine Set.Finite.subset (Set.finite_singleton 0) fun k hk ↦ ?_
    exfalso; apply hk
    by_cases hk1 : 1 ≤ k
    · have hzero : l k (fun _ : Fin k ↦ (0 : L)) = 0 :=
        (l k).map_coord_zero ⟨0, hk1⟩ rfl
      simp [hk1, hzero]
    · simp [hk1]
  · rw [linftyMCCurvature_def, finsum_eq_zero_of_forall_eq_zero]
    intro k
    by_cases hk1 : 1 ≤ k
    · have hzero : l k (fun _ : Fin k ↦ (0 : L)) = 0 :=
        (l k).map_coord_zero ⟨0, hk1⟩ rfl
      simp [hk1, hzero]
    · simp [hk1]

end MaurerCartan

/-! ### 4. Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive witness for `IsLInftyAlgebra` and `IsLInftyMC`: on `Fin 2 → ℚ` graded in degrees
`1` and `2`, the differential `d(v) = ![0, v 0]` defines a nontrivial $L_\infty$-algebra with
nonzero `l₁` and Maurer--Cartan solutions. -/
private theorem witness_isLInftyAlgebra_abelian :
    let ℒ : ℤ → Submodule ℚ (Fin 2 → ℚ) := fun p ↦
      if p = 1 then LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)
      else if p = 2 then LinearMap.ker (LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)
      else ⊥
    let d : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun v ↦ ![0, v 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
    let l : ∀ k : ℕ, MultilinearMap (RingHom.id ℚ) (fun _ : Fin k ↦ (Fin 2 → ℚ)) (Fin 2 → ℚ) :=
      fun k ↦
      if hk : k = 1 then
        { toFun := fun x ↦ d (x (Fin.cast hk.symm 0))
          map_update_add' := fun m i u v ↦ by
            subst hk
            have hi : i = 0 := Unique.eq_default i
            subst hi; simp
          map_update_smul' := fun m i c u ↦ by
            subst hk
            have hi : i = 0 := Unique.eq_default i
            subst hi; simp }
      else 0
    IsLInftyAlgebra ℒ l ∧ l 1 (fun _ ↦ ![1, 0]) ≠ 0 ∧ IsLInftyMC ℚ ℒ l (0 : Fin 2 → ℚ) := by
  intro ℒ d l
  refine ⟨?_, ?_, isLInftyMC_zero ℚ ℒ l⟩
  · refine isLInftyAlgebra_of_three ℒ l (by simp [l]) (fun k hk ↦ by simp [l, show k ≠ 1 by omega])
      ?_ ?_ ?_
    · intro k hk1 hk3 d0 x hx
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · simp only [l, ↓reduceDIte, Fin.cast_refl, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one]
        change d (x 0) ∈ ℒ (d0 0 + (2 - 1))
        have hx0 := hx 0
        by_cases hd0 : d0 0 = 1
        · rw [hd0]
          simp [ℒ, d]
        · by_cases hd02 : d0 0 = 2
          · simp only [ℒ, hd02, OfNat.ofNat_ne_one, ↓reduceIte, LinearMap.mem_ker,
              LinearMap.proj_apply] at hx0
            have hzero : d (x 0) = 0 := by ext i; fin_cases i <;> simp [d, hx0]
            rw [hzero]; exact zero_mem _
          · simp only [ℒ, hd0, hd02, ↓reduceIte, Submodule.mem_bot] at hx0
            rw [hx0, map_zero]; exact zero_mem _
      · simp [l]
      · simp [l]
    · intro k hk1 hk3 σ d0 x hx
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · have hσ : σ = 1 := Subsingleton.elim σ 1
        subst hσ; simp
      · simp [l]
      · simp [l]
    · intro n hn1 hn5 d0 x hx
      rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
        rfl | rfl | rfl | rfl | rfl
      · simp only [linftyJacobiTerm, Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero,
          zero_add, pow_one, Equiv.Perm.unshuffleFinset_self, Finset.sum_singleton,
          antisymmKoszulSign_one, one_smul, linftyJacobiSummand, l, ↓reduceDIte,
          Fin.cast_refl]
        simp [d]
      · simp only [linftyJacobiTerm, Fin.sum_univ_two, Fin.val_zero, zero_add, pow_one,
          Fin.val_one, Nat.reduceAdd, linftyJacobiSummand, l, ↓reduceDIte, Fin.isValue,
          Fin.cast_eq_self, neg_smul, one_smul]
        rw [Finset.sum_eq_zero (fun σ _ ↦ by simp), Finset.sum_eq_zero (fun σ _ ↦ by simp)]
        simp
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        fin_cases i <;> simp [linftyJacobiSummand, l]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        fin_cases i <;> simp [linftyJacobiSummand, l]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        fin_cases i <;> simp [linftyJacobiSummand, l]
  · intro h0
    have := congrFun h0 1
    simp [l, d] at this

/-- Negative witness for `IsLInftyAlgebra`: on `ℚ` concentrated in degree `0`, the symmetric
bilinear product `(x, y) ↦ x * y` fails graded skew-symmetry (`l₂(1, 1) = 1 ≠ -l₂(1, 1)`). -/
theorem not_isLInftyAlgebra_nonSkew :
    let ℒ : ℤ → Submodule ℚ ℚ := fun p ↦ if p = 0 then ⊤ else ⊥
    let l₂ : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 ↦ ℚ) ℚ :=
      { toFun := fun x ↦ x 0 * x 1
        map_update_add' := fun m i u v ↦ by
          fin_cases i <;> simp [add_mul, mul_add]
        map_update_smul' := fun m i c u ↦ by
          fin_cases i <;> simp [mul_assoc, mul_left_comm] }
    let l : ∀ k : ℕ, MultilinearMap (RingHom.id ℚ) (fun _ : Fin k ↦ ℚ) ℚ := fun k ↦
      if hk : k = 2 then
        { toFun := fun x ↦ l₂ (fun i ↦ x (Fin.cast hk.symm i))
          map_update_add' := fun m i u v ↦ by
            subst hk; simp [l₂]
          map_update_smul' := fun m i c u ↦ by
            subst hk
            simp only [l₂, MultilinearMap.coe_mk, smul_eq_mul, Fin.cast_eq_self]
            fin_cases i <;> simp [mul_assoc, mul_left_comm] }
      else 0
    ¬ IsLInftyAlgebra ℒ l := by
  intro ℒ l₂ l hL
  have h1 : (1 : ℚ) ∈ ℒ 0 := by simp [ℒ]
  have hsk := hL.skew (k := 2) (by decide) (Equiv.swap 0 1) (d := fun _ ↦ 0) (x := fun _ ↦ 1)
    (fun _ ↦ h1)
  have hsign : antisymmKoszulSign (Equiv.swap (0 : Fin 2) 1) (fun _ ↦ (0 : ℤ)) = -1 := by
    simpa using antisymmKoszulSign_swap_castSucc_succ (0 : Fin 1) (fun _ ↦ 0)
  rw [hsign] at hsk
  simp [l, l₂] at hsk
  norm_num at hsk

end Witnesses

end PaperLib.LInfty
