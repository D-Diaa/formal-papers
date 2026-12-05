module

public import PaperLib.Combinatorics.PermutationTriple.Ramification
public import TauCeti.Combinatorics.PermutationTriple.Primitivity.Defs
import TauCeti.GroupTheory.Perm.Cycle.Power

/-!
# Genus-Zero Single-Cycle Permutation Triples

This module develops the combinatorial foundation for genus-zero single-cycle permutation triples
on `TauCeti.PermutationTriple`, corresponding to three-point branched covers of $\mathbb{P}^1$ of
genus zero with a single ramification point above each of $0, 1, \infty$:

* **Arithmetic type (`IsGenusZeroSingleCycleData`)**: the symmetric condition
  $2 \le e_1, e_2, e_3 \le d$ and $e_1 + e_2 + e_3 = 2d + 1$, together with its $\mathfrak{S}_3$
  symmetries, degree lower bound $3 \le d$, and parity constraints.
* **Single-cycle triples (`IsSingleCycleOfLengths`) and reversal (`reverse`)**: characterization
  of triples whose three components are single cycles of lengths $e_1, e_2, e_3$, exact
  Riemann–Hurwitz bridge `genus = 0 ↔ IsGenusZeroSingleCycleData`, and the reversal involution
  `reverse t = (t.σinf⁻¹, t.σ1⁻¹, t.σ0⁻¹)` aligning opposite multiplication conventions.
* **Canonical Liu–Osserman generating triple (`singleCycleTriple`)**: explicit degree-$d$
  connected genus-zero single-cycle triple with exact support formulas and singleton triple
  support intersection $\{e_3 - 1\}$.

Weak rigidity (uniqueness up to `Equivalent`) is proved in
`PaperLib.Combinatorics.PermutationTriple.SingleCycle.Rigidity`, and primitivity, monodromy
generation, and commutator normal closure in
`PaperLib.Combinatorics.PermutationTriple.SingleCycle.Generation`.

## Main declarations

* `TauCeti.PermutationTriple.IsGenusZeroSingleCycleData`,
  `TauCeti.PermutationTriple.IsSingleCycleOfLengths`,
  `TauCeti.PermutationTriple.reverse`: arithmetic type, single-cycle predicate, and reversal.
* `TauCeti.PermutationTriple.IsSingleCycleOfLengths.isGenusZeroSingleCycleData_iff_genus_eq_zero`:
  exact Riemann–Hurwitz equivalence for connected single-cycle triples.
* `TauCeti.PermutationTriple.singleCycleTriple`,
  `TauCeti.PermutationTriple.isSingleCycleOfLengths_singleCycleTriple`,
  `TauCeti.PermutationTriple.isConnected_singleCycleTriple`,
  `TauCeti.PermutationTriple.support_inter_singleCycleTriple`: canonical Liu–Osserman triple.
-/

public section

namespace TauCeti

namespace PermutationTriple

open Equiv Equiv.Perm Finset

/-! ### Arithmetic genus-zero single-cycle data -/

/-- A degree-and-cycle-length quadruple `(d; e₁, e₂, e₃)` is genus-zero single-cycle data when
each cycle length satisfies `2 ≤ eᵢ ≤ d` and the genus-zero Riemann–Hurwitz identity
`e₁ + e₂ + e₃ = 2 * d + 1` holds. No ordering among `e₁, e₂, e₃` is imposed. -/
def IsGenusZeroSingleCycleData (d e₁ e₂ e₃ : ℕ) : Prop :=
  2 ≤ e₁ ∧ 2 ≤ e₂ ∧ 2 ≤ e₃ ∧ e₁ ≤ d ∧ e₂ ≤ d ∧ e₃ ≤ d ∧ e₁ + e₂ + e₃ = 2 * d + 1

@[simp, grind =]
theorem isGenusZeroSingleCycleData_iff (d e₁ e₂ e₃ : ℕ) :
    IsGenusZeroSingleCycleData d e₁ e₂ e₃ ↔
      2 ≤ e₁ ∧ 2 ≤ e₂ ∧ 2 ≤ e₃ ∧ e₁ ≤ d ∧ e₂ ≤ d ∧ e₃ ≤ d ∧ e₁ + e₂ + e₃ = 2 * d + 1 :=
  Iff.rfl

namespace IsGenusZeroSingleCycleData

variable {d e₁ e₂ e₃ : ℕ}

theorem two_le_e1 (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) : 2 ≤ e₁ := h.1

theorem two_le_e2 (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) : 2 ≤ e₂ := h.2.1

theorem two_le_e3 (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) : 2 ≤ e₃ := h.2.2.1

theorem e1_le_deg (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) : e₁ ≤ d := h.2.2.2.1

theorem e2_le_deg (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) : e₂ ≤ d := h.2.2.2.2.1

theorem e3_le_deg (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) : e₃ ≤ d := h.2.2.2.2.2.1

theorem sum_eq (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) : e₁ + e₂ + e₃ = 2 * d + 1 :=
  h.2.2.2.2.2.2

/-- Every genus-zero single-cycle quadruple has degree at least `3`. -/
theorem three_le_deg (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) : 3 ≤ d := by
  have := h.two_le_e1; have := h.two_le_e2; have := h.two_le_e3; have := h.sum_eq; omega

/-- The overlap threshold inequality `d - e₂ ≤ e₃ - 1`. -/
theorem deg_sub_e2_le_e3_sub_one (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) :
    d - e₂ ≤ e₃ - 1 := by
  have := h.e1_le_deg; have := h.e2_le_deg; have := h.two_le_e3; have := h.sum_eq; omega

/-- At most one of `e₁, e₂, e₃` can equal the degree `d`. -/
theorem ne_deg_of_e2_eq_deg (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) (he2 : e₂ = d) :
    e₁ < d ∧ e₃ < d := by
  have := h.two_le_e1; have := h.two_le_e3; have := h.sum_eq; omega

/-- At most one of `e₁, e₂, e₃` can equal the degree `d`. -/
theorem ne_deg_of_e3_eq_deg (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) (he3 : e₃ = d) :
    e₁ < d ∧ e₂ < d := by
  have := h.two_le_e1; have := h.two_le_e2; have := h.sum_eq; omega

/-- Since `e₁ + e₂ + e₃ = 2 * d + 1` is odd, `e₁, e₂, e₃` cannot all be even. -/
theorem not_all_even (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) :
    ¬ (Even e₁ ∧ Even e₂ ∧ Even e₃) := by
  rintro ⟨⟨k₁, rfl⟩, ⟨k₂, rfl⟩, ⟨k₃, rfl⟩⟩
  have := h.sum_eq
  omega

/-- Swapping the first two entries preserves genus-zero single-cycle data. -/
theorem swap01 (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) :
    IsGenusZeroSingleCycleData d e₂ e₁ e₃ :=
  ⟨h.two_le_e2, h.two_le_e1, h.two_le_e3, h.e2_le_deg, h.e1_le_deg, h.e3_le_deg, by
    have := h.sum_eq; omega⟩

/-- Swapping the last two entries preserves genus-zero single-cycle data. -/
theorem swap1Inf (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) :
    IsGenusZeroSingleCycleData d e₁ e₃ e₂ :=
  ⟨h.two_le_e1, h.two_le_e3, h.two_le_e2, h.e1_le_deg, h.e3_le_deg, h.e2_le_deg, by
    have := h.sum_eq; omega⟩

/-- Swapping the first and third entries preserves genus-zero single-cycle data. -/
theorem swap0Inf (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) :
    IsGenusZeroSingleCycleData d e₃ e₂ e₁ :=
  ⟨h.two_le_e3, h.two_le_e2, h.two_le_e1, h.e3_le_deg, h.e2_le_deg, h.e1_le_deg, by
    have := h.sum_eq; omega⟩

/-- Cyclic rotation `(e₁, e₂, e₃) ↦ (e₂, e₃, e₁)` preserves genus-zero single-cycle data. -/
theorem rot (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) :
    IsGenusZeroSingleCycleData d e₂ e₃ e₁ :=
  h.swap01.swap1Inf

/-- Inverse cyclic rotation `(e₁, e₂, e₃) ↦ (e₃, e₁, e₂)` preserves genus-zero single-cycle data. -/
theorem rotInv (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) :
    IsGenusZeroSingleCycleData d e₃ e₁ e₂ :=
  h.swap1Inf.swap01

end IsGenusZeroSingleCycleData

/-- Positive witness: `(3; 2, 2, 3)` is genus-zero single-cycle data. -/
theorem isGenusZeroSingleCycleData_three_two_two_three :
    IsGenusZeroSingleCycleData 3 2 2 3 := by
  simp

/-- Negative witness: degree `2` admits no genus-zero single-cycle data. -/
theorem not_isGenusZeroSingleCycleData_two (e₁ e₂ e₃ : ℕ) :
    ¬ IsGenusZeroSingleCycleData 2 e₁ e₂ e₃ := fun h => by
  have := h.three_le_deg; omega

/-! ### Reversal involution on permutation triples -/

section Reverse

variable {n : ℕ}

/-- The reversed permutation triple `(t.σinf⁻¹, t.σ1⁻¹, t.σ0⁻¹)`, obtained by inverting every
component and reversing the branch-point order `0 ↔ ∞`. It satisfies the standard relation
`σinf * σ1 * σ0 = 1` and preserves the monodromy group, connectedness, and primitivity. -/
def reverse (t : PermutationTriple n) : PermutationTriple n where
  σ0 := t.σinf⁻¹
  σ1 := t.σ1⁻¹
  σinf := t.σ0⁻¹
  product_eq_one := by
    have h : (t.σinf * t.σ1 * t.σ0)⁻¹ = 1 := by rw [t.product_eq_one, inv_one]
    simpa only [mul_inv_rev, mul_assoc] using h

@[simp, grind =] theorem reverse_σ0 (t : PermutationTriple n) : t.reverse.σ0 = t.σinf⁻¹ := by rfl

@[simp, grind =] theorem reverse_σ1 (t : PermutationTriple n) : t.reverse.σ1 = t.σ1⁻¹ := by rfl

@[simp, grind =] theorem reverse_σinf (t : PermutationTriple n) : t.reverse.σinf = t.σ0⁻¹ := by rfl

@[simp, grind =]
theorem reverse_reverse (t : PermutationTriple n) : t.reverse.reverse = t := by
  ext1 <;> simp

@[simp, grind =]
theorem reverse_smul (τ : Perm (Fin n)) (t : PermutationTriple n) :
    (τ • t).reverse = τ • t.reverse := by
  ext1 <;> simp [mul_assoc]

/-- Reversing a permutation triple preserves its monodromy group. -/
@[simp]
theorem monodromyGroup_reverse (t : PermutationTriple n) :
    t.reverse.monodromyGroup = t.monodromyGroup := by
  apply le_antisymm
  · rw [← closure_pair_eq_monodromyGroup, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact inv_mem t.σinf_mem_monodromyGroup
    · exact inv_mem t.σ1_mem_monodromyGroup
  · rw [← closure_triple_eq_monodromyGroup, Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · simpa using inv_mem t.reverse.σinf_mem_monodromyGroup
    · simpa using inv_mem t.reverse.σ1_mem_monodromyGroup
    · simpa using inv_mem t.reverse.σ0_mem_monodromyGroup

/-- Reversing a permutation triple preserves connectedness. -/
@[simp]
theorem isConnected_reverse_iff (t : PermutationTriple n) :
    t.reverse.IsConnected ↔ t.IsConnected := by
  rw [isConnected_iff, isConnected_iff, monodromyGroup_reverse]

/-- Reversing a permutation triple preserves primitivity. -/
@[simp]
theorem isPrimitive_reverse_iff (t : PermutationTriple n) :
    t.reverse.IsPrimitive ↔ t.IsPrimitive := by
  rw [isPrimitive_iff, isPrimitive_iff, monodromyGroup_reverse]

end Reverse

/-! ### Single-cycle permutation triples -/

section SingleCyclePredicate

variable {n : ℕ}

/-- A permutation triple `t` is single-cycle of lengths `(e₁, e₂, e₃)` if its three components
`σ0`, `σ1`, `σinf` are each single cycles of support cardinalities `e₁`, `e₂`, `e₃`. -/
def IsSingleCycleOfLengths (t : PermutationTriple n) (e₁ e₂ e₃ : ℕ) : Prop :=
  t.σ0.IsCycle ∧ t.σ0.support.card = e₁ ∧
    t.σ1.IsCycle ∧ t.σ1.support.card = e₂ ∧
    t.σinf.IsCycle ∧ t.σinf.support.card = e₃

@[simp, grind =]
theorem isSingleCycleOfLengths_iff (t : PermutationTriple n) (e₁ e₂ e₃ : ℕ) :
    t.IsSingleCycleOfLengths e₁ e₂ e₃ ↔
      t.σ0.IsCycle ∧ t.σ0.support.card = e₁ ∧
        t.σ1.IsCycle ∧ t.σ1.support.card = e₂ ∧
        t.σinf.IsCycle ∧ t.σinf.support.card = e₃ :=
  Iff.rfl

private theorem isCycle_conj_iff (τ σ : Perm (Fin n)) :
    (τ * σ * τ⁻¹).IsCycle ↔ σ.IsCycle :=
  ⟨fun h => by simpa [mul_assoc] using (h.conj (g := τ⁻¹)), fun h => h.conj⟩

/-- Being single-cycle of prescribed lengths is invariant under sheet relabeling. -/
theorem isSingleCycleOfLengths_smul_iff (τ : Perm (Fin n)) (t : PermutationTriple n)
    (e₁ e₂ e₃ : ℕ) :
    (τ • t).IsSingleCycleOfLengths e₁ e₂ e₃ ↔ t.IsSingleCycleOfLengths e₁ e₂ e₃ := by
  simp only [isSingleCycleOfLengths_iff, smul_σ0, smul_σ1, smul_σinf, card_support_conj,
    isCycle_conj_iff]

/-- Isomorphic permutation triples have the same single-cycle length property. -/
theorem Equivalent.isSingleCycleOfLengths_iff {t t' : PermutationTriple n} (h : Equivalent t t')
    (e₁ e₂ e₃ : ℕ) :
    t.IsSingleCycleOfLengths e₁ e₂ e₃ ↔ t'.IsSingleCycleOfLengths e₁ e₂ e₃ := by
  obtain ⟨τ, rfl⟩ := equivalent_iff_exists_smul_eq.mp h
  exact (isSingleCycleOfLengths_smul_iff τ t e₁ e₂ e₃).symm

/-- Reversal preserves single-cycle triples while swapping the first and third cycle lengths. -/
theorem isSingleCycleOfLengths_reverse_iff (t : PermutationTriple n) (e₁ e₂ e₃ : ℕ) :
    t.reverse.IsSingleCycleOfLengths e₃ e₂ e₁ ↔ t.IsSingleCycleOfLengths e₁ e₂ e₃ := by
  simp only [isSingleCycleOfLengths_iff, reverse_σ0, reverse_σ1, reverse_σinf,
    isCycle_inv, support_inv]
  tauto

/-- Branch-point swap `0 ↔ 1` exchanges the first two cycle lengths. -/
theorem IsSingleCycleOfLengths.swap01 {t : PermutationTriple n} {e₁ e₂ e₃ : ℕ}
    (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    t.swap01.IsSingleCycleOfLengths e₂ e₁ e₃ := by
  rcases ht with ⟨h0c, h0s, h1c, h1s, hic, his⟩
  rw [isSingleCycleOfLengths_iff, swap01_σ0, swap01_σ1, swap01_σinf]
  have hconj : t.σ1⁻¹ * t.σinf * t.σ1 = t.σ1⁻¹ * t.σinf * (t.σ1⁻¹)⁻¹ := by rw [inv_inv]
  rw [hconj, isCycle_conj_iff, card_support_conj]
  exact ⟨h1c, h1s, h0c, h0s, hic, his⟩

/-- Branch-point swap `1 ↔ ∞` exchanges the last two cycle lengths. -/
theorem IsSingleCycleOfLengths.swap1Inf {t : PermutationTriple n} {e₁ e₂ e₃ : ℕ}
    (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    t.swap1Inf.IsSingleCycleOfLengths e₁ e₃ e₂ := by
  rcases ht with ⟨h0c, h0s, h1c, h1s, hic, his⟩
  rw [isSingleCycleOfLengths_iff, swap1Inf_σ0, swap1Inf_σ1, swap1Inf_σinf]
  have hconj : t.σ1⁻¹ * t.σinf * t.σ1 = t.σ1⁻¹ * t.σinf * (t.σ1⁻¹)⁻¹ := by rw [inv_inv]
  rw [hconj, isCycle_conj_iff, card_support_conj]
  exact ⟨h0c, h0s, hic, his, h1c, h1s⟩

/-- Branch-point swap `0 ↔ ∞` exchanges the first and third cycle lengths. -/
theorem IsSingleCycleOfLengths.swap0Inf {t : PermutationTriple n} {e₁ e₂ e₃ : ℕ}
    (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    t.swap0Inf.IsSingleCycleOfLengths e₃ e₂ e₁ := by
  rcases ht with ⟨h0c, h0s, h1c, h1s, hic, his⟩
  rw [isSingleCycleOfLengths_iff, swap0Inf_σ0, swap0Inf_σ1, swap0Inf_σinf, isCycle_conj_iff,
    card_support_conj]
  exact ⟨hic, his, h1c, h1s, h0c, h0s⟩

/-- Cyclic branch-point rotation shifts the cycle lengths `(e₁, e₂, e₃) ↦ (e₂, e₃, e₁)`. -/
theorem IsSingleCycleOfLengths.rot {t : PermutationTriple n} {e₁ e₂ e₃ : ℕ}
    (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    t.rot.IsSingleCycleOfLengths e₂ e₃ e₁ := by
  rcases ht with ⟨h0c, h0s, h1c, h1s, hic, his⟩
  rw [isSingleCycleOfLengths_iff, rot_σ0, rot_σ1, rot_σinf]
  exact ⟨h1c, h1s, hic, his, h0c, h0s⟩

/-- Inverse branch-point rotation shifts the cycle lengths `(e₁, e₂, e₃) ↦ (e₃, e₁, e₂)`. -/
theorem IsSingleCycleOfLengths.rotInv {t : PermutationTriple n} {e₁ e₂ e₃ : ℕ}
    (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    t.rotInv.IsSingleCycleOfLengths e₃ e₁ e₂ := by
  rcases ht with ⟨h0c, h0s, h1c, h1s, hic, his⟩
  rw [isSingleCycleOfLengths_iff, rotInv_σ0, rotInv_σ1, rotInv_σinf]
  have hconj : t.σ1⁻¹ * t.σinf * t.σ1 = t.σ1⁻¹ * t.σinf * (t.σ1⁻¹)⁻¹ := by rw [inv_inv]
  rw [hconj, isCycle_conj_iff, isCycle_conj_iff, card_support_conj, card_support_conj]
  exact ⟨hic, his, h0c, h0s, h1c, h1s⟩

private theorem reflectionLength_of_isCycle {σ : Perm (Fin n)} (hσ : σ.IsCycle) :
    σ.reflectionLength = σ.support.card - 1 := by
  rw [reflectionLength_eq_sum_pred_parts, parts_partition_of_isCycle hσ]
  simp

/-- The total ramification of a single-cycle triple of lengths `(e₁, e₂, e₃)` equals
`(e₁ - 1) + (e₂ - 1) + (e₃ - 1)`. -/
theorem IsSingleCycleOfLengths.totalRamification_eq {t : PermutationTriple n} {e₁ e₂ e₃ : ℕ}
    (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    t.totalRamification = (e₁ - 1) + (e₂ - 1) + (e₃ - 1) := by
  rcases ht with ⟨h0c, h0s, h1c, h1s, hic, his⟩
  rw [totalRamification_def, reflectionLength_of_isCycle h0c, reflectionLength_of_isCycle h1c,
    reflectionLength_of_isCycle hic, h0s, h1s, his]

/-- Every single-cycle triple of lengths `(e₁, e₂, e₃)` satisfies `2 ≤ eᵢ ≤ n`. -/
theorem IsSingleCycleOfLengths.bounds {t : PermutationTriple n} {e₁ e₂ e₃ : ℕ}
    (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    2 ≤ e₁ ∧ 2 ≤ e₂ ∧ 2 ≤ e₃ ∧ e₁ ≤ n ∧ e₂ ≤ n ∧ e₃ ≤ n := by
  rcases ht with ⟨h0c, h0s, h1c, h1s, hic, his⟩
  refine ⟨h0s ▸ h0c.two_le_card_support, h1s ▸ h1c.two_le_card_support,
    his ▸ hic.two_le_card_support, ?_, ?_, ?_⟩
  · exact h0s ▸ (t.σ0.support.card_le_univ.trans_eq (Fintype.card_fin n))
  · exact h1s ▸ (t.σ1.support.card_le_univ.trans_eq (Fintype.card_fin n))
  · exact his ▸ (t.σinf.support.card_le_univ.trans_eq (Fintype.card_fin n))

/-- A connected single-cycle triple has genus zero if and only if `e₁ + e₂ + e₃ = 2 * n + 1`. -/
theorem IsSingleCycleOfLengths.genus_eq_zero_iff {t : PermutationTriple n} {e₁ e₂ e₃ : ℕ}
    (hconn : t.IsConnected) (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    t.genus = 0 ↔ e₁ + e₂ + e₃ = 2 * n + 1 := by
  have hb := ht.bounds
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hconn.ne_zero
  rw [genus_eq_zero_iff_totalRamification hconn, ht.totalRamification_eq]
  omega

/-- For a connected single-cycle triple of lengths `(e₁, e₂, e₃)`, genus zero is equivalent to
`IsGenusZeroSingleCycleData n e₁ e₂ e₃`. -/
theorem IsSingleCycleOfLengths.isGenusZeroSingleCycleData_iff_genus_eq_zero
    {t : PermutationTriple n} {e₁ e₂ e₃ : ℕ} (hconn : t.IsConnected)
    (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    IsGenusZeroSingleCycleData n e₁ e₂ e₃ ↔ t.genus = 0 := by
  have hb := ht.bounds
  rw [ht.genus_eq_zero_iff hconn, isGenusZeroSingleCycleData_iff]
  exact ⟨fun h => h.2.2.2.2.2.2, fun h => ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    hb.2.2.2.2.2, h⟩⟩

end SingleCyclePredicate

/-! ### Canonical Liu–Osserman generating triple -/

section CanonicalTriple

private def singleCycleσ1Aux (d a : ℕ) (ha : a + 2 ≤ d) : Perm (Fin d) where
  toFun x :=
    if x.val < a then x
    else if h : x.val + 1 < d then ⟨x.val + 1, h⟩
    else ⟨a, by omega⟩
  invFun x :=
    if x.val < a then x
    else if x.val = a then ⟨d - 1, by omega⟩
    else ⟨x.val - 1, by omega⟩
  left_inv x := by
    apply Fin.ext; dsimp only
    simp only [apply_ite Fin.val, apply_dite Fin.val]
    split_ifs <;> omega
  right_inv x := by
    apply Fin.ext; dsimp only
    simp only [apply_ite Fin.val, apply_dite Fin.val]
    split_ifs <;> omega

private def singleCycleσinfAux (d b : ℕ) (hb0 : 1 ≤ b) (hbd : b < d) : Perm (Fin d) where
  toFun x :=
    if x.val = 0 then ⟨b, hbd⟩
    else if x.val ≤ b then ⟨x.val - 1, by omega⟩
    else x
  invFun x :=
    if h : x.val < b then ⟨x.val + 1, by omega⟩
    else if x.val = b then ⟨0, by omega⟩
    else x
  left_inv x := by
    apply Fin.ext; dsimp only
    by_cases h0 : x.val = 0
    · simp only [h0, ↓reduceIte, show ¬ (b < b) by omega, ↓reduceDIte]
    · by_cases hle : x.val ≤ b
      · simp only [h0, hle, ↓reduceIte, show x.val - 1 < b by omega, ↓reduceDIte]; omega
      · simp only [h0, hle, ↓reduceIte, show ¬ (x.val < b) by omega,
          show x.val ≠ b by omega, ↓reduceDIte]
  right_inv x := by
    apply Fin.ext; dsimp only
    by_cases hlt : x.val < b
    · simp only [hlt, ↓reduceDIte, show x.val + 1 ≠ 0 by omega,
        show x.val + 1 ≤ b by omega, ↓reduceIte]; omega
    · by_cases heq : x.val = b
      · simp only [heq, show ¬ (b < b) by omega, ↓reduceDIte, ↓reduceIte]
      · simp only [hlt, ↓reduceDIte, heq, show x.val ≠ 0 by omega,
          show ¬ (x.val ≤ b) by omega, ↓reduceIte]

private def singleCycleσ0Aux (d a b : ℕ) (hab : a ≤ b) (hb0 : 1 ≤ b) (hbd : b < d) :
    Perm (Fin d) where
  toFun x :=
    if h : x.val + 1 < a then ⟨x.val + 1, by omega⟩
    else if x.val < a then ⟨d - 1, by omega⟩
    else if x.val < b then x
    else if x.val = b then if 0 < a then ⟨0, by omega⟩ else ⟨d - 1, by omega⟩
    else ⟨x.val - 1, by omega⟩
  invFun x :=
    if x.val = 0 then if 0 < a then ⟨b, hbd⟩ else x
    else if x.val < a then ⟨x.val - 1, by omega⟩
    else if x.val < b then x
    else if h : x.val + 1 < d then ⟨x.val + 1, h⟩
    else if 0 < a then ⟨a - 1, by omega⟩ else ⟨b, hbd⟩
  left_inv x := by
    apply Fin.ext; dsimp only
    by_cases h1 : x.val + 1 < a
    · simp only [h1, ↓reduceDIte, show x.val + 1 ≠ 0 by omega, ↓reduceIte]; omega
    · by_cases h2 : x.val < a
      · simp only [h1, ↓reduceDIte, h2, show d - 1 ≠ 0 by omega, show ¬ (d - 1 < a) by omega,
          show ¬ (d - 1 < b) by omega, show ¬ (d - 1 + 1 < d) by omega,
          show 0 < a by omega, ↓reduceIte]; omega
      · by_cases h3 : x.val < b
        · by_cases h0 : x.val = 0
          · simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
            simp only [h0, show ¬ (0 < a) by omega, ↓reduceIte]
          · simp only [h1, ↓reduceDIte, h2, h3, h0, ↓reduceIte]
        · by_cases h4 : x.val = b
          · by_cases ha0 : 0 < a
            · simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
              simp only [h4, ha0, ↓reduceIte]
            · simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
              simp only [h4, ha0, show d - 1 ≠ 0 by omega, show ¬ (d - 1 < a) by omega,
                show ¬ (d - 1 < b) by omega, show ¬ (d - 1 + 1 < d) by omega, ↓reduceDIte,
                ↓reduceIte]
          · simp only [h1, ↓reduceDIte, h2, h3, h4, show x.val - 1 ≠ 0 by omega,
              show ¬ (x.val - 1 < a) by omega, show ¬ (x.val - 1 < b) by omega,
              show x.val - 1 + 1 < d by omega, ↓reduceIte]; omega
  right_inv x := by
    apply Fin.ext; dsimp only
    by_cases h0 : x.val = 0
    · by_cases ha0 : 0 < a
      · simp only [h0, ha0, ↓reduceIte, show ¬ (b + 1 < a) by omega, ↓reduceDIte,
          show ¬ (b < a) by omega, show ¬ (b < b) by omega]
      · simp only [h0, ha0, ↓reduceIte, show ¬ (0 + 1 < a) by omega, ↓reduceDIte,
          show 0 < b by omega]
    · by_cases h1 : x.val < a
      · simp only [h0, h1, ↓reduceIte, show x.val - 1 + 1 < a by omega, ↓reduceDIte]; omega
      · by_cases h2 : x.val < b
        · simp only [h0, h1, h2, ↓reduceIte, show ¬ (x.val + 1 < a) by omega, ↓reduceDIte]
        · by_cases h3 : x.val + 1 < d
          · simp only [h0, h1, h2, h3, ↓reduceIte, ↓reduceDIte,
              show ¬ (x.val + 1 + 1 < a) by omega, show ¬ (x.val + 1 < a) by omega,
              show ¬ (x.val + 1 < b) by omega, show x.val + 1 ≠ b by omega]; omega
          · by_cases ha0 : 0 < a
            · simp only [h0, h1, h2, h3, ha0, ↓reduceIte, ↓reduceDIte,
                show ¬ (a - 1 + 1 < a) by omega, show a - 1 < a by omega]; omega
            · simp only [h0, h1, h2, h3, ha0, ↓reduceIte, ↓reduceDIte,
                show ¬ (b + 1 < a) by omega, show ¬ (b < a) by omega,
                show ¬ (b < b) by omega]; omega

private theorem singleCycleAux_mul_eq_one (d a b : ℕ) (hab : a ≤ b) (hb0 : 1 ≤ b) (hbd : b < d)
    (ha : a + 2 ≤ d) :
    singleCycleσinfAux d b hb0 hbd * singleCycleσ1Aux d a ha *
      singleCycleσ0Aux d a b hab hb0 hbd = 1 := by
  apply Equiv.ext; intro x; apply Fin.ext
  rw [Perm.mul_apply, Perm.mul_apply, Perm.one_apply]
  set y := singleCycleσ0Aux d a b hab hb0 hbd x
  set z := singleCycleσ1Aux d a ha y
  have hy_val : y.val =
      if x.val + 1 < a then x.val + 1
      else if x.val < a then d - 1
      else if x.val < b then x.val
      else if x.val = b then if 0 < a then 0 else d - 1
      else x.val - 1 := by
    change (singleCycleσ0Aux d a b hab hb0 hbd x).val = _
    dsimp only [singleCycleσ0Aux, Equiv.coe_fn_mk]
    simp only [apply_ite Fin.val, apply_dite Fin.val, dite_eq_ite]
  have hz_val : z.val =
      if y.val < a then y.val
      else if y.val + 1 < d then y.val + 1
      else a := by
    change (singleCycleσ1Aux d a ha y).val = _
    dsimp only [singleCycleσ1Aux, Equiv.coe_fn_mk]
    simp only [apply_ite Fin.val, apply_dite Fin.val, dite_eq_ite]
  have hw_val : (singleCycleσinfAux d b hb0 hbd z).val =
      if z.val = 0 then b
      else if z.val ≤ b then z.val - 1
      else z.val := by
    dsimp only [singleCycleσinfAux, Equiv.coe_fn_mk]
    simp only [apply_ite Fin.val]
  rw [hw_val]
  by_cases h1 : x.val + 1 < a
  · have hy' : y.val = x.val + 1 := by simp only [hy_val, h1, ↓reduceIte]
    have hz' : z.val = x.val + 1 := by simp only [hz_val, hy', h1, ↓reduceIte]
    have hne : z.val ≠ 0 := by omega
    have hle : z.val ≤ b := by omega
    simp only [hne, hle, ↓reduceIte]; omega
  · by_cases h2 : x.val < a
    · have hy' : y.val = d - 1 := by simp only [hy_val, h1, h2, ↓reduceIte]
      have hz' : z.val = a := by
        simp only [hz_val, hy', show ¬ (d - 1 < a) by omega,
          show ¬ (d - 1 + 1 < d) by omega, ↓reduceIte]
      have hne : z.val ≠ 0 := by omega
      have hle : z.val ≤ b := by omega
      simp only [hne, hle, ↓reduceIte]; omega
    · by_cases h3 : x.val < b
      · have hy' : y.val = x.val := by simp only [hy_val, h1, h2, h3, ↓reduceIte]
        have hz' : z.val = x.val + 1 := by
          simp only [hz_val, hy', h2, show x.val + 1 < d by omega, ↓reduceIte]
        have hne : z.val ≠ 0 := by omega
        have hle : z.val ≤ b := by omega
        simp only [hne, hle, ↓reduceIte]; omega
      · by_cases h4 : x.val = b
        · by_cases ha0 : 0 < a
          · have hy' : y.val = 0 := by
              rw [hy_val]; simp only [h1, h2, h3, ↓reduceIte]; simp only [h4, ha0, ↓reduceIte]
            have hz' : z.val = 0 := by simp only [hz_val, hy', ha0, ↓reduceIte]
            simp only [hz', ↓reduceIte]; omega
          · have hy' : y.val = d - 1 := by
              rw [hy_val]; simp only [h1, h2, h3, ↓reduceIte]; simp only [h4, ha0, ↓reduceIte]
            have hz' : z.val = 0 := by
              simp only [hz_val, hy', show ¬ (d - 1 < a) by omega,
                show ¬ (d - 1 + 1 < d) by omega, ↓reduceIte]; omega
            simp only [hz', ↓reduceIte]; omega
        · have hy' : y.val = x.val - 1 := by simp only [hy_val, h1, h2, h3, h4, ↓reduceIte]
          have hz' : z.val = x.val := by
            simp only [hz_val, hy', show ¬ (x.val - 1 < a) by omega,
              show x.val - 1 + 1 < d by omega, ↓reduceIte]; omega
          have hne : z.val ≠ 0 := by omega
          have hgt : ¬ z.val ≤ b := by omega
          simp only [hne, hgt, ↓reduceIte]; omega

/-- The canonical Liu–Osserman genus-zero single-cycle permutation triple of degree `d` and cycle
lengths `(e₁, e₂, e₃)` (0-indexed version of the generating system with `a = d - e₂`, `b = e₃ - 1`):
* `σ0` is the `e₁`-cycle `(d - 1, d - 2, ..., b, 0, 1, ..., a - 1)`,
* `σ1` is the `e₂`-cycle `(a, a + 1, ..., d - 1)`,
* `σinf` is the `e₃`-cycle `(b, b - 1, ..., 0)`. -/
def singleCycleTriple (d e₁ e₂ e₃ : ℕ) (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) :
    PermutationTriple d where
  σ0 := singleCycleσ0Aux d (d - e₂) (e₃ - 1) h.deg_sub_e2_le_e3_sub_one
    (by have := h.two_le_e3; omega)
    (by have := h.two_le_e3; have := h.e3_le_deg; omega)
  σ1 := singleCycleσ1Aux d (d - e₂) (by have := h.two_le_e2; have := h.e2_le_deg; omega)
  σinf := singleCycleσinfAux d (e₃ - 1) (by have := h.two_le_e3; omega)
    (by have := h.two_le_e3; have := h.e3_le_deg; omega)
  product_eq_one := singleCycleAux_mul_eq_one d (d - e₂) (e₃ - 1) h.deg_sub_e2_le_e3_sub_one
    (by have := h.two_le_e3; omega)
    (by have := h.two_le_e3; have := h.e3_le_deg; omega)
    (by have := h.two_le_e2; have := h.e2_le_deg; omega)

variable {d e₁ e₂ e₃ : ℕ} (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)

/-- Pointwise evaluation of the first component `σ0` of `singleCycleTriple`. -/
theorem singleCycleTriple_σ0_apply (x : Fin d) :
    (singleCycleTriple d e₁ e₂ e₃ h).σ0 x =
      if hx : x.val + 1 < d - e₂ then ⟨x.val + 1, by omega⟩
      else if x.val < d - e₂ then ⟨d - 1, by have := h.three_le_deg; omega⟩
      else if x.val < e₃ - 1 then x
      else if x.val = e₃ - 1 then
        if 0 < d - e₂ then ⟨0, by have := h.three_le_deg; omega⟩
        else ⟨d - 1, by have := h.three_le_deg; omega⟩
      else ⟨x.val - 1, by omega⟩ := by
  rfl

/-- Pointwise evaluation of the second component `σ1` of `singleCycleTriple`. -/
theorem singleCycleTriple_σ1_apply (x : Fin d) :
    (singleCycleTriple d e₁ e₂ e₃ h).σ1 x =
      if x.val < d - e₂ then x
      else if hx : x.val + 1 < d then ⟨x.val + 1, hx⟩
      else ⟨d - e₂, by have := h.two_le_e2; have := h.e2_le_deg; omega⟩ := by
  rfl

/-- Pointwise evaluation of the inverse `σ1⁻¹` of `singleCycleTriple`. -/
theorem singleCycleTriple_σ1_inv_apply (x : Fin d) :
    (singleCycleTriple d e₁ e₂ e₃ h).σ1⁻¹ x =
      if x.val < d - e₂ then x
      else if x.val = d - e₂ then ⟨d - 1, by have := h.three_le_deg; omega⟩
      else ⟨x.val - 1, by omega⟩ := by
  rfl

/-- Pointwise evaluation of the third component `σinf` of `singleCycleTriple`. -/
theorem singleCycleTriple_σinf_apply (x : Fin d) :
    (singleCycleTriple d e₁ e₂ e₃ h).σinf x =
      if x.val = 0 then ⟨e₃ - 1, by have := h.two_le_e3; have := h.e3_le_deg; omega⟩
      else if x.val ≤ e₃ - 1 then ⟨x.val - 1, by omega⟩
      else x := by
  rfl

/-- Pointwise evaluation of the inverse `σinf⁻¹` of `singleCycleTriple`. -/
theorem singleCycleTriple_σinf_inv_apply (x : Fin d) :
    (singleCycleTriple d e₁ e₂ e₃ h).σinf⁻¹ x =
      if hx : x.val < e₃ - 1 then ⟨x.val + 1, by have := h.e3_le_deg; omega⟩
      else if x.val = e₃ - 1 then ⟨0, by have := h.three_le_deg; omega⟩
      else x := by
  rfl

/-- Exact support membership for `(singleCycleTriple d e₁ e₂ e₃ h).σ0`. -/
theorem mem_support_singleCycleTriple_σ0_iff (x : Fin d) :
    x ∈ (singleCycleTriple d e₁ e₂ e₃ h).σ0.support ↔ x.val < d - e₂ ∨ e₃ - 1 ≤ x.val := by
  rw [mem_support, singleCycleTriple_σ0_apply, ne_eq, Fin.ext_iff]
  have h1 := h.two_le_e1; have h2 := h.two_le_e2; have h3 := h.two_le_e3
  have hd1 := h.e1_le_deg; have hd2 := h.e2_le_deg; have hd3 := h.e3_le_deg
  have hsum := h.sum_eq
  simp only [apply_ite Fin.val, apply_dite Fin.val]
  split_ifs <;> omega

/-- Exact support membership for `(singleCycleTriple d e₁ e₂ e₃ h).σ1`. -/
theorem mem_support_singleCycleTriple_σ1_iff (x : Fin d) :
    x ∈ (singleCycleTriple d e₁ e₂ e₃ h).σ1.support ↔ d - e₂ ≤ x.val := by
  rw [mem_support, singleCycleTriple_σ1_apply, ne_eq, Fin.ext_iff]
  have h2 := h.two_le_e2; have hd2 := h.e2_le_deg
  simp only [apply_ite Fin.val, apply_dite Fin.val]
  split_ifs <;> omega

/-- Exact support membership for `(singleCycleTriple d e₁ e₂ e₃ h).σinf`. -/
theorem mem_support_singleCycleTriple_σinf_iff (x : Fin d) :
    x ∈ (singleCycleTriple d e₁ e₂ e₃ h).σinf.support ↔ x.val ≤ e₃ - 1 := by
  rw [mem_support, singleCycleTriple_σinf_apply, ne_eq, Fin.ext_iff]
  have h3 := h.two_le_e3; have hd3 := h.e3_le_deg
  simp only [apply_ite Fin.val]
  split_ifs <;> omega

/-- Exact triple intersection of the supports of `singleCycleTriple`: it is the singleton
`{⟨e₃ - 1, _⟩}`. -/
theorem support_inter_singleCycleTriple :
    (singleCycleTriple d e₁ e₂ e₃ h).σ0.support ∩
      (singleCycleTriple d e₁ e₂ e₃ h).σ1.support ∩
      (singleCycleTriple d e₁ e₂ e₃ h).σinf.support =
    {⟨e₃ - 1, by have := h.two_le_e3; have := h.e3_le_deg; omega⟩} := by
  ext x
  simp only [mem_inter, mem_support_singleCycleTriple_σ0_iff,
    mem_support_singleCycleTriple_σ1_iff, mem_support_singleCycleTriple_σinf_iff,
    mem_singleton, Fin.ext_iff]
  have := h.deg_sub_e2_le_e3_sub_one
  omega

private theorem singleCycleTriple_σ1_pow_apply (k : ℕ) (hk : k < e₂) :
    ((singleCycleTriple d e₁ e₂ e₃ h).σ1 ^ k)
      ⟨d - e₂, by have := h.two_le_e2; have := h.e2_le_deg; omega⟩ =
      ⟨d - e₂ + k, by have := h.e2_le_deg; omega⟩ := by
  induction k with
  | zero => ext; simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), singleCycleTriple_σ1_apply]
    have hd2 := h.e2_le_deg
    apply Fin.ext
    simp only [apply_ite Fin.val, apply_dite Fin.val]
    split_ifs <;> omega

private theorem singleCycleTriple_σinf_inv_pow_apply (k : ℕ) (hk : k < e₃) :
    ((singleCycleTriple d e₁ e₂ e₃ h).σinf⁻¹ ^ k)
      ⟨0, by have := h.three_le_deg; omega⟩ =
      ⟨k, by have := h.e3_le_deg; omega⟩ := by
  induction k with
  | zero => ext; simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), singleCycleTriple_σinf_inv_apply]
    have hd3 := h.e3_le_deg
    apply Fin.ext
    simp only [apply_ite Fin.val, apply_dite Fin.val]
    split_ifs <;> omega

private theorem singleCycleTriple_σ0_pow_apply_lt (k : ℕ) (hk : k < d - e₂) :
    ((singleCycleTriple d e₁ e₂ e₃ h).σ0 ^ k)
      ⟨0, by have := h.three_le_deg; omega⟩ = ⟨k, by omega⟩ := by
  induction k with
  | zero => ext; simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), singleCycleTriple_σ0_apply]
    apply Fin.ext
    simp only [show k + 1 < d - e₂ by omega, ↓reduceDIte]

private theorem singleCycleTriple_σ0_pow_apply_ge (k : ℕ) (hk : k ≤ d - e₃) :
    ((singleCycleTriple d e₁ e₂ e₃ h).σ0 ^ k)
      ⟨d - 1, by have := h.three_le_deg; omega⟩ =
      ⟨d - 1 - k, by have := h.three_le_deg; omega⟩ := by
  induction k with
  | zero => ext; simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), singleCycleTriple_σ0_apply]
    have h1 := h.two_le_e1; have h2 := h.two_le_e2; have h3 := h.two_le_e3
    have hd1 := h.e1_le_deg; have hd2 := h.e2_le_deg; have hd3 := h.e3_le_deg
    have hsum := h.sum_eq
    apply Fin.ext
    simp only [show ¬ (d - 1 - k + 1 < d - e₂) by omega, ↓reduceDIte,
      show ¬ (d - 1 - k < d - e₂) by omega, show ¬ (d - 1 - k < e₃ - 1) by omega,
      show d - 1 - k ≠ e₃ - 1 by omega, ↓reduceIte]
    omega

private theorem card_filter_lt (d m : ℕ) (hm : m ≤ d) :
    (Finset.univ.filter (fun x : Fin d => x.val < m)).card = m := by
  let f : Fin m → Fin d := fun i => ⟨i.val, by omega⟩
  have hcard : (Finset.univ : Finset (Fin m)).card =
      (Finset.univ.filter (fun x : Fin d => x.val < m)).card := by
    refine Finset.card_bij (fun i _ => f i) (fun i _ => by simp [f, i.isLt])
      (fun i _ j _ hij => Fin.ext (by simpa [f] using congrArg Fin.val hij)) ?_
    intro x hx
    rw [mem_filter] at hx
    exact ⟨⟨x.val, hx.2⟩, mem_univ _, Fin.ext rfl⟩
  simpa using hcard.symm

/-- The canonical Liu–Osserman triple `singleCycleTriple d e₁ e₂ e₃ h` is single-cycle of
lengths `(e₁, e₂, e₃)`. -/
theorem isSingleCycleOfLengths_singleCycleTriple :
    (singleCycleTriple d e₁ e₂ e₃ h).IsSingleCycleOfLengths e₁ e₂ e₃ := by
  set s := singleCycleTriple d e₁ e₂ e₃ h
  have h1 := h.two_le_e1; have h2 := h.two_le_e2; have h3 := h.two_le_e3
  have hd1 := h.e1_le_deg; have hd2 := h.e2_le_deg; have hd3 := h.e3_le_deg
  have hsum := h.sum_eq; have hd := h.three_le_deg
  have hcard1 : s.σ1.support.card = e₂ := by
    have hcomp : s.σ1.support = (Finset.univ.filter (fun x : Fin d => x.val < d - e₂))ᶜ := by
      ext x; simp only [s, mem_support_singleCycleTriple_σ1_iff, mem_compl, mem_filter, mem_univ,
        true_and, not_lt]
    rw [hcomp, card_compl, card_filter_lt d (d - e₂) (Nat.sub_le _ _), Fintype.card_fin]
    omega
  have hcardinf : s.σinf.support.card = e₃ := by
    have hfilt : s.σinf.support = Finset.univ.filter (fun x : Fin d => x.val < e₃) := by
      ext x; simp only [s, mem_support_singleCycleTriple_σinf_iff, mem_filter, mem_univ, true_and]
      omega
    rw [hfilt, card_filter_lt d e₃ hd3]
  have hcard0 : s.σ0.support.card = e₁ := by
    have hdisj : Disjoint (Finset.univ.filter (fun x : Fin d => x.val < d - e₂))
        (Finset.univ.filter (fun x : Fin d => e₃ - 1 ≤ x.val)) := by
      rw [Finset.disjoint_filter]
      intro x _ hx1 hx2; omega
    have hunion : s.σ0.support =
        (Finset.univ.filter (fun x : Fin d => x.val < d - e₂)) ∪
          (Finset.univ.filter (fun x : Fin d => e₃ - 1 ≤ x.val)) := by
      ext x
      simp only [s, mem_support_singleCycleTriple_σ0_iff, mem_union, mem_filter, mem_univ, true_and]
    have hge : (Finset.univ.filter (fun x : Fin d => e₃ - 1 ≤ x.val)).card = d - (e₃ - 1) := by
      have hcomp : Finset.univ.filter (fun x : Fin d => e₃ - 1 ≤ x.val) =
          (Finset.univ.filter (fun x : Fin d => x.val < e₃ - 1))ᶜ := by
        ext x; simp [not_lt]
      rw [hcomp, card_compl, card_filter_lt d (e₃ - 1) (by omega), Fintype.card_fin]
    rw [hunion, card_union_of_disjoint hdisj, card_filter_lt d (d - e₂) (Nat.sub_le _ _), hge]
    omega
  have hcyc1 : s.σ1.IsCycle := by
    refine ⟨⟨d - e₂, by omega⟩, ?_, fun x hx => ?_⟩
    · rw [← mem_support, mem_support_singleCycleTriple_σ1_iff]
    · rw [← mem_support, mem_support_singleCycleTriple_σ1_iff] at hx
      refine ⟨(x.val - (d - e₂) : ℕ), ?_⟩
      rw [zpow_natCast, singleCycleTriple_σ1_pow_apply h (x.val - (d - e₂)) (by omega)]
      ext; dsimp only; omega
  have hcycinf : s.σinf.IsCycle := by
    rw [← isCycle_inv]
    refine ⟨⟨0, by omega⟩, ?_, fun x hx => ?_⟩
    · rw [← mem_support, support_inv, mem_support_singleCycleTriple_σinf_iff]
      exact Nat.zero_le _
    · rw [← mem_support, support_inv, mem_support_singleCycleTriple_σinf_iff] at hx
      refine ⟨(x.val : ℕ), ?_⟩
      rw [zpow_natCast, singleCycleTriple_σinf_inv_pow_apply h x.val (by omega)]
  have hcyc0 : s.σ0.IsCycle := by
    refine ⟨⟨d - 1, by omega⟩, ?_, fun x hx => ?_⟩
    · rw [← mem_support]; simp only [s, mem_support_singleCycleTriple_σ0_iff]; omega
    · rw [← mem_support, mem_support_singleCycleTriple_σ0_iff] at hx
      rcases hx with hlt | hge
      · have hstep1 : (s.σ0 ^ (d - e₃)) ⟨d - 1, by omega⟩ = ⟨e₃ - 1, by omega⟩ := by
          rw [singleCycleTriple_σ0_pow_apply_ge h (d - e₃) le_rfl]
          ext; dsimp only; omega
        have hstep2 : s.σ0 ⟨e₃ - 1, by omega⟩ = ⟨0, by omega⟩ := by
          rw [singleCycleTriple_σ0_apply]
          apply Fin.ext
          simp only [apply_ite Fin.val, apply_dite Fin.val]
          split_ifs <;> omega
        refine ⟨((x.val + (d - e₃ + 1)) : ℕ), ?_⟩
        rw [zpow_natCast, pow_add, Perm.mul_apply, pow_succ', Perm.mul_apply, hstep1, hstep2,
          singleCycleTriple_σ0_pow_apply_lt h x.val hlt]
      · refine ⟨((d - 1 - x.val) : ℕ), ?_⟩
        rw [zpow_natCast, singleCycleTriple_σ0_pow_apply_ge h (d - 1 - x.val) (by omega)]
        ext; dsimp only; omega
  exact ⟨hcyc0, hcard0, hcyc1, hcard1, hcycinf, hcardinf⟩

/-- The canonical Liu–Osserman triple `singleCycleTriple d e₁ e₂ e₃ h` is connected. -/
theorem isConnected_singleCycleTriple :
    (singleCycleTriple d e₁ e₂ e₃ h).IsConnected := by
  set s := singleCycleTriple d e₁ e₂ e₃ h
  have hd := h.three_le_deg
  have h2 := h.two_le_e2; have h3 := h.two_le_e3
  have hd2 := h.e2_le_deg; have hd3 := h.e3_le_deg
  have hab := h.deg_sub_e2_le_e3_sub_one
  rw [isConnected_iff]
  refine ⟨by omega, ?_⟩
  refine MulAction.isPretransitive_iff_base (⟨0, by omega⟩ : Fin d) |>.mpr fun x => ?_
  by_cases hx : x.val < e₃
  · refine ⟨⟨s.σinf⁻¹ ^ x.val, pow_mem (inv_mem s.σinf_mem_monodromyGroup) _⟩, ?_⟩
    simpa [Subgroup.smul_def, Perm.smul_def] using singleCycleTriple_σinf_inv_pow_apply h x.val hx
  · have hto_a : (s.σinf⁻¹ ^ (d - e₂)) ⟨0, by omega⟩ = ⟨d - e₂, by omega⟩ :=
      singleCycleTriple_σinf_inv_pow_apply h (d - e₂) (by omega)
    have hto_x : (s.σ1 ^ (x.val - (d - e₂))) ⟨d - e₂, by omega⟩ = x := by
      rw [singleCycleTriple_σ1_pow_apply h (x.val - (d - e₂)) (by omega)]
      ext; dsimp only; omega
    refine ⟨⟨s.σ1 ^ (x.val - (d - e₂)) * s.σinf⁻¹ ^ (d - e₂),
      mul_mem (pow_mem s.σ1_mem_monodromyGroup _)
        (pow_mem (inv_mem s.σinf_mem_monodromyGroup) _)⟩, ?_⟩
    simp only [Subgroup.smul_def, Perm.smul_def, Perm.mul_apply, hto_a, hto_x]

/-- The canonical Liu–Osserman triple has genus zero. -/
@[simp]
theorem genus_singleCycleTriple :
    (singleCycleTriple d e₁ e₂ e₃ h).genus = 0 :=
  ((isSingleCycleOfLengths_singleCycleTriple h).isGenusZeroSingleCycleData_iff_genus_eq_zero
    (isConnected_singleCycleTriple h)).mp h

/-- Positive witness: `singleCycleTriple 3 2 2 3` satisfies `IsSingleCycleOfLengths`. -/
theorem exists_isSingleCycleOfLengths :
    ∃ t : PermutationTriple 3, t.IsSingleCycleOfLengths 2 2 3 :=
  ⟨singleCycleTriple 3 2 2 3 isGenusZeroSingleCycleData_three_two_two_three,
    isSingleCycleOfLengths_singleCycleTriple isGenusZeroSingleCycleData_three_two_two_three⟩

/-- Negative witness: the trivial triple on `Fin 3` is not single-cycle of lengths `(2, 2, 3)`. -/
theorem exists_not_isSingleCycleOfLengths :
    ∃ t : PermutationTriple 3, ¬ t.IsSingleCycleOfLengths 2 2 3 :=
  ⟨1, fun h => by simpa using h.1⟩

end CanonicalTriple

end PermutationTriple

end TauCeti
