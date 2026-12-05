module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Fintype.Perm

import PaperLib.Combinatorics.SetFamily.Sperner
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.KatonaCircle
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LYM Inequality, Sperner's Theorem, Symmetric Chain Decompositions, and Katona's Cycle Proof

This module develops four cornerstone theorems of extremal set theory on the Boolean lattice
`Finset (Fin n)` under standard Lean axioms:

1. **Lubell–Yamamoto–Meshalkin (LYM) inequality**: maximal-chain double counting on
   `Equiv.Perm (Fin n)` (`permPrefixChain`, `card_filter_permPrefixChain_eq`,
   `lym_antichain_sum_le_one`, `lym_antichain_sum_eq_one_iff`).
2. **Sperner's theorem**: deduced from LYM (`sperner_antichain_card_le_centralBinom`), with full
   equality characterization (`sperner_antichain_card_eq_iff`, even/odd specializations) and
   middle-layer attainment.
3. **Greene–Kleitman parenthesis-pairing symmetric chain decomposition**: inductive construction
   `kleitmanParenDecomp` and stack-scan equivalence `parenUnpaired` / `parenChain`, proving
   `kleitman_boolean_symmetricChainDecomp`, Erdős's $k$-Sperner theorem (`erdos_kSperner_card_le`),
   and Littlewood–Offord bounds (`littlewoodOfford_card_le_centralBinom`,
   `littlewoodOfford_k_card_le`, `littlewoodOfford_k_unitIntervals_card_le`).
4. **Katona's cycle proof of Erdős–Ko–Rado**: cyclic arcs (`cyclicArc`), Katona's Cycle Lemma
   (`katona_cycle_intersecting_le`), Erdős–Ko–Rado (`katona_erdosKoRado_card_le`), and star-family
   attainment (`starFamily`, `card_starFamily`), plus sharpness witnesses on `Fin 3`, `Fin 4`,
   `Fin 5`.
-/

public section

namespace Optimization.LovaszSpernerOrnstein

/-! ### Section 1: Permutation-prefix chains and the LYM inequality -/

section PermPrefixLYM

/-- The `k`-element prefix chain set of a permutation `σ : Equiv.Perm (Fin n)`, defined as the
image under `σ` of `{i : Fin n | i.val < k}`. -/
def permPrefixChain {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦ i.val < k).image σ

/-- Definitional unfolding of `permPrefixChain`. -/
theorem permPrefixChain_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    permPrefixChain σ k = (Finset.univ.filter fun i : Fin n ↦ i.val < k).image σ := by rfl

/-- Membership characterization for `permPrefixChain`. -/
@[simp, grind =]
theorem mem_permPrefixChain {n : ℕ} {σ : Equiv.Perm (Fin n)} {k : ℕ} {x : Fin n} :
    x ∈ permPrefixChain σ k ↔ (σ.symm x).val < k := by
  simp only [permPrefixChain, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, hix⟩ ↦ by rw [← hix, σ.symm_apply_apply]; exact hi,
    fun hx ↦ ⟨σ.symm x, hx, σ.apply_symm_apply x⟩⟩

/-- Every permutation prefix chain is monotone in the prefix length `k`. -/
theorem permPrefixChain_mono {n : ℕ} (σ : Equiv.Perm (Fin n)) : Monotone (permPrefixChain σ) :=
  fun _ _ hjk _ hx ↦ mem_permPrefixChain.mpr (lt_of_lt_of_le (mem_permPrefixChain.mp hx) hjk)

/-- For `k ≤ n`, `permPrefixChain σ k` has cardinality `k`. -/
theorem card_permPrefixChain {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (permPrefixChain σ k).card = k := by
  rw [permPrefixChain, Finset.card_image_of_injective _ σ.injective]
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < k).card =
      (Finset.univ : Finset (Fin k)).card :=
    Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hab ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) hab))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- For `j < k ≤ n`, `permPrefixChain σ j` is strictly contained in `permPrefixChain σ k`. -/
theorem permPrefixChain_ssubset_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {j k : ℕ}
    (hjk : j < k) (hk : k ≤ n) : permPrefixChain σ j ⊂ permPrefixChain σ k := by
  rw [Finset.ssubset_iff_of_subset (permPrefixChain_mono σ hjk.le)]
  exact ⟨σ ⟨j, lt_of_lt_of_le hjk hk⟩, by simpa using hjk, by simp⟩

/-- Exact permutation-prefix fiber count: for every `A : Finset (Fin n)`, the number of
permutations `σ : Equiv.Perm (Fin n)` with `permPrefixChain σ A.card = A` is
`A.card ! * (n - A.card)!`. -/
theorem card_filter_permPrefixChain_eq {n : ℕ} (A : Finset (Fin n)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ permPrefixChain σ A.card = A).card =
      A.card.factorial * (n - A.card).factorial := by
  let eFin : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have hcard :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ permPrefixChain σ A.card = A).card =
        (Numbering.prefixed A).card := by
    refine Finset.card_bij (fun σ _ ↦ σ.symm.trans eFin) ?_ ?_ ?_
    · intro σ hσ; rw [Numbering.mem_prefixed]; intro x
      have hx : x ∈ A ↔ x ∈ permPrefixChain σ A.card := by rw [(Finset.mem_filter.mp hσ).2]
      rw [hx, mem_permPrefixChain]; simp [eFin]
    · intro σ₁ _ σ₂ _ h
      have hsymm : σ₁.symm = σ₂.symm := Equiv.ext fun y ↦ eFin.injective (Equiv.congr_fun h y)
      exact Equiv.ext fun x ↦ by simpa using Equiv.congr_fun (congrArg Equiv.symm hsymm) x
    · intro f hf; rw [Numbering.mem_prefixed] at hf
      let σ : Equiv.Perm (Fin n) := (f.trans eFin.symm).symm
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext x; simp [σ]⟩
      ext x; rw [mem_permPrefixChain]; simpa [σ, eFin] using (hf x).symm
  rw [hcard, Numbering.card_prefixed, Fintype.card_fin]

/-- Any antichain `F` on `Finset (Fin n)` intersects the maximal chain of prefix sets of a
permutation `σ` in at most one element. -/
theorem card_antichain_filter_permPrefixChain_le_one {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) (σ : Equiv.Perm (Fin n)) :
    (F.filter fun A ↦ permPrefixChain σ A.card = A).card ≤ 1 := by
  rw [Finset.card_le_one]; intro A hA B hB; rw [Finset.mem_filter] at hA hB
  rcases le_total A.card B.card with hle | hle
  · exact hF.eq hA.1 hB.1 (hA.2 ▸ hB.2 ▸ permPrefixChain_mono σ hle)
  · exact (hF.eq hB.1 hA.1 (hA.2 ▸ hB.2 ▸ permPrefixChain_mono σ hle)).symm

/-- **Lubell–Yamamoto–Meshalkin (LYM) inequality** on `Finset (Fin n)`, proved via maximal-chain
(permutation-prefix) double counting over `Equiv.Perm (Fin n)`. -/
theorem lym_antichain_sum_le_one {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) :
    ∑ A ∈ F, ((n.choose A.card : ℝ)⁻¹) ≤ 1 := by
  have hsum_nat : ∑ A ∈ F, A.card.factorial * (n - A.card).factorial ≤ n.factorial := by
    calc ∑ A ∈ F, A.card.factorial * (n - A.card).factorial
        = ∑ A ∈ F, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            permPrefixChain σ A.card = A).card :=
          Finset.sum_congr rfl fun A _ ↦ (card_filter_permPrefixChain_eq A).symm
      _ = ∑ A ∈ F, ∑ σ : Equiv.Perm (Fin n), if permPrefixChain σ A.card = A then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ A ∈ F, if permPrefixChain σ A.card = A then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), (F.filter fun A ↦ permPrefixChain σ A.card = A).card :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), 1 :=
          Finset.sum_le_sum fun σ _ ↦ card_antichain_filter_permPrefixChain_le_one hF σ
      _ = n.factorial := by simp [Fintype.card_perm]
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hsum_real :
      (∑ A ∈ F, ((A.card.factorial * (n - A.card).factorial : ℕ) : ℝ)) ≤ (n.factorial : ℝ) := by
    exact_mod_cast hsum_nat
  have hterm : ∀ A ∈ F, ((n.choose A.card : ℝ)⁻¹) =
      ((A.card.factorial * (n - A.card).factorial : ℕ) : ℝ) / (n.factorial : ℝ) := by
    intro A _
    have hle : A.card ≤ n := by simpa [Fintype.card_fin] using A.card_le_univ
    have hch_pos : (0 : ℝ) < (n.choose A.card : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hle)
    have hid : (n.choose A.card : ℝ) *
        ((A.card.factorial * (n - A.card).factorial : ℕ) : ℝ) = (n.factorial : ℝ) := by
      have hnat' : n.choose A.card * (A.card.factorial * (n - A.card).factorial) = n.factorial := by
        linarith [Nat.choose_mul_factorial_mul_factorial hle,
          Nat.mul_assoc (n.choose A.card) A.card.factorial (n - A.card).factorial]
      exact_mod_cast hnat'
    rw [eq_div_iff hfact_pos.ne', inv_mul_eq_iff_eq_mul₀ hch_pos.ne']; linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_le_one hfact_pos]; exact hsum_real

/-- Exact equality characterization in the LYM inequality: an antichain `F` on `Finset (Fin n)`
achieves `∑ A ∈ F, (n.choose A.card)⁻¹ = 1` if and only if `F` is a complete rank layer. -/
theorem lym_antichain_sum_eq_one_iff {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) :
    ∑ A ∈ F, ((n.choose A.card : ℝ)⁻¹) = 1 ↔
      ∃ r ≤ n, F = Finset.powersetCard r Finset.univ := by
  simpa [Fintype.card_fin] using (Finset.sum_inv_choose_eq_one_iff (𝕜 := ℝ) hF)

end PermPrefixLYM

/-! ### Section 2: Sperner's theorem and middle-layer extremality -/

section SpernerTheorem

/-- **Sperner's theorem** on `Finset (Fin n)`, deduced directly from `lym_antichain_sum_le_one`
and central binomial maximality. -/
theorem sperner_antichain_card_le_centralBinom {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) :
    F.card ≤ n.choose (n / 2) := by
  have hmid_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hle : (F.card : ℝ) * (n.choose (n / 2) : ℝ)⁻¹ ≤ 1 := by
    calc (F.card : ℝ) * (n.choose (n / 2) : ℝ)⁻¹
        = ∑ _A ∈ F, ((n.choose (n / 2) : ℝ)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ F, ((n.choose A.card : ℝ)⁻¹) := Finset.sum_le_sum fun A _ ↦ by
          have hAle : A.card ≤ n := by simpa [Fintype.card_fin] using A.card_le_univ
          exact inv_anti₀ (Nat.cast_pos.mpr (Nat.choose_pos hAle))
            (Nat.cast_le.mpr (Nat.choose_le_middle A.card n))
      _ ≤ 1 := lym_antichain_sum_le_one hF
  have hreal : (F.card : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hle hmid_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hmid_pos.ne', mul_one, one_mul] at hmul
  exact_mod_cast hreal

/-- Equality characterization in Sperner's theorem: an antichain `F` on `Finset (Fin n)` has
cardinality `n.choose (n / 2)` iff `F` is one of the middle layers. -/
theorem sperner_antichain_card_eq_iff {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) :
    F.card = n.choose (n / 2) ↔
      F = Finset.powersetCard (n / 2) Finset.univ ∨
        F = Finset.powersetCard ((n + 1) / 2) Finset.univ := by
  simpa [Fintype.card_fin] using hF.sperner_eq_iff

/-- Even-cardinality Sperner equality characterization. -/
theorem sperner_antichain_card_eq_iff_of_even {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) (heven : Even n) :
    F.card = n.choose (n / 2) ↔ F = Finset.powersetCard (n / 2) Finset.univ := by
  have heven' : Even (Fintype.card (Fin n)) := by simpa [Fintype.card_fin] using heven
  simpa [Fintype.card_fin] using hF.sperner_eq_iff_of_even heven'

/-- Odd-cardinality Sperner equality characterization. -/
theorem sperner_antichain_card_eq_iff_of_odd {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) (hodd : Odd n) :
    F.card = n.choose (n / 2) ↔
      F = Finset.powersetCard (n / 2) Finset.univ ∨
        F = Finset.powersetCard (n / 2 + 1) Finset.univ := by
  have hodd' : Odd (Fintype.card (Fin n)) := by simpa [Fintype.card_fin] using hodd
  simpa [Fintype.card_fin] using hF.sperner_eq_iff_of_odd hodd'

/-- Every fixed-cardinality layer `Finset.powersetCard r Finset.univ` is an antichain under `⊆`. -/
theorem isAntichain_powersetCard_univ (n r : ℕ) :
    IsAntichain (· ⊆ ·)
      ((Finset.powersetCard r (Finset.univ : Finset (Fin n)) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))) := fun _ hA _ hB hne hsub ↦ by
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
  exact hne (Finset.eq_of_subset_of_card_le hsub (hA.2.symm ▸ hB.2.le))

/-- Attainment of Sperner's bound by the middle layer `Finset.powersetCard (n / 2) Finset.univ`. -/
theorem sperner_middleLayer_attainment (n : ℕ) :
    IsAntichain (· ⊆ ·)
        ((Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n)) : Finset (Finset (Fin n))) :
          Set (Finset (Fin n))) ∧
      (Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n))).card = n.choose (n / 2) :=
  ⟨isAntichain_powersetCard_univ n (n / 2), by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]⟩

end SpernerTheorem

/-! ### Section 3: Greene–Kleitman parenthesis-pairing symmetric chain decomposition -/

section SymmetricChainDecomp

/-- A finite family `C` of subsets of `Fin n` is a Boolean symmetric chain if it is nonempty,
totally ordered under `⊆`, and its cardinality image is `Finset.Icc a b` (`a ≤ b`, `a + b = n`). -/
def IsBooleanSymmetricChain (n : ℕ) (C : Finset (Finset (Fin n))) : Prop :=
  C.Nonempty ∧ IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) ∧
    ∃ a b : ℕ, a + b = n ∧ a ≤ b ∧ C.image Finset.card = Finset.Icc a b

/-- Definitional unfolding of `IsBooleanSymmetricChain`. -/
theorem isBooleanSymmetricChain_def (n : ℕ) (C : Finset (Finset (Fin n))) :
    IsBooleanSymmetricChain n C = (C.Nonempty ∧ IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) ∧
      ∃ a b : ℕ, a + b = n ∧ a ≤ b ∧ C.image Finset.card = Finset.Icc a b) := by rfl

/-- Characterization of `IsBooleanSymmetricChain`. -/
@[simp, grind =]
theorem isBooleanSymmetricChain_iff {n : ℕ} {C : Finset (Finset (Fin n))} :
    IsBooleanSymmetricChain n C ↔ C.Nonempty ∧ IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) ∧
      ∃ a b : ℕ, a + b = n ∧ a ≤ b ∧ C.image Finset.card = Finset.Icc a b := by exact Iff.rfl

/-- A Boolean symmetric chain decomposition partitions `Finset (Fin n)` into pairwise-disjoint
Boolean symmetric chains. -/
def IsBooleanSymmetricChainDecomp (n : ℕ) (𝒞 : Finset (Finset (Finset (Fin n)))) : Prop :=
  (∀ C ∈ 𝒞, IsBooleanSymmetricChain n C) ∧
    (𝒞 : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id ∧ 𝒞.biUnion id = Finset.univ

/-- Definitional unfolding of `IsBooleanSymmetricChainDecomp`. -/
theorem isBooleanSymmetricChainDecomp_def (n : ℕ) (𝒞 : Finset (Finset (Finset (Fin n)))) :
    IsBooleanSymmetricChainDecomp n 𝒞 = ((∀ C ∈ 𝒞, IsBooleanSymmetricChain n C) ∧
      (𝒞 : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id ∧
        𝒞.biUnion id = Finset.univ) := by rfl

/-- Characterization of `IsBooleanSymmetricChainDecomp`. -/
@[simp, grind =]
theorem isBooleanSymmetricChainDecomp_iff {n : ℕ} {𝒞 : Finset (Finset (Finset (Fin n)))} :
    IsBooleanSymmetricChainDecomp n 𝒞 ↔ (∀ C ∈ 𝒞, IsBooleanSymmetricChain n C) ∧
      (𝒞 : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id ∧
        𝒞.biUnion id = Finset.univ := by exact Iff.rfl

private lemma biUnion_id_mem_of_isChain {α : Type*} [DecidableEq α]
    {C : Finset (Finset α)} (hCne : C.Nonempty) (hchain : IsChain (· ⊆ ·) (C : Set (Finset α))) :
    C.biUnion id ∈ C := by
  induction C using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hCne)
  | @insert A s hAs ih =>
    by_cases hs : s.Nonempty
    · have hM := ih hs (hchain.mono (Finset.coe_subset.mpr (Finset.subset_insert A s)))
      rw [Finset.biUnion_insert, id_eq]
      rcases hchain (Finset.mem_coe.mpr (Finset.mem_insert_self A s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hM)) (fun h ↦ hAs (h ▸ hM)) with h | h
      · rw [Finset.union_eq_right.mpr h]; exact Finset.mem_insert_of_mem hM
      · rw [Finset.union_eq_left.mpr h]; exact Finset.mem_insert_self A s
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

private lemma subset_biUnion_id {α : Type*} [DecidableEq α]
    {C : Finset (Finset α)} {A : Finset α} (hA : A ∈ C) : A ⊆ C.biUnion id :=
  Finset.subset_biUnion_of_mem id hA

private lemma isBooleanSymmetricChain_injOn_card {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC : IsBooleanSymmetricChain n C) : (C : Set (Finset (Fin n))).InjOn Finset.card := by
  intro A hA B hB hcard; by_contra hne
  rcases hC.2.1 hA hB hne with hsub | hsub
  · exact hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
  · exact hne (Finset.eq_of_subset_of_card_le hsub hcard.le).symm

private lemma card_biUnion_id_eq_top {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC : IsBooleanSymmetricChain n C) {a b : ℕ} (himg : C.image Finset.card = Finset.Icc a b) :
    (C.biUnion id).card = b := by
  have hM_card : (C.biUnion id).card ∈ Finset.Icc a b :=
    himg ▸ Finset.mem_image_of_mem Finset.card (biUnion_id_mem_of_isChain hC.1 hC.2.1)
  have hab := (Finset.mem_Icc.mp hM_card).1.trans (Finset.mem_Icc.mp hM_card).2
  obtain ⟨B, hB, hBb⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
  exact le_antisymm (Finset.mem_Icc.mp hM_card).2 (hBb ▸ Finset.card_le_card (subset_biUnion_id hB))

private lemma eq_biUnion_id_iff_card_eq {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC : IsBooleanSymmetricChain n C) {a b : ℕ} (himg : C.image Finset.card = Finset.Icc a b)
    {A : Finset (Fin n)} (hA : A ∈ C) : A = C.biUnion id ↔ A.card = b :=
  ⟨fun h ↦ h ▸ card_biUnion_id_eq_top hC himg, fun hcard ↦
    isBooleanSymmetricChain_injOn_card hC hA (biUnion_id_mem_of_isChain hC.1 hC.2.1)
      (hcard.trans (card_biUnion_id_eq_top hC himg).symm)⟩

private def liftZero {n : ℕ} (A : Finset (Fin n)) : Finset (Fin (n + 1)) := A.map Fin.castSuccEmb

private def liftLast {n : ℕ} (A : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (liftZero A)

private lemma last_notMem_liftZero {n : ℕ} (A : Finset (Fin n)) : Fin.last n ∉ liftZero A := by
  simp only [liftZero, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  exact fun i _ hi ↦ (Fin.castSucc_lt_last i).ne hi

private lemma liftZero_injective {n : ℕ} : Function.Injective (liftZero (n := n)) :=
  Finset.map_injective Fin.castSuccEmb

private lemma liftLast_injective {n : ℕ} : Function.Injective (liftLast (n := n)) := by
  intro A B h
  exact liftZero_injective (by
    simpa [liftLast, Finset.erase_insert (last_notMem_liftZero _)] using
      congrArg (·.erase (Fin.last n)) h)

private lemma liftZero_ne_liftLast {n : ℕ} (A B : Finset (Fin n)) : liftZero A ≠ liftLast B :=
  fun h ↦ last_notMem_liftZero A (h ▸ Finset.mem_insert_self _ _)

private lemma card_liftZero {n : ℕ} (A : Finset (Fin n)) : (liftZero A).card = A.card :=
  Finset.card_map _

private lemma card_liftLast {n : ℕ} (A : Finset (Fin n)) : (liftLast A).card = A.card + 1 :=
  (Finset.card_insert_of_notMem (last_notMem_liftZero A)).trans (congrArg (· + 1) (card_liftZero A))

private lemma liftZero_subset_liftZero_iff {n : ℕ} {A B : Finset (Fin n)} :
    liftZero A ⊆ liftZero B ↔ A ⊆ B := by simp [liftZero, Finset.map_subset_map]

private lemma liftLast_subset_liftLast_iff {n : ℕ} {A B : Finset (Fin n)} :
    liftLast A ⊆ liftLast B ↔ A ⊆ B := by
  refine ⟨fun h i hi ↦ ?_,
    fun h ↦ Finset.insert_subset_insert _ (liftZero_subset_liftZero_iff.mpr h)⟩
  rcases Finset.mem_insert.mp (h (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hi))) with
    heq | hzero
  · exact False.elim ((Fin.castSucc_lt_last i).ne heq)
  · rcases Finset.mem_map.mp hzero with ⟨j, hj, hij⟩; exact Fin.castSucc_injective _ hij ▸ hj

private lemma liftZero_subset_liftLast {n : ℕ} {A B : Finset (Fin n)} (h : A ⊆ B) :
    liftZero A ⊆ liftLast B := (liftZero_subset_liftZero_iff.mpr h).trans (Finset.subset_insert _ _)

private def projFin {n : ℕ} (X : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ Fin.castSucc i ∈ X

private lemma liftZero_projFin_of_notMem {n : ℕ} {X : Finset (Fin (n + 1))}
    (hX : Fin.last n ∉ X) : liftZero (projFin X) = X := by
  ext y
  exact Fin.lastCases (by simp [last_notMem_liftZero, hX]) (fun i ↦ by simp [liftZero, projFin]) y

private lemma liftLast_projFin_of_mem {n : ℕ} {X : Finset (Fin (n + 1))}
    (hX : Fin.last n ∈ X) : liftLast (projFin X) = X := by
  ext y
  exact Fin.lastCases (by simp [liftLast, hX])
    (fun i ↦ by simp [liftLast, liftZero, projFin, (Fin.castSucc_lt_last i).ne]) y

private def kleitmanLongChain {n : ℕ} (C : Finset (Finset (Fin n))) :
    Finset (Finset (Fin (n + 1))) :=
  insert (liftLast (C.biUnion id)) (C.image liftZero)

private def kleitmanShortChain {n : ℕ} (C : Finset (Finset (Fin n))) :
    Finset (Finset (Fin (n + 1))) :=
  (C.erase (C.biUnion id)).image liftLast

private def kleitmanStepChains (n : ℕ) (C : Finset (Finset (Fin n))) :
    Finset (Finset (Finset (Fin (n + 1)))) :=
  if C.card ≤ 1 then {kleitmanLongChain C} else {kleitmanLongChain C, kleitmanShortChain C}

/-- Explicit inductive Greene–Kleitman / de Bruijn–Tengbergen–Kruyswijk symmetric chain
decomposition `kleitmanParenDecomp n` of `Finset (Fin n)`. -/
def kleitmanParenDecomp : (n : ℕ) → Finset (Finset (Finset (Fin n)))
  | 0 => {{∅}}
  | n + 1 => (kleitmanParenDecomp n).biUnion (kleitmanStepChains n)

/-- Definitional unfolding of `kleitmanParenDecomp` at `0`. -/
theorem kleitmanParenDecomp_zero : kleitmanParenDecomp 0 = {{∅}} := by rfl

/-- Inductive characterization of `kleitmanParenDecomp` at `n + 1`: each chain `C` of
`kleitmanParenDecomp n` lifts to the extended chain `(C.image liftZero) ∪ {top ∪ {last}}`
and, when `C.card ≥ 2`, the complementary short chain `(C.erase top).image (· ∪ {last})`. -/
theorem kleitmanParenDecomp_succ (n : ℕ) :
    kleitmanParenDecomp (n + 1) =
      (kleitmanParenDecomp n).biUnion fun C ↦
        let longC : Finset (Finset (Fin (n + 1))) :=
          insert (insert (Fin.last n) ((C.biUnion id).map Fin.castSuccEmb))
            (C.image fun A ↦ A.map Fin.castSuccEmb)
        let shortC : Finset (Finset (Fin (n + 1))) :=
          (C.erase (C.biUnion id)).image fun A ↦ insert (Fin.last n) (A.map Fin.castSuccEmb)
        if C.card ≤ 1 then {longC} else {longC, shortC} := by rfl

private lemma isBooleanSymmetricChain_kleitmanLongChain {n : ℕ}
    {C : Finset (Finset (Fin n))} (hC : IsBooleanSymmetricChain n C) :
    IsBooleanSymmetricChain (n + 1) (kleitmanLongChain C) := by
  rcases hC.2.2 with ⟨a, b, hab, hle, himg⟩
  have hM_card : (C.biUnion id).card = b := card_biUnion_id_eq_top hC himg
  refine ⟨⟨liftLast (C.biUnion id), Finset.mem_insert_self _ _⟩, ?_, a, b + 1, by omega, by omega,
    ?_⟩
  · intro X hX Y hY hne
    rw [Finset.mem_coe, kleitmanLongChain, Finset.mem_insert] at hX hY
    rcases hX with rfl | hX <;> rcases hY with rfl | hY
    · exact absurd rfl hne
    · rcases Finset.mem_image.mp hY with ⟨B, hB, rfl⟩
      exact Or.inr (liftZero_subset_liftLast (subset_biUnion_id hB))
    · rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
      exact Or.inl (liftZero_subset_liftLast (subset_biUnion_id hA))
    · rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hY with ⟨B, hB, rfl⟩
      exact (hC.2.1 hA hB fun h ↦ hne (congrArg liftZero h)).imp
        liftZero_subset_liftZero_iff.mpr liftZero_subset_liftZero_iff.mpr
  · ext k
    simp only [kleitmanLongChain, Finset.image_insert, Finset.mem_insert, Finset.mem_image,
      Finset.mem_Icc, card_liftLast, hM_card]
    constructor
    · rintro (rfl | ⟨_, ⟨A, hA, rfl⟩, rfl⟩)
      · omega
      · rw [card_liftZero]
        have hk := Finset.mem_Icc.mp (himg ▸ Finset.mem_image_of_mem Finset.card hA); omega
    · rintro ⟨hka, hkb⟩
      rcases eq_or_lt_of_le hkb with rfl | hlt
      · exact Or.inl rfl
      · rcases Finset.mem_image.mp (himg.symm ▸ Finset.mem_Icc.mpr ⟨hka, by omega⟩) with
          ⟨A, hA, rfl⟩
        exact Or.inr ⟨liftZero A, ⟨A, hA, rfl⟩, card_liftZero A⟩

private lemma isBooleanSymmetricChain_kleitmanShortChain {n : ℕ}
    {C : Finset (Finset (Fin n))} (hC : IsBooleanSymmetricChain n C) (hgt : 1 < C.card) :
    IsBooleanSymmetricChain (n + 1) (kleitmanShortChain C) := by
  rcases hC.2.2 with ⟨a, b, hab, hle, himg⟩
  have hM_card : (C.biUnion id).card = b := card_biUnion_id_eq_top hC himg
  have hC_card : C.card = b - a + 1 := by
    rw [← Finset.card_image_of_injOn (isBooleanSymmetricChain_injOn_card hC), himg, Nat.card_Icc]
    omega
  have hab_lt : a < b := by omega
  obtain ⟨A₀, hA₀, hA₀_card⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)
  have hA₀_ne : A₀ ≠ C.biUnion id := fun h ↦ by rw [h, hM_card] at hA₀_card; omega
  refine ⟨⟨liftLast A₀, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hA₀_ne, hA₀⟩)⟩, ?_,
    a + 1, b, by omega, by omega, ?_⟩
  · intro X hX Y hY hne
    rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hY with ⟨B, hB, rfl⟩
    exact (hC.2.1 (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB)
      fun h ↦ hne (congrArg liftLast h)).imp
      liftLast_subset_liftLast_iff.mpr liftLast_subset_liftLast_iff.mpr
  · ext k
    simp only [kleitmanShortChain, Finset.mem_image, Finset.mem_erase, Finset.mem_Icc]
    constructor
    · rintro ⟨_, ⟨A, ⟨hAne, hAC⟩, rfl⟩, rfl⟩
      rw [card_liftLast]
      have hAc := Finset.mem_Icc.mp (himg ▸ Finset.mem_image_of_mem Finset.card hAC)
      have hAc_ne : A.card ≠ b := fun heq ↦ hAne ((eq_biUnion_id_iff_card_eq hC himg hAC).mpr heq)
      omega
    · rintro ⟨hka, hkb⟩
      have hk1 : k - 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases Finset.mem_image.mp (himg.symm ▸ hk1) with ⟨A, hAC, hAc⟩
      have hAne : A ≠ C.biUnion id := fun h ↦ by rw [h, hM_card] at hAc; omega
      exact ⟨liftLast A, ⟨A, ⟨hAne, hAC⟩, rfl⟩, by rw [card_liftLast, hAc]; omega⟩

private lemma kleitmanLongChain_disjoint_short {n : ℕ} (C : Finset (Finset (Fin n))) :
    Disjoint (kleitmanLongChain C) (kleitmanShortChain C) := by
  rw [Finset.disjoint_left]
  intro X hL hS
  rcases Finset.mem_image.mp hS with ⟨A, hA, rfl⟩
  rw [kleitmanLongChain, Finset.mem_insert, Finset.mem_image] at hL
  rcases hL with htop | ⟨B, _, hB⟩
  · exact (Finset.mem_erase.mp hA).1 (liftLast_injective htop)
  · exact liftZero_ne_liftLast B A hB

private lemma projFin_liftZero {n : ℕ} (A : Finset (Fin n)) : projFin (liftZero A) = A :=
  liftZero_injective (liftZero_projFin_of_notMem (last_notMem_liftZero A))

private lemma projFin_liftLast {n : ℕ} (A : Finset (Fin n)) : projFin (liftLast A) = A :=
  liftLast_injective (liftLast_projFin_of_mem (Finset.mem_insert_self _ _))

private lemma mem_kleitmanStepChains_iff {n : ℕ} {C : Finset (Finset (Fin n))}
    {D : Finset (Finset (Fin (n + 1)))} (hD : D ∈ kleitmanStepChains n C) :
    D = kleitmanLongChain C ∨ D = kleitmanShortChain C := by
  rw [kleitmanStepChains] at hD; split_ifs at hD
  · exact Or.inl (Finset.mem_singleton.mp hD)
  · simpa only [Finset.mem_insert, Finset.mem_singleton] using hD

private lemma kleitmanStepChains_subset_image {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC : IsBooleanSymmetricChain n C)
    {D : Finset (Finset (Fin (n + 1)))} (hD : D ∈ kleitmanStepChains n C) :
    ∀ X ∈ D, projFin X ∈ C := by
  intro X hX
  rcases mem_kleitmanStepChains_iff hD with rfl | rfl
  · rw [kleitmanLongChain, Finset.mem_insert, Finset.mem_image] at hX
    rcases hX with rfl | ⟨A, hA, rfl⟩
    · rw [projFin_liftLast]; exact biUnion_id_mem_of_isChain hC.1 hC.2.1
    · rwa [projFin_liftZero]
  · rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
    rw [projFin_liftLast]; exact Finset.mem_of_mem_erase hA

private lemma isBooleanSymmetricChainDecomp_kleitmanParenDecomp (n : ℕ) :
    IsBooleanSymmetricChainDecomp n (kleitmanParenDecomp n) := by
  induction n with
  | zero =>
    rw [isBooleanSymmetricChainDecomp_iff, kleitmanParenDecomp_zero]
    refine ⟨fun C hC ↦ ?_, by simp, ?_⟩
    · rw [Finset.mem_singleton.mp hC]
      refine ⟨⟨∅, Finset.mem_singleton_self _⟩, fun A hA B hB hne ↦ ?_, 0, 0, rfl, le_rfl, by simp⟩
      rw [Finset.mem_coe, Finset.mem_singleton] at hA hB; exact absurd (hA.trans hB.symm) hne
    · ext A; simp only [Finset.mem_biUnion, Finset.mem_singleton, id_eq, exists_eq_left,
        Finset.mem_univ, iff_true]; exact Subsingleton.elim _ _
  | succ n ih =>
    rw [isBooleanSymmetricChainDecomp_iff]
    change (∀ D ∈ (kleitmanParenDecomp n).biUnion (kleitmanStepChains n),
        IsBooleanSymmetricChain (n + 1) D) ∧
      (((kleitmanParenDecomp n).biUnion (kleitmanStepChains n) :
          Set (Finset (Finset (Fin (n + 1))))).PairwiseDisjoint id) ∧
        ((kleitmanParenDecomp n).biUnion (kleitmanStepChains n)).biUnion id = Finset.univ
    refine ⟨fun D hD ↦ ?_, fun D₁ hD₁ D₂ hD₂ hne ↦ ?_, ?_⟩
    · rcases Finset.mem_biUnion.mp hD with ⟨C, hC, hDC⟩
      rw [kleitmanStepChains] at hDC; split_ifs at hDC with hle
      · rw [Finset.mem_singleton.mp hDC]
        exact isBooleanSymmetricChain_kleitmanLongChain (ih.1 C hC)
      · rcases Finset.mem_insert.mp hDC with rfl | hS
        · exact isBooleanSymmetricChain_kleitmanLongChain (ih.1 C hC)
        · rw [Finset.mem_singleton.mp hS]
          exact isBooleanSymmetricChain_kleitmanShortChain (ih.1 C hC) (by omega)
    · rcases Finset.mem_biUnion.mp hD₁ with ⟨C₁, hC₁, hD₁⟩
      rcases Finset.mem_biUnion.mp hD₂ with ⟨C₂, hC₂, hD₂⟩
      rcases eq_or_ne C₁ C₂ with rfl | hCne
      · rcases mem_kleitmanStepChains_iff hD₁ with rfl | rfl <;>
          rcases mem_kleitmanStepChains_iff hD₂ with rfl | rfl
        · exact absurd rfl hne
        · exact kleitmanLongChain_disjoint_short C₁
        · exact (kleitmanLongChain_disjoint_short C₁).symm
        · exact absurd rfl hne
      · rw [Function.onFun, id_eq, Finset.disjoint_left]
        exact fun X hX₁ hX₂ ↦ Finset.disjoint_left.mp (ih.2.1 hC₁ hC₂ hCne)
          (kleitmanStepChains_subset_image (ih.1 C₁ hC₁) hD₁ X hX₁)
          (kleitmanStepChains_subset_image (ih.1 C₂ hC₂) hD₂ X hX₂)
    · ext X; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      rcases Finset.mem_biUnion.mp (ih.2.2.symm ▸ Finset.mem_univ (projFin X)) with ⟨C, hC, hpC⟩
      by_cases hlast : Fin.last n ∈ X
      · by_cases htop : projFin X = C.biUnion id
        · refine ⟨kleitmanLongChain C, ⟨C, hC, by rw [kleitmanStepChains]; split_ifs <;> simp⟩, ?_⟩
          rw [← liftLast_projFin_of_mem hlast, htop, kleitmanLongChain]
          exact Finset.mem_insert_self _ _
        · have hCne_one : ¬ C.card ≤ 1 := fun hle ↦ htop (Finset.card_le_one.mp hle _ hpC _
            (biUnion_id_mem_of_isChain (ih.1 C hC).1 (ih.1 C hC).2.1))
          refine ⟨kleitmanShortChain C, ⟨C, hC, by simp [kleitmanStepChains, hCne_one]⟩, ?_⟩
          rw [← liftLast_projFin_of_mem hlast, kleitmanShortChain]
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨htop, hpC⟩)
      · refine ⟨kleitmanLongChain C, ⟨C, hC, by rw [kleitmanStepChains]; split_ifs <;> simp⟩, ?_⟩
        rw [← liftZero_projFin_of_notMem hlast, kleitmanLongChain]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpC)

private lemma existsUnique_mem_of_decomp {n : ℕ} {𝒞 : Finset (Finset (Finset (Fin n)))}
    (h𝒞 : IsBooleanSymmetricChainDecomp n 𝒞) (A : Finset (Fin n)) : ∃! C, C ∈ 𝒞 ∧ A ∈ C := by
  rcases Finset.mem_biUnion.mp (h𝒞.2.2.symm ▸ Finset.mem_univ A) with ⟨C, hC, hAC⟩
  exact ⟨C, ⟨hC, hAC⟩, fun D ⟨hD, hAD⟩ ↦
    by_contra fun hne ↦ Finset.disjoint_left.mp (h𝒞.2.1 hD hC hne) hAD hAC⟩

private lemma card_powersetCard_eq_card_chains_meeting {n : ℕ}
    {𝒞 : Finset (Finset (Finset (Fin n)))} (h𝒞 : IsBooleanSymmetricChainDecomp n 𝒞) (r : ℕ) :
    (Finset.powersetCard r (Finset.univ : Finset (Fin n))).card =
      (𝒞.filter fun C ↦ r ∈ C.image Finset.card).card := by
  classical
  refine Finset.card_bij (fun A _ ↦ Classical.choose (existsUnique_mem_of_decomp h𝒞 A)) ?_ ?_ ?_
  · intro A hA; have hs := (Classical.choose_spec (existsUnique_mem_of_decomp h𝒞 A)).1
    exact Finset.mem_filter.mpr
      ⟨hs.1, Finset.mem_image.mpr ⟨A, hs.2, (Finset.mem_powersetCard.mp hA).2⟩⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    have hs₁ := (Classical.choose_spec (existsUnique_mem_of_decomp h𝒞 A₁)).1
    have hs₂ := (Classical.choose_spec (existsUnique_mem_of_decomp h𝒞 A₂)).1
    exact isBooleanSymmetricChain_injOn_card (h𝒞.1 _ hs₁.1) hs₁.2 (heq ▸ hs₂.2)
      ((Finset.mem_powersetCard.mp hA₁).2.trans (Finset.mem_powersetCard.mp hA₂).2.symm)
  · intro C hC; obtain ⟨A, hAC, hAr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).2
    exact ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAr⟩,
      ((Classical.choose_spec (existsUnique_mem_of_decomp h𝒞 A)).2 C
        ⟨(Finset.mem_filter.mp hC).1, hAC⟩).symm⟩

/-- **Greene–Kleitman Symmetric Chain Decomposition Theorem**: `kleitmanParenDecomp n` is a
Boolean symmetric chain decomposition of `Finset (Fin n)` into `n.choose (n / 2)` chains. -/
theorem kleitman_boolean_symmetricChainDecomp (n : ℕ) :
    IsBooleanSymmetricChainDecomp n (kleitmanParenDecomp n) ∧
      (kleitmanParenDecomp n).card = n.choose (n / 2) := by
  have h𝒞 := isBooleanSymmetricChainDecomp_kleitmanParenDecomp n
  refine ⟨h𝒞, ?_⟩
  have hmid : kleitmanParenDecomp n =
      (kleitmanParenDecomp n).filter fun C ↦ n / 2 ∈ C.image Finset.card := by
    ext C; simp only [Finset.mem_filter]; refine ⟨fun hC ↦ ⟨hC, ?_⟩, And.left⟩
    rcases (h𝒞.1 C hC).2.2 with ⟨a, b, hab, hle, himg⟩; rw [himg, Finset.mem_Icc]; omega
  rw [hmid, ← card_powersetCard_eq_card_chains_meeting h𝒞 (n / 2),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! #### Parenthesis-pairing stack scan equivalence -/

private def parenStep {n : ℕ} (A : Finset (Fin n)) (st : List (Fin n) × List (Fin n)) (i : Fin n) :
    List (Fin n) × List (Fin n) :=
  if i ∈ A then match st.2 with | [] => (st.1 ++ [i], []) | _ :: rest => (st.1, rest)
  else (st.1, i :: st.2)

/-- Parenthesis-pairing stack scan of `A : Finset (Fin n)`: unmatched `')'` (`∈ A`) in `.1`,
unmatched `'('` (`∉ A`) in `.2` (top-first). -/
def parenUnpaired {n : ℕ} (A : Finset (Fin n)) : List (Fin n) × List (Fin n) :=
  (List.finRange n).foldl (parenStep A) ([], [])

/-- Definitional unfolding of `parenUnpaired`. -/
theorem parenUnpaired_def {n : ℕ} (A : Finset (Fin n)) :
    parenUnpaired A = (List.finRange n).foldl (fun st i ↦
      if i ∈ A then match st.2 with | [] => (st.1 ++ [i], []) | _ :: rest => (st.1, rest)
      else (st.1, i :: st.2)) ([], []) := by rfl

/-- Ordered list of unpaired coordinates of `A : Finset (Fin n)` (unmatched `')'` then `'('`). -/
def parenUnpairedList {n : ℕ} (A : Finset (Fin n)) : List (Fin n) :=
  let st := parenUnpaired A; st.1 ++ st.2.reverse

/-- Definitional unfolding of `parenUnpairedList`. -/
theorem parenUnpairedList_def {n : ℕ} (A : Finset (Fin n)) :
    parenUnpairedList A = (parenUnpaired A).1 ++ (parenUnpaired A).2.reverse := by rfl

/-- Symmetric chain of `A` determined directly by parenthesis pairing. -/
def parenChain {n : ℕ} (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  let U := parenUnpairedList A
  (Finset.range (U.length + 1)).image fun t ↦ (A \ U.toFinset) ∪ (U.take t).toFinset

/-- Definitional unfolding of `parenChain`. -/
theorem parenChain_def {n : ℕ} (A : Finset (Fin n)) :
    parenChain A = (Finset.range ((parenUnpairedList A).length + 1)).image fun t ↦
      (A \ (parenUnpairedList A).toFinset) ∪ ((parenUnpairedList A).take t).toFinset := by rfl

private lemma parenUnpaired_succ {n : ℕ} (A : Finset (Fin (n + 1))) :
    parenUnpaired A = parenStep A ((parenUnpaired (projFin A)).1.map Fin.castSucc,
      (parenUnpaired (projFin A)).2.map Fin.castSucc) (Fin.last n) := by
  rw [parenUnpaired, List.finRange_succ_last, List.foldl_append, List.foldl_cons,
    List.foldl_nil, List.foldl_map]
  congr 1
  have hfold : ∀ (l : List (Fin n)) (st : List (Fin n) × List (Fin n)),
      l.foldl (fun s i ↦ parenStep A s (Fin.castSucc i))
        (st.1.map Fin.castSucc, st.2.map Fin.castSucc) =
      let r := l.foldl (parenStep (projFin A)) st
      (r.1.map Fin.castSucc, r.2.map Fin.castSucc) := fun l ↦ by
    induction l with
    | nil => intro _; rfl
    | cons i tl ih =>
      intro st; simp only [List.foldl_cons]
      have hstep : parenStep A (st.1.map Fin.castSucc, st.2.map Fin.castSucc) (Fin.castSucc i) =
          let r := parenStep (projFin A) st i
          (r.1.map Fin.castSucc, r.2.map Fin.castSucc) := by
        simp only [parenStep, show Fin.castSucc i ∈ A ↔ i ∈ projFin A by simp [projFin]]
        split_ifs
        · cases st.2 <;> simp
        · simp
      rw [hstep]; exact ih _
  exact hfold (List.finRange n) ([], [])

private lemma nodup_append_singleton_castSucc {n : ℕ} {U : List (Fin n)} (hU : U.Nodup) :
    (U.map Fin.castSucc ++ [Fin.last n]).Nodup := by
  rw [List.nodup_append]
  refine ⟨hU.map (Fin.castSucc_injective n), List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  rw [List.mem_singleton.mp hy] at hxy; exact (Fin.castSucc_lt_last i).ne hxy

private lemma biUnion_id_eq_top_of_parenChain {n : ℕ} {A : Finset (Fin n)} {U : List (Fin n)}
    {C : Finset (Finset (Fin n))}
    (hC : C = (Finset.range (U.length + 1)).image fun t ↦ (A \ U.toFinset) ∪ (U.take t).toFinset) :
    C.biUnion id = (A \ U.toFinset) ∪ U.toFinset := by
  subst hC; ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, id_eq, Finset.mem_union,
    Finset.mem_sdiff, List.mem_toFinset]
  refine ⟨fun ⟨_, ⟨t, _, rfl⟩, hx⟩ ↦ ?_, fun hx ↦ ⟨_, ⟨U.length, Nat.lt_succ_self _, rfl⟩,
    by rwa [List.take_length, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]⟩⟩
  rw [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset] at hx
  exact hx.imp id fun hxt ↦ List.mem_of_mem_take (List.mem_toFinset.mp hxt)

private lemma parenChain_eq_kleitmanLongChain {n : ℕ} {A' : Finset (Fin n)} {U' : List (Fin n)}
    {C' : Finset (Finset (Fin n))}
    (hC' : C' = (Finset.range (U'.length + 1)).image
      fun t ↦ (A' \ U'.toFinset) ∪ (U'.take t).toFinset) :
    kleitmanLongChain C' =
      (Finset.range ((U'.map Fin.castSucc ++ [Fin.last n]).length + 1)).image fun t ↦
        liftZero (A' \ U'.toFinset) ∪ ((U'.map Fin.castSucc ++ [Fin.last n]).take t).toFinset := by
  have htop' := biUnion_id_eq_top_of_parenChain hC'
  have hlen : (U'.map Fin.castSucc ++ [Fin.last n]).length = U'.length + 1 := by simp
  have htop_eq : liftLast (C'.biUnion id) = liftZero (A' \ U'.toFinset) ∪
      ((U'.map Fin.castSucc ++ [Fin.last n]).take (U'.length + 1)).toFinset := by
    rw [List.take_of_length_le (by simp [hlen])]; ext y
    refine Fin.lastCases (by simp [liftLast]) (fun i ↦ ?_) y
    simp only [liftLast, liftZero, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
      (Fin.castSucc_lt_last i).ne, false_or, Finset.mem_union, Finset.mem_sdiff,
      List.mem_toFinset, List.mem_append, List.mem_map, List.mem_singleton, Fin.castSucc_inj,
      exists_eq_right, or_false, htop']
  have hstep_eq : ∀ t ≤ U'.length, liftZero ((A' \ U'.toFinset) ∪ (U'.take t).toFinset) =
      liftZero (A' \ U'.toFinset) ∪ ((U'.map Fin.castSucc ++ [Fin.last n]).take t).toFinset := by
    intro t ht; rw [List.take_append_of_le_length (by simp [ht]), ← List.map_take]; ext y
    refine Fin.lastCases ?_ (fun i ↦ ?_) y
    · simp only [last_notMem_liftZero, Finset.mem_union, false_or, false_iff, List.mem_toFinset,
        List.mem_map]; rintro ⟨j, _, hj⟩; exact (Fin.castSucc_lt_last j).ne hj
    · simp only [liftZero, Finset.mem_map, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset,
        Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, List.mem_map]
  rw [kleitmanLongChain]; ext S
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, hlen]
  constructor
  · rintro (rfl | ⟨A₀, hA₀, rfl⟩)
    · exact ⟨U'.length + 1, Nat.lt_succ_self _, htop_eq.symm⟩
    · simp only [hC', Finset.mem_image, Finset.mem_range] at hA₀
      rcases hA₀ with ⟨t, ht, rfl⟩
      exact ⟨t, Nat.lt_succ_of_lt ht, (hstep_eq t (Nat.lt_succ_iff.mp ht)).symm⟩
  · rintro ⟨t, ht, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · exact Or.inr ⟨_, hC'.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt),
        hstep_eq t (Nat.lt_succ_iff.mp hlt)⟩
    · exact Or.inl htop_eq.symm

private lemma parenChain_eq_kleitmanShortChain {n : ℕ} {A' : Finset (Fin n)}
    {V' : List (Fin n)} {j : Fin n} {C' : Finset (Finset (Fin n))}
    (hjV : j ∉ V') (hjA : j ∉ A')
    (hC' : C' = (Finset.range ((V' ++ [j]).length + 1)).image
      fun t ↦ (A' \ (V' ++ [j]).toFinset) ∪ ((V' ++ [j]).take t).toFinset) :
    kleitmanShortChain C' =
      (Finset.range ((V'.map Fin.castSucc).length + 1)).image fun t ↦
        liftLast (A' \ (V' ++ [j]).toFinset) ∪ ((V'.map Fin.castSucc).take t).toFinset := by
  have htop' := biUnion_id_eq_top_of_parenChain hC'
  have hlen : (V' ++ [j]).length = V'.length + 1 := by simp
  have hj_mem_top : j ∈ C'.biUnion id := by
    rw [htop', Finset.mem_union, List.mem_toFinset]; right; simp
  have hj_nmem_lt : ∀ t ≤ V'.length,
      j ∉ (A' \ (V' ++ [j]).toFinset) ∪ ((V' ++ [j]).take t).toFinset := fun t ht hmem ↦ by
    rw [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset] at hmem
    rcases hmem with ⟨hjA', _⟩ | hjt
    · exact hjA hjA'
    · rw [List.take_append_of_le_length ht] at hjt
      exact hjV (List.mem_of_mem_take (List.mem_toFinset.mp hjt))
  have hstep_eq : ∀ t ≤ V'.length,
      liftLast ((A' \ (V' ++ [j]).toFinset) ∪ ((V' ++ [j]).take t).toFinset) =
        liftLast (A' \ (V' ++ [j]).toFinset) ∪ ((V'.map Fin.castSucc).take t).toFinset := by
    intro t ht; rw [List.take_append_of_le_length ht, ← List.map_take]; ext y
    refine Fin.lastCases (by simp [liftLast]) (fun i ↦ ?_) y
    simp only [liftLast, liftZero, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
      (Fin.castSucc_lt_last i).ne, false_or, Finset.mem_union, Finset.mem_sdiff,
      List.mem_toFinset, List.mem_map, Fin.castSucc_inj, exists_eq_right]
  rw [kleitmanShortChain]; ext S
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_range, List.length_map]
  constructor
  · rintro ⟨A₀, ⟨hA₀_ne, hA₀_C⟩, rfl⟩
    simp only [hC', Finset.mem_image, Finset.mem_range] at hA₀_C
    rcases hA₀_C with ⟨t, ht, rfl⟩; rw [hlen] at ht
    have ht_le : t ≤ V'.length := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
      · exact Nat.lt_succ_iff.mp h
      · exfalso; apply hA₀_ne; rw [htop', ← hlen, List.take_length]
    exact ⟨t, Nat.lt_succ_of_le ht_le, (hstep_eq t ht_le).symm⟩
  · rintro ⟨t, ht, rfl⟩
    have ht_le : t ≤ V'.length := Nat.lt_succ_iff.mp ht
    refine ⟨(A' \ (V' ++ [j]).toFinset) ∪ ((V' ++ [j]).take t).toFinset,
      ⟨fun htop_eq ↦ hj_nmem_lt t ht_le (htop_eq ▸ hj_mem_top),
        hC'.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by rw [hlen]; omega))⟩,
      hstep_eq t ht_le⟩

private lemma biUnion_kleitmanLongChain {n : ℕ} (C' : Finset (Finset (Fin n))) :
    (kleitmanLongChain C').biUnion id = liftLast (C'.biUnion id) := by
  ext x; simp only [kleitmanLongChain, Finset.biUnion_insert, id_eq, Finset.mem_union]
  exact ⟨fun h ↦ h.elim id fun h' ↦ by
    rcases Finset.mem_biUnion.mp h' with ⟨_, hB, hxB⟩
    rcases Finset.mem_image.mp hB with ⟨B, hBC, rfl⟩
    exact liftZero_subset_liftLast (subset_biUnion_id hBC) hxB, Or.inl⟩

private lemma parenUnpaired_spec (n : ℕ) :
    ∀ A : Finset (Fin n),
      let st := parenUnpaired A
      let U := st.1 ++ st.2.reverse
      U.Nodup ∧ (∀ x ∈ st.1, x ∈ A) ∧ (∀ x ∈ st.2, x ∉ A) ∧
      (∀ C ∈ kleitmanParenDecomp n, A ∈ C →
        (C = (Finset.range (U.length + 1)).image
          fun t ↦ (A \ U.toFinset) ∪ (U.take t).toFinset) ∧
        (st.2 = [] ↔ A = C.biUnion id)) := by
  induction n with
  | zero =>
    intro A; have hA : A = ∅ := Subsingleton.elim A ∅; subst hA
    have hst : parenUnpaired (∅ : Finset (Fin 0)) = ([], []) := rfl
    simp only [hst, List.reverse_nil, List.append_nil, List.nodup_nil, List.not_mem_nil,
      false_implies, implies_true, true_and]
    intro C hC _; rw [kleitmanParenDecomp_zero, Finset.mem_singleton] at hC; subst hC; simp
  | succ n ih =>
    intro A; have ihA := ih (projFin A)
    set st' := parenUnpaired (projFin A); set U' := st'.1 ++ st'.2.reverse
    have hU'_nd : U'.Nodup := ihA.1
    have hc'_mem : ∀ x ∈ st'.1, x ∈ projFin A := ihA.2.1
    have ho'_nmem : ∀ x ∈ st'.2, x ∉ projFin A := ihA.2.2.1
    obtain ⟨C', ⟨hC'mem, hA'C'⟩, _⟩ :=
      existsUnique_mem_of_decomp (isBooleanSymmetricChainDecomp_kleitmanParenDecomp n) (projFin A)
    obtain ⟨hC'eq, hC'top⟩ := ihA.2.2.2 C' hC'mem hA'C'
    have hdecomp_succ := isBooleanSymmetricChainDecomp_kleitmanParenDecomp (n + 1)
    have hp_succ := parenUnpaired_succ A
    have hC_long : kleitmanLongChain C' ∈ kleitmanParenDecomp (n + 1) := by
      change kleitmanLongChain C' ∈ (kleitmanParenDecomp n).biUnion (kleitmanStepChains n)
      exact Finset.mem_biUnion.mpr ⟨C', hC'mem, by rw [kleitmanStepChains]; split_ifs <;> simp⟩
    have hlong_sdiff : ∀ (hU : (parenUnpaired A).1 ++ (parenUnpaired A).2.reverse =
        U'.map Fin.castSucc ++ [Fin.last n]),
        A \ ((parenUnpaired A).1 ++ (parenUnpaired A).2.reverse).toFinset =
          liftZero (projFin A \ U'.toFinset) := fun hU ↦ by
      rw [hU]; ext y; refine Fin.lastCases (by simp [last_notMem_liftZero]) (fun i ↦ ?_) y
      simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_map,
        List.mem_singleton, Fin.castSucc_inj, exists_eq_right, (Fin.castSucc_lt_last i).ne,
        or_false, liftZero, Finset.mem_map, Fin.castSuccEmb_apply]; simp [projFin]
    by_cases hlast : Fin.last n ∈ A
    · cases ho' : st'.2 with
      | nil =>
        have hst : parenUnpaired A = (st'.1.map Fin.castSucc ++ [Fin.last n], []) := by
          simp only [hp_succ, parenStep, hlast, ↓reduceIte,
            show (parenUnpaired (projFin A)).2 = [] from ho', List.map_nil]; rfl
        have hU : (parenUnpaired A).1 ++ (parenUnpaired A).2.reverse =
            U'.map Fin.castSucc ++ [Fin.last n] := by rw [hst]; simp [U', ho']
        have hA_eq : A = liftLast (C'.biUnion id) :=
          (hC'top.mp ho') ▸ (liftLast_projFin_of_mem hlast).symm
        have hA_in_long : A ∈ kleitmanLongChain C' := by
          rw [hA_eq, kleitmanLongChain]; exact Finset.mem_insert_self _ _
        refine ⟨hU ▸ nodup_append_singleton_castSucc hU'_nd, ?_, by rw [hst]; simp, ?_⟩
        · rw [hst]; intro x hx; rw [List.mem_append, List.mem_map, List.mem_singleton] at hx
          exact hx.elim (fun ⟨i, hi, hix⟩ ↦ hix ▸ (Finset.mem_filter.mp (hc'_mem i hi)).2)
            (fun heq ↦ heq ▸ hlast)
        · intro C hC hAC
          have hCeq : C = kleitmanLongChain C' := by
            obtain ⟨_, _, huniq⟩ := existsUnique_mem_of_decomp hdecomp_succ A
            exact (huniq C ⟨hC, hAC⟩).trans (huniq _ ⟨hC_long, hA_in_long⟩).symm
          subst hCeq
          exact ⟨by rw [hlong_sdiff hU, hU]; exact parenChain_eq_kleitmanLongChain hC'eq,
            by rw [hst, biUnion_kleitmanLongChain, hA_eq]; simp⟩
      | cons j rest =>
        have hst : parenUnpaired A = (st'.1.map Fin.castSucc, rest.map Fin.castSucc) := by
          simp only [hp_succ, parenStep, hlast, ↓reduceIte,
            show (parenUnpaired (projFin A)).2 = j :: rest from ho', List.map_cons]; rfl
        set V' := st'.1 ++ rest.reverse
        have hU'_split : U' = V' ++ [j] := by simp [U', V', ho', List.append_assoc]
        have hU : (parenUnpaired A).1 ++ (parenUnpaired A).2.reverse = V'.map Fin.castSucc := by
          rw [hst]; simp [V']
        have hV'_nd : V'.Nodup := (List.nodup_append.mp (hU'_split ▸ hU'_nd)).1
        have hj_nmem_V' : j ∉ V' := fun hj ↦
          (List.nodup_append.mp (hU'_split ▸ hU'_nd)).2.2 j hj j (List.mem_singleton_self j) rfl
        have hj_nmem_A' : j ∉ projFin A := ho'_nmem j (by rw [ho']; simp)
        have hA'_ne_top : projFin A ≠ C'.biUnion id := fun h ↦ by
          have hnil := hC'top.mpr h; rw [ho'] at hnil; exact List.cons_ne_nil j rest hnil
        have hC'_card_gt : ¬ C'.card ≤ 1 := fun hle ↦
          hA'_ne_top (Finset.card_le_one.mp hle _ hA'C' _
            (biUnion_id_mem_of_isChain
              ((isBooleanSymmetricChainDecomp_kleitmanParenDecomp n).1 C' hC'mem).1
              ((isBooleanSymmetricChainDecomp_kleitmanParenDecomp n).1 C' hC'mem).2.1))
        have hC_short : kleitmanShortChain C' ∈ kleitmanParenDecomp (n + 1) := by
          change kleitmanShortChain C' ∈ (kleitmanParenDecomp n).biUnion (kleitmanStepChains n)
          exact Finset.mem_biUnion.mpr ⟨C', hC'mem, by simp [kleitmanStepChains, hC'_card_gt]⟩
        have hA_eq : A = liftLast (projFin A) := (liftLast_projFin_of_mem hlast).symm
        have hA_in_short : A ∈ kleitmanShortChain C' := by
          rw [hA_eq, kleitmanShortChain]
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hA'_ne_top, hA'C'⟩)
        refine ⟨hU ▸ hV'_nd.map (Fin.castSucc_injective n), ?_, ?_, ?_⟩
        · rw [hst]; rintro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp (hc'_mem i hi)).2
        · rw [hst]; rintro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
          simpa [projFin] using ho'_nmem i (ho' ▸ List.mem_cons_of_mem j hi)
        · intro C hC hAC
          have hCeq : C = kleitmanShortChain C' := by
            obtain ⟨_, _, huniq⟩ := existsUnique_mem_of_decomp hdecomp_succ A
            exact (huniq C ⟨hC, hAC⟩).trans (huniq _ ⟨hC_short, hA_in_short⟩).symm
          subst hCeq
          have hA_sdiff : A \ (V'.map Fin.castSucc).toFinset =
              liftLast (projFin A \ U'.toFinset) := by
            ext y; refine Fin.lastCases (by simp [liftLast, hlast]) (fun i ↦ ?_) y
            simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_map, Fin.castSucc_inj,
              exists_eq_right, liftLast, liftZero, Finset.mem_insert, Finset.mem_map,
              Fin.castSuccEmb_apply, (Fin.castSucc_lt_last i).ne, false_or, hU'_split,
              List.mem_append, List.mem_singleton, not_or]
            exact ⟨fun ⟨hiA, hiV⟩ ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA⟩, hiV,
                fun hij ↦ hj_nmem_A' (hij ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA⟩)⟩,
              fun ⟨hi_proj, hiV, _⟩ ↦ ⟨(Finset.mem_filter.mp hi_proj).2, hiV⟩⟩
          have hC'eq_split : C' = (Finset.range ((V' ++ [j]).length + 1)).image
              fun t ↦ (projFin A \ (V' ++ [j]).toFinset) ∪ ((V' ++ [j]).take t).toFinset := by
            have hC'eq' : C' = (Finset.range (U'.length + 1)).image
                fun t ↦ (projFin A \ U'.toFinset) ∪ (U'.take t).toFinset := hC'eq
            rwa [hU'_split] at hC'eq'
          have hshort_eq : kleitmanShortChain C' =
              (Finset.range ((V'.map Fin.castSucc).length + 1)).image fun t ↦
                (A \ (V'.map Fin.castSucc).toFinset) ∪ ((V'.map Fin.castSucc).take t).toFinset := by
            rw [hA_sdiff, hU'_split]
            exact parenChain_eq_kleitmanShortChain hj_nmem_V' hj_nmem_A' hC'eq_split
          refine ⟨by rw [hU]; exact hshort_eq, ?_⟩
          rw [hst, biUnion_id_eq_top_of_parenChain hshort_eq]; simp only [List.map_eq_nil_iff]
          constructor
          · rintro rfl; ext x
            simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_map, V',
              List.reverse_nil, List.append_nil]
            refine ⟨fun hx ↦ by tauto, fun hx ↦ hx.elim And.left fun ⟨i, hi, hix⟩ ↦
              hix ▸ (Finset.mem_filter.mp (hc'_mem i hi)).2⟩
          · intro hset; by_contra hne
            obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil rest hne
            have hkin : Fin.castSucc k ∈
                (A \ (V'.map Fin.castSucc).toFinset) ∪ (V'.map Fin.castSucc).toFinset :=
              Finset.mem_union_right _ (List.mem_toFinset.mpr
                (List.mem_map_of_mem (by simp [V', hk])))
            rw [← hset] at hkin
            exact ho'_nmem k (ho' ▸ List.mem_cons_of_mem j hk)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkin⟩)
    · have hst : parenUnpaired A =
          (st'.1.map Fin.castSucc, Fin.last n :: st'.2.map Fin.castSucc) := by
        rw [hp_succ, parenStep, ite_eq_right_iff.mpr fun h ↦ absurd h hlast]
      have hU : (parenUnpaired A).1 ++ (parenUnpaired A).2.reverse =
          U'.map Fin.castSucc ++ [Fin.last n] := by rw [hst]; simp [U', List.append_assoc]
      have hA_eq : A = liftZero (projFin A) := (liftZero_projFin_of_notMem hlast).symm
      have hA_in_long : A ∈ kleitmanLongChain C' := by
        rw [hA_eq, kleitmanLongChain]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hA'C')
      refine ⟨hU ▸ nodup_append_singleton_castSucc hU'_nd, ?_, ?_, ?_⟩
      · rw [hst]; rintro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp (hc'_mem i hi)).2
      · rw [hst]; rintro x hx; rw [List.mem_cons, List.mem_map] at hx
        exact hx.elim (fun heq ↦ heq ▸ hlast)
          (fun ⟨i, hi, hix⟩ ↦ hix ▸ by simpa [projFin] using ho'_nmem i hi)
      · intro C hC hAC
        have hCeq : C = kleitmanLongChain C' := by
          obtain ⟨_, _, huniq⟩ := existsUnique_mem_of_decomp hdecomp_succ A
          exact (huniq C ⟨hC, hAC⟩).trans (huniq _ ⟨hC_long, hA_in_long⟩).symm
        subst hCeq
        refine ⟨by rw [hlong_sdiff hU, hU]; exact parenChain_eq_kleitmanLongChain hC'eq, ?_⟩
        rw [hst, biUnion_kleitmanLongChain, hA_eq]
        simp only [List.cons_ne_nil, false_iff]; exact liftZero_ne_liftLast _ _

/-- `kleitmanParenDecomp n` is the image of `Finset.univ` under `parenChain`. -/
theorem kleitmanParenDecomp_eq_image_parenChain (n : ℕ) :
    kleitmanParenDecomp n = (Finset.univ : Finset (Finset (Fin n))).image parenChain := by
  have h𝒞 := isBooleanSymmetricChainDecomp_kleitmanParenDecomp n
  ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hC ↦ ?_, ?_⟩
  · obtain ⟨A, hAC⟩ := (h𝒞.1 C hC).1
    exact ⟨A, ((parenUnpaired_spec n A).2.2.2 C hC hAC).1.symm⟩
  · rintro ⟨A, rfl⟩
    obtain ⟨C, ⟨hC, hAC⟩, _⟩ := existsUnique_mem_of_decomp h𝒞 A
    have hCeq : C = parenChain A := ((parenUnpaired_spec n A).2.2.2 C hC hAC).1
    exact hCeq ▸ hC

/-- For every `A`, the unique chain in `kleitmanParenDecomp n` containing `A` is `parenChain A`. -/
theorem mem_kleitmanParenDecomp_iff_eq_parenChain {n : ℕ} {A : Finset (Fin n)}
    {C : Finset (Finset (Fin n))} : C ∈ kleitmanParenDecomp n ∧ A ∈ C ↔ C = parenChain A := by
  have h𝒞 := isBooleanSymmetricChainDecomp_kleitmanParenDecomp n
  refine ⟨fun ⟨hC, hAC⟩ ↦ ((parenUnpaired_spec n A).2.2.2 C hC hAC).1, ?_⟩
  rintro rfl; obtain ⟨C, ⟨hC, hAC⟩, _⟩ := existsUnique_mem_of_decomp h𝒞 A
  have hCeq : C = parenChain A := ((parenUnpaired_spec n A).2.2.2 C hC hAC).1
  exact ⟨hCeq ▸ hC, hCeq ▸ hAC⟩

/-- Every `k`-chain-free family `F` has size at most `∑ C ∈ kleitmanParenDecomp n, min C.card k`. -/
theorem chainFree_card_le_sum_min_kleitmanParenDecomp {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ S ⊆ F, IsChain (· ⊆ ·) (S : Set (Finset (Fin n))) → S.card ≤ k) :
    F.card ≤ ∑ C ∈ kleitmanParenDecomp n, min C.card k := by
  have h𝒞 := isBooleanSymmetricChainDecomp_kleitmanParenDecomp n
  have hpart : F = (kleitmanParenDecomp n).biUnion fun C ↦ F ∩ C := by
    ext A; simp only [Finset.mem_biUnion, Finset.mem_inter]
    refine ⟨fun hA ↦ ?_, fun ⟨_, _, hA, _⟩ ↦ hA⟩
    obtain ⟨C, ⟨hC, hAC⟩, _⟩ := existsUnique_mem_of_decomp h𝒞 A; exact ⟨C, hC, hA, hAC⟩
  have hdisj : (kleitmanParenDecomp n : Set (Finset (Finset (Fin n)))).PairwiseDisjoint
      fun C ↦ F ∩ C := fun C₁ hC₁ C₂ hC₂ hne ↦
    (h𝒞.2.1 hC₁ hC₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_le_sum fun C hC ↦ le_min (Finset.card_le_card Finset.inter_subset_right)
    (hF (F ∩ C) Finset.inter_subset_left
      ((h𝒞.1 C hC).2.1.mono (Finset.coe_subset.mpr Finset.inter_subset_right)))

/-- **Erdős's `k`-Sperner theorem**: any family `F` on `Finset (Fin n)` with no chain of size
`k + 1` has cardinality at most the sum of the `k` middle binomial coefficients (`k ≤ n + 1`). -/
theorem erdos_kSperner_card_le {n k : ℕ} (hk : k ≤ n + 1) {F : Finset (Finset (Fin n))}
    (hF : ∀ S ⊆ F, IsChain (· ⊆ ·) (S : Set (Finset (Fin n))) → S.card ≤ k) :
    F.card ≤ ∑ r ∈ Finset.Ico ((n + 1 - k) / 2) ((n + 1 - k) / 2 + k), n.choose r := by
  have h𝒞 := isBooleanSymmetricChainDecomp_kleitmanParenDecomp n
  set L := (n + 1 - k) / 2; set R := Finset.Ico L (L + k)
  have hmin_eq : ∀ C ∈ kleitmanParenDecomp n,
      min C.card k = (C.filter fun A ↦ A.card ∈ R).card := by
    intro C hC; have hCsym := h𝒞.1 C hC; rcases hCsym.2.2 with ⟨a, b, hab, hle, himg⟩
    have hinj := isBooleanSymmetricChain_injOn_card hCsym
    have hCcard : C.card = b - a + 1 := by
      rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Icc]; omega
    have hfilt : (C.filter fun A ↦ A.card ∈ R).card = (Finset.Icc a b ∩ R).card := by
      rw [← Finset.card_image_of_injOn
        (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset (fun A ↦ A.card ∈ R) C)))]
      congr 1; ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter, ← himg]
      exact ⟨fun ⟨A, ⟨hAC, hAr⟩, hEq⟩ ↦ ⟨⟨A, hAC, hEq⟩, hEq ▸ hAr⟩,
        fun ⟨⟨A, hAC, hEq⟩, hAr⟩ ↦ ⟨A, ⟨hAC, hEq.symm ▸ hAr⟩, hEq⟩⟩
    rw [hfilt, hCcard]
    by_cases haL : a ≤ L
    · have hinter : Finset.Icc a b ∩ R = R := Finset.inter_eq_right.mpr fun r hr ↦ by
        simp only [R, Finset.mem_Ico] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hinter, Nat.card_Ico]; omega
    · have hinter : Finset.Icc a b ∩ R = Finset.Icc a b := Finset.inter_eq_left.mpr fun r hr ↦ by
        simp only [Finset.mem_Icc] at hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [hinter, Nat.card_Icc]; omega
  have hpd : (kleitmanParenDecomp n : Set (Finset (Finset (Fin n)))).PairwiseDisjoint
      fun C ↦ C.filter fun A ↦ A.card ∈ R := fun C₁ hC₁ C₂ hC₂ hne ↦
    (h𝒞.2.1 hC₁ hC₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  calc F.card ≤ ∑ C ∈ kleitmanParenDecomp n, min C.card k :=
        chainFree_card_le_sum_min_kleitmanParenDecomp hF
    _ = ∑ C ∈ kleitmanParenDecomp n, (C.filter fun A ↦ A.card ∈ R).card :=
        Finset.sum_congr rfl hmin_eq
    _ = ((kleitmanParenDecomp n).biUnion fun C ↦ C.filter fun A ↦ A.card ∈ R).card :=
        (Finset.card_biUnion hpd).symm
    _ = (R.biUnion fun r ↦ Finset.powersetCard r (Finset.univ : Finset (Fin n))).card := by
        congr 1; ext A
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        refine ⟨fun ⟨_, _, _, hAr⟩ ↦ ⟨A.card, hAr, rfl⟩, fun ⟨r, hr, hEq⟩ ↦ ?_⟩
        obtain ⟨C, ⟨hC, hAC⟩, _⟩ := existsUnique_mem_of_decomp h𝒞 A; exact ⟨C, hC, hAC, hEq ▸ hr⟩
    _ = ∑ r ∈ R, n.choose r := by
        rw [Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun A h₁ h₂ ↦
          hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_littlewoodOfford_halfOpen_le {n k : ℕ} (hk : k ≤ n + 1)
    {v : Fin n → ℝ} (hv : ∀ i, 1 ≤ |v i|) (t : Fin k → ℝ) :
    (Finset.univ.filter fun A : Finset (Fin n) ↦
      ∃ j : Fin k, t j < ∑ i ∈ A, v i ∧ ∑ i ∈ A, v i ≤ t j + 1).card ≤
      ∑ r ∈ Finset.Ico ((n + 1 - k) / 2) ((n + 1 - k) / 2 + k), n.choose r := by
  classical
  let φ : Finset (Fin n) → Finset (Fin n) := fun A ↦
    Finset.univ.filter fun i ↦ if 0 ≤ v i then i ∈ A else i ∉ A
  have hφ_inv : Function.Involutive φ := fun A ↦ by
    ext i; simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp
  have hsum : ∀ A : Finset (Fin n),
      ∑ i ∈ A, v i = (∑ i ∈ Finset.univ.filter (fun i ↦ v i < 0), v i) +
        ∑ i ∈ φ A, |v i| := fun A ↦ by
    have hA : ∑ i ∈ A, v i = ∑ i : Fin n, if i ∈ A then v i else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext i; simp
    have hφA : ∑ i ∈ φ A, |v i| = ∑ i : Fin n, if i ∈ φ A then |v i| else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext i; simp
    rw [hA, hφA, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hvi : 0 ≤ v i
    · simp [not_lt.mpr hvi, show i ∈ φ A ↔ i ∈ A by simp [φ, hvi], abs_of_nonneg hvi]
    · have hlt : v i < 0 := lt_of_not_ge hvi
      by_cases hi : i ∈ A <;>
        simp [hlt, show i ∈ φ A ↔ i ∉ A by simp [φ, hvi], hi, abs_of_neg hlt]
  let F := Finset.univ.filter fun A : Finset (Fin n) ↦
    ∃ j : Fin k, t j < ∑ i ∈ A, v i ∧ ∑ i ∈ A, v i ≤ t j + 1
  rw [← Finset.card_image_of_injective F hφ_inv.injective]
  refine erdos_kSperner_card_le hk fun S hS hchain ↦ ?_
  by_contra hgt; push Not at hgt
  have hpick : ∀ B ∈ S, ∃ j : Fin k,
      t j < ∑ i ∈ φ B, v i ∧ ∑ i ∈ φ B, v i ≤ t j + 1 := fun B hB ↦ by
    rcases Finset.mem_image.mp (hS hB) with ⟨A, hAF, rfl⟩
    rw [hφ_inv A]; exact (Finset.mem_filter.mp hAF).2
  let g : S → Fin k := fun ⟨B, hB⟩ ↦ Classical.choose (hpick B hB)
  obtain ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩, hne_sub, hgeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt g (by simp [Fintype.card_coe, hgt])
  have hne : B₁ ≠ B₂ := fun h ↦ hne_sub (Subtype.ext h)
  have hdiff_ge : ∀ ⦃X Y : Finset (Fin n)⦄, X ⊂ Y →
      1 ≤ ∑ i ∈ φ Y, v i - ∑ i ∈ φ X, v i := fun X Y hXY ↦ by
    rw [hsum (φ Y), hsum (φ X), hφ_inv X, hφ_inv Y]
    have hsub_sum : ∑ i ∈ Y, |v i| - ∑ i ∈ X, |v i| = ∑ i ∈ Y \ X, |v i| :=
      sub_eq_of_eq_add (Finset.sum_sdiff hXY.subset).symm
    have h1 : (1 : ℝ) ≤ ((Y \ X).card : ℝ) := by
      exact_mod_cast (Finset.sdiff_nonempty.mpr hXY.not_subset).card_pos
    have h2 : ((Y \ X).card : ℝ) ≤ ∑ i ∈ Y \ X, |v i| := by
      simpa using Finset.sum_le_sum fun i _ ↦ hv i
    linarith
  have hj₁ := Classical.choose_spec (hpick B₁ hB₁); have hj₂ := Classical.choose_spec (hpick B₂ hB₂)
  change Classical.choose (hpick B₁ hB₁) = Classical.choose (hpick B₂ hB₂) at hgeq
  rw [← hgeq] at hj₂
  rcases hchain hB₁ hB₂ hne with hsub | hsub
  · linarith [hdiff_ge (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)]
  · linarith [hdiff_ge (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)]

/-- **Littlewood–Offord `k`-unit-interval union bound**: for `|v i| ≥ 1` and `k ≤ n + 1` open unit
intervals `(t j, t j + 1)`, at most the sum of the `k` middle binomial coefficients of subsets have
subset sum in `⋃ j, (t j, t j + 1)`. -/
theorem littlewoodOfford_k_unitIntervals_card_le {n k : ℕ} (hk : k ≤ n + 1)
    {v : Fin n → ℝ} (hv : ∀ i, 1 ≤ |v i|) (t : Fin k → ℝ) :
    (Finset.univ.filter fun A : Finset (Fin n) ↦
      ∃ j : Fin k, t j < ∑ i ∈ A, v i ∧ ∑ i ∈ A, v i < t j + 1).card ≤
      ∑ r ∈ Finset.Ico ((n + 1 - k) / 2) ((n + 1 - k) / 2 + k), n.choose r :=
  (Finset.card_le_card fun _ hA ↦ by
    rcases (Finset.mem_filter.mp hA).2 with ⟨j, h₁, h₂⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h₁, h₂.le⟩).trans
      (card_littlewoodOfford_halfOpen_le hk hv t)

/-- **Littlewood–Offord `k`-interval bound**: for `|v i| ≥ 1` and `k ≤ n + 1`, at most
`∑ r ∈ Ico ((n + 1 - k) / 2) ((n + 1 - k) / 2 + k), n.choose r` subsets have sum in `(t, t + k)`. -/
theorem littlewoodOfford_k_card_le {n k : ℕ} (hk : k ≤ n + 1)
    {v : Fin n → ℝ} (hv : ∀ i, 1 ≤ |v i|) (t : ℝ) :
    (Finset.univ.filter fun A : Finset (Fin n) ↦
      t < ∑ i ∈ A, v i ∧ ∑ i ∈ A, v i < t + k).card ≤
      ∑ r ∈ Finset.Ico ((n + 1 - k) / 2) ((n + 1 - k) / 2 + k), n.choose r := by
  have hcov : ∀ (m : ℕ) (x : ℝ), t < x → x ≤ t + m →
      ∃ j : Fin m, t + (j : ℝ) < x ∧ x ≤ t + (j : ℝ) + 1 := fun m ↦ by
    induction m with
    | zero => intro x h1 h2; simp at h2; linarith
    | succ m ih =>
      intro x h1 h2; by_cases hx : x ≤ t + m
      · obtain ⟨j, hj₁, hj₂⟩ := ih x h1 hx; exact ⟨j.castSucc, hj₁, hj₂⟩
      · exact ⟨Fin.last m, by simpa using not_le.mp hx, by push_cast at h2 ⊢; linarith⟩
  refine (Finset.card_le_card fun A hA ↦ ?_).trans
    (card_littlewoodOfford_halfOpen_le hk hv fun j : Fin k ↦ t + (j : ℝ))
  rcases (Finset.mem_filter.mp hA).2 with ⟨hlo, hhi⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov k _ hlo hhi.le⟩

/-- **Erdős–Littlewood–Offord theorem**: for `|v i| ≥ 1`, any open unit interval `(t, t + 1)`
contains at most `n.choose (n / 2)` subset sums `∑ i ∈ A, v i`. -/
theorem littlewoodOfford_card_le_centralBinom {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 1 ≤ |v i|)
    (t : ℝ) :
    (Finset.univ.filter fun A : Finset (Fin n) ↦
      t < ∑ i ∈ A, v i ∧ ∑ i ∈ A, v i < t + 1).card ≤ n.choose (n / 2) := by
  simpa using littlewoodOfford_k_card_le (k := 1) (by omega) hv t

end SymmetricChainDecomp

/-! ### Section 4: Katona's cycle proof of the Erdős–Ko–Rado theorem -/

section KatonaErdosKoRado

/-- Cyclic arc of length `k` starting at `i : Fin n` along the cyclic order `σ`. -/
def cyclicArc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (k : ℕ) : Finset (Fin n) :=
  (Finset.range k).image fun j ↦ σ ⟨(i.val + j) % n, Nat.mod_lt _ (Fin.pos i)⟩

/-- Definitional unfolding of `cyclicArc`. -/
theorem cyclicArc_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (k : ℕ) :
    cyclicArc σ i k =
      (Finset.range k).image fun j ↦ σ ⟨(i.val + j) % n, Nat.mod_lt _ (Fin.pos i)⟩ := by rfl

private lemma mod_lt_sub_cancel {n a b : ℕ} (ha : a < n) (hb : b < n) :
    ((a + b) % n + n - a) % n = b := by
  by_cases h : a + b < n
  · rw [Nat.mod_eq_of_lt h, show a + b + n - a = b + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · have hm : (a + b) % n = a + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm, show a + b - n + n - a = b by omega, Nat.mod_eq_of_lt hb]

private lemma mod_add_sub_cancel {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + (b + n - a) % n) % n = b := by
  by_cases h : b + n - a < n
  · rw [Nat.mod_eq_of_lt h, show a + (b + n - a) = b + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · have hm : (b + n - a) % n = b + n - a - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm, show a + (b + n - a - n) = b by omega, Nat.mod_eq_of_lt hb]

private def cyclicShiftPerm {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n) where
  toFun j := ⟨(i.val + j.val) % n, Nat.mod_lt _ (Fin.pos i)⟩
  invFun j := ⟨(j.val + n - i.val) % n, Nat.mod_lt _ (Fin.pos i)⟩
  left_inv j := Fin.ext (mod_lt_sub_cancel i.isLt j.isLt)
  right_inv j := Fin.ext (mod_add_sub_cancel i.isLt j.isLt)

private lemma cyclicArc_eq_permPrefixChain {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    {k : ℕ} (hk : k ≤ n) : cyclicArc σ i k = permPrefixChain ((cyclicShiftPerm i).trans σ) k := by
  ext x; simp only [cyclicArc, permPrefixChain, Finset.mem_image, Finset.mem_range,
    Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, lt_of_lt_of_le hj hk⟩, hj, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨j.val, hj, hx⟩⟩

/-- Every cyclic arc of length `k ≤ n` has cardinality `k`. -/
theorem card_cyclicArc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) {k : ℕ} (hk : k ≤ n) :
    (cyclicArc σ i k).card = k := by
  rw [cyclicArc_eq_permPrefixChain σ i hk, card_permPrefixChain _ hk]

/-- Exact cyclic-arc fiber count: `k! * (n - k)!` permutations have `cyclicArc σ i k = A`. -/
theorem card_filter_cyclicArc_eq {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ cyclicArc σ i A.card = A).card =
      A.card.factorial * (n - A.card).factorial := by
  have hle : A.card ≤ n := by simpa [Fintype.card_fin] using A.card_le_univ
  rw [← card_filter_permPrefixChain_eq A]
  refine Finset.card_bij (fun σ _ ↦ (cyclicShiftPerm i).trans σ) ?_ ?_ ?_
  · intro σ hσ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (cyclicArc_eq_permPrefixChain σ i hle).symm.trans (Finset.mem_filter.mp hσ).2⟩
  · intro σ₁ _ σ₂ _ h
    exact Equiv.ext fun x ↦ by simpa using Equiv.congr_fun h ((cyclicShiftPerm i).symm x)
  · intro τ hτ
    have htr : (cyclicShiftPerm i).trans ((cyclicShiftPerm i).symm.trans τ) = τ :=
      Equiv.ext fun x ↦ by simp
    refine ⟨(cyclicShiftPerm i).symm.trans τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htr⟩
    rw [cyclicArc_eq_permPrefixChain _ i hle, htr]; exact (Finset.mem_filter.mp hτ).2

/-- **Katona's Cycle Lemma**: along any cyclic ordering `σ`, an intersecting family `F` contains
at most `k` cyclic arcs of length `k` whenever `2 * k ≤ n`. -/
theorem katona_cycle_intersecting_le {n k : ℕ} (h2k : 2 * k ≤ n)
    {F : Finset (Finset (Fin n))} (hF : (F : Set (Finset (Fin n))).Intersecting)
    (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun i : Fin n ↦ cyclicArc σ i k ∈ F).card ≤ k := by
  set I := Finset.univ.filter fun i : Fin n ↦ cyclicArc σ i k ∈ F
  rcases I.eq_empty_or_nonempty with hI | ⟨i₀, hi₀⟩
  · simp [hI]
  have hn : 0 < n := Fin.pos i₀
  have hdisj_arc : ∀ {p q : Fin n}, let d := (q.val + n - p.val) % n
      k ≤ d → d ≤ n - k → Disjoint (cyclicArc σ p k) (cyclicArc σ q k) := by
    intro p q d hlo hhi; rw [Finset.disjoint_left]; intro x hxp hxq
    rcases Finset.mem_image.mp hxp with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hxq with ⟨b, hb, hEq⟩
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb; have hp := p.isLt
    have hmod : (p.val + a) % n = (q.val + b) % n := congrArg Fin.val (σ.injective hEq.symm)
    have hEq2 : (p.val + a) % n = (p.val + (d + b)) % n := by
      rw [hmod, ← mod_add_sub_cancel p.isLt q.isLt, Nat.add_mod, Nat.mod_mod,
        ← Nat.add_mod, Nat.add_assoc]
    have hEq3 : a % n = (d + b) % n := by
      have hd1 : ((p.val + a) + (n - p.val)) % n = ((p.val + (d + b)) + (n - p.val)) % n := by
        rw [Nat.add_mod, hEq2, ← Nat.add_mod]
      rwa [show p.val + a + (n - p.val) = a + n by omega,
        show p.val + (d + b) + (n - p.val) = d + b + n by omega,
        Nat.add_mod_right, Nat.add_mod_right] at hd1
    rw [Nat.mod_eq_of_lt (by omega : a < n)] at hEq3
    by_cases hdb : d + b < n
    · rw [Nat.mod_eq_of_lt hdb] at hEq3; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : d + b - n < n)] at hEq3
      omega
  have hmem_range : ∀ i ∈ I.erase i₀, let d := (i.val + n - i₀.val) % n
      (1 ≤ d ∧ d < k) ∨ (n - k < d ∧ d < n) := fun i hi ↦ by
    have hne := (Finset.mem_erase.mp hi).1
    have hiF := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
    have hi₀F := (Finset.mem_filter.mp hi₀).2
    set d := (i.val + n - i₀.val) % n; have hd_lt := Nat.mod_lt (i.val + n - i₀.val) hn
    have hd_ne0 : d ≠ 0 := fun h0 ↦ hne <| Fin.ext <| by
      simpa [d, h0, Nat.mod_eq_of_lt i₀.isLt] using (mod_add_sub_cancel i₀.isLt i.isLt).symm
    by_contra hnot; exact hF hi₀F hiF (hdisj_arc (by omega) (by omega))
  let t : Fin n → ℕ := fun i ↦
    let d := (i.val + n - i₀.val) % n; if d < k then d else d - (n - k)
  have hcard_erase : (I.erase i₀).card ≤ (Finset.Ico 1 k).card := by
    refine Finset.card_le_card_of_injOn t (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ hEq ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_Ico]
      rcases hmem_range i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [t, h2, h1]
      · simp only [t, show ¬ (i.val + n - i₀.val) % n < k by omega, ↓reduceIte]; omega
    · set d₁ := (i₁.val + n - i₀.val) % n; set d₂ := (i₂.val + n - i₀.val) % n
      have heq_of_d : d₁ = d₂ → i₁ = i₂ := fun hd ↦ Fin.ext <| by
        have h1 : (i₀.val + d₁) % n = i₁.val := mod_add_sub_cancel i₀.isLt i₁.isLt
        rw [← h1, hd]; exact mod_add_sub_cancel i₀.isLt i₂.isLt
      have hbad : ∀ {a b : Fin n}, a ∈ I.erase i₀ → b ∈ I.erase i₀ →
          (a.val + n - i₀.val) % n < k → ¬ (b.val + n - i₀.val) % n < k →
          (a.val + n - i₀.val) % n = (b.val + n - i₀.val) % n - (n - k) → False :=
        fun {a b} ha hb ha_lt hb_ge hteq ↦ by
          have haF := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
          have hbF := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
          set da := (a.val + n - i₀.val) % n; set db := (b.val + n - i₀.val) % n
          have hda_r := hmem_range a ha; have hdb_r := hmem_range b hb
          have h3 : (a.val + (n - k)) % n = b.val := by
            rw [← mod_add_sub_cancel i₀.isLt a.isLt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              Nat.add_assoc, show da + (n - k) = db by omega, mod_add_sub_cancel i₀.isLt b.isLt]
          have hba : (b.val + n - a.val) % n = n - k := by
            rw [← h3]; exact mod_lt_sub_cancel a.isLt (by omega)
          exact hF haF hbF (hdisj_arc (by omega) (by omega))
      rcases hmem_range i₁ hi₁ with ⟨_, h1lt⟩ | ⟨h1gt, _⟩ <;>
        rcases hmem_range i₂ hi₂ with ⟨_, h2lt⟩ | ⟨h2gt, _⟩
      · exact heq_of_d (by simpa [t, d₁, d₂, h1lt, h2lt] using hEq)
      · exact False.elim (hbad hi₁ hi₂ h1lt (by omega)
          (by simpa [t, d₁, d₂, h1lt, show ¬ d₂ < k by omega] using hEq))
      · exact False.elim (hbad hi₂ hi₁ h2lt (by omega)
          (by simpa [t, d₁, d₂, h2lt, show ¬ d₁ < k by omega] using hEq.symm))
      · exact heq_of_d (by
          have h' : d₁ - (n - k) = d₂ - (n - k) := by
            simpa [t, d₁, d₂, show ¬ d₁ < k by omega, show ¬ d₂ < k by omega] using hEq
          omega)
  have hk_pos : 1 ≤ k := by
    by_cases hk0 : k = 0
    · have hmem0 : (∅ : Finset (Fin n)) ∈ F := by
        have h := (Finset.mem_filter.mp hi₀).2
        rwa [hk0, cyclicArc_def, Finset.range_zero, Finset.image_empty] at h
      exact False.elim (hF hmem0 hmem0 (Finset.disjoint_empty_left ∅))
    · omega
  rw [Nat.card_Ico] at hcard_erase; have hIcard := Finset.card_erase_add_one hi₀; omega

/-- **Erdős–Ko–Rado theorem** via Katona's cycle method: every intersecting `k`-uniform family `F`
on `Finset (Fin n)` with `1 ≤ k` and `2 * k ≤ n` satisfies `F.card ≤ (n - 1).choose (k - 1)`. -/
theorem katona_erdosKoRado_card_le {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    {F : Finset (Finset (Fin n))} (hF : (F : Set (Finset (Fin n))).Intersecting)
    (hunif : ∀ A ∈ F, A.card = k) : F.card ≤ (n - 1).choose (k - 1) := by
  have hdouble : F.card * (n * (k.factorial * (n - k).factorial)) ≤ n.factorial * k := by
    calc F.card * (n * (k.factorial * (n - k).factorial))
        = ∑ _A ∈ F, ∑ _i : Fin n, k.factorial * (n - k).factorial := by
          simp [Finset.sum_const, smul_eq_mul]
      _ = ∑ A ∈ F, ∑ i : Fin n,
            (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ cyclicArc σ i k = A).card :=
          Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [← hunif A hA, card_filter_cyclicArc_eq A i]
      _ = ∑ A ∈ F, ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
            if cyclicArc σ i k = A then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ A ∈ F, ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
            if cyclicArc σ i k = A then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ A ∈ F, ∑ i : Fin n,
            if cyclicArc σ i k = A then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
            ∑ A ∈ F, if cyclicArc σ i k = A then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n),
            (Finset.univ.filter fun i : Fin n ↦ cyclicArc σ i k ∈ F).card :=
          Finset.sum_congr rfl fun σ _ ↦ by
            rw [Finset.card_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), k :=
          Finset.sum_le_sum fun σ _ ↦ katona_cycle_intersecting_le h2k hF σ
      _ = n.factorial * k := by simp [Fintype.card_perm]
  have hfact_n : n.factorial = n * (n - 1).factorial := by
    cases n with | zero => omega | succ m => exact Nat.factorial_succ m
  have hfact_k : k.factorial = k * (k - 1).factorial := by
    cases k with | zero => omega | succ m => exact Nat.factorial_succ m
  have hchoose : (n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial =
      (n - 1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 1 by omega)
    rwa [show n - 1 - (k - 1) = n - k by omega] at this
  have hpos : 0 < n * k * ((k - 1).factorial * (n - k).factorial) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have h1 : F.card * (n * k * ((k - 1).factorial * (n - k).factorial)) =
      F.card * (n * (k.factorial * (n - k).factorial)) := by rw [hfact_k]; ring
  have h2 : (n - 1).choose (k - 1) * (n * k * ((k - 1).factorial * (n - k).factorial)) =
      n.factorial * k := by rw [hfact_n, ← hchoose]; ring
  linarith

/-- The star family of `k`-subsets of `Fin n` containing a fixed center `x : Fin n`. -/
def starFamily {n : ℕ} (x : Fin n) (k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.powersetCard k Finset.univ).filter fun A ↦ x ∈ A

/-- Definitional unfolding of `starFamily`. -/
theorem starFamily_def {n : ℕ} (x : Fin n) (k : ℕ) :
    starFamily x k = (Finset.powersetCard k Finset.univ).filter fun A ↦ x ∈ A := by rfl

/-- Every `starFamily x k` is intersecting. -/
theorem isIntersecting_starFamily {n : ℕ} (x : Fin n) (k : ℕ) :
    ((starFamily x k : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Intersecting :=
  fun _ hA _ hB hdisj ↦ Finset.disjoint_left.mp hdisj
    (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2

/-- Exact cardinality of `starFamily x k` for `1 ≤ k`: `(n - 1).choose (k - 1)`. -/
theorem card_starFamily {n : ℕ} (x : Fin n) {k : ℕ} (hk : 1 ≤ k) :
    (starFamily x k).card = (n - 1).choose (k - 1) := by
  have hbij : (starFamily x k).card =
      (Finset.powersetCard (k - 1) (Finset.univ.erase x)).card := by
    refine Finset.card_bij (fun A _ ↦ A.erase x) ?_ ?_ ?_
    · intro A hA; rcases Finset.mem_filter.mp hA with ⟨hAp, hxA⟩
      rw [Finset.mem_powersetCard] at hAp ⊢
      exact ⟨Finset.erase_subset_erase x (Finset.subset_univ A),
        by rw [Finset.card_erase_of_mem hxA, hAp.2]⟩
    · intro A hA B hB hEq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hA).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hB).2, hEq]
    · intro B hB; rw [Finset.mem_powersetCard] at hB
      have hxB : x ∉ B := fun hx ↦ (Finset.mem_erase.mp (hB.1 hx)).1 rfl
      refine ⟨insert x B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hxB, hB.2]; omega⟩,
        Finset.mem_insert_self _ _⟩, Finset.erase_insert hxB⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, Fintype.card_fin]

end KatonaErdosKoRado

/-! ### Section 5: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witness on `Fin 3`. -/
theorem witness_sperner_and_kleitman_finThree :
    let mid := Finset.powersetCard 1 (Finset.univ : Finset (Fin 3))
    IsAntichain (· ⊆ ·) (mid : Set (Finset (Fin 3))) ∧ mid.card = 3 ∧
      IsBooleanSymmetricChainDecomp 3 (kleitmanParenDecomp 3) ∧
      (kleitmanParenDecomp 3).card = 3 := by
  have hs := sperner_middleLayer_attainment 3
  have hk := kleitman_boolean_symmetricChainDecomp 3
  exact ⟨hs.1, by simp, hk.1, by simpa using hk.2⟩

/-- Sharpness witness for Erdős–Ko–Rado on `Fin 5` with `k = 2`. -/
theorem witness_erdosKoRado_finFive :
    let F := starFamily (0 : Fin 5) 2
    (F : Set (Finset (Fin 5))).Intersecting ∧ (∀ A ∈ F, A.card = 2) ∧ F.card = 4 := by
  refine ⟨isIntersecting_starFamily 0 2, fun A hA ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2, ?_⟩
  rw [card_starFamily (0 : Fin 5) (k := 2) (by omega)]; decide

/-- Sharpness witness for Sperner equality on `Fin 4`. -/
theorem witness_sperner_even_finFour (F : Finset (Finset (Fin 4)))
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 4)))) (hcard : F.card = 6) :
    F = Finset.powersetCard 2 Finset.univ :=
  (sperner_antichain_card_eq_iff_of_even hF ⟨2, rfl⟩).mp (by rw [hcard]; decide)

end Witnesses

end Optimization.LovaszSpernerOrnstein
