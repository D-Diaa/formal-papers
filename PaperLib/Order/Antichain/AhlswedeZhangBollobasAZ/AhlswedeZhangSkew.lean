/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SetFamily.AhlswedeZhang
public import Mathlib.Combinatorics.SetFamily.Intersecting

import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import PaperLib.Combinatorics.SetFamily.SkewTwoFamilies

/-!
# Ahlswede–Zhang Identity, Skew Set-Pair Comparisons, and Erdős–Ko–Rado Examples

This module develops the Ahlswede–Zhang nonempty truncated-infimum identity and its refinement of
the Lubell–Yamamoto–Meshalkin (LYM) inequality, cross-library symmetric-vs-ordered skew set-pair
comparisons building on Frankl–Kalai and Tuza, and sharpness and regime-failure examples for the
Erdős–Ko–Rado theorem under standard Lean axioms.

## Main definitions

* `PaperLib.Order.azNonemptyInfSum`: nonempty truncated-infimum Ahlswede–Zhang sum on finite set
  families.
* `PaperLib.Order.azRemainderSum`: Ahlswede–Zhang remainder sum over nonempty subsets outside `𝒜`.

## Main results

* `PaperLib.Order.azNonemptyInfSum_eq_infSum`: coincidence of `azNonemptyInfSum` with
  `AhlswedeZhang.infSum`.
* `PaperLib.Order.lym_sum_add_azRemainderSum_eq_azNonemptyInfSum`,
  `PaperLib.Order.ahlswedeZhang_exactIdentity_lymRefinement`: exact Ahlswede–Zhang decomposition
  and nonnegative-remainder refinement of the LYM inequality.
* `PaperLib.Order.sperner_antichain_bound_of_az`: Sperner's antichain bound deduced from the
  Ahlswede–Zhang identity.
* `PaperLib.Order.tuza_symmetricSkew_ordered_comparison`,
  `PaperLib.Order.tuza_symmetricSkew_vs_orderedSkew_twoBound`: comparison between Tuza's symmetric
  skew condition and Frankl–Kalai's ordered skew bound, including the `(2, 2)` separation
  `6 < 25`.
* `PaperLib.Order.azRemainderSum_pair_finThree`,
  `PaperLib.Order.exists_symmetricSkew_not_orderedSkew_finThree`,
  `PaperLib.Order.exists_erdosKoRado_sharp_and_regime_failure`: concrete finite sharpness and
  separation examples on `Fin 3`, `Fin 4`, and `Fin 5`.

## References

* R. Ahlswede and Z. Zhang, *An identity in combinatorial extremal theory*, Adv. Math. 80 (1990),
  137–151, doi:10.1016/0001-8708(90)90023-G.
* B. Bollobás, *On generalized graphs*, Acta Math. Acad. Sci. Hungar. 16 (1965), 447–452,
  doi:10.1007/BF01904851.
* B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors and Combinatorial
  Probability*, Cambridge University Press, 1986.
* K. Engel, *Sperner Theory*, Cambridge University Press, 1997,
  doi:10.1017/CBO9780511574719.
* P. Erdős, C. Ko, and R. Rado, *Intersection theorems for systems of finite sets*, Quart. J. Math.
  Oxford Ser. (2) 12 (1961), 313–320, doi:10.1093/qmath/12.1.313.
* P. Frankl, *An extremal problem for two families of sets*, European J. Combin. 3 (1982),
  125–127, doi:10.1016/S0195-6698(82)80025-5.
* D. Lubell, *A short proof of Sperner's lemma*, J. Combin. Theory 1 (1966), 299,
  doi:10.1016/S0021-9800(66)80035-2.
* E. Sperner, *Ein Satz über Untermengen einer endlichen Menge*, Math. Z. 27 (1928), 544–548,
  doi:10.1007/BF01171114.
* Z. Tuza, *Critical hypergraphs and intersecting set-pair systems*, J. Combin. Theory Ser. B 39
  (1985), 134–145, doi:10.1016/0095-8956(85)90043-7.

## Tags

Ahlswede–Zhang identity, LYM inequality, Sperner's theorem, skew set-pair system,
Erdős–Ko–Rado theorem
-/

public section

namespace PaperLib.Order

open scoped Finset

/-! ### Section 1: Ahlswede–Zhang Identity and LYM Refinement -/

section AhlswedeZhangRefinement

/-- Weighted sum of `#(Finset.truncatedInf 𝒜 s) / (#s * (Fintype.card α).choose #s)` over
all nonempty finite subsets `s` of `α`. -/
def azNonemptyInfSum {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) : ℚ :=
  ∑ s ∈ Finset.univ.filter Finset.Nonempty,
    (#(Finset.truncatedInf 𝒜 s) : ℚ) / (#s * (Fintype.card α).choose #s)

/-- Definitional function equality for `azNonemptyInfSum`. -/
theorem azNonemptyInfSum_def {α : Type*} [Fintype α] [DecidableEq α] :
    (azNonemptyInfSum (α := α)) = fun 𝒜 ↦
      ∑ s ∈ Finset.univ.filter Finset.Nonempty,
        (#(Finset.truncatedInf 𝒜 s) : ℚ) / (#s * (Fintype.card α).choose #s) := by
  rfl

/-- Application unfolding for `azNonemptyInfSum`. -/
@[grind =]
theorem azNonemptyInfSum_apply {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) :
    azNonemptyInfSum 𝒜 =
      ∑ s ∈ Finset.univ.filter Finset.Nonempty,
        (#(Finset.truncatedInf 𝒜 s) : ℚ) / (#s * (Fintype.card α).choose #s) := by
  rfl

/-- The nonempty Ahlswede–Zhang sum vanishes on the empty family. -/
@[simp, grind =]
theorem azNonemptyInfSum_empty {α : Type*} [Fintype α] [DecidableEq α] :
    azNonemptyInfSum (∅ : Finset (Finset α)) = 0 := by
  simp [azNonemptyInfSum_apply]

/-- Ahlswede–Zhang remainder sum over nonempty subsets outside `𝒜`. -/
def azRemainderSum {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) : ℚ :=
  ∑ s ∈ Finset.univ.filter Finset.Nonempty \ 𝒜,
    (#(Finset.truncatedInf 𝒜 s) : ℚ) / (#s * (Fintype.card α).choose #s)

/-- Definitional function equality for `azRemainderSum`. -/
theorem azRemainderSum_def {α : Type*} [Fintype α] [DecidableEq α] :
    (azRemainderSum (α := α)) = fun 𝒜 ↦
      ∑ s ∈ Finset.univ.filter Finset.Nonempty \ 𝒜,
        (#(Finset.truncatedInf 𝒜 s) : ℚ) / (#s * (Fintype.card α).choose #s) := by
  rfl

/-- Application unfolding for `azRemainderSum`. -/
@[grind =]
theorem azRemainderSum_apply {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) :
    azRemainderSum 𝒜 =
      ∑ s ∈ Finset.univ.filter Finset.Nonempty \ 𝒜,
        (#(Finset.truncatedInf 𝒜 s) : ℚ) / (#s * (Fintype.card α).choose #s) := by
  rfl

/-- The Ahlswede–Zhang remainder vanishes on the empty family. -/
@[simp, grind =]
theorem azRemainderSum_empty {α : Type*} [Fintype α] [DecidableEq α] :
    azRemainderSum (∅ : Finset (Finset α)) = 0 := by
  simp [azRemainderSum_apply]

/-- The nonempty Ahlswede–Zhang sum equals `AhlswedeZhang.infSum 𝒜` unconditionally. -/
theorem azNonemptyInfSum_eq_infSum {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) :
    azNonemptyInfSum 𝒜 = AhlswedeZhang.infSum 𝒜 := by
  rw [azNonemptyInfSum_apply, AhlswedeZhang.infSum]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
  have hs0 : s = ∅ := by
    rw [Finset.mem_filter, not_and_or] at hs
    rcases hs with h | h
    · exact absurd (Finset.mem_univ s) h
    · rwa [Finset.not_nonempty_iff_eq_empty] at h
  subst hs0
  simp

/-- Every term in `azNonemptyInfSum 𝒜` is nonnegative, so `0 ≤ azNonemptyInfSum 𝒜`. -/
theorem azNonemptyInfSum_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) :
    0 ≤ azNonemptyInfSum 𝒜 := by
  rw [azNonemptyInfSum_apply]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Every term in `azRemainderSum 𝒜` is nonnegative, so `0 ≤ azRemainderSum 𝒜`. -/
theorem azRemainderSum_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) :
    0 ≤ azRemainderSum 𝒜 := by
  rw [azRemainderSum_apply]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For an antichain `𝒜` not containing `∅`, the LYM sum plus `azRemainderSum 𝒜` equals
`azNonemptyInfSum 𝒜`. -/
theorem lym_sum_add_azRemainderSum_eq_azNonemptyInfSum
    {α : Type*} [Fintype α] [DecidableEq α] {𝒜 : Finset (Finset α)}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) (h𝒜₀ : ∅ ∉ 𝒜) :
    (∑ s ∈ 𝒜, ((Fintype.card α).choose #s : ℚ)⁻¹) + azRemainderSum 𝒜 =
      azNonemptyInfSum 𝒜 := by
  have hsub : 𝒜 ⊆ Finset.univ.filter Finset.Nonempty := fun s hs ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ s, Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem hs h𝒜₀)⟩
  have hsplit : ∑ s ∈ 𝒜,
      (#(Finset.truncatedInf 𝒜 s) : ℚ) / (#s * (Fintype.card α).choose #s) +
      azRemainderSum 𝒜 = azNonemptyInfSum 𝒜 := by
    rw [azRemainderSum_apply, azNonemptyInfSum_apply, add_comm, Finset.sum_sdiff hsub]
  rw [← hsplit]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.truncatedInf_of_isAntichain h𝒜 hs, div_mul_cancel_left₀]
  have hs_pos : 0 < #s :=
    (Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem hs h𝒜₀)).card_pos
  positivity

/-- **Ahlswede–Zhang Exact Identity and LYM Refinement**: for any nonempty family `𝒜` on a
nonempty finite type `α` with `∅ ∉ 𝒜`, both `AhlswedeZhang.infSum 𝒜 = 1` and
`azNonemptyInfSum 𝒜 = 1`; whenever `𝒜` is an antichain, its LYM sum plus `azRemainderSum 𝒜`
equals `1`, with `0 ≤ azRemainderSum 𝒜` and LYM sum `≤ 1`. -/
theorem ahlswedeZhang_exactIdentity_lymRefinement
    {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {𝒜 : Finset (Finset α)} (h𝒜₁ : 𝒜.Nonempty) (h𝒜₀ : ∅ ∉ 𝒜) :
    AhlswedeZhang.infSum 𝒜 = 1 ∧
      azNonemptyInfSum 𝒜 = 1 ∧
      (IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)) →
        (∑ s ∈ 𝒜, ((Fintype.card α).choose #s : ℚ)⁻¹) + azRemainderSum 𝒜 = 1 ∧
        0 ≤ azRemainderSum 𝒜 ∧
        ∑ s ∈ 𝒜, ((Fintype.card α).choose #s : ℚ)⁻¹ ≤ 1) := by
  have hinf : AhlswedeZhang.infSum 𝒜 = 1 := AhlswedeZhang.infSum_eq_one h𝒜₁ h𝒜₀
  have haz : azNonemptyInfSum 𝒜 = 1 := (azNonemptyInfSum_eq_infSum 𝒜).trans hinf
  refine ⟨hinf, haz, fun h𝒜 ↦ ?_⟩
  have hsum : (∑ s ∈ 𝒜, ((Fintype.card α).choose #s : ℚ)⁻¹) + azRemainderSum 𝒜 = 1 :=
    (lym_sum_add_azRemainderSum_eq_azNonemptyInfSum h𝒜 h𝒜₀).trans haz
  have hrem : 0 ≤ azRemainderSum 𝒜 := azRemainderSum_nonneg 𝒜
  exact ⟨hsum, hrem, by linarith⟩

/-- **Sperner's Antichain Bound from Ahlswede–Zhang**: every antichain `𝒜` of subsets of a
finite type `α` satisfies `#𝒜 ≤ (Fintype.card α).choose (Fintype.card α / 2)`. -/
theorem sperner_antichain_bound_of_az
    {α : Type*} [Fintype α] {𝒜 : Finset (Finset α)}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) :
    #𝒜 ≤ (Fintype.card α).choose (Fintype.card α / 2) := by
  classical
  by_cases h𝒜e : 𝒜.Nonempty
  · by_cases h𝒜₀ : ∅ ∈ 𝒜
    · have hsub : 𝒜 ⊆ {∅} := fun s hs ↦ by
        rw [Finset.mem_singleton]
        by_contra hs0
        exact h𝒜 h𝒜₀ hs (Ne.symm hs0) (Finset.empty_subset s)
      calc #𝒜 ≤ #({∅} : Finset (Finset α)) := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton ∅
        _ ≤ (Fintype.card α).choose (Fintype.card α / 2) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos (Nat.div_le_self _ 2)).ne'
    · have hne_alpha : Nonempty α := by
        obtain ⟨s, hs⟩ := h𝒜e
        have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem hs h𝒜₀)
        exact ⟨hsne.choose⟩
      have hlym : ∑ s ∈ 𝒜, ((Fintype.card α).choose #s : ℚ)⁻¹ ≤ 1 :=
        ((ahlswedeZhang_exactIdentity_lymRefinement h𝒜e h𝒜₀).2.2 h𝒜).2.2
      have hmid_pos : (0 : ℚ) < ((Fintype.card α).choose (Fintype.card α / 2) : ℚ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self _ 2))
      have hcard_le : (#𝒜 : ℚ) * ((Fintype.card α).choose (Fintype.card α / 2) : ℚ)⁻¹ ≤ 1 := by
        calc (#𝒜 : ℚ) * ((Fintype.card α).choose (Fintype.card α / 2) : ℚ)⁻¹
            = ∑ _s ∈ 𝒜, ((Fintype.card α).choose (Fintype.card α / 2) : ℚ)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ s ∈ 𝒜, ((Fintype.card α).choose #s : ℚ)⁻¹ := by
              refine Finset.sum_le_sum fun s _ ↦ inv_anti₀ ?_ ?_
              · exact Nat.cast_pos.mpr (Nat.choose_pos s.card_le_univ)
              · exact Nat.cast_le.mpr (Nat.choose_le_middle #s (Fintype.card α))
          _ ≤ 1 := hlym
      have hq : (#𝒜 : ℚ) ≤ ((Fintype.card α).choose (Fintype.card α / 2) : ℚ) := by
        have hm := mul_le_mul_of_nonneg_right hcard_le hmid_pos.le
        rwa [mul_assoc, inv_mul_cancel₀ hmid_pos.ne', mul_one, one_mul] at hm
      exact_mod_cast hq
  · rw [Finset.not_nonempty_iff_eq_empty.mp h𝒜e, Finset.card_empty]
    exact Nat.zero_le _

/-- Concrete `Fin 3` example for the Ahlswede–Zhang remainder: the antichain
`𝒜 = {{0, 1}, {0, 2}}` has LYM sum `2/3`, truncated infimum `{0}` at `Finset.univ`,
and remainder sum `1/3`, restoring exact total `1`. -/
theorem azRemainderSum_pair_finThree :
    Nontrivial (Fin 3) ∧
      let 𝒜 : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
      𝒜.Nonempty ∧
      ∅ ∉ 𝒜 ∧
      IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin 3))) ∧
      (∑ s ∈ 𝒜, ((Fintype.card (Fin 3)).choose #s : ℚ)⁻¹) = (2 : ℚ) / 3 ∧
      Finset.truncatedInf 𝒜 Finset.univ = {0} ∧
      azRemainderSum 𝒜 = (1 : ℚ) / 3 ∧
      azNonemptyInfSum 𝒜 = 1 := by
  dsimp only
  let 𝒜 : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
  have hne : 𝒜.Nonempty := ⟨{0, 1}, by simp [𝒜]⟩
  have h0 : ∅ ∉ 𝒜 := by decide
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin 3))) := by
    intro s hs t ht hne' hsub
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> revert hne' hsub <;> decide
  have hlym : (∑ s ∈ 𝒜, ((Fintype.card (Fin 3)).choose #s : ℚ)⁻¹) = (2 : ℚ) / 3 := by
    have hdisj : ({0, 1} : Finset (Fin 3)) ≠ {0, 2} := by decide
    have hsum : ∑ s ∈ 𝒜, ((Fintype.card (Fin 3)).choose #s : ℚ)⁻¹ =
        ((Fintype.card (Fin 3)).choose #({0, 1} : Finset (Fin 3)) : ℚ)⁻¹ +
          ((Fintype.card (Fin 3)).choose #({0, 2} : Finset (Fin 3)) : ℚ)⁻¹ := by
      simp only [𝒜]
      exact Finset.sum_pair hdisj
    rw [hsum, Fintype.card_fin]
    have h1 : #({0, 1} : Finset (Fin 3)) = 2 := by decide
    have h2 : #({0, 2} : Finset (Fin 3)) = 2 := by decide
    rw [h1, h2]
    norm_num
  have hup : (Finset.univ : Finset (Fin 3)) ∈ upperClosure (𝒜 : Set (Finset (Fin 3))) :=
    ⟨{0, 1}, by simp [𝒜], Finset.subset_univ _⟩
  have hinf : Finset.truncatedInf 𝒜 Finset.univ = {0} := by
    rw [Finset.truncatedInf_of_mem hup]
    refine Finset.Subset.antisymm ?_ ?_
    · have h01 : ({b ∈ 𝒜 | b ⊆ Finset.univ}.inf' _ id) ⊆ {0, 1} :=
        Finset.inf'_le id (by simp [𝒜])
      have h02 : ({b ∈ 𝒜 | b ⊆ Finset.univ}.inf' _ id) ⊆ {0, 2} :=
        Finset.inf'_le id (by simp [𝒜])
      have hsub0 : ∀ x : Fin 3,
          x ∈ ({0, 1} : Finset (Fin 3)) → x ∈ ({0, 2} : Finset (Fin 3)) →
          x ∈ ({0} : Finset (Fin 3)) := by decide
      exact fun x hx ↦ hsub0 x (h01 hx) (h02 hx)
    · refine Finset.le_inf' _ _ fun b hb ↦ ?_
      rw [Finset.mem_filter] at hb
      have hbA := hb.1
      simp only [𝒜, Finset.mem_insert, Finset.mem_singleton] at hbA
      rcases hbA with rfl | rfl <;> decide
  have hrem_az :
      (∑ s ∈ 𝒜, ((Fintype.card (Fin 3)).choose #s : ℚ)⁻¹) + azRemainderSum 𝒜 = 1 ∧
      azNonemptyInfSum 𝒜 = 1 := by
    have h := ahlswedeZhang_exactIdentity_lymRefinement hne h0
    exact ⟨(h.2.2 hanti).1, h.2.1⟩
  refine ⟨inferInstance, hne, h0, hanti, hlym, hinf, ?_, hrem_az.2⟩
  linarith [hrem_az.1, hlym]

end AhlswedeZhangRefinement

/-! ### Section 2: Symmetric vs. Ordered Skew Set-Pair Comparisons -/

section SkewComparisons

private lemma prod_sub_eq_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ∃ α : Fin (s.card + 1) → ℚ, ∀ x : ℚ,
      ∏ j ∈ s, (x - f j) = ∑ r : Fin (s.card + 1), α r * x ^ (r : ℕ) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨fun _ ↦ 1, fun _ ↦ by rw [Finset.card_empty, Fin.sum_univ_one]; simp⟩
  | @insert a s ha ih =>
    obtain ⟨α, hα⟩ := ih
    rw [Finset.card_insert_of_notMem ha]
    refine ⟨fun r ↦ Fin.cons (α := fun _ ↦ ℚ) 0 α r -
        f a * Fin.snoc (α := fun _ ↦ ℚ) α 0 r, fun x ↦ ?_⟩
    rw [Finset.prod_insert ha, hα x]
    have h1 : ∑ r : Fin (s.card + 2), Fin.cons (α := fun _ ↦ ℚ) 0 α r * x ^ (r : ℕ) =
        x * ∑ r : Fin (s.card + 1), α r * x ^ (r : ℕ) := by
      rw [Fin.sum_univ_succ]
      simp [pow_succ', Finset.mul_sum, mul_left_comm]
    have h2 : ∑ r : Fin (s.card + 2),
          (f a * Fin.snoc (α := fun _ ↦ ℚ) α 0 r) * x ^ (r : ℕ) =
        f a * ∑ r : Fin (s.card + 1), α r * x ^ (r : ℕ) := by
      rw [Fin.sum_univ_castSucc]
      simp [Finset.mul_sum, mul_assoc]
    calc (x - f a) * ∑ r : Fin (s.card + 1), α r * x ^ (r : ℕ)
        = x * (∑ r : Fin (s.card + 1), α r * x ^ (r : ℕ)) -
            f a * (∑ r : Fin (s.card + 1), α r * x ^ (r : ℕ)) := sub_mul _ _ _
      _ = ∑ r : Fin (s.card + 2), Fin.cons (α := fun _ ↦ ℚ) 0 α r * x ^ (r : ℕ) -
            ∑ r : Fin (s.card + 2),
              (f a * Fin.snoc (α := fun _ ↦ ℚ) α 0 r) * x ^ (r : ℕ) := by rw [h1, h2]
      _ = ∑ r : Fin (s.card + 2),
            (Fin.cons (α := fun _ ↦ ℚ) 0 α r -
              f a * Fin.snoc (α := fun _ ↦ ℚ) α 0 r) * x ^ (r : ℕ) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [sub_mul]

private lemma linearIndependent_pow_of_injective
    {d : ℕ} {f : Fin d → ℚ} (hf : Function.Injective f) :
    LinearIndependent ℚ (fun i (r : Fin d) ↦ (f i) ^ (r : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hk_card : (Finset.univ.erase k).card + 1 = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have hk_pos : 0 < d := Fin.pos k
    omega
  obtain ⟨α, hα⟩ := prod_sub_eq_sum_coeff (Finset.univ.erase k) f
  let α' : Fin d → ℚ := α ∘ finCongr hk_card.symm
  have hα' : ∀ x : ℚ,
      ∏ j ∈ Finset.univ.erase k, (x - f j) = ∑ r : Fin d, α' r * x ^ (r : ℕ) := by
    intro x
    rw [hα x, ← Equiv.sum_comp (finCongr hk_card.symm) fun r ↦ α r * x ^ (r : ℕ)]
    rfl
  have hsum0 : ∑ r : Fin d, α' r * ∑ i : Fin d, c i * (f i) ^ (r : ℕ) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      have hr := congrFun hc r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
      rw [hr, mul_zero]
  have hswap : ∑ i : Fin d, c i * ∑ r : Fin d, α' r * (f i) ^ (r : ℕ) = 0 := by
    rw [← hsum0]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hprod_sum : ∑ i : Fin d, c i * ∏ j ∈ Finset.univ.erase k, (f i - f j) = 0 := by
    simpa only [← hα'] using hswap
  rw [Finset.sum_eq_single k] at hprod_sum
  · have hne : ∏ j ∈ Finset.univ.erase k, (f k - f j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr (hf.ne (Finset.ne_of_mem_erase hj).symm)
    exact (mul_eq_zero.mp hprod_sum).resolve_right hne
  · intro i _ hik
    have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
    rw [Finset.prod_eq_zero hi_mem (sub_self (f i)), mul_zero]
  · intro hk_not
    exact absurd (Finset.mem_univ k) hk_not

private lemma iotaMulti_finFun_ne_zero_of_linearIndependent
    {d : ℕ} {v : Fin d → (Fin d → ℚ)} (hv : LinearIndependent ℚ v) :
    exteriorPower.ιMulti ℚ d v ≠ 0 := by
  classical
  let e : Module.Basis (Fin d) ℚ (Fin d → ℚ) :=
    Module.Basis.mk hv (hv.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let s₀ : Set.powersetCard (Fin d) d :=
    Set.powersetCard.ofFinEmbEquiv (RelEmbedding.refl (· ≤ ·))
  have hcoe : (e.exteriorPower d) s₀ = exteriorPower.ιMulti ℚ d v := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    congr 1
    ext i
    simp [s₀, e]
  rw [← hcoe]
  exact (e.exteriorPower d).ne_zero s₀

private lemma exterior_linearIndependent_of_upperTriangular
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {a m : ℕ}
    {u : Fin m → ⋀[F]^a V} {v : Fin m → ExteriorAlgebra F V}
    (hdiag : ∀ i, (u i : ExteriorAlgebra F V) * v i ≠ 0)
    (hlt : ∀ i j, i < j → (u i : ExteriorAlgebra F V) * v j = 0) :
    LinearIndependent F u := by
  classical
  have hli_ext : LinearIndependent F (fun i ↦ (u i : ExteriorAlgebra F V)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! hne
    let supp : Finset (Fin m) := Finset.univ.filter fun i ↦ c i ≠ 0
    have hsupp : supp.Nonempty := by
      rcases hne with ⟨i₀, hi₀⟩
      exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩
    let k : Fin m := supp.max' hsupp
    have hck : c k ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem supp hsupp)).2
    have hmul : (∑ i : Fin m, c i • (u i : ExteriorAlgebra F V)) * v k = 0 := by rw [hc, zero_mul]
    rw [Finset.sum_mul, Finset.sum_eq_single k] at hmul
    · rw [Algebra.smul_mul_assoc] at hmul
      exact (smul_eq_zero.1 hmul).elim hck (hdiag k)
    · intro i _ hik
      rw [Algebra.smul_mul_assoc]
      rcases lt_or_gt_of_ne hik with hlt_ik | hgt_ik
      · rw [hlt i k hlt_ik, smul_zero]
      · have hci : c i = 0 := by
          by_contra hci
          have hi_le : i ≤ k :=
            Finset.le_max' supp i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hci⟩)
          exact hgt_ik.not_ge hi_le
        rw [hci, zero_smul]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  exact hli_ext.of_comp (⋀[F]^a V).subtype

private lemma pad_orderedSkew_card_eq_of_le
    {α : Type*} {m a b : ℕ} {A B : Fin m → Finset α}
    (hdisj : ∀ i, Disjoint (A i) (B i))
    (hskew : ∀ ⦃i j : Fin m⦄, i < j → ¬ Disjoint (A i) (B j))
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) ≤ b) :
    ∃ A' B' : Fin m → Finset (α ⊕ (Fin m × Bool × ℕ)),
      (∀ i, Disjoint (A' i) (B' i)) ∧
        (∀ ⦃i j : Fin m⦄, i < j → ¬ Disjoint (A' i) (B' j)) ∧
        (∀ i, #(A' i) = a) ∧ (∀ i, #(B' i) = b) := by
  classical
  let padEmb (i : Fin m) (flag : Bool) : ℕ ↪ α ⊕ (Fin m × Bool × ℕ) :=
    ⟨fun t ↦ Sum.inr (i, flag, t), fun t₁ t₂ ht ↦ by cases Sum.inr.inj ht; rfl⟩
  let padA (i : Fin m) := (Finset.range (a - #(A i))).map (padEmb i false)
  let padB (i : Fin m) := (Finset.range (b - #(B i))).map (padEmb i true)
  let A' (i : Fin m) : Finset (α ⊕ (Fin m × Bool × ℕ)) := (A i).map Function.Embedding.inl ∪ padA i
  let B' (i : Fin m) : Finset (α ⊕ (Fin m × Bool × ℕ)) := (B i).map Function.Embedding.inl ∪ padB i
  have hinl_pad (i : Fin m) (S : Finset α) (flag : Bool) (n : ℕ) :
      Disjoint (S.map Function.Embedding.inl) ((Finset.range n).map (padEmb i flag)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.1 hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.1 hx2 with ⟨_, _, hc⟩
    exact Sum.inl_ne_inr hc.symm
  have hpad_disj (i : Fin m) : Disjoint (padA i) (padB i) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.1 hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.1 hx2 with ⟨_, _, hc⟩
    exact Bool.false_ne_true (congrArg (fun p : Fin m × Bool × ℕ ↦ p.2.1) (Sum.inr.inj hc)).symm
  refine ⟨A', B', fun i ↦ ?_, fun i j hij hAB' ↦ hskew hij ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨?_, hinl_pad _ _ _ _⟩,
      Finset.disjoint_union_right.2 ⟨(hinl_pad _ _ _ _).symm, hpad_disj i⟩⟩
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_map.1 hxA with ⟨y, hyA, rfl⟩
    rcases Finset.mem_map.1 hxB with ⟨z, hzB, hzy⟩
    exact Finset.disjoint_left.1 (hdisj i) hyA (Sum.inl.inj hzy ▸ hzB)
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    exact Finset.disjoint_left.1 hAB'
      (Finset.mem_union_left _ (Finset.mem_map_of_mem _ hxA))
      (Finset.mem_union_left _ (Finset.mem_map_of_mem _ hxB))
  · rw [Finset.card_union_of_disjoint (hinl_pad i (A i) false (a - #(A i))),
      Finset.card_map, Finset.card_map, Finset.card_range]
    have := hA i
    omega
  · rw [Finset.card_union_of_disjoint (hinl_pad i (B i) true (b - #(B i))),
      Finset.card_map, Finset.card_map, Finset.card_range]
    have := hB i
    omega

private lemma card_le_choose_add_of_isOrderedSkew_aux
    {α : Type*} {m a b : ℕ} {A B : Fin m → Finset α}
    (hdisj : ∀ i, Disjoint (A i) (B i))
    (hskew : ∀ ⦃i j : Fin m⦄, i < j → ¬ Disjoint (A i) (B j))
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) ≤ b) :
    m ≤ (a + b).choose a := by
  classical
  -- Step 1: Pad the family to uniform sizes `(a, b)` and embed elements on a rational moment curve.
  obtain ⟨A', B', hdisj', hskew', hA', hB'⟩ := pad_orderedSkew_card_eq_of_le hdisj hskew hA hB
  let β := α ⊕ (Fin m × Bool × ℕ)
  let S : Finset β := Finset.univ.biUnion fun i ↦ A' i ∪ B' i
  let eS := S.equivFin
  let t : β → ℚ := fun x ↦ if hx : x ∈ S then (eS ⟨x, hx⟩ : ℚ) else 0
  have ht_inj : ∀ ⦃x y : β⦄, x ∈ S → y ∈ S → t x = t y → x = y := by
    intro x y hx hy hxy
    simp only [t, hx, hy, ↓reduceDIte] at hxy
    have hnat : (eS ⟨x, hx⟩ : ℕ) = (eS ⟨y, hy⟩ : ℕ) := Nat.cast_injective hxy
    exact congrArg Subtype.val (eS.injective (Fin.ext hnat))
  let w : β → Fin (a + b) → ℚ := fun x r ↦ (t x) ^ (r : ℕ)
  let eA : ∀ i, Fin a ≃ ↥(A' i) := fun i ↦ (Fintype.equivFinOfCardEq (by simp [hA' i])).symm
  let eB : ∀ i, Fin b ≃ ↥(B' i) := fun i ↦ (Fintype.equivFinOfCardEq (by simp [hB' i])).symm
  let pA : Fin m → Fin a → β := fun i k ↦ (eA i k).1
  let pB : Fin m → Fin b → β := fun i k ↦ (eB i k).1
  let u : Fin m → ⋀[ℚ]^a (Fin (a + b) → ℚ) := fun i ↦ exteriorPower.ιMulti ℚ a (fun k ↦ w (pA i k))
  let v : Fin m → ExteriorAlgebra ℚ (Fin (a + b) → ℚ) :=
    fun i ↦ ExteriorAlgebra.ιMulti ℚ b (fun k ↦ w (pB i k))
  have hmul_eq : ∀ i j,
      (u i : ExteriorAlgebra ℚ (Fin (a + b) → ℚ)) * v j =
        (exteriorPower.ιMulti ℚ (a + b)
          (Fin.append (fun k ↦ w (pA i k)) (fun k ↦ w (pB j k))) :
          ExteriorAlgebra ℚ (Fin (a + b) → ℚ)) := by
    intro i j
    rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_mul_ιMulti]
  -- Step 2: Establish upper-triangularity in the exterior algebra to prove linear independence.
  have hli : LinearIndependent ℚ u := by
    refine exterior_linearIndependent_of_upperTriangular (v := v) (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · rw [hmul_eq, Ne, ZeroMemClass.coe_eq_zero]
      have happend : Fin.append (fun k ↦ w (pA i k)) (fun k ↦ w (pB i k)) =
          fun k ↦ w (Fin.append (pA i) (pB i) k) := by
        ext k r
        refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k <;> simp
      rw [happend]
      have hmemS : ∀ k : Fin (a + b), Fin.append (pA i) (pB i) k ∈ S := by
        intro k
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
        refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
        · simp [pA]
        · simp [pB]
      have hq_inj : Function.Injective (fun k ↦ t (Fin.append (pA i) (pB i) k)) := by
        intro k₁ k₂ hkk
        have hxy : Fin.append (pA i) (pB i) k₁ = Fin.append (pA i) (pB i) k₂ :=
          ht_inj (hmemS k₁) (hmemS k₂) hkk
        refine Fin.addCases (fun r₁ ↦ Fin.addCases (fun r₂ h ↦ ?_) (fun r₂ h ↦ ?_) k₂)
          (fun r₁ ↦ Fin.addCases (fun r₂ h ↦ ?_) (fun r₂ h ↦ ?_) k₂) k₁ hxy
        · simp only [Fin.append_left, pA] at h
          exact congrArg (Fin.castAdd b) ((eA i).injective (Subtype.ext h))
        · simp only [Fin.append_left, Fin.append_right, pA, pB] at h
          exact False.elim (Finset.disjoint_left.1 (hdisj' i) (eA i r₁).2 (h ▸ (eB i r₂).2))
        · simp only [Fin.append_left, Fin.append_right, pA, pB] at h
          exact False.elim (Finset.disjoint_left.1 (hdisj' i) (h ▸ (eA i r₂).2) (eB i r₁).2)
        · simp only [Fin.append_right, pB] at h
          exact congrArg (Fin.natAdd a) ((eB i).injective (Subtype.ext h))
      exact iotaMulti_finFun_ne_zero_of_linearIndependent
        (linearIndependent_pow_of_injective hq_inj)
    · rw [hmul_eq, ZeroMemClass.coe_eq_zero]
      obtain ⟨z, hzA, hzB⟩ := Finset.not_disjoint_iff.mp (hskew' hij)
      obtain ⟨k₁, hk₁⟩ := (eA i).surjective ⟨z, hzA⟩
      obtain ⟨k₂, hk₂⟩ := (eB j).surjective ⟨z, hzB⟩
      have h12 : (Fin.castAdd b k₁ : Fin (a + b)) ≠ Fin.natAdd a k₂ := by
        intro heq
        have hlt1 := k₁.isLt
        have heq_val := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at heq_val
        omega
      refine (exteriorPower.ιMulti ℚ (a + b)).map_eq_zero_of_eq _ ?_ h12
      have hz1 : pA i k₁ = z := congrArg Subtype.val hk₁
      have hz2 : pB j k₂ = z := congrArg Subtype.val hk₂
      simp [hz1, hz2]
  -- Step 3: Compare the cardinality of the linearly independent family against `finrank`.
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, exteriorPower.finrank_eq, Module.finrank_fin_fun] at hle
  exact hle

private lemma fintypeCard_le_choose_add_of_isOrderedSkew_aux
    {α ι : Type*} [Fintype ι] [LinearOrder ι] {a b : ℕ} {A B : ι → Finset α}
    (hdisj : ∀ i, Disjoint (A i) (B i))
    (hskew : ∀ ⦃i j : ι⦄, i < j → ¬ Disjoint (A i) (B j))
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) ≤ b) :
    Fintype.card ι ≤ (a + b).choose a := by
  let e : Fin (Fintype.card ι) ≃o ↥(Finset.univ : Finset ι) :=
    (Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ
  let g : Fin (Fintype.card ι) → ι := fun k ↦ (e k).1
  have hg : StrictMono g := fun _ _ hlt ↦ Subtype.mk_lt_mk.1 (e.strictMono hlt)
  exact card_le_choose_add_of_isOrderedSkew_aux (fun k ↦ hdisj (g k))
    (fun _ _ hij ↦ hskew (hg hij)) (fun k ↦ hA (g k)) (fun k ↦ hB (g k))

/-- **Ordered Skew vs. Symmetric Skew Comparison**: every Frankl–Kalai ordered skew system
satisfies the weaker symmetric skew disjunction `i ≠ j → ¬ Disjoint (A i) (B j) ∨ ¬ Disjoint
(A j) (B i)` while obeying the stronger binomial bound `m ≤ (a + b).choose a`. -/
theorem tuza_symmetricSkew_ordered_comparison
    {α : Type*} {m a b : ℕ} {A B : Fin m → Finset α}
    (hdisj : ∀ i, Disjoint (A i) (B i))
    (hskew : ∀ ⦃i j : Fin m⦄, i < j → ¬ Disjoint (A i) (B j))
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) ≤ b) :
    (∀ ⦃i j : Fin m⦄, i ≠ j → ¬ Disjoint (A i) (B j) ∨ ¬ Disjoint (A j) (B i)) ∧
      m ≤ (a + b).choose a := by
  refine ⟨fun i j hij ↦ ?_, card_le_choose_add_of_isOrderedSkew_aux hdisj hskew hA hB⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Or.inl (hskew hlt)
  · exact Or.inr (hskew hgt)

/-- **Coupled `(2, 2)` Symmetric vs. Ordered Skew Bound**: for any disjoint pair family
`(A, B)` indexed by a finite linearly ordered type `ι` with `#(A i) ≤ 2` and `#(B i) ≤ 2`,
symmetric skew forces `Fintype.card ι ≤ 25` while ordered skew forces the strictly sharper
bound `Fintype.card ι ≤ (2 + 2).choose 2 = 6 < 25`. -/
theorem tuza_symmetricSkew_vs_orderedSkew_twoBound
    {α ι : Type*} [Fintype ι] [LinearOrder ι] {A B : ι → Finset α}
    (hdisj : ∀ i, Disjoint (A i) (B i))
    (hA : ∀ i, #(A i) ≤ 2) (hB : ∀ i, #(B i) ≤ 2) :
    ((∀ ⦃i j : ι⦄, i ≠ j → ¬ Disjoint (A i) (B j) ∨ ¬ Disjoint (A j) (B i)) →
      Fintype.card ι ≤ 25) ∧
    ((∀ ⦃i j : ι⦄, i < j → ¬ Disjoint (A i) (B j)) →
      Fintype.card ι ≤ (2 + 2).choose 2) ∧
    (2 + 2).choose 2 < 25 :=
  ⟨fun hsym ↦ Finset.card_le_of_isSkewCrossDisjointPairs_two
      (Finset.isSkewCrossDisjointPairs_iff.mpr ⟨hdisj, hsym⟩) hA hB,
   fun hskew ↦ fintypeCard_le_choose_add_of_isOrderedSkew_aux hdisj hskew hA hB,
   by decide⟩

/-- Separation example on `Fin 3` between Tuza's symmetric skew two-families condition and
Frankl–Kalai's ordered skew condition: the cyclic family `({i}, {i + 1})` has cardinality
`3 > (1 + 1).choose 1`, satisfies symmetric skew cross-disjointness, and cannot be reordered
by any permutation `σ : Equiv.Perm (Fin 3)` into an ordered skew Frankl–Kalai system. -/
theorem exists_symmetricSkew_not_orderedSkew_finThree :
    Nontrivial (Fin 3) ∧
      ∃ A B : Fin 3 → Finset (Fin 3),
        (∀ i, Disjoint (A i) (B i)) ∧
        (∀ ⦃i j : Fin 3⦄, i ≠ j → ¬ Disjoint (A i) (B j) ∨ ¬ Disjoint (A j) (B i)) ∧
        (∀ i, #(A i) ≤ 1 ∧ #(B i) ≤ 1) ∧
        (1 + 1).choose 1 < 3 ∧
        (∀ σ : Equiv.Perm (Fin 3),
          ¬ ∀ ⦃i j : Fin 3⦄, i < j → ¬ Disjoint (A (σ i)) (B (σ j))) := by
  obtain ⟨hnt, A, B, hskew, hcard, _⟩ := Finset.exists_isSkewCrossDisjointPairs_fin_three
  refine ⟨hnt, A, B, hskew.disjoint, fun _ _ hij ↦ hskew.not_disjoint_or hij, hcard, by decide,
    fun σ hord ↦ ?_⟩
  have hle : 3 ≤ (1 + 1).choose 1 :=
    card_le_choose_add_of_isOrderedSkew_aux
      (fun i ↦ hskew.disjoint (σ i)) hord (fun i ↦ (hcard (σ i)).1) (fun i ↦ (hcard (σ i)).2)
  exact absurd hle (by decide)

end SkewComparisons

/-! ### Section 3: Erdős–Ko–Rado Sharpness and Regime-Failure Examples -/

section ErdosKoRadoExamples

/-- Sharpness example for Erdős–Ko–Rado on `Fin 5, k = 2` (`#ℱ = (5 - 1).choose (2 - 1) = 4`)
paired with a regime-failure counterexample on `Fin 4, k = 3` (`2 * 3 > 4`, where the complete
`3`-uniform layer is intersecting of size `4 > (4 - 1).choose (3 - 1) = 3`). -/
theorem exists_erdosKoRado_sharp_and_regime_failure :
    (Nontrivial (Fin 5) ∧
      ∃ ℱ : Finset (Finset (Fin 5)),
        (ℱ : Set (Finset (Fin 5))).Sized 2 ∧
        (ℱ : Set (Finset (Fin 5))).Intersecting ∧
        #ℱ = 4 ∧
        #ℱ = (Fintype.card (Fin 5) - 1).choose (2 - 1)) ∧
    (Nontrivial (Fin 4) ∧
      ∃ ℱ : Finset (Finset (Fin 4)),
        (ℱ : Set (Finset (Fin 4))).Sized 3 ∧
        (ℱ : Set (Finset (Fin 4))).Intersecting ∧
        Fintype.card (Fin 4) < 2 * 3 ∧
        (Fintype.card (Fin 4) - 1).choose (3 - 1) = 3 ∧
        #ℱ = 4 ∧
        (Fintype.card (Fin 4) - 1).choose (3 - 1) < #ℱ) := by
  let ℱ5 : Finset (Finset (Fin 5)) :=
    ((Finset.univ : Finset (Fin 5)).powersetCard 2).filter ((0 : Fin 5) ∈ ·)
  have hsz5 : (ℱ5 : Set (Finset (Fin 5))).Sized 2 := fun A hA ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).1).2
  have hint5 : (ℱ5 : Set (Finset (Fin 5))).Intersecting := by
    intro A hA B hB hdisj
    have h0A : (0 : Fin 5) ∈ A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have h0B : (0 : Fin 5) ∈ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    exact Finset.disjoint_left.mp hdisj h0A h0B
  have h5_4 : #ℱ5 = 4 := by decide
  have hcard5 : #ℱ5 = (Fintype.card (Fin 5) - 1).choose (2 - 1) := by decide
  let ℱ4 : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 3
  have hsz4 : (ℱ4 : Set (Finset (Fin 4))).Sized 3 := fun A hA ↦
    (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hA)).2
  have hint4 : (ℱ4 : Set (Finset (Fin 4))).Intersecting := by
    intro A hA B hB hdisj
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
    have hcard : #(A ∪ B) ≤ 4 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdisj, hA.2, hB.2] at hcard
    omega
  exact ⟨⟨inferInstance, ℱ5, hsz5, hint5, h5_4, hcard5⟩,
    ⟨inferInstance, ℱ4, hsz4, hint4, by decide, by decide, by decide, by decide⟩⟩

end ErdosKoRadoExamples

end PaperLib.Order

end
