module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.List.Rotate
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Enumeration and Asymptotics of Duplicate-Free Cycles

This module develops exact enumeration formulas and asymptotic growth bounds for duplicate-free
cycles over finite types using Mathlib's `Cycle α` (`Mathlib.Data.List.Cycle`), defined as the
quotient of lists by cyclic rotation.

For any finite subset `S : Finset α` with a distinguished anchor `a₀ ∈ S`, prepending `a₀` to a
duplicate-free list supported on `S.erase a₀` gives a bijection onto duplicate-free cycles whose
element finset equals `S`. Consequently, there are `(S.card - 1)!` duplicate-free cycles with
support `S`, `(Fintype.card α).choose l * (l - 1)!` duplicate-free cycles of fixed length `l ≥ 1`,
and `Cycle.boundedCycleCount (Fintype.card α) cMax = ∑ l ∈ Finset.Icc 1 cMax, n.choose l * (l - 1)!`
nonempty duplicate-free cycles of length at most `cMax`. For fixed `cMax`, the bounded cycle count
satisfies `boundedCycleCount n cMax = O(n ^ cMax)` (and `= Θ(n ^ cMax)` for `cMax ≥ 1`) as
`n → ∞`. All results are proved under standard Lean axioms.

## Main declarations

- `Cycle.anchoredCycle`: bijection from duplicate-free lists on `S.erase a₀` to duplicate-free
  cycles with `toFinset = S`.
- `Cycle.bijective_anchoredCycle`, `Cycle.nodupWithFinsetEquiv`: bijectivity and equivalence form
  with simp evaluation `Cycle.nodupWithFinsetEquiv_apply_val`.
- `Cycle.mem_permutations_toFinset_iff_nodup_toFinset`: characterization of `T.toList.permutations`.
- `Cycle.card_nodup_toFinset_eq`, `Cycle.card_nodup_length_eq`,
  `Cycle.card_nodup_ne_nil_length_le`: exact cycle counts by support, length, and bounded length.
- `Cycle.boundedCycleCount`, `Cycle.boundedCycleCount_def`, `Cycle.boundedCycleCount_apply`,
  `Cycle.card_nodup_ne_nil_length_le_eq_boundedCycleCount`: closed-form sum and API.
- `Cycle.boundedCycleCount_le_mul_pow`, `Cycle.isBigO_boundedCycleCount_upper`,
  `Cycle.isBigO_boundedCycleCount`, `Cycle.isTheta_boundedCycleCount`: explicit and asymptotic
  bounds for fixed `cMax`.
- `Cycle.card_nodup_length_eq_fin_three`, `Cycle.card_nodup_ne_nil_length_le_fin_six`:
  concrete finite instantiations.
-/

public section

open scoped BigOperators
open Asymptotics Filter

namespace Cycle

section FintypeInstances

/-- Fintype instance for duplicate-free cycles satisfying a decidable predicate. -/
@[instance_reducible]
scoped instance instFintypeNodupAnd {α : Type*} [Fintype α] [DecidableEq α]
    (P : Cycle α → Prop) [DecidablePred P] : Fintype {c : Cycle α // c.Nodup ∧ P c} :=
  Fintype.subtype
    (((Finset.univ : Finset {s : Cycle α // s.Nodup}).map (Function.Embedding.subtype _)).filter P)
    (by simp)

/-- Fintype instance for nonempty duplicate-free cycles of bounded length. -/
@[instance_reducible]
scoped instance instFintypeNeNilNodupLengthLe {α : Type*} [Fintype α] [DecidableEq α]
    (cMax : ℕ) : Fintype {c : Cycle α // c ≠ Cycle.nil ∧ c.Nodup ∧ c.length ≤ cMax} :=
  Fintype.subtype
    (((Finset.univ : Finset {s : Cycle α // s.Nodup}).map (Function.Embedding.subtype _)).filter
      fun c ↦ c ≠ Cycle.nil ∧ c.length ≤ cMax)
    (by simp [and_left_comm])

end FintypeInstances

section AnchoredCycle

variable {α : Type*} {S : Finset α} {a₀ : α}

private lemma cons_isRotated_of_mem {l : List α} {a : α} (ha : a ∈ l) :
    ∃ L : List α, l ~r (a :: L) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  refine ⟨t ++ s, ?_⟩
  simpa [List.append_assoc] using (List.isRotated_append (l := s) (l' := a :: t))

private lemma nodup_cons_isRotated_inj {a : α} {L₁ L₂ : List α}
    (h1 : (a :: L₁).Nodup) (hrot : (a :: L₁) ~r (a :: L₂)) : L₁ = L₂ := by
  obtain ⟨n, hn, hrot_eq⟩ := List.isRotated_iff_mod.mp hrot
  have hn_lt : n < (a :: L₁).length ∨ n = (a :: L₁).length := lt_or_eq_of_le hn
  rcases hn_lt with hlt | rfl
  · have hhead : ((a :: L₁).rotate n).head? = (a :: L₁)[n]? := List.head?_rotate hlt
    rw [hrot_eq, List.head?_cons, List.getElem?_eq_getElem hlt, Option.some_inj] at hhead
    have h0 : (a :: L₁)[0] = a := rfl
    have hidx : 0 = n := (h1.getElem_inj_iff).mp (h0.trans hhead)
    subst hidx
    simpa [List.rotate_zero] using hrot_eq
  · rw [List.rotate_length] at hrot_eq
    exact (List.cons.inj hrot_eq).2

variable [DecidableEq α]

/-- Build a duplicate-free cycle with element finset `S` by prepending a chosen anchor `a₀ ∈ S`
to a duplicate-free list with element finset `S.erase a₀`. -/
@[expose]
def anchoredCycle (ha₀ : a₀ ∈ S)
    (rest : {L : List α // L.Nodup ∧ L.toFinset = S.erase a₀}) :
    {c : Cycle α // c.Nodup ∧ c.toFinset = S} :=
  ⟨((a₀ :: rest.1 : List α) : Cycle α), by
    have hnot : a₀ ∉ rest.1 := by
      rw [← List.mem_toFinset, rest.2.2]
      exact Finset.notMem_erase a₀ S
    refine ⟨?_, ?_⟩
    · rw [Cycle.nodup_coe_iff]
      exact List.Nodup.cons hnot rest.2.1
    · rw [Cycle.coe_toFinset, List.toFinset_cons, rest.2.2, Finset.insert_erase ha₀]⟩

/-- Prepending a fixed anchor `a₀ ∈ S` defines a bijection from duplicate-free lists on
`S.erase a₀` to duplicate-free cycles with element finset `S`. -/
theorem bijective_anchoredCycle (ha₀ : a₀ ∈ S) :
    Function.Bijective (anchoredCycle ha₀) := by
  refine ⟨?_, ?_⟩
  · intro ⟨L₁, hL₁nd, hL₁fin⟩ ⟨L₂, hL₂nd, hL₂fin⟩ hEq
    have hcoe : ((a₀ :: L₁ : List α) : Cycle α) = ((a₀ :: L₂ : List α) : Cycle α) :=
      congrArg Subtype.val hEq
    have hrot : (a₀ :: L₁) ~r (a₀ :: L₂) := Cycle.coe_eq_coe.mp hcoe
    have hnot : a₀ ∉ L₁ := by
      rw [← List.mem_toFinset, hL₁fin]
      exact Finset.notMem_erase a₀ S
    have hnd : (a₀ :: L₁).Nodup := List.Nodup.cons hnot hL₁nd
    exact Subtype.ext (nodup_cons_isRotated_inj hnd hrot)
  · rintro ⟨c, hcnd, hcfin⟩
    induction c using Quotient.inductionOn' with
    | h l =>
      simp only [Cycle.mk''_eq_coe, Cycle.nodup_coe_iff, Cycle.coe_toFinset] at hcnd hcfin
      have ha₀_l : a₀ ∈ l := by
        rw [← List.mem_toFinset, hcfin]
        exact ha₀
      obtain ⟨L, hrot⟩ := cons_isRotated_of_mem ha₀_l
      have hnd_cons : (a₀ :: L).Nodup := hrot.nodup_iff.mp hcnd
      have hL_nd : L.Nodup := (List.nodup_cons.mp hnd_cons).2
      have hfin_cons : (a₀ :: L).toFinset = S := by
        rw [List.toFinset_eq_of_perm _ _ hrot.perm.symm, hcfin]
      have hL_fin : L.toFinset = S.erase a₀ := by
        rw [List.toFinset_cons] at hfin_cons
        rw [← hfin_cons, Finset.erase_insert]
        simpa [List.mem_toFinset] using (List.nodup_cons.mp hnd_cons).1
      refine ⟨⟨L, hL_nd, hL_fin⟩, Subtype.ext ?_⟩
      exact (Cycle.coe_eq_coe.mpr hrot).symm

/-- Equivalence between duplicate-free lists on `S.erase a₀` and duplicate-free cycles with
element finset `S`. -/
@[expose]
noncomputable def nodupWithFinsetEquiv (ha₀ : a₀ ∈ S) :
    {L : List α // L.Nodup ∧ L.toFinset = S.erase a₀} ≃
      {c : Cycle α // c.Nodup ∧ c.toFinset = S} :=
  Equiv.ofBijective (anchoredCycle ha₀) (bijective_anchoredCycle ha₀)

@[simp, grind =]
theorem nodupWithFinsetEquiv_apply_val (ha₀ : a₀ ∈ S)
    (rest : {L : List α // L.Nodup ∧ L.toFinset = S.erase a₀}) :
    (nodupWithFinsetEquiv ha₀ rest).1 = ((a₀ :: rest.1 : List α) : Cycle α) :=
  rfl

end AnchoredCycle

section Enumeration

/-- A list belongs to `T.toList.permutations.toFinset` if and only if it is duplicate-free and
its element finset equals `T`. -/
theorem mem_permutations_toFinset_iff_nodup_toFinset {α : Type*} [DecidableEq α]
    (T : Finset α) (L : List α) :
    L ∈ T.toList.permutations.toFinset ↔ L.Nodup ∧ L.toFinset = T := by
  rw [List.mem_toFinset, List.mem_permutations]
  constructor
  · intro hperm
    refine ⟨hperm.nodup_iff.mpr T.nodup_toList, ?_⟩
    rw [List.toFinset_eq_of_perm _ _ hperm, T.toList_toFinset]
  · rintro ⟨hnd, hfin⟩
    have hperm : L.Perm L.toFinset.toList := (List.toFinset_toList hnd).symm
    simpa [hfin] using hperm

@[instance_reducible]
private noncomputable def fintypeNodupListToFinset {α : Type*} [DecidableEq α] (T : Finset α) :
    Fintype {L : List α // L.Nodup ∧ L.toFinset = T} :=
  Fintype.subtype T.toList.permutations.toFinset (mem_permutations_toFinset_iff_nodup_toFinset T)

private lemma card_nodup_list_eq_factorial {α : Type*} [DecidableEq α] (T : Finset α) :
    @Fintype.card {L : List α // L.Nodup ∧ L.toFinset = T} (fintypeNodupListToFinset T) =
      T.card.factorial := by
  classical
  rw [fintypeNodupListToFinset, Fintype.subtype_card, List.toFinset_card_of_nodup
    (List.nodup_permutations _ T.nodup_toList), List.length_permutations, Finset.length_toList]

/-- The number of duplicate-free cycles with nonempty element finset `S` is `(S.card - 1)!`. -/
theorem card_nodup_toFinset_eq {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) :
    Fintype.card {c : Cycle α // c.Nodup ∧ c.toFinset = S} = (S.card - 1).factorial := by
  obtain ⟨a₀, ha₀⟩ := hS
  let _inst : Fintype {L : List α // L.Nodup ∧ L.toFinset = S.erase a₀} :=
    fintypeNodupListToFinset (S.erase a₀)
  rw [← Fintype.card_congr (nodupWithFinsetEquiv ha₀)]
  rw [card_nodup_list_eq_factorial (S.erase a₀), Finset.card_erase_of_mem ha₀]

private lemma card_toFinset_eq_length_nodup {α : Type*} [DecidableEq α]
    {c : Cycle α} (hnd : c.Nodup) : c.toFinset.card = c.length := by
  induction c using Quotient.inductionOn' with
  | h L =>
    simp only [Cycle.mk''_eq_coe, Cycle.nodup_coe_iff, Cycle.coe_toFinset,
      Cycle.length_coe] at hnd ⊢
    exact List.toFinset_card_of_nodup hnd

private noncomputable def sigmaNodupLengthEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (l : ℕ) :
    {c : Cycle α // c.Nodup ∧ c.length = l} ≃
      Σ S : Finset.powersetCard l (Finset.univ : Finset α),
        {c : Cycle α // c.Nodup ∧ c.toFinset = S.1} where
  toFun c :=
    ⟨⟨c.1.toFinset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [card_toFinset_eq_length_nodup c.2.1, c.2.2]⟩⟩,
      ⟨c.1, c.2.1, rfl⟩⟩
  invFun p :=
    ⟨p.2.1, p.2.2.1, by
      have hcard : p.1.1.card = l := (Finset.mem_powersetCard.mp p.1.2).2
      rw [← card_toFinset_eq_length_nodup p.2.2.1, p.2.2.2, hcard]⟩
  left_inv c := by rfl
  right_inv p := by
    rcases p with ⟨⟨S, hS⟩, ⟨c, hnd, hfin⟩⟩
    cases hfin
    rfl

/-- The number of duplicate-free cycles of length `l ≥ 1` over `α` is
`(Fintype.card α).choose l * (l - 1)!`. -/
theorem card_nodup_length_eq {α : Type*} [Fintype α] [DecidableEq α]
    {l : ℕ} (hl : 1 ≤ l) :
    Fintype.card {c : Cycle α // c.Nodup ∧ c.length = l} =
      (Fintype.card α).choose l * (l - 1).factorial := by
  rw [Fintype.card_congr (sigmaNodupLengthEquiv l), Fintype.card_sigma]
  have hterm : ∀ S : Finset.powersetCard l (Finset.univ : Finset α),
      Fintype.card {c : Cycle α // c.Nodup ∧ c.toFinset = S.1} = (l - 1).factorial := by
    intro S
    have hcard : S.1.card = l := (Finset.mem_powersetCard.mp S.2).2
    have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
    rw [card_nodup_toFinset_eq hne, hcard]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]

private lemma ne_nil_length_pos {α : Type*} {c : Cycle α} (hne : c ≠ Cycle.nil) :
    1 ≤ c.length := by
  induction c using Quotient.inductionOn' with
  | h L =>
    have hL : L ≠ [] := fun h ↦ hne (by simp [h])
    rw [Cycle.mk''_eq_coe, Cycle.length_coe]
    exact Nat.succ_le_of_lt (List.length_pos_of_ne_nil hL)

private noncomputable def sigmaNodupLeEquiv {α : Type*} (cMax : ℕ) :
    {c : Cycle α // c ≠ Cycle.nil ∧ c.Nodup ∧ c.length ≤ cMax} ≃
      Σ l : Finset.Icc 1 cMax, {c : Cycle α // c.Nodup ∧ c.length = l.1} where
  toFun c :=
    ⟨⟨c.1.length, Finset.mem_Icc.mpr ⟨ne_nil_length_pos c.2.1, c.2.2.2⟩⟩,
      ⟨c.1, c.2.2.1, rfl⟩⟩
  invFun p :=
    ⟨p.2.1, fun hnil ↦ by
      have hl := (Finset.mem_Icc.mp p.1.2).1
      have hlen := p.2.2
      rw [hnil, Cycle.length_nil] at hlen
      omega,
      p.2.2.1, (p.2.2.2).symm ▸ (Finset.mem_Icc.mp p.1.2).2⟩
  left_inv c := by rfl
  right_inv p := by
    rcases p with ⟨⟨l, hl⟩, ⟨c, hnd, hlen⟩⟩
    cases hlen
    rfl

/-- The number of nonempty duplicate-free cycles of length at most `cMax` over `α` equals
`∑ l ∈ Finset.Icc 1 cMax, (Fintype.card α).choose l * (l - 1)!`. -/
theorem card_nodup_ne_nil_length_le {α : Type*} [Fintype α] [DecidableEq α] (cMax : ℕ) :
    Fintype.card {c : Cycle α // c ≠ Cycle.nil ∧ c.Nodup ∧ c.length ≤ cMax} =
      ∑ l ∈ Finset.Icc 1 cMax, (Fintype.card α).choose l * (l - 1).factorial := by
  rw [Fintype.card_congr (sigmaNodupLeEquiv cMax), Fintype.card_sigma]
  rw [← Finset.sum_coe_sort (Finset.Icc 1 cMax)
    (fun l ↦ (Fintype.card α).choose l * (l - 1).factorial)]
  refine Finset.sum_congr rfl fun l _hl ↦ ?_
  exact card_nodup_length_eq (Finset.mem_Icc.mp l.2).1

/-- Exact count of nonempty duplicate-free cycles of length at most `cMax` over an `n`-element
ground set. -/
@[expose]
def boundedCycleCount (n cMax : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc 1 cMax, n.choose l * (l - 1).factorial

/-- Unfolding identity for `Cycle.boundedCycleCount`. -/
theorem boundedCycleCount_def :
    boundedCycleCount =
      fun n cMax ↦ ∑ l ∈ Finset.Icc 1 cMax, n.choose l * (l - 1).factorial :=
  rfl

/-- Pointwise unfolding of `Cycle.boundedCycleCount`. -/
theorem boundedCycleCount_apply (n cMax : ℕ) :
    boundedCycleCount n cMax =
      ∑ l ∈ Finset.Icc 1 cMax, n.choose l * (l - 1).factorial :=
  rfl

/-- Express the cardinality of bounded-length nonempty duplicate-free cycles using
`Cycle.boundedCycleCount`. -/
theorem card_nodup_ne_nil_length_le_eq_boundedCycleCount {α : Type*} [Fintype α] [DecidableEq α]
    (cMax : ℕ) :
    Fintype.card {c : Cycle α // c ≠ Cycle.nil ∧ c.Nodup ∧ c.length ≤ cMax} =
      boundedCycleCount (Fintype.card α) cMax :=
  (card_nodup_ne_nil_length_le cMax).trans (boundedCycleCount_apply (Fintype.card α) cMax).symm

end Enumeration

section Asymptotics

private lemma choose_mul_pred_factorial_le_pow (n l cMax : ℕ) (hn : 1 ≤ n)
    (hl1 : 1 ≤ l) (hl2 : l ≤ cMax) :
    n.choose l * (l - 1).factorial ≤ n ^ cMax := by
  have h1 : n.choose l * (l - 1).factorial ≤ n.choose l * l.factorial := by
    exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
  have h2 : n.choose l * l.factorial = n.descFactorial l := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have h3 : n.descFactorial l ≤ n ^ l := Nat.descFactorial_le_pow n l
  have h4 : n ^ l ≤ n ^ cMax := Nat.pow_le_pow_right hn hl2
  omega

/-- Explicit upper bound `Cycle.boundedCycleCount n cMax ≤ cMax * n ^ cMax` for `1 ≤ n`. -/
theorem boundedCycleCount_le_mul_pow {n : ℕ} (hn : 1 ≤ n) (cMax : ℕ) :
    boundedCycleCount n cMax ≤ cMax * n ^ cMax := by
  rw [boundedCycleCount_apply]
  calc
    ∑ l ∈ Finset.Icc 1 cMax, n.choose l * (l - 1).factorial
        ≤ ∑ _l ∈ Finset.Icc 1 cMax, n ^ cMax := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hmem := Finset.mem_Icc.mp hl
          exact choose_mul_pred_factorial_le_pow n l cMax hn hmem.1 hmem.2
    _ = (Finset.Icc 1 cMax).card * n ^ cMax := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ cMax * n ^ cMax := by
          rw [Nat.card_Icc]
          gcongr
          omega

/-- Explicit upper bound for `Cycle.boundedCycleCount n cMax` as `O(n ^ cMax)`. -/
theorem isBigO_boundedCycleCount_upper (cMax : ℕ) :
    (fun n : ℕ ↦ (boundedCycleCount n cMax : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ cMax := by
  refine Asymptotics.IsBigO.of_bound (cMax : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hsumR : (boundedCycleCount n cMax : ℝ) ≤ (cMax : ℝ) * (n : ℝ) ^ cMax := by
    exact_mod_cast boundedCycleCount_le_mul_pow hn cMax
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact hsumR

/-- Big-O bound `Cycle.boundedCycleCount n cMax = O(n ^ cMax)` as `n → ∞`. -/
theorem isBigO_boundedCycleCount (cMax : ℕ) :
    (fun n : ℕ ↦ (boundedCycleCount n cMax : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ cMax :=
  isBigO_boundedCycleCount_upper cMax

private lemma pow_le_mul_boundedCycleCount (cMax : ℕ) (hcMax : 1 ≤ cMax) :
    ∀ n : ℕ, 2 * cMax ≤ n → n ^ cMax ≤ cMax * 2 ^ cMax * boundedCycleCount n cMax := by
  intro n hn
  have hhalf : n ≤ 2 * (n + 1 - cMax) := by omega
  have hpow1 : n ^ cMax ≤ (2 * (n + 1 - cMax)) ^ cMax := Nat.pow_le_pow_left hhalf cMax
  have hpow2 : (2 * (n + 1 - cMax)) ^ cMax = 2 ^ cMax * (n + 1 - cMax) ^ cMax := by
    rw [mul_pow]
  have hdesc : (n + 1 - cMax) ^ cMax ≤ n.descFactorial cMax :=
    Nat.pow_sub_le_descFactorial n cMax
  have hdesc_eq : n.descFactorial cMax = cMax.factorial * n.choose cMax :=
    Nat.descFactorial_eq_factorial_mul_choose n cMax
  have hfac : cMax.factorial = cMax * (cMax - 1).factorial :=
    (Nat.mul_factorial_pred (by omega)).symm
  have hterm_le : n.choose cMax * (cMax - 1).factorial ≤ boundedCycleCount n cMax := by
    rw [boundedCycleCount_apply]
    exact Finset.single_le_sum (f := fun l ↦ n.choose l * (l - 1).factorial)
      (fun l _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hcMax, le_rfl⟩)
  calc
    n ^ cMax ≤ 2 ^ cMax * (n + 1 - cMax) ^ cMax := hpow1.trans_eq hpow2
    _ ≤ 2 ^ cMax * n.descFactorial cMax := Nat.mul_le_mul_left _ hdesc
    _ = 2 ^ cMax * (cMax * (cMax - 1).factorial * n.choose cMax) := by rw [hdesc_eq, hfac]
    _ = cMax * 2 ^ cMax * (n.choose cMax * (cMax - 1).factorial) := by ring
    _ ≤ cMax * 2 ^ cMax * boundedCycleCount n cMax := Nat.mul_le_mul_left _ hterm_le

private lemma lower_bound_boundedCycleCount {cMax : ℕ} (hcMax : 1 ≤ cMax) :
    (fun n : ℕ ↦ (n : ℝ) ^ cMax) =O[atTop]
      fun n : ℕ ↦ (boundedCycleCount n cMax : ℝ) := by
  refine Asymptotics.IsBigO.of_bound ((cMax * 2 ^ cMax : ℕ) : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * cMax)] with n hn
  have hnat := pow_le_mul_boundedCycleCount cMax hcMax n hn
  have hreal : (n : ℝ) ^ cMax ≤ ((cMax * 2 ^ cMax : ℕ) : ℝ) * (boundedCycleCount n cMax : ℝ) := by
    exact_mod_cast hnat
  rw [Real.norm_of_nonneg (by positivity), Real.norm_natCast]
  exact hreal

/-- Exact asymptotic growth rate `Cycle.boundedCycleCount n cMax = Θ(n ^ cMax)` as `n → ∞`
for every fixed `cMax ≥ 1`. -/
theorem isTheta_boundedCycleCount {cMax : ℕ} (hcMax : 1 ≤ cMax) :
    (fun n : ℕ ↦ (boundedCycleCount n cMax : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ cMax :=
  (isBigO_boundedCycleCount cMax).antisymm (lower_bound_boundedCycleCount hcMax)

end Asymptotics

section Examples

/-- There are `2` duplicate-free cycles of length `3` on `Fin 3`. -/
theorem card_nodup_length_eq_fin_three :
    Fintype.card {c : Cycle (Fin 3) // c.Nodup ∧ c.length = 3} = 2 := by
  have h := card_nodup_length_eq (α := Fin 3) (l := 3) (by norm_num)
  simpa using h

/-- There are `415` nonempty duplicate-free cycles of length at most `6` on `Fin 6`. -/
theorem card_nodup_ne_nil_length_le_fin_six :
    Fintype.card {c : Cycle (Fin 6) // c ≠ Cycle.nil ∧ c.Nodup ∧ c.length ≤ 6} = 415 := by
  have h := card_nodup_ne_nil_length_le (α := Fin 6) 6
  rw [h, Fintype.card_fin]
  decide

end Examples

end Cycle
