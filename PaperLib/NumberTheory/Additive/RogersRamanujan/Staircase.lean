module

public import PaperLib.Combinatorics.Enumerative.Partition
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Super-Distinct Partitions, Gap Conditions, and Staircase Bijections

Gap-condition and modulo-5 partition families on `Nat.Partition n` together with the
Rogers--Ramanujan staircase bijections:

1. **Gap, super-distinct, and modulo-5 partition families**: `PaperLib.Nat.Partition.IsGapAtLeast`,
   `PaperLib.Nat.Partition.IsSuperDistinct`, `PaperLib.Nat.Partition.superDistincts`,
   `PaperLib.Nat.Partition.superDistinctsGtOne`, `PaperLib.Nat.Partition.modFiveOneFour`, and
   `PaperLib.Nat.Partition.modFiveTwoThree`, with decidability instances, `_def` / `grind =` APIs,
   and sorted-list characterization `PaperLib.Nat.Partition.isSuperDistinct_iff_pairwise_sort`.
2. **Staircase equivalences and fiber counts**:
   `PaperLib.Nat.Partition.superDistinctGtOneShiftEquiv`,
   `PaperLib.Nat.Partition.superDistinctCardEquiv`,
   `PaperLib.Nat.Partition.isEmpty_superDistinct_card_of_lt`,
   `PaperLib.Nat.Partition.isEmpty_superDistinctGtOne_card_of_lt`,
   `PaperLib.Nat.Partition.card_superDistincts_filter_parts_card`,
   `PaperLib.Nat.Partition.card_superDistinctsGtOne_filter_parts_card`,
   `PaperLib.Nat.Partition.card_superDistincts_eq_sum`, and
   `PaperLib.Nat.Partition.card_superDistinctsGtOne_eq_sum`.

## Main declarations

* `PaperLib.Nat.Partition.IsGapAtLeast`, `PaperLib.Nat.Partition.IsSuperDistinct`,
  `PaperLib.Nat.Partition.superDistincts`, `PaperLib.Nat.Partition.superDistinctsGtOne`,
  `PaperLib.Nat.Partition.modFiveOneFour`, `PaperLib.Nat.Partition.modFiveTwoThree`.
* `PaperLib.Nat.Partition.superDistinctGtOneShiftEquiv`,
  `PaperLib.Nat.Partition.superDistinctCardEquiv`,
  `PaperLib.Nat.Partition.card_superDistincts_eq_sum`,
  `PaperLib.Nat.Partition.card_superDistinctsGtOne_eq_sum`.

## References

* G. E. Andrews, *The Theory of Partitions*, Cambridge Mathematical Library, Cambridge University
  Press, 1984, `doi:10.1017/cbo9780511608650`.
* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Cambridge University Press,
  2004, `doi:10.1017/cbo9780511526251`.
* A. M. Garsia and S. C. Milne, *A Rogers--Ramanujan bijection*, J. Combin. Theory Ser. A **31**
  (1981), 289–339, `doi:10.1016/0097-3165(81)90062-5`.
* D. M. Bressoud, *An easy proof of the Rogers--Ramanujan identities*, J. Number Theory **16**
  (1983), 235–241, `doi:10.1016/0022-314x(83)90043-4`.
-/

public section

open scoped Finset

namespace PaperLib.Nat.Partition

open _root_.Nat (Partition)
open _root_.Nat.Partition

/-! ### Gap, Super-Distinct, and Modulo-5 Partition Families -/

section GapAndModFive

/-- Gap condition on an integer partition `p`: parts are distinct (`p.parts.Nodup`), and for any
part `a ∈ p.parts` and `1 ≤ k < d`, `a + k ∉ p.parts`. -/
@[expose] def IsGapAtLeast (d : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  p.parts.Nodup ∧ ∀ a ∈ p.parts, ∀ k, 1 ≤ k → k < d → a + k ∉ p.parts

/-- Definitional unfolding of `PaperLib.Nat.Partition.IsGapAtLeast`. -/
theorem isGapAtLeast_def (d : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsGapAtLeast d p =
      (p.parts.Nodup ∧ ∀ a ∈ p.parts, ∀ k, 1 ≤ k → k < d → a + k ∉ p.parts) :=
  rfl

/-- Characterization of `PaperLib.Nat.Partition.IsGapAtLeast`. -/
@[grind =]
theorem isGapAtLeast_iff (d : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsGapAtLeast d p ↔
      p.parts.Nodup ∧ ∀ a ∈ p.parts, ∀ k, 1 ≤ k → k < d → a + k ∉ p.parts :=
  Iff.rfl

instance instDecidableIsGapAtLeast (d : ℕ) {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsGapAtLeast d p) :=
  decidable_of_iff
    (p.parts.Nodup ∧ ∀ a ∈ p.parts, ∀ k ∈ Finset.Ico 1 d, a + k ∉ p.parts)
    (by
      simp only [isGapAtLeast_iff, Finset.mem_Ico]
      exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
        ⟨fun h k h1 h2 ↦ h k ⟨h1, h2⟩, fun h k hk ↦ h k hk.1 hk.2⟩)

/-- Gap condition `IsGapAtLeast 0` reduces to distinctness of parts. -/
theorem isGapAtLeast_zero {n : ℕ} (p : Nat.Partition n) : IsGapAtLeast 0 p ↔ p.parts.Nodup := by
  simp [isGapAtLeast_iff]

/-- Gap condition `IsGapAtLeast 1` reduces to distinctness of parts. -/
theorem isGapAtLeast_one {n : ℕ} (p : Nat.Partition n) : IsGapAtLeast 1 p ↔ p.parts.Nodup := by
  simp only [isGapAtLeast_iff, and_iff_left_iff_imp]
  intro _ _ _ k hk1 hk2; omega

/-- Super-distinct (2-distinct) condition on an integer partition `p`: parts are distinct and no
two parts differ by `1`. -/
@[expose] def IsSuperDistinct {n : ℕ} (p : Nat.Partition n) : Prop :=
  p.parts.Nodup ∧ ∀ a ∈ p.parts, a + 1 ∉ p.parts

/-- Definitional unfolding of `PaperLib.Nat.Partition.IsSuperDistinct`. -/
theorem isSuperDistinct_def {n : ℕ} (p : Nat.Partition n) :
    IsSuperDistinct p = (p.parts.Nodup ∧ ∀ a ∈ p.parts, a + 1 ∉ p.parts) :=
  rfl

/-- Characterization of `PaperLib.Nat.Partition.IsSuperDistinct`. -/
@[grind =]
theorem isSuperDistinct_iff {n : ℕ} (p : Nat.Partition n) :
    IsSuperDistinct p ↔ p.parts.Nodup ∧ ∀ a ∈ p.parts, a + 1 ∉ p.parts :=
  Iff.rfl

instance instDecidableIsSuperDistinct {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsSuperDistinct p) :=
  decidable_of_iff (p.parts.Nodup ∧ ∀ a ∈ p.parts, a + 1 ∉ p.parts) Iff.rfl

/-- Equivalence between `IsSuperDistinct` and `IsGapAtLeast 2`. -/
theorem isSuperDistinct_iff_isGapAtLeast_two {n : ℕ} (p : Nat.Partition n) :
    IsSuperDistinct p ↔ IsGapAtLeast 2 p := by
  simp only [isSuperDistinct_iff, isGapAtLeast_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun a _ ↦ ⟨fun h k hk1 hk2 ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl : k = 1 := by omega
    exact h
  · exact h 1 le_rfl (by omega)

/-- Every super-distinct partition belongs to `Nat.Partition.distincts n`. -/
theorem IsSuperDistinct.mem_distincts {n : ℕ} {p : Nat.Partition n} (hp : IsSuperDistinct p) :
    p ∈ distincts n := by
  rw [distincts, Finset.mem_filter]; exact ⟨Finset.mem_univ p, hp.1⟩

/-- Sorted-list characterization of `IsSuperDistinct`: consecutive parts in the increasing sort
`p.parts.sort (· ≤ ·)` differ by at least `2`. -/
theorem isSuperDistinct_iff_pairwise_sort {n : ℕ} (p : Nat.Partition n) :
    IsSuperDistinct p ↔ (p.parts.sort (· ≤ ·)).Pairwise (fun a b ↦ a + 2 ≤ b) := by
  set l := p.parts.sort (· ≤ ·)
  have hsorted : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort p.parts (· ≤ ·)
  have heq : (l : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≤ ·)
  constructor
  · intro ⟨hnodup, hgap⟩
    have hlnodup : l.Nodup := by rwa [← Multiset.coe_nodup, heq]
    rw [List.pairwise_iff_getElem] at hsorted ⊢
    intro i j hi hj hij
    have hle : l[i] ≤ l[j] := hsorted i j hi hj hij
    have hne : l[i] ≠ l[j] := fun h ↦ hij.ne <|
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hlnodup) (a₁ := ⟨i, hi⟩)
        (a₂ := ⟨j, hj⟩) h)
    have hne1 : l[j] ≠ l[i] + 1 := fun h ↦
      hgap l[i] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
        (h ▸ (Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj))
    omega
  · intro hpw
    have hpw_l : l.Pairwise (fun a b ↦ a + 2 ≤ b) := hpw
    have hnodup : p.parts.Nodup := by
      rw [← heq, Multiset.coe_nodup]
      exact hpw_l.imp fun h ↦ by omega
    refine ⟨hnodup, fun a ha ha1 ↦ ?_⟩
    have hal : a ∈ l := (Multiset.mem_sort (· ≤ ·)).mpr ha
    have ha1l : a + 1 ∈ l := (Multiset.mem_sort (· ≤ ·)).mpr ha1
    obtain ⟨i, hi, ha_eq⟩ := List.getElem_of_mem hal
    obtain ⟨j, hj, ha1_eq⟩ := List.getElem_of_mem ha1l
    rw [List.pairwise_iff_getElem] at hpw_l
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := hpw_l i j hi hj hij; omega
    · omega
    · have := hpw_l j i hj hi hji; omega

/-- The finset of partitions of `n` into super-distinct parts. -/
@[expose] def superDistincts (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter IsSuperDistinct

/-- Definitional unfolding of `PaperLib.Nat.Partition.superDistincts`. -/
theorem superDistincts_def (n : ℕ) :
    superDistincts n = Finset.univ.filter IsSuperDistinct := rfl

/-- Membership characterization for `PaperLib.Nat.Partition.superDistincts`. -/
@[simp, grind =]
theorem mem_superDistincts {n : ℕ} {p : Nat.Partition n} :
    p ∈ superDistincts n ↔ IsSuperDistinct p := by
  simp [superDistincts_def]

/-- At `n = 0`, `superDistincts 0 = Finset.univ`. -/
@[simp]
theorem superDistincts_zero : superDistincts 0 = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]; intro p; simp [isSuperDistinct_iff]

/-- The finset of partitions of `n` into super-distinct parts strictly greater than `1`. -/
@[expose] def superDistinctsGtOne (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ IsSuperDistinct p ∧ ∀ a ∈ p.parts, 1 < a

/-- Definitional unfolding of `PaperLib.Nat.Partition.superDistinctsGtOne`. -/
theorem superDistinctsGtOne_def (n : ℕ) :
    superDistinctsGtOne n = Finset.univ.filter fun p ↦ IsSuperDistinct p ∧ ∀ a ∈ p.parts, 1 < a :=
  rfl

/-- Membership characterization for `PaperLib.Nat.Partition.superDistinctsGtOne`. -/
@[simp, grind =]
theorem mem_superDistinctsGtOne {n : ℕ} {p : Nat.Partition n} :
    p ∈ superDistinctsGtOne n ↔ IsSuperDistinct p ∧ ∀ a ∈ p.parts, 1 < a := by
  simp [superDistinctsGtOne_def]

/-- Subset inclusion `superDistinctsGtOne n ⊆ superDistincts n`. -/
theorem superDistinctsGtOne_subset_superDistincts (n : ℕ) :
    superDistinctsGtOne n ⊆ superDistincts n := fun _ hp ↦
  mem_superDistincts.mpr (mem_superDistinctsGtOne.mp hp).1

/-- At `n = 0`, `superDistinctsGtOne 0 = Finset.univ`. -/
@[simp]
theorem superDistinctsGtOne_zero : superDistinctsGtOne 0 = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]; intro p; simp [isSuperDistinct_iff]

/-- At `n = 1`, `superDistinctsGtOne 1 = ∅`. -/
@[simp]
theorem superDistinctsGtOne_one : superDistinctsGtOne 1 = ∅ := by
  ext p
  simp only [mem_superDistinctsGtOne, Finset.notMem_empty, iff_false, not_and]
  intro _ h; have h1 := h 1 (by simp); omega

/-- The finset of partitions of `n` with all parts congruent to `1` or `4` modulo `5`. -/
@[expose] def modFiveOneFour (n : ℕ) : Finset (Nat.Partition n) :=
  restricted n (fun a ↦ a % 5 = 1 ∨ a % 5 = 4)

/-- Definitional unfolding of `PaperLib.Nat.Partition.modFiveOneFour`. -/
theorem modFiveOneFour_def (n : ℕ) :
    modFiveOneFour n = restricted n (fun a ↦ a % 5 = 1 ∨ a % 5 = 4) := rfl

/-- Membership characterization for `PaperLib.Nat.Partition.modFiveOneFour`. -/
@[simp, grind =]
theorem mem_modFiveOneFour {n : ℕ} {p : Nat.Partition n} :
    p ∈ modFiveOneFour n ↔ ∀ a ∈ p.parts, a % 5 = 1 ∨ a % 5 = 4 := by
  simp [modFiveOneFour_def, restricted]

/-- At `n = 0`, `modFiveOneFour 0 = Finset.univ`. -/
@[simp]
theorem modFiveOneFour_zero : modFiveOneFour 0 = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]; intro p; simp

/-- The finset of partitions of `n` with all parts congruent to `2` or `3` modulo `5`. -/
@[expose] def modFiveTwoThree (n : ℕ) : Finset (Nat.Partition n) :=
  restricted n (fun a ↦ a % 5 = 2 ∨ a % 5 = 3)

/-- Definitional unfolding of `PaperLib.Nat.Partition.modFiveTwoThree`. -/
theorem modFiveTwoThree_def (n : ℕ) :
    modFiveTwoThree n = restricted n (fun a ↦ a % 5 = 2 ∨ a % 5 = 3) := rfl

/-- Membership characterization for `PaperLib.Nat.Partition.modFiveTwoThree`. -/
@[simp, grind =]
theorem mem_modFiveTwoThree {n : ℕ} {p : Nat.Partition n} :
    p ∈ modFiveTwoThree n ↔ ∀ a ∈ p.parts, a % 5 = 2 ∨ a % 5 = 3 := by
  simp [modFiveTwoThree_def, restricted]

/-- At `n = 0`, `modFiveTwoThree 0 = Finset.univ`. -/
@[simp]
theorem modFiveTwoThree_zero : modFiveTwoThree 0 = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]; intro p; simp

/-- At `n = 1`, `modFiveTwoThree 1 = ∅`. -/
@[simp]
theorem modFiveTwoThree_one : modFiveTwoThree 1 = ∅ := by
  ext p
  simp only [mem_modFiveTwoThree, Finset.notMem_empty, iff_false, not_forall]
  refine ⟨1, by simp, by omega⟩

end GapAndModFive

/-! ### Staircase Equivalences and Fiber Counts -/

section StaircaseBijections

private lemma sum_two_mul_add_one (m : ℕ) : (∑ i : Fin m, (2 * i.1 + 1)) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; ring

private lemma sum_fin_list_eq_sum (l : List ℕ) (m : ℕ) (hm : l.length = m) :
    (∑ i : Fin m, l[i.1]'(by omega)) = l.sum := by
  calc (∑ i : Fin m, l[i.1]'(by omega))
      = ∑ i : Fin l.length, l[i.1] :=
        Finset.sum_nbij' (fun i : Fin m ↦ (⟨i.1, by omega⟩ : Fin l.length))
          (fun j : Fin l.length ↦ (⟨j.1, by omega⟩ : Fin m))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl)
    _ = l.sum := by rw [← List.sum_ofFn, List.ofFn_getElem]

private lemma pairwise_add_two_le_step {l : List ℕ}
    (hl : l.Pairwise (fun a b ↦ a + 2 ≤ b)) :
    ∀ d i j : ℕ, (hi : i < l.length) → (hj : j < l.length) → j = i + d →
      l[i] + 2 * d ≤ l[j] := by
  intro d
  induction d with
  | zero => intro i j hi hj h; subst h; simp
  | succ d ih =>
    intro i j hi hj h
    have hk : i + d < l.length := by omega
    have h1 := ih i (i + d) hi hk rfl
    rw [List.pairwise_iff_getElem] at hl
    have h2 := hl (i + d) j hk hj (by omega)
    omega

private lemma list_sort_coe_eq_self {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (l : Multiset ℕ).sort (· ≤ ·) = l :=
  (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) (· ≤ ·))).eq_of_pairwise'
    (Multiset.pairwise_sort _ _) hl

private lemma eq_replicate_zero_append_filter_ne_zero :
    ∀ l : List ℕ, l.Pairwise (· ≤ ·) →
      l = List.replicate (l.length - (l.filter (· != 0)).length) 0 ++ l.filter (· != 0) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hl
    rw [List.pairwise_cons] at hl
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hflt : (0 :: t).filter (· != 0) = t.filter (· != 0) := by simp
      have hlen : (t.filter (· != 0)).length ≤ t.length := List.length_filter_le _ _
      have hsub : t.length + 1 - (t.filter (· != 0)).length =
          (t.length - (t.filter (· != 0)).length) + 1 := by omega
      rw [hflt, List.length_cons, hsub, List.replicate_succ, List.cons_append]
      exact congrArg (0 :: ·) (ih hl.2)
    · have hflt : (a :: t).filter (· != 0) = a :: t :=
        List.filter_eq_self.mpr fun b hb ↦ by
          rcases List.mem_cons.mp hb with rfl | hbt
          · simp [ha.ne']
          · have hab := hl.1 b hbt; simp only [bne_iff_ne, ne_eq]; omega
      rw [hflt, Nat.sub_self, List.replicate_zero, List.nil_append]

private lemma sort_filter_ne_zero {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    ((l : Multiset ℕ).filter (· ≠ 0)).sort (· ≤ ·) = l.filter (· != 0) := by
  have hfun : (fun b : ℕ ↦ decide (b ≠ 0)) = (fun x : ℕ ↦ x != 0) :=
    funext fun x ↦ by cases x <;> simp
  have hflt : (l : Multiset ℕ).filter (· ≠ 0) = ↑(l.filter (· != 0)) := by
    rw [Multiset.filter_coe, hfun]
  rw [hflt]
  exact list_sort_coe_eq_self (hl.filter _)

/-- Subtracting `1` from every part yields a bijection between `m`-part super-distinct partitions
of `n` with parts `> 1` and `m`-part super-distinct partitions of `n - m` (when `m ≤ n`). -/
@[expose] def superDistinctGtOneShiftEquiv (n m : ℕ) (hm : m ≤ n) :
    {p : Nat.Partition n // p ∈ superDistinctsGtOne n ∧ p.parts.card = m} ≃
      {p : Nat.Partition (n - m) // p ∈ superDistincts (n - m) ∧ p.parts.card = m} where
  toFun p :=
    let hgt := (mem_superDistinctsGtOne.mp p.2.1).2
    let hsd := (mem_superDistinctsGtOne.mp p.2.1).1
    let q : (n - m).Partition :=
      { parts := p.1.parts.map (· - 1)
        parts_pos := fun hx ↦ by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
          have := hgt a ha; omega
        parts_sum := by
          have hadd : ∀ s : Multiset ℕ, (∀ a ∈ s, 1 < a) →
              (s.map (· - 1)).sum + s.card = s.sum := fun s hs ↦ by
            induction s using Multiset.induction with
            | empty => simp
            | cons a s ih =>
              simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
              have ha := hs a (Multiset.mem_cons_self a s)
              have ihs := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
              omega
          have h := hadd p.1.parts hgt
          rw [p.1.parts_sum, p.2.2] at h
          omega }
    have hq_sd : IsSuperDistinct q := by
      refine ⟨hsd.1.map_on fun a ha b hb hab ↦ ?_, fun b hb hb1 ↦ ?_⟩
      · have := hgt a ha; have := hgt b hb; omega
      · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
        obtain ⟨c, hc, hce⟩ := Multiset.mem_map.mp hb1
        have := hgt a ha; have := hgt c hc
        exact hsd.2 a ha ((by omega : c = a + 1) ▸ hc)
    ⟨q, mem_superDistincts.mpr hq_sd, by simp [q, p.2.2]⟩
  invFun q :=
    let hsd := mem_superDistincts.mp q.2.1
    let p : n.Partition :=
      { parts := q.1.parts.map (· + 1)
        parts_pos := fun hx ↦ by obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hx; omega
        parts_sum := by
          have hsum : (q.1.parts.map (· + 1)).sum = q.1.parts.sum + q.1.parts.card := by
            induction q.1.parts using Multiset.induction with
            | empty => simp
            | cons b s ih =>
              simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ih ⊢; omega
          rw [hsum, q.1.parts_sum, q.2.2, Nat.sub_add_cancel hm] }
    have hp_sd : IsSuperDistinct p := by
      refine ⟨hsd.1.map_on (fun _ _ _ _ h ↦ Nat.succ.inj h), fun a ha ha1 ↦ ?_⟩
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨c, hc, hce⟩ := Multiset.mem_map.mp ha1
      exact hsd.2 b hb ((by omega : c = b + 1) ▸ hc)
    have hp_gt : ∀ a ∈ p.parts, 1 < a := fun a ha ↦ by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
      have := q.1.parts_pos hb; omega
    ⟨p, mem_superDistinctsGtOne.mpr ⟨hp_sd, hp_gt⟩, by simp [p, q.2.2]⟩
  left_inv p := by
    have hgt := (mem_superDistinctsGtOne.mp p.2.1).2
    ext1; ext1
    change (p.1.parts.map (· - 1)).map (· + 1) = p.1.parts
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' p.1.parts]
    exact Multiset.map_congr rfl fun a ha ↦ by have := hgt a ha; dsimp; omega
  right_inv q := by
    ext1; ext1
    change (q.1.parts.map (· + 1)).map (· - 1) = q.1.parts
    rw [Multiset.map_map]; simp

@[simp]
theorem superDistinctGtOneShiftEquiv_apply_parts (n m : ℕ) (hm : m ≤ n)
    (p : {p : Nat.Partition n // p ∈ superDistinctsGtOne n ∧ p.parts.card = m}) :
    (superDistinctGtOneShiftEquiv n m hm p).1.parts = p.1.parts.map (· - 1) :=
  rfl

@[simp]
theorem superDistinctGtOneShiftEquiv_symm_apply_parts (n m : ℕ) (hm : m ≤ n)
    (q : {p : Nat.Partition (n - m) // p ∈ superDistincts (n - m) ∧ p.parts.card = m}) :
    ((superDistinctGtOneShiftEquiv n m hm).symm q).1.parts = q.1.parts.map (· + 1) :=
  rfl

private lemma superDistinct_sort_ge_staircase {n m : ℕ} {p : Nat.Partition n}
    (hsd : IsSuperDistinct p) (hcard : p.parts.card = m) (i : Fin m) :
    2 * i.1 + 1 ≤ (p.parts.sort (· ≤ ·))[i.1]'(by simp [hcard]) := by
  set l := p.parts.sort (· ≤ ·)
  have hlen : l.length = m := by simp [l, hcard]
  have h0_lt : 0 < l.length := by rw [hlen]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hpw : l.Pairwise (fun a b ↦ a + 2 ≤ b) := (isSuperDistinct_iff_pairwise_sort p).mp hsd
  have h0 : 1 ≤ l[0]'h0_lt :=
    p.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0_lt))
  have hlow := pairwise_add_two_le_step hpw i.1 0 i.1 h0_lt (by rw [hlen]; exact i.isLt) (by omega)
  change 2 * i.1 + 1 ≤ l[i.1]'(by rw [hlen]; exact i.isLt)
  omega

private lemma superDistinct_card_sq_le {n m : ℕ} {p : Nat.Partition n}
    (hsd : IsSuperDistinct p) (hcard : p.parts.card = m) : m ^ 2 ≤ n := by
  set l := p.parts.sort (· ≤ ·)
  have hlen : l.length = m := by simp [l, hcard]
  have hsum_fin : (∑ i : Fin m, l[i.1]'(by omega)) = n := by
    rw [sum_fin_list_eq_sum l m hlen, ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  rw [← sum_two_mul_add_one m, ← hsum_fin]
  exact Finset.sum_le_sum fun i _ ↦ superDistinct_sort_ge_staircase hsd hcard i

private lemma staircase_sub_sum {n m : ℕ} {p : Nat.Partition n}
    (hsd : IsSuperDistinct p) (hcard : p.parts.card = m) :
    (List.ofFn fun i : Fin m ↦
      (p.parts.sort (· ≤ ·))[i.1]'(by simp [hcard]) - (2 * i.1 + 1)).sum = n - m ^ 2 := by
  set l := p.parts.sort (· ≤ ·)
  have hlen : l.length = m := by simp [l, hcard]
  change (List.ofFn fun i : Fin m ↦ l[i.1]'(by rw [hlen]; exact i.isLt) - (2 * i.1 + 1)).sum =
    n - m ^ 2
  have hadd : (List.ofFn fun i : Fin m ↦
      l[i.1]'(by rw [hlen]; exact i.isLt) - (2 * i.1 + 1)).sum + m ^ 2 = n := by
    calc (List.ofFn fun i : Fin m ↦
          l[i.1]'(by rw [hlen]; exact i.isLt) - (2 * i.1 + 1)).sum + m ^ 2
        = (∑ i : Fin m, (l[i.1]'(by rw [hlen]; exact i.isLt) - (2 * i.1 + 1))) +
            ∑ i : Fin m, (2 * i.1 + 1) := by
          rw [List.sum_ofFn, sum_two_mul_add_one]
      _ = ∑ i : Fin m, ((l[i.1]'(by rw [hlen]; exact i.isLt) - (2 * i.1 + 1)) + (2 * i.1 + 1)) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin m, l[i.1]'(by rw [hlen]; exact i.isLt) := Finset.sum_congr rfl fun i _ ↦
          Nat.sub_add_cancel (superDistinct_sort_ge_staircase hsd hcard i)
      _ = n := by
          rw [sum_fin_list_eq_sum l m hlen, ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  omega

private lemma staircase_sub_pairwise {n m : ℕ} {p : Nat.Partition n}
    (hsd : IsSuperDistinct p) (hcard : p.parts.card = m) :
    (List.ofFn fun i : Fin m ↦
      (p.parts.sort (· ≤ ·))[i.1]'(by simp [hcard]) - (2 * i.1 + 1)).Pairwise (· ≤ ·) := by
  set l := p.parts.sort (· ≤ ·)
  have hlen : l.length = m := by simp [l, hcard]
  have hpw : l.Pairwise (fun a b ↦ a + 2 ≤ b) := (isSuperDistinct_iff_pairwise_sort p).mp hsd
  change (List.ofFn fun i : Fin m ↦ l[i.1]'(by rw [hlen]; exact i.isLt) - (2 * i.1 + 1)).Pairwise
    (· ≤ ·)
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
  have hstep := pairwise_add_two_le_step hpw (j - i) i j (by omega) (by omega) (by omega)
  have hi0 : 2 * i + 1 ≤ l[i]'(by omega) := superDistinct_sort_ge_staircase hsd hcard ⟨i, hi⟩
  omega

private lemma pad_list_pairwise {k m : ℕ} (η : Nat.Partition k) :
    (List.replicate (m - η.parts.card) 0 ++ η.parts.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
    Multiset.pairwise_sort _ _, fun a ha b _ ↦ ?_⟩
  rw [(List.mem_replicate.mp ha).2]
  exact Nat.zero_le b

/-- **Staircase bijection** for super-distinct partitions: when `m ^ 2 ≤ n`, `m`-part
super-distinct partitions of `n` are in bijection with partitions of `n - m ^ 2` having at most
`m` parts, via subtracting and adding the odd staircase `(1, 3, ..., 2m - 1)`. -/
@[expose] def superDistinctCardEquiv (n m : ℕ) (hm : m ^ 2 ≤ n) :
    {p : Nat.Partition n // p ∈ superDistincts n ∧ p.parts.card = m} ≃
      {η : Nat.Partition (n - m ^ 2) // η.parts.card ≤ m} where
  toFun p :=
    let l' : List ℕ := List.ofFn fun i : Fin m ↦
      (p.1.parts.sort (· ≤ ·))[i.1]'(by simp [p.2.2]) - (2 * i.1 + 1)
    let η := Nat.Partition.ofSums (n - m ^ 2) (l' : Multiset ℕ) (by
      simpa [l'] using staircase_sub_sum (mem_superDistincts.mp p.2.1) p.2.2)
    have hη_card : η.parts.card ≤ m := by
      calc η.parts.card ≤ (l' : Multiset ℕ).card :=
            Multiset.card_le_card (Multiset.filter_le _ _)
        _ = m := by simp [l']
    ⟨η, hη_card⟩
  invFun η :=
    let l' : List ℕ := List.replicate (m - η.1.parts.card) 0 ++ η.1.parts.sort (· ≤ ·)
    have hl'_len : l'.length = m := by
      simp only [l', List.length_append, List.length_replicate, Multiset.length_sort]
      exact Nat.sub_add_cancel η.2
    let l : List ℕ := List.ofFn fun i : Fin m ↦ l'[i.1]'(by omega) + (2 * i.1 + 1)
    let p : Nat.Partition n :=
      { parts := (l : Multiset ℕ)
        parts_pos := fun hx ↦ by
          simp only [l, Multiset.mem_coe, List.mem_ofFn] at hx
          obtain ⟨i, rfl⟩ := hx; omega
        parts_sum := by
          have hl'_sum : l'.sum = n - m ^ 2 := by
            simp only [l', List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero, zero_add]
            rw [← Multiset.sum_coe, Multiset.sort_eq, η.1.parts_sum]
          calc ((l : Multiset ℕ).sum)
              = (∑ i : Fin m, l'[i.1]'(by omega)) + ∑ i : Fin m, (2 * i.1 + 1) := by
                simp only [l, Multiset.sum_coe, List.sum_ofFn, Finset.sum_add_distrib]
            _ = l'.sum + m ^ 2 := by rw [sum_fin_list_eq_sum l' m hl'_len, sum_two_mul_add_one]
            _ = n := by rw [hl'_sum, Nat.sub_add_cancel hm] }
    have hp_sd : IsSuperDistinct p := by
      have hl_pw : l.Pairwise (fun a b ↦ a + 2 ≤ b) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [l, List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
        have hpw : l'.Pairwise (· ≤ ·) := pad_list_pairwise (m := m) η.1
        rw [List.pairwise_iff_getElem] at hpw
        have hle := hpw i j (by rw [hl'_len]; exact hi) (by rw [hl'_len]; exact hj) hij
        omega
      have hl_sort : p.parts.sort (· ≤ ·) = l :=
        list_sort_coe_eq_self (hl_pw.imp fun h ↦ by omega)
      exact (isSuperDistinct_iff_pairwise_sort p).mpr (by rw [hl_sort]; exact hl_pw)
    ⟨p, mem_superDistincts.mpr hp_sd, by simp [p, l]⟩
  left_inv p := by
    ext1; apply Nat.Partition.ext
    have hsd : IsSuperDistinct p.1 := mem_superDistincts.mp p.2.1
    set l' : List ℕ := List.ofFn fun i : Fin m ↦
      (p.1.parts.sort (· ≤ ·))[i.1]'(by simp [p.2.2]) - (2 * i.1 + 1)
    have hl'_pw : l'.Pairwise (· ≤ ·) := staircase_sub_pairwise hsd p.2.2
    have hl'_len : l'.length = m := by simp [l']
    set η := Nat.Partition.ofSums (n - m ^ 2) (l' : Multiset ℕ)
      (by simpa [l'] using staircase_sub_sum hsd p.2.2)
    have hη_card : η.parts.card ≤ m := by
      calc η.parts.card ≤ (l' : Multiset ℕ).card :=
            Multiset.card_le_card (Multiset.filter_le _ _)
        _ = m := hl'_len
    have hrec : List.replicate (m - η.parts.card) 0 ++ η.parts.sort (· ≤ ·) = l' := by
      have hsort : η.parts.sort (· ≤ ·) = l'.filter (· != 0) := sort_filter_ne_zero hl'_pw
      have hcard_eq : η.parts.card = (l'.filter (· != 0)).length := by
        rw [← Multiset.length_sort (r := (· ≤ ·)), hsort]
      rw [hsort, hcard_eq, ← hl'_len]
      exact (eq_replicate_zero_append_filter_ne_zero l' hl'_pw).symm
    have hlist : (List.ofFn fun i : Fin m ↦
        (List.replicate (m - η.parts.card) 0 ++ η.parts.sort (· ≤ ·))[i.1]'(by
          simp only [List.length_append, List.length_replicate, Multiset.length_sort]
          omega) + (2 * i.1 + 1)) = p.1.parts.sort (· ≤ ·) := by
      refine List.ext_getElem (by simp [p.2.2]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.length_ofFn] at hi₁
      simp only [List.getElem_ofFn]
      have hget : (List.replicate (m - η.parts.card) 0 ++ η.parts.sort (· ≤ ·))[i]'(by
          simp only [List.length_append, List.length_replicate, Multiset.length_sort]
          omega) = l'[i]'(by omega) := by congr 1
      rw [hget]
      simp only [l', List.getElem_ofFn]
      exact Nat.sub_add_cancel (superDistinct_sort_ge_staircase hsd p.2.2 ⟨i, hi₁⟩)
    change (↑(List.ofFn fun i : Fin m ↦
      (List.replicate (m - η.parts.card) 0 ++ η.parts.sort (· ≤ ·))[i.1]'(by
        simp only [List.length_append, List.length_replicate, Multiset.length_sort]
        omega) + (2 * i.1 + 1)) : Multiset ℕ) = p.1.parts
    rw [hlist, Multiset.sort_eq]
  right_inv η := by
    ext1; apply Nat.Partition.ext
    set l' : List ℕ := List.replicate (m - η.1.parts.card) 0 ++ η.1.parts.sort (· ≤ ·)
    have hl'_len : l'.length = m := by
      simp only [l', List.length_append, List.length_replicate, Multiset.length_sort]
      exact Nat.sub_add_cancel η.2
    set l : List ℕ := List.ofFn fun i : Fin m ↦ l'[i.1]'(by omega) + (2 * i.1 + 1)
    have hl_pw : l.Pairwise (· ≤ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [l, List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
      have hpw : l'.Pairwise (· ≤ ·) := pad_list_pairwise (m := m) η.1
      rw [List.pairwise_iff_getElem] at hpw
      have hle := hpw i j (by rw [hl'_len]; exact hi) (by rw [hl'_len]; exact hj) hij
      omega
    have hl_sort : (l : Multiset ℕ).sort (· ≤ ·) = l := list_sort_coe_eq_self hl_pw
    have hl'_rec : (List.ofFn fun i : Fin m ↦
        ((l : Multiset ℕ).sort (· ≤ ·))[i.1]'(by rw [hl_sort]; simp [l]) - (2 * i.1 + 1)) = l' := by
      refine List.ext_getElem (by simp [hl'_len]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn]
      have hget : ((l : Multiset ℕ).sort (· ≤ ·))[i]'(by
          rw [hl_sort]; simp only [l, List.length_ofFn]; exact hi₂.trans_eq hl'_len) =
          l[i]'(by simp only [l, List.length_ofFn]; exact hi₂.trans_eq hl'_len) := by congr 1
      rw [hget]
      simp only [l, List.getElem_ofFn, Nat.add_sub_cancel]
    change (((List.ofFn fun i : Fin m ↦
        ((l : Multiset ℕ).sort (· ≤ ·))[i.1]'(by rw [hl_sort]; simp [l]) - (2 * i.1 + 1)) :
        Multiset ℕ).filter (· ≠ 0)) = η.1.parts
    rw [hl'_rec, ← Multiset.coe_add, Multiset.filter_add]
    have hz : (↑(List.replicate (m - η.1.parts.card) 0) : Multiset ℕ).filter (· ≠ 0) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro x hx
      simp only [Multiset.mem_coe, List.mem_replicate] at hx
      simp [hx.2]
    rw [hz, zero_add, Multiset.sort_eq,
      Multiset.filter_eq_self.mpr fun a ha ↦ (η.1.parts_pos ha).ne']

/-- When `n < m ^ 2`, there is no super-distinct partition of `n` with `m` parts. -/
theorem isEmpty_superDistinct_card_of_lt {n m : ℕ} (hm : n < m ^ 2) :
    IsEmpty {p : Nat.Partition n // p ∈ superDistincts n ∧ p.parts.card = m} :=
  ⟨fun ⟨_p, hp, hcard⟩ ↦ (superDistinct_card_sq_le (mem_superDistincts.mp hp) hcard).not_gt hm⟩

/-- When `n < m ^ 2 + m`, there is no super-distinct partition of `n` with `m` parts all `> 1`. -/
theorem isEmpty_superDistinctGtOne_card_of_lt {n m : ℕ} (hm : n < m ^ 2 + m) :
    IsEmpty {p : Nat.Partition n // p ∈ superDistinctsGtOne n ∧ p.parts.card = m} := by
  refine ⟨fun ⟨p, hp, hcard⟩ ↦ ?_⟩
  have hmn : m ≤ n := hcard ▸ p.card_parts_le
  let q := superDistinctGtOneShiftEquiv n m hmn ⟨p, hp, hcard⟩
  have hle := superDistinct_card_sq_le (mem_superDistincts.mp q.2.1) q.2.2
  omega

/-- Fiber cardinality for super-distinct partitions of `n` with `m` parts. -/
theorem card_superDistincts_filter_parts_card (n m : ℕ) :
    #(superDistincts n |>.filter fun p ↦ p.parts.card = m) =
      if m ^ 2 ≤ n then #(Finset.univ.filter fun η : (n - m ^ 2).Partition ↦ η.parts.card ≤ m)
      else 0 := by
  split_ifs with hm
  · rw [← Fintype.card_coe]
    have h1 : Fintype.card {p ∈ superDistincts n | p.parts.card = m} =
        Fintype.card {p : Nat.Partition n // p ∈ superDistincts n ∧ p.parts.card = m} :=
      Fintype.card_congr
        { toFun := fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_filter.mp hp⟩
          invFun := fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_filter.mpr hp⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [h1, Fintype.card_congr (superDistinctCardEquiv n m hm), Fintype.card_subtype]
  · have hE : IsEmpty {p : Nat.Partition n // p ∈ superDistincts n ∧ p.parts.card = m} :=
      isEmpty_superDistinct_card_of_lt (lt_of_not_ge hm)
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun p hp ↦ hE.false ⟨p, Finset.mem_filter.mp hp⟩

/-- Fiber cardinality for super-distinct partitions of `n` with `m` parts all `> 1`. -/
theorem card_superDistinctsGtOne_filter_parts_card (n m : ℕ) :
    #(superDistinctsGtOne n |>.filter fun p ↦ p.parts.card = m) =
      if m ^ 2 + m ≤ n then
        #(Finset.univ.filter fun η : (n - (m ^ 2 + m)).Partition ↦ η.parts.card ≤ m)
      else 0 := by
  split_ifs with hm
  · have hmn : m ≤ n := by nlinarith
    have h1 : Fintype.card {p ∈ superDistinctsGtOne n | p.parts.card = m} =
        Fintype.card {p : Nat.Partition n // p ∈ superDistinctsGtOne n ∧ p.parts.card = m} :=
      Fintype.card_congr
        { toFun := fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_filter.mp hp⟩
          invFun := fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_filter.mpr hp⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    have h2 : Fintype.card {p ∈ superDistincts (n - m) | p.parts.card = m} =
        Fintype.card {p : Nat.Partition (n - m) //
          p ∈ superDistincts (n - m) ∧ p.parts.card = m} :=
      Fintype.card_congr
        { toFun := fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_filter.mp hp⟩
          invFun := fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_filter.mpr hp⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hshift :
        #(superDistinctsGtOne n |>.filter fun p ↦ p.parts.card = m) =
          #(superDistincts (n - m) |>.filter fun p ↦ p.parts.card = m) := by
      rw [← Fintype.card_coe, ← Fintype.card_coe, h1, h2]
      exact Fintype.card_congr (superDistinctGtOneShiftEquiv n m hmn)
    rw [hshift, card_superDistincts_filter_parts_card, ite_eq_left (by omega : m ^ 2 ≤ n - m),
      show n - m - m ^ 2 = n - (m ^ 2 + m) by omega]
  · have hE : IsEmpty {p : Nat.Partition n // p ∈ superDistinctsGtOne n ∧ p.parts.card = m} :=
      isEmpty_superDistinctGtOne_card_of_lt (lt_of_not_ge hm)
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun p hp ↦ hE.false ⟨p, Finset.mem_filter.mp hp⟩

/-- Bound on the number of parts of a partition in `superDistinctsGtOne n`. -/
theorem mem_range_superDistinctsGtOne_parts_card {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ superDistinctsGtOne n) :
    p.parts.card ∈ (Finset.range (n + 1)).filter (fun m ↦ m ^ 2 + m ≤ n) := by
  rw [Finset.mem_filter, Finset.mem_range]
  have hmn : p.parts.card ≤ n := p.card_parts_le
  let q := superDistinctGtOneShiftEquiv n p.parts.card hmn ⟨p, hp, rfl⟩
  have hsq := superDistinct_card_sq_le (mem_superDistincts.mp q.2.1) q.2.2
  exact ⟨Nat.lt_succ_of_le hmn, by omega⟩

/-- Staircase decomposition identity for `(superDistincts n).card`. -/
theorem card_superDistincts_eq_sum (n : ℕ) :
    (superDistincts n).card =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ m ^ 2 ≤ n),
        #(Finset.univ.filter fun η : (n - m ^ 2).Partition ↦ η.parts.card ≤ m) := by
  have hmaps : ∀ p ∈ superDistincts n,
      p.parts.card ∈ (Finset.range (n + 1)).filter (fun m ↦ m ^ 2 ≤ n) := fun p hp ↦ by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le p.card_parts_le,
      superDistinct_card_sq_le (mem_superDistincts.mp hp) rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [card_superDistincts_filter_parts_card, ite_eq_left (Finset.mem_filter.mp hm).2]

/-- Staircase decomposition identity for `(superDistinctsGtOne n).card`. -/
theorem card_superDistinctsGtOne_eq_sum (n : ℕ) :
    (superDistinctsGtOne n).card =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ m ^ 2 + m ≤ n),
        #(Finset.univ.filter fun η : (n - (m ^ 2 + m)).Partition ↦ η.parts.card ≤ m) := by
  rw [Finset.card_eq_sum_card_fiberwise fun _ hp ↦ mem_range_superDistinctsGtOne_parts_card hp]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [card_superDistinctsGtOne_filter_parts_card, ite_eq_left (Finset.mem_filter.mp hm).2]

/-- Bound on the number of parts of a partition in `superDistincts n`. -/
theorem mem_range_superDistincts_parts_card {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ superDistincts n) :
    p.parts.card ∈ (Finset.range (n + 1)).filter (fun m ↦ m ^ 2 ≤ n) := by
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le p.card_parts_le,
    superDistinct_card_sq_le (mem_superDistincts.mp hp) rfl⟩

end StaircaseBijections

end PaperLib.Nat.Partition
