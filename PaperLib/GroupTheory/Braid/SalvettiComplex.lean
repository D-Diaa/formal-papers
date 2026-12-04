module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The De Concini–Salvetti Cochain Complex for Artin Braid Groups

This module formalizes the finite combinatorial cochain complex $C_{\mathrm{Sal}}^\bullet(n; R)$
of Salvetti (1994), De Concini–Salvetti (1996), and De Concini–Procesi–Salvetti (2001) computing
the cohomology of Artin's braid groups $\mathcal{B}_n$ over any commutative ring $R$, together with
the cochain restriction map $\pi_n \colon C_{\mathrm{Sal}}^\bullet(n + 1; R) \to
C_{\mathrm{Sal}}^\bullet(n; R)$ dual to the parabolic cellular inclusion
$\mathrm{Sal}(A_{n-1}) \hookrightarrow \mathrm{Sal}(A_n)$.

## References

- M. Salvetti, "The homotopy type of Artin groups", *Math. Res. Lett.* **1** (1994), no. 5,
  565–577, Theorem 1 (DOI: `10.4310/MRL.1994.v1.n5.a5`).
- C. De Concini and M. Salvetti, "Cohomology of Artin groups", *Math. Res. Lett.* **3** (1996),
  no. 2, 293–297, Theorem 1 (DOI: `10.4310/MRL.1996.v3.n2.a13`).
- C. De Concini, C. Procesi, and M. Salvetti, "Arithmetic properties of the cohomology of braid
  groups", *Topology* **40** (2001), no. 4, 739–751, Section 1
  (DOI: `10.1016/S0040-9383(99)00081-6`).
-/

public section

universe u

namespace PaperLib

namespace BraidGroup

/-! ### 1. Compositions, De Concini–Salvetti Weights, and Split/Merge Operations -/

/-- The De Concini–Salvetti merge weight $w(a, b)$: $0$ when both $a$ and $b$ are odd, and
$\binom{\lfloor (a + b) / 2 \rfloor}{\lfloor a / 2 \rfloor}$ otherwise. -/
def salvettiWeight (a b : ℕ) : ℕ :=
  if Odd a ∧ Odd b then 0 else Nat.choose ((a + b) / 2) (a / 2)

/-- Unfolding lemma for `salvettiWeight`. -/
theorem salvettiWeight_def (a b : ℕ) :
    salvettiWeight a b = if Odd a ∧ Odd b then 0 else Nat.choose ((a + b) / 2) (a / 2) := by
  rfl

/-- Strict associativity of `salvettiWeight`:
$w(a, b) \, w(a + b, c) = w(b, c) \, w(a, b + c)$. -/
theorem salvettiWeight_assoc (a b c : ℕ) :
    salvettiWeight a b * salvettiWeight (a + b) c =
      salvettiWeight b c * salvettiWeight a (b + c) := by
  have hchoose : ∀ x y z : ℕ,
      Nat.choose (x + y) x * Nat.choose (x + y + z) (x + y) =
        Nat.choose (y + z) y * Nat.choose (x + (y + z)) x := by
    intro x y z
    have hL := Nat.choose_mul (n := x + y + z) (k := x + y) (s := x) (by omega)
    have hs1 : x + y + z - x = y + z := by omega
    have hs2 : x + y - x = y := by omega
    have hEq : x + y + z = x + (y + z) := by omega
    rw [hs1, hs2] at hL
    rw [← hEq, mul_comm (Nat.choose (x + y) x), hL, mul_comm]
  unfold salvettiWeight
  have ha_iff : Odd a ↔ a % 2 = 1 := Nat.odd_iff
  have hb_iff : Odd b ↔ b % 2 = 1 := Nat.odd_iff
  have hc_iff : Odd c ↔ c % 2 = 1 := Nat.odd_iff
  have hab_iff : Odd (a + b) ↔ (a + b) % 2 = 1 := Nat.odd_iff
  have hbc_iff : Odd (b + c) ↔ (b + c) % 2 = 1 := Nat.odd_iff
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> by_cases hc : c % 2 = 1
  · simp [ha_iff, hb_iff, hc_iff, ha, hb, hc]
  · have h1 : (b + c) % 2 = 1 := by omega
    simp [ha_iff, hb_iff, hc_iff, hbc_iff, ha, hb, hc, h1]
  · have h1 : (a + b) % 2 = 1 := by omega
    have h2 : (b + c) % 2 = 1 := by omega
    simp [ha_iff, hb_iff, hc_iff, hab_iff, hbc_iff, ha, hb, hc, h1, h2]
  · have h1 : ¬ (b + c) % 2 = 1 := by omega
    have hab : (a + b) / 2 = a / 2 + b / 2 := by omega
    have hbc : (b + c) / 2 = b / 2 + c / 2 := by omega
    have habc1 : (a + b + c) / 2 = a / 2 + b / 2 + c / 2 := by omega
    have habc2 : (a + (b + c)) / 2 = a / 2 + (b / 2 + c / 2) := by omega
    simp only [ha_iff, hb_iff, hc_iff, hbc_iff, ha, hb, hc, h1, and_false, ↓reduceIte,
      hab, hbc, habc1, habc2]
    exact hchoose (a / 2) (b / 2) (c / 2)
  · have h1 : (a + b) % 2 = 1 := by omega
    simp [ha_iff, hb_iff, hc_iff, hab_iff, ha, hb, hc, h1]
  · have hab : (a + b) / 2 = a / 2 + b / 2 := by omega
    have hbc : (b + c) / 2 = b / 2 + c / 2 := by omega
    have habc1 : (a + b + c) / 2 = a / 2 + b / 2 + c / 2 := by omega
    have habc2 : (a + (b + c)) / 2 = a / 2 + (b / 2 + c / 2) := by omega
    simp only [ha_iff, hb_iff, hc_iff, ha, hb, hc, and_false, false_and, ↓reduceIte,
      hab, hbc, habc1, habc2]
    exact hchoose (a / 2) (b / 2) (c / 2)
  · have h1 : ¬ (a + b) % 2 = 1 := by omega
    have hab : (a + b) / 2 = a / 2 + b / 2 := by omega
    have hbc : (b + c) / 2 = b / 2 + c / 2 := by omega
    have habc1 : (a + b + c) / 2 = a / 2 + b / 2 + c / 2 := by omega
    have habc2 : (a + (b + c)) / 2 = a / 2 + (b / 2 + c / 2) := by omega
    simp only [ha_iff, hb_iff, hc_iff, hab_iff, ha, hb, hc, h1, and_false, false_and, ↓reduceIte,
      hab, hbc, habc1, habc2]
    exact hchoose (a / 2) (b / 2) (c / 2)
  · have h1 : ¬ (a + b) % 2 = 1 := by omega
    have h2 : ¬ (b + c) % 2 = 1 := by omega
    have hab : (a + b) / 2 = a / 2 + b / 2 := by omega
    have hbc : (b + c) / 2 = b / 2 + c / 2 := by omega
    have habc1 : (a + b + c) / 2 = a / 2 + b / 2 + c / 2 := by omega
    have habc2 : (a + (b + c)) / 2 = a / 2 + (b / 2 + c / 2) := by omega
    simp only [ha_iff, hb_iff, hc_iff, hab_iff, hbc_iff, ha, hb, hc, h1, h2, false_and,
      ↓reduceIte, hab, hbc, habc1, habc2]
    exact hchoose (a / 2) (b / 2) (c / 2)

/-- Finite enumeration of all length-`r` compositions of `n` into positive integers. -/
def salvettiComps : ℕ → ℕ → Finset (List ℕ)
  | n, 0 => if n = 0 then {[]} else ∅
  | n, r + 1 =>
    (Finset.Icc 1 n).biUnion fun a ↦ (salvettiComps (n - a) r).image (a :: ·)

/-- Membership in `salvettiComps n r` characterizes length-`r` positive compositions of `n`. -/
theorem mem_salvettiComps_iff (n r : ℕ) (c : List ℕ) :
    c ∈ salvettiComps n r ↔ (∀ a ∈ c, 1 ≤ a) ∧ c.sum = n ∧ c.length = r := by
  induction r generalizing n c with
  | zero =>
    unfold salvettiComps
    constructor
    · intro h
      split_ifs at h with hn
      · subst hn
        simp only [Finset.mem_singleton] at h
        subst h; simp
      · simp at h
    · rintro ⟨_, hsum, hlen⟩
      have hc : c = [] := List.eq_nil_of_length_eq_zero hlen
      subst hc
      simp only [List.sum_nil] at hsum
      subst hsum; simp
  | succ r ih =>
    unfold salvettiComps
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨ha1, han⟩, t, ht, rfl⟩
      obtain ⟨hpos, hsum, hlen⟩ := (ih (n - a) t).mp ht
      refine ⟨?_, ?_, by simp [hlen]⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ha1
        · exact hpos x hx
      · simp only [List.sum_cons, hsum]; omega
    · rintro ⟨hpos, hsum, hlen⟩
      cases c with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.sum_cons, List.length_cons, Nat.add_right_cancel_iff] at hsum hlen
        have ha1 : 1 ≤ a := hpos a (by simp)
        have han : a ≤ n := by omega
        refine ⟨a, ⟨ha1, han⟩, t, (ih (n - a) t).mpr ⟨?_, by omega, hlen⟩, rfl⟩
        intro x hx
        exact hpos x (by simp [hx])

/-- Basis elements of the degree-`k` Salvetti cochain group for `n` strands: ordered compositions
of `n` into `n - k` positive parts. -/
abbrev SalvettiComp (n k : ℕ) : Type :=
  { c : List ℕ // (∀ a ∈ c, 1 ≤ a) ∧ c.sum = n ∧ c.length + k = n }

instance instFintypeSalvettiComp (n k : ℕ) : Fintype (SalvettiComp n k) :=
  let s : Finset (SalvettiComp n k) :=
    if hkn : k ≤ n then
      (salvettiComps n (n - k)).attach.map
        ⟨fun x ↦ ⟨x.1, by
            have hx := (mem_salvettiComps_iff n (n - k) x.1).mp x.2
            exact ⟨hx.1, hx.2.1, by omega⟩⟩,
         fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    else ∅
  ⟨s, fun c ↦ by
    have hkn : k ≤ n := by have := c.2.2.2; omega
    simp only [s, hkn, ↓reduceDIte, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨c.1, (mem_salvettiComps_iff n (n - k) c.1).mpr ⟨c.2.1, c.2.2.1, by omega⟩, rfl⟩⟩

/-- For `1 ≤ n` and `n ≤ k`, there are no degree-`k` Salvetti compositions of `n`. -/
theorem isEmpty_salvettiComp_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    IsEmpty (SalvettiComp n k) := by
  refine ⟨fun c ↦ ?_⟩
  have hlen : c.1.length = 0 := by have := c.2.2.2; omega
  have hnil : c.1 = [] := List.eq_nil_of_length_eq_zero hlen
  have hsum := c.2.2.1
  rw [hnil, List.sum_nil] at hsum
  omega

private theorem getD_eq_getElem {l : List ℕ} {t : ℕ} (ht : t < l.length) :
    l.getD t 0 = l[t] := by
  simp [List.getD_eq_getElem?_getD, ht]

/-- Split the `t`-th entry of a list `l` into `a` and `l[t] - a`. -/
def splitList (l : List ℕ) (t a : ℕ) : List ℕ :=
  l.take t ++ [a, l.getD t 0 - a] ++ l.drop (t + 1)

/-- Length of `splitList l t a` when `t < l.length`. -/
theorem length_splitList {l : List ℕ} {t a : ℕ} (ht : t < l.length) :
    (splitList l t a).length = l.length + 1 := by
  unfold splitList
  simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
    List.length_drop]
  omega

private theorem sum_splitList {l : List ℕ} {t a : ℕ} (ht : t < l.length) (ha : a ≤ l[t]) :
    (splitList l t a).sum = l.sum := by
  unfold splitList
  have hget : l.getD t 0 = l[t] := getD_eq_getElem ht
  have hsplit : l = l.take t ++ [l[t]] ++ l.drop (t + 1) := by
    have h1 := List.take_append_drop t l
    have h2 : l.drop t = l[t] :: l.drop (t + 1) := List.drop_eq_getElem_cons ht
    rw [h2] at h1
    rw [List.append_assoc]
    exact h1.symm
  conv_rhs => rw [hsplit]
  simp only [List.sum_append, List.sum_cons, List.sum_nil, hget]
  omega

private theorem mem_splitList_pos {l : List ℕ} {t a : ℕ} (hpos : ∀ x ∈ l, 1 ≤ x)
    (ht : t < l.length) (ha1 : 1 ≤ a) (ha2 : a < l[t]) :
    ∀ x ∈ splitList l t a, 1 ≤ x := by
  intro x hx
  unfold splitList at hx
  have hget : l.getD t 0 = l[t] := getD_eq_getElem ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hget] at hx
  rcases hx with (hx | rfl | rfl) | hx
  · exact hpos x (List.mem_of_mem_take hx)
  · exact ha1
  · omega
  · exact hpos x (List.mem_of_mem_drop hx)

/-- Entries of `splitList l t a` strictly before index `t` agree with `l`. -/
theorem getElem_splitList_lt {l : List ℕ} {t a i : ℕ} (hi : i < t)
    (h1 : i < (splitList l t a).length) (h2 : i < l.length) :
    (splitList l t a)[i] = l[i] := by
  simp only [splitList, List.append_assoc, List.getElem_append_left
    (show i < (l.take t).length by simp; omega), List.getElem_take]

/-- Entry `t` of `splitList l t a` is `a`. -/
theorem getElem_splitList_eq {l : List ℕ} {t a : ℕ} (ht : t < l.length) :
    (splitList l t a)[t]'(by rw [length_splitList ht]; omega) = a := by
  have htk : (l.take t).length = t := by simp; omega
  have hle : (l.take t).length ≤ t := by omega
  simp [splitList, List.append_assoc, List.getElem_append_right hle, htk]

/-- Entry `t + 1` of `splitList l t a` is `l[t] - a`. -/
theorem getElem_splitList_succ {l : List ℕ} {t a : ℕ} (ht : t < l.length) :
    (splitList l t a)[t + 1]'(by rw [length_splitList ht]; omega) = l[t] - a := by
  have htk : (l.take t).length = t := by simp; omega
  have hle : (l.take t).length ≤ t + 1 := by omega
  have hsub : t + 1 - t = 1 := by omega
  have hget : l.getD t 0 = l[t] := getD_eq_getElem ht
  simp only [splitList, List.append_assoc, List.getElem_append_right hle, htk, hsub,
    List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, hget]

/-- Entries of `splitList l t a` strictly after `t + 1` are shifted entries of `l`. -/
theorem getElem_splitList_gt {l : List ℕ} {t a i : ℕ} (ht : t < l.length)
    (hi : t + 1 < i) (h1 : i < (splitList l t a).length) :
    (splitList l t a)[i] = l[i - 1]'(by rw [length_splitList ht] at h1; omega) := by
  have hlen1 : (l.take t ++ [a, l.getD t 0 - a]).length = t + 2 := by simp; omega
  simp only [splitList, List.getElem_append_right (show (l.take t ++ [a, l.getD t 0 - a]).length ≤ i
    by omega), hlen1, List.getElem_drop]
  congr 1; omega

/-- Splitting the `t`-th entry of a degree-`(k + 1)` Salvetti composition into `(a, c[t] - a)`
produces a degree-`k` Salvetti composition. -/
def splitComp {n k : ℕ} (c : SalvettiComp n (k + 1)) (t : ℕ) (ht : t < c.1.length)
    (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < c.1[t]) : SalvettiComp n k :=
  ⟨splitList c.1 t a,
   mem_splitList_pos c.2.1 ht ha1 ha2,
   by rw [sum_splitList ht (Nat.le_of_lt ha2), c.2.2.1],
   by rw [length_splitList ht]; have := c.2.2.2; omega⟩

/-- Underlying list of `splitComp`. -/
@[simp]
theorem coe_splitComp {n k : ℕ} (c : SalvettiComp n (k + 1)) (t : ℕ) (ht : t < c.1.length)
    (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < c.1[t]) :
    (splitComp c t ht a ha1 ha2).1 = splitList c.1 t a := by
  rfl

/-- Merging entries `t` and `t + 1` of a list `l`. -/
def mergeList (l : List ℕ) (t : ℕ) : List ℕ :=
  l.take t ++ [l.getD t 0 + l.getD (t + 1) 0] ++ l.drop (t + 2)

/-- Merging entries `t` and `t + 1` of a degree-`k` Salvetti composition produces a
degree-`(k + 1)` Salvetti composition. -/
def mergeComp {n k : ℕ} (c : SalvettiComp n k) (t : ℕ) (ht : t + 1 < c.1.length) :
    SalvettiComp n (k + 1) :=
  ⟨mergeList c.1 t, by
    intro x hx
    unfold mergeList at hx
    have hg0 : c.1.getD t 0 = c.1[t] := getD_eq_getElem (by omega)
    have hg1 : c.1.getD (t + 1) 0 = c.1[t + 1] := getD_eq_getElem ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hg0, hg1] at hx
    rcases hx with (hx | rfl) | hx
    · exact c.2.1 x (List.mem_of_mem_take hx)
    · have := c.2.1 c.1[t] (List.getElem_mem (by omega)); omega
    · exact c.2.1 x (List.mem_of_mem_drop hx), by
    unfold mergeList
    have hg0 : c.1.getD t 0 = c.1[t] := getD_eq_getElem (by omega)
    have hg1 : c.1.getD (t + 1) 0 = c.1[t + 1] := getD_eq_getElem ht
    have hsplit : c.1 = c.1.take t ++ [c.1[t], c.1[t + 1]] ++ c.1.drop (t + 2) := by
      have h1 := List.take_append_drop t c.1
      have h2 : c.1.drop t = c.1[t] :: c.1.drop (t + 1) := List.drop_eq_getElem_cons (by omega)
      have h3 : c.1.drop (t + 1) = c.1[t + 1] :: c.1.drop (t + 2) := List.drop_eq_getElem_cons ht
      rw [h2, h3] at h1
      rw [List.append_assoc]
      exact h1.symm
    have hsum := c.2.2.1
    conv_rhs => rw [← hsum, hsplit]
    simp only [List.sum_append, List.sum_cons, List.sum_nil, hg0, hg1, add_zero, add_assoc], by
    unfold mergeList
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
      List.length_drop]
    have := c.2.2.2; omega⟩

/-- Splitting a merged composition at the merge index with the original left part recovers the
original composition. -/
theorem splitList_mergeList {l : List ℕ} {t : ℕ} (ht : t + 1 < l.length) :
    splitList (mergeList l t) t l[t] = l := by
  have hg0 : l.getD t 0 = l[t] := getD_eq_getElem (by omega)
  have hg1 : l.getD (t + 1) 0 = l[t + 1] := getD_eq_getElem ht
  have hlen : (mergeList l t).length = l.length - 1 := by
    unfold mergeList; simp; omega
  have hlt : t < (mergeList l t).length := by omega
  have hgetm : (mergeList l t).getD t 0 = l[t] + l[t + 1] := by
    rw [getD_eq_getElem hlt]
    have htk : (l.take t).length = t := by simp; omega
    have hle : (l.take t).length ≤ t := by omega
    simp only [mergeList, List.append_assoc, List.getElem_append_right hle, htk, Nat.sub_self,
      List.cons_append, List.getElem_cons_zero, hg0, hg1]
  have htake : (mergeList l t).take t = l.take t := by
    unfold mergeList
    rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take,
      Nat.min_self]
  have hdrop : (mergeList l t).drop (t + 1) = l.drop (t + 2) := by
    unfold mergeList
    have hlen1 : (l.take t ++ [l.getD t 0 + l.getD (t + 1) 0]).length = t + 1 := by simp; omega
    rw [List.drop_append, hlen1, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [splitList, htake, hdrop, hgetm, Nat.add_sub_cancel_left]
  have h1 := List.take_append_drop t l
  have h2 : l.drop t = l[t] :: l.drop (t + 1) := List.drop_eq_getElem_cons (by omega)
  have h3 : l.drop (t + 1) = l[t + 1] :: l.drop (t + 2) := List.drop_eq_getElem_cons ht
  rw [h2, h3] at h1
  rw [List.append_assoc]
  exact h1

/-- Underlying list of `mergeComp`. -/
@[simp]
theorem coe_mergeComp {n k : ℕ} (c : SalvettiComp n k) (t : ℕ) (ht : t + 1 < c.1.length) :
    (mergeComp c t ht).1 = mergeList c.1 t := by
  rfl

/-- Length of `mergeList l t` when `t + 1 < l.length`. -/
theorem mergeList_length {l : List ℕ} {t : ℕ} (ht : t + 1 < l.length) :
    (mergeList l t).length = l.length - 1 := by
  unfold mergeList; simp; omega

/-- Entries of `mergeList l t` before `t` agree with `l`. -/
theorem getElem_mergeList_lt {l : List ℕ} {t i : ℕ} (hi : i < t)
    (h1 : i < (mergeList l t).length) (h2 : i < l.length) :
    (mergeList l t)[i] = l[i] := by
  simp only [mergeList, List.append_assoc,
    List.getElem_append_left (show i < (l.take t).length by simp; omega), List.getElem_take]

/-- Entry `t` of `mergeList l t` is `l[t] + l[t + 1]`. -/
theorem getElem_mergeList_eq {l : List ℕ} {t : ℕ} (ht : t + 1 < l.length) :
    (mergeList l t)[t]'(by rw [mergeList_length ht]; omega) = l[t] + l[t + 1] := by
  have htk : (l.take t).length = t := by simp; omega
  have hle : (l.take t).length ≤ t := by omega
  have hg0 : l.getD t 0 = l[t] := getD_eq_getElem (by omega)
  have hg1 : l.getD (t + 1) 0 = l[t + 1] := getD_eq_getElem ht
  simp only [mergeList, List.append_assoc, List.getElem_append_right hle, htk, Nat.sub_self,
    List.cons_append, List.getElem_cons_zero, hg0, hg1]

/-- Entries of `mergeList l t` after `t` are shifted entries of `l`. -/
theorem getElem_mergeList_gt {l : List ℕ} {t i : ℕ} (ht : t + 1 < l.length)
    (hi : t < i) (h1 : i < (mergeList l t).length) :
    (mergeList l t)[i] = l[i + 1]'(by rw [mergeList_length ht] at h1; omega) := by
  have hlen1 : (l.take t ++ [l.getD t 0 + l.getD (t + 1) 0]).length = t + 1 := by simp; omega
  have hle1 : (l.take t ++ [l.getD t 0 + l.getD (t + 1) 0]).length ≤ i := by omega
  simp only [mergeList, List.getElem_append_right hle1, hlen1, List.getElem_drop]
  congr 1; omega

/-- Merging `splitList l t a` at index `t` recovers `l`. -/
theorem mergeList_splitList {l : List ℕ} {t a : ℕ} (ht : t < l.length) (ha : a ≤ l[t]) :
    mergeList (splitList l t a) t = l := by
  have hlen : (splitList l t a).length = l.length + 1 := length_splitList ht
  refine List.ext_getElem (by rw [mergeList_length (by omega), hlen]; omega) fun i hi₁ hi₂ ↦ ?_
  by_cases hlt : i < t
  · rw [getElem_mergeList_lt hlt hi₁ (by omega), getElem_splitList_lt hlt (by omega) hi₂]
  · by_cases heq : i = t
    · subst heq
      rw [getElem_mergeList_eq (by omega), getElem_splitList_eq ht, getElem_splitList_succ ht]
      omega
    · rw [getElem_mergeList_gt (by omega) (by omega) hi₁,
        getElem_splitList_gt ht (by omega) (by omega)]
      simp

/-- Splitting before a trailing singleton `[E]` commutes with appending `[E]`. -/
theorem splitList_append_singleton {l : List ℕ} {t a E : ℕ} (ht : t < l.length) :
    splitList (l ++ [E]) t a = splitList l t a ++ [E] := by
  unfold splitList
  have hgd : (l ++ [E]).getD t 0 = l.getD t 0 := by
    rw [getD_eq_getElem (by simp; omega), getD_eq_getElem ht, List.getElem_append_left ht]
  rw [List.take_append_of_le_length (Nat.le_of_lt ht), List.drop_append_of_le_length ht, hgd]
  simp [List.append_assoc]

/-- Splitting strictly after `q` preserves the suffix sum `(·.drop (q + 1)).sum`. -/
theorem sum_drop_splitList_of_lt {l : List ℕ} {t a q : ℕ}
    (ht : t < l.length) (hqt : q < t) (ha : a ≤ l[t]) :
    ((splitList l t a).drop (q + 1)).sum = (l.drop (q + 1)).sum := by
  have hsplit : (splitList l t a).take (q + 1) = l.take (q + 1) := by
    unfold splitList
    rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take,
      Nat.min_eq_left (by omega)]
  have htot1 := congrArg List.sum (List.take_append_drop (q + 1) (splitList l t a))
  have htot2 := congrArg List.sum (List.take_append_drop (q + 1) l)
  simp only [List.sum_append] at htot1 htot2
  rw [hsplit, sum_splitList ht ha] at htot1
  omega

/-- Dropping past `q + 1` after a split strictly before `q` recovers `l.drop (q + 1)`. -/
theorem drop_splitList_of_gt {l : List ℕ} {t a q : ℕ} (ht : t < l.length) (htq : t < q) :
    (splitList l t a).drop (q + 2) = l.drop (q + 1) := by
  unfold splitList
  have hlen : (l.take t ++ [a, l.getD t 0 - a]).length = t + 2 := by simp; omega
  rw [List.drop_append, hlen, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
  congr 1; omega

/-- Dropping `t + 1` elements of `splitList l t a` yields `(l[t] - a) :: l.drop (t + 1)`. -/
theorem drop_splitList_eq {l : List ℕ} {t a : ℕ} (ht : t < l.length) :
    (splitList l t a).drop (t + 1) = (l[t] - a) :: l.drop (t + 1) := by
  unfold splitList
  have htk : (l.take t).length = t := by simp; omega
  have hget : l.getD t 0 = l[t] := getD_eq_getElem ht
  rw [List.append_assoc, List.drop_append, htk, List.drop_eq_nil_of_le (by omega),
    List.nil_append, show t + 1 - t = 1 by omega, hget]
  rfl

/-- Dropping `t + 2` elements of `splitList l t a` yields `l.drop (t + 1)`. -/
theorem drop_splitList_succ {l : List ℕ} {t a : ℕ} (ht : t < l.length) :
    (splitList l t a).drop (t + 2) = l.drop (t + 1) := by
  have h := drop_splitList_eq (a := a) ht
  have h2 := congrArg (List.drop 1) h
  simpa [List.drop_drop, Nat.add_assoc] using h2

private theorem splitList_splitList_comm {l : List ℕ} {t₁ t₂ a₁ a₂ : ℕ}
    (h12 : t₁ < t₂) (ht₂ : t₂ < l.length) :
    splitList (splitList l t₂ a₂) t₁ a₁ = splitList (splitList l t₁ a₁) (t₂ + 1) a₂ := by
  have ht₁ : t₁ < l.length := by omega
  have hlen₁ : (splitList l t₁ a₁).length = l.length + 1 := length_splitList ht₁
  have hlen₂ : (splitList l t₂ a₂).length = l.length + 1 := length_splitList ht₂
  refine List.ext_getElem (by
    rw [length_splitList (show t₁ < (splitList l t₂ a₂).length by omega),
      length_splitList (show t₂ + 1 < (splitList l t₁ a₁).length by omega), hlen₁, hlen₂])
    fun i hi₁ hi₂ ↦ ?_
  have hi_bound : i < l.length + 2 := by
    rw [length_splitList (show t₁ < (splitList l t₂ a₂).length by omega), hlen₂] at hi₁; omega
  by_cases hlt1 : i < t₁
  · rw [getElem_splitList_lt hlt1 hi₁ (by omega),
      getElem_splitList_lt (by omega) (by omega) (by omega),
      getElem_splitList_lt (by omega) hi₂ (by omega),
      getElem_splitList_lt hlt1 (by omega) (by omega)]
  · by_cases heq1 : i = t₁
    · subst heq1
      rw [getElem_splitList_eq (by omega),
        getElem_splitList_lt (by omega) hi₂ (by omega),
        getElem_splitList_eq ht₁]
    · by_cases hsucc1 : i = t₁ + 1
      · subst hsucc1
        rw [getElem_splitList_succ (by omega),
          getElem_splitList_lt (by omega) (by omega) (by omega),
          getElem_splitList_lt (by omega) hi₂ (by omega),
          getElem_splitList_succ ht₁]
      · by_cases hlt2 : i < t₂ + 1
        · rw [getElem_splitList_gt (by omega) (by omega) hi₁,
            getElem_splitList_lt (by omega) (by omega) (by omega),
            getElem_splitList_lt hlt2 hi₂ (by omega),
            getElem_splitList_gt ht₁ (by omega) (by omega)]
        · by_cases heq2 : i = t₂ + 1
          · subst heq2
            have hL := getElem_splitList_gt (l := splitList l t₂ a₂) (t := t₁) (a := a₁)
              (i := t₂ + 1) (by omega) (by omega) hi₁
            have hR := getElem_splitList_eq (l := splitList l t₁ a₁) (t := t₂ + 1) (a := a₂)
              (by omega)
            rw [hL, hR]
            convert getElem_splitList_eq (l := l) (t := t₂) (a := a₂) ht₂
            omega
          · by_cases hsucc2 : i = t₂ + 2
            · subst hsucc2
              have hL := getElem_splitList_gt (l := splitList l t₂ a₂) (t := t₁) (a := a₁)
                (i := t₂ + 2) (by omega) (by omega) hi₁
              have hR := getElem_splitList_succ (l := splitList l t₁ a₁) (t := t₂ + 1) (a := a₂)
                (by omega)
              have hL2 := getElem_splitList_succ (l := l) (t := t₂) (a := a₂) ht₂
              have hR2 := getElem_splitList_gt (l := l) (t := t₁) (a := a₁) (i := t₂ + 1)
                ht₁ (by omega) (by omega)
              rw [hL, hR, hR2]
              have hsub : t₂ + 2 - 1 = t₂ + 1 := by omega
              have hsub2 : t₂ + 1 - 1 = t₂ := by omega
              simp only [hsub, hsub2, hL2]
            · rw [getElem_splitList_gt (by omega) (by omega) hi₁,
                getElem_splitList_gt ht₂ (by omega) (by omega),
                getElem_splitList_gt (by omega) (by omega) hi₂,
                getElem_splitList_gt ht₁ (by omega) (by omega)]

private theorem splitList_splitList_left {l : List ℕ} {t x y : ℕ} (ht : t < l.length) :
    splitList (splitList l t (x + y)) t x =
      l.take t ++ [x, y, l[t] - (x + y)] ++ l.drop (t + 1) := by
  have h1 : (splitList l t (x + y)).take t = l.take t := by
    unfold splitList
    rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take,
      Nat.min_self]
  have h2 : (splitList l t (x + y)).getD t 0 = x + y := by
    rw [getD_eq_getElem (by rw [length_splitList ht]; omega),
      getElem_splitList_eq ht]
  have h3 : (splitList l t (x + y)).drop (t + 1) = (l[t] - (x + y)) :: l.drop (t + 1) := by
    unfold splitList
    have hget : l.getD t 0 = l[t] := getD_eq_getElem ht
    have htk : (l.take t).length = t := by simp; omega
    rw [List.append_assoc, List.drop_append, htk,
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      show t + 1 - t = 1 by omega, hget]
    rfl
  rw [splitList, h1, h2, h3, Nat.add_sub_cancel_left]
  simp [List.append_assoc]

private theorem splitList_splitList_right {l : List ℕ} {t x y : ℕ} (ht : t < l.length) :
    splitList (splitList l t x) (t + 1) y =
      l.take t ++ [x, y, l[t] - (x + y)] ++ l.drop (t + 1) := by
  have hget : l.getD t 0 = l[t] := getD_eq_getElem ht
  have h1 : (splitList l t x).take (t + 1) = l.take t ++ [x] := by
    unfold splitList
    have htk : (l.take t).length = t := by simp; omega
    rw [List.append_assoc, List.take_append, htk, show t + 1 - t = 1 by omega,
      List.take_of_length_le (by omega)]
    rfl
  have h2 : (splitList l t x).getD (t + 1) 0 = l[t] - x := by
    rw [getD_eq_getElem (by rw [length_splitList ht]; omega),
      getElem_splitList_succ ht]
  have h3 : (splitList l t x).drop (t + 2) = l.drop (t + 1) := by
    unfold splitList
    have hlen : (l.take t ++ [x, l.getD t 0 - x]).length = t + 2 := by simp; omega
    rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [splitList, h1, h2, h3, Nat.sub_sub]
  simp [List.append_assoc]

/-! ### 2. The Salvetti Cochain Complex, Cohomology, and Restriction Map -/

/-- The degree-`k` Salvetti cochain $R$-module $C_{\mathrm{Sal}}^k(n; R)$. -/
abbrev SalvettiCochain (R : Type u) (n k : ℕ) : Type u :=
  SalvettiComp n k → R

/-- The Salvetti coboundary differential $d^k \colon C_{\mathrm{Sal}}^k(n; R) \to
C_{\mathrm{Sal}}^{k+1}(n; R)$. -/
def salvettiDiff (R : Type u) [CommRing R] (n k : ℕ) :
    SalvettiCochain R n k →ₗ[R] SalvettiCochain R n (k + 1) where
  toFun f c :=
    ∑ t ∈ Finset.range c.1.length,
      ((-1 : R) ^ t) *
        if ht : t < c.1.length then
          ∑ a ∈ Finset.Ico 1 c.1[t],
            if ha : 1 ≤ a ∧ a < c.1[t] then
              (salvettiWeight a (c.1[t] - a) : R) * f (splitComp c t ht a ha.1 ha.2)
            else 0
        else 0
  map_add' f g := by
    funext c
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs
    · rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> ring
    · simp
  map_smul' r f := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> ring
    · simp

/-- Clean evaluation lemma for `salvettiDiff`. -/
theorem salvettiDiff_apply (R : Type u) [CommRing R] (n k : ℕ)
    (f : SalvettiCochain R n k) (c : SalvettiComp n (k + 1)) :
    salvettiDiff R n k f c =
      ∑ t : Fin c.1.length,
        ((-1 : R) ^ (t : ℕ)) *
          ∑ a ∈ Finset.Ico 1 c.1[t],
            if ha : 1 ≤ a ∧ a < c.1[t] then
              (salvettiWeight a (c.1[t] - a) : R) * f (splitComp c t t.2 a ha.1 ha.2)
            else 0 := by
  change (∑ t ∈ Finset.range c.1.length, _) = _
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [t.2]

/-- Range-sum evaluation lemma for `salvettiDiff`. -/
theorem salvettiDiff_apply_sum_range (R : Type u) [CommRing R] (n k : ℕ)
    (f : SalvettiCochain R n k) (c : SalvettiComp n (k + 1)) :
    salvettiDiff R n k f c =
      ∑ t ∈ Finset.range c.1.length,
        ((-1 : R) ^ t) *
          if ht : t < c.1.length then
            ∑ a ∈ Finset.Ico 1 c.1[t],
              if ha : 1 ≤ a ∧ a < c.1[t] then
                (salvettiWeight a (c.1[t] - a) : R) * f (splitComp c t ht a ha.1 ha.2)
              else 0
          else 0 := by
  rfl

/-- The Salvetti coboundary squares to zero: $d^{k+1} \circ d^k = 0$. -/
theorem salvettiDiff_comp_salvettiDiff (R : Type u) [CommRing R] (n k : ℕ) :
    (salvettiDiff R n (k + 1)).comp (salvettiDiff R n k) = 0 := by
  refine LinearMap.ext fun f ↦ funext fun c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  change (∑ t₂ ∈ Finset.range c.1.length, _) = 0
  set r := c.1.length
  let inner (t₂ : ℕ) (ht₂ : t₂ < r) (a₂ : ℕ) (ha₂ : 1 ≤ a₂ ∧ a₂ < c.1[t₂]) (t₁ : ℕ) : R :=
    ((-1 : R) ^ t₁) *
      if ht₁ : t₁ < (splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2).1.length then
        ∑ a₁ ∈ Finset.Ico 1 (splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2).1[t₁],
          if ha₁ : 1 ≤ a₁ ∧ a₁ < (splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2).1[t₁] then
            (salvettiWeight a₁ ((splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2).1[t₁] - a₁) : R) *
              f (splitComp (splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2) t₁ ht₁ a₁ ha₁.1 ha₁.2)
          else 0
      else 0
  -- Split each `t₁ ∈ range (r + 1)` into `< t₂`, `= t₂`, `= t₂ + 1`, and `> t₂ + 1`
  have hsplit_range : ∀ t₂ (ht₂ : t₂ < r) (g : ℕ → R),
      ∑ t₁ ∈ Finset.range (r + 1), g t₁ =
        (∑ t₁ ∈ Finset.range t₂, g t₁) + (g t₂ + g (t₂ + 1)) +
          (∑ t₁ ∈ Finset.Ico (t₂ + 2) (r + 1), g t₁) := by
    intro t₂ ht₂ g
    rw [← Finset.sum_range_add_sum_Ico g (by omega : t₂ + 2 ≤ r + 1)]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
  -- Define the four pieces for each `t₂`
  let S_lt (t₂ : ℕ) : R :=
    if ht₂ : t₂ < r then
      ((-1 : R) ^ t₂) * ∑ a₂ ∈ Finset.Ico 1 c.1[t₂],
        if ha₂ : 1 ≤ a₂ ∧ a₂ < c.1[t₂] then
          (salvettiWeight a₂ (c.1[t₂] - a₂) : R) *
            ∑ t₁ ∈ Finset.range t₂, inner t₂ ht₂ a₂ ha₂ t₁
        else 0
    else 0
  let S_gt (t₂ : ℕ) : R :=
    if ht₂ : t₂ < r then
      ((-1 : R) ^ t₂) * ∑ a₂ ∈ Finset.Ico 1 c.1[t₂],
        if ha₂ : 1 ≤ a₂ ∧ a₂ < c.1[t₂] then
          (salvettiWeight a₂ (c.1[t₂] - a₂) : R) *
            ∑ t₁ ∈ Finset.Ico (t₂ + 2) (r + 1), inner t₂ ht₂ a₂ ha₂ t₁
        else 0
    else 0
  let S_mid (t₂ : ℕ) : R :=
    if ht₂ : t₂ < r then
      ((-1 : R) ^ t₂) * ∑ a₂ ∈ Finset.Ico 1 c.1[t₂],
        if ha₂ : 1 ≤ a₂ ∧ a₂ < c.1[t₂] then
          (salvettiWeight a₂ (c.1[t₂] - a₂) : R) *
            (inner t₂ ht₂ a₂ ha₂ t₂ + inner t₂ ht₂ a₂ ha₂ (t₂ + 1))
        else 0
    else 0
  have hdecomp :
      (∑ t₂ ∈ Finset.range r,
        ((-1 : R) ^ t₂) *
          if ht₂ : t₂ < r then
            ∑ a₂ ∈ Finset.Ico 1 c.1[t₂],
              if ha₂ : 1 ≤ a₂ ∧ a₂ < c.1[t₂] then
                (salvettiWeight a₂ (c.1[t₂] - a₂) : R) *
                  salvettiDiff R n k f (splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2)
              else 0
          else 0) =
        (∑ t₂ ∈ Finset.range r, S_lt t₂) + (∑ t₂ ∈ Finset.range r, S_gt t₂) +
          (∑ t₂ ∈ Finset.range r, S_mid t₂) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t₂ ht₂m ↦ ?_
    have ht₂ : t₂ < r := Finset.mem_range.mp ht₂m
    simp only [S_lt, S_gt, S_mid, ht₂, ↓reduceDIte]
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    split_ifs with ha₂
    · have hlen : (splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2).1.length = r + 1 := length_splitList ht₂
      change (salvettiWeight a₂ (c.1[t₂] - a₂) : R) *
          (∑ t₁ ∈ Finset.range (splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2).1.length,
            inner t₂ ht₂ a₂ ha₂ t₁) = _
      rw [hlen, hsplit_range t₂ ht₂]
      ring
    · simp
  rw [hdecomp]
  -- Part 1: `∑ S_mid = 0` term by term for each `t₂`
  have hmid : ∀ t₂ ∈ Finset.range r, S_mid t₂ = 0 := by
    intro t₂ ht₂m
    have ht₂ : t₂ < r := Finset.mem_range.mp ht₂m
    simp only [S_mid, ht₂, ↓reduceDIte]
    suffices h : ∑ a₂ ∈ Finset.Ico 1 c.1[t₂],
        (if ha₂ : 1 ≤ a₂ ∧ a₂ < c.1[t₂] then
          (salvettiWeight a₂ (c.1[t₂] - a₂) : R) *
            (inner t₂ ht₂ a₂ ha₂ t₂ + inner t₂ ht₂ a₂ ha₂ (t₂ + 1))
        else 0) = 0 by rw [h, mul_zero]
    set m := c.1[t₂]
    -- Rewrite as difference of two sums over pairs `(x, y)` with `1 ≤ x, 1 ≤ y, x + y < m`
    let P : Finset (ℕ × ℕ) :=
      (Finset.Ico 1 m ×ˢ Finset.Ico 1 m).filter fun p ↦ p.1 + p.2 < m
    let termL (p : ℕ × ℕ) : R :=
      if hp : 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < m then
        (salvettiWeight (p.1 + p.2) (m - (p.1 + p.2)) : R) *
          (((-1 : R) ^ t₂) * ((salvettiWeight p.1 p.2 : R) *
            f ⟨c.1.take t₂ ++ [p.1, p.2, m - (p.1 + p.2)] ++ c.1.drop (t₂ + 1), by
              rw [← splitList_splitList_left ht₂]
              exact (splitComp (splitComp c t₂ ht₂ (p.1 + p.2) (by omega) hp.2.2) t₂
                (by rw [coe_splitComp, length_splitList ht₂]; omega) p.1 hp.1
                (by simp only [coe_splitComp, getElem_splitList_eq ht₂]; omega)).2⟩))
      else 0
    let termR (p : ℕ × ℕ) : R :=
      if hp : 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < m then
        (salvettiWeight p.1 (m - p.1) : R) *
          (((-1 : R) ^ (t₂ + 1)) * ((salvettiWeight p.2 (m - p.1 - p.2) : R) *
            f ⟨c.1.take t₂ ++ [p.1, p.2, m - (p.1 + p.2)] ++ c.1.drop (t₂ + 1), by
              rw [← splitList_splitList_left ht₂]
              exact (splitComp (splitComp c t₂ ht₂ (p.1 + p.2) (by omega) hp.2.2) t₂
                (by rw [coe_splitComp, length_splitList ht₂]; omega) p.1 hp.1
                (by simp only [coe_splitComp, getElem_splitList_eq ht₂]; omega)).2⟩))
      else 0
    have hsumL : (∑ a₂ ∈ Finset.Ico 1 m,
        if ha₂ : 1 ≤ a₂ ∧ a₂ < m then
          (salvettiWeight a₂ (m - a₂) : R) * inner t₂ ht₂ a₂ ha₂ t₂
        else 0) = ∑ p ∈ P, termL p := by
      have h1 : (∑ a₂ ∈ Finset.Ico 1 m,
          if ha₂ : 1 ≤ a₂ ∧ a₂ < m then
            (salvettiWeight a₂ (m - a₂) : R) * inner t₂ ht₂ a₂ ha₂ t₂
          else 0) =
        ∑ a₂ ∈ Finset.Ico 1 m, ∑ a₁ ∈ Finset.Ico 1 m,
          if h : 1 ≤ a₁ ∧ a₁ < a₂ ∧ a₂ < m then
            (salvettiWeight a₂ (m - a₂) : R) *
              (((-1 : R) ^ t₂) * ((salvettiWeight a₁ (a₂ - a₁) : R) *
                f ⟨c.1.take t₂ ++ [a₁, a₂ - a₁, m - a₂] ++ c.1.drop (t₂ + 1), by
                  have h' := splitList_splitList_left (l := c.1) (t := t₂) (x := a₁)
                    (y := a₂ - a₁) ht₂
                  have haeq : a₁ + (a₂ - a₁) = a₂ := by omega
                  rw [haeq] at h'
                  rw [← h']
                  exact (splitComp (splitComp c t₂ ht₂ a₂ (by omega) h.2.2) t₂
                    (by rw [coe_splitComp, length_splitList ht₂]; omega) a₁ h.1
                    (by simp only [coe_splitComp, getElem_splitList_eq ht₂]; omega)).2⟩))
          else 0 := by
        refine Finset.sum_congr rfl fun a₂ ha₂m ↦ ?_
        have ha₂ : 1 ≤ a₂ ∧ a₂ < m := Finset.mem_Ico.mp ha₂m
        have hlt_len : t₂ < (splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2).1.length := by
          rw [coe_splitComp, length_splitList ht₂]; omega
        have hget_eq : (splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2).1[t₂]'hlt_len = a₂ :=
          getElem_splitList_eq ht₂
        simp only [ha₂, inner, hlt_len, ↓reduceDIte, hget_eq, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (Nat.le_of_lt ha₂.2))]
        · refine Finset.sum_congr rfl fun a₁ ha₁m ↦ ?_
          have ha₁ : 1 ≤ a₁ ∧ a₁ < a₂ := Finset.mem_Ico.mp ha₁m
          simp only [ha₁, and_self, ↓reduceDIte]
          congr 4
          apply Subtype.ext
          have h' := splitList_splitList_left (l := c.1) (t := t₂) (x := a₁) (y := a₂ - a₁) ht₂
          have haeq : a₁ + (a₂ - a₁) = a₂ := by omega
          rw [haeq] at h'
          exact h'
        · intro a₁ ha₁m hnot
          have h1m := Finset.mem_Ico.mp ha₁m
          have hge : ¬ a₁ < a₂ := fun hlt ↦ hnot (Finset.mem_Ico.mpr ⟨h1m.1, hlt⟩)
          simp [hge]
      rw [h1, ← Finset.sum_product']
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ ↦ p.2 < p.1)]
      have hzero : ∑ p ∈ (Finset.Ico 1 m ×ˢ Finset.Ico 1 m).filter (fun p ↦ ¬ p.2 < p.1),
          (if h : 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 < m then
            (salvettiWeight p.1 (m - p.1) : R) *
              (((-1 : R) ^ t₂) * ((salvettiWeight p.2 (p.1 - p.2) : R) *
                f ⟨c.1.take t₂ ++ [p.2, p.1 - p.2, m - p.1] ++ c.1.drop (t₂ + 1), by
                  have h' := splitList_splitList_left (l := c.1) (t := t₂) (x := p.2)
                    (y := p.1 - p.2) ht₂
                  have haeq : p.2 + (p.1 - p.2) = p.1 := by omega
                  rw [haeq] at h'
                  rw [← h']
                  exact (splitComp (splitComp c t₂ ht₂ p.1 (by omega) h.2.2) t₂
                    (by rw [coe_splitComp, length_splitList ht₂]; omega) p.2 h.1
                    (by simp only [coe_splitComp, getElem_splitList_eq ht₂]; omega)).2⟩))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hnot := (Finset.mem_filter.mp hp).2
        simp [hnot]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, P] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp₁ hp₂
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, P] at hq
        refine ⟨(q.1 + q.2, q.1), ?_, by ext <;> simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
        have hL : 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 < m := by omega
        have hR : 1 ≤ p.2 ∧ 1 ≤ p.1 - p.2 ∧ p.2 + (p.1 - p.2) < m := by omega
        simp only [termL, hL, hR, show p.2 + (p.1 - p.2) = p.1 by omega]
    have hsumR : (∑ a₂ ∈ Finset.Ico 1 m,
        if ha₂ : 1 ≤ a₂ ∧ a₂ < m then
          (salvettiWeight a₂ (m - a₂) : R) * inner t₂ ht₂ a₂ ha₂ (t₂ + 1)
        else 0) = ∑ p ∈ P, termR p := by
      have h1 : (∑ a₂ ∈ Finset.Ico 1 m,
          if ha₂ : 1 ≤ a₂ ∧ a₂ < m then
            (salvettiWeight a₂ (m - a₂) : R) * inner t₂ ht₂ a₂ ha₂ (t₂ + 1)
          else 0) =
        ∑ a₂ ∈ Finset.Ico 1 m, ∑ a₁ ∈ Finset.Ico 1 m,
          if h : 1 ≤ a₂ ∧ 1 ≤ a₁ ∧ a₂ + a₁ < m then
            termR (a₂, a₁)
          else 0 := by
        refine Finset.sum_congr rfl fun a₂ ha₂m ↦ ?_
        have ha₂ : 1 ≤ a₂ ∧ a₂ < m := Finset.mem_Ico.mp ha₂m
        have hlt_len : t₂ + 1 < (splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2).1.length := by
          rw [coe_splitComp, length_splitList ht₂]; omega
        have hget_succ : (splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2).1[t₂ + 1]'hlt_len = m - a₂ :=
          getElem_splitList_succ ht₂
        simp only [ha₂, inner, hlt_len, ↓reduceDIte, hget_succ, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega : m - a₂ ≤ m))]
        · refine Finset.sum_congr rfl fun a₁ ha₁m ↦ ?_
          have ha₁ : 1 ≤ a₁ ∧ a₁ < m - a₂ := Finset.mem_Ico.mp ha₁m
          have hcond : 1 ≤ a₂ ∧ 1 ≤ a₁ ∧ a₂ + a₁ < m := by omega
          simp only [ha₁, hcond, and_self, ↓reduceDIte, termR]
          congr 4
          apply Subtype.ext
          exact splitList_splitList_right ht₂
        · intro a₁ ha₁m hnot
          have h1m := Finset.mem_Ico.mp ha₁m
          have hge : ¬ a₂ + a₁ < m := fun hlt ↦ hnot (Finset.mem_Ico.mpr ⟨h1m.1, by omega⟩)
          simp [hge]
      rw [h1, ← Finset.sum_product']
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ ↦ p.1 + p.2 < m)]
      have hzero : ∑ p ∈ (Finset.Ico 1 m ×ˢ Finset.Ico 1 m).filter (fun p ↦ ¬ p.1 + p.2 < m),
          (if h : 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < m then termR p else 0) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hnot := (Finset.mem_filter.mp hp).2
        simp [hnot]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
      simp [show 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < m by omega]
    have hsplit_add : (∑ a₂ ∈ Finset.Ico 1 m,
        if ha₂ : 1 ≤ a₂ ∧ a₂ < m then
          (salvettiWeight a₂ (m - a₂) : R) *
            (inner t₂ ht₂ a₂ ha₂ t₂ + inner t₂ ht₂ a₂ ha₂ (t₂ + 1))
        else 0) =
      (∑ a₂ ∈ Finset.Ico 1 m,
        if ha₂ : 1 ≤ a₂ ∧ a₂ < m then
          (salvettiWeight a₂ (m - a₂) : R) * inner t₂ ht₂ a₂ ha₂ t₂
        else 0) +
      (∑ a₂ ∈ Finset.Ico 1 m,
        if ha₂ : 1 ≤ a₂ ∧ a₂ < m then
          (salvettiWeight a₂ (m - a₂) : R) * inner t₂ ht₂ a₂ ha₂ (t₂ + 1)
        else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit_add, hsumL, hsumR, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
    have hcond : 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < m := by omega
    simp only [termL, termR, hcond, and_self, ↓reduceDIte]
    have hassoc := salvettiWeight_assoc p.1 p.2 (m - (p.1 + p.2))
    have hsub1 : p.2 + (m - (p.1 + p.2)) = m - p.1 := by omega
    have hsub2 : m - p.1 - p.2 = m - (p.1 + p.2) := by omega
    rw [hsub1] at hassoc
    rw [hsub2]
    have hcast : (salvettiWeight p.1 p.2 : R) * (salvettiWeight (p.1 + p.2) (m - (p.1 + p.2)) : R) =
        (salvettiWeight p.2 (m - (p.1 + p.2)) : R) * (salvettiWeight p.1 (m - p.1) : R) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hassoc]
    have hring : ∀ (A B C D E V : R),
        A * (E * (B * V)) + C * ((E * (-1)) * (D * V)) = E * (B * A - D * C) * V :=
      fun _ _ _ _ _ _ ↦ by ring
    rw [pow_succ, hring, hcast, sub_self, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero hmid, add_zero]
  -- Part 2: `(∑ S_lt) + (∑ S_gt) = 0` by swapping `t₁ < t₂`
  let pairVal (t₁ t₂ : ℕ) : R :=
    if h : t₁ < t₂ ∧ t₂ < r then
      ((-1 : R) ^ (t₁ + t₂)) *
        ∑ a₁ ∈ Finset.Ico 1 (c.1.getD t₁ 0),
          ∑ a₂ ∈ Finset.Ico 1 (c.1.getD t₂ 0),
            if ha : (1 ≤ a₁ ∧ a₁ < c.1[t₁]'(by omega)) ∧ (1 ≤ a₂ ∧ a₂ < c.1[t₂]'(h.2)) then
              (salvettiWeight a₁ (c.1[t₁]'(by omega) - a₁) : R) *
                (salvettiWeight a₂ (c.1[t₂]'(h.2) - a₂) : R) *
                f (splitComp (splitComp c t₂ h.2 a₂ ha.2.1 ha.2.2) t₁
                    (by rw [coe_splitComp, length_splitList h.2]; omega) a₁ ha.1.1
                    (by
                      have hlt1 : t₁ < (splitList c.1 t₂ a₂).length := by
                        rw [length_splitList h.2]; omega
                      have heq1 : (splitList c.1 t₂ a₂)[t₁]'hlt1 =
                          c.1[t₁]'(by omega) := getElem_splitList_lt h.1 hlt1 (by omega)
                      simpa [coe_splitComp, heq1] using ha.1.2))
            else 0
    else 0
  have hSlt : ∑ t₂ ∈ Finset.range r, S_lt t₂ =
      ∑ t₂ ∈ Finset.range r, ∑ t₁ ∈ Finset.range t₂, pairVal t₁ t₂ := by
    refine Finset.sum_congr rfl fun t₂ ht₂m ↦ ?_
    have ht₂ : t₂ < r := Finset.mem_range.mp ht₂m
    simp only [S_lt, ht₂, ↓reduceDIte]
    rw [Finset.mul_sum]
    have hswap : (∑ a₂ ∈ Finset.Ico 1 c.1[t₂],
        ((-1 : R) ^ t₂) *
          if ha₂ : 1 ≤ a₂ ∧ a₂ < c.1[t₂] then
            (salvettiWeight a₂ (c.1[t₂] - a₂) : R) *
              ∑ t₁ ∈ Finset.range t₂, inner t₂ ht₂ a₂ ha₂ t₁
          else 0) =
      ∑ t₁ ∈ Finset.range t₂, ∑ a₂ ∈ Finset.Ico 1 c.1[t₂],
        if ha₂ : 1 ≤ a₂ ∧ a₂ < c.1[t₂] then
          ((-1 : R) ^ t₂) * ((salvettiWeight a₂ (c.1[t₂] - a₂) : R) * inner t₂ ht₂ a₂ ha₂ t₁)
        else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ ha₂m ↦ ?_
      have ha₂ : 1 ≤ a₂ ∧ a₂ < c.1[t₂] := Finset.mem_Ico.mp ha₂m
      simp only [ha₂, and_self, ↓reduceDIte, Finset.mul_sum]
    rw [hswap]
    refine Finset.sum_congr rfl fun t₁ ht₁m ↦ ?_
    have ht₁₂ : t₁ < t₂ := Finset.mem_range.mp ht₁m
    simp only [pairVal, ht₁₂, ht₂, and_self, ↓reduceDIte,
      getD_eq_getElem (by omega : t₁ < r), getD_eq_getElem ht₂]
    rw [Finset.mul_sum]
    conv_rhs =>
      arg 2; ext a₁
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ ha₂m ↦ ?_
    have ha₂ : 1 ≤ a₂ ∧ a₂ < c.1[t₂] := Finset.mem_Ico.mp ha₂m
    have hlt_len : t₁ < (splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2).1.length := by
      rw [coe_splitComp, length_splitList ht₂]; omega
    have hget_lt : (splitComp c t₂ ht₂ a₂ ha₂.1 ha₂.2).1[t₁]'hlt_len = c.1[t₁]'(by omega) :=
      getElem_splitList_lt ht₁₂ _ _
    simp only [ha₂, inner, hlt_len, ↓reduceDIte, hget_lt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ ha₁m ↦ ?_
    have ha₁ : 1 ≤ a₁ ∧ a₁ < c.1[t₁] := Finset.mem_Ico.mp ha₁m
    simp only [ha₁, and_self, ↓reduceDIte, pow_add]
    ring
  have hSgt : ∑ t₁ ∈ Finset.range r, S_gt t₁ =
      -(∑ t₂ ∈ Finset.range r, ∑ t₁ ∈ Finset.range t₂, pairVal t₁ t₂) := by
    rw [← Finset.sum_neg_distrib]
    -- First reindex `t₂` in `Ico (t₁ + 2) (r + 1)` to `t₂' ∈ Ico (t₁ + 1) r` via `t₂ = t₂' + 1`
    have h1 : ∀ t₁ ∈ Finset.range r, S_gt t₁ =
        ∑ t₂ ∈ Finset.Ico (t₁ + 1) r, -(pairVal t₁ t₂) := by
      intro t₁ ht₁m
      have ht₁ : t₁ < r := Finset.mem_range.mp ht₁m
      simp only [S_gt, ht₁, ↓reduceDIte]
      rw [Finset.mul_sum]
      have hreidx : ∀ a₁ (ha₁ : 1 ≤ a₁ ∧ a₁ < c.1[t₁]),
          ∑ t₂ ∈ Finset.Ico (t₁ + 2) (r + 1), inner t₁ ht₁ a₁ ha₁ t₂ =
            ∑ t₂ ∈ Finset.Ico (t₁ + 1) r, inner t₁ ht₁ a₁ ha₁ (t₂ + 1) := by
        intro a₁ ha₁
        refine Finset.sum_bij (fun x _ ↦ x - 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq; simp only [Finset.mem_Ico] at hx₁ hx₂; omega
        · intro y hy; exact ⟨y + 1, by simp only [Finset.mem_Ico] at hy ⊢; omega, by omega⟩
        · intro x hx; simp only [Finset.mem_Ico] at hx; rw [Nat.sub_add_cancel (by omega)]
      have hswap : (∑ a₁ ∈ Finset.Ico 1 c.1[t₁],
          ((-1 : R) ^ t₁) *
            if ha₁ : 1 ≤ a₁ ∧ a₁ < c.1[t₁] then
              (salvettiWeight a₁ (c.1[t₁] - a₁) : R) *
                ∑ t₂ ∈ Finset.Ico (t₁ + 2) (r + 1), inner t₁ ht₁ a₁ ha₁ t₂
            else 0) =
        ∑ t₂ ∈ Finset.Ico (t₁ + 1) r, ∑ a₁ ∈ Finset.Ico 1 c.1[t₁],
          if ha₁ : 1 ≤ a₁ ∧ a₁ < c.1[t₁] then
            ((-1 : R) ^ t₁) * ((salvettiWeight a₁ (c.1[t₁] - a₁) : R) *
              inner t₁ ht₁ a₁ ha₁ (t₂ + 1))
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ ha₁m ↦ ?_
        have ha₁ : 1 ≤ a₁ ∧ a₁ < c.1[t₁] := Finset.mem_Ico.mp ha₁m
        simp only [ha₁, and_self, ↓reduceDIte, hreidx a₁ ha₁, Finset.mul_sum]
      rw [hswap]
      refine Finset.sum_congr rfl fun t₂ ht₂m ↦ ?_
      have ht₁₂ : t₁ < t₂ ∧ t₂ < r := by simp only [Finset.mem_Ico] at ht₂m; omega
      simp only [pairVal, ht₁₂, and_self, ↓reduceDIte, getD_eq_getElem ht₁,
        getD_eq_getElem ht₁₂.2, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a₁ ha₁m ↦ ?_
      have ha₁ : 1 ≤ a₁ ∧ a₁ < c.1[t₁] := Finset.mem_Ico.mp ha₁m
      have hlt_len : t₂ + 1 < (splitComp c t₁ ht₁ a₁ ha₁.1 ha₁.2).1.length := by
        rw [coe_splitComp, length_splitList ht₁]; omega
      have hgt : (splitComp c t₁ ht₁ a₁ ha₁.1 ha₁.2).1[t₂ + 1]'hlt_len = c.1[t₂]'(ht₁₂.2) := by
        simpa [coe_splitComp] using getElem_splitList_gt ht₁ (by omega : t₁ + 1 < t₂ + 1)
          (by rw [length_splitList ht₁]; omega)
      simp only [ha₁, inner, hlt_len, ↓reduceDIte, hgt, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a₂ ha₂m ↦ ?_
      have ha₂ : 1 ≤ a₂ ∧ a₂ < c.1[t₂]'(ht₁₂.2) := Finset.mem_Ico.mp ha₂m
      simp only [ha₂, and_self, ↓reduceDIte, pow_succ, pow_add]
      have hcomp_eq :
          splitComp (splitComp c t₁ ht₁ a₁ ha₁.1 ha₁.2) (t₂ + 1) hlt_len a₂ ha₂.1
            (by rw [hgt]; exact ha₂.2) =
          splitComp (splitComp c t₂ ht₁₂.2 a₂ ha₂.1 ha₂.2) t₁
            (by rw [coe_splitComp, length_splitList ht₁₂.2]; omega) a₁ ha₁.1
            (by
              have hlt1 : t₁ < (splitList c.1 t₂ a₂).length := by
                rw [length_splitList ht₁₂.2]; omega
              have heq1 : (splitList c.1 t₂ a₂)[t₁]'hlt1 = c.1[t₁]'ht₁ :=
                getElem_splitList_lt ht₁₂.1 hlt1 ht₁
              simpa [coe_splitComp, heq1] using ha₁.2) :=
        Subtype.ext (splitList_splitList_comm ht₁₂.1 ht₁₂.2).symm
      rw [hcomp_eq]
      ring
    rw [Finset.sum_congr rfl h1]
    -- Now swap `∑ t₁ ∈ range r, ∑ t₂ ∈ Ico (t₁ + 1) r` with `∑ t₂ ∈ range r, ∑ t₁ ∈ range t₂`
    have htri : (∑ t₁ ∈ Finset.range r, ∑ t₂ ∈ Finset.Ico (t₁ + 1) r, -(pairVal t₁ t₂)) =
        ∑ t₂ ∈ Finset.range r, ∑ t₁ ∈ Finset.range t₂, -(pairVal t₁ t₂) := by
      have hL : (∑ t₁ ∈ Finset.range r, ∑ t₂ ∈ Finset.Ico (t₁ + 1) r, -(pairVal t₁ t₂)) =
          ∑ t₁ ∈ Finset.range r, ∑ t₂ ∈ Finset.range r,
            if t₁ < t₂ then -(pairVal t₁ t₂) else 0 := by
        refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      have hR : (∑ t₂ ∈ Finset.range r, ∑ t₁ ∈ Finset.range t₂, -(pairVal t₁ t₂)) =
          ∑ t₂ ∈ Finset.range r, ∑ t₁ ∈ Finset.range r,
            if t₁ < t₂ then -(pairVal t₁ t₂) else 0 := by
        refine Finset.sum_congr rfl fun t₂ ht₂m ↦ ?_
        have ht₂ : t₂ < r := Finset.mem_range.mp ht₂m
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hL, hR, Finset.sum_comm]
    rw [htri]
    refine Finset.sum_congr rfl fun t₂ _ ↦ by rw [Finset.sum_neg_distrib]
  rw [hSlt, hSgt, add_neg_cancel]

/-- Degree-`k` Salvetti cocycles $\ker(d^k)$. -/
abbrev salvettiZ (R : Type u) [CommRing R] (n k : ℕ) : Submodule R (SalvettiCochain R n k) :=
  LinearMap.ker (salvettiDiff R n k)

/-- Degree-`k` Salvetti coboundaries $\mathrm{im}(d^{k-1})$ (and $\bot$ for $k = 0$). -/
def salvettiB (R : Type u) [CommRing R] (n : ℕ) :
    ∀ k : ℕ, Submodule R (SalvettiCochain R n k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (salvettiDiff R n k)

/-- Degree-`0` Salvetti coboundaries are `⊥`. -/
@[simp]
theorem salvettiB_zero (R : Type u) [CommRing R] (n : ℕ) :
    salvettiB R n 0 = ⊥ := by
  rfl

/-- Degree-`(k + 1)` Salvetti coboundaries are the range of `salvettiDiff R n k`. -/
@[simp]
theorem salvettiB_succ (R : Type u) [CommRing R] (n k : ℕ) :
    salvettiB R n (k + 1) = LinearMap.range (salvettiDiff R n k) := by
  rfl

/-- Every Salvetti coboundary is a cocycle. -/
theorem salvettiB_le_salvettiZ (R : Type u) [CommRing R] (n k : ℕ) :
    salvettiB R n k ≤ salvettiZ R n k := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (salvettiDiff_comp_salvettiDiff R n k) f

/-- Degree-`k` cohomology $R$-module $H^k(C_{\mathrm{Sal}}^\bullet(n; R))$ of the Salvetti
cochain complex. -/
abbrev salvettiCohomology (R : Type u) [CommRing R] (n k : ℕ) : Type u :=
  salvettiZ R n k ⧸ (salvettiB R n k).comap (salvettiZ R n k).subtype

/-- Append a trailing singleton part `1` to a composition of `n`, yielding a composition of
`n + 1` in the same cohomological degree `k`. -/
def appendOneComp {n k : ℕ} (c : SalvettiComp n k) : SalvettiComp (n + 1) k :=
  ⟨c.1 ++ [1], by
    intro a ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | rfl
    · exact c.2.1 a ha
    · exact le_rfl,
    by simp [c.2.2.1],
    by simp only [List.length_append, List.length_cons, List.length_nil]; have := c.2.2.2; omega⟩

/-- Underlying list of `appendOneComp`. -/
@[simp]
theorem coe_appendOneComp {n k : ℕ} (c : SalvettiComp n k) :
    (appendOneComp c).1 = c.1 ++ [1] := by
  rfl

/-- Restriction cochain map $\pi_n \colon C_{\mathrm{Sal}}^k(n + 1; R) \to
C_{\mathrm{Sal}}^k(n; R)$ dual to the cellular inclusion
$\mathrm{Sal}(A_{n-1}) \hookrightarrow \mathrm{Sal}(A_n)$ (`c ↦ c ++ [1]`). -/
def salvettiRestrict (R : Type u) [CommRing R] (n k : ℕ) :
    SalvettiCochain R (n + 1) k →ₗ[R] SalvettiCochain R n k where
  toFun f c := f (appendOneComp c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `salvettiRestrict` on a composition `c`. -/
@[simp]
theorem salvettiRestrict_apply (R : Type u) [CommRing R] (n k : ℕ)
    (f : SalvettiCochain R (n + 1) k) (c : SalvettiComp n k) :
    salvettiRestrict R n k f c = f (appendOneComp c) := by
  rfl

/-- `salvettiRestrict` is a cochain map: $\pi_n \circ d^k = d^k \circ \pi_n$. -/
theorem salvettiRestrict_comp_salvettiDiff (R : Type u) [CommRing R] (n k : ℕ) :
    (salvettiRestrict R n (k + 1)).comp (salvettiDiff R (n + 1) k) =
      (salvettiDiff R n k).comp (salvettiRestrict R n k) := by
  refine LinearMap.ext fun f ↦ funext fun c ↦ ?_
  simp only [LinearMap.comp_apply, salvettiRestrict, LinearMap.coe_mk, AddHom.coe_mk]
  change (∑ t ∈ Finset.range (appendOneComp c).1.length, _) = (∑ t ∈ Finset.range c.1.length, _)
  have hrange : Finset.range (appendOneComp c).1.length = Finset.range (c.1.length + 1) := by
    simp [appendOneComp]
  rw [hrange, Finset.sum_range_succ]
  have hzero : (if ht : c.1.length < (appendOneComp c).1.length then
      ∑ a ∈ Finset.Ico 1 ((appendOneComp c).1[c.1.length]'ht),
        if ha : 1 ≤ a ∧ a < (appendOneComp c).1[c.1.length]'ht then
          (salvettiWeight a ((appendOneComp c).1[c.1.length]'ht - a) : R) *
            f (splitComp (appendOneComp c) c.1.length ht a ha.1 ha.2)
        else 0
      else 0) = 0 := by
    simp [appendOneComp]
  rw [hzero, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hlt : t < c.1.length := Finset.mem_range.mp ht
  have hlt' : t < (appendOneComp c).1.length := by simp [appendOneComp]; omega
  have hget : (appendOneComp c).1[t]'hlt' = c.1[t]'hlt := List.getElem_append_left hlt
  simp only [hlt, hlt', ↓reduceDIte, hget]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with ha
  · congr 2
    apply Subtype.ext
    change splitList (c.1 ++ [1]) t a = splitList c.1 t a ++ [1]
    unfold splitList
    have hgd : (c.1 ++ [1]).getD t 0 = c.1.getD t 0 := by
      rw [getD_eq_getElem (by simp; omega), getD_eq_getElem hlt, List.getElem_append_left hlt]
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
      List.drop_append_of_le_length hlt, hgd]
    simp [List.append_assoc]
  · rfl

/-- Induced $R$-linear map on Salvetti cohomology
$\pi_n^* \colon H^k(C_{\mathrm{Sal}}^\bullet(n + 1; R)) \to
H^k(C_{\mathrm{Sal}}^\bullet(n; R))$. -/
def salvettiRestrictCohomology (R : Type u) [CommRing R] (n k : ℕ) :
    salvettiCohomology R (n + 1) k →ₗ[R] salvettiCohomology R n k :=
  Submodule.mapQ _ _
    ((salvettiRestrict R n k).restrict fun f hf ↦ by
      rw [LinearMap.mem_ker] at hf ⊢
      have hcomm := LinearMap.congr_fun (salvettiRestrict_comp_salvettiDiff R n k) f
      simp only [LinearMap.comp_apply] at hcomm
      rw [← hcomm, hf, map_zero])
    (by
      intro x hx
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx ⊢
      change salvettiRestrict R n k x.1 ∈ salvettiB R n k
      cases k with
      | zero =>
        simp only [salvettiB, Submodule.mem_bot] at hx ⊢
        rw [hx, map_zero]
      | succ k =>
        obtain ⟨y, hy⟩ := hx
        refine ⟨salvettiRestrict R n k y, ?_⟩
        have hcomm := LinearMap.congr_fun (salvettiRestrict_comp_salvettiDiff R n k) y
        simp only [LinearMap.comp_apply] at hcomm
        rw [← hcomm, hy])

/-- Explicit action of `salvettiRestrictCohomology` on a cocycle class. -/
theorem salvettiRestrictCohomology_mk (R : Type u) [CommRing R] (n k : ℕ)
    (z : salvettiZ R (n + 1) k) :
    salvettiRestrictCohomology R n k (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨salvettiRestrict R n k z.1, by
        rw [LinearMap.mem_ker]
        have hcomm := LinearMap.congr_fun (salvettiRestrict_comp_salvettiDiff R n k) z.1
        simp only [LinearMap.comp_apply] at hcomm
        rw [← hcomm, LinearMap.mem_ker.mp z.2, map_zero]⟩ := by
  rfl

/-- Vanishing of Salvetti cohomology in degrees $k \ge n$ for every $n \ge 1$. -/
theorem subsingleton_salvettiCohomology_of_le (R : Type u) [CommRing R] {n k : ℕ}
    (hn : 1 ≤ n) (hk : n ≤ k) :
    Subsingleton (salvettiCohomology R n k) := by
  have : IsEmpty (SalvettiComp n k) := isEmpty_salvettiComp_of_le hn hk
  have : Subsingleton (SalvettiCochain R n k) := inferInstance
  have : Subsingleton (salvettiZ R n k) := inferInstance
  exact Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)

/-- Sharpness of `hn : 1 ≤ n` in `isEmpty_salvettiComp_of_le`: at `n = k = 0`, the empty
composition `[]` belongs to `SalvettiComp 0 0`. -/
theorem nonempty_salvettiComp_zero_zero : Nonempty (SalvettiComp 0 0) :=
  ⟨⟨[], by simp⟩⟩

/-- Every part of a degree-$0$ Salvetti composition equals $1$. -/
theorem mem_salvettiComp_zero_eq_one {n : ℕ} (c : SalvettiComp n 0) :
    ∀ a ∈ c.1, a = 1 := by
  intro a ha
  by_contra hne
  have hge2 : 2 ≤ a := by have := c.2.1 a ha; omega
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ha
  have h1 : l₁.length ≤ l₁.sum := by
    have := List.sum_le_sum (l := l₁) (f := fun _ ↦ 1) (g := id)
      (fun x hx ↦ c.2.1 x (by rw [hl]; simp [hx]))
    simpa [List.sum_const_nat] using this
  have h2 : l₂.length ≤ l₂.sum := by
    have := List.sum_le_sum (l := l₂) (f := fun _ ↦ 1) (g := id)
      (fun x hx ↦ c.2.1 x (by rw [hl]; simp [hx]))
    simpa [List.sum_const_nat] using this
  have hsum := c.2.2.1
  have hlen := c.2.2.2
  rw [hl, List.sum_append, List.sum_cons] at hsum
  rw [hl, List.length_append, List.length_cons] at hlen
  omega

/-- Unconditional $n \le 1$, degree-$0$ base case under standard Lean axioms: for `n ≤ 1`,
`salvettiCohomology R n 0 ≃ₗ[R] R`. -/
def salvettiCohomologyZeroLinearEquivOfLeOne (R : Type u) [CommRing R] {n : ℕ} (hn : n ≤ 1) :
    salvettiCohomology R n 0 ≃ₗ[R] R := by
  have huniq : Unique (SalvettiComp n 0) :=
    match n, hn with
    | 0, _ =>
      ⟨⟨⟨[], by simp⟩⟩, fun c ↦
        Subtype.ext (List.eq_nil_of_length_eq_zero (by have := c.2.2.2; omega))⟩
    | 1, _ =>
      ⟨⟨⟨[1], by simp⟩⟩, fun c ↦ Subtype.ext (by
        have hlen : c.1.length = 1 := by have := c.2.2.2; omega
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
        have hsum := c.2.2.1
        rw [ha, List.sum_singleton] at hsum
        rw [ha, hsum]; rfl)⟩
  have hker : salvettiZ R n 0 = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [LinearMap.mem_ker]
    funext c
    have hlen : c.1.length = 0 := by have := c.2.2.2; omega
    have hsum := c.2.2.1
    rw [List.eq_nil_of_length_eq_zero hlen, List.sum_nil] at hsum
    omega
  have hbot : (salvettiB R n 0).comap (salvettiZ R n 0).subtype = ⊥ := by
    simp [salvettiB]
  exact (Submodule.quotEquivOfEqBot _ hbot)
    ≪≫ₗ (LinearEquiv.ofEq _ _ hker ≪≫ₗ Submodule.topEquiv)
    ≪≫ₗ LinearEquiv.funUnique (SalvettiComp n 0) R R

end BraidGroup

end PaperLib

end
