module

public import PaperLib.CategoryTheory.Preadditive.MorphismIdeal
public import PaperLib.Combinatorics.Enumerative.Krattenthaler
public import PaperLib.RepresentationTheory.Quiver.OrientedPath
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.CategoryTheory.Quotient.Linear
public import Mathlib.CategoryTheory.Quotient.Preadditive
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.SMul
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Mat

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Dyck Path Peak Counts, Cañadas–Rios Dyck Path Categories, and Type-A Interval Bijection

Formalizes Dyck path peak counting (`DyckWord.peakCount`), peak-index and up/down prefix vectors
(`DyckWord.upBeforeDown`, `DyckWord.downBeforeUp`), the unconditional Gabriel
interval-to-Dyck-path bijection `TauCeti.OrientedPathQuiver.intervalRep_dyckWord_bijection` (under
standard Lean axioms), and the Cañadas–Rios $\mathbb{F}$-linear additive category `(D_{2n}, R)` of
Dyck paths (`RepresentationTheory.DyckPathCategory`) together with the full subcategory
`RepresentationTheory.dyckPathPeakSubcat` (`C_{2n}`) of objects supported on Dyck paths with
`n - 1` peaks.

## Main declarations

* `DyckWord.peakCount`, `DyckWord.upBeforeDown`, `DyckWord.downBeforeUp`.
* `TauCeti.OrientedPathQuiver.intervalToDyckWord`,
  `TauCeti.OrientedPathQuiver.intervalPairEquivDyckWordPeakSubOne`,
  `TauCeti.OrientedPathQuiver.intervalRep_dyckWord_bijection`.
* `RepresentationTheory.DyckPathGen`, `RepresentationTheory.dyckBlock`,
  `RepresentationTheory.dyckSupp`, `RepresentationTheory.pathSuppInter`,
  `RepresentationTheory.DyckShiftRel`, `RepresentationTheory.DyckShiftQuiver`,
  `RepresentationTheory.FreeShiftPathCat`, `RepresentationTheory.dyckIdealGenerators`,
  `RepresentationTheory.dyckShiftIdeal`, `RepresentationTheory.DyckPathCategory`,
  `RepresentationTheory.dyckPathPeakSubcat`.
-/

public section

universe u

open DyckStep CategoryTheory CategoryTheory.Limits

/-! ### 1. Dyck Word Peak Count and Up/Down Prefix Coordinates -/

namespace DyckWord

/-- Number of peaks (`UD` corners) of a Dyck word `p`. -/
def peakCount (p : DyckWord) : ℕ := p.peakFinset.card

/-- Definitional unfolding of `DyckWord.peakCount`. -/
theorem peakCount_def (p : DyckWord) : p.peakCount = p.peakFinset.card := (rfl)

/-- At semilength `0`, `peakCount` is `0`. -/
@[simp] theorem peakCount_zero : (0 : DyckWord).peakCount = 0 := by
  have h : (0 : DyckWord).peakFinset = ∅ := by
    ext k
    have h0 : (0 : DyckWord).toList = [] := rfl
    simp only [Finset.notMem_empty, iff_false, mem_peakFinset, isPeak_def, h0]
    rintro ⟨h1, _⟩
    simp at h1
  rw [peakCount_def, h, Finset.card_empty]

/-- Every Dyck word `p` has `p.peakCount ≤ p.semilength`. -/
theorem peakCount_le_semilength (p : DyckWord) : p.peakCount ≤ p.semilength := by
  have hsub : p.peakFinset ⊆ Finset.image Fin.val (p.upStepFinset rfl) := by
    intro k hk
    rw [mem_peakFinset, isPeak_iff] at hk
    obtain ⟨hlt, hU, _⟩ := hk
    have hlen : p.toList.length = 2 * p.semilength := p.two_mul_semilength_eq_length.symm
    have hk_lt : k < 2 * p.semilength := by omega
    rw [Finset.mem_image]
    refine ⟨⟨k, hk_lt⟩, ?_, rfl⟩
    rw [mem_upStepFinset, List.getElem?_eq_getElem (by omega)]
    exact congrArg some hU
  calc
    p.peakCount = p.peakFinset.card := by rw [peakCount_def]
    _ ≤ (Finset.image Fin.val (p.upStepFinset rfl)).card := Finset.card_le_card hsub
    _ ≤ (p.upStepFinset rfl).card := Finset.card_image_le
    _ = p.semilength := card_upStepFinset p rfl

private def nthIndexAux (s : DyckStep) : List DyckStep → ℕ → ℕ
  | [], _ => 0
  | x :: xs, 0 => if x = s then 0 else nthIndexAux s xs 0 + 1
  | x :: xs, k + 1 => if x = s then nthIndexAux s xs k + 1 else nthIndexAux s xs (k + 1) + 1

private theorem nthIndexAux_eq_length_of_split (s : DyckStep) :
    ∀ (l₁ l₂ : List DyckStep) (k : ℕ), l₁.count s = k →
      nthIndexAux s (l₁ ++ s :: l₂) k = l₁.length
  | [], _, _, hk => by
    subst hk; simp [nthIndexAux]
  | x :: xs, l₂, k, hk => by
    by_cases hxs : x = s
    · subst hxs
      have hk_eq : k = xs.count x + 1 := by simpa [List.count_cons_self] using hk.symm
      subst hk_eq
      simp [nthIndexAux, nthIndexAux_eq_length_of_split x xs l₂ (xs.count x) rfl]
    · have hk' : xs.count s = k := by simpa [List.count_cons_of_ne hxs] using hk
      cases k with
      | zero => simp [nthIndexAux, hxs, nthIndexAux_eq_length_of_split s xs l₂ 0 hk']
      | succ k => simp [nthIndexAux, hxs, nthIndexAux_eq_length_of_split s xs l₂ (k + 1) hk']

private theorem exists_split_of_lt_count (s : DyckStep) :
    ∀ (l : List DyckStep) (k : ℕ), k < l.count s →
      ∃ l₁ l₂ : List DyckStep, l = l₁ ++ s :: l₂ ∧ l₁.count s = k
  | [], _, hk => by simp at hk
  | x :: xs, k, hk => by
    by_cases hxs : x = s
    · subst hxs
      cases k with
      | zero => exact ⟨[], xs, rfl, rfl⟩
      | succ k =>
        rw [List.count_cons_self] at hk
        obtain ⟨l₁, l₂, rfl, hc⟩ := exists_split_of_lt_count x xs k (by omega)
        exact ⟨x :: l₁, l₂, rfl, by simp [List.count_cons_self, hc]⟩
    · rw [List.count_cons_of_ne hxs] at hk
      obtain ⟨l₁, l₂, rfl, hc⟩ := exists_split_of_lt_count s xs k hk
      exact ⟨x :: l₁, l₂, rfl, by simp [List.count_cons_of_ne hxs, hc]⟩

private lemma dyck_count_U_D (p : DyckWord) :
    p.toList.count U = p.semilength ∧ p.toList.count D = p.semilength := by
  have hsum : ∀ l : List DyckStep, l.count U + l.count D = l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => rcases DyckStep.dichotomy x with rfl | rfl <;> simp <;> omega
  have h1 := hsum p.toList
  have h2 := p.count_U_eq_count_D
  have h3 := p.two_mul_semilength_eq_length
  omega

/-- Number of `U`-steps strictly before the `k`-th `D`-step (`0`-indexed) of `p`, i.e., `m_{k+1}`
in Cañadas–Gaviria–Rios–Espinosa's coordinate vector `v_G`. -/
def upBeforeDown (p : DyckWord) (k : ℕ) : ℕ :=
  (p.toList.take (nthIndexAux D p.toList k)).count U

/-- Number of `D`-steps strictly before the `k`-th `U`-step (`0`-indexed) of `p`, i.e., `λ_i`
for the `(n + 1 - i)`-th `U`-step. -/
def downBeforeUp (p : DyckWord) (k : ℕ) : ℕ :=
  (p.toList.take (nthIndexAux U p.toList k)).count D

/-- Prefix-splitting formula for `DyckWord.upBeforeDown`. -/
theorem upBeforeDown_eq_of_split {p : DyckWord} {l₁ l₂ : List DyckStep} {k : ℕ}
    (hl : p.toList = l₁ ++ D :: l₂) (hk : l₁.count D = k) :
    p.upBeforeDown k = l₁.count U := by
  unfold upBeforeDown
  rw [hl, nthIndexAux_eq_length_of_split D l₁ l₂ k hk, List.take_left]

/-- Prefix-splitting formula for `DyckWord.downBeforeUp`. -/
theorem downBeforeUp_eq_of_split {p : DyckWord} {l₁ l₂ : List DyckStep} {k : ℕ}
    (hl : p.toList = l₁ ++ U :: l₂) (hk : l₁.count U = k) :
    p.downBeforeUp k = l₁.count D := by
  unfold downBeforeUp
  rw [hl, nthIndexAux_eq_length_of_split U l₁ l₂ k hk, List.take_left]

/-- Decomposition of `p.toList` at the `k`-th `D`-step (`k < p.semilength`). -/
theorem exists_split_D (p : DyckWord) {k : ℕ} (hk : k < p.semilength) :
    ∃ l₁ l₂ : List DyckStep,
      p.toList = l₁ ++ D :: l₂ ∧ l₁.count D = k ∧ p.upBeforeDown k = l₁.count U := by
  obtain ⟨l₁, l₂, hl, hc⟩ := exists_split_of_lt_count D p.toList k ((dyck_count_U_D p).2 ▸ hk)
  exact ⟨l₁, l₂, hl, hc, upBeforeDown_eq_of_split hl hc⟩

/-- Decomposition of `p.toList` at the `k`-th `U`-step (`k < p.semilength`). -/
theorem exists_split_U (p : DyckWord) {k : ℕ} (hk : k < p.semilength) :
    ∃ l₁ l₂ : List DyckStep,
      p.toList = l₁ ++ U :: l₂ ∧ l₁.count U = k ∧ p.downBeforeUp k = l₁.count D := by
  obtain ⟨l₁, l₂, hl, hc⟩ := exists_split_of_lt_count U p.toList k ((dyck_count_U_D p).1 ▸ hk)
  exact ⟨l₁, l₂, hl, hc, downBeforeUp_eq_of_split hl hc⟩

end DyckWord

/-! ### 2. Gabriel Interval Representations and Dyck Paths with `n - 1` Peaks -/

namespace TauCeti.OrientedPathQuiver

/-- Helper constructing the Dyck word of semilength `n` and `n - 1` peaks associated to an
interval `[a, b]` with `0 ≤ a ≤ b ≤ n - 2`:
`(UD)^a ++ [U] ++ (UD)^(b - a + 1) ++ [D] ++ (UD)^(n - 2 - b)`. -/
def intervalToDyckList (n a b : ℕ) : List DyckStep :=
  List.flatten (List.replicate a [U, D]) ++
    [U] ++ List.flatten (List.replicate (b - a + 1) [U, D]) ++ [D] ++
    List.flatten (List.replicate (n - 2 - b) [U, D])

private lemma length_flatten_ud (m : ℕ) :
    (List.flatten (List.replicate m [U, D])).length = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    simp; omega

private lemma count_flatten_ud (m : ℕ) (s : DyckStep) :
    (List.flatten (List.replicate m [U, D])).count s = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.count_append, ih]
    cases s <;> simp <;> omega

private lemma count_D_le_count_U_flatten_ud (m i : ℕ) :
    ((List.flatten (List.replicate m [U, D])).take i).count D ≤
      ((List.flatten (List.replicate m [U, D])).take i).count U := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.take_append,
      List.count_append, List.count_append]
    rcases le_or_gt i 2 with hi | hi
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    · have hlen2 : ([U, D] : List DyckStep).length = 2 := rfl
      rw [hlen2, List.take_of_length_le (by rw [hlen2]; omega),
        show ([U, D] : List DyckStep).count D = 1 from rfl,
        show ([U, D] : List DyckStep).count U = 1 from rfl]
      have := ih (i - 2)
      omega

private lemma isDyck_intervalToDyckList (n a b : ℕ) :
    (intervalToDyckList n a b).count U = (intervalToDyckList n a b).count D ∧
      ∀ i, ((intervalToDyckList n a b).take i).count D ≤
        ((intervalToDyckList n a b).take i).count U := by
  have h1 : intervalToDyckList n a b =
      List.flatten (List.replicate a [U, D]) ++
        ([U] ++ List.flatten (List.replicate (b - a + 1) [U, D]) ++ [D]) ++
        List.flatten (List.replicate (n - 2 - b) [U, D]) := by
    simp [intervalToDyckList, List.append_assoc]
  have hmid_bal :
      ([U] ++ List.flatten (List.replicate (b - a + 1) [U, D]) ++ [D]).count U =
      ([U] ++ List.flatten (List.replicate (b - a + 1) [U, D]) ++ [D]).count D := by
    simp [count_flatten_ud]
  have hmid_pref : ∀ i,
      (([U] ++ List.flatten (List.replicate (b - a + 1) [U, D]) ++ [D]).take i).count D ≤
      (([U] ++ List.flatten (List.replicate (b - a + 1) [U, D]) ++ [D]).take i).count U := by
    intro i
    cases i with
    | zero => simp
    | succ i =>
      rw [List.append_assoc, List.singleton_append, List.take_succ_cons,
        List.count_cons_of_ne (by decide), List.count_cons_self]
      rw [List.take_append, List.count_append, List.count_append]
      have hmid := count_D_le_count_U_flatten_ud (b - a + 1) i
      have htail :
          (([D]).take (i - (List.flatten (List.replicate (b - a + 1) [U, D])).length)).count D ≤
            1 :=
        (List.count_le_length).trans (by simp [List.length_take])
      have hlen := length_flatten_ud (b - a + 1)
      by_cases hi : i ≤ (List.flatten (List.replicate (b - a + 1) [U, D])).length
      · rw [Nat.sub_eq_zero_of_le hi, List.take_zero]
        simp; omega
      · have hi' : (List.flatten (List.replicate (b - a + 1) [U, D])).length ≤ i := by omega
        rw [List.take_of_length_le hi', count_flatten_ud, count_flatten_ud]
        omega
  have hpair : ∀ (l₁ l₂ : List DyckStep),
      l₁.count U = l₁.count D →
      (∀ i, (l₁.take i).count D ≤ (l₁.take i).count U) →
      (∀ i, (l₂.take i).count D ≤ (l₂.take i).count U) →
      ∀ i, ((l₁ ++ l₂).take i).count D ≤ ((l₁ ++ l₂).take i).count U := by
    intro l₁ l₂ hbal hl₁ hl₂ i
    rw [List.take_append, List.count_append, List.count_append]
    by_cases hi : i ≤ l₁.length
    · rw [Nat.sub_eq_zero_of_le hi, List.take_zero]
      simp only [List.count_nil, add_zero]
      exact hl₁ i
    · rw [List.take_of_length_le (by omega), hbal]
      have := hl₂ (i - l₁.length); omega
  constructor
  · rw [h1]; simp only [List.count_append, count_flatten_ud]
    rw [show ([U] : List DyckStep).count U = 1 from rfl,
      show ([D] : List DyckStep).count U = 0 from rfl,
      show ([U] : List DyckStep).count D = 0 from rfl,
      show ([D] : List DyckStep).count D = 1 from rfl]
    omega
  · rw [h1]
    refine hpair _ _ ?_ ?_ (count_D_le_count_U_flatten_ud (n - 2 - b))
    · simp only [List.count_append, count_flatten_ud]
      rw [show ([U] : List DyckStep).count U = 1 from rfl,
        show ([D] : List DyckStep).count U = 0 from rfl,
        show ([U] : List DyckStep).count D = 0 from rfl,
        show ([D] : List DyckStep).count D = 1 from rfl]
      omega
    · exact hpair _ _ (by simp [count_flatten_ud]) (count_D_le_count_U_flatten_ud a) hmid_pref

/-- Explicit Dyck word of semilength `n` and `n - 1` peaks associated to an interval `[a, b]`
on `OrientedPathQuiver (n - 2) dir`. -/
def intervalToDyckWord (n a b : ℕ) : DyckWord where
  toList := intervalToDyckList n a b
  count_U_eq_count_D := (isDyck_intervalToDyckList n a b).1
  count_D_le_count_U := (isDyck_intervalToDyckList n a b).2

@[simp]
theorem toList_intervalToDyckWord (n a b : ℕ) :
    (intervalToDyckWord n a b).toList = intervalToDyckList n a b := (rfl)

private lemma length_intervalToDyckList (n a b : ℕ) (hn : 2 ≤ n) (hab : a ≤ b)
    (hb : b ≤ n - 2) : (intervalToDyckList n a b).length = 2 * n := by
  simp only [intervalToDyckList, List.length_append, List.length_cons, List.length_nil,
    length_flatten_ud]
  omega

/-- Semilength of `intervalToDyckWord n a b` is `n` whenever `2 ≤ n`, `a ≤ b`, `b ≤ n - 2`. -/
theorem semilength_intervalToDyckWord (n a b : ℕ) (hn : 2 ≤ n) (hab : a ≤ b)
    (hb : b ≤ n - 2) : (intervalToDyckWord n a b).semilength = n := by
  have h := (intervalToDyckWord n a b).two_mul_semilength_eq_length
  rw [toList_intervalToDyckWord, length_intervalToDyckList n a b hn hab hb] at h
  omega

private lemma flatten_ud_getElem?_even (m k : ℕ) (hk : k < m) :
    (List.flatten (List.replicate m [U, D]))[2 * k]? = some U := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons]
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k < m := by omega
      rw [List.getElem?_append_right (by simp)]
      simp only [List.length_cons, List.length_nil]
      simpa [show 2 * (k + 1) - 2 = 2 * k by omega] using ih k hk'

private lemma flatten_ud_getElem?_odd (m k : ℕ) (hk : k < m) :
    (List.flatten (List.replicate m [U, D]))[2 * k + 1]? = some D := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons]
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k < m := by omega
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      simpa [show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega] using ih k hk'

/-- Closed-form step lookup for `intervalToDyckList n a b` (`k < 2 * n`). -/
theorem intervalToDyckList_getElem? (n a b k : ℕ) (_hn : 2 ≤ n) (hab : a ≤ b)
    (_hb : b ≤ n - 2) (hk : k < 2 * n) :
    (intervalToDyckList n a b)[k]? =
      if k < 2 * a then some (if k % 2 = 0 then U else D)
      else if k = 2 * a then some U
      else if k < 2 * b + 3 then some (if (k - 2 * a - 1) % 2 = 0 then U else D)
      else if k = 2 * b + 3 then some D
      else some (if (k - 2 * b - 4) % 2 = 0 then U else D) := by
  have hp_list : intervalToDyckList n a b =
      List.flatten (List.replicate a [U, D]) ++ ([U] ++
      (List.flatten (List.replicate (b - a + 1) [U, D]) ++ ([D] ++
      List.flatten (List.replicate (n - 2 - b) [U, D])))) := by
    simp [intervalToDyckList, List.append_assoc]
  have hL1 := length_flatten_ud a
  have hL2 := length_flatten_ud (b - a + 1)
  by_cases h1 : k < 2 * a
  · rw [ite_eq_left h1, hp_list, List.getElem?_append_left (by omega)]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [ite_eq_left (by omega : (2 * j) % 2 = 0)]
      exact flatten_ud_getElem?_even a j (by omega)
    · rw [ite_eq_right (by omega : (2 * j + 1) % 2 ≠ 0)]
      exact flatten_ud_getElem?_odd a j (by omega)
  · rw [ite_eq_right h1, hp_list, List.getElem?_append_right (by omega), hL1]
    by_cases h2 : k = 2 * a
    · subst h2; simp
    · rw [ite_eq_right h2, show k - 2 * a = (k - 2 * a - 1) + 1 by omega,
        List.singleton_append, List.getElem?_cons_succ]
      by_cases h3 : k < 2 * b + 3
      · rw [ite_eq_left h3, List.getElem?_append_left (by omega)]
        rcases Nat.even_or_odd' (k - 2 * a - 1) with ⟨j, hj | hj⟩
        · have hm1 : (k - 2 * a - 1 + 1 - 1) % 2 = 0 := by omega
          rw [ite_eq_left hm1, hj]
          exact flatten_ud_getElem?_even (b - a + 1) j (by omega)
        · have hm1 : (k - 2 * a - 1 + 1 - 1) % 2 ≠ 0 := by omega
          rw [ite_eq_right hm1, hj]
          exact flatten_ud_getElem?_odd (b - a + 1) j (by omega)
      · rw [ite_eq_right h3, List.getElem?_append_right (by omega), hL2,
          show k - 2 * a - 1 - 2 * (b - a + 1) = k - (2 * b + 3) by omega]
        by_cases h4 : k = 2 * b + 3
        · subst h4; simp
        · rw [ite_eq_right h4, show k - (2 * b + 3) = (k - 2 * b - 4) + 1 by omega,
            List.singleton_append, List.getElem?_cons_succ]
          rcases Nat.even_or_odd' (k - 2 * b - 4) with ⟨j, hj | hj⟩
          · rw [ite_eq_left (by omega : (k - 2 * b - 4) % 2 = 0), hj]
            exact flatten_ud_getElem?_even (n - 2 - b) j (by omega)
          · rw [ite_eq_right (by omega : (k - 2 * b - 4) % 2 ≠ 0), hj]
            exact flatten_ud_getElem?_odd (n - 2 - b) j (by omega)

/-- Peak count of `intervalToDyckWord n a b` is `n - 1` whenever `2 ≤ n`, `a ≤ b`, `b ≤ n - 2`. -/
theorem peakCount_intervalToDyckWord (n a b : ℕ) (hn : 2 ≤ n) (hab : a ≤ b)
    (hb : b ≤ n - 2) : (intervalToDyckWord n a b).peakCount = n - 1 := by
  classical
  set p := intervalToDyckWord n a b
  have hlen : p.toList.length = 2 * n := length_intervalToDyckList n a b hn hab hb
  let f : ℕ → ℕ := fun i ↦
    if i < a then 2 * i
    else if i ≤ b then 2 * i + 1
    else 2 * i + 2
  have hf_lt : ∀ i ∈ Finset.range (n - 1), f i + 1 < 2 * n := fun i hi ↦ by
    rw [Finset.mem_range] at hi; dsimp only [f]
    by_cases hia : i < a
    · rw [ite_eq_left hia]; omega
    · by_cases hib : i ≤ b
      · rw [ite_eq_right hia, ite_eq_left hib]; omega
      · rw [ite_eq_right hia, ite_eq_right hib]; omega
  have hget : ∀ k, k < 2 * n → p.toList[k]? =
      if k < 2 * a then some (if k % 2 = 0 then U else D)
      else if k = 2 * a then some U
      else if k < 2 * b + 3 then some (if (k - 2 * a - 1) % 2 = 0 then U else D)
      else if k = 2 * b + 3 then some D
      else some (if (k - 2 * b - 4) % 2 = 0 then U else D) := fun k hk ↦
    intervalToDyckList_getElem? n a b k hn hab hb hk
  have hpeak_iff : ∀ k : ℕ, k ∈ p.peakFinset ↔ ∃ i ∈ Finset.range (n - 1), f i = k := by
    intro k
    rw [DyckWord.mem_peakFinset, DyckWord.isPeak_def]
    constructor
    · rintro ⟨hkU, hkD⟩
      have hlt1 : k + 1 < 2 * n := by
        by_contra hge
        have hnone : p.toList[k + 1]? = none := List.getElem?_eq_none (by omega)
        rw [hnone] at hkD; simp at hkD
      rw [hget k (by omega)] at hkU
      rw [hget (k + 1) hlt1] at hkD
      by_cases c1 : k < 2 * a
      · have ke : k % 2 = 0 := by
          rw [ite_eq_left c1] at hkU
          by_contra hm; rw [ite_eq_right hm] at hkU; simp at hkU
        refine ⟨k / 2, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [f]; rw [ite_eq_left (by omega)]; omega
      · by_cases c2 : k = 2 * a
        · subst c2
          have c1' : ¬ (2 * a + 1 < 2 * a) := by omega
          have c2' : 2 * a + 1 ≠ 2 * a := by omega
          have c3' : 2 * a + 1 < 2 * b + 3 := by omega
          rw [ite_eq_right c1', ite_eq_right c2', ite_eq_left c3',
            ite_eq_left (by omega : (2 * a + 1 - 2 * a - 1) % 2 = 0)] at hkD
          simp at hkD
        · by_cases c3 : k < 2 * b + 3
          · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3] at hkU
            have ke : (k - 2 * a - 1) % 2 = 0 := by
              by_contra hm; rw [ite_eq_right hm] at hkU; simp at hkU
            have hk_lt2 : k < 2 * b + 2 := by omega
            refine ⟨(k - 1) / 2, Finset.mem_range.mpr (by omega), ?_⟩
            dsimp only [f]
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            omega
          · by_cases c4 : k = 2 * b + 3
            · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4] at hkU
              simp at hkU
            · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4] at hkU
              have ke : (k - 2 * b - 4) % 2 = 0 := by
                by_contra hm; rw [ite_eq_right hm] at hkU; simp at hkU
              refine ⟨(k - 2) / 2, Finset.mem_range.mpr (by omega), ?_⟩
              dsimp only [f]
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              omega
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      have hf1 : f i + 1 < 2 * n := hf_lt i (Finset.mem_range.mpr hi)
      by_cases hia : i < a
      · have hfi : f i = 2 * i := by dsimp only [f]; rw [ite_eq_left hia]
        rw [hfi, hget (2 * i) (by omega), hget (2 * i + 1) (by omega)]
        refine ⟨?_, ?_⟩
        · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      · by_cases hib : i ≤ b
        · have hfi : f i = 2 * i + 1 := by
            dsimp only [f]; rw [ite_eq_right hia, ite_eq_left hib]
          rw [hfi, hget (2 * i + 1) (by omega), hget (2 * i + 2) (by omega)]
          refine ⟨?_, ?_⟩
          · have c1 : ¬ (2 * i + 1 < 2 * a) := by omega
            have c2 : 2 * i + 1 ≠ 2 * a := by omega
            have c3 : 2 * i + 1 < 2 * b + 3 := by omega
            rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3,
              ite_eq_left (by omega : (2 * i + 1 - 2 * a - 1) % 2 = 0)]
          · have d1 : ¬ (2 * i + 2 < 2 * a) := by omega
            have d2 : 2 * i + 2 ≠ 2 * a := by omega
            have d3 : 2 * i + 2 < 2 * b + 3 := by omega
            rw [ite_eq_right d1, ite_eq_right d2, ite_eq_left d3,
              ite_eq_right (by omega : (2 * i + 2 - 2 * a - 1) % 2 ≠ 0)]
        · have hfi : f i = 2 * i + 2 := by
            dsimp only [f]; rw [ite_eq_right hia, ite_eq_right hib]
          rw [hfi, hget (2 * i + 2) (by omega), hget (2 * i + 3) (by omega)]
          refine ⟨?_, ?_⟩
          · have c1 : ¬ (2 * i + 2 < 2 * a) := by omega
            have c2 : 2 * i + 2 ≠ 2 * a := by omega
            have c3 : ¬ (2 * i + 2 < 2 * b + 3) := by omega
            have c4 : 2 * i + 2 ≠ 2 * b + 3 := by omega
            rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4,
              ite_eq_left (by omega : (2 * i + 2 - 2 * b - 4) % 2 = 0)]
          · have d1 : ¬ (2 * i + 3 < 2 * a) := by omega
            have d2 : 2 * i + 3 ≠ 2 * a := by omega
            have d3 : ¬ (2 * i + 3 < 2 * b + 3) := by omega
            have d4 : 2 * i + 3 ≠ 2 * b + 3 := by omega
            rw [ite_eq_right d1, ite_eq_right d2, ite_eq_right d3, ite_eq_right d4,
              ite_eq_right (by omega : (2 * i + 3 - 2 * b - 4) % 2 ≠ 0)]
  have hf_inj : Set.InjOn f (Finset.range (n - 1)) := by
    intro i hi j hj hfeq
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    dsimp only [f] at hfeq
    by_cases hia : i < a <;> by_cases hja : j < a
    · rw [ite_eq_left hia, ite_eq_left hja] at hfeq; omega
    · by_cases hjb : j ≤ b <;> [rw [ite_eq_left hia, ite_eq_right hja, ite_eq_left hjb] at hfeq;
        rw [ite_eq_left hia, ite_eq_right hja, ite_eq_right hjb] at hfeq] <;> omega
    · by_cases hib : i ≤ b <;> [rw [ite_eq_right hia, ite_eq_left hib, ite_eq_left hja] at hfeq;
        rw [ite_eq_right hia, ite_eq_right hib, ite_eq_left hja] at hfeq] <;> omega
    · by_cases hib : i ≤ b <;> by_cases hjb : j ≤ b
      · rw [ite_eq_right hia, ite_eq_left hib, ite_eq_right hja, ite_eq_left hjb] at hfeq; omega
      · rw [ite_eq_right hia, ite_eq_left hib, ite_eq_right hja, ite_eq_right hjb] at hfeq; omega
      · rw [ite_eq_right hia, ite_eq_right hib, ite_eq_right hja, ite_eq_left hjb] at hfeq; omega
      · rw [ite_eq_right hia, ite_eq_right hib, ite_eq_right hja, ite_eq_right hjb] at hfeq; omega
  have hset : p.peakFinset = (Finset.range (n - 1)).image f := by
    ext k; rw [hpeak_iff, Finset.mem_image]
  rw [DyckWord.peakCount_def, hset, Finset.card_image_of_injOn hf_inj, Finset.card_range]

private lemma intervalToDyckWord_fst_ne_of_lt {n a₁ b₁ a₂ b₂ : ℕ} (hn : 2 ≤ n)
    (ha₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ n - 2) (ha₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ n - 2) (hlt : a₁ < a₂) :
    intervalToDyckWord n a₁ b₁ ≠ intervalToDyckWord n a₂ b₂ := by
  intro heq
  have gk := congrArg (fun p : DyckWord ↦ p.toList[2 * a₁ + 1]?) heq
  simp only [toList_intervalToDyckWord] at gk
  rw [intervalToDyckList_getElem? n a₁ b₁ (2 * a₁ + 1) hn ha₁ hb₁ (by omega),
    intervalToDyckList_getElem? n a₂ b₂ (2 * a₁ + 1) hn ha₂ hb₂ (by omega)] at gk
  have p1 : ¬ (2 * a₁ + 1 < 2 * a₁) := by omega
  have p2 : 2 * a₁ + 1 ≠ 2 * a₁ := by omega
  have p3 : 2 * a₁ + 1 < 2 * b₁ + 3 := by omega
  have p4 : 2 * a₁ + 1 < 2 * a₂ := by omega
  rw [ite_eq_right p1, ite_eq_right p2, ite_eq_left p3, ite_eq_left p4,
    ite_eq_left (by omega : (2 * a₁ + 1 - 2 * a₁ - 1) % 2 = 0),
    ite_eq_right (by omega : (2 * a₁ + 1) % 2 ≠ 0)] at gk
  simp at gk

private lemma intervalToDyckWord_snd_ne_of_lt {n a b₁ b₂ : ℕ} (hn : 2 ≤ n)
    (ha₁ : a ≤ b₁) (hb₁ : b₁ ≤ n - 2) (ha₂ : a ≤ b₂) (hb₂ : b₂ ≤ n - 2) (hlt : b₁ < b₂) :
    intervalToDyckWord n a b₁ ≠ intervalToDyckWord n a b₂ := by
  intro heq
  have gk := congrArg (fun p : DyckWord ↦ p.toList[2 * b₁ + 3]?) heq
  simp only [toList_intervalToDyckWord] at gk
  rw [intervalToDyckList_getElem? n a b₁ (2 * b₁ + 3) hn ha₁ hb₁ (by omega),
    intervalToDyckList_getElem? n a b₂ (2 * b₁ + 3) hn ha₂ hb₂ (by omega)] at gk
  have p1 : ¬ (2 * b₁ + 3 < 2 * a) := by omega
  have p2 : 2 * b₁ + 3 ≠ 2 * a := by omega
  have p3 : ¬ (2 * b₁ + 3 < 2 * b₁ + 3) := by omega
  have q3 : 2 * b₁ + 3 < 2 * b₂ + 3 := by omega
  rw [ite_eq_right p1, ite_eq_right p2, ite_eq_right p3, ite_eq_left rfl,
    ite_eq_right p1, ite_eq_right p2, ite_eq_left q3,
    ite_eq_left (by omega : (2 * b₁ + 3 - 2 * a - 1) % 2 = 0)] at gk
  simp at gk

private lemma intervalToDyckWord_inj {n a₁ b₁ a₂ b₂ : ℕ} (hn : 2 ≤ n)
    (ha₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ n - 2) (ha₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ n - 2)
    (heq : intervalToDyckWord n a₁ b₁ = intervalToDyckWord n a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact absurd heq (intervalToDyckWord_fst_ne_of_lt hn ha₁ hb₁ ha₂ hb₂ hlt)
    · rfl
    · exact absurd heq.symm (intervalToDyckWord_fst_ne_of_lt hn ha₂ hb₂ ha₁ hb₁ hgt)
  subst ha
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exact absurd heq (intervalToDyckWord_snd_ne_of_lt hn ha₁ hb₁ ha₂ hb₂ hlt)
  · rfl
  · exact absurd heq.symm (intervalToDyckWord_snd_ne_of_lt hn ha₂ hb₂ ha₁ hb₁ hgt)

private lemma list_count_U_add_D (l : List DyckStep) : l.count U + l.count D = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases DyckStep.dichotomy x with rfl | rfl <;>
      simp <;> omega

private lemma sum_ite_getElem_eq_count (l : List DyckStep) :
    (∑ i : Fin l.length, if l[i.val] = U then 1 else 0) = l.count U := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    change (∑ i : Fin (xs.length + 1), if (x :: xs)[i.val] = U then 1 else 0) =
      List.count U (x :: xs)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih, add_comm]
    rcases DyckStep.dichotomy x with rfl | rfl <;> simp

private abbrev listPeakFinset (l : List DyckStep) : Finset ℕ :=
  {k ∈ Finset.range l.length | l[k]? = some U ∧ l[k + 1]? = some D}

private lemma peak_card_le_count_U (l : List DyckStep) :
    (listPeakFinset l).card ≤ l.count U := by
  classical
  have hsub : listPeakFinset l ⊆
      Finset.image Fin.val ({i : Fin l.length | l[i.val] = U} : Finset (Fin l.length)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_image]
    refine ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have h := hk.2.1
    rw [List.getElem?_eq_getElem hk.1] at h
    exact Option.some.inj h
  calc
    (listPeakFinset l).card
      ≤ (Finset.image Fin.val
          ({i : Fin l.length | l[i.val] = U} : Finset (Fin l.length))).card :=
        Finset.card_le_card hsub
    _ ≤ ({i : Fin l.length | l[i.val] = U} : Finset (Fin l.length)).card := Finset.card_image_le
    _ = l.count U := by
        rw [Finset.card_filter]
        exact sum_ite_getElem_eq_count l

private lemma card_listPeakFinset_cons_D (t : List DyckStep) :
    (listPeakFinset (D :: t)).card = (listPeakFinset t).card := by
  have h : listPeakFinset (D :: t) = Finset.image Nat.succ (listPeakFinset t) := by
    ext k; simp only [listPeakFinset, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, h1, h2⟩
      cases k with
      | zero => simp at h1
      | succ j => exact ⟨j, ⟨by simpa using hk, by simpa using h1, by simpa using h2⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h1, h2⟩, rfl⟩
      exact ⟨by simpa using hj, by simpa using h1, by simpa using h2⟩
  rw [h, Finset.card_image_of_injective _ Nat.succ_injective]

private lemma card_listPeakFinset_cons_U_U (t : List DyckStep) :
    (listPeakFinset (U :: U :: t)).card = (listPeakFinset (U :: t)).card := by
  have h : listPeakFinset (U :: U :: t) = Finset.image Nat.succ (listPeakFinset (U :: t)) := by
    ext k; simp only [listPeakFinset, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, h1, h2⟩
      cases k with
      | zero => simp at h2
      | succ j => exact ⟨j, ⟨by simpa using hk, by simpa using h1, by simpa using h2⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h1, h2⟩, rfl⟩
      exact ⟨by simpa using hj, by simpa using h1, by simpa using h2⟩
  rw [h, Finset.card_image_of_injective _ Nat.succ_injective]

private lemma card_listPeakFinset_cons_U_D (t : List DyckStep) :
    (listPeakFinset (U :: D :: t)).card = (listPeakFinset t).card + 1 := by
  have h : listPeakFinset (U :: D :: t) = insert 0 (Finset.image (· + 2) (listPeakFinset t)) := by
    ext k
    simp only [listPeakFinset, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, h1, h2⟩
      rcases k with _ | _ | j
      · left; rfl
      · simp at h1
      · right; exact ⟨j, ⟨by simpa using hk, by simpa using h1, by simpa using h2⟩, rfl⟩
    · rintro (rfl | ⟨j, ⟨hj, h1, h2⟩, rfl⟩)
      · simp
      · exact ⟨by simpa using hj, by simpa using h1, by simpa using h2⟩
  have h0 : 0 ∉ Finset.image (· + 2) (listPeakFinset t) := by simp
  rw [h, Finset.card_insert_of_notMem h0,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]

private lemma list_all_ud_of_peaks_eq_semilength :
    ∀ (k : ℕ) (xs : List DyckStep), xs.length = 2 * k →
      xs.count U = k → xs.count D = k →
      (∀ i, (xs.take i).count D ≤ (xs.take i).count U) →
      (listPeakFinset xs).card = k →
      xs = List.flatten (List.replicate k [U, D]) := by
  intro k
  induction k with
  | zero => intro xs h _ _ _ _; exact List.length_eq_zero_iff.mp h
  | succ k ihk =>
    intro xs hxl hxu hxd hxp hxk
    cases xs with
    | nil => simp at hxl
    | cons a as =>
      have ha : a = U := by
        rcases DyckStep.dichotomy a with rfl | rfl
        · rfl
        · have := hxp 1; simp at this
      subst ha
      cases as with
      | nil => simp only [List.length_cons, List.length_nil] at hxl; omega
      | cons b bs =>
        rcases DyckStep.dichotomy b with rfl | rfl
        · rw [card_listPeakFinset_cons_U_U] at hxk
          have hle := peak_card_le_count_U (U :: bs)
          have hcu : (U :: bs).count U = k := by rw [List.count_cons_self] at hxu; omega
          omega
        · rw [card_listPeakFinset_cons_U_D] at hxk
          have hxu' : bs.count U = k := by
            rw [List.count_cons_self, List.count_cons_of_ne (by decide)] at hxu; omega
          have hxd' : bs.count D = k := by
            rw [List.count_cons_of_ne (by decide), List.count_cons_self] at hxd; omega
          have hbs := ihk bs (by simp at hxl; omega) hxu' hxd'
            (fun i ↦ by have := hxp (i + 2); simp [List.take_succ_cons] at this; omega)
            (by omega)
          rw [List.replicate_succ, List.flatten_cons]
          simpa [List.cons_append] using hbs

private lemma list_isDyck_peaks_eq_count_U_case_uu :
    ∀ (m : ℕ) (l : List DyckStep),
      1 ≤ m →
      l.length = 2 * m + 1 →
      l.head? = some U →
      l.count U = m →
      l.count D = m + 1 →
      (∀ i, (l.take i).count D ≤ (l.take i).count U + 1) →
      (listPeakFinset l).card = m →
      ∃ b : ℕ, b ≤ m - 1 ∧
        l = List.flatten (List.replicate (b + 1) [U, D]) ++ [D] ++
          List.flatten (List.replicate (m - 1 - b) [U, D]) := by
  intro m
  induction m with
  | zero => intro _ hm; omega
  | succ m ih =>
    intro l hm hlen hhead hcU hcD hpref hpeaks
    cases l with
    | nil => simp at hhead
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases xs with
      | nil => simp at hlen
      | cons y t =>
        rcases DyckStep.dichotomy y with rfl | rfl
        · rw [card_listPeakFinset_cons_U_U] at hpeaks
          have hle := peak_card_le_count_U (U :: t)
          have htU : (U :: t).count U = m := by rw [List.count_cons_self] at hcU; omega
          omega
        · by_cases hm0 : m = 0
          · subst hm0
            have htlen : t.length = 1 := by simp at hlen; omega
            have htD : t.count D = 1 := by
              rw [List.count_cons_of_ne (by decide), List.count_cons_self] at hcD; omega
            have htd : t = [D] := by
              cases t with
              | nil => simp at htlen
              | cons z ts =>
                have : ts = [] := List.length_eq_zero_iff.mp (by
                  rw [List.length_cons] at htlen; omega)
                subst this
                rcases DyckStep.dichotomy z with rfl | rfl
                · simp at htD
                · rfl
            subst htd
            exact ⟨0, le_rfl, rfl⟩
          · cases t with
            | nil => simp at hlen
            | cons z rest =>
              rcases DyckStep.dichotomy z with rfl | rfl
              · have hrest_len : (U :: rest).length = 2 * m + 1 := by simp at hlen ⊢; omega
                have hrest_U : (U :: rest).count U = m := by
                  rw [List.count_cons_self, List.count_cons_of_ne (by decide)] at hcU; omega
                have hrest_D : (U :: rest).count D = m + 1 := by
                  rw [List.count_cons_of_ne (by decide), List.count_cons_self] at hcD; omega
                have hrest_pref : ∀ i,
                    ((U :: rest).take i).count D ≤ ((U :: rest).take i).count U + 1 := by
                  intro i; have := hpref (i + 2); simp [List.take_succ_cons] at this; omega
                rw [card_listPeakFinset_cons_U_D] at hpeaks
                obtain ⟨b', hb', hrec⟩ := ih (U :: rest) (by omega) hrest_len rfl hrest_U
                  hrest_D hrest_pref (by omega)
                refine ⟨b' + 1, by omega, ?_⟩
                rw [show (m + 1) - 1 - (b' + 1) = m - 1 - b' by omega,
                  List.replicate_succ, List.flatten_cons]
                change [U, D] ++ (U :: rest) =
                  ([U, D] ++ List.flatten (List.replicate (b' + 1) [U, D])) ++ [D] ++
                    List.flatten (List.replicate (m - 1 - b') [U, D])
                rw [hrec]; simp [List.append_assoc]
              · have hrest_len : rest.length = 2 * m := by simp at hlen; omega
                have hrest_U : rest.count U = m := by
                  rw [List.count_cons_self, List.count_cons_of_ne (by decide),
                    List.count_cons_of_ne (by decide)] at hcU; omega
                have hrest_D : rest.count D = m := by
                  rw [List.count_cons_of_ne (by decide), List.count_cons_self,
                    List.count_cons_self] at hcD; omega
                have hrest_pref : ∀ i, (rest.take i).count D ≤ (rest.take i).count U := by
                  intro i; have := hpref (i + 3); simp [List.take_succ_cons] at this; omega
                rw [card_listPeakFinset_cons_U_D, card_listPeakFinset_cons_D] at hpeaks
                have hrest_eq := list_all_ud_of_peaks_eq_semilength m rest hrest_len hrest_U
                  hrest_D hrest_pref (by omega)
                refine ⟨0, Nat.zero_le _, ?_⟩
                simp only [zero_add, List.replicate_one, List.flatten_cons, List.flatten_nil,
                  List.append_nil, Nat.sub_zero, Nat.add_sub_cancel]
                change [U, D, D] ++ rest = [U, D] ++ [D] ++ List.flatten (List.replicate m [U, D])
                rw [← hrest_eq]; rfl

private lemma list_isDyck_peaks_eq_sub_one :
    ∀ (n : ℕ) (l : List DyckStep),
      2 ≤ n →
      l.length = 2 * n →
      l.count U = l.count D →
      (∀ i, (l.take i).count D ≤ (l.take i).count U) →
      (listPeakFinset l).card = n - 1 →
      ∃ a b : ℕ, a ≤ b ∧ b ≤ n - 2 ∧ l = intervalToDyckList n a b := by
  intro n
  induction n with
  | zero => intro _ h _; omega
  | succ m ih =>
    intro l hm hlen hbal hpref hpeaks
    cases l with
    | nil => simp at hlen
    | cons x xs =>
      have hx : x = U := by
        rcases DyckStep.dichotomy x with rfl | rfl
        · rfl
        · have := hpref 1; simp at this
      subst hx
      cases xs with
      | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
      | cons y t =>
        rcases DyckStep.dichotomy y with rfl | rfl
        · have htot : (U :: U :: t).count U + (U :: U :: t).count D = (U :: U :: t).length :=
            list_count_U_add_D _
          have hcU : (U :: U :: t).count U = m + 1 := by omega
          have hUt_len : (U :: t).length = 2 * m + 1 := by simp at hlen ⊢; omega
          have hUt_U : (U :: t).count U = m := by rw [List.count_cons_self] at hcU; omega
          have htot' : (U :: t).count U + (U :: t).count D = (U :: t).length :=
            list_count_U_add_D _
          have hUt_D : (U :: t).count D = m + 1 := by omega
          have hUt_pref : ∀ i, ((U :: t).take i).count D ≤ ((U :: t).take i).count U + 1 := by
            intro i; have := hpref (i + 1); simp [List.take_succ_cons] at this; omega
          rw [card_listPeakFinset_cons_U_U] at hpeaks
          obtain ⟨b, hb, hrec⟩ := list_isDyck_peaks_eq_count_U_case_uu m (U :: t) (by omega)
            hUt_len rfl hUt_U hUt_D hUt_pref (by omega)
          refine ⟨0, b, Nat.zero_le _, by omega, ?_⟩
          simp only [intervalToDyckList, List.replicate_zero, List.flatten_nil, List.nil_append,
            Nat.sub_zero]
          change U :: (U :: t) = [U] ++
            List.flatten (List.replicate (b + 1) [U, D]) ++ [D] ++
            List.flatten (List.replicate (m - 1 - b) [U, D])
          rw [hrec]; simp [List.append_assoc]
        · by_cases hm1 : m = 1
          · subst hm1
            have htlen : t.length = 2 := by simp at hlen; omega
            have htbal : t.count U = t.count D := by
              rw [List.count_cons_self, List.count_cons_of_ne (by decide)] at hbal
              rw [List.count_cons_of_ne (by decide), List.count_cons_self] at hbal
              omega
            have htot_t : t.count U + t.count D = t.length := list_count_U_add_D t
            have htU : t.count U = 1 := by omega
            have ht_eq : t = [U, D] := by
              cases t with
              | nil => simp at htlen
              | cons c cs =>
                rcases DyckStep.dichotomy c with rfl | rfl
                · cases cs with
                  | nil => simp at htlen
                  | cons d ds =>
                    have : ds = [] := List.length_eq_zero_iff.mp (by
                      rw [List.length_cons, List.length_cons] at htlen; omega)
                    subst this
                    rcases DyckStep.dichotomy d with rfl | rfl
                    · simp at htU
                    · rfl
                · have := hpref 3; simp [List.take_succ_cons] at this
            subst ht_eq
            have hc2 : (listPeakFinset (U :: D :: [U, D])).card = 2 := by decide
            omega
          · have htlen : t.length = 2 * m := by simp at hlen; omega
            have htbal : t.count U = t.count D := by
              rw [List.count_cons_self, List.count_cons_of_ne (by decide)] at hbal
              rw [List.count_cons_of_ne (by decide), List.count_cons_self] at hbal
              omega
            have htpref : ∀ i, (t.take i).count D ≤ (t.take i).count U := by
              intro i; have := hpref (i + 2); simp [List.take_succ_cons] at this; omega
            rw [card_listPeakFinset_cons_U_D] at hpeaks
            obtain ⟨a', b', hab', hb', hrec⟩ :=
              ih t (by omega) htlen htbal htpref (by omega)
            refine ⟨a' + 1, b' + 1, by omega, by omega, ?_⟩
            simp only [intervalToDyckList, List.replicate_succ, List.flatten_cons]
            change [U, D] ++ t = [U, D] ++ List.flatten (List.replicate a' [U, D]) ++
              [U] ++ List.flatten (List.replicate ((b' + 1) - (a' + 1) + 1) [U, D]) ++ [D] ++
              List.flatten (List.replicate (m + 1 - 2 - (b' + 1)) [U, D])
            rw [hrec]
            simp only [intervalToDyckList, show (b' + 1) - (a' + 1) + 1 = b' - a' + 1 by omega,
              show m + 1 - 2 - (b' + 1) = m - 2 - b' by omega, List.append_assoc]

private lemma eq_intervalToDyckWord_of_semilength_peakCount (p : DyckWord) {n : ℕ} (hn : 2 ≤ n)
    (hsemi : p.semilength = n) (hpeak : p.peakCount = n - 1) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ n - 2 ∧ p = intervalToDyckWord n a b := by
  have hlen : p.toList.length = 2 * n := by
    rw [← p.two_mul_semilength_eq_length, hsemi]
  have hp_eq : p.peakFinset =
      {k ∈ Finset.range p.toList.length | p.toList[k]? = some U ∧ p.toList[k + 1]? = some D} := by
    ext k
    rw [DyckWord.mem_peakFinset, DyckWord.isPeak_def, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at h1
    simp at h1
  have hcard : ({k ∈ Finset.range p.toList.length |
      p.toList[k]? = some U ∧ p.toList[k + 1]? = some D}).card = n - 1 := by
    rw [← hp_eq, ← DyckWord.peakCount_def, hpeak]
  obtain ⟨a, b, hab, hbn, hl⟩ := list_isDyck_peaks_eq_sub_one n p.toList hn hlen
    p.count_U_eq_count_D p.count_D_le_count_U hcard
  exact ⟨a, b, hab, hbn, DyckWord.ext hl⟩

/-- Explicit equivalence between ordered pairs `(a, b)` (`0 ≤ a ≤ b ≤ n - 2`) and Dyck words of
semilength `n` with `n - 1` peaks (`n ≥ 2`). -/
noncomputable def intervalPairEquivDyckWordPeakSubOne (n : ℕ) (hn : 2 ≤ n) :
    { p : Fin (n - 1) × Fin (n - 1) // p.1 ≤ p.2 } ≃
      { p : DyckWord // p.semilength = n ∧ p.peakCount = n - 1 } :=
  Equiv.ofBijective
    (fun ⟨⟨a, b⟩, hab⟩ ↦
      ⟨intervalToDyckWord n a.val b.val,
        semilength_intervalToDyckWord n a.val b.val hn hab (by omega),
        peakCount_intervalToDyckWord n a.val b.val hn hab (by omega)⟩)
    (by
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ h
        have heq := congrArg Subtype.val h
        have ⟨ha, hb⟩ := intervalToDyckWord_inj hn h₁ (by omega) h₂ (by omega) heq
        ext <;> assumption
      · rintro ⟨p, hsemi, hpeak⟩
        obtain ⟨a, b, hab, hbn, rfl⟩ :=
          eq_intervalToDyckWord_of_semilength_peakCount p hn hsemi hpeak
        refine ⟨⟨⟨⟨a, by omega⟩, ⟨b, by omega⟩⟩, hab⟩, rfl⟩)

@[simp]
theorem intervalPairEquivDyckWordPeakSubOne_apply_coe (n : ℕ) (hn : 2 ≤ n)
    (x : { p : Fin (n - 1) × Fin (n - 1) // p.1 ≤ p.2 }) :
    (intervalPairEquivDyckWordPeakSubOne n hn x).1 =
      intervalToDyckWord n x.1.1.val x.1.2.val := by
  unfold intervalPairEquivDyckWordPeakSubOne
  rcases x with ⟨⟨a, b⟩, hab⟩
  rfl

/-- Unconditional bijection (`Cor 4.1`, standard Lean axioms) between isomorphism classes of
finite-dimensional indecomposable representations of an arbitrarily oriented type-`A_{n-1}` quiver
`OrientedPathQuiver (n - 2) dir` and Dyck paths of semilength `n` having `n - 1` peaks (`n ≥ 2`). -/
theorem intervalRep_dyckWord_bijection (k : Type u) [Field k]
    {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool) :
    Nonempty
      (CategoryTheory.Skeleton
        (ObjectProperty.FullSubcategory
          (fun M : TauCeti.QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver (n - 2) dir) ↦
            TauCeti.IsFinDim k (OrientedPathQuiver (n - 2) dir) M ∧ Indecomposable M)) ≃
        { p : DyckWord // p.semilength = n ∧ p.peakCount = n - 1 }) := by
  classical
  let P : ObjectProperty
      (TauCeti.QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver (n - 2) dir)) :=
    fun M ↦ TauCeti.IsFinDim k (OrientedPathQuiver (n - 2) dir) M ∧ Indecomposable M
  let Pairs := { p : Fin (n - 1) × Fin (n - 1) // p.1 ≤ p.2 }
  let toSkel : Pairs → Skeleton P.FullSubcategory := fun x ↦
    let a : OrientedPathQuiver (n - 2) dir := ⟨⟨x.1.1.val, by have := x.1.1.isLt; omega⟩⟩
    let b : OrientedPathQuiver (n - 2) dir := ⟨⟨x.1.2.val, by have := x.1.2.isLt; omega⟩⟩
    let hab : a ≤ b := x.2
    CategoryTheory.toSkeleton
      (⟨intervalRep k dir a b,
        isFinDim_intervalRep k dir a b,
        indecomposable_intervalRep hab⟩ : P.FullSubcategory)
  have hbij : Function.Bijective toSkel := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      rw [CategoryTheory.toSkeleton_eq_toSkeleton_iff] at hxy
      obtain ⟨e⟩ := hxy
      let ax : OrientedPathQuiver (n - 2) dir := ⟨⟨x.1.1.val, by have := x.1.1.isLt; omega⟩⟩
      let bx : OrientedPathQuiver (n - 2) dir := ⟨⟨x.1.2.val, by have := x.1.2.isLt; omega⟩⟩
      let ay : OrientedPathQuiver (n - 2) dir := ⟨⟨y.1.1.val, by have := y.1.1.isLt; omega⟩⟩
      let by_ : OrientedPathQuiver (n - 2) dir := ⟨⟨y.1.2.val, by have := y.1.2.isLt; omega⟩⟩
      have e' : intervalRep k dir ax bx ≅ intervalRep k dir ay by_ := P.ι.mapIso e
      have hxy' := (nonempty_intervalRep_iso_iff (k := k) (dir := dir)
        (a := ax) (b := bx) (c := ay) (d := by_) x.2 y.2).mp ⟨e'⟩
      rcases x with ⟨⟨⟨x1, hx1lt⟩, ⟨x2, hx2lt⟩⟩, hx⟩
      rcases y with ⟨⟨⟨y1, hy1lt⟩, ⟨y2, hy2lt⟩⟩, hy⟩
      obtain ⟨h1, h2⟩ := hxy'
      have hx1 : x1 = y1 := congrArg (fun v : OrientedPathQuiver (n - 2) dir ↦ v.val.val) h1
      have hx2 : x2 = y2 := congrArg (fun v : OrientedPathQuiver (n - 2) dir ↦ v.val.val) h2
      subst hx1 hx2
      rfl
    · intro s
      let X := (CategoryTheory.fromSkeleton P.FullSubcategory).obj s
      obtain ⟨a, b, hab, ⟨e⟩⟩ :=
        exists_iso_intervalRep_of_indecomposable X.obj X.property.2 X.property.1
      refine ⟨⟨⟨⟨a.val.val, by have := a.val.isLt; omega⟩,
        ⟨b.val.val, by have := b.val.isLt; omega⟩⟩, hab⟩, ?_⟩
      let a' : OrientedPathQuiver (n - 2) dir := ⟨⟨a.val.val, by have := a.val.isLt; omega⟩⟩
      let b' : OrientedPathQuiver (n - 2) dir := ⟨⟨b.val.val, by have := b.val.isLt; omega⟩⟩
      have ha_eq : a' = a := by cases a; rfl
      have hb_eq : b' = b := by cases b; rfl
      have hto : toSkel ⟨⟨⟨a.val.val, by have := a.val.isLt; omega⟩,
          ⟨b.val.val, by have := b.val.isLt; omega⟩⟩, hab⟩ =
          CategoryTheory.toSkeleton (⟨intervalRep k dir a b,
            isFinDim_intervalRep k dir a b,
            indecomposable_intervalRep hab⟩ : P.FullSubcategory) := by
        dsimp only [toSkel]
      rw [hto]
      have hs : CategoryTheory.toSkeleton X = s :=
        CategoryTheory.toSkeleton_fromSkeleton_obj s
      rw [← hs, CategoryTheory.toSkeleton_eq_toSkeleton_iff]
      exact ⟨ObjectProperty.isoMk (P := P) e.symm⟩
  exact ⟨(Equiv.ofBijective toSkel hbij).symm.trans (intervalPairEquivDyckWordPeakSubOne n hn)⟩

end TauCeti.OrientedPathQuiver

/-! ### 3. Cañadas–Rios Dyck Path Categories `(D_{2n}, R)` -/

namespace RepresentationTheory

/-- Base object generator of the Cañadas–Rios Dyck path category: a Dyck word of semilength
`n`. -/
abbrev DyckPathGen (n : ℕ) : Type := { p : DyckWord // p.semilength = n }

/-- Number of adjacent `w_q` blocks (`1 ≤ q ≤ n - 1`, stored 0-indexed as `Fin (n - 1)`) inside
a Dyck path `U W D` of semilength `n`. -/
@[expose] def dyckBlock (n : ℕ) (p : DyckPathGen n) (q : Fin (n - 1)) : DyckStep × DyckStep :=
  (p.1.toList[2 * q.val + 1]?.getD U, p.1.toList[2 * q.val + 2]?.getD D)

theorem dyckBlock_def (n : ℕ) (p : DyckPathGen n) (q : Fin (n - 1)) :
    dyckBlock n p q = (p.1.toList[2 * q.val + 1]?.getD U, p.1.toList[2 * q.val + 2]?.getD D) :=
  rfl

/-- Support $\mathrm{Supp}(UWD) \subseteq \{1, \dots, n - 1\}$: block indices `q` where
`w_q = UD` or `w_q = UU` (equivalently the first step of `w_q` is `U`). -/
@[expose] def dyckSupp (n : ℕ) (p : DyckPathGen n) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun q : Fin (n - 1) ↦ (dyckBlock n p q).1 = U

@[simp]
theorem mem_dyckSupp (n : ℕ) (p : DyckPathGen n) (q : Fin (n - 1)) :
    q ∈ dyckSupp n p ↔ (dyckBlock n p q).1 = U := by
  simp [dyckSupp]

/-- Reversible/irreversible shift arrow between Dyck paths of semilength `n`: an elementary shift
`F` transforming `p` into `q` equipped with an orientation/irreversibility relation `R`. -/
structure DyckShiftRel (n : ℕ) where
  /-- Admissible elementary shift relation `allow p q` between base Dyck words of semilength `n`. -/
  allow : DyckPathGen n → DyckPathGen n → Type
  /-- Support preservation across every elementary shift (`R`-compatibility). -/
  nonempty_inter_supp : ∀ {p q}, allow p q → (dyckSupp n p ∩ dyckSupp n q).Nonempty

/-- Irreversible shift path quiver on `DyckPathGen n` associated to an admissible relation `R`. -/
abbrev DyckShiftQuiver {n : ℕ} (_R : DyckShiftRel n) : Type := DyckPathGen n

instance instQuiverDyckShiftQuiver {n : ℕ} (R : DyckShiftRel n) : Quiver (DyckShiftQuiver R) where
  Hom p q := R.allow p q

/-- Object wrapper for the `k`-linear free path category on `DyckShiftQuiver R` (`Type u`-lifted so
both objects and `k`-valued `Finsupp` morphisms live comfortably for any `k : Type u`). -/
structure FreeShiftPathCat (k : Type u) [Field k] {n : ℕ} (R : DyckShiftRel n) : Type u where
  /-- Underlying base Dyck path generator. -/
  as : DyckShiftQuiver R

/-- Morphism type on `FreeShiftPathCat k R`: formal `k`-linear combinations of quiver paths. -/
abbrev FreeShiftHom (k : Type u) [Field k] {n : ℕ} (R : DyckShiftRel n)
    (p q : DyckPathGen n) : Type u :=
  Quiver.Path (V := DyckShiftQuiver R) p q →₀ k

/-- Bilinear path-concatenation composition on `FreeShiftPathCat`. -/
@[expose] noncomputable def freeShiftComp {k : Type u} [Field k] {n : ℕ} {R : DyckShiftRel n}
    {p q r : FreeShiftPathCat k R}
    (f : Quiver.Path p.as q.as →₀ k) (g : Quiver.Path q.as r.as →₀ k) :
    Quiver.Path p.as r.as →₀ k := by
  classical
  exact f.sum fun γ₁ c₁ ↦ g.sum fun γ₂ c₂ ↦ Finsupp.single (γ₁.comp γ₂) (c₁ * c₂)

theorem freeShiftComp_def {k : Type u} [Field k] {n : ℕ} {R : DyckShiftRel n}
    {p q r : FreeShiftPathCat k R}
    (f : Quiver.Path p.as q.as →₀ k) (g : Quiver.Path q.as r.as →₀ k) :
    freeShiftComp f g =
      f.sum fun γ₁ c₁ ↦ g.sum fun γ₂ c₂ ↦ Finsupp.single (γ₁.comp γ₂) (c₁ * c₂) := rfl

noncomputable instance instCategoryFreeShiftPathCat (k : Type u) [Field k] {n : ℕ}
    (R : DyckShiftRel n) : Category.{u} (FreeShiftPathCat k R) where
  Hom p q := Quiver.Path p.as q.as →₀ k
  id p := Finsupp.single Quiver.Path.nil 1
  comp f g := freeShiftComp f g
  id_comp f := by
    classical
    unfold freeShiftComp
    rw [Finsupp.sum_single_index (by simp)]
    simp only [Quiver.Path.nil_comp, one_mul]
    exact Finsupp.sum_single f
  comp_id f := by
    classical
    unfold freeShiftComp
    have hcongr : (f.sum fun γ₁ c₁ ↦ (Finsupp.single Quiver.Path.nil (1 : k)).sum
        fun γ₂ c₂ ↦ Finsupp.single (γ₁.comp γ₂) (c₁ * c₂)) =
        f.sum fun γ₁ c₁ ↦ Finsupp.single γ₁ c₁ :=
      Finsupp.sum_congr fun γ₁ _ ↦ by
        rw [Finsupp.sum_single_index (by simp), Quiver.Path.comp_nil, mul_one]
    rw [hcongr]
    exact Finsupp.sum_single f
  assoc f g h := by
    classical
    unfold freeShiftComp
    have hlhs : (f.sum fun γ₁ c₁ ↦ g.sum fun γ₂ c₂ ↦ Finsupp.single (γ₁.comp γ₂) (c₁ * c₂)).sum
        (fun γ₁ c₁ ↦ h.sum fun γ₂ c₂ ↦ Finsupp.single (γ₁.comp γ₂) (c₁ * c₂)) =
        f.sum fun γ₁ c₁ ↦ g.sum fun γ₂ c₂ ↦ h.sum fun γ₃ c₃ ↦
          Finsupp.single ((γ₁.comp γ₂).comp γ₃) (c₁ * c₂ * c₃) := by
      rw [Finsupp.sum_sum_index (by intro; simp)
        (by intro a c₁ c₂; simp [add_mul, Finsupp.sum_add])]
      refine Finsupp.sum_congr fun x _ ↦ ?_
      rw [Finsupp.sum_sum_index (by intro; simp)
        (by intro a c₁ c₂; simp [add_mul, Finsupp.sum_add])]
      refine Finsupp.sum_congr fun y _ ↦ ?_
      rw [Finsupp.sum_single_index (by simp)]
    have hrhs : f.sum (fun γ₁ c₁ ↦ (g.sum fun γ₂ c₂ ↦ h.sum fun γ₃ c₃ ↦
        Finsupp.single (γ₂.comp γ₃) (c₂ * c₃)).sum
          fun γ₂ c₂ ↦ Finsupp.single (γ₁.comp γ₂) (c₁ * c₂)) =
        f.sum fun γ₁ c₁ ↦ g.sum fun γ₂ c₂ ↦ h.sum fun γ₃ c₃ ↦
          Finsupp.single ((γ₁.comp γ₂).comp γ₃) (c₁ * c₂ * c₃) := by
      refine Finsupp.sum_congr fun x _ ↦ ?_
      rw [Finsupp.sum_sum_index (by intro; simp) (by intro a c₁ c₂; simp [mul_add])]
      refine Finsupp.sum_congr fun y _ ↦ ?_
      rw [Finsupp.sum_sum_index (by intro; simp) (by intro a c₁ c₂; simp [mul_add])]
      refine Finsupp.sum_congr fun z _ ↦ ?_
      rw [Finsupp.sum_single_index (by simp), Quiver.Path.comp_assoc, mul_assoc]
    exact hlhs.trans hrhs.symm

noncomputable instance instAddCommGroupFreeShiftPathCatHom (k : Type u) [Field k]
    {n : ℕ} (R : DyckShiftRel n) (p q : FreeShiftPathCat k R) : AddCommGroup (p ⟶ q) :=
  inferInstanceAs (AddCommGroup (Quiver.Path p.as q.as →₀ k))

noncomputable instance instModuleFreeShiftPathCatHom (k : Type u) [Field k]
    {n : ℕ} (R : DyckShiftRel n) (p q : FreeShiftPathCat k R) : Module k (p ⟶ q) :=
  inferInstanceAs (Module k (Quiver.Path p.as q.as →₀ k))

noncomputable instance instPreadditiveFreeShiftPathCat (k : Type u) [Field k] {n : ℕ}
    (R : DyckShiftRel n) : Preadditive (FreeShiftPathCat k R) where
  add_comp p q r f₁ f₂ g := by
    classical
    change freeShiftComp ((f₁ + f₂ : p ⟶ q) : Quiver.Path p.as q.as →₀ k) g =
      freeShiftComp (f₁ : Quiver.Path p.as q.as →₀ k) g +
        freeShiftComp (f₂ : Quiver.Path p.as q.as →₀ k) g
    have hadd_eq : ((f₁ + f₂ : p ⟶ q) : Quiver.Path p.as q.as →₀ k) =
        (f₁ : Quiver.Path p.as q.as →₀ k) + (f₂ : Quiver.Path p.as q.as →₀ k) := rfl
    rw [hadd_eq]
    unfold freeShiftComp
    exact Finsupp.sum_add_index (by intro; simp)
      (by intro a c₁ c₂; simp [add_mul, Finsupp.sum_add])
  comp_add p q r f g₁ g₂ := by
    classical
    change freeShiftComp f ((g₁ + g₂ : q ⟶ r) : Quiver.Path q.as r.as →₀ k) =
      freeShiftComp f (g₁ : Quiver.Path q.as r.as →₀ k) +
        freeShiftComp f (g₂ : Quiver.Path q.as r.as →₀ k)
    have hadd_eq : ((g₁ + g₂ : q ⟶ r) : Quiver.Path q.as r.as →₀ k) =
        (g₁ : Quiver.Path q.as r.as →₀ k) + (g₂ : Quiver.Path q.as r.as →₀ k) := rfl
    rw [hadd_eq]
    unfold freeShiftComp
    let f' : Quiver.Path p.as q.as →₀ k := f
    change (f'.sum fun γ₁ c₁ ↦ ((g₁ : Quiver.Path q.as r.as →₀ k) + g₂).sum fun γ₂ c₂ ↦
        Finsupp.single (γ₁.comp γ₂) (c₁ * c₂)) =
      (f'.sum fun γ₁ c₁ ↦ (g₁ : Quiver.Path q.as r.as →₀ k).sum fun γ₂ c₂ ↦
        Finsupp.single (γ₁.comp γ₂) (c₁ * c₂)) +
      (f'.sum fun γ₁ c₁ ↦ (g₂ : Quiver.Path q.as r.as →₀ k).sum fun γ₂ c₂ ↦
        Finsupp.single (γ₁.comp γ₂) (c₁ * c₂))
    have hadd : ∀ (γ₁ : Quiver.Path p.as q.as) (c₁ : k)
        (g₁' g₂' : Quiver.Path q.as r.as →₀ k),
        ((g₁' + g₂').sum fun γ₂ c₂ ↦ Finsupp.single (γ₁.comp γ₂) (c₁ * c₂)) =
          (g₁'.sum fun γ₂ c₂ ↦ Finsupp.single (γ₁.comp γ₂) (c₁ * c₂)) +
          (g₂'.sum fun γ₂ c₂ ↦ Finsupp.single (γ₁.comp γ₂) (c₁ * c₂)) := fun _ _ _ _ ↦
      Finsupp.sum_add_index (by intro; simp) (by intro; simp [mul_add])
    have hcongr : (f'.sum fun γ₁ c₁ ↦
        ((g₁ : Quiver.Path q.as r.as →₀ k) + g₂).sum fun γ₂ c₂ ↦
          Finsupp.single (γ₁.comp γ₂) (c₁ * c₂)) =
        f'.sum fun γ₁ c₁ ↦
          ((g₁ : Quiver.Path q.as r.as →₀ k).sum fun γ₂ c₂ ↦
            Finsupp.single (γ₁.comp γ₂) (c₁ * c₂)) +
          ((g₂ : Quiver.Path q.as r.as →₀ k).sum fun γ₂ c₂ ↦
            Finsupp.single (γ₁.comp γ₂) (c₁ * c₂)) :=
      Finsupp.sum_congr fun γ₁ c₁ ↦ hadd γ₁ (f' γ₁) g₁ g₂
    rw [hcongr]
    exact Finsupp.sum_add

noncomputable instance instLinearFreeShiftPathCat (k : Type u) [Field k] {n : ℕ}
    (R : DyckShiftRel n) : Linear k (FreeShiftPathCat k R) where
  smul_comp p q r c f g := by
    classical
    let f' : Quiver.Path p.as q.as →₀ k := f
    let g' : Quiver.Path q.as r.as →₀ k := g
    change freeShiftComp (c • f') g' = c • freeShiftComp f' g'
    unfold freeShiftComp
    rw [Finsupp.sum_smul_index' (by intro; simp)]
    simp only [smul_eq_mul, mul_assoc]
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun a _ ↦ ?_
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun b _ ↦ ?_
    simp [Finsupp.smul_single]
  comp_smul p q r f c g := by
    classical
    let f' : Quiver.Path p.as q.as →₀ k := f
    let g' : Quiver.Path q.as r.as →₀ k := g
    change freeShiftComp f' (c • g') = c • freeShiftComp f' g'
    unfold freeShiftComp
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun a _ ↦ ?_
    rw [Finsupp.sum_smul_index' (by intro; simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun b _ ↦ ?_
    simp [Finsupp.smul_single, smul_eq_mul, mul_left_comm]

/-- Intersection of `dyckSupp n` across all Dyck paths visited along a shift path `γ`. -/
def pathSuppInter {n : ℕ} {R : DyckShiftRel n} :
    ∀ {p q : DyckShiftQuiver R}, Quiver.Path p q → Finset (Fin (n - 1))
  | p, _, .nil => dyckSupp n p
  | _, q, .cons γ _ => pathSuppInter γ ∩ dyckSupp n q

@[simp]
theorem pathSuppInter_nil {n : ℕ} {R : DyckShiftRel n} (p : DyckShiftQuiver R) :
    pathSuppInter (Quiver.Path.nil : Quiver.Path p p) = dyckSupp n p := by
  unfold pathSuppInter
  rfl

@[simp]
theorem pathSuppInter_cons {n : ℕ} {R : DyckShiftRel n} {p q r : DyckShiftQuiver R}
    (γ : Quiver.Path p q) (e : q ⟶ r) :
    pathSuppInter (γ.cons e) = pathSuppInter γ ∩ dyckSupp n r := by
  conv_lhs => unfold pathSuppInter

theorem pathSuppInter_subset_left {n : ℕ} {R : DyckShiftRel n} {p q : DyckShiftQuiver R}
    (γ : Quiver.Path p q) : pathSuppInter γ ⊆ dyckSupp n p := by
  induction γ with
  | nil => rw [pathSuppInter_nil]
  | cons _ _ ih => rw [pathSuppInter_cons]; exact Finset.inter_subset_left.trans ih

theorem pathSuppInter_subset_right {n : ℕ} {R : DyckShiftRel n} {p q : DyckShiftQuiver R}
    (γ : Quiver.Path p q) : pathSuppInter γ ⊆ dyckSupp n q := by
  cases γ with
  | nil => rw [pathSuppInter_nil]
  | cons _ _ => rw [pathSuppInter_cons]; exact Finset.inter_subset_right

@[simp]
theorem pathSuppInter_comp {n : ℕ} {R : DyckShiftRel n} {p q r : DyckShiftQuiver R}
    (γ₁ : Quiver.Path p q) (γ₂ : Quiver.Path q r) :
    pathSuppInter (γ₁.comp γ₂) = pathSuppInter γ₁ ∩ pathSuppInter γ₂ := by
  induction γ₂ with
  | nil =>
    simp only [Quiver.Path.comp_nil, pathSuppInter_nil]
    exact (Finset.inter_eq_left.mpr (pathSuppInter_subset_right γ₁)).symm
  | cons δ e ih =>
    simp only [Quiver.Path.comp_cons, pathSuppInter_cons, ih, Finset.inter_assoc]

/-- Ideal generators on `FreeShiftPathCat k R`: parallel length-`2` shift-diamond differences
`G ∘ F - G' ∘ F'` (`w₁ ≠ w₂`) together with shift paths whose visited Dyck paths have empty
support intersection (`pathSuppInter γ = ∅`). -/
@[expose] def dyckIdealGenerators (k : Type u) [Field k] {n : ℕ} (R : DyckShiftRel n) :
    ∀ p q : FreeShiftPathCat k R, Set (p ⟶ q) := fun p q ↦
  { h : Quiver.Path p.as q.as →₀ k |
    (∃ (w₁ w₂ : DyckPathGen n), w₁ ≠ w₂ ∧
      ∃ (F : R.allow p.as w₁) (G : R.allow w₁ q.as)
        (F' : R.allow p.as w₂) (G' : R.allow w₂ q.as),
        h = Finsupp.single ((Quiver.Hom.toPath (V := DyckShiftQuiver R) F).comp
              (Quiver.Hom.toPath (V := DyckShiftQuiver R) G)) (1 : k) -
            Finsupp.single ((Quiver.Hom.toPath (V := DyckShiftQuiver R) F').comp
              (Quiver.Hom.toPath (V := DyckShiftQuiver R) G')) (1 : k)) ∨
    (∃ γ : Quiver.Path p.as q.as, pathSuppInter γ = ∅ ∧ h = Finsupp.single γ (1 : k)) }

/-- Two-sided morphism ideal on `FreeShiftPathCat k R` spanned by `dyckIdealGenerators k R`. -/
@[expose] noncomputable def dyckBaseIdeal (k : Type u) [Field k] {n : ℕ} (R : DyckShiftRel n) :
    TauCeti.MorphismIdeal (FreeShiftPathCat k R) :=
  TauCeti.MorphismIdeal.span (dyckIdealGenerators k R)

theorem dyckBaseIdeal_def (k : Type u) [Field k] {n : ℕ} (R : DyckShiftRel n) :
    dyckBaseIdeal k R = TauCeti.MorphismIdeal.span (dyckIdealGenerators k R) := rfl

/-- Two-sided morphism ideal generated by `dyckIdealGenerators k R` in the additive closure
`Mat_ (FreeShiftPathCat k R)`. -/
@[expose] noncomputable def dyckShiftIdeal (k : Type u) [Field k] {n : ℕ} (R : DyckShiftRel n) :
    TauCeti.MorphismIdeal (Mat_ (FreeShiftPathCat k R)) :=
  (dyckBaseIdeal k R).mat

theorem dyckShiftIdeal_def (k : Type u) [Field k] {n : ℕ} (R : DyckShiftRel n) :
    dyckShiftIdeal k R = (dyckBaseIdeal k R).mat := rfl

@[simp]
theorem mem_dyckShiftIdeal_hom (k : Type u) [Field k] {n : ℕ} (R : DyckShiftRel n)
    {M N : Mat_ (FreeShiftPathCat k R)} (f : M ⟶ N) :
    f ∈ (dyckShiftIdeal k R).hom M N ↔ ∀ i j, f i j ∈ (dyckBaseIdeal k R).hom _ _ := by
  rw [dyckShiftIdeal_def, TauCeti.MorphismIdeal.mem_mat_hom]

/-- The Cañadas–Rios `k`-linear additive Dyck path category `(D_{2n}, R)`: the finite biproduct
envelope of shift-path generators modulo parallel length-`2` diamond relations `~_R`. -/
abbrev DyckPathCategory (k : Type u) [Field k] {n : ℕ} (R : DyckShiftRel n) : Type (max 1 u) :=
  (dyckShiftIdeal k R).Quotient

noncomputable instance instHasFiniteBiproductsDyckPathCategory (k : Type u) [Field k] {n : ℕ}
    (R : DyckShiftRel n) : HasFiniteBiproducts (DyckPathCategory k R) where
  out m := ⟨fun f ↦ by
    let g : Fin m → Mat_ (FreeShiftPathCat k R) := fun j ↦ (f j).as
    let Q := (dyckShiftIdeal k R).quotientFunctor
    let c : Bicone f :=
      { pt := Q.obj (⨁ g)
        π := fun j ↦ Q.map (biproduct.π g j)
        ι := fun j ↦ Q.map (biproduct.ι g j)
        ι_π := fun i j ↦ by
          rw [← Q.map_comp, biproduct.ι_π]
          split_ifs with hij
          · subst hij
            change Q.map (eqToHom rfl) = 𝟙 (f i)
            rw [eqToHom_refl, Q.map_id]
            rfl
          · simp [Q.map_zero] }
    refine hasBiproduct_of_total c ?_
    have htot : ∑ j : Fin m, (biproduct.π g j ≫ biproduct.ι g j) = 𝟙 (⨁ g) :=
      biproduct.total
    calc
      ∑ j : Fin m, c.π j ≫ c.ι j
        = ∑ j : Fin m, Q.map (biproduct.π g j ≫ biproduct.ι g j) := by simp [c, Q.map_comp]
      _ = Q.map (∑ j : Fin m, biproduct.π g j ≫ biproduct.ι g j) := by rw [Q.map_sum]
      _ = 𝟙 c.pt := by rw [htot, Q.map_id]⟩

/-- Object predicate characterizing finite direct sums of Dyck paths of semilength `n` having
exactly `n - 1` peaks (objects of the subcategory `C_{2n}`). -/
@[expose] def IsDyckPeakSubcatObj {k : Type u} [Field k] {n : ℕ} {R : DyckShiftRel n} :
    ObjectProperty (DyckPathCategory k R) := fun X ↦
  ∀ i : X.as.ι, (X.as.X i).as.1.peakCount = n - 1

/-- Full subcategory `C_{2n} ⊆ (D_{2n}, R)` of `k`-linear direct sums of Dyck paths of
semilength `n` with `n - 1` peaks. -/
abbrev dyckPathPeakSubcat (k : Type u) [Field k] {n : ℕ} (R : DyckShiftRel n) : Type (max 1 u) :=
  (IsDyckPeakSubcatObj (k := k) (R := R)).FullSubcategory

noncomputable instance instPreadditiveDyckPathPeakSubcat (k : Type u) [Field k] {n : ℕ}
    (R : DyckShiftRel n) : Preadditive (dyckPathPeakSubcat k R) :=
  Preadditive.fullSubcategory _

noncomputable instance instHasFiniteBiproductsDyckPathPeakSubcat (k : Type u) [Field k] {n : ℕ}
    (R : DyckShiftRel n) : HasFiniteBiproducts (dyckPathPeakSubcat k R) where
  out m := ⟨fun f ↦ by
    classical
    let g : Fin m → Mat_ (FreeShiftPathCat k R) := fun j ↦ (f j).obj.as
    let Q := (dyckShiftIdeal k R).quotientFunctor
    let B : Mat_ (FreeShiftPathCat k R) :=
      ⟨Σ j : Fin m, (g j).ι, fun p ↦ (g p.1).X p.2⟩
    have hB : IsDyckPeakSubcatObj (k := k) (R := R) (Q.obj B) := fun p ↦ (f p.1).property p.2
    let ptObj : dyckPathPeakSubcat k R := ⟨Q.obj B, hB⟩
    let ιMat : ∀ j : Fin m, g j ⟶ B := fun j x p ↦
      if h : p.1 = j then
        if hx : @Eq.ndrec (Fin m) p.1 (fun a ↦ (g a).ι) p.2 j h = x then
          eqToHom (by subst h hx; rfl)
        else 0
      else 0
    let πMat : ∀ j : Fin m, B ⟶ g j := fun j p x ↦
      if h : p.1 = j then
        if hx : @Eq.ndrec (Fin m) p.1 (fun a ↦ (g a).ι) p.2 j h = x then
          eqToHom (by subst h hx; rfl)
        else 0
      else 0
    have hι_self : ∀ (i : Fin m) (x : (g i).ι), ιMat i x ⟨i, x⟩ = 𝟙 _ := fun i x ↦ by
      simp [ιMat]
    have hπ_self : ∀ (i : Fin m) (x : (g i).ι), πMat i ⟨i, x⟩ x = 𝟙 _ := fun i x ↦ by
      simp [πMat]
    have hι_ne : ∀ (i : Fin m) (x : (g i).ι) (p : B.ι),
        p ≠ ⟨i, x⟩ → ιMat i x p = 0 := by
      intro i x p hp
      by_cases h1 : p.1 = i
      · subst h1
        have h2 : p.2 ≠ x := fun h ↦ hp (by cases p; subst h; rfl)
        simp [ιMat, h2]
      · simp [ιMat, h1]
    have hπ_ne_j : ∀ (j : Fin m) (p : B.ι) (x : (g j).ι),
        p.1 ≠ j → πMat j p x = 0 := fun j p x h ↦ by simp [πMat, h]
    have hπ_ne_snd : ∀ (j : Fin m) (p : B.ι) (x : (g j).ι),
        ⟨j, x⟩ ≠ p → πMat j p x = 0 := by
      intro j p x hp
      by_cases h1 : p.1 = j
      · have h2 : @Eq.ndrec (Fin m) p.1 (fun a ↦ (g a).ι) p.2 j h1 ≠ x := by
          intro h
          apply hp
          cases p with
          | mk a b =>
            dsimp at h1 h
            subst h1 h
            rfl
        simp [πMat, h1, h2]
      · simp [πMat, h1]
    have hiπ : ∀ i j : Fin m,
        ιMat i ≫ πMat j = if h : i = j then eqToHom (congrArg g h) else 0 := by
      intro i j
      ext x y
      rw [Mat_.comp_apply]
      by_cases hij : i = j
      · subst hij
        rw [dite_eq_left rfl]
        have hx : (∑ p : B.ι, ιMat i x p ≫ πMat i p y) =
            ιMat i x (⟨i, x⟩ : B.ι) ≫ πMat i (⟨i, x⟩ : B.ι) y := by
          refine Finset.sum_eq_single (⟨i, x⟩ : B.ι) (fun p _ hp ↦ ?_) (fun h ↦ by simp at h)
          have h0 := hι_ne i x p hp
          change ιMat i x p ≫ πMat i p y = (0 : (g i).X x ⟶ (g i).X y)
          rw [h0, zero_comp]
        rw [hx, hι_self]
        by_cases hxy : x = y
        · subst hxy
          rw [hπ_self, Category.id_comp, eqToHom_refl, Mat_.id_apply_self]
        · have hpne : (⟨i, y⟩ : B.ι) ≠ ⟨i, x⟩ := fun h ↦ hxy (by
            have h' := Sigma.ext_iff.mp h
            exact (eq_of_heq h'.2).symm)
          rw [hπ_ne_snd i ⟨i, x⟩ y hpne,
            comp_zero, eqToHom_refl, Mat_.id_apply_of_ne _ _ _ hxy]
      · rw [dite_eq_right hij]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hp1 : p.1 = i
        · rw [hπ_ne_j j p y (by omega), comp_zero]
        · rw [hι_ne i x p (fun h ↦ hp1 (by rw [h])), zero_comp]
    have htot : ∑ j : Fin m, πMat j ≫ ιMat j = 𝟙 B := by
      ext p q
      have happly : ∀ (S : Finset (Fin m)) (h : Fin m → (B ⟶ B)) (a : B.ι) (b : B.ι),
          (∑ j ∈ S, h j) a b = ∑ j ∈ S, h j a b := by
        intro S h a b
        induction S using Finset.induction with
        | empty => rfl
        | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Mat_.add_apply, ih]
      dsimp only
      rw [happly]
      simp_rw [Mat_.comp_apply]
      rw [Finset.sum_eq_single p.1]
      · rw [Finset.sum_eq_single p.2]
        · have hπ1 : πMat p.1 p p.2 = 𝟙 (B.X p) := by
            rcases p with ⟨a, b⟩
            exact hπ_self a b
          rw [hπ1, Category.id_comp]
          by_cases hpq : p = q
          · subst hpq
            rw [Mat_.id_apply_self]
            rcases p with ⟨a, b⟩
            exact hι_self a b
          · rw [Mat_.id_apply_of_ne _ _ _ hpq]
            rcases p with ⟨a, b⟩
            exact hι_ne a b q (Ne.symm hpq)
        · intro x _ hx
          have hpne : (⟨p.1, x⟩ : B.ι) ≠ p := fun h ↦ hx (by
            have := Sigma.ext_iff.mp h
            exact eq_of_heq this.2)
          rw [hπ_ne_snd p.1 p x hpne, zero_comp]
        · intro hmem; simp at hmem
      · intro j _ hj
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [hπ_ne_j j p x hj.symm, zero_comp]
      · intro hmem; simp at hmem
    let c : Bicone f :=
      { pt := ptObj
        π := fun j ↦ ObjectProperty.homMk (Q.map (πMat j))
        ι := fun j ↦ ObjectProperty.homMk (Q.map (ιMat j))
        ι_π := fun i j ↦ by
          apply ObjectProperty.hom_ext
          simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
          rw [← Q.map_comp, hiπ]
          split_ifs with hij
          · subst hij
            rw [eqToHom_refl, Q.map_id]
            rfl
          · simp [Q.map_zero] }
    refine hasBiproduct_of_total c ?_
    apply ObjectProperty.hom_ext
    change (∑ j : Fin m, c.π j ≫ c.ι j).hom = 𝟙 ptObj.obj
    have hhom : (∑ j : Fin m, c.π j ≫ c.ι j).hom =
        ∑ j : Fin m, (c.π j ≫ c.ι j).hom :=
      map_sum (AddMonoidHom.mk' (fun (h : ptObj ⟶ ptObj) ↦ h.hom)
        (fun _ _ ↦ rfl)) (fun j ↦ c.π j ≫ c.ι j) Finset.univ
    rw [hhom]
    simp only [c, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
    calc
      ∑ j : Fin m, Q.map (πMat j) ≫ Q.map (ιMat j)
        = Q.map (∑ j : Fin m, πMat j ≫ ιMat j) := by
          simp_rw [← Q.map_comp]
          rw [Q.map_sum]
      _ = 𝟙 ptObj.obj := by rw [htot, Q.map_id]⟩

end RepresentationTheory
