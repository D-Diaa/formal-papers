module

public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Matrix
public import PaperLib.NumberTheory.Farey.Mediant

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Calkin–Wilf and Stern–Brocot Enumerations of the Positive Rationals

This module develops the Calkin–Wilf enumeration and Calkin–Wilf tree alongside the Stern–Brocot
mediant rows and breadth-first Stern–Brocot enumeration of $\mathbb{Q}_{>0}$ directly on canonical
`Nat`, `Rat`, `PaperLib.sternRow`, and `Rat.AreFareyNeighbors` / `Rat.mediant` infrastructure:

* `PaperLib.Nat.calkinWilf`: the Calkin–Wilf enumeration
  $q(n) = \mathrm{fusc}(n + 1) / \mathrm{fusc}(n + 2)$ ($n \in \mathbb{N}$), so $q(0) = 1$,
  $q(1) = 1/2$, $q(2) = 2$, $q(3) = 1/3$, $q(4) = 3/2$, ...
* `PaperLib.Rat.calkinWilfLeft`, `PaperLib.Rat.calkinWilfRight`, `PaperLib.Rat.calkinWilfRow`:
  Calkin–Wilf child maps $q \mapsto q / (q + 1)$ and $q \mapsto q + 1$, child-recurrence laws
  $q(2n + 1) = q(n) / (q(n) + 1)$ and $q(2n + 2) = q(n) + 1$, and level-$k$ rows of length $2^k$.
* `PaperLib.Rat.calkinWilfSeqEquiv`: explicit equivalence
  $\mathbb{N} \simeq \{q : \mathbb{Q} // 0 < q\}$ via binary-parent Euclidean descent
  (`PaperLib.Nat.calkinWilf_injective`, `PaperLib.Nat.calkinWilf_surjective`).
* `PaperLib.Rat.sternBrocotPairRow`, `PaperLib.Rat.sternBrocotLevel`,
  `PaperLib.Rat.sternBrocotRow`: level-$k$ Stern–Brocot pair and rational rows backed by
  `PaperLib.sternRowGen (0, 1) (1, 0)` in $\mathbb{N} \times \mathbb{N}$, proving unimodular Farey
  adjacency along `PaperLib.Rat.sternBrocotLevel`, strict monotonicity
  `PaperLib.Rat.sortedLT_sternBrocotLevel`, and exact new-mediant recursion for
  `PaperLib.Rat.sternBrocotRow`.
* `PaperLib.Nat.revBits`, `PaperLib.Nat.sternBrocot`: $k$-bit bit-reversal involution, levelwise
  bit-reversal duality between `PaperLib.Rat.calkinWilfRow` and `PaperLib.Rat.sternBrocotRow`, the
  breadth-first Stern–Brocot enumeration `PaperLib.Nat.sternBrocot`, and
  `PaperLib.Rat.sternBrocotSeqEquiv : ℕ ≃ {q : ℚ // 0 < q}`.

## Main declarations

* `PaperLib.Nat.calkinWilf`, `PaperLib.Nat.calkinWilf_def`, `PaperLib.Nat.calkinWilf_pos`,
  `PaperLib.Nat.calkinWilf_num`, `PaperLib.Nat.calkinWilf_den`, `PaperLib.Nat.calkinWilf_zero`,
  `PaperLib.Nat.calkinWilf_one`, `PaperLib.Nat.calkinWilf_two`,
  `PaperLib.Nat.calkinWilf_two_mul_add_one`, `PaperLib.Nat.calkinWilf_two_mul_add_two`,
  `PaperLib.Nat.calkinWilf_succ_eq_inv_floor_sub`
* `PaperLib.Rat.calkinWilfLeft`, `PaperLib.Rat.calkinWilfRight`, `PaperLib.Rat.calkinWilfRow`,
  `PaperLib.Rat.calkinWilfRow_getElem`, `PaperLib.Nat.calkinWilf_injective`,
  `PaperLib.Nat.calkinWilf_surjective`, `PaperLib.Nat.calkinWilf_bijective`,
  `PaperLib.Rat.calkinWilfSeqEquiv`
* `PaperLib.Nat.revBits`, `PaperLib.Nat.revBits_lt_two_pow`, `PaperLib.Nat.revBits_revBits`,
  `PaperLib.Nat.revBits_bijOn`
* `PaperLib.Rat.sternBrocotPairRow`, `PaperLib.Rat.sternBrocotLevel`,
  `PaperLib.Rat.sternBrocotRow`, `PaperLib.Rat.areFareyNeighbors_sternBrocotLevel`,
  `PaperLib.Rat.sortedLT_sternBrocotLevel`,
  `PaperLib.Rat.sternBrocotRow_getElem_eq_calkinWilf_revBits`, `PaperLib.Nat.sternBrocot`,
  `PaperLib.Nat.calkinWilf_eq_sternBrocot_revBits`, `PaperLib.Nat.sternBrocot_bijective`,
  `PaperLib.Rat.sternBrocotSeqEquiv`

## References

* N. Calkin and H. S. Wilf, *Recounting the Rationals*, Amer. Math. Monthly **107** (2000),
  360–363, `doi:10.1080/00029890.2000.12005205`.
* B. Bates, M. Bunder, and K. Tognetti, *Linking the Calkin–Wilf and Stern–Brocot trees*,
  European J. Combin. **31** (2010), 1637–1661, `doi:10.1016/j.ejc.2010.04.002`.
-/

public section

namespace PaperLib

section CalkinWilfSection

namespace Nat

/-- Calkin–Wilf breadth-first enumeration of $\mathbb{Q}_{>0}$:
`calkinWilf n = (fusc (n + 1) : ℚ) / (fusc (n + 2) : ℚ)`, starting at `calkinWilf 0 = 1`,
`calkinWilf 1 = 1 / 2`, `calkinWilf 2 = 2`, `calkinWilf 3 = 1 / 3`, ... -/
@[expose]
def calkinWilf (n : ℕ) : ℚ :=
  (fusc (n + 1) : ℚ) / (fusc (n + 2) : ℚ)

/-- Definitional unfolding of `Nat.calkinWilf`. -/
theorem calkinWilf_def (n : ℕ) : calkinWilf n = (fusc (n + 1) : ℚ) / (fusc (n + 2) : ℚ) := rfl

@[simp, grind =]
theorem calkinWilf_zero : calkinWilf 0 = 1 := by
  simp [calkinWilf]

@[simp, grind =]
theorem calkinWilf_one : calkinWilf 1 = 1 / 2 := by
  rw [calkinWilf_def]
  norm_num [fusc_two, fusc_three]

@[simp, grind =]
theorem calkinWilf_two : calkinWilf 2 = 2 := by
  rw [calkinWilf_def]
  have hf4 : fusc 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, fusc_two_mul, fusc_two]
  norm_num [fusc_three, hf4]

/-- Every value of `Nat.calkinWilf` is strictly positive. -/
theorem calkinWilf_pos (n : ℕ) : 0 < calkinWilf n := by
  rw [calkinWilf_def]
  have h1 : 0 < fusc (n + 1) := fusc_pos (Nat.succ_pos n)
  have h2 : 0 < fusc (n + 2) := fusc_pos (Nat.succ_pos (n + 1))
  exact _root_.div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)

/-- Reduced numerator of `Nat.calkinWilf n` is `Nat.fusc (n + 1)`. -/
@[simp, grind =]
theorem calkinWilf_num (n : ℕ) : (calkinWilf n).num = (fusc (n + 1) : ℤ) := by
  have h2 : (0 : ℤ) < (fusc (n + 2) : ℤ) := Int.natCast_pos.mpr (fusc_pos (Nat.succ_pos _))
  have hcop : Nat.Coprime ((fusc (n + 1) : ℤ).natAbs) ((fusc (n + 2) : ℤ).natAbs) := by
    simpa using fusc_coprime_succ (n + 1)
  simpa [calkinWilf_def] using Rat.num_div_eq_of_coprime h2 hcop

/-- Reduced denominator of `Nat.calkinWilf n` is `Nat.fusc (n + 2)`. -/
@[simp, grind =]
theorem calkinWilf_den (n : ℕ) : (calkinWilf n).den = fusc (n + 2) := by
  have h2 : (0 : ℤ) < (fusc (n + 2) : ℤ) := Int.natCast_pos.mpr (fusc_pos (Nat.succ_pos _))
  have hcop : Nat.Coprime ((fusc (n + 1) : ℤ).natAbs) ((fusc (n + 2) : ℤ).natAbs) := by
    simpa using fusc_coprime_succ (n + 1)
  have hden := Rat.den_div_eq_of_coprime h2 hcop
  exact Int.ofNat_inj.mp (by simpa [calkinWilf_def] using hden)

/-- Left child recurrence in the Calkin–Wilf tree:
`calkinWilf (2 * n + 1) = calkinWilf n / (calkinWilf n + 1)`. -/
@[simp, grind =]
theorem calkinWilf_two_mul_add_one (n : ℕ) :
    calkinWilf (2 * n + 1) = calkinWilf n / (calkinWilf n + 1) := by
  have hpos1 : (fusc (n + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fusc_pos (Nat.succ_pos n)).ne'
  have hpos2 : (fusc (n + 2) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fusc_pos (Nat.succ_pos _)).ne'
  have hsum : (fusc (n + 1) : ℚ) + (fusc (n + 2) : ℚ) ≠ 0 := by positivity
  have heq1 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  have heq2 : 2 * n + 1 + 2 = 2 * (n + 1) + 1 := by omega
  rw [calkinWilf_def, heq1, heq2, fusc_two_mul, fusc_two_mul_add_one, calkinWilf_def]
  push_cast
  field_simp

/-- Right child recurrence in the Calkin–Wilf tree:
`calkinWilf (2 * n + 2) = calkinWilf n + 1`. -/
@[simp, grind =]
theorem calkinWilf_two_mul_add_two (n : ℕ) :
    calkinWilf (2 * n + 2) = calkinWilf n + 1 := by
  have hpos2 : (fusc (n + 2) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fusc_pos (Nat.succ_pos _)).ne'
  have heq1 : 2 * n + 2 + 1 = 2 * (n + 1) + 1 := by omega
  have heq2 : 2 * n + 2 + 2 = 2 * (n + 2) := by omega
  rw [calkinWilf_def, heq1, heq2, fusc_two_mul_add_one, fusc_two_mul, calkinWilf_def]
  push_cast
  field_simp

/-- Neighbor recurrence (Moshe Newman / Calkin–Wilf):
`calkinWilf (n + 1) = (2 * ⌊calkinWilf n⌋ + 1 - calkinWilf n)⁻¹`. -/
theorem calkinWilf_succ_eq_inv_floor_sub (n : ℕ) :
    calkinWilf (n + 1) = (2 * (⌊calkinWilf n⌋ : ℚ) + 1 - calkinWilf n)⁻¹ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases m with _ | m
      · norm_num [calkinWilf_zero, calkinWilf_one]
      · have hm : 2 * (m + 1) = 2 * m + 2 := by omega
        have hm1 : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
        have hlt : m < 2 * (m + 1) := by omega
        have hrec := ih m hlt
        have hm_pos : 0 < calkinWilf m := calkinWilf_pos m
        have hfl_add : ⌊calkinWilf m + 1⌋ = ⌊calkinWilf m⌋ + 1 := Int.floor_add_one _
        have hfl_nn : (0 : ℚ) ≤ (⌊calkinWilf m⌋ : ℚ) := by
          exact_mod_cast Int.floor_nonneg.2 hm_pos.le
        have hden : 2 * (⌊calkinWilf m⌋ : ℚ) + 1 - calkinWilf m ≠ 0 := by
          have hlt_fl : calkinWilf m < (⌊calkinWilf m⌋ : ℚ) + 1 := Int.lt_floor_add_one _
          linarith
        rw [hm, calkinWilf_two_mul_add_two, hm1, calkinWilf_two_mul_add_one, hrec, hfl_add]
        push_cast
        field_simp
        ring
    · have hfl_zero : ⌊calkinWilf (2 * m + 1)⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        refine ⟨(calkinWilf_pos _).le, ?_⟩
        rw [calkinWilf_two_mul_add_one]
        exact (div_lt_one (by linarith [calkinWilf_pos m])).mpr (by linarith)
      have heq2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
      rw [heq2, calkinWilf_two_mul_add_two, hfl_zero, calkinWilf_two_mul_add_one]
      have : calkinWilf m ≠ 0 := (calkinWilf_pos m).ne'
      have hpos1 : calkinWilf m + 1 ≠ 0 := by linarith [calkinWilf_pos m]
      push_cast
      field_simp
      ring

end Nat

namespace Rat

/-- Left child map in the Calkin–Wilf tree: `q ↦ q / (q + 1)`. -/
@[expose]
def calkinWilfLeft (q : ℚ) : ℚ :=
  q / (q + 1)

/-- Definitional unfolding of `Rat.calkinWilfLeft`. -/
theorem calkinWilfLeft_def (q : ℚ) : calkinWilfLeft q = q / (q + 1) := rfl

/-- Right child map in the Calkin–Wilf tree: `q ↦ q + 1`. -/
@[expose]
def calkinWilfRight (q : ℚ) : ℚ :=
  q + 1

/-- Definitional unfolding of `Rat.calkinWilfRight`. -/
theorem calkinWilfRight_def (q : ℚ) : calkinWilfRight q = q + 1 := rfl

@[simp]
theorem calkinWilfLeft_pos {q : ℚ} (hq : 0 < q) : 0 < calkinWilfLeft q :=
  div_pos hq (by linarith)

@[simp]
theorem calkinWilfLeft_lt_one {q : ℚ} (hq : 0 < q) : calkinWilfLeft q < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

@[simp]
theorem one_lt_calkinWilfRight {q : ℚ} (hq : 0 < q) : 1 < calkinWilfRight q := by
  rw [calkinWilfRight_def]
  linarith

/-- Level-$k$ row of the Calkin–Wilf tree, ordered from left to right (`length = 2 ^ k`). -/
@[expose]
def calkinWilfRow : ℕ → List ℚ
  | 0 => [1]
  | k + 1 => (calkinWilfRow k).flatMap fun q ↦ [calkinWilfLeft q, calkinWilfRight q]

/-- Definitional unfolding of `Rat.calkinWilfRow`. -/
theorem calkinWilfRow_def (k : ℕ) :
    calkinWilfRow k =
      match k with
      | 0 => [1]
      | k + 1 => (calkinWilfRow k).flatMap fun q ↦ [calkinWilfLeft q, calkinWilfRight q] := by
  cases k <;> rfl

@[simp, grind =]
theorem calkinWilfRow_zero : calkinWilfRow 0 = [1] := rfl

@[simp, grind =]
theorem calkinWilfRow_succ (k : ℕ) :
    calkinWilfRow (k + 1) =
      (calkinWilfRow k).flatMap fun q ↦ [calkinWilfLeft q, calkinWilfRight q] :=
  rfl

private lemma flatMap_pair_length {α β : Type*} (l : List α) (f : α → β × β) :
    (l.flatMap fun x ↦ [(f x).1, (f x).2]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [ih, mul_add]

private lemma flatMap_pair_getElem_two_mul {α β : Type*} (l : List α) (f : α → β × β) (i : ℕ)
    (hi : i < l.length)
    (hidx : 2 * i < (l.flatMap fun x ↦ [(f x).1, (f x).2]).length := by
      rw [flatMap_pair_length]; omega) :
    (l.flatMap fun x ↦ [(f x).1, (f x).2])[2 * i]'hidx = (f (l[i]'hi)).1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < t.length := by simpa using hi
      have h2 : 2 * (j + 1) = (2 * j) + 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, h2, List.getElem_cons_succ]
      exact ih j hj (by rw [flatMap_pair_length]; omega)

private lemma flatMap_pair_getElem_two_mul_add_one {α β : Type*} (l : List α) (f : α → β × β)
    (i : ℕ) (hi : i < l.length)
    (hidx : 2 * i + 1 < (l.flatMap fun x ↦ [(f x).1, (f x).2]).length := by
      rw [flatMap_pair_length]; omega) :
    (l.flatMap fun x ↦ [(f x).1, (f x).2])[2 * i + 1]'hidx = (f (l[i]'hi)).2 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < t.length := by simpa using hi
      have h2 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, h2, List.getElem_cons_succ]
      exact ih j hj (by rw [flatMap_pair_length]; omega)

/-- Length of the $k$-th Calkin–Wilf row is $2^k$. -/
@[simp, grind =]
theorem length_calkinWilfRow (k : ℕ) : (calkinWilfRow k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [calkinWilfRow_succ,
      flatMap_pair_length (f := fun q ↦ (calkinWilfLeft q, calkinWilfRight q)), ih, pow_succ']

/-- The $j$-th entry of the $k$-th Calkin–Wilf row equals `Nat.calkinWilf (2 ^ k - 1 + j)`. -/
theorem calkinWilfRow_getElem (k j : ℕ) (hj : j < 2 ^ k)
    (hidx : j < (calkinWilfRow k).length := by rw [length_calkinWilfRow]; exact hj) :
    (calkinWilfRow k)[j]'hidx = Nat.calkinWilf (2 ^ k - 1 + j) := by
  induction k generalizing j with
  | zero =>
    have hj0 : j = 0 := by rw [pow_zero] at hj; omega
    subst hj0
    rw [pow_zero]
    simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · have hi : i < 2 ^ k := by rw [pow_succ'] at hj; omega
      have hidx' : 2 * i <
          ((calkinWilfRow k).flatMap fun q ↦
            [(calkinWilfLeft q, calkinWilfRight q).1,
             (calkinWilfLeft q, calkinWilfRight q).2]).length := by
        simpa [calkinWilfRow_succ] using hidx
      have hflat := flatMap_pair_getElem_two_mul (calkinWilfRow k)
        (fun q ↦ (calkinWilfLeft q, calkinWilfRight q)) i
        (by rw [length_calkinWilfRow]; exact hi) hidx'
      have heq : 2 ^ (k + 1) - 1 + 2 * i = 2 * (2 ^ k - 1 + i) + 1 := by
        rw [pow_succ']; omega
      rw [show (calkinWilfRow (k + 1))[2 * i]'hidx = _ from hflat]
      dsimp
      rw [ih i hi, heq, Nat.calkinWilf_two_mul_add_one, calkinWilfLeft_def]
    · have hi : i < 2 ^ k := by rw [pow_succ'] at hj; omega
      have hidx' : 2 * i + 1 <
          ((calkinWilfRow k).flatMap fun q ↦
            [(calkinWilfLeft q, calkinWilfRight q).1,
             (calkinWilfLeft q, calkinWilfRight q).2]).length := by
        simpa [calkinWilfRow_succ] using hidx
      have hflat := flatMap_pair_getElem_two_mul_add_one (calkinWilfRow k)
        (fun q ↦ (calkinWilfLeft q, calkinWilfRight q)) i
        (by rw [length_calkinWilfRow]; exact hi) hidx'
      have heq : 2 ^ (k + 1) - 1 + (2 * i + 1) = 2 * (2 ^ k - 1 + i) + 2 := by
        rw [pow_succ']; omega
      rw [show (calkinWilfRow (k + 1))[2 * i + 1]'hidx = _ from hflat]
      dsimp
      rw [ih i hi, heq, Nat.calkinWilf_two_mul_add_two, calkinWilfRight_def]

end Rat

namespace Nat

private lemma calkinWilf_eq_one_iff {n : ℕ} : calkinWilf n = 1 ↔ n = 0 := by
  constructor
  · intro h
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have hpar : ∃ m : ℕ, n = 2 * m + 1 ∨ n = 2 * m + 2 := ⟨(n - 1) / 2, by omega⟩
      rcases hpar with ⟨m, rfl | rfl⟩
      · have hlt := Rat.calkinWilfLeft_lt_one (calkinWilf_pos m)
        rw [Rat.calkinWilfLeft_def, ← calkinWilf_two_mul_add_one] at hlt
        exact absurd h hlt.ne
      · have hgt := Rat.one_lt_calkinWilfRight (calkinWilf_pos m)
        rw [Rat.calkinWilfRight_def, ← calkinWilf_two_mul_add_two] at hgt
        exact absurd h hgt.ne'
  · rintro rfl
    exact calkinWilf_zero

private lemma calkinWilfLeft_injOn : Set.InjOn Rat.calkinWilfLeft {q : ℚ | 0 < q} := by
  intro x hx y hy hxy
  rw [Set.mem_ofPred_eq] at hx hy
  simp only [Rat.calkinWilfLeft_def] at hxy
  have hx1 : x + 1 ≠ 0 := by linarith
  have hy1 : y + 1 ≠ 0 := by linarith
  field_simp at hxy
  linarith

private lemma calkinWilfRight_injOn : Set.InjOn Rat.calkinWilfRight {q : ℚ | 0 < q} := by
  intro x _ y _ hxy
  simp only [Rat.calkinWilfRight_def] at hxy
  linarith

/-- `Nat.calkinWilf` is injective on `ℕ`. -/
theorem calkinWilf_injective : Function.Injective calkinWilf := by
  intro m n hmn
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [calkinWilf_zero] at hmn
      exact (calkinWilf_eq_one_iff.mp hmn.symm).symm
    · rcases eq_or_ne n 0 with rfl | hn0
      · rw [calkinWilf_zero] at hmn
        exact calkinWilf_eq_one_iff.mp hmn
      · have hm_par : ∃ m' : ℕ, m = 2 * m' + 1 ∨ m = 2 * m' + 2 :=
          ⟨(m - 1) / 2, by omega⟩
        have hn_par : ∃ n' : ℕ, n = 2 * n' + 1 ∨ n = 2 * n' + 2 :=
          ⟨(n - 1) / 2, by omega⟩
        rcases hm_par with ⟨m', rfl | rfl⟩ <;> rcases hn_par with ⟨n', rfl | rfl⟩
        · rw [calkinWilf_two_mul_add_one, calkinWilf_two_mul_add_one] at hmn
          have hrec := calkinWilfLeft_injOn (calkinWilf_pos m') (calkinWilf_pos n') hmn
          have heq := ih m' (by omega) hrec
          subst heq
          rfl
        · have hlt : calkinWilf (2 * m' + 1) < 1 := by
            rw [calkinWilf_two_mul_add_one]
            exact Rat.calkinWilfLeft_lt_one (calkinWilf_pos m')
          have hgt : 1 < calkinWilf (2 * n' + 2) := by
            rw [calkinWilf_two_mul_add_two]
            exact Rat.one_lt_calkinWilfRight (calkinWilf_pos n')
          linarith
        · have hgt : 1 < calkinWilf (2 * m' + 2) := by
            rw [calkinWilf_two_mul_add_two]
            exact Rat.one_lt_calkinWilfRight (calkinWilf_pos m')
          have hlt : calkinWilf (2 * n' + 1) < 1 := by
            rw [calkinWilf_two_mul_add_one]
            exact Rat.calkinWilfLeft_lt_one (calkinWilf_pos n')
          linarith
        · rw [calkinWilf_two_mul_add_two, calkinWilf_two_mul_add_two] at hmn
          have hrec := calkinWilfRight_injOn (calkinWilf_pos m') (calkinWilf_pos n') hmn
          have heq := ih m' (by omega) hrec
          subst heq
          rfl

private theorem exists_calkinWilf_eq_of_natPair (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ n : ℕ, calkinWilf n = (a : ℚ) / (b : ℚ) := by
  have hsum : ∀ s : ℕ, ∀ a b : ℕ, a + b = s → 0 < a → 0 < b →
      ∃ n : ℕ, calkinWilf n = (a : ℚ) / (b : ℚ) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro a b hab ha hb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hlt_sum : a + (b - a) < s := by omega
        obtain ⟨n, hn⟩ := ih (a + (b - a)) hlt_sum a (b - a) rfl ha (by omega)
        refine ⟨2 * n + 1, ?_⟩
        rw [calkinWilf_two_mul_add_one, hn]
        have hba_pos : 0 < (b : ℚ) - (a : ℚ) := by
          have : (a : ℚ) < (b : ℚ) := Nat.cast_lt.mpr hlt
          linarith
        have hcast : ((b - a : ℕ) : ℚ) = (b : ℚ) - (a : ℚ) := by rw [Nat.cast_sub hlt.le]
        rw [hcast]
        have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
        have hba_ne : (b : ℚ) - (a : ℚ) ≠ 0 := hba_pos.ne'
        have : (a : ℚ) / ((b : ℚ) - (a : ℚ)) + 1 ≠ 0 := by positivity
        field_simp
        ring
      · refine ⟨0, ?_⟩
        rw [calkinWilf_zero, div_self (Nat.cast_ne_zero.mpr ha.ne')]
      · have hlt_sum : (a - b) + b < s := by omega
        obtain ⟨n, hn⟩ := ih ((a - b) + b) hlt_sum (a - b) b rfl (by omega) hb
        refine ⟨2 * n + 2, ?_⟩
        rw [calkinWilf_two_mul_add_two, hn]
        have hcast : ((a - b : ℕ) : ℚ) = (a : ℚ) - (b : ℚ) := by rw [Nat.cast_sub hgt.le]
        have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
        rw [hcast]
        field_simp
        ring
  exact hsum (a + b) a b rfl ha hb

/-- `Nat.calkinWilf` is surjective onto `{q : ℚ | 0 < q}`. -/
theorem calkinWilf_surjective (q : ℚ) (hq : 0 < q) : ∃ n : ℕ, calkinWilf n = q := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  lift q.num to ℕ using hnum_pos.le with a ha_eq
  have ha : 0 < a := by omega
  obtain ⟨n, hn⟩ := exists_calkinWilf_eq_of_natPair a q.den ha q.den_pos
  refine ⟨n, hn.trans ?_⟩
  rw [← Int.cast_natCast (R := ℚ) a, ha_eq]
  exact q.num_div_den

/-- `Nat.calkinWilf` induces a bijection `ℕ → {q : ℚ // 0 < q}`. -/
theorem calkinWilf_bijective :
    Function.Bijective (fun n : ℕ ↦ (⟨calkinWilf n, calkinWilf_pos n⟩ : {q : ℚ // 0 < q})) := by
  constructor
  · intro m n h
    exact calkinWilf_injective (congrArg Subtype.val h)
  · rintro ⟨q, hq⟩
    obtain ⟨n, hn⟩ := calkinWilf_surjective q hq
    exact ⟨n, Subtype.ext hn⟩

end Nat

namespace Rat

/-- Explicit bijection `ℕ ≃ {q : ℚ // 0 < q}` given by the Calkin–Wilf enumeration. -/
@[expose]
noncomputable def calkinWilfSeqEquiv : ℕ ≃ {q : ℚ // 0 < q} :=
  Equiv.ofBijective _ Nat.calkinWilf_bijective

@[simp, grind =]
theorem calkinWilfSeqEquiv_apply (n : ℕ) :
    (calkinWilfSeqEquiv n : ℚ) = Nat.calkinWilf n := rfl

@[simp, grind =]
theorem calkinWilfSeqEquiv_symm_apply (q : {q : ℚ // 0 < q}) :
    Nat.calkinWilf (calkinWilfSeqEquiv.symm q) = q.1 := by
  have h := calkinWilfSeqEquiv.apply_symm_apply q
  exact congrArg Subtype.val h

end Rat

end CalkinWilfSection

section SternBrocotSection

namespace Nat

/-- Reversal of the $k$-bit binary representation of $j \bmod 2^k$:
`revBits 0 _ = 0`, `revBits (k + 1) j = (j % 2) * 2 ^ k + revBits k (j / 2)`. -/
@[expose]
def revBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, j => (j % 2) * 2 ^ k + revBits k (j / 2)

/-- Definitional unfolding of `Nat.revBits`. -/
theorem revBits_def (k j : ℕ) :
    revBits k j = match k with
      | 0 => 0
      | k + 1 => (j % 2) * 2 ^ k + revBits k (j / 2) := by
  cases k <;> rfl

@[simp, grind =]
theorem revBits_zero_left (j : ℕ) : revBits 0 j = 0 := rfl

@[simp, grind =]
theorem revBits_succ (k j : ℕ) :
    revBits (k + 1) j = (j % 2) * 2 ^ k + revBits k (j / 2) := rfl

@[simp, grind =]
theorem revBits_zero_right (k : ℕ) : revBits k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- `Nat.revBits k j` is always strictly less than `2 ^ k`. -/
theorem revBits_lt_two_pow (k j : ℕ) : revBits k j < 2 ^ k := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have hih := ih (j / 2)
    rw [revBits_succ, pow_succ']
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h] <;> omega

private lemma revBits_two_mul_add_lt {k b j : ℕ} (hb : b < 2) (hj : j < 2 ^ k) :
    revBits (k + 1) (2 ^ k * b + j) = 2 * revBits k j + b := by
  induction k generalizing j b with
  | zero =>
    have hj0 : j = 0 := by rw [pow_zero] at hj; omega
    subst hj0
    simp only [pow_zero, one_mul, add_zero, revBits_succ, revBits_zero_left, mul_zero,
      Nat.mod_eq_of_lt hb]
    omega
  | succ k ih =>
    have hpow2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
    have hpow : 2 ^ (k + 1) * b + j = 2 * (2 ^ k * b + j / 2) + j % 2 := by
      rw [hpow2, mul_assoc]
      omega
    have hmod : (2 ^ (k + 1) * b + j) % 2 = j % 2 := by
      rw [hpow]
      omega
    have hdiv : (2 ^ (k + 1) * b + j) / 2 = 2 ^ k * b + j / 2 := by
      rw [hpow]
      omega
    have hj' : j / 2 < 2 ^ k := by
      rw [pow_succ'] at hj
      omega
    rw [revBits_succ (k + 1), hmod, hdiv, ih hb hj', hpow2, revBits_succ]
    ring

/-- `Nat.revBits k` is an involution on `{0, ..., 2 ^ k - 1}`. -/
theorem revBits_revBits {k j : ℕ} (hj : j < 2 ^ k) : revBits k (revBits k j) = j := by
  induction k generalizing j with
  | zero =>
    have hj0 : j = 0 := by rw [pow_zero] at hj; omega
    subst hj0
    rfl
  | succ k ih =>
    have hdiv : j / 2 < 2 ^ k := by rw [pow_succ'] at hj; omega
    have hlt := revBits_lt_two_pow k (j / 2)
    have hstep : revBits (k + 1) ((j % 2) * 2 ^ k + revBits k (j / 2)) =
        2 * revBits k (revBits k (j / 2)) + j % 2 := by
      rw [mul_comm (j % 2) (2 ^ k)]
      exact revBits_two_mul_add_lt (Nat.mod_lt j (by decide)) hlt
    have houter : revBits (k + 1) (revBits (k + 1) j) =
        revBits (k + 1) ((j % 2) * 2 ^ k + revBits k (j / 2)) := by
      rw [revBits_succ k j]
    calc
      revBits (k + 1) (revBits (k + 1) j)
        = revBits (k + 1) ((j % 2) * 2 ^ k + revBits k (j / 2)) := houter
      _ = 2 * revBits k (revBits k (j / 2)) + j % 2 := hstep
      _ = 2 * (j / 2) + j % 2 := by rw [ih hdiv]
      _ = j := by omega

/-- `Nat.revBits k` is injective on `{j : ℕ | j < 2 ^ k}`. -/
theorem revBits_injOn (k : ℕ) : Set.InjOn (revBits k) {j : ℕ | j < 2 ^ k} := by
  intro i hi j hj hij
  have hi' := revBits_revBits hi
  have hj' := revBits_revBits hj
  rw [hij] at hi'
  exact hi'.symm.trans hj'

/-- `Nat.revBits k` is bijective on `{j : ℕ | j < 2 ^ k}`. -/
theorem revBits_bijOn (k : ℕ) : Set.BijOn (revBits k) {j : ℕ | j < 2 ^ k} {j : ℕ | j < 2 ^ k} := by
  refine ⟨fun j _ ↦ revBits_lt_two_pow k j, revBits_injOn k, ?_⟩
  intro y hy
  exact ⟨revBits k y, revBits_lt_two_pow k y, revBits_revBits hy⟩

end Nat

namespace Rat

/-- The $k$-th generalized Stern pair row in $\mathbb{N} \times \mathbb{N}$ starting from
endpoints `(0, 1)` and `(1, 0)`, so `sternBrocotPairRow 0 = [(0, 1), (1, 0)]` and each step
inserts the componentwise mediant sum `(a₁ + a₂, b₁ + b₂)` between adjacent pairs. -/
@[expose]
def sternBrocotPairRow (k : ℕ) : List (ℕ × ℕ) :=
  sternRowGen ((0 : ℕ), (1 : ℕ)) (1, 0) k

/-- Definitional unfolding of `Rat.sternBrocotPairRow`. -/
theorem sternBrocotPairRow_def (k : ℕ) :
    sternBrocotPairRow k = sternRowGen ((0 : ℕ), (1 : ℕ)) (1, 0) k := rfl

@[simp, grind =]
theorem length_sternBrocotPairRow (k : ℕ) : (sternBrocotPairRow k).length = 2 ^ k + 1 :=
  length_sternRowGen _ _ k

/-- Each entry of `Rat.sternBrocotPairRow k` is `(Nat.fusc i, Nat.fusc (2 ^ k - i))`. -/
theorem sternBrocotPairRow_getElem (k i : ℕ) (hi : i ≤ 2 ^ k)
    (hidx : i < (sternBrocotPairRow k).length := by rw [length_sternBrocotPairRow]; omega) :
    (sternBrocotPairRow k)[i]'hidx = (Nat.fusc i, Nat.fusc (2 ^ k - i)) := by
  have h1 : (sternBrocotPairRow k).map Prod.fst = sternRowGen (0 : ℕ) 1 k :=
    map_sternRowGen Prod.fst (fun _ _ ↦ rfl) ((0 : ℕ), (1 : ℕ)) (1, 0) k
  have h2 : (sternBrocotPairRow k).map Prod.snd = sternRowGen (1 : ℕ) 0 k :=
    map_sternRowGen Prod.snd (fun _ _ ↦ rfl) ((0 : ℕ), (1 : ℕ)) (1, 0) k
  have hfst : ((sternBrocotPairRow k)[i]'hidx).1 = Nat.fusc i := by
    have hidx' : i < ((sternBrocotPairRow k).map Prod.fst).length := by
      rw [List.length_map]; exact hidx
    have hget : ((sternBrocotPairRow k).map Prod.fst)[i]'hidx' =
        (sternRowGen (0 : ℕ) 1 k)[i]'(by rw [length_sternRowGen]; omega) := by
      simp_rw [h1]
    rw [List.getElem_map] at hget
    exact hget.trans (sternRowGen_zero_one_getElem_eq_fusc k i hi _)
  have hsnd : ((sternBrocotPairRow k)[i]'hidx).2 = Nat.fusc (2 ^ k - i) := by
    have hidx' : i < ((sternBrocotPairRow k).map Prod.snd).length := by
      rw [List.length_map]; exact hidx
    have hget : ((sternBrocotPairRow k).map Prod.snd)[i]'hidx' =
        (sternRowGen (1 : ℕ) 0 k)[i]'(by rw [length_sternRowGen]; omega) := by
      simp_rw [h2]
    rw [List.getElem_map] at hget
    have hsub : 2 ^ k - (2 ^ k - i) = i := Nat.sub_sub_self hi
    have hrev := sternRowGen_getElem_two_pow_sub (1 : ℕ) 0 k (2 ^ k - i) (Nat.sub_le _ _)
      (by rw [length_sternRowGen]; omega)
    have hrev' : (sternRowGen (1 : ℕ) 0 k)[i]'(by rw [length_sternRowGen]; omega) =
        (sternRowGen (0 : ℕ) 1 k)[2 ^ k - i]'(by rw [length_sternRowGen]; omega) := by
      simpa only [hsub] using hrev
    exact hget.trans (hrev'.trans (sternRowGen_zero_one_getElem_eq_fusc k (2 ^ k - i)
      (Nat.sub_le _ _) _))
  exact Prod.ext hfst hsnd

/-- Adjacent pairs in `Rat.sternBrocotPairRow k` satisfy the unimodular determinant identity
`p_{i+1}.1 * p_i.2 - p_i.1 * p_{i+1}.2 = 1` (over `ℤ`). -/
theorem sternBrocotPairRow_unimodular (k i : ℕ) (hi : i < 2 ^ k) :
    (((sternBrocotPairRow k)[i + 1]'(by rw [length_sternBrocotPairRow]; omega)).1 : ℤ) *
        (((sternBrocotPairRow k)[i]'(by rw [length_sternBrocotPairRow]; omega)).2 : ℤ) -
      (((sternBrocotPairRow k)[i]'(by rw [length_sternBrocotPairRow]; omega)).1 : ℤ) *
        (((sternBrocotPairRow k)[i + 1]'(by rw [length_sternBrocotPairRow]; omega)).2 : ℤ) = 1 := by
  induction k generalizing i with
  | zero =>
    have hi0 : i = 0 := by rw [pow_zero] at hi; omega
    subst hi0
    have h0 : (sternBrocotPairRow 0)[0]'(by rw [length_sternBrocotPairRow]; omega) = (0, 1) := by
      rw [sternBrocotPairRow_getElem 0 0 (by decide)]
      simp
    have h1 : (sternBrocotPairRow 0)[1]'(by rw [length_sternBrocotPairRow]; omega) = (1, 0) := by
      rw [sternBrocotPairRow_getElem 0 1 (by decide)]
      simp
    rw [h0, h1]
    decide
  | succ k ih =>
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · have hm : m < 2 ^ k := by rw [pow_succ'] at hi; omega
      have h0 : (sternBrocotPairRow (k + 1))[2 * m]'(by
          rw [length_sternBrocotPairRow, pow_succ']; omega) =
          (sternBrocotPairRow k)[m]'(by rw [length_sternBrocotPairRow]; omega) :=
        sternRowGen_getElem_two_mul ((0 : ℕ), (1 : ℕ)) (1, 0) k m hm.le _
      have h1 : (sternBrocotPairRow (k + 1))[2 * m + 1]'(by
          rw [length_sternBrocotPairRow, pow_succ']; omega) =
          (sternBrocotPairRow k)[m]'(by rw [length_sternBrocotPairRow]; omega) +
            (sternBrocotPairRow k)[m + 1]'(by rw [length_sternBrocotPairRow]; omega) :=
        sternRowGen_getElem_two_mul_add_one ((0 : ℕ), (1 : ℕ)) (1, 0) k m hm _
      rw [h0, h1]
      dsimp
      linarith [ih m hm]
    · have hm : m < 2 ^ k := by rw [pow_succ'] at hi; omega
      have h1 : (sternBrocotPairRow (k + 1))[2 * m + 1]'(by
          rw [length_sternBrocotPairRow, pow_succ']; omega) =
          (sternBrocotPairRow k)[m]'(by rw [length_sternBrocotPairRow]; omega) +
            (sternBrocotPairRow k)[m + 1]'(by rw [length_sternBrocotPairRow]; omega) :=
        sternRowGen_getElem_two_mul_add_one ((0 : ℕ), (1 : ℕ)) (1, 0) k m hm _
      have h2_arg : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      have h2 : (sternBrocotPairRow (k + 1))[2 * m + 1 + 1]'(by
          rw [length_sternBrocotPairRow, pow_succ']; omega) =
          (sternBrocotPairRow k)[m + 1]'(by rw [length_sternBrocotPairRow]; omega) := by
        have hstep := sternRowGen_getElem_two_mul ((0 : ℕ), (1 : ℕ)) (1, 0) k (m + 1) hm
          (by rw [length_sternRowGen, pow_succ']; omega)
        calc
          (sternBrocotPairRow (k + 1))[2 * m + 1 + 1]'(by
              rw [length_sternBrocotPairRow, pow_succ']; omega)
            = (sternBrocotPairRow (k + 1))[2 * (m + 1)]'(by
                rw [length_sternBrocotPairRow, pow_succ']; omega) := by
              congr 1
          _ = (sternBrocotPairRow k)[m + 1]'(by rw [length_sternBrocotPairRow]; omega) := hstep
      rw [h1, h2]
      dsimp
      linarith [ih m hm]

/-- Coprimality of numerator and denominator entries of any pair in
`Rat.sternBrocotPairRow k`. -/
theorem sternBrocotPairRow_coprime (k i : ℕ) (hi : i ≤ 2 ^ k) :
    Nat.Coprime (Nat.fusc i) (Nat.fusc (2 ^ k - i)) := by
  have hdvd : ∀ a b : ℕ, ∀ x y : ℤ, (a : ℤ) * x - (b : ℤ) * y = 1 → Nat.Coprime a b := by
    intro a b x y h
    rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast]
    have hd : ((Int.gcd (a : ℤ) (b : ℤ) : ℕ) : ℤ) ∣ 1 := by
      have ha := Int.gcd_dvd_left (a : ℤ) (b : ℤ)
      have hb := Int.gcd_dvd_right (a : ℤ) (b : ℤ)
      exact h ▸ dvd_sub (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y)
    have hle : Int.gcd (a : ℤ) (b : ℤ) ≤ 1 := by
      have hpos : (0 : ℤ) < 1 := zero_lt_one
      exact_mod_cast Int.le_of_dvd hpos hd
    have hnz : Int.gcd (a : ℤ) (b : ℤ) ≠ 0 := by
      intro h0
      have ha0 : (a : ℤ) = 0 := Int.gcd_eq_zero_iff.mp h0 |>.1
      have hb0 : (b : ℤ) = 0 := Int.gcd_eq_zero_iff.mp h0 |>.2
      rw [ha0, hb0] at h
      omega
    omega
  rcases eq_or_lt_of_le hi with rfl | hlt
  · simp [Nat.fusc_two_pow]
  · have hunim := sternBrocotPairRow_unimodular k i hlt
    rw [sternBrocotPairRow_getElem k i hlt.le,
      sternBrocotPairRow_getElem k (i + 1) hlt] at hunim
    dsimp only at hunim
    have : (Nat.fusc i : ℤ) * ((Nat.fusc (2 ^ k - (i + 1)) : ℤ)) -
        (Nat.fusc (2 ^ k - i) : ℤ) * ((Nat.fusc (i + 1) : ℤ)) = -1 := by
      linarith
    exact hdvd _ _ (-(Nat.fusc (2 ^ k - (i + 1)) : ℤ)) (-(Nat.fusc (i + 1) : ℤ)) (by linarith)

/-- The interior level-$k$ Stern–Brocot row of positive rationals (of length $2^{k+1} - 1$),
obtained by dropping the endpoints `(0, 1)` and `(1, 0)` from `sternBrocotPairRow (k + 1)` and
evaluating `(a : ℚ) / (b : ℚ)`. -/
@[expose]
def sternBrocotLevel (k : ℕ) : List ℚ :=
  ((sternBrocotPairRow (k + 1)).drop 1).dropLast.map fun p ↦ (p.1 : ℚ) / (p.2 : ℚ)

/-- Definitional unfolding of `Rat.sternBrocotLevel`. -/
theorem sternBrocotLevel_def (k : ℕ) :
    sternBrocotLevel k =
      ((sternBrocotPairRow (k + 1)).drop 1).dropLast.map fun p ↦ (p.1 : ℚ) / (p.2 : ℚ) := rfl

@[simp, grind =]
theorem length_sternBrocotLevel (k : ℕ) : (sternBrocotLevel k).length = 2 ^ (k + 1) - 1 := by
  rw [sternBrocotLevel_def, List.length_map, List.length_dropLast, List.length_drop,
    length_sternBrocotPairRow]
  omega

/-- Entry formula for `Rat.sternBrocotLevel k` at index `j < 2 ^ (k + 1) - 1`:
`(sternBrocotLevel k)[j] = Nat.fusc (j + 1) / Nat.fusc (2 ^ (k + 1) - (j + 1))`. -/
theorem sternBrocotLevel_getElem (k j : ℕ) (hj : j < 2 ^ (k + 1) - 1)
    (hidx : j < (sternBrocotLevel k).length := by rw [length_sternBrocotLevel]; exact hj) :
    (sternBrocotLevel k)[j]'hidx =
      (Nat.fusc (j + 1) : ℚ) / (Nat.fusc (2 ^ (k + 1) - (j + 1)) : ℚ) := by
  have h2 : j + 1 < (sternBrocotPairRow (k + 1)).length := by
    rw [length_sternBrocotPairRow]; omega
  have h1j : 1 + j = j + 1 := Nat.add_comm 1 j
  have h2' : 1 + j < (sternBrocotPairRow (k + 1)).length := by omega
  have h3 : (sternBrocotLevel k)[j]'hidx =
      (((sternBrocotPairRow (k + 1))[j + 1]'h2).1 : ℚ) /
        (((sternBrocotPairRow (k + 1))[j + 1]'h2).2 : ℚ) := by
    simp only [sternBrocotLevel_def, List.getElem_map, List.getElem_dropLast, List.getElem_drop]
    have hcongr : (sternBrocotPairRow (k + 1))[1 + j]'h2' =
        (sternBrocotPairRow (k + 1))[j + 1]'h2 := by
      congr 1
    rw [hcongr]
  rw [h3, sternBrocotPairRow_getElem (k + 1) (j + 1) (by omega) h2]

/-- Every entry of `Rat.sternBrocotLevel k` is strictly positive. -/
theorem sternBrocotLevel_getElem_pos (k j : ℕ) (hj : j < 2 ^ (k + 1) - 1)
    (hidx : j < (sternBrocotLevel k).length := by rw [length_sternBrocotLevel]; exact hj) :
    0 < (sternBrocotLevel k)[j]'hidx := by
  rw [sternBrocotLevel_getElem k j hj hidx]
  have h1 : 0 < Nat.fusc (j + 1) := Nat.fusc_pos (Nat.succ_pos j)
  have h2 : 0 < Nat.fusc (2 ^ (k + 1) - (j + 1)) := Nat.fusc_pos (by omega)
  exact div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)

/-- Reduced numerator of `(sternBrocotLevel k)[j]` is `Nat.fusc (j + 1)`. -/
@[simp, grind =]
theorem sternBrocotLevel_getElem_num (k j : ℕ) (hj : j < 2 ^ (k + 1) - 1)
    (hidx : j < (sternBrocotLevel k).length := by rw [length_sternBrocotLevel]; exact hj) :
    ((sternBrocotLevel k)[j]'hidx).num = (Nat.fusc (j + 1) : ℤ) := by
  rw [sternBrocotLevel_getElem k j hj hidx]
  have h2 : (0 : ℤ) < (Nat.fusc (2 ^ (k + 1) - (j + 1)) : ℤ) :=
    Int.natCast_pos.mpr (Nat.fusc_pos (by omega))
  have hcop : Nat.Coprime ((Nat.fusc (j + 1) : ℤ).natAbs)
      ((Nat.fusc (2 ^ (k + 1) - (j + 1)) : ℤ).natAbs) := by
    simpa using sternBrocotPairRow_coprime (k + 1) (j + 1) (by omega)
  exact Rat.num_div_eq_of_coprime h2 hcop

/-- Reduced denominator of `(sternBrocotLevel k)[j]` is `Nat.fusc (2 ^ (k + 1) - (j + 1))`. -/
@[simp, grind =]
theorem sternBrocotLevel_getElem_den (k j : ℕ) (hj : j < 2 ^ (k + 1) - 1)
    (hidx : j < (sternBrocotLevel k).length := by rw [length_sternBrocotLevel]; exact hj) :
    ((sternBrocotLevel k)[j]'hidx).den = Nat.fusc (2 ^ (k + 1) - (j + 1)) := by
  rw [sternBrocotLevel_getElem k j hj hidx]
  have h2 : (0 : ℤ) < (Nat.fusc (2 ^ (k + 1) - (j + 1)) : ℤ) :=
    Int.natCast_pos.mpr (Nat.fusc_pos (by omega))
  have hcop : Nat.Coprime ((Nat.fusc (j + 1) : ℤ).natAbs)
      ((Nat.fusc (2 ^ (k + 1) - (j + 1)) : ℤ).natAbs) := by
    simpa using sternBrocotPairRow_coprime (k + 1) (j + 1) (by omega)
  exact Int.ofNat_inj.mp (Rat.den_div_eq_of_coprime h2 hcop)

/-- Adjacent entries of `Rat.sternBrocotLevel k` are Farey neighbors (`Rat.AreFareyNeighbors`). -/
theorem areFareyNeighbors_sternBrocotLevel (k j : ℕ) (hj : j + 1 < 2 ^ (k + 1) - 1) :
    _root_.Rat.AreFareyNeighbors
      ((sternBrocotLevel k)[j]'(by rw [length_sternBrocotLevel]; omega))
      ((sternBrocotLevel k)[j + 1]'(by rw [length_sternBrocotLevel]; omega)) := by
  have hj0 : j < 2 ^ (k + 1) - 1 := by omega
  rw [_root_.Rat.areFareyNeighbors_iff,
    sternBrocotLevel_getElem_num k (j + 1) hj (by rw [length_sternBrocotLevel]; omega),
    sternBrocotLevel_getElem_den k j hj0 (by rw [length_sternBrocotLevel]; omega),
    sternBrocotLevel_getElem_num k j hj0 (by rw [length_sternBrocotLevel]; omega),
    sternBrocotLevel_getElem_den k (j + 1) hj (by rw [length_sternBrocotLevel]; omega)]
  have hunim := sternBrocotPairRow_unimodular (k + 1) (j + 1) (by omega)
  rw [sternBrocotPairRow_getElem (k + 1) (j + 1) (by omega),
    sternBrocotPairRow_getElem (k + 1) (j + 1 + 1) (by omega)] at hunim
  exact hunim

/-- `Rat.sternBrocotLevel k` is strictly increasing for every `k : ℕ`. -/
theorem sortedLT_sternBrocotLevel (k : ℕ) : (sternBrocotLevel k).SortedLT := by
  rw [List.sortedLT_iff_isChain, List.isChain_iff_getElem]
  intro i hi
  rw [length_sternBrocotLevel] at hi
  exact (areFareyNeighbors_sternBrocotLevel k i hi).lt

/-- Left-half / previous-level embedding into `Rat.sternBrocotLevel`:
`(sternBrocotLevel (k + 1))[2 * j + 1] = (sternBrocotLevel k)[j]` for all `j < 2 ^ (k + 1) - 1`. -/
theorem sternBrocotLevel_getElem_two_mul_add_one (k j : ℕ) (hj : j < 2 ^ (k + 1) - 1)
    (hidx : 2 * j + 1 < (sternBrocotLevel (k + 1)).length := by
      rw [length_sternBrocotLevel, pow_succ']; omega) :
    (sternBrocotLevel (k + 1))[2 * j + 1]'hidx =
      (sternBrocotLevel k)[j]'(by rw [length_sternBrocotLevel]; exact hj) := by
  rw [sternBrocotLevel_getElem (k + 1) (2 * j + 1) (by rw [pow_succ']; omega) hidx,
    sternBrocotLevel_getElem k j hj]
  have h1 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
  have h2 : 2 ^ (k + 1 + 1) - (2 * j + 1 + 1) = 2 * (2 ^ (k + 1) - (j + 1)) := by
    have hpow : (2 : ℕ) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := Nat.pow_succ'
    rw [hpow]
    omega
  rw [h2, h1, Nat.fusc_two_mul, Nat.fusc_two_mul]

/-- The $k$-th new-entry row of the Stern–Brocot tree (`length = 2 ^ k`), consisting of the
even-indexed (newly inserted mediant) entries `(sternBrocotLevel k)[2 * j]` of
`Rat.sternBrocotLevel k`. Thus `sternBrocotRow 0 = [1]`,
`sternBrocotRow 1 = [1 / 2, 2]`, `sternBrocotRow 2 = [1 / 3, 2 / 3, 3 / 2, 3]`, ... -/
@[expose]
def sternBrocotRow (k : ℕ) : List ℚ :=
  (List.finRange (2 ^ k)).map fun j : Fin (2 ^ k) ↦
    (sternBrocotLevel k)[2 * (j : ℕ)]'(by
      rw [length_sternBrocotLevel, pow_succ']
      have hj := j.isLt
      omega)

/-- Definitional unfolding of `Rat.sternBrocotRow`. -/
theorem sternBrocotRow_def (k : ℕ) :
    sternBrocotRow k = (List.finRange (2 ^ k)).map fun j : Fin (2 ^ k) ↦
      (sternBrocotLevel k)[2 * (j : ℕ)]'(by
        rw [length_sternBrocotLevel, pow_succ']
        have hj := j.isLt
        omega) := rfl

@[simp, grind =]
theorem length_sternBrocotRow (k : ℕ) : (sternBrocotRow k).length = 2 ^ k := by
  simp [sternBrocotRow_def]

/-- Entry formula for `Rat.sternBrocotRow k` at index `j < 2 ^ k`:
`(sternBrocotRow k)[j] = Nat.fusc (2 * j + 1) / Nat.fusc (2 ^ (k + 1) - (2 * j + 1))`. -/
theorem sternBrocotRow_getElem (k j : ℕ) (hj : j < 2 ^ k)
    (hidx : j < (sternBrocotRow k).length := by rw [length_sternBrocotRow]; exact hj) :
    (sternBrocotRow k)[j]'hidx =
      (Nat.fusc (2 * j + 1) : ℚ) / (Nat.fusc (2 ^ (k + 1) - (2 * j + 1)) : ℚ) := by
  have hlt : 2 * j < 2 ^ (k + 1) - 1 := by
    have : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
    omega
  have hfin : (sternBrocotRow k)[j]'hidx =
      (sternBrocotLevel k)[2 * j]'(by rw [length_sternBrocotLevel]; exact hlt) := by
    simp only [sternBrocotRow_def]
    rw [List.getElem_map]
    simp
  rw [hfin]
  exact sternBrocotLevel_getElem k (2 * j) hlt _

/-- Every interior new entry `(sternBrocotRow (k + 1))[j]` (`0 < j < 2 ^ (k + 1) - 1`) is the
`Rat.mediant` of its adjacent neighbors in `Rat.sternBrocotLevel k`:
`(sternBrocotLevel k)[j - 1]` and `(sternBrocotLevel k)[j]`. -/
theorem sternBrocotRow_getElem_eq_mediant (k j : ℕ) (hj0 : 0 < j) (hj : j < 2 ^ (k + 1) - 1)
    (hidx : j < (sternBrocotRow (k + 1)).length := by
      rw [length_sternBrocotRow]; omega) :
    (sternBrocotRow (k + 1))[j]'hidx =
      _root_.Rat.mediant
        ((sternBrocotLevel k)[j - 1]'(by rw [length_sternBrocotLevel]; omega))
        ((sternBrocotLevel k)[j]'(by rw [length_sternBrocotLevel]; exact hj)) := by
  have hj1 : j - 1 < 2 ^ (k + 1) - 1 := by omega
  have hj_lt : j < 2 ^ (k + 1) := by omega
  rw [_root_.Rat.mediant_def,
    sternBrocotLevel_getElem_num k (j - 1) hj1 (by rw [length_sternBrocotLevel]; omega),
    sternBrocotLevel_getElem_num k j hj (by rw [length_sternBrocotLevel]; exact hj),
    sternBrocotLevel_getElem_den k (j - 1) hj1 (by rw [length_sternBrocotLevel]; omega),
    sternBrocotLevel_getElem_den k j hj (by rw [length_sternBrocotLevel]; exact hj),
    sternBrocotRow_getElem (k + 1) j hj_lt hidx]
  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj0
  have hf_num : Nat.fusc (2 * j + 1) = Nat.fusc (j - 1 + 1) + Nat.fusc (j + 1) := by
    rw [hsub, Nat.fusc_two_mul_add_one]
  have hf_den : Nat.fusc (2 ^ (k + 1 + 1) - (2 * j + 1)) =
      Nat.fusc (2 ^ (k + 1) - (j - 1 + 1)) + Nat.fusc (2 ^ (k + 1) - (j + 1)) := by
    have harg : 2 ^ (k + 1 + 1) - (2 * j + 1) = 2 * (2 ^ (k + 1) - (j + 1)) + 1 := by
      rw [pow_succ' 2 (k + 1)]
      omega
    have hadd : 2 ^ (k + 1) - (j + 1) + 1 = 2 ^ (k + 1) - j := by omega
    rw [harg, Nat.fusc_two_mul_add_one, hsub, hadd, add_comm]
  rw [hf_num, hf_den]
  push_cast
  rfl

private lemma fusc_calkinWilf_pair_eq_sternBrocot_pair (k j : ℕ) (hj : j < 2 ^ k) :
    Nat.fusc (2 ^ k + j) = Nat.fusc (2 * Nat.revBits k j + 1) ∧
      Nat.fusc (2 ^ k + 1 + j) = Nat.fusc (2 ^ (k + 1) - (2 * Nat.revBits k j + 1)) := by
  induction k generalizing j with
  | zero =>
    have hj0 : j = 0 := by rw [pow_zero] at hj; omega
    subst hj0
    simp
  | succ k ih =>
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · have hm : m < 2 ^ k := by rw [pow_succ'] at hj; omega
      obtain ⟨ih1, ih2⟩ := ih m hm
      have hr : Nat.revBits k m < 2 ^ k := Nat.revBits_lt_two_pow k m
      have hrev : Nat.revBits (k + 1) (2 * m) = Nat.revBits k m := by
        rw [Nat.revBits_succ, Nat.mul_mod_right, Nat.mul_div_right _ (by decide)]
        simp
      rw [hrev]
      have h1a : 2 ^ (k + 1) + 2 * m = 2 * (2 ^ k + m) := by rw [pow_succ']; omega
      have h1b : 2 ^ (k + 1) + 1 + 2 * m = 2 * (2 ^ k + m) + 1 := by rw [pow_succ']; omega
      have h2b : 2 ^ (k + 1 + 1) - (2 * Nat.revBits k m + 1) =
          2 ^ (k + 1) + (2 ^ (k + 1) - (2 * Nat.revBits k m + 1)) := by
        have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
        have : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
        omega
      have hsub_le : 2 ^ (k + 1) - (2 * Nat.revBits k m + 1) ≤ 2 ^ (k + 1) := Nat.sub_le _ _
      have h2b' : 2 ^ (k + 1) - (2 ^ (k + 1) - (2 * Nat.revBits k m + 1)) =
          2 * Nat.revBits k m + 1 := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
        omega
      constructor
      · rw [h1a, Nat.fusc_two_mul, ih1]
      · rw [h1b, Nat.fusc_two_mul_add_one, h2b, Nat.fusc_two_pow_add_eq hsub_le, h2b']
        have hsucc : 2 ^ k + m + 1 = 2 ^ k + 1 + m := by omega
        rw [hsucc, ih1, ih2, add_comm]
    · have hm : m < 2 ^ k := by rw [pow_succ'] at hj; omega
      obtain ⟨ih1, ih2⟩ := ih m hm
      have hr : Nat.revBits k m < 2 ^ k := Nat.revBits_lt_two_pow k m
      have hrev : Nat.revBits (k + 1) (2 * m + 1) = 2 ^ k + Nat.revBits k m := by
        rw [Nat.revBits_succ]
        have hmod : (2 * m + 1) % 2 = 1 := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        rw [hmod, hdiv, one_mul]
      rw [hrev]
      have h1a : 2 ^ (k + 1) + (2 * m + 1) = 2 * (2 ^ k + m) + 1 := by rw [pow_succ']; omega
      have h2a : 2 * (2 ^ k + Nat.revBits k m) + 1 =
          2 ^ (k + 1) + (2 * Nat.revBits k m + 1) := by
        rw [pow_succ']; omega
      have hle : 2 * Nat.revBits k m + 1 ≤ 2 ^ (k + 1) := by
        rw [pow_succ']; omega
      have h1b : 2 ^ (k + 1) + 1 + (2 * m + 1) = 2 * (2 ^ k + 1 + m) := by
        rw [pow_succ']; omega
      have h2b : 2 ^ (k + 1 + 1) - (2 * (2 ^ k + Nat.revBits k m) + 1) =
          2 ^ (k + 1) - (2 * Nat.revBits k m + 1) := by
        have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
        have : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
        omega
      constructor
      · rw [h1a, Nat.fusc_two_mul_add_one, h2a, Nat.fusc_two_pow_add_eq hle]
        have hsucc : 2 ^ k + m + 1 = 2 ^ k + 1 + m := by omega
        rw [hsucc, ih1, ih2, add_comm]
      · rw [h1b, Nat.fusc_two_mul, h2b, ih2]

/-- Entrywise bit-reversal duality between `Rat.sternBrocotRow k` and `Rat.calkinWilfRow k`:
`(sternBrocotRow k)[Nat.revBits k j] = (calkinWilfRow k)[j]` for all `j < 2 ^ k`. -/
theorem sternBrocotRow_getElem_eq_calkinWilf_revBits (k j : ℕ) (hj : j < 2 ^ k)
    (hidx₁ : Nat.revBits k j < (sternBrocotRow k).length := by
      rw [length_sternBrocotRow]; exact Nat.revBits_lt_two_pow k j)
    (hidx₂ : j < (calkinWilfRow k).length := by
      rw [length_calkinWilfRow]; exact hj) :
    (sternBrocotRow k)[Nat.revBits k j]'hidx₁ = (calkinWilfRow k)[j]'hidx₂ := by
  have hrev : Nat.revBits k j < 2 ^ k := Nat.revBits_lt_two_pow k j
  rw [sternBrocotRow_getElem k (Nat.revBits k j) hrev hidx₁,
    calkinWilfRow_getElem k j hj hidx₂, Nat.calkinWilf_def]
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h1 : 2 ^ k - 1 + j + 1 = 2 ^ k + j := by omega
  have h2 : 2 ^ k - 1 + j + 2 = 2 ^ k + 1 + j := by omega
  obtain ⟨hf1, hf2⟩ := fusc_calkinWilf_pair_eq_sternBrocot_pair k j hj
  rw [h1, h2, hf1, hf2]

end Rat

namespace Nat

/-- Breadth-first Stern–Brocot enumeration of $\mathbb{Q}_{>0}$: reading the new-entry rows
`Rat.sternBrocotRow 0`, `Rat.sternBrocotRow 1`, `Rat.sternBrocotRow 2`, ... from left to right.
On dyadic block `2 ^ k - 1 + j` (`j < 2 ^ k`), `sternBrocot (2 ^ k - 1 + j)` equals
`(Rat.sternBrocotRow k)[j]`. -/
@[expose]
def sternBrocot (n : ℕ) : ℚ :=
  let k := Nat.log2 (n + 1)
  (Rat.sternBrocotRow k)[n + 1 - 2 ^ k]'(by
    rw [Rat.length_sternBrocotRow]
    have hlt : n + 1 < 2 ^ (k + 1) := Nat.lt_log2_self
    rw [pow_succ'] at hlt
    have hle : 2 ^ k ≤ n + 1 := Nat.log2_self_le (Nat.succ_ne_zero n)
    omega)

private lemma log2_two_pow_sub_one_add (k j : ℕ) (hj : j < 2 ^ k) :
    Nat.log2 (2 ^ k - 1 + j + 1) = k := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have heq : 2 ^ k - 1 + j + 1 = 2 ^ k + j := by omega
  rw [heq]
  refine le_antisymm ?_ ?_
  · rw [← Nat.lt_succ_iff, Nat.log2_lt (by omega)]
    rw [pow_succ']
    omega
  · rw [Nat.le_log2 (by omega)]
    omega

/-- Definitional unfolding of `Nat.sternBrocot` on dyadic block `2 ^ k - 1 + j` (`j < 2 ^ k`). -/
theorem sternBrocot_def (k j : ℕ) (hj : j < 2 ^ k)
    (hidx : j < (Rat.sternBrocotRow k).length := by
      rw [Rat.length_sternBrocotRow]; exact hj) :
    sternBrocot (2 ^ k - 1 + j) = (Rat.sternBrocotRow k)[j]'hidx := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hlog : Nat.log2 (2 ^ k - 1 + j + 1) = k := log2_two_pow_sub_one_add k j hj
  have hsub : (2 ^ k - 1 + j) + 1 - 2 ^ k = j := by omega
  dsimp only [sternBrocot]
  simp only [hlog, hsub]

@[simp, grind =]
theorem sternBrocot_zero : sternBrocot 0 = 1 := by
  have h := sternBrocot_def 0 0 (by decide) (by rw [Rat.length_sternBrocotRow]; decide)
  have h0 : 2 ^ 0 - 1 + 0 = 0 := by decide
  rw [h0] at h
  rw [h, Rat.sternBrocotRow_getElem 0 0 (by decide) (by rw [Rat.length_sternBrocotRow]; decide)]
  norm_num

@[simp, grind =]
theorem sternBrocot_one : sternBrocot 1 = 1 / 2 := by
  have h := sternBrocot_def 1 0 (by decide) (by rw [Rat.length_sternBrocotRow]; decide)
  have h1 : 2 ^ 1 - 1 + 0 = 1 := by decide
  rw [h1] at h
  rw [h, Rat.sternBrocotRow_getElem 1 0 (by decide) (by rw [Rat.length_sternBrocotRow]; decide)]
  norm_num [Nat.fusc_three]

@[simp, grind =]
theorem sternBrocot_two : sternBrocot 2 = 2 := by
  have h := sternBrocot_def 1 1 (by decide) (by rw [Rat.length_sternBrocotRow]; decide)
  have h2 : 2 ^ 1 - 1 + 1 = 2 := by decide
  rw [h2] at h
  rw [h, Rat.sternBrocotRow_getElem 1 1 (by decide) (by rw [Rat.length_sternBrocotRow]; decide)]
  norm_num [Nat.fusc_three]

private lemma dyadicBlock_decomp (n : ℕ) :
    n + 1 - 2 ^ Nat.log2 (n + 1) < 2 ^ Nat.log2 (n + 1) ∧
      2 ^ Nat.log2 (n + 1) - 1 + (n + 1 - 2 ^ Nat.log2 (n + 1)) = n := by
  set k := Nat.log2 (n + 1)
  have hle : 2 ^ k ≤ n + 1 := Nat.log2_self_le (Nat.succ_ne_zero n)
  have hlt : n + 1 < 2 ^ (k + 1) := Nat.lt_log2_self
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [pow_succ'] at hlt
  exact ⟨by omega, by omega⟩

/-- Every value of `Nat.sternBrocot` is strictly positive. -/
theorem sternBrocot_pos (n : ℕ) : 0 < sternBrocot n := by
  let k := Nat.log2 (n + 1)
  obtain ⟨hj, hn⟩ := dyadicBlock_decomp n
  change n + 1 - 2 ^ k < 2 ^ k at hj
  change 2 ^ k - 1 + (n + 1 - 2 ^ k) = n at hn
  have hidx : n + 1 - 2 ^ k < (Rat.sternBrocotRow k).length := by
    rw [Rat.length_sternBrocotRow]; exact hj
  have hdef := sternBrocot_def k (n + 1 - 2 ^ k) hj hidx
  rw [hn] at hdef
  rw [hdef, Rat.sternBrocotRow_getElem k _ hj hidx]
  have hpos1 : 0 < fusc (2 * (n + 1 - 2 ^ k) + 1) := fusc_pos (Nat.succ_pos _)
  have hden_pos : 0 < 2 ^ (k + 1) - (2 * (n + 1 - 2 ^ k) + 1) := by
    have : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
    omega
  exact _root_.div_pos (Nat.cast_pos.mpr hpos1) (Nat.cast_pos.mpr (fusc_pos hden_pos))

/-- Bit-reversal correspondence between `Nat.calkinWilf` and `Nat.sternBrocot` on dyadic block
`2 ^ k - 1 + j` (`j < 2 ^ k`). -/
theorem calkinWilf_eq_sternBrocot_revBits (k j : ℕ) (hj : j < 2 ^ k) :
    calkinWilf (2 ^ k - 1 + j) = sternBrocot (2 ^ k - 1 + revBits k j) := by
  have hrev_lt : revBits k j < 2 ^ k := revBits_lt_two_pow k j
  rw [sternBrocot_def k (revBits k j) hrev_lt (by rw [Rat.length_sternBrocotRow]; exact hrev_lt),
    Rat.sternBrocotRow_getElem_eq_calkinWilf_revBits k j hj
      (by rw [Rat.length_sternBrocotRow]; exact hrev_lt)
      (by rw [Rat.length_calkinWilfRow]; exact hj),
    Rat.calkinWilfRow_getElem k j hj (by rw [Rat.length_calkinWilfRow]; exact hj)]

/-- Exact dyadic-block involution bridging `Nat.sternBrocot` and `Nat.calkinWilf`. -/
theorem sternBrocot_eq_calkinWilf_revBits (k j : ℕ) (hj : j < 2 ^ k) :
    sternBrocot (2 ^ k - 1 + j) = calkinWilf (2 ^ k - 1 + revBits k j) := by
  have h := calkinWilf_eq_sternBrocot_revBits k (revBits k j) (revBits_lt_two_pow k j)
  rw [revBits_revBits hj] at h
  exact h.symm

private def dyadicBlockRev (n : ℕ) : ℕ :=
  let k := Nat.log2 (n + 1)
  2 ^ k - 1 + revBits k (n + 1 - 2 ^ k)

private lemma dyadicBlockRev_eq (k j : ℕ) (hj : j < 2 ^ k) :
    dyadicBlockRev (2 ^ k - 1 + j) = 2 ^ k - 1 + revBits k j := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hlog : Nat.log2 (2 ^ k - 1 + j + 1) = k := log2_two_pow_sub_one_add k j hj
  have hsub : 2 ^ k - 1 + j + 1 - 2 ^ k = j := by omega
  dsimp only [dyadicBlockRev]
  rw [hlog, hsub]

private lemma dyadicBlockRev_involution (n : ℕ) : dyadicBlockRev (dyadicBlockRev n) = n := by
  set k := Nat.log2 (n + 1)
  obtain ⟨hj, hn⟩ := dyadicBlock_decomp n
  calc
    dyadicBlockRev (dyadicBlockRev n)
      = dyadicBlockRev (dyadicBlockRev (2 ^ k - 1 + (n + 1 - 2 ^ k))) := by rw [hn]
    _ = dyadicBlockRev (2 ^ k - 1 + revBits k (n + 1 - 2 ^ k)) := by
        rw [dyadicBlockRev_eq k _ hj]
    _ = 2 ^ k - 1 + revBits k (revBits k (n + 1 - 2 ^ k)) :=
        dyadicBlockRev_eq k _ (revBits_lt_two_pow k _)
    _ = 2 ^ k - 1 + (n + 1 - 2 ^ k) := by rw [revBits_revBits hj]
    _ = n := hn

private lemma sternBrocot_eq_calkinWilf_dyadicBlockRev (n : ℕ) :
    sternBrocot n = calkinWilf (dyadicBlockRev n) := by
  set k := Nat.log2 (n + 1)
  obtain ⟨hj, hn⟩ := dyadicBlock_decomp n
  conv_lhs => rw [← hn]
  conv_rhs => rw [← hn, dyadicBlockRev_eq k _ hj]
  exact sternBrocot_eq_calkinWilf_revBits k _ hj

/-- `Nat.sternBrocot` is injective on `ℕ`. -/
theorem sternBrocot_injective : Function.Injective sternBrocot := by
  intro m n hmn
  rw [sternBrocot_eq_calkinWilf_dyadicBlockRev m,
    sternBrocot_eq_calkinWilf_dyadicBlockRev n] at hmn
  have hrev := calkinWilf_injective hmn
  simpa only [dyadicBlockRev_involution] using congrArg dyadicBlockRev hrev

/-- `Nat.sternBrocot` is surjective onto `{q : ℚ | 0 < q}`. -/
theorem sternBrocot_surjective (q : ℚ) (hq : 0 < q) : ∃ n : ℕ, sternBrocot n = q := by
  obtain ⟨m, hm⟩ := calkinWilf_surjective q hq
  refine ⟨dyadicBlockRev m, ?_⟩
  rw [sternBrocot_eq_calkinWilf_dyadicBlockRev, dyadicBlockRev_involution, hm]

/-- `Nat.sternBrocot` induces a bijection `ℕ → {q : ℚ // 0 < q}`. -/
theorem sternBrocot_bijective :
    Function.Bijective (fun n : ℕ ↦ (⟨sternBrocot n, sternBrocot_pos n⟩ : {q : ℚ // 0 < q})) := by
  constructor
  · intro m n h
    exact sternBrocot_injective (congrArg Subtype.val h)
  · rintro ⟨q, hq⟩
    obtain ⟨n, hn⟩ := sternBrocot_surjective q hq
    exact ⟨n, Subtype.ext hn⟩

end Nat

namespace Rat

/-- Explicit bijection `ℕ ≃ {q : ℚ // 0 < q}` given by the breadth-first Stern–Brocot
enumeration. -/
@[expose]
noncomputable def sternBrocotSeqEquiv : ℕ ≃ {q : ℚ // 0 < q} :=
  Equiv.ofBijective _ Nat.sternBrocot_bijective

@[simp, grind =]
theorem sternBrocotSeqEquiv_apply (n : ℕ) :
    (sternBrocotSeqEquiv n : ℚ) = Nat.sternBrocot n := rfl

@[simp, grind =]
theorem sternBrocotSeqEquiv_symm_apply (q : {q : ℚ // 0 < q}) :
    Nat.sternBrocot (sternBrocotSeqEquiv.symm q) = q.1 := by
  have h := sternBrocotSeqEquiv.apply_symm_apply q
  exact congrArg Subtype.val h

end Rat

end SternBrocotSection

end PaperLib
