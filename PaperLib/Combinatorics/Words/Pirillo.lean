module

public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.Combinatorics.Words.Period
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Nat.ModEq

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Pirillo's Characterization of Christoffel Words, Modular-Inverse Periods, and Lattice Paths

This module establishes (under standard Lean axioms) Pirillo's characterization of binary and
two-letter Christoffel words, the modular-inverse periods of central words and their one-letter
extensions, the discrete-geometric lattice-path characterization of lower Christoffel words, and
reversal conjugacy of lower and upper Christoffel words:

1. **Pirillo's theorem (`List.isRotated_swap_ends_iff_lowerChristoffel`,
   `List.isRotated_swap_ends_iff_centralWord`, `List.false_central_true_isRotated_iff`)**:
   for distinct letters `a ≠ b` in any alphabet `α : Type*`, a word `a :: m ++ [b]` is a cyclic
   shift of `b :: m ++ [a]` if and only if `a :: m ++ [b]` is the two-letter image of
   `lowerChristoffel p q` (equivalently `m` is the image of `centralWord p q`) for coprime
   positive integers `p, q ≥ 1` (uniquely determined by `(a, b)` and `m`).
2. **Modular-inverse periods of central words (`List.centralWord_hasPeriod_inv_left`,
   `List.centralWord_hasPeriod_inv_right`, `List.false_cons_centralWord_hasBoundedPeriod`,
   `List.centralWord_append_true_hasBoundedPeriod`)**:
   for coprime `p, q ≥ 1` with `n = p + q`, the unique residues `u, v < n` satisfying
   `u * q ≡ n - 1 [MOD n]` (equivalently `u * p ≡ 1 [MOD n]`) and `v * q ≡ 1 [MOD n]` satisfy
   `1 ≤ u, v`, `u + v = n`, `Nat.Coprime u v`, `(centralWord p q).HasPeriod u`,
   `(centralWord p q).HasPeriod v`, `HasBoundedPeriod (false :: centralWord p q) v`, and
   `HasBoundedPeriod (centralWord p q ++ [true]) u` (and bounded periods on `centralWord p q`
   itself when `2 ≤ q` or `2 ≤ p`).
3. **Geometric lattice-path equivalence (`List.latticePoint`,
   `List.latticePoint_lowerChristoffel_strip`, `List.exists_latticePoint_lowerChristoffel_fst`,
   `List.eq_lowerChristoffel_iff_latticePath_strip`,
   `List.eq_lowerChristoffel_iff_latticePath_between`)**:
   interpreting `false` as a horizontal step `(1, 0)` and `true` as a vertical step `(0, 1)` from
   `(0, 0)` to `(p, q)` characterizes `lowerChristoffel p q` uniquely among binary words with `p`
   zeros and `q` ones as the path staying on or below the segment `(0, 0)--(p, q)` with no
   lattice points strictly between the path and the segment.
4. **Reversal conjugacy (`List.lowerChristoffel_reverse_isRotated`,
   `List.upperChristoffel_isRotated_lowerChristoffel`)**:
   for all `p, q : ℕ`, `(lowerChristoffel p q).reverse` (i.e., `upperChristoffel p q`) is a
   cyclic shift of `lowerChristoffel p q`.

## Main declarations

- `List.isRotated_swap_ends_lowerChristoffel`, `List.isRotated_false_central_true`,
  `List.isRotated_swap_ends_iff_lowerChristoffel`, `List.isRotated_swap_ends_iff_centralWord`,
  `List.false_central_true_isRotated_iff`, `List.false_append_true_isRotated_iff_lowerChristoffel`,
  `List.lowerChristoffel_map_inj`, `List.centralWord_map_inj`.
- `List.exists_mod_inverses_coprime_add`, `List.mul_modEq_pred_iff_mul_modEq_one`,
  `List.rotate_lowerChristoffel_of_mul_modEq_pred`,
  `List.upperChristoffel_eq_rotate_lowerChristoffel`, `List.centralWord_hasPeriod_inv_left`,
  `List.centralWord_hasPeriod_inv_right`, `List.centralWord_hasBoundedPeriod_inv_left`,
  `List.centralWord_hasBoundedPeriod_inv_right`, `List.false_cons_centralWord_hasBoundedPeriod`,
  `List.centralWord_append_true_hasBoundedPeriod`, `List.centralWord_exists_inv_periods`.
- `List.latticePoint`, `List.latticePoint_lowerChristoffel`,
  `List.latticePoint_lowerChristoffel_discrepancy`, `List.latticePoint_lowerChristoffel_strip`,
  `List.latticePoint_lowerChristoffel_strict_of_coprime`,
  `List.exists_latticePoint_lowerChristoffel_fst`,
  `List.latticePoint_lowerChristoffel_lt_of_false`,
  `List.latticePoint_lowerChristoffel_no_lattice_between`,
  `List.eq_lowerChristoffel_iff_latticePath_strip`,
  `List.eq_lowerChristoffel_iff_latticePath_between`,
  `List.eq_lowerChristoffel_iff_latticePath_between_lt`.
- `List.lowerChristoffel_reverse_isRotated`, `List.upperChristoffel_isRotated_lowerChristoffel`.
-/

public section

namespace List

/-! ### Auxiliary modular arithmetic and indexing helpers -/

section Helpers

private lemma coprime_add_left_of_coprime {p q : ℕ} (h : Nat.Coprime p q) :
    Nat.Coprime q (p + q) := by
  simpa [Nat.coprime_add_self_left] using h.symm

private lemma mod_eq_of_modEq {a b n : ℕ} (hb : b < n) (h : a ≡ b [MOD n]) : a % n = b :=
  Eq.trans h (Nat.mod_eq_of_lt hb)

private lemma getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i] = l₂[i] := by
  subst h; rfl

private lemma getElem_rotate_eq {α : Type*} {l u : List α} {k n i : ℕ}
    (hrot : l.rotate k = u) (hl : l.length = n) (hu : u.length = n)
    (hi : i < n) (hn : 0 < n) :
    u[i]'(by rw [hu]; exact hi) = l[(i + k) % n]'(by rw [hl]; exact Nat.mod_lt _ hn) := by
  have hil : i < l.length := hl ▸ hi
  have hiu : i < u.length := hu ▸ hi
  have hmodl : (i + k) % l.length < l.length := Nat.mod_lt _ (hl ▸ hn)
  have h1 : (l.rotate k)[i]? = u[i]? := congrArg (fun xs ↦ xs[i]?) hrot
  rw [getElem?_rotate hil, getElem?_eq_getElem hiu, getElem?_eq_getElem hmodl,
    Option.some.injEq] at h1
  exact h1.symm.trans (getElem_congr_idx (by rw [hl]))

private lemma getElem_cons_append_mid {α : Type*} (a b : α) (m : List α) {i : ℕ}
    (hi0 : 0 < i) (hi : i < m.length + 1) :
    (a :: m ++ [b])[i]'(by simp; omega) = m[i - 1]'(by omega) := by
  rcases Nat.exists_eq_add_of_le' hi0 with ⟨k, rfl⟩
  have h1 : (a :: m ++ [b])[k + 1]'(by simp; omega) = (a :: m)[k + 1]'(by simp; omega) :=
    getElem_append_left (by simp; omega)
  rw [h1, getElem_cons_succ]
  exact getElem_congr_idx (by omega)

private lemma getElem_cons_append_last {α : Type*} (a b : α) (m : List α) :
    (a :: m ++ [b])[m.length + 1]'(by simp) = b := by
  rw [getElem_append_right (by simp)]; simp

private lemma count_take_le_of_le {α : Type*} [BEq α] (w : List α) (c : α) {i j : ℕ}
    (hij : i ≤ j) : (w.take i).count c ≤ (w.take j).count c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [take_add, count_append]
  exact Nat.le_add_right _ _

private lemma coprime_of_mul_modEq_one {v q n : ℕ} (hmod : v * q ≡ 1 [MOD n]) :
    Nat.Coprime v n := by
  by_cases hn : n = 0
  · subst hn
    have h1 : v * q = 1 := by simpa [Nat.ModEq] using hmod
    simp [Nat.eq_one_of_mul_eq_one_right h1]
  · refine Nat.coprime_of_dvd fun d hd_prime hdv hdn ↦ ?_
    have h1 : d ∣ v * q := hd_prime.dvd_mul.mpr (Or.inl hdv)
    by_cases hn1 : n = 1
    · subst hn1; exact hd_prime.not_dvd_one hdn
    · have hrem : (v * q) % n = 1 := mod_eq_of_modEq (by omega) hmod
      have hdiv : n * ((v * q) / n) + 1 = v * q := by
        have := Nat.div_add_mod (v * q) n; rwa [hrem] at this
      have hd1 : d ∣ 1 := by
        rw [show 1 = v * q - n * ((v * q) / n) by omega]
        exact Nat.dvd_sub h1 (dvd_mul_of_dvd_left hdn _)
      exact hd_prime.not_dvd_one hd1

private lemma coprime_of_mul_modEq_pred {u q n : ℕ} (hn : 2 ≤ n)
    (hmod : u * q ≡ n - 1 [MOD n]) : Nat.Coprime u n := by
  refine Nat.coprime_of_dvd fun d hd_prime hdu hdn ↦ ?_
  have h1 : d ∣ u * q := hd_prime.dvd_mul.mpr (Or.inl hdu)
  have hrem : (u * q) % n = n - 1 := mod_eq_of_modEq (by omega) hmod
  have hdiv : n * ((u * q) / n) + (n - 1) = u * q := by
    have := Nat.div_add_mod (u * q) n; rwa [hrem] at this
  have hd_sub : d ∣ n - 1 := by
    rw [show n - 1 = u * q - n * ((u * q) / n) by omega]
    exact Nat.dvd_sub h1 (dvd_mul_of_dvd_left hdn _)
  exact hd_prime.not_dvd_one (by rw [show 1 = n - (n - 1) by omega]; exact Nat.dvd_sub hdn hd_sub)

private lemma getElem_lowerChristoffel_eq_decide {p q i : ℕ} (hi : i < p + q) :
    (lowerChristoffel p q)[i]'(by simpa [length_lowerChristoffel] using hi) =
      decide (p ≤ (i * q) % (p + q)) := by
  rw [getElem_lowerChristoffel p q hi]
  have hpos : 0 < p + q := by omega
  have hdiv : (p + q) * ((i * q) / (p + q)) + (i * q) % (p + q) = i * q := Nat.div_add_mod _ _
  have hstep : (i + 1) * q = (p + q) * ((i * q) / (p + q)) + ((i * q) % (p + q) + q) := by
    linarith
  rw [hstep, Nat.mul_add_div hpos]
  congr 1
  exact propext
    ⟨fun h ↦ by
      have hge := (Nat.div_pos_iff.mp (by omega : 0 < ((i * q) % (p + q) + q) / (p + q))).2
      omega,
     fun h ↦ by have := Nat.div_pos (by omega : p + q ≤ (i * q) % (p + q) + q) hpos; omega⟩

private lemma not_dvd_mul_of_coprime_add {p q k : ℕ} (hcop : Nat.Coprime p q)
    (hk0 : 0 < k) (hk : k < p + q) : ¬ (p + q) ∣ k * q := by
  intro hdvd
  have hcop' := coprime_add_left_of_coprime hcop
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hk0 (hcop'.symm.dvd_of_dvd_mul_right hdvd)) hk

private lemma sub_one_mod_of_dvd {g p : ℕ} (hg : 2 ≤ g) (hp : 1 ≤ p) (hdvd : g ∣ p) :
    (p - 1) % g = g - 1 := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp
  have heq : g * k - 1 = g * (k - 1) + (g - 1) := by zify [hk, hp, show 1 ≤ g by omega]; ring
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma countP_map_two_letter {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (w : List Bool) :
    (w.map (fun c ↦ if c then b else a)).countP (fun x ↦ decide (x = b)) = countTrue w := by
  rw [countTrue_def]
  induction w with
  | nil => simp
  | cons c cs ih =>
    cases c with
    | false => simp [hab, ih]
    | true => simp [ih]

private lemma count_false_add_count_true (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => simp
  | cons b bs ih => cases b <;> simp only [count_cons, length_cons] <;> simp <;> omega

end Helpers

/-! ### Modular inverses and shifts of lower Christoffel words -/

section ModularInverses

private lemma int_sub_mul_mod_eq_pred {n v q : ℕ} (hn : 2 ≤ n) (hv : v ≤ n)
    (hv_z : ((v : ℤ) * (q : ℤ)) % (n : ℤ) = 1) :
    (((n - v : ℕ) : ℤ) * (q : ℤ)) % (n : ℤ) = (n - 1 : ℤ) := by
  have hsub : ((n - v : ℕ) : ℤ) = (n : ℤ) - (v : ℤ) := by omega
  rw [hsub, sub_mul, Int.sub_emod, Int.mul_emod_right, Int.zero_sub, hv_z,
    show (-1 : ℤ) = (n - 1 : ℤ) - (n : ℤ) by omega, Int.sub_emod_right]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Modulo `p + q`, the congruence `x * q ≡ p + q - 1 [MOD p + q]` holds if and only if
`x * p ≡ 1 [MOD p + q]`. -/
theorem mul_modEq_pred_iff_mul_modEq_one {p q x : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    x * q ≡ p + q - 1 [MOD p + q] ↔ x * p ≡ 1 [MOD p + q] := by
  have hn : 2 ≤ p + q := by omega
  have h1 : (1 : ℤ) % (p + q : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have hpred : ((p + q - 1 : ℕ) : ℤ) % (p + q : ℤ) = (p + q - 1 : ℤ) := by
    push_cast [show 1 ≤ p + q by omega]; exact Int.emod_eq_of_lt (by omega) (by omega)
  constructor
  · intro h
    have hz : ((x : ℤ) * (q : ℤ)) % (p + q : ℤ) = (p + q - 1 : ℤ) := by
      have hz' : ((x * q : ℕ) : ℤ) % (p + q : ℤ) = ((p + q - 1 : ℕ) : ℤ) % (p + q : ℤ) := by
        exact_mod_cast h
      rw [hpred, Int.natCast_mul] at hz'; exact hz'
    have hpz : ((x * p : ℕ) : ℤ) % (p + q : ℤ) = 1 := by
      have hsub : ((x * p : ℕ) : ℤ) = (x : ℤ) * ((p : ℤ) + (q : ℤ)) - (x : ℤ) * (q : ℤ) := by
        push_cast; ring
      rw [hsub, Int.sub_emod, Int.mul_emod_left, Int.zero_sub, hz,
        show -(p + q - 1 : ℤ) = 1 - ((p : ℤ) + (q : ℤ)) by ring, Int.sub_emod_right]
      exact h1
    rw [← h1] at hpz
    exact Nat.ModEq.symm (by exact_mod_cast hpz.symm)
  · intro h
    have hz : ((x : ℤ) * (p : ℤ)) % (p + q : ℤ) = 1 := by
      have hz' : ((x * p : ℕ) : ℤ) % (p + q : ℤ) = (1 : ℤ) % (p + q : ℤ) := by exact_mod_cast h
      rw [h1, Int.natCast_mul] at hz'; exact hz'
    have hqz : ((x * q : ℕ) : ℤ) % (p + q : ℤ) = (p + q - 1 : ℤ) := by
      have hsub : ((x * q : ℕ) : ℤ) = (x : ℤ) * ((p : ℤ) + (q : ℤ)) - (x : ℤ) * (p : ℤ) := by
        push_cast; ring
      rw [hsub, Int.sub_emod, Int.mul_emod_left, Int.zero_sub, hz,
        show (-1 : ℤ) = (p + q - 1 : ℤ) - ((p : ℤ) + (q : ℤ)) by ring,
        Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [← hpred] at hqz
    exact Nat.ModEq.symm (by exact_mod_cast hqz.symm)

/-- For coprime positive integers `p, q ≥ 1`, there exist unique residues `u, v < p + q`
satisfying `1 ≤ u, v`, `u + v = p + q`, `Nat.Coprime u v`, `u * q ≡ p + q - 1 [MOD p + q]`,
and `v * q ≡ 1 [MOD p + q]`. -/
theorem exists_mod_inverses_coprime_add {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    ∃ u v : ℕ, 1 ≤ u ∧ u < p + q ∧ 1 ≤ v ∧ v < p + q ∧ u + v = p + q ∧
      Nat.Coprime u v ∧ u * q ≡ p + q - 1 [MOD p + q] ∧ v * q ≡ 1 [MOD p + q] := by
  set n := p + q
  have hn : 2 ≤ n := by omega
  have hcop_qn : Nat.Coprime q n := coprime_add_left_of_coprime hcop
  set xv : ℤ := (Nat.gcdA q n) % (n : ℤ)
  have hxv_nn : 0 ≤ xv := Int.emod_nonneg _ (by omega)
  have hxv_lt : xv < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
  set v : ℕ := xv.toNat
  have hv_lt : v < n := by omega
  have hv_cast : (v : ℤ) = xv := Int.toNat_of_nonneg hxv_nn
  have hbez : (q : ℤ) * Nat.gcdA q n + (n : ℤ) * Nat.gcdB q n = 1 := by
    have := Nat.gcd_eq_gcd_ab q n
    rw [hcop_qn.gcd_eq_one] at this; push_cast at this; linarith
  have hv_mod_z : ((v : ℤ) * (q : ℤ)) % (n : ℤ) = 1 := by
    rw [hv_cast, Int.mul_emod, show xv % (n : ℤ) = (Nat.gcdA q n) % (n : ℤ) by simp [xv],
      ← Int.mul_emod, show Nat.gcdA q n * (q : ℤ) = 1 + (n : ℤ) * (-Nat.gcdB q n) by linarith,
      Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hv_mod : v * q ≡ 1 [MOD n] := by
    have h1 : (1 : ℤ) % (n : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [← h1] at hv_mod_z
    exact Nat.ModEq.symm (by exact_mod_cast hv_mod_z.symm)
  have hv_pos : 1 ≤ v := by
    by_contra hv0
    have hvz : v = 0 := by omega
    rw [hvz, Nat.zero_mul] at hv_mod
    have hrem := mod_eq_of_modEq (by omega : 1 < n) hv_mod
    simp at hrem
  set u := n - v
  have hu_pos : 1 ≤ u := by omega
  have hu_lt : u < n := by omega
  have huv_sum : u + v = n := by omega
  have hu_mod_z : ((u : ℤ) * (q : ℤ)) % (n : ℤ) = (n - 1 : ℤ) :=
    int_sub_mul_mod_eq_pred hn hv_lt.le hv_mod_z
  have hu_mod : u * q ≡ n - 1 [MOD n] := by
    have hpred : ((n - 1 : ℕ) : ℤ) % (n : ℤ) = (n - 1 : ℤ) := by
      push_cast [show 1 ≤ n by omega]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [← hpred] at hu_mod_z
    exact Nat.ModEq.symm (by exact_mod_cast hu_mod_z.symm)
  have hcop_vn : Nat.Coprime v n := coprime_of_mul_modEq_one hv_mod
  have hcop_uv : Nat.Coprime u v := by
    have h1 : Nat.Coprime (u + v) v := by simpa [huv_sum] using hcop_vn.symm
    simpa [Nat.coprime_add_self_right] using h1
  exact ⟨u, v, hu_pos, hu_lt, hv_pos, hv_lt, huv_sum, hcop_uv, hu_mod, hv_mod⟩

/-- Rotating `lowerChristoffel p q` by `u` with `u * q ≡ p + q - 1 [MOD p + q]`
yields `true :: centralWord p q ++ [false]` (`upperChristoffel p q`). -/
theorem rotate_lowerChristoffel_of_mul_modEq_pred {p q u : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (hmod : u * q ≡ p + q - 1 [MOD p + q]) :
    (lowerChristoffel p q).rotate u = true :: centralWord p q ++ [false] := by
  set n := p + q
  have hn : 2 ≤ n := by omega
  have hlen_lhs : ((lowerChristoffel p q).rotate u).length = n := by
    simp [length_rotate, length_lowerChristoffel, n]
  have hlen_rhs : (true :: centralWord p q ++ [false]).length = n := by
    simp [length_centralWord, n]; omega
  refine ext_getElem (hlen_lhs.trans hlen_rhs.symm) fun i hi₁ hi₂ ↦ ?_
  have hi_n : i < n := by omega
  rw [getElem_rotate]
  have hid_lt : (i + u) % n < n := Nat.mod_lt _ (by omega)
  have hget := getElem_lowerChristoffel_eq_decide (p := p) (q := q) hid_lt
  simp only [length_lowerChristoffel] at hget ⊢
  rw [hget, Nat.mod_mul_mod]
  have hmod_rem : (u * q) % n = n - 1 := mod_eq_of_modEq (by omega) hmod
  have hadd_mod : ((i + u) * q) % n = ((i * q) % n + (n - 1)) % n := by
    rw [Nat.add_mul, Nat.add_mod, hmod_rem]
  rw [hadd_mod]
  cases i with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
      cons_append, getElem_cons_zero]
    exact decide_eq_true (by omega)
  | succ r =>
    have hlen_c : (centralWord p q).length = n - 2 := by simp [length_centralWord, n]
    by_cases hlast : r + 1 = n - 1
    · have hrhs : (true :: centralWord p q ++ [false])[r + 1]'hi₂ = false :=
        (getElem_congr_idx (by omega : r + 1 = (centralWord p q).length + 1)).trans
          (getElem_cons_append_last true false (centralWord p q))
      rw [hrhs]
      have hmul_mod : ((r + 1) * q) % n = p := by
        have hsum : (r + 1) * q + q = n * q := by
          rw [← Nat.add_one_mul, show r + 1 + 1 = n by omega]
        have hdiv : ((r + 1) * q) = n * (q - 1) + p := by
          zify [show 1 ≤ q by omega, show n = p + q by rfl] at hsum ⊢; linarith
        rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p < n)]
      rw [hmul_mod, show p + (n - 1) = (p - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : p - 1 < n)]
      exact decide_eq_false (by omega)
    · have hr_lt : r < (centralWord p q).length := by omega
      have hrhs : (true :: centralWord p q ++ [false])[r + 1]'hi₂ =
          (centralWord p q)[r]'hr_lt :=
        (getElem_cons_append_mid true false (centralWord p q) (by omega) (by omega)).trans
          (getElem_congr_idx (by omega))
      rw [hrhs, getElem_centralWord p q (by simpa [length_centralWord] using hr_lt)]
      have hcw := getElem_lowerChristoffel_eq_decide (p := p) (q := q) (i := r + 1) (by omega)
      rw [getElem_lowerChristoffel p q (by omega), show r + 1 + 1 = r + 2 by ring] at hcw
      rw [hcw]
      set s := ((r + 1) * q) % n
      have hs_lt : s < n := Nat.mod_lt _ (by omega)
      have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦
        not_dvd_mul_of_coprime_add hcop (k := r + 1) (by omega) (by omega)
          (Nat.dvd_of_mod_eq_zero hs0)
      have hs_ne_p : s ≠ p := fun hsp ↦
        not_dvd_mul_of_coprime_add hcop (k := r + 2) (by omega) (by omega) <|
          Nat.dvd_of_mod_eq_zero <| by
            rw [show (r + 2) * q = (r + 1) * q + q by ring, ← Nat.mod_add_mod,
              show ((r + 1) * q) % n = s from rfl, hsp, Nat.mod_self]
      rw [show s + (n - 1) = (s - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : s - 1 < n)]
      congr 1; exact propext (by omega)

/-- For coprime `p, q ≥ 1` and `u` with `u * q ≡ p + q - 1 [MOD p + q]`,
`upperChristoffel p q` equals `(lowerChristoffel p q).rotate u`. -/
theorem upperChristoffel_eq_rotate_lowerChristoffel {p q u : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (hmod : u * q ≡ p + q - 1 [MOD p + q]) :
    upperChristoffel p q = (lowerChristoffel p q).rotate u := by
  rw [upperChristoffel_eq_true_append_central_append_false hp hq hcop,
    rotate_lowerChristoffel_of_mul_modEq_pred hp hq hcop hmod]

end ModularInverses

/-! ### Pirillo's characterization of Christoffel words -/

section PirilloCharacterization

/-- For coprime `p, q ≥ 1` and any letters `a, b : α`, the two-letter image of
`lowerChristoffel p q` is a cyclic shift of the endpoint-swapped word
`b :: (centralWord p q).map (fun c ↦ if c then b else a) ++ [a]`. -/
theorem isRotated_swap_ends_lowerChristoffel {α : Type*} (a b : α) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    ((lowerChristoffel p q).map (fun c ↦ if c then b else a)).IsRotated
      (b :: (centralWord p q).map (fun c ↦ if c then b else a) ++ [a]) := by
  rcases exists_mod_inverses_coprime_add hp hq hcop with
    ⟨u, _, _, _, _, _, _, _, hmod, _⟩
  have hrot : (lowerChristoffel p q).IsRotated (true :: centralWord p q ++ [false]) :=
    ⟨u, rotate_lowerChristoffel_of_mul_modEq_pred hp hq hcop hmod⟩
  simpa only [map_cons, map_append, map_nil, Bool.false_eq_true, ↓reduceIte] using
    hrot.map (fun c ↦ if c then b else a)

/-- Boolean specialization of `isRotated_swap_ends_lowerChristoffel`:
`false :: centralWord p q ++ [true] ~r true :: centralWord p q ++ [false]` for coprime `p, q ≥ 1`.
-/
theorem isRotated_false_central_true {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    (false :: centralWord p q ++ [true]).IsRotated (true :: centralWord p q ++ [false]) := by
  have h := isRotated_swap_ends_lowerChristoffel false true hp hq hcop
  have hid : (fun c : Bool ↦ if c then true else false) = id := funext fun c ↦ by cases c <;> rfl
  simpa only [hid, map_id, lowerChristoffel_eq_false_append_central_append_true hp hq] using h

private lemma inv_mul_mod_self_of_pred {n bCnt p j : ℕ} (hn : 2 ≤ n) (hj : j < n)
    (hb : (bCnt * p) % n = n - 1) :
    (((n - (j * bCnt) % n) % n) * p) % n = j := by
  set r := (j * bCnt) % n
  have hr_lt : r < n := Nat.mod_lt _ (by omega)
  have h1 : (n - r) % n + n * ((n - r) / n) = n - r := Nat.mod_add_div (n - r) n
  have h2 : r + n * ((j * bCnt) / n) = j * bCnt := Nat.mod_add_div (j * bCnt) n
  have h3 : (n - 1) + n * ((bCnt * p) / n) = bCnt * p := by
    have := Nat.mod_add_div (bCnt * p) n; rwa [hb] at this
  have h1' : (n - r) % n + n * ((n - r) / n) + r = n := by omega
  have h1z : (((n - r) % n : ℕ) : ℤ) + (n : ℤ) * (((n - r) / n : ℕ) : ℤ) + (r : ℤ) = (n : ℤ) := by
    exact_mod_cast h1'
  have h2z : (r : ℤ) + (n : ℤ) * (((j * bCnt) / n : ℕ) : ℤ) = (j : ℤ) * (bCnt : ℤ) := by
    exact_mod_cast h2
  have h3' : n + n * ((bCnt * p) / n) = bCnt * p + 1 := by omega
  have h3z : (n : ℤ) + (n : ℤ) * (((bCnt * p) / n : ℕ) : ℤ) = (bCnt : ℤ) * (p : ℤ) + 1 := by
    exact_mod_cast h3'
  have hsub : (((n - r) % n : ℕ) : ℤ) =
      (n : ℤ) - (n : ℤ) * ↑((n - r) / n) + (n : ℤ) * ↑((j * bCnt) / n) - (j : ℤ) * (bCnt : ℤ) := by
    linarith
  have hbp : (bCnt : ℤ) * (p : ℤ) = (n : ℤ) * ↑((bCnt * p) / n) + (n : ℤ) - 1 := by linarith
  have hz : ((((n - r) % n * p : ℕ) : ℤ)) =
      (j : ℤ) + (n : ℤ) * ((1 - ↑((n - r) / n) + ↑((j * bCnt) / n)) * (p : ℤ) -
        (j : ℤ) * (↑((bCnt * p) / n) + 1)) := by
    rw [Int.natCast_mul, hsub]
    calc ((n : ℤ) - ↑n * ↑((n - r) / n) + ↑n * ↑((j * bCnt) / n) - ↑j * ↑bCnt) * ↑p
        = (n : ℤ) * (1 - ↑((n - r) / n) + ↑((j * bCnt) / n)) * ↑p - ↑j * (↑bCnt * ↑p) := by
          ring
      _ = (n : ℤ) * (1 - ↑((n - r) / n) + ↑((j * bCnt) / n)) * ↑p -
            ↑j * ((n : ℤ) * ↑((bCnt * p) / n) + ↑n - 1) := by rw [hbp]
      _ = ↑j + (n : ℤ) * ((1 - ↑((n - r) / n) + ↑((j * bCnt) / n)) * ↑p -
            ↑j * (↑((bCnt * p) / n) + 1)) := by ring
  have hmod_z : ((((n - r) % n * p) % n : ℕ) : ℤ) = (j : ℤ) := by
    rw [Int.natCast_emod, hz, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact_mod_cast hmod_z

private lemma cycle_const_of_rotate_swap {α : Type*} {u v : List α} {p n bCnt : ℕ}
    (hn : 2 ≤ n) (hu_len : u.length = n) (hv_len : v.length = n)
    (hstep : ∀ j (hj : j < n),
      v[j]'(by rw [hv_len]; exact hj) =
        u[(j + p) % n]'(by rw [hu_len]; exact Nat.mod_lt _ (by omega)))
    (hmid : ∀ j (_hj0 : 0 < j) (hjn : j < n - 1),
      v[j]'(by rw [hv_len]; omega) = u[j]'(by rw [hu_len]; omega))
    (hcop_pn : Nat.Coprime p n) (hb_lt : bCnt < n) (hb_rem : (bCnt * p) % n = n - 1)
    {t₀ k : ℕ} {val : α}
    (hbase : u[(t₀ * p) % n]'(by rw [hu_len]; exact Nat.mod_lt _ (by omega)) = val)
    (hbound : ∀ s < k, t₀ + s < n ∧ t₀ + s ≠ bCnt ∧ 0 < t₀ + s) :
    u[((t₀ + k) * p) % n]'(by rw [hu_len]; exact Nat.mod_lt _ (by omega)) = val := by
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    have ih_eq := ih fun s hs ↦ hbound s (Nat.lt_succ_of_lt hs)
    rcases hbound k (Nat.lt_succ_self k) with ⟨hk_lt, hk_ne, hk_pos⟩
    set j := ((t₀ + k) * p) % n
    have hj_lt : j < n := Nat.mod_lt _ (by omega)
    have hj0 : j ≠ 0 := by
      intro hjz
      have hdvd : n ∣ t₀ + k := hcop_pn.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hjz)
      exact Nat.not_lt_of_ge (Nat.le_of_dvd hk_pos hdvd) hk_lt
    have hj_last : j ≠ n - 1 := by
      intro hjl
      have hmeq : (t₀ + k) * p ≡ bCnt * p [MOD n] := by
        change ((t₀ + k) * p) % n = (bCnt * p) % n; rw [hb_rem, ← hjl]
      have hc : (t₀ + k) % n = bCnt % n := hmeq.cancel_right_of_coprime hcop_pn.symm
      rw [Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt hb_lt] at hc
      exact hk_ne hc
    have hidx : (j + p) % n = ((t₀ + (k + 1)) * p) % n := by
      rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_mod,
        Nat.mod_mod, ← Nat.add_mod]
    have h1 := hstep j hj_lt
    rw [hmid j (by omega) (by omega), ih_eq] at h1
    simpa only [hidx] using h1.symm

private lemma pirillo_forward {α : Type*} {a b : α} (hab : a ≠ b) (m : List α)
    (hrot : (a :: m ++ [b]).IsRotated (b :: m ++ [a])) :
    ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧
      a :: m ++ [b] = (lowerChristoffel p q).map (fun c ↦ if c then b else a) := by
  set u := a :: m ++ [b]
  set v := b :: m ++ [a]
  set n := m.length + 2
  have hn : 2 ≤ n := by omega
  have hu_len : u.length = n := by simp [u, n]
  have hv_len : v.length = n := by simp [v, n]
  have hu_zero : u[0]'(by rw [hu_len]; omega) = a := rfl
  have hv_zero : v[0]'(by rw [hv_len]; omega) = b := rfl
  have hv_last : v[n - 1]'(by rw [hv_len]; omega) = a :=
    (getElem_congr_idx (by omega : n - 1 = m.length + 1)).trans (getElem_cons_append_last b a m)
  have hmid : ∀ j (hj0 : 0 < j) (hjn : j < n - 1),
      v[j]'(by rw [hv_len]; omega) = u[j]'(by rw [hu_len]; omega) := fun j hj0 hjn ↦
    (getElem_cons_append_mid b a m hj0 (by omega)).trans
      (getElem_cons_append_mid a b m hj0 (by omega)).symm
  rcases isRotated_iff_mod.mp hrot with ⟨k, hk_le, hk_rot⟩
  rw [hu_len] at hk_le
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq; rw [rotate_zero] at hk_rot
    have h0 := congrArg head? hk_rot
    simp only [u, v, cons_append, head?_cons, Option.some.injEq] at h0; exact hab h0
  have hk_lt : k < n := by
    by_contra hge
    have hk_eq : k = n := by omega
    subst hk_eq; rw [← hu_len, rotate_length] at hk_rot
    have h0 := congrArg head? hk_rot
    simp only [u, v, cons_append, head?_cons, Option.some.injEq] at h0; exact hab h0
  set p := k
  set q := n - k
  have hp1 : 1 ≤ p := hk_pos
  have hq1 : 1 ≤ q := by omega
  have hpq : p + q = n := by omega
  have hv_eq_u : ∀ j (hj : j < n),
      v[j]'(by rw [hv_len]; exact hj) =
        u[(j + p) % n]'(by rw [hu_len]; exact Nat.mod_lt _ (by omega)) := fun j hj ↦
    getElem_rotate_eq hk_rot hu_len hv_len hj (by omega)
  have hrot_v : v.rotate q = u := by
    calc v.rotate q = (u.rotate p).rotate q := by rw [hk_rot]
      _ = u.rotate (p + q) := rotate_rotate u p q
      _ = u.rotate n := by rw [hpq]
      _ = u := by rw [← hu_len, rotate_length]
  have hu_eq_v : ∀ j (hj : j < n),
      u[j]'(by rw [hu_len]; exact hj) =
        v[(j + q) % n]'(by rw [hv_len]; exact Nat.mod_lt _ (by omega)) := fun j hj ↦
    getElem_rotate_eq hrot_v hv_len hu_len hj (by omega)
  have hcop_pq : Nat.Coprime p q := by
    by_cases hp_eq : p = 1
    · rw [hp_eq]; exact Nat.coprime_one_left q
    · by_cases hq_eq : q = 1
      · rw [hq_eq]; exact Nat.coprime_one_right p
      · have hp2 : 2 ≤ p := by omega
        have hq2 : 2 ≤ q := by omega
        have hper_p : HasBoundedPeriod m p := by
          refine hasBoundedPeriod_iff_getElem.mpr ⟨hp1, by omega, fun i hi ↦ ?_⟩
          have hstep := (hv_eq_u (i + 1) (by omega)).trans
            (getElem_congr_idx (Nat.mod_eq_of_lt (by omega : i + 1 + p < n)))
          have h1 : v[i + 1]'(by rw [hv_len]; omega) = m[i]'(by omega) :=
            (getElem_cons_append_mid b a m (by omega) (by omega)).trans
              (getElem_congr_idx (by omega))
          have h2 : u[i + 1 + p]'(by rw [hu_len]; omega) = m[i + p]'(by omega) :=
            (getElem_cons_append_mid a b m (by omega) (by omega)).trans
              (getElem_congr_idx (by omega))
          exact h1.symm.trans (hstep.trans h2)
        have hper_q : HasBoundedPeriod m q := by
          refine hasBoundedPeriod_iff_getElem.mpr ⟨hq1, by omega, fun i hi ↦ ?_⟩
          have hstep := (hu_eq_v (i + 1) (by omega)).trans
            (getElem_congr_idx (Nat.mod_eq_of_lt (by omega : i + 1 + q < n)))
          have h1 : u[i + 1]'(by rw [hu_len]; omega) = m[i]'(by omega) :=
            (getElem_cons_append_mid a b m (by omega) (by omega)).trans
              (getElem_congr_idx (by omega))
          have h2 : v[i + 1 + q]'(by rw [hv_len]; omega) = m[i + q]'(by omega) :=
            (getElem_cons_append_mid b a m (by omega) (by omega)).trans
              (getElem_congr_idx (by omega))
          exact h1.symm.trans (hstep.trans h2)
        have hmp : m[p - 1]'(by omega) = b := by
          have h0 : v[0]'(by rw [hv_len]; omega) = u[p]'(by rw [hu_len]; omega) :=
            (hv_eq_u 0 (by omega)).trans
              (getElem_congr_idx (by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : p < n)]))
          have hu_p : u[p]'(by rw [hu_len]; omega) = m[p - 1]'(by omega) :=
            getElem_cons_append_mid a b m (by omega) (by omega)
          exact hu_p.symm.trans (h0.symm.trans hv_zero)
        have hmq : m[q - 1]'(by omega) = a := by
          have h0 : u[0]'(by rw [hu_len]; omega) = v[q]'(by rw [hv_len]; omega) :=
            (hu_eq_v 0 (by omega)).trans
              (getElem_congr_idx (by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : q < n)]))
          have hv_q : v[q]'(by rw [hv_len]; omega) = m[q - 1]'(by omega) :=
            getElem_cons_append_mid b a m (by omega) (by omega)
          exact hv_q.symm.trans (h0.symm.trans hu_zero)
        by_contra hncop
        have hg_ge : 2 ≤ Nat.gcd p q := by
          have := Nat.gcd_pos_of_pos_left q hp1; omega
        have hper_g : HasBoundedPeriod m (Nat.gcd p q) := hper_p.gcd hper_q (by omega)
        have heq_ab : m[p - 1]'(by omega) = m[q - 1]'(by omega) :=
          hper_g.getElem_eq_of_mod_eq (by omega) (by omega)
            ((sub_one_mod_of_dvd hg_ge hp1 (Nat.gcd_dvd_left p q)).trans
              (sub_one_mod_of_dvd hg_ge hq1 (Nat.gcd_dvd_right p q)).symm)
        rw [hmp, hmq] at heq_ab; exact hab heq_ab.symm
  have hcop_pn : Nat.Coprime p n := by
    simpa [← hpq, Nat.coprime_add_self_right] using hcop_pq
  rcases exists_mod_inverses_coprime_add (p := q) (q := p) hq1 hp1 hcop_pq.symm with
    ⟨bCnt, _, hb1, hb_lt, _, _, _, _, hb_mod, _⟩
  rw [Nat.add_comm q p, hpq] at hb_lt hb_mod
  have hb_rem : (bCnt * p) % n = n - 1 := mod_eq_of_modEq (by omega) hb_mod
  set aCnt := n - bCnt
  have ha1 : 1 ≤ aCnt := by omega
  have hab_sum : aCnt + bCnt = n := by omega
  have hcop_bn : Nat.Coprime bCnt n := coprime_of_mul_modEq_pred hn hb_mod
  have hcop_ab : Nat.Coprime aCnt bCnt := by
    have h1 : Nat.Coprime (aCnt + bCnt) bCnt := by simpa [hab_sum] using hcop_bn.symm
    simpa [Nat.coprime_add_self_right] using h1
  have hcycle_b : ∀ t, 1 ≤ t → t ≤ bCnt →
      u[(t * p) % n]'(by rw [hu_len]; exact Nat.mod_lt _ (by omega)) = b := fun t ht1 htb ↦ by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht1
    rw [Nat.add_comm s 1]
    refine cycle_const_of_rotate_swap hn hu_len hv_len hv_eq_u hmid hcop_pn hb_lt hb_rem
      (t₀ := 1) (k := s) (val := b) ?_ (fun r hr ↦ by omega)
    have h0 := hv_eq_u 0 (by omega)
    simpa [hv_zero] using h0.symm
  have hcycle_a : ∀ t, bCnt < t → t < n →
      u[(t * p) % n]'(by rw [hu_len]; exact Nat.mod_lt _ (by omega)) = a := fun t hbt htn ↦ by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hbt
    rw [show s + bCnt.succ = (bCnt + 1) + s by omega]
    refine cycle_const_of_rotate_swap hn hu_len hv_len hv_eq_u hmid hcop_pn hb_lt hb_rem
      (t₀ := bCnt + 1) (k := s) (val := a) ?_ (fun r hr ↦ by omega)
    have hlast := hv_eq_u (n - 1) (by omega)
    rw [hv_last] at hlast
    have hidx : (n - 1 + p) % n = ((bCnt + 1) * p) % n := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mod, ← hb_rem, Nat.mod_mod, ← Nat.add_mod]
    simpa only [hidx] using hlast.symm
  refine ⟨aCnt, bCnt, ha1, hb1, hcop_ab, ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_⟩
  · simp [hu_len, length_map, length_lowerChristoffel, hab_sum]
  · have hj_n : j < n := by rw [← hu_len]; exact hj₁
    rw [getElem_map, getElem_lowerChristoffel_eq_decide (by omega : j < aCnt + bCnt)]
    simp only [hab_sum]
    set r := (j * bCnt) % n
    have hr_lt : r < n := Nat.mod_lt _ (by omega)
    set t := (n - r) % n
    have htp : (t * p) % n = j := inv_mul_mod_self_of_pred hn hj_n hb_rem
    rw [getElem_congr_idx htp.symm]
    by_cases hr0 : r = 0
    · have ht0 : t = 0 := by simp [t, hr0]
      rw [getElem_congr_idx (by simp [ht0] : (t * p) % n = 0), hu_zero]
      change a = if decide (aCnt ≤ r) then b else a
      rw [decide_eq_false (by omega)]; rfl
    · have ht_eq : t = n - r := Nat.mod_eq_of_lt (by omega)
      by_cases hle : aCnt ≤ r
      · rw [hcycle_b t (by omega) (by omega)]
        change b = if decide (aCnt ≤ r) then b else a
        rw [decide_eq_true hle]; rfl
      · rw [hcycle_a t (by omega) (by omega)]
        change a = if decide (aCnt ≤ r) then b else a
        rw [decide_eq_false hle]; rfl

/-- **Pirillo's theorem** (two-letter lower Christoffel form): for distinct letters `a ≠ b` in an
arbitrary alphabet `α : Type*` and any `m : List α`, the word `a :: m ++ [b]` is a cyclic shift
of `b :: m ++ [a]` if and only if there exist coprime `p, q ≥ 1` such that `a :: m ++ [b]` is
the two-letter image of `lowerChristoffel p q` sending `false ↦ a` and `true ↦ b`. -/
theorem isRotated_swap_ends_iff_lowerChristoffel {α : Type*} {a b : α} (hab : a ≠ b)
    (m : List α) :
    (a :: m ++ [b]).IsRotated (b :: m ++ [a]) ↔
      ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧
        a :: m ++ [b] = (lowerChristoffel p q).map (fun c ↦ if c then b else a) := by
  constructor
  · exact pirillo_forward hab m
  · rintro ⟨p, q, hp, hq, hcop, h⟩
    have hm_eq : m = (centralWord p q).map (fun c ↦ if c then b else a) := by
      rw [lowerChristoffel_eq_false_append_central_append_true hp hq] at h
      simp only [map_cons, map_append, map_nil, Bool.false_eq_true, ↓reduceIte, cons_append,
        cons.injEq, true_and] at h
      exact append_inj_left' h rfl
    rw [h, hm_eq]
    exact isRotated_swap_ends_lowerChristoffel a b hp hq hcop

/-- **Pirillo's theorem** (two-letter central-word form): for distinct letters `a ≠ b` in an
arbitrary alphabet `α : Type*` and any `m : List α`, `a :: m ++ [b]` is a cyclic shift of
`b :: m ++ [a]` if and only if `m` is the two-letter image of `centralWord p q` for some coprime
`p, q ≥ 1`. -/
theorem isRotated_swap_ends_iff_centralWord {α : Type*} {a b : α} (hab : a ≠ b) (m : List α) :
    (a :: m ++ [b]).IsRotated (b :: m ++ [a]) ↔
      ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧
        m = (centralWord p q).map (fun c ↦ if c then b else a) := by
  rw [isRotated_swap_ends_iff_lowerChristoffel hab m]
  refine exists_congr fun p ↦ exists_congr fun q ↦ and_congr_right fun hp ↦
    and_congr_right fun hq ↦ and_congr_right fun _ ↦ ?_
  rw [lowerChristoffel_eq_false_append_central_append_true hp hq]
  simp only [map_cons, map_append, map_nil, Bool.false_eq_true, ↓reduceIte, cons_append,
    cons.injEq, true_and]
  exact ⟨fun h ↦ append_inj_left' h rfl, fun h ↦ by rw [h]⟩

/-- **Pirillo's theorem** (Boolean central-word specialization): `false :: m ++ [true]` is a
cyclic shift of `true :: m ++ [false]` if and only if `m = centralWord p q` for some coprime
`p, q ≥ 1`. -/
theorem false_central_true_isRotated_iff (m : List Bool) :
    (false :: m ++ [true]).IsRotated (true :: m ++ [false]) ↔
      ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧ m = centralWord p q := by
  have hid : (fun c : Bool ↦ if c then true else false) = id := funext fun c ↦ by cases c <;> rfl
  simpa only [hid, map_id] using isRotated_swap_ends_iff_centralWord Bool.false_ne_true m

/-- **Pirillo's theorem** (Boolean lower Christoffel specialization): `false :: m ++ [true]` is a
cyclic shift of `true :: m ++ [false]` if and only if `false :: m ++ [true] = lowerChristoffel p q`
for some coprime `p, q ≥ 1`. -/
theorem false_append_true_isRotated_iff_lowerChristoffel (m : List Bool) :
    (false :: m ++ [true]).IsRotated (true :: m ++ [false]) ↔
      ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧
        false :: m ++ [true] = lowerChristoffel p q := by
  have hid : (fun c : Bool ↦ if c then true else false) = id := funext fun c ↦ by cases c <;> rfl
  simpa only [hid, map_id] using isRotated_swap_ends_iff_lowerChristoffel Bool.false_ne_true m

/-- Uniqueness of parameters `(p, q)` in the two-letter image of `lowerChristoffel p q` when
`a ≠ b`. -/
theorem lowerChristoffel_map_inj {α : Type*} {a b : α} (hab : a ≠ b) {p₁ q₁ p₂ q₂ : ℕ}
    (h : (lowerChristoffel p₁ q₁).map (fun c ↦ if c then b else a) =
      (lowerChristoffel p₂ q₂).map (fun c ↦ if c then b else a)) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  classical
  have hlen := congrArg length h
  simp only [length_map, length_lowerChristoffel] at hlen
  by_cases h0 : p₁ + q₁ = 0
  · omega
  · have hcnt := congrArg (List.countP (fun x : α ↦ decide (x = b))) h
    rw [countP_map_two_letter hab, countP_map_two_letter hab,
      countTrue_lowerChristoffel (by omega), countTrue_lowerChristoffel (by omega)] at hcnt
    omega

/-- Uniqueness of parameters `(p, q)` in the two-letter image of `centralWord p q` when `a ≠ b`
and `1 ≤ p, 1 ≤ q`. -/
theorem centralWord_map_inj {α : Type*} {a b : α} (hab : a ≠ b) {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁) (hp₂ : 1 ≤ p₂) (hq₂ : 1 ≤ q₂)
    (h : (centralWord p₁ q₁).map (fun c ↦ if c then b else a) =
      (centralWord p₂ q₂).map (fun c ↦ if c then b else a)) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  classical
  have hlen := congrArg length h
  simp only [length_map, length_centralWord] at hlen
  have hcnt := congrArg (List.countP (fun x : α ↦ decide (x = b))) h
  rw [countP_map_two_letter hab, countP_map_two_letter hab] at hcnt
  have hsum : ∀ p q, 1 ≤ p → 1 ≤ q → countTrue (centralWord p q) + 1 = q := fun p q hp hq ↦ by
    have heq := congrArg countTrue (lowerChristoffel_eq_false_append_central_append_true hp hq)
    rw [countTrue_lowerChristoffel (by omega), countTrue_append, countTrue_cons, countTrue_cons,
      countTrue_nil] at heq
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq
    omega
  have hq : q₁ = q₂ := by
    have := hsum p₁ q₁ hp₁ hq₁; have := hsum p₂ q₂ hp₂ hq₂; omega
  omega

end PirilloCharacterization

/-! ### Central-word modular-inverse periods -/

section CentralWordPeriods

/-- For coprime `p, q ≥ 1` and `u < p + q` with `u * q ≡ p + q - 1 [MOD p + q]` (equivalently
`u * p ≡ 1 [MOD p + q]`), `centralWord p q ++ [true]` has bounded period `u`. -/
theorem centralWord_append_true_hasBoundedPeriod {p q u : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (hu : u < p + q) (hmod : u * q ≡ p + q - 1 [MOD p + q]) :
    HasBoundedPeriod (centralWord p q ++ [true]) u := by
  set n := p + q
  have hn : 2 ≤ n := by omega
  have hu_pos : 1 ≤ u := by
    by_contra hu0
    have huz : u = 0 := by omega
    rw [huz, Nat.zero_mul] at hmod
    have hrem := mod_eq_of_modEq (by omega : n - 1 < n) hmod
    simp at hrem; omega
  have hlen_c : (centralWord p q).length = n - 2 := by simp [length_centralWord, n]
  have hlen_rhs : (centralWord p q ++ [true]).length = n - 1 := by simp [hlen_c]; omega
  have hrot := rotate_lowerChristoffel_of_mul_modEq_pred hp hq hcop hmod
  have hcw : lowerChristoffel p q = false :: (centralWord p q ++ [true]) := by
    rw [lowerChristoffel_eq_false_append_central_append_true hp hq, cons_append]
  refine hasBoundedPeriod_iff_getElem.mpr ⟨hu_pos, by omega, fun i hi ↦ ?_⟩
  have hi_n : i + u < n - 1 := by omega
  have hcw_r : (centralWord p q ++ [true])[i + u]'hi =
      (lowerChristoffel p q)[i + 1 + u]'(by rw [length_lowerChristoffel]; omega) := by
    have he := getElem_eq_of_eq hcw (i := i + 1 + u)
      (by rw [length_lowerChristoffel]; omega) (by simp [hlen_c]; omega)
    have hidx : (false :: (centralWord p q ++ [true]))[i + 1 + u]'(by simp [hlen_c]; omega) =
        (centralWord p q ++ [true])[i + u]'hi :=
      (getElem_congr_idx (by omega : i + 1 + u = (i + u) + 1)).trans (getElem_cons_succ _ _ _ _)
    exact (he.trans hidx).symm
  have hrot_i : (true :: centralWord p q ++ [false])[i + 1]'(by simp [hlen_c]; omega) =
      (lowerChristoffel p q)[i + 1 + u]'(by rw [length_lowerChristoffel]; omega) := by
    have h := getElem_rotate_eq hrot (length_lowerChristoffel p q)
      (by simp [hlen_c]; omega) (by omega : i + 1 < n) (by omega)
    exact h.trans (getElem_congr_idx (Nat.mod_eq_of_lt (by omega : i + 1 + u < n)))
  have hi_c : i < (centralWord p q).length := by omega
  have hrhs : (true :: centralWord p q ++ [false])[i + 1]'(by simp [hlen_c]; omega) =
      (centralWord p q)[i]'hi_c :=
    (getElem_cons_append_mid true false (centralWord p q) (by omega) (by omega)).trans
      (getElem_congr_idx (by omega))
  have hlhs : (centralWord p q ++ [true])[i]'(by omega) = (centralWord p q)[i]'hi_c :=
    getElem_append_left hi_c
  rw [hcw_r, ← hrot_i, hrhs, hlhs]

/-- For coprime `p, q ≥ 1` and `v < p + q` with `v * q ≡ 1 [MOD p + q]`,
`false :: centralWord p q` has bounded period `v`. -/
theorem false_cons_centralWord_hasBoundedPeriod {p q v : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (hv : v < p + q) (hmod : v * q ≡ 1 [MOD p + q]) :
    HasBoundedPeriod (false :: centralWord p q) v := by
  set n := p + q
  have hn : 2 ≤ n := by omega
  have hv_pos : 1 ≤ v := by
    by_contra hv0
    have hvz : v = 0 := by omega
    rw [hvz, Nat.zero_mul] at hmod
    have hrem := mod_eq_of_modEq (by omega : 1 < n) hmod
    simp at hrem
  set u := n - v
  have hu_mod : u * q ≡ n - 1 [MOD n] := by
    have hv_z : ((v : ℤ) * (q : ℤ)) % (n : ℤ) = 1 := by
      rw [← Int.natCast_mul]
      exact_mod_cast mod_eq_of_modEq (by omega : 1 < n) hmod
    have hu_z := int_sub_mul_mod_eq_pred hn hv.le hv_z
    have hpred : ((n - 1 : ℕ) : ℤ) % (n : ℤ) = (n - 1 : ℤ) := by
      push_cast [show 1 ≤ n by omega]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [← hpred] at hu_z
    exact Nat.ModEq.symm (by exact_mod_cast hu_z.symm)
  have hrot := rotate_lowerChristoffel_of_mul_modEq_pred hp hq hcop hu_mod
  have hcw : lowerChristoffel p q = (false :: centralWord p q) ++ [true] :=
    lowerChristoffel_eq_false_append_central_append_true hp hq
  have hlen_c : (centralWord p q).length = n - 2 := by simp [length_centralWord, n]
  have hlen_lhs : (false :: centralWord p q).length = n - 1 := by simp [hlen_c]; omega
  refine hasBoundedPeriod_iff_getElem.mpr ⟨hv_pos, by omega, fun i hi ↦ ?_⟩
  have hi_n : i + v < n - 1 := by omega
  have hget_l : (false :: centralWord p q)[i]'(by omega) =
      (lowerChristoffel p q)[i]'(by rw [length_lowerChristoffel]; omega) := by
    have he := getElem_eq_of_eq hcw (i := i)
      (by rw [length_lowerChristoffel]; omega) (by simp [hlen_c]; omega)
    exact (he.trans (getElem_append_left (by rw [hlen_lhs]; omega))).symm
  have hiv_c : i + v - 1 < (centralWord p q).length := by omega
  have hget_r : (false :: centralWord p q)[i + v]'hi =
      (centralWord p q)[i + v - 1]'hiv_c :=
    (getElem_congr_idx (by omega : i + v = (i + v - 1) + 1)).trans (getElem_cons_succ _ _ _ _)
  have hrot_iv : (true :: centralWord p q ++ [false])[i + v]'(by simp [hlen_c]; omega) =
      (lowerChristoffel p q)[i]'(by rw [length_lowerChristoffel]; omega) := by
    have h := getElem_rotate_eq hrot (length_lowerChristoffel p q)
      (by simp [hlen_c]; omega) (by omega : i + v < n) (by omega)
    exact h.trans (getElem_congr_idx
      (by rw [show i + v + u = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
  have hrhs : (true :: centralWord p q ++ [false])[i + v]'(by simp [hlen_c]; omega) =
      (centralWord p q)[i + v - 1]'hiv_c :=
    getElem_cons_append_mid true false (centralWord p q) (by omega) (by omega)
  rw [hget_l, hget_r, ← hrot_iv, hrhs]

/-- Left modular-inverse period of the central word: if `u < p + q` satisfies
`u * q ≡ p + q - 1 [MOD p + q]` (equivalently `u * p ≡ 1 [MOD p + q]`), then `centralWord p q`
has period `u`. -/
theorem centralWord_hasPeriod_inv_left {p q u : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (hu : u < p + q) (hmod : u * q ≡ p + q - 1 [MOD p + q]) :
    (centralWord p q).HasPeriod u :=
  (centralWord_append_true_hasBoundedPeriod hp hq hcop hu hmod).hasPeriod.infix
    (prefix_append (centralWord p q) [true]).isInfix

/-- Right modular-inverse period of the central word: if `v < p + q` satisfies
`v * q ≡ 1 [MOD p + q]`, then `centralWord p q` has period `v`. -/
theorem centralWord_hasPeriod_inv_right {p q v : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (hv : v < p + q) (hmod : v * q ≡ 1 [MOD p + q]) :
    (centralWord p q).HasPeriod v :=
  (false_cons_centralWord_hasBoundedPeriod hp hq hcop hv hmod).hasPeriod.infix
    (suffix_cons false (centralWord p q)).isInfix

/-- Bounded left modular-inverse period of `centralWord p q` when `2 ≤ q`. -/
theorem centralWord_hasBoundedPeriod_inv_left {p q u : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (hu : u < p + q) (hmod : u * q ≡ p + q - 1 [MOD p + q]) :
    HasBoundedPeriod (centralWord p q) u := by
  have h1 := centralWord_append_true_hasBoundedPeriod hp (by omega) hcop hu hmod
  have hu_ne : u ≠ p + q - 1 := by
    intro heq; subst heq
    have hadd := hmod.add_right q
    have h0 : (p + q - 1) * q + q = (p + q) * q := by
      rw [← Nat.add_one_mul, show p + q - 1 + 1 = p + q by omega]
    have h1' : p + q - 1 + q = (p + q) + (q - 1) := by omega
    rw [h0, h1'] at hadd
    have hzero : 0 ≡ q - 1 [MOD p + q] :=
      (Nat.modEq_zero_iff_dvd.mpr ⟨q, rfl⟩).symm.trans
        (hadd.trans (by simp [Nat.ModEq, Nat.add_mod_left]))
    have hrem := mod_eq_of_modEq (by omega : q - 1 < p + q) hzero
    simp at hrem; omega
  exact h1.infix (prefix_append (centralWord p q) [true]).isInfix
    (by simp only [length_centralWord]; omega)

/-- Bounded right modular-inverse period of `centralWord p q` when `2 ≤ p`. -/
theorem centralWord_hasBoundedPeriod_inv_right {p q v : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (hv : v < p + q) (hmod : v * q ≡ 1 [MOD p + q]) :
    HasBoundedPeriod (centralWord p q) v := by
  have h1 := false_cons_centralWord_hasBoundedPeriod (by omega) hq hcop hv hmod
  have hv_ne : v ≠ p + q - 1 := by
    intro heq; subst heq
    have hadd := hmod.add_right q
    have h0 : (p + q - 1) * q + q = (p + q) * q := by
      rw [← Nat.add_one_mul, show p + q - 1 + 1 = p + q by omega]
    rw [h0] at hadd
    have hzero : 0 ≡ 1 + q [MOD p + q] :=
      (Nat.modEq_zero_iff_dvd.mpr ⟨q, rfl⟩).symm.trans hadd
    have hrem := mod_eq_of_modEq (by omega : 1 + q < p + q) hzero
    simp at hrem; omega
  exact h1.infix (suffix_cons false (centralWord p q)).isInfix
    (by simp only [length_centralWord]; omega)

/-- Combined existential modular-inverse period theorem for `centralWord p q`,
`false :: centralWord p q`, and `centralWord p q ++ [true]`. -/
theorem centralWord_exists_inv_periods {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    ∃ u v : ℕ, 1 ≤ u ∧ u < p + q ∧ 1 ≤ v ∧ v < p + q ∧ u + v = p + q ∧
      Nat.Coprime u v ∧ u * q ≡ p + q - 1 [MOD p + q] ∧ v * q ≡ 1 [MOD p + q] ∧
      (centralWord p q).HasPeriod u ∧ (centralWord p q).HasPeriod v ∧
      HasBoundedPeriod (false :: centralWord p q) v ∧
      HasBoundedPeriod (centralWord p q ++ [true]) u := by
  rcases exists_mod_inverses_coprime_add hp hq hcop with
    ⟨u, v, hu1, hu, hv1, hv, huv, hcop_uv, hu_mod, hv_mod⟩
  exact ⟨u, v, hu1, hu, hv1, hv, huv, hcop_uv, hu_mod, hv_mod,
    centralWord_hasPeriod_inv_left hp hq hcop hu hu_mod,
    centralWord_hasPeriod_inv_right hp hq hcop hv hv_mod,
    false_cons_centralWord_hasBoundedPeriod hp hq hcop hv hv_mod,
    centralWord_append_true_hasBoundedPeriod hp hq hcop hu hu_mod⟩

end CentralWordPeriods

/-! ### Geometric lattice-path equivalence -/

section LatticePath

/-- The lattice point `(x, y) ∈ ℕ × ℕ` reached after `k` steps of a binary word `w : List Bool`,
interpreting `false` as a horizontal unit step `(1, 0)` and `true` as a vertical unit step
`(0, 1)`. -/
def latticePoint (w : List Bool) (k : ℕ) : ℕ × ℕ :=
  ((w.take k).count false, (w.take k).count true)

/-- Unfolding equation for `latticePoint`. -/
lemma latticePoint_def (w : List Bool) (k : ℕ) :
    latticePoint w k = ((w.take k).count false, (w.take k).count true) := by
  unfold latticePoint; rfl

/-- At step `0`, every binary word's lattice path starts at `(0, 0)`. -/
@[simp, grind =] lemma latticePoint_zero (w : List Bool) : latticePoint w 0 = (0, 0) := by
  unfold latticePoint; simp

/-- First coordinate of `latticePoint w k` (`false`-step count in `w.take k`). -/
@[simp, grind =] lemma latticePoint_fst (w : List Bool) (k : ℕ) :
    (latticePoint w k).1 = (w.take k).count false := by unfold latticePoint; rfl

/-- Second coordinate of `latticePoint w k` (`true`-step count in `w.take k`). -/
@[simp, grind =] lemma latticePoint_snd (w : List Bool) (k : ℕ) :
    (latticePoint w k).2 = (w.take k).count true := by unfold latticePoint; rfl

/-- The sum of the coordinates of `latticePoint w k` equals `k` whenever `k ≤ w.length`. -/
lemma latticePoint_sum (w : List Bool) {k : ℕ} (hk : k ≤ w.length) :
    (latticePoint w k).1 + (latticePoint w k).2 = k := by
  simp only [latticePoint_fst, latticePoint_snd, count_false_add_count_true, length_take]
  exact Nat.min_eq_left hk

/-- One-step transition of `latticePoint`: `false` increments the first coordinate and `true`
increments the second coordinate. -/
lemma latticePoint_succ (w : List Bool) {k : ℕ} (hk : k < w.length) :
    latticePoint w (k + 1) =
      if w[k] then ((latticePoint w k).1, (latticePoint w k).2 + 1)
      else ((latticePoint w k).1 + 1, (latticePoint w k).2) := by
  rw [latticePoint_def, take_succ_eq_append_getElem hk, count_append, count_append]
  cases w[k] <;> simp [latticePoint_def]

/-- At `k = w.length`, `latticePoint w w.length = (w.count false, w.count true)`. -/
lemma latticePoint_length (w : List Bool) :
    latticePoint w w.length = (w.count false, w.count true) := by
  simp [latticePoint_def]

private lemma countTrue_take_lowerChristoffel_aux {p q m : ℕ} (hm : m ≤ p + q) :
    countTrue ((lowerChristoffel p q).take m) = (m * q) / (p + q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < p + q := by omega
    have hlen : m < (lowerChristoffel p q).length := by
      simpa [length_lowerChristoffel] using hm'
    rw [take_succ_eq_append_getElem hlen, countTrue_append, ih hm'.le, countTrue_cons,
      countTrue_nil, Nat.zero_add, getElem_lowerChristoffel p q hm']
    have hpos : 0 < p + q := by omega
    have hmono : (m * q) / (p + q) ≤ ((m + 1) * q) / (p + q) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right q (Nat.le_succ m))
    have hstep : ((m + 1) * q) / (p + q) ≤ (m * q) / (p + q) + 1 := by
      have hmul : (m + 1) * q ≤ m * q + (p + q) := by
        have : q ≤ p + q := Nat.le_add_left q p; nlinarith
      exact (Nat.div_le_div_right hmul).trans_eq (Nat.add_div_right (m * q) hpos)
    by_cases hgt : ((m + 1) * q) / (p + q) > (m * q) / (p + q) <;>
      simp only [decide_eq_true_eq, hgt, ↓reduceIte] <;> omega

/-- Explicit coordinates of the `k`-th lattice vertex along `lowerChristoffel p q`:
`latticePoint (lowerChristoffel p q) k = (k - (k * q) / (p + q), (k * q) / (p + q))`. -/
theorem latticePoint_lowerChristoffel (p q : ℕ) {k : ℕ} (hk : k ≤ p + q) :
    latticePoint (lowerChristoffel p q) k = (k - (k * q) / (p + q), (k * q) / (p + q)) := by
  have hy : (latticePoint (lowerChristoffel p q) k).2 = (k * q) / (p + q) := by
    rw [latticePoint_snd, ← countTrue_def]; exact countTrue_take_lowerChristoffel_aux hk
  have hsum := latticePoint_sum (lowerChristoffel p q) (by simpa [length_lowerChristoffel] using hk)
  ext
  · simp only [hy] at hsum; omega
  · exact hy

/-- Endpoint of the lattice path of `lowerChristoffel p q` when `0 < p + q`: `(p, q)`. -/
theorem latticePoint_lowerChristoffel_end (p q : ℕ) (hpos : 0 < p + q) :
    latticePoint (lowerChristoffel p q) (p + q) = (p, q) := by
  rw [latticePoint_lowerChristoffel p q le_rfl, Nat.mul_div_cancel_left q hpos]
  ext <;> simp

/-- Exact algebraic discrepancy along `lowerChristoffel p q`: at step `k ≤ p + q`,
`p * y ≤ q * x` and `q * x - p * y = (k * q) % (p + q)`. -/
theorem latticePoint_lowerChristoffel_discrepancy (p q : ℕ) {k : ℕ} (hk : k ≤ p + q) :
    p * (latticePoint (lowerChristoffel p q) k).2 ≤
        q * (latticePoint (lowerChristoffel p q) k).1 ∧
      q * (latticePoint (lowerChristoffel p q) k).1 -
          p * (latticePoint (lowerChristoffel p q) k).2 = (k * q) % (p + q) := by
  rw [latticePoint_lowerChristoffel p q hk]; dsimp only
  set y := (k * q) / (p + q)
  have hdiv : (p + q) * y + (k * q) % (p + q) = k * q := Nat.div_add_mod _ _
  have hdiv' : p * y + q * y + (k * q) % (p + q) = k * q := by linarith
  have hxy : q * (k - y) = k * q - q * y := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm q k]
  rw [hxy]
  exact ⟨by omega, by omega⟩

/-- Strip invariant along `lowerChristoffel p q`: when `0 < p + q`, every vertex `(x, y)` along
`lowerChristoffel p q` lies on or below the segment `(0, 0)--(p, q)` and satisfies
`0 ≤ q * x - p * y < p + q`. -/
theorem latticePoint_lowerChristoffel_strip {p q : ℕ} (hpos : 0 < p + q) {k : ℕ}
    (hk : k ≤ p + q) :
    p * (latticePoint (lowerChristoffel p q) k).2 ≤
        q * (latticePoint (lowerChristoffel p q) k).1 ∧
      q * (latticePoint (lowerChristoffel p q) k).1 -
          p * (latticePoint (lowerChristoffel p q) k).2 < p + q := by
  rcases latticePoint_lowerChristoffel_discrepancy p q hk with ⟨hle, heq⟩
  exact ⟨hle, heq ▸ Nat.mod_lt _ hpos⟩

/-- Strict interior inequality: when `Nat.Coprime p q`, every interior vertex `0 < k < p + q` of
`lowerChristoffel p q` lies strictly below the segment `(0, 0)--(p, q)`. -/
theorem latticePoint_lowerChristoffel_strict_of_coprime {p q : ℕ} (hcop : Nat.Coprime p q)
    {k : ℕ} (hk0 : 0 < k) (hk : k < p + q) :
    p * (latticePoint (lowerChristoffel p q) k).2 <
      q * (latticePoint (lowerChristoffel p q) k).1 := by
  rcases latticePoint_lowerChristoffel_discrepancy p q hk.le with ⟨hle, heq⟩
  have hndvd := not_dvd_mul_of_coprime_add hcop hk0 hk
  have hmod_pos : 0 < (k * q) % (p + q) :=
    Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  omega

/-- For `1 ≤ p` and every abscissa `a ≤ p`, the lattice point `(a, (q * a) / p)` lies on the
path of `lowerChristoffel p q` (at step `k = a + (q * a) / p`) and satisfies
`0 ≤ q * a - p * ((q * a) / p) < p`. -/
theorem exists_latticePoint_lowerChristoffel_fst {p q a : ℕ} (hp : 1 ≤ p) (ha : a ≤ p) :
    ∃ k ≤ p + q, latticePoint (lowerChristoffel p q) k = (a, (q * a) / p) ∧
      p * ((q * a) / p) ≤ q * a ∧ q * a - p * ((q * a) / p) < p := by
  set y := (q * a) / p
  have hy_le : y ≤ q := by
    calc y ≤ (q * p) / p := Nat.div_le_div_right (Nat.mul_le_mul_left q ha)
      _ = q := Nat.mul_div_cancel q hp
  set k := a + y
  have hk_le : k ≤ p + q := by omega
  have hdiv : p * y + (q * a) % p = q * a := Nat.div_add_mod _ _
  have hmod_lt : (q * a) % p < p := Nat.mod_lt _ hp
  have hpy_le : p * y ≤ q * a := by omega
  have hpy_gt : q * a < p * y + p := by omega
  have hk_div : (k * q) / (p + q) = y := by
    have hlo : y * (p + q) ≤ k * q := by dsimp [k]; nlinarith
    have hhi : k * q < (y + 1) * (p + q) := by dsimp [k]; nlinarith
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hhi))
      ((Nat.le_div_iff_mul_le (by omega)).mpr hlo)
  refine ⟨k, hk_le, ?_, hpy_le, by omega⟩
  rw [latticePoint_lowerChristoffel p q hk_le, hk_div]
  ext <;> simp [k]

/-- Every vertex `(x, y)` along `lowerChristoffel p q` occurring either at the endpoint `k = p + q`
or immediately before a horizontal step `(lowerChristoffel p q)[k] = false` satisfies
`0 ≤ q * x - p * y < p`. -/
theorem latticePoint_lowerChristoffel_lt_of_false {p q : ℕ} (hp : 1 ≤ p) {k : ℕ}
    (hk : k ≤ p + q)
    (hstep : ∀ h : k < p + q,
      (lowerChristoffel p q)[k]'(by simpa [length_lowerChristoffel] using h) = false) :
    p * (latticePoint (lowerChristoffel p q) k).2 ≤
        q * (latticePoint (lowerChristoffel p q) k).1 ∧
      q * (latticePoint (lowerChristoffel p q) k).1 -
          p * (latticePoint (lowerChristoffel p q) k).2 < p := by
  rcases latticePoint_lowerChristoffel_discrepancy p q hk with ⟨hle, heq⟩
  refine ⟨hle, ?_⟩
  rw [heq]
  by_cases hlt : k < p + q
  · have hf := hstep hlt
    rw [getElem_lowerChristoffel_eq_decide hlt, decide_eq_false_iff_not, not_le] at hf
    exact hf
  · have hkeq : k = p + q := by omega
    subst hkeq; rw [Nat.mul_mod_right]; exact hp

/-- No lattice point `(a, b) ∈ ℕ × ℕ` with `a ≤ p` lies strictly above the path of
`lowerChristoffel p q` and on or below the segment `(0, 0)--(p, q)`. -/
theorem latticePoint_lowerChristoffel_no_lattice_between {p q : ℕ} (hp : 1 ≤ p)
    {a b : ℕ} (ha : a ≤ p) (hunder : p * b ≤ q * a) :
    ∃ k ≤ p + q, (latticePoint (lowerChristoffel p q) k).1 = a ∧
      b ≤ (latticePoint (lowerChristoffel p q) k).2 := by
  rcases exists_latticePoint_lowerChristoffel_fst (q := q) hp ha with ⟨k, hk, hpt, _, _⟩
  refine ⟨k, hk, by simp [hpt], ?_⟩
  rw [hpt]
  exact (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hunder)

private lemma strip_step_inv {p q k x y : ℕ} (hpos : 0 < p + q) (b : Bool)
    (ihy : y = (k * q) / (p + q)) (ihd : q * x - p * y = (k * q) % (p + q))
    (ihle : p * y ≤ q * x)
    (hle1 : p * (y + if b then 1 else 0) ≤ q * (x + if b then 0 else 1))
    (hlt1 : q * (x + if b then 0 else 1) - p * (y + if b then 1 else 0) < p + q) :
    b = decide (p ≤ (k * q) % (p + q)) ∧
      y + (if b then 1 else 0) = ((k + 1) * q) / (p + q) ∧
      q * (x + if b then 0 else 1) - p * (y + if b then 1 else 0) = ((k + 1) * q) % (p + q) := by
  have hdiv : (p + q) * ((k * q) / (p + q)) + (k * q) % (p + q) = k * q := Nat.div_add_mod _ _
  have hrem_lt : (k * q) % (p + q) < p + q := Nat.mod_lt _ hpos
  have hq_le : q ≤ p + q := Nat.le_add_left q p
  have hb : b = decide (p ≤ (k * q) % (p + q)) := by
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hle1 hlt1
      have hlt_p : q * x - p * y < p := by rw [Nat.mul_add, Nat.mul_one] at hlt1; omega
      rw [ihd] at hlt_p; exact (decide_eq_false (by omega)).symm
    | true =>
      simp only [↓reduceIte, Nat.add_zero] at hle1 hlt1
      have hge_p : p ≤ q * x - p * y := by rw [Nat.mul_add, Nat.mul_one] at hle1; omega
      rw [ihd] at hge_p; exact (decide_eq_true hge_p).symm
  have h1 : (k + 1) * q = (p + q) * ((k * q) / (p + q)) + ((k * q) % (p + q) + q) := by linarith
  have hdiv_next : ((k + 1) * q) / (p + q) =
      (k * q) / (p + q) + if p ≤ (k * q) % (p + q) then 1 else 0 := by
    rw [h1, Nat.mul_add_div hpos]
    split_ifs with hge
    · rw [show ((k * q) % (p + q) + q) / (p + q) = 1 by rw [Nat.div_eq_iff (by omega)]; omega]
    · have hq0 : ((k * q) % (p + q) + q) / (p + q) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hq0, Nat.add_zero]
  have hmod_next : ((k + 1) * q) % (p + q) =
      if p ≤ (k * q) % (p + q) then (k * q) % (p + q) - p else (k * q) % (p + q) + q := by
    rw [h1, Nat.mul_add_mod]
    split_ifs with hge
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hb, ?_, ?_⟩
  · rw [hb, ihy, hdiv_next]; by_cases hge : p ≤ (k * q) % (p + q) <;> simp [hge]
  · rw [hb, hmod_next]
    by_cases hge : p ≤ (k * q) % (p + q)
    · simp only [decide_eq_true_eq, hge, ↓reduceIte, Nat.add_zero] at hle1 ⊢
      simp only [Nat.mul_add, Nat.mul_one] at hle1 ⊢; omega
    · simp only [decide_eq_true_eq, hge, ↓reduceIte, Nat.add_zero] at hle1 ⊢
      simp only [Nat.mul_add, Nat.mul_one] at hle1 ⊢; omega

/-- **Strip characterization of `lowerChristoffel p q`**: when `0 < p + q`, a binary word `w`
equals `lowerChristoffel p q` if and only if `w.length = p + q` and every vertex `(x, y)` along
`w` satisfies `p * y ≤ q * x` and `q * x - p * y < p + q`. -/
theorem eq_lowerChristoffel_iff_latticePath_strip {p q : ℕ} (hpos : 0 < p + q) (w : List Bool) :
    w = lowerChristoffel p q ↔
      w.length = p + q ∧
        ∀ k ≤ w.length,
          p * (latticePoint w k).2 ≤ q * (latticePoint w k).1 ∧
            q * (latticePoint w k).1 - p * (latticePoint w k).2 < p + q := by
  constructor
  · rintro rfl
    exact ⟨length_lowerChristoffel p q, fun k hk ↦
      latticePoint_lowerChristoffel_strip hpos (by simpa [length_lowerChristoffel] using hk)⟩
  · rintro ⟨hlen, hstrip⟩
    have hstep : ∀ k (hk' : k < w.length)
        (ihy : (latticePoint w k).2 = (k * q) / (p + q))
        (ihd : q * (latticePoint w k).1 - p * (latticePoint w k).2 = (k * q) % (p + q))
        (ihle : p * (latticePoint w k).2 ≤ q * (latticePoint w k).1),
        w[k] = decide (p ≤ (k * q) % (p + q)) ∧
          (latticePoint w (k + 1)).2 = ((k + 1) * q) / (p + q) ∧
          q * (latticePoint w (k + 1)).1 - p * (latticePoint w (k + 1)).2 =
            ((k + 1) * q) % (p + q) ∧
          p * (latticePoint w (k + 1)).2 ≤ q * (latticePoint w (k + 1)).1 := by
      intro k hk' ihy ihd ihle
      rcases hstrip (k + 1) (by omega) with ⟨hle1, hlt1⟩
      have hsucc := latticePoint_succ w hk'
      have hx1 : (latticePoint w (k + 1)).1 = (latticePoint w k).1 + if w[k] then 0 else 1 := by
        rw [hsucc]; cases w[k] <;> simp
      have hy1 : (latticePoint w (k + 1)).2 = (latticePoint w k).2 + if w[k] then 1 else 0 := by
        rw [hsucc]; cases w[k] <;> simp
      rw [hx1, hy1] at hle1 hlt1
      rcases strip_step_inv hpos w[k] ihy ihd ihle hle1 hlt1 with ⟨hb, hny, hnd⟩
      exact ⟨hb, hy1.trans hny, by rw [hx1, hy1]; exact hnd, by rw [hx1, hy1]; exact hle1⟩
    have hinv : ∀ k ≤ p + q,
        (latticePoint w k).2 = (k * q) / (p + q) ∧
          q * (latticePoint w k).1 - p * (latticePoint w k).2 = (k * q) % (p + q) ∧
          p * (latticePoint w k).2 ≤ q * (latticePoint w k).1 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rcases ih (by omega) with ⟨ihy, ihd, ihle⟩
        exact (hstep k (by omega) ihy ihd ihle).2
    refine ext_getElem (by rw [hlen, length_lowerChristoffel]) fun k hk₁ hk₂ ↦ ?_
    have hk_n : k < p + q := by omega
    rw [getElem_lowerChristoffel_eq_decide hk_n]
    rcases hinv k hk_n.le with ⟨ihy, ihd, ihle⟩
    exact (hstep k hk₁ ihy ihd ihle).1

/-- **Geometric lattice-path uniqueness theorem**: for `p, q ≥ 1`, a binary word `w` equals
`lowerChristoffel p q` if and only if `w` has `p` `false`s, `q` `true`s, stays on or below the
segment `(0, 0)--(p, q)`, and has no lattice point `(a, b)` with `a ≤ p` strictly above the path
and on or below the segment. -/
theorem eq_lowerChristoffel_iff_latticePath_between {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (w : List Bool) :
    w = lowerChristoffel p q ↔
      w.count false = p ∧ w.count true = q ∧
        (∀ k ≤ w.length, p * (latticePoint w k).2 ≤ q * (latticePoint w k).1) ∧
        ¬ ∃ a b : ℕ, a ≤ p ∧ p * b ≤ q * a ∧
          ∀ k ≤ w.length, (latticePoint w k).1 = a → (latticePoint w k).2 < b := by
  constructor
  · rintro rfl
    have hpos : 0 < p + q := by omega
    have hcnt_t : (lowerChristoffel p q).count true = q := by
      rw [← countTrue_def]; exact countTrue_lowerChristoffel hpos
    have hcnt_f : (lowerChristoffel p q).count false = p := by
      have hsum := count_false_add_count_true (lowerChristoffel p q)
      rw [length_lowerChristoffel, hcnt_t] at hsum; omega
    refine ⟨hcnt_f, hcnt_t, fun k hk ↦ (latticePoint_lowerChristoffel_strip hpos
        (by simpa [length_lowerChristoffel] using hk)).1, ?_⟩
    rintro ⟨a, b, ha, hunder, hstrict⟩
    rcases latticePoint_lowerChristoffel_no_lattice_between hp ha hunder with ⟨k, hk, hfst, hsnd⟩
    have hlt := hstrict k (by simpa [length_lowerChristoffel] using hk) hfst
    omega
  · rintro ⟨hf, ht, hunder, hnobet⟩
    have hlen : w.length = p + q := by
      have hsum := count_false_add_count_true w; omega
    refine (eq_lowerChristoffel_iff_latticePath_strip (by omega : 0 < p + q) w).mpr ⟨hlen, ?_⟩
    intro k hk
    refine ⟨hunder k hk, ?_⟩
    by_contra hge
    have hbig : p + q ≤ q * (latticePoint w k).1 - p * (latticePoint w k).2 := by omega
    have hx_le : (latticePoint w k).1 ≤ p := by
      simpa [latticePoint_fst, hf] using (take_sublist k w).count_le false
    have hx_pos : 1 ≤ (latticePoint w k).1 := by
      by_contra hx0
      have hxz : (latticePoint w k).1 = 0 := by omega
      rw [hxz, Nat.mul_zero, Nat.zero_sub] at hbig; omega
    set a := (latticePoint w k).1 - 1
    set b := (latticePoint w k).2 + 1
    have hpb : p * b ≤ q * a := by
      have hle := hunder k hk
      rw [show p * b = p * (latticePoint w k).2 + p by dsimp [b]; ring,
        show q * a = q * (latticePoint w k).1 - q by
          dsimp [a]; rw [Nat.mul_sub_left_distrib, Nat.mul_one]]
      omega
    apply hnobet
    refine ⟨a, b, by omega, hpb, fun j hj hja ↦ ?_⟩
    have hjk : j < k := by
      by_contra hge_j
      have hmono : (latticePoint w k).1 ≤ (latticePoint w j).1 :=
        count_take_le_of_le w false (by omega)
      omega
    have hmono_y : (latticePoint w j).2 ≤ (latticePoint w k).2 :=
      count_take_le_of_le w true hjk.le
    omega

/-- Coprime strict version of `eq_lowerChristoffel_iff_latticePath_between`: when `Nat.Coprime p q`,
replacing `p * b ≤ q * a` with strict `p * b < q * a` gives the same characterization. -/
theorem eq_lowerChristoffel_iff_latticePath_between_lt {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (w : List Bool) :
    w = lowerChristoffel p q ↔
      w.count false = p ∧ w.count true = q ∧
        (∀ k ≤ w.length, p * (latticePoint w k).2 ≤ q * (latticePoint w k).1) ∧
        ¬ ∃ a b : ℕ, a ≤ p ∧ p * b < q * a ∧
          ∀ k ≤ w.length, (latticePoint w k).1 = a → (latticePoint w k).2 < b := by
  rw [eq_lowerChristoffel_iff_latticePath_between hp hq w]
  refine and_congr_right fun hf ↦ and_congr_right fun ht ↦ and_congr_right fun _ ↦ ?_
  constructor
  · exact fun h ⟨a, b, ha, hlt, hfor⟩ ↦ h ⟨a, b, ha, hlt.le, hfor⟩
  · rintro h ⟨a, b, ha, hle, hfor⟩
    apply h
    refine ⟨a, b, ha, lt_of_le_of_ne hle fun heq ↦ ?_, hfor⟩
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by nlinarith
      subst hb0; have := hfor 0 (Nat.zero_le _) (by simp); omega
    · by_cases hap : a = p
      · subst hap
        have hbq : b = q := by nlinarith
        subst hbq
        have hlast := hfor w.length le_rfl (by simp [latticePoint_length, hf])
        rw [latticePoint_length, ht] at hlast; omega
      · have hdvd_a : p ∣ a := hcop.dvd_of_dvd_mul_left ⟨b, heq.symm⟩
        exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hdvd_a) (by omega)

end LatticePath

/-! ### Reversal conjugacy of lower and upper Christoffel words -/

section ReversalConjugacy

private lemma getElem_flatten_replicate {α : Type*} (g : ℕ) (w : List α) {i : ℕ}
    (hi : i < g * w.length) :
    ((replicate g w).flatten)[i]'(by
      simpa [length_flatten, map_replicate, sum_replicate] using hi) =
      w[i % w.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi)) := by
  induction g generalizing i with
  | zero => simp at hi
  | succ g ih =>
    have hw_pos : 0 < w.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi
    simp only [replicate_succ, flatten_cons]
    by_cases hiw : i < w.length
    · rw [getElem_append_left hiw]
      exact getElem_congr_idx (Nat.mod_eq_of_lt hiw).symm
    · rw [getElem_append_right (by omega), ih (by rw [Nat.succ_mul] at hi; omega)]
      exact getElem_congr_idx (by rw [← Nat.mod_eq_sub_mod (by omega)])

private lemma lowerChristoffel_mul_eq_flatten_replicate {g p q : ℕ} (hg : 1 ≤ g) :
    lowerChristoffel (g * p) (g * q) = (replicate g (lowerChristoffel p q)).flatten := by
  have hlen1 : (lowerChristoffel (g * p) (g * q)).length = g * (p + q) := by
    rw [length_lowerChristoffel, ← Nat.mul_add]
  have hlen2 : ((replicate g (lowerChristoffel p q)).flatten).length = g * (p + q) := by
    simp [length_flatten, map_replicate, sum_replicate, length_lowerChristoffel]
  refine ext_getElem (hlen1.trans hlen2.symm) fun i hi₁ hi₂ ↦ ?_
  have hi_g : i < g * (p + q) := by omega
  have hpq_pos : 0 < p + q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi_g
  rw [getElem_flatten_replicate g (lowerChristoffel p q)
    (by simpa [length_lowerChristoffel] using hi_g)]
  have hi_mod : i % (p + q) < p + q := Nat.mod_lt _ hpq_pos
  rw [getElem_lowerChristoffel (g * p) (g * q) (by rw [← Nat.mul_add]; exact hi_g),
    getElem_lowerChristoffel p q (by simpa [length_lowerChristoffel] using hi_mod)]
  simp only [length_lowerChristoffel]
  rw [← Nat.mul_add g p q, show (i + 1) * (g * q) = g * ((i + 1) * q) by ring,
    show i * (g * q) = g * (i * q) by ring, Nat.mul_div_mul_left _ _ hg,
    Nat.mul_div_mul_left _ _ hg]
  set m := i / (p + q)
  set r := i % (p + q)
  have hdiv : (p + q) * m + r = i := Nat.div_add_mod i (p + q)
  have h1 : (i + 1) * q = (p + q) * (m * q) + (r + 1) * q := by rw [← hdiv]; ring
  have h2 : i * q = (p + q) * (m * q) + r * q := by rw [← hdiv]; ring
  rw [h1, h2, Nat.mul_add_div hpq_pos, Nat.mul_add_div hpq_pos]
  congr 1; exact propext (by omega)

private lemma flatten_replicate_append {α : Type*} (g : ℕ) (w : List α) :
    (replicate g w).flatten ++ w = w ++ (replicate g w).flatten := by
  induction g with | zero => simp | succ g ih => simp [replicate_succ, flatten_cons, ih]

private lemma flatten_replicate_reverse {α : Type*} (g : ℕ) (w : List α) :
    ((replicate g w).flatten).reverse = (replicate g w.reverse).flatten := by
  induction g with
  | zero => simp
  | succ g ih =>
    simp only [replicate_succ, flatten_cons, reverse_append, ih, flatten_replicate_append]

private lemma flatten_replicate_append_comm {α : Type*} (g : ℕ) (x y : List α) :
    (replicate g (x ++ y)).flatten ++ x = x ++ (replicate g (y ++ x)).flatten := by
  induction g with | zero => simp | succ g ih => simp [replicate_succ, flatten_cons, ih]

private lemma isRotated_flatten_replicate {α : Type*} {w₁ w₂ : List α} (g : ℕ)
    (h : w₁.IsRotated w₂) :
    (replicate g w₁).flatten.IsRotated (replicate g w₂).flatten := by
  rcases isRotated_iff_mod.mp h with ⟨k, hk, hrot⟩
  rw [rotate_eq_drop_append_take hk] at hrot
  set x := w₁.take k
  set y := w₁.drop k
  have hw₁ : w₁ = x ++ y := (take_append_drop k w₁).symm
  have hw₂ : w₂ = y ++ x := hrot.symm
  rw [hw₁, hw₂]
  cases g with
  | zero => simp
  | succ g =>
    refine ⟨x.length, ?_⟩
    simp only [replicate_succ, flatten_cons]
    have hlen : x.length ≤ ((x ++ y) ++ (replicate g (x ++ y)).flatten).length := by
      simp [length_append]
    rw [rotate_eq_drop_append_take hlen, append_assoc x y, drop_left, take_left, append_assoc,
      flatten_replicate_append_comm, ← append_assoc]

/-- **Reversal conjugacy**: for all `p, q : ℕ`, `(lowerChristoffel p q).reverse` is a cyclic
shift of `lowerChristoffel p q`. -/
theorem lowerChristoffel_reverse_isRotated (p q : ℕ) :
    (lowerChristoffel p q).reverse.IsRotated (lowerChristoffel p q) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have heq : lowerChristoffel 0 q = replicate q true := by
      refine ext_getElem (by simp [length_lowerChristoffel]) fun i hi₁ hi₂ ↦ ?_
      have hiq : i < q := by simpa [length_lowerChristoffel] using hi₁
      rw [getElem_lowerChristoffel 0 q (by simpa using hiq), getElem_replicate,
        Nat.zero_add, Nat.add_mul, Nat.one_mul, Nat.add_div_right _ (by omega : 0 < q)]
      exact decide_eq_true (Nat.lt_succ_self _)
    rw [heq, reverse_replicate]
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · have heq : lowerChristoffel p 0 = replicate p false := by
        refine ext_getElem (by simp [length_lowerChristoffel]) fun i hi₁ hi₂ ↦ ?_
        have hip : i < p := by simpa [length_lowerChristoffel] using hi₁
        rw [getElem_lowerChristoffel p 0 (by simpa using hip), getElem_replicate]; simp
      rw [heq, reverse_replicate]
    · set g := Nat.gcd p q
      have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left q hp
      set p' := p / g; set q' := q / g
      have hp_eq : p = g * p' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
      have hq_eq : q = g * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
      have hp' : 1 ≤ p' := Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)) hg
      have hq' : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)) hg
      have hcop' : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd hg
      have hmul_eq : lowerChristoffel p q = (replicate g (lowerChristoffel p' q')).flatten := by
        conv_lhs => rw [hp_eq, hq_eq]
        exact lowerChristoffel_mul_eq_flatten_replicate hg
      rcases exists_mod_inverses_coprime_add hp' hq' hcop' with ⟨u, _, _, _, _, _, _, _, hmod, _⟩
      have hrev_prim : (lowerChristoffel p' q').reverse.IsRotated (lowerChristoffel p' q') := by
        rw [← upperChristoffel_def, upperChristoffel_eq_rotate_lowerChristoffel hp' hq' hcop' hmod]
        exact IsRotated.forall _ _
      rw [hmul_eq, flatten_replicate_reverse]
      exact isRotated_flatten_replicate g hrev_prim

/-- For all `p, q : ℕ`, `upperChristoffel p q` is a cyclic shift of `lowerChristoffel p q`. -/
theorem upperChristoffel_isRotated_lowerChristoffel (p q : ℕ) :
    (upperChristoffel p q).IsRotated (lowerChristoffel p q) := by
  rw [upperChristoffel_def]
  exact lowerChristoffel_reverse_isRotated p q

end ReversalConjugacy

/-! ### Concrete witnesses -/

section Witnesses

/-- Pirillo witness at `(p, q) = (2, 3)`: `false :: centralWord 2 3 ++ [true]` and
`true :: centralWord 2 3 ++ [false]` are cyclic shifts, while `[false, false, true, true]` and
`[true, false, true, false]` fail Pirillo's rotation test. -/
theorem pirillo_two_three_witness :
    (false :: centralWord 2 3 ++ [true]).IsRotated (true :: centralWord 2 3 ++ [false]) ∧
      ¬ (false :: [false, true] ++ [true]).IsRotated (true :: [false, true] ++ [false]) := by
  refine ⟨isRotated_false_central_true (by omega) (by omega) (by decide), ?_⟩
  rw [isRotated_iff_mod]
  decide

/-- Central-word modular-inverse periods and boundary sharpness at `(p, q) = (2, 3)` (`n = 5`,
`u = 3`, `v = 2`): `centralWord 2 3 = [true, false, true]` has periods `3` and `2`,
`false :: centralWord 2 3` has bounded period `2` (and fails period `3`), and
`centralWord 2 3 ++ [true]` has bounded period `3` (and fails period `2`). -/
theorem centralWord_two_three_periods_witness :
    (centralWord 2 3).HasPeriod 3 ∧ (centralWord 2 3).HasPeriod 2 ∧
      HasBoundedPeriod (false :: centralWord 2 3) 2 ∧
      ¬ HasBoundedPeriod (false :: centralWord 2 3) 3 ∧
      HasBoundedPeriod (centralWord 2 3 ++ [true]) 3 ∧
      ¬ HasBoundedPeriod (centralWord 2 3 ++ [true]) 2 := by
  have hc : centralWord 2 3 = [true, false, true] := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact centralWord_hasPeriod_inv_left (by omega) (by omega) (by decide) (by omega) (by decide)
  · exact centralWord_hasPeriod_inv_right (by omega) (by omega) (by decide) (by omega) (by decide)
  · exact false_cons_centralWord_hasBoundedPeriod (by omega) (by omega) (by decide) (by omega)
      (by decide)
  · rw [hc]; decide
  · exact centralWord_append_true_hasBoundedPeriod (by omega) (by omega) (by decide) (by omega)
      (by decide)
  · rw [hc]; decide

/-- Lattice-path witness at `(p, q) = (2, 3)`: the vertices of `lowerChristoffel 2 3` trace
`(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (2, 3)`. -/
theorem pirillo_lattice_two_three_witness :
    latticePoint (lowerChristoffel 2 3) 0 = (0, 0) ∧
      latticePoint (lowerChristoffel 2 3) 1 = (1, 0) ∧
      latticePoint (lowerChristoffel 2 3) 2 = (1, 1) ∧
      latticePoint (lowerChristoffel 2 3) 3 = (2, 1) ∧
      latticePoint (lowerChristoffel 2 3) 4 = (2, 2) ∧
      latticePoint (lowerChristoffel 2 3) 5 = (2, 3) := by
  repeat rw [latticePoint_lowerChristoffel 2 3 (by omega)]
  decide

/-- Non-coprime reversal-conjugacy witness at `(p, q) = (4, 6)` (`gcd = 2`). -/
theorem lowerChristoffel_four_six_reverse_witness :
    (lowerChristoffel 4 6).reverse.IsRotated (lowerChristoffel 4 6) :=
  lowerChristoffel_reverse_isRotated 4 6

end Witnesses

end List
