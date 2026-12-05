module

public import PaperLib.Combinatorics.Words.Primitivity
public import PaperLib.Combinatorics.Words.Code
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Levi's Equidivisibility, Defect Theorem, Conjugacy, and Fine–Wilf Periodicity

This module develops (under standard Lean axioms) core structural theorems on finite words `List α`
and free monoids `FreeMonoid α` over an arbitrary alphabet `α : Type*`.

## Main declarations (in `PaperLib.Combinatorics.Words`)

* **Levi's equidivisibility**: `PaperLib.Combinatorics.Words.levi_of_length_le`,
  `levi_append_eq_append_iff`, `levi_unique_overlap`, `levi_freeMonoid_iff`,
  `levi_freeMonoid_unique_overlap`.
* **Primitive roots & exponents**: `PaperLib.Combinatorics.Words.primitiveExponent`,
  `primitiveRoot_wordPow_eq`, `existsUnique_primitiveRoot_exponent`,
  `isPrimitive_of_wordPow_eq`.
* **Lyndon–Schützenberger commutation & conjugacy**:
  `PaperLib.Combinatorics.Words.leviLemma_commutingWords_commonRootPower`,
  `commutingWords_iff_isPrimitive_wordPow`, `commuting_freeMonoid_iff`,
  `conjugateWords_iff_cyclicRotation_uvVu`, `isRotated_iff_exists_conjugate`,
  `conjugateWords_freeMonoid_iff`.
* **Defect Theorem & binary codes**: `PaperLib.Combinatorics.Words.evalPair`,
  `twoWordDefect_nonfree_singleGenerator`, `not_injective_lift_pair_iff`,
  `not_injective_lift_pair_iff_comm`, `isCode_pair_iff`.
* **Fine–Wilf & Fibonacci sharpness**: `PaperLib.Combinatorics.Words.fineWilf_gcdPeriod`,
  `fineWilf_sharpCounterexample_exists`, `fineWilf_gcdPeriod_sharpBound_pAddQSubGcd`,
  `fibWord`, `fibCentralWord`, `fineWilf_fibonacci_sharpness`, `fineWilf_witness_010010_fin2`.
-/

public section

namespace PaperLib.Combinatorics.Words

/-! ### Levi's equidivisibility lemma -/

section LeviEquidivisibility

variable {α : Type*}

/-- **Levi's equidivisibility lemma (length-ordered form)**: if `x ++ y = u ++ v` and
`x.length ≤ u.length`, then `∃ t : List α, u = x ++ t ∧ y = t ++ v`. -/
theorem levi_of_length_le {x y u v : List α} (h : x ++ y = u ++ v)
    (hlen : x.length ≤ u.length) :
    ∃ t : List α, u = x ++ t ∧ y = t ++ v := by
  have htake : (x ++ y).take x.length = (u ++ v).take x.length := congrArg (List.take x.length) h
  rw [List.take_left, List.take_append_of_le_length hlen] at htake
  have hu : u = x ++ u.drop x.length := by
    nth_rw 1 [htake]
    exact (List.take_append_drop x.length u).symm
  refine ⟨u.drop x.length, hu, List.append_cancel_left (as := x) ?_⟩
  rw [← List.append_assoc, ← hu, h]

/-- Symmetric length-ordered form of Levi's lemma when `u.length ≤ x.length`. -/
theorem levi_of_length_le' {x y u v : List α} (h : x ++ y = u ++ v)
    (hlen : u.length ≤ x.length) :
    ∃ t : List α, x = u ++ t ∧ v = t ++ y :=
  levi_of_length_le h.symm hlen

/-- Equal-length specialization of Levi's lemma: `x ++ y = u ++ v` with `x.length = u.length`
forces `x = u` and `y = v`. -/
theorem levi_eq_of_length_eq {x y u v : List α} (h : x ++ y = u ++ v)
    (hlen : x.length = u.length) : x = u ∧ y = v := by
  obtain ⟨t, rfl, rfl⟩ := levi_of_length_le h hlen.le
  simp only [List.length_append, Nat.left_eq_add, List.length_eq_zero_iff] at hlen
  subst hlen
  simp

/-- **Levi's equidivisibility lemma**: `x ++ y = u ++ v` holds if and only if either `u` extends
`x` (`u = x ++ t`, `y = t ++ v`) or `x` extends `u` (`x = u ++ t`, `v = t ++ y`). -/
theorem levi_append_eq_append_iff {x y u v : List α} :
    x ++ y = u ++ v ↔
      (∃ t : List α, u = x ++ t ∧ y = t ++ v) ∨
        (∃ t : List α, x = u ++ t ∧ v = t ++ y) := by
  constructor
  · intro h
    rcases le_total x.length u.length with hle | hle
    · exact Or.inl (levi_of_length_le h hle)
    · exact Or.inr (levi_of_length_le' h hle)
  · rintro (⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩)
    · exact (List.append_assoc x t v).symm
    · exact List.append_assoc u t y

/-- **Unique overlap in Levi's lemma**: whenever `x ++ y = u ++ v`, there exists a unique overlap
word `t : List α` satisfying `(u = x ++ t ∧ y = t ++ v) ∨ (x = u ++ t ∧ v = t ++ y)`. -/
theorem levi_unique_overlap {x y u v : List α} (h : x ++ y = u ++ v) :
    ∃! t : List α, (u = x ++ t ∧ y = t ++ v) ∨ (x = u ++ t ∧ v = t ++ y) := by
  have hex : ∃ t : List α, (u = x ++ t ∧ y = t ++ v) ∨ (x = u ++ t ∧ v = t ++ y) := by
    rcases levi_append_eq_append_iff.mp h with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t, Or.inl ht⟩
    · exact ⟨t, Or.inr ht⟩
  rcases hex with ⟨t₀, ht₀⟩
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  rcases ht₀ with ⟨hu₀, _⟩ | ⟨hx₀, _⟩ <;> rcases ht with ⟨hu, _⟩ | ⟨hx, _⟩
  · exact List.append_cancel_left (hu.symm.trans hu₀)
  · have hlen := congrArg List.length (hu₀.trans (by rw [hx, List.append_assoc]))
    simp only [List.length_append] at hlen
    exact (List.length_eq_zero_iff.mp (by omega) : t = []).trans
      (List.length_eq_zero_iff.mp (by omega) : t₀ = []).symm
  · have hlen := congrArg List.length (hx₀.trans (by rw [hu, List.append_assoc]))
    simp only [List.length_append] at hlen
    exact (List.length_eq_zero_iff.mp (by omega) : t = []).trans
      (List.length_eq_zero_iff.mp (by omega) : t₀ = []).symm
  · exact List.append_cancel_left (hx.symm.trans hx₀)

/-- **Levi's equidivisibility lemma in `FreeMonoid α`**: `x * y = u * v` holds if and only if
either `u = x * t` and `y = t * v` or `x = u * t` and `v = t * y` for some `t : FreeMonoid α`. -/
theorem levi_freeMonoid_iff {x y u v : FreeMonoid α} :
    x * y = u * v ↔
      (∃ t : FreeMonoid α, u = x * t ∧ y = t * v) ∨
        (∃ t : FreeMonoid α, x = u * t ∧ v = t * y) := by
  rw [FreeMonoid.ext_iff, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
    levi_append_eq_append_iff]
  refine ⟨fun h ↦ h.elim
    (fun ⟨t, hu, hy⟩ ↦ Or.inl ⟨FreeMonoid.ofList t,
      FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hu),
      FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hy)⟩)
    (fun ⟨t, hx, hv⟩ ↦ Or.inr ⟨FreeMonoid.ofList t,
      FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hx),
      FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hv)⟩),
    fun h ↦ h.elim
      (fun ⟨t, hu, hy⟩ ↦ Or.inl ⟨t.toList,
        by simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hu,
        by simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hy⟩)
      (fun ⟨t, hx, hv⟩ ↦ Or.inr ⟨t.toList,
        by simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hx,
        by simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hv⟩)⟩

/-- Unique overlap for Levi's equidivisibility in `FreeMonoid α`. -/
theorem levi_freeMonoid_unique_overlap {x y u v : FreeMonoid α} (h : x * y = u * v) :
    ∃! t : FreeMonoid α, (u = x * t ∧ y = t * v) ∨ (x = u * t ∧ v = t * y) := by
  have hl : x.toList ++ y.toList = u.toList ++ v.toList := by
    simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList h
  obtain ⟨t₀, ht₀, huniq⟩ := levi_unique_overlap hl
  refine ⟨FreeMonoid.ofList t₀, ?_, fun t ht ↦ ?_⟩
  · rcases ht₀ with ⟨hu, hy⟩ | ⟨hx, hv⟩
    · exact Or.inl ⟨FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hu),
        FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hy)⟩
    · exact Or.inr ⟨FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hx),
        FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hv)⟩
  · apply FreeMonoid.ext_iff.mpr
    rw [FreeMonoid.toList_ofList]
    exact huniq t.toList <| ht.elim
      (fun ⟨hu, hy⟩ ↦ Or.inl ⟨by simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hu,
        by simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hy⟩)
      (fun ⟨hx, hv⟩ ↦ Or.inr ⟨by simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hx,
        by simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hv⟩)

end LeviEquidivisibility

/-! ### Primitive root and exponent uniqueness -/

section PrimitiveExponent

variable {α : Type*}

/-- The primitive exponent of a word `w : List α`, defined as
`w.length / (List.primitiveRoot w).length` (totalized to `0` on `[]`). -/
noncomputable def primitiveExponent (w : List α) : ℕ :=
  w.length / (List.primitiveRoot w).length

/-- Definitional equation unfolding `primitiveExponent`. -/
theorem primitiveExponent_def (w : List α) :
    primitiveExponent w = w.length / (List.primitiveRoot w).length := (rfl)

/-- The primitive exponent of the empty word is `0`. -/
@[simp] theorem primitiveExponent_nil : primitiveExponent ([] : List α) = 0 := by
  simp [primitiveExponent]

/-- Every nonempty word has strictly positive primitive exponent. -/
theorem primitiveExponent_pos {w : List α} (hw : w ≠ []) : 0 < primitiveExponent w := by
  obtain ⟨k, hk, hpow⟩ := List.wordPow_primitiveRoot hw
  have hlen := congrArg List.length hpow; rw [List.length_wordPow] at hlen
  rw [primitiveExponent, ← hlen,
    Nat.mul_div_cancel k (List.primitiveRoot_isPrimitive hw).length_pos]
  exact hk

/-- A word has primitive exponent `0` if and only if it is empty. -/
@[simp] theorem primitiveExponent_eq_zero_iff {w : List α} :
    primitiveExponent w = 0 ↔ w = [] :=
  ⟨fun h ↦ by by_contra hw; have := primitiveExponent_pos hw; omega,
   fun h ↦ h ▸ primitiveExponent_nil⟩

/-- Every word `w : List α` equals `(List.primitiveRoot w).wordPow (primitiveExponent w)`
(including `w = []`, where `primitiveExponent [] = 0`). -/
@[simp] theorem primitiveRoot_wordPow_eq (w : List α) :
    (List.primitiveRoot w).wordPow (primitiveExponent w) = w := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  · obtain ⟨k, _, hpow⟩ := List.wordPow_primitiveRoot hw
    have hlen := congrArg List.length hpow; rw [List.length_wordPow] at hlen
    rw [primitiveExponent, ← hlen,
      Nat.mul_div_cancel k (List.primitiveRoot_isPrimitive hw).length_pos]
    exact hpow

/-- On any positive power `p.wordPow k` of a primitive word `p`, `List.primitiveRoot` returns
`p`. -/
theorem primitiveRoot_wordPow_of_isPrimitive {p : List α} (hp : p.IsPrimitive) {k : ℕ}
    (hk : 0 < k) : List.primitiveRoot (p.wordPow k) = p := by
  have hne : p.wordPow k ≠ [] := by
    rw [ne_eq, List.wordPow_eq_nil_iff]; exact not_or.mpr ⟨hk.ne', hp.ne_nil⟩
  obtain ⟨m, hm, hm_eq⟩ := List.wordPow_primitiveRoot hne
  exact ((List.primitiveRoot_isPrimitive hne).eq_of_wordPow_eq_wordPow hp hm hk hm_eq).1

/-- On any positive power `p.wordPow k` of a primitive word `p`, `primitiveExponent` returns
`k`. -/
theorem primitiveExponent_wordPow_of_isPrimitive {p : List α} (hp : p.IsPrimitive) {k : ℕ}
    (hk : 0 < k) : primitiveExponent (p.wordPow k) = k := by
  rw [primitiveExponent, primitiveRoot_wordPow_of_isPrimitive hp hk, List.length_wordPow,
    Nat.mul_div_cancel k hp.length_pos]

/-- The primitive root of a primitive word is itself. -/
theorem primitiveRoot_of_isPrimitive {w : List α} (hw : w.IsPrimitive) :
    List.primitiveRoot w = w := by
  simpa [List.wordPow_one] using primitiveRoot_wordPow_of_isPrimitive hw Nat.one_pos

/-- The primitive exponent of a primitive word is `1`. -/
theorem primitiveExponent_of_isPrimitive {w : List α} (hw : w.IsPrimitive) :
    primitiveExponent w = 1 := by
  simpa [List.wordPow_one] using primitiveExponent_wordPow_of_isPrimitive hw Nat.one_pos

/-- A word is primitive if and only if its primitive exponent is `1`. -/
theorem isPrimitive_iff_primitiveExponent_eq_one {w : List α} :
    w.IsPrimitive ↔ primitiveExponent w = 1 := by
  refine ⟨primitiveExponent_of_isPrimitive, fun h ↦ ?_⟩
  have hw : w ≠ [] := fun hnil ↦ by rw [hnil, primitiveExponent_nil] at h; omega
  have hpow : List.primitiveRoot w = w := by
    have h1 := primitiveRoot_wordPow_eq w
    rwa [h, List.wordPow_one] at h1
  exact hpow ▸ List.primitiveRoot_isPrimitive hw

/-- **Unique primitive root and exponent theorem**: every nonempty word `w : List α` admits a
unique pair `(p, k) : List α × ℕ` with `p.IsPrimitive`, `0 < k`, and `w = p.wordPow k`,
witnessed by `(List.primitiveRoot w, primitiveExponent w)`. -/
theorem existsUnique_primitiveRoot_exponent {w : List α} (hw : w ≠ []) :
    ∃! pk : List α × ℕ, pk.1.IsPrimitive ∧ 0 < pk.2 ∧ w = pk.1.wordPow pk.2 := by
  refine ⟨(List.primitiveRoot w, primitiveExponent w),
    ⟨List.primitiveRoot_isPrimitive hw, primitiveExponent_pos hw,
      (primitiveRoot_wordPow_eq w).symm⟩, ?_⟩
  rintro ⟨p, k⟩ ⟨hp, hk, hpk⟩
  have heq := hp.eq_of_wordPow_eq_wordPow (List.primitiveRoot_isPrimitive hw) hk
    (primitiveExponent_pos hw) (hpk.symm.trans (primitiveRoot_wordPow_eq w).symm)
  exact Prod.ext heq.1 heq.2

/-- If `u.wordPow k = w` and `w` is primitive, then `u = w` and `k = 1`. -/
theorem eq_and_one_of_wordPow_eq_isPrimitive {u w : List α} {k : ℕ} (hw : w.IsPrimitive)
    (h : u.wordPow k = w) : u = w ∧ k = 1 :=
  (List.isPrimitive_iff_forall_eq_wordPow.mp hw).2 u k h.symm

/-- If `u.wordPow k = w` and `w` is primitive, then `u` is primitive (and equals `w`). -/
theorem isPrimitive_of_wordPow_eq {u w : List α} {k : ℕ} (hw : w.IsPrimitive)
    (h : u.wordPow k = w) : u.IsPrimitive := by
  obtain ⟨rfl, _⟩ := eq_and_one_of_wordPow_eq_isPrimitive hw h
  exact hw

/-- Symmetric form: if `w = u.wordPow k` and `w` is primitive, then `u` is primitive. -/
theorem isPrimitive_of_eq_wordPow {u w : List α} {k : ℕ} (hw : w.IsPrimitive)
    (h : w = u.wordPow k) : u.IsPrimitive :=
  isPrimitive_of_wordPow_eq hw h.symm

end PrimitiveExponent

/-! ### Two-word Lyndon–Schützenberger commutation -/

section CommutingWords

variable {α : Type*}

private theorem toList_pow (z : FreeMonoid α) (k : ℕ) :
    (z ^ k).toList = z.toList.wordPow k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, FreeMonoid.toList_mul, List.wordPow_succ', ih]

private theorem commutingWords_commonRootPower_aux :
    ∀ n : ℕ, ∀ x y : List α, x.length + y.length ≤ n → x ++ y = y ++ x →
      ∃ z : List α, ∃ m k : ℕ, x = z.wordPow m ∧ y = z.wordPow k := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro x y hlen hcomm
    rcases eq_or_ne x [] with rfl | hx
    · exact ⟨y, 0, 1, rfl, (List.wordPow_one y).symm⟩
    · rcases eq_or_ne y [] with rfl | hy
      · exact ⟨x, 1, 0, (List.wordPow_one x).symm, rfl⟩
      · rcases le_total x.length y.length with hxy | hyx
        · obtain ⟨t, rfl, hty⟩ := levi_of_length_le hcomm hxy
          have hlt : x.length + t.length < n := by
            have := List.length_pos_of_ne_nil hx; simp only [List.length_append] at hlen; omega
          obtain ⟨z, m, k, hxm, htk⟩ := ih (x.length + t.length) hlt x t le_rfl hty
          exact ⟨z, m, m + k, hxm, by rw [hxm, htk, List.wordPow_add]⟩
        · obtain ⟨t, rfl, htx⟩ := levi_of_length_le hcomm.symm hyx
          have hlt : y.length + t.length < n := by
            have := List.length_pos_of_ne_nil hy; simp only [List.length_append] at hlen; omega
          obtain ⟨z, m, k, hym, htk⟩ := ih (y.length + t.length) hlt y t le_rfl htx
          exact ⟨z, m + k, m, by rw [hym, htk, List.wordPow_add], hym⟩

/-- **Two-word Lyndon–Schützenberger commutation theorem**: two words `x, y : List α` commute
(`x ++ y = y ++ x`) if and only if they are concatenation powers of a common word `z : List α`. -/
theorem leviLemma_commutingWords_commonRootPower {x y : List α} :
    x ++ y = y ++ x ↔ ∃ z : List α, ∃ m n : ℕ, x = z.wordPow m ∧ y = z.wordPow n :=
  ⟨commutingWords_commonRootPower_aux (x.length + y.length) x y le_rfl,
   fun ⟨z, m, n, hx, hy⟩ ↦ by
     rw [hx, hy, ← List.wordPow_add, ← List.wordPow_add, Nat.add_comm]⟩

/-- **Primitive-root refinement of Lyndon–Schützenberger commutation**: whenever at least one of
`x, y : List α` is nonempty, `x ++ y = y ++ x` holds if and only if `x` and `y` are powers of a
common primitive word `p : List α`. -/
theorem commutingWords_iff_isPrimitive_wordPow {x y : List α} (hne : x ≠ [] ∨ y ≠ []) :
    x ++ y = y ++ x ↔
      ∃ p : List α, p.IsPrimitive ∧ ∃ m n : ℕ, x = p.wordPow m ∧ y = p.wordPow n :=
  ⟨fun h ↦ List.eq_wordPow_of_append_eq_append h hne,
   fun ⟨p, _, m, n, hx, hy⟩ ↦ leviLemma_commutingWords_commonRootPower.mpr ⟨p, m, n, hx, hy⟩⟩

/-- Over any nonempty alphabet `α`, commuting words `x ++ y = y ++ x` are powers of a common
primitive word `p`. -/
theorem commutingWords_iff_isPrimitive_wordPow_nonempty [Nonempty α] {x y : List α} :
    x ++ y = y ++ x ↔
      ∃ p : List α, p.IsPrimitive ∧ ∃ m n : ℕ, x = p.wordPow m ∧ y = p.wordPow n :=
  ⟨List.eq_wordPow_of_append_eq_append_nonempty,
   fun ⟨p, _, m, n, hx, hy⟩ ↦ leviLemma_commutingWords_commonRootPower.mpr ⟨p, m, n, hx, hy⟩⟩

/-- Two nonempty commuting words have identical primitive roots. -/
theorem primitiveRoot_eq_of_commuting {x y : List α} (hx : x ≠ []) (hy : y ≠ [])
    (h : x ++ y = y ++ x) : List.primitiveRoot x = List.primitiveRoot y := by
  obtain ⟨p, hp, m, n, rfl, rfl⟩ := (commutingWords_iff_isPrimitive_wordPow (Or.inl hx)).mp h
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hy
  rw [primitiveRoot_wordPow_of_isPrimitive hp hm, primitiveRoot_wordPow_of_isPrimitive hp hn]

/-- **Two-word Lyndon–Schützenberger commutation in `FreeMonoid α`**: `x * y = y * x` if and only
if `x = z ^ m` and `y = z ^ n` for some `z : FreeMonoid α` and `m, n : ℕ`. -/
theorem commuting_freeMonoid_iff {x y : FreeMonoid α} :
    x * y = y * x ↔ ∃ z : FreeMonoid α, ∃ m n : ℕ, x = z ^ m ∧ y = z ^ n := by
  rw [FreeMonoid.ext_iff, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
    leviLemma_commutingWords_commonRootPower]
  exact ⟨fun ⟨z, m, n, hx, hy⟩ ↦ ⟨FreeMonoid.ofList z, m, n,
      FreeMonoid.ext_iff.mpr (by simpa [toList_pow] using hx),
      FreeMonoid.ext_iff.mpr (by simpa [toList_pow] using hy)⟩,
    fun ⟨z, m, n, hx, hy⟩ ↦ ⟨z.toList, m, n, hx ▸ toList_pow z m, hy ▸ toList_pow z n⟩⟩

/-- Primitive-root refinement of commutation in `FreeMonoid α` when `x ≠ 1 ∨ y ≠ 1`. -/
theorem commuting_freeMonoid_iff_isPrimitive {x y : FreeMonoid α} (hne : x ≠ 1 ∨ y ≠ 1) :
    x * y = y * x ↔
      ∃ p : FreeMonoid α, p.toList.IsPrimitive ∧ ∃ m n : ℕ, x = p ^ m ∧ y = p ^ n := by
  have hne' : x.toList ≠ [] ∨ y.toList ≠ [] :=
    hne.elim (fun h ↦ Or.inl fun hl ↦ h (FreeMonoid.ext_iff.mpr hl))
      (fun h ↦ Or.inr fun hl ↦ h (FreeMonoid.ext_iff.mpr hl))
  rw [FreeMonoid.ext_iff, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
    commutingWords_iff_isPrimitive_wordPow hne']
  exact ⟨fun ⟨p, hp, m, n, hx, hy⟩ ↦ ⟨FreeMonoid.ofList p, by simpa using hp, m, n,
      FreeMonoid.ext_iff.mpr (by simpa [toList_pow] using hx),
      FreeMonoid.ext_iff.mpr (by simpa [toList_pow] using hy)⟩,
    fun ⟨p, hp, m, n, hx, hy⟩ ↦ ⟨p.toList, hp, m, n, hx ▸ toList_pow p m, hy ▸ toList_pow p n⟩⟩

end CommutingWords

/-! ### Three-word Lyndon–Schützenberger conjugacy -/

section Conjugacy

variable {α : Type*}

/-- **Three-word Lyndon–Schützenberger conjugacy theorem** (for `x ≠ []`, allowing `z = []`):
`x ++ z = z ++ y` holds if and only if there exist `u, v : List α` and `k : ℕ` such that
`x = u ++ v`, `y = v ++ u`, and `z = (u ++ v).wordPow k ++ u`. -/
theorem conjugateWords_iff_cyclicRotation_uvVu {x y z : List α} (hx : x ≠ []) :
    x ++ z = z ++ y ↔
      ∃ u v : List α, ∃ k : ℕ,
        x = u ++ v ∧ y = v ++ u ∧ z = (u ++ v).wordPow k ++ u := by
  constructor
  · intro h
    rcases eq_or_ne z [] with rfl | hz
    · simp only [List.append_nil, List.nil_append] at h
      exact ⟨[], x, 0, rfl, h.symm.trans (List.append_nil x).symm, rfl⟩
    · obtain ⟨u, v, _, k, hxu, hzk, hyv⟩ := List.eq_append_of_append_eq_append h hx hz
      exact ⟨u, v, k, hxu, hyv, hzk⟩
  · rintro ⟨u, v, k, rfl, rfl, rfl⟩
    calc (u ++ v) ++ ((u ++ v).wordPow k ++ u)
        = ((u ++ v) ++ (u ++ v).wordPow k) ++ u := (List.append_assoc _ _ _).symm
      _ = (u ++ v).wordPow (k + 1) ++ u := by rw [List.wordPow_succ]
      _ = ((u ++ v).wordPow k ++ (u ++ v)) ++ u := by rw [List.wordPow_succ']
      _ = ((u ++ v).wordPow k ++ u) ++ (v ++ u) := by simp only [List.append_assoc]

/-- Strict nonempty version (`x ≠ []` and `z ≠ []`) guaranteeing `u ≠ []` in the `uv`/`vu`
conjugacy parameterization. -/
theorem conjugateWords_nonempty_iff_uvVu {x y z : List α} (hx : x ≠ []) (hz : z ≠ []) :
    x ++ z = z ++ y ↔
      ∃ u v : List α, u ≠ [] ∧ ∃ k : ℕ,
        x = u ++ v ∧ y = v ++ u ∧ z = (u ++ v).wordPow k ++ u :=
  ⟨fun h ↦ let ⟨u, v, hu, k, hxu, hzk, hyv⟩ := List.eq_append_of_append_eq_append h hx hz
     ⟨u, v, hu, k, hxu, hyv, hzk⟩,
   fun ⟨u, v, _, k, hxu, hyv, hzk⟩ ↦
     (conjugateWords_iff_cyclicRotation_uvVu hx).mpr ⟨u, v, k, hxu, hyv, hzk⟩⟩

/-- Cyclic rotation `x ~r y` holds if and only if `x` and `y` are conjugate in the free monoid
(`∃ z : List α, x ++ z = z ++ y`). -/
theorem isRotated_iff_exists_conjugate {x y : List α} :
    x ~r y ↔ ∃ z : List α, x ++ z = z ++ y := by
  constructor
  · intro h
    obtain ⟨u, v, rfl, rfl⟩ := List.isRotated_iff_exists_append.mp h
    exact ⟨u, by simp only [List.append_assoc]⟩
  · rintro ⟨z, h⟩
    rcases eq_or_ne x [] with rfl | hx
    · simp only [List.nil_append] at h
      have hlen := congrArg List.length h
      simp only [List.length_append] at hlen
      have hy0 : y.length = 0 := by omega
      rw [List.length_eq_zero_iff.mp hy0]
    · obtain ⟨u, v, _, rfl, rfl, _⟩ := (conjugateWords_iff_cyclicRotation_uvVu hx).mp h
      exact List.isRotated_iff_exists_append.mpr ⟨u, v, rfl, rfl⟩

/-- **Three-word Lyndon–Schützenberger conjugacy theorem in `FreeMonoid α`**: for `x ≠ 1`,
`x * z = z * y` holds if and only if `x = u * v`, `y = v * u`, and `z = (u * v) ^ k * u` for some
`u, v : FreeMonoid α` and `k : ℕ`. -/
theorem conjugateWords_freeMonoid_iff {x y z : FreeMonoid α} (hx : x ≠ 1) :
    x * z = z * y ↔
      ∃ u v : FreeMonoid α, ∃ k : ℕ,
        x = u * v ∧ y = v * u ∧ z = (u * v) ^ k * u := by
  have hx' : x.toList ≠ [] := fun h ↦ hx (FreeMonoid.ext_iff.mpr h)
  rw [FreeMonoid.ext_iff, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
    conjugateWords_iff_cyclicRotation_uvVu hx']
  exact ⟨fun ⟨u, v, k, hxu, hyv, hzk⟩ ↦ ⟨FreeMonoid.ofList u, FreeMonoid.ofList v, k,
      FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hxu),
      FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hyv),
      FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul, toList_pow] using hzk)⟩,
    fun ⟨u, v, k, hxu, hyv, hzk⟩ ↦ ⟨u.toList, v.toList, k,
      by rw [hxu, FreeMonoid.toList_mul], by rw [hyv, FreeMonoid.toList_mul],
      by rw [hzk, FreeMonoid.toList_mul, toList_pow, FreeMonoid.toList_mul]⟩⟩

/-- Strict non-identity `FreeMonoid α` conjugacy characterization (`x ≠ 1`, `z ≠ 1`, yielding
`u ≠ 1`). -/
theorem conjugateWords_freeMonoid_nonempty_iff {x y z : FreeMonoid α} (hx : x ≠ 1) (hz : z ≠ 1) :
    x * z = z * y ↔
      ∃ u v : FreeMonoid α, u ≠ 1 ∧ ∃ k : ℕ,
        x = u * v ∧ y = v * u ∧ z = (u * v) ^ k * u := by
  have hx' : x.toList ≠ [] := fun h ↦ hx (FreeMonoid.ext_iff.mpr h)
  have hz' : z.toList ≠ [] := fun h ↦ hz (FreeMonoid.ext_iff.mpr h)
  rw [FreeMonoid.ext_iff, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
    conjugateWords_nonempty_iff_uvVu hx' hz']
  exact ⟨fun ⟨u, v, hu, k, hxu, hyv, hzk⟩ ↦ ⟨FreeMonoid.ofList u, FreeMonoid.ofList v,
      fun h1 ↦ hu (by simpa using congrArg FreeMonoid.toList h1), k,
      FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hxu),
      FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hyv),
      FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul, toList_pow] using hzk)⟩,
    fun ⟨u, v, hu, k, hxu, hyv, hzk⟩ ↦ ⟨u.toList, v.toList, fun h ↦ hu (FreeMonoid.ext_iff.mpr h),
      k,
      by rw [hxu, FreeMonoid.toList_mul], by rw [hyv, FreeMonoid.toList_mul],
      by rw [hzk, FreeMonoid.toList_mul, toList_pow, FreeMonoid.toList_mul]⟩⟩

/-- Cyclic rotation equivalence on `FreeMonoid α`: `x.toList ~r y.toList` iff
`∃ z : FreeMonoid α, x * z = z * y`. -/
theorem isRotated_freeMonoid_iff {x y : FreeMonoid α} :
    x.toList ~r y.toList ↔ ∃ z : FreeMonoid α, x * z = z * y := by
  rw [isRotated_iff_exists_conjugate]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨FreeMonoid.ofList z,
      FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hz)⟩,
    fun ⟨z, hz⟩ ↦ ⟨z.toList, by simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hz⟩⟩

/-- `uv`/`vu` conjugacy characterization in `FreeMonoid α`. -/
theorem isRotated_freeMonoid_iff_uvVu {x y : FreeMonoid α} :
    x.toList ~r y.toList ↔ ∃ u v : FreeMonoid α, x = u * v ∧ y = v * u := by
  rw [List.isRotated_iff_exists_append]
  exact ⟨fun ⟨u, v, hx, hy⟩ ↦ ⟨FreeMonoid.ofList u, FreeMonoid.ofList v,
      FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hx),
      FreeMonoid.ext_iff.mpr (by simpa [FreeMonoid.toList_mul] using hy)⟩,
    fun ⟨u, v, hx, hy⟩ ↦ ⟨u.toList, v.toList,
      by rw [hx, FreeMonoid.toList_mul], by rw [hy, FreeMonoid.toList_mul]⟩⟩

end Conjugacy

/-! ### Two-generator Defect Theorem and free submonoid characterization -/

section DefectTheorem

variable {α : Type*}

/-- Evaluation of a binary selector word `w : List Bool` on a pair `(x, y)` of words in `List α`,
substituting `false ↦ x` and `true ↦ y`. -/
def evalPair (x y : List α) (w : List Bool) : List α :=
  (w.map (fun b => if b then y else x)).flatten

/-- Definitional equation unfolding `evalPair`. -/
theorem evalPair_def (x y : List α) (w : List Bool) :
    evalPair x y w = (w.map (fun b => if b then y else x)).flatten := (rfl)

@[simp] theorem evalPair_nil (x y : List α) : evalPair x y [] = [] := by simp [evalPair]

@[simp] theorem evalPair_cons (x y : List α) (b : Bool) (w : List Bool) :
    evalPair x y (b :: w) = (if b then y else x) ++ evalPair x y w := by simp [evalPair]

@[simp] theorem evalPair_append (x y : List α) (w₁ w₂ : List Bool) :
    evalPair x y (w₁ ++ w₂) = evalPair x y w₁ ++ evalPair x y w₂ := by simp [evalPair]

/-- Single-letter evaluation of `evalPair`. -/
theorem evalPair_singleton (x y : List α) (b : Bool) :
    evalPair x y [b] = if b then y else x := by simp

@[simp] theorem evalPair_replicate_false (x y : List α) (n : ℕ) :
    evalPair x y (List.replicate n false) = x.wordPow n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, List.wordPow_succ, ih]

@[simp] theorem evalPair_replicate_true (x y : List α) (n : ℕ) :
    evalPair x y (List.replicate n true) = y.wordPow n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, List.wordPow_succ, ih]

/-- Swapping generators corresponds to bitwise complement of the selector word. -/
theorem evalPair_swap (x y : List α) (w : List Bool) :
    evalPair y x w = evalPair x y (w.map Bool.not) := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [ih]

private def expandStep (b : Bool) : List Bool :=
  if b then [false, true] else [false]

private theorem evalPair_append_right (x t : List α) (w : List Bool) :
    evalPair x (x ++ t) w = evalPair x t (w.flatMap expandStep) := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [expandStep, ih, List.append_assoc]

private theorem expandCode_injective :
    Function.Injective (fun w : List Bool => w.flatMap expandStep) := by
  intro u v hv
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons b _ => cases b <;> simp [expandStep] at hv
  | cons a u ih =>
    cases v with
    | nil => cases a <;> simp [expandStep] at hv
    | cons b v =>
      cases a <;> cases b <;>
        simp only [List.flatMap_cons, expandStep, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append, List.cons.injEq, true_and] at hv
      · rw [ih hv]
      · cases u with | nil => simp at hv | cons c _ => cases c <;> simp [expandStep] at hv
      · cases v with | nil => simp at hv | cons c _ => cases c <;> simp [expandStep] at hv
      · rw [ih hv]

private theorem strip_common_prefix {w₁ w₂ : List Bool} (hne : w₁ ≠ w₂) :
    (∃ u : List Bool, u ≠ [] ∧ w₂ = w₁ ++ u) ∨
      (∃ u : List Bool, u ≠ [] ∧ w₁ = w₂ ++ u) ∨
      ∃ p : List Bool, ∃ b₁ b₂ : Bool, ∃ w₁' w₂' : List Bool,
        b₁ ≠ b₂ ∧ w₁ = p ++ b₁ :: w₁' ∧ w₂ = p ++ b₂ :: w₂' := by
  induction w₁ generalizing w₂ with
  | nil => exact Or.inl ⟨w₂, hne.symm, rfl⟩
  | cons a t₁ ih =>
    cases w₂ with
    | nil => exact Or.inr (Or.inl ⟨a :: t₁, List.cons_ne_nil a t₁, rfl⟩)
    | cons b t₂ =>
      by_cases hab : a = b
      · subst hab
        rcases ih (fun h ↦ hne (congrArg (a :: ·) h)) with
          ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨p, b₁, b₂, u₁, u₂, hb, hp₁, hp₂⟩
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
        · exact Or.inr (Or.inr ⟨a :: p, b₁, b₂, u₁, u₂, hb, by simp [hp₁], by simp [hp₂]⟩)
      · exact Or.inr (Or.inr ⟨[], a, b, t₁, t₂, hab, rfl, rfl⟩)

private theorem evalPair_length_pos {x y : List α} (hx : x ≠ []) (hy : y ≠ [])
    {u : List Bool} (hu : u ≠ []) : 0 < (evalPair x y u).length := by
  rcases u with _ | ⟨b, _⟩
  · exact absurd rfl hu
  · cases b <;> simp [List.length_pos_of_ne_nil hx, List.length_pos_of_ne_nil hy]

private theorem twoWordDefect_forward :
    ∀ N : ℕ, ∀ x y : List α, x.length + y.length ≤ N →
      (∃ w₁ w₂ : List Bool, w₁ ≠ w₂ ∧ evalPair x y w₁ = evalPair x y w₂) →
      ∃ z : List α, ∃ m n : ℕ, x = z.wordPow m ∧ y = z.wordPow n := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro x y hlen ⟨w₁, w₂, hne, hev⟩
    rcases eq_or_ne x [] with rfl | hx
    · exact ⟨y, 0, 1, rfl, (List.wordPow_one y).symm⟩
    · rcases eq_or_ne y [] with rfl | hy
      · exact ⟨x, 1, 0, (List.wordPow_one x).symm, rfl⟩
      · have hdiff : ∃ w₁' w₂' : List Bool,
            evalPair x y (false :: w₁') = evalPair x y (true :: w₂') := by
          rcases strip_common_prefix hne with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ |
              ⟨p, b₁, b₂, u₁, u₂, hb, rfl, rfl⟩
          · have h0 := congrArg List.length hev
            simp only [evalPair_append, List.length_append] at h0
            have hpos := evalPair_length_pos hx hy hu; omega
          · have h0 := congrArg List.length hev
            simp only [evalPair_append, List.length_append] at h0
            have hpos := evalPair_length_pos hx hy hu; omega
          · simp only [evalPair_append] at hev
            have hc := List.append_cancel_left hev
            cases b₁ <;> cases b₂
            · exact absurd rfl hb
            · exact ⟨u₁, u₂, hc⟩
            · exact ⟨u₂, u₁, hc.symm⟩
            · exact absurd rfl hb
        have hstep : ∀ (a b : List α) (ha : a ≠ []) (hle : a.length + b.length ≤ N)
            (u₁ u₂ : List Bool), evalPair a b (false :: u₁) = evalPair a b (true :: u₂) →
            a.length < b.length →
            ∃ z : List α, ∃ m n : ℕ, a = z.wordPow m ∧ b = z.wordPow n := by
          intro a b ha hle u₁ u₂ hhead hlt
          simp only [evalPair_cons, Bool.false_eq_true, ↓reduceIte] at hhead
          obtain ⟨t, rfl, _⟩ := levi_of_length_le hhead hlt.le
          have hexp : evalPair a t ((false :: u₁).flatMap expandStep) =
              evalPair a t ((true :: u₂).flatMap expandStep) := by
            rw [← evalPair_append_right, ← evalPair_append_right]
            simpa only [evalPair_cons, Bool.false_eq_true, ↓reduceIte] using hhead
          have hne_exp : (false :: u₁).flatMap expandStep ≠ (true :: u₂).flatMap expandStep :=
            fun h ↦ Bool.noConfusion (List.cons.inj (expandCode_injective h)).1
          have hltN : a.length + t.length < N := by
            have := List.length_pos_of_ne_nil ha; simp only [List.length_append] at hle; omega
          obtain ⟨z, m, n, rfl, rfl⟩ :=
            ih (a.length + t.length) hltN a t le_rfl ⟨_, _, hne_exp, hexp⟩
          exact ⟨z, m, m + n, rfl, (List.wordPow_add z m n).symm⟩
        obtain ⟨u₁, u₂, hhead⟩ := hdiff
        rcases lt_trichotomy x.length y.length with hlt | heq | hgt
        · exact hstep x y hx hlen u₁ u₂ hhead hlt
        · simp only [evalPair_cons, Bool.false_eq_true, ↓reduceIte] at hhead
          have htake := congrArg (List.take x.length) hhead
          rw [List.take_left, heq, List.take_left] at htake
          exact ⟨x, 1, 1, (List.wordPow_one x).symm, htake.symm.trans (List.wordPow_one x).symm⟩
        · have hsw : evalPair y x (false :: u₂.map Bool.not) =
              evalPair y x (true :: u₁.map Bool.not) := by
            have h1 : (false :: u₂.map Bool.not) = (true :: u₂).map Bool.not := rfl
            have h2 : (true :: u₁.map Bool.not) = (false :: u₁).map Bool.not := rfl
            rw [h1, h2, ← evalPair_swap, ← evalPair_swap, hhead]
          obtain ⟨z, m, n, hy_eq, hx_eq⟩ :=
            hstep y x hy (by rw [Nat.add_comm]; exact hlen) (u₂.map Bool.not) (u₁.map Bool.not)
              hsw hgt
          exact ⟨z, n, m, hx_eq, hy_eq⟩

/-- **Two-generator Defect Theorem**: `evalPair x y : List Bool → List α` fails to be injective
if and only if `x` and `y` are powers of a common word `z : List α`. -/
theorem twoWordDefect_nonfree_singleGenerator {x y : List α} :
    (∃ w₁ w₂ : List Bool, w₁ ≠ w₂ ∧ evalPair x y w₁ = evalPair x y w₂) ↔
      ∃ z : List α, ∃ m n : ℕ, x = z.wordPow m ∧ y = z.wordPow n := by
  constructor
  · exact twoWordDefect_forward (x.length + y.length) x y le_rfl
  · rintro ⟨z, m, n, rfl, rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨[], [false], by decide, by simp⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨[], [true], by decide, by simp⟩
      · refine ⟨List.replicate n false, List.replicate m true, fun h ↦ ?_, ?_⟩
        · have hhd := congrArg List.head? h
          obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
          rw [List.replicate_succ, List.replicate_succ] at hhd
          simp at hhd
        · simp only [evalPair_replicate_false, evalPair_replicate_true, ← List.wordPow_mul,
            Nat.mul_comm]

/-- Equivalence between two-generator non-injectivity, common root powers, and commutation
`x ++ y = y ++ x`. -/
theorem twoWordDefect_comm_iff {x y : List α} :
    (∃ w₁ w₂ : List Bool, w₁ ≠ w₂ ∧ evalPair x y w₁ = evalPair x y w₂) ↔
      x ++ y = y ++ x :=
  twoWordDefect_nonfree_singleGenerator.trans leviLemma_commutingWords_commonRootPower.symm

/-- `FreeMonoid.lift` on `{false ↦ x, true ↦ y}` maps `w : FreeMonoid Bool` to the word
`evalPair x.toList y.toList w.toList`. -/
theorem toList_lift_pair (x y : FreeMonoid α) (w : FreeMonoid Bool) :
    (FreeMonoid.lift (fun b : Bool => if b then y else x) w).toList =
      evalPair x.toList y.toList w.toList := by
  rw [FreeMonoid.lift_apply, FreeMonoid.toList_prod, evalPair_def]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun b _ ↦ ?_
  cases b <;> rfl

/-- Two-generator Defect Theorem in `FreeMonoid α`: `FreeMonoid.lift (fun b => if b then y else x)`
fails to be injective if and only if `x` and `y` are powers of a common `z : FreeMonoid α`. -/
theorem not_injective_lift_pair_iff {x y : FreeMonoid α} :
    ¬ Function.Injective (FreeMonoid.lift (fun b : Bool => if b then y else x)) ↔
      ∃ z : FreeMonoid α, ∃ m n : ℕ, x = z ^ m ∧ y = z ^ n := by
  have hinj_iff :
      (¬ Function.Injective (FreeMonoid.lift (fun b : Bool => if b then y else x))) ↔
        (∃ w₁ w₂ : List Bool,
          w₁ ≠ w₂ ∧ evalPair x.toList y.toList w₁ = evalPair x.toList y.toList w₂) := by
    constructor
    · intro hnot
      rw [Function.Injective] at hnot
      push Not at hnot
      obtain ⟨u₁, u₂, heq, hne⟩ := hnot
      exact ⟨u₁.toList, u₂.toList, fun hl ↦ hne (FreeMonoid.ext_iff.mpr hl),
        by rw [← toList_lift_pair, ← toList_lift_pair, heq]⟩
    · rintro ⟨w₁, w₂, hne, hev⟩ hinj
      apply hne
      have heq : FreeMonoid.lift (fun b : Bool => if b then y else x) (FreeMonoid.ofList w₁) =
          FreeMonoid.lift (fun b : Bool => if b then y else x) (FreeMonoid.ofList w₂) := by
        apply FreeMonoid.ext_iff.mpr
        rw [toList_lift_pair, toList_lift_pair, FreeMonoid.toList_ofList,
          FreeMonoid.toList_ofList]
        exact hev
      simpa using congrArg FreeMonoid.toList (hinj heq)
  rw [hinj_iff, twoWordDefect_comm_iff, ← commuting_freeMonoid_iff, FreeMonoid.ext_iff,
    FreeMonoid.toList_mul, FreeMonoid.toList_mul]

/-- `FreeMonoid.lift (fun b : Bool => if b then y else x)` fails to be injective if and only if
`x * y = y * x`. -/
theorem not_injective_lift_pair_iff_comm {x y : FreeMonoid α} :
    ¬ Function.Injective (FreeMonoid.lift (fun b : Bool => if b then y else x)) ↔
      x * y = y * x := by
  rw [not_injective_lift_pair_iff, ← commuting_freeMonoid_iff]

/-- For distinct elements `x ≠ y` in `FreeMonoid α`, `{x, y}` is a variable-length code if and
only if `FreeMonoid.lift (fun b : Bool => if b then y else x)` is injective. -/
theorem isCode_pair_iff_lift_injective_of_ne {x y : FreeMonoid α} (hxy : x ≠ y) :
    FreeMonoid.IsCode ({x, y} : Set (FreeMonoid α)) ↔
      Function.Injective (FreeMonoid.lift (fun b : Bool => if b then y else x)) := by
  rw [FreeMonoid.isCode_iff_lift_injective]
  have hex : ∃ e : Bool ≃ ({x, y} : Set (FreeMonoid α)),
      ∀ b : Bool, (e b : FreeMonoid α) = if b then y else x := by
    classical
    refine ⟨{
      toFun := fun b =>
        Bool.rec ⟨x, Set.mem_insert x {y}⟩ ⟨y, Set.mem_insert_of_mem x rfl⟩ b
      invFun := fun z => if z.1 = x then false else true
      left_inv := fun b => by cases b <;> simp [hxy.symm]
      right_inv := fun ⟨z, hz⟩ => by
        rcases Set.mem_insert_iff.mp hz with rfl | hz'
        · simp
        · obtain rfl := Set.mem_singleton_iff.mp hz'
          simp [hxy.symm] }, fun b ↦ by cases b <;> rfl⟩
  obtain ⟨e, he⟩ := hex
  have hcomp :
      (FreeMonoid.lift (Subtype.val : ({x, y} : Set (FreeMonoid α)) → FreeMonoid α)).comp
          (FreeMonoid.freeMonoidCongr e).toMonoidHom =
        FreeMonoid.lift (fun b : Bool => if b then y else x) := by
    apply FreeMonoid.hom_eq
    intro b
    simp [he]
  have hbi : Function.Bijective (FreeMonoid.freeMonoidCongr e) :=
    (FreeMonoid.freeMonoidCongr e).bijective
  refine ⟨fun hinj ↦ ?_, fun hinj a b hab ↦ ?_⟩
  · rw [← hcomp]
    exact hinj.comp hbi.injective
  · obtain ⟨a', rfl⟩ := hbi.surjective a
    obtain ⟨b', rfl⟩ := hbi.surjective b
    have heq' : FreeMonoid.lift (fun b : Bool => if b then y else x) a' =
        FreeMonoid.lift (fun b : Bool => if b then y else x) b' := by
      simpa [← hcomp] using hab
    rw [hinj heq']

/-- For distinct `x ≠ y` in `FreeMonoid α`, `{x, y}` fails to be a code iff `x` and `y` are
powers of a common element `z : FreeMonoid α`. -/
theorem not_isCode_pair_iff_of_ne {x y : FreeMonoid α} (hxy : x ≠ y) :
    ¬ FreeMonoid.IsCode ({x, y} : Set (FreeMonoid α)) ↔
      ∃ z : FreeMonoid α, ∃ m n : ℕ, x = z ^ m ∧ y = z ^ n := by
  rw [isCode_pair_iff_lift_injective_of_ne hxy, not_injective_lift_pair_iff]

/-- For distinct `x ≠ y` in `FreeMonoid α`, `{x, y}` is a code iff `x * y ≠ y * x`. -/
theorem isCode_pair_iff_not_comm_of_ne {x y : FreeMonoid α} (hxy : x ≠ y) :
    FreeMonoid.IsCode ({x, y} : Set (FreeMonoid α)) ↔ x * y ≠ y * x := by
  rw [← not_iff_not, not_not, isCode_pair_iff_lift_injective_of_ne hxy,
    not_injective_lift_pair_iff_comm]

/-- Complete characterization of binary codes `{x, y} : Set (FreeMonoid α)`: `{x, y}` is a code
if and only if `x * y ≠ y * x` or (`x = y` and `x ≠ 1`). -/
theorem isCode_pair_iff {x y : FreeMonoid α} :
    FreeMonoid.IsCode ({x, y} : Set (FreeMonoid α)) ↔ x * y ≠ y * x ∨ (x = y ∧ x ≠ 1) := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [Set.pair_eq_singleton]
    refine ⟨fun hx ↦ Or.inr ⟨rfl, fun h1 ↦ FreeMonoid.one_notMem_of_isCode hx (h1 ▸ rfl)⟩, ?_⟩
    rintro (h | ⟨_, hx1⟩)
    · exact absurd rfl h
    · exact FreeMonoid.isCode_singleton hx1
  · refine ⟨fun h ↦ Or.inl ((isCode_pair_iff_not_comm_of_ne hxy).mp h), ?_⟩
    rintro (h | ⟨rfl, _⟩)
    · exact (isCode_pair_iff_not_comm_of_ne hxy).mpr h
    · exact absurd rfl hxy

end DefectTheorem

/-! ### Fine–Wilf periodicity theorem, universal sharpness, and Fibonacci/Sturmian witnesses -/

section FineWilfSharpness

/-- **Fine–Wilf periodicity theorem** for bounded periods: if `w : List α` has bounded periods
`p` and `q` and `p + q - Nat.gcd p q ≤ w.length`, then `Nat.gcd p q` is a bounded period of `w`.
-/
theorem fineWilf_gcdPeriod {α : Type*} {w : List α} {p q : ℕ} (hp : w.HasBoundedPeriod p)
    (hq : w.HasBoundedPeriod q) (hlen : p + q - Nat.gcd p q ≤ w.length) :
    w.HasBoundedPeriod (Nat.gcd p q) :=
  hp.gcd hq hlen

private theorem exists_coloring_of_edges (V : ℕ) (edges : List (Fin V × Fin V)) :
    ∃ c : Fin V → ℕ,
      (∀ e ∈ edges, c e.1 = c e.2) ∧
      V ≤ (Finset.univ.image c).card + edges.length := by
  induction edges with
  | nil =>
    refine ⟨Fin.val, fun _ h ↦ by simp at h, ?_⟩
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_fin]; simp
  | cons e rest ih =>
    obtain ⟨c, hc_eq, hc_card⟩ := ih
    let c' : Fin V → ℕ := fun v ↦ if c v = c e.1 then c e.2 else c v
    refine ⟨c', fun p hp ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp_rest
      · simp only [c', ↓reduceIte]; split_ifs <;> rfl
      · simp only [c', hc_eq p hp_rest]
    · have hsub : (Finset.univ.image c).erase (c e.1) ⊆ Finset.univ.image c' := by
        intro k hk
        have hk_ne : k ≠ c e.1 := (Finset.mem_erase.mp hk).1
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hk).2
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, by simp only [c', hk_ne, ↓reduceIte]⟩
      have hmem : c e.1 ∈ Finset.univ.image c := Finset.mem_image_of_mem c (Finset.mem_univ e.1)
      have herase := Finset.card_erase_add_one hmem
      have hle := Finset.card_le_card hsub
      rw [List.length_cons]
      omega

private theorem exists_non_eqvGen_coloring {V : ℕ} (edges : List (Fin V × Fin V))
    (hcard : edges.length + 2 ≤ V) :
    ∃ (c : Fin V → ℕ) (u₀ v₀ : Fin V),
      (∀ e ∈ edges, c e.1 = c e.2) ∧ c u₀ ≠ c v₀ ∧
      ¬ Relation.EqvGen (fun a b : Fin V => (a, b) ∈ edges) u₀ v₀ := by
  obtain ⟨c, hc_eq, hc_card⟩ := exists_coloring_of_edges V edges
  have h2 : 1 < (Finset.univ.image c).card := by omega
  obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp h2
  obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hk₁
  obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hk₂
  have hinv : ∀ a b : Fin V, Relation.EqvGen (fun x y : Fin V => (x, y) ∈ edges) a b →
    c a = c b := by
    intro a b heqv
    induction heqv with
    | rel x y hxy => exact hc_eq (x, y) hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact ⟨c, u₀, v₀, hc_eq, hne, fun heqv ↦ hne (hinv u₀ v₀ heqv)⟩

private theorem residue_word_hasBoundedPeriod {d L₀ r r₀ : ℕ} {w₀ : Fin L₀ → Bool}
    (hd_pos : 0 < d) (hr0 : 0 < r) (hr_eq : d * r₀ = r) (hr_le : r ≤ d * L₀ + (d - 1))
    (hstep : ∀ i (hi1 : i < L₀) (hi2 : i + r₀ < L₀), w₀ ⟨i, hi1⟩ = w₀ ⟨i + r₀, hi2⟩) :
    let L := d * L₀ + (d - 1)
    let hdiv : ∀ j : ℕ, j < L → j % d = d - 1 → j / d < L₀ := fun j hjL hjmod ↦ by
      have hdm : d * (j / d) + j % d = j := Nat.div_add_mod j d
      rw [hjmod] at hdm
      exact Nat.lt_of_mul_lt_mul_left (by omega : d * (j / d) < d * L₀)
    let w : List Bool := List.ofFn fun j : Fin L =>
      if hj : j.1 % d = d - 1 then w₀ ⟨j.1 / d, hdiv j.1 j.2 hj⟩ else false
    w.HasBoundedPeriod r := by
  intro L hdiv w
  have hw_len : w.length = L := List.length_ofFn
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨hr0, hw_len.symm ▸ hr_le, fun i hi ↦ ?_⟩
  have hi_w : i < w.length := by omega
  simp only [w, List.getElem_ofFn]
  have hmod_eq : (i + r) % d = i % d := by rw [← hr_eq, Nat.add_mul_mod_self_left]
  by_cases hmod : i % d = d - 1
  · have hmod' : (i + r) % d = d - 1 := hmod_eq.trans hmod
    simp only [hmod, hmod', ↓reduceDIte]
    have hdiv1 := hdiv i (hw_len ▸ hi_w) hmod
    have hdiv2 := hdiv (i + r) (hw_len ▸ hi) hmod'
    have hdiv_eq : (i + r) / d = i / d + r₀ := by rw [← hr_eq, Nat.add_mul_div_left i r₀ hd_pos]
    rw [show (⟨(i + r) / d, hdiv2⟩ : Fin L₀) = ⟨i / d + r₀, by omega⟩ from Fin.ext hdiv_eq]
    exact hstep (i / d) hdiv1 (by omega)
  · have hmod' : (i + r) % d ≠ d - 1 := fun h ↦ hmod (hmod_eq.symm.trans h)
    simp [hmod, hmod']

/-- **Universal Fine–Wilf sharpness construction**: for EVERY pair `p, q : ℕ` with `0 < p`,
`0 < q`, `¬ p ∣ q`, and `¬ q ∣ p`, there exists `w : List Bool` of exact length
`p + q - Nat.gcd p q - 1` having both bounded periods `p` and `q` while failing period
`Nat.gcd p q` (and failing `HasBoundedPeriod w (Nat.gcd p q)`). -/
theorem fineWilf_sharpCounterexample_exists {p q : ℕ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hnp : ¬ p ∣ q) (hnq : ¬ q ∣ p) :
    ∃ w : List Bool,
      w.length = p + q - Nat.gcd p q - 1 ∧
      w.HasBoundedPeriod p ∧ w.HasBoundedPeriod q ∧
      ¬ w.HasPeriod (Nat.gcd p q) ∧ ¬ w.HasBoundedPeriod (Nat.gcd p q) := by
  set d := Nat.gcd p q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp0
  have hd_dvd_p : d ∣ p := Nat.gcd_dvd_left p q
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right p q
  set p₀ := p / d
  set q₀ := q / d
  have hp_eq : d * p₀ = p := Nat.mul_div_cancel' hd_dvd_p
  have hq_eq : d * q₀ = q := Nat.mul_div_cancel' hd_dvd_q
  have hcop : Nat.Coprime p₀ q₀ := Nat.coprime_div_gcd_div_gcd hd_pos
  have hp₀_ge : 2 ≤ p₀ := by
    have hpos : 0 < p₀ := Nat.div_pos (Nat.le_of_dvd hp0 hd_dvd_p) hd_pos
    have hne1 : p₀ ≠ 1 := fun h1 ↦ hnp (by rw [← hp_eq, h1, Nat.mul_one]; exact hd_dvd_q)
    omega
  have hq₀_ge : 2 ≤ q₀ := by
    have hpos : 0 < q₀ := Nat.div_pos (Nat.le_of_dvd hq0 hd_dvd_q) hd_pos
    have hne1 : q₀ ≠ 1 := fun h1 ↦ hnq (by rw [← hq_eq, h1, Nat.mul_one]; exact hd_dvd_p)
    omega
  have hpq₀_ne : p₀ ≠ q₀ := fun heq ↦ by
    rw [heq] at hcop
    have h1 := (Nat.coprime_self q₀).mp hcop
    omega
  set L₀ := p₀ + q₀ - 2
  have hL₀_ge : 3 ≤ L₀ := by omega
  let edges₁ : List (Fin L₀ × Fin L₀) :=
    List.ofFn fun i : Fin (q₀ - 2) => (⟨i.1, by omega⟩, ⟨i.1 + p₀, by omega⟩)
  let edges₂ : List (Fin L₀ × Fin L₀) :=
    List.ofFn fun i : Fin (p₀ - 2) => (⟨i.1, by omega⟩, ⟨i.1 + q₀, by omega⟩)
  let edges : List (Fin L₀ × Fin L₀) := edges₁ ++ edges₂
  have hedges_len : edges.length = (q₀ - 2) + (p₀ - 2) := by simp [edges, edges₁, edges₂]
  obtain ⟨c, u₀, v₀, hc_eq, hcu_ne, _⟩ := exists_non_eqvGen_coloring edges (by omega)
  let w₀ : Fin L₀ → Bool := fun k => decide (c k = c u₀)
  have hw₀_p : ∀ i (hi1 : i < L₀) (hi2 : i + p₀ < L₀),
      w₀ ⟨i, hi1⟩ = w₀ ⟨i + p₀, hi2⟩ := fun i hi1 hi2 ↦ by
    have hmem : (⟨i, hi1⟩, ⟨i + p₀, hi2⟩) ∈ edges :=
      List.mem_append_left edges₂ (List.mem_ofFn.mpr ⟨⟨i, by omega⟩, rfl⟩)
    simp only [w₀, hc_eq _ hmem]
  have hw₀_q : ∀ i (hi1 : i < L₀) (hi2 : i + q₀ < L₀),
      w₀ ⟨i, hi1⟩ = w₀ ⟨i + q₀, hi2⟩ := fun i hi1 hi2 ↦ by
    have hmem : (⟨i, hi1⟩, ⟨i + q₀, hi2⟩) ∈ edges :=
      List.mem_append_right edges₁ (List.mem_ofFn.mpr ⟨⟨i, by omega⟩, rfl⟩)
    simp only [w₀, hc_eq _ hmem]
  set L := d * L₀ + (d - 1)
  have hL_eq : L = p + q - d - 1 := by
    have h1 : L + 1 = d * (p₀ + q₀ - 1) := by
      calc L + 1 = d * L₀ + d := by omega
        _ = d * (L₀ + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = d * (p₀ + q₀ - 1) := by rw [show L₀ + 1 = p₀ + q₀ - 1 by omega]
    have h2 : d * (p₀ + q₀ - 1) + d = p + q := by
      calc d * (p₀ + q₀ - 1) + d = d * (p₀ + q₀ - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = d * (p₀ + q₀) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p₀ + q₀)]
        _ = p + q := by rw [Nat.mul_add, hp_eq, hq_eq]
    omega
  have hdiv_lt : ∀ j : ℕ, j < L → j % d = d - 1 → j / d < L₀ := fun j hjL hjmod ↦ by
    have hdm : d * (j / d) + j % d = j := Nat.div_add_mod j d
    rw [hjmod] at hdm
    exact Nat.lt_of_mul_lt_mul_left (by omega : d * (j / d) < d * L₀)
  let w : List Bool :=
    List.ofFn fun j : Fin L =>
      if hj : j.1 % d = d - 1 then w₀ ⟨j.1 / d, hdiv_lt j.1 j.2 hj⟩ else false
  have hw_len : w.length = L := List.length_ofFn
  have hp_le_L : p ≤ L := by have : d * p₀ ≤ d * L₀ := Nat.mul_le_mul_left d (by omega); omega
  have hq_le_L : q ≤ L := by have : d * q₀ ≤ d * L₀ := Nat.mul_le_mul_left d (by omega); omega
  have hd_le_L : d ≤ L := (Nat.le_of_dvd hp0 hd_dvd_p).trans hp_le_L
  have hw_per_p := residue_word_hasBoundedPeriod hd_pos hp0 hp_eq hp_le_L hw₀_p
  have hw_per_q := residue_word_hasBoundedPeriod hd_pos hq0 hq_eq hq_le_L hw₀_q
  have hnot_per_d : ¬ w.HasPeriod d := by
    intro hper
    have hbd : w.HasBoundedPeriod d := ⟨hd_pos, hw_len.symm ▸ hd_le_L, hper⟩
    set j₁ := d * u₀.1 + (d - 1)
    set j₂ := d * v₀.1 + (d - 1)
    have hj₁_lt : j₁ < w.length := by
      have := Nat.mul_le_mul_left d u₀.isLt; rw [Nat.mul_succ] at this; omega
    have hj₂_lt : j₂ < w.length := by
      have := Nat.mul_le_mul_left d v₀.isLt; rw [Nat.mul_succ] at this; omega
    have hj₁_mod : j₁ % d = d - 1 := by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hj₂_mod : j₂ % d = d - 1 := by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hj₁_div : j₁ / d = u₀.1 := by
      rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hj₂_div : j₂ / d = v₀.1 := by
      rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have heq_w := hbd.getElem_eq_of_mod_eq hj₁_lt hj₂_lt (hj₁_mod.trans hj₂_mod.symm)
    simp only [w, List.getElem_ofFn, hj₁_mod, hj₂_mod, ↓reduceDIte] at heq_w
    rw [show (⟨j₁ / d, _⟩ : Fin L₀) = u₀ from Fin.ext hj₁_div,
      show (⟨j₂ / d, _⟩ : Fin L₀) = v₀ from Fin.ext hj₂_div] at heq_w
    simp only [w₀] at heq_w
    have hcv : c v₀ = c u₀ := of_decide_eq_true (by simpa using heq_w.symm)
    exact hcu_ne hcv.symm
  exact ⟨w, hw_len.trans hL_eq, hw_per_p, hw_per_q, hnot_per_d, fun hbd ↦ hnot_per_d hbd.hasPeriod⟩

/-- **Fine–Wilf theorem paired with universal sharpness**: combines the positive Fine–Wilf
periodicity theorem over any alphabet `α : Type u` with the universal length-`p + q - gcd p q - 1`
counterexample for all non-dividing `p, q > 0`. -/
theorem fineWilf_gcdPeriod_sharpBound_pAddQSubGcd.{u} :
    (∀ {α : Type u} {w : List α} {p q : ℕ},
      w.HasBoundedPeriod p → w.HasBoundedPeriod q →
      p + q - Nat.gcd p q ≤ w.length → w.HasBoundedPeriod (Nat.gcd p q)) ∧
    (∀ {p q : ℕ}, 0 < p → 0 < q → ¬ p ∣ q → ¬ q ∣ p →
      ∃ w : List Bool,
        w.length = p + q - Nat.gcd p q - 1 ∧
        w.HasBoundedPeriod p ∧ w.HasBoundedPeriod q ∧
        ¬ w.HasBoundedPeriod (Nat.gcd p q)) := by
  refine ⟨fun hp hq hlen ↦ hp.gcd hq hlen, fun hp0 hq0 hnp hnq ↦ ?_⟩
  obtain ⟨w, hlen, hp, hq, _, hbd⟩ := fineWilf_sharpCounterexample_exists hp0 hq0 hnp hnq
  exact ⟨w, hlen, hp, hq, hbd⟩

/-- Finite Fibonacci words over `Bool`: `F₀ = []`, `F₁ = [1]`, `F₂ = [0]`,
`F_{n+3} = F_{n+2} ++ F_{n+1}`. -/
def fibWord : ℕ → List Bool
  | 0 => []
  | 1 => [true]
  | 2 => [false]
  | n + 3 => fibWord (n + 2) ++ fibWord (n + 1)

/-- Auxiliary central Fibonacci sequence `U_n` of length `Nat.fib (n + 3) - 2`. -/
def fibCentralAux : ℕ → List Bool
  | 0 => []
  | 1 => [false]
  | n + 2 => fibWord (n + 3) ++ fibCentralAux (n + 1)

/-- The `n`-th central Fibonacci/Sturmian word `fibCentralWord n = fibCentralAux (n + 2)` of
length `Nat.fib (n + 3) + Nat.fib (n + 4) - 2`. -/
def fibCentralWord (n : ℕ) : List Bool :=
  fibCentralAux (n + 2)

theorem fibWord_def (n : ℕ) :
    fibWord n = match n with
      | 0 => [] | 1 => [true] | 2 => [false]
      | k + 3 => fibWord (k + 2) ++ fibWord (k + 1) := by
  rcases n with _ | _ | _ | k <;> rfl

theorem fibCentralWord_def (n : ℕ) : fibCentralWord n = fibCentralAux (n + 2) := (rfl)

@[simp] theorem fibWord_zero : fibWord 0 = [] := by simp [fibWord]

@[simp] theorem fibWord_one : fibWord 1 = [true] := by simp [fibWord]

@[simp] theorem fibWord_two : fibWord 2 = [false] := by simp [fibWord]

@[simp] theorem fibWord_add_three (n : ℕ) :
    fibWord (n + 3) = fibWord (n + 2) ++ fibWord (n + 1) := by rw [fibWord]

@[simp] theorem length_fibWord (n : ℕ) : (fibWord n).length = Nat.fib n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    rw [fibWord_add_three, List.length_append, length_fibWord (k + 2), length_fibWord (k + 1)]
    conv_rhs => rw [show k + 3 = (k + 1) + 2 by omega, Nat.fib_add_two]
    rw [Nat.add_comm]

@[simp] theorem length_fibCentralAux (n : ℕ) :
    (fibCentralAux n).length = Nat.fib (n + 3) - 2 := by
  match n with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have hle : 2 ≤ Nat.fib (k + 4) := (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))
    have hfib : Nat.fib (k + 2 + 3) = Nat.fib (k + 3) + Nat.fib (k + 4) := by
      rw [show k + 2 + 3 = (k + 3) + 2 by omega, Nat.fib_add_two]
    simp only [fibCentralAux, List.length_append, length_fibWord, length_fibCentralAux (k + 1)]
    have h4 : Nat.fib (k + 1 + 3) = Nat.fib (k + 4) := rfl
    omega

@[simp] theorem length_fibCentralWord (n : ℕ) :
    (fibCentralWord n).length = Nat.fib (n + 3) + Nat.fib (n + 4) - 2 := by
  rw [fibCentralWord, length_fibCentralAux, show n + 2 + 3 = (n + 3) + 2 by omega,
    Nat.fib_add_two]

private def fibTail (n : ℕ) : List Bool :=
  if n % 2 = 0 then [false, true] else [true, false]

private theorem fibTail_reverse (n : ℕ) : (fibTail n).reverse = fibTail (n + 1) := by
  simp only [fibTail]
  rw [Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private theorem fibTail_add_two (n : ℕ) : fibTail (n + 2) = fibTail n := by
  simp [fibTail]

private theorem fibWord_almost_comm (n : ℕ) :
    fibWord (n + 2) ++ fibWord (n + 1) = fibCentralAux n ++ fibTail n ∧
      fibWord (n + 1) ++ fibWord (n + 2) = fibCentralAux n ++ (fibTail n).reverse := by
  match n with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have ih1 := fibWord_almost_comm (k + 1)
    refine ⟨?_, ?_⟩
    · calc fibWord (k + 4) ++ fibWord (k + 3)
          = fibWord (k + 3) ++ (fibWord (k + 2) ++ fibWord (k + 3)) := List.append_assoc _ _ _
        _ = fibWord (k + 3) ++ (fibCentralAux (k + 1) ++ (fibTail (k + 1)).reverse) := by
            rw [ih1.2]
        _ = fibCentralAux (k + 2) ++ fibTail (k + 2) := by
            rw [← List.append_assoc, fibTail_reverse]; rfl
    · calc fibWord (k + 3) ++ fibWord (k + 4)
          = fibWord (k + 3) ++ (fibCentralAux (k + 1) ++ fibTail (k + 1)) := by
              rw [fibWord_add_three (k + 1), ih1.1]
        _ = fibCentralAux (k + 2) ++ (fibTail (k + 2)).reverse := by
            rw [← List.append_assoc, fibTail_reverse (k + 2),
              show k + 2 + 1 = k + 1 + 2 by omega, fibTail_add_two (k + 1)]; rfl

private theorem fibCentralAux_prefix_fibWord (n : ℕ) :
    fibCentralAux n <+: fibWord (n + 3) := by
  rw [fibWord_add_three, (fibWord_almost_comm n).1]
  exact List.prefix_append _ _

private theorem fibCentralAux_prefix_add_two (n : ℕ) :
    fibCentralAux n <+: fibCentralAux (n + 2) :=
  (fibCentralAux_prefix_fibWord n).trans (List.prefix_append _ _)

private theorem fibCentralAux_succ_eq (m : ℕ) :
    fibCentralAux (m + 1) = fibWord (m + 2) ++ fibCentralAux m := by
  cases m <;> rfl

private theorem fibCentralAux_prefix_succ (n : ℕ) :
    fibCentralAux n <+: fibCentralAux (n + 1) := by
  rcases n with _ | _ | m
  · exact List.nil_prefix
  · decide
  · change fibWord (m + 3) ++ fibCentralAux (m + 1) <+:
      fibWord (m + 4) ++ fibCentralAux (m + 2)
    rw [fibCentralAux_succ_eq m, fibWord_add_three (m + 1)]
    obtain ⟨r, hr⟩ := fibCentralAux_prefix_add_two m
    exact ⟨r, by simp only [List.append_assoc, hr]⟩

/-- The `n`-th central Fibonacci word `fibCentralWord n` has bounded period `Nat.fib (n + 3)`. -/
theorem fibCentralWord_hasBoundedPeriod_left (n : ℕ) :
    (fibCentralWord n).HasBoundedPeriod (Nat.fib (n + 3)) := by
  have hp1 : 1 ≤ Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
  have hlen_w := length_fibCentralWord n
  have hfib4 : 2 ≤ Nat.fib (n + 4) := (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))
  refine List.hasBoundedPeriod_iff_take_eq_drop.mpr ⟨hp1, by omega, ?_⟩
  have hdrop : (fibCentralWord n).drop (Nat.fib (n + 3)) = fibCentralAux (n + 1) := by
    change (fibWord (n + 3) ++ fibCentralAux (n + 1)).drop (Nat.fib (n + 3)) =
      fibCentralAux (n + 1)
    rw [← length_fibWord (n + 3), List.drop_left]
  have hsub_len :
      (fibCentralWord n).length - Nat.fib (n + 3) = (fibCentralAux (n + 1)).length := by
    rw [hlen_w, length_fibCentralAux, show n + 1 + 3 = n + 4 by omega]; omega
  rw [hdrop, hsub_len]
  exact (List.prefix_iff_eq_take.mp (fibCentralAux_prefix_succ (n + 1))).symm

/-- The `n`-th central Fibonacci word `fibCentralWord n` has bounded period `Nat.fib (n + 4)`. -/
theorem fibCentralWord_hasBoundedPeriod_right (n : ℕ) :
    (fibCentralWord n).HasBoundedPeriod (Nat.fib (n + 4)) := by
  cases n with
  | zero =>
    change ([false, true, false] : List Bool).HasBoundedPeriod (Nat.fib 4)
    rw [show Nat.fib 4 = 3 by decide]
    exact List.hasBoundedPeriod_length (by decide)
  | succ m =>
    have hq1 : 1 ≤ Nat.fib (m + 5) := Nat.fib_pos.mpr (by omega)
    have hlen_w := length_fibCentralWord (m + 1)
    have hfib4 : 3 ≤ Nat.fib (m + 4) :=
      (by decide : 3 ≤ Nat.fib 4).trans (Nat.fib_mono (by omega))
    have hle_len : Nat.fib (m + 5) ≤ (fibCentralWord (m + 1)).length := by
      rw [hlen_w]; change Nat.fib (m + 5) ≤ Nat.fib (m + 4) + Nat.fib (m + 5) - 2; omega
    have hdecomp : fibCentralWord (m + 1) = fibWord (m + 5) ++ fibCentralAux (m + 1) := by
      change fibWord (m + 4) ++ (fibWord (m + 3) ++ fibCentralAux (m + 1)) =
        (fibWord (m + 4) ++ fibWord (m + 3)) ++ fibCentralAux (m + 1)
      exact (List.append_assoc _ _ _).symm
    refine List.hasBoundedPeriod_iff_take_eq_drop.mpr ⟨hq1, hle_len, ?_⟩
    have hdrop : (fibCentralWord (m + 1)).drop (Nat.fib (m + 5)) = fibCentralAux (m + 1) := by
      rw [hdecomp, ← length_fibWord (m + 5), List.drop_left]
    have hsub_len :
        (fibCentralWord (m + 1)).length - Nat.fib (m + 5) = (fibCentralAux (m + 1)).length := by
      rw [hlen_w, length_fibCentralAux]
      change Nat.fib (m + 4) + Nat.fib (m + 5) - 2 - Nat.fib (m + 5) = Nat.fib (m + 4) - 2
      omega
    have hpref : fibCentralAux (m + 1) <+: fibCentralWord (m + 1) :=
      (fibCentralAux_prefix_succ (m + 1)).trans (fibCentralAux_prefix_succ (m + 2))
    rw [hdrop, hsub_len]
    exact (List.prefix_iff_eq_take.mp hpref).symm

/-- Every `fibCentralWord n` starts with `[false, true, false]` and hence fails bounded period `1`.
-/
theorem fibCentralWord_not_hasBoundedPeriod_one (n : ℕ) :
    ¬ (fibCentralWord n).HasBoundedPeriod 1 := by
  have hpref0 : fibCentralWord 0 <+: fibCentralWord n := by
    induction n with
    | zero => exact List.prefix_rfl
    | succ k ih => exact ih.trans (fibCentralAux_prefix_succ (k + 2))
  obtain ⟨t, ht⟩ := hpref0
  have h01 : fibCentralWord n = false :: true :: false :: t := by rw [← ht]; rfl
  rw [h01]
  intro h1
  have heq := h1.getElem_eq_add (i := 0) (by simp)
  simp at heq

private theorem fibCentralAux_reverse (k : ℕ) : (fibCentralAux k).reverse = fibCentralAux k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    have h1 : fibCentralAux (m + 2) =
        fibCentralAux m ++ fibTail m ++ fibCentralAux (m + 1) := by
      change fibWord (m + 3) ++ fibCentralAux (m + 1) = _
      rw [fibWord_add_three, (fibWord_almost_comm m).1]
    have h2 : fibCentralAux (m + 2) =
        fibCentralAux (m + 1) ++ (fibTail m).reverse ++ fibCentralAux m := by
      conv_lhs => rw [fibCentralAux_succ_eq (m + 1), fibWord_add_three, fibCentralAux_succ_eq m]
      calc (fibWord (m + 2) ++ fibWord (m + 1)) ++ (fibWord (m + 2) ++ fibCentralAux m)
          = fibWord (m + 2) ++ ((fibWord (m + 1) ++ fibWord (m + 2)) ++ fibCentralAux m) := by
              simp only [List.append_assoc]
        _ = fibWord (m + 2) ++ ((fibCentralAux m ++ (fibTail m).reverse) ++ fibCentralAux m) := by
              rw [(fibWord_almost_comm m).2]
        _ = fibCentralAux (m + 1) ++ (fibTail m).reverse ++ fibCentralAux m := by
              simp only [List.append_assoc, fibCentralAux_succ_eq]
    calc (fibCentralAux (m + 2)).reverse
        = (fibCentralAux m ++ fibTail m ++ fibCentralAux (m + 1)).reverse := by rw [h1]
      _ = (fibCentralAux (m + 1)).reverse ++ (fibTail m).reverse ++
            (fibCentralAux m).reverse := by simp [List.reverse_append, List.append_assoc]
      _ = fibCentralAux (m + 1) ++ (fibTail m).reverse ++ fibCentralAux m := by
          rw [fibCentralAux_reverse (m + 1), fibCentralAux_reverse m]
      _ = fibCentralAux (m + 2) := h2.symm

/-- Every central Fibonacci word `fibCentralWord n` is a palindrome. -/
theorem fibCentralWord_palindrome (n : ℕ) : (fibCentralWord n).Palindrome :=
  List.Palindrome.of_reverse_eq (fibCentralAux_reverse (n + 2))

/-- **Explicit Fibonacci/Sturmian Fine–Wilf sharpness family**: for every `n : ℕ`,
`fibCentralWord n` has exact length
`Nat.fib (n + 3) + Nat.fib (n + 4) - Nat.gcd (Nat.fib (n + 3)) (Nat.fib (n + 4)) - 1`,
admits bounded periods `Nat.fib (n + 3)` and `Nat.fib (n + 4)`, and fails bounded period
`Nat.gcd (Nat.fib (n + 3)) (Nat.fib (n + 4)) = 1`. -/
theorem fineWilf_fibonacci_sharpness (n : ℕ) :
    (fibCentralWord n).length =
      Nat.fib (n + 3) + Nat.fib (n + 4) -
        Nat.gcd (Nat.fib (n + 3)) (Nat.fib (n + 4)) - 1 ∧
      (fibCentralWord n).HasBoundedPeriod (Nat.fib (n + 3)) ∧
      (fibCentralWord n).HasBoundedPeriod (Nat.fib (n + 4)) ∧
      ¬ (fibCentralWord n).HasBoundedPeriod (Nat.gcd (Nat.fib (n + 3)) (Nat.fib (n + 4))) := by
  have hgcd : Nat.gcd (Nat.fib (n + 3)) (Nat.fib (n + 4)) = 1 :=
    (Nat.fib_coprime_fib_succ (n + 3)).gcd_eq_one
  rw [hgcd]
  exact ⟨by rw [length_fibCentralWord]; omega, fibCentralWord_hasBoundedPeriod_left n,
    fibCentralWord_hasBoundedPeriod_right n, fibCentralWord_not_hasBoundedPeriod_one n⟩

/-- Explicit `n = 1` Fibonacci/Christoffel witness: `fibCentralWord 1` equals
`[false, true, false, false, true, false]` and coincides with `List.centralWord 5 3`. -/
theorem fibCentralWord_one_eq :
    fibCentralWord 1 = [false, true, false, false, true, false] ∧
      fibCentralWord 1 = List.centralWord (Nat.fib 5) (Nat.fib 4) := by
  decide

/-- Concrete Fine–Wilf sharpness witness `[0, 1, 0, 0, 1, 0] : List (Fin 2)` for periods `3` and
`5`. -/
theorem fineWilf_witness_010010_fin2 :
    ([0, 1, 0, 0, 1, 0] : List (Fin 2)).length = 3 + 5 - Nat.gcd 3 5 - 1 ∧
      ([0, 1, 0, 0, 1, 0] : List (Fin 2)).HasBoundedPeriod 3 ∧
      ([0, 1, 0, 0, 1, 0] : List (Fin 2)).HasBoundedPeriod 5 ∧
      ¬ ([0, 1, 0, 0, 1, 0] : List (Fin 2)).HasBoundedPeriod (Nat.gcd 3 5) := by
  decide

end FineWilfSharpness

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Positive witness for Levi's equidivisibility lemma and unique overlap on `List Bool`. -/
private theorem levi_positive_witness :
    ([false, true] : List Bool) ++ [true, false, true] = [false, true, true] ++ [false, true] ∧
      ∃! t : List Bool,
        (([false, true, true] : List Bool) = [false, true] ++ t ∧
          ([true, false, true] : List Bool) = t ++ [false, true]) ∨
        (([false, true] : List Bool) = [false, true, true] ++ t ∧
          ([false, true] : List Bool) = t ++ [true, false, true]) :=
  ⟨rfl, levi_unique_overlap (x := [false, true]) (y := [true, false, true])
    (u := [false, true, true]) (v := [false, true]) rfl⟩

/-- Negative witness for Levi's lemma: `[false, true] ++ [true] ≠ [true] ++ [false, true]` admits
no valid overlap split. -/
private theorem levi_negative_witness :
    ([false, true] : List Bool) ++ [true] ≠ [true] ++ [false, true] ∧
      ¬ ((∃ t : List Bool,
            ([true] : List Bool) = [false, true] ++ t ∧ [true] = t ++ [false, true]) ∨
          (∃ t : List Bool,
            ([false, true] : List Bool) = [true] ++ t ∧ [false, true] = t ++ [true])) :=
  ⟨by decide, fun h ↦ by have h' := levi_append_eq_append_iff.mpr h; revert h'; decide⟩

/-- Positive witness for commutation and primitive exponent: `[false, true]` and
`[false, true, false, true]` commute with primitive exponent `1` and `2`. -/
private theorem commutingWords_positive_witness :
    ([false, true] : List Bool) ++ [false, true, false, true] =
      [false, true, false, true] ++ [false, true] ∧
      primitiveExponent ([false, true] : List Bool) = 1 ∧
      primitiveExponent ([false, true, false, true] : List Bool) = 2 := by
  have hp : ([false, true] : List Bool).IsPrimitive := by
    refine List.isPrimitive_iff.mpr ⟨by decide, fun d hd0 hdl hrot ↦ ?_⟩
    rcases d with _ | _ | _ <;> [omega; (revert hrot; decide); simp at hdl]
  refine ⟨rfl, primitiveExponent_of_isPrimitive hp, ?_⟩
  rw [show ([false, true, false, true] : List Bool) = ([false, true] : List Bool).wordPow 2 by
    simp [List.wordPow_succ, List.wordPow_zero]]
  exact primitiveExponent_wordPow_of_isPrimitive hp (k := 2) (by decide)

/-- Negative witness for commutation: `[false, true]` and `[true, false]` do not commute and
admit no common root power. -/
private theorem commutingWords_negative_witness :
    ([false, true] : List Bool) ++ [true, false] ≠ [true, false] ++ [false, true] ∧
      ¬ ∃ z : List Bool, ∃ m n : ℕ,
        ([false, true] : List Bool) = z.wordPow m ∧ ([true, false] : List Bool) = z.wordPow n :=
  ⟨by decide, fun h ↦ by
    have hcomm := leviLemma_commutingWords_commonRootPower.mpr h
    revert hcomm; decide⟩

/-- Positive witness for three-word conjugacy (`k = 2`, `u = [false]`, `v = [true]`). -/
private theorem conjugateWords_positive_witness :
    ([false, true] : List Bool) ++ [false, true, false, true, false] =
      [false, true, false, true, false] ++ [true, false] ∧
      ([false, true] : List Bool) ~r [true, false] :=
  ⟨rfl, ⟨1, by decide⟩⟩

/-- Negative conjugacy witness: `[false, true]` and `[false, false]` are not conjugate. -/
private theorem conjugateWords_negative_witness :
    ¬ ([false, true] : List Bool) ~r [false, false] ∧
      ¬ ∃ z : List Bool, ([false, true] : List Bool) ++ z = z ++ [false, false] := by
  have hnot_rot : ¬ ([false, true] : List Bool) ~r [false, false] := fun h ↦ by
    have hc := h.perm.count_eq true
    simp at hc
  exact ⟨hnot_rot, fun hz ↦ hnot_rot (isRotated_iff_exists_conjugate.mpr hz)⟩

/-- Positive 2-word code witness: `{of false, of false * of true}` is a code and its
`evalPair` map is injective. -/
private theorem twoWordCode_positive_witness :
    FreeMonoid.IsCode
        ({FreeMonoid.of false, FreeMonoid.of false * FreeMonoid.of true} :
          Set (FreeMonoid Bool)) ∧
      Function.Injective (evalPair ([false] : List Bool) [false, true]) := by
  have hnc : FreeMonoid.of false * (FreeMonoid.of false * FreeMonoid.of true) ≠
      (FreeMonoid.of false * FreeMonoid.of true) * FreeMonoid.of false :=
    fun h ↦ by have ht := congrArg FreeMonoid.toList h; revert ht; decide
  have hne : (FreeMonoid.of false : FreeMonoid Bool) ≠
      FreeMonoid.of false * FreeMonoid.of true :=
    fun h ↦ by have ht := congrArg FreeMonoid.toList h; revert ht; decide
  have hinj : Function.Injective (evalPair ([false] : List Bool) [false, true]) := by
    intro w₁ w₂ hev
    by_contra hne_w
    have hcomm := twoWordDefect_comm_iff.mp ⟨w₁, w₂, hne_w, hev⟩
    revert hcomm; decide
  exact ⟨(isCode_pair_iff_not_comm_of_ne hne).mpr hnc, hinj⟩

/-- Negative 2-word code witness: `{of true ^ 2, of true ^ 3}` fails to be a code, exhibited
explicitly by `evalPair [true, true] [true, true, true] [false, false, false] = ... [true, true]`.
-/
private theorem twoWordCode_negative_witness :
    ¬ FreeMonoid.IsCode
        ({FreeMonoid.of true ^ 2, FreeMonoid.of true ^ 3} : Set (FreeMonoid Bool)) ∧
      ([false, false, false] : List Bool) ≠ [true, true] ∧
      evalPair ([true, true] : List Bool) [true, true, true] [false, false, false] =
        evalPair ([true, true] : List Bool) [true, true, true] [true, true] := by
  have hne : (FreeMonoid.of true ^ 2 : FreeMonoid Bool) ≠ FreeMonoid.of true ^ 3 := fun h ↦ by
    have ht := congrArg (fun z : FreeMonoid Bool => z.toList.length) h
    simp [FreeMonoid.toList_mul, pow_succ] at ht
  refine ⟨?_, by decide, by decide⟩
  rw [not_isCode_pair_iff_of_ne hne]
  exact ⟨FreeMonoid.of true, 2, 3, rfl, rfl⟩

/-- Non-coprime Fine–Wilf sharpness witness for `(p, q) = (4, 6)` (`gcd 4 6 = 2`): length
`4 + 6 - 2 - 1 = 7` admits periods `4` and `6` while failing period `2`. -/
theorem fineWilf_noncoprime_witness_four_six :
    ([false, true, false, false, false, true, false] : List Bool).length =
      4 + 6 - Nat.gcd 4 6 - 1 ∧
      ([false, true, false, false, false, true, false] : List Bool).HasBoundedPeriod 4 ∧
      ([false, true, false, false, false, true, false] : List Bool).HasBoundedPeriod 6 ∧
      ¬ ([false, true, false, false, false, true, false] : List Bool).HasBoundedPeriod
        (Nat.gcd 4 6) := by
  decide

end Witnesses

end PaperLib.Combinatorics.Words
