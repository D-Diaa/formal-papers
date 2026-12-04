module

public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Data.Int.Interval

import PaperLib.Combinatorics.Additive.IntegerSumset.Affine
import Mathlib.Tactic.Ring

/-!
# Multifold Minkowski Sumset Bounds

This module establishes multifold iterated sumset and product-set cardinality lower bounds via
iterated Cauchy–Davenport, together with sharp interval attainment in `ℤ` and `ZMod p`.

1. **Ordered cancellative and torsion-free multifold bounds**: iterating Cauchy–Davenport yields
   `h * #A - h + 1 ≤ #(A ^ h)` (and additively `h * #A - h + 1 ≤ #(h • A)`) for every nonempty
   finset `A` and `h : ℕ` in a linearly ordered cancellative monoid or a torsion-free group.
2. **Integer intervals**: exact natural-number cardinality equality
   `#(h • Icc a b) = h * #(Icc a b) - h + 1` for `a ≤ b` (in particular `h * k - h + 1` on
   `[1, k]`), using `PaperLib.Finset.nsmul_Icc_int` from
   `PaperLib.Combinatorics.Additive.IntegerSumset.Affine`.
3. **Prime fields `ZMod p`**: iterating `ZMod.cauchy_davenport` gives
   `min p (h * #A - h + 1) ≤ #(h • A)` for nonempty `A : Finset (ZMod p)`, with equality attained
   for all `1 ≤ k ≤ p` and `h : ℕ` by the image of `Finset.Icc (1 : ℤ) k` in `ZMod p`.

## Main declarations

* `Finset.card_pow_ge_of_linearOrder`, `Finset.card_nsmul_ge_of_linearOrder`: multifold product
  and sumset lower bounds in linearly ordered cancellative monoids.
* `Finset.card_pow_ge_of_isMulTorsionFree`, `Finset.card_nsmul_ge_of_isAddTorsionFree`: multifold
  product and sumset lower bounds in torsion-free groups.
* `Finset.card_nsmul_Icc_int_eq`, `Finset.card_nsmul_Icc_one_int`: sharp cardinality equality for
  multifold sumsets of integer intervals.
* `ZMod.card_nsmul_ge`, `ZMod.card_image_Icc_one`, `ZMod.card_nsmul_image_Icc_one`: multifold
  Cauchy–Davenport bound in `ZMod p` and sharp attainment on modular intervals `[1, k]`.
* `Finset.card_nsmul_ge_witness`, `Finset.card_nsmul_strict_witness`,
  `Finset.card_nsmul_Icc_int_witness`, `ZMod.card_nsmul_strict_witness`,
  `ZMod.card_nsmul_image_Icc_one_witness`: concrete non-vacuity and sharpness witnesses.
-/

public section

open Finset
open scoped Pointwise

namespace Finset

/-! ### Linearly ordered cancellative monoids and torsion-free groups -/

@[to_additive]
private lemma card_pow_ge_of_cauchy {M : Type*} [Monoid M] [DecidableEq M]
    (hcd : ∀ {s t : Finset M}, s.Nonempty → t.Nonempty → #s + #t - 1 ≤ #(s * t))
    {A : Finset M} (hA : A.Nonempty) (h : ℕ) :
    h * #A - h + 1 ≤ #(A ^ h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ]
    have hstep := hcd (hA.pow (n := h)) hA
    have hcard : 1 ≤ #A := hA.card_pos
    have hmul : h ≤ h * #A := Nat.le_mul_of_pos_right h hcard
    rw [Nat.succ_mul]
    omega

/-- Multifold product-set lower bound in a linearly ordered cancellative monoid: for any nonempty
finset `A` and `h : ℕ`, `#(A ^ h) ≥ h * #A - h + 1`. -/
@[to_additive
/-- Multifold Minkowski sumset lower bound in a linearly ordered cancellative additive monoid:
for any nonempty finset `A` and `h : ℕ`, `#(h • A) ≥ h * #A - h + 1`. -/]
theorem card_pow_ge_of_linearOrder {M : Type*} [Monoid M] [LinearOrder M] [IsCancelMul M]
    [MulLeftMono M] [MulRightMono M] [DecidableEq M] {A : Finset M} (hA : A.Nonempty) (h : ℕ) :
    h * #A - h + 1 ≤ #(A ^ h) := by
  refine card_pow_ge_of_cauchy (fun {s t} hs ht ↦ ?_) hA h
  convert cauchy_davenport_mul_of_linearOrder_isCancelMul hs ht

/-- Multifold product-set lower bound in a torsion-free group: for any nonempty finset `A` and
`h : ℕ`, `#(A ^ h) ≥ h * #A - h + 1`. -/
@[to_additive
/-- Multifold Minkowski sumset lower bound in an additive torsion-free group: for any nonempty
finset `A` and `h : ℕ`, `#(h • A) ≥ h * #A - h + 1`. -/]
theorem card_pow_ge_of_isMulTorsionFree {G : Type*} [Group G] [IsMulTorsionFree G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (h : ℕ) :
    h * #A - h + 1 ≤ #(A ^ h) :=
  card_pow_ge_of_cauchy (fun hs ht ↦ cauchy_davenport_of_isMulTorsionFree hs ht) hA h

/-! ### Integer interval sumset tightness in `ℤ` -/

/-- Cardinality of the `h`-fold pointwise sumset of a nonempty integer interval `Finset.Icc a b`,
attaining equality in `Finset.card_nsmul_ge_of_linearOrder`. -/
theorem card_nsmul_Icc_int_eq {a b : ℤ} (hab : a ≤ b) (h : ℕ) :
    #(h • Finset.Icc a b) = h * #(Finset.Icc a b) - h + 1 := by
  rw [PaperLib.Finset.nsmul_Icc_int hab h]
  have hne : (Finset.Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  have hmul : h ≤ h * #(Finset.Icc a b) := Nat.le_mul_of_pos_right h hne.card_pos
  have hle_ab : a ≤ b + 1 := by omega
  have hle_hab : (h : ℤ) * a ≤ (h : ℤ) * b + 1 := by
    have : (h : ℤ) * a ≤ (h : ℤ) * b := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg h)
    omega
  apply (Nat.cast_inj (R := ℤ)).mp
  rw [Int.card_Icc_of_le _ _ hle_hab, Nat.cast_add, Nat.cast_sub hmul, Nat.cast_mul,
    Int.card_Icc_of_le _ _ hle_ab, Nat.cast_one]
  ring

/-- Cardinality of the `h`-fold pointwise sumset of `Finset.Icc (1 : ℤ) k` for `1 ≤ k`,
attaining `h * k - h + 1`. -/
theorem card_nsmul_Icc_one_int {k : ℕ} (hk : 1 ≤ k) (h : ℕ) :
    #(h • Finset.Icc (1 : ℤ) k) = h * k - h + 1 := by
  have hk_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  rw [card_nsmul_Icc_int_eq hk_int h, Int.card_Icc]
  have htoNat : ((k : ℤ) + 1 - 1).toNat = k := by simp
  rw [htoNat]

end Finset

/-! ### Prime fields `ZMod p` -/

namespace ZMod

/-- Multifold Cauchy–Davenport bound in `ZMod p`: for prime `p`, nonempty `A : Finset (ZMod p)`,
and `h : ℕ`, `#(h • A) ≥ min p (h * #A - h + 1)`. -/
theorem card_nsmul_ge {p : ℕ} (hp : p.Prime) {A : Finset (ZMod p)} (hA : A.Nonempty) (h : ℕ) :
    min p (h * #A - h + 1) ≤ #(h • A) := by
  induction h with
  | zero =>
    rw [zero_nsmul, Finset.card_zero, zero_mul, Nat.sub_zero, zero_add]
    exact min_le_right p 1
  | succ k ih =>
    rw [succ_nsmul]
    have hcd := ZMod.cauchy_davenport hp (hA.nsmul (n := k)) hA
    have hcard : 1 ≤ #A := hA.card_pos
    have hmul : k ≤ k * #A := Nat.le_mul_of_pos_right k hcard
    have hsucc : (k + 1) * #A = k * #A + #A := Nat.succ_mul k #A
    refine le_trans ?_ hcd
    rw [hsucc]
    omega

/-- For `[NeZero p]` and `k ≤ p`, the canonical cast `ℤ → ZMod p` maps `Finset.Icc (1 : ℤ) k`
injectively, so its image has cardinality `k`. -/
theorem card_image_Icc_one {p k : ℕ} [NeZero p] (hk : k ≤ p) :
    #((Finset.Icc (1 : ℤ) k).image (Int.cast : ℤ → ZMod p)) = k := by
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod p) (Finset.Icc (1 : ℤ) k) := by
    intro x hx y hy hxy
    simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
    have hsub : (((x - 1 : ℤ) : ZMod p)) = (((y - 1 : ℤ) : ZMod p)) := by
      push_cast
      rw [hxy]
    have hval : ((x - 1 : ℤ) : ZMod p).val = ((y - 1 : ℤ) : ZMod p).val :=
      congrArg ZMod.val hsub
    have hmod : (x - 1) % (p : ℤ) = (y - 1) % (p : ℤ) := by
      rw [← ZMod.val_intCast (n := p) (x - 1), ← ZMod.val_intCast (n := p) (y - 1), hval]
    have hp_int : (k : ℤ) ≤ (p : ℤ) := by exact_mod_cast hk
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    omega
  rw [Finset.card_image_of_injOn hinj, Int.card_Icc]
  simp

/-- Sharp attainment in `ZMod p`: for prime `p`, `1 ≤ k ≤ p`, and `h : ℕ`, the `h`-fold sumset
of the image of `Finset.Icc (1 : ℤ) k` in `ZMod p` has cardinality `min p (h * k - h + 1)`. -/
theorem card_nsmul_image_Icc_one {p k : ℕ} (hp : p.Prime) (hk₁ : 1 ≤ k) (hk₂ : k ≤ p) (h : ℕ) :
    #(h • ((Finset.Icc (1 : ℤ) k).image (Int.cast : ℤ → ZMod p))) = min p (h * k - h + 1) := by
  have hne_z : NeZero p := ⟨hp.ne_zero⟩
  let A : Finset (ZMod p) := (Finset.Icc (1 : ℤ) k).image (Int.cast : ℤ → ZMod p)
  have hIcc_ne : (Finset.Icc (1 : ℤ) k).Nonempty :=
    ⟨1, Finset.left_mem_Icc.mpr (by exact_mod_cast hk₁)⟩
  have hA_ne : A.Nonempty := hIcc_ne.image _
  have hA_card : #A = k := card_image_Icc_one hk₂
  have h_lb : min p (h * k - h + 1) ≤ #(h • A) := by
    simpa [hA_card] using card_nsmul_ge hp hA_ne h
  have h_ub_p : #(h • A) ≤ p := by
    simpa [ZMod.card p] using Finset.card_le_univ (h • A)
  have h_ub_int : #(h • A) ≤ h * k - h + 1 := by
    let f : ℤ →+ ZMod p := (Int.castRingHom (ZMod p)).toAddMonoidHom
    have h_eq : h • A = (h • Finset.Icc (1 : ℤ) k).image f := by
      simpa [A, f] using (Finset.image_nsmul f (Finset.Icc (1 : ℤ) k) h).symm
    rw [h_eq]
    exact Finset.card_image_le.trans_eq (Finset.card_nsmul_Icc_one_int hk₁ h)
  exact le_antisymm (le_min h_ub_p h_ub_int) h_lb

end ZMod

/-! ### Non-vacuity and sharpness witnesses -/

namespace Finset

/-- Non-vacuity and equality witness on the non-contiguous integer progression `{-2, 1, 4}` for
`Finset.card_nsmul_ge_of_linearOrder` and `Finset.card_nsmul_ge_of_isAddTorsionFree`. -/
theorem card_nsmul_ge_witness :
    let A : Finset ℤ := {-2, 1, 4}
    A.Nonempty ∧ #A = 3 ∧
      2 * #A - 2 + 1 ≤ #(2 • A) ∧
      3 * #A - 3 + 1 ≤ #(3 • A) ∧
      #(2 • A) = 2 * #A - 2 + 1 ∧ #(2 • A) = 5 ∧
      #(3 • A) = 3 * #A - 3 + 1 ∧ #(3 • A) = 7 := by
  intro A
  have hne : A.Nonempty := ⟨-2, by simp [A]⟩
  have hlin := card_nsmul_ge_of_linearOrder hne 2
  have htf := card_nsmul_ge_of_isAddTorsionFree hne 3
  refine ⟨hne, by decide, hlin, htf, by decide, by decide, by decide, by decide⟩

/-- Strict-inequality witness in `ℤ` showing that `Finset.card_nsmul_ge_of_linearOrder` is
strict on `{-2, 1, 5}` (not an arithmetic progression). -/
theorem card_nsmul_strict_witness :
    let A : Finset ℤ := {-2, 1, 5}
    A.Nonempty ∧ #A = 3 ∧ 2 * #A - 2 + 1 < #(2 • A) ∧ #(2 • A) = 6 := by
  intro A
  have hne : A.Nonempty := ⟨-2, by simp [A]⟩
  have hlin := card_nsmul_ge_of_linearOrder hne 2
  have hcard : #(2 • A) = 6 := by decide
  have hAcard : #A = 3 := by decide
  exact ⟨hne, hAcard, lt_of_le_of_ne hlin (by omega), hcard⟩

/-- Concrete non-vacuity witness for `PaperLib.Finset.nsmul_Icc_int` and
`Finset.card_nsmul_Icc_int_eq` on `Finset.Icc (-2 : ℤ) 1` at `h = 0` and `h = 3`. -/
theorem card_nsmul_Icc_int_witness :
    (-2 : ℤ) ≤ 1 ∧
      0 • Finset.Icc (-2 : ℤ) 1 = Finset.Icc (0 : ℤ) 0 ∧
      3 • Finset.Icc (-2 : ℤ) 1 = Finset.Icc (-6 : ℤ) 3 ∧
      #(3 • Finset.Icc (-2 : ℤ) 1) = 3 * #(Finset.Icc (-2 : ℤ) 1) - 3 + 1 ∧
      #(3 • Finset.Icc (-2 : ℤ) 1) = 10 := by
  have hab : (-2 : ℤ) ≤ 1 := by omega
  refine ⟨hab, ?_, ?_, card_nsmul_Icc_int_eq hab 3, by decide⟩
  · simpa using PaperLib.Finset.nsmul_Icc_int hab 0
  · simpa using PaperLib.Finset.nsmul_Icc_int hab 3

end Finset

namespace ZMod

/-- Strict-inequality witness in `ZMod 7` showing that `ZMod.card_nsmul_ge` is strict when `A`
is not an arithmetic progression (`A = {0, 1, 3}`). -/
theorem card_nsmul_strict_witness :
    let A : Finset (ZMod 7) := {0, 1, 3}
    Nat.Prime 7 ∧ A.Nonempty ∧ #A = 3 ∧
      min 7 (2 * #A - 2 + 1) < #(2 • A) ∧ #(2 • A) = 6 := by
  intro A
  have hp : Nat.Prime 7 := by decide
  have hne : A.Nonempty := ⟨0, by simp [A]⟩
  have hge := card_nsmul_ge hp hne 2
  have hAcard : #A = 3 := by decide
  have h2card : #(2 • A) = 6 := by decide
  exact ⟨hp, hne, hAcard, lt_of_le_of_ne hge (by omega), h2card⟩

/-- Sharp-attainment witness in `ZMod 7` for `ZMod.card_nsmul_image_Icc_one` on the image of
`Finset.Icc (1 : ℤ) 3`, both below the `p = 7` cap (`h = 2`, cardinality `5 < 7`) and at the
`p = 7` cap (`h = 4`, cardinality `7 = min 7 9`). -/
theorem card_nsmul_image_Icc_one_witness :
    let A : Finset (ZMod 7) := (Finset.Icc (1 : ℤ) 3).image (Int.cast : ℤ → ZMod 7)
    Nat.Prime 7 ∧ #A = 3 ∧
      #(2 • A) = min 7 (2 * 3 - 2 + 1) ∧ #(2 • A) = 5 ∧ 2 * 3 - 2 + 1 < 7 ∧
      #(4 • A) = min 7 (4 * 3 - 4 + 1) ∧ #(4 • A) = 7 ∧ 7 < 4 * 3 - 4 + 1 := by
  intro A
  have hp : Nat.Prime 7 := by decide
  have hcard : #A = 3 := by
    simpa [A] using card_image_Icc_one (p := 7) (k := 3) (by decide)
  have h2 : #(2 • A) = min 7 (2 * 3 - 2 + 1) := by
    simpa [A] using card_nsmul_image_Icc_one (p := 7) (k := 3) hp (by decide) (by decide) 2
  have h4 : #(4 • A) = min 7 (4 * 3 - 4 + 1) := by
    simpa [A] using card_nsmul_image_Icc_one (p := 7) (k := 3) hp (by decide) (by decide) 4
  exact ⟨hp, hcard, h2, by omega, by omega, h4, by omega, by omega⟩

end ZMod
