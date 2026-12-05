/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.Padics.PadicValRat

/-!
# $p$-Adic Order, Lifting-the-Exponent, and Lattice Reduction for Two Logarithms

Reduction from general $g \ge 1$ and positive exponents $(b_1, b_2)$ to the normalized $g = 1$
coprime-exponent regime via cyclic order reduction (`effOrder`), rational $p$-adic LTE, and 2D
$\ell_1$-Minkowski reduction on `ordKernel` with Cramer exponents (`redExpOne`, `redExpTwo`).
-/

@[expose] public section

namespace NumberTheory.DiophantineApproximation.PadicLogReduce

/-- Effective cyclic order divisor $g_0 = \gcd(g, 2)$ at $p = 2$ and $\gcd(g, p - 1)$ otherwise. -/
def effOrder (p g : ℕ) : ℕ := if p = 2 then Nat.gcd g 2 else Nat.gcd g (p - 1)

/-- Positivity, upper bound, and divisibility of `effOrder p g` for prime $p$ and $g \ge 1$. -/
theorem effOrder_bounds {p g : ℕ} (hp : p.Prime) (hg : 1 ≤ g) :
    1 ≤ effOrder p g ∧ effOrder p g ≤ g ∧ effOrder p g ∣ g := by
  unfold effOrder
  split_ifs with hp2
  · exact ⟨Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (by norm_num)),
      Nat.le_of_dvd hg (Nat.gcd_dvd_left g 2), Nat.gcd_dvd_left g 2⟩
  · exact ⟨Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (Nat.sub_ne_zero_of_lt hp.one_lt)),
      Nat.le_of_dvd hg (Nat.gcd_dvd_left g (p - 1)), Nat.gcd_dvd_left g (p - 1)⟩

/-- For odd primes $p \ge 3$ and $g \ge 1$, `effOrder p g` is coprime to $p$ and at most $p - 1$. -/
theorem effOrder_odd_prime {p g : ℕ} (hp : p.Prime) (_hg : 1 ≤ g) (hp3 : 3 ≤ p) :
    Nat.Coprime p (effOrder p g) ∧ effOrder p g ≤ p - 1 := by
  rw [show effOrder p g = Nat.gcd g (p - 1) by simp [effOrder, show p ≠ 2 by omega]]
  have hle : Nat.gcd g (p - 1) ≤ p - 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right g (p - 1))
  have hpos : 0 < Nat.gcd g (p - 1) := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (by omega))
  exact ⟨hp.coprime_iff_not_dvd.mpr fun hdvd ↦ absurd (Nat.le_of_dvd hpos hdvd) (by omega), hle⟩

/-- At $p = 2$ and $g \ge 1$, `effOrder 2 g` is either $1$ or $2$. -/
theorem effOrder_two {g : ℕ} (_hg : 1 ≤ g) : effOrder 2 g = 1 ∨ effOrder 2 g = 2 :=
  (show effOrder 2 g = Nat.gcd g 2 by simp [effOrder]) ▸
    (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right g 2)

/-- Closed ground evaluations of `effOrder` at $(2, 3)$ and $(7, 6)$. -/
theorem effOrder_two_three_and_seven_six : effOrder 2 3 = 1 ∧ effOrder 7 6 = 6 :=
  ⟨by simp [effOrder, show Nat.gcd 3 2 = 1 by norm_num], by simp [effOrder]⟩

private theorem le_padicValRat_finset_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (c : ℤ) (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0 → c ≤ padicValRat p (f i)) (hsum : ∑ i ∈ s, f i ≠ 0) :
    c ≤ padicValRat p (∑ i ∈ s, f i) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hsum
  | @insert a s has ih =>
    rw [Finset.sum_insert has] at hsum ⊢
    if ha0 : f a = 0 then
      rw [ha0, zero_add] at hsum ⊢
      exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hsum
    else if hs0 : ∑ i ∈ s, f i = 0 then
      simpa [hs0] using hf a (Finset.mem_insert_self a s) ha0
    else
      exact (le_min (hf a (Finset.mem_insert_self a s) ha0)
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hs0)).trans
        (padicValRat.min_le_padicValRat_add hsum)

private theorem rat_unit_of_sub_one_pos {p : ℕ} (hp : p.Prime) {q : ℚ}
    (h : q = 1 ∨ 1 ≤ padicValRat p (q - 1)) : q ≠ 0 ∧ padicValRat p q = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  refine h.elim (fun h1 ↦ h1 ▸ ⟨one_ne_zero, padicValRat.one⟩) fun hval ↦ ⟨fun h0 ↦ ?_,
    padicValRat.eq_zero_of_add_eq_one_of_pos (sub_add_cancel 1 q) ?_⟩
  · rw [h0, zero_sub, padicValRat.neg, padicValRat.one] at hval
    omega
  · rw [show 1 - q = -(q - 1) by ring, padicValRat.neg]
    omega

private theorem exists_zmod_unit {p m : ℕ} (hp : p.Prime) {q : ℚ} (hq : q ≠ 0)
    (hv : padicValRat p q = 0) : IsUnit (q.den : ZMod (p ^ m)) ∧ ∃ u : (ZMod (p ^ m))ˣ,
      (u : ZMod (p ^ m)) * (q.den : ZMod (p ^ m)) = (q.num : ZMod (p ^ m)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hn_num, hn_den⟩ := (padicValRat.eq_zero_iff hq).mp hv
  obtain ⟨ud, hud⟩ := (ZMod.isUnit_iff_coprime q.den (p ^ m)).mpr
    ((hp.coprime_iff_not_dvd.mpr hn_den).symm.pow_right m)
  have hu_abs : IsUnit ((q.num.natAbs : ℕ) : ZMod (p ^ m)) :=
    (ZMod.isUnit_iff_coprime q.num.natAbs (p ^ m)).mpr
      ((hp.coprime_iff_not_dvd.mpr hn_num).symm.pow_right m)
  obtain ⟨un, hun⟩ : IsUnit (q.num : ZMod (p ^ m)) :=
    (le_or_gt 0 q.num).elim (fun hnn ↦ by rwa [← Int.natAbs_of_nonneg hnn, Int.cast_natCast])
      fun hneg ↦ by
        rw [show q.num = -((q.num.natAbs : ℕ) : ℤ) by
          linarith [Int.ofNat_natAbs_of_nonpos hneg.le], Int.cast_neg, Int.cast_natCast]
        exact hu_abs.neg
  refine ⟨hud ▸ ud.isUnit, un * ud⁻¹, ?_⟩
  rw [Units.val_mul, hun, ← hud, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

private theorem zmod_unit_eq_one_iff {p m : ℕ} (hp : p.Prime) {q : ℚ} (hq : q ≠ 0)
    (hv : padicValRat p q = 0) {u : (ZMod (p ^ m))ˣ}
    (hu : (u : ZMod (p ^ m)) * (q.den : ZMod (p ^ m)) = (q.num : ZMod (p ^ m))) :
    u = 1 ↔ (q = 1 ∨ (m : ℤ) ≤ padicValRat p (q - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, hndvd_den⟩ := (padicValRat.eq_zero_iff hq).mp hv
  rw [show (u = 1 ↔ (q.num : ZMod (p ^ m)) = (q.den : ZMod (p ^ m))) from
    (Units.ext_iff.trans (by rw [Units.val_one])).trans
      ⟨fun h1 ↦ by simpa [h1] using hu.symm, fun hnd ↦
        (exists_zmod_unit (m := m) hp hq hv).1.mul_right_cancel (by rw [one_mul, hu, hnd])⟩,
    ← sub_eq_zero, ← Int.cast_natCast q.den, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  if hq1 : q = 1 then simp [hq1] else
    rw [or_iff_right hq1]
    have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have heq_div : q - 1 = ((q.num - (q.den : ℤ) : ℤ) : ℚ) / (q.den : ℚ) := by
      nth_rw 1 [← Rat.num_div_den q]
      field_simp [hdenQ]
      push_cast
      ring
    have hnumZ_ne : q.num - (q.den : ℤ) ≠ 0 := fun h0 ↦
      sub_ne_zero.mpr hq1 (by rw [heq_div, h0, Int.cast_zero, zero_div])
    rw [heq_div, padicValRat.div (Int.cast_ne_zero.mpr hnumZ_ne) hdenQ, padicValRat.of_int,
      padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hndvd_den, Nat.cast_zero, sub_zero,
      padicValInt, Int.ofNat_dvd_left, multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hnumZ_ne)]
    exact_mod_cast Iff.rfl

private theorem zmod_unit_mul {p m : ℕ} (hp : p.Prime) {x y : ℚ} (hx : x ≠ 0)
    (hvx : padicValRat p x = 0) (hy : y ≠ 0) (hvy : padicValRat p y = 0) {ux uy : (ZMod (p ^ m))ˣ}
    (hux : (ux : ZMod (p ^ m)) * (x.den : ZMod (p ^ m)) = (x.num : ZMod (p ^ m)))
    (huy : (uy : ZMod (p ^ m)) * (y.den : ZMod (p ^ m)) = (y.num : ZMod (p ^ m))) :
    (((ux * uy : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) * ((x * y).den : ZMod (p ^ m)) =
      ((x * y).num : ZMod (p ^ m)) := by
  have hrat_eq : ((x * y).num : ℚ) / ((x * y).den : ℚ) =
      ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    rw [Rat.num_div_den (x * y)]
    nth_rw 1 [← Rat.num_div_den x]
    nth_rw 1 [← Rat.num_div_den y]
    push_cast
    ring
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (x * y).den_nz)
    (Nat.cast_ne_zero.mpr (mul_ne_zero x.den_nz y.den_nz))] at hrat_eq
  have hcrossM := congrArg (fun z : ℤ ↦ (z : ZMod (p ^ m)))
    (show (x * y).num * (x.den * y.den : ℕ) = x.num * y.num * (x * y).den by exact_mod_cast hrat_eq)
  push_cast at hcrossM
  rw [← hux, ← huy] at hcrossM
  rw [Units.val_mul]
  exact ((exists_zmod_unit (m := m) hp hx hvx).1.mul
    (exists_zmod_unit (m := m) hp hy hvy).1).mul_right_cancel (by linear_combination -hcrossM)

private theorem zmod_unit_pow {p m : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ≠ 0)
    (hvx : padicValRat p x = 0) {ux : (ZMod (p ^ m))ˣ}
    (hux : (ux : ZMod (p ^ m)) * (x.den : ZMod (p ^ m)) = (x.num : ZMod (p ^ m))) (n : ℕ) :
    (((ux ^ n : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) * ((x ^ n).den : ZMod (p ^ m)) =
      ((x ^ n).num : ZMod (p ^ m)) := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => simp
  | succ n ih => exact pow_succ ux n ▸ pow_succ x n ▸
      zmod_unit_mul hp (pow_ne_zero n hx) (by rw [padicValRat.pow, hvx, mul_zero]) hx hvx ih hux

private theorem zmod_unit_zpow {p m : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ≠ 0)
    (hvx : padicValRat p x = 0) {ux : (ZMod (p ^ m))ˣ}
    (hux : (ux : ZMod (p ^ m)) * (x.den : ZMod (p ^ m)) = (x.num : ZMod (p ^ m))) (k : ℤ) :
    (((ux ^ k : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) * ((x ^ k).den : ZMod (p ^ m)) =
      ((x ^ k).num : ZMod (p ^ m)) := by
  have : Fact p.Prime := ⟨hp⟩
  induction k using Int.negInduction with
  | nat n => simpa only [zpow_natCast] using zmod_unit_pow hp hx hvx hux n
  | neg ih n =>
    obtain ⟨_, uy, huy⟩ := exists_zmod_unit (m := m) hp (zpow_ne_zero (-(n : ℤ)) hx)
      (by rw [padicValRat.zpow, hvx, mul_zero])
    have hprod := zmod_unit_mul hp (zpow_ne_zero (n : ℤ) hx)
      (by rw [padicValRat.zpow, hvx, mul_zero]) (zpow_ne_zero (-(n : ℤ)) hx)
      (by rw [padicValRat.zpow, hvx, mul_zero]) (ih n) huy
    rw [← zpow_add₀ hx, add_neg_cancel, zpow_zero] at hprod
    rwa [← show uy = ux ^ (-(n : ℤ)) by
      rw [zpow_neg, ← eq_inv_of_mul_eq_one_right (Units.ext (by simpa using hprod))]]

private theorem zmod_units_pow_ord {p m : ℕ} (hp : p.Prime) (hm : m = if p = 2 then 2 else 1)
    (u : (ZMod (p ^ m))ˣ) : u ^ (if p = 2 then 2 else p - 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hpow : u ^ Nat.card (ZMod (p ^ m))ˣ = 1 := pow_card_eq_one'
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hpow
  by_cases hp2 : p = 2
  · subst hp2
    obtain rfl : m = 2 := by simp [hm]
    rw [Nat.totient_prime_pow_succ Nat.prime_two 1] at hpow
    simpa using hpow
  · obtain rfl : m = 1 := by simp [hm, hp2]
    rw [Nat.totient_prime_pow_succ hp 0, pow_zero, one_mul] at hpow
    simpa [hp2] using hpow

private theorem ord_pow_effOrder_raw {p g : ℕ} (hp : p.Prime) (_hg : 1 ≤ g) {α : ℚ} (hα : α ≠ 0)
    (hv : padicValRat p α = 0)
    (hord : α ^ g = 1 ∨ (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (α ^ g - 1)) :
    α ^ effOrder p g = 1 ∨
      (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (α ^ effOrder p g - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmZ : ((if p = 2 then 2 else 1 : ℕ) : ℤ) = if p = 2 then 2 else 1 :=
    if h : p = 2 then by simp [h] else by simp [h]
  rw [← hmZ] at hord ⊢
  obtain ⟨_, u, hu⟩ := exists_zmod_unit (m := if p = 2 then 2 else 1) hp hα hv
  have hug : u ^ g = 1 := (zmod_unit_eq_one_iff hp (pow_ne_zero g hα)
    (by rw [padicValRat.pow, hv, mul_zero]) (zmod_unit_pow hp hα hv hu g)).mpr hord
  have heff_eq : effOrder p g = Nat.gcd g (if p = 2 then 2 else p - 1) :=
    if h : p = 2 then by simp [effOrder, h] else by simp [effOrder, h]
  exact (zmod_unit_eq_one_iff hp (pow_ne_zero _ hα) (by rw [padicValRat.pow, hv, mul_zero])
    (zmod_unit_pow hp hα hv hu (effOrder p g))).mp (heff_eq ▸ orderOf_dvd_iff_pow_eq_one.mp
      (Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hug)
        (orderOf_dvd_iff_pow_eq_one.mpr (zmod_units_pow_ord hp rfl u))))

/-- Order reduction at odd primes $p \ge 3$: preserves $\alpha^{g_0} \ne 1$ and $v_p \ge 1$. -/
theorem padicValRat_pow_effOrder_odd {p g : ℕ} (hp : p.Prime) (hg : 1 ≤ g) (hp3 : 3 ≤ p) {α : ℚ}
    (hα : α ≠ 0) (hv : padicValRat p α = 0) (hg_ne : α ^ g - 1 ≠ 0)
    (hord : 1 ≤ padicValRat p (α ^ g - 1)) :
    α ^ effOrder p g - 1 ≠ 0 ∧ 1 ≤ padicValRat p (α ^ effOrder p g - 1) := by
  obtain ⟨_, _, q, hq⟩ := effOrder_bounds hp hg
  have hg0_ne : α ^ effOrder p g - 1 ≠ 0 := fun h0 ↦
    hg_ne (by rw [hq, pow_mul, sub_eq_zero.mp h0, one_pow, sub_self])
  have hp2 : p ≠ 2 := by omega
  exact ⟨hg0_ne, by simpa [hp2] using (ord_pow_effOrder_raw hp hg hα hv
    (Or.inr (by simpa [hp2] using hord))).resolve_left fun h1 ↦ hg0_ne (sub_eq_zero.mpr h1)⟩

/-- Order reduction at $p = 2$: preserves $\alpha^{g_0} \ne 1$ and $v_2 \ge 2$. -/
theorem padicValRat_pow_effOrder_two {g : ℕ} (hg : 1 ≤ g) {α : ℚ} (hα : α ≠ 0)
    (hv : padicValRat 2 α = 0) (hg_ne : α ^ g - 1 ≠ 0) (hord : 2 ≤ padicValRat 2 (α ^ g - 1)) :
    α ^ effOrder 2 g - 1 ≠ 0 ∧ 2 ≤ padicValRat 2 (α ^ effOrder 2 g - 1) := by
  obtain ⟨_, _, q, hq⟩ := effOrder_bounds Nat.prime_two hg
  have hg0_ne : α ^ effOrder 2 g - 1 ≠ 0 := fun h0 ↦
    hg_ne (by rw [hq, pow_mul, sub_eq_zero.mp h0, one_pow, sub_self])
  exact ⟨hg0_ne, by simpa using (ord_pow_effOrder_raw Nat.prime_two hg hα hv
    (Or.inr (by simpa using hord))).resolve_left fun h1 ↦ hg0_ne (sub_eq_zero.mpr h1)⟩

/-- Paired Bugeaud--Laurent order reduction from $g$ to `effOrder p g` for $p$-adic units. -/
theorem effOrder_pair_preserve {p g : ℕ} (hp : p.Prime) (hg : 1 ≤ g) {α₁ α₂ : ℚ}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hv₁ : padicValRat p α₁ = 0) (hv₂ : padicValRat p α₂ = 0)
    (hne₁ : α₁ ^ g - 1 ≠ 0) (hne₂ : α₂ ^ g - 1 ≠ 0)
    (hodd : 3 ≤ p → 1 ≤ padicValRat p (α₁ ^ g - 1) ∧ 1 ≤ padicValRat p (α₂ ^ g - 1))
    (heven : p = 2 → 2 ≤ padicValRat 2 (α₁ ^ g - 1) ∧ 2 ≤ padicValRat 2 (α₂ ^ g - 1)) :
    (3 ≤ p → 1 ≤ padicValRat p (α₁ ^ effOrder p g - 1) ∧
      1 ≤ padicValRat p (α₂ ^ effOrder p g - 1)) ∧
    (p = 2 → 2 ≤ padicValRat 2 (α₁ ^ effOrder 2 g - 1) ∧
      2 ≤ padicValRat 2 (α₂ ^ effOrder 2 g - 1)) := by
  refine ⟨fun hp3 ↦ ⟨(padicValRat_pow_effOrder_odd hp hg hp3 hα₁ hv₁ hne₁ (hodd hp3).1).2,
    (padicValRat_pow_effOrder_odd hp hg hp3 hα₂ hv₂ hne₂ (hodd hp3).2).2⟩, fun hp2 ↦ ?_⟩
  subst hp2
  exact ⟨(padicValRat_pow_effOrder_two hg hα₁ hv₁ hne₁ (heven rfl).1).2,
    (padicValRat_pow_effOrder_two hg hα₂ hv₂ hne₂ (heven rfl).2).2⟩

private theorem one_le_ordBound (p : ℕ) : (1 : ℤ) ≤ if p = 2 then 2 else 1 :=
  if h : p = 2 then by simp [h] else by simp [h]

private theorem ordPred_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : x = 1 ∨ (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (x - 1))
    (hy : y = 1 ∨ (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (y - 1)) :
    x * y = 1 ∨ (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (x * y - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hy_u := rat_unit_of_sub_one_pos hp (hy.imp id (one_le_ordBound p).trans)
  refine hx.elim (fun h1 ↦ by rwa [h1, one_mul]) fun hxv ↦
    hy.elim (fun h1 ↦ Or.inr (by rwa [h1, mul_one])) fun hyv ↦ ?_
  if hxy1 : x * y = 1 then exact Or.inl hxy1 else
    right
    have hx1_ne : x - 1 ≠ 0 := fun h0 ↦ by
      have hv := (one_le_ordBound p).trans hxv
      rw [h0, padicValRat.zero] at hv
      omega
    have hxy_sub : x * y - 1 = (x - 1) * y + (y - 1) := by ring
    rw [hxy_sub]
    exact (le_min (by rwa [padicValRat.mul hx1_ne hy_u.1, hy_u.2, add_zero]) hyv).trans
      (padicValRat.min_le_padicValRat_add (hxy_sub ▸ sub_ne_zero.mpr hxy1))

private theorem ordPred_inv {p : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : x = 1 ∨ (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (x - 1)) :
    x⁻¹ = 1 ∨ (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (x⁻¹ - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hx_u := rat_unit_of_sub_one_pos hp (hx.imp id (one_le_ordBound p).trans)
  refine hx.elim (fun h1 ↦ by simp [h1]) fun hxv ↦
    if hx1' : x⁻¹ = 1 then Or.inl hx1' else Or.inr ?_
  have hx_ne1 : x - 1 ≠ 0 := fun h0 ↦ hx1' (by rw [sub_eq_zero.mp h0, inv_one])
  rwa [show x⁻¹ - 1 = -(x - 1) * x⁻¹ by
      field_simp [hx_u.1]
      ring,
    padicValRat.mul (neg_ne_zero.mpr hx_ne1) (inv_ne_zero hx_u.1), padicValRat.neg, padicValRat.inv,
    hx_u.2, neg_zero, add_zero]

private theorem ordPred_pow {p : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : x = 1 ∨ (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (x - 1)) :
    ∀ n : ℕ, x ^ n = 1 ∨ (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (x ^ n - 1)
  | 0 => Or.inl (pow_zero x)
  | n + 1 => pow_succ x n ▸ ordPred_mul hp (ordPred_pow hp hx n) hx

/-- Dividing positive exponents $b_1, b_2 \ge 1$ by $\gcd(b_1, b_2)$ yields coprime quotients. -/
theorem coprime_exp_bounds {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) :
    1 ≤ b₁ / Nat.gcd b₁ b₂ ∧ 1 ≤ b₂ / Nat.gcd b₁ b₂ ∧
      Nat.Coprime (b₁ / Nat.gcd b₁ b₂) (b₂ / Nat.gcd b₁ b₂) :=
  let hd_pos := Nat.gcd_pos_of_pos_left b₂ hb₁
  ⟨Nat.div_pos (Nat.le_of_dvd hb₁ (Nat.gcd_dvd_left b₁ b₂)) hd_pos,
    Nat.div_pos (Nat.le_of_dvd hb₂ (Nat.gcd_dvd_right b₁ b₂)) hd_pos,
    Nat.coprime_div_gcd_div_gcd hd_pos⟩

/-- Exact $p$-primary and coprime factorization $b_i = p^k d_0 c_i$ with $p \nmid d_0$. -/
theorem coprime_exp_decomp {p b₁ b₂ : ℕ} (hp : p.Prime) (hb₁ : 1 ≤ b₁) (_hb₂ : 1 ≤ b₂) :
    ¬ p ∣ (Nat.gcd b₁ b₂ / p ^ padicValNat p (Nat.gcd b₁ b₂)) ∧
      b₁ = p ^ padicValNat p (Nat.gcd b₁ b₂) *
        (Nat.gcd b₁ b₂ / p ^ padicValNat p (Nat.gcd b₁ b₂)) * (b₁ / Nat.gcd b₁ b₂) ∧
      b₂ = p ^ padicValNat p (Nat.gcd b₁ b₂) *
        (Nat.gcd b₁ b₂ / p ^ padicValNat p (Nat.gcd b₁ b₂)) * (b₂ / Nat.gcd b₁ b₂) := by
  have : Fact p.Prime := ⟨hp⟩
  set d := Nat.gcd b₁ b₂
  have hd_ne : d ≠ 0 := (Nat.gcd_pos_of_pos_left b₂ hb₁).ne'
  have hd0_mul : p ^ padicValNat p d * (d / p ^ padicValNat p d) = d :=
    Nat.mul_div_cancel' (Nat.padicValNat_def ▸ pow_multiplicity_dvd p d)
  refine ⟨fun ⟨m, hm⟩ ↦ pow_succ_multiplicity_not_dvd (p := p) hd_ne
    ⟨m, by rw [← Nat.padicValNat_def, pow_succ, mul_assoc, ← hm, hd0_mul]⟩,
    hd0_mul.symm ▸ (Nat.mul_div_cancel' (Nat.gcd_dvd_left b₁ b₂)).symm,
    hd0_mul.symm ▸ (Nat.mul_div_cancel' (Nat.gcd_dvd_right b₁ b₂)).symm⟩

private theorem padicValRat_pow_dvd_le {p e n : ℕ} (hp : p.Prime) {u : ℚ} (_hu : u ≠ 0)
    (hv : padicValRat p u = 0) (hdvd : e ∣ n) (hne : u ^ n - 1 ≠ 0) :
    padicValRat p (u ^ e - 1) ≤ padicValRat p (u ^ n - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, rfl⟩ := hdvd
  rw [show u ^ (e * q) - 1 = (∑ i ∈ Finset.range q, (u ^ e) ^ i) * (u ^ e - 1) from
    pow_mul u e q ▸ (geom_sum_mul (u ^ e) q).symm] at hne ⊢
  obtain ⟨hsum_ne, hue_ne⟩ := mul_ne_zero_iff.mp hne
  rw [padicValRat.mul hsum_ne hue_ne]
  linarith [le_padicValRat_finset_sum hp 0 (Finset.range q) (fun i ↦ (u ^ e) ^ i)
    (fun i _ _ ↦ by rw [padicValRat.pow, padicValRat.pow, hv, mul_zero, mul_zero]) hsum_ne]

private theorem padicValRat_pow_coprime_eq {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hndvd : ¬ p ∣ n) {u : ℚ} (hu : u ≠ 0) (hv : padicValRat p u = 0) (hu1 : u ≠ 1)
    (hord : 1 ≤ padicValRat p (u - 1)) :
    u ^ n ≠ 1 ∧ padicValRat p (u ^ n - 1) = padicValRat p (u - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set S : ℚ := ∑ i ∈ Finset.range n, u ^ i
  have hn_val : padicValRat p (n : ℚ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne_val : S ≠ 0 ∧ padicValRat p S = 0 := by
    if hdiff0 : S - (n : ℚ) = 0 then exact sub_eq_zero.mp hdiff0 ▸ ⟨hnQ, hn_val⟩ else
      have hSn : S - (n : ℚ) = ∑ i ∈ Finset.range n, (u ^ i - 1) := by
        simp [S, Finset.sum_sub_distrib]
      have hpos_diff := hSn ▸ le_padicValRat_finset_sum hp 1 _ _
        (fun i _ hi ↦ hord.trans (by simpa using padicValRat_pow_dvd_le hp hu hv (one_dvd i) hi))
        (hSn ▸ hdiff0)
      have hS_ne : S ≠ 0 := fun hS0 ↦ by simp [hS0, padicValRat.neg, hn_val] at hpos_diff
      have hvS := padicValRat.add_eq_of_lt (p := p) (q := (n : ℚ)) (r := S - (n : ℚ))
        ((add_sub_cancel (n : ℚ) S).symm ▸ hS_ne) hnQ hdiff0 (by omega)
      rw [add_sub_cancel, hn_val] at hvS
      exact ⟨hS_ne, hvS⟩
  have hfac : u ^ n - 1 = S * (u - 1) := (geom_sum_mul u n).symm
  refine ⟨fun h1 ↦ mul_ne_zero hS_ne_val.1 (sub_ne_zero.mpr hu1) (hfac ▸ sub_eq_zero.mpr h1), ?_⟩
  rw [hfac, padicValRat.mul hS_ne_val.1 (sub_ne_zero.mpr hu1), hS_ne_val.2, zero_add]

private theorem padicValRat_pow_prime_eq {p : ℕ} (hp : p.Prime) {u : ℚ} (hu1 : u ≠ 1)
    (hord : (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (u - 1)) :
    u ^ p ≠ 1 ∧ padicValRat p (u ^ p - 1) = padicValRat p (u - 1) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set t : ℚ := u - 1
  have ht : t ≠ 0 := sub_ne_zero.mpr hu1
  set f : ℤ := padicValRat p t
  have hf1 : 1 ≤ f := (one_le_ordBound p).trans hord
  have hpt_ne : (p : ℚ) * t ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) ht
  have hpt_val : padicValRat p ((p : ℚ) * t) = f + 1 := by
    rw [padicValRat.mul (Nat.cast_ne_zero.mpr hp.ne_zero) ht, padicValRat.self hp.one_lt]
    omega
  have hp2_le := hp.two_le
  set R : ℚ := ∑ j ∈ Finset.Ico 2 (p + 1), (p.choose j : ℚ) * t ^ j
  have hbinom : u ^ p - 1 = (p : ℚ) * t + R := by
    rw [show u = t + 1 by simp [t], add_pow,
      show Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
      Nat.choose_one_right, R]
    rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (t ^ j) (p.choose j : ℚ)]
    ring
  have hterm_ge : ∀ j ∈ Finset.Ico 2 (p + 1), (p.choose j : ℚ) * t ^ j ≠ 0 →
      f + 2 ≤ padicValRat p ((p.choose j : ℚ) * t ^ j) := fun j hj hne_j ↦ by
    rw [Finset.mem_Ico] at hj
    obtain ⟨hc_ne, htj_ne⟩ := mul_ne_zero_iff.mp hne_j
    rw [padicValRat.mul hc_ne htj_ne, padicValRat.pow, show padicValRat p t = f from rfl]
    if hjp : j < p then
      have hmc :=
        one_le_multiplicity_of_dvd (by exact_mod_cast hc_ne) (hp.dvd_choose_self (by omega) hjp)
      rw [padicValRat.of_nat]
      nlinarith [show (1 : ℤ) ≤ (multiplicity p (p.choose j) : ℤ) by exact_mod_cast hmc,
        show (2 : ℤ) ≤ (j : ℤ) by exact_mod_cast hj.1]
    else
      rw [show j = p by omega, Nat.choose_self, Nat.cast_one, padicValRat.one, zero_add]
      by_cases hp2 : p = 2
      · subst hp2
        have hf2 : 2 ≤ f := by simpa using hord
        omega
      · nlinarith [show (3 : ℤ) ≤ (p : ℤ) by exact_mod_cast (by omega : 3 ≤ p)]
  if hR0 : R = 0 then
    exact ⟨fun h1 ↦ hpt_ne (by linarith [hbinom, hR0]), by simpa [hbinom, hR0] using hpt_val⟩
  else
    have hlt : padicValRat p ((p : ℚ) * t) < padicValRat p R := by
      linarith [le_padicValRat_finset_sum hp (f + 2) _ _ hterm_ge hR0]
    have hsum_ne : (p : ℚ) * t + R ≠ 0 := fun h0 ↦ hlt.ne (by
      simpa only [padicValRat.neg] using congrArg (padicValRat p) (eq_neg_of_add_eq_zero_left h0))
    have hv_sum := padicValRat.add_eq_of_lt hsum_ne hpt_ne hR0 hlt
    rw [← hbinom] at hsum_ne hv_sum
    exact ⟨fun h1 ↦ hsum_ne (sub_eq_zero.mpr h1), hv_sum.trans hpt_val⟩

/-- Rational $p$-adic Lifting the Exponent (LTE) for a principal unit $u \in \mathbb{Q}^\times$. -/
theorem padicValRat_pow_prime_pow_sub_one {p k d₀ : ℕ} (hp : p.Prime) (hd₀ : 1 ≤ d₀)
    (hndvd : ¬ p ∣ d₀) {u : ℚ} (hu : u ≠ 0) (hv : padicValRat p u = 0) (hu1 : u ≠ 1)
    (hord : (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (u - 1)) :
    u ^ (p ^ k * d₀) ≠ 1 ∧
      padicValRat p (u ^ (p ^ k * d₀) - 1) = padicValRat p (u - 1) + (k : ℤ) := by
  obtain ⟨hud0_ne1, hud0_val⟩ := padicValRat_pow_coprime_eq hp hd₀ hndvd hu hv hu1
    ((one_le_ordBound p).trans hord)
  suffices hpk : ∀ m : ℕ, (u ^ d₀) ^ (p ^ m) ≠ 1 ∧
      padicValRat p ((u ^ d₀) ^ (p ^ m) - 1) = padicValRat p (u ^ d₀ - 1) + (m : ℤ) by
    rw [mul_comm (p ^ k) d₀, pow_mul]
    exact ⟨(hpk k).1, (hpk k).2.trans (by rw [hud0_val])⟩
  intro m
  induction m with
  | zero => simp [hud0_ne1]
  | succ m ih =>
    obtain ⟨hstep_ne, hstep_val⟩ := padicValRat_pow_prime_eq hp ih.1
      (by linarith [ih.2, show (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (u ^ d₀ - 1) from
        hud0_val ▸ hord])
    rw [pow_succ, pow_mul]
    exact ⟨hstep_ne, by rw [hstep_val, ih.2, Nat.cast_succ, add_assoc]⟩

private theorem zmod_unit_pow_prime_pow_odd {p : ℕ} (hp : p.Prime) (k : ℕ)
    (z : (ZMod (p ^ 1))ˣ) : z ^ (p ^ k) = z := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  have hcard : Nat.card (ZMod (p ^ 1))ˣ = p - 1 := by
    rw [pow_one, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  induction k with
  | zero => simp
  | succ m ihm =>
    rw [pow_succ p m, pow_mul, ihm]
    have hpow : z ^ Nat.card (ZMod (p ^ 1))ˣ = 1 := pow_card_eq_one'
    rw [hcard] at hpow
    rw [← show z ^ (p - 1) * z = z ^ p from
      pow_succ z (p - 1) ▸ congrArg (z ^ ·) (Nat.sub_add_cancel hp.pos), hpow, one_mul]

private theorem lte_ratio_odd {p k d₀ N : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hd₀ : 1 ≤ d₀)
    (hndvd : ¬ p ∣ d₀) (hN : 1 ≤ N) {W : ℚ} (hW : W ≠ 0) (hvW : padicValRat p W = 0)
    (hW_ne1 : ∀ m : ℕ, 1 ≤ m → W ^ m ≠ 1) (hWN : 1 ≤ padicValRat p (W ^ N - 1))
    (hWd : 1 ≤ padicValRat p (W ^ (p ^ k * d₀) - 1)) :
    padicValRat p (W ^ (p ^ k * d₀) - 1) ≤ padicValRat p (W ^ N - 1) + (k : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, uW, huW⟩ := exists_zmod_unit (m := 1) hp hW hvW
  have huW_pow_one : ∀ m : ℕ, 1 ≤ padicValRat p (W ^ m - 1) → uW ^ m = 1 := fun m hm ↦
    (zmod_unit_eq_one_iff hp (pow_ne_zero m hW) (by rw [padicValRat.pow, hvW, mul_zero])
      (zmod_unit_pow hp hW hvW huW m)).mpr (Or.inr (by simpa using hm))
  have huW_d0 : uW ^ d₀ = 1 := by
    simpa [mul_comm, pow_mul, zmod_unit_pow_prime_pow_odd hp k (uW ^ d₀)] using
      huW_pow_one (p ^ k * d₀) hWd
  set e := Nat.gcd d₀ N
  have he_pos : 1 ≤ e := Nat.gcd_pos_of_pos_left N hd₀
  have hWe_ord : 1 ≤ padicValRat p (W ^ e - 1) := by
    simpa using ((zmod_unit_eq_one_iff hp (pow_ne_zero e hW)
      (by rw [padicValRat.pow, hvW, mul_zero]) (zmod_unit_pow hp hW hvW huW e)).mp
      (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr huW_d0)
        (orderOf_dvd_iff_pow_eq_one.mpr (huW_pow_one N hWN))))).resolve_left (hW_ne1 e he_pos)
  have hlte := (padicValRat_pow_prime_pow_sub_one (k := k) hp
    (Nat.div_pos (Nat.le_of_dvd hd₀ (Nat.gcd_dvd_left d₀ N)) he_pos)
    (fun hq ↦ hndvd (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₀ N) ▸ dvd_mul_of_dvd_right hq e))
    (pow_ne_zero e hW) (by rw [padicValRat.pow, hvW, mul_zero]) (hW_ne1 e he_pos)
    (by simpa [show p ≠ 2 by omega] using hWe_ord)).2
  rw [← pow_mul, mul_left_comm e (p ^ k) (d₀ / e),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d₀ N)] at hlte
  linarith [padicValRat_pow_dvd_le hp hW hvW (Nat.gcd_dvd_right d₀ N)
    (sub_ne_zero.mpr (hW_ne1 N hN))]

private theorem lte_ratio_two_odd_exp {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hndvd : ¬ 2 ∣ d₀) {W : ℚ}
    (hW : W ≠ 0) (hvW : padicValRat 2 W = 0) (hW_ne1 : W ≠ 1)
    (hWd0 : 2 ≤ padicValRat 2 (W ^ d₀ - 1)) :
    2 ≤ padicValRat 2 (W - 1) ∧ padicValRat 2 (W ^ d₀ - 1) = padicValRat 2 (W - 1) := by
  obtain ⟨_, uW, huW⟩ := exists_zmod_unit (m := 2) Nat.prime_two hW hvW
  have huWd0 : uW ^ d₀ = 1 := (zmod_unit_eq_one_iff Nat.prime_two (pow_ne_zero d₀ hW)
    (by rw [padicValRat.pow, hvW, mul_zero])
    (zmod_unit_pow Nat.prime_two hW hvW huW d₀)).mpr (Or.inr (by simpa using hWd0))
  have hcop : Nat.gcd d₀ 2 = 1 := ((Nat.dvd_prime Nat.prime_two).mp
    (Nat.gcd_dvd_right d₀ 2)).resolve_right fun h2 ↦ hndvd (h2 ▸ Nat.gcd_dvd_left d₀ 2)
  have huW1 : uW = 1 := pow_one uW ▸ orderOf_dvd_iff_pow_eq_one.mp (hcop ▸ Nat.dvd_gcd
    (orderOf_dvd_iff_pow_eq_one.mpr huWd0)
    (orderOf_dvd_iff_pow_eq_one.mpr (zmod_units_pow_ord Nat.prime_two rfl uW)))
  have hW_ord : 2 ≤ padicValRat 2 (W - 1) := by
    simpa using ((zmod_unit_eq_one_iff Nat.prime_two hW hvW huW).mp huW1).resolve_left hW_ne1
  exact ⟨hW_ord, (padicValRat_pow_coprime_eq Nat.prime_two hd₀ hndvd hW hvW hW_ne1 (by omega)).2⟩

private theorem lte_two_from_sq {k d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hndvd : ¬ 2 ∣ d₀) {W : ℚ}
    (hW : W ≠ 0) (hvW : padicValRat 2 W = 0) (hW_ne1 : ∀ m : ℕ, 1 ≤ m → W ^ m ≠ 1) :
    2 ≤ padicValRat 2 (W ^ 2 - 1) ∧ (1 ≤ k →
      padicValRat 2 (W ^ (2 ^ k * d₀) - 1) = padicValRat 2 (W ^ 2 - 1) + ((k - 1 : ℕ) : ℤ)) := by
  obtain ⟨_, uW, huW⟩ := exists_zmod_unit (m := 2) Nat.prime_two hW hvW
  have hW2_ord : 2 ≤ padicValRat 2 (W ^ 2 - 1) := by
    simpa using ((zmod_unit_eq_one_iff Nat.prime_two (pow_ne_zero 2 hW)
      (by rw [padicValRat.pow, hvW, mul_zero]) (zmod_unit_pow Nat.prime_two hW hvW huW 2)).mp
      (zmod_units_pow_ord Nat.prime_two rfl uW)).resolve_left (hW_ne1 2 (by norm_num))
  refine ⟨hW2_ord, fun hk_pos ↦ ?_⟩
  have hlte2 := (padicValRat_pow_prime_pow_sub_one (k := k - 1) Nat.prime_two hd₀ hndvd
    (pow_ne_zero 2 hW) (by rw [padicValRat.pow, hvW, mul_zero])
    (hW_ne1 2 (by norm_num)) (by simpa using hW2_ord)).2
  rwa [← pow_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk_pos] at hlte2

private theorem mulIndep_coprime_ratio {p b₁ b₂ : ℕ} (hp : p.Prime) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    {α₁ α₂ : ℚ} (hv₁ : padicValRat p α₁ = 0) (hv₂ : padicValRat p α₂ = 0)
    (hindep : α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0) :
    let d := Nat.gcd b₁ b₂
    let d₀ := d / p ^ padicValNat p d
    let W : ℚ := α₁ ^ (b₁ / d) * (α₂ ^ (b₂ / d))⁻¹
    1 ≤ d₀ ∧ W ≠ 0 ∧ padicValRat p W = 0 ∧ (∀ m : ℕ, 1 ≤ m → W ^ m ≠ 1) ∧
      (∀ m : ℕ, 1 ≤ m →
        padicValRat p (α₁ ^ (m * (b₁ / d)) - α₂ ^ (m * (b₂ / d))) = padicValRat p (W ^ m - 1)) ∧
      padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) = padicValRat p (W ^ (p ^ padicValNat p d * d₀) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hα₁, hα₂, h_ind⟩ := hindep
  obtain ⟨hc₁, _, _⟩ := coprime_exp_bounds hb₁ hb₂
  obtain ⟨_, hb₁_eq, hb₂_eq⟩ := coprime_exp_decomp hp hb₁ hb₂
  set d := Nat.gcd b₁ b₂
  have hd_eq : p ^ padicValNat p d * (d / p ^ padicValNat p d) = d :=
    Nat.mul_div_cancel' (Nat.padicValNat_def ▸ pow_multiplicity_dvd p d)
  set k := padicValNat p d
  set d₀ := d / p ^ k
  set W : ℚ := α₁ ^ (b₁ / d) * (α₂ ^ (b₂ / d))⁻¹
  have hd₀_pos : 1 ≤ d₀ := Nat.pos_of_ne_zero fun h0 ↦
    (Nat.gcd_pos_of_pos_left b₂ hb₁).ne' (show d = 0 by rw [← hd_eq, h0, mul_zero])
  have hW : W ≠ 0 := mul_ne_zero (pow_ne_zero _ hα₁) (inv_ne_zero (pow_ne_zero _ hα₂))
  have hvW : padicValRat p W = 0 := by
    rw [padicValRat.mul (pow_ne_zero _ hα₁) (inv_ne_zero (pow_ne_zero _ hα₂)), padicValRat.pow,
      padicValRat.inv, padicValRat.pow, hv₁, hv₂, mul_zero, mul_zero, neg_zero, add_zero]
  have hW_ne1 : ∀ m : ℕ, 1 ≤ m → W ^ m ≠ 1 := fun m hm h1 ↦ by
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (b₁ / d) m, mul_comm (b₂ / d) m] at h1
    exact absurd (h_ind ((m * (b₁ / d) : ℕ) : ℤ) (-((m * (b₂ / d) : ℕ) : ℤ))
      (by rwa [zpow_neg, zpow_natCast, zpow_natCast])).1
      (by exact_mod_cast (Nat.mul_pos hm hc₁).ne')
  have hval_m : ∀ m : ℕ, 1 ≤ m → padicValRat p (α₁ ^ (m * (b₁ / d)) - α₂ ^ (m * (b₂ / d))) =
      padicValRat p (W ^ m - 1) := fun m hm ↦ by
    rw [show α₁ ^ (m * (b₁ / d)) - α₂ ^ (m * (b₂ / d)) = (W ^ m - 1) * (α₂ ^ (b₂ / d)) ^ m by
      simp only [W, mul_pow, inv_pow, mul_comm m (b₁ / d), mul_comm m (b₂ / d), pow_mul]
      field_simp [pow_ne_zero m (pow_ne_zero (b₂ / d) hα₂)],
      padicValRat.mul (sub_ne_zero.mpr (hW_ne1 m hm)) (pow_ne_zero m (pow_ne_zero (b₂ / d) hα₂)),
      padicValRat.pow, padicValRat.pow, hv₂, mul_zero, mul_zero, add_zero]
  exact ⟨hd₀_pos, hW, hvW, hW_ne1, hval_m, congrArg₂ (fun x y : ℕ ↦ α₁ ^ x - α₂ ^ y) hb₁_eq hb₂_eq ▸
    hval_m (p ^ k * d₀) (Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero k hp.ne_zero)) hd₀_pos)⟩

/-- Exact rational $p$-adic LTE inequality for odd primes $p \ge 3$ and multiplicatively
independent $p$-adic units $\alpha_1, \alpha_2$. -/
theorem padicValRat_lte_odd {p g b₁ b₂ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hg : 1 ≤ g)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) {α₁ α₂ : ℚ} (hv₁ : padicValRat p α₁ = 0)
    (hv₂ : padicValRat p α₂ = 0)
    (hindep : α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hord : 1 ≤ padicValRat p (α₁ ^ g - 1) ∧ 1 ≤ padicValRat p (α₂ ^ g - 1)) :
    padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) ≤ 0 ∨
      padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) ≤
        padicValRat p (α₁ ^ (effOrder p g * (b₁ / Nat.gcd b₁ b₂)) -
          α₂ ^ (effOrder p g * (b₂ / Nat.gcd b₁ b₂))) +
          (padicValNat p (Nat.gcd b₁ b₂) : ℤ) := by
  if hle0 : padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) ≤ 0 then exact Or.inl hle0 else
    right
    obtain ⟨hg₀_pos, _, _⟩ := effOrder_bounds hp hg
    obtain ⟨hndvd_d₀, _, _⟩ := coprime_exp_decomp hp hb₁ hb₂
    obtain ⟨hd₀_pos, hW, hvW, hW_ne1, hval_m, hb_eq⟩ :=
      mulIndep_coprime_ratio hp hb₁ hb₂ hv₁ hv₂ hindep
    set g₀ := effOrder p g
    set W : ℚ := α₁ ^ (b₁ / Nat.gcd b₁ b₂) * (α₂ ^ (b₂ / Nat.gcd b₁ b₂))⁻¹
    have hp2 : p ≠ 2 := by omega
    have hprod := ordPred_mul hp
      (ordPred_pow hp (ord_pow_effOrder_raw hp hg hindep.1 hv₁
        (Or.inr (by simpa only [hp2, ↓reduceIte] using hord.1))) (b₁ / Nat.gcd b₁ b₂))
      (ordPred_inv hp (ordPred_pow hp (ord_pow_effOrder_raw hp hg hindep.2.1 hv₂
        (Or.inr (by simpa only [hp2, ↓reduceIte] using hord.2))) (b₂ / Nat.gcd b₁ b₂)))
    rw [show (α₁ ^ effOrder p g) ^ (b₁ / Nat.gcd b₁ b₂) *
        ((α₂ ^ effOrder p g) ^ (b₂ / Nat.gcd b₁ b₂))⁻¹ = W ^ g₀ by
      dsimp only [W, g₀]
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_comm (effOrder p g), mul_comm (effOrder p g)]] at hprod
    have hWg0_ord : 1 ≤ padicValRat p (W ^ g₀ - 1) := by
      simpa only [hp2, ↓reduceIte] using hprod.resolve_left (hW_ne1 g₀ hg₀_pos)
    rw [hb_eq] at hle0 ⊢
    rw [hval_m g₀ hg₀_pos]
    exact lte_ratio_odd hp hp3 hd₀_pos hndvd_d₀ hg₀_pos hW hvW hW_ne1 hWg0_ord (by omega)

/-- Exact rational $2$-adic LTE inequality for multiplicatively independent $2$-adic units. -/
theorem padicValRat_lte_two {g b₁ b₂ : ℕ} (hg : 1 ≤ g) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) {α₁ α₂ : ℚ}
    (hv₁ : padicValRat 2 α₁ = 0) (hv₂ : padicValRat 2 α₂ = 0)
    (hindep : α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hord : 2 ≤ padicValRat 2 (α₁ ^ g - 1) ∧ 2 ≤ padicValRat 2 (α₂ ^ g - 1)) :
    padicValRat 2 (α₁ ^ b₁ - α₂ ^ b₂) ≤ 1 ∨
      padicValRat 2 (α₁ ^ b₁ - α₂ ^ b₂) ≤
        padicValRat 2 (α₁ ^ (effOrder 2 g * (b₁ / Nat.gcd b₁ b₂)) -
          α₂ ^ (effOrder 2 g * (b₂ / Nat.gcd b₁ b₂))) +
          (padicValNat 2 (Nat.gcd b₁ b₂) : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  if hle1 : padicValRat 2 (α₁ ^ b₁ - α₂ ^ b₂) ≤ 1 then exact Or.inl hle1 else
    right
    obtain ⟨hndvd_d₀, _, _⟩ := coprime_exp_decomp Nat.prime_two hb₁ hb₂
    obtain ⟨hd₀_pos, hW, hvW, hW_ne1, hval_m, hb_eq⟩ :=
      mulIndep_coprime_ratio Nat.prime_two hb₁ hb₂ hv₁ hv₂ hindep
    set d := Nat.gcd b₁ b₂
    set k := padicValNat 2 d
    set W : ℚ := α₁ ^ (b₁ / d) * (α₂ ^ (b₂ / d))⁻¹
    rcases effOrder_two hg with hg0_1 | hg0_2
    · have hprod := ordPred_mul Nat.prime_two
        (ordPred_pow Nat.prime_two (hg0_1 ▸ ord_pow_effOrder_raw Nat.prime_two hg hindep.1 hv₁
          (Or.inr (by simpa only [↓reduceIte] using hord.1))) (b₁ / d))
        (ordPred_inv Nat.prime_two (ordPred_pow Nat.prime_two
          (hg0_1 ▸ ord_pow_effOrder_raw Nat.prime_two hg hindep.2.1 hv₂
            (Or.inr (by simpa only [↓reduceIte] using hord.2))) (b₂ / d)))
      rw [pow_one, pow_one] at hprod
      have hW_ord : 2 ≤ padicValRat 2 (W - 1) := by
        simpa only [↓reduceIte] using hprod.resolve_left (by simpa using hW_ne1 1 le_rfl)
      rw [hb_eq, hg0_1, hval_m 1 le_rfl, pow_one,
        (padicValRat_pow_prime_pow_sub_one Nat.prime_two hd₀_pos hndvd_d₀ hW hvW
          (by simpa using hW_ne1 1 le_rfl) (by simpa only [↓reduceIte] using hW_ord)).2]
    · rw [hg0_2, hval_m 2 (by norm_num), hb_eq]
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · have hpow0 : 2 ^ k * (d / 2 ^ k) = d / 2 ^ k := by rw [hk0, pow_zero, one_mul]
        rw [hpow0] at hb_eq ⊢
        obtain ⟨_, hlte0⟩ := lte_ratio_two_odd_exp hd₀_pos hndvd_d₀ hW hvW
          (by simpa using hW_ne1 1 le_rfl) (by omega)
        rw [hlte0, hk0, Nat.cast_zero, add_zero]
        simpa using padicValRat_pow_dvd_le Nat.prime_two hW hvW (one_dvd 2)
          (sub_ne_zero.mpr (hW_ne1 2 (by norm_num)))
      · linarith [(lte_two_from_sq hd₀_pos hndvd_d₀ hW hvW hW_ne1).2 hk_pos,
          show ((k - 1 : ℕ) : ℤ) ≤ (k : ℤ) by omega]

/-- The $p$-adic principal-unit exponent kernel `ordKernel p α₁ α₂` inside `ℤ × ℤ`. -/
noncomputable def ordKernel (p : ℕ) (α₁ α₂ : ℚ) : AddSubgroup (ℤ × ℤ) :=
  if p.Prime then AddSubgroup.closure {v : ℤ × ℤ | α₁ ^ v.1 * α₂ ^ v.2 = 1 ∨
    (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (α₁ ^ v.1 * α₂ ^ v.2 - 1)} else ⊤

/-- Membership characterization of `ordKernel p α₁ α₂` for any prime $p$. -/
@[scoped simp]
theorem mem_ordKernel_iff {p : ℕ} (hp : p.Prime) {α₁ α₂ : ℚ} {v : ℤ × ℤ} :
    v ∈ ordKernel p α₁ α₂ ↔ α₁ ^ v.1 * α₂ ^ v.2 = 1 ∨
      (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (α₁ ^ v.1 * α₂ ^ v.2 - 1) := by
  have hzadd : ∀ (q : ℚ) (a b : ℤ), q ^ a ≠ 0 → q ^ b ≠ 0 → q ^ (a + b) = q ^ a * q ^ b :=
    fun q a b ha hb ↦ (eq_or_ne q 0).elim (fun h0 ↦ by
      subst h0
      rw [by_contra fun h ↦ ha (zero_zpow a h), by_contra fun h ↦ hb (zero_zpow b h),
        add_zero, zpow_zero, mul_one]) fun hq ↦ zpow_add₀ hq a b
  let H : AddSubgroup (ℤ × ℤ) :=
    { carrier := {w : ℤ × ℤ | α₁ ^ w.1 * α₂ ^ w.2 = 1 ∨
        (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (α₁ ^ w.1 * α₂ ^ w.2 - 1)}
      zero_mem' := Or.inl (by simp)
      add_mem' := fun {u w} hu hw ↦ by
        have hxu := (rat_unit_of_sub_one_pos hp (hu.imp id (one_le_ordBound p).trans)).1
        have hwu := (rat_unit_of_sub_one_pos hp (hw.imp id (one_le_ordBound p).trans)).1
        change α₁ ^ (u.1 + w.1) * α₂ ^ (u.2 + w.2) = 1 ∨
          (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (α₁ ^ (u.1 + w.1) * α₂ ^ (u.2 + w.2) - 1)
        rw [hzadd α₁ u.1 w.1 (left_ne_zero_of_mul hxu) (left_ne_zero_of_mul hwu),
          hzadd α₂ u.2 w.2 (right_ne_zero_of_mul hxu) (right_ne_zero_of_mul hwu), mul_mul_mul_comm]
        exact ordPred_mul hp hu hw
      neg_mem' := fun {u} hu ↦ by
        change α₁ ^ (-u.1) * α₂ ^ (-u.2) = 1 ∨
          (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (α₁ ^ (-u.1) * α₂ ^ (-u.2) - 1)
        rw [zpow_neg, zpow_neg, ← mul_inv]
        exact ordPred_inv hp hu }
  simp only [ordKernel, hp, ↓reduceIte]
  exact SetLike.ext_iff.mp (AddSubgroup.closure_eq H) v

/-- Scaled coordinate axes `(effOrder p g, 0)` and `(0, effOrder p g)` lie in `ordKernel`. -/
theorem ordKernel_mem_axes {p g : ℕ} (hp : p.Prime) (hg : 1 ≤ g) {α₁ α₂ : ℚ}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hv₁ : padicValRat p α₁ = 0) (hv₂ : padicValRat p α₂ = 0)
    (hodd : 3 ≤ p → 1 ≤ padicValRat p (α₁ ^ g - 1) ∧ 1 ≤ padicValRat p (α₂ ^ g - 1))
    (heven : p = 2 → 2 ≤ padicValRat 2 (α₁ ^ g - 1) ∧ 2 ≤ padicValRat 2 (α₂ ^ g - 1)) :
    ((effOrder p g : ℤ), (0 : ℤ)) ∈ ordKernel p α₁ α₂ ∧
      ((0 : ℤ), (effOrder p g : ℤ)) ∈ ordKernel p α₁ α₂ := by
  rw [mem_ordKernel_iff hp, mem_ordKernel_iff hp]
  simp only [zpow_zero, mul_one, one_mul, zpow_natCast]
  have h12 : (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (α₁ ^ g - 1) ∧
      (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (α₂ ^ g - 1) := by
    by_cases hp2 : p = 2
    · subst hp2
      simpa using heven rfl
    · simpa [hp2] using hodd (Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le (Ne.symm hp2)))
  exact ⟨ord_pow_effOrder_raw hp hg hα₁ hv₁ (Or.inr h12.1),
    ord_pow_effOrder_raw hp hg hα₂ hv₂ (Or.inr h12.2)⟩

/-- The quotient `(ℤ × ℤ) ⧸ ordKernel p α₁ α₂` is cyclic of cardinality dividing `effOrder p g`. -/
theorem ordKernel_quotient_cyclic {p g : ℕ} (hp : p.Prime) (hg : 1 ≤ g) {α₁ α₂ : ℚ}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hv₁ : padicValRat p α₁ = 0) (hv₂ : padicValRat p α₂ = 0)
    (hodd : 3 ≤ p → 1 ≤ padicValRat p (α₁ ^ g - 1) ∧ 1 ≤ padicValRat p (α₂ ^ g - 1))
    (heven : p = 2 → 2 ≤ padicValRat 2 (α₁ ^ g - 1) ∧ 2 ≤ padicValRat 2 (α₂ ^ g - 1)) :
    IsAddCyclic ((ℤ × ℤ) ⧸ ordKernel p α₁ α₂) ∧
      1 ≤ Nat.card ((ℤ × ℤ) ⧸ ordKernel p α₁ α₂) ∧
      Nat.card ((ℤ × ℤ) ⧸ ordKernel p α₁ α₂) ∣ effOrder p g ∧
      Nat.card ((ℤ × ℤ) ⧸ ordKernel p α₁ α₂) ≤ effOrder p g := by
  have : Fact p.Prime := ⟨hp⟩
  set m : ℕ := if p = 2 then 2 else 1
  obtain ⟨_, u₁, hu₁⟩ := exists_zmod_unit (m := m) hp hα₁ hv₁
  obtain ⟨_, u₂, hu₂⟩ := exists_zmod_unit (m := m) hp hα₂ hv₂
  let φ : (ℤ × ℤ) →+ Additive (ZMod (p ^ m))ˣ :=
    { toFun := fun v ↦ Additive.ofMul (u₁ ^ v.1 * u₂ ^ v.2)
      map_zero' := by simp
      map_add' := fun v w ↦ congrArg Additive.ofMul
        (by simp only [Prod.fst_add, Prod.snd_add, zpow_add, toMul_ofMul, mul_mul_mul_comm]) }
  have hker : φ.ker = ordKernel p α₁ α₂ := by
    ext v
    rw [AddMonoidHom.mem_ker, mem_ordKernel_iff hp]
    change Additive.ofMul (u₁ ^ v.1 * u₂ ^ v.2) = 0 ↔ _
    rw [ofMul_eq_zero, zmod_unit_eq_one_iff hp
      (mul_ne_zero (zpow_ne_zero v.1 hα₁) (zpow_ne_zero v.2 hα₂))
      (by rw [padicValRat.mul (zpow_ne_zero v.1 hα₁) (zpow_ne_zero v.2 hα₂),
        padicValRat.zpow, padicValRat.zpow, hv₁, hv₂, mul_zero, mul_zero, add_zero])
      (zmod_unit_mul hp (zpow_ne_zero v.1 hα₁) (by rw [padicValRat.zpow, hv₁, mul_zero])
        (zpow_ne_zero v.2 hα₂) (by rw [padicValRat.zpow, hv₂, mul_zero])
        (zmod_unit_zpow hp hα₁ hv₁ hu₁ v.1) (zmod_unit_zpow hp hα₂ hv₂ hu₂ v.2)),
      show (m : ℤ) = if p = 2 then (2 : ℤ) else 1 from
        if h : p = 2 then by simp [m, h] else by simp [m, h]]
  have : IsAddCyclic (Additive (ZMod (p ^ m))ˣ) := isAddCyclic_additive_iff.mpr (by
    by_cases hp2 : p = 2
    · subst hp2
      rw [show 2 ^ m = 4 by simp [m]]
      exact ZMod.isCyclic_units_four
    · rw [show m = 1 by simp [m, hp2], pow_one]
      exact ZMod.isCyclic_units_prime hp)
  let e : ((ℤ × ℤ) ⧸ ordKernel p α₁ α₂) ≃+ φ.range :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivRange φ)
  have hcyc_quot : IsAddCyclic ((ℤ × ℤ) ⧸ ordKernel p α₁ α₂) := by
    obtain ⟨g_gen, hg_gen⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp φ.range.isAddCyclic
    refine isAddCyclic_iff_exists_zmultiples_eq_top.mpr ⟨e.symm g_gen, eq_top_iff.mpr fun q _ ↦ ?_⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg_gen.symm ▸ AddSubgroup.mem_top (e q))
    exact AddSubgroup.mem_zmultiples_iff.mpr
      ⟨k, e.injective (by rw [map_zsmul, e.apply_symm_apply, hk])⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : Finite φ.range := Subtype.finite
  have : Finite ((ℤ × ℤ) ⧸ ordKernel p α₁ α₂) := Finite.of_equiv φ.range e.symm.toEquiv
  obtain ⟨hax1, hax2⟩ := ordKernel_mem_axes hp hg hα₁ hα₂ hv₁ hv₂ hodd heven
  obtain ⟨q₀, hq₀⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp hcyc_quot
  have hq0_ann : (effOrder p g) • q₀ = 0 := by
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q₀
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      show (effOrder p g) • v =
        v.1 • ((effOrder p g : ℤ), (0 : ℤ)) + v.2 • ((0 : ℤ), (effOrder p g : ℤ)) from
        Prod.ext (by simp [mul_comm]) (by simp [mul_comm])]
    exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hax1 v.1)
      (AddSubgroup.zsmul_mem _ hax2 v.2)
  have hdvd_g0 : Nat.card ((ℤ × ℤ) ⧸ ordKernel p α₁ α₂) ∣ effOrder p g :=
    (show addOrderOf q₀ = Nat.card ((ℤ × ℤ) ⧸ ordKernel p α₁ α₂) by
      rw [← Nat.card_zmultiples q₀, hq₀]
      exact Nat.card_congr AddSubgroup.topEquiv.toEquiv) ▸
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hq0_ann
  exact ⟨hcyc_quot, Nat.card_pos, hdvd_g0, Nat.le_of_dvd (effOrder_bounds hp hg).1 hdvd_g0⟩

private theorem card_quotient_tri (L : AddSubgroup (ℤ × ℤ)) {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁)
    (hg₂ : 1 ≤ g₂) (c : ℤ)
    (hmem : ∀ x y : ℤ, (x, y) ∈ L ↔ (g₂ : ℤ) ∣ y ∧ (g₁ : ℤ) ∣ (x - (y / (g₂ : ℤ)) * c)) :
    Nat.card ((ℤ × ℤ) ⧸ L) = g₁ * g₂ := by
  have hg₁Z : (0 : ℤ) < (g₁ : ℤ) := by exact_mod_cast hg₁
  have hg₂Z : (0 : ℤ) < (g₂ : ℤ) := by exact_mod_cast hg₂
  have hmod_lt : ∀ (z : ℤ) {m : ℕ}, (0 : ℤ) < (m : ℤ) → (z % (m : ℤ)).toNat < m :=
    fun z {m} hm ↦ by
      have h1 := Int.emod_lt_of_pos z hm
      have h2 := Int.emod_nonneg z hm.ne'
      omega
  let toFin : (ℤ × ℤ) → Fin g₁ × Fin g₂ := fun v ↦
    (⟨((v.1 - (v.2 / (g₂ : ℤ)) * c) % (g₁ : ℤ)).toNat, hmod_lt _ hg₁Z⟩,
     ⟨(v.2 % (g₂ : ℤ)).toNat, hmod_lt _ hg₂Z⟩)
  have htoNat_eq : ∀ a b m : ℤ, m ≠ 0 → ((a % m).toNat = (b % m).toNat ↔ a % m = b % m) :=
    fun a b m hm ↦ ⟨fun h ↦ by
      rw [← Int.toNat_of_nonneg (Int.emod_nonneg a hm),
        ← Int.toNat_of_nonneg (Int.emod_nonneg b hm), h], congrArg Int.toNat⟩
  have htoFin_rel : ∀ u v : ℤ × ℤ, toFin u = toFin v ↔ -u + v ∈ L := fun u v ↦ by
    rw [show -u + v = (v.1 - u.1, v.2 - u.2) from
      Prod.ext (sub_eq_neg_add v.1 u.1).symm (sub_eq_neg_add v.2 u.2).symm, hmem,
      Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, And.comm]
    dsimp only [toFin]
    rw [htoNat_eq _ _ _ hg₂Z.ne', htoNat_eq _ _ _ hg₁Z.ne']
    refine (and_congr_left' Int.modEq_iff_dvd).trans (and_congr_right fun ⟨k, hk⟩ ↦ ?_)
    have hdiv_diff : v.2 / (g₂ : ℤ) = u.2 / (g₂ : ℤ) + k := by
      rw [show v.2 = u.2 + k * (g₂ : ℤ) by linarith, Int.add_mul_ediv_right _ _ hg₂Z.ne']
    rw [show (v.1 - u.1) - ((v.2 - u.2) / (g₂ : ℤ)) * c =
      (v.1 - (v.2 / (g₂ : ℤ)) * c) - (u.1 - (u.2 / (g₂ : ℤ)) * c) by
        rw [hdiv_diff, hk, Int.mul_ediv_cancel_left _ hg₂Z.ne']
        ring]
    exact Int.modEq_iff_dvd
  let desc : ((ℤ × ℤ) ⧸ L) → Fin g₁ × Fin g₂ :=
    Quotient.lift toFin fun u v huv ↦ (htoFin_rel u v).mpr (QuotientAddGroup.leftRel_apply.mp huv)
  have hbij : Function.Bijective desc :=
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q₂
      exact Quotient.sound (QuotientAddGroup.leftRel_apply.mpr ((htoFin_rel u v).mp hq)),
    fun ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ ↦ ⟨Quotient.mk _ ((i₁ : ℤ), (i₂ : ℤ)), Prod.ext
      (Fin.ext (by
        dsimp only [desc, Quotient.lift_mk, toFin]
        rw [Int.ediv_eq_zero_of_lt (Int.natCast_nonneg i₂) (by exact_mod_cast hi₂), zero_mul,
          sub_zero, Int.emod_eq_of_lt (Int.natCast_nonneg i₁) (by exact_mod_cast hi₁),
          Int.toNat_natCast]))
      (Fin.ext (by
        dsimp only [desc, Quotient.lift_mk, toFin]
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg i₂) (by exact_mod_cast hi₂),
          Int.toNat_natCast]))⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective desc hbij), Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem exists_tri_basis (L : AddSubgroup (ℤ × ℤ)) {d : ℕ} (hd : 1 ≤ d)
    (hcard : Nat.card ((ℤ × ℤ) ⧸ L) = d) :
    ∃ (g₁ g₂ : ℕ) (c : ℤ), 1 ≤ g₁ ∧ 1 ≤ g₂ ∧ g₁ * g₂ = d ∧
      ((g₁ : ℤ), (0 : ℤ)) ∈ L ∧ (c, (g₂ : ℤ)) ∈ L ∧
      ∀ x y : ℤ, (x, y) ∈ L ↔ (g₂ : ℤ) ∣ y ∧ (g₁ : ℤ) ∣ (x - (y / (g₂ : ℤ)) * c) := by
  classical
  have hd_mem : ∀ v : ℤ × ℤ, d • v ∈ L := fun v ↦ by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, ← hcard, card_nsmul_eq_zero']
  have hex₁ : ∃ n : ℕ, 1 ≤ n ∧ ((n : ℤ), (0 : ℤ)) ∈ L := ⟨d, hd, by simpa using hd_mem (1, 0)⟩
  obtain ⟨hg₁_pos, hg₁_mem⟩ := Nat.find_spec hex₁
  have hex₂ : ∃ n : ℕ, 1 ≤ n ∧ ∃ c : ℤ, (c, (n : ℤ)) ∈ L :=
    ⟨d, hd, 0, by simpa using hd_mem (0, 1)⟩
  obtain ⟨hg₂_pos, c, hg₂_mem⟩ := Nat.find_spec hex₂
  set g₁ : ℕ := Nat.find hex₁
  set g₂ : ℕ := Nat.find hex₂
  have hmem_eq : ∀ {u v : ℤ × ℤ}, v ∈ L → v.1 = u.1 → v.2 = u.2 → u ∈ L :=
    fun hv h1 h2 ↦ Prod.ext h1 h2 ▸ hv
  have hmod_dvd : ∀ (z : ℤ) {g : ℕ}, 1 ≤ g →
      (∀ r : ℕ, 1 ≤ r → r < g → (r : ℤ) ≠ z % (g : ℤ)) → (g : ℤ) ∣ z := fun z {g} hg hno ↦ by
    by_contra hnd
    have hdiv := Int.mul_ediv_add_emod z (g : ℤ)
    have hnn := Int.emod_nonneg z (by omega : (g : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < (g : ℤ))
    have hne : z % (g : ℤ) ≠ 0 := fun h0 ↦ hnd ⟨z / (g : ℤ), by linarith⟩
    exact hno (z % (g : ℤ)).toNat (by omega) (by omega) (Int.toNat_of_nonneg hnn)
  have hdvd_x : ∀ x : ℤ, (x, (0 : ℤ)) ∈ L → (g₁ : ℤ) ∣ x := fun x hx ↦
    hmod_dvd x hg₁_pos fun r hr1 hrg hreq ↦ Nat.find_min hex₁ hrg ⟨hr1,
      hmem_eq (AddSubgroup.sub_mem L hx (AddSubgroup.zsmul_mem L hg₁_mem (x / (g₁ : ℤ))))
        (by simpa [smul_eq_mul] using by linarith [Int.mul_ediv_add_emod x (g₁ : ℤ), hreq])
        (by simp)⟩
  have hmem : ∀ x y : ℤ, (x, y) ∈ L ↔ (g₂ : ℤ) ∣ y ∧ (g₁ : ℤ) ∣ (x - (y / (g₂ : ℤ)) * c) :=
    fun x y ↦ ⟨fun hxy ↦ by
      have hy_dvd : (g₂ : ℤ) ∣ y := hmod_dvd y hg₂_pos fun r hr1 hrg hreq ↦
        Nat.find_min hex₂ hrg ⟨hr1, x - (y / (g₂ : ℤ)) * c,
          hmem_eq (AddSubgroup.sub_mem L hxy (AddSubgroup.zsmul_mem L hg₂_mem (y / (g₂ : ℤ))))
            (by simp)
            (by simpa [smul_eq_mul] using by linarith [Int.mul_ediv_add_emod y (g₂ : ℤ), hreq])⟩
      exact ⟨hy_dvd, hdvd_x _ (hmem_eq
        (AddSubgroup.sub_mem L hxy (AddSubgroup.zsmul_mem L hg₂_mem (y / (g₂ : ℤ))))
        (by simp)
        (by simpa [smul_eq_mul] using by linarith [Int.mul_ediv_cancel' hy_dvd]))⟩,
    fun ⟨⟨q₂, hq₂⟩, ⟨q₁, hq₁⟩⟩ ↦ by
      rw [hq₂, Int.mul_ediv_cancel_left _ (by omega : (g₂ : ℤ) ≠ 0)] at hq₁
      exact hmem_eq (AddSubgroup.add_mem L (AddSubgroup.zsmul_mem L hg₁_mem q₁)
        (AddSubgroup.zsmul_mem L hg₂_mem q₂))
        (by simpa [smul_eq_mul] using by linarith) (by simpa [smul_eq_mul] using by linarith)⟩
  exact ⟨g₁, g₂, c, hg₁_pos, hg₂_pos, hcard ▸ (card_quotient_tri L hg₁_pos hg₂_pos c hmem).symm,
    hg₁_mem, hg₂_mem, hmem⟩

private theorem l1_gauss_quadrant_bound {x₁ y₁ x₂ y₂ : ℝ} (hy₁_nn : 0 ≤ y₁) (hyx₁ : y₁ ≤ x₁)
    (hlam₁_pos : 0 < x₁ + y₁) (hlam₁₂ : x₁ + y₁ ≤ |x₂| + |y₂|) (hD_pos : 0 < x₁ * y₂ - x₂ * y₁)
    (hplus : |x₂| + |y₂| ≤ |x₂ + x₁| + |y₂ + y₁|)
    (hminus : |x₂| + |y₂| ≤ |x₂ - x₁| + |y₂ - y₁|) :
    (x₁ + y₁) * (|x₂| + |y₂|) ≤ 2 * (x₁ * y₂ - x₂ * y₁) := by
  have hx₁_nn : 0 ≤ x₁ := hy₁_nn.trans hyx₁
  rcases le_or_gt 0 x₂ with hx₂ | hx₂
  · rcases le_or_gt 0 y₂ with hy₂ | hy₂
    · rw [abs_of_nonneg hx₂, abs_of_nonneg hy₂] at hlam₁₂ hminus ⊢
      rcases le_or_gt x₁ x₂ with hx12 | hx12
      · rcases le_or_gt y₁ y₂ with hy12 | hy12
        · linarith [abs_of_nonneg (by linarith : 0 ≤ x₂ - x₁),
            abs_of_nonneg (by linarith : 0 ≤ y₂ - y₁)]
        · nlinarith
      · rcases le_or_gt y₂ y₁ with hy21 | hy21
        · nlinarith
        · rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith)] at hminus
          nlinarith [show 2 * (x₁ * y₂ - x₂ * y₁) - (x₁ + y₁) * (x₂ + y₂) =
            (x₁ - y₁ - 2 * x₂) * (x₂ + y₂) + 2 * x₂ * ((x₂ + y₂) - (x₁ + y₁)) by ring]
    · nlinarith
  · rcases le_or_gt 0 y₂ with hy₂ | hy₂
    · rw [abs_of_neg hx₂, abs_of_nonneg hy₂] at hlam₁₂ hplus ⊢
      rw [abs_of_nonneg (by linarith : 0 ≤ y₂ + y₁)] at hplus
      rcases le_or_gt 0 (x₂ + x₁) with hsum | hsum
      · rw [abs_of_nonneg hsum] at hplus
        nlinarith [show 2 * (x₁ * y₂ - x₂ * y₁) - (x₁ + y₁) * (-x₂ + y₂) =
          (x₁ - y₁) * ((-x₂ + y₂) + 2 * x₂) by ring]
      · nlinarith [abs_of_neg hsum]
    · rw [abs_of_neg hx₂, abs_of_neg hy₂] at hlam₁₂ hplus ⊢
      rcases le_or_gt 0 (x₂ + x₁) with hsx | hsx
      · nlinarith
      · rcases le_or_gt 0 (y₂ + y₁) with hsy | hsy
        · nlinarith [abs_of_neg hsx, abs_of_nonneg hsy]
        · linarith [abs_of_neg hsx, abs_of_neg hsy]

private theorem l1_gauss_nonneg_step {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (hpos : 0 < a₁ + b₁) (hle : a₁ + b₁ ≤ |a₂| + |b₂|) (hdet : 0 < a₁ * b₂ - a₂ * b₁)
    (hpm : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → |a₂| + |b₂| ≤ |a₂ + ε * a₁| + |b₂ + ε * b₁|) :
    (a₁ + b₁) * (|a₂| + |b₂|) ≤ 2 * (a₁ * b₂ - a₂ * b₁) := by
  rcases le_or_gt b₁ a₁ with hba | hba
  · exact l1_gauss_quadrant_bound hb₁ hba hpos hle hdet (by simpa using hpm 1 (Or.inl rfl))
      (by simpa [sub_eq_add_neg] using hpm (-1) (Or.inr rfl))
  · have h := l1_gauss_quadrant_bound (x₁ := b₁) (y₁ := a₁) (x₂ := -b₂) (y₂ := -a₂)
      ha₁ hba.le (by linarith) (by simpa [add_comm, abs_neg] using hle) (by linarith)
      (by have h' := hpm (-1) (Or.inr rfl)
          rwa [abs_neg, abs_neg, show |-b₂ + b₁| = |-(b₂ + (-1) * b₁)| by ring_nf, abs_neg,
            show |-a₂ + a₁| = |-(a₂ + (-1) * a₁)| by ring_nf, abs_neg,
            add_comm |b₂|, add_comm |b₂ + _|])
      (by have h' := hpm 1 (Or.inl rfl)
          rwa [abs_neg, abs_neg, show |-b₂ - b₁| = |-(b₂ + 1 * b₁)| by ring_nf, abs_neg,
            show |-a₂ - a₁| = |-(a₂ + 1 * a₁)| by ring_nf, abs_neg,
            add_comm |b₂|, add_comm |b₂ + _|])
    rw [abs_neg, abs_neg] at h
    linarith

private theorem l1_gauss_u1_nonneg {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hpos : 0 < |u₁| + |v₁|)
    (hle : |u₁| + |v₁| ≤ |u₂| + |v₂|) (hdet : 0 < u₁ * v₂ - u₂ * v₁)
    (hpm : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → |u₂| + |v₂| ≤ |u₂ + ε * u₁| + |v₂ + ε * v₁|) :
    (|u₁| + |v₁|) * (|u₂| + |v₂|) ≤ 2 * (u₁ * v₂ - u₂ * v₁) := by
  rw [abs_of_nonneg hu₁] at hpos hle ⊢
  rcases le_or_gt 0 v₁ with hv₁ | hv₁
  · rw [abs_of_nonneg hv₁] at hpos hle ⊢
    exact l1_gauss_nonneg_step hu₁ hv₁ hpos hle hdet hpm
  · rw [abs_of_neg hv₁] at hpos hle ⊢
    have h := l1_gauss_nonneg_step (a₁ := u₁) (b₁ := -v₁) (a₂ := -u₂) (b₂ := v₂)
      hu₁ (by linarith) hpos (by simpa only [abs_neg] using hle) (by linarith) fun ε hε ↦ by
        have h' := hpm (-ε) (hε.elim (fun h1 ↦ Or.inr (by linarith)) fun h2 ↦ Or.inl (by linarith))
        rwa [abs_neg, show |-u₂ + ε * u₁| = |-(u₂ + (-ε) * u₁)| by ring_nf, abs_neg,
          show |v₂ + ε * (-v₁)| = |v₂ + (-ε) * v₁| by ring_nf]
    simpa [abs_neg] using h

private theorem l1_gauss_symm_bound {x₁ y₁ x₂ y₂ : ℝ} (hlam₁_pos : 0 < |x₁| + |y₁|)
    (hlam₁₂ : |x₁| + |y₁| ≤ |x₂| + |y₂|) (hD_pos : 0 < x₁ * y₂ - x₂ * y₁)
    (hpm : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → |x₂| + |y₂| ≤ |x₂ + ε * x₁| + |y₂ + ε * y₁|) :
    (|x₁| + |y₁|) * (|x₂| + |y₂|) ≤ 2 * (x₁ * y₂ - x₂ * y₁) :=
  (le_or_gt 0 x₁).elim (fun hx₁ ↦ l1_gauss_u1_nonneg hx₁ hlam₁_pos hlam₁₂ hD_pos hpm) fun hx₁ ↦ by
    have h := l1_gauss_u1_nonneg (u₁ := -x₁) (v₁ := y₁) (u₂ := x₂) (v₂ := -y₂) (by linarith)
      (by simpa only [abs_neg] using hlam₁_pos) (by simpa only [abs_neg] using hlam₁₂) (by linarith)
      fun ε hε ↦ by
        have h' := hpm (-ε) (hε.elim (fun h1 ↦ Or.inr (by linarith)) fun h2 ↦ Or.inl (by linarith))
        rwa [abs_neg, show |x₂ + ε * (-x₁)| = |x₂ + (-ε) * x₁| by ring_nf,
          show |-y₂ + ε * y₁| = |-(y₂ + (-ε) * y₁)| by ring_nf, abs_neg]
    simpa only [abs_neg, mul_neg, neg_mul, neg_neg] using h

/-- **2D $\ell_1$-Minkowski / Gauss Lattice Basis Reduction** on finite-index sublattices of
$\mathbb{Z} \times \mathbb{Z}$. -/
theorem exists_lattice_basis_l1_bound (L : AddSubgroup (ℤ × ℤ)) {d : ℕ} (hd : 1 ≤ d)
    (hcard : Nat.card ((ℤ × ℤ) ⧸ L) = d) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ∃ r₁ s₁ r₂ s₂ : ℤ, (r₁, s₁) ∈ L ∧ (r₂, s₂) ∈ L ∧ r₁ * s₂ - r₂ * s₁ = (d : ℤ) ∧
      (a₁ * |(r₁ : ℝ)| + a₂ * |(s₁ : ℝ)|) *
        (a₁ * |(r₂ : ℝ)| + a₂ * |(s₂ : ℝ)|) ≤ 2 * (d : ℝ) * a₁ * a₂ := by
  obtain ⟨g₁, g₂, c, _, _, hmul_d, hg₁_mem, hg₂_mem, _⟩ := exists_tri_basis L hd hcard
  set N : ℤ × ℤ → ℝ := fun v ↦ a₁ * |(v.1 : ℝ)| + a₂ * |(v.2 : ℝ)|
  have hN_nn : ∀ v : ℤ × ℤ, 0 ≤ N v := fun v ↦ by positivity
  have hN_neg : ∀ v : ℤ × ℤ, N (-v) = N v := fun v ↦ by simp [N]
  have hbox_fin : ∀ B : ℝ, {v : ℤ × ℤ | N v ≤ B}.Finite := fun B ↦ by
    set R : ℕ := ⌊max 0 B / min a₁ a₂⌋₊
    have hcoord : ∀ x : ℤ, min a₁ a₂ * |(x : ℝ)| ≤ max 0 B → x ∈ Set.Icc (-(R : ℤ)) R :=
      fun x hx ↦ by
        have hfl : (x.natAbs : ℤ) ≤ (R : ℤ) := by
          exact_mod_cast Nat.le_floor (by
            simpa [Nat.cast_natAbs, Int.cast_abs] using
              (le_div_iff₀ (lt_min ha₁ ha₂)).mpr (by linarith))
        rwa [Int.natCast_natAbs, abs_le] at hfl
    refine ((Set.finite_Icc (-(R : ℤ)) R).prod (Set.finite_Icc (-(R : ℤ)) R)).subset fun v hv ↦ ?_
    have hv_max : N v ≤ max 0 B := le_trans hv (le_max_right 0 B)
    exact ⟨hcoord v.1
        (by nlinarith [min_le_left a₁ a₂, abs_nonneg (v.1 : ℝ), abs_nonneg (v.2 : ℝ)]),
      hcoord v.2 (by nlinarith [min_le_right a₁ a₂, abs_nonneg (v.1 : ℝ), abs_nonneg (v.2 : ℝ)])⟩
  set w₀ : (ℤ × ℤ) × (ℤ × ℤ) := (((g₁ : ℤ), 0), (c, (g₂ : ℤ)))
  set B₀ : ℝ := N w₀.1 + N w₀.2
  set S : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
    {p | N p.1 + N p.2 ≤ B₀ ∧ p.1 ∈ L ∧ p.2 ∈ L ∧ p.1.1 * p.2.2 - p.2.1 * p.1.2 = (d : ℤ)}
  obtain ⟨u, hu_mem, hu_min⟩ := Set.exists_min_image S (fun p ↦ N p.1 + N p.2)
    (((hbox_fin B₀).prod (hbox_fin B₀)).subset fun p hp ↦
      ⟨show N p.1 ≤ B₀ by linarith [hp.1, hN_nn p.2],
       show N p.2 ≤ B₀ by linarith [hp.1, hN_nn p.1]⟩)
    ⟨w₀, le_rfl, hg₁_mem, hg₂_mem, by simpa [w₀] using mod_cast hmul_d⟩
  obtain ⟨⟨r₁, s₁⟩, ⟨r₂, s₂⟩, hv₁L, hv₂L, hdet_v, hsum_eq, hlam₁₂⟩ :
      ∃ v₁ v₂ : ℤ × ℤ, v₁ ∈ L ∧ v₂ ∈ L ∧ v₁.1 * v₂.2 - v₂.1 * v₁.2 = (d : ℤ) ∧
        N v₁ + N v₂ = N u.1 + N u.2 ∧ N v₁ ≤ N v₂ :=
    if hle : N u.1 ≤ N u.2 then ⟨u.1, u.2, hu_mem.2.1, hu_mem.2.2.1, hu_mem.2.2.2, rfl, hle⟩
    else ⟨u.2, -u.1, hu_mem.2.2.1, AddSubgroup.neg_mem L hu_mem.2.1,
      by dsimp only [Prod.snd_neg, Prod.fst_neg]
         linarith [hu_mem.2.2.2],
      by rw [hN_neg, add_comm], by linarith [hN_neg u.1]⟩
  dsimp only at hdet_v
  have hlam₁_pos : 0 < N (r₁, s₁) := by
    rcases ne_or_eq r₁ 0 with hr1 | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha₁ (abs_pos.mpr (Int.cast_ne_zero.mpr hr1)))
        (by positivity)
    · have hs1 : s₁ ≠ 0 := fun hs ↦ absurd (by simpa [hs] using hdet_v : (0 : ℤ) = d) (by omega)
      exact add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos ha₂ (abs_pos.mpr (Int.cast_ne_zero.mpr hs1)))
  refine ⟨r₁, s₁, r₂, s₂, hv₁L, hv₂L, hdet_v, ?_⟩
  have habs : ∀ {a : ℝ}, 0 < a → ∀ z : ℝ, |a * z| = a * |z| := fun ha z ↦ by
    rw [abs_mul, abs_of_pos ha]
  have hdetZ : (r₁ : ℝ) * (s₂ : ℝ) - (r₂ : ℝ) * (s₁ : ℝ) = (d : ℝ) := by exact_mod_cast hdet_v
  have hdetR : (a₁ * r₁) * (a₂ * s₂) - (a₁ * r₂) * (a₂ * s₁) = (d : ℝ) * a₁ * a₂ := by
    linear_combination a₁ * a₂ * hdetZ
  have hdetR_pos : 0 < (a₁ * r₁) * (a₂ * s₂) - (a₁ * r₂) * (a₂ * s₁) := hdetR.symm ▸ by positivity
  have hstep : ∀ k : ℤ, |a₁ * r₂| + |a₂ * s₂| ≤
      |a₁ * r₂ + (k : ℝ) * (a₁ * r₁)| + |a₂ * s₂ + (k : ℝ) * (a₂ * s₁)| := fun k ↦ by
    have hge : N (r₂, s₂) ≤ N ((r₂, s₂) + k • (r₁, s₁)) := by
      by_contra hlt
      have hmin := hu_min ((r₁, s₁), (r₂, s₂) + k • (r₁, s₁)) ⟨by linarith [hu_mem.1], hv₁L,
        AddSubgroup.add_mem L hv₂L (AddSubgroup.zsmul_mem L hv₁L k), by
          dsimp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
          linarith [hdet_v, show r₁ * (s₂ + k * s₁) - (r₂ + k * r₁) * s₁ = r₁ * s₂ - r₂ * s₁ by
            ring]⟩
      dsimp only at hmin
      linarith
    dsimp only [N, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hge
    push_cast at hge
    rwa [habs ha₁, habs ha₂,
      show a₁ * r₂ + (k : ℝ) * (a₁ * r₁) = a₁ * ((r₂ : ℝ) + (k : ℝ) * (r₁ : ℝ)) by ring,
      show a₂ * s₂ + (k : ℝ) * (a₂ * s₁) = a₂ * ((s₂ : ℝ) + (k : ℝ) * (s₁ : ℝ)) by ring,
      habs ha₁, habs ha₂]
  rw [← habs ha₁, ← habs ha₂, ← habs ha₁, ← habs ha₂]
  linarith [l1_gauss_symm_bound (by simpa only [habs ha₁, habs ha₂] using hlam₁_pos)
    (by simpa only [habs ha₁, habs ha₂] using hlam₁₂) hdetR_pos
    fun ε hε ↦ hε.elim (fun h1 ↦ by simpa [h1] using hstep 1)
      fun h2 ↦ by simpa [h2] using hstep (-1)]

/-- First gcd-normalized Cramer exponent $m_1$. -/
def redExpOne (r₁ s₁ r₂ s₂ : ℤ) (c₁ c₂ : ℕ) : ℤ :=
  (s₂ * (c₁ : ℤ) + r₂ * (c₂ : ℤ)) /
    (Nat.gcd (s₂ * (c₁ : ℤ) + r₂ * (c₂ : ℤ)).natAbs (s₁ * (c₁ : ℤ) + r₁ * (c₂ : ℤ)).natAbs : ℤ)

/-- Second gcd-normalized Cramer exponent $m_2$. -/
def redExpTwo (r₁ s₁ r₂ s₂ : ℤ) (c₁ c₂ : ℕ) : ℤ :=
  -(s₁ * (c₁ : ℤ) + r₁ * (c₂ : ℤ)) /
    (Nat.gcd (s₂ * (c₁ : ℤ) + r₂ * (c₂ : ℤ)).natAbs (s₁ * (c₁ : ℤ) + r₁ * (c₂ : ℤ)).natAbs : ℤ)

/-- The reduced bases $\gamma_i = \alpha_1^{r_i} \alpha_2^{s_i}$ are nonzero $p$-adic units. -/
theorem reduced_bases_units {p : ℕ} (hp : p.Prime) {α₁ α₂ : ℚ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hv₁ : padicValRat p α₁ = 0) (hv₂ : padicValRat p α₂ = 0) (r₁ s₁ r₂ s₂ : ℤ) :
    α₁ ^ r₁ * α₂ ^ s₁ ≠ 0 ∧ α₁ ^ r₂ * α₂ ^ s₂ ≠ 0 ∧
      padicValRat p (α₁ ^ r₁ * α₂ ^ s₁) = 0 ∧ padicValRat p (α₁ ^ r₂ * α₂ ^ s₂) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨mul_ne_zero (zpow_ne_zero r₁ hα₁) (zpow_ne_zero s₁ hα₂),
    mul_ne_zero (zpow_ne_zero r₂ hα₁) (zpow_ne_zero s₂ hα₂), ?_, ?_⟩
  · rw [padicValRat.mul (zpow_ne_zero r₁ hα₁) (zpow_ne_zero s₁ hα₂),
      padicValRat.zpow, padicValRat.zpow, hv₁, hv₂, mul_zero, mul_zero, add_zero]
  · rw [padicValRat.mul (zpow_ne_zero r₂ hα₁) (zpow_ne_zero s₂ hα₂),
      padicValRat.zpow, padicValRat.zpow, hv₁, hv₂, mul_zero, mul_zero, add_zero]

private theorem zpow_pair_mul_eq {α₁ α₂ : ℚ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (r₁ s₁ r₂ s₂ k₁ k₂ : ℤ) :
    (α₁ ^ r₁ * α₂ ^ s₁) ^ k₁ * (α₁ ^ r₂ * α₂ ^ s₂) ^ k₂ =
      α₁ ^ (r₁ * k₁ + r₂ * k₂) * α₂ ^ (s₁ * k₁ + s₂ * k₂) := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    mul_mul_mul_comm, ← zpow_add₀ hα₁, ← zpow_add₀ hα₂]

/-- Nonsingular exponent transformations preserve multiplicative independence over $\mathbb{Q}$. -/
theorem reduced_bases_mulIndep {α₁ α₂ : ℚ}
    (hindep : α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    {r₁ s₁ r₂ s₂ : ℤ} (hdet : r₁ * s₂ - r₂ * s₁ ≠ 0) :
    ∀ k₁ k₂ : ℤ, (α₁ ^ r₁ * α₂ ^ s₁) ^ k₁ * (α₁ ^ r₂ * α₂ ^ s₂) ^ k₂ = 1 →
      k₁ = 0 ∧ k₂ = 0 := fun k₁ k₂ hmul ↦ by
  rw [zpow_pair_mul_eq hindep.1 hindep.2.1] at hmul
  obtain ⟨heq1, heq2⟩ := hindep.2.2 (r₁ * k₁ + r₂ * k₂) (s₁ * k₁ + s₂ * k₂) hmul
  exact ⟨(mul_eq_zero.mp (by linear_combination s₂ * heq1 - r₂ * heq2 :
      (r₁ * s₂ - r₂ * s₁) * k₁ = 0)).resolve_left hdet,
    (mul_eq_zero.mp (by linear_combination r₁ * heq2 - s₁ * heq1 :
      (r₁ * s₂ - r₂ * s₁) * k₂ = 0)).resolve_left hdet⟩

/-- Both reduced bases satisfy the normalized $g = 1$ Bugeaud--Laurent order condition. -/
theorem reduced_bases_order_g_one {p : ℕ} (hp : p.Prime) {α₁ α₂ : ℚ}
    (hindep : α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    {r₁ s₁ r₂ s₂ : ℤ} (hmem₁ : (r₁, s₁) ∈ ordKernel p α₁ α₂)
    (hmem₂ : (r₂, s₂) ∈ ordKernel p α₁ α₂) (hdet : r₁ * s₂ - r₂ * s₁ ≠ 0) :
    (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (α₁ ^ r₁ * α₂ ^ s₁ - 1) ∧
      (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (α₁ ^ r₂ * α₂ ^ s₂ - 1) := by
  rw [mem_ordKernel_iff hp] at hmem₁ hmem₂
  exact ⟨hmem₁.resolve_left fun h1 ↦
      hdet (by simp [(hindep.2.2 r₁ s₁ h1).1, (hindep.2.2 r₁ s₁ h1).2]),
    hmem₂.resolve_left fun h2 ↦ hdet (by simp [(hindep.2.2 r₂ s₂ h2).1, (hindep.2.2 r₂ s₂ h2).2])⟩

/-- Logarithmic Weil height bounds and product bound $a'_1 a'_2 \le 2 g_0 a_1 a_2$. -/
theorem reduced_bases_heights {p g d : ℕ} (hp : p.Prime) (_hd : 1 ≤ d) (hd_le : d ≤ effOrder p g)
    {α₁ α₂ : ℚ} {a₁ a₂ : ℝ} (ha₁ : max (Height.logHeight₁ α₁) (Real.log p) ≤ a₁)
    (ha₂ : max (Height.logHeight₁ α₂) (Real.log p) ≤ a₂) {r₁ s₁ r₂ s₂ : ℤ}
    (hdet : r₁ * s₂ - r₂ * s₁ = (d : ℤ))
    (hprod : (a₁ * |(r₁ : ℝ)| + a₂ * |(s₁ : ℝ)|) *
      (a₁ * |(r₂ : ℝ)| + a₂ * |(s₂ : ℝ)|) ≤ 2 * (d : ℝ) * a₁ * a₂) :
    max (Height.logHeight₁ (α₁ ^ r₁ * α₂ ^ s₁)) (Real.log p) ≤
        a₁ * |(r₁ : ℝ)| + a₂ * |(s₁ : ℝ)| ∧
      max (Height.logHeight₁ (α₁ ^ r₂ * α₂ ^ s₂)) (Real.log p) ≤
        a₁ * |(r₂ : ℝ)| + a₂ * |(s₂ : ℝ)| ∧
      (a₁ * |(r₁ : ℝ)| + a₂ * |(s₁ : ℝ)|) *
        (a₁ * |(r₂ : ℝ)| + a₂ * |(s₂ : ℝ)|) ≤ 2 * (effOrder p g : ℝ) * a₁ * a₂ := by
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have ha₁_pos : 0 < a₁ := hlogp_pos.trans_le ((le_max_right _ _).trans ha₁)
  have ha₂_pos : 0 < a₂ := hlogp_pos.trans_le ((le_max_right _ _).trans ha₂)
  have hbound_vec : ∀ r s : ℤ, (r, s) ≠ (0, 0) →
      max (Height.logHeight₁ (α₁ ^ r * α₂ ^ s)) (Real.log p) ≤ a₁ * |(r : ℝ)| + a₂ * |(s : ℝ)| :=
    fun r s hrs ↦ by
      have h1Z : 1 ≤ r.natAbs + s.natAbs := by_contra fun h0 ↦
        hrs (Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega)))
      have hsum_ge1 : (1 : ℝ) ≤ |(r : ℝ)| + |(s : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs]
        exact_mod_cast h1Z
      refine max_le ?_ (by
        nlinarith [hsum_ge1, (le_max_right _ _).trans ha₁, (le_max_right _ _).trans ha₂,
          abs_nonneg (r : ℝ), abs_nonneg (s : ℝ)])
      have hmul := Height.logHeight₁_mul_le (α₁ ^ r) (α₂ ^ s)
      rw [Height.logHeight₁_zpow, Height.logHeight₁_zpow, Nat.cast_natAbs, Int.cast_abs,
        Nat.cast_natAbs, Int.cast_abs] at hmul
      nlinarith [hmul, (le_max_left _ _).trans ha₁, (le_max_left _ _).trans ha₂,
        abs_nonneg (r : ℝ), abs_nonneg (s : ℝ)]
  have hmul_pos : 0 ≤ 2 * a₁ * a₂ := by positivity
  exact ⟨hbound_vec r₁ s₁ fun h0 ↦ absurd (by simp [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2] :
      r₁ * s₂ - r₂ * s₁ = 0) (by omega),
    hbound_vec r₂ s₂ fun h0 ↦ absurd (by simp [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2] :
      r₁ * s₂ - r₂ * s₁ = 0) (by omega),
    hprod.trans (by
      nlinarith [hmul_pos, show (d : ℝ) ≤ (effOrder p g : ℝ) by exact_mod_cast hd_le])⟩

/-- Raw Cramer identity for $\alpha_1^{g_0 c_1} \alpha_2^{-g_0 c_2}$ in $(\gamma_1, \gamma_2)$. -/
theorem cramer_raw_zpow_eq {g₀ d c₁ c₂ : ℕ} (hdvd : d ∣ g₀) {α₁ α₂ : ℚ} (hα₁ : α₁ ≠ 0)
    (hα₂ : α₂ ≠ 0) {r₁ s₁ r₂ s₂ : ℤ} (hdet : r₁ * s₂ - r₂ * s₁ = (d : ℤ)) :
    (α₁ ^ r₁ * α₂ ^ s₁) ^ (((g₀ / d : ℕ) : ℤ) * (s₂ * (c₁ : ℤ) + r₂ * (c₂ : ℤ))) *
      (α₁ ^ r₂ * α₂ ^ s₂) ^ (-(((g₀ / d : ℕ) : ℤ) * (s₁ * (c₁ : ℤ) + r₁ * (c₂ : ℤ)))) =
      α₁ ^ (g₀ * c₁) * (α₂ ^ (g₀ * c₂))⁻¹ := by
  have hZ : (d : ℤ) * ((g₀ / d : ℕ) : ℤ) = (g₀ : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
  set M₁ : ℤ := ((g₀ / d : ℕ) : ℤ) * (s₂ * (c₁ : ℤ) + r₂ * (c₂ : ℤ))
  set M₂ : ℤ := -(((g₀ / d : ℕ) : ℤ) * (s₁ * (c₁ : ℤ) + r₁ * (c₂ : ℤ)))
  rw [zpow_pair_mul_eq hα₁ hα₂,
    show r₁ * M₁ + r₂ * M₂ = ((g₀ * c₁ : ℕ) : ℤ) by
      push_cast
      linear_combination (c₁ : ℤ) * ((g₀ / d : ℕ) : ℤ) * hdet + (c₁ : ℤ) * hZ,
    show s₁ * M₁ + s₂ * M₂ = -((g₀ * c₂ : ℕ) : ℤ) by
      push_cast
      linear_combination -(c₂ : ℤ) * ((g₀ / d : ℕ) : ℤ) * hdet - (c₂ : ℤ) * hZ,
    zpow_natCast, zpow_neg, zpow_natCast]

private theorem cramer_gcd_pos_and_dvd {d c₁ : ℕ} (c₂ : ℕ) (hd : 1 ≤ d) (hc₁ : 1 ≤ c₁)
    {r₁ s₁ r₂ s₂ : ℤ} (hdet : r₁ * s₂ - r₂ * s₁ = (d : ℤ)) :
    let u₁ : ℤ := s₂ * (c₁ : ℤ) + r₂ * (c₂ : ℤ)
    let v₂ : ℤ := s₁ * (c₁ : ℤ) + r₁ * (c₂ : ℤ)
    let t : ℕ := Nat.gcd u₁.natAbs v₂.natAbs
    1 ≤ t ∧ (Nat.Coprime c₁ c₂ → t ∣ d) := by
  set u₁ : ℤ := s₂ * (c₁ : ℤ) + r₂ * (c₂ : ℤ)
  set v₂ : ℤ := s₁ * (c₁ : ℤ) + r₁ * (c₂ : ℤ)
  set t : ℕ := Nat.gcd u₁.natAbs v₂.natAbs
  have hcram1 : r₁ * u₁ + r₂ * (-v₂) = ((d * c₁ : ℕ) : ℤ) := by
    push_cast
    linear_combination (c₁ : ℤ) * hdet
  have hcram2 : s₁ * u₁ + s₂ * (-v₂) = -((d * c₂ : ℕ) : ℤ) := by
    push_cast
    linear_combination -(c₂ : ℤ) * hdet
  refine ⟨Nat.pos_of_ne_zero fun h0 ↦ by
    rw [Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).1,
      Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).2] at hcram1
    exact absurd hcram1 (by simpa using (Nat.mul_pos hd hc₁).ne), fun hcop ↦ ?_⟩
  have ht_u1 : (t : ℤ) ∣ u₁ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have ht_v2 : (t : ℤ) ∣ -v₂ := dvd_neg.mpr (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
  have hdvd_gcd := Nat.dvd_gcd
    (Int.natCast_dvd_natCast.mp
      (hcram1 ▸ dvd_add (dvd_mul_of_dvd_right ht_u1 r₁) (dvd_mul_of_dvd_right ht_v2 r₂)))
    (Int.natCast_dvd_natCast.mp (dvd_neg.mp
      (hcram2 ▸ dvd_add (dvd_mul_of_dvd_right ht_u1 s₁) (dvd_mul_of_dvd_right ht_v2 s₂))))
  rwa [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hdvd_gcd

/-- Coprimality, $p$-indivisibility, and scaled height bound for `(redExpOne, redExpTwo)`. -/
theorem redExp_coprime_and_bound {p d c₁ : ℕ} (c₂ : ℕ) (hp : p.Prime) (hd : 1 ≤ d) (hc₁ : 1 ≤ c₁)
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {r₁ s₁ r₂ s₂ : ℤ}
    (hdet : r₁ * s₂ - r₂ * s₁ = (d : ℤ)) :
    Nat.Coprime (redExpOne r₁ s₁ r₂ s₂ c₁ c₂).natAbs (redExpTwo r₁ s₁ r₂ s₂ c₁ c₂).natAbs ∧
      (¬ (p : ℤ) ∣ redExpOne r₁ s₁ r₂ s₂ c₁ c₂ ∨ ¬ (p : ℤ) ∣ redExpTwo r₁ s₁ r₂ s₂ c₁ c₂) ∧
      |(redExpOne r₁ s₁ r₂ s₂ c₁ c₂ : ℝ)| / (a₁ * |(r₂ : ℝ)| + a₂ * |(s₂ : ℝ)|) +
        |(redExpTwo r₁ s₁ r₂ s₂ c₁ c₂ : ℝ)| / (a₁ * |(r₁ : ℝ)| + a₂ * |(s₁ : ℝ)|) ≤
        2 * ((c₁ : ℝ) / a₂ + (c₂ : ℝ) / a₁) := by
  set u₁ : ℤ := s₂ * (c₁ : ℤ) + r₂ * (c₂ : ℤ)
  set v₂ : ℤ := s₁ * (c₁ : ℤ) + r₁ * (c₂ : ℤ)
  set t : ℕ := Nat.gcd u₁.natAbs v₂.natAbs
  have ht_pos : 0 < t := (cramer_gcd_pos_and_dvd c₂ hd hc₁ hdet).1
  have hdiv_nat : ∀ x : ℤ, (t : ℤ) ∣ x → (x / (t : ℤ)).natAbs = x.natAbs / t := fun x ⟨k, hk⟩ ↦ by
    rw [hk, Int.mul_ediv_cancel_left _ (by omega : (t : ℤ) ≠ 0), Int.natAbs_mul,
      Int.natAbs_natCast, Nat.mul_div_cancel_left _ ht_pos]
  have hm₁_nat : (redExpOne r₁ s₁ r₂ s₂ c₁ c₂).natAbs = u₁.natAbs / t :=
    hdiv_nat u₁ (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
  have hm₂_nat : (redExpTwo r₁ s₁ r₂ s₂ c₁ c₂).natAbs = v₂.natAbs / t :=
    Int.natAbs_neg v₂ ▸ hdiv_nat (-v₂) (dvd_neg.mpr (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)))
  have hcop : Nat.Coprime (redExpOne r₁ s₁ r₂ s₂ c₁ c₂).natAbs
      (redExpTwo r₁ s₁ r₂ s₂ c₁ c₂).natAbs := hm₁_nat ▸ hm₂_nat ▸ Nat.coprime_div_gcd_div_gcd ht_pos
  refine ⟨hcop, by
    by_contra hboth
    push Not at hboth
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
      (Int.natCast_dvd.mp hboth.1) (Int.natCast_dvd.mp hboth.2)), ?_⟩
  have habs_le : ∀ (m s r : ℤ), m.natAbs ≤ (s * (c₁ : ℤ) + r * (c₂ : ℤ)).natAbs →
      |(m : ℝ)| ≤ |(s : ℝ)| * (c₁ : ℝ) + |(r : ℝ)| * (c₂ : ℝ) := fun m s r hle ↦ by
    have hc : |(m : ℝ)| ≤ |((s * (c₁ : ℤ) + r * (c₂ : ℤ) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact_mod_cast hle
    push_cast at hc
    refine hc.trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (a := (c₁ : ℝ)) (Nat.cast_nonneg' c₁),
      abs_of_nonneg (a := (c₂ : ℝ)) (Nat.cast_nonneg' c₂)]
  have hpos_vec : ∀ r s : ℤ, (r, s) ≠ (0, 0) → 0 < a₁ * |(r : ℝ)| + a₂ * |(s : ℝ)| :=
    fun r s hrs ↦ (ne_or_eq r 0).elim
      (fun hr ↦ add_pos_of_pos_of_nonneg (mul_pos ha₁ (abs_pos.mpr (Int.cast_ne_zero.mpr hr)))
        (by positivity))
      fun hr ↦ add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos ha₂ (abs_pos.mpr (Int.cast_ne_zero.mpr fun hs ↦ hrs (Prod.ext hr hs))))
  have ha'₂_pos := hpos_vec r₂ s₂ fun h0 ↦
    absurd (by simp [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2] : r₁ * s₂ - r₂ * s₁ = 0) (by omega)
  have ha'₁_pos := hpos_vec r₁ s₁ fun h0 ↦
    absurd (by simp [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2] : r₁ * s₂ - r₂ * s₁ = 0) (by omega)
  have hfrac : ∀ R S : ℝ, 0 < a₁ * R + a₂ * S → 0 ≤ R → 0 ≤ S →
      (S * (c₁ : ℝ) + R * (c₂ : ℝ)) / (a₁ * R + a₂ * S) ≤ (c₁ : ℝ) / a₂ + (c₂ : ℝ) / a₁ :=
    fun R S hden _ _ ↦ (div_le_iff₀ hden).mpr (by
      rw [show ((c₁ : ℝ) / a₂ + (c₂ : ℝ) / a₁) * (a₁ * R + a₂ * S) =
          (S * (c₁ : ℝ) + R * (c₂ : ℝ)) + ((c₁ : ℝ) * a₁ * R / a₂ + (c₂ : ℝ) * a₂ * S / a₁) by
        field_simp [ha₁.ne', ha₂.ne']
        ring]
      linarith [show 0 ≤ (c₁ : ℝ) * a₁ * R / a₂ + (c₂ : ℝ) * a₂ * S / a₁ by positivity])
  linarith [(div_le_div_of_nonneg_right
      (habs_le _ s₂ r₂ (hm₁_nat ▸ Nat.div_le_self u₁.natAbs t)) ha'₂_pos.le).trans
      (hfrac |(r₂ : ℝ)| |(s₂ : ℝ)| ha'₂_pos (abs_nonneg _) (abs_nonneg _)),
    (div_le_div_of_nonneg_right
      (habs_le _ s₁ r₁ (hm₂_nat ▸ Nat.div_le_self v₂.natAbs t)) ha'₁_pos.le).trans
      (hfrac |(r₁ : ℝ)| |(s₁ : ℝ)| ha'₁_pos (abs_nonneg _) (abs_nonneg _))]

/-- **Master Normalized $g = 1$ Valuation Reduction Theorem** on `ordKernel p α₁ α₂`. -/
theorem padicValRat_le_reduced_g_one {p g b₁ b₂ : ℕ} (hp : p.Prime) (hg : 1 ≤ g)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) {α₁ α₂ : ℚ} (hv₁ : padicValRat p α₁ = 0)
    (hv₂ : padicValRat p α₂ = 0)
    (hindep : α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hodd : 3 ≤ p → 1 ≤ padicValRat p (α₁ ^ g - 1) ∧ 1 ≤ padicValRat p (α₂ ^ g - 1))
    (heven : p = 2 → 2 ≤ padicValRat 2 (α₁ ^ g - 1) ∧ 2 ≤ padicValRat 2 (α₂ ^ g - 1))
    {r₁ s₁ r₂ s₂ : ℤ} (hmem₁ : (r₁, s₁) ∈ ordKernel p α₁ α₂)
    (hmem₂ : (r₂, s₂) ∈ ordKernel p α₁ α₂)
    (hdet : r₁ * s₂ - r₂ * s₁ = (Nat.card ((ℤ × ℤ) ⧸ ordKernel p α₁ α₂) : ℤ)) :
    padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) ≤ (if p = 2 then 1 else 0) ∨
      padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) ≤
        padicValRat p ((α₁ ^ r₁ * α₂ ^ s₁) ^
            (redExpOne r₁ s₁ r₂ s₂ (b₁ / Nat.gcd b₁ b₂) (b₂ / Nat.gcd b₁ b₂)) *
          (α₁ ^ r₂ * α₂ ^ s₂) ^
            (redExpTwo r₁ s₁ r₂ s₂ (b₁ / Nat.gcd b₁ b₂) (b₂ / Nat.gcd b₁ b₂)) - 1) +
          (padicValNat p (Nat.gcd b₁ b₂) : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  if htriv : padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) ≤ (if p = 2 then 1 else 0) then exact Or.inl htriv
  else
    right
    obtain ⟨_, hd_pos, hd_dvd_g0, _⟩ :=
      ordKernel_quotient_cyclic hp hg hindep.1 hindep.2.1 hv₁ hv₂ hodd heven
    set d_lat := Nat.card ((ℤ × ℤ) ⧸ ordKernel p α₁ α₂)
    obtain ⟨hc₁, _, hcop_c⟩ := coprime_exp_bounds hb₁ hb₂
    obtain ⟨hndvd_d₀, _, _⟩ := coprime_exp_decomp hp hb₁ hb₂
    obtain ⟨hd0_pos, hW_ne0, hvW, hW_ne1, hval_m, hval_b⟩ :=
      mulIndep_coprime_ratio hp hb₁ hb₂ hv₁ hv₂ hindep
    set k := padicValNat p (Nat.gcd b₁ b₂)
    set c₁ := b₁ / Nat.gcd b₁ b₂
    set c₂ := b₂ / Nat.gcd b₁ b₂
    obtain ⟨hγ₁_ne, hγ₂_ne, hvγ₁, hvγ₂⟩ :=
      reduced_bases_units hp hindep.1 hindep.2.1 hv₁ hv₂ r₁ s₁ r₂ s₂
    have hγ_ind := reduced_bases_mulIndep hindep (by omega : r₁ * s₂ - r₂ * s₁ ≠ 0)
    set m₁ : ℤ := redExpOne r₁ s₁ r₂ s₂ c₁ c₂
    set m₂ : ℤ := redExpTwo r₁ s₁ r₂ s₂ c₁ c₂
    have hcop_m : Nat.Coprime m₁.natAbs m₂.natAbs :=
      (redExp_coprime_and_bound c₂ hp hd_pos hc₁ zero_lt_one zero_lt_one hdet).1
    set Z : ℚ := (α₁ ^ r₁ * α₂ ^ s₁) ^ m₁ * (α₁ ^ r₂ * α₂ ^ s₂) ^ m₂
    have hZ_ne0 : Z ≠ 0 := mul_ne_zero (zpow_ne_zero m₁ hγ₁_ne) (zpow_ne_zero m₂ hγ₂_ne)
    have hvZ : padicValRat p Z = 0 := by
      rw [padicValRat.mul (zpow_ne_zero m₁ hγ₁_ne) (zpow_ne_zero m₂ hγ₂_ne),
        padicValRat.zpow, padicValRat.zpow, hvγ₁, hvγ₂, mul_zero, mul_zero, add_zero]
    have hZ_ne1 : Z ≠ 1 := fun hZ1 ↦ by
      obtain ⟨hm10, hm20⟩ := hγ_ind m₁ m₂ hZ1
      rw [hm10, hm20] at hcop_m
      simp at hcop_m
    have hZ_ord : (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (Z - 1) := by
      have hmZ := (mem_ordKernel_iff hp).mp (AddSubgroup.add_mem _
        (AddSubgroup.zsmul_mem _ hmem₁ m₁) (AddSubgroup.zsmul_mem _ hmem₂ m₂))
      rw [show α₁ ^ (m₁ • (r₁, s₁) + m₂ • (r₂, s₂)).1 *
          α₂ ^ (m₁ • (r₁, s₁) + m₂ • (r₂, s₂)).2 = Z by
        dsimp only [Z, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [zpow_pair_mul_eq hindep.1 hindep.2.1, mul_comm r₁ m₁, mul_comm r₂ m₂,
          mul_comm s₁ m₁, mul_comm s₂ m₂]] at hmZ
      exact hmZ.resolve_left hZ_ne1
    set u₁ : ℤ := s₂ * (c₁ : ℤ) + r₂ * (c₂ : ℤ)
    set v₂ : ℤ := s₁ * (c₁ : ℤ) + r₁ * (c₂ : ℤ)
    set t : ℕ := Nat.gcd u₁.natAbs v₂.natAbs
    obtain ⟨ht_pos, ht_dvd_imp⟩ := cramer_gcd_pos_and_dvd c₂ hd_pos hc₁ hdet
    have ht_dvd_dlat : t ∣ d_lat := ht_dvd_imp hcop_c
    set W : ℚ := α₁ ^ c₁ * (α₂ ^ c₂)⁻¹
    have hZt_eq : Z ^ t = W ^ d_lat := by
      have htm1 : (t : ℤ) * m₁ = u₁ :=
        Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
      have htm2 : (t : ℤ) * m₂ = -v₂ :=
        Int.mul_ediv_cancel' (dvd_neg.mpr (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)))
      have hraw := cramer_raw_zpow_eq (c₁ := c₁) (c₂ := c₂) (dvd_refl d_lat)
        hindep.1 hindep.2.1 hdet
      rw [Nat.div_self hd_pos, Nat.cast_one, one_mul, one_mul] at hraw
      rw [← zpow_natCast Z t, show Z ^ (t : ℤ) =
        (α₁ ^ r₁ * α₂ ^ s₁) ^ u₁ * (α₁ ^ r₂ * α₂ ^ s₂) ^ (-v₂) by
          dsimp only [Z]
          rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm m₁ (t : ℤ), mul_comm m₂ (t : ℤ),
            htm1, htm2], hraw]
      simp only [W, mul_pow, inv_pow, ← pow_mul, mul_comm c₁ d_lat, mul_comm c₂ d_lat]
    by_cases hp2 : p = 2
    · subst hp2
      have hZ_ord2 : 2 ≤ padicValRat 2 (Z - 1) := by simpa only [↓reduceIte] using hZ_ord
      rcases (effOrder_two hg).elim (fun hg1 ↦ Or.inl (Nat.dvd_one.mp (hg1 ▸ hd_dvd_g0)))
          fun hg2 ↦ (Nat.dvd_prime Nat.prime_two).mp (hg2 ▸ hd_dvd_g0) with hd1 | hd2
      · have ht1 : t = 1 := Nat.dvd_one.mp (hd1 ▸ ht_dvd_dlat)
        rw [ht1, hd1, pow_one, pow_one] at hZt_eq
        rw [← hZt_eq] at hval_b
        rw [hval_b, (padicValRat_pow_prime_pow_sub_one Nat.prime_two hd0_pos hndvd_d₀
          hZ_ne0 hvZ hZ_ne1 (by simpa only [↓reduceIte] using hZ_ord2)).2]
      · have hW2_le : padicValRat 2 (W ^ 2 - 1) ≤ padicValRat 2 (Z - 1) + 1 := by
          rw [show W ^ 2 = Z ^ t by rw [← hd2, hZt_eq]]
          rcases (Nat.dvd_prime Nat.prime_two).mp (hd2 ▸ ht_dvd_dlat) with ht1 | ht2
          · rw [ht1, pow_one]
            omega
          · rw [ht2, (padicValRat_pow_prime_eq Nat.prime_two hZ_ne1
              (by simpa only [↓reduceIte] using hZ_ord2)).2]
        rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · have hpow0 : 2 ^ k * (Nat.gcd b₁ b₂ / 2 ^ k) = Nat.gcd b₁ b₂ / 2 ^ k := by
            rw [hk0, pow_zero, one_mul]
          rw [hpow0] at hval_b
          simp only [↓reduceIte] at htriv
          obtain ⟨hW_ord2, hlte0⟩ := lte_ratio_two_odd_exp hd0_pos hndvd_d₀ hW_ne0 hvW
            (by simpa using hW_ne1 1 le_rfl) (by omega)
          linarith [hval_b, hlte0, hW2_le,
            (padicValRat_pow_prime_eq Nat.prime_two (by simpa using hW_ne1 1 le_rfl)
              (by simpa only [↓reduceIte] using hW_ord2)).2,
            show (k : ℤ) = 0 by exact_mod_cast hk0]
        · linarith [hval_b, hW2_le, (lte_two_from_sq hd0_pos hndvd_d₀ hW_ne0 hvW hW_ne1).2 hk_pos,
            show ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) by omega]
    · have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
      have hlte := (padicValRat_lte_odd hp hp3 hg hb₁ hb₂ hv₁ hv₂ hindep (hodd hp3)).resolve_left
        (by simpa [hp2] using htriv)
      set g₀ := effOrder p g
      obtain ⟨hg₀_pos, _, _⟩ := effOrder_bounds hp hg
      set q : ℕ := t * (g₀ / d_lat)
      have hq_pos : 1 ≤ q :=
        Nat.mul_pos ht_pos (Nat.div_pos (Nat.le_of_dvd hg₀_pos hd_dvd_g0) hd_pos)
      have hq_dvd : q ∣ g₀ := by
        rw [← Nat.mul_div_cancel' hd_dvd_g0]
        exact Nat.mul_dvd_mul_right ht_dvd_dlat (g₀ / d_lat)
      have hndvd_q : ¬ p ∣ q := fun hpq ↦
        (hp.coprime_iff_not_dvd.mp (effOrder_odd_prime hp hg hp3).1) (hpq.trans hq_dvd)
      have hWg0_val : padicValRat p (W ^ g₀ - 1) = padicValRat p (Z - 1) :=
        (show Z ^ q = W ^ g₀ by rw [pow_mul, hZt_eq, ← pow_mul, Nat.mul_div_cancel' hd_dvd_g0]) ▸
          (padicValRat_pow_coprime_eq hp hq_pos hndvd_q hZ_ne0 hvZ hZ_ne1
            (by simpa only [hp2, ↓reduceIte] using hZ_ord)).2
      change padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) ≤
        padicValRat p (α₁ ^ (g₀ * c₁) - α₂ ^ (g₀ * c₂)) + (k : ℤ) at hlte
      rwa [hval_m g₀ hg₀_pos, hWg0_val] at hlte

/-- Single-logarithm Liouville bound when one of the coprime exponents $(m_1, m_2)$ vanishes. -/
theorem padicValRat_single_log_le {p : ℕ} (_hp : p.Prime) {γ₁ γ₂ : ℚ}
    (_hγ₁ : γ₁ ≠ 0) (_hγ₂ : γ₂ ≠ 0) {m₁ m₂ : ℤ} (hcop : Nat.Coprime m₁.natAbs m₂.natAbs)
    (hzero : m₁ = 0 ∨ m₂ = 0) :
    (padicValRat p (γ₁ ^ m₁ * γ₂ ^ m₂ - 1) : ℝ) * Real.log p ≤
      max (Height.logHeight₁ γ₁) (Height.logHeight₁ γ₂) + Real.log 2 := by
  have htw : Height.totalWeight ℚ = 1 :=
    NumberField.totalWeight_eq_finrank ℚ ▸ Module.finrank_self ℚ
  have h1 : ∀ (γ : ℚ) (m : ℤ), m.natAbs = 1 →
      (padicValRat p (γ ^ m - 1) : ℝ) * Real.log p ≤ Height.logHeight₁ γ + Real.log 2 := by
    intro γ m hm
    have hsub := Height.logHeight₁_sub_le (γ ^ m) 1
    rw [htw, Nat.cast_one, one_mul, Height.logHeight₁_zpow, hm, Nat.cast_one, one_mul,
      Height.logHeight₁_one, add_zero] at hsub
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (padicValRat p (γ ^ m - 1) : ℝ))
      (Real.log_natCast_nonneg p), Rat.abs_padicValRat_mul_log_le_logHeight₁ p (γ ^ m - 1)]
  rcases hzero with rfl | rfl
  · rw [zpow_zero, one_mul]
    linarith [h1 γ₂ m₂ (by simpa using hcop),
      le_max_right (Height.logHeight₁ γ₁) (Height.logHeight₁ γ₂)]
  · rw [zpow_zero, mul_one]
    linarith [h1 γ₁ m₁ (by simpa using hcop),
      le_max_left (Height.logHeight₁ γ₁) (Height.logHeight₁ γ₂)]

/-- Sign-normalization bridge to $\delta_1^{|m_1|} - \delta_2^{|m_2|}$ preserving valuations. -/
theorem padicValRat_signed_zpow_eq_pow_sub_pow {p : ℕ} (hp : p.Prime) {γ₁ γ₂ : ℚ} (_hγ₁ : γ₁ ≠ 0)
    (hγ₂ : γ₂ ≠ 0) (_hv₁ : padicValRat p γ₁ = 0) (hv₂ : padicValRat p γ₂ = 0) {m₁ m₂ : ℤ}
    (_hm₁ : m₁ ≠ 0) (_hm₂ : m₂ ≠ 0) (hne : γ₁ ^ m₁ * γ₂ ^ m₂ - 1 ≠ 0) :
    let δ₁ : ℚ := if 0 < m₁ then γ₁ else γ₁⁻¹
    let δ₂ : ℚ := if 0 < m₂ then γ₂⁻¹ else γ₂
    Height.logHeight₁ δ₁ = Height.logHeight₁ γ₁ ∧ Height.logHeight₁ δ₂ = Height.logHeight₁ γ₂ ∧
      padicValRat p (γ₁ ^ m₁ * γ₂ ^ m₂ - 1) = padicValRat p (δ₁ ^ m₁.natAbs - δ₂ ^ m₂.natAbs) := by
  have : Fact p.Prime := ⟨hp⟩
  intro δ₁ δ₂
  have h₁ : Height.logHeight₁ δ₁ = Height.logHeight₁ γ₁ ∧ δ₁ ^ m₁.natAbs = γ₁ ^ m₁ := by
    dsimp only [δ₁]
    split_ifs with h1
    · exact ⟨rfl, by rw [← zpow_natCast, Int.natAbs_of_nonneg h1.le]⟩
    · exact ⟨Height.logHeight₁_inv γ₁, by rw [inv_pow, ← zpow_natCast, ← zpow_neg,
        show -(m₁.natAbs : ℤ) = m₁ by linarith [Int.ofNat_natAbs_of_nonpos (le_of_not_gt h1)]]⟩
  have h₂ : Height.logHeight₁ δ₂ = Height.logHeight₁ γ₂ ∧ δ₂ ≠ 0 ∧ padicValRat p δ₂ = 0 ∧
      (δ₂ ^ m₂.natAbs)⁻¹ = γ₂ ^ m₂ := by
    dsimp only [δ₂]
    split_ifs with h2
    · exact ⟨Height.logHeight₁_inv γ₂, inv_ne_zero hγ₂, by rw [padicValRat.inv, hv₂, neg_zero],
        by rw [inv_pow, inv_inv, ← zpow_natCast, Int.natAbs_of_nonneg h2.le]⟩
    · exact ⟨rfl, hγ₂, hv₂, by rw [← zpow_natCast, ← zpow_neg,
        show -(m₂.natAbs : ℤ) = m₂ by linarith [Int.ofNat_natAbs_of_nonpos (le_of_not_gt h2)]]⟩
  refine ⟨h₁.1, h₂.1, ?_⟩
  rw [← h₁.2, ← h₂.2.2.2] at hne ⊢
  have hpow₂_ne : δ₂ ^ m₂.natAbs ≠ 0 := pow_ne_zero m₂.natAbs h₂.2.1
  rw [show δ₁ ^ m₁.natAbs - δ₂ ^ m₂.natAbs =
      (δ₁ ^ m₁.natAbs * (δ₂ ^ m₂.natAbs)⁻¹ - 1) * δ₂ ^ m₂.natAbs by field_simp [hpow₂_ne],
    padicValRat.mul hne hpow₂_ne, padicValRat.pow, h₂.2.2.1, mul_zero, add_zero]

/-- Closed ground producer for `ordKernel 2 3 11`. -/
theorem ordKernel_two_three_eleven_ground :
    ((1 : ℤ), (1 : ℤ)) ∈ ordKernel 2 3 11 ∧ ((-1 : ℤ), (1 : ℤ)) ∈ ordKernel 2 3 11 ∧
      ((1 : ℤ), (0 : ℤ)) ∉ ordKernel 2 3 11 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) one_lt_two
  rw [mem_ordKernel_iff Nat.prime_two, mem_ordKernel_iff Nat.prime_two,
    mem_ordKernel_iff Nat.prime_two]
  refine ⟨Or.inr ?_, Or.inr ?_, fun h ↦ ?_⟩
  · rw [show (3 : ℚ) ^ (1 : ℤ) * (11 : ℚ) ^ (1 : ℤ) - 1 = (2 : ℚ) ^ 5 by norm_num,
      padicValRat.pow, hv2]
    norm_num
  · have hv3 : padicValRat 2 (3 : ℚ) = 0 := by
      rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3), Nat.cast_zero]
    rw [show (3 : ℚ) ^ (-1 : ℤ) * (11 : ℚ) ^ (1 : ℤ) - 1 = (2 : ℚ) ^ 3 / (3 : ℚ) by norm_num,
      padicValRat.div (by norm_num) (by norm_num), padicValRat.pow, hv2, hv3]
    norm_num
  · rw [show (3 : ℚ) ^ (1 : ℤ) * (11 : ℚ) ^ (0 : ℤ) = 3 by norm_num] at h
    refine h.elim (by norm_num) fun hv ↦ ?_
    rw [show (3 : ℚ) - 1 = (2 : ℚ) by norm_num, hv2] at hv
    omega

/-- Closed ground evaluations of `redExpOne` and `redExpTwo` on $(1, 1), (-1, 1)$ at $(1, 2)$. -/
theorem redExp_ground_eval :
    redExpOne 1 1 (-1) 1 1 2 = -1 ∧ redExpTwo 1 1 (-1) 1 1 2 = -3 := by
  simp [redExpOne, redExpTwo, show Nat.gcd 1 3 = 1 by norm_num]

/-- **Sharpness of the factor $2$ in 2D $\ell_1$-Minkowski Reduction** on `ordKernel 2 3 11`. -/
theorem lattice_l1_bound_sharp_ordKernel :
    Nat.card ((ℤ × ℤ) ⧸ ordKernel 2 3 11) = 2 ∧ ∀ r₁ s₁ r₂ s₂ : ℤ,
      (r₁, s₁) ∈ ordKernel 2 3 11 → (r₂, s₂) ∈ ordKernel 2 3 11 → r₁ * s₂ - r₂ * s₁ ≠ 0 →
      (4 : ℝ) ≤ (|(r₁ : ℝ)| + |(s₁ : ℝ)|) * (|(r₂ : ℝ)| + |(s₂ : ℝ)|) := by
  obtain ⟨hm1, hm2, hnm10⟩ := ordKernel_two_three_eleven_ground
  have hmem_eq : ∀ {u v : ℤ × ℤ}, v ∈ ordKernel 2 3 11 → v.1 = u.1 → v.2 = u.2 →
      u ∈ ordKernel 2 3 11 := fun hv e1 e2 ↦ Prod.ext e1 e2 ▸ hv
  have h2_mem : ((2 : ℤ), (0 : ℤ)) ∈ ordKernel 2 3 11 :=
    hmem_eq (AddSubgroup.sub_mem _ hm1 hm2) (by norm_num) (by norm_num)
  have hmem_tri : ∀ r s : ℤ, (r, s) ∈ ordKernel 2 3 11 ↔
      ((1 : ℕ) : ℤ) ∣ s ∧ ((2 : ℕ) : ℤ) ∣ (r - (s / ((1 : ℕ) : ℤ)) * 1) := fun r s ↦ by
    simp only [Nat.cast_one, one_dvd, true_and, Int.ediv_one, mul_one, Nat.cast_ofNat]
    refine ⟨fun hrs ↦ ?_, fun ⟨k, hk⟩ ↦
      hmem_eq (AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hm1 s)
        (AddSubgroup.zsmul_mem _ h2_mem k)) (by simpa using by omega) (by simp)⟩
    have hdiff_mem : ((r - s), (0 : ℤ)) ∈ ordKernel 2 3 11 :=
      hmem_eq (AddSubgroup.sub_mem _ hrs (AddSubgroup.zsmul_mem _ hm1 s)) (by simp) (by simp)
    by_contra hndvd
    exact hnm10 (hmem_eq (AddSubgroup.sub_mem _ hdiff_mem
      (AddSubgroup.zsmul_mem _ h2_mem ((r - s) / 2))) (by simpa using by omega) (by simp))
  refine ⟨card_quotient_tri (ordKernel 2 3 11) (by norm_num) le_rfl 1 hmem_tri,
    fun r₁ s₁ r₂ s₂ h1 h2 hdet ↦ ?_⟩
  have hnorm_ge2 : ∀ r s : ℤ, (r, s) ∈ ordKernel 2 3 11 → (r, s) ≠ (0, 0) →
      (2 : ℝ) ≤ |(r : ℝ)| + |(s : ℝ)| := fun r s hrs hne ↦ by
    obtain ⟨_, k, hk⟩ := (hmem_tri r s).mp hrs
    simp only [Nat.cast_one, Int.ediv_one, mul_one, Nat.cast_ofNat] at hk
    have hne' : r ≠ 0 ∨ s ≠ 0 := by_contra fun h ↦ hne (Prod.ext (by omega) (by omega))
    rw [← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs]
    exact_mod_cast (by omega : 2 ≤ r.natAbs + s.natAbs)
  nlinarith [hnorm_ge2 r₁ s₁ h1 fun h0 ↦ hdet (by simp [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2]),
    hnorm_ge2 r₂ s₂ h2 fun h0 ↦ hdet (by simp [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2])]

/-- **Sharpness of the $2$-adic LTE threshold $v_2(u - 1) \ge 2$** at $u = 3/5 \equiv 3 \pmod 4$. -/
theorem lte_two_threshold_sharp :
    padicValRat 2 ((3 : ℚ) / 5 - 1) = 1 ∧ padicValRat 2 (((3 : ℚ) / 5) ^ 2 - 1) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) one_lt_two
  have hv5 : padicValRat 2 (5 : ℚ) = 0 := by
    rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 5), Nat.cast_zero]
  refine ⟨by rw [show (3 : ℚ) / 5 - 1 = -(2 : ℚ) / 5 by norm_num,
      padicValRat.div (by norm_num) (by norm_num), padicValRat.neg, hv2, hv5, sub_zero], ?_⟩
  rw [show ((3 : ℚ) / 5) ^ 2 - 1 = -((2 : ℚ) ^ 4) / (5 : ℚ) ^ 2 by norm_num,
    padicValRat.div (by norm_num) (by norm_num), padicValRat.neg, padicValRat.pow, padicValRat.pow,
    hv2, hv5]
  norm_num

end NumberTheory.DiophantineApproximation.PadicLogReduce
