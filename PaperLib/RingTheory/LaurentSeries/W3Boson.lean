module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bosonic $W^{(3)}$-Algebra Operators on Formal KP Tau-Functions

Constructs the bosonic Heisenberg, Virasoro, and spin-$3$ $W^{(3)}$-algebra mode operators on the
formal KP Fock space `MvPowerSeries ℕ+ K` (variable `k : ℕ+` represents the KP time $t_k$), proves
their normal-ordered and differential-operator formulas, establishes all five central-extension
$W^{(3)}$-algebra commutation relations, and exhibits a non-closure witness for
$[\widehat{M}_1, \widehat{M}_{-1}]$.

## Main declarations

- `LaurentSeries.bosonJ`, `LaurentSeries.bosonJ_def`, `LaurentSeries.coeff_bosonJ`: bosonic
  Heisenberg current modes $\widehat{J}_k$ (`k : ℤ`) on `MvPowerSeries ℕ+ K`.
- `LaurentSeries.normalBosonJ2`, `LaurentSeries.normalBosonJ2_def`,
  `LaurentSeries.normalBosonJ2_comm`: symmetric normal-ordered quadratic oscillators.
- `LaurentSeries.bosonL`, `LaurentSeries.bosonL_def`, `LaurentSeries.coeff_bosonL`,
  `LaurentSeries.coeff_bosonL_zero`, `LaurentSeries.coeff_bosonL_eq_sum_normal_bosonJ`: Virasoro
  modes $\widehat{L}_m$, Euler weight identity, and finite-cutoff Sugawara formula.
- `LaurentSeries.normalBosonJ3`, `LaurentSeries.normalBosonJ3_def`,
  `LaurentSeries.normalBosonJ3_comm_ab`, `LaurentSeries.normalBosonJ3_comm_bc`,
  `LaurentSeries.normalBosonJ3_comm_ac`: symmetric normal-ordered cubic oscillators.
- `LaurentSeries.bosonM`, `LaurentSeries.bosonM_def`, `LaurentSeries.coeff_bosonM`,
  `LaurentSeries.coeff_bosonM_eq_sum_normal_bosonJ3`: spin-$3$ $W^{(3)}$ modes $\widehat{M}_m$,
  differential-operator formula, and finite-cutoff cubic oscillator formula.
- `LaurentSeries.lie_bosonJ_bosonJ`, `LaurentSeries.lie_bosonJ_bosonL`,
  `LaurentSeries.lie_bosonL_bosonL`, `LaurentSeries.lie_bosonJ_bosonM`,
  `LaurentSeries.lie_bosonL_bosonM`: the five $W^{(3)}$-algebra commutation relations.
- `LaurentSeries.lie_bosonM_bosonM_notMem_span`: non-closure witness for
  $[\widehat{M}_1, \widehat{M}_{-1}]$.
-/

public section

namespace LaurentSeries

noncomputable section

open Finsupp MvPowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Bosonic Heisenberg operators $\widehat{J}_k$ -/

section Heisenberg

variable {K : Type*} [CommRing K]

private lemma coeff_X_mul_ps (i : ℕ+) (f : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ) :
    coeff α (MvPowerSeries.X i * f) = if 1 ≤ α i then coeff (α - single i 1) f else 0 := by
  have hle : single i 1 ≤ α ↔ 1 ≤ α i :=
    ⟨fun h ↦ by simpa using h i, fun h j ↦ by by_cases hj : j = i <;> simp [hj, h]⟩
  rw [MvPowerSeries.X_def, coeff_monomial_mul, if_congr hle (one_mul _) rfl]

variable (K) in
/-- Bosonic Heisenberg current mode $\widehat{J}_k$ on `MvPowerSeries ℕ+ K`: partial derivative
$\partial / \partial t_k$ for $k > 0$, zero for $k = 0$, and multiplication by $-k\,t_{-k}$ for
$k < 0$. -/
def bosonJ (k : ℤ) : Module.End K (MvPowerSeries ℕ+ K) :=
  if hk : 0 < k then
    (MvPowerSeries.pderiv (k.toNat.toPNat (Int.pos_iff_toNat_pos.mp hk))).toLinearMap
  else if hkneg : k < 0 then
    ((-k : ℤ) : K) • LinearMap.mulLeft K
      (MvPowerSeries.X ((-k).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr hkneg))))
  else 0

variable (K) in
theorem bosonJ_def (k : ℤ) :
    bosonJ K k = if hk : 0 < k then
      (MvPowerSeries.pderiv (k.toNat.toPNat (Int.pos_iff_toNat_pos.mp hk))).toLinearMap
    else if hkneg : k < 0 then
      ((-k : ℤ) : K) • LinearMap.mulLeft K
        (MvPowerSeries.X ((-k).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr hkneg))))
    else 0 := by
  rw [bosonJ]

@[simp, grind =] theorem bosonJ_zero : bosonJ K 0 = 0 := by simp [bosonJ]

theorem bosonJ_of_pos {k : ℤ} (hk : 0 < k) :
    bosonJ K k =
      (MvPowerSeries.pderiv (k.toNat.toPNat (Int.pos_iff_toNat_pos.mp hk))).toLinearMap :=
  dite_eq_left hk

@[simp, grind =] theorem bosonJ_pnat (n : ℕ+) :
    bosonJ K (n : ℤ) = (MvPowerSeries.pderiv n).toLinearMap := by
  rw [bosonJ_of_pos (Int.natCast_pos.mpr n.pos)]; congr 1

/-- Negative-mode unfolding for `bosonJ K k` (`k < 0`) as multiplication by `(-k) * t_{-k}`. -/
theorem bosonJ_of_neg {k : ℤ} (hk : k < 0) :
    bosonJ K k = ((-k : ℤ) : K) • LinearMap.mulLeft K
      (MvPowerSeries.X ((-k).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr hk)))) := by
  rw [bosonJ, dite_eq_right (by omega : ¬ 0 < k), dite_eq_left hk]

@[simp, grind =] theorem bosonJ_neg_pnat (n : ℕ+) :
    bosonJ K (-(n : ℤ)) = ((n : ℕ) : K) • LinearMap.mulLeft K (MvPowerSeries.X n) := by
  have hk : (-(n : ℤ)) < 0 := by have := n.pos; omega
  rw [bosonJ_of_neg hk, show ((- -(n : ℤ) : ℤ) : K) = ((n : ℕ) : K) by simp,
    PNat.eq (by simp [Nat.toPNat] :
      (((- -(n : ℤ)).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr hk)) : ℕ+) : ℕ) = n)]

/-- Coefficient formula for `bosonJ K k f` at a multi-index `α : ℕ+ →₀ ℕ`. -/
theorem coeff_bosonJ (k : ℤ) (f : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ) :
    coeff α (bosonJ K k f) =
      if hk : 0 < k then
        coeff (α + single (k.toNat.toPNat (Int.pos_iff_toNat_pos.mp hk)) 1) f *
          ((α (k.toNat.toPNat (Int.pos_iff_toNat_pos.mp hk)) : K) + 1)
      else if hkneg : k < 0 then
        if 1 ≤ α ((-k).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr hkneg))) then
          ((-k : ℤ) : K) *
            coeff (α - single
              ((-k).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr hkneg))) 1) f
        else 0
      else 0 := by
  rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
  · rw [bosonJ_of_neg hkneg, dite_eq_right (by omega : ¬ 0 < k), dite_eq_left hkneg]
    set i : ℕ+ := (-k).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr hkneg))
    simp only [LinearMap.smul_apply, LinearMap.mulLeft_apply, coeff_smul, coeff_X_mul_ps i]
    split_ifs <;> simp
  · simp
  · rw [bosonJ_of_pos hkpos, dite_eq_left hkpos]; exact MvPowerSeries.coeff_pderiv f α

private lemma coeff_bosonJ_pnat (i : ℕ+) (f : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ) :
    coeff α (bosonJ K (i : ℤ) f) = coeff (α + single i 1) f * ((α i : K) + 1) := by
  rw [bosonJ_pnat]; exact MvPowerSeries.coeff_pderiv f α

private lemma coeff_bosonJ_neg_pnat (i : ℕ+) (f : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ) :
    coeff α (bosonJ K (-(i : ℤ)) f) =
      if 1 ≤ α i then ((i : ℕ) : K) * coeff (α - single i 1) f else 0 := by
  rw [bosonJ_neg_pnat]
  simp only [LinearMap.smul_apply, LinearMap.mulLeft_apply, coeff_smul, coeff_X_mul_ps i]
  split_ifs <;> simp

private lemma pderiv_comm_ps (i j : ℕ+) (f : MvPowerSeries ℕ+ K) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  ext α; simp only [MvPowerSeries.coeff_pderiv]
  by_cases hij : i = j
  · subst hij; simp [add_assoc]
  · rw [show α + single i 1 + single j 1 = α + single j 1 + single i 1 by abel]
    simp [Finsupp.add_apply, single_eq_of_ne hij, single_eq_of_ne (Ne.symm hij), mul_right_comm]

private lemma lie_bosonJ_bosonJ_neg_pos {k m : ℤ} (hk : k < 0) (hm : 0 < m) :
    ⁅bosonJ K k, bosonJ K m⁆ = if k + m = 0 then (k : K) • 1 else 0 := by
  rw [bosonJ_of_neg hk, bosonJ_of_pos hm]
  set i : ℕ+ := (-k).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr hk))
  set j : ℕ+ := m.toNat.toPNat (Int.pos_iff_toNat_pos.mp hm)
  refine LinearMap.ext fun f ↦ ?_
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, map_smul, Derivation.leibniz, smul_eq_mul]
  by_cases hkm : k + m = 0
  · rw [ite_eq_left hkm, show i = j from PNat.eq (by change (-k).toNat = m.toNat; omega),
      MvPowerSeries.pderiv_X_self]
    simp only [LinearMap.smul_apply, one_apply_eq_self, smul_add, mul_one]; ext α; simp
  · rw [ite_eq_right hkm, MvPowerSeries.pderiv_X_of_ne
      (fun h ↦ hkm (by have : (-k).toNat = m.toNat := congrArg PNat.val h; omega))]; simp

/-- Heisenberg commutation relation $[\widehat{J}_k, \widehat{J}_m] = k\,\delta_{k + m, 0}$. -/
theorem lie_bosonJ_bosonJ (k m : ℤ) :
    ⁅bosonJ K k, bosonJ K m⁆ = if k + m = 0 then (k : K) • 1 else 0 := by
  rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
  · rcases lt_trichotomy m 0 with hmneg | rfl | hmpos
    · rw [ite_eq_right (by omega : ¬ k + m = 0), bosonJ_of_neg hkneg, bosonJ_of_neg hmneg]
      exact LinearMap.ext fun f ↦ by
        simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
          LinearMap.mulLeft_apply, LinearMap.zero_apply, smul_eq_C_mul]; ring
    · simp [show k ≠ 0 by omega]
    · exact lie_bosonJ_bosonJ_neg_pos hkneg hmpos
  · simp
  · rcases lt_trichotomy m 0 with hmneg | rfl | hmpos
    · rw [← lie_skew, lie_bosonJ_bosonJ_neg_pos hmneg hkpos]
      by_cases hkm : k + m = 0
      · rw [ite_eq_left hkm, ite_eq_left (by omega : m + k = 0), show m = -k by omega,
          Int.cast_neg, neg_smul, neg_neg]
      · rw [ite_eq_right hkm, ite_eq_right (by omega : ¬ m + k = 0), neg_zero]
    · simp [show k ≠ 0 by omega]
    · rw [ite_eq_right (by omega : ¬ k + m = 0), bosonJ_of_pos hkpos, bosonJ_of_pos hmpos]
      exact LinearMap.ext fun f ↦ by
        simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, Derivation.coeFn_coe,
          LinearMap.zero_apply, pderiv_comm_ps, sub_self]

private lemma bosonJ_comm_of_same_sign {a b : ℤ} (h : (a ≤ 0 ∧ b ≤ 0) ∨ (0 < a ∧ 0 < b)) :
    bosonJ K a * bosonJ K b = bosonJ K b * bosonJ K a :=
  sub_eq_zero.mp <| h.elim
    (fun ⟨ha, hb⟩ ↦ (eq_or_lt_of_le ha).elim (fun h0 ↦ by simp [h0])
      (fun halt ↦ (lie_bosonJ_bosonJ a b).trans (ite_eq_right (by omega))))
    (fun ⟨ha, hb⟩ ↦ (lie_bosonJ_bosonJ a b).trans (ite_eq_right (by omega)))

private lemma coeff_bosonJ_eq_of_forall (p : ℤ) (f g : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ)
    (h : ∀ β : ℕ+ →₀ ℕ,
      Finsupp.weight PNat.val β ≤ Finsupp.weight PNat.val α + p.natAbs →
      coeff β f = coeff β g) :
    coeff α (bosonJ K p f) = coeff α (bosonJ K p g) := by
  rcases lt_trichotomy p 0 with hpneg | rfl | hppos
  · simp only [coeff_bosonJ, dite_eq_right (by omega : ¬ 0 < p), dite_eq_left hpneg]
    split_ifs with hle
    · have := Finsupp.weight_sub_single_add (w := PNat.val) (f := α)
        (i := (-p).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr hpneg))) (by omega)
      rw [h _ (by omega)]
    · rfl
  · simp
  · simp only [coeff_bosonJ, dite_eq_left hppos]
    set i : ℕ+ := p.toNat.toPNat (Int.pos_iff_toNat_pos.mp hppos)
    have : Finsupp.weight PNat.val (α + single i 1) = Finsupp.weight PNat.val α + (i : ℕ) := by
      rw [map_add, Finsupp.weight_single, one_smul]
    rw [h (α + single i 1) (by have : (i : ℕ) = p.toNat := rfl; omega)]

private lemma coeff_bosonJ_neg_eq_zero_of_weight_lt {a : ℤ} (ha : a < 0)
    (f : MvPowerSeries ℕ+ K) {α : ℕ+ →₀ ℕ} (hw : (Finsupp.weight PNat.val α : ℤ) < -a) :
    coeff α (bosonJ K a f) = 0 := by
  rw [coeff_bosonJ, dite_eq_right (by omega : ¬ 0 < a), dite_eq_left ha]
  set i : ℕ+ := (-a).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr ha))
  rw [ite_eq_right fun hle ↦ by
    have := Finsupp.le_weight_of_ne_zero' PNat.val (by omega : α i ≠ 0)
    have : (i : ℕ) = (-a).toNat := rfl; omega]

private lemma coeff_bosonJ_neg_mul_neg_eq_zero_of_weight_lt {a b : ℤ} (ha : a < 0) (hb : b < 0)
    (f : MvPowerSeries ℕ+ K) {α : ℕ+ →₀ ℕ} (hw : (Finsupp.weight PNat.val α : ℤ) < -a + -b) :
    coeff α ((bosonJ K a * bosonJ K b) f) = 0 := by
  rw [mul_apply_eq_comp, coeff_bosonJ, dite_eq_right (by omega : ¬ 0 < a), dite_eq_left ha]
  set i : ℕ+ := (-a).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr ha))
  split_ifs with hle
  · have := Finsupp.weight_sub_single_add (w := PNat.val) (f := α) (i := i) (by omega)
    have : (i : ℕ) = (-a).toNat := rfl
    rw [coeff_bosonJ_neg_eq_zero_of_weight_lt hb f (by omega), mul_zero]
  · rfl

private lemma coeff_bosonJ_neg_eq_zero_of_notMem_support {a : ℤ} (ha : a < 0)
    (f : MvPowerSeries ℕ+ K) {α : ℕ+ →₀ ℕ}
    (hmem : ((-a).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr ha))) ∉ α.support) :
    coeff α (bosonJ K a f) = 0 := by
  rw [coeff_bosonJ, dite_eq_right (by omega : ¬ 0 < a), dite_eq_left ha,
    Finsupp.notMem_support_iff.mp hmem, ite_eq_right (by omega : ¬ 1 ≤ 0)]

private lemma sum_Icc_support_bosonJ_neg (α : ℕ+ →₀ ℕ) {N : ℕ}
    (hN : Finsupp.weight PNat.val α < N) (G : ℤ → MvPowerSeries ℕ+ K) :
    ∑ a ∈ Finset.Icc 1 (N : ℤ), coeff α (bosonJ K (-a) (G a)) =
      ∑ k ∈ α.support, coeff α (bosonJ K (-(k : ℤ)) (G (k : ℤ))) := by
  let emb : ℕ+ ↪ ℤ := ⟨fun k ↦ (k : ℤ), fun _ _ h ↦ PNat.eq (Int.ofNat.inj h)⟩
  rw [show (∑ k ∈ α.support, coeff α (bosonJ K (-(k : ℤ)) (G (k : ℤ)))) =
    ∑ a ∈ α.support.map emb, coeff α (bosonJ K (-a) (G a)) from by rw [Finset.sum_map]; rfl]
  symm; refine Finset.sum_subset (fun a ha ↦ ?_) (fun a ha hnot ↦ ?_)
  · rcases Finset.mem_map.mp ha with ⟨k, hk, rfl⟩
    have := Finsupp.le_weight_of_ne_zero' PNat.val (Finsupp.mem_support_iff.mp hk)
    have := k.pos; exact Finset.mem_Icc.mpr (by change 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ N; omega)
  · simp only [Finset.mem_Icc] at ha
    refine coeff_bosonJ_neg_eq_zero_of_notMem_support (by omega) _ fun hsupp ↦ hnot ?_
    exact Finset.mem_map.mpr ⟨(- -a).toNat.toPNat (by omega), hsupp, by
      change (((- -a).toNat : ℕ) : ℤ) = a; omega⟩

private lemma coeff_bosonJ_of_weight_ne {w k : ℤ} {f : MvPowerSeries ℕ+ K}
    (hf : ∀ β : ℕ+ →₀ ℕ, (Finsupp.weight PNat.val β : ℤ) ≠ w → coeff β f = 0)
    {α : ℕ+ →₀ ℕ} (hα : (Finsupp.weight PNat.val α : ℤ) ≠ w - k) :
    coeff α (bosonJ K k f) = 0 := by
  rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
  · rw [coeff_bosonJ, dite_eq_right (by omega : ¬ 0 < k), dite_eq_left hkneg]
    set i : ℕ+ := (-k).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr hkneg))
    split_ifs with hle
    · have := Finsupp.weight_sub_single_add (w := PNat.val) (f := α) (i := i) (by omega)
      have : (i : ℕ) = (-k).toNat := rfl; rw [hf (α - single i 1) (by omega), mul_zero]
    · rfl
  · simp
  · rw [coeff_bosonJ, dite_eq_left hkpos]
    set i : ℕ+ := k.toNat.toPNat (Int.pos_iff_toNat_pos.mp hkpos)
    have : Finsupp.weight PNat.val (α + single i 1) = Finsupp.weight PNat.val α + (i : ℕ) := by
      rw [map_add, Finsupp.weight_single, one_smul]
    have : (i : ℕ) = k.toNat := rfl; rw [hf (α + single i 1) (by omega), zero_mul]

private lemma lie_mul_right_assoc {R : Type*} [Ring R] (x y z : R) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel]

private lemma eq_four_sign_split {A : Type*} [AddCommMonoid A] {a b : ℤ} {x : A}
    (h0 : a = 0 ∨ b = 0 → x = 0) :
    x = (if a < 0 ∧ b < 0 then x else 0) + (if a < 0 ∧ 0 < b then x else 0) +
        (if 0 < a ∧ b < 0 then x else 0) + (if 0 < a ∧ 0 < b then x else 0) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    first | simp [h0 (Or.inl rfl)] | simp [h0 (Or.inr rfl)] |
      simp [ha, hb, not_lt.mpr (le_of_lt ha), not_lt.mpr (le_of_lt hb)]

private lemma eq_eight_sign_split {A : Type*} [AddCommMonoid A] {a b c : ℤ} {x : A}
    (h0 : a = 0 ∨ b = 0 ∨ c = 0 → x = 0) :
    x = (if a < 0 ∧ b < 0 ∧ c < 0 then x else 0) + (if a < 0 ∧ b < 0 ∧ 0 < c then x else 0) +
        (if a < 0 ∧ 0 < b ∧ c < 0 then x else 0) + (if 0 < a ∧ b < 0 ∧ c < 0 then x else 0) +
        (if a < 0 ∧ 0 < b ∧ 0 < c then x else 0) + (if 0 < a ∧ b < 0 ∧ 0 < c then x else 0) +
        (if 0 < a ∧ 0 < b ∧ c < 0 then x else 0) + (if 0 < a ∧ 0 < b ∧ 0 < c then x else 0) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp only [ha, show ¬ 0 < a by omega, true_and, false_and, ↓reduceIte, add_zero]
    exact eq_four_sign_split fun hbc ↦ h0 (Or.inr hbc)
  · simp [h0 (Or.inl rfl)]
  · simp only [ha, show ¬ a < 0 by omega, true_and, false_and, ↓reduceIte, zero_add, add_zero]
    exact eq_four_sign_split fun hbc ↦ h0 (Or.inr hbc)

private lemma sum_ite_and {α A : Type*} [AddCommMonoid A] (s : Finset α) (P : Prop)
    [Decidable P] (Q : α → Prop) [DecidablePred Q] (f : α → A) :
    (∑ x ∈ s, if P ∧ Q x then f x else 0) = if P then ∑ x ∈ s, if Q x then f x else 0 else 0 := by
  by_cases hP : P <;> simp [hP]

private lemma sum_Icc_neg_part {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℤ → A) :
    (∑ a ∈ Finset.Icc (-(N : ℤ)) N, if a < 0 then f a else 0) =
      ∑ a ∈ Finset.Icc 1 (N : ℤ), f (-a) := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun a _ ↦ -a)
    (fun a ha ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun b hb ↦ ⟨-b, by simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢; omega, by ring⟩)
    (fun _ _ ↦ by rw [neg_neg])

private lemma sum_Icc_pos_part {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℤ → A) :
    (∑ a ∈ Finset.Icc (-(N : ℤ)) N, if 0 < a then f a else 0) =
      ∑ a ∈ Finset.Icc 1 (N : ℤ), f a := by
  rw [← Finset.sum_filter]; congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega

private lemma sum_Icc_Icc_ite_le {A : Type*} [AddCommMonoid A] (K' : ℤ) {N : ℕ}
    (hN : K' ≤ N + 1) (F : ℤ → ℤ → A) :
    (∑ a ∈ Finset.Icc 1 (N : ℤ), ∑ b ∈ Finset.Icc 1 (N : ℤ), if a + b ≤ K' - 1 then F a b else 0) =
      ∑ a ∈ Finset.Icc 1 (K' - 2), ∑ b ∈ Finset.Icc 1 (K' - a - 1), F a b := by
  have hsub : Finset.Icc 1 (K' - 2) ⊆ Finset.Icc 1 (N : ℤ) :=
    fun a ha ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp ha; omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [Finset.mem_Icc] at ha
    rw [← Finset.sum_filter]; congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  · intro a ha hnot; simp only [Finset.mem_Icc] at ha hnot
    exact Finset.sum_eq_zero fun b hb ↦ by
      simp only [Finset.mem_Icc] at hb; rw [ite_eq_right (by omega)]

private lemma sum_Icc_shift {A : Type*} [AddCommMonoid A] (k : ℤ) {N M : ℕ}
    (hNM : (N : ℤ) + k.natAbs ≤ M) (g : ℤ → A)
    (hg : ∀ c : ℤ, ¬ (-(N : ℤ) ≤ c ∧ c ≤ N) → g c = 0) :
    ∑ b ∈ Finset.Icc (-(M : ℤ)) M, g (b + k) = ∑ c ∈ Finset.Icc (-(N : ℤ)) N, g c := by
  rw [Finset.sum_bij (s := Finset.Icc (-(M : ℤ)) M)
    (t := (Finset.Icc (-(M : ℤ)) M).image (· + k)) (fun b _ ↦ b + k)
    (fun _ hb ↦ Finset.mem_image_of_mem _ hb) (fun _ _ _ _ h ↦ by omega)
    (fun _ hc ↦ by rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩)
    (fun _ _ ↦ rfl)]
  symm; refine Finset.sum_subset (fun c hc ↦ Finset.mem_image.mpr
      ⟨c - k, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hc; omega), by ring⟩)
    (fun c _ hnot ↦ hg c (by simpa [Finset.mem_Icc] using hnot))

private lemma sum_Icc2_shift {A : Type*} [AddCommMonoid A] (ka kb : ℤ) {N M : ℕ}
    (hNM : (N : ℤ) + ka.natAbs + kb.natAbs ≤ M) (g : ℤ → ℤ → A)
    (hg : ∀ a b : ℤ, ¬ (-(N : ℤ) ≤ a ∧ a ≤ N) ∨ ¬ (-(N : ℤ) ≤ b ∧ b ≤ N) → g a b = 0) :
    ∑ a ∈ Finset.Icc (-(M : ℤ)) M, ∑ b ∈ Finset.Icc (-(M : ℤ)) M, g (a + ka) (b + kb) =
      ∑ a ∈ Finset.Icc (-(N : ℤ)) N, ∑ b ∈ Finset.Icc (-(N : ℤ)) N, g a b := by
  simp_rw [fun a ↦ sum_Icc_shift kb (N := N) (M := M) (by omega) (g (a + ka))
    fun b hb ↦ hg (a + ka) b (Or.inr hb)]
  exact sum_Icc_shift ka (N := N) (M := M) (by omega)
    (fun a ↦ ∑ b ∈ Finset.Icc (-(N : ℤ)) N, g a b)
    fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ hg a b (Or.inl ha)

private lemma sum_involution {α A : Type*} [AddCommMonoid A] (B : Finset α) (T : α → A)
    (φ : α → α) (hmem : ∀ p ∈ B, φ p ∈ B) (hinv : ∀ p, φ (φ p) = p)
    (hT : ∀ p, T (φ p) = T p) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ p, P (φ p) ↔ Q p) :
    (∑ p ∈ B, if P p then T p else 0) = ∑ p ∈ B, if Q p then T p else 0 :=
  Finset.sum_bij (fun p _ ↦ φ p) hmem
    (fun _ _ _ _ h ↦ by simpa [hinv] using congrArg φ h)
    (fun q hq ↦ ⟨φ q, hmem q hq, hinv q⟩)
    (fun p _ ↦ if_congr (by rw [← hPQ (φ p), hinv p]) (hT p).symm rfl)

private lemma coeff_ite_smul {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (c : K)
    (T : Module.End K (MvPowerSeries ℕ+ K)) (f : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ) :
    coeff α ((if P then c • T else 0) f) = if Q then c * coeff α (T f) else 0 := by
  rw [if_congr h rfl rfl]; split_ifs <;> simp

private lemma sum_sub_lie {ι : Type*} (s : Finset ι) (A : Module.End K (MvPowerSeries ℕ+ K))
    (B : ι → Module.End K (MvPowerSeries ℕ+ K)) (f : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ) :
    (∑ x ∈ s, coeff α (A (B x f))) - (∑ x ∈ s, coeff α (B x (A f))) =
      ∑ x ∈ s, coeff α (⁅A, B x⁆ f) := by
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Ring.lie_def]

end Heisenberg

/-! ### Bosonic Virasoro operators $\widehat{L}_m$ and Sugawara normal ordering -/

section Virasoro

/-- Normal-ordered quadratic bosonic oscillator $:\!\widehat{J}_a \widehat{J}_b\!:$ placing
creation modes ($k \le 0$) to the left of annihilation modes ($k > 0$). -/
def normalBosonJ2 (K : Type*) [CommRing K] (a b : ℤ) : Module.End K (MvPowerSeries ℕ+ K) :=
  if a ≤ 0 then bosonJ K a * bosonJ K b else bosonJ K b * bosonJ K a

theorem normalBosonJ2_def (K : Type*) [CommRing K] (a b : ℤ) :
    normalBosonJ2 K a b =
      if a ≤ 0 then bosonJ K a * bosonJ K b else bosonJ K b * bosonJ K a := by
  rw [normalBosonJ2]

@[simp, grind =] theorem normalBosonJ2_zero_left {K : Type*} [CommRing K] (b : ℤ) :
    normalBosonJ2 K 0 b = 0 := by simp [normalBosonJ2]

@[simp, grind =] theorem normalBosonJ2_zero_right {K : Type*} [CommRing K] (a : ℤ) :
    normalBosonJ2 K a 0 = 0 := by simp [normalBosonJ2]

/-- Symmetry $:\!\widehat{J}_a \widehat{J}_b\!: = :\!\widehat{J}_b \widehat{J}_a\!:$. -/
theorem normalBosonJ2_comm {K : Type*} [CommRing K] (a b : ℤ) :
    normalBosonJ2 K a b = normalBosonJ2 K b a := by
  simp only [normalBosonJ2]
  by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;> simp only [ha, hb, ↓reduceIte]
  · exact bosonJ_comm_of_same_sign (Or.inl ⟨ha, hb⟩)
  · exact bosonJ_comm_of_same_sign (Or.inr ⟨by omega, by omega⟩)

private lemma coeff_normalBosonJ2_eq_of_forall {K : Type*} [CommRing K]
    (a b : ℤ) (f g : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ)
    (h : ∀ β : ℕ+ →₀ ℕ,
      Finsupp.weight PNat.val β ≤ Finsupp.weight PNat.val α + a.natAbs + b.natAbs →
      coeff β f = coeff β g) :
    coeff α (normalBosonJ2 K a b f) = coeff α (normalBosonJ2 K a b g) := by
  rw [normalBosonJ2]; split_ifs
  · exact coeff_bosonJ_eq_of_forall a _ _ α fun β hβ ↦
      coeff_bosonJ_eq_of_forall b f g β fun γ hγ ↦ h γ (by omega)
  · exact coeff_bosonJ_eq_of_forall b _ _ α fun β hβ ↦
      coeff_bosonJ_eq_of_forall a f g β fun γ hγ ↦ h γ (by omega)

private lemma coeff_normalBosonJ2_eq_zero_of_gt {K : Type*} [CommRing K]
    {m a : ℤ} (f : MvPowerSeries ℕ+ K) {α : ℕ+ →₀ ℕ} {N : ℕ}
    (hN : Finsupp.weight PNat.val α + m.natAbs < N)
    (ha : (N : ℤ) < a.natAbs ∨ (N : ℤ) < (m - a).natAbs) :
    coeff α (normalBosonJ2 K a (m - a) f) = 0 := by
  by_cases haneg : a ≤ 0
  · rcases eq_or_lt_of_le haneg with rfl | halt
    · simp
    · rw [normalBosonJ2, ite_eq_left haneg, mul_apply_eq_comp]
      exact coeff_bosonJ_neg_eq_zero_of_weight_lt halt _ (by omega)
  · rw [normalBosonJ2, ite_eq_right haneg, mul_apply_eq_comp]
    exact coeff_bosonJ_neg_eq_zero_of_weight_lt (by omega : m - a < 0) _ (by omega)

private lemma coeff_normalBosonJ2_of_weight_ne {K : Type*} [CommRing K]
    {w a b : ℤ} {f : MvPowerSeries ℕ+ K}
    (hf : ∀ β : ℕ+ →₀ ℕ, (Finsupp.weight PNat.val β : ℤ) ≠ w → coeff β f = 0)
    {α : ℕ+ →₀ ℕ} (hα : (Finsupp.weight PNat.val α : ℤ) ≠ w - (a + b)) :
    coeff α (normalBosonJ2 K a b f) = 0 := by
  rw [normalBosonJ2_def]; split_ifs
  · exact coeff_bosonJ_of_weight_ne (w := w - b)
      (fun _ hβ ↦ coeff_bosonJ_of_weight_ne hf hβ) (by omega)
  · exact coeff_bosonJ_of_weight_ne (w := w - a)
      (fun _ hβ ↦ coeff_bosonJ_of_weight_ne hf hβ) (by omega)

private lemma lie_bosonJ_normalBosonJ2 {K : Type*} [CommRing K] (k a b : ℤ) :
    ⁅bosonJ K k, normalBosonJ2 K a b⁆ =
      (if k + a = 0 then (k : K) • bosonJ K b else 0) +
      (if k + b = 0 then (k : K) • bosonJ K a else 0) := by
  by_cases ha : a ≤ 0
  · rw [normalBosonJ2, ite_eq_left ha, lie_mul_right_assoc, lie_bosonJ_bosonJ k a,
      lie_bosonJ_bosonJ k b]
    by_cases hka : k + a = 0 <;> by_cases hkb : k + b = 0 <;> simp [hka, hkb]
  · rw [normalBosonJ2, ite_eq_right ha, lie_mul_right_assoc, lie_bosonJ_bosonJ k b,
      lie_bosonJ_bosonJ k a, add_comm]
    by_cases hka : k + a = 0 <;> by_cases hkb : k + b = 0 <;> simp [hka, hkb]

private def signCorr (K : Type*) [CommRing K] (k b : ℤ) : K :=
  if b ≤ 0 ∧ 0 < b + k then ((-b * (b + k) : ℤ) : K)
  else if 0 < b ∧ b + k ≤ 0 then ((b * (b + k) : ℤ) : K)
  else 0

private lemma signCorr_neg {K : Type*} [CommRing K] (k b : ℤ) :
    signCorr K (-k) (-b) = -signCorr K k b := by
  by_cases hb : b = 0
  · subst hb; simp [signCorr]
  · by_cases hbk : b + k = 0
    · simp [signCorr, hbk, show -b + -k = 0 by omega]
    · simp only [signCorr]; split_ifs <;> first | omega | (push_cast; ring)

private lemma signCorr_eq_zero {K : Type*} [CommRing K] {k b : ℤ}
    (h : (b ≤ 0 ∧ b + k ≤ 0) ∨ (0 < b ∧ 0 < b + k)) : signCorr K k b = 0 := by
  simp only [signCorr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma signCorr_eq_zero_of_natAbs_gt {K : Type*} [CommRing K] {k b : ℤ}
    (h : k.natAbs < b.natAbs) : signCorr K k b = 0 :=
  signCorr_eq_zero (by omega)

variable {K : Type*} [Field K]

variable (K) in
/-- Bosonic Virasoro mode
$\widehat{L}_m = \frac{1}{2} \sum_{a+b=m} :\!\widehat{J}_a \widehat{J}_b\!:$
on `MvPowerSeries ℕ+ K`. -/
def bosonL (m : ℤ) : Module.End K (MvPowerSeries ℕ+ K) :=
  LinearMap.pi fun α ↦
    let N : ℕ := Finsupp.weight PNat.val α + m.natAbs + 1
    (2⁻¹ : K) • ∑ a ∈ Finset.Icc (-(N : ℤ)) N, (coeff (R := K) α).comp (normalBosonJ2 K a (m - a))

variable (K) in
theorem bosonL_def (m : ℤ) :
    bosonL K m = LinearMap.pi fun α ↦
      let N : ℕ := Finsupp.weight PNat.val α + m.natAbs + 1
      (2⁻¹ : K) • ∑ a ∈ Finset.Icc (-(N : ℤ)) N,
        (coeff (R := K) α).comp (normalBosonJ2 K a (m - a)) := by
  rw [bosonL]

/-- Finite-cutoff normal-ordered Sugawara formula for $\widehat{L}_m$. -/
theorem coeff_bosonL_eq_sum_normal_bosonJ (m : ℤ) (f : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ)
    {N : ℕ} (hN : Finsupp.weight PNat.val α + m.natAbs < N) :
    (bosonL K m f).coeff α =
      (2⁻¹ : K) * ∑ a ∈ Finset.Icc (-(N : ℤ)) N, coeff α (normalBosonJ2 K a (m - a) f) := by
  set N₀ : ℕ := Finsupp.weight PNat.val α + m.natAbs + 1
  change ((2⁻¹ : K) • ∑ a ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
      (coeff (R := K) α).comp (normalBosonJ2 K a (m - a))) f = _
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
    smul_eq_mul]
  refine congrArg _ <| Finset.sum_subset
    (fun _ ha ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp ha; omega)) fun _ _ hnot ↦
      coeff_normalBosonJ2_eq_zero_of_gt f (N := N₀) (by omega)
        (Or.inl (by simp only [Finset.mem_Icc] at hnot; omega))

private lemma coeff_bosonJ_eq_sum_of_forall {ι : Type*} (k : ℤ) (c : K) (s : Finset ι)
    (F : MvPowerSeries ℕ+ K) (g : ι → MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ)
    (hF : ∀ β : ℕ+ →₀ ℕ, Finsupp.weight PNat.val β ≤ Finsupp.weight PNat.val α + k.natAbs →
      coeff β F = c * ∑ x ∈ s, coeff β (g x)) :
    coeff α (bosonJ K k F) = c * ∑ x ∈ s, coeff α (bosonJ K k (g x)) := by
  rw [coeff_bosonJ_eq_of_forall k F (c • ∑ x ∈ s, g x) α fun β hβ ↦ by
      rw [hF β hβ, coeff_smul, map_sum], map_smul, map_sum, coeff_smul, map_sum]

private lemma coeff_bosonL_eq_sum_of_forall {ι : Type*} (k : ℤ) (c : K) (s : Finset ι)
    (F : MvPowerSeries ℕ+ K) (g : ι → MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ) {N : ℕ}
    (hN : Finsupp.weight PNat.val α + k.natAbs < N)
    (hF : ∀ β : ℕ+ →₀ ℕ, Finsupp.weight PNat.val β ≤ Finsupp.weight PNat.val α + 2 * N + k.natAbs →
      coeff β F = c * ∑ x ∈ s, coeff β (g x)) :
    coeff α (bosonL K k F) = c * ∑ x ∈ s, coeff α (bosonL K k (g x)) := by
  rw [coeff_bosonL_eq_sum_normal_bosonJ k F α hN,
    Finset.sum_congr rfl fun a ha ↦ by
      simp only [Finset.mem_Icc] at ha
      rw [coeff_normalBosonJ2_eq_of_forall a (k - a) F (c • ∑ x ∈ s, g x) α fun β hβ ↦ by
          rw [hF β (by omega), coeff_smul, map_sum], map_smul, map_sum, coeff_smul, map_sum],
    ← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm (2⁻¹ : K) c, mul_assoc, Finset.mul_sum]
  exact congrArg (c * ·) <|
    Finset.sum_congr rfl fun x _ ↦ (coeff_bosonL_eq_sum_normal_bosonJ k (g x) α hN).symm

variable [CharZero K]

/-- Explicit differential-operator coefficient formula for `bosonL K m f` at `α : ℕ+ →₀ ℕ`:
$$\widehat{L}_m = \frac{1}{2}\sum_{a+b=-m} a b\, t_a t_b
  + \sum_{k=1}^\infty k\, t_k \frac{\partial}{\partial t_{k+m}}
  + \frac{1}{2}\sum_{a+b=m} \frac{\partial^2}{\partial t_a \partial t_b}.$$ -/
theorem coeff_bosonL (m : ℤ) (f : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ) :
    (bosonL K m f).coeff α =
      (2⁻¹ : K) * (∑ a ∈ Finset.Icc 1 ((-m - 1 : ℤ)),
          coeff α ((bosonJ K (-a) * bosonJ K (m + a)) f)) +
        (∑ k ∈ α.support, if 1 ≤ (k : ℤ) + m then
            coeff α ((bosonJ K (-(k : ℤ)) * bosonJ K ((k : ℤ) + m)) f) else 0) +
        (2⁻¹ : K) * (∑ a ∈ Finset.Icc 1 (m - 1),
          coeff α ((bosonJ K (m - a) * bosonJ K a) f)) := by
  set N : ℕ := Finsupp.weight PNat.val α + m.natAbs + 1
  have hN : Finsupp.weight PNat.val α + m.natAbs < N := by omega
  rw [coeff_bosonL_eq_sum_normal_bosonJ m f α hN]
  set g : ℤ → K := fun a ↦ coeff α (normalBosonJ2 K a (m - a) f)
  set B : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).filter fun a ↦ m - a ∈ Finset.Icc (-(N : ℤ)) N
  have hB_ite : ∀ (P : ℤ → Prop) [DecidablePred P],
      (∑ a ∈ B, if P a then g a else 0) = ∑ a ∈ Finset.Icc (-(N : ℤ)) N, if P a then g a else 0 :=
    fun P _ ↦ Finset.sum_subset (Finset.filter_subset _ _) fun a _ hnot ↦ by
      simp only [B, Finset.mem_filter, Finset.mem_Icc] at hnot
      split_ifs
      · exact coeff_normalBosonJ2_eq_zero_of_gt f hN (by omega)
      · rfl
  have hpart : ∀ a ∈ B, g a =
      (if a < 0 ∧ m - a < 0 then g a else 0) + (if a < 0 ∧ 0 < m - a then g a else 0) +
      (if 0 < a ∧ m - a < 0 then g a else 0) + (if 0 < a ∧ 0 < m - a then g a else 0) :=
    fun a _ ↦ eq_four_sign_split fun h0 ↦ by rcases h0 with h | h <;> simp [g, h]
  have hsymm := sum_involution B g (fun a ↦ m - a)
    (fun a ha ↦ by simp only [B, Finset.mem_filter, Finset.mem_Icc] at ha ⊢; omega)
    (fun _ ↦ by ring) (fun a ↦ by simp only [g, show m - (m - a) = a by ring, normalBosonJ2_comm])
    (fun a ↦ 0 < a ∧ m - a < 0) (fun a ↦ a < 0 ∧ 0 < m - a) (fun _ ↦ by omega)
  have hT1 : (∑ a ∈ B, if a < 0 ∧ m - a < 0 then g a else 0) =
      ∑ a ∈ Finset.Icc 1 (-m - 1), coeff α ((bosonJ K (-a) * bosonJ K (m + a)) f) := by
    rw [hB_ite]; simp_rw [ite_and, sum_Icc_neg_part, ← Finset.sum_filter]
    rw [show (Finset.Icc 1 (N : ℤ)).filter (fun a ↦ m - -a < 0) = Finset.Icc 1 (-m - 1) from by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
    exact Finset.sum_congr rfl fun a ha ↦ by
      simp only [Finset.mem_Icc] at ha; simp [g, normalBosonJ2, show -a ≤ 0 by omega]
  set S2 : K := ∑ k ∈ α.support, if 1 ≤ (k : ℤ) + m then
    coeff α ((bosonJ K (-(k : ℤ)) * bosonJ K ((k : ℤ) + m)) f) else 0
  have hT2 : (∑ a ∈ B, if a < 0 ∧ 0 < m - a then g a else 0) = S2 := by
    rw [hB_ite]; simp_rw [ite_and, sum_Icc_neg_part]
    rw [show (∑ a ∈ Finset.Icc 1 (N : ℤ), if 0 < m - -a then g (-a) else 0) =
          ∑ a ∈ Finset.Icc 1 (N : ℤ),
            coeff α (bosonJ K (-a) (if 1 ≤ a + m then bosonJ K (a + m) f else 0)) from
        Finset.sum_congr rfl fun a ha ↦ by
          simp only [Finset.mem_Icc] at ha
          rw [if_congr (by omega : 0 < m - -a ↔ 1 ≤ a + m) rfl rfl]
          split_ifs <;> simp [g, normalBosonJ2, show -a ≤ 0 by omega, add_comm],
      sum_Icc_support_bosonJ_neg α (by omega : Finsupp.weight PNat.val α < N)]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_apply_eq_comp]
  have hT3 : (∑ a ∈ B, if 0 < a ∧ 0 < m - a then g a else 0) =
      ∑ a ∈ Finset.Icc 1 (m - 1), coeff α ((bosonJ K (m - a) * bosonJ K a) f) := by
    rw [hB_ite]; simp_rw [ite_and, sum_Icc_pos_part, ← Finset.sum_filter]
    rw [show (Finset.Icc 1 (N : ℤ)).filter (fun a ↦ 0 < m - a) = Finset.Icc 1 (m - 1) from by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
    exact Finset.sum_congr rfl fun a ha ↦ by
      simp only [Finset.mem_Icc] at ha; simp [g, normalBosonJ2, show ¬ a ≤ 0 by omega]
  rw [show ∑ a ∈ Finset.Icc (-(N : ℤ)) N, g a = ∑ a ∈ B, g a by
      simpa using (hB_ite (fun _ ↦ True)).symm, Finset.sum_congr rfl hpart]
  simp only [Finset.sum_add_distrib]; rw [hsymm, hT1, hT2, hT3]
  linear_combination S2 * (mul_inv_cancel₀ (two_ne_zero (α := K)))

/-- Euler operator identity: $\widehat{L}_0$ multiplies the $\alpha$-coefficient by
`Finsupp.weight PNat.val α = ∑ k, k * α k`. -/
@[simp, grind =]
theorem coeff_bosonL_zero (f : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ) :
    (bosonL K 0 f).coeff α = ((Finsupp.weight PNat.val α : ℕ) : K) * f.coeff α := by
  rw [coeff_bosonL, Finset.Icc_eq_empty (by omega : ¬ (1 : ℤ) ≤ -0 - 1),
    Finset.Icc_eq_empty (by omega : ¬ (1 : ℤ) ≤ 0 - 1),
    Finset.sum_empty, Finset.sum_empty, mul_zero, zero_add, add_zero,
    Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hαk : 1 ≤ α k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
  rw [ite_eq_left (by have := k.pos; omega), add_zero, mul_apply_eq_comp, coeff_bosonJ_neg_pnat,
    ite_eq_left hαk, coeff_bosonJ_pnat,
    tsub_add_cancel_of_le (fun j ↦ by by_cases hj : j = k <;> simp [hj, hαk]),
    Finsupp.tsub_apply, single_eq_same, Nat.cast_sub hαk, Nat.cast_one, sub_add_cancel,
    smul_eq_mul, Nat.cast_mul]; ring

/-- Heisenberg--Virasoro commutation relation
$[\widehat{J}_k, \widehat{L}_m] = k\,\widehat{J}_{k+m}$. -/
theorem lie_bosonJ_bosonL (k m : ℤ) :
    ⁅bosonJ K k, bosonL K m⁆ = (k : K) • bosonJ K (k + m) := by
  refine LinearMap.ext fun f ↦ MvPowerSeries.ext fun α ↦ ?_
  set N : ℕ := Finsupp.weight PNat.val α + k.natAbs + m.natAbs + 2
  have h1 := coeff_bosonJ_eq_sum_of_forall k (2⁻¹ : K) (Finset.Icc (-(N : ℤ)) N)
    (bosonL K m f) (fun a ↦ normalBosonJ2 K a (m - a) f) α
    fun β hβ ↦ coeff_bosonL_eq_sum_normal_bosonJ m f β (N := N) (by omega)
  have h2 := coeff_bosonL_eq_sum_normal_bosonJ m (bosonJ K k f) α (N := N) (by omega)
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_sub,
    coeff_smul]
  rw [h1, h2, ← mul_sub, sum_sub_lie]
  simp_rw [lie_bosonJ_normalBosonJ2]
  simp only [LinearMap.add_apply, map_add, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun a _ ↦ coeff_ite_smul (by omega : k + a = 0 ↔ a = -k) _ _ f α,
    Finset.sum_congr rfl fun a _ ↦ coeff_ite_smul (by omega : k + (m - a) = 0 ↔ a = k + m) _ _ f α,
    Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr (by omega)),
    ite_eq_left (Finset.mem_Icc.mpr (by omega)), show m - -k = k + m by ring]
  linear_combination
    -(k : K) * coeff α (bosonJ K (k + m) f) * mul_inv_cancel₀ (two_ne_zero (α := K))

private lemma lie_bosonL_bosonJ (k a : ℤ) :
    ⁅bosonL K k, bosonJ K a⁆ = ((-a : ℤ) : K) • bosonJ K (a + k) := by
  rw [← lie_skew, lie_bosonJ_bosonL, add_comm]; ext f α; simp

private lemma sum_range_lin_field (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : K) = (n : K) * ((n : K) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    exact mul_right_cancel₀ (two_ne_zero (α := K)) <| by
      rw [add_mul, div_mul_cancel₀ _ two_ne_zero, div_mul_cancel₀ _ two_ne_zero]; ring

private lemma sum_range_quad_self_field (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j : K) * ((n : K) - (j : K)))) =
      (n : K) * ((n : K) ^ 2 - 1) / 6 := by
  have h6 : (6 : K) ≠ 0 := by norm_num
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
      show (∑ j ∈ Finset.range m, (j : K) * ((m : K) + 1 - (j : K))) =
        (∑ j ∈ Finset.range m, (j : K) * ((m : K) - (j : K))) + ∑ j ∈ Finset.range m, (j : K)
        from by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ih, sum_range_lin_field]
    exact mul_right_cancel₀ h6 <| by
      rw [add_mul, add_mul, div_mul_cancel₀ _ h6, div_mul_cancel₀ _ h6,
        show ∀ x : K, x / 2 * 6 = x * 3 from fun x ↦ by
          rw [show x / 2 * 6 = (x / 2 * 2) * 3 by ring, div_mul_cancel₀ x two_ne_zero]]; ring

private lemma sum_signCorr_pos {k : ℤ} (hk : 0 < k) {M : ℕ} (hM : k.natAbs < M) :
    ∑ b ∈ Finset.Icc (-(M : ℤ)) M, signCorr K k b = (k : K) * ((k : K) ^ 2 - 1) / 6 := by
  set n : ℕ := k.toNat
  have hkn : (k : K) = (n : K) := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ k)).symm
  rw [hkn, ← sum_range_quad_self_field]
  let embNeg : ℕ ↪ ℤ := ⟨fun j ↦ -(j : ℤ), fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp h)⟩
  symm
  rw [show (∑ j ∈ Finset.range n, (j : K) * ((n : K) - (j : K))) =
        ∑ j ∈ Finset.range n, signCorr K k (embNeg j) from
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj; change _ = signCorr K k (-(j : ℤ))
        rw [signCorr, ite_eq_left (by omega : -(j : ℤ) ≤ 0 ∧ 0 < -(j : ℤ) + k)]
        push_cast; rw [hkn]; ring,
    ← Finset.sum_map]
  refine Finset.sum_subset (fun b hb ↦ ?_) fun b hb hnot ↦ ?_
  · rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr (by change -(M : ℤ) ≤ -(j : ℤ) ∧ -(j : ℤ) ≤ M; omega)
  · simp only [Finset.mem_Icc] at hb
    rw [signCorr, ite_eq_right, ite_eq_right (by omega)]
    exact fun h1 ↦ hnot <| Finset.mem_map.mpr
      ⟨(-b).toNat, Finset.mem_range.mpr (by omega), by change -((-b).toNat : ℤ) = b; omega⟩

private lemma sum_signCorr (k : ℤ) {M : ℕ} (hM : k.natAbs < M) :
    ∑ b ∈ Finset.Icc (-(M : ℤ)) M, signCorr K k b = (k : K) * ((k : K) ^ 2 - 1) / 6 := by
  rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
  · rw [show ∑ b ∈ Finset.Icc (-(M : ℤ)) M, signCorr K k b =
        -(∑ b ∈ Finset.Icc (-(M : ℤ)) M, signCorr K (-k) b) from by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_bij (fun b _ ↦ -b)
        (fun b hb ↦ by simp only [Finset.mem_Icc] at hb ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ ⟨-b, by simp only [Finset.mem_Icc] at hb ⊢; omega, by ring⟩)
        (fun b _ ↦ by rw [signCorr_neg, neg_neg]),
      sum_signCorr_pos (K := K) (neg_pos.mpr hkneg) (by omega : (-k).natAbs < M), Int.cast_neg]
    ring
  · rw [Finset.sum_eq_zero fun _ _ ↦ signCorr_eq_zero (by omega)]; simp
  · exact sum_signCorr_pos hkpos hM

private lemma lie_bosonL_normalBosonJ2 (k a b : ℤ) :
    ⁅bosonL K k, normalBosonJ2 K a b⁆ =
      ((-a : ℤ) : K) • normalBosonJ2 K (a + k) b +
      ((-b : ℤ) : K) • normalBosonJ2 K a (b + k) +
      if a + b + k = 0 then signCorr K k a • 1 else 0 := by
  by_cases ha : a ≤ 0
  · rw [normalBosonJ2_def K a b, normalBosonJ2_def K a (b + k), ite_eq_left ha, ite_eq_left ha,
      lie_mul_right_assoc, lie_bosonL_bosonJ k a, lie_bosonL_bosonJ k b, smul_mul_assoc,
      mul_smul_comm]
    by_cases hak : a + k ≤ 0
    · rw [normalBosonJ2_def K (a + k) b, ite_eq_left hak, signCorr_eq_zero (Or.inl ⟨ha, hak⟩)]; simp
    · rw [normalBosonJ2_def K (a + k) b, ite_eq_right hak,
        show signCorr K k a = ((-a * (a + k) : ℤ) : K) by
          simp [signCorr, ha, show 0 < a + k by omega],
        show bosonJ K (a + k) * bosonJ K b =
          bosonJ K b * bosonJ K (a + k) + ⁅bosonJ K (a + k), bosonJ K b⁆ by simp [Ring.lie_def],
        lie_bosonJ_bosonJ, smul_add, if_congr (by omega : a + k + b = 0 ↔ a + b + k = 0) rfl rfl]
      by_cases hab : a + b + k = 0
      · simp only [hab, ↓reduceIte, smul_smul,
          show ((-a : ℤ) : K) * ((a + k : ℤ) : K) = ((-a * (a + k) : ℤ) : K) by push_cast; ring]
        abel
      · simp [hab]
  · rw [normalBosonJ2_def K a b, normalBosonJ2_def K a (b + k), ite_eq_right ha, ite_eq_right ha,
      lie_mul_right_assoc, lie_bosonL_bosonJ k b, lie_bosonL_bosonJ k a, mul_smul_comm,
      smul_mul_assoc]
    by_cases hak : a + k ≤ 0
    · rw [normalBosonJ2_def K (a + k) b, ite_eq_left hak,
        show signCorr K k a = ((a * (a + k) : ℤ) : K) by
          simp only [signCorr]; rw [ite_eq_right (by omega), ite_eq_left (by omega)],
        show bosonJ K b * bosonJ K (a + k) =
          bosonJ K (a + k) * bosonJ K b + ⁅bosonJ K b, bosonJ K (a + k)⁆ by simp [Ring.lie_def],
        lie_bosonJ_bosonJ, smul_add,
        if_congr (by omega : b + (a + k) = 0 ↔ a + b + k = 0) rfl rfl]
      by_cases hab : a + b + k = 0
      · simp only [hab, ↓reduceIte, smul_smul,
          show ((-a : ℤ) : K) * (b : K) = ((a * (a + k) : ℤ) : K) by
            rw [show b = -(a + k) by omega]; push_cast; ring]; abel
      · simp only [hab, ↓reduceIte, smul_zero, add_zero]; abel
    · rw [normalBosonJ2_def K (a + k) b, ite_eq_right hak,
        signCorr_eq_zero (Or.inr ⟨by omega, by omega⟩)]; simp [add_comm]

/-- Virasoro commutation relation with central charge $c = 1$:
$$[\widehat{L}_k, \widehat{L}_m] = (k - m)\,\widehat{L}_{k+m}
  + \frac{k(k^2 - 1)}{12}\,\delta_{k+m, 0}.$$ -/
theorem lie_bosonL_bosonL (k m : ℤ) :
    ⁅bosonL K k, bosonL K m⁆ =
      ((k - m : ℤ) : K) • bosonL K (k + m) +
      if k + m = 0 then ((k : K) * ((k : K) ^ 2 - 1) / 12) • 1 else 0 := by
  refine LinearMap.ext fun f ↦ MvPowerSeries.ext fun α ↦ ?_
  set N : ℕ := Finsupp.weight PNat.val α + k.natAbs + m.natAbs + 2
  set M : ℕ := 3 * N + k.natAbs + m.natAbs + 4
  set IM := Finset.Icc (-(M : ℤ)) M; set IN := Finset.Icc (-(N : ℤ)) N
  set J2 : ℤ → K := fun c ↦ coeff α (normalBosonJ2 K c (k + m - c) f)
  have hlhs1 := coeff_bosonL_eq_sum_of_forall k (2⁻¹ : K) IM
    (bosonL K m f) (fun b ↦ normalBosonJ2 K b (m - b) f) α (N := N) (by omega)
    fun β hβ ↦ coeff_bosonL_eq_sum_normal_bosonJ m f β (N := M) (by omega)
  have hlhs2 := coeff_bosonL_eq_sum_normal_bosonJ m (bosonL K k f) α (N := M) (by omega)
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.smul_apply, map_sub, map_add, coeff_smul]
  rw [hlhs1, hlhs2, ← mul_sub, sum_sub_lie]
  simp_rw [lie_bosonL_normalBosonJ2]
  simp only [LinearMap.add_apply, map_add, Finset.sum_add_distrib]
  have htrunc2 : ∀ c : ℤ, ¬ (-(N : ℤ) ≤ c ∧ c ≤ N) → J2 c = 0 := fun _ _ ↦
    coeff_normalBosonJ2_eq_zero_of_gt f (N := N) (by omega) (Or.inl (by omega))
  have hsum1 : ∑ b ∈ IM, coeff α ((((-b : ℤ) : K) • normalBosonJ2 K (b + k) (m - b)) f) =
      ∑ c ∈ IN, ((k - c : ℤ) : K) * J2 c := by
    rw [← sum_Icc_shift k (N := N) (M := M) (by omega) (fun c ↦ ((k - c : ℤ) : K) * J2 c)
      fun c hc ↦ by rw [htrunc2 c hc, mul_zero]]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simp only [J2, LinearMap.smul_apply, coeff_smul, show -b = k - (b + k) by ring,
        show m - b = k + m - (b + k) by ring]
  have hsum2 : ∑ b ∈ IM, coeff α ((((-(m - b) : ℤ) : K) • normalBosonJ2 K b (m - b + k)) f) =
      ∑ c ∈ IN, ((c - m : ℤ) : K) * J2 c := by
    rw [← sum_Icc_shift 0 (N := N) (M := M) (by omega) (fun c ↦ ((c - m : ℤ) : K) * J2 c)
      fun c hc ↦ by rw [htrunc2 c hc, mul_zero]]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simp only [J2, LinearMap.smul_apply, coeff_smul, add_zero, show -(m - b) = b - m by ring,
        show m - b + k = k + m - b by ring]
  have hsum12 : (∑ c ∈ IN, ((k - c : ℤ) : K) * J2 c) + (∑ c ∈ IN, ((c - m : ℤ) : K) * J2 c) =
      ((k - m : ℤ) : K) * ∑ c ∈ IN, J2 c := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have hsum3 : (2⁻¹ : K) * (∑ b ∈ IM,
        coeff α ((if b + (m - b) + k = 0 then signCorr K k b • (1 : Module.End K _) else 0) f)) =
      coeff α ((if k + m = 0 then
        ((k : K) * ((k : K) ^ 2 - 1) / 12) • (1 : Module.End K _) else 0) f) := by
    simp_rw [show ∀ b : ℤ, b + (m - b) + k = k + m from fun _ ↦ by ring]
    by_cases hkm : k + m = 0
    · simp_rw [ite_eq_left hkm, LinearMap.smul_apply, one_apply_eq_self, coeff_smul]
      rw [← Finset.sum_mul, sum_signCorr k (by omega)]
      have h12 : (2⁻¹ : K) * (6 : K)⁻¹ = (12 : K)⁻¹ := by norm_num
      simp only [div_eq_mul_inv]; linear_combination (k : K) * ((k : K) ^ 2 - 1) * coeff α f * h12
    · simp_rw [ite_eq_right hkm]; simp
  rw [hsum1, hsum2, mul_add, hsum12, hsum3,
    coeff_bosonL_eq_sum_normal_bosonJ (k + m) f α (N := N) (by omega)]; ring

end Virasoro

/-! ### Bosonic spin-$3$ $W^{(3)}$ operators $\widehat{M}_m$ and commutation relations -/

section W3

/-- Normal-ordered cubic bosonic oscillator $:\!\widehat{J}_a \widehat{J}_b \widehat{J}_c\!:$
placing creation modes ($k \le 0$) to the left of annihilation modes ($k > 0$). -/
def normalBosonJ3 (K : Type*) [CommRing K] (a b c : ℤ) : Module.End K (MvPowerSeries ℕ+ K) :=
  if a ≤ 0 then bosonJ K a * normalBosonJ2 K b c else normalBosonJ2 K b c * bosonJ K a

theorem normalBosonJ3_def (K : Type*) [CommRing K] (a b c : ℤ) :
    normalBosonJ3 K a b c =
      if a ≤ 0 then bosonJ K a * normalBosonJ2 K b c else normalBosonJ2 K b c * bosonJ K a := by
  rw [normalBosonJ3]

/-- Symmetry of `normalBosonJ3` in the second and third indices. -/
theorem normalBosonJ3_comm_bc {K : Type*} [CommRing K] (a b c : ℤ) :
    normalBosonJ3 K a b c = normalBosonJ3 K a c b := by
  simp only [normalBosonJ3_def, normalBosonJ2_comm b c]

/-- Symmetry of `normalBosonJ3` in the first and second indices. -/
theorem normalBosonJ3_comm_ab {K : Type*} [CommRing K] (a b c : ℤ) :
    normalBosonJ3 K a b c = normalBosonJ3 K b a c := by
  simp only [normalBosonJ3_def, normalBosonJ2_def]
  by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;> simp only [ha, hb, ↓reduceIte, mul_assoc]
  · rw [← mul_assoc, bosonJ_comm_of_same_sign (Or.inl ⟨ha, hb⟩), mul_assoc]
  · rw [bosonJ_comm_of_same_sign (Or.inr ⟨by omega, by omega⟩)]

/-- Symmetry of `normalBosonJ3` in the first and third indices. -/
theorem normalBosonJ3_comm_ac {K : Type*} [CommRing K] (a b c : ℤ) :
    normalBosonJ3 K a b c = normalBosonJ3 K c b a := by
  rw [normalBosonJ3_comm_bc, normalBosonJ3_comm_ab, normalBosonJ3_comm_bc]

@[simp, grind =] theorem normalBosonJ3_zero_left {K : Type*} [CommRing K] (b c : ℤ) :
    normalBosonJ3 K 0 b c = 0 := by simp [normalBosonJ3_def]

@[simp, grind =] theorem normalBosonJ3_zero_mid {K : Type*} [CommRing K] (a c : ℤ) :
    normalBosonJ3 K a 0 c = 0 := by rw [normalBosonJ3_comm_ab, normalBosonJ3_zero_left]

@[simp, grind =] theorem normalBosonJ3_zero_right {K : Type*} [CommRing K] (a b : ℤ) :
    normalBosonJ3 K a b 0 = 0 := by rw [normalBosonJ3_comm_ac, normalBosonJ3_zero_left]

private lemma coeff_normalBosonJ3_eq_zero_of_gt_left {K : Type*} [CommRing K]
    {m a b c : ℤ} (habc : a + b + c = m) (f : MvPowerSeries ℕ+ K) {α : ℕ+ →₀ ℕ} {N : ℕ}
    (hN : Finsupp.weight PNat.val α + m.natAbs < N) (ha : (N : ℤ) < a.natAbs) :
    coeff α (normalBosonJ3 K a b c f) = 0 := by
  rcases lt_trichotomy a 0 with haneg | rfl | hapos
  · rw [normalBosonJ3_def, ite_eq_left (le_of_lt haneg), mul_apply_eq_comp]
    exact coeff_bosonJ_neg_eq_zero_of_weight_lt haneg _ (by omega)
  · simp
  · rcases lt_trichotomy b 0 with hbneg | rfl | hbpos
    · rcases lt_trichotomy c 0 with hcneg | rfl | hcpos
      · rw [normalBosonJ3_comm_ab, normalBosonJ3_def, ite_eq_left (le_of_lt hbneg),
          normalBosonJ2_comm, normalBosonJ2_def, ite_eq_left (le_of_lt hcneg), ← mul_assoc,
          mul_apply_eq_comp]
        exact coeff_bosonJ_neg_mul_neg_eq_zero_of_weight_lt hbneg hcneg _ (by omega)
      · simp
      · rw [normalBosonJ3_comm_ab, normalBosonJ3_def, ite_eq_left (le_of_lt hbneg),
          mul_apply_eq_comp]; exact coeff_bosonJ_neg_eq_zero_of_weight_lt hbneg _ (by omega)
    · simp
    · rw [normalBosonJ3_comm_ac, normalBosonJ3_def, ite_eq_left (by omega : c ≤ 0),
        mul_apply_eq_comp]; exact coeff_bosonJ_neg_eq_zero_of_weight_lt (by omega) _ (by omega)

private lemma coeff_normalBosonJ3_eq_zero_of_gt {K : Type*} [CommRing K]
    {m a b c : ℤ} (habc : a + b + c = m) (f : MvPowerSeries ℕ+ K) {α : ℕ+ →₀ ℕ} {N : ℕ}
    (hN : Finsupp.weight PNat.val α + m.natAbs < N)
    (hgt : (N : ℤ) < a.natAbs ∨ (N : ℤ) < b.natAbs ∨ (N : ℤ) < c.natAbs) :
    coeff α (normalBosonJ3 K a b c f) = 0 := by
  rcases hgt with ha | hb | hc
  · exact coeff_normalBosonJ3_eq_zero_of_gt_left habc f hN ha
  · rw [normalBosonJ3_comm_ab]; exact coeff_normalBosonJ3_eq_zero_of_gt_left (by omega) f hN hb
  · rw [normalBosonJ3_comm_ac]; exact coeff_normalBosonJ3_eq_zero_of_gt_left (by omega) f hN hc

private lemma coeff_normalBosonJ3_of_weight_ne {K : Type*} [CommRing K]
    {w a b c : ℤ} {f : MvPowerSeries ℕ+ K}
    (hf : ∀ β : ℕ+ →₀ ℕ, (Finsupp.weight PNat.val β : ℤ) ≠ w → coeff β f = 0)
    {α : ℕ+ →₀ ℕ} (hα : (Finsupp.weight PNat.val α : ℤ) ≠ w - (a + b + c)) :
    coeff α (normalBosonJ3 K a b c f) = 0 := by
  rw [normalBosonJ3_def]; split_ifs
  · exact coeff_bosonJ_of_weight_ne (w := w - (b + c))
      (fun _ hβ ↦ coeff_normalBosonJ2_of_weight_ne hf hβ) (by omega)
  · exact coeff_normalBosonJ2_of_weight_ne (w := w - a)
      (fun _ hβ ↦ coeff_bosonJ_of_weight_ne hf hβ) (by omega)

private lemma sum_Icc2_support_bosonJ_neg {K : Type*} [CommRing K]
    (m : ℤ) (f : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ) {N : ℕ}
    (hN : Finsupp.weight PNat.val α < N) :
    (∑ a ∈ Finset.Icc 1 (N : ℤ), ∑ b ∈ Finset.Icc 1 (N : ℤ),
        if 1 ≤ a + b + m then
          coeff α ((bosonJ K (-a) * (bosonJ K (-b) * bosonJ K (a + b + m))) f) else 0) =
      ∑ a ∈ α.support, ∑ b ∈ α.support,
        if 1 ≤ (a : ℤ) + (b : ℤ) + m then
          coeff α ((bosonJ K (-(a : ℤ)) *
            (bosonJ K (-(b : ℤ)) * bosonJ K ((a : ℤ) + (b : ℤ) + m))) f) else 0 := by
  simp_rw [show ∀ a : ℤ, (∑ b ∈ Finset.Icc 1 (N : ℤ), if 1 ≤ a + b + m then
      coeff α ((bosonJ K (-a) * (bosonJ K (-b) * bosonJ K (a + b + m))) f) else 0) =
    coeff α (bosonJ K (-a) (∑ b ∈ Finset.Icc 1 (N : ℤ),
      bosonJ K (-b) (if 1 ≤ a + b + m then bosonJ K (a + b + m) f else 0))) from fun _ ↦ by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_apply_eq_comp]]
  rw [sum_Icc_support_bosonJ_neg α hN]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hαa : 1 ≤ α a := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
  have hpull : ∀ g : MvPowerSeries ℕ+ K,
      coeff α (bosonJ K (-(a : ℤ)) g) = ((a : ℕ) : K) * coeff (α - single a 1) g :=
    fun _ ↦ by rw [coeff_bosonJ_neg_pnat, ite_eq_left hαa]
  have hsub : (α - single a 1).support ⊆ α.support := fun k hk ↦ by
    rw [Finsupp.mem_support_iff] at hk ⊢; rw [Finsupp.tsub_apply] at hk; omega
  have hw_sub : Finsupp.weight PNat.val (α - single a 1) < N := by
    have := Finsupp.weight_sub_single_add (w := PNat.val) (f := α) (i := a) (by omega); omega
  rw [hpull, map_sum, sum_Icc_support_bosonJ_neg (α - single a 1) hw_sub, Finset.sum_subset hsub]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← hpull]; split_ifs <;> simp [mul_apply_eq_comp]
  · intro b _ hnot
    have hbn : -(b : ℤ) < 0 := by have := b.pos; omega
    refine coeff_bosonJ_neg_eq_zero_of_notMem_support hbn _ ?_
    rwa [PNat.eq (by simp [Nat.toPNat] :
      (((- -(b : ℤ)).toNat.toPNat (Int.pos_iff_toNat_pos.mp (neg_pos.mpr hbn)) : ℕ+) : ℕ) = b)]

private lemma lie_bosonJ_normalBosonJ3 {K : Type*} [CommRing K] (k a b c : ℤ) :
    ⁅bosonJ K k, normalBosonJ3 K a b c⁆ =
      (if k + a = 0 then (k : K) • normalBosonJ2 K b c else 0) +
      (if k + b = 0 then (k : K) • normalBosonJ2 K a c else 0) +
      (if k + c = 0 then (k : K) • normalBosonJ2 K a b else 0) := by
  by_cases ha : a ≤ 0
  · rw [normalBosonJ3_def, ite_eq_left ha, lie_mul_right_assoc, lie_bosonJ_bosonJ k a,
      lie_bosonJ_normalBosonJ2 k b c]
    have h1 : ∀ x, bosonJ K a * ((k : K) • bosonJ K x) = (k : K) • normalBosonJ2 K a x := fun x ↦
      by rw [normalBosonJ2_def K a x, ite_eq_left ha, mul_smul_comm]
    by_cases hka : k + a = 0 <;> by_cases hkb : k + b = 0 <;> by_cases hkc : k + c = 0 <;>
      simp [hka, hkb, hkc, mul_add, h1, add_assoc]
  · rw [normalBosonJ3_def, ite_eq_right ha, lie_mul_right_assoc, lie_bosonJ_bosonJ k a,
      lie_bosonJ_normalBosonJ2 k b c]
    have h1 : ∀ x, ((k : K) • bosonJ K x) * bosonJ K a = (k : K) • normalBosonJ2 K a x := fun x ↦
      by rw [normalBosonJ2_def K a x, ite_eq_right ha, smul_mul_assoc]
    by_cases hka : k + a = 0 <;> by_cases hkb : k + b = 0 <;> by_cases hkc : k + c = 0 <;>
      simp [hka, hkb, hkc, add_mul, h1, add_assoc, add_comm]

private lemma single_sub_single_one (i : ℕ+) (r : ℕ) :
    single i r - single i 1 = single i (r - 1) := by
  ext j; by_cases hj : j = i <;> simp [hj]

private lemma coeff_bosonJ_neg_single {K : Type*} [CommRing K] (i : ℕ+) (r : ℕ)
    (f : MvPowerSeries ℕ+ K) :
    coeff (single i r) (bosonJ K (-(i : ℤ)) f) =
      if 1 ≤ r then ((i : ℕ) : K) * coeff (single i (r - 1)) f else 0 := by
  rw [coeff_bosonJ_neg_pnat, single_eq_same, single_sub_single_one]

private lemma coeff_bosonJ_pnat_single {K : Type*} [CommRing K] (i : ℕ+) (r : ℕ)
    (f : MvPowerSeries ℕ+ K) :
    coeff (single i r) (bosonJ K (i : ℤ) f) = coeff (single i (r + 1)) f * ((r : K) + 1) := by
  rw [coeff_bosonJ_pnat, ← Finsupp.single_add, single_eq_same]

variable {K : Type*} [Field K]

variable (K) in
/-- Bosonic spin-$3$ $W^{(3)}$-algebra mode
$\widehat{M}_m = \frac{1}{3} \sum_{a+b+c=m} :\!\widehat{J}_a \widehat{J}_b \widehat{J}_c\!:$
on `MvPowerSeries ℕ+ K`. -/
def bosonM (m : ℤ) : Module.End K (MvPowerSeries ℕ+ K) :=
  LinearMap.pi fun α ↦
    let N : ℕ := Finsupp.weight PNat.val α + m.natAbs + 1
    (3⁻¹ : K) • ∑ a ∈ Finset.Icc (-(N : ℤ)) N, ∑ b ∈ Finset.Icc (-(N : ℤ)) N,
      (coeff (R := K) α).comp (normalBosonJ3 K a b (m - a - b))

variable (K) in
theorem bosonM_def (m : ℤ) :
    bosonM K m = LinearMap.pi fun α ↦
      let N : ℕ := Finsupp.weight PNat.val α + m.natAbs + 1
      (3⁻¹ : K) • ∑ a ∈ Finset.Icc (-(N : ℤ)) N, ∑ b ∈ Finset.Icc (-(N : ℤ)) N,
        (coeff (R := K) α).comp (normalBosonJ3 K a b (m - a - b)) := by
  rw [bosonM]

/-- Finite-cutoff normal-ordered cubic oscillator formula for $\widehat{M}_m$. -/
theorem coeff_bosonM_eq_sum_normal_bosonJ3 (m : ℤ) (f : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ)
    {N : ℕ} (hN : Finsupp.weight PNat.val α + m.natAbs < N) :
    (bosonM K m f).coeff α =
      (3⁻¹ : K) * ∑ a ∈ Finset.Icc (-(N : ℤ)) N, ∑ b ∈ Finset.Icc (-(N : ℤ)) N,
        coeff α (normalBosonJ3 K a b (m - a - b) f) := by
  set N₀ : ℕ := Finsupp.weight PNat.val α + m.natAbs + 1
  change ((3⁻¹ : K) • ∑ a ∈ Finset.Icc (-(N₀ : ℤ)) N₀, ∑ b ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
      (coeff (R := K) α).comp (normalBosonJ3 K a b (m - a - b))) f = _
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
    smul_eq_mul]
  have hsub : Finset.Icc (-(N₀ : ℤ)) N₀ ⊆ Finset.Icc (-(N : ℤ)) N :=
    fun _ ha ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp ha; omega)
  refine congrArg _ <| (Finset.sum_subset hsub fun _ _ hnot ↦ Finset.sum_eq_zero fun _ _ ↦
    coeff_normalBosonJ3_eq_zero_of_gt (m := m) (by ring) f (N := N₀) (by omega)
      (Or.inl (by simp only [Finset.mem_Icc] at hnot; omega))).trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_subset hsub fun _ _ hnot ↦
      coeff_normalBosonJ3_eq_zero_of_gt (m := m) (by ring) f (N := N₀) (by omega)
        (Or.inr (Or.inl (by simp only [Finset.mem_Icc] at hnot; omega))))

variable [CharZero K]

/-- Explicit differential-operator coefficient formula for `bosonM K m f` at `α : ℕ+ →₀ ℕ`:
$$\widehat{M}_m = \frac{1}{3}\sum_{a+b+c=-m} a b c\, t_a t_b t_c
  + \sum_{c-a-b=m} a b\, t_a t_b \frac{\partial}{\partial t_c}
  + \sum_{b+c-a=m} a\, t_a \frac{\partial^2}{\partial t_b \partial t_c}
  + \frac{1}{3}\sum_{a+b+c=m} \frac{\partial^3}{\partial t_a \partial t_b \partial t_c}.$$ -/
theorem coeff_bosonM (m : ℤ) (f : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ) :
    (bosonM K m f).coeff α =
      (3⁻¹ : K) * (∑ a ∈ Finset.Icc 1 (-m - 2), ∑ b ∈ Finset.Icc 1 (-m - a - 1),
          coeff α ((bosonJ K (-a) * (bosonJ K (-b) * bosonJ K (m + a + b))) f)) +
        (∑ a ∈ α.support, ∑ b ∈ α.support, if 1 ≤ (a : ℤ) + (b : ℤ) + m then
            coeff α ((bosonJ K (-(a : ℤ)) *
              (bosonJ K (-(b : ℤ)) * bosonJ K ((a : ℤ) + (b : ℤ) + m))) f) else 0) +
        (∑ a ∈ α.support, ∑ b ∈ Finset.Icc 1 ((a : ℤ) + m - 1),
          coeff α ((bosonJ K (-(a : ℤ)) * (bosonJ K ((a : ℤ) + m - b) * bosonJ K b)) f)) +
        (3⁻¹ : K) * (∑ a ∈ Finset.Icc 1 (m - 2), ∑ b ∈ Finset.Icc 1 (m - a - 1),
          coeff α ((bosonJ K (m - a - b) * (bosonJ K b * bosonJ K a)) f)) := by
  set N : ℕ := Finsupp.weight PNat.val α + m.natAbs + 1
  have hN : Finsupp.weight PNat.val α + m.natAbs < N := by omega
  rw [coeff_bosonM_eq_sum_normal_bosonJ3 m f α hN]
  set T : ℤ × ℤ → K := fun p ↦ coeff α (normalBosonJ3 K p.1 p.2 (m - p.1 - p.2) f)
  set IN := Finset.Icc (-(N : ℤ)) N
  set B : Finset (ℤ × ℤ) := (IN ×ˢ IN).filter fun p ↦ m - p.1 - p.2 ∈ IN
  have hmemB : ∀ {a b : ℤ}, (a, b) ∈ B ↔
      (-(N : ℤ) ≤ a ∧ a ≤ N) ∧ (-(N : ℤ) ≤ b ∧ b ≤ N) ∧ (-(N : ℤ) ≤ m - a - b ∧ m - a - b ≤ N) :=
    by simp [B, IN, and_assoc]
  have hB_ite : ∀ (P : ℤ × ℤ → Prop) [DecidablePred P],
      (∑ p ∈ B, if P p then T p else 0) = ∑ a ∈ IN, ∑ b ∈ IN, if P (a, b) then T (a, b) else 0 :=
    fun P _ ↦ by
      rw [← Finset.sum_product']
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      simp only [B, IN, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hnot
      split_ifs
      · exact coeff_normalBosonJ3_eq_zero_of_gt (m := m) (by ring) f hN (Or.inr (Or.inr (by omega)))
      · rfl
  have hpart : ∀ p ∈ B, T p =
      (if p.1 < 0 ∧ p.2 < 0 ∧ m - p.1 - p.2 < 0 then T p else 0) +
      (if p.1 < 0 ∧ p.2 < 0 ∧ 0 < m - p.1 - p.2 then T p else 0) +
      (if p.1 < 0 ∧ 0 < p.2 ∧ m - p.1 - p.2 < 0 then T p else 0) +
      (if 0 < p.1 ∧ p.2 < 0 ∧ m - p.1 - p.2 < 0 then T p else 0) +
      (if p.1 < 0 ∧ 0 < p.2 ∧ 0 < m - p.1 - p.2 then T p else 0) +
      (if 0 < p.1 ∧ p.2 < 0 ∧ 0 < m - p.1 - p.2 then T p else 0) +
      (if 0 < p.1 ∧ 0 < p.2 ∧ m - p.1 - p.2 < 0 then T p else 0) +
      (if 0 < p.1 ∧ 0 < p.2 ∧ 0 < m - p.1 - p.2 then T p else 0) :=
    fun p _ ↦ eq_eight_sign_split fun h0 ↦ by rcases h0 with h | h | h <;> simp [T, h]
  have h13 := sum_involution B T (fun p ↦ (m - p.1 - p.2, p.2))
    (fun _ hp ↦ hmemB.mpr (by have := hmemB.mp hp; omega)) (fun _ ↦ Prod.ext (by ring) rfl)
    (fun p ↦ by simp only [T, normalBosonJ3_comm_ac p.1 p.2,
      show m - (m - p.1 - p.2) - p.2 = p.1 by ring])
  have hS_npn := sum_involution B T (fun p ↦ (p.1, m - p.1 - p.2))
    (fun _ hp ↦ hmemB.mpr (by have := hmemB.mp hp; omega)) (fun _ ↦ Prod.ext rfl (by ring))
    (fun p ↦ by simp only [T, normalBosonJ3_comm_bc p.1 p.2,
      show m - p.1 - (m - p.1 - p.2) = p.2 by ring])
    (fun p ↦ p.1 < 0 ∧ 0 < p.2 ∧ m - p.1 - p.2 < 0)
    (fun p ↦ p.1 < 0 ∧ p.2 < 0 ∧ 0 < m - p.1 - p.2) (fun _ ↦ by omega)
  have hS_pnn := h13 (fun p ↦ 0 < p.1 ∧ p.2 < 0 ∧ m - p.1 - p.2 < 0)
    (fun p ↦ p.1 < 0 ∧ p.2 < 0 ∧ 0 < m - p.1 - p.2) (fun _ ↦ by omega)
  have hS_pnp := sum_involution B T (fun p ↦ (p.2, p.1))
    (fun _ hp ↦ hmemB.mpr (by have := hmemB.mp hp; omega)) (fun _ ↦ Prod.ext rfl rfl)
    (fun p ↦ by simp only [T, normalBosonJ3_comm_ab p.1 p.2,
      show m - p.2 - p.1 = m - p.1 - p.2 by ring])
    (fun p ↦ 0 < p.1 ∧ p.2 < 0 ∧ 0 < m - p.1 - p.2)
    (fun p ↦ p.1 < 0 ∧ 0 < p.2 ∧ 0 < m - p.1 - p.2) (fun _ ↦ by omega)
  have hS_ppn := h13 (fun p ↦ 0 < p.1 ∧ 0 < p.2 ∧ m - p.1 - p.2 < 0)
    (fun p ↦ p.1 < 0 ∧ 0 < p.2 ∧ 0 < m - p.1 - p.2) (fun _ ↦ by omega)
  have hT1 : (∑ p ∈ B, if p.1 < 0 ∧ p.2 < 0 ∧ m - p.1 - p.2 < 0 then T p else 0) =
      ∑ a ∈ Finset.Icc 1 (-m - 2), ∑ b ∈ Finset.Icc 1 (-m - a - 1),
        coeff α ((bosonJ K (-a) * (bosonJ K (-b) * bosonJ K (m + a + b))) f) := by
    rw [hB_ite]; simp_rw [IN, sum_ite_and, sum_Icc_neg_part, ite_and, sum_Icc_neg_part]
    rw [← sum_Icc_Icc_ite_le (-m) (N := N) (by omega)]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.mem_Icc] at ha hb
    rw [if_congr (by omega : m - -a - -b < 0 ↔ a + b ≤ -m - 1) rfl rfl]
    split_ifs <;> simp [T, normalBosonJ3_def, normalBosonJ2_def,
      show -a ≤ 0 by omega, show -b ≤ 0 by omega]
  set S2 : K := ∑ a ∈ α.support, ∑ b ∈ α.support, if 1 ≤ (a : ℤ) + (b : ℤ) + m then
    coeff α ((bosonJ K (-(a : ℤ)) *
      (bosonJ K (-(b : ℤ)) * bosonJ K ((a : ℤ) + (b : ℤ) + m))) f) else 0
  set S3 : K := ∑ a ∈ α.support, ∑ b ∈ Finset.Icc 1 ((a : ℤ) + m - 1),
    coeff α ((bosonJ K (-(a : ℤ)) * (bosonJ K ((a : ℤ) + m - b) * bosonJ K b)) f)
  have hT2 : (∑ p ∈ B, if p.1 < 0 ∧ p.2 < 0 ∧ 0 < m - p.1 - p.2 then T p else 0) = S2 := by
    rw [hB_ite]; simp_rw [IN, sum_ite_and, sum_Icc_neg_part, ite_and, sum_Icc_neg_part]
    dsimp only [S2]; rw [← sum_Icc2_support_bosonJ_neg m f α (N := N) (by omega)]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.mem_Icc] at ha hb
    rw [if_congr (by omega : 0 < m - -a - -b ↔ 1 ≤ a + b + m) rfl rfl]
    split_ifs <;> simp [T, normalBosonJ3_def, normalBosonJ2_def,
      show -a ≤ 0 by omega, show -b ≤ 0 by omega, show m + a + b = a + b + m by ring]
  have hT3 : (∑ p ∈ B, if p.1 < 0 ∧ 0 < p.2 ∧ 0 < m - p.1 - p.2 then T p else 0) = S3 := by
    rw [hB_ite]; simp_rw [IN, sum_ite_and, sum_Icc_neg_part, ite_and, sum_Icc_pos_part]
    rw [show (∑ a ∈ Finset.Icc 1 (N : ℤ), ∑ b ∈ Finset.Icc 1 (N : ℤ),
          if 0 < m - -a - b then T (-a, b) else 0) =
        ∑ a ∈ Finset.Icc 1 (N : ℤ), coeff α (bosonJ K (-a)
          (∑ b ∈ Finset.Icc 1 (a + m - 1), (bosonJ K (a + m - b) * bosonJ K b) f)) from
        Finset.sum_congr rfl fun a ha ↦ by
          simp only [Finset.mem_Icc] at ha; rw [map_sum, map_sum]
          by_cases haw : a ≤ Finsupp.weight PNat.val α
          · rw [← Finset.sum_filter, show (Finset.Icc 1 (N : ℤ)).filter (fun b ↦ 0 < m - -a - b) =
                Finset.Icc 1 (a + m - 1) from by
                ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
            exact Finset.sum_congr rfl fun b hb ↦ by
              simp only [Finset.mem_Icc] at hb
              simp [T, normalBosonJ3_def, normalBosonJ2_def, show -a ≤ 0 by omega,
                show ¬ b ≤ 0 by omega, show m + a - b = a + m - b by ring]
          · rw [Finset.sum_eq_zero fun b hb ↦ by
                simp only [Finset.mem_Icc] at hb; split_ifs
                · simp only [T, normalBosonJ3_def, ite_eq_left (by omega : -a ≤ 0),
                    mul_apply_eq_comp]
                  exact coeff_bosonJ_neg_eq_zero_of_weight_lt (by omega) _ (by omega)
                · rfl,
              Finset.sum_eq_zero fun _ _ ↦
                coeff_bosonJ_neg_eq_zero_of_weight_lt (by omega) _ (by omega)],
      sum_Icc_support_bosonJ_neg α (by omega : Finsupp.weight PNat.val α < N)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_sum, map_sum]; rfl
  have hT4 : (∑ p ∈ B, if 0 < p.1 ∧ 0 < p.2 ∧ 0 < m - p.1 - p.2 then T p else 0) =
      ∑ a ∈ Finset.Icc 1 (m - 2), ∑ b ∈ Finset.Icc 1 (m - a - 1),
        coeff α ((bosonJ K (m - a - b) * (bosonJ K b * bosonJ K a)) f) := by
    rw [hB_ite]; simp_rw [IN, sum_ite_and, sum_Icc_pos_part, ite_and, sum_Icc_pos_part]
    rw [← sum_Icc_Icc_ite_le m (N := N) (by omega)]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.mem_Icc] at ha hb
    rw [if_congr (by omega : 0 < m - a - b ↔ a + b ≤ m - 1) rfl rfl]
    split_ifs <;> simp [T, normalBosonJ3_def, normalBosonJ2_def, show ¬ a ≤ 0 by omega,
      show ¬ b ≤ 0 by omega, mul_assoc]
  rw [show ∑ a ∈ IN, ∑ b ∈ IN, coeff α (normalBosonJ3 K a b (m - a - b) f) = ∑ p ∈ B, T p by
      simpa using (hB_ite (fun _ ↦ True)).symm, Finset.sum_congr rfl hpart]
  simp only [Finset.sum_add_distrib]; rw [hS_npn, hS_pnn, hS_pnp, hS_ppn, hT1, hT2, hT3, hT4]
  linear_combination (S2 + S3) * mul_inv_cancel₀ (by norm_num : (3 : K) ≠ 0)

/-- Heisenberg--$W^{(3)}$ commutation relation:
$[\widehat{J}_k, \widehat{M}_m] = 2k\,\widehat{L}_{k+m}$. -/
theorem lie_bosonJ_bosonM (k m : ℤ) :
    ⁅bosonJ K k, bosonM K m⁆ = (2 * (k : K)) • bosonL K (k + m) := by
  refine LinearMap.ext fun f ↦ MvPowerSeries.ext fun α ↦ ?_
  set N : ℕ := Finsupp.weight PNat.val α + k.natAbs + m.natAbs + 2
  set M : ℕ := 2 * N + k.natAbs + m.natAbs + 2
  set IM := Finset.Icc (-(M : ℤ)) M; set IN := Finset.Icc (-(N : ℤ)) N
  have h1 : coeff α (bosonJ K k (bosonM K m f)) =
      (3⁻¹ : K) * ∑ a ∈ IM, ∑ b ∈ IM, coeff α (bosonJ K k (normalBosonJ3 K a b (m - a - b) f)) := by
    rw [coeff_bosonJ_eq_sum_of_forall k (3⁻¹ : K) IM
      (bosonM K m f) (fun a ↦ ∑ b ∈ IM, normalBosonJ3 K a b (m - a - b) f) α fun β hβ ↦ by
        rw [coeff_bosonM_eq_sum_normal_bosonJ3 m f β (N := M) (by omega)]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (map_sum (coeff (R := K) β) _ _).symm]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_sum, map_sum]
  have h2 := coeff_bosonM_eq_sum_normal_bosonJ3 m (bosonJ K k f) α (N := M) (by omega)
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_sub,
    coeff_smul]
  rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun a _ ↦
      sum_sub_lie IM (bosonJ K k) (fun b ↦ normalBosonJ3 K a b (m - a - b)) f α]
  simp_rw [lie_bosonJ_normalBosonJ3]
  simp only [LinearMap.add_apply, map_add, Finset.sum_add_distrib]
  set S_L : K := ∑ c ∈ IN, coeff α (normalBosonJ2 K c (k + m - c) f)
  have htrunc_L : ∀ b : ℤ, ¬ (-(N : ℤ) ≤ b ∧ b ≤ N) →
      coeff α (normalBosonJ2 K b (k + m - b) f) = 0 := fun _ _ ↦
    coeff_normalBosonJ2_eq_zero_of_gt f (N := N) (by omega) (Or.inl (by omega))
  have hSL_M : ∑ b ∈ IM, coeff α (normalBosonJ2 K b (k + m - b) f) = S_L := by
    simpa only [add_zero] using (sum_Icc_shift 0 (N := N) (M := M) (by omega)
      (fun b ↦ coeff α (normalBosonJ2 K b (k + m - b) f)) htrunc_L)
  have hsum1 : ∑ a ∈ IM, ∑ b ∈ IM,
        coeff α ((if k + a = 0 then (k : K) • normalBosonJ2 K b (m - a - b) else 0) f) =
      (k : K) * S_L := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ ↦ ?_, ← Finset.mul_sum, hSL_M]
    rw [Finset.sum_congr rfl fun a _ ↦
        coeff_ite_smul (by omega : k + a = 0 ↔ a = -k) _ _ f α,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr (by omega)),
      show m - -k - b = k + m - b by ring]
  have hsum2 : ∑ a ∈ IM, ∑ b ∈ IM,
        coeff α ((if k + b = 0 then (k : K) • normalBosonJ2 K a (m - a - b) else 0) f) =
      (k : K) * S_L := by
    rw [Finset.sum_congr rfl fun a _ ↦ ?_, ← Finset.mul_sum, hSL_M]
    rw [Finset.sum_congr rfl fun b _ ↦
        coeff_ite_smul (by omega : k + b = 0 ↔ b = -k) _ _ f α,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr (by omega)),
      show m - a - -k = k + m - a by ring]
  have hsum3 : ∑ a ∈ IM, ∑ b ∈ IM,
        coeff α ((if k + (m - a - b) = 0 then (k : K) • normalBosonJ2 K a b else 0) f) =
      (k : K) * S_L := by
    rw [Finset.sum_congr rfl fun a ha ↦ ?_, ← Finset.mul_sum, hSL_M]
    simp only [IM, Finset.mem_Icc] at ha
    rw [Finset.sum_congr rfl fun b _ ↦
        coeff_ite_smul (by omega : k + (m - a - b) = 0 ↔ b = k + m - a) _ _ f α, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · simp only [IM, Finset.mem_Icc] at hmem; rw [htrunc_L a (by omega), mul_zero]
  rw [hsum1, hsum2, hsum3, coeff_bosonL_eq_sum_normal_bosonJ (k + m) f α (N := N) (by omega)]
  linear_combination (k : K) * S_L *
    (mul_inv_cancel₀ (by norm_num : (3 : K) ≠ 0) - mul_inv_cancel₀ (two_ne_zero (α := K)))

private lemma lie_bosonL_normalBosonJ3 (k a b c : ℤ) :
    ⁅bosonL K k, normalBosonJ3 K a b c⁆ =
      ((-a : ℤ) : K) • normalBosonJ3 K (a + k) b c +
      ((-b : ℤ) : K) • normalBosonJ3 K a (b + k) c +
      ((-c : ℤ) : K) • normalBosonJ3 K a b (c + k) +
      (if a + b + k = 0 then signCorr K k a • bosonJ K c else 0) +
      (if a + c + k = 0 then signCorr K k a • bosonJ K b else 0) +
      (if b + c + k = 0 then signCorr K k b • bosonJ K a else 0) := by
  by_cases ha : a ≤ 0
  · rw [normalBosonJ3_def K a b c, normalBosonJ3_def K a (b + k) c,
      normalBosonJ3_def K a b (c + k), ite_eq_left ha, ite_eq_left ha, ite_eq_left ha,
      lie_mul_right_assoc, lie_bosonL_bosonJ k a, lie_bosonL_normalBosonJ2 k b c,
      mul_add, mul_add, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      show bosonJ K a * (if b + c + k = 0 then signCorr K k b • 1 else 0) =
        if b + c + k = 0 then signCorr K k b • bosonJ K a else 0 from by split_ifs <;> simp]
    by_cases hak : a + k ≤ 0
    · rw [normalBosonJ3_def K (a + k) b c, ite_eq_left hak,
        signCorr_eq_zero (b := a) (Or.inl ⟨ha, hak⟩)]; simp [add_assoc]
    · have hsc : ((-a : ℤ) : K) * ((a + k : ℤ) : K) = ((-a * (a + k) : ℤ) : K) := by push_cast; ring
      rw [normalBosonJ3_def K (a + k) b c, ite_eq_right hak,
        show signCorr K k a = ((-a * (a + k) : ℤ) : K) by
          simp [signCorr, ha, show 0 < a + k by omega],
        show bosonJ K (a + k) * normalBosonJ2 K b c =
          normalBosonJ2 K b c * bosonJ K (a + k) + ⁅bosonJ K (a + k), normalBosonJ2 K b c⁆ by
          simp [Ring.lie_def], lie_bosonJ_normalBosonJ2 (a + k) b c, smul_add, smul_add,
        if_congr (by omega : a + k + b = 0 ↔ a + b + k = 0) rfl rfl,
        if_congr (by omega : a + k + c = 0 ↔ a + c + k = 0) rfl rfl]
      by_cases hab : a + b + k = 0 <;> by_cases hac : a + c + k = 0 <;>
        simp only [hab, hac, ↓reduceIte, smul_smul, smul_zero, hsc] <;> abel
  · rw [normalBosonJ3_def K a b c, normalBosonJ3_def K a (b + k) c,
      normalBosonJ3_def K a b (c + k), ite_eq_right ha, ite_eq_right ha, ite_eq_right ha,
      lie_mul_right_assoc, lie_bosonL_normalBosonJ2 k b c, lie_bosonL_bosonJ k a,
      add_mul, add_mul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      show (if b + c + k = 0 then signCorr K k b • 1 else 0) * bosonJ K a =
        if b + c + k = 0 then signCorr K k b • bosonJ K a else 0 from by split_ifs <;> simp]
    by_cases hak : a + k ≤ 0
    · have hsc : -(((-a : ℤ) : K) * ((a + k : ℤ) : K)) = ((a * (a + k) : ℤ) : K) := by
        push_cast; ring
      rw [normalBosonJ3_def K (a + k) b c, ite_eq_left hak,
        show signCorr K k a = ((a * (a + k) : ℤ) : K) by
          simp only [signCorr]; rw [ite_eq_right (by omega), ite_eq_left (by omega)],
        show normalBosonJ2 K b c * bosonJ K (a + k) =
          bosonJ K (a + k) * normalBosonJ2 K b c - ⁅bosonJ K (a + k), normalBosonJ2 K b c⁆ by
          simp [Ring.lie_def], lie_bosonJ_normalBosonJ2 (a + k) b c, smul_sub, smul_add,
        if_congr (by omega : a + k + b = 0 ↔ a + b + k = 0) rfl rfl,
        if_congr (by omega : a + k + c = 0 ↔ a + c + k = 0) rfl rfl]
      by_cases hab : a + b + k = 0 <;> by_cases hac : a + c + k = 0 <;>
        simp only [hab, hac, ↓reduceIte, smul_smul, smul_zero, add_zero, zero_add,
          sub_eq_add_neg, neg_add, ← neg_smul, hsc] <;> abel
    · rw [normalBosonJ3_def K (a + k) b c, ite_eq_right hak,
        signCorr_eq_zero (b := a) (Or.inr ⟨by omega, by omega⟩)]
      simp only [zero_smul, ite_self, add_zero]; abel

/-- Virasoro--$W^{(3)}$ commutation relation:
$$[\widehat{L}_k, \widehat{M}_m] = (2k - m)\,\widehat{M}_{k+m}
  + \frac{k(k^2 - 1)}{6}\,\widehat{J}_{k+m}.$$ -/
theorem lie_bosonL_bosonM (k m : ℤ) :
    ⁅bosonL K k, bosonM K m⁆ =
      ((2 * k - m : ℤ) : K) • bosonM K (k + m) +
      ((k : K) * ((k : K) ^ 2 - 1) / 6) • bosonJ K (k + m) := by
  refine LinearMap.ext fun f ↦ MvPowerSeries.ext fun α ↦ ?_
  set N : ℕ := Finsupp.weight PNat.val α + k.natAbs + m.natAbs + 2
  set M : ℕ := 3 * N + k.natAbs + m.natAbs + 4
  set IM := Finset.Icc (-(M : ℤ)) M; set IN := Finset.Icc (-(N : ℤ)) N
  set J3 : ℤ → ℤ → K := fun a b ↦ coeff α (normalBosonJ3 K a b (k + m - a - b) f)
  set A : K := ((k : K) * ((k : K) ^ 2 - 1) / 6) * coeff α (bosonJ K (k + m) f)
  have hlhs1 : coeff α (bosonL K k (bosonM K m f)) =
      (3⁻¹ : K) * ∑ a ∈ IM, ∑ b ∈ IM, coeff α (bosonL K k (normalBosonJ3 K a b (m - a - b) f)) := by
    rw [coeff_bosonL_eq_sum_of_forall k (3⁻¹ : K) IM
      (bosonM K m f) (fun a ↦ ∑ b ∈ IM, normalBosonJ3 K a b (m - a - b) f) α (N := N) (by omega)
      fun β hβ ↦ by
        rw [coeff_bosonM_eq_sum_normal_bosonJ3 m f β (N := M) (by omega)]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (map_sum (coeff (R := K) β) _ _).symm]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_sum, map_sum]
  have hlhs2 := coeff_bosonM_eq_sum_normal_bosonJ3 m (bosonL K k f) α (N := M) (by omega)
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.smul_apply, map_sub, map_add, coeff_smul]
  rw [hlhs1, hlhs2, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun a _ ↦
      sum_sub_lie IM (bosonL K k) (fun b ↦ normalBosonJ3 K a b (m - a - b)) f α]
  simp_rw [lie_bosonL_normalBosonJ3]
  simp only [LinearMap.add_apply, map_add, Finset.sum_add_distrib]
  have htrunc3 : ∀ a b : ℤ, ¬ (-(N : ℤ) ≤ a ∧ a ≤ N) ∨ ¬ (-(N : ℤ) ≤ b ∧ b ≤ N) → J3 a b = 0 :=
    fun _ _ h ↦ coeff_normalBosonJ3_eq_zero_of_gt (m := k + m) (by ring) f (N := N) (by omega)
      (h.elim (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inr (Or.inl (by omega))))
  have hcub1 : ∑ a ∈ IM, ∑ b ∈ IM,
        coeff α ((((-a : ℤ) : K) • normalBosonJ3 K (a + k) b (m - a - b)) f) =
      ∑ a' ∈ IN, ∑ b ∈ IN, ((k - a' : ℤ) : K) * J3 a' b := by
    rw [← sum_Icc2_shift k 0 (N := N) (M := M) (by omega)
      (fun a' b ↦ ((k - a' : ℤ) : K) * J3 a' b) fun a' b h ↦ by rw [htrunc3 a' b h, mul_zero]]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp only [J3, LinearMap.smul_apply, coeff_smul, add_zero, show -a = k - (a + k) by ring,
        show m - a - b = k + m - (a + k) - b by ring]
  have hcub2 : ∑ a ∈ IM, ∑ b ∈ IM,
        coeff α ((((-b : ℤ) : K) • normalBosonJ3 K a (b + k) (m - a - b)) f) =
      ∑ a ∈ IN, ∑ b' ∈ IN, ((k - b' : ℤ) : K) * J3 a b' := by
    rw [← sum_Icc2_shift 0 k (N := N) (M := M) (by omega)
      (fun a b' ↦ ((k - b' : ℤ) : K) * J3 a b') fun a b' h ↦ by rw [htrunc3 a b' h, mul_zero]]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp only [J3, LinearMap.smul_apply, coeff_smul, add_zero, show -b = k - (b + k) by ring,
        show m - a - b = k + m - a - (b + k) by ring]
  have hcub3 : ∑ a ∈ IM, ∑ b ∈ IM,
        coeff α ((((-(m - a - b) : ℤ) : K) • normalBosonJ3 K a b (m - a - b + k)) f) =
      ∑ a ∈ IN, ∑ b ∈ IN, ((a + b - m : ℤ) : K) * J3 a b := by
    rw [← sum_Icc2_shift 0 0 (N := N) (M := M) (by omega)
      (fun a b ↦ ((a + b - m : ℤ) : K) * J3 a b) fun a b h ↦ by rw [htrunc3 a b h, mul_zero]]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp only [J3, LinearMap.smul_apply, coeff_smul, add_zero,
        show -(m - a - b) = a + b - m by ring, show m - a - b + k = k + m - a - b by ring]
  have hcub_tot : (∑ a ∈ IN, ∑ b ∈ IN, ((k - a : ℤ) : K) * J3 a b) +
      (∑ a ∈ IN, ∑ b ∈ IN, ((k - b : ℤ) : K) * J3 a b) +
      (∑ a ∈ IN, ∑ b ∈ IN, ((a + b - m : ℤ) : K) * J3 a b) =
      ((2 * k - m : ℤ) : K) * ∑ a ∈ IN, ∑ b ∈ IN, J3 a b := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have hanom1 : ∑ a ∈ IM, ∑ b ∈ IM,
      coeff α ((if a + b + k = 0 then signCorr K k a • bosonJ K (m - a - b) else 0) f) = A := by
    rw [Finset.sum_congr rfl fun a ha ↦ ?_, ← Finset.sum_mul, sum_signCorr k (by omega)]
    simp only [IM, Finset.mem_Icc] at ha
    rw [Finset.sum_congr rfl fun b _ ↦
        coeff_ite_smul (by omega : a + b + k = 0 ↔ b = -a - k) _ _ f α, Finset.sum_ite_eq']
    split_ifs with hmem
    · rw [show m - a - (-a - k) = k + m by ring]
    · simp only [IM, Finset.mem_Icc] at hmem
      rw [signCorr_eq_zero_of_natAbs_gt (by omega), zero_mul]
  have hanom2 : ∑ a ∈ IM, ∑ b ∈ IM,
      coeff α ((if a + (m - a - b) + k = 0 then signCorr K k a • bosonJ K b else 0) f) = A := by
    rw [Finset.sum_congr rfl fun a _ ↦ ?_, ← Finset.sum_mul, sum_signCorr k (by omega)]
    rw [Finset.sum_congr rfl fun b _ ↦
        coeff_ite_smul (by omega : a + (m - a - b) + k = 0 ↔ b = k + m) _ _ f α,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr (by omega))]
  have hanom3 : ∑ a ∈ IM, ∑ b ∈ IM,
      coeff α ((if b + (m - a - b) + k = 0 then signCorr K k b • bosonJ K a else 0) f) = A := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ ↦ ?_, ← Finset.sum_mul,
      sum_signCorr k (by omega)]
    rw [Finset.sum_congr rfl fun a _ ↦
        coeff_ite_smul (by omega : b + (m - a - b) + k = 0 ↔ a = k + m) _ _ f α,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr (by omega))]
  rw [hcub1, hcub2, hcub3, hcub_tot, hanom1, hanom2, hanom3,
    coeff_bosonM_eq_sum_normal_bosonJ3 (k + m) f α (N := N) (by omega)]
  linear_combination -A * mul_inv_cancel₀ (by norm_num : (3 : K) ≠ 0)

/-! ### Non-closure witness for $[\widehat{M}_k, \widehat{M}_m]$ -/

private lemma coeff_single_bosonM_of_abs_le_two {m : ℤ} (hm : m.natAbs ≤ 2)
    (i : ℕ+) {r : ℕ} (hr : r ≠ 0) (f : MvPowerSeries ℕ+ K) :
    coeff (single i r) (bosonM K m f) =
      (if 1 ≤ 2 * (i : ℤ) + m then
        coeff (single i r) ((bosonJ K (-(i : ℤ)) *
          (bosonJ K (-(i : ℤ)) * bosonJ K (2 * (i : ℤ) + m))) f) else 0) +
      ∑ b ∈ Finset.Icc 1 ((i : ℤ) + m - 1),
        coeff (single i r) ((bosonJ K (-(i : ℤ)) *
          (bosonJ K ((i : ℤ) + m - b) * bosonJ K b)) f) := by
  rw [coeff_bosonM, Finset.Icc_eq_empty (by omega : ¬ (1 : ℤ) ≤ -m - 2),
    Finset.Icc_eq_empty (by omega : ¬ (1 : ℤ) ≤ m - 2), Finset.sum_empty, Finset.sum_empty,
    mul_zero, zero_add, add_zero, Finsupp.support_single i hr, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_singleton,
    show (i : ℤ) + (i : ℤ) + m = 2 * (i : ℤ) + m by ring]

omit [CharZero K] in
private lemma coeff_monomial_of_weight_ne (α β : ℕ+ →₀ ℕ)
    (hβ : (Finsupp.weight PNat.val β : ℤ) ≠ (Finsupp.weight PNat.val α : ℤ)) :
    coeff β (MvPowerSeries.monomial α (1 : K)) = 0 := by
  rw [coeff_monomial, ite_eq_right (fun h ↦ hβ (by subst h; rfl))]

private lemma coeff_monomial_self_bosonL (n : ℤ) (r : ℕ) :
    coeff (single (1 : ℕ+) r) (bosonL K n (MvPowerSeries.monomial (single (1 : ℕ+) r) (1 : K))) =
      if n = 0 then (r : K) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [Finsupp.weight_single]
  · rw [ite_eq_right hn]
    set α : ℕ+ →₀ ℕ := single (1 : ℕ+) r
    rw [coeff_bosonL_eq_sum_normal_bosonJ n _ α (N := Finsupp.weight PNat.val α + n.natAbs + 1)
      (by omega), Finset.sum_eq_zero, mul_zero]
    exact fun _ _ ↦ coeff_normalBosonJ2_of_weight_ne (coeff_monomial_of_weight_ne α) (by omega)

private lemma coeff_monomial_self_bosonM (n : ℤ) (r : ℕ) :
    coeff (single (1 : ℕ+) r)
      (bosonM K n (MvPowerSeries.monomial (single (1 : ℕ+) r) (1 : K))) = 0 := by
  set α : ℕ+ →₀ ℕ := single (1 : ℕ+) r
  by_cases hn : n = 0
  · subst hn
    rcases eq_or_ne r 0 with rfl | hr
    · simp [α, coeff_bosonM]
    · rw [coeff_single_bosonM_of_abs_le_two (by decide) 1 hr,
        Finset.Icc_eq_empty (by decide : ¬ (1 : ℤ) ≤ ((1 : ℕ+) : ℤ) + 0 - 1),
        Finset.sum_empty, add_zero, ite_eq_left (by decide),
        show 2 * ((1 : ℕ+) : ℤ) + 0 = ((2 : ℕ+) : ℤ) by rfl, mul_apply_eq_comp, mul_apply_eq_comp,
        show bosonJ K ((2 : ℕ+) : ℤ) (MvPowerSeries.monomial α (1 : K)) = 0 from
          MvPowerSeries.ext fun β ↦ by
            rw [coeff_bosonJ_pnat, coeff_monomial, ite_eq_right
              (fun h ↦ by have h2 := DFunLike.congr_fun h (2 : ℕ+); simp [α] at h2), zero_mul,
              map_zero], map_zero, map_zero, map_zero]
  · rw [coeff_bosonM_eq_sum_normal_bosonJ3 n _ α (N := Finsupp.weight PNat.val α + n.natAbs + 1)
      (by omega), Finset.sum_eq_zero, mul_zero]
    exact fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      coeff_normalBosonJ3_of_weight_ne (coeff_monomial_of_weight_ne α) (by omega)

private lemma coeff_single1_r_bosonM_neg_one (r : ℕ) (hr : 1 ≤ r) (f : MvPowerSeries ℕ+ K) :
    coeff (single (1 : ℕ+) r) (bosonM K (-1) f) =
      ((r : K) - 1) * coeff (single (1 : ℕ+) (r - 1)) f := by
  rw [coeff_single_bosonM_of_abs_le_two (by decide) 1 (by omega),
    Finset.Icc_eq_empty (by decide : ¬ (1 : ℤ) ≤ ((1 : ℕ+) : ℤ) + -1 - 1),
    Finset.sum_empty, add_zero, ite_eq_left (by decide),
    show 2 * ((1 : ℕ+) : ℤ) + -1 = ((1 : ℕ+) : ℤ) by rfl, mul_apply_eq_comp, mul_apply_eq_comp,
    coeff_bosonJ_neg_single, ite_eq_left hr, coeff_bosonJ_neg_single]
  by_cases hr2 : 2 ≤ r
  · rw [ite_eq_left (by omega : 1 ≤ r - 1), coeff_bosonJ_pnat_single,
      show r - 1 - 1 + 1 = r - 1 by omega]
    simp only [PNat.val_ofNat, Nat.cast_one, one_mul, Nat.cast_sub hr,
      Nat.cast_sub (by omega : 1 ≤ r - 1)]; ring
  · obtain rfl : r = 1 := (by omega); simp

private lemma coeff_single1_r_bosonM_one (r : ℕ) (hr : 1 ≤ r) (f : MvPowerSeries ℕ+ K) :
    coeff (single (1 : ℕ+) r) (bosonM K 1 f) =
      (if 2 ≤ r then coeff (single (1 : ℕ+) (r - 2) + single (3 : ℕ+) 1) f else 0) +
        (r : K) * ((r : K) + 1) * coeff (single (1 : ℕ+) (r + 1)) f := by
  rw [coeff_single_bosonM_of_abs_le_two (by decide) 1 (by omega), ite_eq_left (by decide),
    show Finset.Icc (1 : ℤ) (((1 : ℕ+) : ℤ) + 1 - 1) = {1} by decide, Finset.sum_singleton,
    show 2 * ((1 : ℕ+) : ℤ) + 1 = ((3 : ℕ+) : ℤ) by rfl,
    show ((1 : ℕ+) : ℤ) + 1 - 1 = ((1 : ℕ+) : ℤ) by rfl, show (1 : ℤ) = ((1 : ℕ+) : ℤ) by rfl]
  simp only [mul_apply_eq_comp]
  rw [coeff_bosonJ_neg_single, ite_eq_left hr, coeff_bosonJ_neg_single, coeff_bosonJ_neg_single,
    ite_eq_left hr, coeff_bosonJ_pnat_single, coeff_bosonJ_pnat_single,
    show r - 1 + 1 = r by omega]
  by_cases hr2 : 2 ≤ r
  · rw [ite_eq_left hr2, ite_eq_left (by omega : 1 ≤ r - 1), coeff_bosonJ_pnat,
      show r - 1 - 1 = r - 2 by omega, single_eq_of_ne (by decide : (3 : ℕ+) ≠ 1)]
    simp only [PNat.val_ofNat, Nat.cast_one, Nat.cast_zero, zero_add, one_mul, mul_one,
      Nat.cast_sub hr]; ring
  · obtain rfl : r = 1 := (by omega); simp; ring

/-- Non-closure of the spin-$3$ bosonic modes under the Lie bracket: the commutator
$[\widehat{M}_1, \widehat{M}_{-1}]$ does not lie in the $K$-linear span of the identity operator
and the modes $\widehat{J}_n$, $\widehat{L}_n$, $\widehat{M}_n$ (`n : ℤ`). -/
theorem lie_bosonM_bosonM_notMem_span :
    ⁅bosonM K 1, bosonM K (-1)⁆ ∉
      Submodule.span K
        ({(1 : Module.End K (MvPowerSeries ℕ+ K))} ∪
          Set.range (bosonJ K) ∪ Set.range (bosonL K) ∪ Set.range (bosonM K)) := by
  let Φ : Module.End K (MvPowerSeries ℕ+ K) →ₗ[K] K :=
    { toFun := fun T ↦
        coeff (single (1 : ℕ+) 0) (T (MvPowerSeries.monomial (single (1 : ℕ+) 0) 1)) -
        2 * coeff (single (1 : ℕ+) 1) (T (MvPowerSeries.monomial (single (1 : ℕ+) 1) 1)) +
        coeff (single (1 : ℕ+) 2) (T (MvPowerSeries.monomial (single (1 : ℕ+) 2) 1))
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  intro hmem
  have hzero : Φ ⁅bosonM K 1, bosonM K (-1)⁆ = 0 := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
      (fun c _ _ hx ↦ by simp [hx]) hmem
    rintro T (((rfl | ⟨n, rfl⟩) | ⟨n, rfl⟩) | ⟨n, rfl⟩)
    · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self, coeff_monomial_same]; ring
    · have hJ : ∀ r, coeff (single (1 : ℕ+) r)
          (bosonJ K n (MvPowerSeries.monomial (single (1 : ℕ+) r) (1 : K))) = 0 := fun r ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · exact coeff_bosonJ_of_weight_ne (coeff_monomial_of_weight_ne _) (by omega)
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hJ]; ring
    · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, coeff_monomial_self_bosonL]
      split_ifs <;> norm_num
    · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, coeff_monomial_self_bosonM]; ring
  have hM0 : ∀ {m : ℤ} (_ : m.natAbs ≤ 2) (g), coeff (single (1 : ℕ+) 0) (bosonM K m g) = 0 :=
    fun {m} hm _ ↦ by
      rw [Finsupp.single_zero, coeff_bosonM, Finset.Icc_eq_empty (by omega : ¬ (1 : ℤ) ≤ -m - 2),
        Finset.Icc_eq_empty (by omega : ¬ (1 : ℤ) ≤ m - 2)]; simp
  have hMm1_3 : ∀ g, coeff (single (3 : ℕ+) 1) (bosonM K (-1) g) =
      6 * coeff (single (1 : ℕ+) 2) g := fun _ ↦ by
    rw [coeff_single_bosonM_of_abs_le_two (by decide) 3 (by decide), ite_eq_left (by decide),
      show Finset.Icc (1 : ℤ) (((3 : ℕ+) : ℤ) + -1 - 1) = {1} by decide, Finset.sum_singleton,
      show ((3 : ℕ+) : ℤ) + -1 - 1 = ((1 : ℕ+) : ℤ) by rfl, show (1 : ℤ) = ((1 : ℕ+) : ℤ) by rfl]
    simp only [mul_apply_eq_comp]
    rw [coeff_bosonJ_neg_single, coeff_bosonJ_neg_single, coeff_bosonJ_neg_single,
      ite_eq_left le_rfl, ite_eq_right (by decide : ¬ (1 : ℕ) ≤ 1 - 1), mul_zero, zero_add,
      show (1 : ℕ) - 1 = 0 by rfl, Finsupp.single_zero,
      show (0 : ℕ+ →₀ ℕ) = single (1 : ℕ+) 0 from (Finsupp.single_zero _).symm,
      coeff_bosonJ_pnat_single, coeff_bosonJ_pnat_single]; norm_num; ring
  have hval : Φ ⁅bosonM K 1, bosonM K (-1)⁆ = 12 := by
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Ring.lie_def, mul_apply_eq_comp, map_sub]
    rw [hM0 (by decide), hM0 (by decide), coeff_single1_r_bosonM_one 1 le_rfl,
      coeff_single1_r_bosonM_neg_one 1 le_rfl, coeff_single1_r_bosonM_neg_one 2 (by omega),
      coeff_single1_r_bosonM_one 2 (by omega), Nat.sub_self, Finsupp.single_zero, zero_add,
      hMm1_3, coeff_single1_r_bosonM_neg_one 3 (by omega),
      coeff_single1_r_bosonM_neg_one 2 (by omega), coeff_single1_r_bosonM_one 1 le_rfl]
    simp only [Nat.reduceSub, Nat.reduceAdd, coeff_monomial_same]; norm_num
  norm_num [hval] at hzero

end W3

end

end LaurentSeries
