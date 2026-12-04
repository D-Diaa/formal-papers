/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.OrderOfElement
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomDiag

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Generalized Quaternion Group Algebra and 4-Periodic Chain Complex

Defines `QuatPresentation Q` for any generalized quaternion group
`Q = ⟨a, j ∣ a^{2m} = 1, j² = a^m, j a j⁻¹ = a⁻¹, j ∉ ⟨a⟩⟩` (`m ≥ 2` even), develops the
`𝔽₂[Q]` group-algebra identities (`algT`, `algTBar`, `algTFull`, `algN`, `algAug`), and constructs
the Cartan–Eilenberg 4-periodic free chain complex `quatComplex : ChainComplex (Rep (ZMod 2) Q) ℕ`.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press, 1956, Ch. XII, §7.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Finsupp
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Generalized Quaternion Group Presentation and Group Algebra Identities -/

section QuatPresentationSec

/-- Presentation data for a generalized quaternion group `Q_{4m}` (`m ≥ 2` even):
`Q = ⟨a, j ∣ ord(a) = 2m, j² = a^m, j a j⁻¹ = a⁻¹, j ∉ ⟨a⟩⟩`. -/
structure QuatPresentation (Q : Type) [Group Q] where
  /-- Half-order parameter `m ≥ 2` even (`|Q| = 4m`). -/
  m : ℕ
  /-- `2 ≤ m`. -/
  hm : 2 ≤ m
  /-- `m` is even (so `|Q| = 4m` is divisible by `8`). -/
  hm_even : Even m
  /-- Cyclic generator `a` of order `2m`. -/
  a : Q
  /-- Quaternion element `j` inverting `a` with `j² = a^m`. -/
  j : Q
  /-- Exact order of `a` is `2m`. -/
  ha_ord : orderOf a = 2 * m
  /-- Relation `j² = a^m`. -/
  hj_sq : j ^ 2 = a ^ m
  /-- Relation `j a j⁻¹ = a⁻¹`. -/
  hja : j * a * j⁻¹ = a⁻¹
  /-- `j` does not lie in `⟨a⟩`. -/
  hj_not_mem : j ∉ Subgroup.zpowers a
  /-- Every element of `Q` has the form `a^s` or `a^s * j` for some `s < 2m`. -/
  hgen : ∀ g : Q, ∃ s : Fin (2 * m), g = a ^ s.val ∨ g = a ^ s.val * j

namespace QuatPresentation

variable {Q : Type} [Group Q] (P : QuatPresentation Q)

lemma a_pow_two_mul_m : P.a ^ (2 * P.m) = 1 := by
  rw [← P.ha_ord, pow_orderOf_eq_one]

lemma a_inv_eq : P.a⁻¹ = P.a ^ (2 * P.m - 1) := by
  apply inv_eq_of_mul_eq_one_right
  have hm1 : 1 ≤ 2 * P.m := by have := P.hm; omega
  rw [← pow_succ', Nat.sub_add_cancel hm1, P.a_pow_two_mul_m]

lemma j_mul_a : P.j * P.a = P.a⁻¹ * P.j := by
  have h := congrArg (· * P.j) P.hja
  simpa [mul_assoc] using h

lemma a_mul_j_mul_a : P.a * P.j * P.a = P.j := by
  rw [mul_assoc, P.j_mul_a, ← mul_assoc, mul_inv_cancel, one_mul]

lemma aj_sq : (P.a * P.j) ^ 2 = P.a ^ P.m := by
  rw [sq, ← mul_assoc, P.a_mul_j_mul_a, ← sq, P.hj_sq]

lemma j_mul_a_pow (k : ℕ) : P.j * P.a ^ k = P.a⁻¹ ^ k * P.j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, P.j_mul_a, mul_assoc, ih, ← mul_assoc, ← pow_succ']

lemma a_pow_injective {s t : Fin (2 * P.m)} (h : P.a ^ s.val = P.a ^ t.val) : s = t := by
  apply Fin.ext
  have hmod := pow_eq_pow_iff_modEq.mp h
  rw [P.ha_ord, Nat.ModEq, Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt t.isLt] at hmod
  exact hmod

lemma a_pow_ne_a_pow_mul_j (s t : Fin (2 * P.m)) : P.a ^ s.val ≠ P.a ^ t.val * P.j := by
  intro heq
  apply P.hj_not_mem
  have hj : P.j = (P.a ^ t.val)⁻¹ * P.a ^ s.val := by
    rw [heq, inv_mul_cancel_left]
  rw [hj]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers P.a t.val))
    (Subgroup.npow_mem_zpowers P.a s.val)

/-- Canonical bijection `Fin (2m) ⊕ Fin (2m) ≃ Q` sending `inl s ↦ a^s` and `inr s ↦ a^s * j`. -/
def elemEquiv : Fin (2 * P.m) ⊕ Fin (2 * P.m) ≃ Q :=
  Equiv.ofBijective
    (fun x ↦ match x with | Sum.inl s => P.a ^ s.val | Sum.inr s => P.a ^ s.val * P.j)
    ⟨fun x y hxy ↦ by
      rcases x with s | s <;> rcases y with t | t
      · exact congrArg Sum.inl (P.a_pow_injective hxy)
      · exact absurd hxy (P.a_pow_ne_a_pow_mul_j s t)
      · exact absurd hxy.symm (P.a_pow_ne_a_pow_mul_j t s)
      · exact congrArg Sum.inr (P.a_pow_injective (mul_right_cancel hxy)),
    fun g ↦ by
      rcases P.hgen g with ⟨s, hs | hs⟩
      · exact ⟨Sum.inl s, hs.symm⟩
      · exact ⟨Sum.inr s, hs.symm⟩⟩

@[simp]
theorem elemEquiv_inl (s : Fin (2 * P.m)) : P.elemEquiv (Sum.inl s) = P.a ^ s.val := by rfl

@[simp]
theorem elemEquiv_inr (s : Fin (2 * P.m)) : P.elemEquiv (Sum.inr s) = P.a ^ s.val * P.j := by rfl

/-- Exact cardinality `|Q| = 4m` for any `Fintype Q`. -/
lemma card_Q [Fintype Q] : Fintype.card Q = 4 * P.m := by
  rw [← Fintype.card_congr P.elemEquiv]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Characteristic-`2` cancellation `x + x = 0` in `MonoidAlgebra (ZMod 2) Q`. -/
lemma monoidAlg_add_self (x : MonoidAlgebra (ZMod 2) Q) : x + x = 0 := by
  ext g
  simp [CharTwo.add_self_eq_zero]

/-- Single group-algebra element `single g 1 ∈ 𝔽₂[Q]`. -/
abbrev ofG (g : Q) : MonoidAlgebra (ZMod 2) Q := MonoidAlgebra.single g 1

omit [Group Q] in
theorem ofG_eq (g : Q) : ofG g = MonoidAlgebra.single g (1 : ZMod 2) := rfl

lemma ofG_mul (g h : Q) : ofG g * ofG h = ofG (g * h) := by
  simp [ofG, MonoidAlgebra.single_mul_single]

lemma ofG_one : (ofG (1 : Q)) = 1 := by rfl

lemma ofG_pow (g : Q) (k : ℕ) : (ofG g) ^ k = ofG (g ^ k) := by
  induction k with
  | zero => simp [ofG_one]
  | succ k ih => rw [pow_succ, ih, ofG_mul, pow_succ]

/-- Partial cyclic norm `T = ∑_{k=0}^{m-1} a^k ∈ 𝔽₂[Q]`. -/
@[expose] def algT : MonoidAlgebra (ZMod 2) Q :=
  ∑ k ∈ Finset.range P.m, ofG (P.a ^ k)

theorem algT_eq : P.algT = ∑ k ∈ Finset.range P.m, ofG (P.a ^ k) := rfl

/-- Conjugate partial norm `T̄ = ∑_{k=0}^{m-1} a^{-k} ∈ 𝔽₂[Q]`. -/
@[expose] def algTBar : MonoidAlgebra (ZMod 2) Q :=
  ∑ k ∈ Finset.range P.m, ofG (P.a⁻¹ ^ k)

theorem algTBar_eq : P.algTBar = ∑ k ∈ Finset.range P.m, ofG (P.a⁻¹ ^ k) := rfl

/-- Full cyclic norm `T_full = ∑_{k=0}^{2m-1} a^k ∈ 𝔽₂[Q]`. -/
@[expose] def algTFull : MonoidAlgebra (ZMod 2) Q :=
  ∑ k ∈ Finset.range (2 * P.m), ofG (P.a ^ k)

theorem algTFull_eq : P.algTFull = ∑ k ∈ Finset.range (2 * P.m), ofG (P.a ^ k) := rfl

/-- Full group norm `N = ∑_{g ∈ Q} g ∈ 𝔽₂[Q]` (indexed via `P.elemEquiv`). -/
@[expose] def algN : MonoidAlgebra (ZMod 2) Q :=
  ∑ x : Fin (2 * P.m) ⊕ Fin (2 * P.m), ofG (P.elemEquiv x)

theorem algN_eq : P.algN = ∑ x : Fin (2 * P.m) ⊕ Fin (2 * P.m), ofG (P.elemEquiv x) := rfl

/-- Augmentation `ε : 𝔽₂[Q] →ₗ[𝔽₂] 𝔽₂`. -/
def algAug : MonoidAlgebra (ZMod 2) Q →ₗ[ZMod 2] ZMod 2 :=
  (Finsupp.linearCombination (ZMod 2) (fun _ : Q ↦ (1 : ZMod 2))).comp
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap

omit [Group Q] in
lemma algAug_ofG (g : Q) : algAug (ofG g) = 1 := by
  simp [algAug, ofG]

lemma algAug_mul (x y : MonoidAlgebra (ZMod 2) Q) :
    algAug (x * y) = algAug x * algAug y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  | single g c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | single h d =>
      rw [MonoidAlgebra.single_mul_single]
      have h1 : ∀ (u : Q) (r : ZMod 2), algAug (MonoidAlgebra.single u r) = r := fun u r ↦ by
        simp [algAug]
      rw [h1, h1, h1]

lemma algAug_one : algAug (1 : MonoidAlgebra (ZMod 2) Q) = 1 := by
  rw [← ofG_one, algAug_ofG]

lemma algAug_algT : algAug P.algT = 0 := by
  rw [algT, map_sum]
  simp only [algAug_ofG, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rcases P.hm_even with ⟨r, hr⟩
  rw [hr, Nat.cast_add, CharTwo.add_self_eq_zero]

lemma algAug_algN : algAug P.algN = 0 := by
  rw [algN, map_sum]
  simp only [algAug_ofG, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [show 2 * P.m + 2 * P.m = 4 * P.m by omega, Nat.cast_mul,
    show ((4 : ℕ) : ZMod 2) = 0 by decide, zero_mul]

lemma algN_eq_TFull : P.algN = P.algTFull + P.algTFull * ofG P.j := by
  rw [algN, Fintype.sum_sum_type]
  congr 1
  · rw [algTFull, ← Fin.sum_univ_eq_sum_range]; rfl
  · rw [algTFull, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact (ofG_mul _ _).symm

lemma algN_mul_ofG (g : Q) : P.algN * ofG g = P.algN := by
  rw [algN, Finset.sum_mul]
  simp_rw [ofG_mul]
  let e : (Fin (2 * P.m) ⊕ Fin (2 * P.m)) ≃ (Fin (2 * P.m) ⊕ Fin (2 * P.m)) :=
    P.elemEquiv.trans ((Equiv.mulRight g).trans P.elemEquiv.symm)
  exact Fintype.sum_equiv e _ _ fun x ↦ by simp [e]

lemma ofG_mul_algN (g : Q) : ofG g * P.algN = P.algN := by
  rw [algN, Finset.mul_sum]
  simp_rw [ofG_mul]
  let e : (Fin (2 * P.m) ⊕ Fin (2 * P.m)) ≃ (Fin (2 * P.m) ⊕ Fin (2 * P.m)) :=
    P.elemEquiv.trans ((Equiv.mulLeft g).trans P.elemEquiv.symm)
  exact Fintype.sum_equiv e _ _ fun x ↦ by simp [e]

lemma mul_algN_eq (x : MonoidAlgebra (ZMod 2) Q) :
    x * P.algN = algAug x • P.algN := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
  | single g c =>
    have hsg : MonoidAlgebra.single g c = c • ofG g := by
      rw [ofG, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsg, smul_mul_assoc, P.ofG_mul_algN, map_smul, algAug_ofG, smul_eq_mul, mul_one]

lemma algT_mul_a_add_one :
    P.algT * (ofG P.a + 1) = ofG (P.a ^ P.m) + 1 := by
  rw [algT, mul_add, mul_one, Finset.sum_mul]
  simp_rw [ofG_mul, ← pow_succ]
  have h1 : ∑ k ∈ Finset.range P.m, ofG (P.a ^ (k + 1)) =
      (∑ k ∈ Finset.range P.m, ofG (P.a ^ k)) + ofG (P.a ^ P.m) + 1 := by
    have hshift := Finset.sum_range_succ' (fun k ↦ ofG (P.a ^ k)) P.m
    have hlast := Finset.sum_range_succ (fun k ↦ ofG (P.a ^ k)) P.m
    rw [pow_zero, ofG_one] at hshift
    rw [hshift] at hlast
    have hsub := congrArg (· + (1 : MonoidAlgebra (ZMod 2) Q)) hlast
    have h11 : (1 : MonoidAlgebra (ZMod 2) Q) + 1 = 0 := monoidAlg_add_self 1
    rw [add_assoc, h11, add_zero] at hsub
    exact hsub
  rw [h1]
  have hcancel : ∀ u v : MonoidAlgebra (ZMod 2) Q, u + v + u = v := fun u v ↦ by
    rw [add_right_comm, monoidAlg_add_self, zero_add]
  simpa [add_assoc] using hcancel (∑ k ∈ Finset.range P.m, ofG (P.a ^ k)) (ofG (P.a ^ P.m) + 1)

lemma a_add_one_mul_algT :
    (ofG P.a + 1) * P.algT = ofG (P.a ^ P.m) + 1 := by
  have hcomm : (ofG P.a + 1) * P.algT = P.algT * (ofG P.a + 1) := by
    rw [algT, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_mul, mul_add, one_mul, mul_one, ofG_mul, ofG_mul, ← pow_succ', ← pow_succ]
  rw [hcomm, P.algT_mul_a_add_one]

lemma algTFull_mul_a : P.algTFull * ofG P.a = P.algTFull := by
  rw [algTFull, Finset.sum_mul]
  simp_rw [ofG_mul, ← pow_succ]
  have hshift := Finset.sum_range_succ' (fun k ↦ ofG (P.a ^ k)) (2 * P.m)
  have hlast := Finset.sum_range_succ (fun k ↦ ofG (P.a ^ k)) (2 * P.m)
  rw [pow_zero] at hshift
  rw [P.a_pow_two_mul_m] at hlast
  exact add_right_cancel (hshift.symm.trans hlast)

lemma algTFull_mul_a_add_one : P.algTFull * (ofG P.a + 1) = 0 := by
  rw [mul_add, mul_one, P.algTFull_mul_a, monoidAlg_add_self]

lemma algTFull_mul_aj_add_one : P.algTFull * (ofG (P.a * P.j) + 1) = P.algN := by
  rw [mul_add, mul_one, ← ofG_mul, ← mul_assoc, P.algTFull_mul_a, P.algN_eq_TFull, add_comm]

lemma algTBar_add_a_mul_algT : P.algTBar + ofG P.a * P.algT = P.algTFull := by
  rw [algTBar, algT, algTFull, Finset.mul_sum]
  simp_rw [ofG_mul, ← pow_succ']
  have hsplit : ∑ k ∈ Finset.range (2 * P.m), ofG (P.a ^ k) =
      (∑ k ∈ Finset.range (P.m + 1), ofG (P.a ^ k)) +
        ∑ k ∈ Finset.Ico (P.m + 1) (2 * P.m), ofG (P.a ^ k) := by
    have hm_le : P.m + 1 ≤ 2 * P.m := by have := P.hm; omega
    exact (Finset.sum_range_add_sum_Ico (fun k ↦ ofG (P.a ^ k)) hm_le).symm
  rw [hsplit, Finset.sum_range_succ']
  have hbar_split : ∑ k ∈ Finset.range P.m, ofG (P.a⁻¹ ^ k) =
      ofG (P.a ^ 0) + ∑ k ∈ Finset.Ico 1 P.m, ofG (P.a⁻¹ ^ k) := by
    have h1 : 1 ≤ P.m := by have := P.hm; omega
    rw [← Finset.sum_range_add_sum_Ico (fun k ↦ ofG (P.a⁻¹ ^ k)) h1]
    simp
  rw [hbar_split]
  have hbij : ∑ k ∈ Finset.Ico 1 P.m, ofG (P.a⁻¹ ^ k) =
      ∑ k ∈ Finset.Ico (P.m + 1) (2 * P.m), ofG (P.a ^ k) := by
    refine Finset.sum_bij (fun k _ ↦ 2 * P.m - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      exact ⟨2 * P.m - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      congr 1
      apply mul_right_cancel (b := P.a ^ k)
      rw [inv_pow, inv_mul_cancel, ← pow_add, Nat.sub_add_cancel (by omega),
        P.a_pow_two_mul_m]
  rw [hbij]
  abel

/-! ### 2. The 4-Periodic Free Resolution of `𝔽₂` over `Q` -/

/-- Periodic rank of the `n`-th free `𝔽₂[Q]`-module: `1, 2, 2, 1, 1, 2, 2, 1, …`.
Defined by 4-step recursion so `quatRank (n + 4) = quatRank n` definitionally. -/
@[expose] def quatRank : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 1
  | n + 4 => quatRank n

@[simp] lemma quatRank_add_four (n : ℕ) : quatRank (n + 4) = quatRank n := by rfl

variable (Q) in
/-- The `n`-th term `Rep.free (ZMod 2) Q (Fin (quatRank n))` of the 4-periodic resolution. -/
abbrev quatObj (n : ℕ) : Rep (ZMod 2) Q :=
  Rep.free (ZMod 2) Q (Fin (quatRank n))

/-- Basis vector `e_i` of `quatObj Q n`. -/
abbrev qBas {d : ℕ} (i : Fin d) : (Rep.free (ZMod 2) Q (Fin d)).V :=
  Finsupp.single i (1 : MonoidAlgebra (ZMod 2) Q)

theorem qBas_eq {d : ℕ} (i : Fin d) :
    (qBas i : (Rep.free (ZMod 2) Q (Fin d)).V) = Finsupp.single i (1 : MonoidAlgebra (ZMod 2) Q) :=
  rfl

/-- Pointwise evaluation of a finite sum of `Finsupp`s. -/
lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

lemma freeLift_single_mul {d₁ d₂ : ℕ}
    (f : Fin d₁ → (Rep.free (ZMod 2) Q (Fin d₂)).V)
    (i : Fin d₁) (u : MonoidAlgebra (ZMod 2) Q) (k : Fin d₂) :
    (Rep.freeLift (ZMod 2) Q (Rep.free (ZMod 2) Q (Fin d₂)) f).hom (Finsupp.single i u) k =
      u * (f i k) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ =>
    rw [Finsupp.single_add, map_add, Finsupp.add_apply, h₁, h₂, add_mul]
  | single g c =>
    have hsmul : Finsupp.single i (MonoidAlgebra.single g c) =
        c • ((Rep.free (ZMod 2) Q (Fin d₁)).ρ g (qBas i)) := by
      rw [qBas, show (1 : MonoidAlgebra (ZMod 2) Q) = MonoidAlgebra.single 1 1 from rfl,
        show ((Rep.free (ZMod 2) Q (Fin d₁)).ρ g) (Finsupp.single i (MonoidAlgebra.single 1 1)) =
          Finsupp.single i (MonoidAlgebra.single (g * 1) 1) from
          Representation.free_single_single g 1 i (1 : ZMod 2),
        mul_one, Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul]
    have hcomm : (Rep.freeLift (ZMod 2) Q (Rep.free (ZMod 2) Q (Fin d₂)) f).hom
          ((Rep.free (ZMod 2) Q (Fin d₁)).ρ g (qBas i)) =
        (Rep.free (ZMod 2) Q (Fin d₂)).ρ g
          ((Rep.freeLift (ZMod 2) Q (Rep.free (ZMod 2) Q (Fin d₂)) f).hom (qBas i)) :=
      LinearMap.congr_fun
        ((Rep.freeLift (ZMod 2) Q (Rep.free (ZMod 2) Q (Fin d₂)) f).hom.isIntertwining' g) (qBas i)
    change c • ((Rep.freeLift (ZMod 2) Q (Rep.free (ZMod 2) Q (Fin d₂)) f).hom
        ((Rep.free (ZMod 2) Q (Fin d₁)).ρ g (qBas i))) k = _
    rw [hcomm]
    have hbas : (Rep.freeLift (ZMod 2) Q (Rep.free (ZMod 2) Q (Fin d₂)) f).hom (qBas i) = f i := by
      simp [Rep.freeLift, Representation.freeLift, qBas, MonoidAlgebra.one_def,
        Finsupp.uncurry_single]
    rw [hbas]
    have hρk : ((Rep.free (ZMod 2) Q (Fin d₂)).ρ g (f i)) k =
        (Rep.leftRegular (ZMod 2) Q).ρ g (f i k) := by
      have hfi : f i = ∑ j : Fin d₂, Finsupp.single j (f i j) := (Finsupp.univ_sum_single _).symm
      conv_lhs => rw [hfi, map_sum, finsupp_sum_apply]
      rw [Finset.sum_eq_single k]
      · simp [Rep.free, Representation.free, Representation.finsupp_single]
      · intro j _ hjk
        simp [Rep.free, Representation.free, Representation.finsupp_single, hjk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hρk]
    have hmul : (Rep.leftRegular (ZMod 2) Q).ρ g (f i k) = ofG g * f i k := by
      induction (f i k) using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, hx, hy, mul_add]
      | single h r =>
        rw [Representation.ofMulAction_single, ofG, MonoidAlgebra.single_mul_single, one_mul]; rfl
    rw [hmul, ← smul_mul_assoc, ofG, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

lemma freeLift_apply_coord {d₁ d₂ : ℕ}
    (f : Fin d₁ → (Rep.free (ZMod 2) Q (Fin d₂)).V)
    (x : (Rep.free (ZMod 2) Q (Fin d₁)).V) (k : Fin d₂) :
    (Rep.freeLift (ZMod 2) Q (Rep.free (ZMod 2) Q (Fin d₂)) f).hom x k =
      ∑ i : Fin d₁, x i * (f i k) := by
  have hx : x = ∑ i : Fin d₁, Finsupp.single i (x i) := (Finsupp.univ_sum_single x).symm
  conv_lhs => rw [hx, map_sum, finsupp_sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ freeLift_single_mul f i (x i) k

/-- `d₁ : R² ⟶ R`, `(u, v) ↦ u(a + 1) + v(j + 1)`. -/
@[expose] def d1 : Rep.free (ZMod 2) Q (Fin 2) ⟶ Rep.free (ZMod 2) Q (Fin 1) :=
  Rep.freeLift (ZMod 2) Q (Rep.free (ZMod 2) Q (Fin 1)) fun i ↦
    if i = 0 then Finsupp.single 0 (ofG P.a + 1) else Finsupp.single 0 (ofG P.j + 1)

/-- `d₂ : R² ⟶ R²`, `(α, β) ↦ (α T + β(aj + 1), α(j + 1) + β(a + 1))`. -/
@[expose] def d2 : Rep.free (ZMod 2) Q (Fin 2) ⟶ Rep.free (ZMod 2) Q (Fin 2) :=
  Rep.freeLift (ZMod 2) Q (Rep.free (ZMod 2) Q (Fin 2)) fun i ↦
    if i = 0 then Finsupp.single 0 P.algT + Finsupp.single 1 (ofG P.j + 1)
    else Finsupp.single 0 (ofG (P.a * P.j) + 1) + Finsupp.single 1 (ofG P.a + 1)

/-- `d₃ : R ⟶ R²`, `w ↦ (w(a + 1), w(aj + 1))`. -/
@[expose] def d3 : Rep.free (ZMod 2) Q (Fin 1) ⟶ Rep.free (ZMod 2) Q (Fin 2) :=
  Rep.freeLift (ZMod 2) Q (Rep.free (ZMod 2) Q (Fin 2)) fun _ ↦
    Finsupp.single 0 (ofG P.a + 1) + Finsupp.single 1 (ofG (P.a * P.j) + 1)

/-- `d₄ : R ⟶ R`, `w ↦ w N`. -/
@[expose] def d4 : Rep.free (ZMod 2) Q (Fin 1) ⟶ Rep.free (ZMod 2) Q (Fin 1) :=
  Rep.freeLift (ZMod 2) Q (Rep.free (ZMod 2) Q (Fin 1)) fun _ ↦ Finsupp.single 0 P.algN

variable (Q) in
/-- Augmentation `ε : R ⟶ 𝔽₂`, `w ↦ algAug w`. -/
@[expose] def quatAug :
    Rep.free (ZMod 2) Q (Fin 1) ⟶ Rep.trivial (ZMod 2) Q (ZMod 2) :=
  Rep.freeLift (ZMod 2) Q (Rep.trivial (ZMod 2) Q (ZMod 2)) fun _ ↦ (1 : ZMod 2)

lemma quatAug_apply (x : (Rep.free (ZMod 2) Q (Fin 1)).V) :
    (quatAug Q).hom x = algAug (x 0) := by
  have hx : x = Finsupp.single (0 : Fin 1) (x 0) := by
    apply Finsupp.ext; intro i; fin_cases i; simp
  conv_lhs => rw [hx]
  induction (x 0) using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [Finsupp.single_add, map_add, hu, hv, map_add]
  | single g c =>
    have hsmul : Finsupp.single (0 : Fin 1) (MonoidAlgebra.single g c) =
        c • ((Rep.free (ZMod 2) Q (Fin 1)).ρ g (qBas 0)) := by
      rw [qBas, show (1 : MonoidAlgebra (ZMod 2) Q) = MonoidAlgebra.single 1 1 from rfl,
        show ((Rep.free (ZMod 2) Q (Fin 1)).ρ g) (Finsupp.single 0 (MonoidAlgebra.single 1 1)) =
          Finsupp.single 0 (MonoidAlgebra.single (g * 1) 1) from
          Representation.free_single_single g 1 0 (1 : ZMod 2),
        mul_one, Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul]
    have hcomm : (quatAug Q).hom ((Rep.free (ZMod 2) Q (Fin 1)).ρ g (qBas 0)) =
        (Rep.trivial (ZMod 2) Q (ZMod 2)).ρ g ((quatAug Q).hom (qBas 0)) :=
      LinearMap.congr_fun ((quatAug Q).hom.isIntertwining' g) (qBas 0)
    change c • (quatAug Q).hom ((Rep.free (ZMod 2) Q (Fin 1)).ρ g (qBas 0)) = _
    rw [hcomm]
    have hbas : (quatAug Q).hom (qBas 0) = (1 : ZMod 2) := by
      simp [quatAug, Rep.freeLift, Representation.freeLift, qBas, MonoidAlgebra.one_def,
        Finsupp.uncurry_single]
    rw [hbas]
    change c • (1 : ZMod 2) = algAug (MonoidAlgebra.single g c)
    have hsg : MonoidAlgebra.single g c = c • ofG g := by
      rw [ofG, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsg, map_smul, algAug_ofG, smul_eq_mul, mul_one]

lemma d1_apply (x : (Rep.free (ZMod 2) Q (Fin 2)).V) :
    P.d1.hom x 0 = x 0 * (ofG P.a + 1) + x 1 * (ofG P.j + 1) := by
  rw [d1, freeLift_apply_coord, Fin.sum_univ_two]
  simp

lemma d2_apply_0 (x : (Rep.free (ZMod 2) Q (Fin 2)).V) :
    P.d2.hom x 0 = x 0 * P.algT + x 1 * (ofG (P.a * P.j) + 1) := by
  rw [d2, freeLift_apply_coord, Fin.sum_univ_two]
  simp

lemma d2_apply_1 (x : (Rep.free (ZMod 2) Q (Fin 2)).V) :
    P.d2.hom x 1 = x 0 * (ofG P.j + 1) + x 1 * (ofG P.a + 1) := by
  rw [d2, freeLift_apply_coord, Fin.sum_univ_two]
  simp

lemma d3_apply_0 (x : (Rep.free (ZMod 2) Q (Fin 1)).V) :
    P.d3.hom x 0 = x 0 * (ofG P.a + 1) := by
  rw [d3, freeLift_apply_coord, Fin.sum_univ_one]
  simp

lemma d3_apply_1 (x : (Rep.free (ZMod 2) Q (Fin 1)).V) :
    P.d3.hom x 1 = x 0 * (ofG (P.a * P.j) + 1) := by
  rw [d3, freeLift_apply_coord, Fin.sum_univ_one]
  simp

lemma d4_apply (x : (Rep.free (ZMod 2) Q (Fin 1)).V) :
    P.d4.hom x 0 = x 0 * P.algN := by
  rw [d4, freeLift_apply_coord, Fin.sum_univ_one]
  simp

lemma d1_comp_quatAug : P.d1 ≫ quatAug Q = 0 := by
  apply Rep.free_ext; intro i
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, quatAug_apply, P.d1_apply]
  change algAug _ = 0
  fin_cases i
  · simp [← ofG_eq, ofG_one, algAug_ofG, algAug_one, CharTwo.add_self_eq_zero]
  · simp [← ofG_eq, ofG_one, algAug_ofG, algAug_one, CharTwo.add_self_eq_zero]

lemma d2_comp_d1 : P.d2 ≫ P.d1 = 0 := by
  apply Rep.free_ext; intro i
  apply Finsupp.ext; intro k; fin_cases k
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  fin_cases i
  · change P.d1.hom (P.d2.hom (qBas 0)) 0 = 0
    rw [P.d1_apply, P.d2_apply_0, P.d2_apply_1]
    simp only [qBas, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      one_mul, zero_mul, add_zero]
    rw [P.algT_mul_a_add_one]
    have hj2 : (ofG P.j + 1) * (ofG P.j + 1) = ofG (P.a ^ P.m) + 1 := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, ofG_mul, ← sq, P.hj_sq]
      have h : ∀ u v : MonoidAlgebra (ZMod 2) Q, u + v + (v + 1) = u + 1 := fun u v ↦ by
        rw [add_assoc, ← add_assoc v v, monoidAlg_add_self, zero_add]
      exact h _ _
    rw [hj2, monoidAlg_add_self]
  · change P.d1.hom (P.d2.hom (qBas 1)) 0 = 0
    rw [P.d1_apply, P.d2_apply_0, P.d2_apply_1]
    simp only [qBas, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      one_mul, zero_mul, zero_add]
    have hl : (ofG (P.a * P.j) + 1) * (ofG P.a + 1) =
        ofG P.j + ofG (P.a * P.j) + ofG P.a + 1 := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, ofG_mul, P.a_mul_j_mul_a]; abel
    have hr : (ofG P.a + 1) * (ofG P.j + 1) =
        ofG (P.a * P.j) + ofG P.a + ofG P.j + 1 := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, ofG_mul]; abel
    rw [hl, hr]
    have h0 : ∀ u v w : MonoidAlgebra (ZMod 2) Q,
        (u + v + w + 1) + (v + w + u + 1) = 0 := fun u v w ↦ by
      have : (u + v + w + 1) + (v + w + u + 1) =
          (u + u) + (v + v) + (w + w) + (1 + 1) := by abel
      rw [this, monoidAlg_add_self u, monoidAlg_add_self v, monoidAlg_add_self w,
        monoidAlg_add_self 1, add_zero, add_zero, add_zero]
    exact h0 _ _ _

lemma d3_comp_d2 : P.d3 ≫ P.d2 = 0 := by
  apply Rep.free_ext; intro i
  fin_cases i; apply Finsupp.ext; intro k; fin_cases k
  · rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    change P.d2.hom (P.d3.hom (qBas 0)) 0 = 0
    rw [P.d2_apply_0, P.d3_apply_0, P.d3_apply_1]
    simp only [qBas, Finsupp.single_eq_same, one_mul]
    rw [P.a_add_one_mul_algT]
    have haj2 : (ofG (P.a * P.j) + 1) * (ofG (P.a * P.j) + 1) = ofG (P.a ^ P.m) + 1 := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, ofG_mul, ← sq, P.aj_sq]
      have h : ∀ u v : MonoidAlgebra (ZMod 2) Q, u + v + (v + 1) = u + 1 := fun u v ↦ by
        rw [add_assoc, ← add_assoc v v, monoidAlg_add_self, zero_add]
      exact h _ _
    rw [haj2, monoidAlg_add_self]
  · rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    change P.d2.hom (P.d3.hom (qBas 0)) 1 = 0
    rw [P.d2_apply_1, P.d3_apply_0, P.d3_apply_1]
    simp only [qBas, Finsupp.single_eq_same, one_mul]
    have hl : (ofG P.a + 1) * (ofG P.j + 1) =
        ofG (P.a * P.j) + ofG P.a + ofG P.j + 1 := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, ofG_mul]; abel
    have hr : (ofG (P.a * P.j) + 1) * (ofG P.a + 1) =
        ofG P.j + ofG (P.a * P.j) + ofG P.a + 1 := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, ofG_mul, P.a_mul_j_mul_a]; abel
    rw [hl, hr]
    have h0 : ∀ u v w : MonoidAlgebra (ZMod 2) Q,
        (v + w + u + 1) + (u + v + w + 1) = 0 := fun u v w ↦ by
      have : (v + w + u + 1) + (u + v + w + 1) =
          (u + u) + (v + v) + (w + w) + (1 + 1) := by abel
      rw [this, monoidAlg_add_self u, monoidAlg_add_self v, monoidAlg_add_self w,
        monoidAlg_add_self 1, add_zero, add_zero, add_zero]
    exact h0 _ _ _

lemma d4_comp_d3 : P.d4 ≫ P.d3 = 0 := by
  apply Rep.free_ext; intro i
  fin_cases i; apply Finsupp.ext; intro k; fin_cases k
  · rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    change P.d3.hom (P.d4.hom (qBas 0)) 0 = 0
    rw [P.d3_apply_0, P.d4_apply]
    simp only [qBas, Finsupp.single_eq_same, one_mul]
    rw [mul_add, mul_one, P.algN_mul_ofG, monoidAlg_add_self]
  · rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    change P.d3.hom (P.d4.hom (qBas 0)) 1 = 0
    rw [P.d3_apply_1, P.d4_apply]
    simp only [qBas, Finsupp.single_eq_same, one_mul]
    rw [mul_add, mul_one, P.algN_mul_ofG, monoidAlg_add_self]

lemma d1_comp_d4 : P.d1 ≫ P.d4 = 0 := by
  apply Rep.free_ext; intro i
  apply Finsupp.ext; intro k; fin_cases k
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  fin_cases i
  · change P.d4.hom (P.d1.hom (qBas 0)) 0 = 0
    rw [P.d4_apply, P.d1_apply]
    simp only [qBas, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      one_mul, zero_mul, add_zero, add_mul, P.ofG_mul_algN, monoidAlg_add_self]
  · change P.d4.hom (P.d1.hom (qBas 1)) 0 = 0
    rw [P.d4_apply, P.d1_apply]
    simp only [qBas, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      one_mul, zero_mul, zero_add, add_mul, P.ofG_mul_algN, monoidAlg_add_self]

/-- Periodic differential `quatDiff n : quatObj Q (n + 1) ⟶ quatObj Q n`. -/
@[expose] def quatDiff : (n : ℕ) → quatObj Q (n + 1) ⟶ quatObj Q n
  | 0 => P.d1
  | 1 => P.d2
  | 2 => P.d3
  | 3 => P.d4
  | n + 4 => quatDiff n

lemma quatDiff_add_four (n : ℕ) : P.quatDiff (n + 4) = P.quatDiff n := by rfl

lemma quatDiff_comp (n : ℕ) : P.quatDiff (n + 1) ≫ P.quatDiff n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact P.d2_comp_d1
    | 1 => exact P.d3_comp_d2
    | 2 => exact P.d4_comp_d3
    | 3 => exact P.d1_comp_d4
    | k + 4 => exact ih k (by omega)

/-- The 4-periodic free chain complex `quatComplex : ChainComplex (Rep (ZMod 2) Q) ℕ`. -/
@[expose] def quatComplex : ChainComplex (Rep (ZMod 2) Q) ℕ :=
  ChainComplex.of (quatObj Q) P.quatDiff P.quatDiff_comp

theorem quatComplex_eq :
    P.quatComplex = ChainComplex.of (quatObj Q) P.quatDiff P.quatDiff_comp := rfl

@[simp] theorem quatComplex_d (k : ℕ) : P.quatComplex.d (k + 1) k = P.quatDiff k :=
  ChainComplex.of_d (quatObj Q) P.quatDiff k

end QuatPresentation

end QuatPresentationSec

end PaperLib.Algebra.KTheory.QuillenFiniteField
