/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Order.Monotone.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Archimedean Base-Change Character Identities, Twisted Lefschetz Isolation, and Endoscopic Transfer

Archimedean foundations for base change and endoscopic transfer on compact definite unitary groups
`U(n)` and `GL_n(ℂ) ⋊ ⟨θ⟩` (Kottwitz 1983/1986, Rogawski 1990, Kottwitz--Shelstad 1999,
Labesse 1999/2011, Clozel--Harris--Labesse 2011): **§1** dominant weights, `2ρ_n`, Weyl dimension,
and Weyl character algebra; **§2** base-change parameters (`C`- vs. `L`-algebraic parity),
Clozel--Labesse twisted character comparison, and Euler--Poincaré vs. Kottwitz signs; **§3** Schur
matrix-coefficient isolation, infinitesimal-character rigidity, and twisted Lefschetz traces;
**§4–5** Kostant--Weyl coset transfer on `U(n₁) × U(n₂) ↪ U(n₁ + n₂)`, low-rank realizations
(`U(1)`, `U(2)`, Rogawski `U(3) → U(2) × U(1)`), and five sharpness counterexamples. All proofs use
strictly standard Lean axioms.
-/

public noncomputable section

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Dominant Highest Weights, Weyl Shift `ρ_n`, and Weyl Character Algebra -/

/-- Dominant highest-weight condition `μ_0 ≥ μ_1 ≥ ... ≥ μ_{n-1}` for compact `U(n)`. -/
def IsArchDominantWeight {n : ℕ} (μ : Fin n → ℤ) : Prop := ∀ ⦃i j : Fin n⦄, i ≤ j → μ j ≤ μ i

/-- The trivial zero weight is dominant for every rank `n`. -/
theorem isArchDominantWeight_zero (n : ℕ) : IsArchDominantWeight (0 : Fin n → ℤ) :=
  fun _ _ _ => le_rfl

/-- The doubled Weyl half-sum `2ρ_n(i) = n - 1 - 2i` on `Fin n`. -/
def archWeylRhoTwice (n : ℕ) (i : Fin n) : ℤ := (n : ℤ) - 1 - 2 * (i : ℤ)

/-- Difference, reversal, and zero-sum identities for the doubled Weyl shift `2ρ_n`. -/
theorem archWeylRhoTwice_laws (n : ℕ) :
    (∀ i j : Fin n, archWeylRhoTwice n i - archWeylRhoTwice n j = 2 * ((j : ℤ) - (i : ℤ))) ∧
      (∀ i : Fin n, archWeylRhoTwice n (Fin.rev i) = -archWeylRhoTwice n i) ∧
      (∑ i : Fin n, archWeylRhoTwice n i) = 0 := by
  have hrev : ∀ i : Fin n, archWeylRhoTwice n (Fin.rev i) = -archWeylRhoTwice n i := fun i => by
    simp only [archWeylRhoTwice, Fin.val_rev]; have := i.isLt; omega
  refine ⟨fun _ _ => by simp only [archWeylRhoTwice]; ring, hrev, ?_⟩
  have h1 : (∑ i : Fin n, archWeylRhoTwice n i) = ∑ i : Fin n, archWeylRhoTwice n (Fin.rev i) := by
    simpa only [Fin.revPerm_apply] using (Equiv.sum_comp Fin.revPerm (archWeylRhoTwice n)).symm
  simp only [hrev, Finset.sum_neg_distrib] at h1; omega

/-- The shifted strict weight `λ_i = 2μ_i + (n - 1 - 2i)` attached to `μ : Fin n → ℤ`. -/
def archShiftedWeight {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) : ℤ := 2 * μ i + archWeylRhoTwice n i

/-- Pairwise differences, strict monotonicity on dominant weights, and injectivity of `μ ↦ λ_μ`. -/
theorem archShiftedWeight_laws (n : ℕ) :
    (∀ (μ : Fin n → ℤ) (i j : Fin n),
      archShiftedWeight μ i - archShiftedWeight μ j = 2 * (μ i - μ j + ((j : ℤ) - (i : ℤ)))) ∧
      (∀ {μ : Fin n → ℤ}, IsArchDominantWeight μ → StrictAnti (archShiftedWeight μ)) ∧
      Function.Injective (archShiftedWeight (n := n)) :=
  let hsub : ∀ (μ : Fin n → ℤ) (i j : Fin n), archShiftedWeight μ i - archShiftedWeight μ j =
      2 * (μ i - μ j + ((j : ℤ) - (i : ℤ))) := fun _ _ _ => by
    simp only [archShiftedWeight, archWeylRhoTwice]; ring
  ⟨hsub, fun {μ} hμ i j hij => by
    have := hμ (le_of_lt hij); have : (i : ℤ) < (j : ℤ) := Int.ofNat_lt.mpr hij
    have := hsub μ i j; omega, fun _ _ h => funext fun i => by
    have hi := congrFun h i; simp only [archShiftedWeight] at hi; omega⟩

/-- Determinant twist `μ + c · 1` corresponding to tensoring by `det^c`. -/
def archDetTwist {n : ℕ} (μ : Fin n → ℤ) (c : ℤ) (i : Fin n) : ℤ := μ i + c

/-- Contragredient highest weight `μ^∨_i = -μ_{n - 1 - i}` for compact `U(n)`. -/
def archDualWeight {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) : ℤ := -μ (Fin.rev i)

/-- The finite set of strict upper-triangular pairs `{(i, j) ∈ Fin n × Fin n | i < j}`. -/
def archStrictPairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

/-- Membership characterization for `archStrictPairs n`. -/
theorem mem_archStrictPairs {n : ℕ} {p : Fin n × Fin n} : p ∈ archStrictPairs n ↔ p.1 < p.2 := by
  simp only [archStrictPairs, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact integer Vandermonde product `∏_{i < j} (λ_i - λ_j)` for a weight tuple `λ`. -/
def archVandermondeInt {n : ℕ} (lam : Fin n → ℤ) : ℤ := ∏ p ∈ archStrictPairs n, (lam p.1 - lam p.2)

/-- Exact Weyl dimension denominator `∏_{i < j} 2(j - i)`. -/
def archWeylDenomInt (n : ℕ) : ℤ := ∏ p ∈ archStrictPairs n, (2 * ((p.2 : ℤ) - (p.1 : ℤ)))

/-- Rational Weyl dimension formula `∏_{i < j} (λ_i - λ_j) / (2(j - i))` for compact `U(n)`. -/
def archWeylDimRat {n : ℕ} (μ : Fin n → ℤ) : ℚ :=
  ∏ p ∈ archStrictPairs n, ((archShiftedWeight μ p.1 - archShiftedWeight μ p.2 : ℚ) /
    (2 * ((p.2 : ℚ) - (p.1 : ℚ))))

/-- Vandermonde ratio and unshifted product forms of the compact `U(n)` Weyl dimension. -/
theorem archWeylDimRat_forms {n : ℕ} (μ : Fin n → ℤ) :
    archWeylDimRat μ =
        (archVandermondeInt (archShiftedWeight μ) : ℚ) / (archWeylDenomInt n : ℚ) ∧
      archWeylDimRat μ = ∏ p ∈ archStrictPairs n,
        (((μ p.1 - μ p.2 : ℚ) + ((p.2 : ℚ) - (p.1 : ℚ))) / ((p.2 : ℚ) - (p.1 : ℚ))) := by
  refine ⟨by simp only [archWeylDimRat, archVandermondeInt, archWeylDenomInt, Int.cast_prod,
    Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Finset.prod_div_distrib],
    Finset.prod_congr rfl fun p hp => ?_⟩
  have hne : (p.2 : ℚ) - (p.1 : ℚ) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr (mem_archStrictPairs.mp hp)))
  have hnum := congrArg (Int.cast (R := ℚ)) ((archShiftedWeight_laws n).1 μ p.1 p.2)
  push_cast at hnum; rw [hnum]; field_simp [hne]

/-- The Weyl dimension of the trivial weight `0` equals `1`. -/
theorem archWeylDimRat_zero (n : ℕ) : archWeylDimRat (0 : Fin n → ℤ) = 1 := by
  rw [(archWeylDimRat_forms (0 : Fin n → ℤ)).1,
    show archVandermondeInt (archShiftedWeight (0 : Fin n → ℤ)) = archWeylDenomInt n from
      Finset.prod_congr rfl fun p _ => by
        simpa only [archShiftedWeight, Pi.zero_apply, mul_zero, zero_add] using
          (archWeylRhoTwice_laws n).1 p.1 p.2]
  have hpos : (0 : ℤ) < archWeylDenomInt n := Finset.prod_pos fun p hp => by
    have : (p.1 : ℤ) < (p.2 : ℤ) := Int.ofNat_lt.mpr (mem_archStrictPairs.mp hp); omega
  exact div_self (ne_of_gt (by exact_mod_cast hpos))

/-- Positivity (`≥ 1`, hence `> 0`) of the Weyl dimension for every dominant highest weight. -/
theorem archWeylDimRat_pos_of_dom {n : ℕ} {μ : Fin n → ℤ} (hμ : IsArchDominantWeight μ) :
    1 ≤ archWeylDimRat μ ∧ 0 < archWeylDimRat μ := by
  have hone : ∀ (s : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℚ),
      (∀ a ∈ s, 1 ≤ f a) → 1 ≤ ∏ a ∈ s, f a := fun s f =>
    Finset.induction_on s (fun _ => by simp) fun a s ha ih hf => by
      rw [Finset.prod_insert ha]; have := hf a (Finset.mem_insert_self a s)
      have := ih fun b hb => hf b (Finset.mem_insert_of_mem hb); nlinarith
  have h1 : 1 ≤ archWeylDimRat μ := by
    rw [(archWeylDimRat_forms μ).2]; refine hone _ _ fun p hp => ?_
    have hden : (0 : ℚ) < (p.2 : ℚ) - (p.1 : ℚ) :=
      sub_pos.mpr (Nat.cast_lt.mpr (mem_archStrictPairs.mp hp))
    have : (μ p.2 : ℚ) ≤ μ p.1 := Int.cast_le.mpr (hμ (le_of_lt (mem_archStrictPairs.mp hp)))
    rw [le_div_iff₀ hden]; linarith
  exact ⟨h1, lt_of_lt_of_le zero_lt_one h1⟩

/-- Determinant twists preserve dominance and Weyl dimension. -/
theorem archDetTwist_laws {n : ℕ} (μ : Fin n → ℤ) (c : ℤ) :
    (IsArchDominantWeight μ → IsArchDominantWeight (archDetTwist μ c)) ∧
      archWeylDimRat (archDetTwist μ c) = archWeylDimRat μ :=
  ⟨fun hμ _ _ hij => by have := hμ hij; simp only [archDetTwist]; omega,
   Finset.prod_congr rfl fun _ _ => by simp only [archShiftedWeight, archDetTwist]; push_cast; ring⟩

/-- Contragredient duality: involution, dominance, shifted-weight sign reversal, Weyl dimension. -/
theorem archDualWeight_laws {n : ℕ} (μ : Fin n → ℤ) :
    archDualWeight (archDualWeight μ) = μ ∧
      (IsArchDominantWeight μ → IsArchDominantWeight (archDualWeight μ)) ∧
      (∀ i : Fin n, archShiftedWeight (archDualWeight μ) i = -archShiftedWeight μ (Fin.rev i)) ∧
      archWeylDimRat (archDualWeight μ) = archWeylDimRat μ := by
  have hsh : ∀ i : Fin n, archShiftedWeight (archDualWeight μ) i =
      -archShiftedWeight μ (Fin.rev i) := fun _ => by
    simp only [archShiftedWeight, archDualWeight, (archWeylRhoTwice_laws n).2.1]; ring
  refine ⟨funext fun _ => by simp only [archDualWeight, Fin.rev_rev, neg_neg],
    fun hμ _ _ hij => by have := hμ (Fin.rev_le_rev.mpr hij); simp only [archDualWeight]; omega,
    hsh, Finset.prod_bij (fun p _ => (Fin.rev p.2, Fin.rev p.1))
      (fun _ hp => mem_archStrictPairs.mpr (Fin.rev_lt_rev.mpr (mem_archStrictPairs.mp hp)))
      (fun _ _ _ _ h => by simp only [Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.2 h.1)
      (fun q hq => ⟨(Fin.rev q.2, Fin.rev q.1),
        mem_archStrictPairs.mpr (Fin.rev_lt_rev.mpr (mem_archStrictPairs.mp hq)), by simp⟩)
      fun p _ => by
        simp only [hsh, Fin.val_rev]
        rw [show ((n - ((p.1 : ℕ) + 1) : ℕ) : ℚ) - ((n - ((p.2 : ℕ) + 1) : ℕ) : ℚ) = (p.2 : ℚ) - p.1
          by rw [Nat.cast_sub p.1.isLt, Nat.cast_sub p.2.isLt, Nat.cast_succ, Nat.cast_succ]; ring]
        push_cast; ring⟩

/-- The integer Weyl staircase shift `δ_n(i) = n - 1 - i` on `Fin n`. -/
def archWeylStaircase (n : ℕ) (i : Fin n) : ℤ := (Fin.rev i : ℕ)

/-- Staircase-to-`2ρ_n` identity and strict monotonicity of `μ + δ_n` on dominant weights. -/
theorem archWeylStaircase_laws (n : ℕ) :
    (∀ i : Fin n, 2 * archWeylStaircase n i = archWeylRhoTwice n i + ((n : ℤ) - 1)) ∧
      (∀ {μ : Fin n → ℤ}, IsArchDominantWeight μ →
        StrictAnti (fun i : Fin n => μ i + archWeylStaircase n i)) :=
  ⟨fun i => by simp only [archWeylStaircase, archWeylRhoTwice, Fin.val_rev]; have := i.isLt; omega,
   fun hμ _ _ hij => by
     have := hμ hij.le; have := Fin.rev_lt_rev.mpr hij; simp only [archWeylStaircase]; omega⟩

/-- Torus monomial `∏_i t_i^{e_i}` evaluated at units `t : Fin n → Rˣ`. -/
def archTorusMonomial {n : ℕ} {R : Type*} [CommRing R] (e : Fin n → ℤ) (t : Fin n → Rˣ) : R :=
  ∏ i : Fin n, ((t i ^ e i : Rˣ) : R)

private theorem units_map_val_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u : Rˣ) :
    ((Units.map f.toMonoidHom u : Sˣ) : S) = f u := rfl

private theorem units_map_ringEquiv_val {K : Type*} [Field K] (σ : K ≃+* K) (u : Kˣ) :
    ((Units.map σ.toMonoidHom u : Kˣ) : K) = σ u := rfl

/-- The Weyl alternating sum `A_e(t) = ∑_{w ∈ S_n} sgn(w) ∏_i t_i^{e(w(i))}`. -/
def archWeylAlternator {n : ℕ} {R : Type*} [CommRing R] (e : Fin n → ℤ) (t : Fin n → Rˣ) : R :=
  ∑ w : Equiv.Perm (Fin n), ((Equiv.Perm.sign w : ℤ) : R) * archTorusMonomial (e ∘ w) t

/-- Weyl skew-symmetry in exponents and torus coordinates, and constant-shift factoring. -/
theorem archWeylAlternator_laws {n : ℕ} {R : Type*} [CommRing R] (e : Fin n → ℤ) (t : Fin n → Rˣ) :
    (∀ σ : Equiv.Perm (Fin n),
      archWeylAlternator (e ∘ σ) t = ((Equiv.Perm.sign σ : ℤ) : R) * archWeylAlternator e t) ∧
      (∀ σ : Equiv.Perm (Fin n),
        archWeylAlternator e (t ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : R) * archWeylAlternator e t) ∧
      (∀ c : ℤ, archWeylAlternator (fun i => e i + c) t =
        (∏ i : Fin n, ((t i ^ c : Rˣ) : R)) * archWeylAlternator e t) :=
  ⟨fun σ => by
    unfold archWeylAlternator
    rw [← Equiv.sum_comp (Equiv.mulLeft σ)
      (fun w => ((Equiv.Perm.sign w : ℤ) : R) * archTorusMonomial (e ∘ w) t), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hsq : ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    change _ = ((Equiv.Perm.sign σ : ℤ) : R) *
      (((Equiv.Perm.sign (σ * w) : ℤ) : R) * archTorusMonomial ((e ∘ σ) ∘ w) t)
    rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, ← mul_assoc, hsq, one_mul],
   fun σ => by
    unfold archWeylAlternator; rw [Finset.mul_sum]
    simp_rw [show ∀ w : Equiv.Perm (Fin n),
        archTorusMonomial (e ∘ w) (t ∘ σ) = archTorusMonomial (e ∘ (w * σ⁻¹)) t from fun w =>
      (Finset.prod_congr rfl fun i _ => by
        have hinv : σ⁻¹ (σ i) = i := Equiv.symm_apply_apply σ i
        change (((t (σ i)) ^ e (w i) : Rˣ) : R) = ((t (σ i) ^ e (w (σ⁻¹ (σ i))) : Rˣ) : R)
        rw [hinv]).trans (Equiv.prod_comp σ fun i => ((t i ^ (e ∘ (w * σ⁻¹)) i : Rˣ) : R))]
    rw [← Equiv.sum_comp (Equiv.mulRight σ)
      (fun w => ((Equiv.Perm.sign w : ℤ) : R) * archTorusMonomial (e ∘ (w * σ⁻¹)) t)]
    refine Finset.sum_congr rfl fun w _ => ?_
    change ((Equiv.Perm.sign (w * σ) : ℤ) : R) * archTorusMonomial (e ∘ ((w * σ) * σ⁻¹)) t = _
    rw [mul_inv_cancel_right, map_mul, Units.val_mul, Int.cast_mul]; ring,
   fun c => by
    unfold archWeylAlternator; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [show archTorusMonomial ((fun i => e i + c) ∘ w) t =
        (∏ i : Fin n, ((t i ^ c : Rˣ) : R)) * archTorusMonomial (e ∘ w) t by
      simp only [archTorusMonomial, Function.comp_apply, zpow_add, Units.val_mul,
        Finset.prod_mul_distrib, mul_comm]]; ring⟩

/-- Iterated `Ioi` Weyl denominator identity `A_{δ_n}(t) = ∏_i ∏_{j > i} (t_i - t_j)`. -/
theorem archWeylAlternator_staircase_eq_Ioi {n : ℕ} {R : Type*} [CommRing R] (t : Fin n → Rˣ) :
    archWeylAlternator (archWeylStaircase n) t =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((t i : R) - (t j : R)) := by
  have hdet := Matrix.det_projVandermonde (fun _ : Fin n => (1 : R)) (fun i => (t i : R))
  simp only [one_mul] at hdet; rw [← hdet, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun _ _ => by
    rw [Units.smul_def, zsmul_eq_mul]
    exact congrArg _ <| Finset.prod_congr rfl fun _ _ => by
      simp only [Matrix.transpose_apply, Matrix.projVandermonde_apply, one_pow, one_mul,
        Function.comp_apply, archWeylStaircase, zpow_natCast, Units.val_pow_eq_pow_val]

/-- Exact Weyl denominator formula `A_{δ_n}(t) = ∏_{i < j} (t_i - t_j)` on `archStrictPairs n`. -/
theorem archWeylAlternator_staircase_eq_prod {n : ℕ} {R : Type*} [CommRing R] (t : Fin n → Rˣ) :
    archWeylAlternator (archWeylStaircase n) t =
      ∏ p ∈ archStrictPairs n, ((t p.1 : R) - (t p.2 : R)) := by
  rw [archWeylAlternator_staircase_eq_Ioi,
    ← Finset.prod_sigma (Finset.univ : Finset (Fin n)) (fun i => Finset.Ioi i)
      (fun p => ((t p.1 : R) - (t p.2 : R)))]
  exact Finset.prod_bij (fun x _ => (x.1, x.2))
    (fun _ hx => mem_archStrictPairs.mpr (by simpa using hx))
    (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2))
    (fun p hp => ⟨⟨p.1, p.2⟩, by simpa using mem_archStrictPairs.mp hp, rfl⟩) (fun _ _ => rfl)

/-- Over an integral domain, `A_{δ_n}(t) ≠ 0` iff `t` is injective (regular torus element). -/
theorem archWeylAlternator_staircase_ne_zero_iff {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (t : Fin n → Rˣ) : archWeylAlternator (archWeylStaircase n) t ≠ 0 ↔ Function.Injective t := by
  rw [archWeylAlternator_staircase_eq_prod, Finset.prod_ne_zero_iff]
  refine ⟨fun h i j hij => by_contra fun hne => ?_, fun hinj p hp hsub =>
    ne_of_lt (mem_archStrictPairs.mp hp) (hinj (Units.ext (sub_eq_zero.mp hsub)))⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h (i, j) (mem_archStrictPairs.mpr hlt) (sub_eq_zero.mpr (congrArg Units.val hij))
  · exact h (j, i) (mem_archStrictPairs.mpr hgt) (sub_eq_zero.mpr (congrArg Units.val hij.symm))

/-- Formal Weyl character `χ_μ(t) = A_{μ + δ_n}(t) / A_{δ_n}(t)` over a field `K`. -/
def archWeylChar {n : ℕ} {K : Type*} [Field K] (μ : Fin n → ℤ) (t : Fin n → Kˣ) : K :=
  archWeylAlternator (fun i => μ i + archWeylStaircase n i) t /
    archWeylAlternator (archWeylStaircase n) t

/-- Weyl invariance, trivial-character normalization, and determinant-twist scaling for `χ_μ`. -/
theorem archWeylChar_laws {n : ℕ} {K : Type*} [Field K] (μ : Fin n → ℤ) (t : Fin n → Kˣ) :
    (∀ σ : Equiv.Perm (Fin n), archWeylChar μ (t ∘ σ) = archWeylChar μ t) ∧
      (Function.Injective t → archWeylChar (0 : Fin n → ℤ) t = 1) ∧
      (∀ c : ℤ, archWeylChar (archDetTwist μ c) t =
        (∏ i : Fin n, ((t i ^ c : Kˣ) : K)) * archWeylChar μ t) := by
  unfold archWeylChar
  refine ⟨fun σ => ?_, fun ht => ?_, fun c => ?_⟩
  · rw [(archWeylAlternator_laws _ t).2.1 σ, (archWeylAlternator_laws _ t).2.1 σ]
    exact mul_div_mul_left _ _ <| by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · rw [show (fun i => (0 : Fin n → ℤ) i + archWeylStaircase n i) = archWeylStaircase n from
      funext fun _ => zero_add _]
    exact div_self ((archWeylAlternator_staircase_ne_zero_iff t).mpr ht)
  · rw [show (fun i => archDetTwist μ c i + archWeylStaircase n i) =
        fun i => (μ i + archWeylStaircase n i) + c from funext fun _ => by
          simp only [archDetTwist]; ring,
      (archWeylAlternator_laws _ t).2.2 c, mul_div_assoc]

/-- Contragredient duality satisfies `χ_{μ^∨}(t) = χ_μ(t⁻¹)` identically on torus elements. -/
theorem archWeylChar_dualWeight {n : ℕ} {K : Type*} [Field K] (μ : Fin n → ℤ) (t : Fin n → Kˣ) :
    archWeylChar (archDualWeight μ) t = archWeylChar μ (fun i => (t i)⁻¹) := by
  have hinv : ∀ e : Fin n → ℤ, archWeylAlternator e (fun i => (t i)⁻¹) =
      ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : K) *
        archWeylAlternator (fun i => -e (Fin.rev i)) t := fun e => by
    rw [show archWeylAlternator e (fun i => (t i)⁻¹) = archWeylAlternator (-e) t from
        Finset.sum_congr rfl fun _ _ => congrArg _ <| Finset.prod_congr rfl fun _ _ => by
          simp only [Function.comp_apply, Pi.neg_apply, inv_zpow, zpow_neg],
      show (-e : Fin n → ℤ) = (fun i => -e (Fin.rev i)) ∘ Fin.revPerm from funext fun _ => by
        simp only [Pi.neg_apply, Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev],
      (archWeylAlternator_laws _ t).1 Fin.revPerm]
  unfold archWeylChar; rw [hinv, hinv,
    show (fun i : Fin n => -(μ (Fin.rev i) + archWeylStaircase n (Fin.rev i))) =
        fun i => (archDualWeight μ i + archWeylStaircase n i) + (-((n : ℤ) - 1)) from
      funext fun i => by
        simp only [archDualWeight, archWeylStaircase, Fin.rev_rev, Fin.val_rev]
        have := i.isLt; omega,
    show (fun i : Fin n => -archWeylStaircase n (Fin.rev i)) =
        fun i => archWeylStaircase n i + (-((n : ℤ) - 1)) from funext fun i => by
      simp only [archWeylStaircase, Fin.rev_rev, Fin.val_rev]; have := i.isLt; omega,
    (archWeylAlternator_laws _ t).2.2, (archWeylAlternator_laws _ t).2.2,
    mul_div_mul_left _ _ (by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;> simp [h]),
    mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _)]

/-- Field homomorphisms commute with the Weyl character. -/
theorem map_archWeylChar {n : ℕ} {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (μ : Fin n → ℤ) (t : Fin n → Kˣ) :
    f (archWeylChar μ t) = archWeylChar μ (fun i => Units.map f.toMonoidHom (t i)) := by
  have hm : ∀ e : Fin n → ℤ,
      f (archWeylAlternator e t) = archWeylAlternator e (fun i => Units.map f.toMonoidHom (t i)) :=
    fun _ => by
      simp only [archWeylAlternator, map_sum, map_mul, map_intCast, archTorusMonomial, map_prod]
      exact Finset.sum_congr rfl fun _ _ => congrArg _ <| Finset.prod_congr rfl fun i _ => by
        rw [← units_map_val_eq f (t i ^ _), map_zpow]
  simp only [archWeylChar, map_div₀, hm]

/-! ### 2. Archimedean Base-Change Parameters and Twisted Character Comparison -/

/-- Doubled archimedean Harish-Chandra / Weil-group parameter `(2p, 2q)` for `GL_n(ℂ)`. -/
@[ext]
structure ArchHCWeightPair (n : ℕ) where
  /-- Doubled holomorphic exponent tuple `2p`. -/
  holo : Fin n → ℤ
  /-- Doubled antiholomorphic exponent tuple `2q`. -/
  anti : Fin n → ℤ

/-- Pointwise conjugate-self-duality `2q = -2p`. -/
def ArchHCWeightPair.IsConjSelfDual {n : ℕ} (P : ArchHCWeightPair n) : Prop :=
  ∀ i : Fin n, P.anti i = -P.holo i

/-- Regular algebraic condition: `2p` strictly decreasing, `2q` injective, `2p_i - 2q_i` even. -/
def ArchHCWeightPair.IsRegularAlgebraic {n : ℕ} (P : ArchHCWeightPair n) : Prop :=
  StrictAnti P.holo ∧ Function.Injective P.anti ∧ ∀ i : Fin n, Even (P.holo i - P.anti i)

/-- `L`-algebraicity condition: both `2p_i` and `2q_i` are even (`p_i, q_i ∈ ℤ`). -/
def ArchHCWeightPair.IsLAlgebraic {n : ℕ} (P : ArchHCWeightPair n) : Prop :=
  ∀ i : Fin n, Even (P.holo i) ∧ Even (P.anti i)

/-- `C`-algebraicity (cohomological) condition for `GL_n(ℂ)`: `2p_i - (n - 1)` and
`2q_i - (n - 1)` are even (`p_i, q_i ∈ ℤ + (n - 1)/2`). -/
def ArchHCWeightPair.IsCAlgebraic {n : ℕ} (P : ArchHCWeightPair n) : Prop :=
  ∀ i : Fin n, Even (P.holo i - ((n : ℤ) - 1)) ∧ Even (P.anti i - ((n : ℤ) - 1))

/-- Conjugate-contragredient involution `θ(2p, 2q) = (-2q, -2p)` on doubled `W_ℂ` parameters. -/
def ArchHCWeightPair.thetaDual {n : ℕ} (P : ArchHCWeightPair n) : ArchHCWeightPair n where
  holo := fun i => -P.anti i
  anti := fun i => -P.holo i

/-- A parameter is fixed by `θ` if and only if it is conjugate-self-dual. -/
theorem ArchHCWeightPair.thetaDual_eq_self_iff {n : ℕ} (P : ArchHCWeightPair n) :
    P.thetaDual = P ↔ P.IsConjSelfDual :=
  ⟨fun h i => (congrFun (congrArg ArchHCWeightPair.anti h) i).symm, fun h => by
    ext i <;> simp only [ArchHCWeightPair.thetaDual, h i, neg_neg]⟩

/-- Standard (untwisted, `C`-algebraic) archimedean base-change parity shift `a_std = 0`. -/
def archStdBaseChangeParity : ℤ := 0

/-- Unstable (`χ`-twisted) archimedean base-change parity shift `a_unst = 1`. -/
def archUnstableBaseChangeParity : ℤ := 1

/-- Parity shift `a_L(n) ∈ {0, 1}` selecting the `L`-algebraic lift (`0` for odd `n`, `1` for
even `n`). -/
def archLAlgBaseChangeParity (n : ℕ) : ℤ := if Even n then 1 else 0

/-- Parity laws for `L`-algebraic (`a_L(n)`), standard (`0`), and unstable (`1`) shifts. -/
theorem archBaseChangeParity_laws (n : ℕ) :
    Even (((n : ℤ) - 1) + archLAlgBaseChangeParity n) ∧
      (Even (((n : ℤ) - 1) + archStdBaseChangeParity) ↔ Odd n) ∧
      (Even (((n : ℤ) - 1) + archUnstableBaseChangeParity) ↔ Even n) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    refine ⟨⟨k, by simp only [archLAlgBaseChangeParity, hev, ↓reduceIte]; omega⟩,
      ⟨fun ⟨m, hm⟩ => by simp only [archStdBaseChangeParity] at hm; omega, fun ⟨m, hm⟩ => by omega⟩,
      ⟨fun _ => hev, fun _ => ⟨k, by simp only [archUnstableBaseChangeParity]; omega⟩⟩⟩
  · have hne : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    refine ⟨⟨k, by simp only [archLAlgBaseChangeParity, hne, ↓reduceIte]; omega⟩,
      ⟨fun _ => ⟨k, rfl⟩, fun _ => ⟨k, by simp only [archStdBaseChangeParity]; omega⟩⟩,
      ⟨fun ⟨m, hm⟩ => by simp only [archUnstableBaseChangeParity] at hm; omega,
        fun ⟨m, hm⟩ => by omega⟩⟩

/-- Archimedean base-change lift of `μ` with parity shift `a`: `(λ_μ + a, -(λ_μ + a))`. -/
def archBaseChangeParam {n : ℕ} (μ : Fin n → ℤ) (a : ℤ) : ArchHCWeightPair n where
  holo := fun i => archShiftedWeight μ i + a
  anti := fun i => -(archShiftedWeight μ i + a)

/-- Conjugate-self-duality, regular algebraicity, `C`-algebraicity of standard (`a = 0`) base
change, `L`-algebraicity of `a_L(n)`, and rank-parity criteria for standard/unstable lifts. -/
theorem archBaseChangeParam_laws {n : ℕ} (μ : Fin n → ℤ) :
    (∀ a : ℤ, (archBaseChangeParam μ a).IsConjSelfDual) ∧
      (IsArchDominantWeight μ → ∀ a : ℤ, (archBaseChangeParam μ a).IsRegularAlgebraic) ∧
      (archBaseChangeParam μ archStdBaseChangeParity).IsCAlgebraic ∧
      (archBaseChangeParam μ (archLAlgBaseChangeParity n)).IsLAlgebraic ∧
      (0 < n → ((archBaseChangeParam μ archStdBaseChangeParity).IsLAlgebraic ↔ Odd n)) ∧
      (0 < n → ((archBaseChangeParam μ archUnstableBaseChangeParity).IsLAlgebraic ↔ Even n)) ∧
      (0 < n → ¬(archBaseChangeParam μ archUnstableBaseChangeParity).IsCAlgebraic) := by
  have hev_iff : ∀ (a : ℤ) (i : Fin n),
      Even ((archBaseChangeParam μ a).holo i) ↔ Even (((n : ℤ) - 1) + a) := fun a i => by
    rw [show (archBaseChangeParam μ a).holo i = (((n : ℤ) - 1) + a) + 2 * (μ i - (i : ℤ)) by
      simp only [archBaseChangeParam, archShiftedWeight, archWeylRhoTwice]; ring]
    exact ⟨fun ⟨k, _⟩ => ⟨k - (μ i - (i : ℤ)), by omega⟩,
      fun ⟨k, _⟩ => ⟨k + (μ i - (i : ℤ)), by omega⟩⟩
  have hlalg : ∀ a : ℤ, Even (((n : ℤ) - 1) + a) → (archBaseChangeParam μ a).IsLAlgebraic :=
    fun a h i => ⟨(hev_iff a i).mpr h, by
      simpa only [archBaseChangeParam] using ((hev_iff a i).mpr h).neg⟩
  have hcalg : ∀ (a : ℤ) (i : Fin n),
      (archBaseChangeParam μ a).holo i - ((n : ℤ) - 1) = 2 * (μ i - (i : ℤ)) + a ∧
        (archBaseChangeParam μ a).anti i - ((n : ℤ) - 1) =
          2 * ((i : ℤ) - μ i - ((n : ℤ) - 1)) - a := fun _ _ => by
    simp only [archBaseChangeParam, archShiftedWeight, archWeylRhoTwice]; constructor <;> ring
  refine ⟨fun _ _ => rfl, fun hμ a =>
    have hanti : StrictAnti (archBaseChangeParam μ a).holo := fun _ _ hij => by
      have := (archShiftedWeight_laws n).2.1 hμ hij; simp only [archBaseChangeParam]; omega
    ⟨hanti, fun _ _ h => hanti.injective (neg_inj.mp h),
      fun i => ⟨archShiftedWeight μ i + a, by simp only [archBaseChangeParam]; ring⟩⟩,
    fun i => ⟨⟨μ i - i, by have := (hcalg 0 i).1; simp only [archStdBaseChangeParity]; omega⟩,
      ⟨(i : ℤ) - μ i - ((n : ℤ) - 1), by
        have := (hcalg 0 i).2; simp only [archStdBaseChangeParity]; omega⟩⟩,
    hlalg _ (archBaseChangeParity_laws n).1,
    fun hn => ⟨fun h => (archBaseChangeParity_laws n).2.1.mp ((hev_iff _ ⟨0, hn⟩).mp (h ⟨0, hn⟩).1),
      fun ho => hlalg _ ((archBaseChangeParity_laws n).2.1.mpr ho)⟩,
    fun hn => ⟨fun h => (archBaseChangeParity_laws n).2.2.mp ((hev_iff _ ⟨0, hn⟩).mp (h ⟨0, hn⟩).1),
      fun he => hlalg _ ((archBaseChangeParity_laws n).2.2.mpr he)⟩,
    fun hn hc => by
      rcases (hc ⟨0, hn⟩).1 with ⟨k, hk⟩
      have := (hcalg 1 ⟨0, hn⟩).1; simp only [archUnstableBaseChangeParity] at hk; omega⟩

/-- Shifted integral `C`-algebraic exponent `(λ_μ(i) + (n - 1)) / 2 = μ_i + δ_n(i)` of the
standard (`a = 0`) base-change lift; the uniform shift `-(n - 1)/2` cancels between numerator and
denominator in `archTwistedGLChar`. -/
def archStdBaseChangeExp {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) : ℤ :=
  ((archBaseChangeParam μ archStdBaseChangeParity).holo i + ((n : ℤ) - 1)) / 2

/-- Diagonal twisted norm `N_σ(δ)_i = δ_i · σ(δ_i)⁻¹` on torus units of a field `K`. -/
def archTorusNorm {n : ℕ} {K : Type*} [Field K] (σ : K ≃+* K) (δ : Fin n → Kˣ) (i : Fin n) : Kˣ :=
  δ i * (Units.map σ.toMonoidHom (δ i))⁻¹

/-- Diagonal `θ`-automorphism `θ_σ(δ)_i = σ(δ_i)⁻¹` on torus units. -/
def archTorusTheta {n : ℕ} {K : Type*} [Field K] (σ : K ≃+* K) (δ : Fin n → Kˣ) (i : Fin n) : Kˣ :=
  (Units.map σ.toMonoidHom (δ i))⁻¹

/-- Involution, unitary fixed-point, and `θ`-conjugacy invariance laws for `N_σ` and `θ_σ`. -/
theorem archTorusNorm_theta_laws {n : ℕ} {K : Type*} [Field K]
    {σ : K ≃+* K} (hσ : Function.Involutive σ) (δ : Fin n → Kˣ) :
    archTorusTheta σ (archTorusTheta σ δ) = δ ∧
      archTorusTheta σ (archTorusNorm σ δ) = archTorusNorm σ δ ∧
      (∀ h : Fin n → Kˣ,
        archTorusNorm σ (fun i => h i * δ i * (archTorusTheta σ h i)⁻¹) = archTorusNorm σ δ) :=
  ⟨by ext i; simp only [archTorusTheta, Units.val_inv_eq_inv_val, units_map_ringEquiv_val,
        map_inv₀, hσ _, inv_inv],
   by ext i; simp only [archTorusTheta, archTorusNorm, Units.val_inv_eq_inv_val, Units.val_mul,
        units_map_ringEquiv_val, map_mul, map_inv₀, hσ _, mul_inv_rev, inv_inv, mul_comm],
   fun h => by
     ext i; simp only [archTorusNorm, archTorusTheta, inv_inv, Units.val_mul,
       Units.val_inv_eq_inv_val, units_map_ringEquiv_val, map_mul, hσ _]
     have hh : (h i : K) ≠ 0 := Units.ne_zero (h i)
     have hσh : σ (h i : K) ≠ 0 := fun hz => hh (by simpa [hσ _] using congrArg σ hz)
     field_simp [hh, hσh]⟩

/-- Unitary `θ`-invariance: for `θ_σ(γ) = γ`, `σ(χ_μ(γ)) = χ_{μ^∨}(γ) = χ_μ(γ⁻¹)`. -/
theorem map_archWeylChar_unitary {n : ℕ} {K : Type*} [Field K]
    (σ : K ≃+* K) (μ : Fin n → ℤ) {γ : Fin n → Kˣ} (hγ : archTorusTheta σ γ = γ) :
    σ (archWeylChar μ γ) = archWeylChar (archDualWeight μ) γ := by
  change (σ : K →+* K) (archWeylChar μ γ) = _
  rw [map_archWeylChar (σ : K →+* K) μ γ, archWeylChar_dualWeight]; congr 1; ext i
  have hval : ((Units.map σ.toMonoidHom (γ i) : Kˣ) : K) = ((γ i)⁻¹ : Kˣ) := by
    simpa only [archTorusTheta, inv_inv] using congrArg Units.val (congrArg Inv.inv (congrFun hγ i))
  exact hval

/-- Twisted `GL_n(K)` alternating sum evaluated on `∏_i δ_i^{e(w(i))} σ(δ_i)^{-e(w(i))}`. -/
def archTwistedGLAlternator {n : ℕ} {K : Type*} [Field K]
    (σ : K ≃+* K) (e : Fin n → ℤ) (δ : Fin n → Kˣ) : K :=
  ∑ w : Equiv.Perm (Fin n), ((Equiv.Perm.sign w : ℤ) : K) * ∏ i : Fin n,
    (((δ i ^ e (w i) : Kˣ) : K) * (((Units.map σ.toMonoidHom (δ i))⁻¹ ^ e (w i) : Kˣ) : K))

/-- Algebraic `θ`-twisted `GL_n(K)` character of the standard base-change lift `BC(V_μ)` at `δ`. -/
def archTwistedGLChar {n : ℕ} {K : Type*} [Field K]
    (σ : K ≃+* K) (μ : Fin n → ℤ) (δ : Fin n → Kˣ) : K :=
  archTwistedGLAlternator σ (archStdBaseChangeExp μ) δ /
    archTwistedGLAlternator σ (archStdBaseChangeExp 0) δ

/-- Algebraic Clozel--Labesse twisted character identity: `χ^{tw}_{BC(V_μ)}(δ) = χ_μ(N_σ(δ))`. -/
theorem archTwistedGLChar_eq_weylChar_norm {n : ℕ} {K : Type*} [Field K]
    (σ : K ≃+* K) (μ : Fin n → ℤ) (δ : Fin n → Kˣ) :
    archTwistedGLChar σ μ δ = archWeylChar μ (archTorusNorm σ δ) := by
  have halt : ∀ e : Fin n → ℤ,
      archTwistedGLAlternator σ e δ = archWeylAlternator e (archTorusNorm σ δ) := fun _ =>
    Finset.sum_congr rfl fun _ _ => congrArg _ <| Finset.prod_congr rfl fun _ _ => by
      simp only [archTorusNorm, mul_zpow, Units.val_mul, Function.comp_apply]
  have hexp : ∀ (ν : Fin n → ℤ) (i : Fin n),
      archStdBaseChangeExp ν i = ν i + archWeylStaircase n i := fun ν i => by
    have := (archWeylStaircase_laws n).1 i
    unfold archStdBaseChangeExp
    simp only [archBaseChangeParam, archStdBaseChangeParity, archShiftedWeight]; omega
  unfold archTwistedGLChar archWeylChar
  rw [halt, halt, show archStdBaseChangeExp μ = _ from funext (hexp μ),
    show archStdBaseChangeExp (0 : Fin n → ℤ) = archWeylStaircase n from
      funext fun i => by simpa only [Pi.zero_apply, zero_add] using hexp 0 i]

/-- `θ`-conjugacy invariance, Weyl invariance, and `σ`-duality of `archTwistedGLChar`. -/
theorem archTwistedGLChar_symmetries {n : ℕ} {K : Type*} [Field K]
    {σ : K ≃+* K} (hσ : Function.Involutive σ) (μ : Fin n → ℤ) (δ : Fin n → Kˣ) :
    (∀ h : Fin n → Kˣ, archTwistedGLChar σ μ (fun i => h i * δ i * (archTorusTheta σ h i)⁻¹) =
        archTwistedGLChar σ μ δ) ∧
      (∀ w : Equiv.Perm (Fin n), archTwistedGLChar σ μ (δ ∘ w) = archTwistedGLChar σ μ δ) ∧
      σ (archTwistedGLChar σ μ δ) = archTwistedGLChar σ (archDualWeight μ) δ := by
  simp_rw [archTwistedGLChar_eq_weylChar_norm]
  exact ⟨fun h => by rw [(archTorusNorm_theta_laws hσ δ).2.2 h],
    fun w => (archWeylChar_laws μ (archTorusNorm σ δ)).1 w,
    map_archWeylChar_unitary σ μ (archTorusNorm_theta_laws hσ δ).2.1⟩

/-- Unstable (`a = 1`) twisted `GL_n(K)` character twisted by a splitting character
`η : Kˣ →* Kˣ`. -/
def archUnstableTwistedGLChar {n : ℕ} {K : Type*} [Field K]
    (σ : K ≃+* K) (η : Kˣ →* Kˣ) (μ : Fin n → ℤ) (δ : Fin n → Kˣ) : K :=
  (∏ i : Fin n, (η (δ i) : K)) * archTwistedGLChar σ μ δ

/-- Applying the unstable twist `η` a second time (and squaring `archUnstableTwistedGLChar`)
produces the determinant norm twist `det(N_σ(δ))`. -/
theorem archUnstableTwistedGLChar_sq_factor {n : ℕ} {K : Type*} [Field K]
    (σ : K ≃+* K) (η : Kˣ →* Kˣ) (hη : ∀ z : Kˣ, η z ^ 2 = z * (Units.map σ.toMonoidHom z)⁻¹)
    (μ : Fin n → ℤ) (δ : Fin n → Kˣ) :
    (∏ i : Fin n, (η (δ i) : K)) * archUnstableTwistedGLChar σ η μ δ =
        archTwistedGLChar σ (archDetTwist μ 1) δ ∧
      archUnstableTwistedGLChar σ η μ δ ^ 2 =
        archTwistedGLChar σ (archDetTwist μ 1) δ * archTwistedGLChar σ μ δ := by
  have hdet : (∏ i : Fin n, (η (δ i) : K)) ^ 2 * archTwistedGLChar σ μ δ =
      archTwistedGLChar σ (archDetTwist μ 1) δ := by
    rw [archTwistedGLChar_eq_weylChar_norm, archTwistedGLChar_eq_weylChar_norm,
      (archWeylChar_laws μ _).2.2 1]; congr 1; rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by
      simpa only [archTorusNorm, zpow_one, Units.val_pow_eq_pow_val] using
        congrArg Units.val (hη (δ i))
  refine ⟨by rw [archUnstableTwistedGLChar, ← mul_assoc, ← sq, hdet], ?_⟩
  rw [archUnstableTwistedGLChar, mul_pow, sq (archTwistedGLChar σ μ δ), ← mul_assoc, hdet]

/-- Middle-degree Euler--Poincaré / Harish-Chandra / Vogan--Zuckerman sign
`(-1)^{q(U(p, q))} = (-1)^{pq}` (`+1` for compact `U(n, 0)`). -/
def archEulerPoincareSign (p q : ℕ) : ℤ := (-1 : ℤ) ^ (p * q)

/-- Compact Euler--Poincaré sign (`+1`) and sign involution (`(±1)^2 = 1`). -/
theorem archEulerPoincareSign_laws (p q : ℕ) :
    archEulerPoincareSign p 0 = 1 ∧ archEulerPoincareSign p q * archEulerPoincareSign p q = 1 :=
  ⟨by simp only [archEulerPoincareSign, mul_zero, pow_zero],
   by rw [archEulerPoincareSign, ← pow_add, ← two_mul, pow_mul]; norm_num⟩

/-- True Kottwitz archimedean sign `e(U(p, q)) = (-1)^{q(G*) - q(G)}` for `U(p, q)`, where
`G* = U(⌈(p+q)/2⌉, ⌊(p+q)/2⌋)` is the quasi-split inner form and `q(U(p, q)) = pq`. -/
def archKottwitzSign (p q : ℕ) : ℤ :=
  (-1 : ℤ) ^ (((p + q) / 2) * ((p + q + 1) / 2) + p * q)

/-- Kottwitz normalization: every quasi-split unitary group `U(⌈n/2⌉, ⌊n/2⌋)` has sign `+1`. -/
theorem archKottwitzSign_quasiSplit (n : ℕ) :
    archKottwitzSign ((n + 1) / 2) (n / 2) = 1 ∧ archKottwitzSign (n / 2) ((n + 1) / 2) = 1 :=
  let hsum : (n + 1) / 2 + n / 2 = n := by omega
  let hmul : ∀ m : ℕ, (-1 : ℤ) ^ (m + m) = 1 := fun _ => by rw [← two_mul, pow_mul]; norm_num
  ⟨by simp only [archKottwitzSign, hsum, mul_comm ((n + 1) / 2) (n / 2)]; exact hmul _,
   by simp only [archKottwitzSign, add_comm (n / 2) ((n + 1) / 2), hsum]; exact hmul _⟩

/-- Low-rank Kottwitz signs (`+1` on `U(1), U(1,1), U(2,1), U(3)`; `-1` on compact `U(2)`). -/
theorem archKottwitzSign_lowRank :
    archKottwitzSign 1 0 = 1 ∧ archKottwitzSign 1 1 = 1 ∧ archKottwitzSign 2 0 = -1 ∧
      archKottwitzSign 2 1 = 1 ∧ archKottwitzSign 3 0 = 1 := by
  simp only [archKottwitzSign]; norm_num

/-- Relation between `archKottwitzSign` and `archEulerPoincareSign`: they agree when
`(p + q) % 4 ≠ 2`, are opposite when `(p + q) % 4 = 2`, and `archKottwitzSign p q` is `±1`. -/
theorem archKottwitzSign_eq_eulerPoincareSign (p q : ℕ) :
    archKottwitzSign p q =
        (-1 : ℤ) ^ (((p + q) / 2) * ((p + q + 1) / 2)) * archEulerPoincareSign p q ∧
      ((p + q) % 4 ≠ 2 → archKottwitzSign p q = archEulerPoincareSign p q) ∧
      ((p + q) % 4 = 2 → archKottwitzSign p q = -archEulerPoincareSign p q) ∧
      archKottwitzSign p q * archKottwitzSign p q = 1 := by
  have hfac : archKottwitzSign p q =
      (-1 : ℤ) ^ (((p + q) / 2) * ((p + q + 1) / 2)) * archEulerPoincareSign p q := by
    rw [archKottwitzSign, archEulerPoincareSign, pow_add]
  have hev : ∀ t : ℕ, (-1 : ℤ) ^ (2 * t) = 1 := fun _ => by rw [pow_mul]; norm_num
  set k := (p + q) / 4
  refine ⟨hfac, fun h => by
      rw [hfac]; rcases (by omega : (p + q) % 4 = 0 ∨ (p + q) % 4 = 1 ∨ (p + q) % 4 = 3) with
        hr | hr | hr
      · rw [show (p + q) / 2 = 2 * k by omega, show (p + q + 1) / 2 = 2 * k by omega,
          show 2 * k * (2 * k) = 2 * (2 * k * k) by ring, hev, one_mul]
      · rw [show (p + q) / 2 = 2 * k by omega, show (p + q + 1) / 2 = 2 * k + 1 by omega,
          show 2 * k * (2 * k + 1) = 2 * (k * (2 * k + 1)) by ring, hev, one_mul]
      · rw [show (p + q) / 2 = 2 * k + 1 by omega, show (p + q + 1) / 2 = 2 * k + 2 by omega,
          show (2 * k + 1) * (2 * k + 2) = 2 * ((2 * k + 1) * (k + 1)) by ring, hev, one_mul],
    fun h => by
      rw [hfac, show (p + q) / 2 = 2 * k + 1 by omega, show (p + q + 1) / 2 = 2 * k + 1 by omega,
        show (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 by ring, pow_succ, hev]
      ring,
    by rw [archKottwitzSign, ← pow_add, ← two_mul, hev]⟩

/-! ### 3. Schur Orthogonality Matrix-Coefficient Isolation and Twisted Lefschetz Functions -/

/-- Formal Weyl alternating element `A_e = ∑_{w ∈ S_n} sgn(w) · [e ∘ w]` in `K[Fin n → ℤ]`. -/
def archFormalAlternator {n : ℕ} (K : Type*) [CommRing K] (e : Fin n → ℤ) :
    AddMonoidAlgebra K (Fin n → ℤ) :=
  ∑ w : Equiv.Perm (Fin n), AddMonoidAlgebra.single (e ∘ w) ((Equiv.Perm.sign w : ℤ) : K)

/-- Conjugation involution `bar([e]) = [-e]` on the formal Laurent character algebra. -/
def archFormalConj {n : ℕ} {K : Type*} [CommRing K]
    (F : AddMonoidAlgebra K (Fin n → ℤ)) : AddMonoidAlgebra K (Fin n → ℤ) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain (fun e : Fin n → ℤ => -e) F.coeff)

private def archFormalConjLM {n : ℕ} (K : Type*) [CommRing K] :
    AddMonoidAlgebra K (Fin n → ℤ) →ₗ[K] AddMonoidAlgebra K (Fin n → ℤ) where
  toFun := archFormalConj
  map_add' _ _ := AddMonoidAlgebra.ext Finsupp.mapDomain_add
  map_smul' c F := AddMonoidAlgebra.ext (Finsupp.mapDomain_smul c F.coeff)

private theorem finsupp_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (g : α → β →₀ M) (b : β) : (∑ a ∈ s, g a) b = ∑ a ∈ s, g a b := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih => by
    simp only [Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- Weyl integration inner product `(n!)⁻¹ · CT(F · bar(G))` on formal numerators. -/
def archFormalInner {n : ℕ} {K : Type*} [Field K] (F G : AddMonoidAlgebra K (Fin n → ℤ)) : K :=
  ((Nat.factorial n : K)⁻¹) * (F * archFormalConj G).coeff 0

/-- The only strictly monotone permutation of `Fin n` is the identity. -/
theorem perm_eq_one_of_strictMono {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : StrictMono σ) : σ = 1 := by
  ext i; change (σ i : ℕ) = (i : ℕ)
  have hle : ∀ k : Fin n, (k : ℕ) ≤ (σ k : ℕ) := match n with
    | 0 => fun k => Fin.elim0 k
    | _ + 1 => fun k => Fin.induction (Nat.zero_le _) (fun k ih => by
        have : (σ k.castSucc : ℕ) < (σ k.succ : ℕ) := hσ Fin.castSucc_lt_succ
        simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢; omega) k
  have hsum := Equiv.sum_comp σ fun k : Fin n => (k : ℕ)
  by_contra hne
  have := Finset.sum_lt_sum (fun k _ => hle k)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) (Ne.symm hne)⟩; omega

/-- Constant-term orthogonality of formal Weyl alternators: `CT(A_α · bar(A_β)) = n! · δ_{α,β}`. -/
theorem constTerm_archFormalAlternator_mul_conj {n : ℕ} {K : Type*} [CommRing K]
    {α β : Fin n → ℤ} (hα : StrictAnti α) (hβ : StrictAnti β) :
    (archFormalAlternator K α * archFormalConj (archFormalAlternator K β)).coeff 0 =
      if α = β then (Nat.factorial n : K) else 0 := by
  have hmatch : ∀ w v : Equiv.Perm (Fin n), α ∘ w + -(β ∘ v) = 0 → w = v ∧ α = β := fun w v hz => by
    have heq : α ∘ (w * v⁻¹ : Equiv.Perm (Fin n)) = β := funext fun i => by
      have hi := congrFun hz (v⁻¹ i); have hvv : v (v⁻¹ i) = i := Equiv.apply_symm_apply v i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Function.comp_apply,
        Equiv.Perm.mul_apply, hvv] at hi ⊢; omega
    have h1 : w * v⁻¹ = 1 := perm_eq_one_of_strictMono fun _ _ hij => by
      have hlt := hβ hij; rw [← heq] at hlt; exact hα.lt_iff_gt.mp hlt
    exact ⟨mul_inv_eq_one.mp h1, by simpa only [h1, Equiv.Perm.coe_one, Function.comp_id] using heq⟩
  rw [show archFormalConj (archFormalAlternator K β) = ∑ v : Equiv.Perm (Fin n),
        AddMonoidAlgebra.single (-(β ∘ v)) ((Equiv.Perm.sign v : ℤ) : K) by
      change archFormalConjLM K (archFormalAlternator K β) = _; rw [archFormalAlternator, map_sum]
      exact Finset.sum_congr rfl fun _ _ => AddMonoidAlgebra.ext Finsupp.mapDomain_single,
    archFormalAlternator, Finset.sum_mul]
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
  rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  simp_rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases hαβ : α = β
  · subst hαβ; simp only [↓reduceIte]
    simp only [show ∀ w : Equiv.Perm (Fin n), (∑ v : Equiv.Perm (Fin n), if α ∘ w + -(α ∘ v) = 0
        then ((Equiv.Perm.sign w : ℤ) : K) * ((Equiv.Perm.sign v : ℤ) : K) else 0) = 1 from
      fun w => (Finset.sum_eq_single w
        (fun v _ hvw => ite_eq_right_iff.mpr fun hz => absurd (hmatch w v hz).1.symm hvw)
        (fun hw => absurd (Finset.mem_univ w) hw)).trans <| by
          simp only [add_neg_cancel, ↓reduceIte, ← Int.cast_mul, ← Units.val_mul,
            Int.units_mul_self, Units.val_one, Int.cast_one], Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [hαβ, ↓reduceIte]
    exact Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun v _ =>
      ite_eq_right_iff.mpr fun hz => absurd (hmatch w v hz).2 hαβ

/-- Unconditional Weyl--Schur character orthogonality for compact `U(n)` in characteristic `0`:
`⟨A_{μ + δ}, A_{ν + δ}⟩ = δ_{μ, ν}` for all dominant weights `μ, ν`. -/
theorem archFormalInner_alternator {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {μ ν : Fin n → ℤ} (hμ : IsArchDominantWeight μ) (hν : IsArchDominantWeight ν) :
    archFormalInner (archFormalAlternator K (fun i => μ i + archWeylStaircase n i))
      (archFormalAlternator K (fun i => ν i + archWeylStaircase n i)) = if μ = ν then 1 else 0 := by
  unfold archFormalInner
  rw [constTerm_archFormalAlternator_mul_conj
    ((archWeylStaircase_laws n).2 hμ) ((archWeylStaircase_laws n).2 hν)]
  have hfac : (Nat.factorial n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hiff : (fun i => μ i + archWeylStaircase n i) = (fun i => ν i + archWeylStaircase n i) ↔
      μ = ν := ⟨fun h => funext fun i => by have := congrFun h i; omega, fun h => by rw [h]⟩
  by_cases hμν : μ = ν
  · subst hμν; simp only [↓reduceIte, inv_mul_cancel₀ hfac]
  · simp only [mt hiff.mp hμν, hμν, ↓reduceIte, mul_zero]

/-- Normalized compact `U(n)` matrix-coefficient test function `f_μ`, represented by `A_{μ+δ_n}`. -/
def archMatrixCoeffTest {n : ℕ} (K : Type*) [CommRing K] (μ : Fin n → ℤ) :
    AddMonoidAlgebra K (Fin n → ℤ) := archFormalAlternator K (fun i => μ i + archWeylStaircase n i)

/-- Spectral trace `tr(V_ν(f))` of a compact `U(n)` test element `F = f · Δ` on `V_ν`. -/
def archCompactSpectralTrace {n : ℕ} {K : Type*} [Field K]
    (F : AddMonoidAlgebra K (Fin n → ℤ)) (ν : Fin n → ℤ) : K :=
  archFormalInner (archFormalAlternator K (fun i => ν i + archWeylStaircase n i)) F

/-- Exact matrix-coefficient spectral isolation: `tr(V_ν(f_μ)) = δ_{ν, μ}`. -/
theorem archCompactSpectralTrace_matrixCoeffTest {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {μ ν : Fin n → ℤ} (hμ : IsArchDominantWeight μ) (hν : IsArchDominantWeight ν) :
    archCompactSpectralTrace (archMatrixCoeffTest K μ) ν = if ν = μ then 1 else 0 :=
  archFormalInner_alternator hν hμ

/-- Spectral inversion for finite linear combinations of compact matrix-coefficient functions. -/
theorem archCompactSpectralTrace_sum_matrixCoeffTest {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (S : Finset (Fin n → ℤ)) (hS : ∀ μ ∈ S, IsArchDominantWeight μ)
    (c : (Fin n → ℤ) → K) {ν : Fin n → ℤ} (hν : IsArchDominantWeight ν) :
    archCompactSpectralTrace (∑ μ ∈ S, c μ • archMatrixCoeffTest K μ) ν =
      if ν ∈ S then c ν else 0 := by
  have hsum : archCompactSpectralTrace (∑ μ ∈ S, c μ • archMatrixCoeffTest K μ) ν =
      ∑ μ ∈ S, c μ * archCompactSpectralTrace (archMatrixCoeffTest K μ) ν := by
    unfold archCompactSpectralTrace archFormalInner
    change ((Nat.factorial n : K)⁻¹) *
        (_ * archFormalConjLM K (∑ μ ∈ S, c μ • archMatrixCoeffTest K μ)).coeff 0 = _
    rw [map_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, Algebra.mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      smul_eq_mul]
    change ((Nat.factorial n : K)⁻¹) * (c μ * (_ * archFormalConj _).coeff 0) = _; ring
  rw [hsum, Finset.sum_congr rfl (fun μ hμ => by
    rw [archCompactSpectralTrace_matrixCoeffTest (hS μ hμ) hν]
    by_cases h : ν = μ <;> simp [h] : ∀ μ ∈ S,
      c μ * archCompactSpectralTrace (archMatrixCoeffTest K μ) ν = if ν = μ then c ν else 0)]
  classical simp only [Finset.sum_ite_eq]

/-- Infinitesimal character polynomial `∏_i (X - P_i) ∈ ℤ[X]` attached to `P : Fin n → ℤ`. -/
def archHCCharPoly {n : ℕ} (P : Fin n → ℤ) : Polynomial ℤ :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (P i))

/-- The infinitesimal character polynomial is invariant under `S_n`. -/
theorem archHCCharPoly_comp_perm {n : ℕ} (P : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    archHCCharPoly (P ∘ w) = archHCCharPoly P :=
  Equiv.prod_comp w fun i => Polynomial.X - Polynomial.C (P i)

/-- Harish-Chandra infinitesimal-character rigidity for strictly decreasing tuples. -/
theorem archHCCharPoly_eq_iff_of_strictAnti {n : ℕ} {P Q : Fin n → ℤ}
    (hP : StrictAnti P) (hQ : StrictAnti Q) : archHCCharPoly P = archHCCharPoly Q ↔ P = Q := by
  refine ⟨fun hpoly => ?_, fun h => by rw [h]⟩
  have hroots_eq : ∀ R : Fin n → ℤ, (archHCCharPoly R).roots = Finset.univ.val.map R := fun R => by
    rw [archHCCharPoly, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (R i))]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hset : Finset.univ.image P = Finset.univ.image Q := by
    have hroots : Finset.univ.val.map P = Finset.univ.val.map Q := by
      rw [← hroots_eq P, ← hroots_eq Q, hpoly]
    ext x; simpa only [Finset.mem_image, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
      true_and] using eq_iff_iff.mp (congrArg (fun m => x ∈ m) hroots)
  have hc : (Finset.univ.image P).card = n := by
    rw [Finset.card_image_of_injective _ hP.injective, Finset.card_univ, Fintype.card_fin]
  have hPe := Finset.orderEmbOfFin_unique hc
    (fun i => Finset.mem_image_of_mem P (Finset.mem_univ i.rev))
    (fun _ _ h => hP (Fin.rev_lt_rev.mpr h))
  have hQe := Finset.orderEmbOfFin_unique hc
    (fun i => hset ▸ Finset.mem_image_of_mem Q (Finset.mem_univ i.rev))
    (fun _ _ h => hQ (Fin.rev_lt_rev.mpr h))
  exact funext fun i => by
    simpa only [Function.comp_apply, Fin.rev_rev] using congrFun (hPe.trans hQe.symm) i.rev

/-- On dominant weights, the base-change infinitesimal character determines `μ` uniquely. -/
theorem archHCCharPoly_baseChange_eq_iff {n : ℕ} {μ ν : Fin n → ℤ}
    (hμ : IsArchDominantWeight μ) (hν : IsArchDominantWeight ν) (a : ℤ) :
    archHCCharPoly (archBaseChangeParam ν a).holo =
      archHCCharPoly (archBaseChangeParam μ a).holo ↔ ν = μ := by
  rw [archHCCharPoly_eq_iff_of_strictAnti ((archBaseChangeParam_laws ν).2.1 hν a).1
    ((archBaseChangeParam_laws μ).2.1 hμ a).1]
  exact ⟨fun h => (archShiftedWeight_laws n).2.2 (funext fun i => by
    have := congrFun h i; simp only [archBaseChangeParam] at this; omega), fun h => by rw [h]⟩

/-- Twisted Lefschetz trace evaluation of `φ_{μ, p, q}` on a `GL_n(ℂ)` parameter `P`, weighted
by the Euler--Poincaré sign `(-1)^{pq}` for signature `(p, q)` (typically `p + q = n`). -/
def archTwistedLefschetzEval {n : ℕ} (K : Type*) [Field K]
    (p q : ℕ) (μ : Fin n → ℤ) (a : ℤ) (P : ArchHCWeightPair n) : K :=
  if archHCCharPoly P.holo = archHCCharPoly (archBaseChangeParam μ a).holo ∧
      archHCCharPoly P.anti = archHCCharPoly (archBaseChangeParam μ a).anti ∧ P.anti = -P.holo then
    ((archEulerPoincareSign p q : ℤ) : K)
  else 0

/-- Off the infinitesimal-character fiber of `BC(V_μ)`, the twisted Lefschetz trace vanishes. -/
theorem archTwistedLefschetzEval_eq_zero_of_ne_holo {n : ℕ} (K : Type*) [Field K]
    (p q : ℕ) (μ : Fin n → ℤ) (a : ℤ) (P : ArchHCWeightPair n)
    (hne : archHCCharPoly P.holo ≠ archHCCharPoly (archBaseChangeParam μ a).holo) :
    archTwistedLefschetzEval K p q μ a P = 0 :=
  ite_eq_right_iff.mpr fun h => absurd h.1 hne

/-- Twisted Lefschetz packet isolation:
`tr(BC(V_ν)(φ_{μ,p,q} ⋊ θ)) = (-1)^{pq} δ_{ν, μ}` (Euler--Poincaré sign). -/
theorem archTwistedLefschetzEval_eq_eulerPoincareSign_mul_trace {n : ℕ} (K : Type*)
    [Field K] [CharZero K] (p q : ℕ) {μ ν : Fin n → ℤ}
    (hμ : IsArchDominantWeight μ) (hν : IsArchDominantWeight ν) (a : ℤ) :
    archTwistedLefschetzEval K p q μ a (archBaseChangeParam ν a) =
      ((archEulerPoincareSign p q : ℤ) : K) *
        archCompactSpectralTrace (archMatrixCoeffTest K μ) ν := by
  rw [archCompactSpectralTrace_matrixCoeffTest hμ hν]; unfold archTwistedLefschetzEval
  by_cases hνμ : ν = μ
  · subst hνμ
    have hcsd : (archBaseChangeParam ν a).anti = -(archBaseChangeParam ν a).holo := rfl
    simp only [hcsd, and_self, ↓reduceIte, mul_one]
  · simp only [mt (archHCCharPoly_baseChange_eq_iff hμ hν a).mp hνμ, false_and, hνμ,
      ↓reduceIte, mul_zero]

/-- For signature `(p, q)` with `p + q = n`, relates `archTwistedLefschetzEval` to the true
Kottwitz sign `e(U(p, q))` via the quasi-split middle-degree factor `(-1)^{q(G*)}`. -/
theorem archTwistedLefschetzEval_eq_kottwitzSign_mul_trace {n : ℕ} (K : Type*)
    [Field K] [CharZero K] {p q : ℕ} (hpq : p + q = n) {μ ν : Fin n → ℤ}
    (hμ : IsArchDominantWeight μ) (hν : IsArchDominantWeight ν) (a : ℤ) :
    archTwistedLefschetzEval K p q μ a (archBaseChangeParam ν a) =
      ((((-1 : ℤ) ^ ((n / 2) * ((n + 1) / 2)) * archKottwitzSign p q : ℤ)) : K) *
        archCompactSpectralTrace (archMatrixCoeffTest K μ) ν := by
  rw [archTwistedLefschetzEval_eq_eulerPoincareSign_mul_trace K p q hμ hν a]; congr 1
  exact_mod_cast (by rw [(archKottwitzSign_eq_eulerPoincareSign p q).1, hpq, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul]; norm_num : archEulerPoincareSign p q =
    (-1 : ℤ) ^ ((n / 2) * ((n + 1) / 2)) * archKottwitzSign p q)

/-- At a compact place `U(n) = U(n, 0)`, the twisted Lefschetz trace equals `tr(V_ν(f_μ))`. -/
theorem archTwistedLefschetzEval_compact_eq_trace {n : ℕ} (K : Type*) [Field K] [CharZero K]
    {μ ν : Fin n → ℤ} (hμ : IsArchDominantWeight μ) (hν : IsArchDominantWeight ν) (a : ℤ) :
    archTwistedLefschetzEval K n 0 μ a (archBaseChangeParam ν a) =
      archCompactSpectralTrace (archMatrixCoeffTest K μ) ν := by
  rw [archTwistedLefschetzEval_eq_eulerPoincareSign_mul_trace K n 0 hμ hν a,
    (archEulerPoincareSign_laws n 0).1, Int.cast_one, one_mul]

/-- Twisted alternating Euler--Poincaré trace `∑_{k=0}^m (-1)^k tr(θ_k | H^k)`. -/
def archTwistedEulerChar {K : Type*} [CommRing K] (m : ℕ)
    (H : ℕ → Type*) [∀ k, AddCommGroup (H k)] [∀ k, Module K (H k)]
    (θ : ∀ k : ℕ, H k →ₗ[K] H k) : K :=
  ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ k * LinearMap.trace K (H k) (θ k)

private theorem trace_zero_of_subsingleton {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (h : Subsingleton M) (f : M →ₗ[K] M) : LinearMap.trace K M f = 0 := by
  rw [show f = 0 from LinearMap.ext fun x => h.elim (f x) 0, map_zero]

/-- Wigner null-homotopy vanishing: if `Z_k` acts on `H^k` both as `c ≠ 0` and as `0`, then
`archTwistedEulerChar m H θ = 0`. -/
theorem archTwistedEulerChar_eq_zero_of_wigner {K : Type*} [Field K] (m : ℕ)
    (H : ℕ → Type*) [∀ k, AddCommGroup (H k)] [∀ k, Module K (H k)]
    {c : K} (hc : c ≠ 0) (Z : ∀ k : ℕ, H k →ₗ[K] H k)
    (hscal : ∀ k (x : H k), Z k x = c • x) (hzero : ∀ k, Z k = 0) (θ : ∀ k : ℕ, H k →ₗ[K] H k) :
    archTwistedEulerChar m H θ = 0 := Finset.sum_eq_zero fun k _ => by
  have h0 : ∀ x : H k, x = 0 := fun x =>
    (smul_eq_zero.mp (by rw [← hscal k x, hzero k, LinearMap.zero_apply])).resolve_left hc
  rw [trace_zero_of_subsingleton ⟨fun x y => by rw [h0 x, h0 y]⟩, mul_zero]

/-- Vogan--Zuckerman single-degree concentration: if `H^k` vanishes off degree `q ≤ m`, then
`archTwistedEulerChar m H θ = (-1)^q tr(θ_q | H^q)`. -/
theorem archTwistedEulerChar_single_degree {K : Type*} [CommRing K] {m q : ℕ} (hq : q ≤ m)
    (H : ℕ → Type*) [∀ k, AddCommGroup (H k)] [∀ k, Module K (H k)]
    (θ : ∀ k : ℕ, H k →ₗ[K] H k) (hvan : ∀ k ≤ m, k ≠ q → Subsingleton (H k)) :
    archTwistedEulerChar m H θ = (-1 : K) ^ q * LinearMap.trace K (H q) (θ q) :=
  Finset.sum_eq_single q (fun k hk hne => by
    rw [trace_zero_of_subsingleton (hvan k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne),
      mul_zero]) fun hnot => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hq)) hnot

/-! ### 4. Compact-Place Archimedean Endoscopic Transfer and Kostant--Weyl Alternating Sums -/

/-- Minimal-length Kostant--Weyl coset representative condition for `U(n₁) × U(n₂) ↪ U(n₁+n₂)`. -/
def IsKostantCosetRep (n₁ n₂ : ℕ) (w : Equiv.Perm (Fin (n₁ + n₂))) : Prop :=
  StrictMono (fun i : Fin n₁ => w (Fin.castAdd n₂ i)) ∧
    StrictMono (fun j : Fin n₂ => w (Fin.natAdd n₁ j))

/-- The finite set `W^H` of minimal-length Kostant--Weyl coset representatives. -/
def kostantCosetReps (n₁ n₂ : ℕ) : Finset (Equiv.Perm (Fin (n₁ + n₂))) :=
  Finset.univ.filter fun w =>
    StrictMono (fun i : Fin n₁ => w (Fin.castAdd n₂ i)) ∧
      StrictMono (fun j : Fin n₂ => w (Fin.natAdd n₁ j))

/-- Membership characterization for `kostantCosetReps n₁ n₂`. -/
theorem mem_kostantCosetReps {n₁ n₂ : ℕ} {w : Equiv.Perm (Fin (n₁ + n₂))} :
    w ∈ kostantCosetReps n₁ n₂ ↔ IsKostantCosetRep n₁ n₂ w := by
  simp only [kostantCosetReps, IsKostantCosetRep, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem kostant_eq_of_left_image_eq {n₁ n₂ : ℕ} {w₁ w₂ : Equiv.Perm (Fin (n₁ + n₂))}
    (hw₁ : IsKostantCosetRep n₁ n₂ w₁) (hw₂ : IsKostantCosetRep n₁ n₂ w₂)
    (himg : Finset.univ.image (fun i : Fin n₁ => w₁ (Fin.castAdd n₂ i)) =
      Finset.univ.image (fun i : Fin n₁ => w₂ (Fin.castAdd n₂ i))) : w₁ = w₂ := by
  let S := Finset.univ.image (fun i : Fin n₁ => w₁ (Fin.castAdd n₂ i))
  have hS : S.card = n₁ := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (show Function.Injective
      (fun i : Fin n₁ => w₁ (Fin.castAdd n₂ i)) from
        w₁.injective.comp (Fin.castAdd_injective n₁ n₂)), Finset.card_univ, Fintype.card_fin]
  have hSc : Sᶜ.card = n₂ := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  have hdisj : ∀ (w : Equiv.Perm (Fin (n₁ + n₂))) (j : Fin n₂),
      w (Fin.natAdd n₁ j) ∉ Finset.univ.image (fun i : Fin n₁ => w (Fin.castAdd n₂ i)) := by
    intro w j hm; rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    have := congrArg Fin.val (w.injective hi); simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hL1 := Finset.orderEmbOfFin_unique hS
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) hw₁.1
  have hL2 := Finset.orderEmbOfFin_unique hS (fun i => by
    dsimp only [S]; rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hw₂.1
  have hR1 := Finset.orderEmbOfFin_unique hSc (fun j => Finset.mem_compl.mpr (hdisj w₁ j)) hw₁.2
  have hR2 := Finset.orderEmbOfFin_unique hSc (fun j => Finset.mem_compl.mpr (by
    dsimp only [S]; rw [himg]; exact hdisj w₂ j)) hw₂.2
  exact Equiv.ext fun k => Fin.addCases (fun i => congrFun (hL1.trans hL2.symm) i)
    (fun j => congrFun (hR1.trans hR2.symm) j) k

/-- Exact cardinality of minimal-length Kostant--Weyl coset representatives:
`|W^H| = C(n₁ + n₂, n₁)`. -/
theorem card_kostantCosetReps (n₁ n₂ : ℕ) :
    (kostantCosetReps n₁ n₂).card = Nat.choose (n₁ + n₂) n₁ := by
  calc (kostantCosetReps n₁ n₂).card
      = (Finset.powersetCard n₁ (Finset.univ : Finset (Fin (n₁ + n₂)))).card := by
        refine Finset.card_bij (fun w _ => Finset.univ.image fun i : Fin n₁ => w (Fin.castAdd n₂ i))
          (fun w _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : Fin n₁ =>
              w (Fin.castAdd n₂ i)) from w.injective.comp (Fin.castAdd_injective n₁ n₂)),
              Finset.card_univ, Fintype.card_fin]⟩)
          (fun _ h₁ _ h₂ => kostant_eq_of_left_image_eq (mem_kostantCosetReps.mp h₁)
            (mem_kostantCosetReps.mp h₂)) fun S hSm => ?_
        have hS : S.card = n₁ := (Finset.mem_powersetCard.mp hSm).2
        have hSc : Sᶜ.card = n₂ := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
        let eL := S.orderEmbOfFin hS; let eR := Sᶜ.orderEmbOfFin hSc
        let g : Fin (n₁ + n₂) → Fin (n₁ + n₂) := Fin.addCases eL eR
        have hdisj : ∀ i j, eL i ≠ eR j := fun i j h =>
          absurd (h ▸ S.orderEmbOfFin_mem hS i) (Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem hSc j))
        let w := Equiv.ofBijective g (Finite.injective_iff_bijective.mp fun x y hxy =>
          Fin.addCases (fun i => Fin.addCases
            (fun _ h => by simp only [g, Fin.addCases_left] at h; rw [eL.injective h])
            (fun j h => absurd (by simpa only [g, Fin.addCases_left, Fin.addCases_right] using h)
              (hdisj i j)) y)
            (fun j => Fin.addCases
              (fun i h => absurd (by simpa only [g, Fin.addCases_left, Fin.addCases_right] using h)
                (hdisj i j).symm)
              (fun _ h => by simp only [g, Fin.addCases_right] at h; rw [eR.injective h]) y) x hxy)
        exact ⟨w, mem_kostantCosetReps.mpr ⟨fun _ _ hab => by
            simpa only [w, Equiv.ofBijective_apply, g, Fin.addCases_left] using eL.strictMono hab,
          fun _ _ hab => by
            simpa only [w, Equiv.ofBijective_apply, g, Fin.addCases_right] using eR.strictMono hab⟩,
          by rw [show (fun i : Fin n₁ => w (Fin.castAdd n₂ i)) = eL from
              funext fun _ => by simp only [w, Equiv.ofBijective_apply, g, Fin.addCases_left],
            Finset.image_orderEmbOfFin_univ]⟩
    _ = Nat.choose (n₁ + n₂) n₁ := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Levi block permutation embedding `S_{n₁} × S_{n₂} ↪ S_{n₁ + n₂}`. -/
def archBlockPerm {n₁ n₂ : ℕ} (u₁ : Equiv.Perm (Fin n₁)) (u₂ : Equiv.Perm (Fin n₂)) :
    Equiv.Perm (Fin (n₁ + n₂)) := finSumFinEquiv.permCongr (Equiv.sumCongr u₁ u₂)

/-- Block action and sign multiplicativity for `archBlockPerm`. -/
theorem archBlockPerm_laws {n₁ n₂ : ℕ} (u₁ : Equiv.Perm (Fin n₁)) (u₂ : Equiv.Perm (Fin n₂)) :
    (∀ i : Fin n₁, archBlockPerm u₁ u₂ (Fin.castAdd n₂ i) = Fin.castAdd n₂ (u₁ i)) ∧
      (∀ j : Fin n₂, archBlockPerm u₁ u₂ (Fin.natAdd n₁ j) = Fin.natAdd n₁ (u₂ j)) ∧
      Equiv.Perm.sign (archBlockPerm u₁ u₂) = Equiv.Perm.sign u₁ * Equiv.Perm.sign u₂ :=
  ⟨fun _ => by simp only [archBlockPerm, Equiv.permCongr_apply, ← finSumFinEquiv_apply_left,
      Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl],
   fun _ => by simp only [archBlockPerm, Equiv.permCongr_apply, ← finSumFinEquiv_apply_right,
      Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr],
   by rw [archBlockPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]⟩

/-- Coxeter/Bruhat inversion length `ℓ(w) = |{(i, j) | i < j ∧ w(j) < w(i)}|` of `w ∈ S_n`. -/
def archPermInvCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  ((archStrictPairs n).filter fun p => w p.2 < w p.1).card

/-- The identity permutation has inversion length `0`. -/
theorem archPermInvCount_one (n : ℕ) : archPermInvCount (1 : Equiv.Perm (Fin n)) = 0 :=
  Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun _ hp =>
    not_lt.mpr (le_of_lt (mem_archStrictPairs.mp hp))

/-- Exact Bruhat sign identity: `sgn(w) = (-1)^{ℓ(w)}` for every permutation `w ∈ S_n`. -/
theorem sign_eq_neg_one_pow_archPermInvCount {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign w : ℤ) = (-1 : ℤ) ^ archPermInvCount w := by
  let P := archStrictPairs n
  let t : Fin n → ℚˣ := fun i => Units.mk0 ((i : ℚ) + 1) (by positivity)
  have h1 := (archWeylAlternator_laws (archWeylStaircase n) t).2.1 w
  rw [archWeylAlternator_staircase_eq_prod, archWeylAlternator_staircase_eq_prod] at h1
  have hprod_split : (∏ p ∈ P, ((w p.1 : ℚ) - (w p.2 : ℚ))) =
      ((-1 : ℚ) ^ archPermInvCount w) * ∏ p ∈ P, ((p.1 : ℚ) - (p.2 : ℚ)) := by
    rw [Finset.prod_congr rfl (fun p _ => show ((w p.1 : ℚ) - (w p.2 : ℚ)) =
          (if w p.2 < w p.1 then (-1 : ℚ) else 1) *
            (if w p.2 < w p.1 then (w p.2 : ℚ) - (w p.1 : ℚ) else (w p.1 : ℚ) - (w p.2 : ℚ)) by
          split_ifs <;> ring), Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·)
      (by rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, archPermInvCount])
      (Finset.prod_bij (fun p _ => if w p.2 < w p.1 then (w p.2, w p.1) else (w p.1, w p.2))
        (fun p hp => by
          have hne : w p.1 ≠ w p.2 := fun h => ne_of_lt (mem_archStrictPairs.mp hp) (w.injective h)
          split_ifs with hlt <;> exact mem_archStrictPairs.mpr (by
            first | exact hlt | exact lt_of_le_of_ne (not_lt.mp hlt) hne))
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have := mem_archStrictPairs.mp hp₁; have := mem_archStrictPairs.mp hp₂
          split_ifs at heq with hlt₁ hlt₂ hlt₂ <;> simp only [Prod.mk.injEq] at heq
          · exact Prod.ext (w.injective heq.2) (w.injective heq.1)
          · have := w.injective heq.1; have := w.injective heq.2; omega
          · have := w.injective heq.1; have := w.injective heq.2; omega
          · exact Prod.ext (w.injective heq.1) (w.injective heq.2))
        (fun q hq => by
          have hlt := mem_archStrictPairs.mp hq
          have h1' : w (w⁻¹ q.1) = q.1 := Equiv.apply_symm_apply w q.1
          have h2' : w (w⁻¹ q.2) = q.2 := Equiv.apply_symm_apply w q.2
          by_cases hord : w⁻¹ q.1 < w⁻¹ q.2
          · exact ⟨(w⁻¹ q.1, w⁻¹ q.2), mem_archStrictPairs.mpr hord, by
              simp only [h1', h2', not_lt.mpr (le_of_lt hlt), ↓reduceIte]⟩
          · exact ⟨(w⁻¹ q.2, w⁻¹ q.1), mem_archStrictPairs.mpr (lt_of_le_of_ne (not_lt.mp hord)
              fun h => ne_of_lt hlt (w⁻¹.injective h).symm),
              by simp only [h1', h2', hlt, ↓reduceIte]⟩)
        (fun _ _ => by split_ifs <;> rfl))
  have hne : (∏ p ∈ P, ((p.1 : ℚ) - (p.2 : ℚ))) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ hp =>
    sub_ne_zero.mpr (ne_of_lt (Nat.cast_lt.mpr (mem_archStrictPairs.mp hp)))
  have hq : ((Equiv.Perm.sign w : ℤ) : ℚ) * (∏ p ∈ P, ((p.1 : ℚ) - (p.2 : ℚ))) =
      ((-1 : ℚ) ^ archPermInvCount w) * (∏ p ∈ P, ((p.1 : ℚ) - (p.2 : ℚ))) := by
    rw [← hprod_split, ← Finset.prod_congr rfl (fun _ _ => by
      simp only [Function.comp_apply, t, Units.val_mk0]; ring : ∀ p ∈ P,
        (((t ∘ w) p.1 : ℚ) - ((t ∘ w) p.2 : ℚ)) = (w p.1 : ℚ) - (w p.2 : ℚ)),
      ← Finset.prod_congr rfl (fun _ _ => by simp only [t, Units.val_mk0]; ring : ∀ p ∈ P,
        ((t p.1 : ℚ) - (t p.2 : ℚ)) = (p.1 : ℚ) - (p.2 : ℚ)), h1]
  exact Int.cast_injective (show ((Equiv.Perm.sign w : ℤ) : ℚ) =
      (((-1 : ℤ) ^ archPermInvCount w : ℤ) : ℚ) by
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using mul_right_cancel₀ hne hq)

/-- Unique Kostant--Weyl coset summation identity:
`∑_{σ ∈ S_{n₁+n₂}} = ∑_{w ∈ W^H} ∑_{u₁ ∈ S_{n₁}} ∑_{u₂ ∈ S_{n₂}}`. -/
theorem sum_perm_eq_kostant_levi {n₁ n₂ : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Equiv.Perm (Fin (n₁ + n₂)) → M) :
    (∑ σ : Equiv.Perm (Fin (n₁ + n₂)), f σ) =
      ∑ w ∈ kostantCosetReps n₁ n₂,
        ∑ u₁ : Equiv.Perm (Fin n₁), ∑ u₂ : Equiv.Perm (Fin n₂), f (w * archBlockPerm u₁ u₂) := by
  let dom := kostantCosetReps n₁ n₂ ×ˢ
    ((Finset.univ : Finset (Equiv.Perm (Fin n₁))) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n₂))))
  let φ : Equiv.Perm (Fin (n₁ + n₂)) × (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) →
      Equiv.Perm (Fin (n₁ + n₂)) := fun x => x.1 * archBlockPerm x.2.1 x.2.2
  have hinj : Set.InjOn φ dom := by
    rintro ⟨w₁, u₁, v₁⟩ h₁ ⟨w₂, u₂, v₂⟩ h₂ heq
    simp only [dom, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at h₁ h₂
    have hdir : ∀ {a b : Equiv.Perm (Fin (n₁ + n₂))} {p q : Equiv.Perm (Fin n₁)}
        {r s : Equiv.Perm (Fin n₂)}, a * archBlockPerm p r = b * archBlockPerm q s →
        ∀ i : Fin n₁, ∃ j : Fin n₁, b (Fin.castAdd n₂ j) = a (Fin.castAdd n₂ i) :=
      fun {a b p q _ _} h i => ⟨q (p⁻¹ i), by
        have hp : p (p⁻¹ i) = i := Equiv.apply_symm_apply p i
        have hact := congrArg (· (Fin.castAdd n₂ (p⁻¹ i))) h
        simp only [Equiv.Perm.mul_apply, (archBlockPerm_laws _ _).1, hp] at hact; exact hact.symm⟩
    obtain rfl := kostant_eq_of_left_image_eq (mem_kostantCosetReps.mp h₁)
      (mem_kostantCosetReps.mp h₂) (Finset.ext fun y => by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hy⟩ => let ⟨j, hj⟩ := hdir heq i; ⟨j, hj.trans hy⟩,
          fun ⟨i, hy⟩ => let ⟨j, hj⟩ := hdir heq.symm i; ⟨j, hj.trans hy⟩⟩)
    have hblk := mul_left_cancel heq
    exact Prod.ext rfl (Prod.ext
      (Equiv.ext fun i => Fin.castAdd_injective n₁ n₂ <| by
        simpa only [(archBlockPerm_laws _ _).1] using congrArg (· (Fin.castAdd n₂ i)) hblk)
      (Equiv.ext fun j => Fin.natAdd_injective n₂ n₁ <| by
        simpa only [(archBlockPerm_laws _ _).2.1] using congrArg (· (Fin.natAdd n₁ j)) hblk))
  have himg_eq : dom.image φ = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_product,
          card_kostantCosetReps, Finset.card_univ, Finset.card_univ, Finset.card_univ,
          Fintype.card_perm, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin, ← mul_assoc]
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n₁ n₂)
        rw [Nat.add_sub_cancel_left] at hch; omega)
  rw [← himg_eq, Finset.sum_image hinj, Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_product _ _ _

/-- Endoscopic left `U(n₁)` weight `μ₁(w)_i = μ(w(i)) + n₂ + i - w(i)` attached to `w ∈ W^H`. -/
def kostantLeftWeight {n₁ n₂ : ℕ} (μ : Fin (n₁ + n₂) → ℤ)
    (w : Equiv.Perm (Fin (n₁ + n₂))) (i : Fin n₁) : ℤ :=
  μ (w (Fin.castAdd n₂ i)) + (n₂ : ℤ) + (i : ℤ) - (w (Fin.castAdd n₂ i) : ℤ)

/-- Endoscopic right `U(n₂)` weight `μ₂(w)_j = μ(w(n₁+j)) + n₁ + j - w(n₁+j)` for `w ∈ W^H`. -/
def kostantRightWeight {n₁ n₂ : ℕ} (μ : Fin (n₁ + n₂) → ℤ)
    (w : Equiv.Perm (Fin (n₁ + n₂))) (j : Fin n₂) : ℤ :=
  μ (w (Fin.natAdd n₁ j)) + (n₁ : ℤ) + (j : ℤ) - (w (Fin.natAdd n₁ j) : ℤ)

/-- Staircase preservation and shifted-weight parity shifts (`+n₂`, `+n₁`) on `U(n₁) × U(n₂)`. -/
theorem kostantWeight_staircase_and_shifted_laws {n₁ n₂ : ℕ} (μ : Fin (n₁ + n₂) → ℤ)
    (w : Equiv.Perm (Fin (n₁ + n₂))) :
    (∀ i : Fin n₁, kostantLeftWeight μ w i + archWeylStaircase n₁ i =
      μ (w (Fin.castAdd n₂ i)) + archWeylStaircase (n₁ + n₂) (w (Fin.castAdd n₂ i))) ∧
      (∀ j : Fin n₂, kostantRightWeight μ w j + archWeylStaircase n₂ j =
        μ (w (Fin.natAdd n₁ j)) + archWeylStaircase (n₁ + n₂) (w (Fin.natAdd n₁ j))) ∧
      (∀ i : Fin n₁, archShiftedWeight (kostantLeftWeight μ w) i =
        archShiftedWeight μ (w (Fin.castAdd n₂ i)) + (n₂ : ℤ)) ∧
      (∀ j : Fin n₂, archShiftedWeight (kostantRightWeight μ w) j =
        archShiftedWeight μ (w (Fin.natAdd n₁ j)) + (n₁ : ℤ)) :=
  ⟨fun i => by simp only [kostantLeftWeight, archWeylStaircase, Fin.val_rev]
               have := i.isLt; have := (w (Fin.castAdd n₂ i)).isLt; omega,
   fun j => by simp only [kostantRightWeight, archWeylStaircase, Fin.val_rev]
               have := j.isLt; have := (w (Fin.natAdd n₁ j)).isLt; omega,
   fun _ => by
     simp only [archShiftedWeight, kostantLeftWeight, archWeylRhoTwice, Nat.cast_add]; ring,
   fun _ => by
     simp only [archShiftedWeight, kostantRightWeight, archWeylRhoTwice, Nat.cast_add]; ring⟩

private theorem strictMono_fin_gap {m N : ℕ} {f : Fin m → Fin N} (hf : StrictMono f)
    {a b : Fin m} (hab : a ≤ b) : (b : ℤ) - (a : ℤ) ≤ (f b : ℤ) - (f a : ℤ) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
  induction k generalizing b with
  | zero => rw [show b = a from Fin.ext (by omega), sub_self, sub_self]
  | succ k ih =>
    let b' : Fin m := ⟨(a : ℕ) + k, by omega⟩
    have hstep : (f b' : ℕ) < (f b : ℕ) := hf (Fin.lt_def.mpr (by dsimp only [b']; omega))
    have hih := ih (b := b') (Fin.le_iff_val_le_val.mpr (by dsimp only [b']; omega)) rfl
    dsimp only [b'] at hstep hih; omega

/-- Every `w ∈ W^H` maps a dominant `U(n₁ + n₂)` weight `μ` to a pair of dominant weights
`(μ₁(w), μ₂(w))` on `U(n₁) × U(n₂)`, injectively in `w`. -/
theorem isArchDominantWeight_kostantWeights {n₁ n₂ : ℕ} {μ : Fin (n₁ + n₂) → ℤ}
    (hμ : IsArchDominantWeight μ) :
    (∀ {w : Equiv.Perm (Fin (n₁ + n₂))}, IsKostantCosetRep n₁ n₂ w →
      IsArchDominantWeight (kostantLeftWeight μ w) ∧
        IsArchDominantWeight (kostantRightWeight μ w)) ∧
      (∀ {w₁ w₂ : Equiv.Perm (Fin (n₁ + n₂))},
        kostantLeftWeight μ w₁ = kostantLeftWeight μ w₂ →
        kostantRightWeight μ w₁ = kostantRightWeight μ w₂ → w₁ = w₂) := by
  refine ⟨fun hw => ⟨fun _ _ hij => by
      have := hμ (hw.1.monotone hij); have := strictMono_fin_gap hw.1 hij
      simp only [kostantLeftWeight]; omega,
    fun _ _ hij => by
      have := hμ (hw.2.monotone hij); have := strictMono_fin_gap hw.2 hij
      simp only [kostantRightWeight]; omega⟩, fun hL hR => ?_⟩
  have hinj := ((archShiftedWeight_laws (n₁ + n₂)).2.1 hμ).injective
  refine Equiv.ext fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
  · have hi := congrArg (fun ν => archShiftedWeight ν i) hL
    rw [(kostantWeight_staircase_and_shifted_laws μ _).2.2.1,
      (kostantWeight_staircase_and_shifted_laws μ _).2.2.1] at hi; exact hinj (by omega)
  · have hj := congrArg (fun ν => archShiftedWeight ν j) hR
    rw [(kostantWeight_staircase_and_shifted_laws μ _).2.2.2,
      (kostantWeight_staircase_and_shifted_laws μ _).2.2.2] at hj; exact hinj (by omega)

/-- Block torus element `(t₁, t₂) ∈ (Rˣ)^{n₁} × (Rˣ)^{n₂} ↪ (Rˣ)^{n₁ + n₂}`. -/
def archBlockTorus {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (t₁ : Fin n₁ → Rˣ) (t₂ : Fin n₂ → Rˣ) : Fin (n₁ + n₂) → Rˣ := Fin.addCases t₁ t₂

/-- Archimedean Weyl transfer denominator `Δ_{G/H}(t₁, t₂) = ∏_{i,j} (t_{1,i} - t_{2,j})`. -/
def archEndoscopicTransferDenom {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (t₁ : Fin n₁ → Rˣ) (t₂ : Fin n₂ → Rˣ) : R :=
  ∏ i : Fin n₁, ∏ j : Fin n₂, ((t₁ i : R) - (t₂ j : R))

/-- Vandermonde denominator factorization `Δ_{n₁+n₂}(t₁, t₂) = Δ_{n₁}(t₁) Δ_{n₂}(t₂) Δ_{G/H}`. -/
theorem archWeylAlternator_staircase_blockTorus {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (t₁ : Fin n₁ → Rˣ) (t₂ : Fin n₂ → Rˣ) :
    archWeylAlternator (archWeylStaircase (n₁ + n₂)) (archBlockTorus t₁ t₂) =
      archWeylAlternator (archWeylStaircase n₁) t₁ *
        archWeylAlternator (archWeylStaircase n₂) t₂ * archEndoscopicTransferDenom t₁ t₂ := by
  have hIoi : ∀ {m : ℕ} (x : Fin m) (f : Fin m → R),
      ∏ j ∈ Finset.Ioi x, f j = ∏ j : Fin m, if x < j then f j else 1 := fun x _ => by
    rw [show Finset.Ioi x = Finset.univ.filter (fun j => x < j) by ext; simp, Finset.prod_filter]
  rw [archWeylAlternator_staircase_eq_Ioi, archWeylAlternator_staircase_eq_Ioi,
    archWeylAlternator_staircase_eq_Ioi, Fin.prod_univ_add]
  simp_rw [hIoi, Fin.prod_univ_add, Finset.prod_mul_distrib]
  have h21 : (∏ j : Fin n₂, ∏ a : Fin n₁, if Fin.natAdd n₁ j < Fin.castAdd n₂ a then
      (archBlockTorus t₁ t₂ (Fin.natAdd n₁ j) : R) - archBlockTorus t₁ t₂ (Fin.castAdd n₂ a)
    else 1) = 1 := Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ =>
      ite_eq_right_iff.mpr fun h => by
        have := Fin.lt_def.mp h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
  rw [h21, one_mul, mul_right_comm]; unfold archEndoscopicTransferDenom
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => by
      simp only [archBlockTorus, Fin.addCases_left, Fin.lt_def, Fin.val_castAdd])
    (Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => by
      simp only [archBlockTorus, Fin.addCases_right, Fin.lt_def, Fin.val_natAdd,
        add_lt_add_iff_left]))
    (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
      have hlt : Fin.castAdd n₂ i < Fin.natAdd n₁ j := Fin.lt_def.mpr (by
        simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
      simp only [hlt, ↓reduceIte, archBlockTorus, Fin.addCases_left, Fin.addCases_right])

/-- Kostant--Weyl alternating decomposition of the Weyl numerator on `H = U(n₁) × U(n₂)`. -/
theorem archWeylAlternator_blockTorus_eq_kostant_sum {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (e : Fin (n₁ + n₂) → ℤ) (t₁ : Fin n₁ → Rˣ) (t₂ : Fin n₂ → Rˣ) :
    archWeylAlternator e (archBlockTorus t₁ t₂) =
      ∑ w ∈ kostantCosetReps n₁ n₂, (-1 : R) ^ archPermInvCount w *
        archWeylAlternator (fun i => e (w (Fin.castAdd n₂ i))) t₁ *
        archWeylAlternator (fun j => e (w (Fin.natAdd n₁ j))) t₂ := by
  unfold archWeylAlternator; rw [sum_perm_eq_kostant_levi]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← show ((Equiv.Perm.sign w : ℤ) : R) = (-1 : R) ^ archPermInvCount w by
    rw [sign_eq_neg_one_pow_archPermInvCount]; push_cast; rfl,
    mul_assoc, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
  have hmono : archTorusMonomial (e ∘ (w * archBlockPerm u₁ u₂ : Equiv.Perm (Fin (n₁ + n₂))))
        (archBlockTorus t₁ t₂) =
      archTorusMonomial ((fun i => e (w (Fin.castAdd n₂ i))) ∘ u₁) t₁ *
        archTorusMonomial ((fun j => e (w (Fin.natAdd n₁ j))) ∘ u₂) t₂ := by
    unfold archTorusMonomial; rw [Fin.prod_univ_add]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun _ _ => by
        simp only [Function.comp_apply, Equiv.Perm.mul_apply, (archBlockPerm_laws _ _).1,
          archBlockTorus, Fin.addCases_left])
      (Finset.prod_congr rfl fun _ _ => by
        simp only [Function.comp_apply, Equiv.Perm.mul_apply, (archBlockPerm_laws _ _).2.1,
          archBlockTorus, Fin.addCases_right])
  rw [hmono, map_mul, (archBlockPerm_laws _ _).2.2, Units.val_mul, Units.val_mul, Int.cast_mul,
    Int.cast_mul]; ring

/-- Clozel--Labesse / Labesse Ch. 3 archimedean endoscopic character transfer identity:
`Δ_{G/H}(t₁, t₂) χ_μ(t₁, t₂) = ∑_{w ∈ W^H} (-1)^{ℓ(w)} χ_{μ₁(w)}(t₁) χ_{μ₂(w)}(t₂)`. -/
theorem archEndoscopic_weylChar_transfer {n₁ n₂ : ℕ} {K : Type*} [Field K]
    (μ : Fin (n₁ + n₂) → ℤ) {t₁ : Fin n₁ → Kˣ} {t₂ : Fin n₂ → Kˣ}
    (ht : Function.Injective (archBlockTorus t₁ t₂)) :
    archEndoscopicTransferDenom t₁ t₂ * archWeylChar μ (archBlockTorus t₁ t₂) =
      ∑ w ∈ kostantCosetReps n₁ n₂, (-1 : K) ^ archPermInvCount w *
        (archWeylChar (kostantLeftWeight μ w) t₁ * archWeylChar (kostantRightWeight μ w) t₂) := by
  let D₁ := archWeylAlternator (archWeylStaircase n₁) t₁
  let D₂ := archWeylAlternator (archWeylStaircase n₂) t₂
  let D₁₂ := archEndoscopicTransferDenom t₁ t₂
  have hd : D₁ * D₂ * D₁₂ ≠ 0 := by
    rw [← archWeylAlternator_staircase_blockTorus]
    exact (archWeylAlternator_staircase_ne_zero_iff _).mpr ht
  have hd₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hd)
  have hd₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hd); have hd₁₂ := right_ne_zero_of_mul hd
  unfold archWeylChar
  rw [archWeylAlternator_staircase_blockTorus, archWeylAlternator_blockTorus_eq_kostant_sum,
    show ∀ S : K, D₁₂ * (S / (D₁ * D₂ * D₁₂)) = S * (D₁ * D₂)⁻¹ from fun _ => by
      field_simp [hd₁, hd₂, hd₁₂], Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [show (fun i => kostantLeftWeight μ w i + archWeylStaircase n₁ i) = _ from
      funext (kostantWeight_staircase_and_shifted_laws μ w).1,
    show (fun j => kostantRightWeight μ w j + archWeylStaircase n₂ j) = _ from
      funext (kostantWeight_staircase_and_shifted_laws μ w).2.1]
  dsimp only [D₁, D₂] at hd₁ hd₂ ⊢; field_simp [hd₁, hd₂]

/-- Twisted `GL_n` archimedean endoscopic character transfer identity. -/
theorem archEndoscopic_twistedGLChar_transfer {n₁ n₂ : ℕ} {K : Type*} [Field K]
    (σ : K ≃+* K) (μ : Fin (n₁ + n₂) → ℤ) {δ₁ : Fin n₁ → Kˣ} {δ₂ : Fin n₂ → Kˣ}
    (hreg : Function.Injective (archBlockTorus (archTorusNorm σ δ₁) (archTorusNorm σ δ₂))) :
    archEndoscopicTransferDenom (archTorusNorm σ δ₁) (archTorusNorm σ δ₂) *
        archTwistedGLChar σ μ (archBlockTorus δ₁ δ₂) =
      ∑ w ∈ kostantCosetReps n₁ n₂, (-1 : K) ^ archPermInvCount w *
        (archTwistedGLChar σ (kostantLeftWeight μ w) δ₁ *
          archTwistedGLChar σ (kostantRightWeight μ w) δ₂) := by
  simp_rw [archTwistedGLChar_eq_weylChar_norm]
  rw [show archTorusNorm σ (archBlockTorus δ₁ δ₂) =
      archBlockTorus (archTorusNorm σ δ₁) (archTorusNorm σ δ₂) from funext fun k =>
    Fin.addCases (fun _ => by simp only [archTorusNorm, archBlockTorus, Fin.addCases_left])
      (fun _ => by simp only [archTorusNorm, archBlockTorus, Fin.addCases_right]) k]
  exact archEndoscopic_weylChar_transfer μ hreg

/-- Transferred endoscopic Lefschetz / matrix-coefficient distribution evaluated at
`(V_{ν₁} ⊗ V_{ν₂})` on `H = U(n₁) × U(n₂)`. -/
def archEndoscopicPacketTrace {n₁ n₂ : ℕ} (K : Type*) [Field K]
    (μ : Fin (n₁ + n₂) → ℤ) (ν₁ : Fin n₁ → ℤ) (ν₂ : Fin n₂ → ℤ) : K :=
  ∑ w ∈ kostantCosetReps n₁ n₂, (-1 : K) ^ archPermInvCount w *
    (archCompactSpectralTrace (archMatrixCoeffTest K (kostantLeftWeight μ w)) ν₁ *
      archCompactSpectralTrace (archMatrixCoeffTest K (kostantRightWeight μ w)) ν₂)

/-- Endoscopic Lefschetz packet isolation: the transferred distribution evaluates to `(-1)^{ℓ(w₀)}`
on `(μ₁(w₀), μ₂(w₀))` (`w₀ ∈ W^H`) and vanishes off the `C(n₁ + n₂, n₁)`-element packet. -/
theorem archEndoscopicPacketTrace_isolation {n₁ n₂ : ℕ} (K : Type*) [Field K] [CharZero K]
    {μ : Fin (n₁ + n₂) → ℤ} (hμ : IsArchDominantWeight μ) :
    (∀ {w₀ : Equiv.Perm (Fin (n₁ + n₂))}, w₀ ∈ kostantCosetReps n₁ n₂ →
      archEndoscopicPacketTrace K μ (kostantLeftWeight μ w₀) (kostantRightWeight μ w₀) =
        (-1 : K) ^ archPermInvCount w₀) ∧
      (∀ {ν₁ : Fin n₁ → ℤ} {ν₂ : Fin n₂ → ℤ}, IsArchDominantWeight ν₁ → IsArchDominantWeight ν₂ →
        (∀ w ∈ kostantCosetReps n₁ n₂, ν₁ ≠ kostantLeftWeight μ w ∨ ν₂ ≠ kostantRightWeight μ w) →
        archEndoscopicPacketTrace K μ ν₁ ν₂ = 0) :=
  ⟨fun {w₀} hw₀ => by
    obtain ⟨hL0, hR0⟩ := (isArchDominantWeight_kostantWeights hμ).1 (mem_kostantCosetReps.mp hw₀)
    refine Finset.sum_eq_single w₀ (fun w hw hne => ?_) (fun h => absurd hw₀ h) |>.trans <| by
      rw [archCompactSpectralTrace_matrixCoeffTest hL0 hL0,
        archCompactSpectralTrace_matrixCoeffTest hR0 hR0]; simp only [↓reduceIte, mul_one]
    obtain ⟨hL, hR⟩ := (isArchDominantWeight_kostantWeights hμ).1 (mem_kostantCosetReps.mp hw)
    rw [archCompactSpectralTrace_matrixCoeffTest hL hL0,
      archCompactSpectralTrace_matrixCoeffTest hR hR0]
    by_cases h1 : kostantLeftWeight μ w₀ = kostantLeftWeight μ w
    · by_cases h2 : kostantRightWeight μ w₀ = kostantRightWeight μ w
      · exact absurd ((isArchDominantWeight_kostantWeights hμ).2 h1.symm h2.symm) hne
      · simp only [h1, h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul, mul_zero],
   fun hν₁ hν₂ hnot => Finset.sum_eq_zero fun w hw => by
    obtain ⟨hL, hR⟩ := (isArchDominantWeight_kostantWeights hμ).1 (mem_kostantCosetReps.mp hw)
    rw [archCompactSpectralTrace_matrixCoeffTest hL hν₁,
      archCompactSpectralTrace_matrixCoeffTest hR hν₂]
    rcases hnot w hw with h | h <;> simp only [h, ↓reduceIte, zero_mul, mul_zero]⟩

/-! ### 5. Low-Rank Realizations (`U(1)`, `U(2)`, `U(3)`) and Sharpness Counterexamples -/

/-- Closed-form Weyl dimensions for compact `U(1)`, `U(2)`, and `U(3)`. -/
theorem archWeylDimRat_lowRank :
    (∀ μ : Fin 1 → ℤ, archWeylDimRat μ = 1) ∧
      (∀ μ : Fin 2 → ℤ, archWeylDimRat μ = (μ 0 - μ 1 + 1 : ℚ)) ∧
      (∀ μ : Fin 3 → ℤ,
        archWeylDimRat μ = (((μ 0 - μ 1 + 1 : ℚ) * (μ 1 - μ 2 + 1) * (μ 0 - μ 2 + 2)) / 2)) :=
  ⟨fun _ => by rw [archWeylDimRat, show archStrictPairs 1 = ∅ by
      ext ⟨a, b⟩; fin_cases a; fin_cases b; simp [mem_archStrictPairs], Finset.prod_empty],
   fun μ => by rw [(archWeylDimRat_forms μ).2, show archStrictPairs 2 = {((0 : Fin 2), 1)} by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [mem_archStrictPairs],
      Finset.prod_singleton]; norm_num,
   fun μ => by
     rw [(archWeylDimRat_forms μ).2, show archStrictPairs 3 =
         {((0 : Fin 3), 1), ((0 : Fin 3), 2), ((1 : Fin 3), 2)} by
       ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [mem_archStrictPairs],
       Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
     norm_num; ring⟩

/-- `U(2) → U(1) × U(1)` has `C(2, 1) = 2` and `U(3) → U(2) × U(1)` has `C(3, 2) = 3` reps. -/
theorem card_kostantCosetReps_lowRank :
    (kostantCosetReps 1 1).card = 2 ∧ (kostantCosetReps 2 1).card = 3 :=
  ⟨by rw [card_kostantCosetReps]; norm_num, by rw [card_kostantCosetReps]; norm_num⟩

/-- Explicit 2-term endoscopic character transfer for `U(1) × U(1) ↪ U(2)`. -/
theorem archEndoscopic_transfer_U2_to_U1xU1 {K : Type*} [Field K]
    (μ : Fin 2 → ℤ) {t₁ t₂ : Kˣ} (hne : t₁ ≠ t₂) :
    ((t₁ : K) - (t₂ : K)) * archWeylChar μ (archBlockTorus ![t₁] ![t₂]) =
      ((t₁ ^ (μ 0 + 1) : Kˣ) : K) * ((t₂ ^ (μ 1) : Kˣ) : K) -
        ((t₁ ^ (μ 1) : Kˣ) : K) * ((t₂ ^ (μ 0 + 1) : Kˣ) : K) := by
  have htr := archEndoscopic_weylChar_transfer (n₁ := 1) (n₂ := 1) (t₁ := ![t₁]) (t₂ := ![t₂]) μ
    fun a b hab => by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hne | exact absurd hab.symm hne
  have hne12 : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h => by
    have := congrArg (· (0 : Fin 2)) h; simp at this
  have hchar1 : ∀ (ν : Fin 1 → ℤ) (u : Kˣ), archWeylChar ν ![u] = ((u ^ ν 0 : Kˣ) : K) := fun ν u =>
    by unfold archWeylChar archWeylAlternator archTorusMonomial
       rw [show (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} from Finset.ext fun _ => by
           simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
           exact Equiv.ext fun _ => Subsingleton.elim _ _,
         Finset.sum_singleton, Finset.sum_singleton]; simp [archWeylStaircase]
  rw [show archEndoscopicTransferDenom ![t₁] ![t₂] = (t₁ : K) - (t₂ : K) by
      simp only [archEndoscopicTransferDenom, Fin.prod_univ_one, Matrix.cons_val_zero],
    show kostantCosetReps 1 1 = {1, Equiv.swap (0 : Fin 2) 1} from Eq.symm <|
      Finset.eq_of_subset_of_card_le (fun _ _ => mem_kostantCosetReps.mpr
        ⟨fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _),
         fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _)⟩)
        (by rw [card_kostantCosetReps_lowRank.1, Finset.card_pair hne12]),
    Finset.sum_pair hne12, archPermInvCount_one,
    show archPermInvCount (Equiv.swap (0 : Fin 2) 1) = 1 by
      rw [archPermInvCount, show ((archStrictPairs 2).filter fun p =>
          Equiv.swap (0 : Fin 2) 1 p.2 < Equiv.swap 0 1 p.1) = {((0 : Fin 2), 1)} by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, mem_archStrictPairs, Finset.mem_singleton,
          Prod.mk.injEq]; fin_cases a <;> fin_cases b <;> simp, Finset.card_singleton],
    hchar1, hchar1, hchar1, hchar1] at htr
  rw [htr]; simp only [kostantLeftWeight, kostantRightWeight]; norm_num; ring

private theorem rogawski_ne :
    (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 ∧
      (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      (Equiv.swap (1 : Fin 3) 2) ≠ Equiv.swap 0 1 * Equiv.swap 1 2 :=
  ⟨fun h => by have := congrArg (· (1 : Fin 3)) h; simp at this,
   fun h => by have := congrArg (· (0 : Fin 3)) h; simp [Equiv.swap_apply_def] at this,
   fun h => by have := congrArg (· (0 : Fin 3)) h; simp [Equiv.swap_apply_def] at this⟩

/-- Exact 3-element enumeration & inversion lengths of `W^H` for `U(2) × U(1) ↪ U(3)`. -/
theorem rogawski_kostantCosetReps_2_1 :
    kostantCosetReps 2 1 = {1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2} ∧
      archPermInvCount (1 : Equiv.Perm (Fin 3)) = 0 ∧
      archPermInvCount (Equiv.swap (1 : Fin 3) 2) = 1 ∧
      archPermInvCount (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 2 := by
  obtain ⟨hne01, hne02, hne12⟩ := rogawski_ne
  have hmem : ∀ {w : Equiv.Perm (Fin 3)}, w 0 < w 1 → w ∈ kostantCosetReps 2 1 := fun hw =>
    mem_kostantCosetReps.mpr ⟨fun a b h => by
        fin_cases a <;> fin_cases b <;> first | exact hw | exact absurd h (by norm_num),
      fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _)⟩
  refine ⟨Eq.symm <| Finset.eq_of_subset_of_card_le (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hmem (by simp [Equiv.swap_apply_def]))
      (by rw [card_kostantCosetReps_lowRank.2, Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, hne01, hne02, or_self,
          not_false_eq_true]), Finset.card_pair hne12]),
    archPermInvCount_one 3,
    by rw [archPermInvCount, show ((archStrictPairs 3).filter fun p =>
          (Equiv.swap (1 : Fin 3) 2) p.2 < (Equiv.swap 1 2) p.1) = {((1 : Fin 3), 2)} by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, mem_archStrictPairs, Finset.mem_singleton,
          Prod.mk.injEq]; fin_cases a <;> fin_cases b <;> simp [Equiv.swap_apply_def],
        Finset.card_singleton],
    by unfold archPermInvCount; let w₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
       rw [show ((archStrictPairs 3).filter fun p => w₂ p.2 < w₂ p.1) =
          {((0 : Fin 3), 2), ((1 : Fin 3), 2)} by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, mem_archStrictPairs, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, w₂]
        fin_cases a <;> fin_cases b <;> simp [Equiv.swap_apply_def], Finset.card_pair (by simp)]⟩

/-- Explicit Rogawski 3-term alternating character transfer for `U(2) × U(1) ↪ U(3)`. -/
theorem archEndoscopic_transfer_U3_to_U2xU1 {K : Type*} [Field K]
    (μ : Fin 3 → ℤ) {t₁ : Fin 2 → Kˣ} {t₂ : Fin 1 → Kˣ}
    (ht : Function.Injective (archBlockTorus t₁ t₂)) :
    archEndoscopicTransferDenom t₁ t₂ * archWeylChar μ (archBlockTorus t₁ t₂) =
      archWeylChar ![μ 0 + 1, μ 1 + 1] t₁ * archWeylChar ![μ 2] t₂ -
      archWeylChar ![μ 0 + 1, μ 2] t₁ * archWeylChar ![μ 1 + 1] t₂ +
      archWeylChar ![μ 1, μ 2] t₁ * archWeylChar ![μ 0 + 2] t₂ := by
  obtain ⟨hset, hi0, hi1, hi2⟩ := rogawski_kostantCosetReps_2_1
  obtain ⟨hne01, hne02, hne12⟩ := rogawski_ne
  rw [archEndoscopic_weylChar_transfer (n₁ := 2) (n₂ := 1) μ ht, hset,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, hne01, hne02,
      or_self, not_false_eq_true]), Finset.sum_pair hne12, hi0, hi1, hi2,
    show kostantLeftWeight (n₁ := 2) (n₂ := 1) μ 1 = ![μ 0 + 1, μ 1 + 1] from funext fun i => by
      fin_cases i <;> simp [kostantLeftWeight],
    show kostantRightWeight (n₁ := 2) (n₂ := 1) μ 1 = ![μ 2] from funext fun j => by
      fin_cases j; simp [kostantRightWeight],
    show kostantLeftWeight (n₁ := 2) (n₂ := 1) μ (Equiv.swap 1 2) = ![μ 0 + 1, μ 2] from
      funext fun i => by fin_cases i <;> simp [kostantLeftWeight, Equiv.swap_apply_def]; omega,
    show kostantRightWeight (n₁ := 2) (n₂ := 1) μ (Equiv.swap 1 2) = ![μ 1 + 1] from
      funext fun j => by fin_cases j; simp [kostantRightWeight]; omega,
    show kostantLeftWeight (n₁ := 2) (n₂ := 1) μ (Equiv.swap 0 1 * Equiv.swap 1 2) =
      ![μ 1, μ 2] from funext fun i => by
        fin_cases i <;> simp [kostantLeftWeight, Equiv.swap_apply_def]; omega,
    show kostantRightWeight (n₁ := 2) (n₂ := 1) μ (Equiv.swap 0 1 * Equiv.swap 1 2) = ![μ 0 + 2]
      from funext fun j => by fin_cases j; simp [kostantRightWeight]]; ring

/-- Low-rank twisted Lefschetz isolation with Euler--Poincaré sign `(-1)^{pq}` (`+1` on
`U(1), U(2), U(3), U(2,1)`; `-1` on `U(1,1)`) for every base-change parity shift `a`. -/
theorem archTwistedLefschetz_lowRank_isolation (K : Type*) [Field K] [CharZero K]
    (a : ℤ) (μ₁ : Fin 1 → ℤ) {μ₂ : Fin 2 → ℤ} (hμ₂ : IsArchDominantWeight μ₂)
    {μ₃ : Fin 3 → ℤ} (hμ₃ : IsArchDominantWeight μ₃) :
    archTwistedLefschetzEval K 1 0 μ₁ a (archBaseChangeParam μ₁ a) = 1 ∧
      archTwistedLefschetzEval K 2 0 μ₂ a (archBaseChangeParam μ₂ a) = 1 ∧
      archTwistedLefschetzEval K 1 1 μ₂ a (archBaseChangeParam μ₂ a) = -1 ∧
      archTwistedLefschetzEval K 3 0 μ₃ a (archBaseChangeParam μ₃ a) = 1 ∧
      archTwistedLefschetzEval K 2 1 μ₃ a (archBaseChangeParam μ₃ a) = 1 := by
  have hμ₁ : IsArchDominantWeight μ₁ := fun i j _ => by fin_cases i; fin_cases j; exact le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [archTwistedLefschetzEval_eq_eulerPoincareSign_mul_trace K _ _ hμ₁ hμ₁,
      archTwistedLefschetzEval_eq_eulerPoincareSign_mul_trace K _ _ hμ₂ hμ₂,
      archTwistedLefschetzEval_eq_eulerPoincareSign_mul_trace K _ _ hμ₃ hμ₃,
      archCompactSpectralTrace_matrixCoeffTest hμ₁ hμ₁,
      archCompactSpectralTrace_matrixCoeffTest hμ₂ hμ₂,
      archCompactSpectralTrace_matrixCoeffTest hμ₃ hμ₃,
      archEulerPoincareSign, ↓reduceIte] <;> norm_num

/-- Sharpness 1: Non-dominant `μ = (0, 2)` breaks `StrictAnti λ_μ` and positivity of Weyl dim. -/
theorem sharpness_nonDominant_breaks_strictAnti_and_pos :
    let μ : Fin 2 → ℤ := ![0, 2]
    ¬IsArchDominantWeight μ ∧ ¬StrictAnti (archShiftedWeight μ) ∧ archWeylDimRat μ < 0 :=
  ⟨fun h => by have := h (show (0 : Fin 2) ≤ 1 by omega); simp at this,
   fun h => by have := h (show (0 : Fin 2) < 1 by omega)
               simp only [archShiftedWeight, archWeylRhoTwice, Matrix.cons_val_zero,
                 Matrix.cons_val_one] at this; omega,
   by rw [archWeylDimRat_lowRank.2.1]; norm_num⟩

/-- Sharpness 2: On `U(2)`, standard (`a = 0`) base change is `C`-algebraic but not `L`-algebraic,
unstable (`a = 1`) is `L`-algebraic but not `C`-algebraic, and `(λ, λ)` breaks `θ`-duality. -/
theorem sharpness_baseChangeParity_and_sign_breaks_duality :
    (archBaseChangeParam (0 : Fin 2 → ℤ) archStdBaseChangeParity).IsCAlgebraic ∧
      ¬(archBaseChangeParam (0 : Fin 2 → ℤ) archStdBaseChangeParity).IsLAlgebraic ∧
      (archBaseChangeParam (0 : Fin 2 → ℤ) archUnstableBaseChangeParity).IsLAlgebraic ∧
      ¬(archBaseChangeParam (0 : Fin 2 → ℤ) archUnstableBaseChangeParity).IsCAlgebraic ∧
      ¬(ArchHCWeightPair.mk (archShiftedWeight ![1, 0])
          (archShiftedWeight ![1, 0])).IsConjSelfDual :=
  let hl := archBaseChangeParam_laws (0 : Fin 2 → ℤ); let h2 : (0 : ℕ) < 2 := by omega
  ⟨hl.2.2.1, fun h => by rcases (hl.2.2.2.2.1 h2).mp h with ⟨k, hk⟩; omega,
   (hl.2.2.2.2.2.1 h2).mpr ⟨1, rfl⟩, hl.2.2.2.2.2.2 h2, fun h => by
    have := h 0; simp only [archShiftedWeight, archWeylRhoTwice, Matrix.cons_val_zero] at this
    omega⟩

/-- Sharpness 3: Distinct dominant weight `ν ≠ μ` gives `0` for matrix-coeff & Lefschetz trace. -/
theorem sharpness_distinctWeight_breaks_isolation (K : Type*) [Field K] [CharZero K] :
    let μ : Fin 2 → ℤ := ![1, 0]
    let ν : Fin 2 → ℤ := ![0, 0]
    IsArchDominantWeight μ ∧ IsArchDominantWeight ν ∧
      archCompactSpectralTrace (archMatrixCoeffTest K μ) ν = 0 ∧
      ∀ a : ℤ, archTwistedLefschetzEval K 2 0 μ a (archBaseChangeParam ν a) = 0 := by
  intro μ ν
  have hμ : IsArchDominantWeight μ := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [μ] at h ⊢
  have hν : IsArchDominantWeight ν := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [ν] at h ⊢
  have h0 : archCompactSpectralTrace (archMatrixCoeffTest K μ) ν = 0 := by
    rw [archCompactSpectralTrace_matrixCoeffTest hμ hν]
    exact ite_eq_right_iff.mpr fun h => by have := congrFun h 0; simp [μ, ν] at this
  exact ⟨hμ, hν, h0, fun a => (archTwistedLefschetzEval_compact_eq_trace K hμ hν a).trans h0⟩

/-- Sharpness 4: Non-minimal `swap 0 1 ∉ W^H` breaks `W^H` monotonicity and weight dominance. -/
theorem sharpness_nonMinimalPerm_breaks_kostant :
    let w : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    ¬IsKostantCosetRep 2 1 w ∧
      ¬IsArchDominantWeight (kostantLeftWeight (n₁ := 2) (n₂ := 1) (0 : Fin 3 → ℤ) w) := by
  intro w; have hw0 : w (Fin.castAdd 1 0) = 1 := Equiv.swap_apply_left (0 : Fin 3) 1
  have hw1 : w (Fin.castAdd 1 1) = 0 := Equiv.swap_apply_right (0 : Fin 3) 1
  exact ⟨fun hw => by
      have hlt := hw.1 (show (0 : Fin 2) < 1 by omega); dsimp only at hlt; rw [hw0, hw1] at hlt
      exact absurd (Fin.lt_def.mp hlt) (by norm_num),
    fun hd => by
      have hle := hd (show (0 : Fin 2) ≤ 1 by omega)
      simp only [kostantLeftWeight, hw0, hw1, Pi.zero_apply] at hle; norm_num at hle⟩

/-- Sharpness 5: Dropping torus regularity (`t = ![1, 1]`) causes `A_{δ_2}(t)` to vanish. -/
theorem sharpness_nonRegularTorus_vanishes_weylDenom (K : Type*) [Field K] :
    archWeylAlternator (archWeylStaircase 2) ![(1 : Kˣ), (1 : Kˣ)] = 0 := by
  by_contra hne
  have hinj := (archWeylAlternator_staircase_ne_zero_iff ![(1 : Kˣ), (1 : Kˣ)]).mp hne
  exact absurd (congrArg Fin.val (hinj rfl : (0 : Fin 2) = 1)) (by norm_num)

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
