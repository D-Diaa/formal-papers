/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.NumberTheory.Padics.Measure.AmiceTransform
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# `p`-Adic Measures on `ℤ_p`, Mahler–Amice Power Series, and Abstract Kummer Congruences

Canonical textbook theory of Mazur–Amice–Vélu `p`-adic measures on `ℤ_p` and `ℤ_p^×`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
compatible families `PAdicMeasure p R` on `ZMod (p ^ n)`, convolution algebra & group-ring
projections, finite-level truncations `R[X] ⧸ ((1 + X)^(p^n) - 1)`, `p`-adic Riemann integration,
Mahler–Amice isomorphism `PAdicMeasure p ℤ_[p] ≃ₐ[ℤ_[p]] ℤ_[p]⟦X⟧`, Weierstrass quotient
compatibility, logarithmic derivation `θ = (1 + X) d/dX` moment formula, abstract Kummer
congruences, closed `0`-binder realizations at `p = 3, 5, 7`, and sharp counterexamples.

## References
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer GTM 83, 1997, Ch. 7, 12.
* N. Koblitz, *`p`-adic Numbers, `p`-adic Analysis, and Zeta-Functions*, 2nd ed., GTM 58, 1984.
* P. Colmez, *Fonctions d'une variable `p`-adique*, Astérisque 330 (2010), §I–II.
-/

public section
open scoped AbstractMeasure Polynomial PowerSeries Topology
open Finset Filter

namespace PaperLib.NumberTheory.Iwasawa.PAdicMeasureInterp

/-! ### Section 1: Compatible Families, Convolution Algebra, Dirac & Sieved Measures -/
section Projections
variable {p : ℕ}
/-- The canonical reduction ring homomorphism `ZMod (p ^ (n + 1)) →+* ZMod (p ^ n)`. -/
@[expose] def projSucc (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod (p ^ n) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
/-- The canonical reduction ring homomorphism `ZMod (p ^ n) →+* ZMod (p ^ m)` for `m ≤ n`. -/
@[expose] def projLe (p : ℕ) {m n : ℕ} (hmn : m ≤ n) : ZMod (p ^ n) →+* ZMod (p ^ m) :=
  ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))
@[simp] lemma projLe_refl (n : ℕ) (a : ZMod (p ^ n)) : projLe p le_rfl a = a := by simp [projLe]
lemma projLe_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (a : ZMod (p ^ n)) :
    projLe p hkm (projLe p hmn a) = projLe p (hkm.trans hmn) a :=
  RingHom.congr_fun (ZMod.castHom_comp (pow_dvd_pow p hkm) (pow_dvd_pow p hmn)) a
lemma projSucc_eq_projLe (n : ℕ) : projSucc p n = projLe p (Nat.le_succ n) := rfl
lemma projSucc_natCast (n k : ℕ) : projSucc p n (k : ZMod (p ^ (n + 1))) = (k : ZMod (p ^ n)) := by
  simp [projSucc]
lemma projLe_natCast {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    projLe p hmn (k : ZMod (p ^ n)) = (k : ZMod (p ^ m)) := by simp [projLe]
private lemma zmod_pow_zero_eq_zero (a : ZMod (p ^ 0)) : a = 0 := by
  have hv : a.val = 0 := Nat.lt_one_iff.mp (by simpa [pow_zero] using ZMod.val_lt a)
  rw [← ZMod.natCast_zmod_val a, hv, Nat.cast_zero]
variable [NeZero p]
lemma fiber_projSucc_eq_image (n : ℕ) (a : ZMod (p ^ n)) :
    Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦ projSucc p n b = a) =
      (Finset.range p).image (fun j ↦ ((a.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1)))) := by
  have hpn : 0 < p ^ n := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) n
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  refine ⟨fun hb ↦ ?_, fun ⟨j, _, h⟩ ↦ by
    rw [← h, projSucc_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
      ZMod.natCast_zmod_val]⟩
  have hmod : b.val % p ^ n = a.val := by
    have h1 : (b.val : ZMod (p ^ n)) = a := by
      rw [← projSucc_natCast, ZMod.natCast_zmod_val]; exact hb
    have h2 := congrArg ZMod.val h1; rwa [ZMod.val_natCast] at h2
  exact ⟨b.val / p ^ n, by
      rw [Nat.div_lt_iff_lt_mul hpn, mul_comm, ← pow_succ]; exact ZMod.val_lt b,
    by rw [← hmod, mul_comm (b.val / p ^ n), Nat.mod_add_div, ZMod.natCast_zmod_val]⟩
lemma injOn_fiberLift (n : ℕ) (a : ZMod (p ^ n)) :
    Set.InjOn (fun j : ℕ ↦ ((a.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1))))
      (↑(Finset.range p) : Set ℕ) := by
  have hpn : 0 < p ^ n := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) n
  intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  have hlt : ∀ j < p, a.val + j * p ^ n < p ^ (n + 1) := fun j hj ↦ by
    calc a.val + j * p ^ n < p ^ n + j * p ^ n := Nat.add_lt_add_right (ZMod.val_lt a) _
      _ = (j + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hj
      _ = p ^ (n + 1) := by rw [pow_succ']
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (hlt j₁ hj₁), ZMod.val_natCast_of_lt (hlt j₂ hj₂)] at hv
  exact Nat.eq_of_mul_eq_mul_right hpn (Nat.add_left_cancel hv)
lemma sum_range_pow_eq_zmod {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ZMod (p ^ n) → R) :
    ∑ a ∈ Finset.range (p ^ n), f (a : ZMod (p ^ n)) = ∑ a : ZMod (p ^ n), f a :=
  Finset.sum_bij (fun a _ ↦ (a : ZMod (p ^ n))) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ h₁ _ h₂ heq ↦ by
      have h := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp h₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp h₂)] at h)
    (fun b _ ↦ ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩)
    (fun _ _ ↦ rfl)
end Projections
section MeasureCore
/-- A `p`-adic measure valued in `R`: a compatible family on the finite quotients `ZMod (p ^ n)`. -/
@[ext]
structure PAdicMeasure (p : ℕ) [NeZero p] (R : Type*) [AddCommMonoid R] where
  /-- Measure of the coset `a + p^n ℤ_p` at level `n`. -/
  level : ∀ n : ℕ, ZMod (p ^ n) → R
  /-- Projective compatibility across consecutive levels `n + 1 → n`. -/
  compat : ∀ (n : ℕ) (a : ZMod (p ^ n)),
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦ projSucc p n b = a),
      level (n + 1) b = level n a

namespace PAdicMeasure
variable {p : ℕ} [NeZero p]
section MonoidAPI
variable {R : Type*} [AddCommMonoid R]
lemma compat_sum_range (μ : PAdicMeasure p R) (n : ℕ) (a : ZMod (p ^ n)) :
    ∑ j ∈ Finset.range p, μ.level (n + 1) ((a.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1))) =
      μ.level n a := by
  rw [← μ.compat n a, fiber_projSucc_eq_image, Finset.sum_image (injOn_fiberLift n a)]
/-- Construct a `PAdicMeasure` from the explicit `Finset.range p` compatibility relation. -/
@[expose] def ofSumRange (level : ∀ n : ℕ, ZMod (p ^ n) → R)
    (hcompat : ∀ (n : ℕ) (a : ZMod (p ^ n)),
      ∑ j ∈ Finset.range p, level (n + 1) ((a.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1))) =
        level n a) : PAdicMeasure p R where
  level := level
  compat n a := by
    rw [fiber_projSucc_eq_image, Finset.sum_image (injOn_fiberLift n a)]; exact hcompat n a
lemma compat_le (μ : PAdicMeasure p R) {m n : ℕ} (hmn : m ≤ n) (a : ZMod (p ^ m)) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ n) ↦ projLe p hmn b = a), μ.level n b =
      μ.level m a := by
  induction n, hmn using Nat.le_induction with
  | base => simp only [projLe_refl]; rw [Finset.filter_eq' Finset.univ a]; simp
  | succ k hmk ih =>
    rw [← ih, ← Finset.sum_fiberwise_of_maps_to (g := projSucc p k)
      (t := Finset.univ.filter (fun c : ZMod (p ^ k) ↦ projLe p hmk c = a))
      (fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rw [projSucc_eq_projLe, projLe_comp hmk (Nat.le_succ k), hb])]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [← μ.compat k c]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨fun h ↦ h.2, fun hb ↦
      ⟨by rw [← projLe_comp hmk (Nat.le_succ k), ← projSucc_eq_projLe, hb, hc], hb⟩⟩
/-- Total mass `μ(ℤ_p) = μ_0(0)`. -/
@[expose] def totalMass (μ : PAdicMeasure p R) : R := μ.level 0 0
lemma sum_level_eq_totalMass (μ : PAdicMeasure p R) (n : ℕ) :
    ∑ a : ZMod (p ^ n), μ.level n a = μ.totalMass := by
  have h := μ.compat_le (Nat.zero_le n) (0 : ZMod (p ^ 0))
  have hall : Finset.univ.filter (fun b : ZMod (p ^ n) ↦ projLe p (Nat.zero_le n) b = 0) =
      Finset.univ := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod_pow_zero_eq_zero _
  rwa [hall] at h
instance instZero : Zero (PAdicMeasure p R) := ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ by simp⟩⟩
instance instAdd : Add (PAdicMeasure p R) :=
  ⟨fun μ ν ↦ ⟨fun n a ↦ μ.level n a + ν.level n a, fun n a ↦ by
    rw [Finset.sum_add_distrib, μ.compat, ν.compat]⟩⟩
instance instSMul {S : Type*} [Monoid S] [DistribMulAction S R] : SMul S (PAdicMeasure p R) :=
  ⟨fun r μ ↦ ⟨fun n a ↦ r • μ.level n a, fun n a ↦ by rw [← Finset.smul_sum, μ.compat]⟩⟩
@[simp] lemma zero_level (n : ℕ) (a : ZMod (p ^ n)) : (0 : PAdicMeasure p R).level n a = 0 := rfl
@[simp] lemma add_level (μ ν : PAdicMeasure p R) (n : ℕ) (a : ZMod (p ^ n)) :
    (μ + ν).level n a = μ.level n a + ν.level n a := rfl
@[simp] lemma smul_level {S : Type*} [Monoid S] [DistribMulAction S R]
    (r : S) (μ : PAdicMeasure p R) (n : ℕ) (a : ZMod (p ^ n)) :
    (r • μ).level n a = r • μ.level n a := rfl
instance instAddCommMonoid : AddCommMonoid (PAdicMeasure p R) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  nsmul := (· • ·)
  nsmul_zero _ := by ext; simp
  nsmul_succ _ _ := by ext; simp [succ_nsmul]
@[simp] lemma totalMass_zero : (0 : PAdicMeasure p R).totalMass = 0 := rfl
@[simp] lemma totalMass_add (μ ν : PAdicMeasure p R) :
    (μ + ν).totalMass = μ.totalMass + ν.totalMass := rfl
@[simp] lemma totalMass_smul {S : Type*} [Monoid S] [DistribMulAction S R]
    (r : S) (μ : PAdicMeasure p R) : (r • μ).totalMass = r • μ.totalMass := rfl
private lemma compat_ite_zero (r : R) (n : ℕ) (a : ZMod (p ^ n)) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦ projSucc p n b = a),
      (if b = 0 then r else 0) = if a = 0 then r else 0 := by
  rw [Finset.sum_ite_eq']; by_cases ha : a = 0 <;> simp [ha, eq_comm]
end MonoidAPI
section GroupAPI
variable {R : Type*} [AddCommGroup R]
instance instNeg : Neg (PAdicMeasure p R) :=
  ⟨fun μ ↦ ⟨fun n a ↦ -μ.level n a, fun n a ↦ by rw [Finset.sum_neg_distrib, μ.compat]⟩⟩
instance instSub : Sub (PAdicMeasure p R) :=
  ⟨fun μ ν ↦ ⟨fun n a ↦ μ.level n a - ν.level n a, fun n a ↦ by
    rw [Finset.sum_sub_distrib, μ.compat, ν.compat]⟩⟩
@[simp] lemma neg_level (μ : PAdicMeasure p R) (n : ℕ) (a : ZMod (p ^ n)) :
    (-μ).level n a = -μ.level n a := rfl
@[simp] lemma sub_level (μ ν : PAdicMeasure p R) (n : ℕ) (a : ZMod (p ^ n)) :
    (μ - ν).level n a = μ.level n a - ν.level n a := rfl
instance instAddCommGroup : AddCommGroup (PAdicMeasure p R) where
  zsmul := (· • ·)
  zsmul_zero' _ := by ext; simp
  zsmul_succ' _ _ := by ext; simp [add_zsmul]
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  neg_add_cancel _ := by ext; simp
end GroupAPI
section RingAPI
variable {R : Type*} [CommRing R]
instance instModule : Module R (PAdicMeasure p R) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp
instance instOne : One (PAdicMeasure p R) :=
  ⟨⟨fun _ a ↦ if a = 0 then 1 else 0, by exact compat_ite_zero 1⟩⟩
instance instMul : Mul (PAdicMeasure p R) where
  mul μ ν :=
    ⟨fun n c ↦ ∑ a : ZMod (p ^ n), μ.level n a * ν.level n (c - a), fun n c ↦ by
      rw [Finset.sum_comm]
      have hreidx :
          ∑ a' : ZMod (p ^ (n + 1)),
            ∑ c' ∈ Finset.univ.filter (fun c' : ZMod (p ^ (n + 1)) ↦ projSucc p n c' = c),
              μ.level (n + 1) a' * ν.level (n + 1) (c' - a') =
          ∑ a' : ZMod (p ^ (n + 1)), μ.level (n + 1) a' *
            ν.level n (c - projSucc p n a') :=
        Finset.sum_congr rfl fun a' _ ↦ by
          rw [← Finset.mul_sum, ← ν.compat n (c - projSucc p n a')]; congr 1
          exact Finset.sum_bij (fun c' _ ↦ c' - a')
            (fun _ hc' ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢; rw [map_sub, hc'])
            (fun _ _ _ _ h ↦ sub_left_inj.mp h)
            (fun b' hb' ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
              exact ⟨b' + a', by simp [map_add, hb'], add_sub_cancel_right b' a'⟩)
            (fun _ _ ↦ rfl)
      rw [hreidx, ← Finset.sum_fiberwise_of_maps_to (g := projSucc p n) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← μ.compat n a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' ha' ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'; rw [ha']⟩
@[simp] lemma one_level (n : ℕ) (a : ZMod (p ^ n)) :
    (1 : PAdicMeasure p R).level n a = if a = 0 then 1 else 0 := rfl
lemma mul_level (μ ν : PAdicMeasure p R) (n : ℕ) (c : ZMod (p ^ n)) :
    (μ * ν).level n c = ∑ a : ZMod (p ^ n), μ.level n a * ν.level n (c - a) := rfl
@[simp] lemma totalMass_one : (1 : PAdicMeasure p R).totalMass = 1 := by
  simp only [totalMass, one_level, ↓reduceIte]
/-- Convolution `CommRing` structure on `PAdicMeasure p R`. -/
instance instCommRing : CommRing (PAdicMeasure p R) where
  left_distrib _ _ _ := by ext n c; simp [mul_level, mul_add, Finset.sum_add_distrib]
  right_distrib _ _ _ := by ext n c; simp [mul_level, add_mul, Finset.sum_add_distrib]
  zero_mul _ := by ext n c; simp [mul_level]
  mul_zero _ := by ext n c; simp [mul_level]
  one_mul ν := by ext n c; simp [mul_level, ite_mul]
  mul_one μ := by ext n c; simp [mul_level, mul_ite, sub_eq_zero]
  mul_comm μ ν := by
    ext n c; exact Finset.sum_bij (fun a _ ↦ c - a) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ sub_right_inj.mp h)
      (fun b _ ↦ ⟨c - b, Finset.mem_univ _, sub_sub_cancel c b⟩)
      (fun _ _ ↦ by rw [sub_sub_cancel, mul_comm])
  mul_assoc μ ν ρ := by
    ext n c; simp only [mul_level, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦
      Finset.sum_bij (fun b _ ↦ b - a) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ sub_left_inj.mp h)
        (fun d _ ↦ ⟨d + a, Finset.mem_univ _, add_sub_cancel_right d a⟩)
        (fun _ _ ↦ by rw [mul_assoc, sub_sub, add_sub_cancel])
  natCast n := ⟨fun _ a ↦ if a = 0 then (n : R) else 0, by exact compat_ite_zero _⟩
  natCast_zero := by ext _ a; by_cases ha : a = 0 <;> simp [ha]
  natCast_succ n := by ext _ a; by_cases ha : a = 0 <;> simp [ha]
  intCast z := ⟨fun _ a ↦ if a = 0 then (z : R) else 0, by exact compat_ite_zero _⟩
  intCast_ofNat n := by
    ext _ a; change (if a = 0 then ((n : ℤ) : R) else 0) = if a = 0 then (n : R) else 0; simp
  intCast_negSucc n := by
    ext _ a; change (if a = 0 then _ else 0) = -(if a = 0 then _ else 0); split_ifs <;> simp
instance instAlgebra : Algebra R (PAdicMeasure p R) where
  algebraMap :=
    { toFun r := ⟨fun _ a ↦ if a = 0 then r else 0, by exact compat_ite_zero r⟩
      map_one' := rfl
      map_mul' r s := by ext n c; simp [mul_level, ite_mul, sub_eq_zero]
      map_zero' := by ext _ a; simp
      map_add' r s := by ext _ a; by_cases ha : a = 0 <;> simp [ha] }
  smul := (· • ·)
  commutes' _ _ := mul_comm _ _
  smul_def' r μ := by ext n c; simp [mul_level, ite_mul]
@[simp] lemma algebraMap_level (r : R) (n : ℕ) (a : ZMod (p ^ n)) :
    (algebraMap R (PAdicMeasure p R) r).level n a = if a = 0 then r else 0 := rfl
private lemma coeff_sum_single (n : ℕ) (f : ZMod (p ^ n) → R) (a : ZMod (p ^ n)) :
    (∑ x : ZMod (p ^ n), AddMonoidAlgebra.single x (f x)).coeff a = f a := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
/-- The level-`n` `R`-algebra projection `PAdicMeasure p R →ₐ[R] R[ZMod (p ^ n)]`. -/
@[expose] noncomputable def toGroupRing (n : ℕ) :
    PAdicMeasure p R →ₐ[R] AddMonoidAlgebra R (ZMod (p ^ n)) where
  toFun μ := ∑ a : ZMod (p ^ n), AddMonoidAlgebra.single a (μ.level n a)
  map_one' := by
    rw [AddMonoidAlgebra.one_def, Finset.sum_eq_single (0 : ZMod (p ^ n))]
    · simp
    · intro _ _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_mul' μ ν := by
    ext c
    rw [coeff_sum_single, mul_level, AddMonoidAlgebra.coeff_mul,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coeff_sum_single, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_eq_single (c - a)]
    · simp only [add_sub_cancel, ↓reduceIte]; rw [coeff_sum_single]
    · intro _ _ hba; simp [show a + _ ≠ c from fun h ↦ hba (eq_sub_of_add_eq' h)]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  map_zero' := by simp
  map_add' _ _ := by simp [AddMonoidAlgebra.single_add, Finset.sum_add_distrib]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one (A := AddMonoidAlgebra R (ZMod (p ^ n))),
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
      Finset.sum_eq_single (0 : ZMod (p ^ n))]
    · simp
    · intro _ _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
lemma coeff_toGroupRing (μ : PAdicMeasure p R) (n : ℕ) (a : ZMod (p ^ n)) :
    (toGroupRing n μ).coeff a = μ.level n a := coeff_sum_single n (μ.level n) a
/-- Compatibility of `toGroupRing` with the projections `R[ZMod (p^{n+1})] → R[ZMod (p^n)]`. -/
lemma mapDomain_toGroupRing (μ : PAdicMeasure p R) (n : ℕ) :
    AddMonoidAlgebra.mapDomainAlgHom R R (projSucc p n).toAddMonoidHom (toGroupRing (n + 1) μ) =
      toGroupRing n μ := by
  ext a; rw [coeff_toGroupRing]
  change (AddMonoidAlgebra.mapDomainAlgHom R R (projSucc p n).toAddMonoidHom
      (∑ b : ZMod (p ^ (n + 1)), AddMonoidAlgebra.single b (μ.level (n + 1) b))).coeff a =
    μ.level n a
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, ← μ.compat n a,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; rfl
lemma ext_toGroupRing {μ ν : PAdicMeasure p R}
    (h : ∀ n : ℕ, toGroupRing n μ = toGroupRing n ν) : μ = ν := by
  ext n a; simpa [coeff_toGroupRing] using congrArg (fun f ↦ f.coeff a) (h n)
/-- Total mass is an `R`-algebra homomorphism `PAdicMeasure p R →ₐ[R] R`. -/
@[expose] def totalMassAlgHom : PAdicMeasure p R →ₐ[R] R where
  toFun := totalMass
  map_one' := totalMass_one
  map_mul' μ ν := by
    simp only [totalMass, mul_level]; rw [Finset.sum_eq_single (0 : ZMod (p ^ 0))]
    · simp only [sub_zero]
    · intro a _ ha; exact absurd (zmod_pow_zero_eq_zero a) ha
    · intro h; exact absurd (Finset.mem_univ 0) h
  map_zero' := totalMass_zero
  map_add' := totalMass_add
  commutes' _ := by simp only [totalMass, algebraMap_level, ↓reduceIte]; rfl
/-- Sieved measure `μ^*`: for general `[NeZero p]`, zeroes residues `a ≡ 0 (mod p)` at levels
`n ≥ 1`; when `p` is prime, this is exact restriction of `μ` to the unit group `ℤ_p^×`. -/
@[expose] def sieve (μ : PAdicMeasure p R) : PAdicMeasure p R where
  level n a := match n with
    | 0 => ∑ b : ZMod (p ^ 1), if b = 0 then 0 else μ.level 1 b
    | n + 1 => if projLe p (Nat.succ_le_succ (Nat.zero_le n)) a = 0 then 0 else μ.level (n + 1) a
  compat n a := by
    cases n with
    | zero =>
      simp only [projLe_refl]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [zmod_pow_zero_eq_zero a, zmod_pow_zero_eq_zero (projSucc p 0 b)]
    | succ n =>
      have hproj : ∀ b : ZMod (p ^ (n + 2)), projSucc p (n + 1) b = a →
          projLe p (Nat.succ_le_succ (Nat.zero_le (n + 1))) b =
            projLe p (Nat.succ_le_succ (Nat.zero_le n)) a := fun b hb ↦ by
        rw [← projLe_comp (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_succ (n + 1)),
          ← projSucc_eq_projLe, hb]
      by_cases ha : projLe p (Nat.succ_le_succ (Nat.zero_le n)) a = 0
      · simp only [ha, ↓reduceIte]; refine Finset.sum_eq_zero fun b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; simp [hproj b hb, ha]
      · simp only [ha, ↓reduceIte]; rw [← μ.compat (n + 1) a]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; simp [hproj b hb, ha]
lemma sieve_level_succ (μ : PAdicMeasure p R) (n : ℕ) (a : ZMod (p ^ (n + 1))) :
    μ.sieve.level (n + 1) a =
      if projLe p (Nat.succ_le_succ (Nat.zero_le n)) a = 0 then 0 else μ.level (n + 1) a := rfl
lemma sieve_level_zero (μ : PAdicMeasure p R) (a : ZMod (p ^ 0)) :
    μ.sieve.level 0 a = ∑ b : ZMod (p ^ 1), if b = 0 then 0 else μ.level 1 b := rfl
lemma sieve_zero : (0 : PAdicMeasure p R).sieve = 0 := by
  ext n a; cases n <;> simp [sieve_level_zero, sieve_level_succ]
lemma sieve_add (μ ν : PAdicMeasure p R) : (μ + ν).sieve = μ.sieve + ν.sieve := by
  ext n a; cases n with
  | zero => simp only [add_level, sieve_level_zero, ← Finset.sum_add_distrib]; exact
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  | succ _ => simp only [sieve_level_succ, add_level]; split_ifs <;> simp
lemma sieve_smul (r : R) (μ : PAdicMeasure p R) : (r • μ).sieve = r • μ.sieve := by
  ext n a; cases n with
  | zero => simp only [smul_level, sieve_level_zero, Finset.smul_sum]; exact
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  | succ _ => simp only [sieve_level_succ, smul_level]; split_ifs <;> simp
lemma sieve_sieve (μ : PAdicMeasure p R) : μ.sieve.sieve = μ.sieve := by
  ext n a; cases n with
  | zero => simp only [sieve_level_zero]; refine Finset.sum_congr rfl fun b _ ↦ ?_
            have h1 := sieve_level_succ μ 0 b; simp only [projLe_refl] at h1
            by_cases hb : b = 0 <;> simp [hb, h1]
  | succ _ => simp only [sieve_level_succ]; split_ifs <;> rfl
end RingAPI
section Dirac
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
/-- The Dirac measure `δ_x` at `x : ℤ_[p]` with values in `R`. -/
@[expose] noncomputable def dirac (x : ℤ_[p]) : PAdicMeasure p R where
  level n a := if PadicInt.toZModPow n x = a then 1 else 0
  compat n a := by
    have hc : projSucc p n (PadicInt.toZModPow (n + 1) x) = PadicInt.toZModPow n x :=
      PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) x
    rw [Finset.sum_ite_eq]; by_cases ha : PadicInt.toZModPow n x = a <;> simp [hc, ha]
lemma dirac_level (x : ℤ_[p]) (n : ℕ) (a : ZMod (p ^ n)) :
    (dirac (R := R) x).level n a = if PadicInt.toZModPow n x = a then 1 else 0 := rfl
lemma dirac_zero : dirac (R := R) (0 : ℤ_[p]) = 1 := by ext n a; simp [dirac_level, eq_comm]
lemma dirac_add (x y : ℤ_[p]) : dirac (R := R) (x + y) = dirac x * dirac y := by
  ext n c; simp only [dirac_level, mul_level, map_add, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
  by_cases h : PadicInt.toZModPow n x + PadicInt.toZModPow n y = c
  · simp [eq_sub_of_add_eq' h]
  · simp [h, show PadicInt.toZModPow n y ≠ c - PadicInt.toZModPow n x from
      fun heq ↦ h (by rw [heq, add_sub_cancel])]
lemma dirac_natCast (k : ℕ) : dirac (R := R) (k : ℤ_[p]) = dirac (R := R) (1 : ℤ_[p]) ^ k := by
  induction k with
  | zero => simp [dirac_zero]
  | succ k ih => rw [Nat.cast_succ, dirac_add, ih, pow_succ]
lemma sieve_dirac_of_not_dvd {x : ℤ_[p]} (hx : ¬ ((p : ℤ_[p]) ∣ x)) :
    (dirac (R := R) x).sieve = dirac x := by
  have hx1 : PadicInt.toZModPow 1 x ≠ 0 := fun h0 ↦ hx (Ideal.mem_span_singleton.mp <| by
    rw [← pow_one (p : ℤ_[p]), ← PadicInt.ker_toZModPow]; exact h0)
  ext n a; cases n with
  | zero =>
    rw [sieve_level_zero, dirac_level, zmod_pow_zero_eq_zero a,
      zmod_pow_zero_eq_zero (PadicInt.toZModPow 0 x), Finset.sum_eq_single (PadicInt.toZModPow 1 x)]
    · simp only [hx1, ↓reduceIte, dirac_level]
    · intro b _ hb; by_cases hb0 : b = 0 <;> simp [hb0, dirac_level, hb.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n =>
    rw [sieve_level_succ, dirac_level]; by_cases h : PadicInt.toZModPow (n + 1) x = a
    · subst h; have hproj := PadicInt.cast_toZModPow 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) x
      change (if projLe p _ _ = 0 then _ else _) = _; simp [projLe, hproj, hx1]
    · simp [h]
lemma sieve_dirac_of_dvd {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x) : (dirac (R := R) x).sieve = 0 := by
  have hx1 : PadicInt.toZModPow 1 x = 0 := by
    change x ∈ RingHom.ker (PadicInt.toZModPow 1)
    rwa [PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]
  ext n a; cases n with
  | zero =>
    rw [sieve_level_zero, zero_level]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b = 0 <;> simp [hb, dirac_level, hx1, Ne.symm]
  | succ n =>
    rw [sieve_level_succ, zero_level, dirac_level]; split_ifs with h1 h2
    · rfl
    · exfalso; have hproj := PadicInt.cast_toZModPow 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) x
      rw [h2, hx1] at hproj; exact h1 hproj
    · rfl
end Dirac
end PAdicMeasure
end MeasureCore

/-! ### Section 2: Finite-Level Polynomial Truncations `R[X] / ((1 + X)^(p^n) - 1)` -/
section FiniteTruncations
/-- The level-`n` truncation polynomial `(1 + X)^{p^n} - 1 ∈ R[X]`. -/
@[expose] noncomputable def cyclotomicTruncPoly (p n : ℕ) (R : Type*) [CommRing R] : R[X] :=
  (1 + Polynomial.X) ^ (p ^ n) - 1
/-- Canonical `R`-algebra isomorphism `R[ZMod (p^n)] ≃ₐ[R] R[X] ⧸ ((1 + X)^(p^n) - 1)`. -/
@[expose] noncomputable def groupRingEquivQuot (p n : ℕ) [NeZero p] (R : Type*) [CommRing R] :
    AddMonoidAlgebra R (ZMod (p ^ n)) ≃ₐ[R] R[X] ⧸ Ideal.span {cyclotomicTruncPoly p n R} := by
  let I : Ideal R[X] := Ideal.span {cyclotomicTruncPoly p n R}
  let u : R[X] ⧸ I := Ideal.Quotient.mk I (1 + Polynomial.X)
  have hu : u ^ (p ^ n) = 1 := by
    change Ideal.Quotient.mk I ((1 + Polynomial.X) ^ (p ^ n)) = Ideal.Quotient.mk I 1
    rw [Ideal.Quotient.eq]; exact Ideal.subset_span (Set.mem_singleton _)
  let φ : Multiplicative (ZMod (p ^ n)) →* (R[X] ⧸ I) :=
    { toFun := fun a ↦ u ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul, ZMod.val_add]
        set k := (Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val
        rw [← pow_add, ← one_mul (u ^ (k % p ^ n)), ← one_pow (k / p ^ n), ← hu, ← pow_mul,
          ← pow_add, Nat.div_add_mod] }
  let fwd := AddMonoidAlgebra.lift R (R[X] ⧸ I) (ZMod (p ^ n)) φ
  let t : AddMonoidAlgebra R (ZMod (p ^ n)) :=
    AddMonoidAlgebra.single (1 : ZMod (p ^ n)) (1 : R) - 1
  let evalT : R[X] →ₐ[R] AddMonoidAlgebra R (ZMod (p ^ n)) := Polynomial.aeval t
  let bwd := Ideal.Quotient.liftₐ I evalT fun f hf ↦ by
    rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
    rw [map_mul, show evalT (cyclotomicTruncPoly p n R) = 0 by
      simp only [evalT, cyclotomicTruncPoly, map_sub, map_pow, map_add, map_one,
        Polynomial.aeval_X, t, add_sub_cancel]
      rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self]
      exact sub_self 1, zero_mul]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.algHom_ext; apply Polynomial.algHom_ext
    change fwd (evalT Polynomial.X) = Ideal.Quotient.mk I Polynomial.X
    simp only [evalT, Polynomial.aeval_X, t, map_sub, map_one]
    have hfwd1 : fwd (AddMonoidAlgebra.single (1 : ZMod (p ^ n)) (1 : R)) = u := by
      simp only [fwd, AddMonoidAlgebra.lift_single, one_smul, φ, MonoidHom.coe_mk, OneHom.coe_mk,
        toAdd_ofAdd]
      by_cases h1 : p ^ n = 1
      · have hv0 : (1 : ZMod (p ^ n)).val = 0 :=
          Nat.lt_one_iff.mp (by simpa [h1] using ZMod.val_lt (1 : ZMod (p ^ n)))
        rw [hv0, pow_zero]; simpa [h1] using hu.symm
      · have : Fact (1 < p ^ n) :=
          ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne (p ^ n), h1⟩⟩
        rw [ZMod.val_one, pow_one]
    rw [hfwd1]; change Ideal.Quotient.mk I (1 + Polynomial.X) - Ideal.Quotient.mk I 1 = _
    rw [← map_sub, add_sub_cancel_left]
  · apply AddMonoidAlgebra.algHom_ext'
    · apply MonoidHom.ext; intro a
      change bwd (fwd (AddMonoidAlgebra.single (Multiplicative.toAdd a) (1 : R))) = _
      rw [show fwd (AddMonoidAlgebra.single (Multiplicative.toAdd a) (1 : R)) =
        u ^ (Multiplicative.toAdd a).val by simp [fwd, AddMonoidAlgebra.lift_single, φ]]
      change evalT ((1 + Polynomial.X) ^ (Multiplicative.toAdd a).val) = _
      simp only [evalT, map_pow, map_add, map_one, Polynomial.aeval_X, t, add_sub_cancel]
      rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
    · apply AlgHom.ext; intro r
      change bwd (fwd (AddMonoidAlgebra.single 0 r)) = AddMonoidAlgebra.single 0 r
      rw [show AddMonoidAlgebra.single (0 : ZMod (p ^ n)) r = algebraMap R _ r by
        rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
          smul_eq_mul, mul_one], AlgHom.commutes, AlgHom.commutes]
theorem groupRingEquivQuot_single (p n : ℕ) [NeZero p] (R : Type*) [CommRing R]
    (a : ZMod (p ^ n)) (r : R) :
    groupRingEquivQuot p n R (AddMonoidAlgebra.single a r) =
      Ideal.Quotient.mk (Ideal.span {cyclotomicTruncPoly p n R})
        (Polynomial.C r * (1 + Polynomial.X) ^ a.val) := by
  rw [show AddMonoidAlgebra.single a r = r • AddMonoidAlgebra.single a (1 : R) by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul,
    show groupRingEquivQuot p n R (AddMonoidAlgebra.single a (1 : R)) =
      (Ideal.Quotient.mk (Ideal.span {cyclotomicTruncPoly p n R}) (1 + Polynomial.X)) ^ a.val by
      simp [groupRingEquivQuot, AddMonoidAlgebra.lift_single],
    ← map_pow]
  change r • Ideal.Quotient.mkₐ R (Ideal.span {cyclotomicTruncPoly p n R})
    ((1 + Polynomial.X) ^ a.val) = Ideal.Quotient.mkₐ R _ _
  rw [← map_smul, Polynomial.smul_eq_C_mul]
variable {p : ℕ} [NeZero p] {R : Type*} [CommRing R]
/-- The level-`n` polynomial transform `∑_{a=0}^{p^n - 1} μ_n(a) (1 + X)^a ∈ R[X]`. -/
@[expose] noncomputable def levelPoly (μ : PAdicMeasure p R) (n : ℕ) : R[X] :=
  ∑ a ∈ Finset.range (p ^ n), Polynomial.C (μ.level n (a : ZMod (p ^ n))) * (1 + Polynomial.X) ^ a
/-- The `k`-th coefficient of `levelPoly μ n` is `∑_{a < p^n} C(a, k) μ_n(a)`. -/
theorem coeff_levelPoly (μ : PAdicMeasure p R) (n k : ℕ) :
    (levelPoly μ n).coeff k =
      ∑ a ∈ Finset.range (p ^ n), (a.choose k : R) * μ.level n (a : ZMod (p ^ n)) := by
  rw [levelPoly, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  have hbin : ((1 + Polynomial.X : R[X]) ^ a).coeff k = (a.choose k : R) := by
    rw [add_comm, add_pow, ← Polynomial.lcoeff_apply, map_sum]
    simp only [one_pow, mul_one, Polynomial.lcoeff_apply, ← Polynomial.C_eq_natCast,
      Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    by_cases hka : k ≤ a
    · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hka)]
    · simp [show k ∉ Finset.range (a + 1) from
        fun h ↦ hka (Nat.lt_succ_iff.mp (Finset.mem_range.mp h)),
        Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hka)]
  rw [hbin, mul_comm]
theorem groupRingEquivQuot_toGroupRing (μ : PAdicMeasure p R) (n : ℕ) :
    groupRingEquivQuot p n R (PAdicMeasure.toGroupRing n μ) =
      Ideal.Quotient.mk (Ideal.span {cyclotomicTruncPoly p n R}) (levelPoly μ n) := by
  change groupRingEquivQuot p n R
      (∑ a : ZMod (p ^ n), AddMonoidAlgebra.single a (μ.level n a)) = _
  rw [map_sum, levelPoly, map_sum, ← sum_range_pow_eq_zmod n]
  exact Finset.sum_congr rfl fun a ha ↦ by
    rw [groupRingEquivQuot_single, ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)]
theorem mk_levelPoly_mul (μ ν : PAdicMeasure p R) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {cyclotomicTruncPoly p n R}) (levelPoly (μ * ν) n) =
      Ideal.Quotient.mk (Ideal.span {cyclotomicTruncPoly p n R}) (levelPoly μ n) *
      Ideal.Quotient.mk (Ideal.span {cyclotomicTruncPoly p n R}) (levelPoly ν n) := by
  rw [← groupRingEquivQuot_toGroupRing, ← groupRingEquivQuot_toGroupRing,
    ← groupRingEquivQuot_toGroupRing, map_mul, map_mul]
/-- Projective compatibility: `levelPoly μ (n + 1) ≡ levelPoly μ n` mod `(1 + X)^(p^n) - 1`. -/
theorem mk_levelPoly_succ (μ : PAdicMeasure p R) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {cyclotomicTruncPoly p n R}) (levelPoly μ (n + 1)) =
      Ideal.Quotient.mk (Ideal.span {cyclotomicTruncPoly p n R}) (levelPoly μ n) := by
  let q := Ideal.Quotient.mk (Ideal.span {cyclotomicTruncPoly p n R})
  have hu : q ((1 + Polynomial.X) ^ (p ^ n)) = 1 := by
    change q ((1 + Polynomial.X) ^ (p ^ n)) = q 1
    rw [Ideal.Quotient.eq]; exact Ideal.subset_span (Set.mem_singleton _)
  have hpow : ∀ a j, q ((1 + Polynomial.X) ^ (a + j * p ^ n)) = q ((1 + Polynomial.X) ^ a) :=
    fun a j ↦ by
      rw [pow_add, mul_comm j, pow_mul, map_mul, map_pow q ((1 + Polynomial.X) ^ (p ^ n)) j,
        hu, one_pow, mul_one]
  change q (levelPoly μ (n + 1)) = q (levelPoly μ n); simp only [levelPoly, map_sum]
  have hrew : ∀ k, ∑ a ∈ Finset.range (p ^ k),
      q (Polynomial.C (μ.level k (a : ZMod (p ^ k))) * (1 + Polynomial.X) ^ a) =
      ∑ b : ZMod (p ^ k), q (Polynomial.C (μ.level k b) * (1 + Polynomial.X) ^ b.val) := fun k ↦ by
    rw [← sum_range_pow_eq_zmod k]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)]
  rw [hrew (n + 1), hrew n, ← Finset.sum_fiberwise_of_maps_to (g := projSucc p n) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fiber_projSucc_eq_image, Finset.sum_image (injOn_fiberLift n a)]
  have hterm : ∑ j ∈ Finset.range p,
      q (Polynomial.C (μ.level (n + 1) ((a.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1)))) *
        (1 + Polynomial.X) ^ ((a.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1))).val) =
      ∑ j ∈ Finset.range p, q (Polynomial.C (μ.level (n + 1)
        ((a.val + j * p ^ n : ℕ) : ZMod (p ^ (n + 1))))) * q ((1 + Polynomial.X) ^ a.val) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hlt : a.val + j * p ^ n < p ^ (n + 1) := by
        calc a.val + j * p ^ n < p ^ n + j * p ^ n := Nat.add_lt_add_right (ZMod.val_lt a) _
          _ = (j + 1) * p ^ n := by ring
          _ ≤ p * p ^ n := Nat.mul_le_mul_right _ (Finset.mem_range.mp hj)
          _ = p ^ (n + 1) := by rw [pow_succ']
      rw [ZMod.val_natCast_of_lt hlt, map_mul, hpow]
  rw [hterm, ← Finset.sum_mul, ← map_sum, ← map_sum, μ.compat_sum_range n a, map_mul]
end FiniteTruncations

/-! ### Section 3: `p`-Adic Riemann Integration & Equivalence with Abstract Measures -/
section PadicIntegration
variable {p : ℕ} [hp : Fact p.Prime]
/-- Continuous additive-to-multiplicative homeomorphism `ℤ_[p] → Multiplicative ℤ_[p]`. -/
@[expose] noncomputable def ofAddCont : C(ℤ_[p], Multiplicative ℤ_[p]) :=
  ⟨Homeomorph.ofAdd, Homeomorph.ofAdd.continuous⟩
/-- Continuous multiplicative-to-additive homeomorphism `Multiplicative ℤ_[p] → ℤ_[p]`. -/
@[expose] noncomputable def toAddCont : C(Multiplicative ℤ_[p], ℤ_[p]) :=
  ⟨Homeomorph.ofAdd.symm, Homeomorph.ofAdd.symm.continuous⟩
private lemma toZModPow_eq_of_pow_dvd_sub {n : ℕ} {x y : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ n ∣ x - y) : PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  rw [← sub_eq_zero, ← map_sub]
  change x - y ∈ RingHom.ker (PadicInt.toZModPow n)
  rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
private lemma toZModPow_eq_appr (n : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow n x = (x.appr n : ZMod (p ^ n)) := by
  rw [← map_natCast (PadicInt.toZModPow n)]
  exact toZModPow_eq_of_pow_dvd_sub (Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x))
private lemma toZModPow_ne_of_ne_appr {n a : ℕ} {x : ℤ_[p]} (ha : a < p ^ n)
    (hne : a ≠ x.appr n) : PadicInt.toZModPow n x ≠ (a : ZMod (p ^ n)) := fun heq ↦ by
  rw [toZModPow_eq_appr] at heq; have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (PadicInt.appr_lt x n), ZMod.val_natCast_of_lt ha] at hval
  exact hne hval.symm
private lemma tendsto_appr (x : ℤ_[p]) : Tendsto (fun n ↦ (x.appr n : ℤ_[p])) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm, norm_sub_rev]
  exact (((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (PadicInt.appr_spec n x)).trans
    (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega))).trans_lt hN
/-- Continuous indicator function of the coset ball `{x : ℤ_[p] | toZModPow n x = a}`. -/
@[expose] noncomputable def indicatorBall (n : ℕ) (a : ZMod (p ^ n)) : C(ℤ_[p], ℤ_[p]) where
  toFun x := if PadicInt.toZModPow n x = a then 1 else 0
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨(p : ℝ) ^ (-(n : ℤ)), zpow_pos (by exact_mod_cast hp.out.pos) _, fun y hy ↦ ?_⟩
    have hle : ‖y - x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := (by simpa [dist_eq_norm] using hy : _ < _).le
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at hle
    simp [toZModPow_eq_of_pow_dvd_sub hle, hε]
@[simp] lemma indicatorBall_apply (n : ℕ) (a : ZMod (p ^ n)) (x : ℤ_[p]) :
    indicatorBall n a x = if PadicInt.toZModPow n x = a then 1 else 0 := rfl
/-- Continuous indicator function of the unit group `ℤ_p^× ⊂ ℤ_p`. -/
@[expose] noncomputable def unitIndicator : C(ℤ_[p], ℤ_[p]) :=
  1 - indicatorBall 1 (0 : ZMod (p ^ 1))
lemma unitIndicator_apply (x : ℤ_[p]) :
    unitIndicator x = if PadicInt.toZModPow 1 x = 0 then 0 else 1 := by
  simp only [unitIndicator, ContinuousMap.sub_apply, ContinuousMap.one_apply, indicatorBall_apply]
  split_ifs <;> simp
lemma unitIndicator_apply_of_not_dvd {x : ℤ_[p]} (hx : ¬ ((p : ℤ_[p]) ∣ x)) :
    unitIndicator x = 1 := by
  have hne : PadicInt.toZModPow 1 x ≠ 0 := fun h0 ↦ hx (Ideal.mem_span_singleton.mp <| by
    rw [← pow_one (p : ℤ_[p]), ← PadicInt.ker_toZModPow]; exact h0)
  simp [unitIndicator_apply, hne]
lemma unitIndicator_apply_of_dvd {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x) :
    unitIndicator x = 0 := by
  have h0 : PadicInt.toZModPow 1 x = 0 := by
    change x ∈ RingHom.ker (PadicInt.toZModPow 1)
    rwa [PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]
  simp [unitIndicator_apply, h0]
/-- The continuous monomial map `x ↦ x ^ k` on `ℤ_[p]`. -/
@[expose] noncomputable def powCont (k : ℕ) : C(ℤ_[p], ℤ_[p]) := ⟨(· ^ k), continuous_pow k⟩
@[simp] lemma powCont_apply (k : ℕ) (x : ℤ_[p]) : powCont k x = x ^ k := rfl
/-- Level-`n` Riemann sum `∑_{a < p^n} f(a) μ_n(a)` for a `ℤ_[p]`-valued `p`-adic measure. -/
@[expose] noncomputable def riemannSum (μ : PAdicMeasure p ℤ_[p]) (f : ℤ_[p] → ℤ_[p]) (n : ℕ) :
    ℤ_[p] :=
  ∑ a ∈ Finset.range (p ^ n), f (a : ℤ_[p]) * μ.level n (a : ZMod (p ^ n))
lemma riemannSum_eq_sum_range (μ : PAdicMeasure p ℤ_[p]) (f : ℤ_[p] → ℤ_[p]) (n : ℕ) :
    riemannSum μ f n =
      ∑ a ∈ Finset.range (p ^ n), f (a : ℤ_[p]) * μ.level n (a : ZMod (p ^ n)) := rfl
lemma riemannSum_const (μ : PAdicMeasure p ℤ_[p]) (c : ℤ_[p]) (n : ℕ) :
    riemannSum μ (fun _ ↦ c) n = c * μ.totalMass := by
  rw [riemannSum, ← Finset.mul_sum, sum_range_pow_eq_zmod n (μ.level n), μ.sum_level_eq_totalMass]
lemma norm_riemannSum_le (μ : PAdicMeasure p ℤ_[p]) (f : C(ℤ_[p], ℤ_[p])) (n : ℕ) :
    ‖riemannSum μ f n‖ ≤ ‖f‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg f) fun _ _ ↦
    (norm_mul _ _).le.trans <| (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _)
      (norm_nonneg _)).trans <| (mul_one _).le.trans (f.norm_coe_le_norm _)
lemma norm_riemannSum_sub_le (μ : PAdicMeasure p ℤ_[p]) (f : ℤ_[p] → ℤ_[p])
    {m n : ℕ} (hmn : m ≤ n) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y : ℤ_[p], (p : ℤ_[p]) ^ m ∣ x - y → ‖f x - f y‖ ≤ C) :
    ‖riemannSum μ f n - riemannSum μ f m‖ ≤ C := by
  have hrew : ∀ k, riemannSum μ f k = ∑ b : ZMod (p ^ k), f (b.val : ℤ_[p]) * μ.level k b :=
    fun k ↦ by
      rw [riemannSum, ← sum_range_pow_eq_zmod k (fun b ↦ f (b.val : ℤ_[p]) * μ.level k b)]
      exact Finset.sum_congr rfl fun a ha ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)]
  rw [hrew n, hrew m, ← Finset.sum_fiberwise_of_maps_to (g := projLe p hmn) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun a _ ↦ ?_
  rw [← μ.compat_le hmn a, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun b hb ↦ ?_
  rw [← sub_mul]; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  have hdvd : (p : ℤ_[p]) ^ m ∣ (b.val : ℤ_[p]) - (a.val : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      map_natCast, map_natCast, ← projLe_natCast hmn, ZMod.natCast_zmod_val, hb,
      ZMod.natCast_zmod_val, sub_self]
  exact (norm_mul _ _).le.trans <|
    (mul_le_mul (hf _ _ hdvd) (PadicInt.norm_le_one _) (norm_nonneg _) hC).trans_eq (mul_one C)
lemma cauchySeq_riemannSum (μ : PAdicMeasure p ℤ_[p]) (f : C(ℤ_[p], ℤ_[p])) :
    CauchySeq (riemannSum μ f) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := f.uniform_continuity (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hδpos
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hbound : ∀ k ≥ N, ‖riemannSum μ f k - riemannSum μ f N‖ ≤ ε / 2 := fun k hk ↦
    norm_riemannSum_sub_le μ f hk (half_pos hε).le fun x y hdvd ↦ by
      have hnorm : ‖x - y‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
        rwa [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
      exact by simpa [dist_eq_norm] using (hδ (by simpa [dist_eq_norm] using hnorm.trans_lt hN)).le
  rw [dist_eq_norm, show riemannSum μ f m - riemannSum μ f n =
    (riemannSum μ f m - riemannSum μ f N) + -(riemannSum μ f n - riemannSum μ f N) by ring]
  exact ((IsUltrametricDist.norm_add_le_max _ _).trans <| by
    rw [norm_neg]; exact max_le (hbound m hm) (hbound n hn)).trans_lt (half_lt_self hε)
/-- The `p`-adic integral `∫_{ℤ_p} f(x) dμ(x) ∈ ℤ_[p]` as the limit of Riemann sums. -/
@[expose] noncomputable def PAdicMeasure.integral (μ : PAdicMeasure p ℤ_[p])
    (f : C(ℤ_[p], ℤ_[p])) : ℤ_[p] := limUnder Filter.atTop (riemannSum μ f)
theorem PAdicMeasure.tendsto_riemannSum (μ : PAdicMeasure p ℤ_[p]) (f : C(ℤ_[p], ℤ_[p])) :
    Tendsto (riemannSum μ f) atTop (𝓝 (μ.integral f)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_riemannSum μ f)
  simpa [PAdicMeasure.integral, hL.limUnder_eq] using hL
lemma PAdicMeasure.integral_eq_of_tendsto (μ : PAdicMeasure p ℤ_[p]) (f : C(ℤ_[p], ℤ_[p]))
    {L : ℤ_[p]} (hL : Tendsto (riemannSum μ f) atTop (𝓝 L)) : μ.integral f = L :=
  tendsto_nhds_unique (μ.tendsto_riemannSum f) hL
theorem PAdicMeasure.integral_eq_riemannSum_of_locConst (μ : PAdicMeasure p ℤ_[p])
    (f : C(ℤ_[p], ℤ_[p])) {m : ℕ}
    (hf : ∀ x y : ℤ_[p], (p : ℤ_[p]) ^ m ∣ x - y → f x = f y) :
    μ.integral f = riemannSum μ f m :=
  μ.integral_eq_of_tendsto f <| tendsto_atTop_of_eventually_const (i₀ := m) fun _ hn ↦
    sub_eq_zero.mp (norm_le_zero_iff.mp <|
      norm_riemannSum_sub_le μ f hn le_rfl fun x y hdvd ↦ by simp [hf x y hdvd])
@[simp]
theorem PAdicMeasure.integral_indicatorBall (μ : PAdicMeasure p ℤ_[p]) (n : ℕ) (a : ZMod (p ^ n)) :
    μ.integral (indicatorBall n a) = μ.level n a := by
  rw [μ.integral_eq_riemannSum_of_locConst (indicatorBall n a) (m := n)
      (fun _ _ hdvd ↦ by simp [toZModPow_eq_of_pow_dvd_sub hdvd]),
    riemannSum, Finset.sum_eq_single a.val]
  · simp [indicatorBall_apply]
  · intro b hb hne
    have hne' : (b : ZMod (p ^ n)) ≠ a := fun heq ↦ by
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at hval; exact hne hval
    simp [indicatorBall_apply, hne']
  · intro ha; exact absurd (Finset.mem_range.mpr (ZMod.val_lt a)) ha
lemma PAdicMeasure.integral_add (μ : PAdicMeasure p ℤ_[p]) (f g : C(ℤ_[p], ℤ_[p])) :
    μ.integral (f + g) = μ.integral f + μ.integral g :=
  μ.integral_eq_of_tendsto (f + g) <| ((μ.tendsto_riemannSum f).add (μ.tendsto_riemannSum g)).congr
    fun _ ↦ by simp [riemannSum, add_mul, Finset.sum_add_distrib]
lemma PAdicMeasure.integral_smul (μ : PAdicMeasure p ℤ_[p]) (r : ℤ_[p]) (f : C(ℤ_[p], ℤ_[p])) :
    μ.integral (r • f) = r * μ.integral f :=
  μ.integral_eq_of_tendsto (r • f) <| (tendsto_const_nhds.mul (μ.tendsto_riemannSum f)).congr
    fun _ ↦ by simp [riemannSum, Finset.mul_sum, mul_assoc]
lemma PAdicMeasure.norm_integral_le (μ : PAdicMeasure p ℤ_[p]) (f : C(ℤ_[p], ℤ_[p])) :
    ‖μ.integral f‖ ≤ ‖f‖ :=
  le_of_tendsto (μ.tendsto_riemannSum f).norm (Eventually.of_forall (norm_riemannSum_le μ f))
/-- Continuous `ℤ_[p]`-linear integration functional `C(ℤ_[p], ℤ_[p]) →L[ℤ_[p]] ℤ_[p]`. -/
@[expose] noncomputable def PAdicMeasure.integralCLM (μ : PAdicMeasure p ℤ_[p]) :
    C(ℤ_[p], ℤ_[p]) →L[ℤ_[p]] ℤ_[p] :=
  ({ toFun := μ.integral
     map_add' := μ.integral_add
     map_smul' := μ.integral_smul } : C(ℤ_[p], ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]).mkContinuous 1 fun f ↦ by
    rw [one_mul]; exact μ.norm_integral_le f
lemma PAdicMeasure.integralCLM_apply (μ : PAdicMeasure p ℤ_[p]) (f : C(ℤ_[p], ℤ_[p])) :
    μ.integralCLM f = μ.integral f := rfl
lemma PAdicMeasure.integral_sub (μ : PAdicMeasure p ℤ_[p]) (f g : C(ℤ_[p], ℤ_[p])) :
    μ.integral (f - g) = μ.integral f - μ.integral g := map_sub μ.integralCLM f g
lemma PAdicMeasure.integral_neg (μ : PAdicMeasure p ℤ_[p]) (f : C(ℤ_[p], ℤ_[p])) :
    μ.integral (-f) = -μ.integral f := map_neg μ.integralCLM f
lemma PAdicMeasure.integral_zero_fun (μ : PAdicMeasure p ℤ_[p]) :
    μ.integral (0 : C(ℤ_[p], ℤ_[p])) = 0 := map_zero μ.integralCLM
lemma PAdicMeasure.integral_sum {ι : Type*} (μ : PAdicMeasure p ℤ_[p]) (s : Finset ι)
    (f : ι → C(ℤ_[p], ℤ_[p])) :
    μ.integral (∑ i ∈ s, f i) = ∑ i ∈ s, μ.integral (f i) := map_sum μ.integralCLM f s
lemma PAdicMeasure.integral_const (μ : PAdicMeasure p ℤ_[p]) (c : ℤ_[p]) :
    μ.integral (ContinuousMap.const ℤ_[p] c) = c * μ.totalMass :=
  μ.integral_eq_of_tendsto _ <| by
    rw [show riemannSum μ (ContinuousMap.const ℤ_[p] c) = fun _ ↦ c * μ.totalMass from
      funext (riemannSum_const μ c)]; exact tendsto_const_nhds
lemma PAdicMeasure.integral_zero_measure (f : C(ℤ_[p], ℤ_[p])) :
    (0 : PAdicMeasure p ℤ_[p]).integral f = 0 :=
  (0 : PAdicMeasure p ℤ_[p]).integral_eq_of_tendsto f <| by
    rw [show riemannSum (0 : PAdicMeasure p ℤ_[p]) f = fun _ ↦ 0 from funext fun _ ↦ by
      simp [riemannSum]]; exact tendsto_const_nhds
lemma PAdicMeasure.integral_add_measure (μ ν : PAdicMeasure p ℤ_[p]) (f : C(ℤ_[p], ℤ_[p])) :
    (μ + ν).integral f = μ.integral f + ν.integral f :=
  (μ + ν).integral_eq_of_tendsto f <| ((μ.tendsto_riemannSum f).add (ν.tendsto_riemannSum f)).congr
    fun _ ↦ by simp [riemannSum, mul_add, Finset.sum_add_distrib]
lemma PAdicMeasure.integral_smul_measure (r : ℤ_[p]) (μ : PAdicMeasure p ℤ_[p])
    (f : C(ℤ_[p], ℤ_[p])) : (r • μ).integral f = r * μ.integral f :=
  (r • μ).integral_eq_of_tendsto f <| (tendsto_const_nhds.mul (μ.tendsto_riemannSum f)).congr
    fun _ ↦ by simp [riemannSum, Finset.mul_sum, mul_left_comm]
lemma PAdicMeasure.integral_sub_measure (μ ν : PAdicMeasure p ℤ_[p]) (f : C(ℤ_[p], ℤ_[p])) :
    (μ - ν).integral f = μ.integral f - ν.integral f := by
  have h := PAdicMeasure.integral_add_measure (μ - ν) ν f
  rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm
/-- Interchange of `p`-adic integration with uniformly convergent series (`HasSum`). -/
theorem PAdicMeasure.integral_hasSum (μ : PAdicMeasure p ℤ_[p]) {g : ℕ → C(ℤ_[p], ℤ_[p])}
    {f : C(ℤ_[p], ℤ_[p])} (hg : HasSum g f) :
    HasSum (fun n ↦ μ.integral (g n)) (μ.integral f) :=
  hg.map μ.integralCLM μ.integralCLM.continuous
/-- Interchange of `p`-adic integration with uniformly summable series (`tsum`). -/
theorem PAdicMeasure.integral_tsum (μ : PAdicMeasure p ℤ_[p]) {g : ℕ → C(ℤ_[p], ℤ_[p])}
    (hg : Summable g) : μ.integral (∑' n, g n) = ∑' n, μ.integral (g n) :=
  (μ.integral_hasSum hg.hasSum).tsum_eq.symm
@[simp]
theorem PAdicMeasure.integral_dirac (x : ℤ_[p]) (f : C(ℤ_[p], ℤ_[p])) :
    (PAdicMeasure.dirac x).integral f = f x := by
  refine (PAdicMeasure.dirac x).integral_eq_of_tendsto f ?_
  have hriem : riemannSum (PAdicMeasure.dirac x) f = fun n ↦ f (x.appr n : ℤ_[p]) :=
    funext fun n ↦ by
      rw [riemannSum, Finset.sum_eq_single (x.appr n)]
      · simp [PAdicMeasure.dirac_level, toZModPow_eq_appr]
      · intro a ha hne
        simp [PAdicMeasure.dirac_level, toZModPow_ne_of_ne_appr (Finset.mem_range.mp ha) hne]
      · intro h; exact absurd (Finset.mem_range.mpr (PadicInt.appr_lt x n)) h
  rw [hriem]; exact (f.continuous.tendsto x).comp (tendsto_appr x)
theorem PAdicMeasure.integral_sieve (μ : PAdicMeasure p ℤ_[p]) (f : C(ℤ_[p], ℤ_[p])) :
    μ.sieve.integral f = μ.integral (unitIndicator * f) := by
  refine μ.sieve.integral_eq_of_tendsto f <| (μ.tendsto_riemannSum (unitIndicator * f)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  simp only [riemannSum, ContinuousMap.mul_apply, unitIndicator_apply,
    PAdicMeasure.sieve_level_succ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [projLe_natCast, map_natCast]; split_ifs <;> simp
/-- Continuous `ℤ_[p]`-linear functional `D(Multiplicative ℤ_[p], ℤ_[p])` induced by `μ`. -/
@[expose] noncomputable def PAdicMeasure.toAbstractMeasure (μ : PAdicMeasure p ℤ_[p]) :
    D(Multiplicative ℤ_[p], ℤ_[p]) :=
  AbstractMeasure.toCLMEquiv.symm <|
    μ.integralCLM.comp (ContinuousMap.compCLM ℤ_[p] ℤ_[p] ofAddCont)
lemma PAdicMeasure.toAbstractMeasure_apply (μ : PAdicMeasure p ℤ_[p])
    (f : C(Multiplicative ℤ_[p], ℤ_[p])) :
    μ.toAbstractMeasure f = μ.integral (f.comp ofAddCont) := by
  rw [toAbstractMeasure, AbstractMeasure.coe_symm_toCLMEquiv]; rfl
private lemma sum_indicatorBall_fiber (n : ℕ) (a : ZMod (p ^ n)) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦ projSucc p n b = a),
      indicatorBall (n + 1) b = indicatorBall n a := by
  apply ContinuousMap.ext; intro x
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, indicatorBall_apply]
  rw [Finset.sum_ite_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hproj : projSucc p n (PadicInt.toZModPow (n + 1) x) = PadicInt.toZModPow n x :=
    PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) x
  rw [hproj]
/-- Compatible family `PAdicMeasure p ℤ_[p]` induced by `Λ : D(Multiplicative ℤ_[p], ℤ_[p])`. -/
@[expose] noncomputable def PAdicMeasure.ofAbstractMeasure (Λ : D(Multiplicative ℤ_[p], ℤ_[p])) :
    PAdicMeasure p ℤ_[p] where
  level n a := Λ ((indicatorBall n a).comp toAddCont)
  compat n a := by
    rw [← map_sum]; congr 1; apply ContinuousMap.ext; intro x
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.comp_apply]
    simpa [ContinuousMap.coe_sum, Finset.sum_apply] using
      congrArg (fun g : C(ℤ_[p], ℤ_[p]) ↦ g (toAddCont x)) (sum_indicatorBall_fiber n a)
lemma PAdicMeasure.ofAbstractMeasure_toAbstractMeasure (μ : PAdicMeasure p ℤ_[p]) :
    PAdicMeasure.ofAbstractMeasure μ.toAbstractMeasure = μ := by
  apply PAdicMeasure.ext; funext n a
  change μ.toAbstractMeasure ((indicatorBall n a).comp toAddCont) = μ.level n a
  rw [toAbstractMeasure_apply,
    show ((indicatorBall n a).comp toAddCont).comp ofAddCont = indicatorBall n a from rfl,
    μ.integral_indicatorBall]
private lemma tendsto_indicator_approx (f : C(ℤ_[p], ℤ_[p])) :
    Tendsto
      (fun n ↦ ∑ a ∈ Finset.range (p ^ n), f (a : ℤ_[p]) • indicatorBall n (a : ZMod (p ^ n)))
      atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := f.uniform_continuity (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hδpos
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun x ↦ ?_)
    (half_lt_self hε)
  simp only [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.smul_apply, indicatorBall_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (x.appr n)]
  · simp only [toZModPow_eq_appr, ↓reduceIte, mul_one]
    have hx : ‖(x.appr n : ℤ_[p]) - x‖ < δ := by
      rw [norm_sub_rev]
      exact (((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (PadicInt.appr_spec n x)).trans
        (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega))).trans_lt hN
    exact by simpa [dist_eq_norm] using (hδ (by simpa [dist_eq_norm] using hx)).le
  · intro a ha hne; simp [toZModPow_ne_of_ne_appr (Finset.mem_range.mp ha) hne]
  · intro h; exact absurd (Finset.mem_range.mpr (PadicInt.appr_lt x n)) h
lemma PAdicMeasure.toAbstractMeasure_ofAbstractMeasure (Λ : D(Multiplicative ℤ_[p], ℤ_[p])) :
    (PAdicMeasure.ofAbstractMeasure Λ).toAbstractMeasure = Λ := by
  apply AbstractMeasure.ext; intro f; rw [toAbstractMeasure_apply]
  let g : C(ℤ_[p], ℤ_[p]) := f.comp ofAddCont
  refine (PAdicMeasure.ofAbstractMeasure Λ).integral_eq_of_tendsto g ?_
  have hcont : Continuous (fun h : C(ℤ_[p], ℤ_[p]) ↦ Λ (h.comp toAddCont)) := by
    convert (AbstractMeasure.toCLMEquiv Λ).continuous.comp
      (ContinuousMap.compCLM ℤ_[p] ℤ_[p] toAddCont).continuous using 1
    ext h; simp [AbstractMeasure.coe_toCLMEquiv]
  have htend := (hcont.tendsto g).comp (tendsto_indicator_approx g)
  rw [show g.comp toAddCont = f from rfl] at htend
  refine htend.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
  have hsum : (∑ a ∈ Finset.range (p ^ n), g (a : ℤ_[p]) •
      indicatorBall n (a : ZMod (p ^ n))).comp toAddCont =
      ∑ a ∈ Finset.range (p ^ n), g (a : ℤ_[p]) •
        ((indicatorBall n (a : ZMod (p ^ n))).comp toAddCont) := by ext x; simp
  rw [hsum, map_sum]; simp [riemannSum, map_smul, ofAbstractMeasure]
lemma PAdicMeasure.toAbstractMeasure_mul (μ ν : PAdicMeasure p ℤ_[p]) :
    (μ * ν).toAbstractMeasure = μ.toAbstractMeasure * ν.toAbstractMeasure := by
  have hback :
      PAdicMeasure.ofAbstractMeasure (μ.toAbstractMeasure * ν.toAbstractMeasure) = μ * ν := by
    apply PAdicMeasure.ext; funext n c
    change (μ.toAbstractMeasure * ν.toAbstractMeasure) ((indicatorBall n c).comp toAddCont) =
      (μ * ν).level n c
    rw [AbstractMeasure.mul_apply, toAbstractMeasure_apply, mul_level]
    let hfun : C(ℤ_[p], ℤ_[p]) :=
      (ν.toAbstractMeasure.convolveFunRight ((indicatorBall n c).comp toAddCont)).comp ofAddCont
    have hval : ∀ x : ℤ_[p], hfun x = ν.level n (c - PadicInt.toZModPow n x) := fun x ↦ by
      simp only [hfun, ContinuousMap.comp_apply, AbstractMeasure.convolveFunRight_apply,
        toAbstractMeasure_apply]
      have hshift :
          (⟨fun y ↦ (indicatorBall n c) (toAddCont (ofAddCont x * y)), by fun_prop⟩ :
              C(Multiplicative ℤ_[p], ℤ_[p])).comp ofAddCont =
            indicatorBall n (c - PadicInt.toZModPow n x) := by
        apply ContinuousMap.ext; intro y
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ofAddCont, toAddCont,
          indicatorBall_apply, Homeomorph.ofAdd_apply, Homeomorph.ofAdd_symm_apply, toAdd_mul,
          toAdd_ofAdd, map_add]
        by_cases h : PadicInt.toZModPow n y = c - PadicInt.toZModPow n x
        · simp [h]
        · simp [h, show PadicInt.toZModPow n x + PadicInt.toZModPow n y ≠ c from
            fun heq ↦ h (eq_sub_of_add_eq' heq)]
      rw [hshift, ν.integral_indicatorBall]
    change μ.integral hfun = _
    rw [μ.integral_eq_riemannSum_of_locConst hfun (m := n)
      (fun x y hdvd ↦ by rw [hval x, hval y, toZModPow_eq_of_pow_dvd_sub hdvd]), riemannSum]
    simp_rw [hval, map_natCast, mul_comm (ν.level n _)]
    exact sum_range_pow_eq_zmod n (fun a ↦ μ.level n a * ν.level n (c - a))
  rw [← hback, PAdicMeasure.toAbstractMeasure_ofAbstractMeasure]
/-- Canonical `ℤ_[p]`-algebra isomorphism `PAdicMeasure p ℤ_[p] ≃ₐ[ℤ_[p]] D(Multiplicative ℤ_[p],
ℤ_[p])`. -/
@[expose] noncomputable def toAbstractMeasureAlgEquiv :
    PAdicMeasure p ℤ_[p] ≃ₐ[ℤ_[p]] D(Multiplicative ℤ_[p], ℤ_[p]) :=
  AlgEquiv.ofBijective
    { toFun := PAdicMeasure.toAbstractMeasure
      map_one' := by
        apply AbstractMeasure.ext; intro f; rw [← PAdicMeasure.dirac_zero,
          PAdicMeasure.toAbstractMeasure_apply, PAdicMeasure.integral_dirac,
          AbstractMeasure.one_apply]; rfl
      map_mul' := PAdicMeasure.toAbstractMeasure_mul
      map_zero' := by
        apply AbstractMeasure.ext; intro f
        rw [PAdicMeasure.toAbstractMeasure_apply, PAdicMeasure.integral_zero_measure,
          ← AbstractMeasure.coe_toCLMEquiv, map_zero, zero_apply]
      map_add' := fun μ ν ↦ by
        apply AbstractMeasure.ext; intro f
        simp [PAdicMeasure.toAbstractMeasure_apply, PAdicMeasure.integral_add_measure]
      commutes' := fun r ↦ by
        apply AbstractMeasure.ext; intro f
        rw [Algebra.algebraMap_eq_smul_one, PAdicMeasure.toAbstractMeasure_apply,
          PAdicMeasure.integral_smul_measure, ← PAdicMeasure.dirac_zero,
          PAdicMeasure.integral_dirac, Algebra.algebraMap_eq_smul_one,
          ← AbstractMeasure.coe_toCLMEquiv, map_smul, smul_apply,
          AbstractMeasure.coe_toCLMEquiv, AbstractMeasure.one_apply, smul_eq_mul]; rfl }
    ⟨Function.LeftInverse.injective PAdicMeasure.ofAbstractMeasure_toAbstractMeasure,
     Function.RightInverse.surjective PAdicMeasure.toAbstractMeasure_ofAbstractMeasure⟩
lemma toAbstractMeasureAlgEquiv_apply (μ : PAdicMeasure p ℤ_[p]) :
    toAbstractMeasureAlgEquiv μ = μ.toAbstractMeasure := rfl
/-- Pushforward of a `ℤ_[p]`-valued `p`-adic measure along `g : C(ℤ_[p], ℤ_[p])`. -/
@[expose] noncomputable def PAdicMeasure.pushforward (g : C(ℤ_[p], ℤ_[p]))
    (μ : PAdicMeasure p ℤ_[p]) : PAdicMeasure p ℤ_[p] :=
  toAbstractMeasureAlgEquiv.symm <|
    AbstractMeasure.map ((ofAddCont.comp g).comp toAddCont) (toAbstractMeasureAlgEquiv μ)
theorem PAdicMeasure.integral_pushforward (g : C(ℤ_[p], ℤ_[p])) (μ : PAdicMeasure p ℤ_[p])
    (f : C(ℤ_[p], ℤ_[p])) : (μ.pushforward g).integral f = μ.integral (f.comp g) := by
  have h1 : (toAbstractMeasureAlgEquiv (μ.pushforward g)) (f.comp toAddCont) =
      (μ.pushforward g).integral f := by
    rw [toAbstractMeasureAlgEquiv_apply, toAbstractMeasure_apply]; rfl
  rw [← h1, pushforward, AlgEquiv.apply_symm_apply, AbstractMeasure.map_apply,
    toAbstractMeasureAlgEquiv_apply, toAbstractMeasure_apply]; rfl
/-- Twist of `μ` by `φ`: `(φ · μ)(a + p^n ℤ_p) = ∫_{a + p^n ℤ_p} φ dμ`. -/
@[expose] noncomputable def PAdicMeasure.twist (φ : C(ℤ_[p], ℤ_[p])) (μ : PAdicMeasure p ℤ_[p]) :
    PAdicMeasure p ℤ_[p] where
  level n a := μ.integral (φ * indicatorBall n a)
  compat n a := by rw [← μ.integral_sum, ← Finset.mul_sum, sum_indicatorBall_fiber]
theorem PAdicMeasure.integral_twist (φ : C(ℤ_[p], ℤ_[p])) (μ : PAdicMeasure p ℤ_[p])
    (f : C(ℤ_[p], ℤ_[p])) : (μ.twist φ).integral f = μ.integral (φ * f) := by
  refine (μ.twist φ).integral_eq_of_tendsto f ?_
  have hcont : Continuous (fun h : C(ℤ_[p], ℤ_[p]) ↦ μ.integral (φ * h)) :=
    μ.integralCLM.continuous.comp (continuous_const.mul continuous_id)
  refine ((hcont.tendsto f).comp (tendsto_indicator_approx f)).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]; rw [Finset.mul_sum, μ.integral_sum, riemannSum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show φ * (f (a : ℤ_[p]) • indicatorBall n (a : ZMod (p ^ n))) =
    f (a : ℤ_[p]) • (φ * indicatorBall n (a : ZMod (p ^ n))) by ext x; simp, μ.integral_smul]; rfl
/-- Multiplication of a `p`-adic measure by the coordinate function `x ↦ x`. -/
@[expose] noncomputable def PAdicMeasure.mulId (μ : PAdicMeasure p ℤ_[p]) : PAdicMeasure p ℤ_[p] :=
  μ.twist (powCont 1)
theorem PAdicMeasure.integral_mulId (μ : PAdicMeasure p ℤ_[p]) (f : C(ℤ_[p], ℤ_[p])) :
    μ.mulId.integral f = μ.integral (powCont 1 * f) := μ.integral_twist (powCont 1) f
end PadicIntegration

/-! ### Section 4: Explicit Mahler–Amice Transform, Weierstrass Truncation & `(1 + X) d/dX` -/
section AmiceTransform
variable {p : ℕ} [hp : Fact p.Prime]
/-- Explicit Mahler–Amice `ℤ_[p]`-algebra isomorphism `PAdicMeasure p ℤ_[p] ≃ₐ[ℤ_[p]] ℤ_[p]⟦X⟧`. -/
@[expose] noncomputable def amiceTransform : PAdicMeasure p ℤ_[p] ≃ₐ[ℤ_[p]] PowerSeries ℤ_[p] :=
  AlgEquiv.ofBijective
    (AbstractMeasure.amiceTransformₐ.comp toAbstractMeasureAlgEquiv.toAlgHom)
    ⟨fun μ ν h ↦ by
      apply toAbstractMeasureAlgEquiv.injective; apply AbstractMeasure.ext; intro f
      have hmap : AbstractMeasure.map toAddCont (toAbstractMeasureAlgEquiv μ) =
          AbstractMeasure.map toAddCont (toAbstractMeasureAlgEquiv ν) := by
        apply AbstractMeasure.injective_amiceTransform; apply PowerSeries.ext; intro k
        have hmah : (mahler (p := p) k • (1 : C(ℤ_[p], ℤ_[p]))).comp toAddCont =
            AbstractMeasure.mulMahler (p := p) (R := ℤ_[p]) k := by
          rw [smul_eq_mul, mul_one]
          exact ContinuousMap.ext fun x ↦ by simp [AbstractMeasure.mulMahler_apply, toAddCont]
        have hk := congrArg (fun F : PowerSeries ℤ_[p] ↦ F.coeff k) h
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          AbstractMeasure.coeff_amiceTransformₐ, AbstractMeasure.coeff_amiceTransformₐ] at hk
        rw [AbstractMeasure.coeff_amiceTransform, AbstractMeasure.coeff_amiceTransform,
          AbstractMeasure.map_apply, AbstractMeasure.map_apply, hmah]; exact hk
      have happ := congrArg (fun Λ ↦ Λ (f.comp ofAddCont)) hmap
      rw [AbstractMeasure.map_apply, AbstractMeasure.map_apply,
        show (f.comp ofAddCont).comp toAddCont = f from rfl] at happ; exact happ,
    fun F ↦ ⟨toAbstractMeasureAlgEquiv.symm
        (AbstractMeasure.map ofAddCont (AbstractMeasure.invTransform F)), by
      apply PowerSeries.ext; intro k
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
        AbstractMeasure.coeff_amiceTransformₐ, AbstractMeasure.map_apply,
        show (AbstractMeasure.mulMahler (p := p) (R := ℤ_[p]) k).comp ofAddCont = mahler k from
          ContinuousMap.ext fun x ↦ by simp [AbstractMeasure.mulMahler_apply, ofAddCont],
        ← AbstractMeasure.coeff_amiceTransformEquiv, AbstractMeasure.amiceTransformEquiv_apply,
        AbstractMeasure.amiceTransform_invTransform]⟩⟩
theorem coeff_amiceTransform (μ : PAdicMeasure p ℤ_[p]) (k : ℕ) :
    (amiceTransform μ).coeff k = μ.integral (mahler k) := by
  change (AbstractMeasure.amiceTransformₐ (toAbstractMeasureAlgEquiv μ)).coeff k = _
  rw [AbstractMeasure.coeff_amiceTransformₐ]
  change μ.toAbstractMeasure (AbstractMeasure.mulMahler (p := p) (R := ℤ_[p]) k) = _
  rw [PAdicMeasure.toAbstractMeasure_apply]
  congr 1; apply ContinuousMap.ext; intro x; simp [AbstractMeasure.mulMahler_apply, ofAddCont]
theorem amiceTransform_mul (μ ν : PAdicMeasure p ℤ_[p]) :
    amiceTransform (μ * ν) = amiceTransform μ * amiceTransform ν := map_mul amiceTransform μ ν
theorem coeff_amiceTransform_dirac (x : ℤ_[p]) (k : ℕ) :
    (amiceTransform (PAdicMeasure.dirac x)).coeff k = Ring.choose x k := by
  rw [coeff_amiceTransform, PAdicMeasure.integral_dirac, mahler_apply]
theorem amiceTransform_dirac_nat (n : ℕ) :
    amiceTransform (PAdicMeasure.dirac (n : ℤ_[p])) = (1 + PowerSeries.X) ^ n := by
  have h1 : amiceTransform (PAdicMeasure.dirac (1 : ℤ_[p])) = 1 + PowerSeries.X := by
    ext k; rw [coeff_amiceTransform_dirac, show (1 : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) from rfl,
      Ring.choose_natCast, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
    rcases k with _ | _ | k <;> simp [Nat.choose_eq_zero_of_lt]
  rw [PAdicMeasure.dirac_natCast, map_pow, h1]
theorem tendsto_coeff_levelPoly (μ : PAdicMeasure p ℤ_[p]) (k : ℕ) :
    Tendsto (fun n ↦ (levelPoly μ n).coeff k) atTop (𝓝 ((amiceTransform μ).coeff k)) := by
  rw [coeff_amiceTransform]; exact (μ.tendsto_riemannSum (mahler k)).congr fun n ↦ by
    rw [riemannSum, coeff_levelPoly]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mahler_natCast_eq]
/-- `(1 + X)^{p^n} - 1 ∈ ℤ_[p][X]` is distinguished at the maximal ideal of `ℤ_[p]`. -/
theorem isDistinguishedAt_cyclotomicTruncPoly (n : ℕ) :
    (cyclotomicTruncPoly p n ℤ_[p]).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  have hm : ((1 + Polynomial.X : ℤ_[p][X]) ^ (p ^ n)).Monic := by
    rw [add_comm, ← Polynomial.C_1]; exact (Polynomial.monic_X_add_C (1 : ℤ_[p])).pow (p ^ n)
  have hnd1 : ((1 + Polynomial.X : ℤ_[p][X]) ^ (p ^ n)).natDegree = p ^ n := by
    rw [add_comm, ← Polynomial.C_1, (Polynomial.monic_X_add_C (1 : ℤ_[p])).natDegree_pow,
      Polynomial.natDegree_X_add_C, mul_one]
  have hlt : (1 : ℤ_[p][X]).degree < ((1 + Polynomial.X : ℤ_[p][X]) ^ (p ^ n)).degree := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hnd1, Polynomial.degree_one]
    exact_mod_cast pow_pos hp.out.pos n
  have hnd : (cyclotomicTruncPoly p n ℤ_[p]).natDegree = p ^ n :=
    Polynomial.natDegree_eq_of_degree_eq_some <| by
      rw [cyclotomicTruncPoly, Polynomial.degree_sub_eq_left_of_degree_lt hlt,
        Polynomial.degree_eq_natDegree hm.ne_zero, hnd1]
  refine ⟨⟨fun {i} hi ↦ ?_⟩, hm.sub_of_left hlt⟩
  rw [hnd] at hi; rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have hmap : (cyclotomicTruncPoly p n ℤ_[p]).map (PadicInt.toZMod (p := p)) =
      Polynomial.X ^ (p ^ n) := by
    simp only [cyclotomicTruncPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_X]; rw [add_pow_char_pow, one_pow, add_sub_cancel_left]
  have hker : (cyclotomicTruncPoly p n ℤ_[p]).coeff i ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    change PadicInt.toZMod ((cyclotomicTruncPoly p n ℤ_[p]).coeff i) = 0
    rw [← Polynomial.coeff_map, hmap, Polynomial.coeff_X_pow]; simp [hi.ne]
  rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
private lemma groupRing_mul_dvd {n : ℕ} {d₁ d₂ : ℤ_[p]}
    {f g : AddMonoidAlgebra ℤ_[p] (ZMod (p ^ n))}
    (hf : ∀ x, d₁ ∣ f.coeff x) (hg : ∀ y, d₂ ∣ g.coeff y) (a : ZMod (p ^ n)) :
    d₁ * d₂ ∣ (f * g).coeff a := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.dvd_sum fun x _ ↦ ?_; rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.dvd_sum fun y _ ↦ ?_
  by_cases hxy : x + y = a
  · simp only [hxy, ↓reduceIte]; exact mul_dvd_mul (hf x) (hg y)
  · simp [hxy]
private lemma groupRing_t_pow_dvd (n m : ℕ) (a : ZMod (p ^ n)) :
    (p : ℤ_[p]) ^ m ∣
      (((AddMonoidAlgebra.single (1 : ZMod (p ^ n)) (1 : ℤ_[p]) - 1) ^ (m * p ^ n)).coeff a) := by
  set t : AddMonoidAlgebra ℤ_[p] (ZMod (p ^ n)) :=
    AddMonoidAlgebra.single (1 : ZMod (p ^ n)) (1 : ℤ_[p]) - 1
  have ht1 : ∀ b : ZMod (p ^ n), (p : ℤ_[p]) ∣ (t ^ (p ^ n)).coeff b := fun b ↦ by
    let modP := AddMonoidAlgebra.mapRingHom (M := ZMod (p ^ n)) (PadicInt.toZMod (p := p))
    have hmap : modP (t ^ (p ^ n)) = 0 := by
      rw [map_pow]
      have h1 : modP (1 + t) = AddMonoidAlgebra.single (1 : ZMod (p ^ n)) (1 : ZMod p) := by
        simp only [t, add_sub_cancel, modP]; ext c
        simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have h2 : (1 + modP t) ^ (p ^ n) = 1 := by
        rw [← map_one modP, ← map_add, h1, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul,
          mul_one, ZMod.natCast_self, ← AddMonoidAlgebra.one_def, map_one]
      have hchar : CharP (AddMonoidAlgebra (ZMod p) (ZMod (p ^ n))) p := ⟨fun k ↦ by
        rw [← map_natCast (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (ZMod (p ^ n)))),
          Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
          smul_eq_mul, mul_one, AddMonoidAlgebra.single_eq_zero, ZMod.natCast_eq_zero_iff]⟩
      rw [@add_pow_char_pow _ _ (1 : AddMonoidAlgebra (ZMod p) (ZMod (p ^ n)))
        (modP t) p n hp hchar, one_pow] at h2
      exact add_left_cancel (h2.trans (add_zero 1).symm)
    have hker : (t ^ (p ^ n)).coeff b ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      simpa [modP, AddMonoidAlgebra.mapRingHom] using congrArg (fun g ↦ g.coeff b) hmap
    rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
  induction m generalizing a with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, pow_add (a := t), pow_succ]; exact groupRing_mul_dvd ih ht1 a
/-- Weierstrass quotient compatibility: in `ℤ_[p]⟦X⟧ ⧸ Ideal.span {(1 + X)^(p^n) - 1}`, the
residue class of `amiceTransform μ` equals the residue class of `levelPoly μ n`. -/
theorem amiceTransform_quotient_eq_levelPoly (μ : PAdicMeasure p ℤ_[p]) (n : ℕ) :
    Ideal.Quotient.mk
      (Ideal.span {((cyclotomicTruncPoly p n ℤ_[p] : ℤ_[p][X]) : PowerSeries ℤ_[p])})
      (amiceTransform μ) =
    Ideal.Quotient.mk
      (Ideal.span {((cyclotomicTruncPoly p n ℤ_[p] : ℤ_[p][X]) : PowerSeries ℤ_[p])})
      ((levelPoly μ n : ℤ_[p][X]) : PowerSeries ℤ_[p]) := by
  let f : ℤ_[p][X] := cyclotomicTruncPoly p n ℤ_[p]
  let eqW := (isDistinguishedAt_cyclotomicTruncPoly (p := p) n).algEquivQuotient
  let eqG := groupRingEquivQuot p n ℤ_[p]
  let Ψ : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] AddMonoidAlgebra ℤ_[p] (ZMod (p ^ n)) :=
    (eqG.symm.toAlgHom.comp eqW.symm.toAlgHom).comp
      (Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {(f : PowerSeries ℤ_[p])}))
  suffices hΨ : Ψ (amiceTransform μ) = PAdicMeasure.toGroupRing n μ by
    have h1 := congrArg (fun z ↦ eqW (eqG z)) hΨ
    rw [show eqW (eqG (Ψ (amiceTransform μ))) =
        Ideal.Quotient.mk (Ideal.span {(f : PowerSeries ℤ_[p])}) (amiceTransform μ) by simp [Ψ],
      show eqW (eqG (PAdicMeasure.toGroupRing n μ)) =
        Ideal.Quotient.mk (Ideal.span {(f : PowerSeries ℤ_[p])})
          ((levelPoly μ n : ℤ_[p][X]) : PowerSeries ℤ_[p]) by
        rw [groupRingEquivQuot_toGroupRing]; rfl] at h1
    exact h1
  let t : AddMonoidAlgebra ℤ_[p] (ZMod (p ^ n)) :=
    AddMonoidAlgebra.single (1 : ZMod (p ^ n)) (1 : ℤ_[p]) - 1
  have hΨ_X : Ψ PowerSeries.X = t := by
    have hW : eqW (Ideal.Quotient.mk (Ideal.span {f}) Polynomial.X) =
        Ideal.Quotient.mk (Ideal.span {(f : PowerSeries ℤ_[p])}) PowerSeries.X := by
      change Ideal.Quotient.mk (Ideal.span {(f : PowerSeries ℤ_[p])})
        ((Polynomial.X : ℤ_[p][X]) : PowerSeries ℤ_[p]) = _
      rw [Polynomial.coe_X]
    change eqG.symm
      (eqW.symm (Ideal.Quotient.mk (Ideal.span {(f : PowerSeries ℤ_[p])}) PowerSeries.X)) = t
    rw [← hW, eqW.symm_apply_apply, eqG.symm_apply_eq]
    rw [show eqG t = eqG (AddMonoidAlgebra.single (1 : ZMod (p ^ n)) (1 : ℤ_[p])) - 1 by
      simp [t, map_sub, map_one], groupRingEquivQuot_single]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hfX : f = Polynomial.X := by simp [f, cyclotomicTruncPoly]
      have h0 : Ideal.Quotient.mk (Ideal.span {f}) Polynomial.X = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hfX ▸ Ideal.subset_span (Set.mem_singleton _))
      have hv : (1 : ZMod (p ^ 0)).val = 0 :=
        Nat.lt_one_iff.mp (by simpa [pow_zero] using ZMod.val_lt (1 : ZMod (p ^ 0)))
      rw [h0, hv, pow_zero, map_one, mul_one, map_one, sub_self]
    · have : Fact (1 < p ^ n) := ⟨one_lt_pow₀ hp.out.one_lt hn.ne'⟩
      rw [ZMod.val_one, pow_one, map_one, one_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {f})),
        ← map_sub, add_sub_cancel_left]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a ↦ ?_); rw [PAdicMeasure.coeff_toGroupRing]
  have hmahler_ind : ∀ k : ℕ,
      (fwdDiff (1 : ℤ_[p]))^[k] (indicatorBall n a) 0 = (t ^ k).coeff a := fun k ↦ by
    rw [fwdDiff_iter_eq_sum_shift, show t ^ k = ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℤ_[p]) ^ (k - j) * (k.choose j : ℤ_[p])) •
          AddMonoidAlgebra.single (j : ZMod (p ^ n)) (1 : ℤ_[p]) by
      rw [show t = AddMonoidAlgebra.single (1 : ZMod (p ^ n)) (1 : ℤ_[p]) + (-1) from
        sub_eq_add_neg _ _, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_one,
        show (-1 : AddMonoidAlgebra ℤ_[p] (ZMod (p ^ n))) = (-1 : ℤ_[p]) • 1 by simp,
        smul_pow, one_pow, mul_smul_comm, mul_one,
        show (k.choose j : AddMonoidAlgebra ℤ_[p] (ZMod (p ^ n))) =
          algebraMap ℤ_[p] _ (k.choose j : ℤ_[p]) from (map_natCast _ _).symm,
        mul_comm, ← Algebra.smul_def, smul_smul, mul_comm],
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, zero_add, nsmul_one, indicatorBall_apply, map_natCast,
      zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  have hhasSum : HasSum (fun k ↦ (amiceTransform μ).coeff k * (t ^ k).coeff a) (μ.level n a) := by
    have hs := μ.integral_hasSum (PadicInt.hasSum_mahler (indicatorBall n a))
    rw [μ.integral_indicatorBall] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [hmahler_ind k, show PadicInt.mahlerTerm ((t ^ k).coeff a) k = (t ^ k).coeff a • mahler k by
        ext x; simp [PadicInt.mahlerTerm_apply, mul_comm],
      μ.integral_smul, coeff_amiceTransform, mul_comm]
  have htend1 : Tendsto
      (fun m ↦ ∑ k ∈ Finset.range (m * p ^ n), (amiceTransform μ).coeff k * (t ^ k).coeff a)
      atTop (𝓝 (μ.level n a)) :=
    hhasSum.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦
      hm.trans (Nat.le_mul_of_pos_right m (pow_pos hp.out.pos n))⟩)
  have htend2 : Tendsto
      (fun m ↦ ∑ k ∈ Finset.range (m * p ^ n), (amiceTransform μ).coeff k * (t ^ k).coeff a)
      atTop (𝓝 ((Ψ (amiceTransform μ)).coeff a)) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨M, hM⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨M, fun m hm ↦ ?_⟩; rw [dist_eq_norm, norm_sub_rev]
    let F := amiceTransform μ
    let G : PowerSeries ℤ_[p] := PowerSeries.mk (fun k ↦ F.coeff (k + m * p ^ n))
    have hF : F = (F.trunc (m * p ^ n) : PowerSeries ℤ_[p]) + PowerSeries.X ^ (m * p ^ n) * G := by
      ext k; simp only [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
        PowerSeries.coeff_X_pow_mul', G, PowerSeries.coeff_mk]
      by_cases hk : k < m * p ^ n
      · simp [hk, Nat.not_le.mpr hk]
      · have hle : m * p ^ n ≤ k := Nat.le_of_not_lt hk; simp [hk, hle, Nat.sub_add_cancel hle]
    have htr : Ψ ((F.trunc (m * p ^ n) : ℤ_[p][X]) : PowerSeries ℤ_[p]) =
        ∑ k ∈ Finset.range (m * p ^ n), F.coeff k • t ^ k := by
      rw [show (F.trunc (m * p ^ n) : PowerSeries ℤ_[p]) =
          ∑ k ∈ Finset.range (m * p ^ n), F.coeff k • (PowerSeries.X : PowerSeries ℤ_[p]) ^ k by
        ext k; simp only [Polynomial.coeff_coe, PowerSeries.coeff_trunc, map_sum,
          PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]; simp, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_pow, hΨ_X]
    have hsub : (Ψ F).coeff a - ∑ k ∈ Finset.range (m * p ^ n), F.coeff k * (t ^ k).coeff a =
        (t ^ (m * p ^ n) * Ψ G).coeff a := by
      have happly := congrArg Ψ hF; rw [map_add, htr, map_mul, map_pow, hΨ_X] at happly
      rw [happly, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum, Finsupp.add_apply,
        Finsupp.finsetSum_apply]; simp [AddMonoidAlgebra.coeff_smul]
    have h1 : ‖(Ψ F).coeff a - ∑ k ∈ Finset.range (m * p ^ n), F.coeff k * (t ^ k).coeff a‖ ≤
        (p : ℝ) ^ (-(m : ℤ)) := by
      rw [hsub, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
      simpa using groupRing_mul_dvd (groupRing_t_pow_dvd n m) (fun _ ↦ one_dvd _) a
    exact (h1.trans (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega))).trans_lt hM
  exact tendsto_nhds_unique htend2 htend1
/-- The logarithmic derivation `θ = (1 + X) d/dX` on formal power series `R⟦X⟧`. -/
@[expose] noncomputable def thetaDeriv {R : Type*} [CommRing R] :
    Derivation R (PowerSeries R) (PowerSeries R) :=
  ((1 : PowerSeries R) + PowerSeries.X) • PowerSeries.derivative
theorem coeff_thetaDeriv {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    (thetaDeriv F).coeff n = (n + 1 : R) * F.coeff (n + 1) + (n : R) * F.coeff n := by
  have hdef : thetaDeriv F = ((1 : PowerSeries R) + PowerSeries.X) * PowerSeries.derivative F := rfl
  rw [hdef, add_mul, one_mul, map_add, PowerSeries.coeff_derivative]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ n => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
lemma mul_mahler_eq (n : ℕ) (x : ℤ_[p]) :
    x * mahler n x = (n + 1 : ℤ_[p]) * mahler (n + 1) x + (n : ℤ_[p]) * mahler n x := by
  have hnat : ∀ m : ℕ, (m : ℤ_[p]) * mahler n (m : ℤ_[p]) =
      (n + 1 : ℤ_[p]) * mahler (n + 1) (m : ℤ_[p]) + (n : ℤ_[p]) * mahler n (m : ℤ_[p]) :=
    fun m ↦ by
      simp only [mahler_natCast_eq]
      have hchoose : m * m.choose n = (n + 1) * m.choose (n + 1) + n * m.choose n := by
        have h1 := Nat.choose_succ_right_eq m n
        by_cases hnm : n ≤ m
        · have h2 : m.choose n * (m - n) + n * m.choose n = m * m.choose n := by zify [hnm]; ring
          linarith
        · have hlt : m < n := Nat.lt_of_not_ge hnm
          simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]
      exact_mod_cast hchoose
  exact congrFun (PadicInt.denseRange_natCast.equalizer (continuous_id.mul (mahler n).continuous)
    ((continuous_const.mul (mahler (n + 1)).continuous).add
      (continuous_const.mul (mahler n).continuous)) (funext hnat)) x
/-- Under `amiceTransform`, multiplying a measure by `x` corresponds to `(1 + X) d/dX`. -/
theorem amiceTransform_mulId (μ : PAdicMeasure p ℤ_[p]) :
    amiceTransform μ.mulId = thetaDeriv (amiceTransform μ) := by
  ext n
  rw [coeff_amiceTransform, PAdicMeasure.integral_mulId, coeff_thetaDeriv, coeff_amiceTransform,
    coeff_amiceTransform,
    show powCont 1 * mahler n =
      ((n + 1 : ℤ_[p]) • mahler (n + 1) + (n : ℤ_[p]) • mahler n : C(ℤ_[p], ℤ_[p])) by
      apply ContinuousMap.ext; intro x; simpa [powCont_apply] using mul_mahler_eq n x,
    μ.integral_add, μ.integral_smul, μ.integral_smul]
theorem amiceTransform_twist_powCont (μ : PAdicMeasure p ℤ_[p]) (k : ℕ) :
    amiceTransform (μ.twist (powCont k)) = (thetaDeriv (R := ℤ_[p]))^[k] (amiceTransform μ) := by
  induction k with
  | zero =>
    have h1 : μ.twist (powCont 0) = μ := by
      apply PAdicMeasure.ext; funext n a
      change μ.integral (powCont 0 * indicatorBall n a) = μ.level n a
      rw [show powCont 0 * indicatorBall n a = indicatorBall n a by
        apply ContinuousMap.ext; intro x; simp [powCont], μ.integral_indicatorBall]
    simp [h1]
  | succ k ih =>
    have hstep : μ.twist (powCont (k + 1)) = (μ.twist (powCont k)).mulId := by
      apply PAdicMeasure.ext; funext n a
      change μ.integral (powCont (k + 1) * indicatorBall n a) =
        (μ.twist (powCont k)).integral (powCont 1 * indicatorBall n a)
      rw [PAdicMeasure.integral_twist]
      congr 1; apply ContinuousMap.ext; intro x; simp [powCont, pow_succ', mul_comm]
    rw [hstep, amiceTransform_mulId, ih, Function.iterate_succ_apply']
/-- Exact moment formula: `∫_{ℤ_p} x^k dμ(x) = (((1 + X) d/dX)^k F_μ(X)) |_{X = 0}`. -/
theorem integral_powCont_eq_constantCoeff_thetaDeriv (μ : PAdicMeasure p ℤ_[p]) (k : ℕ) :
    μ.integral (powCont k) =
      PowerSeries.constantCoeff ((thetaDeriv (R := ℤ_[p]))^[k] (amiceTransform μ)) := by
  rw [← amiceTransform_twist_powCont, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_amiceTransform, PAdicMeasure.integral_twist]
  congr 1; apply ContinuousMap.ext; intro x; simp [mahler_apply]
end AmiceTransform

/-! ### Section 5: Abstract Kummer Congruences for Moments -/
section AbstractKummer
variable {p : ℕ} [hp : Fact p.Prime]
theorem pow_dvd_integral_of_forall_pow_dvd (μ : PAdicMeasure p ℤ_[p]) (f : C(ℤ_[p], ℤ_[p]))
    (m : ℕ) (hf : ∀ x : ℤ_[p], (p : ℤ_[p]) ^ m ∣ f x) :
    (p : ℤ_[p]) ^ m ∣ μ.integral f := by
  have hnorm : ‖f‖ ≤ (p : ℝ) ^ (-(m : ℤ)) :=
    (ContinuousMap.norm_le _ (zpow_nonneg (by exact_mod_cast hp.out.pos.le) _)).mpr fun x ↦
      (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (Ideal.mem_span_singleton.mpr (hf x))
  exact Ideal.mem_span_singleton.mp <|
    (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp ((μ.norm_integral_le f).trans hnorm)
/-- **Abstract Kummer Congruence on `ℤ_p`**: if `∑ c_i x^{k_i} ≡ 0 (mod p^m)` for all `x ∈ ℤ_p`,
then `∑ c_i ∫ x^{k_i} dμ ≡ 0 (mod p^m)`. -/
theorem abstract_kummer_congr {ι : Type*} (μ : PAdicMeasure p ℤ_[p]) (s : Finset ι)
    (c : ι → ℤ_[p]) (k : ι → ℕ) (m : ℕ)
    (h : ∀ x : ℤ_[p], (p : ℤ_[p]) ^ m ∣ ∑ i ∈ s, c i * x ^ (k i)) :
    (p : ℤ_[p]) ^ m ∣ ∑ i ∈ s, c i * μ.integral (powCont (k i)) := by
  let f : C(ℤ_[p], ℤ_[p]) := ∑ i ∈ s, c i • powCont (k i)
  rw [show ∑ i ∈ s, c i * μ.integral (powCont (k i)) = μ.integral f by
    simp only [f, μ.integral_sum, μ.integral_smul]]
  exact pow_dvd_integral_of_forall_pow_dvd μ f m fun x ↦ by simpa [f] using h x
/-- **Abstract Kummer Congruence on `ℤ_p^×`**: if `∑ c_i x^{k_i} ≡ 0 (mod p^m)` holds for all
units `x ∈ ℤ_p^×`, then `∑ c_i ∫_{ℤ_p^×} x^{k_i} dμ ≡ 0 (mod p^m)`. -/
theorem abstract_kummer_congr_sieve {ι : Type*} (μ : PAdicMeasure p ℤ_[p]) (s : Finset ι)
    (c : ι → ℤ_[p]) (k : ι → ℕ) (m : ℕ)
    (h : ∀ x : ℤ_[p], ¬ ((p : ℤ_[p]) ∣ x) → (p : ℤ_[p]) ^ m ∣ ∑ i ∈ s, c i * x ^ (k i)) :
    (p : ℤ_[p]) ^ m ∣ ∑ i ∈ s, c i * μ.sieve.integral (powCont (k i)) := by
  let f : C(ℤ_[p], ℤ_[p]) := unitIndicator * ∑ i ∈ s, c i • powCont (k i)
  rw [show ∑ i ∈ s, c i * μ.sieve.integral (powCont (k i)) = μ.integral f by
    rw [show f = unitIndicator * (∑ i ∈ s, c i • powCont (k i)) from rfl, ← μ.integral_sieve,
      μ.sieve.integral_sum]; simp only [μ.sieve.integral_smul]]
  refine pow_dvd_integral_of_forall_pow_dvd μ f m fun x ↦ ?_
  by_cases hx : (p : ℤ_[p]) ∣ x
  · simp [f, unitIndicator_apply_of_dvd hx]
  · simpa [f, unitIndicator_apply_of_not_dvd hx] using h x hx
lemma pow_dvd_pow_sub_pow_of_modEq_totient {x : ℤ_[p]} (hx : ¬ ((p : ℤ_[p]) ∣ x))
    {m k₁ k₂ : ℕ} (hk : k₁ ≡ k₂ [MOD Nat.totient (p ^ m)]) :
    (p : ℤ_[p]) ^ m ∣ x ^ k₁ - x ^ k₂ := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_pow,
    map_pow, sub_eq_zero]
  have hux : IsUnit x := IsLocalRing.notMem_maximalIdeal.mp (by
    rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton])
  obtain ⟨u, hu⟩ := hux.map (PadicInt.toZModPow m)
  rw [← hu]; suffices u ^ k₁ = u ^ k₂ by exact congrArg Units.val this
  have hord : u ^ Nat.totient (p ^ m) = 1 := by
    simpa [ZMod.card_units_eq_totient] using pow_card_eq_one (x := u)
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
  · exact (this hk.symm (Nat.le_of_not_ge hle)).symm
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).mp hk
  rw [show k₂ = k₁ + Nat.totient (p ^ m) * d by omega, pow_add, pow_mul, hord, one_pow, mul_one]
/-- **Kummer Moment Congruence on `ℤ_p^×` (totient form)**. -/
theorem sieve_moment_congr_totient (μ : PAdicMeasure p ℤ_[p]) {m k₁ k₂ : ℕ}
    (hk : k₁ ≡ k₂ [MOD Nat.totient (p ^ m)]) :
    (p : ℤ_[p]) ^ m ∣ (μ.sieve.integral (powCont k₁) - μ.sieve.integral (powCont k₂)) := by
  have h := abstract_kummer_congr_sieve μ (Finset.univ : Finset (Fin 2))
    (fun i ↦ if i = 0 then (1 : ℤ_[p]) else -1) (fun i ↦ if i = 0 then k₁ else k₂) m fun x hx ↦ by
      simpa [Fin.sum_univ_two, sub_eq_add_neg] using pow_dvd_pow_sub_pow_of_modEq_totient hx hk
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using h
/-- **Kummer Moment Congruence on `ℤ_p^×`**: for `m ≥ 1` and `k₁ ≡ k₂ [MOD (p - 1) p^{m - 1}]`,
`∫_{ℤ_p^×} x^{k₁} dμ ≡ ∫_{ℤ_p^×} x^{k₂} dμ (mod p^m)`. -/
theorem sieve_moment_congr (μ : PAdicMeasure p ℤ_[p]) {m k₁ k₂ : ℕ} (hm : 1 ≤ m)
    (hk : k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]) :
    (p : ℤ_[p]) ^ m ∣ (μ.sieve.integral (powCont k₁) - μ.sieve.integral (powCont k₂)) := by
  refine sieve_moment_congr_totient μ ?_; rwa [Nat.totient_prime_pow hp.out hm, mul_comm]
theorem constantCoeff_iterate_thetaDeriv_sieve_congr (μ : PAdicMeasure p ℤ_[p]) {m k₁ k₂ : ℕ}
    (hm : 1 ≤ m) (hk : k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]) :
    (p : ℤ_[p]) ^ m ∣
      (PowerSeries.constantCoeff ((thetaDeriv (R := ℤ_[p]))^[k₁] (amiceTransform μ.sieve)) -
       PowerSeries.constantCoeff ((thetaDeriv (R := ℤ_[p]))^[k₂] (amiceTransform μ.sieve))) := by
  rw [← integral_powCont_eq_constantCoeff_thetaDeriv,
    ← integral_powCont_eq_constantCoeff_thetaDeriv]
  exact sieve_moment_congr μ hm hk
end AbstractKummer
/-! ### Section 6: Closed `0`-Binder Concrete Realizations and Sharp Counterexamples -/
section RealizationsAndCounterexamples
private local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
private local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
private lemma not_dvd_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : PadicInt.toZMod (p := p) x ≠ 0) : ¬ ((p : ℤ_[p]) ∣ x) := fun hd ↦ hx <| by
  change x ∈ RingHom.ker (PadicInt.toZMod (p := p))
  rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
/-- Concrete `p = 3` realization: Dirac convolution, Amice transform `(1 + X)^2`, exact
`thetaDeriv` moment evaluation, and unit-locus sieving of `δ_2` vs `δ_3`. -/
theorem padicThree_dirac_amice_moment_eval :
    (PAdicMeasure.dirac (p := 3) (R := ℤ_[3]) 1 * PAdicMeasure.dirac 1 = PAdicMeasure.dirac 2) ∧
    (amiceTransform (PAdicMeasure.dirac (p := 3) (2 : ℤ_[3])) = (1 + PowerSeries.X) ^ 2) ∧
    (PowerSeries.constantCoeff
      ((thetaDeriv (R := ℤ_[3]))^[3] (amiceTransform (PAdicMeasure.dirac (p := 3) (2 : ℤ_[3])))) =
      (8 : ℤ_[3])) ∧
    ((PAdicMeasure.dirac (p := 3) (R := ℤ_[3]) 2).sieve = PAdicMeasure.dirac 2) ∧
    ((PAdicMeasure.dirac (p := 3) (R := ℤ_[3]) 3).sieve = 0) := by
  refine ⟨by rw [← PAdicMeasure.dirac_add]; norm_num, amiceTransform_dirac_nat 2, ?_, ?_,
    PAdicMeasure.sieve_dirac_of_dvd (x := (3 : ℤ_[3])) (by norm_num)⟩
  · rw [← integral_powCont_eq_constantCoeff_thetaDeriv, PAdicMeasure.integral_dirac]
    norm_num [powCont]
  · exact PAdicMeasure.sieve_dirac_of_not_dvd
      (not_dvd_of_toZMod_ne_zero (by rw [map_ofNat]; decide))
/-- Concrete `p = 5` realization: `δ_2 - δ_3` moments and Kummer congruences mod `5` and `25`. -/
theorem padicFive_dirac_kummer_eval :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let μ : PAdicMeasure 5 ℤ_[5] := PAdicMeasure.dirac 2 - PAdicMeasure.dirac 3
    (μ.sieve.integral (powCont 1) = (-1 : ℤ_[5])) ∧
    (μ.sieve.integral (powCont 5) = (-211 : ℤ_[5])) ∧
    ((5 : ℤ_[5]) ∣ μ.sieve.integral (powCont 1) - μ.sieve.integral (powCont 5)) ∧
    ((5 : ℤ_[5]) ^ 2 ∣ μ.sieve.integral (powCont 1) - μ.sieve.integral (powCont 21)) := by
  intro _ μ
  have hs : μ.sieve = μ := by
    rw [show μ = PAdicMeasure.dirac 2 + (-1 : ℤ_[5]) • PAdicMeasure.dirac 3 by
        simp [μ, sub_eq_add_neg], PAdicMeasure.sieve_add, PAdicMeasure.sieve_smul,
      PAdicMeasure.sieve_dirac_of_not_dvd (not_dvd_of_toZMod_ne_zero (by rw [map_ofNat]; decide)),
      PAdicMeasure.sieve_dirac_of_not_dvd (not_dvd_of_toZMod_ne_zero (by rw [map_ofNat]; decide))]
  refine ⟨by rw [hs, PAdicMeasure.integral_sub_measure, PAdicMeasure.integral_dirac,
      PAdicMeasure.integral_dirac]; norm_num [powCont],
    by rw [hs, PAdicMeasure.integral_sub_measure, PAdicMeasure.integral_dirac,
      PAdicMeasure.integral_dirac]; norm_num [powCont],
    by simpa using sieve_moment_congr μ (m := 1) le_rfl (k₁ := 1) (k₂ := 5) (by decide),
    sieve_moment_congr μ (m := 2) (by decide) (k₁ := 1) (k₂ := 21) (by decide)⟩
/-- Concrete `p = 7` realization: `δ_3 + 2 • δ_7`, sieving strips `δ_7` and Kummer mod `7`. -/
theorem padicSeven_sieve_amice_eval :
    have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    let μ : PAdicMeasure 7 ℤ_[7] := PAdicMeasure.dirac 3 + (2 : ℤ_[7]) • PAdicMeasure.dirac 7
    (μ.totalMass = (3 : ℤ_[7])) ∧ (μ.sieve = PAdicMeasure.dirac 3) ∧
    (amiceTransform μ.sieve = (1 + PowerSeries.X) ^ 3) ∧
    ((7 : ℤ_[7]) ∣ μ.sieve.integral (powCont 2) - μ.sieve.integral (powCont 8)) := by
  intro _ μ
  have hs : μ.sieve = PAdicMeasure.dirac 3 := by
    rw [PAdicMeasure.sieve_add, PAdicMeasure.sieve_smul,
      PAdicMeasure.sieve_dirac_of_not_dvd (not_dvd_of_toZMod_ne_zero (by rw [map_ofNat]; decide)),
      PAdicMeasure.sieve_dirac_of_dvd (x := (7 : ℤ_[7])) (by norm_num), smul_zero, add_zero]
  refine ⟨?_, hs, by rw [hs]; exact amiceTransform_dirac_nat 3,
    by simpa using sieve_moment_congr μ (m := 1) le_rfl (k₁ := 2) (k₂ := 8) (by decide)⟩
  have htot : ∀ x : ℤ_[7], (PAdicMeasure.dirac (p := 7) (R := ℤ_[7]) x).totalMass = 1 := fun x ↦ by
    simp [PAdicMeasure.totalMass, PAdicMeasure.dirac_level,
      zmod_pow_zero_eq_zero (PadicInt.toZModPow 0 x)]
  simp only [μ, PAdicMeasure.totalMass_add, PAdicMeasure.totalMass_smul, htot, smul_eq_mul, mul_one]
  norm_num
/-- Counterexample 1: omitting sieving to `ℤ_p^×` breaks Kummer congruence on `δ_5` at `p = 5`. -/
theorem nonSieved_dirac_breaks_kummer_congr_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (0 ≡ 4 [MOD (5 - 1) * 5 ^ (1 - 1)]) ∧
    ¬ ((5 : ℤ_[5]) ∣ ((PAdicMeasure.dirac (p := 5) (5 : ℤ_[5])).integral (powCont 0) -
       (PAdicMeasure.dirac (p := 5) (5 : ℤ_[5])).integral (powCont 4))) := by
  refine ⟨by decide, ?_⟩; rw [PAdicMeasure.integral_dirac, PAdicMeasure.integral_dirac]
  refine not_dvd_of_toZMod_ne_zero ?_
  simp only [powCont_apply, pow_zero, map_sub, map_one, map_pow, map_ofNat]; decide
/-- Counterexample 2: violating the modulus `φ(p^m)` breaks Kummer congruence on `δ_2^*`. -/
theorem wrong_totient_modulus_breaks_kummer_congr_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ¬ (1 ≡ 2 [MOD 4]) ∧
    ¬ ((5 : ℤ_[5]) ∣ ((PAdicMeasure.dirac (p := 5) (2 : ℤ_[5])).sieve.integral (powCont 1) -
       (PAdicMeasure.dirac (p := 5) (2 : ℤ_[5])).sieve.integral (powCont 2))) := by
  refine ⟨by decide, ?_⟩
  rw [PAdicMeasure.sieve_dirac_of_not_dvd (not_dvd_of_toZMod_ne_zero (by rw [map_ofNat]; decide)),
    PAdicMeasure.integral_dirac, PAdicMeasure.integral_dirac]
  refine not_dvd_of_toZMod_ne_zero ?_
  simp only [powCont_apply, pow_one, map_sub, map_pow, map_ofNat]; decide
/-- Counterexample 3: constant weight family `1` breaks projective compatibility at `p = 3`. -/
theorem constant_one_family_breaks_compat_three :
    (∑ _ ∈ Finset.univ.filter (fun b : ZMod (3 ^ 1) ↦ projSucc 3 0 b = 0), (1 : ℤ_[3])) ≠
      (1 : ℤ_[3]) := by
  have hall : Finset.univ.filter (fun b : ZMod (3 ^ 1) ↦ projSucc 3 0 b = 0) = Finset.univ := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod_pow_zero_eq_zero (projSucc 3 0 b)
  rw [hall, Finset.sum_const, Finset.card_univ, ZMod.card, pow_one, nsmul_eq_mul, mul_one]
  intro heq; have h0 := congrArg (PadicInt.toZMod (p := 3)) heq
  rw [map_natCast, map_one] at h0; exact absurd h0 (by decide)
/-- Counterexample 4: ordinary derivative `d/dX` breaks the second moment formula at `p = 5`. -/
theorem plain_derivative_breaks_moment_formula_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let F : PowerSeries ℤ_[5] := amiceTransform (PAdicMeasure.dirac (p := 5) (2 : ℤ_[5]))
    (PowerSeries.constantCoeff ((thetaDeriv (R := ℤ_[5]))^[2] F) = (4 : ℤ_[5])) ∧
    (PowerSeries.constantCoeff ((PowerSeries.derivative (R := ℤ_[5]))^[2] F) = (2 : ℤ_[5])) ∧
    (PowerSeries.constantCoeff ((PowerSeries.derivative (R := ℤ_[5]))^[2] F) ≠
      (PAdicMeasure.dirac (p := 5) (2 : ℤ_[5])).integral (powCont 2)) := by
  intro _ F
  have htheta : PowerSeries.constantCoeff ((thetaDeriv (R := ℤ_[5]))^[2] F) = (4 : ℤ_[5]) := by
    rw [← integral_powCont_eq_constantCoeff_thetaDeriv, PAdicMeasure.integral_dirac]
    norm_num [powCont]
  have hplain : PowerSeries.constantCoeff ((PowerSeries.derivative (R := ℤ_[5]))^[2] F) =
      (2 : ℤ_[5]) := by
    rw [PowerSeries.constantCoeff_iterate_derivative, show F.coeff 2 = (1 : ℤ_[5]) by
      rw [show F = amiceTransform (PAdicMeasure.dirac (p := 5) ((2 : ℕ) : ℤ_[5])) from rfl,
        coeff_amiceTransform_dirac, Ring.choose_natCast]; norm_num]; norm_num
  refine ⟨htheta, hplain, ?_⟩; rw [hplain, PAdicMeasure.integral_dirac]
  intro heq; have h0 := congrArg (PadicInt.toZMod (p := 5)) heq
  simp only [powCont_apply, map_pow, map_ofNat] at h0; exact absurd h0 (by decide)
/-- Counterexample 5: sieving annihilates the Dirac mass at `0` at `p = 7`. -/
theorem sieve_kills_zero_mass_seven :
    have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    ((PAdicMeasure.dirac (p := 7) (R := ℤ_[7]) 0).totalMass = 1) ∧
    ((PAdicMeasure.dirac (p := 7) (R := ℤ_[7]) 0).sieve.totalMass = 0) ∧
    ((PAdicMeasure.dirac (p := 7) (R := ℤ_[7]) 0).sieve.totalMass ≠
      (PAdicMeasure.dirac (p := 7) (R := ℤ_[7]) 0).totalMass) := by
  have h1 : (PAdicMeasure.dirac (p := 7) (R := ℤ_[7]) 0).totalMass = 1 := by
    rw [PAdicMeasure.dirac_zero, PAdicMeasure.totalMass_one]
  have h2 : (PAdicMeasure.dirac (p := 7) (R := ℤ_[7]) 0).sieve.totalMass = 0 := by
    rw [PAdicMeasure.sieve_dirac_of_dvd (dvd_zero _), PAdicMeasure.totalMass_zero]
  exact ⟨h1, h2, by rw [h1, h2]; exact zero_ne_one⟩
end RealizationsAndCounterexamples
end PaperLib.NumberTheory.Iwasawa.PAdicMeasureInterp
