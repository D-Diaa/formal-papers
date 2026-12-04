/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.QuantumInvariant.QuantumSkeinTQFT
public import TauCeti.Algebra.TemperleyLieb.MarkovTrace

import PaperLib.Algebra.TemperleyLieb.Basic
import PaperLib.KnotTheory.TorusSkein.Algebra
import PaperLib.KnotTheory.TorusSkein.LaurentModule
import PaperLib.KnotTheory.TorusSkein.LensSpace
import PaperLib.LowDimTopology.QuantumInvariant.TuraevViro.RacahWigner
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.TemperleyLieb.Basic
import TauCeti.Algebra.TemperleyLieb.QuantumDimension
import TauCeti.QuantumGroups.QuantumInteger.Chebyshev
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
import TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility

/-!
# Jones--Wenzl Projectors, Quantum Traces, and Lickorish--Kirby Handleslide Invariance

This module formalizes, using only standard Lean axioms (`LowDimTopology.CassonWenzlNormal`,
companion outline `JonesWenzlKirby.tex`):

1. **Jones--Wenzl projectors and tower absorption** (`jonesWenzlIdempotent_wenzlRecurrence_proj`):
   general strand-tower inclusions `strandInclLe`, Wenzl's recurrence, idempotency, two-sided
   generator annihilation, uniqueness, nested absorption, capping, and Markov partial-trace step.
2. **Quantum traces and root-of-unity negligible ideal** (`jonesWenzl_quantumTrace_chebyshevZero`,
   `jonesWenzl_quantumTrace_chebyshevZero_complex`): Markov trace of `jonesWenzl δ n` as Chebyshev
   quantum integers, and negligible radical vanishing at `q^(2*r) = -1` and `kauffmanRoot r`.
3. **Lickorish--Kirby `Ω_r`, encircling, and handleslide invariance**
   (`lickorishKirbyOmega_handleSlide_invariance`,
   `lickorishKirbyOmega_handleSlide_invariance_complex`):
   Verlinde eigenvector divisibility, Lickorish encircling in `KnotTheory.solidTorusAct`,
   `framingTwist` invariance of `verlindeIdeal`, framed unknot and `k`-colored Hopf handleslide
   invariance, plus `r = 3, 4, 5` witnesses and rational sharpness failure at `q = 2`.
-/

public section

open Polynomial Finset PaperLib
open scoped BigOperators

namespace LowDimTopology.CassonWenzlNormal

private lemma neg_one_zpow_two_mul {R : Type*} [CommRing R] (k : ℤ) :
    ((-1 : Rˣ) ^ (2 * k) : Rˣ) = 1 := by
  rw [zpow_mul, show ((-1 : Rˣ) ^ (2 : ℤ) : Rˣ) = 1 by ext; simp, one_zpow]

/-! ### 1. Jones--Wenzl Projectors, Tower Absorption, and Partial-Trace Markov Step -/

section JonesWenzlProjector

open TauCeti
open TauCeti.TemperleyLieb

section Incl

variable {R : Type*} [CommSemiring R] {δ : R}

/-- General strand-tower `R`-algebra inclusion `TemperleyLieb R δ m →ₐ[R] TemperleyLieb R δ n`
for any `m ≤ n`. -/
def strandInclLe {m n : ℕ} (h : m ≤ n) :
    TemperleyLieb R δ m →ₐ[R] TemperleyLieb R δ n :=
  lift (fun i : Fin (m - 1) ↦ e (n := n) δ ⟨i.1, by omega⟩)
    (fun _ ↦ e_mul_self _) (fun hadj ↦ e_mul_e_mul_e (by simpa using hadj))
    (fun hdist ↦ (commute_e (by simpa using hdist)).eq)

theorem strandInclLe_def {m n : ℕ} (h : m ≤ n) :
    strandInclLe (R := R) (δ := δ) h =
      lift (fun i : Fin (m - 1) ↦ e (n := n) δ ⟨i.1, by omega⟩)
        (fun _ ↦ e_mul_self _) (fun hadj ↦ e_mul_e_mul_e (by simpa using hadj))
        (fun hdist ↦ (commute_e (by simpa using hdist)).eq) := by rfl

@[simp, grind =] theorem strandInclLe_e {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    strandInclLe h (e δ i) = e (n := n) δ ⟨i.1, by omega⟩ := by
  rw [strandInclLe_def]; exact lift_e _ _ _ _ i

@[simp, grind =] theorem strandInclLe_rfl (m : ℕ) :
    strandInclLe (R := R) (δ := δ) (le_refl m) = AlgHom.id R (TemperleyLieb R δ m) :=
  hom_ext fun i ↦ by simp

theorem strandInclLe_comp {m k n : ℕ} (h₁ : m ≤ k) (h₂ : k ≤ n) :
    (strandInclLe (R := R) (δ := δ) h₂).comp (strandInclLe (R := R) (δ := δ) h₁) =
      strandInclLe (R := R) (δ := δ) (h₁.trans h₂) := hom_ext fun i ↦ by simp

@[simp, grind =] theorem strandInclLe_strandInclLe {m k n : ℕ} (h₁ : m ≤ k) (h₂ : k ≤ n)
    (x : TemperleyLieb R δ m) : strandInclLe h₂ (strandInclLe h₁ x) =
      strandInclLe (h₁.trans h₂) x :=
  AlgHom.congr_fun (strandInclLe_comp h₁ h₂) x

@[simp, grind =] theorem strandInclLe_succ (m : ℕ) :
    strandInclLe (R := R) (δ := δ) (Nat.le_succ (m + 1)) = strandIncl :=
  hom_ext fun i ↦ by simp [strandIncl_e]; rfl

theorem strandIncl_comp_strandInclLe {m k : ℕ} (h : m ≤ k + 1) :
    strandIncl.comp (strandInclLe (R := R) (δ := δ) h) =
      strandInclLe (R := R) (δ := δ) (Nat.le_trans h (Nat.le_succ (k + 1))) := by
  rw [← strandInclLe_succ k, strandInclLe_comp]

@[simp, grind =] theorem aug_strandInclLe {m n : ℕ} (h : m ≤ n) (x : TemperleyLieb R δ m) :
    aug (strandInclLe h x) = aug x :=
  AlgHom.congr_fun (hom_ext (F := (aug : TemperleyLieb R δ n →ₐ[R] R).comp (strandInclLe h))
    (G := aug) fun i ↦ by simp) x

end Incl

section Projector

variable {R : Type*} [CommRing R] {δ : R}

theorem strandInclLe_jonesWenzl_mul {m n : ℕ} (hm : m ≤ n)
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (TauCeti.qInt R δ k)) :
    strandInclLe hm (jonesWenzl δ m) * jonesWenzl δ n = jonesWenzl δ n := by
  rw [mul_jonesWenzl h, aug_strandInclLe, aug_jonesWenzl, one_smul]

theorem mul_strandInclLe_jonesWenzl {m n : ℕ} (hm : m ≤ n)
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (TauCeti.qInt R δ k)) :
    jonesWenzl δ n * strandInclLe hm (jonesWenzl δ m) = jonesWenzl δ n := by
  rw [jonesWenzl_mul h, aug_strandInclLe, aug_jonesWenzl, one_smul]

theorem strandInclLe_jonesWenzl_mul_of_lt {m n : ℕ} (hm : m < n)
    (h : ∀ k ∈ Finset.Icc 1 (n - 1), IsUnit (TauCeti.qInt R δ k)) :
    strandInclLe hm.le (jonesWenzl δ m) * jonesWenzl δ n = jonesWenzl δ n ∧
      jonesWenzl δ n * strandInclLe hm.le (jonesWenzl δ m) = jonesWenzl δ n := by
  rcases n with _ | _ | k
  · exact absurd hm (Nat.not_lt_zero _)
  · obtain rfl : m = 0 := by omega
    simp
  · have hprev : ∀ j ∈ Finset.Icc 1 (k + 1), IsUnit (TauCeti.qInt R δ j) := by simpa using h
    have hm' : m ≤ k + 1 := by omega
    have hfac : strandInclLe hm.le (jonesWenzl δ m) =
        strandIncl (strandInclLe hm' (jonesWenzl δ m)) :=
      (AlgHom.congr_fun (strandIncl_comp_strandInclLe (R := R) (δ := δ) hm') _).symm
    exact ⟨by rw [← strandIncl_jonesWenzl_mul_jonesWenzl hprev, ← mul_assoc, hfac, ← map_mul,
        strandInclLe_jonesWenzl_mul hm' hprev],
      by rw [← jonesWenzl_mul_strandIncl_jonesWenzl hprev, mul_assoc, hfac, ← map_mul,
        mul_strandInclLe_jonesWenzl hm' hprev]⟩

theorem jonesWenzl_cap_last_eq (m : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (m + 1), IsUnit (TauCeti.qInt R δ k)) :
    e δ (Fin.last m) * strandIncl (jonesWenzl δ (m + 1)) * e δ (Fin.last m) =
      (TauCeti.qInt R δ (m + 2) * Ring.inverse (TauCeti.qInt R δ (m + 1))) •
        (strandInclLe (by omega : m ≤ m + 2) (jonesWenzl δ m) * e δ (Fin.last m)) := by
  cases m with
  | zero => simp [TauCeti.qInt_two, e_mul_self]
  | succ k =>
    rw [show strandInclLe (by omega : k + 1 ≤ k + 3) (jonesWenzl δ (k + 1)) =
        strandIncl (strandIncl (jonesWenzl δ (k + 1))) by
      simpa [strandInclLe_succ] using (AlgHom.congr_fun
        (strandIncl_comp_strandInclLe (R := R) (δ := δ) (Nat.le_succ (k + 1))) _).symm]
    exact e_last_mul_strandIncl_jonesWenzl_mul_e_last h

theorem isMarkovTrace_jonesWenzl_step {tr : ∀ k : ℕ, TemperleyLieb R δ k →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (m : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (m + 2), IsUnit (TauCeti.qInt R δ k)) :
    tr (m + 2) (jonesWenzl δ (m + 2)) =
        (TauCeti.qInt R δ (m + 3) * Ring.inverse (TauCeti.qInt R δ (m + 2))) *
          tr (m + 1) (jonesWenzl δ (m + 1)) ∧
      tr (m + 2) (strandIncl (jonesWenzl δ (m + 1)) * e δ (Fin.last m) *
          strandIncl (jonesWenzl δ (m + 1))) =
        tr (m + 1) (jonesWenzl δ (m + 1)) := by
  have hprev : ∀ k ∈ Finset.Icc 1 (m + 1), IsUnit (TauCeti.qInt R δ k) :=
    fun k hk ↦ h k (Finset.Icc_subset_Icc le_rfl (by omega) hk)
  have hcap : tr (m + 2) (strandIncl (jonesWenzl δ (m + 1)) * e δ (Fin.last m) *
      strandIncl (jonesWenzl δ (m + 1))) = tr (m + 1) (jonesWenzl δ (m + 1)) := by
    rw [htr.map_strandIncl_mul_e_last_mul, (isIdempotentElem_jonesWenzl hprev).eq]
  refine ⟨?_, hcap⟩
  rw [jonesWenzl_add_two, map_sub, map_smul, htr.map_strandIncl, hcap, smul_eq_mul,
    TauCeti.qInt_add_two_mul_inverse δ (m + 1) (h (m + 2) (by simp))]
  ring

/-- Complete Jones--Wenzl projector package on `TemperleyLieb R δ n`. -/
theorem jonesWenzlIdempotent_wenzlRecurrence_proj (δ : R) (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (TauCeti.qInt R δ k)) :
    aug (jonesWenzl δ n) = 1 ∧ IsIdempotentElem (jonesWenzl δ n) ∧
      (∀ i : Fin (n - 1), e δ i * jonesWenzl δ n = 0 ∧ jonesWenzl δ n * e δ i = 0) ∧
      (∀ f : TemperleyLieb R δ n, aug f = 1 →
        (∀ i : Fin (n - 1), e δ i * f = 0 ∧ f * e δ i = 0) → f = jonesWenzl δ n) ∧
      (∀ m (hm : m ≤ n), strandInclLe hm (jonesWenzl δ m) * jonesWenzl δ n = jonesWenzl δ n ∧
          jonesWenzl δ n * strandInclLe hm (jonesWenzl δ m) = jonesWenzl δ n) ∧
      (∀ m, m + 2 ≤ n → jonesWenzl δ (m + 2) = strandIncl (jonesWenzl δ (m + 1)) -
          (TauCeti.qInt R δ (m + 1) * Ring.inverse (TauCeti.qInt R δ (m + 2))) •
            (strandIncl (jonesWenzl δ (m + 1)) * e δ (Fin.last m) *
              strandIncl (jonesWenzl δ (m + 1)))) ∧
      (∀ (tr : ∀ k : ℕ, TemperleyLieb R δ k →ₗ[R] R), IsMarkovTrace R δ tr →
        ∀ m, m + 2 ≤ n →
          tr (m + 2) (jonesWenzl δ (m + 2)) =
              (TauCeti.qInt R δ (m + 3) * Ring.inverse (TauCeti.qInt R δ (m + 2))) *
                tr (m + 1) (jonesWenzl δ (m + 1)) ∧
            tr (m + 2) (strandIncl (jonesWenzl δ (m + 1)) * e δ (Fin.last m) *
                strandIncl (jonesWenzl δ (m + 1))) =
              tr (m + 1) (jonesWenzl δ (m + 1))) :=
  ⟨aug_jonesWenzl n, isIdempotentElem_jonesWenzl h,
    fun i ↦ ⟨e_mul_jonesWenzl h i, jonesWenzl_mul_e h i⟩,
    fun f hf hfe ↦ eq_jonesWenzl_of_e_mul_eq_zero h hf fun i ↦ (hfe i).1,
    fun m hm ↦ ⟨strandInclLe_jonesWenzl_mul hm h, mul_strandInclLe_jonesWenzl hm h⟩,
    fun _ _ ↦ jonesWenzl_add_two _, fun tr htr m _ ↦ isMarkovTrace_jonesWenzl_step htr m
      fun k hk ↦ h k (Finset.Icc_subset_Icc le_rfl (by omega) hk)⟩

end Projector

end JonesWenzlProjector

/-! ### 2. Quantum Traces, Chebyshev Zeros, and Root-of-Unity Negligible Radical -/

section QuantumTraceAndNegligible

open TauCeti
open TauCeti.TemperleyLieb

section RootDef

/-- Canonical Kauffman `4r`-th root of unity `exp(π i / (2r))` in `ℂˣ`. -/
noncomputable def kauffmanRoot (r : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * r))) (Complex.exp_ne_zero _)

theorem kauffmanRoot_def (r : ℕ) :
    kauffmanRoot r = Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * r)))
      (Complex.exp_ne_zero _) := by rfl

@[simp, grind =] theorem kauffmanRoot_val (r : ℕ) :
    (kauffmanRoot r : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * r)) := by rfl

theorem kauffmanRoot_sq (r : ℕ) :
    ((kauffmanRoot r ^ 2 : ℂˣ) : ℂ) = PaperLib.TuraevViro.turaevViroRoot r := by
  rw [Units.val_pow_eq_pow_val, kauffmanRoot_val, PaperLib.TuraevViro.turaevViroRoot_def,
    ← Complex.exp_nat_mul]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · congr 1; have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr0; push_cast; field_simp

theorem kauffmanRoot_pow_two_mul {r : ℕ} (hr : 2 ≤ r) : kauffmanRoot r ^ (2 * r) = -1 := by
  ext; rw [Units.val_pow_eq_pow_val, pow_mul, ← Units.val_pow_eq_pow_val, kauffmanRoot_sq,
    PaperLib.TuraevViro.turaevViroRoot_pow_self hr]; simp

theorem isPrimitiveRoot_kauffmanRoot_sq {r : ℕ} (hr : 2 ≤ r) :
    IsPrimitiveRoot ((kauffmanRoot r ^ 2 : ℂˣ) : ℂ) (2 * r) := by
  rw [kauffmanRoot_sq]; exact PaperLib.TuraevViro.isPrimitiveRoot_turaevViroRoot hr

theorem kauffmanRoot_loop_eq (r : ℕ) :
    -(((kauffmanRoot r ^ 2 : ℂˣ) : ℂ) + ((kauffmanRoot r ^ (-2 : ℤ) : ℂˣ) : ℂ)) =
      -((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) := by
  rw [kauffmanRoot_sq, show ((kauffmanRoot r ^ (-2 : ℤ) : ℂˣ) : ℂ) =
      (PaperLib.TuraevViro.turaevViroRoot r)⁻¹ by
      rw [zpow_neg, zpow_ofNat, Units.val_inv_eq_inv_val, kauffmanRoot_sq],
    PaperLib.TuraevViro.turaevViroRoot_def, ← Complex.exp_neg]
  push_cast; rw [Complex.cos]; congr 1
  rw [show ((Real.pi : ℂ) / r) * Complex.I = Real.pi * Complex.I / r by ring,
    show -((Real.pi : ℂ) / r) * Complex.I = -(Real.pi * Complex.I / r) by ring]; ring

end RootDef

section GeneralTrace

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem qInt_add_one_eq_chebyshev_S (δ : R) (n : ℕ) :
    TauCeti.qInt R δ (n + 1) = (Polynomial.Chebyshev.S R n).eval δ := by
  rw [TauCeti.qInt_def]; congr 2; omega

theorem qInt_neg_add_one (d : R) (n : ℕ) :
    TauCeti.qInt R (-d) (n + 1) = (-1 : R) ^ n * TauCeti.qInt R d (n + 1) := by
  rw [TauCeti.qInt_neg_left, show n + 1 + 1 = n + 2 by omega, pow_add,
    show (-1 : R) ^ 2 = 1 by ring, mul_one]

theorem markovTrace_jonesWenzl_eq_chebyshev_S (q : Rˣ) {δ : R}
    (hδ : δ = -(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R))) {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (TauCeti.qInt R δ k)) :
    markovTrace (q ^ 2) (by rw [hδ, zpow_neg, zpow_ofNat]) (jonesWenzl δ n) =
        TauCeti.qInt R δ (n + 1) ∧
      TauCeti.qInt R δ (n + 1) = (Polynomial.Chebyshev.S R n).eval δ ∧
      (Polynomial.Chebyshev.S R n).eval δ =
        (-1 : R) ^ n *
          TauCeti.qInt R (((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R)) (n + 1) := by
  refine ⟨markovTrace_jonesWenzl (q ^ 2) (by rw [hδ, zpow_neg, zpow_ofNat]) h,
    qInt_add_one_eq_chebyshev_S δ n, ?_⟩
  rw [← qInt_add_one_eq_chebyshev_S, hδ, qInt_neg_add_one]

theorem qInt_eq_zero_of_pow_two_mul_eq_neg_one (q : Rˣ) {r : ℕ} (hr : 1 ≤ r)
    (hq : q ^ (2 * r) = -1)
    (hu : IsUnit (((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R))) :
    TauCeti.qInt R (-(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R))) r = 0 ∧
      (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval
          (-(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R))) = 0 := by
  have hinv : ((q ^ 2)⁻¹ : Rˣ) = q ^ (-2 : ℤ) := by rw [zpow_neg, zpow_ofNat]
  have hu' : IsUnit ((((q ^ 2 : Rˣ) : R) - (((q ^ 2)⁻¹ : Rˣ) : R))) := by rwa [hinv]
  have hmul : (((q ^ 2 : Rˣ) : R) - (((q ^ 2)⁻¹ : Rˣ) : R)) *
      TauCeti.qInt R (((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R)) r = 0 := by
    rw [← hinv, TauCeti.sub_inv_mul_qInt_add_inv (q ^ 2) r,
      show (((q ^ 2 : Rˣ) : R)) ^ r = -1 by rw [← Units.val_pow_eq_pow_val, ← pow_mul, hq]; simp,
      show ((((q ^ 2)⁻¹ : Rˣ) : R)) ^ r = -1 by
        rw [← Units.val_pow_eq_pow_val, inv_pow, ← pow_mul, hq]; simp, sub_self]
  have hqneg : TauCeti.qInt R (-(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R))) r = 0 := by
    rw [TauCeti.qInt_neg_left, hu'.mul_right_eq_zero.mp hmul, mul_zero]
  refine ⟨hqneg, ?_⟩
  rwa [← show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega, ← qInt_add_one_eq_chebyshev_S,
    show r - 1 + 1 = r by omega]

theorem markovTrace_jonesWenzl_mul_eq_zero_of_qInt_eq_zero (q : Rˣ) {δ : R}
    (hδ : δ = -(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R))) {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (TauCeti.qInt R δ k))
    (hzero : TauCeti.qInt R δ (n + 1) = 0) :
    markovTrace (q ^ 2) (by rw [hδ, zpow_neg, zpow_ofNat]) (jonesWenzl δ n) = 0 ∧
      ∀ x : TemperleyLieb R δ n,
        markovTrace (q ^ 2) (by rw [hδ, zpow_neg, zpow_ofNat]) (jonesWenzl δ n * x) = 0 ∧
          markovTrace (q ^ 2) (by rw [hδ, zpow_neg, zpow_ofNat]) (x * jonesWenzl δ n) = 0 := by
  have htr : markovTrace (q ^ 2) (by rw [hδ, zpow_neg, zpow_ofNat]) (jonesWenzl δ n) = 0 := by
    rw [markovTrace_jonesWenzl (q ^ 2) _ h, hzero]
  exact ⟨htr, fun x ↦ ⟨by rw [jonesWenzl_mul h, map_smul, htr, smul_zero],
    by rw [mul_jonesWenzl h, map_smul, htr, smul_zero]⟩⟩

end GeneralTrace

section FieldAndComplexTrace

private lemma pow_two_mul_sq_eq_one_of_sub_eq_zero {K : Type*} [Field K] (q : Kˣ) (j : ℕ)
    (hzero : ((q ^ (j : ℤ) : Kˣ) : K) - ((q ^ (-(j : ℤ)) : Kˣ) : K) = 0) :
    ((q ^ 2 : Kˣ) : K) ^ j = 1 := by
  have heq : (q : K) ^ (j : ℤ) = (q : K) ^ (-(j : ℤ)) := by
    simpa [Units.val_zpow_eq_zpow_val] using sub_eq_zero.mp hzero
  rw [Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast,
    show ((2 * j : ℕ) : ℤ) = (j : ℤ) + (j : ℤ) by push_cast; ring, zpow_add₀ (Units.ne_zero q)]
  nth_rw 1 [heq]; rw [← zpow_add₀ (Units.ne_zero q), neg_add_cancel, zpow_zero]

theorem isUnit_qInt_of_isPrimitiveRoot_sq {K : Type*} [Field K] (q : Kˣ) {r : ℕ} (hr : 2 ≤ r)
    (hq : IsPrimitiveRoot ((q ^ 2 : Kˣ) : K) (2 * r)) :
    q ^ (2 * r) = -1 ∧ IsUnit (((q ^ 2 : Kˣ) : K) - ((q ^ (-2 : ℤ) : Kˣ) : K)) ∧
      (∀ k ∈ Finset.Icc 1 (r - 1),
        IsUnit (TauCeti.qInt K (-(((q ^ 2 : Kˣ) : K) + ((q ^ (-2 : ℤ) : Kˣ) : K))) k)) ∧
      TauCeti.qInt K (-(((q ^ 2 : Kˣ) : K) + ((q ^ (-2 : ℤ) : Kˣ) : K))) r = 0 := by
  have hpow : q ^ (2 * r) = -1 := by
    have hsq : (((q ^ 2 : Kˣ) : K) ^ r) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm r 2]; exact hq.pow_eq_one
    have hneg : ((q ^ 2 : Kˣ) : K) ^ r = -1 :=
      (sq_eq_one_iff.mp hsq).resolve_left (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega))
    ext; rw [Units.val_pow_eq_pow_val, pow_mul, ← Units.val_pow_eq_pow_val, hneg]; simp
  have hsub_ne : ∀ m : ℕ, 0 < m → m < r →
      (((q ^ (2 * (m : ℤ)) : Kˣ) : K) - ((q ^ (-(2 * (m : ℤ)) : ℤ) : Kˣ) : K)) ≠ 0 := by
    intro m hm0 hmr hzero
    exact hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      (pow_two_mul_sq_eq_one_of_sub_eq_zero q (2 * m) (by simpa [Nat.cast_mul] using hzero))
  have hu0 : IsUnit (((q ^ 2 : Kˣ) : K) - ((q ^ (-2 : ℤ) : Kˣ) : K)) :=
    Ne.isUnit (by simpa using hsub_ne 1 (by omega) hr)
  have hinv : ((q ^ 2)⁻¹ : Kˣ) = q ^ (-2 : ℤ) := by rw [zpow_neg, zpow_ofNat]
  have hunits : ∀ k ∈ Finset.Icc 1 (r - 1),
      IsUnit (TauCeti.qInt K (-(((q ^ 2 : Kˣ) : K) + ((q ^ (-2 : ℤ) : Kˣ) : K))) k) := by
    intro k hk; rw [Finset.mem_Icc] at hk; rw [TauCeti.isUnit_qInt_neg_left_iff]
    refine Ne.isUnit fun hk0 ↦ ?_
    have hprod := TauCeti.sub_inv_mul_qInt_add_inv (q ^ 2) k
    rw [hinv, hk0, mul_zero] at hprod
    have h1 : ((q ^ 2 : Kˣ) : K) ^ k = ((q ^ (2 * (k : ℤ)) : Kˣ) : K) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]; congr 1
      rw [← zpow_natCast, ← zpow_mul]; norm_cast
    have h2 : ((q ^ (-2 : ℤ) : Kˣ) : K) ^ k = ((q ^ (-(2 * (k : ℤ))) : Kˣ) : K) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]; congr 1; rw [← zpow_mul, neg_mul]
    exact hsub_ne k hk.1 (by omega) (by rw [← h1, ← h2, ← hprod])
  exact ⟨hpow, hu0, hunits, (qInt_eq_zero_of_pow_two_mul_eq_neg_one q (by omega) hpow hu0).1⟩

theorem isUnit_qInt_kauffmanRoot {r : ℕ} (hr : 2 ≤ r) :
    (∀ k ∈ Finset.Icc 1 (r - 1),
      IsUnit (TauCeti.qInt ℂ
        (-(((kauffmanRoot r ^ 2 : ℂˣ) : ℂ) + ((kauffmanRoot r ^ (-2 : ℤ) : ℂˣ) : ℂ))) k)) ∧
      TauCeti.qInt ℂ
        (-(((kauffmanRoot r ^ 2 : ℂˣ) : ℂ) + ((kauffmanRoot r ^ (-2 : ℤ) : ℂˣ) : ℂ))) r = 0 :=
  have hres := isUnit_qInt_of_isPrimitiveRoot_sq (kauffmanRoot r) hr
    (isPrimitiveRoot_kauffmanRoot_sq hr)
  ⟨hres.2.2.1, hres.2.2.2⟩

/-- Combined quantum-trace identification and root-of-unity negligible ideal vanishing. -/
theorem jonesWenzl_quantumTrace_chebyshevZero {R : Type*} [CommRing R] (q : Rˣ) {δ : R}
    (hδ : δ = -(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R))) (r : ℕ) (hr : 2 ≤ r) :
    (∀ n : ℕ, (∀ k ∈ Finset.Icc 1 n, IsUnit (TauCeti.qInt R δ k)) →
      markovTrace (q ^ 2) (by rw [hδ, zpow_neg, zpow_ofNat]) (jonesWenzl δ n) =
          TauCeti.qInt R δ (n + 1) ∧
        TauCeti.qInt R δ (n + 1) = (Polynomial.Chebyshev.S R n).eval δ ∧
        (Polynomial.Chebyshev.S R n).eval δ =
          (-1 : R) ^ n *
            TauCeti.qInt R (((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R)) (n + 1)) ∧
      (q ^ (2 * r) = -1 →
        IsUnit (((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R)) →
        TauCeti.qInt R δ r = 0 ∧
        (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval δ = 0 ∧
        ((∀ k ∈ Finset.Icc 1 (r - 1), IsUnit (TauCeti.qInt R δ k)) →
          markovTrace (q ^ 2) (by rw [hδ, zpow_neg, zpow_ofNat]) (jonesWenzl δ (r - 1)) = 0 ∧
          ∀ x : TemperleyLieb R δ (r - 1),
            markovTrace (q ^ 2) (by rw [hδ, zpow_neg, zpow_ofNat]) (jonesWenzl δ (r - 1) * x) = 0 ∧
              markovTrace (q ^ 2) (by rw [hδ, zpow_neg, zpow_ofNat])
                (x * jonesWenzl δ (r - 1)) = 0)) := by
  refine ⟨fun n hn ↦ markovTrace_jonesWenzl_eq_chebyshev_S q hδ hn, fun hq hu ↦ ?_⟩
  subst hδ
  have hz := qInt_eq_zero_of_pow_two_mul_eq_neg_one q (by omega) hq hu
  exact ⟨hz.1, hz.2, fun hunit ↦ markovTrace_jonesWenzl_mul_eq_zero_of_qInt_eq_zero q rfl hunit
    (by rw [show r - 1 + 1 = r by omega]; exact hz.1)⟩

/-- Unconditional complex specialization at `A = kauffmanRoot r` (`2 ≤ r`). -/
theorem jonesWenzl_quantumTrace_chebyshevZero_complex (r : ℕ) (hr : 2 ≤ r) :
    let A : ℂˣ := kauffmanRoot r
    let δ : ℂ := -(((A ^ 2 : ℂˣ) : ℂ) + ((A ^ (-2 : ℤ) : ℂˣ) : ℂ))
    (∀ k ∈ Finset.Icc 1 (r - 1), IsUnit (TauCeti.qInt ℂ δ k)) ∧
      markovTrace (A ^ 2) (by simp only [δ, zpow_neg, zpow_ofNat]) (jonesWenzl δ (r - 1)) = 0 ∧
      (∀ x : TemperleyLieb ℂ δ (r - 1),
        markovTrace (A ^ 2) (by simp only [δ, zpow_neg, zpow_ofNat])
            (jonesWenzl δ (r - 1) * x) = 0 ∧
          markovTrace (A ^ 2) (by simp only [δ, zpow_neg, zpow_ofNat])
            (x * jonesWenzl δ (r - 1)) = 0) := by
  intro A δ
  obtain ⟨hpow, hu0, hunits, _⟩ := isUnit_qInt_of_isPrimitiveRoot_sq A hr
    (isPrimitiveRoot_kauffmanRoot_sq hr)
  exact ⟨hunits, ((jonesWenzl_quantumTrace_chebyshevZero A (rfl : δ = _) r hr).2
    hpow hu0).2.2 hunits⟩

end FieldAndComplexTrace

end QuantumTraceAndNegligible

/-! ### 3. Lickorish--Kirby `Ω_r`, Encircling Lemma, and Handleslide Invariance -/

section LickorishKirby

section OmegaAndVerlindePoly

variable {R : Type*} [CommRing R]

/-- Level-`r` Lickorish--Kirby surgery polynomial `Ω_r = ∑_{k=0}^{r-2} S_k(δ) • S_k(X)`. -/
noncomputable def lickorishOmega (δ : R) (r : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (r - 1),
    (Polynomial.Chebyshev.S R k).eval δ • Polynomial.Chebyshev.S R k

theorem lickorishOmega_def (δ : R) (r : ℕ) :
    lickorishOmega δ r = ∑ k ∈ Finset.range (r - 1),
      (Polynomial.Chebyshev.S R k).eval δ • Polynomial.Chebyshev.S R k := by rfl

@[simp, grind =] theorem lickorishOmega_zero (δ : R) :
    lickorishOmega δ 0 = 0 := by simp [lickorishOmega_def]
@[simp, grind =] theorem lickorishOmega_one (δ : R) :
    lickorishOmega δ 1 = 0 := by simp [lickorishOmega_def]
@[simp, grind =] theorem lickorishOmega_two (δ : R) :
    lickorishOmega δ 2 = 1 := by simp [lickorishOmega_def]

theorem lickorishOmega_eq_kirbyOmega (q : Rˣ) (r : ℕ) :
    lickorishOmega (-(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R))) r =
      QuantumSkein.kirbyOmega R q r := by
  rw [lickorishOmega_def, QuantumSkein.kirbyOmega_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [QuantumSkein.kirbyQuantumDim_def, KnotTheory.coloredJones_unknotPairing]; simp

theorem lickorishOmega_eval_self (δ : R) (r : ℕ) :
    (lickorishOmega δ r).eval δ =
      ∑ k ∈ Finset.range (r - 1), ((Polynomial.Chebyshev.S R k).eval δ) ^ 2 := by
  rw [lickorishOmega_def]; change (Polynomial.evalRingHom δ) _ = _
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [sq]

private theorem eval_chebyshev_S_add_two (δ : R) (k : ℤ) :
    δ * (Polynomial.Chebyshev.S R (k + 1)).eval δ =
      (Polynomial.Chebyshev.S R (k + 2)).eval δ + (Polynomial.Chebyshev.S R k).eval δ := by
  have h := congrArg (Polynomial.eval δ) (Polynomial.Chebyshev.S_add_two R k)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at h
  linear_combination -h

private theorem X_sub_C_mul_lickorishOmega_succ (δ : R) : ∀ N : ℕ,
    (Polynomial.X - Polynomial.C δ) * lickorishOmega δ (N + 1) =
      Polynomial.C ((Polynomial.Chebyshev.S R ((N : ℤ) - 1)).eval δ) *
          Polynomial.Chebyshev.S R (N : ℤ) -
        Polynomial.C ((Polynomial.Chebyshev.S R (N : ℤ)).eval δ) *
          Polynomial.Chebyshev.S R ((N : ℤ) - 1)
  | 0 => by simp [lickorishOmega_def]
  | N + 1 => by
    have hω : lickorishOmega δ (N + 2) = lickorishOmega δ (N + 1) +
        (Polynomial.Chebyshev.S R (N : ℤ)).eval δ • Polynomial.Chebyshev.S R (N : ℤ) := by
      rw [lickorishOmega_def, lickorishOmega_def, show N + 2 - 1 = N + 1 by rfl,
        show N + 1 - 1 = N by rfl, Finset.sum_range_succ]
    rw [show N + 1 + 1 = N + 2 by rfl, hω, mul_add, X_sub_C_mul_lickorishOmega_succ δ N]
    set a := (Polynomial.Chebyshev.S R ((N : ℤ) - 1)).eval δ
    set b := (Polynomial.Chebyshev.S R (N : ℤ)).eval δ
    set c := (Polynomial.Chebyshev.S R ((N : ℤ) + 1)).eval δ
    have hrecS : Polynomial.X * Polynomial.Chebyshev.S R (N : ℤ) =
        Polynomial.Chebyshev.S R ((N : ℤ) + 1) + Polynomial.Chebyshev.S R ((N : ℤ) - 1) := by
      have h := Polynomial.Chebyshev.S_add_two R ((N : ℤ) - 1)
      rw [show (N : ℤ) - 1 + 2 = (N : ℤ) + 1 by ring, sub_add_cancel] at h; linear_combination -h
    have hrecd : δ * b = c + a := by
      have h := eval_chebyshev_S_add_two δ ((N : ℤ) - 1)
      rwa [sub_add_cancel, show (N : ℤ) - 1 + 2 = (N : ℤ) + 1 by ring] at h
    rw [show (((N + 1 : ℕ) : ℤ) - 1) = (N : ℤ) by push_cast; ring,
      show ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 by push_cast; ring, Polynomial.smul_eq_C_mul,
      show (Polynomial.C a * Polynomial.Chebyshev.S R (N : ℤ) -
          Polynomial.C b * Polynomial.Chebyshev.S R ((N : ℤ) - 1)) +
        (Polynomial.X - Polynomial.C δ) * (Polynomial.C b * Polynomial.Chebyshev.S R (N : ℤ)) =
        Polynomial.C a * Polynomial.Chebyshev.S R (N : ℤ) -
          Polynomial.C b * Polynomial.Chebyshev.S R ((N : ℤ) - 1) +
        Polynomial.C b * (Polynomial.X * Polynomial.Chebyshev.S R (N : ℤ)) -
        Polynomial.C (δ * b) * Polynomial.Chebyshev.S R (N : ℤ) by rw [Polynomial.C_mul]; ring,
      hrecS, hrecd, Polynomial.C_add]
    ring

theorem X_sub_C_mul_lickorishOmega (δ : R) {r : ℕ} (hr : 1 ≤ r) :
    (Polynomial.X - Polynomial.C δ) * lickorishOmega δ r =
      Polynomial.C ((Polynomial.Chebyshev.S R ((r : ℤ) - 2)).eval δ) *
          Polynomial.Chebyshev.S R ((r : ℤ) - 1) -
        Polynomial.C ((Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval δ) *
          Polynomial.Chebyshev.S R ((r : ℤ) - 2) := by
  obtain ⟨N, rfl⟩ : ∃ N, r = N + 1 := ⟨r - 1, by omega⟩
  rw [X_sub_C_mul_lickorishOmega_succ, show ((N + 1 : ℕ) : ℤ) - 2 = (N : ℤ) - 1 by push_cast; ring,
    show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by push_cast; ring]

theorem X_sub_C_mul_lickorishOmega_of_chebyshev_zero {δ : R} {r : ℕ} (hr : 2 ≤ r)
    (h0 : (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval δ = 0) :
    (Polynomial.X - Polynomial.C δ) * lickorishOmega δ r =
      Polynomial.C ((Polynomial.Chebyshev.S R ((r : ℤ) - 2)).eval δ) *
        Polynomial.Chebyshev.S R ((r : ℤ) - 1) := by
  rw [X_sub_C_mul_lickorishOmega δ (by omega), h0, Polynomial.C_0, zero_mul, sub_zero]

theorem chebyshev_S_dvd_mul_lickorishOmega_sub {δ : R} {r : ℕ} (hr : 2 ≤ r)
    (h0 : (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval δ = 0) (P : Polynomial R) :
    Polynomial.Chebyshev.S R ((r : ℤ) - 1) ∣
      P * lickorishOmega δ r - Polynomial.C (P.eval δ) * lickorishOmega δ r := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := δ) (p := P)
  refine ⟨Q * Polynomial.C ((Polynomial.Chebyshev.S R ((r : ℤ) - 2)).eval δ), ?_⟩
  rw [← sub_mul, show P - Polynomial.C (P.eval δ) = Q * (Polynomial.X - Polynomial.C δ) by
      rw [hQ, mul_comm],
    mul_assoc, X_sub_C_mul_lickorishOmega_of_chebyshev_zero hr h0]; ring

theorem chebyshev_S_dvd_chebyshev_S_mul_lickorishOmega_sub {δ : R} {r : ℕ} (hr : 2 ≤ r)
    (h0 : (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval δ = 0) (b : ℤ) :
    Polynomial.Chebyshev.S R ((r : ℤ) - 1) ∣
      Polynomial.Chebyshev.S R b * lickorishOmega δ r -
        Polynomial.C ((Polynomial.Chebyshev.S R b).eval δ) * lickorishOmega δ r :=
  chebyshev_S_dvd_mul_lickorishOmega_sub hr h0 (Polynomial.Chebyshev.S R b)

end OmegaAndVerlindePoly

section Encircling

/-- Meridian eigenvalue `δ_m = -(q^{2(m+1)} + q^{-2(m+1)})` on `S_m`. -/
noncomputable def colorLoopDelta (R : Type*) [CommRing R] (q : Rˣ) (m : ℤ) : R :=
  -(((q ^ (2 * (m + 1)) : Rˣ) : R) + ((q ^ (-(2 * (m + 1))) : Rˣ) : R))

variable {R : Type*} [CommRing R]

theorem colorLoopDelta_def (q : Rˣ) (m : ℤ) :
    colorLoopDelta R q m =
      -(((q ^ (2 * (m + 1)) : Rˣ) : R) + ((q ^ (-(2 * (m + 1))) : Rˣ) : R)) := by rfl

@[simp, grind =]
theorem colorLoopDelta_zero (q : Rˣ) :
    colorLoopDelta R q 0 = -(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R)) := by
  rw [colorLoopDelta_def]; simp

theorem colorLoopDelta_sub_zero (q : Rˣ) (m : ℤ) :
    colorLoopDelta R q m - colorLoopDelta R q 0 =
      -((((q ^ (m + 2) : Rˣ) : R) - ((q ^ (-(m + 2)) : Rˣ) : R)) *
        (((q ^ m : Rˣ) : R) - ((q ^ (-m) : Rˣ) : R))) := by
  rw [colorLoopDelta_def, colorLoopDelta_zero]
  have mulZ (a b : ℤ) : ((q ^ a : Rˣ) : R) * ((q ^ b : Rˣ) : R) = ((q ^ (a + b) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add]
  have h1 := mulZ (m + 2) m; have h2 := mulZ (m + 2) (-m)
  have h3 := mulZ (-(m + 2)) m; have h4 := mulZ (-(m + 2)) (-m)
  rw [show m + 2 + m = 2 * (m + 1) by ring] at h1
  rw [show m + 2 + -m = (2 : ℤ) by ring, zpow_ofNat] at h2
  rw [show -(m + 2) + m = (-2 : ℤ) by ring] at h3
  rw [show -(m + 2) + -m = -(2 * (m + 1)) by ring] at h4
  linear_combination h1 - h2 - h3 + h4

@[simp, grind =]
theorem solidTorusAct_chebyshev_S_meridian (q : Rˣ) (m : ℤ) :
    KnotTheory.solidTorusAct R q (Polynomial.Chebyshev.S R m)
        (KnotTheory.TorusSkein.meridian R q) =
      colorLoopDelta R q m • Polynomial.Chebyshev.S R m := by
  have hm := KnotTheory.solidTorusAct_chebyshev_S_curve R q (m + 1) 1 0
  rw [add_sub_cancel_right, add_zero, sub_zero, add_sub_cancel_right,
    ← KnotTheory.TorusSkein.meridian_def] at hm
  rw [hm, colorLoopDelta_def, Units.smul_def, Units.smul_def, ← add_smul]
  congr 1; simp only [zpow_one, Units.val_neg, neg_mul, one_mul, zero_add, neg_zero]
  rw [show -(2 * (m + 1)) = -1 * (2 * (m + 1)) by ring,
    show 2 * (m + 1) = 1 * (2 * (m + 1)) by ring]; ring

private theorem solidTorusAct_smul_right_aux (q : Rˣ) (p : Polynomial R) (c : R)
    (a : KnotTheory.TorusSkein R q) :
    KnotTheory.solidTorusAct R q p (c • a) = c • KnotTheory.solidTorusAct R q p a := by
  rw [KnotTheory.solidTorusAct_def, KnotTheory.solidTorusAct_def, KnotTheory.op_smul_laurent_def,
    KnotTheory.op_smul_laurent_def, map_smul, LinearMap.smul_apply, map_smul]

@[simp, grind =]
theorem solidTorusAct_chebyshev_S_aeval_meridian (q : Rˣ) (m : ℤ) (P : Polynomial R) :
    KnotTheory.solidTorusAct R q (Polynomial.Chebyshev.S R m)
        (Polynomial.aeval (KnotTheory.TorusSkein.meridian R q) P) =
      P.eval (colorLoopDelta R q m) • Polynomial.Chebyshev.S R m := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, ← KnotTheory.op_smul_polynomial_def, MulOpposite.op_add, add_smul,
      Polynomial.eval_add] at hf hg ⊢; rw [hf, hg]
  | monomial n c =>
    have hpow : ∀ k : ℕ, KnotTheory.solidTorusAct R q (Polynomial.Chebyshev.S R m)
        (KnotTheory.TorusSkein.meridian R q ^ k) =
        (colorLoopDelta R q m) ^ k • Polynomial.Chebyshev.S R m := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, KnotTheory.solidTorusAct_mul, ih, ← KnotTheory.op_smul_polynomial_def,
          ← smul_comm (colorLoopDelta R q m ^ k), KnotTheory.op_smul_polynomial_def,
          solidTorusAct_chebyshev_S_meridian, smul_smul, pow_succ, mul_comm]
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, solidTorusAct_smul_right_aux, hpow n,
      smul_smul, Polynomial.eval_monomial, mul_comm]

theorem lickorishOmega_eval_colorLoopDelta_eq_zero (q : Rˣ) {r : ℕ} (hr : 2 ≤ r)
    (hq : q ^ (2 * r) = -1) {m : ℕ}
    (hu0 : IsUnit (((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R)))
    (hum : IsUnit (((q ^ (2 * ((m : ℤ) + 1)) : Rˣ) : R) -
      ((q ^ (-(2 * ((m : ℤ) + 1)) : ℤ) : Rˣ) : R)))
    (hud : IsUnit (colorLoopDelta R q m - colorLoopDelta R q 0)) :
    (lickorishOmega (colorLoopDelta R q 0) r).eval (colorLoopDelta R q m) = 0 := by
  have hs0 : (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval (colorLoopDelta R q 0) = 0 := by
    simpa [colorLoopDelta_zero] using (qInt_eq_zero_of_pow_two_mul_eq_neg_one q (by omega) hq hu0).2
  let um : Rˣ := q ^ (2 * ((m : ℤ) + 1))
  have hinv_um : um⁻¹ = q ^ (-(2 * ((m : ℤ) + 1))) := by dsimp [um]; rw [zpow_neg]
  have hum_pow : um ^ (r : ℤ) = (-1 : Rˣ) ^ ((m : ℤ) + 1) := by
    dsimp [um]; rw [← zpow_mul, show 2 * ((m : ℤ) + 1) * (r : ℤ) =
      ((2 * r : ℕ) : ℤ) * ((m : ℤ) + 1) by push_cast; ring, zpow_mul, zpow_natCast, hq]
  have hum_inv_pow : (um⁻¹) ^ (r : ℤ) = (-1 : Rˣ) ^ ((m : ℤ) + 1) := by
    rw [inv_zpow, hum_pow, ← inv_zpow, show (-1 : Rˣ)⁻¹ = -1 by ext; simp]
  have hsm : (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval (colorLoopDelta R q m) = 0 := by
    have hmul : (((um : Rˣ) : R) - ((um⁻¹ : Rˣ) : R)) *
        TauCeti.qInt R (((um : Rˣ) : R) + ((um⁻¹ : Rˣ) : R)) r = 0 := by
      rw [TauCeti.sub_inv_mul_qInt_add_inv um r,
        show ((um : Rˣ) : R) ^ r = (((-1 : Rˣ) ^ ((m : ℤ) + 1) : Rˣ) : R) by
          rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hum_pow],
        show ((um⁻¹ : Rˣ) : R) ^ r = (((-1 : Rˣ) ^ ((m : ℤ) + 1) : Rˣ) : R) by
          rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hum_inv_pow], sub_self]
    have hneg : TauCeti.qInt R (colorLoopDelta R q m) r = 0 := by
      rw [colorLoopDelta_def, show ((q ^ (2 * ((m : ℤ) + 1)) : Rˣ) : R) +
          ((q ^ (-(2 * ((m : ℤ) + 1)) : ℤ) : Rˣ) : R) = ((um : Rˣ) : R) + ((um⁻¹ : Rˣ) : R) by
          rw [← hinv_um], TauCeti.qInt_neg_left,
        (show IsUnit (((um : Rˣ) : R) - ((um⁻¹ : Rˣ) : R)) by rwa [hinv_um]).mul_right_eq_zero.mp
          hmul, mul_zero]
    rw [← show r - 1 + 1 = r by omega, qInt_add_one_eq_chebyshev_S] at hneg
    simpa [show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega] using hneg
  have hev := congrArg (Polynomial.eval (colorLoopDelta R q m))
    (X_sub_C_mul_lickorishOmega_of_chebyshev_zero (R := R) hr hs0)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, hsm, mul_zero] at hev
  exact hud.mul_right_eq_zero.mp hev

/-- **Lickorish Encircling Lemma** in `KnotTheory.solidTorusAct`. -/
theorem solidTorusAct_chebyshev_S_aeval_meridian_omega (q : Rˣ) {r : ℕ} (hr : 2 ≤ r)
    (hq : q ^ (2 * r) = -1)
    (hu0 : IsUnit (((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R)))
    {m : ℕ}
    (hum : m = 0 ∨ IsUnit (((q ^ (2 * ((m : ℤ) + 1)) : Rˣ) : R) -
      ((q ^ (-(2 * ((m : ℤ) + 1)) : ℤ) : Rˣ) : R)))
    (hud : m = 0 ∨ IsUnit (colorLoopDelta R q m - colorLoopDelta R q 0)) :
    KnotTheory.solidTorusAct R q (Polynomial.Chebyshev.S R m)
        (Polynomial.aeval (KnotTheory.TorusSkein.meridian R q)
          (lickorishOmega (colorLoopDelta R q 0) r)) =
      if m = 0 then QuantumSkein.kirbyTotalDimSq R q r • 1 else 0 := by
  rw [solidTorusAct_chebyshev_S_aeval_meridian]
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.cast_zero, Polynomial.Chebyshev.S_zero,
      lickorishOmega_eval_self, QuantumSkein.kirbyTotalDimSq_def]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [QuantumSkein.kirbyQuantumDim_def, KnotTheory.coloredJones_unknotPairing,
      colorLoopDelta_zero]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0),
      lickorishOmega_eval_colorLoopDelta_eq_zero q hr hq hu0
        (hum.resolve_left hm0) (hud.resolve_left hm0), zero_smul]

theorem isUnit_encircling_of_isPrimitiveRoot_sq {K : Type*} [Field K] (q : Kˣ) {r : ℕ}
    (hr : 2 ≤ r) (hq : IsPrimitiveRoot ((q ^ 2 : Kˣ) : K) (2 * r))
    {m : ℕ} (hm0 : 1 ≤ m) (hmr : m ≤ r - 2) :
    IsUnit (colorLoopDelta K q m - colorLoopDelta K q 0) ∧
      IsUnit (((q ^ (2 * ((m : ℤ) + 1)) : Kˣ) : K) -
        ((q ^ (-(2 * ((m : ℤ) + 1)) : ℤ) : Kˣ) : K)) := by
  have hpow_ne : ∀ j : ℕ, 0 < j → j < 2 * r →
      (((q ^ (j : ℤ) : Kˣ) : K) - ((q ^ (-(j : ℤ)) : Kˣ) : K)) ≠ 0 := fun j hj0 hjr hzero ↦
    hq.pow_ne_one_of_pos_of_lt (by omega) hjr (pow_two_mul_sq_eq_one_of_sub_eq_zero q j hzero)
  refine ⟨Ne.isUnit ?_, Ne.isUnit ?_⟩
  · rw [colorLoopDelta_sub_zero]
    exact neg_ne_zero.mpr (mul_ne_zero
      (by simpa [Nat.cast_add] using hpow_ne (m + 2) (by omega) (by omega))
      (hpow_ne m (by omega) (by omega)))
  · simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      hpow_ne (2 * (m + 1)) (by omega) (by omega)

theorem solidTorusAct_chebyshev_S_aeval_meridian_omega_complex {r : ℕ} (hr : 2 ≤ r)
    {m : ℕ} (hmr : m ≤ r - 2) :
    (1 ≤ m → IsUnit (colorLoopDelta ℂ (kauffmanRoot r) m -
        colorLoopDelta ℂ (kauffmanRoot r) 0)) ∧
      KnotTheory.solidTorusAct ℂ (kauffmanRoot r) (Polynomial.Chebyshev.S ℂ m)
          (Polynomial.aeval (KnotTheory.TorusSkein.meridian ℂ (kauffmanRoot r))
            (lickorishOmega (colorLoopDelta ℂ (kauffmanRoot r) 0) r)) =
        if m = 0 then QuantumSkein.kirbyTotalDimSq ℂ (kauffmanRoot r) r • 1 else 0 := by
  have hprim := isPrimitiveRoot_kauffmanRoot_sq hr
  obtain ⟨hpow, hu0, _, _⟩ := isUnit_qInt_of_isPrimitiveRoot_sq (kauffmanRoot r) hr hprim
  refine ⟨fun hm1 ↦ (isUnit_encircling_of_isPrimitiveRoot_sq (kauffmanRoot r) hr hprim hm1 hmr).1,
    ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · exact solidTorusAct_chebyshev_S_aeval_meridian_omega (kauffmanRoot r) hr hpow hu0
      (Or.inl rfl) (Or.inl rfl)
  · obtain ⟨hud, hum⟩ := isUnit_encircling_of_isPrimitiveRoot_sq
      (kauffmanRoot r) hr hprim (by omega) hmr
    exact solidTorusAct_chebyshev_S_aeval_meridian_omega (kauffmanRoot r) hr hpow hu0
      (Or.inr hum) (Or.inr hud)

end Encircling

section VerlindeAndHandleslide

variable {R : Type*} [CommRing R]

/-- Verlinde mirror-antisymmetric generator `S_{r - 1 + t} + S_{r - 1 - t}` in `R[X]`. -/
noncomputable def verlindeMirror (r : ℕ) (t : ℤ) : Polynomial R :=
  Polynomial.Chebyshev.S R ((r : ℤ) - 1 + t) + Polynomial.Chebyshev.S R ((r : ℤ) - 1 - t)

theorem verlindeMirror_def (r : ℕ) (t : ℤ) :
    verlindeMirror (R := R) r t =
      Polynomial.Chebyshev.S R ((r : ℤ) - 1 + t) +
        Polynomial.Chebyshev.S R ((r : ℤ) - 1 - t) := by rfl

@[simp, grind =]
theorem verlindeMirror_neg (r : ℕ) (t : ℤ) :
    verlindeMirror (R := R) r (-t) = verlindeMirror r t := by
  simp only [verlindeMirror_def, sub_neg_eq_add]
  rw [add_comm, show (r : ℤ) - 1 + -t = (r : ℤ) - 1 - t by ring]

@[simp, grind =] theorem verlindeMirror_zero (r : ℕ) :
    verlindeMirror (R := R) r 0 = (2 : R) • Polynomial.Chebyshev.S R ((r : ℤ) - 1) := by
  simp [verlindeMirror_def, two_smul]

/-- The Verlinde mirror-antisymmetric submodule in `R[X]`. -/
noncomputable def verlindeIdeal (r : ℕ) : Submodule R (Polynomial R) :=
  Submodule.span R ({Polynomial.Chebyshev.S R ((r : ℤ) - 1)} ∪ Set.range (verlindeMirror r))

theorem verlindeIdeal_def (r : ℕ) : verlindeIdeal (R := R) r =
    Submodule.span R ({Polynomial.Chebyshev.S R ((r : ℤ) - 1)} ∪ Set.range (verlindeMirror r)) := by
  rfl

private theorem X_mul_chebyshev_S (k : ℤ) :
    Polynomial.X * Polynomial.Chebyshev.S R k =
      Polynomial.Chebyshev.S R (k + 1) + Polynomial.Chebyshev.S R (k - 1) := by
  have h := Polynomial.Chebyshev.S_add_two R (k - 1)
  rw [show k - 1 + 2 = k + 1 by ring, sub_add_cancel] at h; linear_combination -h

theorem mul_mem_verlindeIdeal (r : ℕ) (P : Polynomial R) {v : Polynomial R}
    (hv : v ∈ verlindeIdeal (R := R) r) : P * v ∈ verlindeIdeal (R := R) r := by
  have hX : ∀ w ∈ verlindeIdeal (R := R) r, Polynomial.X * w ∈ verlindeIdeal (R := R) r := by
    intro w hw
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact zero_mem _)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
      (fun c a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hw
    rintro u (rfl | ⟨t, rfl⟩)
    · rw [X_mul_chebyshev_S]; exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)
    · rw [verlindeMirror_def, mul_add, X_mul_chebyshev_S, X_mul_chebyshev_S,
        show Polynomial.Chebyshev.S R ((r : ℤ) - 1 + t + 1) +
            Polynomial.Chebyshev.S R ((r : ℤ) - 1 + t - 1) +
            (Polynomial.Chebyshev.S R ((r : ℤ) - 1 - t + 1) +
            Polynomial.Chebyshev.S R ((r : ℤ) - 1 - t - 1)) =
          verlindeMirror (R := R) r (t + 1) + verlindeMirror (R := R) r (t - 1) by
          simp only [verlindeMirror_def, sub_eq_add_neg]; ring_nf]
      exact add_mem (Submodule.subset_span (Or.inr ⟨t + 1, rfl⟩))
        (Submodule.subset_span (Or.inr ⟨t - 1, rfl⟩))
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [add_mul]; exact add_mem hf hg
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, smul_mul_assoc]
    refine Submodule.smul_mem _ c ?_; induction n with
    | zero => simpa using hv
    | succ n ih => rw [pow_succ', mul_assoc]; exact hX _ ih

theorem chebyshev_S_mul_lickorishOmega_sub_mem_verlindeIdeal {δ : R} {r : ℕ} (hr : 2 ≤ r)
    (h0 : (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval δ = 0) (b : ℤ) :
    Polynomial.Chebyshev.S R b * lickorishOmega δ r -
        Polynomial.C ((Polynomial.Chebyshev.S R b).eval δ) * lickorishOmega δ r ∈
      verlindeIdeal (R := R) r := by
  obtain ⟨Q, hQ⟩ := chebyshev_S_dvd_chebyshev_S_mul_lickorishOmega_sub hr h0 b
  rw [hQ, mul_comm]; exact mul_mem_verlindeIdeal r Q (Submodule.subset_span (Or.inl rfl))

theorem framingTwist_verlindeMirror (q : Rˣ) {r : ℕ} (hq : q ^ (2 * r) = -1) (f t : ℤ) :
    KnotTheory.framingTwist R q f (verlindeMirror (R := R) r t) =
      ((-q) ^ (f * (((r : ℤ) + t) ^ 2 - 1)) : Rˣ) • verlindeMirror (R := R) r t := by
  rw [verlindeMirror_def, map_add, show (r : ℤ) - 1 + t = ((r : ℤ) + t) - 1 by ring,
    show (r : ℤ) - 1 - t = ((r : ℤ) - t) - 1 by ring,
    KnotTheory.framingTwist_chebyshev_S, KnotTheory.framingTwist_chebyshev_S]
  have hpow2r : ((-q) ^ (2 * (r : ℤ)) : Rˣ) = -1 := by
    rw [show (-q : Rˣ) = (-1 : Rˣ) * q by ext; simp, mul_zpow, neg_one_zpow_two_mul,
      one_mul, show (2 * (r : ℤ)) = ((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hq]
  have hkill : ((-q) ^ ((2 * (r : ℤ)) * (2 * f * t)) : Rˣ) = 1 := by
    rw [zpow_mul, hpow2r, show 2 * f * t = 2 * (f * t) by ring, neg_one_zpow_two_mul]
  rw [show ((-q) ^ (f * (((r : ℤ) - t) ^ 2 - 1)) : Rˣ) =
      ((-q) ^ (f * (((r : ℤ) + t) ^ 2 - 1)) : Rˣ) by
    rw [show f * (((r : ℤ) + t) ^ 2 - 1) =
        f * (((r : ℤ) - t) ^ 2 - 1) + (2 * (r : ℤ)) * (2 * f * t) by ring,
      zpow_add, hkill, mul_one], ← smul_add,
    show ((r : ℤ) + t) - 1 = (r : ℤ) - 1 + t by ring,
    show ((r : ℤ) - t) - 1 = (r : ℤ) - 1 - t by ring, ← verlindeMirror_def]

theorem framingTwist_mem_verlindeIdeal (q : Rˣ) {r : ℕ} (hq : q ^ (2 * r) = -1) (f : ℤ)
    {v : Polynomial R} (hv : v ∈ verlindeIdeal (R := R) r) :
    KnotTheory.framingTwist R q f v ∈ verlindeIdeal (R := R) r := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hv
  rintro u (rfl | ⟨t, rfl⟩)
  · rw [KnotTheory.framingTwist_chebyshev_S, Units.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
  · rw [framingTwist_verlindeMirror q hq f t, Units.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨t, rfl⟩))

end VerlindeAndHandleslide

section HandleSlideEval

/-- `f`-framed unknot surgery evaluation. -/
noncomputable def unknotSurgeryEval (R : Type*) [CommRing R] (q : Rˣ) (f : ℤ)
    (p : Polynomial R) : R :=
  (KnotTheory.unknotPairing R q).pair (KnotTheory.unknotPairing R q).emptyLink
    (KnotTheory.framingTwist R q f p)

/-- `f`-framed Hopf pairing between a surgery component `p : R[X]` and a `k`-colored meridian. -/
noncomputable def hopfStrandBracket (R : Type*) [CommRing R] (q : Rˣ) (k : ℕ) (f : ℤ)
    (p : Polynomial R) : R :=
  (KnotTheory.solidTorusAct R q (KnotTheory.framingTwist R q f p)
      (Polynomial.aeval (KnotTheory.TorusSkein.meridian R q) (Polynomial.Chebyshev.S R k))).eval
    (colorLoopDelta R q 0)

section

variable {R : Type*} [CommRing R]

theorem unknotSurgeryEval_def (q : Rˣ) (f : ℤ) (p : Polynomial R) :
    unknotSurgeryEval R q f p =
      (KnotTheory.unknotPairing R q).pair (KnotTheory.unknotPairing R q).emptyLink
        (KnotTheory.framingTwist R q f p) := by rfl

theorem unknotSurgeryEval_eq_eval (q : Rˣ) (f : ℤ) (p : Polynomial R) :
    unknotSurgeryEval R q f p = (KnotTheory.framingTwist R q f p).eval (colorLoopDelta R q 0) := by
  rw [unknotSurgeryEval_def, KnotTheory.unknotPairing_emptyLink, KnotTheory.unknotPairing_pair,
    KnotTheory.unknotPairMap_apply, KnotTheory.laurentRetract_deltaY, map_one, one_mul,
    colorLoopDelta_zero, Polynomial.aeval_def, Polynomial.eval_eq_sum_range,
    Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

theorem unknotSurgeryEval_kirbyOmega_eq (q : Rˣ) (r : ℕ) (f : ℤ) :
    unknotSurgeryEval R q f (QuantumSkein.kirbyOmega R q r) =
      QuantumSkein.kirbySurgeryBracket R q r (KnotTheory.unknotPairing R q) f := by
  rw [unknotSurgeryEval_def, QuantumSkein.kirbySurgeryBracket_def]

theorem hopfStrandBracket_def (q : Rˣ) (k : ℕ) (f : ℤ) (p : Polynomial R) :
    hopfStrandBracket R q k f p =
      (KnotTheory.solidTorusAct R q (KnotTheory.framingTwist R q f p)
          (Polynomial.aeval (KnotTheory.TorusSkein.meridian R q)
            (Polynomial.Chebyshev.S R k))).eval
        (colorLoopDelta R q 0) := by rfl

@[simp, grind =]
theorem hopfStrandBracket_zero_eq_unknotSurgeryEval (q : Rˣ) (f : ℤ) (p : Polynomial R) :
    hopfStrandBracket R q 0 f p = unknotSurgeryEval R q f p := by
  rw [hopfStrandBracket_def, Nat.cast_zero, Polynomial.Chebyshev.S_zero, map_one,
    KnotTheory.solidTorusAct_one, unknotSurgeryEval_eq_eval]

theorem hopfStrandBracket_chebyshev_S (q : Rˣ) (k : ℕ) (f n : ℤ) :
    hopfStrandBracket R q k f (Polynomial.Chebyshev.S R (n - 1)) =
      (((-q) ^ (f * (n ^ 2 - 1)) : Rˣ) : R) *
        (Polynomial.Chebyshev.S R k).eval (colorLoopDelta R q (n - 1)) *
        (Polynomial.Chebyshev.S R (n - 1)).eval (colorLoopDelta R q 0) := by
  rw [hopfStrandBracket_def, KnotTheory.framingTwist_chebyshev_S, Units.smul_def,
    ← KnotTheory.op_smul_polynomial_def, ← smul_comm (((-q) ^ (f * (n ^ 2 - 1)) : Rˣ) : R),
    KnotTheory.op_smul_polynomial_def, solidTorusAct_chebyshev_S_aeval_meridian, smul_smul,
    Polynomial.eval_smul, smul_eq_mul, mul_assoc]

private theorem hopfStrandBracket_add (q : Rˣ) (k : ℕ) (f : ℤ) (p₁ p₂ : Polynomial R) :
    hopfStrandBracket R q k f (p₁ + p₂) =
      hopfStrandBracket R q k f p₁ + hopfStrandBracket R q k f p₂ := by
  simp only [hopfStrandBracket_def, map_add, ← KnotTheory.op_smul_polynomial_def, smul_add,
    Polynomial.eval_add]

private theorem hopfStrandBracket_smul (q : Rˣ) (k : ℕ) (f : ℤ) (c : R) (p : Polynomial R) :
    hopfStrandBracket R q k f (c • p) = c * hopfStrandBracket R q k f p := by
  rw [hopfStrandBracket_def, map_smul, ← KnotTheory.op_smul_polynomial_def, ← smul_comm c,
    Polynomial.eval_smul, smul_eq_mul, KnotTheory.op_smul_polynomial_def, hopfStrandBracket_def]

private theorem hopfStrandBracket_zero (q : Rˣ) (k : ℕ) (f : ℤ) :
    hopfStrandBracket R q k f 0 = 0 := by
      simp [hopfStrandBracket_def, ← KnotTheory.op_smul_polynomial_def]

private theorem chebyshev_S_eval_neg (x : R) : ∀ j : ℤ,
    (Polynomial.Chebyshev.S R j).eval (-x) =
      (((-1 : Rˣ) ^ j : Rˣ) : R) * (Polynomial.Chebyshev.S R j).eval x := fun j ↦ by
  induction j using Polynomial.Chebyshev.induct with
  | zero | one => simp
  | add_two n ih1 ih0 =>
    rw [Polynomial.Chebyshev.S_add_two, eval_sub, eval_mul, eval_X, eval_sub, eval_mul, eval_X,
      ih1, ih0, show (((-1 : Rˣ) ^ ((n : ℤ) + 2) : Rˣ) : R) = (((-1 : Rˣ) ^ (n : ℤ) : Rˣ) : R) by
        rw [zpow_add, show ((-1 : Rˣ) ^ (2 : ℤ) : Rˣ) = 1 by ext; simp, mul_one],
      show (((-1 : Rˣ) ^ ((n : ℤ) + 1) : Rˣ) : R) = -(((-1 : Rˣ) ^ (n : ℤ) : Rˣ) : R) by
        rw [zpow_add, zpow_one]; simp]; ring
  | neg_add_one n ih0 ih1 =>
    rw [Polynomial.Chebyshev.S_sub_one, eval_sub, eval_mul, eval_X, eval_sub, eval_mul, eval_X,
      ih0, ih1, show (((-1 : Rˣ) ^ (-(n : ℤ) - 1) : Rˣ) : R) = -(((-1 : Rˣ) ^ (-(n : ℤ)) : Rˣ) : R)
        by rw [sub_eq_add_neg, zpow_add, zpow_neg_one]; simp,
      show (((-1 : Rˣ) ^ (-(n : ℤ) + 1) : Rˣ) : R) = -(((-1 : Rˣ) ^ (-(n : ℤ)) : Rˣ) : R) by
        rw [zpow_add, zpow_one]; simp]; ring

private theorem chebyshev_C_eval_add_inv (u : Rˣ) : ∀ n : ℕ,
    (Polynomial.Chebyshev.C R (n : ℤ)).eval ((u : R) + ((u⁻¹ : Rˣ) : R)) =
      (u : R) ^ n + ((u⁻¹ : Rˣ) : R) ^ n
  | 0 => by simp [Polynomial.Chebyshev.C_zero]; ring
  | 1 => by simp [Polynomial.Chebyshev.C_one]
  | n + 2 => by
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Polynomial.Chebyshev.C_add_two,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      chebyshev_C_eval_add_inv u (n + 1), chebyshev_C_eval_add_inv u n]
    have huv : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by simp
    linear_combination ((u⁻¹ : Rˣ) : R) ^ n * huv + (u : R) ^ n * huv

private theorem hopf_product_chebyshev_S_nat (q : Rˣ) (k m : ℕ) :
    (Polynomial.Chebyshev.S R k).eval (colorLoopDelta R q ((m : ℤ) - 1)) *
        (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval (colorLoopDelta R q 0) =
      (((-1 : Rˣ) ^ (((m : ℤ) - 1) * k) : Rˣ) : R) *
        (Polynomial.Chebyshev.S R ((m : ℤ) * ((k : ℤ) + 1) - 1)).eval (colorLoopDelta R q 0) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring]
    let u : Rˣ := q ^ 2
    have huinv : u⁻¹ = q ^ (-2 : ℤ) := by dsimp [u]; rw [zpow_neg, zpow_ofNat]
    let d : R := (u : R) + ((u⁻¹ : Rˣ) : R)
    have hδ0 : colorLoopDelta R q 0 = -d := by rw [colorLoopDelta_zero, ← huinv]
    have hδm : colorLoopDelta R q (m : ℤ) =
        -((Polynomial.Chebyshev.C R ((m : ℤ) + 1)).eval d) := by
      rw [← show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring,
        chebyshev_C_eval_add_inv u (m + 1), colorLoopDelta_def]; congr 1
      rw [show (u : R) ^ (m + 1) = ((q ^ (2 * ((m : ℤ) + 1)) : Rˣ) : R) by
          rw [← Units.val_pow_eq_pow_val]; congr 1; dsimp [u]
          rw [← pow_mul, ← zpow_natCast]; congr 1,
        show ((u⁻¹ : Rˣ) : R) ^ (m + 1) = ((q ^ (-(2 * ((m : ℤ) + 1))) : Rˣ) : R) by
          rw [← Units.val_pow_eq_pow_val]; congr 1
          rw [huinv, ← zpow_natCast, ← zpow_mul]; congr 1]
    have hmul := TauCeti.qInt_mul d (m + 1) (k + 1)
    have hR : TauCeti.qInt R d ((m + 1) * (k + 1)) =
        (Polynomial.Chebyshev.S R (((m : ℤ) + 1) * ((k : ℤ) + 1) - 1)).eval d := by
      have hpos : 1 ≤ (m + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
      rw [← show ((m + 1) * (k + 1) - 1) + 1 = (m + 1) * (k + 1) by omega,
        qInt_add_one_eq_chebyshev_S, Int.ofNat_sub hpos]; push_cast; rfl
    rw [qInt_add_one_eq_chebyshev_S, show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring,
      qInt_add_one_eq_chebyshev_S, hR] at hmul
    rw [hδm, hδ0, chebyshev_S_eval_neg _ k, chebyshev_S_eval_neg _ (m : ℤ),
      chebyshev_S_eval_neg _ (((m : ℤ) + 1) * ((k : ℤ) + 1) - 1)]
    have hcalc : (((-1 : Rˣ) ^ (k : ℤ) : Rˣ) : R) * (((-1 : Rˣ) ^ (m : ℤ) : Rˣ) : R) =
        (((-1 : Rˣ) ^ ((m : ℤ) * (k : ℤ)) : Rˣ) : R) *
          (((-1 : Rˣ) ^ (((m : ℤ) + 1) * ((k : ℤ) + 1) - 1) : Rˣ) : R) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]; congr 1
      rw [show (k : ℤ) + (m : ℤ) = ((m : ℤ) * (k : ℤ) + (((m : ℤ) + 1) * ((k : ℤ) + 1) - 1)) +
          2 * (-(m : ℤ) * (k : ℤ)) by ring, zpow_add, neg_one_zpow_two_mul, mul_one]
    rw [show (((-1 : Rˣ) ^ (k : ℤ) : Rˣ) : R) *
          (Polynomial.Chebyshev.S R k).eval ((Polynomial.Chebyshev.C R ((m : ℤ) + 1)).eval d) *
          ((((-1 : Rˣ) ^ (m : ℤ) : Rˣ) : R) * (Polynomial.Chebyshev.S R (m : ℤ)).eval d) =
        (((-1 : Rˣ) ^ (k : ℤ) : Rˣ) : R) * (((-1 : Rˣ) ^ (m : ℤ) : Rˣ) : R) *
          ((Polynomial.Chebyshev.S R (m : ℤ)).eval d *
            (Polynomial.Chebyshev.S R k).eval ((Polynomial.Chebyshev.C R ((m : ℤ) + 1)).eval d))
        by ring, hcalc, ← hmul]; ring

private theorem hopf_product_chebyshev_S (q : Rˣ) (k : ℕ) (n : ℤ) :
    (Polynomial.Chebyshev.S R k).eval (colorLoopDelta R q (n - 1)) *
        (Polynomial.Chebyshev.S R (n - 1)).eval (colorLoopDelta R q 0) =
      (((-1 : Rˣ) ^ ((n - 1) * k) : Rˣ) : R) *
        (Polynomial.Chebyshev.S R (n * ((k : ℤ) + 1) - 1)).eval (colorLoopDelta R q 0) := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn; exact hopf_product_chebyshev_S_nat q k n
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
    rw [show colorLoopDelta R q (-(m : ℤ) - 1) = colorLoopDelta R q ((m : ℤ) - 1) by
        rw [colorLoopDelta_def, colorLoopDelta_def,
          show 2 * (-(m : ℤ) - 1 + 1) = -(2 * (((m : ℤ) - 1) + 1)) by ring, neg_neg, add_comm],
      Polynomial.Chebyshev.S_neg_sub_one, Polynomial.eval_neg,
      show -(m : ℤ) * ((k : ℤ) + 1) - 1 = -((m : ℤ) * ((k : ℤ) + 1)) - 1 by ring,
      Polynomial.Chebyshev.S_neg_sub_one, Polynomial.eval_neg,
      show (((-1 : Rˣ) ^ ((-(m : ℤ) - 1) * (k : ℤ)) : Rˣ) : R) =
        (((-1 : Rˣ) ^ (((m : ℤ) - 1) * (k : ℤ)) : Rˣ) : R) by
        rw [show (-(m : ℤ) - 1) * (k : ℤ) = (((m : ℤ) - 1) * (k : ℤ)) + 2 * (-(m : ℤ) * (k : ℤ))
          by ring, zpow_add, neg_one_zpow_two_mul, mul_one],
      mul_neg, mul_neg, hopf_product_chebyshev_S_nat q k m]

private theorem chebyshev_S_mirror_eval_eq_zero {δ : R} {R' : ℕ}
    (hzero : (Polynomial.Chebyshev.S R ((R' : ℤ) - 1)).eval δ = 0) (T' : ℤ) :
    (Polynomial.Chebyshev.S R ((R' : ℤ) - 1 + T')).eval δ +
      (Polynomial.Chebyshev.S R ((R' : ℤ) - 1 - T')).eval δ = 0 := by
  have hnat : ∀ t : ℕ,
      (Polynomial.Chebyshev.S R ((R' : ℤ) - 1 + (t : ℤ))).eval δ +
        (Polynomial.Chebyshev.S R ((R' : ℤ) - 1 - (t : ℤ))).eval δ = 0 ∧
      (Polynomial.Chebyshev.S R ((R' : ℤ) - 1 + ((t : ℤ) + 1))).eval δ +
        (Polynomial.Chebyshev.S R ((R' : ℤ) - 1 - ((t : ℤ) + 1))).eval δ = 0 := fun t ↦ by
    induction t with
    | zero =>
      refine ⟨by simp [hzero], ?_⟩
      have h := eval_chebyshev_S_add_two δ ((R' : ℤ) - 2)
      rw [show (R' : ℤ) - 2 + 1 = (R' : ℤ) - 1 by ring, hzero, mul_zero,
        show (R' : ℤ) - 2 + 2 = (R' : ℤ) - 1 + ((0 : ℤ) + 1) by ring,
        show (R' : ℤ) - 2 = (R' : ℤ) - 1 - ((0 : ℤ) + 1) by ring] at h; exact h.symm
    | succ t ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := eval_chebyshev_S_add_two δ ((R' : ℤ) - 1 + (t : ℤ))
      have h2 := eval_chebyshev_S_add_two δ ((R' : ℤ) - 1 - ((t : ℤ) + 2))
      rw [show (R' : ℤ) - 1 + (t : ℤ) + 1 = (R' : ℤ) - 1 + ((t : ℤ) + 1) by ring,
        show (R' : ℤ) - 1 + (t : ℤ) + 2 = (R' : ℤ) - 1 + (((t + 1 : ℕ) : ℤ) + 1) by
          push_cast; ring] at h1
      rw [show (R' : ℤ) - 1 - ((t : ℤ) + 2) + 1 = (R' : ℤ) - 1 - ((t : ℤ) + 1) by ring,
        show (R' : ℤ) - 1 - ((t : ℤ) + 2) + 2 = (R' : ℤ) - 1 - (t : ℤ) by ring,
        show (R' : ℤ) - 1 - ((t : ℤ) + 2) = (R' : ℤ) - 1 - (((t + 1 : ℕ) : ℤ) + 1) by
          push_cast; ring] at h2
      linear_combination -(h1 + h2) + δ * ih.2 - ih.1
  rcases le_or_gt 0 T' with hT | hT
  · lift T' to ℕ using hT; exact (hnat T').1
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, T' = -(t : ℤ) := ⟨T'.natAbs, by omega⟩
    rw [← sub_eq_add_neg, sub_neg_eq_add, add_comm]; exact (hnat t).1

theorem hopfStrandBracket_verlindeMirror_eq_zero (q : Rˣ) {r : ℕ}
    (h0 : (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval (colorLoopDelta R q 0) = 0)
    (k : ℕ) (t : ℤ) :
    hopfStrandBracket R q k 0 (verlindeMirror (R := R) r t) = 0 := by
  rw [verlindeMirror_def, hopfStrandBracket_add, show (r : ℤ) - 1 + t = ((r : ℤ) + t) - 1 by ring,
    show (r : ℤ) - 1 - t = ((r : ℤ) - t) - 1 by ring,
    hopfStrandBracket_chebyshev_S, hopfStrandBracket_chebyshev_S]
  simp only [zero_mul, zpow_zero, Units.val_one, one_mul]
  rw [hopf_product_chebyshev_S, hopf_product_chebyshev_S,
    show (((-1 : Rˣ) ^ (((r : ℤ) - t - 1) * (k : ℤ)) : Rˣ) : R) =
      (((-1 : Rˣ) ^ (((r : ℤ) + t - 1) * (k : ℤ)) : Rˣ) : R) by
      rw [show ((r : ℤ) + t - 1) * (k : ℤ) = ((r : ℤ) - t - 1) * (k : ℤ) + 2 * (t * (k : ℤ)) by
        ring, zpow_add, neg_one_zpow_two_mul, mul_one], ← mul_add]
  obtain ⟨Q, hQ⟩ := Polynomial.Chebyshev.S_sub_one_dvd_S_sub_one (R := R)
    (show (r : ℤ) ∣ ((r * (k + 1) : ℕ) : ℤ) by push_cast; exact dvd_mul_right _ _)
  have hzeroR' : (Polynomial.Chebyshev.S R (((r * (k + 1) : ℕ) : ℤ) - 1)).eval
      (colorLoopDelta R q 0) = 0 := by
    have hev := congrArg (Polynomial.eval (colorLoopDelta R q 0)) hQ
    rwa [Polynomial.eval_mul, h0, zero_mul] at hev
  have hmir := chebyshev_S_mirror_eval_eq_zero (R := R) (R' := r * (k + 1))
    hzeroR' (t * ((k : ℤ) + 1))
  rw [show ((r * (k + 1) : ℕ) : ℤ) - 1 + t * ((k : ℤ) + 1) = ((r : ℤ) + t) * ((k : ℤ) + 1) - 1 by
      push_cast; ring,
    show ((r * (k + 1) : ℕ) : ℤ) - 1 - t * ((k : ℤ) + 1) = ((r : ℤ) - t) * ((k : ℤ) + 1) - 1 by
      push_cast; ring] at hmir
  rw [hmir, mul_zero]

theorem hopfStrandBracket_mem_verlindeIdeal_eq_zero (q : Rˣ) {r : ℕ}
    (hq : q ^ (2 * r) = -1)
    (h0 : (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval (colorLoopDelta R q 0) = 0)
    (k : ℕ) (f : ℤ) {v : Polynomial R} (hv : v ∈ verlindeIdeal (R := R) r) :
    hopfStrandBracket R q k f v = 0 := by
  have hc := DFunLike.congr_fun (KnotTheory.framingTwist_comp R q 0 f) v
  rw [zero_add, LinearMap.comp_apply] at hc
  rw [hopfStrandBracket_def, ← hc, ← hopfStrandBracket_def]
  refine Submodule.span_induction ?_ (hopfStrandBracket_zero q k 0)
    (fun a b _ _ ha hb ↦ by rw [hopfStrandBracket_add, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [hopfStrandBracket_smul, ha, mul_zero])
    (framingTwist_mem_verlindeIdeal q hq f hv)
  rintro u (rfl | ⟨t, rfl⟩)
  · rw [hopfStrandBracket_chebyshev_S, h0, mul_zero]
  · exact hopfStrandBracket_verlindeMirror_eq_zero q h0 k t

theorem hopfStrandBracket_handleSlide (q : Rˣ) {r : ℕ} (hr : 2 ≤ r) (hq : q ^ (2 * r) = -1)
    (hu0 : IsUnit (((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R)))
    (k : ℕ) (f : ℤ) (b : ℕ) :
    hopfStrandBracket R q k f (Polynomial.Chebyshev.S R b *
        lickorishOmega (colorLoopDelta R q 0) r) =
      (Polynomial.Chebyshev.S R b).eval (colorLoopDelta R q 0) *
        hopfStrandBracket R q k f (lickorishOmega (colorLoopDelta R q 0) r) := by
  have h0 : (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval (colorLoopDelta R q 0) = 0 := by
    simpa [colorLoopDelta_zero] using
      (qInt_eq_zero_of_pow_two_mul_eq_neg_one q (by omega) hq hu0).2
  have hkill := hopfStrandBracket_mem_verlindeIdeal_eq_zero q hq h0 k f
    (chebyshev_S_mul_lickorishOmega_sub_mem_verlindeIdeal hr h0 b)
  rw [sub_eq_add_neg, hopfStrandBracket_add, ← Polynomial.smul_eq_C_mul, ← neg_smul,
    hopfStrandBracket_smul] at hkill
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg, neg_mul] using hkill)

theorem unknotSurgeryEval_handleSlide (q : Rˣ) {r : ℕ} (hr : 2 ≤ r) (hq : q ^ (2 * r) = -1)
    (hu0 : IsUnit (((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R))) (f : ℤ) (b : ℕ) :
    unknotSurgeryEval R q f (Polynomial.Chebyshev.S R b *
        lickorishOmega (colorLoopDelta R q 0) r) =
      (Polynomial.Chebyshev.S R b).eval (colorLoopDelta R q 0) *
        unknotSurgeryEval R q f (lickorishOmega (colorLoopDelta R q 0) r) := by
  simpa only [hopfStrandBracket_zero_eq_unknotSurgeryEval] using
    hopfStrandBracket_handleSlide q hr hq hu0 0 f b

theorem hopfStrandBracket_handleSlide_normalized (q : Rˣ) {r : ℕ} (hr : 2 ≤ r)
    (hq : q ^ (2 * r) = -1)
    (hu0 : IsUnit (((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R)))
    (k : ℕ) (f : ℤ) {b : ℕ}
    (hb : IsUnit ((Polynomial.Chebyshev.S R b).eval (colorLoopDelta R q 0))) :
    Ring.inverse ((Polynomial.Chebyshev.S R b).eval (colorLoopDelta R q 0)) *
        hopfStrandBracket R q k f (Polynomial.Chebyshev.S R b *
          lickorishOmega (colorLoopDelta R q 0) r) =
      hopfStrandBracket R q k f (lickorishOmega (colorLoopDelta R q 0) r) := by
  rw [hopfStrandBracket_handleSlide q hr hq hu0 k f b, ← mul_assoc,
    Ring.inverse_mul_cancel _ hb, one_mul]

/-- Complete **Lickorish--Kirby `Ω_r`, Encircling, and Handleslide Invariance** theorem. -/
theorem lickorishKirbyOmega_handleSlide_invariance (q : Rˣ) {r : ℕ} (hr : 2 ≤ r)
    (hq : q ^ (2 * r) = -1)
    (hu0 : IsUnit (((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R))) :
    let δ : R := colorLoopDelta R q 0
    let Ω : Polynomial R := lickorishOmega δ r
    Ω = QuantumSkein.kirbyOmega R q r ∧
      (Polynomial.X - Polynomial.C δ) * Ω =
        Polynomial.C ((Polynomial.Chebyshev.S R ((r : ℤ) - 2)).eval δ) *
          Polynomial.Chebyshev.S R ((r : ℤ) - 1) ∧
      (∀ b : ℕ, Polynomial.Chebyshev.S R ((r : ℤ) - 1) ∣
        Polynomial.Chebyshev.S R b * Ω - Polynomial.C ((Polynomial.Chebyshev.S R b).eval δ) * Ω) ∧
      (∀ m : ℕ,
        (m = 0 ∨ IsUnit (((q ^ (2 * ((m : ℤ) + 1)) : Rˣ) : R) -
          ((q ^ (-(2 * ((m : ℤ) + 1)) : ℤ) : Rˣ) : R))) →
        (m = 0 ∨ IsUnit (colorLoopDelta R q m - δ)) →
        KnotTheory.solidTorusAct R q (Polynomial.Chebyshev.S R m)
            (Polynomial.aeval (KnotTheory.TorusSkein.meridian R q) Ω) =
          if m = 0 then QuantumSkein.kirbyTotalDimSq R q r • 1 else 0) ∧
      (∀ f t : ℤ, KnotTheory.framingTwist R q f (verlindeMirror (R := R) r t) =
        ((-q) ^ (f * (((r : ℤ) + t) ^ 2 - 1)) : Rˣ) • verlindeMirror (R := R) r t) ∧
      (∀ (f : ℤ) (b : ℕ), unknotSurgeryEval R q f (Polynomial.Chebyshev.S R b * Ω) =
        (Polynomial.Chebyshev.S R b).eval δ * unknotSurgeryEval R q f Ω) ∧
      (∀ (k : ℕ) (f : ℤ) (b : ℕ), hopfStrandBracket R q k f (Polynomial.Chebyshev.S R b * Ω) =
        (Polynomial.Chebyshev.S R b).eval δ * hopfStrandBracket R q k f Ω) := by
  intro δ Ω
  have h0 : (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval δ = 0 := by
    simpa [δ, colorLoopDelta_zero] using
      (qInt_eq_zero_of_pow_two_mul_eq_neg_one q (by omega) hq hu0).2
  exact ⟨by simpa [δ, Ω, colorLoopDelta_zero] using lickorishOmega_eq_kirbyOmega q r,
    X_sub_C_mul_lickorishOmega_of_chebyshev_zero hr h0,
    fun b ↦ chebyshev_S_dvd_chebyshev_S_mul_lickorishOmega_sub hr h0 b,
    fun m hum hud ↦ solidTorusAct_chebyshev_S_aeval_meridian_omega q hr hq hu0 hum hud,
    fun f t ↦ framingTwist_verlindeMirror q hq f t,
    fun f b ↦ unknotSurgeryEval_handleSlide q hr hq hu0 f b,
    fun k f b ↦ hopfStrandBracket_handleSlide q hr hq hu0 k f b⟩

/-- Unconditional complex **Lickorish--Kirby Handleslide & Encircling Invariance** at
`A = kauffmanRoot r` (`2 ≤ r`). -/
theorem lickorishKirbyOmega_handleSlide_invariance_complex {r : ℕ} (hr : 2 ≤ r) :
    let A : ℂˣ := kauffmanRoot r
    let δ : ℂ := colorLoopDelta ℂ A 0
    let Ω : Polynomial ℂ := lickorishOmega δ r
    (∀ m : ℕ, m ≤ r - 2 →
      KnotTheory.solidTorusAct ℂ A (Polynomial.Chebyshev.S ℂ m)
          (Polynomial.aeval (KnotTheory.TorusSkein.meridian ℂ A) Ω) =
        if m = 0 then QuantumSkein.kirbyTotalDimSq ℂ A r • 1 else 0) ∧
      (∀ (k : ℕ) (f : ℤ) (b : ℕ), hopfStrandBracket ℂ A k f (Polynomial.Chebyshev.S ℂ b * Ω) =
        (Polynomial.Chebyshev.S ℂ b).eval δ * hopfStrandBracket ℂ A k f Ω) ∧
      (∀ (k : ℕ) (f : ℤ) (b : ℕ), b ≤ r - 2 →
        ((Polynomial.Chebyshev.S ℂ b).eval δ)⁻¹ *
            hopfStrandBracket ℂ A k f (Polynomial.Chebyshev.S ℂ b * Ω) =
          hopfStrandBracket ℂ A k f Ω) := by
  intro A δ Ω
  obtain ⟨hpow, hu0, hunits, _⟩ := isUnit_qInt_of_isPrimitiveRoot_sq A hr
    (isPrimitiveRoot_kauffmanRoot_sq hr)
  refine ⟨fun m hmr ↦ (solidTorusAct_chebyshev_S_aeval_meridian_omega_complex hr hmr).2,
    fun k f b ↦ hopfStrandBracket_handleSlide A hr hpow hu0 k f b, fun k f b hbr ↦ ?_⟩
  have hbu : IsUnit ((Polynomial.Chebyshev.S ℂ b).eval δ) := by
    have hu := hunits (b + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [qInt_add_one_eq_chebyshev_S] at hu; simpa [δ, colorLoopDelta_zero] using hu
  simpa only [Ring.inverse_eq_inv'] using
    hopfStrandBracket_handleSlide_normalized A hr hpow hu0 k f hbu

end

end HandleSlideEval

section Witnesses

private theorem kirbyTotalDimSq_eq_chebyshev_sum {R : Type*} [CommRing R] (q : Rˣ) (r : ℕ) :
    QuantumSkein.kirbyTotalDimSq R q r = ∑ k ∈ Finset.range (r - 1),
      ((Polynomial.Chebyshev.S R k).eval (-(((q ^ 2 : Rˣ) : R) +
        ((q ^ (-2 : ℤ) : Rˣ) : R)))) ^ 2 := by
  rw [QuantumSkein.kirbyTotalDimSq_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [QuantumSkein.kirbyQuantumDim_def, KnotTheory.coloredJones_unknotPairing]; simp

/-- Concrete non-vacuity witness at `r = 3` (`A = exp(π i / 6)`, `δ = -1`, `𝒟_3² = 2`). -/
theorem kauffmanLickorishWitness_three :
    let A : ℂˣ := kauffmanRoot 3
    let δ : ℂ := -(((A ^ 2 : ℂˣ) : ℂ) + ((A ^ (-2 : ℤ) : ℂˣ) : ℂ))
    δ = -1 ∧ QuantumSkein.kirbyTotalDimSq ℂ A 3 = 2 ∧
      TauCeti.TemperleyLieb.markovTrace (A ^ 2) (by simp only [δ, zpow_neg, zpow_ofNat])
          (TauCeti.TemperleyLieb.jonesWenzl δ 2) = 0 ∧
      KnotTheory.solidTorusAct ℂ A (Polynomial.Chebyshev.S ℂ 0)
          (Polynomial.aeval (KnotTheory.TorusSkein.meridian ℂ A) (lickorishOmega δ 3)) =
        (2 : ℂ) • 1 ∧
      KnotTheory.solidTorusAct ℂ A (Polynomial.Chebyshev.S ℂ 1)
          (Polynomial.aeval (KnotTheory.TorusSkein.meridian ℂ A) (lickorishOmega δ 3)) = 0 ∧
      (∀ (k : ℕ) (f : ℤ) (b : ℕ),
        hopfStrandBracket ℂ A k f (Polynomial.Chebyshev.S ℂ b * lickorishOmega δ 3) =
          (Polynomial.Chebyshev.S ℂ b).eval δ *
            hopfStrandBracket ℂ A k f (lickorishOmega δ 3)) := by
  intro A δ
  have hδc : δ = colorLoopDelta ℂ A 0 := (colorLoopDelta_zero A).symm
  have hδ : δ = -1 := by
    dsimp only [δ]; rw [kauffmanRoot_loop_eq 3, Nat.cast_ofNat, Real.cos_pi_div_three]; norm_num
  have hD : QuantumSkein.kirbyTotalDimSq ℂ A 3 = 2 := by
    rw [kirbyTotalDimSq_eq_chebyshev_sum, show 3 - 1 = 2 by rfl, Finset.sum_range_succ,
      Finset.sum_range_one]
    change (Polynomial.Chebyshev.S ℂ 0).eval δ ^ 2 + (Polynomial.Chebyshev.S ℂ 1).eval δ ^ 2 = 2
    simp [hδ]; norm_num
  have hhs := lickorishKirbyOmega_handleSlide_invariance_complex (r := 3) (by omega)
  refine ⟨hδ, hD, (jonesWenzl_quantumTrace_chebyshevZero_complex 3 (by omega)).2.1,
    by have hm := hhs.1 0 (by omega); rwa [← hδc, hD] at hm,
    by have hm := hhs.1 1 (by omega); rwa [← hδc] at hm,
    by have hbs := hhs.2.1; rwa [← hδc] at hbs⟩

/-- Concrete non-vacuity witness at `r = 4` (`A = exp(π i / 8)`, `δ = -√2`, `𝒟_4² = 4`). -/
theorem kauffmanLickorishWitness_four :
    let A : ℂˣ := kauffmanRoot 4
    let δ : ℂ := -(((A ^ 2 : ℂˣ) : ℂ) + ((A ^ (-2 : ℤ) : ℂˣ) : ℂ))
    δ = -(Real.sqrt 2 : ℂ) ∧ QuantumSkein.kirbyTotalDimSq ℂ A 4 = 4 ∧
      TauCeti.TemperleyLieb.markovTrace (A ^ 2) (by simp only [δ, zpow_neg, zpow_ofNat])
          (TauCeti.TemperleyLieb.jonesWenzl δ 3) = 0 ∧
      KnotTheory.solidTorusAct ℂ A (Polynomial.Chebyshev.S ℂ 2)
          (Polynomial.aeval (KnotTheory.TorusSkein.meridian ℂ A) (lickorishOmega δ 4)) = 0 ∧
      (∀ (k : ℕ) (f : ℤ) (b : ℕ),
        hopfStrandBracket ℂ A k f (Polynomial.Chebyshev.S ℂ b * lickorishOmega δ 4) =
          (Polynomial.Chebyshev.S ℂ b).eval δ *
            hopfStrandBracket ℂ A k f (lickorishOmega δ 4)) := by
  intro A δ
  have hδc : δ = colorLoopDelta ℂ A 0 := (colorLoopDelta_zero A).symm
  have hδ : δ = -(Real.sqrt 2 : ℂ) := by
    dsimp only [δ]; rw [kauffmanRoot_loop_eq 4, Nat.cast_ofNat, Real.cos_pi_div_four]
    push_cast; ring
  have hD : QuantumSkein.kirbyTotalDimSq ℂ A 4 = 4 := by
    rw [kirbyTotalDimSq_eq_chebyshev_sum, show 4 - 1 = 3 by rfl, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    change (Polynomial.Chebyshev.S ℂ 0).eval δ ^ 2 + (Polynomial.Chebyshev.S ℂ 1).eval δ ^ 2 +
        (Polynomial.Chebyshev.S ℂ 2).eval δ ^ 2 = 4
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_one, Polynomial.Chebyshev.S_two]
    simp [hδ, hsq]; norm_num
  have hhs := lickorishKirbyOmega_handleSlide_invariance_complex (r := 4) (by omega)
  refine ⟨hδ, hD, (jonesWenzl_quantumTrace_chebyshevZero_complex 4 (by omega)).2.1,
    by have hm := hhs.1 2 (by omega); rwa [← hδc] at hm,
    by have hbs := hhs.2.1; rwa [← hδc] at hbs⟩

/-- Concrete non-vacuity witness at `r = 5` (`A = exp(π i / 10)`, `δ = -(1 + √5) / 2`). -/
theorem kauffmanLickorishWitness_five :
    let A : ℂˣ := kauffmanRoot 5
    let δ : ℂ := -(((A ^ 2 : ℂˣ) : ℂ) + ((A ^ (-2 : ℤ) : ℂˣ) : ℂ))
    δ = -(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) ∧
      QuantumSkein.kirbyTotalDimSq ℂ A 5 = ((5 + Real.sqrt 5 : ℝ) : ℂ) ∧
      TauCeti.TemperleyLieb.markovTrace (A ^ 2) (by simp only [δ, zpow_neg, zpow_ofNat])
          (TauCeti.TemperleyLieb.jonesWenzl δ 4) = 0 ∧
      KnotTheory.solidTorusAct ℂ A (Polynomial.Chebyshev.S ℂ 3)
          (Polynomial.aeval (KnotTheory.TorusSkein.meridian ℂ A) (lickorishOmega δ 5)) = 0 ∧
      (∀ (k : ℕ) (f : ℤ) (b : ℕ),
        hopfStrandBracket ℂ A k f (Polynomial.Chebyshev.S ℂ b * lickorishOmega δ 5) =
          (Polynomial.Chebyshev.S ℂ b).eval δ *
            hopfStrandBracket ℂ A k f (lickorishOmega δ 5)) := by
  intro A δ
  have hδc : δ = colorLoopDelta ℂ A 0 := (colorLoopDelta_zero A).symm
  have hδ : δ = -(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    dsimp only [δ]; rw [kauffmanRoot_loop_eq 5, Nat.cast_ofNat, Real.cos_pi_div_five]
    push_cast; ring
  have hD : QuantumSkein.kirbyTotalDimSq ℂ A 5 = ((5 + Real.sqrt 5 : ℝ) : ℂ) := by
    rw [kirbyTotalDimSq_eq_chebyshev_sum, show 5 - 1 = 4 by rfl, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    change (Polynomial.Chebyshev.S ℂ 0).eval δ ^ 2 + (Polynomial.Chebyshev.S ℂ 1).eval δ ^ 2 +
        (Polynomial.Chebyshev.S ℂ 2).eval δ ^ 2 + (Polynomial.Chebyshev.S ℂ 3).eval δ ^ 2 =
      ((5 + Real.sqrt 5 : ℝ) : ℂ)
    have hsq5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hphi : ((1 + (Real.sqrt 5 : ℂ)) / 2) ^ 2 = (3 + (Real.sqrt 5 : ℂ)) / 2 := by
      linear_combination (1 / 4 : ℂ) * hsq5
    have h1 : (Polynomial.Chebyshev.S ℂ 1).eval δ = -(1 + (Real.sqrt 5 : ℂ)) / 2 := by
      rw [Polynomial.Chebyshev.S_one, Polynomial.eval_X, hδ]; push_cast; ring
    have h2 : (Polynomial.Chebyshev.S ℂ 2).eval δ = (1 + (Real.sqrt 5 : ℂ)) / 2 := by
      rw [Polynomial.Chebyshev.S_two]; simp only [eval_sub, eval_pow, eval_X, eval_one, hδ]
      push_cast; linear_combination hphi
    have h3 : (Polynomial.Chebyshev.S ℂ 3).eval δ = -1 := by
      have hrec := eval_chebyshev_S_add_two δ 1
      rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl,
        Polynomial.Chebyshev.S_one, Polynomial.eval_X, h2, hδ] at hrec
      rw [hδ]; push_cast at hrec ⊢; linear_combination -hrec - hphi
    rw [Polynomial.Chebyshev.S_zero, Polynomial.eval_one, h1, h2, h3]; push_cast
    linear_combination hphi + hphi
  have hhs := lickorishKirbyOmega_handleSlide_invariance_complex (r := 5) (by omega)
  refine ⟨hδ, hD, (jonesWenzl_quantumTrace_chebyshevZero_complex 5 (by omega)).2.1,
    by have hm := hhs.1 3 (by omega); rwa [← hδc] at hm,
    by have hbs := hhs.2.1; rwa [← hδc] at hbs⟩

/-- Sharpness failure off roots of unity at `q = 2 : ℚˣ`, `r = 3`. -/
theorem kauffmanLickorishSharpness_rat_two :
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    let δ : ℚ := -(((q ^ 2 : ℚˣ) : ℚ) + ((q ^ (-2 : ℤ) : ℚˣ) : ℚ))
    q ^ (2 * 3) ≠ -1 ∧
      IsUnit (((q ^ 2 : ℚˣ) : ℚ) - ((q ^ (-2 : ℤ) : ℚˣ) : ℚ)) ∧
      IsUnit (colorLoopDelta ℚ q 1 - δ) ∧
      TauCeti.TemperleyLieb.markovTrace (q ^ 2) (by simp only [δ, zpow_neg, zpow_ofNat])
          (TauCeti.TemperleyLieb.jonesWenzl δ 2) ≠ 0 ∧
      KnotTheory.solidTorusAct ℚ q (Polynomial.Chebyshev.S ℚ 1)
          (Polynomial.aeval (KnotTheory.TorusSkein.meridian ℚ q) (lickorishOmega δ 3)) ≠ 0 ∧
      unknotSurgeryEval ℚ q 1 (Polynomial.Chebyshev.S ℚ 1 * lickorishOmega δ 3) ≠
        (Polynomial.Chebyshev.S ℚ 1).eval δ * unknotSurgeryEval ℚ q 1 (lickorishOmega δ 3) := by
  intro q δ
  have hδ : δ = -17 / 4 := by simp [δ, q]; norm_num
  have hδ1 : colorLoopDelta ℚ q 1 = -257 / 16 := by simp [colorLoopDelta_def, q]; norm_num
  have hS0 : (Polynomial.Chebyshev.S ℚ ((1 : ℤ) - 1)).eval δ = 1 := by simp
  have hS1 : (Polynomial.Chebyshev.S ℚ ((2 : ℤ) - 1)).eval δ = -17 / 4 := by
    rw [show (2 : ℤ) - 1 = 1 by rfl, Polynomial.Chebyshev.S_one, Polynomial.eval_X, hδ]
  have hS2 : (Polynomial.Chebyshev.S ℚ ((3 : ℤ) - 1)).eval δ = 273 / 16 := by
    rw [show (3 : ℤ) - 1 = 2 by rfl, Polynomial.Chebyshev.S_two]; simp [hδ]; norm_num
  refine ⟨fun h ↦ by have hv := congrArg Units.val h; norm_num [q] at hv,
    Ne.isUnit (by simp [q]; norm_num), Ne.isUnit (by rw [hδ, hδ1]; norm_num), ?_, ?_, ?_⟩
  · have hunits : ∀ k ∈ Finset.Icc 1 2, IsUnit (TauCeti.qInt ℚ δ k) := fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨_, _⟩; interval_cases k
      · simp
      · rw [TauCeti.qInt_two, hδ]; exact Ne.isUnit (by norm_num)
    rw [TauCeti.TemperleyLieb.markovTrace_jonesWenzl (q ^ 2) _ hunits, qInt_add_one_eq_chebyshev_S]
    change (Polynomial.Chebyshev.S ℚ ((3 : ℤ) - 1)).eval δ ≠ 0; rw [hS2]; norm_num
  · rw [solidTorusAct_chebyshev_S_aeval_meridian]
    intro h0; have hev := congrArg (Polynomial.eval 1) h0
    rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.Chebyshev.S_one, Polynomial.eval_X, mul_one,
      Polynomial.eval_zero, lickorishOmega_def, show 3 - 1 = 2 by rfl, Finset.sum_range_succ,
      Finset.sum_range_one] at hev; simp [hδ, hδ1] at hev; norm_num at hev
  · have hΩ : lickorishOmega δ 3 =
        Polynomial.Chebyshev.S ℚ ((1 : ℤ) - 1) + δ • Polynomial.Chebyshev.S ℚ ((2 : ℤ) - 1) := by
      simp [lickorishOmega_def, Finset.sum_range_succ]
    have hprod : Polynomial.Chebyshev.S ℚ 1 * lickorishOmega δ 3 =
        δ • Polynomial.Chebyshev.S ℚ ((3 : ℤ) - 1) +
          Polynomial.Chebyshev.S ℚ ((2 : ℤ) - 1) + δ • Polynomial.Chebyshev.S ℚ ((1 : ℤ) - 1) := by
      rw [hΩ, show (1 : ℤ) - 1 = 0 by rfl, show (2 : ℤ) - 1 = 1 by rfl,
        show (3 : ℤ) - 1 = 2 by rfl, Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_one,
        Polynomial.Chebyshev.S_two]; simp only [Polynomial.smul_eq_C_mul]; ring
    have hpow2 : (((-q) ^ (1 * ((2 : ℤ) ^ 2 - 1)) : ℚˣ) : ℚ) = -8 := by simp [q]; norm_num
    have hpow3 : (((-q) ^ (1 * ((3 : ℤ) ^ 2 - 1)) : ℚˣ) : ℚ) = 256 := by simp [q]; norm_num
    have hpow1 : (((-q) ^ (1 * ((1 : ℤ) ^ 2 - 1)) : ℚˣ) : ℚ) = 1 := by simp
    have hδc : colorLoopDelta ℚ q 0 = δ := colorLoopDelta_zero q
    have hS1' : (Polynomial.Chebyshev.S ℚ 1).eval δ = -17 / 4 := by
      rw [Polynomial.Chebyshev.S_one, Polynomial.eval_X, hδ]
    rw [unknotSurgeryEval_eq_eval, unknotSurgeryEval_eq_eval, hprod, hΩ]
    simp only [map_add, map_smul, KnotTheory.framingTwist_chebyshev_S, Units.smul_def,
      Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul, hδc, hpow1, hpow2, hpow3,
      hS0, hS1, hS2, hS1']
    rw [hδ]; norm_num

end Witnesses

end LickorishKirby

end LowDimTopology.CassonWenzlNormal
