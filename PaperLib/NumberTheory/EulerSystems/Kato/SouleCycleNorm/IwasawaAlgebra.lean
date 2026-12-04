/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import TauCeti.RingTheory.Iwasawa.Elementary
public import TauCeti.RingTheory.Iwasawa.PseudoNull

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.PowerSeries.OneAddXPow
import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Iwasawa Algebra Finiteness, Uniform Cyclotomic Torsion Bounds, and Tower Descent

This file develops four algebraic results for Iwasawa control along a cyclotomic `ℤ_p`-tower over
a power-series ring `O⟦X⟧`:
1. Binomial congruences and ideal containment `X ^ ((n + 1) * p ^ n) ∈ (p ^ (n + 1), ω_n)`.
2. Elementary `(p, X)`-Nakayama finite generation `moduleFinite_iwasawaTowerLimit` for inverse
   limits of `O⟦X⟧`-modules killed at level `n` by `p ^ (n + 1)` and `ω_n = (1 + X) ^ p ^ n - 1`.
3. Uniform rank bound `exists_uniform_finrank_torsionBy_one_add_X_pow` bounding
   `Module.finrank E (E ⊗[O] Y[ω_r])` uniformly in `r` for finitely generated `O⟦X⟧`-modules `Y`
   over a complete discrete valuation ring `O` of characteristic `0` with finite residue field.
4. Linear-algebra tower descent `exists_nontorsion_zero_base_of_rank_growth` extracting a compatible
   family vanishing at base level `0` and non-`p`-torsion at some layer `r₀` from exponential rank
   growth and uniform cokernel control.

## Main definitions

* `IwasawaTowerLimit`: the `O⟦X⟧`-submodule of compatible families in an inverse tower of
  `O⟦X⟧`-modules.

## Main results

* `X_pow_mul_mem_span_C_pow_one_add_X_pow`: `X ^ ((n + 1) * p ^ n) ∈ (C (p ^ (n + 1)), ω_n)`.
* `moduleFinite_iwasawaTowerLimit`: elementary `(p, X)`-Nakayama finite generation for inverse
  limits of `O⟦X⟧`-modules.
* `exists_uniform_finrank_torsionBy_one_add_X_pow`: uniform `E`-rank bound on `Y[ω_r]`.
* `exists_nontorsion_zero_base_of_rank_growth`: extraction of a non-`p`-torsion compatible family
  vanishing at base level `0`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer (1997), Chapter 13.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapters V and XI.
-/

public section

noncomputable section

open Function Ideal IsLocalRing Module PowerSeries Submodule
open scoped Polynomial PowerSeries TensorProduct

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Binomial Congruences and Power-Series Truncation in `O⟦X⟧` -/

section PowerSeriesCongruences

/-- In `O⟦X⟧`, the difference `((1 + X) ^ p ^ n - 1) - X ^ p ^ n` is divisible by `C (p : O)`. -/
theorem one_add_X_pow_sub_one_sub_X_pow_mem_span_C {O : Type*} [CommRing O] (p : ℕ)
    [hp : Fact p.Prime] (n : ℕ) :
    ((1 + PowerSeries.X : O⟦X⟧) ^ p ^ n - 1) - PowerSeries.X ^ p ^ n ∈
      Ideal.span {PowerSeries.C (p : O)} := by
  have hexp : (1 + PowerSeries.X : O⟦X⟧) ^ p ^ n =
      ∑ k ∈ Finset.range (p ^ n + 1),
        PowerSeries.C (((p ^ n).choose k : ℕ) : O) * PowerSeries.X ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_comm, map_natCast]
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  have hsplit : ∑ k ∈ Finset.range (p ^ n + 1),
        PowerSeries.C (((p ^ n).choose k : ℕ) : O) * PowerSeries.X ^ k =
      1 + (∑ k ∈ Finset.Ioo 0 (p ^ n),
        PowerSeries.C (((p ^ n).choose k : ℕ) : O) * PowerSeries.X ^ k) +
      PowerSeries.X ^ p ^ n := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, map_one, one_mul]
    congr 1
    have hsplit0 : Finset.range (p ^ n) = insert 0 (Finset.Ioo 0 (p ^ n)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      omega
    rw [hsplit0, Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one, map_one,
      pow_zero, mul_one]
  have hdiff : ((1 + PowerSeries.X : O⟦X⟧) ^ p ^ n - 1) - PowerSeries.X ^ p ^ n =
      ∑ k ∈ Finset.Ioo 0 (p ^ n),
        PowerSeries.C (((p ^ n).choose k : ℕ) : O) * PowerSeries.X ^ k := by
    rw [hexp, hsplit]
    ring
  rw [hdiff]
  refine Ideal.sum_mem _ fun k hk ↦ ?_
  have hk_lo : k ≠ 0 := (Finset.mem_Ioo.mp hk).1.ne'
  have hk_hi : k ≠ p ^ n := (Finset.mem_Ioo.mp hk).2.ne
  obtain ⟨q, hq⟩ := hp.out.dvd_choose_pow hk_lo hk_hi
  rw [hq, Nat.cast_mul, map_mul, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- For every `n : ℕ`, `X ^ ((n + 1) * p ^ n)` lies in the ideal `(C (p ^ (n + 1)), ω_n)`. -/
theorem X_pow_mul_mem_span_C_pow_one_add_X_pow {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime]
    (n : ℕ) :
    (PowerSeries.X : O⟦X⟧) ^ ((n + 1) * p ^ n) ∈
      Ideal.span {PowerSeries.C ((p : O) ^ (n + 1)),
        (1 + PowerSeries.X : O⟦X⟧) ^ p ^ n - 1} := by
  let ω : O⟦X⟧ := (1 + PowerSeries.X : O⟦X⟧) ^ p ^ n - 1
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp
    (one_add_X_pow_sub_one_sub_X_pow_mem_span_C (O := O) p n)
  have hXp : (PowerSeries.X : O⟦X⟧) ^ p ^ n = ω - PowerSeries.C (p : O) * g := by
    linear_combination -hg
  rw [mul_comm (n + 1) (p ^ n), pow_mul, hXp]
  rw [show (ω - PowerSeries.C (p : O) * g) ^ (n + 1) =
    ∑ k ∈ Finset.range (n + 2),
      ω ^ k * (-(PowerSeries.C (p : O) * g)) ^ (n + 1 - k) * ((n + 1).choose k : O⟦X⟧) from by
    rw [sub_eq_add_neg, add_pow]]
  refine Ideal.sum_mem (Ideal.span {PowerSeries.C ((p : O) ^ (n + 1)), ω}) fun k hk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [neg_eq_neg_one_mul, mul_pow, mul_pow, ← map_pow]
    exact Ideal.mul_mem_left _ _
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  · have hωk : ω ^ k ∈ Ideal.span {PowerSeries.C ((p : O) ^ (n + 1)), ω} := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hωk)

/-- Truncation decomposition `f = ∑_{k < N} C (coeff k f) * X ^ k + X ^ N * q` in `O⟦X⟧`. -/
theorem exists_powerSeries_eq_trunc_add_X_pow_mul {O : Type*} [CommRing O] (N : ℕ) (f : O⟦X⟧) :
    ∃ q : O⟦X⟧, f =
      (∑ k ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k) +
        PowerSeries.X ^ N * q := by
  induction N generalizing f with
  | zero => exact ⟨f, by simp⟩
  | succ N ih =>
    let f' : O⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) f
    obtain ⟨q, hq⟩ := ih f'
    refine ⟨q, ?_⟩
    have hsplit : f = PowerSeries.C (PowerSeries.constantCoeff f) + PowerSeries.X * f' := by
      have h := PowerSeries.eq_X_mul_shift_add_const f
      linear_combination h
    have hsum : ∑ k ∈ Finset.range (N + 1),
          PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k =
        PowerSeries.C (PowerSeries.constantCoeff f) +
          PowerSeries.X * ∑ k ∈ Finset.range N,
            PowerSeries.C (PowerSeries.coeff k f') * PowerSeries.X ^ k := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one,
        PowerSeries.coeff_zero_eq_constantCoeff, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_mk, pow_succ', mul_left_comm]
    rw [hsum]
    conv_lhs => rw [hsplit, hq]
    ring

end PowerSeriesCongruences

/-! ### 2. Elementary `(p, X)`-Nakayama Finiteness for Inverse-Limit `O⟦X⟧`-Modules -/

section IwasawaTowerFiniteness

/-- The `O⟦X⟧`-submodule of compatible families in an inverse tower of `O⟦X⟧`-modules. -/
def IwasawaTowerLimit {O : Type*} [CommRing O] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module O⟦X⟧ (A n)]
    (tr : ∀ n : ℕ, A (n + 1) →ₗ[O⟦X⟧] A n) : Submodule O⟦X⟧ (∀ n, A n) where
  carrier := {y | ∀ n : ℕ, tr n (y (n + 1)) = y n}
  zero_mem' n := map_zero (tr n)
  add_mem' h₁ h₂ n := by rw [Pi.add_apply, Pi.add_apply, map_add, h₁ n, h₂ n]
  smul_mem' f _ h n := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, h n]

/-- Membership characterization for `IwasawaTowerLimit`. -/
theorem mem_iwasawaTowerLimit_iff {O : Type*} [CommRing O] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module O⟦X⟧ (A n)]
    (tr : ∀ n : ℕ, A (n + 1) →ₗ[O⟦X⟧] A n) (y : ∀ n, A n) :
    y ∈ IwasawaTowerLimit tr ↔ ∀ n : ℕ, tr n (y (n + 1)) = y n :=
  Iff.rfl

/-- Transition compatibility for elements of `IwasawaTowerLimit`. -/
@[simp]
theorem iwasawaTowerLimit_map_succ {O : Type*} [CommRing O] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module O⟦X⟧ (A n)]
    (tr : ∀ n : ℕ, A (n + 1) →ₗ[O⟦X⟧] A n) (y : IwasawaTowerLimit tr) (n : ℕ) :
    tr n (y.1 (n + 1)) = y.1 n :=
  y.2 n

/-- Elementary `(p, X)`-Nakayama finite generation for an inverse limit of `O⟦X⟧`-modules:
if `A 0` is finite, level `n` is killed by `C (p ^ (n + 1))` and `ω_n = (1 + X) ^ p ^ n - 1`,
and every limit element vanishing at level `0` lies in `X • Y + C p • Y`, then `Y` is a
finitely generated `O⟦X⟧`-module. -/
theorem moduleFinite_iwasawaTowerLimit {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime]
    [hprec : IsPrecomplete (Ideal.span {(p : O)}) O]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module O⟦X⟧ (A n)]
    (tr : ∀ n : ℕ, A (n + 1) →ₗ[O⟦X⟧] A n) [Finite (A 0)]
    (hkill_p : ∀ (n : ℕ) (a : A n), PowerSeries.C ((p : O) ^ (n + 1)) • a = 0)
    (hkill_ω : ∀ (n : ℕ) (a : A n), ((1 + PowerSeries.X : O⟦X⟧) ^ p ^ n - 1) • a = 0)
    (hsurj_ker : ∀ y : IwasawaTowerLimit tr, y.1 0 = 0 →
      ∃ a b : IwasawaTowerLimit tr,
        y = (PowerSeries.X : O⟦X⟧) • a + PowerSeries.C (p : O) • b) :
    Module.Finite O⟦X⟧ (IwasawaTowerLimit tr) := by
  classical
  let Y := IwasawaTowerLimit tr
  let S : Type _ := {x : A 0 // ∃ y : Y, y.1 0 = x}
  have _ : Fintype S := Fintype.ofFinite S
  let b : S → Y := fun s ↦ s.2.choose
  have hb0 : ∀ s : S, (b s).1 0 = s.1 := fun s ↦ s.2.choose_spec
  -- Step A: `p`-adic expansion writes every `y : Y` as `∑ s, C (c s) • b s + X • u`.
  have hstepX : ∀ y : Y, ∃ (c : S → O) (u : Y),
      y = (∑ s : S, PowerSeries.C (c s) • b s) + PowerSeries.X • u := fun y ↦ by
    let decomp : Y → S × Y × Y := fun z ↦
      let s : S := ⟨z.1 0, z, rfl⟩
      have hz0 : (z - b s).1 0 = 0 := by
        change z.1 0 - (b s).1 0 = 0
        rw [hb0 s, sub_self]
      (s, (hsurj_ker (z - b s) hz0).choose, (hsurj_ker (z - b s) hz0).choose_spec.choose)
    have hdecomp : ∀ z : Y,
        z = b (decomp z).1 + PowerSeries.X • (decomp z).2.1 +
          PowerSeries.C (p : O) • (decomp z).2.2 := fun z ↦ by
      let s : S := ⟨z.1 0, z, rfl⟩
      have hz0 : (z - b s).1 0 = 0 := by
        change z.1 0 - (b s).1 0 = 0
        rw [hb0 s, sub_self]
      have hspec := (hsurj_ker (z - b s) hz0).choose_spec.choose_spec
      change z - b s = (PowerSeries.X : O⟦X⟧) • (decomp z).2.1 +
        PowerSeries.C (p : O) • (decomp z).2.2 at hspec
      change z = b s + (PowerSeries.X : O⟦X⟧) • (decomp z).2.1 +
        PowerSeries.C (p : O) • (decomp z).2.2
      rw [add_assoc, ← hspec]
      abel
    let zSeq : ℕ → Y := Nat.rec y fun _ cur ↦ (decomp cur).2.2
    let sSeq : ℕ → S := fun k ↦ (decomp (zSeq k)).1
    let uSeq : ℕ → Y := fun k ↦ (decomp (zSeq k)).2.1
    have htele : ∀ N : ℕ,
        y = (∑ k ∈ Finset.range N, PowerSeries.C ((p : O) ^ k) • b (sSeq k)) +
          (PowerSeries.X : O⟦X⟧) •
            (∑ k ∈ Finset.range N, PowerSeries.C ((p : O) ^ k) • uSeq k) +
          PowerSeries.C ((p : O) ^ N) • zSeq N := fun N ↦ by
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, pow_zero, map_one, one_smul, zSeq,
          smul_zero, add_zero, zero_add]
        rfl
      | succ N ih =>
        have hzN := hdecomp (zSeq N)
        have hstep : PowerSeries.C ((p : O) ^ N) • zSeq N =
            PowerSeries.C ((p : O) ^ N) • b (sSeq N) +
              (PowerSeries.X : O⟦X⟧) • (PowerSeries.C ((p : O) ^ N) • uSeq N) +
              PowerSeries.C ((p : O) ^ (N + 1)) • zSeq (N + 1) := by
          conv_lhs => rw [hzN]
          rw [smul_add, smul_add, smul_comm (PowerSeries.C ((p : O) ^ N)),
            ← mul_smul (PowerSeries.C ((p : O) ^ N)) (PowerSeries.C (p : O)), ← map_mul, pow_succ]
        rw [ih, hstep, Finset.sum_range_succ, Finset.sum_range_succ, smul_add]
        abel
    let P : ℕ → S → O := fun N s ↦
      ∑ k ∈ Finset.range N, if sSeq k = s then (p : O) ^ k else 0
    have hP_cauchy : ∀ (s : S) {m n : ℕ}, m ≤ n →
        P m s ≡ P n s [SMOD (Ideal.span {(p : O)}) ^ m • (⊤ : Ideal O)] := by
      intro s m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hsub : P m s - P (m + d) s =
          -(∑ j ∈ Finset.range d, if sSeq (m + j) = s then (p : O) ^ (m + j) else 0) := by
        dsimp only [P]
        rw [Finset.sum_range_add, sub_add_eq_sub_sub, sub_self, zero_sub]
      rw [hsub]
      refine Submodule.neg_mem _ (Ideal.sum_mem _ fun j _ ↦ ?_)
      split_ifs
      · rw [pow_add]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.zero_mem _
    let c : S → O := fun s ↦ (hprec.prec (hP_cauchy s)).choose
    have hc_mod : ∀ (s : S) (N : ℕ), c s - P N s ∈ Ideal.span {(p : O) ^ N} := fun s N ↦ by
      have hsm := (hprec.prec (hP_cauchy s)).choose_spec N
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] at hsm
      simpa only [neg_sub] using Submodule.neg_mem _ hsm
    let U : Y := ⟨fun n ↦ ∑ k ∈ Finset.range (n + 1),
        PowerSeries.C ((p : O) ^ k) • (uSeq k).1 n, fun n ↦ by
      rw [map_sum, Finset.sum_range_succ]
      have hlast : tr n (PowerSeries.C ((p : O) ^ (n + 1)) • (uSeq (n + 1)).1 (n + 1)) = 0 := by
        rw [map_smul, (uSeq (n + 1)).2 n, hkill_p n]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, (uSeq k).2 n]⟩
    refine ⟨c, U, Subtype.ext <| funext fun n ↦ ?_⟩
    have ht := congrArg (fun z : Y ↦ z.1 n) (htele (n + 1))
    have hrem : (PowerSeries.C ((p : O) ^ (n + 1)) • zSeq (n + 1)).1 n = 0 :=
      hkill_p n ((zSeq (n + 1)).1 n)
    have hsum_b : (∑ k ∈ Finset.range (n + 1),
          PowerSeries.C ((p : O) ^ k) • b (sSeq k)).1 n =
        (∑ s : S, PowerSeries.C (c s) • b s).1 n := by
      have h1 : (∑ k ∈ Finset.range (n + 1),
            PowerSeries.C ((p : O) ^ k) • b (sSeq k)).1 n =
          ∑ k ∈ Finset.range (n + 1), PowerSeries.C ((p : O) ^ k) • (b (sSeq k)).1 n := by
        simp
      have h2 : (∑ s : S, PowerSeries.C (c s) • b s).1 n =
          ∑ s : S, PowerSeries.C (c s) • (b s).1 n := by
        simp
      rw [h1, h2]
      have hreidx : ∑ k ∈ Finset.range (n + 1), PowerSeries.C ((p : O) ^ k) • (b (sSeq k)).1 n =
          ∑ s : S, PowerSeries.C (P (n + 1) s) • (b s).1 n := by
        have hinner : ∀ k ∈ Finset.range (n + 1),
            PowerSeries.C ((p : O) ^ k) • (b (sSeq k)).1 n =
              ∑ s : S, PowerSeries.C (if sSeq k = s then (p : O) ^ k else 0) • (b s).1 n := by
          intro k _
          rw [Finset.sum_eq_single (sSeq k)]
          · simp
          · intro s _ hs
            simp [hs.symm]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_sum, Finset.sum_smul]
      rw [hreidx]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (hc_mod s (n + 1))
      have hcs : c s = P (n + 1) s + (p : O) ^ (n + 1) * d := by linear_combination hd
      rw [hcs, map_add, map_mul, add_smul, mul_smul, hkill_p n, add_zero]
    have hsum_u : ((PowerSeries.X : O⟦X⟧) • ∑ k ∈ Finset.range (n + 1),
          PowerSeries.C ((p : O) ^ k) • uSeq k).1 n = ((PowerSeries.X : O⟦X⟧) • U).1 n := by
      change (PowerSeries.X : O⟦X⟧) • (∑ k ∈ Finset.range (n + 1),
        PowerSeries.C ((p : O) ^ k) • uSeq k).1 n = (PowerSeries.X : O⟦X⟧) • U.1 n
      congr 1
      simp [U]
    change y.1 n = (∑ s : S, PowerSeries.C (c s) • b s).1 n + ((PowerSeries.X : O⟦X⟧) • U).1 n
    rw [ht]
    change (∑ k ∈ Finset.range (n + 1), PowerSeries.C ((p : O) ^ k) • b (sSeq k)).1 n +
        ((PowerSeries.X : O⟦X⟧) •
          ∑ k ∈ Finset.range (n + 1), PowerSeries.C ((p : O) ^ k) • uSeq k).1 n +
        (PowerSeries.C ((p : O) ^ (n + 1)) • zSeq (n + 1)).1 n = _
    rw [hrem, add_zero, hsum_b, hsum_u]
  -- Step B: iterate `hstepX` to get power-series coefficients `f : S → O⟦X⟧`.
  rw [Module.finite_def]
  refine ⟨Finset.univ.image b, eq_top_iff.mpr fun y _ ↦ ?_⟩
  let step2 : Y → (S → O) × Y := fun z ↦
    ((hstepX z).choose, (hstepX z).choose_spec.choose)
  have hstep2 : ∀ z : Y,
      z = (∑ s : S, PowerSeries.C ((step2 z).1 s) • b s) +
        (PowerSeries.X : O⟦X⟧) • (step2 z).2 :=
    fun z ↦ (hstepX z).choose_spec.choose_spec
  let ySeq : ℕ → Y := Nat.rec y fun _ cur ↦ (step2 cur).2
  let cSeq : ℕ → S → O := fun k ↦ (step2 (ySeq k)).1
  have htele2 : ∀ N : ℕ,
      y = (∑ s : S,
            (∑ k ∈ Finset.range N, PowerSeries.C (cSeq k s) * PowerSeries.X ^ k) • b s) +
          (PowerSeries.X : O⟦X⟧) ^ N • ySeq N := fun N ↦ by
    induction N with
    | zero => simp [ySeq, pow_zero, one_smul]
    | succ N ih =>
      have hyN := hstep2 (ySeq N)
      have hterm : (PowerSeries.X : O⟦X⟧) ^ N • ySeq N =
          (∑ s : S, (PowerSeries.C (cSeq N s) * PowerSeries.X ^ N) • b s) +
            (PowerSeries.X : O⟦X⟧) ^ (N + 1) • ySeq (N + 1) := by
        conv_lhs => rw [hyN]
        rw [smul_add, Finset.smul_sum, ← mul_smul, ← pow_succ]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← mul_smul, mul_comm ((PowerSeries.X : O⟦X⟧) ^ N)]
      rw [ih, hterm, ← add_assoc]
      have hmerge : (∑ s : S,
            (∑ k ∈ Finset.range N, PowerSeries.C (cSeq k s) * PowerSeries.X ^ k) • b s) +
          (∑ s : S, (PowerSeries.C (cSeq N s) * PowerSeries.X ^ N) • b s) =
          ∑ s : S,
            (∑ k ∈ Finset.range (N + 1), PowerSeries.C (cSeq k s) * PowerSeries.X ^ k) • b s := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_range_succ, add_smul]
      rw [hmerge]
  let f : S → O⟦X⟧ := fun s ↦ PowerSeries.mk fun k ↦ cSeq k s
  have hy_eq : y = ∑ s : S, f s • b s := by
    apply Subtype.ext
    funext n
    let N := (n + 1) * p ^ n
    have hkill_XN : ∀ a : A n, (PowerSeries.X : O⟦X⟧) ^ N • a = 0 := fun a ↦ by
      have hmem := X_pow_mul_mem_span_C_pow_one_add_X_pow (O := O) p n
      rw [Ideal.mem_span_pair] at hmem
      obtain ⟨r₁, r₂, hr⟩ := hmem
      rw [← hr, add_smul, mul_smul, mul_smul, hkill_p n a, hkill_ω n a, smul_zero, smul_zero,
        add_zero]
    have hf_trunc : ∀ s : S, ∃ q : O⟦X⟧,
        f s = (∑ k ∈ Finset.range N, PowerSeries.C (cSeq k s) * PowerSeries.X ^ k) +
          PowerSeries.X ^ N * q := fun s ↦ by
      obtain ⟨q, hq⟩ := exists_powerSeries_eq_trunc_add_X_pow_mul N (f s)
      refine ⟨q, hq.trans ?_⟩
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_mk]
    have hsum_eq : (∑ s : S, f s • b s).1 n =
        (∑ s : S,
          (∑ k ∈ Finset.range N, PowerSeries.C (cSeq k s) * PowerSeries.X ^ k) • b s).1 n := by
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      obtain ⟨q, hq⟩ := hf_trunc s
      rw [hq, add_smul, mul_smul, hkill_XN, add_zero]
    rw [hsum_eq, congrArg (fun z : Y ↦ z.1 n) (htele2 N)]
    change (∑ s : S,
      (∑ k ∈ Finset.range N, PowerSeries.C (cSeq k s) * PowerSeries.X ^ k) • b s).1 n +
      (PowerSeries.X : O⟦X⟧) ^ N • (ySeq N).1 n = _
    rw [hkill_XN, add_zero]
  rw [hy_eq]
  refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_univ s)))

end IwasawaTowerFiniteness

/-! ### 3. Uniform Rank Bound on Cyclotomic Torsion `Y[ω_r]` via Structure Theorem -/

section UniformTorsionRankBound

private theorem injective_baseChange_of_finite_ker {O E M₁ M₂ : Type*}
    [CommRing O] [CharZero O] [Field E] [Algebra O E] [IsFractionRing O E]
    [AddCommGroup M₁] [Module O M₁] [AddCommGroup M₂] [Module O M₂]
    (g : M₁ →ₗ[O] M₂) [Finite (LinearMap.ker g)] :
    Injective (LinearMap.baseChange E g) := by
  have _ : Module.Flat O E := IsLocalization.flat E (nonZeroDivisors O)
  have hfl := Module.Flat.lTensor_exact E (LinearMap.exact_subtype_ker_map g)
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  obtain ⟨w, rfl⟩ := (hfl z).mp hz
  have hsub : Subsingleton (E ⊗[O] LinearMap.ker g) := by
    refine ⟨fun u v ↦ ?_⟩
    have hzero : ∀ t : E ⊗[O] LinearMap.ker g, t = 0 := fun t ↦ by
      refine TensorProduct.inductionOn t (fun e y ↦ ?_)
        (fun a b ha hb ↦ by rw [ha, hb, add_zero])
      let N := Nat.card (LinearMap.ker g)
      have hN_pos : 0 < N := Nat.card_pos
      have hNO_ne : (N : O) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      have hNE_ne : (N : E) ≠ 0 := by
        intro h0
        apply hNO_ne
        exact (IsFractionRing.injective O E) (by rw [map_natCast, map_zero]; exact h0)
      have hyN : (N : O) • y = 0 := by
        rw [Nat.cast_smul_eq_nsmul]
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard y)
      calc e ⊗ₜ[O] y
          = (e * (N : E)⁻¹ * (N : E)) ⊗ₜ[O] y := by
            rw [mul_assoc, inv_mul_cancel₀ hNE_ne, mul_one]
        _ = (e * (N : E)⁻¹) ⊗ₜ[O] ((N : O) • y) := by
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, map_natCast,
              mul_comm (N : E)]
        _ = 0 := by rw [hyN, TensorProduct.tmul_zero]
    exact (hzero u).trans (hzero v).symm
  rw [Subsingleton.elim w 0, map_zero]

/-- **Uniform Iwasawa rank bound**: for any finitely generated `O⟦X⟧`-module `Y` over a complete
discrete valuation ring `O` of characteristic `0` with finite residue field and fraction field `E`,
the `E`-dimension of `E ⊗[O] Y[(1 + X) ^ p ^ r - 1]` is uniformly bounded across all `r : ℕ`. -/
theorem exists_uniform_finrank_torsionBy_one_add_X_pow {O E : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
    [Field E] [Algebra O E] [IsFractionRing O E]
    (p : ℕ) [hp : Fact p.Prime] {ϖ : O} (hϖ : Irreducible ϖ)
    (Y : Type*) [AddCommGroup Y] [Module O⟦X⟧ Y] [Module O Y] [IsScalarTower O O⟦X⟧ Y]
    [Module.Finite O⟦X⟧ Y] :
    ∃ C₀ : ℕ, ∀ r : ℕ,
      Module.finrank E (E ⊗[O]
        Submodule.torsionBy O⟦X⟧ Y ((1 + PowerSeries.X : O⟦X⟧) ^ p ^ r - 1)) ≤ C₀ := by
  obtain ⟨_, _, b, m, F, n, _, hF, f, hf⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary (O := O) (M := Y) hϖ
  let H_hor : Type _ :=
    ∀ j : Fin b, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}
  have _ : ∀ j : Fin b,
      Module.Finite O (O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}) := fun j ↦
    ((hF j).1.pow (n j)).isWeierstrassFactorizationAt.finite_quotient
  have _ : Module.Finite O H_hor := inferInstance
  have _ : Module.Finite E (E ⊗[O] H_hor) := inferInstance
  have _ : Finite (LinearMap.ker f) :=
    (TauCeti.Iwasawa.isPseudoNull_iff_finite
      (TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O))).mp hf.isPseudoNull_ker
  refine ⟨Module.finrank E (E ⊗[O] H_hor), fun r ↦ ?_⟩
  let ω : O⟦X⟧ := (1 + PowerSeries.X : O⟦X⟧) ^ p ^ r - 1
  have hω_ne : ω ≠ 0 := by
    have hmon := TauCeti.Polynomial.monic_one_add_X_pow_sub_one (R := O)
      (pow_ne_zero r hp.out.ne_zero)
    intro h0
    have hcoe : (((1 + Polynomial.X : O[X]) ^ p ^ r - 1 : O[X]) : O⟦X⟧) = 0 := by
      simpa [ω] using h0
    exact hmon.ne_zero (Polynomial.coe_eq_zero_iff.mp hcoe)
  let Tr := Submodule.torsionBy O⟦X⟧ Y ω
  let g : Tr →ₗ[O] H_hor :=
    { toFun := fun y ↦ (f y.1).2.2
      map_add' := fun x y ↦ by
        change (f (x.1 + y.1)).2.2 = (f x.1).2.2 + (f y.1).2.2
        rw [map_add]
        rfl
      map_smul' := fun c y ↦ by
        change (f (c • y.1)).2.2 = c • (f y.1).2.2
        rw [← algebraMap_smul O⟦X⟧ c y.1, map_smul]
        funext j
        exact algebraMap_smul O⟦X⟧ c ((f y.1).2.2 j) }
  have hker_g_sub : ∀ y ∈ LinearMap.ker g, y.1 ∈ LinearMap.ker f := fun y hy ↦ by
    rw [LinearMap.mem_ker]
    have hωf : ω • f y.1 = 0 := by
      rw [← map_smul, (Submodule.mem_torsionBy_iff _ _).mp y.2, map_zero]
    apply Prod.ext
    · funext k
      have h1 : ω * (f y.1).1 k = 0 := congrFun (congrArg Prod.fst hωf) k
      exact (mul_eq_zero.mp h1).resolve_left hω_ne
    · apply Prod.ext
      · funext i
        have h2 : ω • (f y.1).2.1 i = 0 := congrFun (congrArg (fun z ↦ z.2.1) hωf) i
        have hmem : (f y.1).2.1 i ∈
            Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}) ω := h2
        rw [PowerSeries.torsionBy_quotient_span_C_pow_one_add_X_pow_sub_one_eq_bot
          hϖ.prime (pow_ne_zero r hp.out.ne_zero) (m i), Submodule.mem_bot] at hmem
        exact hmem
      · exact LinearMap.mem_ker.mp hy
  have _ : Finite (LinearMap.ker g) := by
    let incl : LinearMap.ker g → LinearMap.ker f := fun y ↦ ⟨y.1.1, hker_g_sub y.1 y.2⟩
    have hincl_inj : Injective incl := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : LinearMap.ker f → Y) hxy))
    exact Finite.of_injective incl hincl_inj
  exact LinearMap.finrank_le_finrank_of_injective
    (injective_baseChange_of_finite_ker (O := O) (E := E) g)

end UniformTorsionRankBound

/-! ### 4. Linear-Algebra Tower Descent from Exponential Rank Growth -/

section TowerRankDescent

/-- If `E ⊗[O] H_r` grows at least as `p ^ r`, `desc_r : H_r⁺ → H_r` is surjective after tensoring
with `E`, and the cokernel of `lim← H_s⁺ → H_r⁺` has `E`-dimension uniformly bounded by `C₀`,
then there exists a corestriction-compatible family `z : ∀ r, H_r` with `z 0 = 0` and
`∃ r₀, ∀ n, (p ^ n) • z r₀ ≠ 0`. -/
theorem exists_nontorsion_zero_base_of_rank_growth {O E : Type*}
    [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CharZero O]
    [Field E] [Algebra O E] [IsFractionRing O E]
    (p : ℕ) [hp : Fact p.Prime]
    (H Hplus : ℕ → Type*)
    [∀ r, AddCommGroup (H r)] [∀ r, Module O (H r)] [∀ r, Module.Finite O (H r)]
    [∀ r, AddCommGroup (Hplus r)] [∀ r, Module O (Hplus r)] [∀ r, Module.Finite O (Hplus r)]
    (cor : ∀ r : ℕ, H (r + 1) →ₗ[O] H r)
    (corPlus : ∀ r : ℕ, Hplus (r + 1) →ₗ[O] Hplus r)
    (desc : ∀ r : ℕ, Hplus r →ₗ[O] H r)
    (hcomm : ∀ (r : ℕ) (x : Hplus (r + 1)), desc r (corPlus r x) = cor r (desc (r + 1) x))
    (hdesc_surj : ∀ r : ℕ, Surjective (LinearMap.lTensor E (desc r)))
    (hrank : ∀ r : ℕ, p ^ r ≤ Module.finrank E (E ⊗[O] H r))
    (C₀ : ℕ)
    (hcoker : ∀ r : ℕ,
      let ImPlus : Submodule O (Hplus r) :=
        { carrier := {x | ∃ z : ∀ s : ℕ, Hplus s, (∀ s, corPlus s (z (s + 1)) = z s) ∧ z r = x}
          zero_mem' := ⟨fun _ ↦ 0, fun s ↦ map_zero _, rfl⟩
          add_mem' := fun ⟨z₁, h₁, r₁⟩ ⟨z₂, h₂, r₂⟩ ↦
            ⟨fun s ↦ z₁ s + z₂ s, fun s ↦ by rw [map_add, h₁ s, h₂ s], congrArg₂ (· + ·) r₁ r₂⟩
          smul_mem' := fun c _ ⟨z, hz, hr⟩ ↦
            ⟨fun s ↦ c • z s, fun s ↦ by rw [map_smul, hz s], congrArg (c • ·) hr⟩ }
      Module.finrank E (E ⊗[O] (Hplus r ⧸ ImPlus)) ≤ C₀) :
    ∃ z : ∀ r : ℕ, H r,
      z 0 = 0 ∧ (∀ r : ℕ, cor r (z (r + 1)) = z r) ∧
      ∃ r₀ : ℕ, ∀ n : ℕ, (p ^ n) • z r₀ ≠ 0 := by
  let _ : Module.Flat O E := IsLocalization.flat E (nonZeroDivisors O)
  let D₀ := Module.finrank E (E ⊗[O] H 0)
  let r₀ := C₀ + D₀ + 1
  have hpr₀_gt : C₀ + D₀ < p ^ r₀ := lt_of_lt_of_le (by omega) (Nat.lt_pow_self hp.out.one_lt).le
  -- Iterated corestriction `corTo0 : H r₀ →ₗ[O] H 0`.
  let corTo0 : ∀ r : ℕ, H r →ₗ[O] H 0 := Nat.rec LinearMap.id fun r prev ↦ prev.comp (cor r)
  have hcorTo0_compat : ∀ (z : ∀ s, H s), (∀ s, cor s (z (s + 1)) = z s) →
      ∀ r : ℕ, corTo0 r (z r) = z 0 := fun z hz r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => exact (congrArg (corTo0 r) (hz r)).trans ih
  let ImPlus : Submodule O (Hplus r₀) :=
    { carrier := {x | ∃ z : ∀ s : ℕ, Hplus s, (∀ s, corPlus s (z (s + 1)) = z s) ∧ z r₀ = x}
      zero_mem' := ⟨fun _ ↦ 0, fun s ↦ map_zero _, rfl⟩
      add_mem' := fun ⟨z₁, h₁, r₁⟩ ⟨z₂, h₂, r₂⟩ ↦
        ⟨fun s ↦ z₁ s + z₂ s, fun s ↦ by rw [map_add, h₁ s, h₂ s], congrArg₂ (· + ·) r₁ r₂⟩
      smul_mem' := fun c _ ⟨z, hz, hr⟩ ↦
        ⟨fun s ↦ c • z s, fun s ↦ by rw [map_smul, hz s], congrArg (c • ·) hr⟩ }
  -- Image `W ⊆ E ⊗[O] H r₀` of `E ⊗[O] ImPlus` via `baseChange E (desc r₀ ∘ ImPlus.subtype)`.
  let iPlus : ImPlus →ₗ[O] Hplus r₀ := ImPlus.subtype
  let fMap : E ⊗[O] ImPlus →ₗ[E] E ⊗[O] H r₀ :=
    LinearMap.baseChange E ((desc r₀).comp iPlus)
  let W : Submodule E (E ⊗[O] H r₀) := LinearMap.range fMap
  -- Codimension of `W` in `E ⊗[O] H r₀` is at most `C₀`.
  have hcodim : Module.finrank E ((E ⊗[O] H r₀) ⧸ W) ≤ C₀ := by
    let descE : E ⊗[O] Hplus r₀ →ₗ[E] E ⊗[O] H r₀ := LinearMap.baseChange E (desc r₀)
    have hdescE_surj : Surjective descE := hdesc_surj r₀
    let compQ : E ⊗[O] Hplus r₀ →ₗ[E] (E ⊗[O] H r₀) ⧸ W := W.mkQ.comp descE
    have hcompQ_surj : Surjective compQ := (Submodule.mkQ_surjective W).comp hdescE_surj
    have hexact_im : Function.Exact iPlus ImPlus.mkQ := fun x ↦ by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
    have hq_exact : Function.Exact (LinearMap.lTensor E iPlus)
        (LinearMap.lTensor E ImPlus.mkQ) :=
      Module.Flat.lTensor_exact E hexact_im
    have hq_surj : Surjective (LinearMap.baseChange E ImPlus.mkQ) :=
      LinearMap.lTensor_surjective E (Submodule.mkQ_surjective ImPlus)
    have hker_le : LinearMap.ker (LinearMap.baseChange E ImPlus.mkQ) ≤ LinearMap.ker compQ := by
      intro x hx
      obtain ⟨y, rfl⟩ := (hq_exact x).mp hx
      rw [LinearMap.mem_ker]
      change W.mkQ (descE (LinearMap.baseChange E iPlus y)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨y, ?_⟩
      change LinearMap.baseChange E ((desc r₀).comp iPlus) y = _
      rw [LinearMap.baseChange_comp]
      rfl
    let eQ := (LinearMap.baseChange E ImPlus.mkQ).quotKerEquivOfSurjective hq_surj
    let factor : E ⊗[O] (Hplus r₀ ⧸ ImPlus) →ₗ[E] (E ⊗[O] H r₀) ⧸ W :=
      (Submodule.liftQ _ compQ hker_le).comp eQ.symm.toLinearMap
    have hfactor_surj : Surjective factor := by
      intro q
      obtain ⟨x, rfl⟩ := hcompQ_surj q
      refine ⟨LinearMap.baseChange E ImPlus.mkQ x, ?_⟩
      have heq : eQ.symm (LinearMap.baseChange E ImPlus.mkQ x) = Submodule.Quotient.mk x := by
        apply eQ.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      change Submodule.liftQ _ compQ hker_le (eQ.symm (LinearMap.baseChange E ImPlus.mkQ x)) = _
      rw [heq]
      rfl
    exact (LinearMap.finrank_le_finrank_of_surjective hfactor_surj).trans (hcoker r₀)
  -- Therefore `D₀ < finrank E W`, so `ker(corTo0_E|_W)` contains a nonzero vector `w`.
  have hdimW : D₀ < Module.finrank E W := by
    have hadd := Submodule.finrank_quotient_add_finrank W
    have hge := hrank r₀
    omega
  let corE : W →ₗ[E] E ⊗[O] H 0 := (LinearMap.baseChange E (corTo0 r₀)).comp W.subtype
  have hnotinj : ¬ Injective corE := fun hinj ↦
    not_le_of_gt hdimW (LinearMap.finrank_le_finrank_of_injective hinj)
  rw [Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨u, v, huv, hne⟩ := hnotinj
  let w : E ⊗[O] H r₀ := (u - v).1
  have hwW : w ∈ W := (u - v).2
  have hw_ker : LinearMap.baseChange E (corTo0 r₀) w = 0 := by
    have hadd : corE (u - v) + corE v = corE u :=
      (corE.map_add (u - v) v).symm.trans (congrArg corE (sub_add_cancel u v))
    have h0 : corE (u - v) + corE v = 0 + corE v := by rw [hadd, huv, zero_add]
    exact add_right_cancel h0
  have hw0 : w ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (Subtype.ext h0))
  -- Lift `w` to `v ∈ E ⊗[O] ImPlus`, clear denominators in `O` to obtain `x ∈ ImPlus`.
  obtain ⟨v, hv⟩ := hwW
  have hv_clear : ∃ (a : O) (x : ImPlus),
      a ≠ 0 ∧ (algebraMap O E a) • v = (1 : E) ⊗ₜ[O] x := by
    refine TensorProduct.inductionOn v (fun e x ↦ ?_)
      (fun v₁ v₂ ⟨a₁, x₁, ha₁, h₁⟩ ⟨a₂, x₂, ha₂, h₂⟩ ↦ ?_)
    · obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors O) e
      refine ⟨d.1, n • x, nonZeroDivisors.ne_zero d.2, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm (algebraMap O E d.1), hnd,
        ← mul_one (algebraMap O E n), ← Algebra.smul_def (R := O), TensorProduct.smul_tmul]
    · refine ⟨a₁ * a₂, a₂ • x₁ + a₁ • x₂, mul_ne_zero ha₁ ha₂, ?_⟩
      rw [map_mul, smul_add, TensorProduct.tmul_add,
        mul_comm (algebraMap O E a₁) (algebraMap O E a₂), mul_smul, h₁,
        mul_comm (algebraMap O E a₂) (algebraMap O E a₁), mul_smul, h₂,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
        mul_one, mul_one, ← mul_one (algebraMap O E a₂), ← mul_one (algebraMap O E a₁),
        ← Algebra.smul_def (R := O), ← Algebra.smul_def (R := O),
        TensorProduct.smul_tmul, TensorProduct.smul_tmul]
  obtain ⟨a, x, ha_ne, hax⟩ := hv_clear
  obtain ⟨zPlus, hzPlus_cor, hzPlus_r₀⟩ := x.2
  let zRaw : ∀ r : ℕ, H r := fun r ↦ desc r (zPlus r)
  have hzRaw_cor : ∀ r : ℕ, cor r (zRaw (r + 1)) = zRaw r := fun r ↦ by
    dsimp only [zRaw]
    rw [← hcomm r (zPlus (r + 1)), hzPlus_cor r]
  have hzRaw_r₀ : (1 : E) ⊗ₜ[O] zRaw r₀ = (algebraMap O E a) • w := by
    have h1 := congrArg fMap hax
    rw [map_smul, hv] at h1
    refine Eq.trans ?_ h1.symm
    change (1 : E) ⊗ₜ[O] desc r₀ (zPlus r₀) = (1 : E) ⊗ₜ[O] desc r₀ x.1
    rw [hzPlus_r₀]
  have hzRaw_0_tmul : (1 : E) ⊗ₜ[O] zRaw 0 = 0 := by
    rw [← hcorTo0_compat zRaw hzRaw_cor r₀]
    change LinearMap.baseChange E (corTo0 r₀) ((1 : E) ⊗ₜ[O] zRaw r₀) = 0
    rw [hzRaw_r₀, map_smul, hw_ker, smul_zero]
  -- Since `H 0` is `O`-finite over a PID `O`, `1 ⊗ zRaw 0 = 0` implies `zRaw 0` is `O`-torsion.
  have hzRaw_0_tors : ∃ c : O, c ≠ 0 ∧ c • zRaw 0 = 0 := by
    let T0 := Submodule.torsion O (H 0)
    let Q0 := H 0 ⧸ T0
    have _ : Module.Finite O Q0 := Module.Finite.of_surjective T0.mkQ (Submodule.mkQ_surjective T0)
    have _ : Module.IsTorsionFree O Q0 := Submodule.QuotientTorsion.instIsTorsionFree
    obtain ⟨m0, bQ0⟩ : Σ m0 : ℕ, Basis (Fin m0) O Q0 := Module.basisOfFiniteTypeTorsionFree'
    have hQ0_zero : (1 : E) ⊗ₜ[O] T0.mkQ (zRaw 0) = 0 := by
      have h1 := congrArg (LinearMap.baseChange E T0.mkQ) hzRaw_0_tmul
      simpa using h1
    have hq0 : T0.mkQ (zRaw 0) = 0 := by
      apply bQ0.repr.injective
      ext i
      have hcoord := congrArg (fun u ↦ (bQ0.baseChange E).repr u i) hQ0_zero
      rw [map_zero, Finsupp.zero_apply] at hcoord
      have hbc : (bQ0.baseChange E).repr ((1 : E) ⊗ₜ[O] T0.mkQ (zRaw 0)) i =
          algebraMap O E (bQ0.repr (T0.mkQ (zRaw 0)) i) := by
        rw [Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
      rw [hbc] at hcoord
      rw [map_zero, Finsupp.zero_apply]
      exact (IsFractionRing.injective O E) (hcoord.trans (map_zero (algebraMap O E)).symm)
    have hmem : zRaw 0 ∈ T0 := (Submodule.Quotient.mk_eq_zero T0).mp hq0
    obtain ⟨⟨c, hc⟩, hcz⟩ := hmem
    exact ⟨c, nonZeroDivisors.ne_zero hc, hcz⟩
  obtain ⟨c, hc_ne, hc0⟩ := hzRaw_0_tors
  refine ⟨fun r ↦ c • zRaw r, hc0, fun r ↦ by rw [map_smul, hzRaw_cor r], r₀, fun n hn ↦ ?_⟩
  have htmul0 : (1 : E) ⊗ₜ[O] ((p ^ n) • (c • zRaw r₀)) = 0 := by rw [hn, TensorProduct.tmul_zero]
  have htmul_eq : (1 : E) ⊗ₜ[O] ((p ^ n) • (c • zRaw r₀)) =
      (algebraMap O E ((p : O) ^ n * c * a)) • w := by
    rw [← Nat.cast_smul_eq_nsmul O, Nat.cast_pow, ← mul_smul, TensorProduct.tmul_smul, hzRaw_r₀,
      ← algebraMap_smul E, smul_smul, ← map_mul]
  rw [htmul_eq] at htmul0
  have hsc_ne : algebraMap O E ((p : O) ^ n * c * a) ≠ 0 := by
    intro h0
    have hO0 : (p : O) ^ n * c * a = 0 :=
      (IsFractionRing.injective O E) (h0.trans (map_zero _).symm)
    have hpO_ne : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero n hpO_ne) hc_ne) ha_ne hO0
  exact hw0 ((smul_eq_zero.mp htmul0).resolve_left hsc_ne)

end TowerRankDescent

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
