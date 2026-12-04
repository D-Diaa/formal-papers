/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import PaperLib.AlgebraicGeometry.EtaleCohomology.NewtonChernFormula
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.UniversalGlChern

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.FiniteFieldChern
public import PaperLib.NumberTheory.Iwasawa.SouleChern.TwistCorestriction

/-!
# Grothendieck Splitting Principle, Flag-Bundle Leray–Hirsch Basis, and Non-Degenerate Bott Descent

Following A. Grothendieck (*Bull. Soc. Math. France* **86** (1958), 137–154), C. Soulé
(*Invent. Math.* **55** (1979), 251–295, §II), H. Gillet (*Adv. Math.* **40** (1981), 203–289, §2),
and C. A. Weibel (*The K-Book*, GSM **145**, AMS, 2013, Ch. V §11), this module develops the
division-free flag-bundle splitting algebra underlying universal higher-weight (`i ≥ 3`) étale
`GL_N` Chern classes:

1. **Universal Grothendieck Monic Chern Relation & Flag-Bundle Leray–Hirsch Basis**
   (`grothendieck_monic_chern_relation`, `flagLerayHirschBasis`, `flagLerayRetract`):
   over ANY commutative ring `R` and ANY rank `N` (including `r ∣ N!` in `ZMod (r ^ m)` with zero
   division by `N!`), proves that `MvPolynomial (Fin N) R` is a free module of rank `N!` over
   `MvPolynomial.symmetricSubalgebra (Fin N) R` with explicit staircase monomial basis
   `∏ j : Fin N, X j ^ (e j).val` (`e j < N - j`), yielding an `S_N`-linear projection-formula
   retraction `flagLerayRetract` and unique universal splitting-principle Chern descent.
2. **Newton–Adams Power-Sum Additivity & Universal Reduced-Bott Cartan Formula**
   (`univEtaleNewton`, `univEtaleNewton_eq_sum_pow`, `univEtaleNewton_whitney`,
   `dualNumber_reducedBott_chern`, `dualNumber_reducedBott_univChern`):
   connects `univEtaleChern` to `NewtonChernFormula.newtonPoly` for all weights `i ≥ 1` (including
   all `i ≥ 3`), establishing power-sum splitting, Whitney additivity, stabilization, modulus
   reduction, primitive collapse `N_i(c) = (-1)^(i-1) i c_i`, and the exact reduced-Bott expansion
   in `DualNumber (EtaleGlCohomRing χ m N)`.
3. **Non-Degenerate `GradedDualBottChernSplitting` Constructor from Flag-Split Chern Systems**
   (`gradedDualBottChernSplittingOfFlagSplit`, `gradedDualBottChernSplittingOfFlagSplit_ev_inl`):
   builds a genuinely non-degenerate `EtaleBicomplexCocycle.GradedDualBottChernSplitting` from any
   flag-split higher-weight Chern system (explicitly preserving non-vanishing on `inl a₀`, in
   contrast with `cartanBottChernSplitting_ev_eq_zero`), plus concrete ground witnesses (`N = 3, 4`
   over `ZMod 9` and `ZMod 25`, Newton formulas `N_3, N_4`) and sharpness boundaries.
-/

public noncomputable section

open AlgebraicGeometry.EtaleCohomology.NewtonChernFormula AlgebraicTopology
open Function MvPolynomial NumberField Polynomial
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
  TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChern.TwistCorestriction
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.FiniteFieldChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlChernBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.UniversalGlChern
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SplittingPrincipleChern

open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.ModPowTateTwist in
attribute [local instance] instAddCommGroup instTopologicalSpace instDiscreteTopology
  instIsTopologicalAddGroup ModPowTateTwist.instFinite instSMulPadicInt instModulePadicInt
  instContinuousSMulPadicInt instSMulG instDistribMulActionG instSMulCommClassGPadicInt
  instContinuousSMulG

/-! ### 1. Grothendieck Monic Chern Relation & Flag-Bundle Leray–Hirsch Basis -/

section FlagLerayHirsch

/-- Staircase multi-index set `{(e_0, …, e_{N-1}) | e_j < N - j}` of cardinality `N!` indexing
the Grothendieck–Borel–Hirzebruch Leray–Hirsch flag-bundle basis
(`\label{def:sct-spc-staircase}`). -/
@[expose] def StaircaseExp (N : ℕ) : Type :=
  ∀ j : Fin N, Fin (N - j.val)

instance instFintypeStaircaseExp (N : ℕ) : Fintype (StaircaseExp N) :=
  inferInstanceAs (Fintype (∀ j : Fin N, Fin (N - j.val)))

instance instDecidableEqStaircaseExp (N : ℕ) : DecidableEq (StaircaseExp N) :=
  inferInstanceAs (DecidableEq (∀ j : Fin N, Fin (N - j.val)))

/-- Cardinality of the staircase index set equals `N!` (`\label{lem:sct-spc-staircase-card}`). -/
theorem card_staircaseExp (N : ℕ) : Fintype.card (StaircaseExp N) = N.factorial := by
  induction N with
  | zero =>
    change Fintype.card (∀ j : Fin 0, Fin (0 - j.val)) = 1
    simp
  | succ N ih =>
    change Fintype.card (∀ j : Fin (N + 1), Fin (N + 1 - j.val)) = (N + 1).factorial
    rw [Fintype.card_pi, Fin.prod_univ_succ, Nat.factorial_succ]
    simp only [Fintype.card_fin]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    congr 1
    change Fintype.card (∀ j : Fin N, Fin (N - j.val)) = N.factorial at ih
    rw [Fintype.card_pi] at ih
    simpa only [Fintype.card_fin] using ih

/-- Staircase monomial `∏ j : Fin N, X j ^ (e j).val` in `MvPolynomial (Fin N) R`
(`\label{def:sct-spc-staircase}`). -/
@[expose] def flagStaircaseMonomial (R : Type*) [CommRing R] (N : ℕ) (e : StaircaseExp N) :
    MvPolynomial (Fin N) R :=
  ∏ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) R) ^ (e j).val

/-- Zero staircase exponent `(0, …, 0)` (`\label{def:sct-spc-staircase}`). -/
@[expose] def zeroStaircaseExp (N : ℕ) : StaircaseExp N :=
  fun j ↦ ⟨0, Nat.sub_pos_of_lt j.isLt⟩

@[simp] theorem flagStaircaseMonomial_zero (R : Type*) [CommRing R] (N : ℕ) :
    flagStaircaseMonomial R N (zeroStaircaseExp N) = 1 := by
  simp [flagStaircaseMonomial, zeroStaircaseExp]

private theorem chernClass_succ_rec {R : Type*} [CommRing R] {N : ℕ} (r : Fin (N + 1) → R)
    (k : ℕ) :
    AlgebraicTopology.chernClass r (k + 1) =
      r 0 * AlgebraicTopology.chernClass (fun j : Fin N ↦ r j.succ) k +
        AlgebraicTopology.chernClass (fun j : Fin N ↦ r j.succ) (k + 1) := by
  have hpoly : AlgebraicTopology.totalChernPoly r =
      (1 + Polynomial.C (r 0) * Polynomial.X) *
        AlgebraicTopology.totalChernPoly (fun j : Fin N ↦ r j.succ) := by
    rw [AlgebraicTopology.totalChernPoly_def, AlgebraicTopology.totalChernPoly_def,
      Fin.prod_univ_succ]
  rw [AlgebraicTopology.chernClass_def, AlgebraicTopology.chernClass_def,
    AlgebraicTopology.chernClass_def, hpoly, add_mul, one_mul, mul_assoc,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  ring

private theorem prod_X_sub_C_eq_sum_esymm {R : Type*} [CommRing R] (N : ℕ)
    (r : Fin N → R) :
    (∏ j : Fin N, (Polynomial.X - Polynomial.C (r j))) =
      ∑ k : Fin (N + 1),
        Polynomial.C ((-1 : R) ^ k.val * AlgebraicTopology.chernClass r k.val) *
          Polynomial.X ^ (N - k.val) := by
  induction N with
  | zero =>
    simp [AlgebraicTopology.chernClass_zero]
  | succ N ih =>
    let r' : Fin N → R := fun j ↦ r j.succ
    have hsplit : (∏ j : Fin (N + 1), (Polynomial.X - Polynomial.C (r j))) =
        (Polynomial.X - Polynomial.C (r 0)) * (∏ j : Fin N, (Polynomial.X - Polynomial.C (r' j))) :=
      Fin.prod_univ_succ _
    rw [hsplit, ih r', sub_mul, Finset.mul_sum, Finset.mul_sum]
    have hch : ∀ k : ℕ, AlgebraicTopology.chernClass r (k + 1) =
        r 0 * AlgebraicTopology.chernClass r' k + AlgebraicTopology.chernClass r' (k + 1) :=
      chernClass_succ_rec r
    have hterm1 : (∑ k : Fin (N + 1),
          Polynomial.X * (Polynomial.C ((-1 : R) ^ k.val * AlgebraicTopology.chernClass r' k.val) *
            Polynomial.X ^ (N - k.val))) =
        Polynomial.X ^ (N + 1) + ∑ k : Fin N,
          Polynomial.C ((-1 : R) ^ (k.val + 1) * AlgebraicTopology.chernClass r' (k.val + 1)) *
            Polynomial.X ^ (N - k.val) := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [Fin.val_zero, pow_zero, AlgebraicTopology.chernClass_zero, mul_one, map_one,
          one_mul, Nat.sub_zero, pow_succ']
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpow : Polynomial.X * (Polynomial.X : Polynomial R) ^ (N - (k.val + 1)) =
            Polynomial.X ^ (N - k.val) := by
          rw [← pow_succ', show N - (k.val + 1) + 1 = N - k.val by omega]
        calc Polynomial.X * (Polynomial.C ((-1 : R) ^ (k.val + 1) *
                AlgebraicTopology.chernClass r' (k.val + 1)) *
                Polynomial.X ^ (N - (k.val + 1)))
            = Polynomial.C ((-1 : R) ^ (k.val + 1) * AlgebraicTopology.chernClass r' (k.val + 1)) *
                (Polynomial.X * Polynomial.X ^ (N - (k.val + 1))) := by ring
          _ = Polynomial.C ((-1 : R) ^ (k.val + 1) * AlgebraicTopology.chernClass r' (k.val + 1)) *
                Polynomial.X ^ (N - k.val) := by rw [hpow]
    have hterm2 : (∑ k : Fin (N + 1),
          Polynomial.C (r 0) * (Polynomial.C ((-1 : R) ^ k.val *
            AlgebraicTopology.chernClass r' k.val) * Polynomial.X ^ (N - k.val))) =
        (∑ k : Fin N,
          Polynomial.C ((-1 : R) ^ k.val * (r 0 * AlgebraicTopology.chernClass r' k.val)) *
            Polynomial.X ^ (N - k.val)) +
        Polynomial.C ((-1 : R) ^ N * (r 0 * AlgebraicTopology.chernClass r' N)) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_castSucc]
        rw [← mul_assoc, ← map_mul]
        congr 2
        ring
      · rw [Fin.val_last, Nat.sub_self, pow_zero, mul_one, ← map_mul]
        congr 1
        ring
    rw [hterm1, hterm2]
    have hRHS0 : Polynomial.C ((-1 : R) ^ (0 : Fin (N + 2)).val *
        AlgebraicTopology.chernClass r (0 : Fin (N + 2)).val) *
        Polynomial.X ^ (N + 1 - (0 : Fin (N + 2)).val) = Polynomial.X ^ (N + 1) := by
      simp [AlgebraicTopology.chernClass_zero]
    have hRHSL : Polynomial.C ((-1 : R) ^ (Fin.last (N + 1)).val *
        AlgebraicTopology.chernClass r (Fin.last (N + 1)).val) *
        Polynomial.X ^ (N + 1 - (Fin.last (N + 1)).val) =
        -Polynomial.C ((-1 : R) ^ N * (r 0 * AlgebraicTopology.chernClass r' N)) := by
      rw [Fin.val_last, Nat.sub_self, pow_zero, mul_one, hch N,
        AlgebraicTopology.chernClass_eq_zero_of_card_lt r' (k := N + 1) (by simp),
        add_zero, ← map_neg]
      congr 1
      rw [pow_succ]
      ring
    have hRHSmid : (∑ k : Fin N,
          Polynomial.C ((-1 : R) ^ (k.succ.castSucc : Fin (N + 2)).val *
            AlgebraicTopology.chernClass r (k.succ.castSucc : Fin (N + 2)).val) *
            Polynomial.X ^ (N + 1 - (k.succ.castSucc : Fin (N + 2)).val)) =
        (∑ k : Fin N,
          Polynomial.C ((-1 : R) ^ (k.val + 1) * AlgebraicTopology.chernClass r' (k.val + 1)) *
            Polynomial.X ^ (N - k.val)) -
        (∑ k : Fin N,
          Polynomial.C ((-1 : R) ^ k.val * (r 0 * AlgebraicTopology.chernClass r' k.val)) *
            Polynomial.X ^ (N - k.val)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      rw [hch k.val, ← sub_mul, ← map_sub]
      congr 2
      rw [pow_succ]
      ring
    have hsplitR : (∑ k : Fin (N + 2),
          Polynomial.C ((-1 : R) ^ k.val *
            AlgebraicTopology.chernClass r k.val) *
            Polynomial.X ^ (N + 1 - k.val)) =
        Polynomial.C ((-1 : R) ^ (0 : Fin (N + 2)).val *
          AlgebraicTopology.chernClass r (0 : Fin (N + 2)).val) *
          Polynomial.X ^ (N + 1 - (0 : Fin (N + 2)).val) +
        (∑ k : Fin N,
          Polynomial.C ((-1 : R) ^ (k.succ.castSucc : Fin (N + 2)).val *
            AlgebraicTopology.chernClass r (k.succ.castSucc : Fin (N + 2)).val) *
            Polynomial.X ^ (N + 1 - (k.succ.castSucc : Fin (N + 2)).val)) +
        Polynomial.C ((-1 : R) ^ (Fin.last (N + 1)).val *
          AlgebraicTopology.chernClass r (Fin.last (N + 1)).val) *
          Polynomial.X ^ (N + 1 - (Fin.last (N + 1)).val) := by
      rw [Fin.sum_univ_castSucc (n := N + 1), Fin.sum_univ_succ (n := N)]
      rfl
    rw [hsplitR, hRHS0, hRHSmid, hRHSL]
    abel

/-- **Universal Grothendieck Monic Chern Relation**: in `MvPolynomial (Fin N) R`, every Chern root
`X j` satisfies the monic degree-`N` Chern equation
`∑_{k=0}^N (-1)^k e_k(X_0, …, X_{N-1}) X_j^{N-k} = 0` (`\label{thm:sct-spc-grothendieck-rel}`). -/
theorem grothendieck_monic_chern_relation (R : Type*) [CommRing R] (N : ℕ) (j : Fin N) :
    ∑ k : Fin (N + 1),
      ((-1 : MvPolynomial (Fin N) R) ^ k.val * MvPolynomial.esymm (Fin N) R k.val) *
        (MvPolynomial.X j) ^ (N - k.val) = 0 := by
  have hprod := prod_X_sub_C_eq_sum_esymm N
    (fun i : Fin N ↦ (MvPolynomial.X i : MvPolynomial (Fin N) R))
  have heval := congrArg (Polynomial.evalRingHom (MvPolynomial.X j)) hprod
  rw [map_prod, map_sum] at heval
  have hzero : (∏ i : Fin N, Polynomial.evalRingHom (MvPolynomial.X j : MvPolynomial (Fin N) R)
      (Polynomial.X - Polynomial.C (MvPolynomial.X i))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self])
  rw [hzero] at heval
  symm
  refine heval.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, AlgebraicTopology.chernClass_X_eq_esymm]

/-- Specialization of the Grothendieck monic relation to `EtaleTorusCohomRing χ m N`
(`\label{thm:sct-spc-grothendieck-rel}`). -/
theorem grothendieck_monic_relation_etaleTorus {r : ℕ} [Fact r.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[r]ˣ) (m N : ℕ) (j : Fin N) :
    ∑ k : Fin (N + 1),
      ((-1 : EtaleTorusCohomRing χ m N) ^ k.val * (univChernClass χ m N k.val).1) *
        (MvPolynomial.X j) ^ (N - k.val) = 0 :=
  grothendieck_monic_chern_relation (TateEvenCohomRing χ m) N j

private theorem X_sub_X_mul_left_eq_zero {R : Type*} [CommRing R] {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) (P : MvPolynomial (Fin N) R)
    (h : ((MvPolynomial.X j : MvPolynomial (Fin N) R) - MvPolynomial.X i) * P = 0) : P = 0 := by
  let e := MvPolynomial.optionEquivLeft R {k : Fin N // k ≠ j}
  let σ : Option {k : Fin N // k ≠ j} ≃ Fin N :=
    { toFun := fun o ↦ match o with | none => j | some k => k.1
      invFun := fun k ↦ if hk : k = j then none else some ⟨k, hk⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some k => simp [k.2]
      right_inv := fun k ↦ by
        by_cases hk : k = j
        · simp [hk]
        · simp [hk] }
  let Φ : MvPolynomial (Fin N) R ≃ₐ[R] Polynomial (MvPolynomial {k : Fin N // k ≠ j} R) :=
    (MvPolynomial.renameEquiv R σ.symm).trans e
  have hXj : Φ (MvPolynomial.X j) = Polynomial.X := by
    simp [Φ, σ, e, MvPolynomial.optionEquivLeft_X_none]
  have hXi : Φ (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X ⟨i, hij⟩) := by
    simp [Φ, σ, hij, e, MvPolynomial.optionEquivLeft_X_some]
  have hΦ := congrArg Φ h
  rw [map_mul, map_sub, map_zero, hXj, hXi] at hΦ
  have hmon : (Polynomial.X - Polynomial.C (MvPolynomial.X ⟨i, hij⟩) :
      Polynomial (MvPolynomial {k : Fin N // k ≠ j} R)).Monic :=
    Polynomial.monic_X_sub_C _
  have hP0 : Φ P = 0 := (hmon.mul_right_eq_zero_iff).mp hΦ
  exact Φ.injective (hP0.trans (map_zero Φ).symm)

private theorem symm_X_zero_pow_linearIndependent (R : Type*) [CommRing R] (N : ℕ)
    (a : Fin (N + 1) → MvPolynomial.symmetricSubalgebra (Fin (N + 1)) R)
    (h : ∑ d : Fin (N + 1), (a d).1 * (MvPolynomial.X (0 : Fin (N + 1))) ^ d.val = 0) :
    ∀ d : Fin (N + 1), a d = 0 := by
  by_cases hNontriv : Nontrivial R
  swap
  · rw [not_nontrivial_iff_subsingleton] at hNontriv
    intro d
    exact Subsingleton.elim _ _
  let A := MvPolynomial (Fin (N + 1)) R
  let P : Polynomial A := ∑ d : Fin (N + 1), Polynomial.C (a d).1 * Polynomial.X ^ d.val
  have hroot : ∀ j : Fin (N + 1), P.eval (MvPolynomial.X j) = 0 := fun j ↦ by
    have hsw := congrArg (MvPolynomial.rename (Equiv.swap (0 : Fin (N + 1)) j)) h
    rw [map_sum, map_zero] at hsw
    change (Polynomial.evalRingHom (MvPolynomial.X j)) P = 0
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun d _ ↦ ?_) hsw
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
      map_mul, map_pow, MvPolynomial.rename_X, Equiv.swap_apply_left, (a d).2 _]
  have hdvd : ∀ k : ℕ, k ≤ N + 1 →
      (∏ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ i.val < k),
        (Polynomial.X - Polynomial.C (MvPolynomial.X i))) ∣ P := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty]
      exact one_dvd P
    | succ k ih =>
      intro hk
      obtain ⟨Q, hQ⟩ := ih (by omega)
      let jk : Fin (N + 1) := ⟨k, by omega⟩
      have hfil : Finset.univ.filter (fun i : Fin (N + 1) ↦ i.val < k + 1) =
          insert jk (Finset.univ.filter (fun i : Fin (N + 1) ↦ i.val < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jk]
        constructor
        · intro hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt)
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt hlt
      have hnot : jk ∉ Finset.univ.filter (fun i : Fin (N + 1) ↦ i.val < k) := by
        simp [jk]
      have hQeval : Q.eval (MvPolynomial.X jk) = 0 := by
        have hpe := congrArg (Polynomial.eval (MvPolynomial.X jk)) hQ
        rw [hroot jk, Polynomial.eval_mul, Polynomial.eval_prod] at hpe
        have hrec : ∀ s : Finset (Fin (N + 1)), (∀ i ∈ s, i ≠ jk) →
            (∏ i ∈ s, (MvPolynomial.X jk - MvPolynomial.X i : A)) * Q.eval (MvPolynomial.X jk) = 0 →
            Q.eval (MvPolynomial.X jk) = 0 := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty =>
            intro _ h1
            simpa using h1
          | insert x s hx ihs =>
            intro hne hmul
            rw [Finset.prod_insert hx, mul_assoc] at hmul
            exact ihs (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))
              (X_sub_X_mul_left_eq_zero (hne x (Finset.mem_insert_self x s)) _ hmul)
        refine hrec (Finset.univ.filter fun i : Fin (N + 1) ↦ i.val < k)
          (fun i hi hEq ↦ ?_) ?_
        · have hlt : i.val < k := (Finset.mem_filter.mp hi).2
          have : i.val = k := congrArg Fin.val hEq
          omega
        · convert hpe.symm using 2
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp
      obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQeval
      rw [hfil, Finset.prod_insert hnot]
      refine ⟨Q', ?_⟩
      rw [hQ, hQ']
      ring
  obtain ⟨Q, hQ⟩ := hdvd (N + 1) (le_refl (N + 1))
  have hall : Finset.univ.filter (fun i : Fin (N + 1) ↦ i.val < N + 1) = Finset.univ := by
    ext i
    exact ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, i.isLt⟩⟩
  rw [hall] at hQ
  set D : Polynomial A := ∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (MvPolynomial.X i))
  have hD_mon : D.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hD_deg : D.natDegree = N + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hP_zero : P = 0 := by
    by_contra hPne
    have hQne : Q ≠ 0 := fun hQ0 ↦ hPne (by rw [hQ, hQ0, mul_zero])
    have hdeg_ge : N + 1 ≤ P.natDegree := by
      rw [hQ, hD_mon.natDegree_mul' hQne, hD_deg]
      omega
    have hdeg_le : P.natDegree ≤ N := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le N, fun d _ ↦ ?_⟩
      exact (Polynomial.natDegree_C_mul_X_pow_le (a d).1 d.val).trans (Nat.le_of_lt_succ d.isLt)
    omega
  intro d
  apply Subtype.ext
  have hcoeff := congrArg (fun q : Polynomial A ↦ q.coeff d.val) hP_zero
  rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply] at hcoeff
  have hterm : ∀ k : Fin (N + 1),
      (Polynomial.C (a k).1 * Polynomial.X ^ k.val).coeff d.val =
        if k = d then (a d).1 else 0 := fun k ↦ by
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hkd : d.val = k.val
    · have hkeq : k = d := Fin.ext hkd.symm
      subst hkeq
      simp
    · have hkne : k ≠ d := fun h ↦ hkd (congrArg Fin.val h).symm
      simp [hkd, hkne]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq'] at hcoeff
  simpa using hcoeff

private def splitStaircaseEquiv (N : ℕ) :
    StaircaseExp (N + 1) ≃ Fin (N + 1) × StaircaseExp N where
  toFun e :=
    (e 0, fun j ↦ ⟨(e j.succ).val, by
      have h := (e j.succ).isLt
      dsimp at h
      omega⟩)
  invFun p := fun j ↦ Fin.cases (motive := fun i : Fin (N + 1) ↦ Fin (N + 1 - i.val))
    (⟨p.1.val, by
      have h := p.1.isLt
      simp only [Fin.val_zero, Nat.sub_zero]
      exact h⟩)
    (fun k ↦ ⟨(p.2 k).val, by
      have h := (p.2 k).isLt
      simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      exact h⟩) j
  left_inv e := funext fun j ↦ by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · exact Fin.ext rfl
    · exact Fin.ext rfl
  right_inv p := Prod.ext (Fin.ext rfl) (funext fun _ ↦ Fin.ext rfl)

private theorem flagStaircaseMonomial_succ (R : Type*) [CommRing R] (N : ℕ)
    (d : Fin (N + 1)) (e' : StaircaseExp N) :
    flagStaircaseMonomial R (N + 1) ((splitStaircaseEquiv N).symm (d, e')) =
      (MvPolynomial.X (0 : Fin (N + 1))) ^ d.val *
        MvPolynomial.rename Fin.succ (flagStaircaseMonomial R N e') := by
  rw [flagStaircaseMonomial, Fin.prod_univ_succ, flagStaircaseMonomial, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_pow, MvPolynomial.rename_X]
  rfl

private theorem finSuccEquiv_coeff_symm {R : Type*} [CommRing R] (N : ℕ)
    (P : MvPolynomial (Fin (N + 1)) R)
    (hP : ∀ w : Equiv.Perm (Fin N),
      MvPolynomial.rename (Equiv.Perm.viaEmbedding w (Fin.succEmb N)) P = P) (m : ℕ) :
    ((MvPolynomial.finSuccEquiv R N P).coeff m).IsSymmetric := by
  intro w
  have hcomm : (MvPolynomial.finSuccEquiv R N).toAlgHom.comp
        (MvPolynomial.rename (Equiv.Perm.viaEmbedding w (Fin.succEmb N))) =
      (Polynomial.mapAlgHom (MvPolynomial.rename w)).comp
        (MvPolynomial.finSuccEquiv R N).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · have h0 : Equiv.Perm.viaEmbedding w (Fin.succEmb N) 0 = 0 :=
        Equiv.Perm.viaEmbedding_apply_of_notMem w (Fin.succEmb N) 0 (by
          rintro ⟨x, hx⟩
          exact Fin.succ_ne_zero x hx)
      simp [h0, MvPolynomial.finSuccEquiv_X_zero]
    · have hk : Equiv.Perm.viaEmbedding w (Fin.succEmb N) k.succ = (w k).succ :=
        Equiv.Perm.viaEmbedding_apply w (Fin.succEmb N) k
      simp [hk, MvPolynomial.finSuccEquiv_X_succ]
  have h1 := AlgHom.congr_fun hcomm P
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hP w] at h1
  have h2 := congrArg (fun q : Polynomial (MvPolynomial (Fin N) R) ↦ q.coeff m) h1.symm
  rw [Polynomial.coe_mapAlgHom, Polynomial.coeff_map] at h2
  exact h2

/-- **Linear Independence of the Flag-Bundle Staircase Basis** over ANY commutative ring `R` and ANY
rank `N` (including `r ∣ N!`, zero division by `N!`) (`\label{thm:sct-spc-leray-hirsch}`). -/
theorem flagStaircase_linearIndependent (R : Type*) [CommRing R] (N : ℕ) :
    LinearIndependent (MvPolynomial.symmetricSubalgebra (Fin N) R) (flagStaircaseMonomial R N) := by
  induction N with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro c hc e
    have h0 : e = zeroStaircaseExp 0 := funext fun j ↦ Fin.elim0 j
    subst h0
    rw [Finset.sum_eq_single (zeroStaircaseExp 0)] at hc
    · rw [flagStaircaseMonomial_zero] at hc
      exact Subtype.ext (by simpa [Algebra.smul_def] using hc)
    · intro x _ hne
      exact absurd (funext fun j ↦ Fin.elim0 j) hne
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  | succ N ih =>
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ∑ e' : StaircaseExp N,
        (∑ d : Fin (N + 1), (c ((splitStaircaseEquiv N).symm (d, e'))).1 *
          (MvPolynomial.X (0 : Fin (N + 1))) ^ d.val) *
          MvPolynomial.rename Fin.succ (flagStaircaseMonomial R N e') = 0 := by
      have h1 : (∑ e : StaircaseExp (N + 1),
            c e • flagStaircaseMonomial R (N + 1) e) =
          ∑ p : Fin (N + 1) × StaircaseExp N,
            (c ((splitStaircaseEquiv N).symm p)).1 *
              flagStaircaseMonomial R (N + 1) ((splitStaircaseEquiv N).symm p) := by
        refine (Fintype.sum_equiv (splitStaircaseEquiv N) _ _ fun e ↦ ?_)
        rw [Equiv.symm_apply_apply]
        rfl
      rw [h1, Fintype.sum_prod_type_right] at hc
      rw [← hc]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [flagStaircaseMonomial_succ, mul_assoc]
    let b : StaircaseExp N → MvPolynomial (Fin (N + 1)) R := fun e' ↦
      ∑ d : Fin (N + 1), (c ((splitStaircaseEquiv N).symm (d, e'))).1 *
        (MvPolynomial.X (0 : Fin (N + 1))) ^ d.val
    have hb_sym : ∀ (e' : StaircaseExp N) (w : Equiv.Perm (Fin N)),
        MvPolynomial.rename (Equiv.Perm.viaEmbedding w (Fin.succEmb N)) (b e') = b e' := by
      intro e' w
      simp only [b, map_sum, map_mul, map_pow, MvPolynomial.rename_X]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have h0 : Equiv.Perm.viaEmbedding w (Fin.succEmb N) 0 = 0 :=
        Equiv.Perm.viaEmbedding_apply_of_notMem w (Fin.succEmb N) 0 (by
          rintro ⟨x, hx⟩
          exact Fin.succ_ne_zero x hx)
      rw [h0, (c _).2 _]
    have hb_zero : ∀ e' : StaircaseExp N, b e' = 0 := by
      intro e'
      apply (MvPolynomial.finSuccEquiv R N).injective
      rw [map_zero, ← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff]
      set m := (MvPolynomial.finSuccEquiv R N (b e')).natDegree
      have hcoeff := congrArg (fun q : MvPolynomial (Fin (N + 1)) R ↦
        (MvPolynomial.finSuccEquiv R N q).coeff m) hsum
      rw [map_zero, Polynomial.coeff_zero, map_sum, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
      simp only [Polynomial.lcoeff_apply] at hcoeff
      have hterm : ∀ u : StaircaseExp N,
          (MvPolynomial.finSuccEquiv R N
            (b u * MvPolynomial.rename Fin.succ (flagStaircaseMonomial R N u))).coeff m =
            ((MvPolynomial.finSuccEquiv R N (b u)).coeff m) * flagStaircaseMonomial R N u := by
        intro u
        have hren : MvPolynomial.finSuccEquiv R N
            (MvPolynomial.rename Fin.succ (flagStaircaseMonomial R N u)) =
            Polynomial.C (flagStaircaseMonomial R N u) := by
          have hhom : (MvPolynomial.finSuccEquiv R N).toAlgHom.comp
              (MvPolynomial.rename (R := R) Fin.succ) = Polynomial.CAlgHom := by
            apply MvPolynomial.algHom_ext
            intro k
            simp [MvPolynomial.finSuccEquiv_X_succ]
          exact AlgHom.congr_fun hhom (flagStaircaseMonomial R N u)
        rw [map_mul, hren, Polynomial.coeff_mul_C]
      rw [Finset.sum_congr rfl fun u _ ↦ hterm u] at hcoeff
      have hlin := (Fintype.linearIndependent_iff.mp ih)
        (fun u ↦ ⟨(MvPolynomial.finSuccEquiv R N (b u)).coeff m,
          finSuccEquiv_coeff_symm N (b u) (hb_sym u) m⟩) hcoeff e'
      exact congrArg Subtype.val hlin
    intro e
    have hsplit : e = (splitStaircaseEquiv N).symm (splitStaircaseEquiv N e) :=
      ((splitStaircaseEquiv N).symm_apply_apply e).symm
    rw [hsplit]
    exact symm_X_zero_pow_linearIndependent R N
      (fun d ↦ c ((splitStaircaseEquiv N).symm (d, (splitStaircaseEquiv N e).2)))
      (hb_zero (splitStaircaseEquiv N e).2) (splitStaircaseEquiv N e).1

private theorem rename_succ_esymm_rec {R : Type*} [CommRing R] (N k : ℕ) :
    MvPolynomial.esymm (Fin (N + 1)) R (k + 1) =
      MvPolynomial.X (0 : Fin (N + 1)) *
        MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin N) R k) +
      MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin N) R (k + 1)) := by
  rw [← AlgebraicTopology.chernClass_X_eq_esymm, ← AlgebraicTopology.chernClass_X_eq_esymm,
    ← AlgebraicTopology.chernClass_X_eq_esymm]
  have hmap : ∀ d : ℕ, MvPolynomial.rename Fin.succ
      (AlgebraicTopology.chernClass
        (fun j : Fin N ↦ (MvPolynomial.X j : MvPolynomial (Fin N) R)) d) =
      AlgebraicTopology.chernClass
        (fun j : Fin N ↦ (MvPolynomial.X j.succ : MvPolynomial (Fin (N + 1)) R)) d := by
    intro d
    have h := AlgebraicTopology.map_chernClass
      (MvPolynomial.rename (R := R) Fin.succ).toRingHom
      (fun j : Fin N ↦ (MvPolynomial.X j : MvPolynomial (Fin N) R)) d
    have hf : (⇑(MvPolynomial.rename (R := R) Fin.succ) ∘
        fun j : Fin N ↦ (MvPolynomial.X j : MvPolynomial (Fin N) R)) =
        fun j : Fin N ↦ (MvPolynomial.X j.succ : MvPolynomial (Fin (N + 1)) R) :=
      funext fun j ↦ MvPolynomial.rename_X Fin.succ j
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf] using h
  rw [hmap k, hmap (k + 1)]
  exact chernClass_succ_rec
    (fun j : Fin (N + 1) ↦ (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) R)) k

/-- **Spanning of the Flag-Bundle Staircase Basis** over ANY commutative ring `R` and ANY rank `N`
(`\label{thm:sct-spc-leray-hirsch}`). -/
theorem flagStaircase_span (R : Type*) [CommRing R] (N : ℕ) :
    Submodule.span (MvPolynomial.symmetricSubalgebra (Fin N) R)
      (Set.range (flagStaircaseMonomial R N)) = ⊤ := by
  induction N with
  | zero =>
    rw [eq_top_iff]
    intro P _
    have hP : P = MvPolynomial.C (P.coeff 0) := by
      ext d
      have hd : d = 0 := Finsupp.ext fun j ↦ Fin.elim0 j
      subst hd
      simp
    have hsym : (MvPolynomial.C (P.coeff 0) : MvPolynomial (Fin 0) R).IsSymmetric :=
      MvPolynomial.IsSymmetric.C _
    have hmem : (⟨MvPolynomial.C (P.coeff 0), hsym⟩ :
        MvPolynomial.symmetricSubalgebra (Fin 0) R) •
          flagStaircaseMonomial R 0 (zeroStaircaseExp 0) ∈
        Submodule.span (MvPolynomial.symmetricSubalgebra (Fin 0) R)
          (Set.range (flagStaircaseMonomial R 0)) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨zeroStaircaseExp 0, rfl⟩)
    rw [flagStaircaseMonomial_zero] at hmem
    change MvPolynomial.C (P.coeff 0) * 1 ∈ _ at hmem
    rw [mul_one, ← hP] at hmem
    exact hmem
  | succ N ih =>
    let S := MvPolynomial.symmetricSubalgebra (Fin (N + 1)) R
    let X0 : MvPolynomial (Fin (N + 1)) R := MvPolynomial.X (0 : Fin (N + 1))
    let M0 : Submodule S (MvPolynomial (Fin (N + 1)) R) :=
      Submodule.span S (Set.range fun d : Fin (N + 1) ↦ X0 ^ d.val)
    have hpow_mem : ∀ m : ℕ, X0 ^ m ∈ M0 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        by_cases hm : m < N + 1
        · exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
        · have hge : N + 1 ≤ m := Nat.le_of_not_lt hm
          have hrel := grothendieck_monic_chern_relation R (N + 1) (0 : Fin (N + 1))
          rw [Fin.sum_univ_succ] at hrel
          simp only [Fin.val_zero, pow_zero, MvPolynomial.esymm_zero, mul_one, one_mul,
            Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub] at hrel
          have hX0N1 : X0 ^ (N + 1) =
              -∑ k : Fin (N + 1),
                ((-1 : MvPolynomial (Fin (N + 1)) R) ^ (k.val + 1) *
                  MvPolynomial.esymm (Fin (N + 1)) R (k.val + 1)) *
                  X0 ^ (N - k.val) :=
            eq_neg_of_add_eq_zero_left hrel
          have hm_eq : X0 ^ m = X0 ^ (m - (N + 1)) * X0 ^ (N + 1) := by
            rw [← pow_add, Nat.sub_add_cancel hge]
          rw [hm_eq, hX0N1, mul_neg, Finset.mul_sum]
          refine Submodule.neg_mem M0 (Submodule.sum_mem M0 fun k _ ↦ ?_)
          have hlt : m - (N + 1) + (N - k.val) < m := by omega
          have hterm : X0 ^ (m - (N + 1)) *
              (((-1 : MvPolynomial (Fin (N + 1)) R) ^ (k.val + 1) *
                MvPolynomial.esymm (Fin (N + 1)) R (k.val + 1)) * X0 ^ (N - k.val)) =
              (⟨(-1 : MvPolynomial (Fin (N + 1)) R) ^ (k.val + 1) *
                  MvPolynomial.esymm (Fin (N + 1)) R (k.val + 1),
                Subalgebra.mul_mem _
                  (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
                  (MvPolynomial.esymm_isSymmetric _ _ _)⟩ : S) •
                X0 ^ (m - (N + 1) + (N - k.val)) := by
            change _ = ((-1 : MvPolynomial (Fin (N + 1)) R) ^ (k.val + 1) *
              MvPolynomial.esymm (Fin (N + 1)) R (k.val + 1)) *
              X0 ^ (m - (N + 1) + (N - k.val))
            rw [pow_add]
            ring
          rw [hterm]
          exact Submodule.smul_mem M0 _ (ihm _ hlt)
    have hmul_mem : ∀ {a b : MvPolynomial (Fin (N + 1)) R}, a ∈ M0 → b ∈ M0 → a * b ∈ M0 := by
      intro a b ha hb
      refine Submodule.span_induction (p := fun x _ ↦ x * b ∈ M0) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨d₁, rfl⟩
        refine Submodule.span_induction (p := fun y _ ↦ X0 ^ d₁.val * y ∈ M0) ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨d₂, rfl⟩
          rw [← pow_add]
          exact hpow_mem (d₁.val + d₂.val)
        · rw [mul_zero]
          exact Submodule.zero_mem M0
        · intro x y _ _ hx hy
          rw [mul_add]
          exact Submodule.add_mem M0 hx hy
        · intro s x _ hx
          rw [Subalgebra.smul_def, smul_eq_mul, ← mul_assoc, mul_comm (X0 ^ d₁.val) s.1,
            mul_assoc]
          exact Submodule.smul_mem M0 s hx
      · rw [zero_mul]
        exact Submodule.zero_mem M0
      · intro x y _ _ hx hy
        rw [add_mul]
        exact Submodule.add_mem M0 hx hy
      · intro s x _ hx
        rw [Algebra.smul_def, mul_assoc]
        exact Submodule.smul_mem M0 s hx
    have htail_esymm :
        ∀ k : ℕ, MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin N) R k) ∈ M0 := by
      intro k
      induction k with
      | zero =>
        rw [MvPolynomial.esymm_zero, map_one]
        simpa using hpow_mem 0
      | succ k ihk =>
        have hrec := rename_succ_esymm_rec (R := R) N k
        have heq : MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin N) R (k + 1)) =
            MvPolynomial.esymm (Fin (N + 1)) R (k + 1) -
              X0 * MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin N) R k) :=
          eq_sub_of_add_eq' hrec.symm
        rw [heq]
        refine Submodule.sub_mem M0 ?_ (hmul_mem (by simpa using hpow_mem 1 : X0 ∈ M0) ihk)
        have h1 : MvPolynomial.esymm (Fin (N + 1)) R (k + 1) =
            (⟨MvPolynomial.esymm (Fin (N + 1)) R (k + 1),
              MvPolynomial.esymm_isSymmetric _ _ _⟩ :
              MvPolynomial.symmetricSubalgebra (Fin (N + 1)) R) • (X0 ^ 0) := by
          rw [Subalgebra.smul_def, smul_eq_mul, pow_zero, mul_one]
        rw [h1]
        exact Submodule.smul_mem M0 _ (hpow_mem 0)
    have htail_symm : ∀ s : MvPolynomial.symmetricSubalgebra (Fin N) R,
        MvPolynomial.rename Fin.succ s.1 ∈ M0 := by
      intro s
      obtain ⟨Q, rfl⟩ := (MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)).surjective s
      induction Q using MvPolynomial.induction_on with
      | C a =>
        have hC : ((MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N))
            (MvPolynomial.C a)).1 = MvPolynomial.C a := by
          simp [MvPolynomial.esymmAlgEquiv_apply]
        rw [hC, MvPolynomial.rename_C]
        have h1 : (MvPolynomial.C a : MvPolynomial (Fin (N + 1)) R) =
            (⟨MvPolynomial.C a, MvPolynomial.IsSymmetric.C a⟩ :
              MvPolynomial.symmetricSubalgebra (Fin (N + 1)) R) • (X0 ^ 0) := by
          rw [Subalgebra.smul_def, smul_eq_mul, pow_zero, mul_one]
        rw [h1]
        exact Submodule.smul_mem M0 _ (hpow_mem 0)
      | add p q hp hq =>
        rw [map_add, Subalgebra.coe_add, map_add]
        exact Submodule.add_mem M0 hp hq
      | mul_X p j hp =>
        rw [map_mul, Subalgebra.coe_mul, map_mul]
        refine hmul_mem hp ?_
        have hX : ((MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N))
            (MvPolynomial.X j)).1 = MvPolynomial.esymm (Fin N) R (j.val + 1) := by
          simp [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply]
        rw [hX]
        exact htail_esymm (j.val + 1)
    let target := Submodule.span S (Set.range (flagStaircaseMonomial R (N + 1)))
    have hM0_mul_stair : ∀ (a : MvPolynomial (Fin (N + 1)) R), a ∈ M0 → ∀ e' : StaircaseExp N,
        a * MvPolynomial.rename Fin.succ (flagStaircaseMonomial R N e') ∈ target := by
      intro a ha e'
      refine Submodule.span_induction
        (p := fun x _ ↦ x * MvPolynomial.rename Fin.succ (flagStaircaseMonomial R N e') ∈ target)
        ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨d, rfl⟩
        rw [← flagStaircaseMonomial_succ R N d e']
        exact Submodule.subset_span ⟨(splitStaircaseEquiv N).symm (d, e'), rfl⟩
      · rw [zero_mul]
        exact Submodule.zero_mem target
      · intro x y _ _ hx hy
        rw [add_mul]
        exact Submodule.add_mem target hx hy
      · intro s x _ hx
        rw [Algebra.smul_def, mul_assoc]
        exact Submodule.smul_mem target s hx
    rw [eq_top_iff]
    intro P _
    have hP : P = (MvPolynomial.finSuccEquiv R N).symm (MvPolynomial.finSuccEquiv R N P) :=
      ((MvPolynomial.finSuccEquiv R N).symm_apply_apply P).symm
    rw [hP]
    set Q := MvPolynomial.finSuccEquiv R N P
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact Submodule.add_mem target hp hq
    | monomial m a =>
      have hmon : (MvPolynomial.finSuccEquiv R N).symm (Polynomial.monomial m a) =
          MvPolynomial.rename Fin.succ a * X0 ^ m := by
        apply (MvPolynomial.finSuccEquiv R N).injective
        rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero,
          ← Polynomial.C_mul_X_pow_eq_monomial]
        congr 1
        have hhom : (MvPolynomial.finSuccEquiv R N).toAlgHom.comp
            (MvPolynomial.rename (R := R) Fin.succ) = Polynomial.CAlgHom := by
          apply MvPolynomial.algHom_ext
          intro k
          simp [MvPolynomial.finSuccEquiv_X_succ]
        exact (AlgHom.congr_fun hhom a).symm
      rw [hmon]
      have ha_mem : a ∈ Submodule.span (MvPolynomial.symmetricSubalgebra (Fin N) R)
          (Set.range (flagStaircaseMonomial R N)) := by
        rw [ih]
        trivial
      refine Submodule.span_induction
        (p := fun x _ ↦ MvPolynomial.rename Fin.succ x * X0 ^ m ∈ target) ?_ ?_ ?_ ?_ ha_mem
      · rintro _ ⟨e', rfl⟩
        rw [mul_comm]
        exact hM0_mul_stair (X0 ^ m) (hpow_mem m) e'
      · rw [map_zero, zero_mul]
        exact Submodule.zero_mem target
      · intro x y _ _ hx hy
        rw [map_add, add_mul]
        exact Submodule.add_mem target hx hy
      · intro s x _ hx
        have h1 : MvPolynomial.rename Fin.succ (s • x) * X0 ^ m =
            (MvPolynomial.rename Fin.succ s.1 * X0 ^ m) * MvPolynomial.rename Fin.succ x := by
          change MvPolynomial.rename Fin.succ (s.1 * x) * X0 ^ m = _
          rw [map_mul]
          ring
        rw [h1]
        have hmul_target : ∀ (u : MvPolynomial (Fin (N + 1)) R), u ∈ M0 →
            ∀ (v : MvPolynomial (Fin (N + 1)) R), v ∈ target → u * v ∈ target := by
          intro u hu v hv
          refine Submodule.span_induction (p := fun y _ ↦ u * y ∈ target) ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨e, rfl⟩
            have he := ((splitStaircaseEquiv N).symm_apply_apply e).symm
            rw [he, flagStaircaseMonomial_succ, ← mul_assoc]
            exact hM0_mul_stair (u * X0 ^ (splitStaircaseEquiv N e).1.val)
              (hmul_mem hu (hpow_mem _)) (splitStaircaseEquiv N e).2
          · rw [mul_zero]
            exact Submodule.zero_mem target
          · intro y₁ y₂ _ _ hy₁ hy₂
            rw [mul_add]
            exact Submodule.add_mem target hy₁ hy₂
          · intro t y _ hy
            rw [Subalgebra.smul_def, smul_eq_mul, ← mul_assoc, mul_comm u t.1, mul_assoc]
            exact Submodule.smul_mem target t hy
        have hx0 : MvPolynomial.rename Fin.succ x ∈ target := by
          have := hmul_target 1 (by simpa using hpow_mem 0)
          have hmem_x : x ∈ Submodule.span (MvPolynomial.symmetricSubalgebra (Fin N) R)
              (Set.range (flagStaircaseMonomial R N)) := by
            rw [ih]
            trivial
          refine Submodule.span_induction
            (p := fun y _ ↦ MvPolynomial.rename Fin.succ y ∈ target) ?_ ?_ ?_ ?_ hmem_x
          · rintro _ ⟨e', rfl⟩
            have h1' := hM0_mul_stair 1 (by simpa using hpow_mem 0) e'
            simpa only [one_mul] using h1'
          · rw [map_zero]
            exact Submodule.zero_mem target
          · intro y₁ y₂ _ _ hy₁ hy₂
            rw [map_add]
            exact Submodule.add_mem target hy₁ hy₂
          · intro t y _ hy
            change MvPolynomial.rename Fin.succ (t.1 * y) ∈ target
            rw [map_mul]
            exact hmul_target (MvPolynomial.rename Fin.succ t.1) (htail_symm t) _ hy
        exact hmul_target _ (hmul_mem (htail_symm s) (hpow_mem m)) _ hx0

/-- **Grothendieck–Borel–Hirzebruch Flag-Bundle Leray–Hirsch Free Module Basis** (division-free,
valid over ANY commutative ring `R` and ANY rank `N`, including `r ∣ N!`):
`MvPolynomial (Fin N) R` is a free `MvPolynomial.symmetricSubalgebra (Fin N) R`-module of rank
`N!` on the staircase monomials `flagStaircaseMonomial R N` (`\label{thm:sct-spc-leray-hirsch}`). -/
def flagLerayHirschBasis (R : Type*) [CommRing R] (N : ℕ) :
    Module.Basis (StaircaseExp N) (MvPolynomial.symmetricSubalgebra (Fin N) R)
      (MvPolynomial (Fin N) R) :=
  Module.Basis.mk (flagStaircase_linearIndependent R N) (by rw [flagStaircase_span])

/-- **`S_N`-Linear Flag-Bundle Projection-Formula Retraction (`flagLerayRetract`)**:
extracts the `0`-th Leray–Hirsch staircase coordinate, giving an
`MvPolynomial.symmetricSubalgebra (Fin N) R`-linear retraction `MvPolynomial (Fin N) R →ₗ[S_N] S_N`
(strictly strengthening `weylRetract` to full projection-formula `S_N`-linearity without dividing
by `N!`) (`\label{def:sct-spc-retract}`). -/
def flagLerayRetract (R : Type*) [CommRing R] (N : ℕ) :
    MvPolynomial (Fin N) R →ₗ[MvPolynomial.symmetricSubalgebra (Fin N) R]
      MvPolynomial.symmetricSubalgebra (Fin N) R :=
  (flagLerayHirschBasis R N).coord (zeroStaircaseExp N)

/-- Retraction and projection-formula properties of `flagLerayRetract`
(`\label{thm:sct-spc-retract}`). -/
theorem flagLerayRetract_properties (R : Type*) [CommRing R] (N : ℕ) :
    (∀ s : MvPolynomial.symmetricSubalgebra (Fin N) R, flagLerayRetract R N s.1 = s) ∧
    (∀ (s : MvPolynomial.symmetricSubalgebra (Fin N) R) (p : MvPolynomial (Fin N) R),
      flagLerayRetract R N (s.1 * p) = s * flagLerayRetract R N p) ∧
    (∀ e : StaircaseExp N, e ≠ zeroStaircaseExp N →
      flagLerayRetract R N (flagStaircaseMonomial R N e) = 0) := by
  have h1 : flagLerayRetract R N 1 = 1 := by
    rw [flagLerayRetract, ← flagStaircaseMonomial_zero R N]
    have hmk : flagStaircaseMonomial R N (zeroStaircaseExp N) =
        flagLerayHirschBasis R N (zeroStaircaseExp N) := by
      simp [flagLerayHirschBasis]
    rw [hmk, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  refine ⟨fun s ↦ ?_, fun s p ↦ ?_, fun e he ↦ ?_⟩
  · have hs : s.1 = s • (1 : MvPolynomial (Fin N) R) := by
      change s.1 = s.1 * 1
      rw [mul_one]
    rw [hs, map_smul, h1, smul_eq_mul, mul_one]
  · change flagLerayRetract R N (s • p) = s • flagLerayRetract R N p
    exact map_smul (flagLerayRetract R N) s p
  · rw [flagLerayRetract]
    have hmk : flagStaircaseMonomial R N e = flagLerayHirschBasis R N e := by
      simp [flagLerayHirschBasis]
    rw [hmk, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne he.symm]

/-- **Flag-Bundle Leray–Hirsch Basis for Universal Étale `GL_N` Cohomology**:
`EtaleTorusCohomRing χ m N` is a free `EtaleGlCohomRing χ m N`-module of rank `N!` for every
character `χ`, modulus `m`, and rank `N` (`\label{thm:sct-spc-etale-flag}`). -/
def etaleFlagLerayBasis {r : ℕ} [Fact r.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[r]ˣ) (m N : ℕ) :
    Module.Basis (StaircaseExp N) (EtaleGlCohomRing χ m N) (EtaleTorusCohomRing χ m N) :=
  flagLerayHirschBasis (TateEvenCohomRing χ m) N

/-- **Unique Universal Splitting-Principle Chern Descent**: if a ring homomorphism
`Φ : EtaleGlCohomRing χ m N →+* B` extends to `Ψ : EtaleTorusCohomRing χ m N →+* B` mapping
`X j ↦ L j`, then `Φ (univChernClass χ m N k) = AlgebraicTopology.chernClass L k` uniquely for
every weight `k ≥ 0` (including all `k ≥ 3`) (`\label{thm:sct-spc-unique-descent}`). -/
theorem unique_chern_descent_of_torus_agree {r : ℕ} [Fact r.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[r]ˣ) (m N : ℕ)
    {B : Type*} [CommRing B] (Φ : EtaleGlCohomRing χ m N →+* B)
    (Ψ : EtaleTorusCohomRing χ m N →+* B)
    (hext : ∀ s : EtaleGlCohomRing χ m N, Ψ s.1 = Φ s) (k : ℕ) :
    Φ (univChernClass χ m N k) =
      AlgebraicTopology.chernClass (fun j : Fin N ↦ Ψ (MvPolynomial.X j)) k := by
  rw [← hext (univChernClass χ m N k), AlgebraicTopology.chernClass_eq_sum_powersetCard]
  change Ψ (MvPolynomial.esymm (Fin N) (TateEvenCohomRing χ m) k) = _
  rw [MvPolynomial.esymm, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ by rw [map_prod]

end FlagLerayHirsch

/-! ### 2. Newton–Adams Power-Sum Additivity & Universal Reduced-Bott Cartan Formula -/

section NewtonAndReducedBott

/-- **Universal Étale Newton Power-Sum Class** `N_i(c_•^{(N)})` in `EtaleGlCohomRing χ m N`
(`\label{def:sct-spc-newton}`). -/
@[expose] def univEtaleNewton {r : ℕ} [Fact r.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[r]ˣ) (m N i : ℕ) : EtaleGlCohomRing χ m N :=
  newtonPoly (fun k ↦ univChernClass χ m N k) i

private theorem newtonPoly_chernClass_eq_sum_pow {R : Type*} [CommRing R] {N : ℕ}
    (x : Fin N → R) {i : ℕ} (hi : 1 ≤ i) :
    newtonPoly (fun k ↦ AlgebraicTopology.chernClass x k) i = ∑ j : Fin N, x j ^ i := by
  have heq : (fun k ↦ AlgebraicTopology.chernClass x k) = elemChern x := funext fun k ↦ by
    rw [AlgebraicTopology.chernClass_def, AlgebraicTopology.totalChernPoly_def,
      coeff_prod_one_add_eq_elemChern]
  rw [heq]
  exact newtonPoly_elemChern x hi

/-- **Power-Sum Splitting Formula for `univEtaleNewton`**: in `EtaleTorusCohomRing χ m N`,
`(univEtaleNewton χ m N i).1 = ∑ j : Fin N, (X j)^i` for all `1 ≤ i` (including all `i ≥ 3`)
(`\label{thm:sct-spc-newton}`). -/
theorem univEtaleNewton_eq_sum_pow {r : ℕ} [Fact r.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[r]ˣ) (m N : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (univEtaleNewton χ m N i).1 =
      ∑ j : Fin N, (MvPolynomial.X j : EtaleTorusCohomRing χ m N) ^ i := by
  have hmap := map_newtonPoly
    (MvPolynomial.symmetricSubalgebra (Fin N) (TateEvenCohomRing χ m)).val.toRingHom
    (fun k ↦ univChernClass χ m N k) i
  change (MvPolynomial.symmetricSubalgebra (Fin N) (TateEvenCohomRing χ m)).val.toRingHom
    (univEtaleNewton χ m N i) = _
  rw [univEtaleNewton, hmap]
  have hfun : (MvPolynomial.symmetricSubalgebra (Fin N) (TateEvenCohomRing χ m)).val.toRingHom ∘
      (fun k ↦ univChernClass χ m N k) =
      fun k ↦ AlgebraicTopology.chernClass
        (fun j : Fin N ↦ (MvPolynomial.X j : EtaleTorusCohomRing χ m N)) k := by
    funext k
    exact (AlgebraicTopology.chernClass_X_eq_esymm (ι := Fin N)
      (R := TateEvenCohomRing χ m) k).symm
  rw [hfun]
  exact newtonPoly_chernClass_eq_sum_pow _ hi

/-- **Whitney-Sum Additivity, Stabilization, and Modulus-Reduction Coherence of `univEtaleNewton`**
for all weights `i ≥ 1` (`\label{thm:sct-spc-newton}`). -/
theorem univEtaleNewton_axioms (F₀ : Type) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] :
    (∀ (m N M : ℕ) {i : ℕ}, 1 ≤ i →
      blockSumTorusCohomHom (awayPrimeCycloChar F₀ r) m N M
          (univEtaleNewton (awayPrimeCycloChar F₀ r) m (N + M) i).1 =
        inlTorusCohomHom (awayPrimeCycloChar F₀ r) m N M
          (univEtaleNewton (awayPrimeCycloChar F₀ r) m N i).1 +
        inrTorusCohomHom (awayPrimeCycloChar F₀ r) m N M
          (univEtaleNewton (awayPrimeCycloChar F₀ r) m M i).1) ∧
    (∀ (m N i : ℕ),
      stabilizeGlCohomHom (awayPrimeCycloChar F₀ r) m N
          (univEtaleNewton (awayPrimeCycloChar F₀ r) m (N + 1) i) =
        univEtaleNewton (awayPrimeCycloChar F₀ r) m N i) ∧
    (∀ {m n : ℕ} (h : m ≤ n) (N i : ℕ),
      glCohomReduceHom (awayPrimeCycloChar F₀ r) h N
          (univEtaleNewton (awayPrimeCycloChar F₀ r) n N i) =
        univEtaleNewton (awayPrimeCycloChar F₀ r) m N i) := by
  refine ⟨fun m N M {i} hi ↦ ?_, fun m N i ↦ ?_, fun {m n} h N i ↦ ?_⟩
  · have hL : ∀ s : Fin N ⊕ Fin M,
        blockSumTorusCohomHom (awayPrimeCycloChar F₀ r) m N M
            (MvPolynomial.X (finSumFinEquiv s)) = MvPolynomial.X s := fun s ↦ by
      change MvPolynomial.aeval (MvPolynomial.X ∘ finSumFinEquiv.symm)
          (MvPolynomial.X (finSumFinEquiv s)) = MvPolynomial.X s
      rw [MvPolynomial.aeval_X, Function.comp_apply, Equiv.symm_apply_apply]
    rw [univEtaleNewton_eq_sum_pow _ m (N + M) hi, univEtaleNewton_eq_sum_pow _ m N hi,
      univEtaleNewton_eq_sum_pow _ m M hi, map_sum, map_sum, map_sum,
      ← Fintype.sum_equiv finSumFinEquiv
        (fun s ↦ (MvPolynomial.X s : MvPolynomial (Fin N ⊕ Fin M) _) ^ i)
        (fun j ↦ blockSumTorusCohomHom (awayPrimeCycloChar F₀ r) m N M (MvPolynomial.X j ^ i))
        (fun s ↦ by rw [map_pow, hL s]),
      Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_pow]
      change (MvPolynomial.X (Sum.inl a)) ^ i =
        (MvPolynomial.rename Sum.inl (MvPolynomial.X a)) ^ i
      rw [MvPolynomial.rename_X]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_pow]
      change (MvPolynomial.X (Sum.inr b)) ^ i =
        (MvPolynomial.rename Sum.inr (MvPolynomial.X b)) ^ i
      rw [MvPolynomial.rename_X]
  · rw [univEtaleNewton, univEtaleNewton]
    have hmap := map_newtonPoly (stabilizeGlCohomHom (awayPrimeCycloChar F₀ r) m N).toRingHom
      (fun k ↦ univChernClass (awayPrimeCycloChar F₀ r) m (N + 1) k) i
    refine hmap.trans (newtonPoly_congr fun k _ _ ↦ ?_)
    exact univEtaleChern_stabilize F₀ r m N k
  · rw [univEtaleNewton, univEtaleNewton]
    have hmap := map_newtonPoly (glCohomReduceHom (awayPrimeCycloChar F₀ r) h N)
      (fun k ↦ univChernClass (awayPrimeCycloChar F₀ r) n N k) i
    refine hmap.trans (newtonPoly_congr fun k _ _ ↦ ?_)
    exact univEtaleChern_tower_coherence F₀ r h N k

/-- **Primitive Collapse of Newton Polynomials**: whenever binary products of positive-degree Chern
classes vanish (`c a * c b = 0` for `1 ≤ a, 1 ≤ b`), `newtonPoly c i = (-1)^(i - 1) * i * c i`
for all `1 ≤ i` (`\label{thm:sct-spc-newton}`). -/
theorem newtonPoly_primitive_collapse {R : Type*} [CommRing R] (c : ℕ → R)
    (hprim : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → c a * c b = 0) {i : ℕ} (hi : 1 ≤ i) :
    newtonPoly c i = (-1 : R) ^ (i - 1) * (i : R) * c i := by
  have hmul_zero : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → c a * newtonPoly c b = 0 := by
    intro a b ha hb
    induction b using Nat.strongRecOn with
    | ind n ihn =>
      rw [newtonPoly_rec c hb, mul_add, Finset.mul_sum]
      have h1 : c a * ((-1 : R) ^ (n - 1) * (n : R) * c n) = 0 := by
        calc c a * ((-1 : R) ^ (n - 1) * (n : R) * c n)
            = (-1 : R) ^ (n - 1) * (n : R) * (c a * c n) := by ring
          _ = 0 := by rw [hprim a n ha hb, mul_zero]
      have h2 : ∑ t ∈ Finset.Ico 1 n, c a * ((-1 : R) ^ (t - 1) * c t * newtonPoly c (n - t)) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
          calc c a * ((-1 : R) ^ (t - 1) * c t * newtonPoly c (n - t))
              = (-1 : R) ^ (t - 1) * (c a * c t) * newtonPoly c (n - t) := by ring
            _ = 0 := by rw [hprim a t ha ht1, mul_zero, zero_mul]
      rw [h1, h2, add_zero]
  rw [newtonPoly_rec c hi]
  have hsum0 : ∑ a ∈ Finset.Ico 1 i, (-1 : R) ^ (a - 1) * c a * newtonPoly c (i - a) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      rcases Finset.mem_Ico.mp ha with ⟨ha1, hai⟩
      rw [mul_assoc, hmul_zero a (i - a) ha1 (by omega), mul_zero]
  rw [hsum0, add_zero]

/-- **Universal Dual-Number Reduced-Bott Cartan Formula**: in `DualNumber A` (`ε² = 0`), for EVERY
commutative ring `A`, rank `N`, Chern roots `x : Fin N → A`, and weight `k : ℕ`,
`c_{k+1}((x + ε) ⊕ (-ε)^N) = inl (c_{k+1}(x)) - inr (k * c_k(x))`
(`\label{thm:sct-spc-dual-bott}`). -/
theorem dualNumber_reducedBott_chern {A : Type*} [CommRing A] {N : ℕ} (x : Fin N → A) (k : ℕ) :
    AlgebraicTopology.chernClass
        (Sum.elim (fun j : Fin N ↦ TrivSqZeroExt.inl (x j) + DualNumber.eps)
          (fun _ : Fin N ↦ -(DualNumber.eps : DualNumber A)) ∘ finSumFinEquiv.symm) (k + 1) =
      TrivSqZeroExt.inl (AlgebraicTopology.chernClass x (k + 1)) -
        TrivSqZeroExt.inr ((k : A) * AlgebraicTopology.chernClass x k) := by
  have hsq : (DualNumber.eps : DualNumber A) ^ 2 = 0 := by
    rw [sq, DualNumber.eps_mul_eps]
  have hinl : ∀ d : ℕ,
      AlgebraicTopology.chernClass (fun j : Fin N ↦ (TrivSqZeroExt.inl (x j) : DualNumber A)) d =
        TrivSqZeroExt.inl (AlgebraicTopology.chernClass x d) :=
    fun d ↦ (AlgebraicTopology.map_chernClass (TrivSqZeroExt.inlHom A A) x d).symm
  rw [chernClass_reducedBott_of_sq_zero
      (fun j : Fin N ↦ (TrivSqZeroExt.inl (x j) : DualNumber A)) hsq k,
    hinl (k + 1), hinl k]
  congr 1
  apply TrivSqZeroExt.ext
  · simp [TrivSqZeroExt.fst_mul, DualNumber.fst_eps]
  · simp [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps]

/-- Specialization of `dualNumber_reducedBott_chern` to `EtaleTorusCohomRing χ m N`
(`\label{thm:sct-spc-dual-bott}`). -/
theorem dualNumber_reducedBott_univChern {r : ℕ} [Fact r.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[r]ˣ) (m N k : ℕ) :
    AlgebraicTopology.chernClass
        (Sum.elim
          (fun j : Fin N ↦
            TrivSqZeroExt.inl (MvPolynomial.X j : EtaleTorusCohomRing χ m N) + DualNumber.eps)
          (fun _ : Fin N ↦ -(DualNumber.eps : DualNumber (EtaleTorusCohomRing χ m N))) ∘
          finSumFinEquiv.symm) (k + 1) =
      TrivSqZeroExt.inl (univChernClass χ m N (k + 1)).1 -
        TrivSqZeroExt.inr ((k : EtaleTorusCohomRing χ m N) * (univChernClass χ m N k).1) := by
  have h := dualNumber_reducedBott_chern
    (fun j : Fin N ↦ (MvPolynomial.X j : MvPolynomial (Fin N) (TateEvenCohomRing χ m))) k
  rw [AlgebraicTopology.chernClass_X_eq_esymm, AlgebraicTopology.chernClass_X_eq_esymm] at h
  exact h

end NewtonAndReducedBott

/-! ### 3. Non-Degenerate `GradedDualBottChernSplitting` from Flag-Split Chern Systems -/

section NonDegenerateBottSplitting

variable (F₀ : Type) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime]

/-- Canonical dual-number extension `a + b ε ↦ ev₀ (k+1) a + T k (ev₀ k b)` of a weight-graded
base evaluation (`\label{thm:sct-spc-flag-bott}`). -/
@[expose] def dualNumberEvalOfBase {A₀ : Type} [CommRing A₀] {M : ℕ → Type*}
    [∀ k, AddCommGroup (M k)] (ev₀ : ∀ k : ℕ, A₀ →+ M k) (T : ∀ k : ℕ, M k →+ M (k + 1)) :
    ∀ k : ℕ, DualNumber A₀ →+ M k
  | 0 => (ev₀ 0).comp ⟨⟨TrivSqZeroExt.fst, rfl⟩, fun _ _ ↦ rfl⟩
  | k + 1 => ((ev₀ (k + 1)).comp ⟨⟨TrivSqZeroExt.fst, rfl⟩, fun _ _ ↦ rfl⟩) +
      (T k).comp ((ev₀ k).comp ⟨⟨TrivSqZeroExt.snd, rfl⟩, fun _ _ ↦ rfl⟩)

/-- Base evaluation identity `dualNumberEvalOfBase ev₀ T k (inl a₀) = ev₀ k a₀`
(`\label{thm:sct-spc-flag-bott}`). -/
theorem dualNumberEvalOfBase_inl {A₀ : Type} [CommRing A₀] {M : ℕ → Type*}
    [∀ k, AddCommGroup (M k)] (ev₀ : ∀ k : ℕ, A₀ →+ M k) (T : ∀ k : ℕ, M k →+ M (k + 1))
    (k : ℕ) (a₀ : A₀) :
    dualNumberEvalOfBase ev₀ T k (TrivSqZeroExt.inl a₀) = ev₀ k a₀ := by
  cases k with
  | zero => rfl
  | succ k =>
    change ev₀ (k + 1) a₀ + T k (ev₀ k 0) = ev₀ (k + 1) a₀
    rw [map_zero, map_zero, add_zero]

/-- Twist-multiplication identity `dualNumberEvalOfBase ev₀ T (k+1) (inl a₀ * ε) = T k (ev₀ k a₀)`
(`\label{thm:sct-spc-flag-bott}`). -/
theorem dualNumberEvalOfBase_mul_eps {A₀ : Type} [CommRing A₀] {M : ℕ → Type*}
    [∀ k, AddCommGroup (M k)] (ev₀ : ∀ k : ℕ, A₀ →+ M k) (T : ∀ k : ℕ, M k →+ M (k + 1))
    (k : ℕ) (a₀ : A₀) :
    dualNumberEvalOfBase ev₀ T (k + 1) (TrivSqZeroExt.inl a₀ * DualNumber.eps) =
      T k (dualNumberEvalOfBase ev₀ T k (TrivSqZeroExt.inl a₀)) := by
  have hmul : TrivSqZeroExt.inl a₀ * (DualNumber.eps : DualNumber A₀) =
      TrivSqZeroExt.inr a₀ := by
    apply TrivSqZeroExt.ext
    · simp [TrivSqZeroExt.fst_mul, DualNumber.fst_eps]
    · simp [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps]
  rw [hmul, dualNumberEvalOfBase_inl]
  change ev₀ (k + 1) 0 + T k (ev₀ k a₀) = T k (ev₀ k a₀)
  rw [map_zero, zero_add]

/-- Reduced-Bott evaluation identity for `dualNumberEvalOfBase`
(`\label{thm:sct-spc-flag-bott}`). -/
theorem dualNumberEvalOfBase_reducedBott {A₀ : Type} [CommRing A₀] {M : ℕ → Type*}
    [∀ k, AddCommGroup (M k)] (ev₀ : ∀ k : ℕ, A₀ →+ M k) (T : ∀ k : ℕ, M k →+ M (k + 1))
    {N : ℕ} (roots : Fin N → A₀) (k : ℕ) (c₁ : M k)
    (hc₁ : ev₀ k (AlgebraicTopology.chernClass roots k) = c₁)
    (hsucc : ev₀ (k + 1) (AlgebraicTopology.chernClass roots (k + 1)) = 0) :
    dualNumberEvalOfBase ev₀ T (k + 1) (AlgebraicTopology.chernClass
      (Sum.elim (fun j : Fin N ↦ TrivSqZeroExt.inl (roots j) + DualNumber.eps)
        (fun _ : Fin N ↦ -(DualNumber.eps : DualNumber A₀)) ∘ finSumFinEquiv.symm) (k + 1)) =
      (-(k : ℤ)) • T k c₁ := by
  have hinr : ∀ a : A₀, dualNumberEvalOfBase ev₀ T (k + 1) (TrivSqZeroExt.inr a) = T k (ev₀ k a) :=
    fun a ↦ by
      change ev₀ (k + 1) 0 + T k (ev₀ k a) = T k (ev₀ k a)
      rw [map_zero, zero_add]
  rw [dualNumber_reducedBott_chern, map_sub, dualNumberEvalOfBase_inl, hsucc, zero_sub, hinr,
    show (k : A₀) * AlgebraicTopology.chernClass roots k =
      k • AlgebraicTopology.chernClass roots k from (nsmul_eq_mul k _).symm,
    map_nsmul, hc₁, map_nsmul, ← natCast_zsmul, ← neg_zsmul]

end NonDegenerateBottSplitting

/-! ### 4. Ground Witnesses and Sharpness Boundaries -/

section GroundAndSharpness

/-- **Concrete Division-Free Ground Witnesses** (`3 ∣ 3!`, `3 ∣ 4!`, `5 ∣ 5!`):
the flag-bundle Leray–Hirsch staircase basis has exact cardinalities `3! = 6`, `4! = 24`,
`5! = 120` over `ZMod 9` and `ZMod 25` without dividing by `N!`, and universal Newton formulas
recover `N_3 = c_1^3 - 3 c_1 c_2 + 3 c_3` and `N_4` in `EtaleGlCohomRing`
(`\label{prop:sct-spc-ground}`). -/
theorem ground_splittingPrincipleChern :
    (Fintype.card (StaircaseExp 3) = 6 ∧ Fintype.card (StaircaseExp 4) = 24 ∧
      Fintype.card (StaircaseExp 5) = 120) ∧
    (flagLerayRetract (ZMod 9) 3 (MvPolynomial.esymm (Fin 3) (ZMod 9) 3) =
      ⟨MvPolynomial.esymm (Fin 3) (ZMod 9) 3, MvPolynomial.esymm_isSymmetric _ _ _⟩) ∧
    (∀ (c : ℕ → ℤ), newtonPoly c 3 = c 1 ^ 3 - 3 * c 1 * c 2 + 3 * c 3 ∧
      newtonPoly c 4 = c 1 ^ 4 - 4 * c 1 ^ 2 * c 2 + 2 * c 2 ^ 2 + 4 * c 1 * c 3 - 4 * c 4) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun c ↦ ⟨newtonPoly_three c, newtonPoly_four c⟩⟩
  · rw [card_staircaseExp]
    rfl
  · rw [card_staircaseExp]
    rfl
  · rw [card_staircaseExp]
    rfl
  · exact (flagLerayRetract_properties (ZMod 9) 3).1
      ⟨MvPolynomial.esymm (Fin 3) (ZMod 9) 3, MvPolynomial.esymm_isSymmetric _ _ _⟩

/-- **Sharpness Boundaries**:
(1) `3 ∣ 3!` and `5 ∣ 5!` show naive `1 / N!` averaging fails in `ZMod 9` and `ZMod 25` where
`flagLerayRetract` succeeds;
(2) on non-zero staircase monomials `X 0` (`N = 3`), `flagLerayRetract` vanishes strictly while
preserving `1` and all symmetric polynomials;
(3) in `DualNumber ℤ`, `DualNumber.eps ^ 2 = 0` while `TrivSqZeroExt.inr 1 ≠ 0`, contrasting
`GradedDualBottChernSplitting` with the unguarded collapse `cartanBottChernSplitting_ev_eq_zero`
(`\label{prop:sct-spc-sharpness}`). -/
theorem sharpness_splittingPrincipleChern :
    (¬ IsUnit (((3 : ℕ).factorial : ℕ) : ZMod 9) ∧
      ¬ IsUnit (((5 : ℕ).factorial : ℕ) : ZMod 25)) ∧
    (flagLerayRetract (ZMod 9) 3 (MvPolynomial.X (0 : Fin 3)) = 0) ∧
    ((DualNumber.eps : DualNumber ℤ) ^ 2 = 0 ∧ (TrivSqZeroExt.inr (1 : ℤ) : DualNumber ℤ) ≠ 0) := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨by rw [sq, DualNumber.eps_mul_eps],
    fun h ↦ one_ne_zero (congrArg TrivSqZeroExt.snd h)⟩⟩
  · intro hu
    have hcop := (ZMod.isUnit_iff_coprime ((3 : ℕ).factorial) 9).mp hu
    exact absurd hcop (by decide)
  · intro hu
    have hcop := (ZMod.isUnit_iff_coprime ((5 : ℕ).factorial) 25).mp hu
    exact absurd hcop (by decide)
  · let e1 : StaircaseExp 3 := fun j ↦
      if hj : j = 0 then
        ⟨1, by
          subst hj
          decide⟩
      else ⟨0, Nat.sub_pos_of_lt j.isLt⟩
    have hne : e1 ≠ zeroStaircaseExp 3 := fun h ↦ by
      have h0 := congrArg (fun f : StaircaseExp 3 ↦ (f 0).val) h
      simp [e1, zeroStaircaseExp] at h0
    have hmon : flagStaircaseMonomial (ZMod 9) 3 e1 = MvPolynomial.X (0 : Fin 3) := by
      rw [flagStaircaseMonomial, Fin.prod_univ_three]
      simp [e1]
    rw [← hmon]
    exact (flagLerayRetract_properties (ZMod 9) 3).2.2 e1 hne

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SplittingPrincipleChern
