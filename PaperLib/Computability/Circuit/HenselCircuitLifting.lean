/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import PaperLib.Computability.Circuit.ArithmeticCircuitComplexity
public import PaperLib.Computability.Circuit.BivarSeriesCircuit
public import PaperLib.Computability.Circuit.HenselModEval
public import PaperLib.Computability.Circuit.PolyMulTransfer

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Factor Quadratic Hensel Lifting in Arithmetic Circuits

This module proves the single quadratic Hensel-lifting step (`henselLiftStep_inSLP`) for
arithmetic circuits over fields of characteristic zero: given a monic factor approximation `g_r`
of `Y`-degree `d` agreeing with `G` modulo `t^r` (where the homogenized lift of `f` factors as
`G^e * H`) and a Bézout inverse `u_r` satisfying `u_r * H ≡ 1 (mod (t^r, g_r))`, one quadratic
lifting step doubles the `t`-adic precision `r → 2r` for both `g_r` and `u_r` using modular
circuit evaluation (`PaperLib.Computability.Circuit.HenselModEval`) and fast bivariate
power-series arithmetic (`PaperLib.Computability.Circuit.BivarSeriesCircuit`).

## Main results

* `PaperLib.Computability.henselLiftStep_inSLP`: single quadratic Hensel-lifting step doubling
  $t$-adic precision $r \to 2r$ for both $g_r$ and the Bézout inverse $u_r$.

## References

* E. Kaltofen (1987), *Single-factor Hensel lifting and its application to the straight-line
  complexity of certain polynomials*, in Proceedings of the Nineteenth Annual ACM Symposium on
  Theory of Computing (STOC '87), pp. 443–452, `doi:10.1145/28395.28443`.
* P. Bürgisser (2000), *Completeness and Reduction in Algebraic Complexity Theory*, Algorithms and
  Computation in Mathematics, vol. 7, Springer, Theorem 7.12, `doi:10.1007/978-3-662-04179-6`.
-/

public section

namespace PaperLib.Computability

open Cslib.Circuits
open scoped BigOperators

/-! ### Shared arithmetic and monicity helpers -/

private theorem hensel_monic_pow_props {A : Type*} [CommRing A] [Nontrivial A] {d : ℕ}
    (P : Polynomial A) (k : ℕ) (hPdeg : ∀ j > d, P.coeff j = 0) (hPtop : P.coeff d = 1) :
    (∀ j > d * k, (P ^ k).coeff j = 0) ∧ (P ^ k).coeff (d * k) = 1 ∧ (P ^ k).Monic := by
  have hPnd : P.natDegree = d :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hPdeg)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hPtop]; exact one_ne_zero))
  have hPmon : P.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hPnd, hPtop]
  have hPkmon : (P ^ k).Monic := hPmon.pow k
  have hPknd : (P ^ k).natDegree = d * k := by
    rw [hPmon.natDegree_pow, hPnd, mul_comm]
  refine ⟨fun j hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), ?_, hPkmon⟩
  rw [← hPknd]; exact hPkmon.leadingCoeff

private theorem hensel_mul_le (F : Type*) [Field F] {M Dbig a : ℕ} (ha : a ≤ Dbig + 1) :
    1 + polyMulComplexity F a * (1 + polyMulComplexity F M) ≤
      3 * ((polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)) := by
  have h1 : polyMulComplexity F a ≤ 2 * polyMulComplexity F (Dbig + 1) :=
    polyMulComplexity_le_two_mul F ha
  nlinarith

private theorem hensel_prod_le (F : Type*) [Field F] {M Dbig a : ℕ} (ha : a ≤ Dbig + 1) :
    M * a ≤ (polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1) := by
  have h1 := two_mul_add_one_le_polyMulComplexity F M
  have h2 := two_mul_add_one_le_polyMulComplexity F (Dbig + 1)
  nlinarith

private theorem hensel_newton_bd (F : Type*) [Field F] {M Dbig K : ℕ} (hK : K ≤ Dbig) :
    (Nat.log 2 K + 2) *
      (2 + 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) + 4 * (M * K)) ≤
    15 * ((Nat.log 2 Dbig + 2) *
      ((polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1))) := by
  set P := (polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)
  have hP1 : 1 ≤ P := by dsimp only [P]; nlinarith
  have hlog : Nat.log 2 K ≤ Nat.log 2 Dbig := Nat.log_mono_right hK
  have h1 : 1 + polyMulComplexity F K * (1 + polyMulComplexity F M) ≤ 3 * P :=
    hensel_mul_le F (by omega)
  have h2 : M * K ≤ P := hensel_prod_le F (by omega)
  have h2m : 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) =
      2 * (polyMulComplexity F K * (1 + polyMulComplexity F M)) := by ring
  have hinner : 2 + 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) + 4 * (M * K) ≤
      15 * P := by omega
  calc (Nat.log 2 K + 2) * _ ≤ (Nat.log 2 Dbig + 2) * (15 * P) :=
        Nat.mul_le_mul (by omega) hinner
    _ = 15 * ((Nat.log 2 Dbig + 2) * P) := by ring

private theorem hensel_barrett_bd (F : Type*) [Field F] {M Dbig D K : ℕ}
    (hK : 1 ≤ K) (hDK : D + K ≤ Dbig + 1) :
    3 + 2 * polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M) +
      3 * (M * (D + K)) ≤
    12 * ((polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)) := by
  set P := (polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)
  have hP1 : 1 ≤ P := by dsimp only [P]; nlinarith
  have h1 : 1 + polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M) ≤ 3 * P :=
    hensel_mul_le F (by omega)
  have h2 : M * (D + K) ≤ P := hensel_prod_le F hDK
  have h2m : 2 * polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M) =
      2 * (polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M)) := by ring
  omega

private theorem hensel_eval_bd (F : Type*) [Field F] {M Dbig s m D : ℕ} (hD : D ≤ Dbig) :
    (s + m + 2) *
      (6 + 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
        8 * (M * (D + 1))) ≤
    26 * ((s + m + 2) *
      ((polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1))) := by
  set P := (polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)
  have hP1 : 1 ≤ P := by dsimp only [P]; nlinarith
  have h1 : 1 + polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) ≤ 3 * P :=
    hensel_mul_le F (by omega)
  have h2 : M * (D + 1) ≤ P := hensel_prod_le F (by omega)
  have h4m : 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) =
      4 * (polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M)) := by ring
  have hinner : 6 + 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
      8 * (M * (D + 1)) ≤ 26 * P := by omega
  calc (s + m + 2) * _ ≤ (s + m + 2) * (26 * P) := Nat.mul_le_mul_left _ hinner
    _ = 26 * ((s + m + 2) * P) := by ring

private theorem hensel_bivarPow_inSLP {F : Type*} [Field F] [CharZero F] {m d e M : ℕ}
    (hd : 1 ≤ d) {La : List (MvPolynomial (Fin m) F)} (hLa : IsArithSLPFrom m id La)
    (A : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
    (hAdeg : ∀ j > d, A.coeff j = 0) (hA : BivarInSLP M (d + 1) La A) (k : ℕ) (hk : k ≤ e) :
    ∃ Lb, IsArithSLPFrom m id Lb ∧ La <+: Lb ∧
      Lb.length ≤ La.length + (6 * Nat.log 2 e + 4) *
        ((polyMulComplexity F M + 1) * (polyMulComplexity F (d * (e + 1) + 1) + 1)) ∧
      BivarInSLP M (d * k + 1) Lb (A ^ k) := by
  set P := (polyMulComplexity F M + 1) * (polyMulComplexity F (d * (e + 1) + 1) + 1)
  have hP1 : 1 ≤ P := by dsimp only [P]; nlinarith
  have hDbig_eq : d * (e + 1) = d * e + d := by ring
  cases k with
  | zero =>
    obtain ⟨Lb, hLb, hpb, hlb, hmb⟩ :=
      bivarConst_inSLP (M := M) (D := 1) hLa (1 : Polynomial (Polynomial F))
    have h1 : M * 1 ≤ P := hensel_prod_le F (by omega)
    refine ⟨Lb, hLb, hpb, ?_, by simpa using hmb⟩
    have : 1 + 1 + M * 1 ≤ 4 * P := by omega
    have : 4 * P ≤ (6 * Nat.log 2 e + 4) * P := Nat.mul_le_mul_right P (by omega)
    omega
  | succ k' =>
    obtain ⟨Lb, hLb, hpb, hlb, hmb⟩ := bivarPow_inSLP hLa (Nat.succ_pos k') hAdeg hA
    have hlog : Nat.log 2 (k' + 1) ≤ Nat.log 2 e := Nat.log_mono_right hk
    have h1 : 1 + polyMulComplexity F (d * (k' + 1) + 1) * (1 + polyMulComplexity F M) ≤ 3 * P :=
      hensel_mul_le F ((Nat.add_le_add_right (Nat.mul_le_mul_left d hk) 1).trans (by omega))
    refine ⟨Lb, hLb, hpb, ?_, hmb⟩
    have hprod : 2 * Nat.log 2 (k' + 1) *
        (1 + polyMulComplexity F (d * (k' + 1) + 1) * (1 + polyMulComplexity F M)) ≤
        6 * Nat.log 2 e * P := by
      calc 2 * Nat.log 2 (k' + 1) * _ ≤ (2 * Nat.log 2 e) * (3 * P) :=
            Nat.mul_le_mul (by omega) h1
        _ = 6 * Nat.log 2 e * P := by ring
    calc Lb.length
        ≤ La.length + 1 + 2 * Nat.log 2 (k' + 1) *
            (1 + polyMulComplexity F (d * (k' + 1) + 1) * (1 + polyMulComplexity F M)) := hlb
      _ ≤ La.length + 1 + 6 * Nat.log 2 e * P := Nat.add_le_add_left hprod (La.length + 1)
      _ ≤ La.length + (6 * Nat.log 2 e + 4) * P := by
          have hsp : (6 * Nat.log 2 e + 4) * P = 6 * Nat.log 2 e * P + 4 * P := by ring
          omega

/-! ### Phase 1 of quadratic Hensel lifting: lifting the monic factor `g_r → g'` -/

private theorem henselLiftStep_factor {F : Type*} [Field F] [CharZero F] {m d e r s : ℕ}
    {L : List (MvPolynomial (Fin m) F)} (hL : IsArithSLPFrom m id L)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hr : 1 ≤ r)
    (α β : Fin m → F)
    {f : MvPolynomial (Fin (m + 1)) F} (hf : Arithmetic.ComputedWithin f s)
    {G H g_r u_r : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hfe : bivarHomLift α β f = G ^ e * H)
    (hG_deg : ∀ j > d, G.coeff j = 0) (hG_mon : G.coeff d = 1)
    (hgr_deg : ∀ j > d, g_r.coeff j = 0) (hgr_mon : g_r.coeff d = 1)
    (hgr_in : BivarInSLP (2 * r) (d + 1) L g_r)
    (hgr_eq : truncBivar r (d + 1) g_r = truncBivar r (d + 1) G)
    (hur_deg : ∀ j ≥ d, u_r.coeff j = 0)
    (hur_in : BivarInSLP (2 * r) d L u_r)
    (hur_inv : BivarModEq r g_r (u_r * H) 1) :
    ∃ (g' : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (L' : List (MvPolynomial (Fin m) F)),
      IsArithSLPFrom m id L' ∧ L <+: L' ∧
      L'.length ≤ L.length +
        100 * (s + m + 3) * (polyMulComplexity F (2 * r) + 1) *
          (polyMulComplexity F (d * (e + 1) + 1) + 1) +
        100 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
          (polyMulComplexity F (2 * r) + 1) *
          (polyMulComplexity F (d * (e + 1) + 1) + 1) ∧
      (∀ j > d, g'.coeff j = 0) ∧ g'.coeff d = 1 ∧
      BivarInSLP (2 * r) (d + 1) L' g' ∧
      truncBivar (2 * r) (d + 1) g' = truncBivar (2 * r) (d + 1) G := by
  classical
  let R := MvPolynomial (Fin m) F
  let RT := Polynomial R
  let M := 2 * r
  let Dbig := d * (e + 1)
  have hgr_in : BivarInSLP M (d + 1) L g_r := hgr_in
  have hur_in : BivarInSLP M d L u_r := hur_in
  have hM : 1 ≤ M := by omega
  have hde : 1 ≤ d * e := Nat.mul_le_mul hd he
  have hDbig_eq : Dbig = d * e + d := by dsimp only [Dbig]; ring
  have hd_le_de : d ≤ d * e := Nat.le_mul_of_pos_right d he
  have hde_le_Dbig : d * e ≤ Dbig := by omega
  have hd_le_Dbig : d ≤ Dbig := by omega
  have hde_em1 : d * (e - 1) + d = d * e := by
    cases e with | zero => omega | succ k => simp [Nat.mul_succ]
  have hd_le_Dbig1 : d ≤ Dbig + 1 := by omega
  have hdem1_d_le : d * (e - 1) + d ≤ Dbig + 1 := by omega
  have hdd_le : d + d ≤ Dbig + 1 := by omega
  let P := (polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)
  have hP1 : 1 ≤ P := by dsimp only [P]; nlinarith
  have hgr_pow_em1 := hensel_monic_pow_props g_r (e - 1) hgr_deg hgr_mon
  have hgr_pow_e := hensel_monic_pow_props g_r e hgr_deg hgr_mon
  have hgr_monic : g_r.Monic := by simpa using (hensel_monic_pow_props g_r 1 hgr_deg hgr_mon).2.2
  have hmon_mod : ∀ (Q : Polynomial RT) (D : ℕ), Q.coeff D = 1 →
      ∀ i < M, (Q.coeff D).coeff i = if i = 0 then 1 else 0 := fun Q D htop i _ ↦ by
    rw [htop, Polynomial.coeff_one]
  -- Helper: given monic `A` of degree `D` (`D ≤ Dbig`), get `revPoly D A` ready for `newtonInv`
  have hrev_ready : ∀ (A : Polynomial RT) (D : ℕ), A.coeff D = 1 →
      ∀ i < M, ((revPoly D A).coeff 0).coeff i = if i = 0 then 1 else 0 := fun A D htop i _ ↦ by
    simp [htop, Polynomial.coeff_one]
  -- Step 1: Compute `g_r^(e - 1)` and `g_r^e`
  obtain ⟨L₁, hL₁, hp₁, hl₁, hgr_em1_mem⟩ :=
    hensel_bivarPow_inSLP (e := e) hd hL g_r hgr_deg hgr_in (e - 1) (Nat.sub_le e 1)
  obtain ⟨L₂, hL₂, hp₂, hl₂, hgr_e_mem⟩ :=
    hensel_bivarPow_inSLP (e := e) hd hL₁ g_r hgr_deg (hgr_in.mono_list hp₁) e le_rfl
  -- Step 2: Compute reciprocal `W_e` of `revPoly (d * e) (g_r^e)` mod `(t^M, Y^(d * e))`
  obtain ⟨W_e, L₃, hL₃, hp₃, hl₃, hWe_mem, _, hWe_inv⟩ :=
    newtonInv_inSLP (K := d * e) hL₂ hde
      (bivarInSLP_revPoly (by omega) hgr_e_mem)
      (hrev_ready (g_r ^ e) (d * e) hgr_pow_e.2.1)
  -- Step 3: Evaluate `bivarHomLift α β f` mod `(t^M, g_r^e)`
  obtain ⟨Rem, L₄, hL₄, hp₄, hl₄, hRem_mem, hRem_tr, hRem_mod⟩ :=
    evalCircuitMod_inSLP (D := d * e) hL₃ hde hM α β hgr_pow_e.1
      (hgr_e_mem.mono_list hp₃) hWe_mem hWe_inv hf
  -- Step 4: Divide `Rem` by `g_r^(e - 1)` (using reciprocal `W_em1` at `K = d`)
  obtain ⟨L₄', hL₄', hp₄', hl₄', h0₄⟩ := hL₄.extend_const (0 : F)
  have hrev_em1_mem : BivarInSLP M d L₄' (revPoly (d * (e - 1)) (g_r ^ (e - 1))) := by
    intro j _ i hi
    by_cases hj : j ≤ d * (e - 1)
    · simp only [coeff_revPoly, hj, ↓reduceIte]
      exact (hgr_em1_mem.mono_list (hp₂.trans (hp₃.trans (hp₄.trans hp₄'))))
        (d * (e - 1) - j) (by omega) i hi
    · simp only [coeff_revPoly, hj, ↓reduceIte, Polynomial.coeff_zero]
      simpa using h0₄
  obtain ⟨W_em1, L₅, hL₅, hp₅', hl₅, hWem1_mem, _, hWem1_inv⟩ :=
    newtonInv_inSLP (K := d) hL₄' hd hrev_em1_mem
      (hrev_ready (g_r ^ (e - 1)) (d * (e - 1)) hgr_pow_em1.2.1)
  have hp₅ : L₄ <+: L₅ := hp₄'.trans hp₅'
  have hRem_deg : ∀ j ≥ d * (e - 1) + d, Rem.coeff j = 0 := fun j hj ↦ by
    rw [← hRem_tr, coeff_truncBivar]
    simp [show ¬ j < d * e by omega]
  have hRem_mem' : BivarInSLP M (d * (e - 1) + d) L₅ Rem := by
    have hde_eq : d * (e - 1) + d = d * e := by
      cases e with | zero => omega | succ k => simp [Nat.mul_succ]
    rw [hde_eq]; exact hRem_mem.mono_list hp₅
  obtain ⟨Q₁, Rem₁, L₆, hL₆, hp₆, hl₆, hQ₁_mem, _, hQ₁_tr, hRem₁_tr, hQ₁_div⟩ :=
    barrettDivRem_inSLP (D := d * (e - 1)) (K := d) hL₅ hd hgr_pow_em1.1
      (hgr_em1_mem.mono_list (hp₂.trans (hp₃.trans (hp₄.trans hp₅)))) hWem1_mem hRem_mem' hWem1_inv
  -- Step 5: Scale `Q₁` by `(e : F)⁻¹` to get `q₁`
  obtain ⟨L₇, hL₇, hp₇, hl₇, hq₁_mem⟩ := bivarScale_inSLP (D := d) hL₆ ((e : F)⁻¹) hQ₁_mem
  let q₁ : Polynomial RT := Polynomial.C (Polynomial.C (MvPolynomial.C (e : F)⁻¹)) * Q₁
  -- Step 6: Compute `W_g`, multiply `q₁ * u_r`, and take remainder `δ` mod `g_r`
  obtain ⟨W_g, L₈, hL₈, hp₈, hl₈, hWg_mem, _, hWg_inv⟩ :=
    newtonInv_inSLP (K := d) hL₇ hd
      (bivarInSLP_revPoly (by omega)
        (hgr_in.mono_list (hp₁.trans (hp₂.trans (hp₃.trans (hp₄.trans
          (hp₅.trans (hp₆.trans hp₇))))))))
      (hrev_ready g_r d hgr_mon)
  have hur_L8 : BivarInSLP M d L₈ u_r :=
    hur_in.mono_list (hp₁.trans (hp₂.trans (hp₃.trans (hp₄.trans
      (hp₅.trans (hp₆.trans (hp₇.trans hp₈)))))))
  obtain ⟨L₉, hL₉, hp₉, hl₉, hqu_mem⟩ := bivarMul_inSLP (D := d) hL₈ (hq₁_mem.mono_list hp₈) hur_L8
  let qu := truncBivar M d q₁ * truncBivar M d u_r
  have hqu_deg : ∀ j ≥ d + d, qu.coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hs := Finset.mem_antidiagonal.mp hpq
    dsimp only [qu, RT, R]
    by_cases h1 : pq.1 < d
    · simp [show ¬ pq.2 < d by omega]
    · simp [h1]
  obtain ⟨Q_δ, δ, L₁₀, hL₁₀, hp₁₀, hl₁₀, _, hδ_mem, hQδ_tr, hδ_tr, hδ_div⟩ :=
    barrettDivRem_inSLP (D := d) (K := d) hL₉ hd hgr_deg
      (hgr_in.mono_list (hp₁.trans (hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans
        (hp₆.trans (hp₇.trans (hp₈.trans hp₉)))))))))
      (hWg_mem.mono_list hp₉) (hqu_mem.mono_deg le_rfl (by omega)) hWg_inv
  -- Step 7: Form monic `g' := truncBivar M d (g_r + δ) + monomial d 1`
  obtain ⟨L₁₁, hL₁₁, hp₁₁, hl₁₁, hadd_mem⟩ :=
    bivarAdd_inSLP (D := d) hL₁₀
      ((hgr_in.mono_deg le_rfl (by omega)).mono_list
        (hp₁.trans (hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans
          (hp₆.trans (hp₇.trans (hp₈.trans (hp₉.trans hp₁₀))))))))))
      hδ_mem
  obtain ⟨L₁₂, hL₁₂, hp₁₂, hl₁₂, h0_L12⟩ := hL₁₁.extend_const (0 : F)
  obtain ⟨L₁₃, hL₁₃, hp₁₃, hl₁₃, h1_L13⟩ := hL₁₂.extend_const (1 : F)
  let g' : Polynomial RT := truncBivar M d (g_r + δ) + Polynomial.monomial d 1
  have hg'_deg : ∀ j > d, g'.coeff j = 0 := fun j hj ↦ by
    dsimp only [g', RT, R]
    simp [show ¬ j < d by omega, show d ≠ j by omega]
  have hg'_mon : g'.coeff d = 1 := by
    dsimp only [g', RT, R]; simp
  have hg'_in : BivarInSLP M (d + 1) L₁₃ g' := by
    intro j hj i hi
    by_cases hjd : j < d
    · have : (g'.coeff j).coeff i = ((g_r + δ).coeff j).coeff i := by
        dsimp only [g', RT, R]; simp [hjd, hi, show d ≠ j by omega]
      rw [this]
      exact hp₁₃.subset (hp₁₂.subset (hadd_mem j hjd i hi))
    · have hjeq : j = d := by omega
      subst hjeq
      rw [hg'_mon, Polynomial.coeff_one]
      split_ifs
      · simpa using h1_L13
      · simpa using hp₁₃.subset h0_L12
  -- Algebraic proof that `truncBivar M (d + 1) g' = truncBivar M (d + 1) G`
  have hg'_eq_G : truncBivar M (d + 1) g' = truncBivar M (d + 1) G := by
    let δ_true : Polynomial RT := G - g_r
    have hδt_deg : ∀ j ≥ d, δ_true.coeff j = 0 := fun j hj ↦ by
      by_cases hjeq : j = d
      · subst hjeq; simp [δ_true, hG_mon, hgr_mon]
      · simp [δ_true, hG_deg j (by omega), hgr_deg j (by omega)]
    have hδt_r : ∀ j i, i < r → (δ_true.coeff j).coeff i = 0 := fun j i hi ↦ by
      by_cases hjd : j < d + 1
      · have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) hgr_eq
        simp only [coeff_truncBivar, hjd, ↓reduceIte, coeff_truncPoly, hi] at hEq
        dsimp only [δ_true]
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hEq, sub_self]
      · simp [δ_true, hG_deg j (by omega), hgr_deg j (by omega)]
    -- First-order binomial expansion: `G^e * H ≡ g_r^e * H + e * g_r^(e-1) * δ_true * H (mod t^M)`
    have hbinom : ∀ j i, i < M →
        (((G ^ e - (g_r ^ e + (e : Polynomial RT) * g_r ^ (e - 1) * δ_true)) * H).coeff j).coeff i =
          0 :=
      fun j i hi ↦
        coeff_mul_t_eq_zero_of_left (by
          have hGsplit : G = g_r + δ_true := by dsimp only [δ_true]; ring
          rw [hGsplit]
          exact pow_add_mod_two_mul g_r δ_true hδt_r e he) j i hi
    -- Reduce `δ_true * H` modulo monic `g_r`: `δ_true * H = g_r * qH + remH`, `deg_Y remH < d`
    let remH : Polynomial RT := (δ_true * H) %ₘ g_r
    let qH : Polynomial RT := (δ_true * H) /ₘ g_r
    have hdivH : δ_true * H = g_r * qH + remH := by
      rw [add_comm]; exact (Polynomial.modByMonic_add_div (δ_true * H) g_r).symm
    have hremH_deg : ∀ j ≥ d, remH.coeff j = 0 := fun j hj ↦ by
      have hlt := Polynomial.degree_modByMonic_lt (δ_true * H) hgr_monic
      have hgr_d : g_r.degree = (d : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hgr_monic.ne_zero]
        have : g_r.natDegree = d :=
          le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgr_deg)
            (Polynomial.le_natDegree_of_ne_zero (by rw [hgr_mon]; exact one_ne_zero))
        rw [this]
      rw [hgr_d] at hlt
      exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (by exact_mod_cast hj))
    -- Show `BivarModEq M (g_r^e) Rem ((e : Polynomial RT) * remH * g_r^(e-1))`
    have hRem_cong : BivarModEq M (g_r ^ e) Rem ((e : Polynomial RT) * remH * g_r ^ (e - 1)) := by
      refine bivarModEq_trans (bivarModEq_symm hRem_mod) ?_
      rw [hfe]
      refine ⟨H + (e : Polynomial RT) * qH, fun j i hi ↦ ?_⟩
      have hpow_split : g_r ^ e = g_r ^ (e - 1) * g_r := by
        cases e with | zero => omega | succ k => simp [pow_succ]
      have hid : G ^ e * H - (e : Polynomial RT) * remH * g_r ^ (e - 1) -
          (H + (e : Polynomial RT) * qH) * g_r ^ e =
          (G ^ e - (g_r ^ e + (e : Polynomial RT) * g_r ^ (e - 1) * δ_true)) * H := by
        have hsub : (e : Polynomial RT) * g_r ^ (e - 1) * (δ_true * H) =
            (e : Polynomial RT) * remH * g_r ^ (e - 1) +
            (e : Polynomial RT) * qH * g_r ^ e := by
          rw [hdivH, hpow_split]; ring
        linear_combination hsub
      rw [hid]; exact hbinom j i hi
    -- Both `Rem` and `(e : Polynomial RT) * remH * g_r^(e-1)` have `Y`-deg `< d * e`
    have hRem_eq_erem : ∀ j i, i < M →
        ((Rem - (e : Polynomial RT) * remH * g_r ^ (e - 1)).coeff j).coeff i = 0 := by
      refine bivarModEq_zero_of_deg_lt (D := d * e) hgr_pow_e.1
        (hmon_mod (g_r ^ e) (d * e) hgr_pow_e.2.1) (fun j hj i _ ↦ ?_) ?_
      · have hR0 : Rem.coeff j = 0 := by
          rw [← hRem_tr, coeff_truncBivar]; simp [show ¬ j < d * e by omega]
        have hE0 : ((e : Polynomial RT) * remH * g_r ^ (e - 1)).coeff j = 0 := by
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun pq hpq ↦ ?_
          have hs := Finset.mem_antidiagonal.mp hpq
          by_cases h1 : pq.1 < d
          · have : pq.2 > d * (e - 1) := by omega
            rw [hgr_pow_em1.1 pq.2 this, mul_zero]
          · have h2 : ((e : Polynomial RT) * remH).coeff pq.1 = 0 := by
              rw [show (e : Polynomial RT) = Polynomial.C (e : RT) by simp, Polynomial.coeff_C_mul,
                hremH_deg pq.1 (by omega), mul_zero]
            rw [h2, zero_mul]
        simp [hR0, hE0]
      · obtain ⟨W, hW⟩ := hRem_cong
        exact ⟨W, fun j i hi ↦ by simpa [sub_zero] using hW j i hi⟩
    -- From `Q₁ * g_r^(e-1) + Rem₁ ≡ Rem ≡ (e * remH) * g_r^(e-1) (mod t^M)`, deduce `Q₁ ≡ e * remH`
    have hQ₁_eq : ∀ j i, i < M → ((Q₁ - (e : Polynomial RT) * remH).coeff j).coeff i = 0 := by
      have hdiv_all : ∀ j i, i < M → ((Q₁ * g_r ^ (e - 1) + Rem₁ - Rem).coeff j).coeff i = 0 := by
        intro j i hi
        have hde_eq : d * (e - 1) + d = d * e := by
          cases e with | zero => omega | succ k => simp [Nat.mul_succ]
        by_cases hj : j < d * (e - 1) + d
        · have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) hQ₁_div
          simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi] at hEq
          rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hEq, sub_self]
        · have hR0 : Rem.coeff j = 0 := hRem_deg j (by omega)
          have hR1 : Rem₁.coeff j = 0 := by
            rw [← hRem₁_tr, coeff_truncBivar]; simp [show ¬ j < d * (e - 1) by omega]
          have hQg : (Q₁ * g_r ^ (e - 1)).coeff j = 0 := by
            rw [Polynomial.coeff_mul]
            refine Finset.sum_eq_zero fun pq hpq ↦ ?_
            have hs := Finset.mem_antidiagonal.mp hpq
            by_cases h1 : pq.1 < d
            · rw [hgr_pow_em1.1 pq.2 (by omega), mul_zero]
            · have : Q₁.coeff pq.1 = 0 := by rw [← hQ₁_tr, coeff_truncBivar]; simp [h1]
              rw [this, zero_mul]
          simp [hR0, hR1, hQg]
      have hRem₁_zero : ∀ j i, i < M → (Rem₁.coeff j).coeff i = 0 := by
        refine bivarModEq_zero_of_deg_lt (D := d * (e - 1)) hgr_pow_em1.1
          (hmon_mod (g_r ^ (e - 1)) (d * (e - 1)) hgr_pow_em1.2.1) (fun j hj i _ ↦ ?_) ?_
        · rw [← hRem₁_tr, coeff_truncBivar]; simp [show ¬ j < d * (e - 1) by omega]
        · refine ⟨(e : Polynomial RT) * remH - Q₁, fun j i hi ↦ ?_⟩
          have hid : Rem₁ - 0 - ((e : Polynomial RT) * remH - Q₁) * g_r ^ (e - 1) =
              (Q₁ * g_r ^ (e - 1) + Rem₁ - Rem) +
                (Rem - (e : Polynomial RT) * remH * g_r ^ (e - 1)) := by ring
          rw [hid, Polynomial.coeff_add, Polynomial.coeff_add, hdiv_all j i hi,
            hRem_eq_erem j i hi, add_zero]
      refine coeff_eq_zero_of_mul_monic_eq_zero (D := d * (e - 1)) hgr_pow_em1.1
        (hmon_mod (g_r ^ (e - 1)) (d * (e - 1)) hgr_pow_em1.2.1) (fun j i hi ↦ ?_)
      have hid : (Q₁ - (e : Polynomial RT) * remH) * g_r ^ (e - 1) =
          (Q₁ * g_r ^ (e - 1) + Rem₁ - Rem) +
            (Rem - (e : Polynomial RT) * remH * g_r ^ (e - 1)) - Rem₁ := by ring
      rw [hid, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_add, hdiv_all j i hi, hRem_eq_erem j i hi, hRem₁_zero j i hi]
      simp
    -- Scaling by `(e : F)⁻¹`: `q₁ ≡ remH (mod t^M)`
    have hq₁_eq : ∀ j i, i < M → ((q₁ - remH).coeff j).coeff i = 0 := by
      intro j i hi
      have he_ne : (e : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hscale : q₁ - remH =
          Polynomial.C (Polynomial.C (MvPolynomial.C (e : F)⁻¹)) *
            (Q₁ - (e : Polynomial RT) * remH) := by
        dsimp only [q₁]
        have hinv :
            Polynomial.C (Polynomial.C (MvPolynomial.C (e : F)⁻¹)) * (e : Polynomial RT) = 1 := by
          have he_cast :
              (e : Polynomial RT) = Polynomial.C (Polynomial.C (MvPolynomial.C (e : F))) := by
            simp
          rw [he_cast, ← Polynomial.C_mul, ← Polynomial.C_mul, ← map_mul, inv_mul_cancel₀ he_ne,
            map_one, Polynomial.C_1, Polynomial.C_1]
        calc Polynomial.C (Polynomial.C (MvPolynomial.C (e : F)⁻¹)) * Q₁ - remH
            = Polynomial.C (Polynomial.C (MvPolynomial.C (e : F)⁻¹)) * Q₁ -
                (Polynomial.C (Polynomial.C (MvPolynomial.C (e : F)⁻¹)) *
                  (e : Polynomial RT)) * remH := by
              rw [hinv, one_mul]
          _ = Polynomial.C (Polynomial.C (MvPolynomial.C (e : F)⁻¹)) *
                (Q₁ - (e : Polynomial RT) * remH) := by ring
      rw [hscale]
      exact coeff_mul_t_eq_zero_of_right hQ₁_eq j i hi
    -- Therefore `δ ≡ q₁ * u_r ≡ remH * u_r ≡ δ_true * H * u_r ≡ δ_true (mod (t^M, g_r))`!
    have hδ_cong_qu : BivarModEq M g_r qu δ := by
      refine ⟨Q_δ, fun j i hi ↦ ?_⟩
      by_cases hj : j < d + d
      · have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) hδ_div
        simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi,
          Polynomial.coeff_add] at hEq
        dsimp only [qu]
        simp only [Polynomial.coeff_sub]; rw [← hEq]; ring
      · have h1' : qu.coeff j = 0 := hqu_deg j (by omega)
        have h2' : δ.coeff j = 0 := by rw [← hδ_tr, coeff_truncBivar]; simp [show ¬ j < d by omega]
        have h3' : (Q_δ * g_r).coeff j = 0 := by
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun pq hpq ↦ ?_
          have hs := Finset.mem_antidiagonal.mp hpq
          by_cases h1 : pq.1 < d
          · rw [hgr_deg pq.2 (by omega), mul_zero]
          · have : Q_δ.coeff pq.1 = 0 := by rw [← hQδ_tr, coeff_truncBivar]; simp [h1]
            rw [this, zero_mul]
        simp [h1', h2', h3']
    have hqu_cong : BivarModEq M g_r (q₁ * u_r) qu := by
      refine bivarModEq_of_t_eq fun j i hi ↦ ?_
      have hq₁_deg : ∀ j' ≥ d, q₁.coeff j' = 0 := fun j' hj' ↦ by
        dsimp only [q₁]
        rw [Polynomial.coeff_C_mul]
        have : Q₁.coeff j' = 0 := by rw [← hQ₁_tr, coeff_truncBivar]; simp [show ¬ j' < d by omega]
        rw [this, mul_zero]
      have hq1_t : ∀ j' i', i' < M → ((q₁ - truncBivar M d q₁).coeff j').coeff i' = 0 := by
        intro j' i' hi'
        dsimp only [RT, R]
        by_cases hj' : j' < d
        · simp [hj', hi']
        · simp [hj', hq₁_deg j' (by omega)]
      have hu_t : ∀ j' i', i' < M → ((u_r - truncBivar M d u_r).coeff j').coeff i' = 0 := by
        intro j' i' hi'
        by_cases hj' : j' < d
        · simp [hj', hi']
        · simp [hj', hur_deg j' (by omega)]
      have hdiff : q₁ * u_r - qu =
          (q₁ - truncBivar M d q₁) * u_r + truncBivar M d q₁ * (u_r - truncBivar M d u_r) := by
        dsimp only [qu]; ring
      have hz : ((q₁ * u_r - qu).coeff j).coeff i = 0 := by
        rw [hdiff, Polynomial.coeff_add, Polynomial.coeff_add,
          coeff_mul_t_eq_zero_of_left hq1_t j i hi,
          coeff_mul_t_eq_zero_of_right hu_t j i hi, add_zero]
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero] at hz
      exact hz
    have hδ_cong_δt : BivarModEq M g_r (δ - δ_true) 0 := by
      have h1' : BivarModEq M g_r δ (q₁ * u_r) :=
        bivarModEq_symm (bivarModEq_trans hqu_cong hδ_cong_qu)
      have h2' : BivarModEq M g_r (q₁ * u_r) (remH * u_r) :=
        bivarModEq_mul (bivarModEq_of_t_eq fun j i hi ↦ by
          have hz := hq₁_eq j i hi
          rw [Polynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero] at hz
          exact hz) (bivarModEq_refl M g_r u_r)
      have h3' : BivarModEq M g_r (remH * u_r) (δ_true * (u_r * H)) := by
        refine ⟨-qH * u_r, fun j i hi ↦ ?_⟩
        have hid : remH * u_r - δ_true * (u_r * H) - (-qH * u_r) * g_r =
            (g_r * qH + remH - δ_true * H) * u_r := by ring
        rw [hid, ← hdivH]; simp
      have h4' : BivarModEq M g_r (δ_true * (u_r * H)) δ_true := by
        obtain ⟨W, hW⟩ := hur_inv
        refine ⟨δ_true * W, fun j i hi ↦ ?_⟩
        have hid : δ_true * (u_r * H) - δ_true - δ_true * W * g_r =
            δ_true * (u_r * H - 1 - W * g_r) := by ring
        rw [hid]
        exact coeff_mul_t_eq_zero_add hδt_r hW j i (by omega)
      have h5' := bivarModEq_trans h1' (bivarModEq_trans h2' (bivarModEq_trans h3' h4'))
      obtain ⟨W, hW⟩ := h5'
      exact ⟨W, fun j i hi ↦ by simpa [sub_zero] using hW j i hi⟩
    have hδ_eq_δt : ∀ j i, i < M → (δ.coeff j).coeff i = (δ_true.coeff j).coeff i := by
      have hz := bivarModEq_zero_of_deg_lt (D := d) hgr_deg (hmon_mod g_r d hgr_mon)
        (fun j hj i _ ↦ by
          have h1' : δ.coeff j = 0 := by
            rw [← hδ_tr, coeff_truncBivar]; simp [show ¬ j < d by omega]
          simp [h1', hδt_deg j hj]) hδ_cong_δt
      intro j i hi
      have h0 := hz j i hi
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero] at h0
      exact h0
    refine truncBivar_eq_of_coeff_eq fun j hj i hi ↦ ?_
    by_cases hjd : j < d
    · have h1' := hδ_eq_δt j i hi
      dsimp only [g', RT, R]
      simp only [Polynomial.coeff_add, coeff_truncBivar, hjd, ↓reduceIte, coeff_truncPoly, hi,
        Polynomial.coeff_monomial, Finsupp.single_apply, show d ≠ j by omega, add_zero, h1']
      dsimp only [δ_true]
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub]
      ring
    · have hjeq : j = d := by omega
      subst hjeq; simp [hg'_mon, hG_mon]
  have hpref : L <+: L₁₃ :=
    hp₁.trans (hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans (hp₆.trans (hp₇.trans (hp₈.trans
      (hp₉.trans (hp₁₀.trans (hp₁₁.trans (hp₁₂.trans hp₁₃)))))))))))
  have hlen : L₁₃.length ≤ L.length +
      100 * (s + m + 3) * P + 100 * (Nat.log 2 Dbig + Nat.log 2 e + 4) * P := by
    have hl₁' : L₁.length ≤ L.length + (6 * Nat.log 2 e + 4) * P := hl₁
    have hl₂' : L₂.length ≤ L₁.length + (6 * Nat.log 2 e + 4) * P := hl₂
    have hb3 : _ ≤ 15 * ((Nat.log 2 Dbig + 2) * P) := hensel_newton_bd F hde_le_Dbig
    have hb4 : _ ≤ 26 * ((s + m + 2) * P) := hensel_eval_bd F hde_le_Dbig
    have hb5 : _ ≤ 15 * ((Nat.log 2 Dbig + 2) * P) := hensel_newton_bd F hd_le_Dbig
    have hb6 : _ ≤ 12 * P := hensel_barrett_bd F hd hdem1_d_le
    have hb11 : M * d ≤ P := hensel_prod_le F hd_le_Dbig1
    have hb8 : _ ≤ 15 * ((Nat.log 2 Dbig + 2) * P) := hensel_newton_bd F hd_le_Dbig
    have hb9 : _ ≤ 3 * P := hensel_mul_le F hd_le_Dbig1
    have hb10 : _ ≤ 12 * P := hensel_barrett_bd F hd hdd_le
    have hsplit1 : 100 * (s + m + 3) * P = 100 * ((s + m + 2) * P) + 100 * P := by ring
    have hsplit2 : 100 * (Nat.log 2 Dbig + Nat.log 2 e + 4) * P =
        100 * ((Nat.log 2 Dbig + 2) * P) + 100 * (Nat.log 2 e * P) + 200 * P := by ring
    have hpow_sp : (6 * Nat.log 2 e + 4) * P = 6 * (Nat.log 2 e * P) + 4 * P := by ring
    have h0s : 0 ≤ (s + m + 2) * P := Nat.zero_le _
    have h0d : 0 ≤ (Nat.log 2 Dbig + 2) * P := Nat.zero_le _
    have h0e : 0 ≤ Nat.log 2 e * P := Nat.zero_le _
    linarith only [hl₁', hl₂', hl₃, hl₄, hl₄', hl₅, hl₆, hl₇, hl₈, hl₉, hl₁₀, hl₁₁, hl₁₂, hl₁₃,
      hb3, hb4, hb5, hb6, hb8, hb9, hb10, hb11, hP1, hsplit1, hsplit2, hpow_sp, h0s, h0d, h0e]
  have hlen' : L₁₃.length ≤ L.length +
      100 * (s + m + 3) * (polyMulComplexity F (2 * r) + 1) *
        (polyMulComplexity F (d * (e + 1) + 1) + 1) +
      100 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
        (polyMulComplexity F (2 * r) + 1) *
        (polyMulComplexity F (d * (e + 1) + 1) + 1) := by
    refine hlen.trans_eq ?_
    dsimp only [P, M, Dbig]
    ring
  exact ⟨g', L₁₃, hL₁₃, hpref, hlen', hg'_deg, hg'_mon, hg'_in, hg'_eq_G⟩

/-! ### Phase 2 of quadratic Hensel lifting: lifting the Bézout inverse `u_r → u'` -/

private theorem henselLiftStep_bezout {F : Type*} [Field F] [CharZero F] {m d e r s : ℕ}
    {L₁₃ : List (MvPolynomial (Fin m) F)} (hL₁₃ : IsArithSLPFrom m id L₁₃)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hr : 1 ≤ r)
    (α β : Fin m → F)
    {f : MvPolynomial (Fin (m + 1)) F} (hf : Arithmetic.ComputedWithin f s)
    {G H g_r g' u_r : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hfe : bivarHomLift α β f = G ^ e * H)
    (hG_deg : ∀ j > d, G.coeff j = 0)
    (hgr_deg : ∀ j > d, g_r.coeff j = 0)
    (hgr_eq : truncBivar r (d + 1) g_r = truncBivar r (d + 1) G)
    (hg'_deg : ∀ j > d, g'.coeff j = 0) (hg'_mon : g'.coeff d = 1)
    (hg'_in : BivarInSLP (2 * r) (d + 1) L₁₃ g')
    (hg'_eq_G : truncBivar (2 * r) (d + 1) g' = truncBivar (2 * r) (d + 1) G)
    (hur_deg : ∀ j ≥ d, u_r.coeff j = 0)
    (hur_in : BivarInSLP (2 * r) d L₁₃ u_r)
    (hur_inv : BivarModEq r g_r (u_r * H) 1) :
    ∃ (u' : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (L' : List (MvPolynomial (Fin m) F)),
      IsArithSLPFrom m id L' ∧ L₁₃ <+: L' ∧
      L'.length ≤ L₁₃.length +
        100 * (s + m + 3) * (polyMulComplexity F (2 * r) + 1) *
          (polyMulComplexity F (d * (e + 1) + 1) + 1) +
        100 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
          (polyMulComplexity F (2 * r) + 1) *
          (polyMulComplexity F (d * (e + 1) + 1) + 1) ∧
      (∀ j ≥ d, u'.coeff j = 0) ∧
      BivarInSLP (2 * r) d L' u' ∧
      BivarModEq (2 * r) g' (u' * H) 1 := by
  classical
  let R := MvPolynomial (Fin m) F
  let RT := Polynomial R
  let M := 2 * r
  let Dbig := d * (e + 1)
  have hg'_in : BivarInSLP M (d + 1) L₁₃ g' := hg'_in
  have hg'_eq_G : truncBivar M (d + 1) g' = truncBivar M (d + 1) G := hg'_eq_G
  have hur_in : BivarInSLP M d L₁₃ u_r := hur_in
  have hM : 1 ≤ M := by omega
  have hDbig_eq : Dbig = d * e + d := by dsimp only [Dbig]; ring
  have hd_le_de : d ≤ d * e := Nat.le_mul_of_pos_right d he
  have hd_le_Dbig : d ≤ Dbig := by omega
  have hDbig : 1 ≤ Dbig := by omega
  have hd_le_Dbig1 : d ≤ Dbig + 1 := by omega
  have hde1_le_Dbig1 : d * e + 1 ≤ Dbig + 1 := by omega
  have hdd_le : d + d ≤ Dbig + 1 := by omega
  have hde_d_le : d * e + d ≤ Dbig + 1 := by omega
  let P := (polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)
  have hP1 : 1 ≤ P := by dsimp only [P]; nlinarith
  have hmon_mod : ∀ (Q : Polynomial RT) (D : ℕ), Q.coeff D = 1 →
      ∀ i < M, (Q.coeff D).coeff i = if i = 0 then 1 else 0 := fun Q D htop i _ ↦ by
    rw [htop, Polynomial.coeff_one]
  have hrev_ready : ∀ (A : Polynomial RT) (D : ℕ), A.coeff D = 1 →
      ∀ i < M, ((revPoly D A).coeff 0).coeff i = if i = 0 then 1 else 0 := fun A D htop i _ ↦ by
    simp [htop, Polynomial.coeff_one]
  -- Step 8: Compute `g'^e` and `g'^(e+1)` and lift `u_r → u'`
  have hg'_pow_e := hensel_monic_pow_props g' e hg'_deg hg'_mon
  have hg'_pow_ep1 := hensel_monic_pow_props g' (e + 1) hg'_deg hg'_mon
  have hg'_monic : g'.Monic := by simpa using (hensel_monic_pow_props g' 1 hg'_deg hg'_mon).2.2
  obtain ⟨L₁₄, hL₁₄, hp₁₄, hl₁₄, hg'_e_mem⟩ :=
    hensel_bivarPow_inSLP hd hL₁₃ g' hg'_deg hg'_in e le_rfl
  obtain ⟨L₁₅, hL₁₅, hp₁₅, hl₁₅, h0_L15⟩ := hL₁₄.extend_const (0 : F)
  have hg'_padded : BivarInSLP M (d * e + 1) L₁₅ g' := fun j _ i hi ↦ by
    by_cases hjd : j < d + 1
    · exact hp₁₅.subset (hp₁₄.subset (hg'_in j hjd i hi))
    · rw [hg'_deg j (by omega), Polynomial.coeff_zero]; simpa using h0_L15
  obtain ⟨L₁₆, hL₁₆, hp₁₆, hl₁₆, hg'_ep1_raw⟩ :=
    bivarMul_inSLP (D := d * e + 1) hL₁₅ (hg'_e_mem.mono_list hp₁₅) hg'_padded
  have hg'_ep1_mem : BivarInSLP M (Dbig + 1) L₁₆ (g' ^ (e + 1)) := by
    have h1 : BivarInSLP M (Dbig + 1) L₁₆
        (truncBivar M (d * e + 1) (g' ^ e) * truncBivar M (d * e + 1) g') :=
      hg'_ep1_raw.mono_deg le_rfl (by omega)
    refine h1.of_truncBivar_eq ?_
    refine truncBivar_eq_of_coeff_eq fun j _ i hi ↦ ?_
    rw [pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    by_cases h1' : pq.1 < d * e + 1
    · by_cases h2' : pq.2 < d * e + 1
      · simp only [coeff_truncBivar, h1', h2', ↓reduceIte, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun uv huv ↦ ?_
        have hs := Finset.mem_antidiagonal.mp huv
        simp [show uv.1 < M by omega, show uv.2 < M by omega]
      · simp [h2', hg'_deg pq.2 (by omega)]
    · simp [h1', hg'_pow_e.1 pq.1 (by omega)]
  -- Compute reciprocal `W_ep1` of `revPoly Dbig (g'^(e+1))` mod `(t^M, Y^Dbig)`
  obtain ⟨W_ep1, L₁₇, hL₁₇, hp₁₇, hl₁₇, hWep1_mem, _, hWep1_inv⟩ :=
    newtonInv_inSLP (K := Dbig) hL₁₆ hDbig
      (bivarInSLP_revPoly (by omega) hg'_ep1_mem)
      (hrev_ready (g' ^ (e + 1)) Dbig hg'_pow_ep1.2.1)
  -- Evaluate `bivarHomLift α β f` mod `(t^M, g'^(e+1))`
  obtain ⟨Rem₂, L₁₈, hL₁₈, hp₁₈, hl₁₈, hRem₂_mem, hRem₂_tr, hRem₂_mod⟩ :=
    evalCircuitMod_inSLP (D := Dbig) hL₁₇ hDbig hM α β hg'_pow_ep1.1
      (hg'_ep1_mem.mono_list hp₁₇) hWep1_mem hWep1_inv hf
  -- Divide `Rem₂` by `g'^e` (reciprocal `W_e'` at `K = d`) to get `h' ≡ H (mod (t^M, g'))`
  obtain ⟨W_e', L₁₉, hL₁₉, hp₁₉, hl₁₉, hWe'_mem, _, hWe'_inv⟩ :=
    newtonInv_inSLP (K := d) hL₁₈ hd
      (bivarInSLP_revPoly (by omega)
        (hg'_e_mem.mono_list (hp₁₅.trans (hp₁₆.trans (hp₁₇.trans hp₁₈)))))
      (hrev_ready (g' ^ e) (d * e) hg'_pow_e.2.1)
  have hRem₂_deg : ∀ j ≥ d * e + d, Rem₂.coeff j = 0 := fun j hj ↦ by
    rw [← hRem₂_tr, coeff_truncBivar]
    simp [show ¬ j < Dbig by omega]
  have hRem₂_mem' : BivarInSLP M (d * e + d) L₁₉ Rem₂ := by
    have hDbig_eq' : d * e + d = Dbig := by dsimp only [Dbig]; ring
    rw [hDbig_eq']; exact hRem₂_mem.mono_list hp₁₉
  obtain ⟨h', Rem₃, L₂₀, hL₂₀, hp₂₀, hl₂₀, hh'_mem, _, hh'_tr, hRem₃_tr, hh'_div⟩ :=
    barrettDivRem_inSLP (D := d * e) (K := d) hL₁₉ hd hg'_pow_e.1
      (hg'_e_mem.mono_list (hp₁₅.trans (hp₁₆.trans (hp₁₇.trans (hp₁₈.trans hp₁₉)))))
      hWe'_mem hRem₂_mem' hWe'_inv
  -- Step 9: Newton-lift `u' := (u_r * (2 - (u_r * h' mod g'))) mod g'`
  obtain ⟨W_g', L₂₁, hL₂₁, hp₂₁, hl₂₁, hWg'_mem, _, hWg'_inv⟩ :=
    newtonInv_inSLP (K := d) hL₂₀ hd
      (bivarInSLP_revPoly (by omega)
        (hg'_in.mono_list (hp₁₄.trans (hp₁₅.trans (hp₁₆.trans (hp₁₇.trans
          (hp₁₈.trans (hp₁₉.trans hp₂₀))))))))
      (hrev_ready g' d hg'_mon)
  have hur_L21 : BivarInSLP M d L₂₁ u_r :=
    hur_in.mono_list (hp₁₄.trans (hp₁₅.trans (hp₁₆.trans (hp₁₇.trans (hp₁₈.trans
      (hp₁₉.trans (hp₂₀.trans hp₂₁)))))))
  obtain ⟨L₂₂, hL₂₂, hp₂₂, hl₂₂, huh_mem⟩ :=
    bivarMul_inSLP (D := d) hL₂₁ hur_L21 (hh'_mem.mono_list hp₂₁)
  let uh := truncBivar M d u_r * truncBivar M d h'
  have huh_deg : ∀ j ≥ d + d, uh.coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hs := Finset.mem_antidiagonal.mp hpq
    by_cases h1 : pq.1 < d
    · simp [show ¬ pq.2 < d by omega]
    · simp [h1]
  have hg'_L22 : BivarInSLP M (d + 1) L₂₂ g' :=
    hg'_in.mono_list (hp₁₄.trans (hp₁₅.trans (hp₁₆.trans (hp₁₇.trans (hp₁₈.trans
      (hp₁₉.trans (hp₂₀.trans (hp₂₁.trans hp₂₂))))))))
  obtain ⟨Q_p1, p₁, L₂₃, hL₂₃, hp₂₃, hl₂₃, _, hp₁_mem, hQp1_tr, hp₁_tr, hp₁_div⟩ :=
    barrettDivRem_inSLP (D := d) (K := d) hL₂₂ hd hg'_deg
      hg'_L22 (hWg'_mem.mono_list hp₂₂) (huh_mem.mono_deg le_rfl (by omega)) hWg'_inv
  obtain ⟨L₂₄, hL₂₄, hp₂₄, hl₂₄, h2_mem⟩ :=
    bivarConst_inSLP (M := M) (D := d) hL₂₃ (Polynomial.C (Polynomial.C (2 : F)))
  have h2_eq : Polynomial.map (Polynomial.mapRingHom (MvPolynomial.C : F →+* R))
      (Polynomial.C (Polynomial.C (2 : F))) =
      (Polynomial.C (Polynomial.C (MvPolynomial.C (2 : F))) : Polynomial RT) := by
    simp [Polynomial.map_C]
  rw [h2_eq] at h2_mem
  obtain ⟨L₂₅, hL₂₅, hp₂₅, hl₂₅, h2sub_mem⟩ :=
    bivarSub_inSLP (D := d) hL₂₄ h2_mem (hp₁_mem.mono_list hp₂₄)
  let twoSub := Polynomial.C (Polynomial.C (MvPolynomial.C (2 : F))) - p₁
  obtain ⟨L₂₆, hL₂₆, hp₂₆, hl₂₆, hu2_mem⟩ :=
    bivarMul_inSLP (D := d) hL₂₅ (hur_L21.mono_list (hp₂₂.trans (hp₂₃.trans (hp₂₄.trans hp₂₅))))
      h2sub_mem
  let u2 := truncBivar M d u_r * truncBivar M d twoSub
  have hu2_deg : ∀ j ≥ d + d, u2.coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hs := Finset.mem_antidiagonal.mp hpq
    by_cases h1 : pq.1 < d
    · simp [show ¬ pq.2 < d by omega]
    · simp [h1]
  obtain ⟨Q_u', u', L₂₇, hL₂₇, hp₂₇, hl₂₇, _, hu'_mem, hQu'_tr, hu'_tr, hu'_div⟩ :=
    barrettDivRem_inSLP (D := d) (K := d) hL₂₆ hd hg'_deg
      (hg'_L22.mono_list (hp₂₃.trans (hp₂₄.trans (hp₂₅.trans hp₂₆))))
      (hWg'_mem.mono_list (hp₂₂.trans (hp₂₃.trans (hp₂₄.trans (hp₂₅.trans hp₂₆)))))
      (hu2_mem.mono_deg le_rfl (by omega)) hWg'_inv
  -- Algebraic proof that `BivarModEq M g' (u' * H) 1`
  have hu'_inv : BivarModEq M g' (u' * H) 1 := by
    -- First show `h' ≡ H (mod (t^M, g'))`
    have hh'_cong : BivarModEq M g' h' H := by
      let remH' : Polynomial RT := H %ₘ g'
      let qH' : Polynomial RT := H /ₘ g'
      have hdivH' : H = g' * qH' + remH' := by
        rw [add_comm]; exact (Polynomial.modByMonic_add_div H g').symm
      have hremH'_deg : ∀ j ≥ d, remH'.coeff j = 0 := fun j hj ↦ by
        have hlt := Polynomial.degree_modByMonic_lt H hg'_monic
        have hg'_d : g'.degree = (d : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hg'_monic.ne_zero]
          have : g'.natDegree = d :=
            le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hg'_deg)
              (Polynomial.le_natDegree_of_ne_zero (by rw [hg'_mon]; exact one_ne_zero))
          rw [this]
        rw [hg'_d] at hlt
        exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (by exact_mod_cast hj))
      have hGg'_t : ∀ j i, i < M → ((G - g').coeff j).coeff i = 0 := fun j i hi ↦ by
        by_cases hjd : j < d + 1
        · have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) hg'_eq_G
          simp only [coeff_truncBivar, hjd, ↓reduceIte, coeff_truncPoly, hi] at hEq
          rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hEq, sub_self]
        · simp [hG_deg j (by omega), hg'_deg j (by omega)]
      have hGpow_t : ∀ k : ℕ, ∀ j i, i < M → ((G ^ k - g' ^ k).coeff j).coeff i = 0 := by
        intro k
        induction k with
        | zero => intro j i _; simp
        | succ k ih =>
          intro j i hi
          have hid : G ^ (k + 1) - g' ^ (k + 1) = (G ^ k - g' ^ k) * G + g' ^ k * (G - g') := by
            rw [pow_succ, pow_succ]; ring
          rw [hid, Polynomial.coeff_add, Polynomial.coeff_add,
            coeff_mul_t_eq_zero_of_left ih j i hi,
            coeff_mul_t_eq_zero_of_right hGg'_t j i hi, add_zero]
      have hRem₂_eq : ∀ j i, i < M → ((Rem₂ - remH' * g' ^ e).coeff j).coeff i = 0 := by
        refine bivarModEq_zero_of_deg_lt (D := Dbig) hg'_pow_ep1.1
          (hmon_mod (g' ^ (e + 1)) Dbig hg'_pow_ep1.2.1) (fun j hj i _ ↦ ?_) ?_
        · have hR0 : Rem₂.coeff j = 0 := by
            rw [← hRem₂_tr, coeff_truncBivar]; simp [show ¬ j < Dbig by omega]
          have hE0 : (remH' * g' ^ e).coeff j = 0 := by
            rw [Polynomial.coeff_mul]
            refine Finset.sum_eq_zero fun pq hpq ↦ ?_
            have hs := Finset.mem_antidiagonal.mp hpq
            have hDbig_eq : d * e + d = Dbig := by dsimp only [Dbig]; ring
            by_cases h1 : pq.1 < d
            · rw [hg'_pow_e.1 pq.2 (by omega), mul_zero]
            · rw [hremH'_deg pq.1 (by omega), zero_mul]
          simp [hR0, hE0]
        · have hcong : BivarModEq M (g' ^ (e + 1)) Rem₂ (remH' * g' ^ e) := by
            refine bivarModEq_trans (bivarModEq_symm hRem₂_mod) ?_
            rw [hfe]
            refine ⟨qH', fun j i hi ↦ ?_⟩
            have hid : G ^ e * H - remH' * g' ^ e - qH' * g' ^ (e + 1) =
                (G ^ e - g' ^ e) * H + g' ^ e * (H - g' * qH' - remH') := by
              rw [pow_succ]; ring
            rw [hid, hdivH']
            have h0' : g' * qH' + remH' - g' * qH' - remH' = 0 := by ring
            rw [h0', mul_zero, add_zero]
            exact coeff_mul_t_eq_zero_of_left (hGpow_t e) j i hi
          obtain ⟨W, hW⟩ := hcong
          exact ⟨W, fun j i hi ↦ by simpa [sub_zero] using hW j i hi⟩
      have hdiv_all : ∀ j i, i < M → ((h' * g' ^ e + Rem₃ - Rem₂).coeff j).coeff i = 0 := by
        intro j i hi
        have hDbig_eq : d * e + d = Dbig := by dsimp only [Dbig]; ring
        by_cases hj : j < d * e + d
        · have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) hh'_div
          simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi] at hEq
          rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hEq, sub_self]
        · have hR0 : Rem₂.coeff j = 0 := hRem₂_deg j (by omega)
          have hR3 : Rem₃.coeff j = 0 := by
            rw [← hRem₃_tr, coeff_truncBivar]; simp [show ¬ j < d * e by omega]
          have hhg : (h' * g' ^ e).coeff j = 0 := by
            rw [Polynomial.coeff_mul]
            refine Finset.sum_eq_zero fun pq hpq ↦ ?_
            have hs := Finset.mem_antidiagonal.mp hpq
            by_cases h1 : pq.1 < d
            · rw [hg'_pow_e.1 pq.2 (by omega), mul_zero]
            · have : h'.coeff pq.1 = 0 := by rw [← hh'_tr, coeff_truncBivar]; simp [h1]
              rw [this, zero_mul]
          simp [hR0, hR3, hhg]
      have hRem₃_zero : ∀ j i, i < M → (Rem₃.coeff j).coeff i = 0 := by
        refine bivarModEq_zero_of_deg_lt (D := d * e) hg'_pow_e.1
          (hmon_mod (g' ^ e) (d * e) hg'_pow_e.2.1) (fun j hj i _ ↦ ?_) ?_
        · rw [← hRem₃_tr, coeff_truncBivar]; simp [show ¬ j < d * e by omega]
        · refine ⟨remH' - h', fun j i hi ↦ ?_⟩
          have hid : Rem₃ - 0 - (remH' - h') * g' ^ e =
              (h' * g' ^ e + Rem₃ - Rem₂) + (Rem₂ - remH' * g' ^ e) := by ring
          rw [hid, Polynomial.coeff_add, Polynomial.coeff_add, hdiv_all j i hi,
            hRem₂_eq j i hi, add_zero]
      have hh'_eq_remH' : ∀ j i, i < M → ((h' - remH').coeff j).coeff i = 0 := by
        refine coeff_eq_zero_of_mul_monic_eq_zero (D := d * e) hg'_pow_e.1
          (hmon_mod (g' ^ e) (d * e) hg'_pow_e.2.1) (fun j i hi ↦ ?_)
        have hid : (h' - remH') * g' ^ e =
            (h' * g' ^ e + Rem₃ - Rem₂) + (Rem₂ - remH' * g' ^ e) - Rem₃ := by ring
        rw [hid, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
          Polynomial.coeff_add, hdiv_all j i hi, hRem₂_eq j i hi, hRem₃_zero j i hi]
        simp
      refine ⟨-qH', fun j i hi ↦ ?_⟩
      have hid : h' - H - (-qH') * g' = h' - remH' := by rw [hdivH']; ring
      rw [hid]; exact hh'_eq_remH' j i hi
    -- Next show `u' ≡ u_r * (2 - u_r * H) (mod (t^M, g'))`
    have hp₁_cong : BivarModEq M g' p₁ (u_r * h') := by
      have h1' : BivarModEq M g' uh p₁ := by
        refine ⟨Q_p1, fun j i hi ↦ ?_⟩
        by_cases hj : j < d + d
        · have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) hp₁_div
          simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi,
            Polynomial.coeff_add] at hEq
          dsimp only [uh]
          simp only [Polynomial.coeff_sub]; rw [← hEq]; ring
        · have h1'' : uh.coeff j = 0 := huh_deg j (by omega)
          have h2'' : p₁.coeff j = 0 := by
            rw [← hp₁_tr, coeff_truncBivar]; simp [show ¬ j < d by omega]
          have h3'' : (Q_p1 * g').coeff j = 0 := by
            rw [Polynomial.coeff_mul]
            refine Finset.sum_eq_zero fun pq hpq ↦ ?_
            have hs := Finset.mem_antidiagonal.mp hpq
            by_cases h1 : pq.1 < d
            · rw [hg'_deg pq.2 (by omega), mul_zero]
            · have : Q_p1.coeff pq.1 = 0 := by rw [← hQp1_tr, coeff_truncBivar]; simp [h1]
              rw [this, zero_mul]
          simp [h1'', h2'', h3'']
      have h2' : BivarModEq M g' (u_r * h') uh := by
        refine bivarModEq_of_t_eq fun j i hi ↦ ?_
        have hu_t : ∀ j' i', i' < M → ((u_r - truncBivar M d u_r).coeff j').coeff i' = 0 := by
          intro j' i' hi'
          by_cases hj' : j' < d
          · simp [hj', hi']
          · simp [hj', hur_deg j' (by omega)]
        have hh_t : ∀ j' i', i' < M → ((h' - truncBivar M d h').coeff j').coeff i' = 0 := by
          intro j' i' _
          rw [hh'_tr, sub_self, Polynomial.coeff_zero, Polynomial.coeff_zero]
        have hdiff : u_r * h' - uh =
            (u_r - truncBivar M d u_r) * h' + truncBivar M d u_r * (h' - truncBivar M d h') := by
          dsimp only [uh]; ring
        have hz : ((u_r * h' - uh).coeff j).coeff i = 0 := by
          rw [hdiff, Polynomial.coeff_add, Polynomial.coeff_add,
            coeff_mul_t_eq_zero_of_left hu_t j i hi,
            coeff_mul_t_eq_zero_of_right hh_t j i hi, add_zero]
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero] at hz
        exact hz
      exact bivarModEq_symm (bivarModEq_trans h2' h1')
    have hu'_cong : BivarModEq M g' u' (u_r * twoSub) := by
      have h1' : BivarModEq M g' u2 u' := by
        refine ⟨Q_u', fun j i hi ↦ ?_⟩
        by_cases hj : j < d + d
        · have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) hu'_div
          simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi,
            Polynomial.coeff_add] at hEq
          dsimp only [u2]
          simp only [Polynomial.coeff_sub]; rw [← hEq]; ring
        · have h1'' : u2.coeff j = 0 := hu2_deg j (by omega)
          have h2'' : u'.coeff j = 0 := by
            rw [← hu'_tr, coeff_truncBivar]; simp [show ¬ j < d by omega]
          have h3'' : (Q_u' * g').coeff j = 0 := by
            rw [Polynomial.coeff_mul]
            refine Finset.sum_eq_zero fun pq hpq ↦ ?_
            have hs := Finset.mem_antidiagonal.mp hpq
            by_cases h1 : pq.1 < d
            · rw [hg'_deg pq.2 (by omega), mul_zero]
            · have : Q_u'.coeff pq.1 = 0 := by rw [← hQu'_tr, coeff_truncBivar]; simp [h1]
              rw [this, zero_mul]
          simp [h1'', h2'', h3'']
      have h2' : BivarModEq M g' (u_r * twoSub) u2 := by
        refine bivarModEq_of_t_eq fun j i hi ↦ ?_
        have hu_t : ∀ j' i', i' < M → ((u_r - truncBivar M d u_r).coeff j').coeff i' = 0 := by
          intro j' i' hi'
          by_cases hj' : j' < d
          · simp [hj', hi']
          · simp [hj', hur_deg j' (by omega)]
        have hts_t : ∀ j' i', i' < M →
            ((twoSub - truncBivar M d twoSub).coeff j').coeff i' = 0 := by
          intro j' i' hi'
          by_cases hj' : j' < d
          · simp [hj', hi']
          · have hp0 : p₁.coeff j' = 0 := by rw [← hp₁_tr, coeff_truncBivar]; simp [hj']
            have h20 :
                (Polynomial.C (Polynomial.C (MvPolynomial.C (2 : F))) :
                  Polynomial RT).coeff j' = 0 := by
              rw [Polynomial.coeff_C]; simp [show j' ≠ 0 by omega]
            simp [twoSub, hj', hp0, h20]
        have hdiff : u_r * twoSub - u2 =
            (u_r - truncBivar M d u_r) * twoSub +
              truncBivar M d u_r * (twoSub - truncBivar M d twoSub) := by
          dsimp only [u2]; ring
        have hz : ((u_r * twoSub - u2).coeff j).coeff i = 0 := by
          rw [hdiff, Polynomial.coeff_add, Polynomial.coeff_add,
            coeff_mul_t_eq_zero_of_left hu_t j i hi,
            coeff_mul_t_eq_zero_of_right hts_t j i hi, add_zero]
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero] at hz
        exact hz
      exact bivarModEq_symm (bivarModEq_trans h2' h1')
    have h2_eq : (Polynomial.C (Polynomial.C (MvPolynomial.C (2 : F))) : Polynomial RT) = 2 := by
      simp only [map_ofNat]
    have htwoSub_cong : BivarModEq M g' twoSub (2 - u_r * H) := by
      dsimp only [twoSub]; rw [h2_eq]
      have h1' : BivarModEq M g' p₁ (u_r * H) :=
        bivarModEq_trans hp₁_cong (bivarModEq_mul (bivarModEq_refl M g' u_r) hh'_cong)
      obtain ⟨W, hW⟩ := h1'
      refine ⟨-W, fun j i hi ↦ ?_⟩
      have hid : 2 - p₁ - (2 - u_r * H) - (-W) * g' = -(p₁ - u_r * H - W * g') := by ring
      rw [hid, Polynomial.coeff_neg, Polynomial.coeff_neg, hW j i hi, neg_zero]
    have hu'H_cong : BivarModEq M g' (u' * H) (u_r * (2 - u_r * H) * H) :=
      bivarModEq_mul (bivarModEq_trans hu'_cong
        (bivarModEq_mul (bivarModEq_refl M g' u_r) htwoSub_cong)) (bivarModEq_refl M g' H)
    -- Finally, `1 - u_r * (2 - u_r * H) * H = (1 - u_r * H)^2 ≡ 0 (mod (t^(2r), g'))`
    have hquad : BivarModEq M g' (u_r * (2 - u_r * H) * H) 1 := by
      obtain ⟨W, hW⟩ := hur_inv
      have hgr_g'_r : ∀ j i, i < r → ((g_r - g').coeff j).coeff i = 0 := fun j i hi ↦ by
        by_cases hjd : j < d + 1
        · have h1' := congrArg (fun Z ↦ (Z.coeff j).coeff i) hgr_eq
          have h2' := congrArg (fun Z ↦ (Z.coeff j).coeff i) hg'_eq_G
          have hiM : i < M := by omega
          simp only [coeff_truncBivar, hjd, ↓reduceIte, coeff_truncPoly, hi] at h1'
          simp only [coeff_truncBivar, hjd, ↓reduceIte, coeff_truncPoly, hiM] at h2'
          rw [Polynomial.coeff_sub, Polynomial.coeff_sub, h1', ← h2', sub_self]
        · simp [hgr_deg j (by omega), hg'_deg j (by omega)]
      have hE_r : ∀ j i, i < r → ((u_r * H - 1 - W * g').coeff j).coeff i = 0 := fun j i hi ↦ by
        have hid : u_r * H - 1 - W * g' = (u_r * H - 1 - W * g_r) + W * (g_r - g') := by ring
        rw [hid, Polynomial.coeff_add, Polynomial.coeff_add, hW j i hi,
          coeff_mul_t_eq_zero_of_right hgr_g'_r j i hi, add_zero]
      refine ⟨-W * (2 * (u_r * H - 1) - W * g'), fun j i hi ↦ ?_⟩
      have hid : u_r * (2 - u_r * H) * H - 1 - (-W * (2 * (u_r * H - 1) - W * g')) * g' =
          -((u_r * H - 1 - W * g') * (u_r * H - 1 - W * g')) := by ring
      rw [hid, Polynomial.coeff_neg, Polynomial.coeff_neg,
        coeff_mul_t_eq_zero_add hE_r hE_r j i (by omega), neg_zero]
    exact bivarModEq_trans hu'H_cong hquad
  -- Assemble prefix, gate count, and all postconditions
  have hpref : L₁₃ <+: L₂₇ :=
    hp₁₄.trans (hp₁₅.trans (hp₁₆.trans (hp₁₇.trans (hp₁₈.trans (hp₁₉.trans (hp₂₀.trans
      (hp₂₁.trans (hp₂₂.trans (hp₂₃.trans (hp₂₄.trans (hp₂₅.trans (hp₂₆.trans hp₂₇))))))))))))
  have hlen : L₂₇.length ≤ L₁₃.length +
      100 * (s + m + 3) * P + 100 * (Nat.log 2 Dbig + Nat.log 2 e + 4) * P := by
    have hl₁₄' : L₁₄.length ≤ L₁₃.length + (6 * Nat.log 2 e + 4) * P := hl₁₄
    have hb11 : M * d ≤ P := hensel_prod_le F hd_le_Dbig1
    have hb16 : _ ≤ 3 * P := hensel_mul_le F hde1_le_Dbig1
    have hb17 : _ ≤ 15 * ((Nat.log 2 Dbig + 2) * P) :=
      hensel_newton_bd F (M := M) (Dbig := Dbig) (K := Dbig) le_rfl
    have hb18 : _ ≤ 26 * ((s + m + 2) * P) :=
      hensel_eval_bd F (M := M) (Dbig := Dbig) (s := s) (m := m) (D := Dbig) le_rfl
    have hb19 : _ ≤ 15 * ((Nat.log 2 Dbig + 2) * P) := hensel_newton_bd F hd_le_Dbig
    have hb20 : _ ≤ 12 * P := hensel_barrett_bd F hd hde_d_le
    have hb21 : _ ≤ 15 * ((Nat.log 2 Dbig + 2) * P) := hensel_newton_bd F hd_le_Dbig
    have hb22 : _ ≤ 3 * P := hensel_mul_le F hd_le_Dbig1
    have hb23 : _ ≤ 12 * P := hensel_barrett_bd F hd hdd_le
    have hb25 : 3 * (M * d) ≤ 3 * P := by linarith only [hb11]
    have hb26 : _ ≤ 3 * P := hensel_mul_le F hd_le_Dbig1
    have hb27 : _ ≤ 12 * P := hensel_barrett_bd F hd hdd_le
    have hsplit1 : 100 * (s + m + 3) * P = 100 * ((s + m + 2) * P) + 100 * P := by ring
    have hsplit2 : 100 * (Nat.log 2 Dbig + Nat.log 2 e + 4) * P =
        100 * ((Nat.log 2 Dbig + 2) * P) + 100 * (Nat.log 2 e * P) + 200 * P := by ring
    have hpow_sp : (6 * Nat.log 2 e + 4) * P = 6 * (Nat.log 2 e * P) + 4 * P := by ring
    have h0s : 0 ≤ (s + m + 2) * P := Nat.zero_le _
    have h0d : 0 ≤ (Nat.log 2 Dbig + 2) * P := Nat.zero_le _
    have h0e : 0 ≤ Nat.log 2 e * P := Nat.zero_le _
    linarith only [hl₁₄', hl₁₅, hl₁₆, hl₁₇, hl₁₈, hl₁₉, hl₂₀, hl₂₁, hl₂₂, hl₂₃, hl₂₄, hl₂₅, hl₂₆,
      hl₂₇, hb11, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb25, hb26, hb27, hP1, hsplit1,
      hsplit2, hpow_sp, h0s, h0d, h0e]
  have hlen' : L₂₇.length ≤ L₁₃.length +
      100 * (s + m + 3) * (polyMulComplexity F (2 * r) + 1) *
        (polyMulComplexity F (d * (e + 1) + 1) + 1) +
      100 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
        (polyMulComplexity F (2 * r) + 1) *
        (polyMulComplexity F (d * (e + 1) + 1) + 1) := by
    refine hlen.trans_eq ?_
    dsimp only [P, M, Dbig]
    ring
  have hu'_deg : ∀ j ≥ d, u'.coeff j = 0 := fun j hj ↦ by
    rw [← hu'_tr, coeff_truncBivar]; simp [show ¬ j < d by omega]
  exact ⟨u', L₂₇, hL₂₇, hpref, hlen', hu'_deg, hu'_mem, hu'_inv⟩

/-! ### Single quadratic Hensel-lifting step `r → 2 * r` -/

/-- One quadratic single-factor Hensel-lifting step doubling precision from `r` to `2 * r`:
given monic `g_r` (`Y`-degree `d`, `truncBivar r (d+1) g_r = truncBivar r (d+1) G`) and
`u_r` (`Y`-degree `< d`, `u_r * H ≡ 1 (mod (t^r, g_r))`), computes monic `g_{2r}` agreeing with `G`
modulo `t^{2r}` and `u_{2r}` with `u_{2r} * H ≡ 1 (mod (t^{2r}, g_{2r}))`. -/
theorem henselLiftStep_inSLP {F : Type*} [Field F] [CharZero F] {m d e r s : ℕ}
    {L : List (MvPolynomial (Fin m) F)} (hL : IsArithSLPFrom m id L)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hr : 1 ≤ r)
    (α β : Fin m → F)
    {f : MvPolynomial (Fin (m + 1)) F} (hf : Arithmetic.ComputedWithin f s)
    {G H g_r u_r : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hfe : bivarHomLift α β f = G ^ e * H)
    (hG_deg : ∀ j > d, G.coeff j = 0) (hG_mon : G.coeff d = 1)
    (hgr_deg : ∀ j > d, g_r.coeff j = 0) (hgr_mon : g_r.coeff d = 1)
    (hgr_in : BivarInSLP (2 * r) (d + 1) L g_r)
    (hgr_eq : truncBivar r (d + 1) g_r = truncBivar r (d + 1) G)
    (hur_deg : ∀ j ≥ d, u_r.coeff j = 0)
    (hur_in : BivarInSLP (2 * r) d L u_r)
    (hur_inv : BivarModEq r g_r (u_r * H) 1) :
    ∃ (g' u' : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (L' : List (MvPolynomial (Fin m) F)),
      IsArithSLPFrom m id L' ∧ L <+: L' ∧
      L'.length ≤ L.length +
        200 * (s + m + 3) * (polyMulComplexity F (2 * r) + 1) *
          (polyMulComplexity F (d * (e + 1) + 1) + 1) +
        200 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
          (polyMulComplexity F (2 * r) + 1) *
          (polyMulComplexity F (d * (e + 1) + 1) + 1) ∧
      (∀ j > d, g'.coeff j = 0) ∧ g'.coeff d = 1 ∧
      BivarInSLP (2 * r) (d + 1) L' g' ∧
      truncBivar (2 * r) (d + 1) g' = truncBivar (2 * r) (d + 1) G ∧
      (∀ j ≥ d, u'.coeff j = 0) ∧
      BivarInSLP (2 * r) d L' u' ∧
      BivarModEq (2 * r) g' (u' * H) 1 := by
  obtain ⟨g', L₁, hL₁, hp₁, hl₁, hg'_deg, hg'_mon, hg'_in, hg'_eq⟩ :=
    henselLiftStep_factor hL hd he hr α β hf hfe hG_deg hG_mon hgr_deg hgr_mon hgr_in hgr_eq
      hur_deg hur_in hur_inv
  obtain ⟨u', L₂, hL₂, hp₂, hl₂, hu'_deg, hu'_in, hu'_inv⟩ :=
    henselLiftStep_bezout hL₁ hd he hr α β hf hfe hG_deg hgr_deg hgr_eq hg'_deg hg'_mon hg'_in
      hg'_eq hur_deg (hur_in.mono_list hp₁) hur_inv
  refine ⟨g', u', L₂, hL₂, hp₁.trans hp₂, ?_, hg'_deg, hg'_mon, hg'_in.mono_list hp₂, hg'_eq,
    hu'_deg, hu'_in, hu'_inv⟩
  have h200a : 200 * (s + m + 3) * (polyMulComplexity F (2 * r) + 1) *
      (polyMulComplexity F (d * (e + 1) + 1) + 1) =
      100 * (s + m + 3) * (polyMulComplexity F (2 * r) + 1) *
        (polyMulComplexity F (d * (e + 1) + 1) + 1) +
      100 * (s + m + 3) * (polyMulComplexity F (2 * r) + 1) *
        (polyMulComplexity F (d * (e + 1) + 1) + 1) := by ring
  have h200b : 200 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
      (polyMulComplexity F (2 * r) + 1) * (polyMulComplexity F (d * (e + 1) + 1) + 1) =
      100 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
        (polyMulComplexity F (2 * r) + 1) * (polyMulComplexity F (d * (e + 1) + 1) + 1) +
      100 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
        (polyMulComplexity F (2 * r) + 1) * (polyMulComplexity F (d * (e + 1) + 1) + 1) := by ring
  linarith only [hl₁, hl₂, h200a, h200b]

end PaperLib.Computability
