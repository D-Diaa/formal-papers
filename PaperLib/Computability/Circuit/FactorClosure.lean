/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Circuit.ParameterizedRootPoly
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Depth and Formula Closure Under Polynomial Factorization

This module establishes constant-depth and formula closure under multivariate polynomial
factorization in zero or large characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`) inside
`namespace PaperLib.Computability.Circuit`, proved under standard Lean axioms. Combining valid
affine preprocessing, Hasse multiplicity reduction, parameterized Flajolet--Soria power-series root
truncation (`paramRootPoly`), and the Andrews--Wigderson rational symmetric gadget shows that
unbounded-fan-in formulas (`SPFormula`), unbounded-fan-in circuits (`SPCircuit`), and binary-gate
arithmetic formulas (`Formula (arithSignature F)`) are closed under arbitrary multivariate factors
over the base field `F` itself with constant additive depth overhead and polynomial size blowup.

## Main definitions

* `PaperLib.Computability.Circuit.factorClosureFormulaCost`: polynomial size factor for formula
  closure under factorization.
* `PaperLib.Computability.Circuit.factorClosureCircuitCost`: polynomial wire-size factor for
  constant-depth circuit closure under factorization.

## Main results

* `PaperLib.Computability.Circuit.exists_spFormula_of_dvd`,
  `PaperLib.Computability.Circuit.exists_spCircuit_of_dvd`,
  `PaperLib.Computability.Circuit.exists_arithFormula_of_dvd`: exact closure of `SPFormula`,
  `SPCircuit`, and binary `Formula` under multivariate factorization in zero or large
  characteristic.

## References

* R. Andrews and A. Wigderson, *Constant-depth arithmetic circuits for linear algebra problems*,
  Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024), pp. 1164--1175,
  2024. `doi:10.1145/3618260.3649657`.
* C.-N. Chou, M. Kumar, and N. Solomon, *Closure results for polynomial factorization*, 59th Annual
  IEEE Symposium on Foundations of Computer Science (FOCS 2018), pp. 313--324, 2018.
  `doi:10.1109/FOCS.2018.00037`.
* H. Furstenberg, *Algebraic functions over finite fields*, Journal of Algebra **7** (1967),
  271--277. `doi:10.1016/0021-8693(67)90061-0`.
-/

public section

namespace PaperLib.Computability.Circuit

open Finset MvPolynomial PaperLib.PowerSeries Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Exact constant-depth and formula closure in zero or large characteristic -/

section LargeCharClosure

/-- Polynomial node-count factor for constant-depth formula closure under factorization. -/
def factorClosureFormulaCost (d : ℕ) : ℕ :=
  (d + 4) ^ 78

/-- Polynomial wire-size factor for constant-depth circuit closure under factorization. -/
def factorClosureCircuitCost (d n : ℕ) : ℕ :=
  (d + n + 5) ^ 84

private theorem circuit_ws_quad_bounds (d n m : ℕ) (hmd : m ≤ d) :
    let R := d + n + 5
    let R_w := 2 * d ^ 2 + 3 * d
    let D_z := (2 * d + 1) * d + 1
    n * (4 * n + 9) + (n + 1) ≤ 5 * R ^ 2 ∧
    (n + 2) ^ 2 ≤ R ^ 2 ∧
    (n + 1) * (3 * n + 7) + (n + 1) ≤ 5 * R ^ 2 ∧
    R_w + 1 ≤ 2 * R ^ 2 ∧
    (n + 1) ^ 2 + n ≤ 2 * R ^ 2 ∧
    (R_w + 1) + n + 1 ≤ 3 * R ^ 2 ∧
    (n + 1) ^ 2 ≤ R ^ 2 ∧
    D_z + 1 ≤ 2 * R ^ 2 ∧
    (D_z + 1) + n + 1 ≤ 3 * R ^ 2 ∧
    m + D_z + 3 ≤ R ^ 3 ∧
    (m + 1) + 2 * (D_z + 1) ≤ 5 * R ^ 2 ∧
    d ^ 2 + 1 ≤ R ^ 2 ∧
    (d ^ 2 + 1) + n + 1 ≤ 2 * R ^ 2 ∧
    n * (3 * n + 4) + n ≤ 4 * R ^ 2 := by
  dsimp only
  have hR2 : (d + n + 5) ^ 2 = d ^ 2 + 2 * d * n + n ^ 2 + 10 * d + 10 * n + 25 := by ring
  have hR3 : (d + n + 5) ^ 3 = (d + n) ^ 3 + 15 * (d + n) ^ 2 + 75 * (d + n) + 125 := by ring
  have hd_dn : d ^ 2 ≤ (d + n) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right d n) 2
  have hDz : (2 * d + 1) * d + 1 = 2 * d ^ 2 + d + 1 := by ring
  have h1 : n * (4 * n + 9) = 4 * n ^ 2 + 9 * n := by ring
  have h2 : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have h3 : (n + 1) * (3 * n + 7) = 3 * n ^ 2 + 10 * n + 7 := by ring
  have h4 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  have h5 : n * (3 * n + 4) = 3 * n ^ 2 + 4 * n := by ring
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, ?_, by omega, by omega, by omega, by omega⟩
  rw [hDz, hR3]; omega

/-- **Constant-depth `SPFormula` closure under multivariate factorization** in zero or large
characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`). -/
theorem exists_spFormula_of_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    {f g : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d) (hdvd : g ∣ f)
    (F_in : SPFormula F n) (hF_in : F_in.polynomial = f) :
    ∃ F_out : SPFormula F n,
      F_out.polynomial = g ∧
      F_out.productDepth ≤ F_in.productDepth + 9 ∧
      F_out.nodeCount ≤ factorClosureFormulaCost d * F_in.nodeCount := by
  classical
  have hg0 : g ≠ 0 := fun h0 => hf0 (zero_dvd_iff.mp (h0 ▸ hdvd))
  obtain ⟨c_g, k_irr, hs, _, hk_le, hg_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hg0
  have hg_deg : g.totalDegree ≤ d := by
    obtain ⟨u, rfl⟩ := hdvd
    rw [MvPolynomial.totalDegree_mul_of_isDomain hg0 (right_ne_zero_of_mul hf0)] at hd; omega
  have hchar_bounds := charZeroOrGt_le_pow5 d
  have hirr_step : ∀ j : Fin k_irr, ∃ F_j : SPFormula F n,
      F_j.polynomial = hs j ∧
      F_j.productDepth ≤ F_in.productDepth + 7 ∧
      F_j.nodeCount ≤ (d + 4) ^ 76 * F_in.nodeCount := by
    intro j
    set h := hs j
    obtain ⟨hh_irr, hm1, hh_dvd_g⟩ := hhs j
    obtain ⟨e, a, b, c_m, c_den, hmd, _he1, _hed, _hc_m, _hc_den_ne, hPf_deg, hH_deg,
      hspec_deg, hDden_deg, hPhim_deg, hrec_h⟩ :=
      exists_irreducible_preproc_data hchar hf0 hd hh_irr hm1 (hh_dvd_g.trans hdvd)
    set m := h.totalDegree
    set P_f := preprocPoly a b f
    set H := polyHasseDerivLast (e - 1) P_f
    set h₀ := specZeroPoly (C c_m⁻¹ * preprocPoly a b h)
    set h₁ := (specZeroPoly H).derivative
    let D_z := (2 * d + 1) * d + 1
    let D_den := h₁ ^ (2 * d + 1)
    let R_w := 2 * d ^ 2 + 3 * d
    let nodes_d := hchar.natNodes (r := d) hchar_bounds.1
    let nodes_Rw := hchar.natNodes (r := R_w) hchar_bounds.2.2.1
    let nodes_Dz := hchar.natNodes (r := D_z) hchar_bounds.2.2.2.1
    let nodes_d2 := hchar.natNodes (r := d ^ 2) hchar_bounds.2.2.2.2.1
    have hchar_aw : CharZeroOrGt F (m ^ 2 * (D_z + 1) + m * D_z + m + D_z + 1) :=
      hchar.mono (hchar_bounds.2.2.2.2.2 m hmd)
    let F_Pf : SPFormula F (n + 1) := SPFormula.substFormula (preprocInputFormula a b) F_in
    have hF_Pf_poly : F_Pf.polynomial = P_f := by
      rw [SPFormula.polynomial_substFormula, hF_in]
      exact congrArg (fun g => aeval g f) (funext fun i => polynomial_preprocInputFormula a b i)
    let F_H : SPFormula F (n + 1) := hasseDerivLastNodesFormula nodes_d (e - 1) F_Pf
    have hF_H_poly : F_H.polynomial = H := by
      dsimp only [H]
      apply (lastVariableEquiv F n).injective
      rw [lastVariableEquiv_hasseDerivLastNodesFormula nodes_d (e - 1)
        (hF_Pf_poly ▸ hPf_deg), hF_Pf_poly, lastVariableEquiv_polyHasseDerivLast]
    let evalGAt (z₀ : F) : SPFormula F n :=
      let F_Hz₀ := SPFormula.substFormula (shiftLastInputFormula z₀) F_H
      let F_dHz₀ := hasseDerivLastNodesFormula nodes_d 1 F_Hz₀
      let F_rem := SPFormula.add ![h₁.eval z₀, -1] ![.input (Fin.last n), F_Hz₀]
      let F_msum := SPFormula.sumOn (Icc 1 (2 * d)) (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
        coeffLastNodesFormula nodes_Rw (m' - 1)
          (SPFormula.mul ![F_dHz₀, SPFormula.prodOn (range m') fun _ => F_rem])
      SPFormula.add ![1, h₁.eval z₀ ^ (2 * d + 1) * z₀]
        ![subsetLowPartNodesFormula nodes_Rw univ d F_msum, SPFormula.const 1]
    have hevalG_poly (z₀ : F) :
        (evalGAt z₀).polynomial = (paramRootPoly d H).eval (MvPolynomial.C z₀) := by
      obtain ⟨hHz₀_deg, hmul_deg_all, halg_eq⟩ := evalGAt_algebraic_spec hH_deg z₀
      rw [← halg_eq]
      set H_z₀ := aeval (Fin.lastCases (X (Fin.last n) + C z₀) fun i => X i.castSucc) H
      have hHz₀_poly : (SPFormula.substFormula (shiftLastInputFormula z₀) F_H).polynomial =
          H_z₀ := by
        rw [SPFormula.polynomial_substFormula, hF_H_poly]
        exact congrArg (fun g => aeval g H) (funext fun k => polynomial_shiftLastInputFormula z₀ k)
      have hdHz₀_poly : (hasseDerivLastNodesFormula nodes_d 1
          (SPFormula.substFormula (shiftLastInputFormula z₀) F_H)).polynomial =
          MvPolynomial.pderiv (Fin.last n) H_z₀ := by
        rw [← polyHasseDerivLast_one]
        apply (lastVariableEquiv F n).injective
        rw [lastVariableEquiv_hasseDerivLastNodesFormula nodes_d 1 (hHz₀_poly ▸ hHz₀_deg),
          hHz₀_poly, lastVariableEquiv_polyHasseDerivLast]
      have hterm_m (m' : ℕ) (hm' : m' ∈ Icc 1 (2 * d)) :
          (coeffLastNodesFormula nodes_Rw (m' - 1)
            (SPFormula.mul ![hasseDerivLastNodesFormula nodes_d 1
                (SPFormula.substFormula (shiftLastInputFormula z₀) F_H),
              SPFormula.prodOn (range m') fun _ =>
                SPFormula.add ![h₁.eval z₀, -1]
                  ![.input (Fin.last n),
                    SPFormula.substFormula (shiftLastInputFormula z₀) F_H]])).polynomial =
          (lastVariableEquiv F n
            (MvPolynomial.pderiv (Fin.last n) H_z₀ *
              (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m')).coeff
            (m' - 1) := by
        have hmul_p : (SPFormula.mul ![hasseDerivLastNodesFormula nodes_d 1
              (SPFormula.substFormula (shiftLastInputFormula z₀) F_H),
            SPFormula.prodOn (range m') fun _ =>
              SPFormula.add ![h₁.eval z₀, -1]
                ![.input (Fin.last n),
                  SPFormula.substFormula (shiftLastInputFormula z₀) F_H]]).polynomial =
            MvPolynomial.pderiv (Fin.last n) H_z₀ *
              (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m' := by
          simp [Fin.prod_univ_two, SPFormula.polynomial_prodOn, hdHz₀_poly, hHz₀_poly,
            sub_eq_add_neg]
        rw [polynomial_coeffLastNodesFormula nodes_Rw
          (hmul_p ▸ (degreeOf_le_totalDegree _ _).trans (hmul_deg_all m' hm')), hmul_p]
      have hmsum_deg : ∀ s ∈ (SPFormula.sumOn (Icc 1 (2 * d))
          (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
            coeffLastNodesFormula nodes_Rw (m' - 1)
              (SPFormula.mul ![hasseDerivLastNodesFormula nodes_d 1
                  (SPFormula.substFormula (shiftLastInputFormula z₀) F_H),
                SPFormula.prodOn (range m') fun _ =>
                  SPFormula.add ![h₁.eval z₀, -1]
                    ![.input (Fin.last n),
                      SPFormula.substFormula (shiftLastInputFormula z₀) F_H]])).polynomial.support,
          subsetDegree univ s ≤ R_w := by
        intro s hs
        rw [subsetDegree_univ]
        refine (le_totalDegree hs).trans ?_
        rw [SPFormula.polynomial_sumOn]
        refine totalDegree_finsetSum_le fun m' hm' => (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add, hterm_m m' hm']
        exact (totalDegree_coeff_lastVariableEquiv_le _ _).trans (hmul_deg_all m' hm')
      dsimp only [evalGAt]
      rw [SPFormula.polynomial_add, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [polynomial_subsetLowPartNodesFormula nodes_Rw univ hmsum_deg d, subsetLowPart_univ,
        SPFormula.polynomial_const, map_one, one_mul, mul_one, add_comm]
      congr 2; rw [SPFormula.polynomial_sumOn]
      exact sum_congr rfl fun m' hm' => by rw [hterm_m m' hm']
    let gF : Fin (D_z + 1) → SPFormula F n := fun s => interpScalarFormula nodes_Dz s.1 evalGAt
    let aF : Fin (m + 1) → SPFormula F n := fun r => SPFormula.const (h₀.coeff r.1)
    let hF : Fin (D_z + 1) → SPFormula F n := fun s => SPFormula.const (D_den.coeff s.1)
    let F_aw : SPFormula F n := awGeneralFormula m D_z hchar_aw aF gF hF m
    have hF_aw_poly : F_aw.polynomial =
        (awPhiPoly F m D_z (fun r => MvPolynomial.C (h₀.coeff r))
          (fun s => (paramRootPoly d H).coeff s)
          (fun s => MvPolynomial.C (D_den.coeff s))).coeff m := by
      rw [polynomial_awGeneralFormula]
      obtain ⟨hG_deg, _⟩ := natDegree_paramRootPoly_le hH_deg
      have ha_eq : (fun r => if hr : r < m + 1 then (aF ⟨r, hr⟩).polynomial else 0) =
          fun r => MvPolynomial.C (h₀.coeff r) := by
        funext r; split_ifs with hr
        · rfl
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (hspec_deg.le.trans_lt (Nat.le_of_not_lt hr)), map_zero]
      have hg_eq' : (fun s => if hs : s < D_z + 1 then (gF ⟨s, hs⟩).polynomial else 0) =
          fun s => (paramRootPoly d H).coeff s := by
        funext s; split_ifs with hs
        · exact polynomial_interpScalarFormula nodes_Dz s hG_deg hevalG_poly
        · symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (hG_deg.trans_lt (Nat.le_of_not_lt hs))
      have hh_eq : (fun s => if hs : s < D_z + 1 then (hF ⟨s, hs⟩).polynomial else 0) =
          fun s => MvPolynomial.C (D_den.coeff s) := by
        funext s; split_ifs with hs
        · rfl
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (hDden_deg.trans_lt (Nat.le_of_not_lt hs)), map_zero]
      rw [ha_eq, hg_eq', hh_eq]
    let F_tr : SPFormula F n := subsetLowPartNodesFormula nodes_d2 univ d F_aw
    let F_scaled : SPFormula F n := SPFormula.add ![(-1 : F) ^ m * c_m * c_den⁻¹] ![F_tr]
    let F_j : SPFormula F n :=
      SPFormula.substFormula (SPFormula.affineInput id (fun _ => 1) (-b)) F_scaled
    have hF_j_poly : F_j.polynomial = h := by
      have haw_deg : ∀ s ∈ F_aw.polynomial.support, subsetDegree univ s ≤ d ^ 2 := by
        intro s hs
        rw [subsetDegree_univ]; refine (le_totalDegree hs).trans ?_
        rw [hF_aw_poly]; exact hPhim_deg
      rw [SPFormula.polynomial_substFormula]
      have hsc_poly : F_scaled.polynomial =
          MvPolynomial.C ((-1 : F) ^ m * c_m * c_den⁻¹) *
            truncateTotalDegree d F_aw.polynomial := by
        simp [F_scaled, F_tr, polynomial_subsetLowPartNodesFormula nodes_d2 univ haw_deg d,
          subsetLowPart_univ]
      rw [hsc_poly, hF_aw_poly]
      change _ = hs j
      rw [← hrec_h, MvPolynomial.shift]
      exact congrArg (fun g => aeval g _)
        (funext fun i => by simp [SPFormula.polynomial_affineInput])
    have hF_j_pdepth : F_j.productDepth ≤ F_in.productDepth + 7 := by
      refine (SPFormula.productDepth_substFormula_le (B := 0)
        (fun i => (SPFormula.productDepth_affineInput _ _ _ i).le) _).trans ?_
      rw [add_zero, show F_scaled = _ from rfl, SPFormula.productDepth_add]
      refine Finset.sup_le fun idx _ => ?_
      fin_cases idx
      dsimp only [Matrix.cons_val_zero]
      refine (productDepth_subsetLowPartNodesFormula_le _ _ _ _).trans ?_
      refine (productDepth_awGeneralFormula_le m D_z hchar_aw (Δ := F_in.productDepth + 2)
        (fun _ => Nat.zero_le _) (fun s => ?_) (fun _ => Nat.zero_le _) m).trans (by omega)
      refine productDepth_interpScalarFormula_le _ _ fun z₀ => ?_
      dsimp only [evalGAt]
      rw [SPFormula.productDepth_add]
      refine Finset.sup_le (Fin.forall_fin_two.mpr ⟨fun _ => ?_, fun _ => by simp⟩)
      dsimp only [Matrix.cons_val_zero]
      refine (productDepth_subsetLowPartNodesFormula_le _ _ _ _).trans ?_
      refine SPFormula.productDepth_sumOn_le _ fun m' _ => ?_
      refine (productDepth_coeffLastNodesFormula_le _ _ _).trans ?_
      rw [SPFormula.productDepth_mul]
      refine Nat.add_le_add_right
        (Finset.sup_le (Fin.forall_fin_two.mpr ⟨fun _ => ?_, fun _ => ?_⟩)) 1
      · dsimp only [Matrix.cons_val_zero]
        refine (productDepth_hasseDerivLastNodesFormula_le _ _ _).trans ?_
        refine (SPFormula.productDepth_substFormula_le (B := 0)
          (fun k => (productDepth_shiftLastInputFormula z₀ k).le) _).trans ?_
        refine (productDepth_hasseDerivLastNodesFormula_le _ _ _).trans ?_
        exact (SPFormula.productDepth_substFormula_le (B := 0)
          (fun i => (productDepth_preprocInputFormula a b i).le) _).trans (by omega)
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        refine SPFormula.productDepth_prodOn_le (p := F_in.productDepth) fun _ _ => ?_
        rw [SPFormula.productDepth_add]
        refine Finset.sup_le (Fin.forall_fin_two.mpr ⟨fun _ => by simp, fun _ => ?_⟩)
        dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        refine (SPFormula.productDepth_substFormula_le (B := 0)
          (fun k => (productDepth_shiftLastInputFormula z₀ k).le) _).trans ?_
        refine (productDepth_hasseDerivLastNodesFormula_le _ _ _).trans ?_
        exact (SPFormula.productDepth_substFormula_le (B := 0)
          (fun i => (productDepth_preprocInputFormula a b i).le) _).trans (by omega)
    have hF_j_nc : F_j.nodeCount ≤ (d + 4) ^ 76 * F_in.nodeCount := by
      have hRw_le : R_w + 1 ≤ 2 * (d + 4) ^ 2 := by dsimp only [R_w]; nlinarith
      have hDz_M : D_z + 1 ≤ 2 * (d + 4) ^ 2 := by dsimp only [D_z]; nlinarith
      have hbase : m + D_z + 3 ≤ (d + 4) ^ 3 := by
        have hexp : (d + 4) ^ 3 = d ^ 3 + 12 * d ^ 2 + 48 * d + 64 := by ring
        have hDz_eq : D_z = 2 * d ^ 2 + d + 1 := by dsimp only [D_z]; ring
        linarith [Nat.zero_le (d ^ 3)]
      have hd2_M : 3 * (d ^ 2 + 1) ≤ 3 * (d + 4) ^ 2 := by nlinarith
      generalize hM_def : d + 4 = M at hRw_le hDz_M hbase hd2_M ⊢
      have hM4 : 4 ≤ M := by omega
      have hM1 : 1 ≤ M := by omega
      have hd1_M : d + 1 ≤ M := by omega
      have hIcc_M : #(Icc 1 (2 * d)) ≤ 2 * M := by simp; omega
      have hm_2M : ∀ m' ∈ Icc 1 (2 * d), m' ≤ 2 * M := fun m' hm' => by
        have := (mem_Icc.mp hm').2; omega
      clear hM_def
      have hFin1 : 1 ≤ F_in.nodeCount := Formula.nodeCount_pos F_in
      have hF_Pf_nc : F_Pf.nodeCount ≤ 4 * F_in.nodeCount := by
        have := SPFormula.nodeCount_substFormula_le (S := 4)
          (fun i => (nodeCount_preprocInputFormula a b i).le) (by omega) F_in
        linarith
      have hF_H_nc : F_H.nodeCount ≤ 13 * M * F_in.nodeCount := by
        have h1 := nodeCount_hasseDerivLastNodesFormula_le nodes_d (e - 1) F_Pf
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hd1_M) hF_Pf_nc
        have h1M : 1 ≤ M * F_in.nodeCount := hM1.trans (Nat.le_mul_of_pos_right _ hFin1)
        linarith [show (3 * M) * (4 * F_in.nodeCount) = 12 * M * F_in.nodeCount by ring]
      have hevalG_nc (z₀ : F) : (evalGAt z₀).nodeCount ≤ M ^ 14 * F_in.nodeCount := by
        set F_Hz₀ := SPFormula.substFormula (shiftLastInputFormula z₀) F_H
        set F_dHz₀ := hasseDerivLastNodesFormula nodes_d 1 F_Hz₀
        set F_rem := SPFormula.add ![h₁.eval z₀, -1] ![.input (Fin.last n), F_Hz₀]
        have hHz₀_nc : F_Hz₀.nodeCount ≤ 39 * M * F_in.nodeCount := by
          have := SPFormula.nodeCount_substFormula_le (S := 3)
            (fun k => nodeCount_shiftLastInputFormula_le z₀ k) (by omega) F_H
          linarith
        have hdHz₀_nc : F_dHz₀.nodeCount ≤ 120 * M ^ 2 * F_in.nodeCount := by
          have h1 := nodeCount_hasseDerivLastNodesFormula_le nodes_d 1 F_Hz₀
          have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hd1_M) hHz₀_nc
          have h1M2 : 1 ≤ M ^ 2 * F_in.nodeCount :=
            (Nat.one_le_pow 2 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
          linarith [show (3 * M) * (39 * M * F_in.nodeCount) = 117 * M ^ 2 * F_in.nodeCount by ring]
        have hrem_nc : F_rem.nodeCount ≤ 41 * M * F_in.nodeCount := by
          have h1 : F_rem.nodeCount = 1 + F_Hz₀.nodeCount + 1 := by
            simp [F_rem, SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two]
          have h1M : 1 ≤ M * F_in.nodeCount := hM1.trans (Nat.le_mul_of_pos_right _ hFin1)
          linarith
        have hterm_nc : ∀ m' ∈ Icc 1 (2 * d),
            (coeffLastNodesFormula nodes_Rw (m' - 1)
              (SPFormula.mul ![F_dHz₀, SPFormula.prodOn (range m') fun _ => F_rem])).nodeCount ≤
            450 * M ^ 4 * F_in.nodeCount := by
          intro m' hm'
          refine (nodeCount_coeffLastNodesFormula_le _ _ _).trans ?_
          have hmul_nc : (SPFormula.mul ![F_dHz₀,
              SPFormula.prodOn (range m') fun _ => F_rem]).nodeCount ≤
              204 * M ^ 2 * F_in.nodeCount := by
            rw [SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_two]
            dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul]
            have hp := Nat.mul_le_mul (hm_2M m' hm') hrem_nc
            have h1M2 : 1 ≤ M ^ 2 * F_in.nodeCount :=
              (Nat.one_le_pow 2 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
            linarith [show (2 * M) * (41 * M * F_in.nodeCount) =
              82 * M ^ 2 * F_in.nodeCount by ring]
          have hmul_out := Nat.mul_le_mul hRw_le hmul_nc
          have h1M4 : 1 ≤ M ^ 4 * F_in.nodeCount :=
            (Nat.one_le_pow 4 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
          linarith [show (2 * M ^ 2) * (204 * M ^ 2 * F_in.nodeCount) =
            408 * M ^ 4 * F_in.nodeCount by ring]
        let F_msum : SPFormula F n := SPFormula.sumOn (Icc 1 (2 * d))
          (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
            coeffLastNodesFormula nodes_Rw (m' - 1)
              (SPFormula.mul ![F_dHz₀, SPFormula.prodOn (range m') fun _ => F_rem])
        have hmsum_nc : F_msum.nodeCount ≤ 901 * M ^ 5 * F_in.nodeCount := by
          rw [show F_msum = _ from rfl, SPFormula.nodeCount_sumOn]
          have hs : ∑ m' ∈ Icc 1 (2 * d),
              (coeffLastNodesFormula nodes_Rw (m' - 1)
                (SPFormula.mul ![F_dHz₀, SPFormula.prodOn (range m') fun _ => F_rem])).nodeCount ≤
              (2 * M) * (450 * M ^ 4 * F_in.nodeCount) := by
            calc _ ≤ ∑ _m' ∈ Icc 1 (2 * d), (450 * M ^ 4 * F_in.nodeCount) := sum_le_sum hterm_nc
              _ = #(Icc 1 (2 * d)) * (450 * M ^ 4 * F_in.nodeCount) := by
                rw [sum_const, smul_eq_mul]
              _ ≤ (2 * M) * (450 * M ^ 4 * F_in.nodeCount) :=
                Nat.mul_le_mul_right _ hIcc_M
          have h1M5 : 1 ≤ M ^ 5 * F_in.nodeCount :=
            (Nat.one_le_pow 5 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
          linarith [show (2 * M) * (450 * M ^ 4 * F_in.nodeCount) =
            900 * M ^ 5 * F_in.nodeCount by ring]
        dsimp only [evalGAt]
        rw [SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        change (subsetLowPartNodesFormula nodes_Rw univ d F_msum).nodeCount +
            (SPFormula.const (n := n) (1 : F)).nodeCount + 1 ≤ M ^ 14 * F_in.nodeCount
        have hsub := nodeCount_subsetLowPartNodesFormula_le nodes_Rw univ d F_msum
        have hconst1 : (SPFormula.const (n := n) (1 : F)).nodeCount = 1 := by
          simp [SPFormula.const, Formula.nodeCount_gate]
        have hmul_sub := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hRw_le) hmsum_nc
        have hM7_14 : 5409 * M ^ 7 ≤ M ^ 14 := by
          have h7 : 5409 ≤ M ^ 7 :=
            le_trans (by norm_num : 5409 ≤ 4 ^ 7) (Nat.pow_le_pow_left hM4 7)
          calc 5409 * M ^ 7 ≤ M ^ 7 * M ^ 7 := Nat.mul_le_mul_right _ h7
            _ = M ^ 14 := by rw [← pow_add]
        have h1_7 : 3 ≤ 3 * (M ^ 7 * F_in.nodeCount) :=
          Nat.le_mul_of_pos_right 3 (Nat.mul_pos (Nat.pow_pos (by omega)) hFin1)
        linarith [Nat.mul_le_mul_right F_in.nodeCount hM7_14,
          show (3 * (2 * M ^ 2)) * (901 * M ^ 5 * F_in.nodeCount) +
            3 * (M ^ 7 * F_in.nodeCount) = 5409 * M ^ 7 * F_in.nodeCount by ring]
      have hgF_nc (s : Fin (D_z + 1)) : (gF s).nodeCount ≤ M ^ 17 * F_in.nodeCount := by
        refine (nodeCount_interpScalarFormula_le nodes_Dz s.1 hevalG_nc).trans ?_
        have h3M : 3 * M ^ 16 ≤ M ^ 17 := by
          calc 3 * M ^ 16 ≤ M * M ^ 16 := Nat.mul_le_mul_right _ (by omega)
            _ = M ^ 17 := by rw [← pow_succ']
        have h1_16 : 1 ≤ M ^ 16 * F_in.nodeCount :=
          (Nat.one_le_pow 16 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
        linarith [Nat.mul_le_mul_right (M ^ 14 * F_in.nodeCount) hDz_M,
          Nat.mul_le_mul_right F_in.nodeCount h3M,
          show (2 * M ^ 2) * (M ^ 14 * F_in.nodeCount) + M ^ 16 * F_in.nodeCount =
            3 * M ^ 16 * F_in.nodeCount by ring]
      have haw_cost : awUniversalCost m D_z ≤ M ^ 55 := by
        calc awUniversalCost m D_z ≤ 4 * (M ^ 3) ^ 18 := awUniversalCost_le_mul_pow hbase
          _ ≤ M * (M ^ 3) ^ 18 := Nat.mul_le_mul_right _ hM4
          _ = M ^ 55 := by rw [← pow_mul, ← pow_succ']
      have hF_aw_nc : F_aw.nodeCount ≤ M ^ 72 * F_in.nodeCount := by
        have hS1 : 1 ≤ M ^ 17 * F_in.nodeCount :=
          (Nat.one_le_pow 17 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
        refine (nodeCount_awGeneralFormula_le m D_z hchar_aw hS1
          (fun _ => by simp only [aF, SPFormula.const, Formula.nodeCount_gate, univ_eq_empty,
            sum_empty, zero_add]; exact hS1) hgF_nc
          (fun _ => by simp only [hF, SPFormula.const, Formula.nodeCount_gate, univ_eq_empty,
            sum_empty, zero_add]; exact hS1) m).trans ?_
        calc awUniversalCost m D_z * (M ^ 17 * F_in.nodeCount)
            ≤ M ^ 55 * (M ^ 17 * F_in.nodeCount) := Nat.mul_le_mul_right _ haw_cost
          _ = M ^ 72 * F_in.nodeCount := by rw [← mul_assoc, ← pow_add]
      have hF_tr_nc : F_tr.nodeCount ≤ 4 * M ^ 74 * F_in.nodeCount := by
        refine (nodeCount_subsetLowPartNodesFormula_le nodes_d2 univ d F_aw).trans ?_
        have hmul := Nat.mul_le_mul hd2_M hF_aw_nc
        have h1_74 : 1 ≤ M ^ 74 * F_in.nodeCount :=
          (Nat.one_le_pow 74 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
        linarith [show (3 * M ^ 2) * (M ^ 72 * F_in.nodeCount) + M ^ 74 * F_in.nodeCount =
          4 * M ^ 74 * F_in.nodeCount by ring]
      have hF_sc_nc : F_scaled.nodeCount ≤ 5 * M ^ 74 * F_in.nodeCount := by
        have h1 : F_scaled.nodeCount = F_tr.nodeCount + 1 := by
          simp [F_scaled, SPFormula.add, Formula.nodeCount_gate]
        have h1_74 : 1 ≤ M ^ 74 * F_in.nodeCount :=
          (Nat.one_le_pow 74 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
        linarith
      refine (SPFormula.nodeCount_substFormula_le (S := 3)
        (fun i => (SPFormula.nodeCount_affineInput _ _ _ i).le) (by omega) F_scaled).trans ?_
      have h15 : 15 * M ^ 74 ≤ M ^ 76 := by
        have h2 : 15 ≤ M ^ 2 :=
          le_trans (by norm_num : 15 ≤ 4 ^ 2) (Nat.pow_le_pow_left hM4 2)
        calc 15 * M ^ 74 ≤ M ^ 2 * M ^ 74 := Nat.mul_le_mul_right _ h2
          _ = M ^ 76 := by rw [← pow_add]
      calc F_scaled.nodeCount * 3 ≤ (5 * M ^ 74 * F_in.nodeCount) * 3 :=
            Nat.mul_le_mul_right 3 hF_sc_nc
        _ = 15 * M ^ 74 * F_in.nodeCount := by ring
        _ ≤ M ^ 76 * F_in.nodeCount := Nat.mul_le_mul_right _ h15
    exact ⟨F_j, hF_j_poly, hF_j_pdepth, hF_j_nc⟩
  choose F_irr hF_irr_poly hF_irr_pdepth hF_irr_nc using hirr_step
  let F_prod : SPFormula F n := SPFormula.prodOn univ F_irr
  let F_out : SPFormula F n := SPFormula.add ![c_g] ![F_prod]
  refine ⟨F_out, ?_, ?_, ?_⟩
  · simp [F_out, F_prod, SPFormula.polynomial_prodOn, hF_irr_poly, ← hg_eq]
  · rw [show F_out = _ from rfl, SPFormula.productDepth_add]
    refine Finset.sup_le fun idx _ => ?_
    fin_cases idx
    dsimp only [Matrix.cons_val_zero]
    exact (SPFormula.productDepth_prodOn_le (p := F_in.productDepth + 7)
      fun j _ => hF_irr_pdepth j).trans (by omega)
  · rw [factorClosureFormulaCost]
    have hk_M : k_irr ≤ d := hk_le.trans hg_deg
    generalize hM_def : d + 4 = M at hF_irr_nc ⊢
    have hM4 : 4 ≤ M := by omega
    have hM1 : 1 ≤ M := by omega
    have hd1_M : d + 1 ≤ M := by omega
    clear hM_def
    have hFin1 : 1 ≤ F_in.nodeCount := Formula.nodeCount_pos F_in
    have hout_eq : F_out.nodeCount = (∑ j : Fin k_irr, (F_irr j).nodeCount) + 2 := by
      simp [F_out, F_prod, SPFormula.add, SPFormula.nodeCount_prodOn, Formula.nodeCount_gate]
    rw [hout_eq]
    have hsum : ∑ j : Fin k_irr, (F_irr j).nodeCount ≤ d * (M ^ 76 * F_in.nodeCount) := by
      calc _ ≤ ∑ _j : Fin k_irr, (M ^ 76 * F_in.nodeCount) := sum_le_sum fun j _ => hF_irr_nc j
        _ = k_irr * (M ^ 76 * F_in.nodeCount) := by rw [sum_const, card_fin, smul_eq_mul]
        _ ≤ d * (M ^ 76 * F_in.nodeCount) := Nat.mul_le_mul_right _ hk_M
    have h2 : 2 ≤ M ^ 76 * F_in.nodeCount := by
      have h4_76 : 4 ≤ M ^ 76 :=
        le_trans (by omega : 4 ≤ 4 ^ 1)
          ((Nat.pow_le_pow_left hM4 1).trans (Nat.pow_le_pow_right hM1 (by omega)))
      exact (by omega : 2 ≤ 4).trans (h4_76.trans (Nat.le_mul_of_pos_right _ hFin1))
    calc (∑ j : Fin k_irr, (F_irr j).nodeCount) + 2
        ≤ d * (M ^ 76 * F_in.nodeCount) + M ^ 76 * F_in.nodeCount := Nat.add_le_add hsum h2
      _ = (d + 1) * M ^ 76 * F_in.nodeCount := by ring
      _ ≤ M * M ^ 76 * F_in.nodeCount :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd1_M)
      _ ≤ M ^ 78 * F_in.nodeCount := by
          rw [← pow_succ']
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM1 (by omega))

/-- **Constant-depth `SPCircuit` closure under multivariate factorization** in zero or large
characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`). -/
theorem exists_spCircuit_of_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    {f g : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d) (hdvd : g ∣ f)
    (C_in : SPCircuit F n) (hC_in : C_in.polynomial = f) :
    ∃ C_out : SPCircuit F n,
      C_out.polynomial = g ∧
      C_out.productDepth ≤ C_in.productDepth + 9 ∧
      C_out.depth ≤ C_in.depth + 42 ∧
      wireSize C_out ≤ factorClosureCircuitCost d n * wireSize C_in := by
  classical
  have hg0 : g ≠ 0 := fun h0 => hf0 (zero_dvd_iff.mp (h0 ▸ hdvd))
  obtain ⟨c_g, k_irr, hs, _, hk_le, hg_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hg0
  have hg_deg : g.totalDegree ≤ d := by
    obtain ⟨u, rfl⟩ := hdvd
    rw [MvPolynomial.totalDegree_mul_of_isDomain hg0 (right_ne_zero_of_mul hf0)] at hd; omega
  have hchar_bounds := charZeroOrGt_le_pow5 d
  have hirr_step : ∀ j : Fin k_irr, ∃ C_j : SPCircuit F n,
      C_j.polynomial = hs j ∧
      C_j.productDepth ≤ C_in.productDepth + 7 ∧
      C_j.depth ≤ C_in.depth + 40 ∧
      wireSize C_j ≤ (d + n + 5) ^ 82 * wireSize C_in := by
    intro j
    set h := hs j
    obtain ⟨hh_irr, hm1, hh_dvd_g⟩ := hhs j
    obtain ⟨e, a, b, c_m, c_den, hmd, _he1, _hed, _hc_m, _hc_den_ne, hPf_deg, hH_deg,
      hspec_deg, hDden_deg, hPhim_deg, hrec_h⟩ :=
      exists_irreducible_preproc_data hchar hf0 hd hh_irr hm1 (hh_dvd_g.trans hdvd)
    set m := h.totalDegree
    set P_f := preprocPoly a b f
    set H := polyHasseDerivLast (e - 1) P_f
    set h₀ := specZeroPoly (C c_m⁻¹ * preprocPoly a b h)
    set h₁ := (specZeroPoly H).derivative
    let D_z := (2 * d + 1) * d + 1
    let D_den := h₁ ^ (2 * d + 1)
    let R_w := 2 * d ^ 2 + 3 * d
    let nodes_d := hchar.natNodes (r := d) hchar_bounds.1
    let nodes_Rw := hchar.natNodes (r := R_w) hchar_bounds.2.2.1
    let nodes_Dz := hchar.natNodes (r := D_z) hchar_bounds.2.2.2.1
    let nodes_d2 := hchar.natNodes (r := d ^ 2) hchar_bounds.2.2.2.2.1
    have hchar_aw : CharZeroOrGt F (m ^ 2 * (D_z + 1) + m * D_z + m + D_z + 1) :=
      hchar.mono (hchar_bounds.2.2.2.2.2 m hmd)
    let C_Pf : SPCircuit F (n + 1) := substCircuit (preprocInputCircuit a b) C_in
    have hC_Pf_poly : C_Pf.polynomial = P_f := by
      rw [polynomial_substCircuit, hC_in]
      exact congrArg (fun g => aeval g f) (funext fun i => polynomial_preprocInputCircuit a b i)
    let C_H : SPCircuit F (n + 1) := hasseDerivLastNodesCircuit nodes_d (e - 1) C_Pf
    have hC_H_poly : C_H.polynomial = H := by
      dsimp only [H]
      apply (lastVariableEquiv F n).injective
      rw [lastVariableEquiv_hasseDerivLastNodesCircuit nodes_d (e - 1)
        (hC_Pf_poly ▸ hPf_deg), hC_Pf_poly, lastVariableEquiv_polyHasseDerivLast]
    let evalGAt (z₀ : F) : SPCircuit F n :=
      let C_Hz₀ := substCircuit (shiftLastInputCircuit z₀) C_H
      let C_dHz₀ := hasseDerivLastNodesCircuit nodes_d 1 C_Hz₀
      let C_rem := addCircuit ![h₁.eval z₀, -1] ![inputCircuit (Fin.last n), C_Hz₀]
      let C_msum := sumOnCircuit (Icc 1 (2 * d)) (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
        coeffLastNodesCircuit nodes_Rw (m' - 1)
          (mulCircuit ![C_dHz₀, prodOnCircuit (range m') fun _ => C_rem])
      addCircuit ![1, h₁.eval z₀ ^ (2 * d + 1) * z₀]
        ![subsetLowPartNodesCircuit nodes_Rw univ d C_msum, constCircuit 1]
    have hevalG_poly (z₀ : F) :
        (evalGAt z₀).polynomial = (paramRootPoly d H).eval (MvPolynomial.C z₀) := by
      obtain ⟨hHz₀_deg, hmul_deg_all, halg_eq⟩ := evalGAt_algebraic_spec hH_deg z₀
      rw [← halg_eq]
      set H_z₀ := aeval (Fin.lastCases (X (Fin.last n) + C z₀) fun i => X i.castSucc) H
      have hHz₀_poly : (substCircuit (shiftLastInputCircuit z₀) C_H).polynomial = H_z₀ := by
        rw [polynomial_substCircuit, hC_H_poly]
        exact congrArg (fun g => aeval g H) (funext fun k => polynomial_shiftLastInputCircuit z₀ k)
      have hdHz₀_poly : (hasseDerivLastNodesCircuit nodes_d 1
          (substCircuit (shiftLastInputCircuit z₀) C_H)).polynomial =
          MvPolynomial.pderiv (Fin.last n) H_z₀ := by
        rw [← polyHasseDerivLast_one]
        apply (lastVariableEquiv F n).injective
        rw [lastVariableEquiv_hasseDerivLastNodesCircuit nodes_d 1 (hHz₀_poly ▸ hHz₀_deg),
          hHz₀_poly, lastVariableEquiv_polyHasseDerivLast]
      have hterm_m (m' : ℕ) (hm' : m' ∈ Icc 1 (2 * d)) :
          (coeffLastNodesCircuit nodes_Rw (m' - 1)
            (mulCircuit ![hasseDerivLastNodesCircuit nodes_d 1
                (substCircuit (shiftLastInputCircuit z₀) C_H),
              prodOnCircuit (range m') fun _ =>
                addCircuit ![h₁.eval z₀, -1]
                  ![inputCircuit (Fin.last n),
                    substCircuit (shiftLastInputCircuit z₀) C_H]])).polynomial =
          (lastVariableEquiv F n
            (MvPolynomial.pderiv (Fin.last n) H_z₀ *
              (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m')).coeff
            (m' - 1) := by
        have hmul_p : (mulCircuit ![hasseDerivLastNodesCircuit nodes_d 1
              (substCircuit (shiftLastInputCircuit z₀) C_H),
            prodOnCircuit (range m') fun _ =>
              addCircuit ![h₁.eval z₀, -1]
                ![inputCircuit (Fin.last n),
                  substCircuit (shiftLastInputCircuit z₀) C_H]]).polynomial =
            MvPolynomial.pderiv (Fin.last n) H_z₀ *
              (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m' := by
          simp [Fin.prod_univ_two, polynomial_prodOnCircuit, hdHz₀_poly, hHz₀_poly,
            sub_eq_add_neg]
        rw [polynomial_coeffLastNodesCircuit nodes_Rw
          (hmul_p ▸ (degreeOf_le_totalDegree _ _).trans (hmul_deg_all m' hm')), hmul_p]
      have hmsum_deg : ∀ s ∈ (sumOnCircuit (Icc 1 (2 * d))
          (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
            coeffLastNodesCircuit nodes_Rw (m' - 1)
              (mulCircuit ![hasseDerivLastNodesCircuit nodes_d 1
                  (substCircuit (shiftLastInputCircuit z₀) C_H),
                prodOnCircuit (range m') fun _ =>
                  addCircuit ![h₁.eval z₀, -1]
                    ![inputCircuit (Fin.last n),
                      substCircuit (shiftLastInputCircuit z₀) C_H]])).polynomial.support,
          subsetDegree univ s ≤ R_w := by
        intro s hs
        rw [subsetDegree_univ]
        refine (le_totalDegree hs).trans ?_
        rw [polynomial_sumOnCircuit]
        refine totalDegree_finsetSum_le fun m' hm' => (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add, hterm_m m' hm']
        exact (totalDegree_coeff_lastVariableEquiv_le _ _).trans (hmul_deg_all m' hm')
      dsimp only [evalGAt]
      rw [polynomial_addCircuit, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [polynomial_subsetLowPartNodesCircuit nodes_Rw univ hmsum_deg d, subsetLowPart_univ,
        polynomial_constCircuit, map_one, one_mul, mul_one, add_comm]
      congr 2; rw [polynomial_sumOnCircuit]
      exact sum_congr rfl fun m' hm' => by rw [hterm_m m' hm']
    let gC : Fin (D_z + 1) → SPCircuit F n := fun s => interpScalarCircuit nodes_Dz s.1 evalGAt
    let aC : Fin (m + 1) → SPCircuit F n := fun r => constCircuit (h₀.coeff r.1)
    let hC : Fin (D_z + 1) → SPCircuit F n := fun s => constCircuit (D_den.coeff s.1)
    let C_aw : SPCircuit F n := awGeneralCircuit m D_z hchar_aw aC gC hC m
    have hC_aw_poly : C_aw.polynomial =
        (awPhiPoly F m D_z (fun r => MvPolynomial.C (h₀.coeff r))
          (fun s => (paramRootPoly d H).coeff s)
          (fun s => MvPolynomial.C (D_den.coeff s))).coeff m := by
      rw [polynomial_awGeneralCircuit]
      obtain ⟨hG_deg, _⟩ := natDegree_paramRootPoly_le hH_deg
      have ha_eq : (fun r => if hr : r < m + 1 then (aC ⟨r, hr⟩).polynomial else 0) =
          fun r => MvPolynomial.C (h₀.coeff r) := by
        funext r; split_ifs with hr
        · exact polynomial_constCircuit _
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (hspec_deg.le.trans_lt (Nat.le_of_not_lt hr)), map_zero]
      have hg_eq' : (fun s => if hs : s < D_z + 1 then (gC ⟨s, hs⟩).polynomial else 0) =
          fun s => (paramRootPoly d H).coeff s := by
        funext s; split_ifs with hs
        · exact polynomial_interpScalarCircuit nodes_Dz s hG_deg hevalG_poly
        · symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (hG_deg.trans_lt (Nat.le_of_not_lt hs))
      have hh_eq : (fun s => if hs : s < D_z + 1 then (hC ⟨s, hs⟩).polynomial else 0) =
          fun s => MvPolynomial.C (D_den.coeff s) := by
        funext s; split_ifs with hs
        · exact polynomial_constCircuit _
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (hDden_deg.trans_lt (Nat.le_of_not_lt hs)), map_zero]
      rw [ha_eq, hg_eq', hh_eq]
    let C_tr : SPCircuit F n := subsetLowPartNodesCircuit nodes_d2 univ d C_aw
    let C_scaled : SPCircuit F n := addCircuit ![(-1 : F) ^ m * c_m * c_den⁻¹] ![C_tr]
    let C_j : SPCircuit F n :=
      substCircuit (affineInputCircuit id (fun _ => 1) (-b)) C_scaled
    have hC_j_poly : C_j.polynomial = h := by
      have haw_deg : ∀ s ∈ C_aw.polynomial.support, subsetDegree univ s ≤ d ^ 2 := by
        intro s hs
        rw [subsetDegree_univ]; refine (le_totalDegree hs).trans ?_
        rw [hC_aw_poly]; exact hPhim_deg
      rw [polynomial_substCircuit]
      have hsc_poly : C_scaled.polynomial =
          MvPolynomial.C ((-1 : F) ^ m * c_m * c_den⁻¹) *
            truncateTotalDegree d C_aw.polynomial := by
        simp [C_scaled, C_tr, polynomial_subsetLowPartNodesCircuit nodes_d2 univ haw_deg d,
          subsetLowPart_univ]
      rw [hsc_poly, hC_aw_poly]
      change _ = hs j
      rw [← hrec_h, MvPolynomial.shift]
      exact congrArg (fun g => aeval g _)
        (funext fun i => by simp [polynomial_affineInputCircuit])
    have hC_j_pdepth : C_j.productDepth ≤ C_in.productDepth + 7 := by
      refine (productDepth_substCircuit_le (B := 0)
        (fun i => (productDepth_affineInputCircuit _ _ _ i).le) _).trans ?_
      rw [add_zero]
      refine productDepth_addCircuit_le _ _ fun idx => ?_
      fin_cases idx; dsimp only [Matrix.cons_val_zero]
      refine (productDepth_subsetLowPartNodesCircuit_le _ _ _ _).trans ?_
      refine (productDepth_awGeneralCircuit_le m D_z hchar_aw (Δ := C_in.productDepth + 2)
        (fun _ => by rw [productDepth_constCircuit]; exact Nat.zero_le _) (fun s => ?_)
        (fun _ => by rw [productDepth_constCircuit]; exact Nat.zero_le _) m).trans (by omega)
      refine productDepth_interpScalarCircuit_le _ _ fun z₀ => ?_
      refine productDepth_addCircuit_le _ _
        (Fin.forall_fin_two.mpr ⟨?_, by simp [productDepth_constCircuit]⟩)
      dsimp only [Matrix.cons_val_zero]
      refine (productDepth_subsetLowPartNodesCircuit_le _ _ _ _).trans ?_
      refine productDepth_sumOnCircuit_le _ fun m' _ => ?_
      refine (productDepth_coeffLastNodesCircuit_le _ _ _).trans ?_
      refine productDepth_mulCircuit_le _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · dsimp only [Matrix.cons_val_zero]
        refine (productDepth_hasseDerivLastNodesCircuit_le _ _ _).trans ?_
        refine (productDepth_substCircuit_le (B := 0)
          (fun k => (productDepth_shiftLastInputCircuit z₀ k).le) _).trans ?_
        refine (productDepth_hasseDerivLastNodesCircuit_le _ _ _).trans ?_
        exact (productDepth_substCircuit_le (B := 0)
          (fun i => (productDepth_preprocInputCircuit a b i).le) _).trans (by omega)
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        refine productDepth_prodOnCircuit_le (Δ := C_in.productDepth) fun _ _ => ?_
        refine productDepth_addCircuit_le _ _
          (Fin.forall_fin_two.mpr ⟨by simp [productDepth_inputCircuit], ?_⟩)
        dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        refine (productDepth_substCircuit_le (B := 0)
          (fun k => (productDepth_shiftLastInputCircuit z₀ k).le) _).trans ?_
        refine (productDepth_hasseDerivLastNodesCircuit_le _ _ _).trans ?_
        exact (productDepth_substCircuit_le (B := 0)
          (fun i => (productDepth_preprocInputCircuit a b i).le) _).trans (by omega)
    have hC_j_depth : C_j.depth ≤ C_in.depth + 40 := by
      have hPf_d : C_Pf.depth ≤ C_in.depth + 2 :=
        depth_substCircuit_le (fun i => depth_preprocInputCircuit_le a b i) C_in
      have hH_d : C_H.depth ≤ C_in.depth + 5 :=
        (depth_hasseDerivLastNodesCircuit_le _ _ _).trans (by omega)
      have hev_d (z₀ : F) : (evalGAt z₀).depth ≤ C_in.depth + 18 := by
        have hHz₀_d : (substCircuit (shiftLastInputCircuit z₀) C_H).depth ≤ C_in.depth + 7 :=
          (depth_substCircuit_le (fun k => depth_shiftLastInputCircuit_le z₀ k) C_H).trans
            (by omega)
        have hdHz₀_d : (hasseDerivLastNodesCircuit nodes_d 1
            (substCircuit (shiftLastInputCircuit z₀) C_H)).depth ≤ C_in.depth + 10 :=
          (depth_hasseDerivLastNodesCircuit_le _ _ _).trans (by omega)
        have hrem_d : (addCircuit ![h₁.eval z₀, -1]
            ![inputCircuit (Fin.last n),
              substCircuit (shiftLastInputCircuit z₀) C_H]).depth ≤ C_in.depth + 8 :=
          depth_addCircuit_le _ _ (Fin.forall_fin_two.mpr
            ⟨by simp [depth_inputCircuit], by simpa using hHz₀_d⟩)
        refine depth_addCircuit_le (D := C_in.depth + 17) _ _
          (Fin.forall_fin_two.mpr ⟨?_, by simp [depth_constCircuit]⟩)
        dsimp only [Matrix.cons_val_zero]
        refine (depth_subsetLowPartNodesCircuit_le _ _ _ _).trans
          ((Nat.add_le_add_right (m := C_in.depth + 14) ?_ 3).trans (by omega))
        refine depth_sumOnCircuit_le (D := C_in.depth + 13) _ fun m' _ => ?_
        refine (depth_coeffLastNodesCircuit_le _ _ _).trans
          ((Nat.add_le_add_right (m := C_in.depth + 11) ?_ 2).trans (by omega))
        refine depth_mulCircuit_le (D := C_in.depth + 10) _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
        · dsimp only [Matrix.cons_val_zero]; exact hdHz₀_d
        · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          exact (depth_prodOnCircuit_le (D := C_in.depth + 8) fun _ _ => hrem_d).trans (by omega)
      have hgC_d (s : Fin (D_z + 1)) : (gC s).depth ≤ C_in.depth + 19 :=
        depth_interpScalarCircuit_le _ _ hev_d
      have haw_d : C_aw.depth ≤ C_in.depth + 34 :=
        depth_awGeneralCircuit_le m D_z hchar_aw (D := C_in.depth + 19)
          (fun _ => by rw [depth_constCircuit]; omega) hgC_d
          (fun _ => by rw [depth_constCircuit]; omega) m
      have htr_d : C_tr.depth ≤ C_in.depth + 37 :=
        (depth_subsetLowPartNodesCircuit_le _ _ _ _).trans (by omega)
      have hsc_d : C_scaled.depth ≤ C_in.depth + 38 :=
        depth_addCircuit_le (D := C_in.depth + 37) _ _ fun idx => by fin_cases idx; exact htr_d
      exact (depth_substCircuit_le (fun i => depth_affineInputCircuit_le _ _ _ i) C_scaled).trans
        (by omega)
    have hC_j_ws : wireSize C_j ≤ (d + n + 5) ^ 82 * wireSize C_in := by
      have hquad := circuit_ws_quad_bounds d n m hmd
      dsimp only at hquad
      change _ ∧ _ ∧ _ ∧ R_w + 1 ≤ _ ∧ _ ∧ (R_w + 1) + n + 1 ≤ _ ∧ _ ∧
        D_z + 1 ≤ _ ∧ (D_z + 1) + n + 1 ≤ _ ∧ m + D_z + 3 ≤ _ ∧
        (m + 1) + 2 * (D_z + 1) ≤ _ ∧ _ at hquad
      generalize hR_def : d + n + 5 = R at hquad ⊢
      obtain ⟨hnR1, hn2_R2, hnR2, hRw_le, hn1_R2, hRwn_R2, hn1_sq_R2, hDz_R, hDzn_R2, hbase,
        hK_R, hd2_R2, hd2n_R2, haff_R2⟩ := hquad
      have hR5 : 5 ≤ R := by omega
      have hR1 : 1 ≤ R := by omega
      have hd1_R : d + 1 ≤ R := by omega
      have h2n5_R : 2 * n + 5 ≤ 3 * R := by omega
      have h2Rn2 : 2 * d + n + 2 ≤ 3 * R := by omega
      have hn4_R : n + 4 ≤ R := by omega
      have hIcc_R : #(Icc 1 (2 * d)) ≤ 2 * R := by simp; omega
      have hIccn_R : #(Icc 1 (2 * d)) + n + 1 ≤ 2 * R := by simp; omega
      have h2n4_R : 2 * n + 4 ≤ 2 * R := by omega
      have hn1_R : n + 1 ≤ R := by omega
      have hn_R : n ≤ R := by omega
      have hn2_R : n + 2 ≤ R := by omega
      have hm2_all : ∀ m' ∈ Icc 1 (2 * d), m' ≤ 2 * R := fun m' hm' => by
        have := (mem_Icc.mp hm').2; omega
      clear hR_def
      have hW1 : 1 ≤ wireSize C_in := wireSize_pos C_in
      have hC_Pf_ws : wireSize C_Pf ≤ 6 * R ^ 2 * wireSize C_in := by
        have h1 := wireSize_substCircuit_le (preprocInputCircuit a b) C_in
        have hs : ∑ i : Fin n, wireSize (preprocInputCircuit a b i) ≤ n * (4 * n + 9) := by
          calc _ ≤ ∑ _i : Fin n, (4 * n + 9) :=
            sum_le_sum fun i _ => wireSize_preprocInputCircuit_le a b i
            _ = n * (4 * n + 9) := by rw [sum_const, card_fin, smul_eq_mul]
        have h5R2 : 5 * R ^ 2 ≤ 5 * R ^ 2 * wireSize C_in := Nat.le_mul_of_pos_right _ hW1
        have h1R2 : wireSize C_in ≤ R ^ 2 * wireSize C_in := by
          simpa using Nat.mul_le_mul_right (wireSize C_in) (Nat.one_le_pow 2 R hR1)
        linarith
      have hC_H_ws : wireSize C_H ≤ 14 * R ^ 3 * wireSize C_in := by
        have h1 := wireSize_hasseDerivLastNodesCircuit_le nodes_d (e - 1) C_Pf
        have hn2 : 6 * (n + 2) ^ 2 ≤ 6 * R ^ 2 * wireSize C_in :=
          (Nat.mul_le_mul_left 6 hn2_R2).trans (Nat.le_mul_of_pos_right _ hW1)
        have hmul := Nat.mul_le_mul hd1_R (show wireSize C_Pf + 6 * (n + 2) ^ 2 ≤
          12 * R ^ 2 * wireSize C_in by linarith)
        have h2R : 2 * R ≤ 2 * R ^ 3 * wireSize C_in :=
          (Nat.mul_le_mul_left 2 (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 3))).trans
            (Nat.le_mul_of_pos_right _ hW1)
        linarith [show R * (12 * R ^ 2 * wireSize C_in) = 12 * R ^ 3 * wireSize C_in by ring]
      have hevalG_ws (z₀ : F) : wireSize (evalGAt z₀) ≤ R ^ 16 * wireSize C_in := by
        set C_Hz₀ := substCircuit (shiftLastInputCircuit z₀) C_H
        set C_dHz₀ := hasseDerivLastNodesCircuit nodes_d 1 C_Hz₀
        set C_rem := addCircuit ![h₁.eval z₀, -1] ![inputCircuit (Fin.last n), C_Hz₀]
        have hHz₀_ws : wireSize C_Hz₀ ≤ 19 * R ^ 3 * wireSize C_in := by
          have h1 := wireSize_substCircuit_le (shiftLastInputCircuit z₀) C_H
          have hs : ∑ k : Fin (n + 1), wireSize (shiftLastInputCircuit z₀ k) ≤
              (n + 1) * (3 * n + 7) := by
            calc _ ≤ ∑ _k : Fin (n + 1), (3 * n + 7) :=
                  sum_le_sum fun k _ => wireSize_shiftLastInputCircuit_le z₀ k
              _ = (n + 1) * (3 * n + 7) := by rw [sum_const, card_fin, smul_eq_mul]
          have hnR : (n + 1) * (3 * n + 7) + (n + 1) ≤ 5 * R ^ 3 * wireSize C_in :=
            (hnR2.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right hR1 (by omega)))).trans
              (Nat.le_mul_of_pos_right _ hW1)
          linarith
        have hdHz₀_ws : wireSize C_dHz₀ ≤ 27 * R ^ 4 * wireSize C_in := by
          have h1 := wireSize_hasseDerivLastNodesCircuit_le nodes_d 1 C_Hz₀
          have hn2 : 6 * (n + 2) ^ 2 ≤ 6 * R ^ 3 * wireSize C_in :=
            ((Nat.mul_le_mul_left 6 hn2_R2).trans
              (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right hR1 (by omega)))).trans
                (Nat.le_mul_of_pos_right _ hW1)
          have hmul := Nat.mul_le_mul hd1_R
            (show wireSize C_Hz₀ + 6 * (n + 2) ^ 2 ≤ 25 * R ^ 3 * wireSize C_in by linarith)
          have h2R : 2 * R ≤ 2 * R ^ 4 * wireSize C_in :=
            (Nat.mul_le_mul_left 2
              (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 4))).trans
                (Nat.le_mul_of_pos_right _ hW1)
          linarith [show R * (25 * R ^ 3 * wireSize C_in) = 25 * R ^ 4 * wireSize C_in by ring]
        have hrem_ws : wireSize C_rem ≤ 22 * R ^ 3 * wireSize C_in := by
          have h1 := wireSize_addCircuit_le ![h₁.eval z₀, -1] ![inputCircuit (Fin.last n), C_Hz₀]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            wireSize_inputCircuit] at h1
          have h3R3 : 2 * n + 5 ≤ 3 * R ^ 3 * wireSize C_in :=
            (h2n5_R.trans (Nat.mul_le_mul_left 3
              (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 3)))).trans
                (Nat.le_mul_of_pos_right _ hW1)
          linarith
        have hterm_ws : ∀ m' ∈ Icc 1 (2 * d),
            wireSize (coeffLastNodesCircuit nodes_Rw (m' - 1)
              (mulCircuit ![C_dHz₀, prodOnCircuit (range m') fun _ => C_rem])) ≤
            160 * R ^ 6 * wireSize C_in := by
          intro m' hm'
          refine (wireSize_coeffLastNodesCircuit_le _ _ _).trans ?_
          have hprod_ws : wireSize (prodOnCircuit (range m') fun _ => C_rem) ≤
              46 * R ^ 4 * wireSize C_in := by
            refine (wireSize_prodOnCircuit_le _ _).trans ?_
            rw [sum_const, card_range, smul_eq_mul]
            have hm2 := hm2_all m' hm'
            have hp := Nat.mul_le_mul hm2 hrem_ws
            have hm_d : m' ≤ 2 * d := (mem_Icc.mp hm').2
            have h3R4 : m' + n + 2 ≤ 2 * R ^ 4 * wireSize C_in := by
              have hle3 : m' + n + 2 ≤ 3 * R := (Nat.add_le_add_right
                (Nat.add_le_add_right hm_d n) 2).trans h2Rn2
              have h3_2R4 : 3 * R ≤ 2 * R ^ 4 := by
                have h3_2R2 : 3 ≤ 2 * R ^ 3 :=
                  le_trans (by norm_num : 3 ≤ 2 * 5 ^ 3)
                    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hR5 3))
                calc 3 * R ≤ (2 * R ^ 3) * R := Nat.mul_le_mul_right R h3_2R2
                  _ = 2 * R ^ 4 := by ring
              exact (hle3.trans h3_2R4).trans (Nat.le_mul_of_pos_right _ hW1)
            linarith [show (2 * R) * (22 * R ^ 3 * wireSize C_in) =
              44 * R ^ 4 * wireSize C_in by ring]
          have hmul_ws : wireSize (mulCircuit ![C_dHz₀,
              prodOnCircuit (range m') fun _ => C_rem]) ≤ 75 * R ^ 4 * wireSize C_in := by
            have h1 := wireSize_mulCircuit_le ![C_dHz₀, prodOnCircuit (range m') fun _ => C_rem]
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
            have hn4 : n + 4 ≤ 2 * R ^ 4 * wireSize C_in := by
              calc n + 4 ≤ R := hn4_R
                _ ≤ R ^ 4 := by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 4)
                _ ≤ 2 * R ^ 4 := by omega
                _ ≤ 2 * R ^ 4 * wireSize C_in := Nat.le_mul_of_pos_right _ hW1
            linarith
          have hn2 : (n + 1) ^ 2 + n ≤ 2 * R ^ 4 * wireSize C_in :=
            (hn1_R2.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hR1 (by omega)))).trans
              (Nat.le_mul_of_pos_right _ hW1)
          have hmul_out := Nat.mul_le_mul hRw_le
            (show wireSize (mulCircuit ![C_dHz₀, prodOnCircuit (range m') fun _ => C_rem]) +
              (n + 1) ^ 2 + n ≤ 77 * R ^ 4 * wireSize C_in by linarith)
          have htail : (R_w + 1) + n + 1 ≤ 6 * R ^ 6 * wireSize C_in :=
            ((hRwn_R2.trans (Nat.mul_le_mul_right _ (by omega : 3 ≤ 6))).trans
              (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right hR1 (by omega)))).trans
                (Nat.le_mul_of_pos_right _ hW1)
          linarith [show (2 * R ^ 2) * (77 * R ^ 4 * wireSize C_in) =
            154 * R ^ 6 * wireSize C_in by ring]
        let C_msum : SPCircuit F n := sumOnCircuit (Icc 1 (2 * d))
          (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
            coeffLastNodesCircuit nodes_Rw (m' - 1)
              (mulCircuit ![C_dHz₀, prodOnCircuit (range m') fun _ => C_rem])
        have hmsum_ws : wireSize C_msum ≤ 322 * R ^ 7 * wireSize C_in := by
          refine (wireSize_sumOnCircuit_le _ _ _).trans ?_
          have hs : ∑ m' ∈ Icc 1 (2 * d),
              wireSize (coeffLastNodesCircuit nodes_Rw (m' - 1)
                (mulCircuit ![C_dHz₀, prodOnCircuit (range m') fun _ => C_rem])) ≤
              (2 * R) * (160 * R ^ 6 * wireSize C_in) := by
            calc _ ≤ ∑ _m' ∈ Icc 1 (2 * d), (160 * R ^ 6 * wireSize C_in) := sum_le_sum hterm_ws
              _ = #(Icc 1 (2 * d)) * (160 * R ^ 6 * wireSize C_in) := by rw [sum_const, smul_eq_mul]
              _ ≤ (2 * R) * (160 * R ^ 6 * wireSize C_in) :=
                Nat.mul_le_mul_right _ hIcc_R
          have htail : #(Icc 1 (2 * d)) + n + 1 ≤ 2 * R ^ 7 * wireSize C_in :=
            (hIccn_R.trans (Nat.mul_le_mul_left 2
              (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 7)))).trans
                (Nat.le_mul_of_pos_right _ hW1)
          linarith [show (2 * R) * (160 * R ^ 6 * wireSize C_in) =
            320 * R ^ 7 * wireSize C_in by ring]
        have hsub_ws : wireSize (subsetLowPartNodesCircuit nodes_Rw univ d C_msum) ≤
            655 * R ^ 9 * wireSize C_in := by
          refine (wireSize_subsetLowPartNodesCircuit_le _ _ _ _).trans ?_
          have hn2 : 4 * (n + 1) ^ 2 ≤ 4 * R ^ 7 * wireSize C_in :=
            ((Nat.mul_le_mul_left 4 hn1_sq_R2).trans
              (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hR1 (by omega)))).trans
                (Nat.le_mul_of_pos_right _ hW1)
          have hmul := Nat.mul_le_mul hRw_le (Nat.add_le_add hmsum_ws hn2)
          have htail : (R_w + 1) + n + 1 ≤ 3 * R ^ 9 * wireSize C_in :=
            (hRwn_R2.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hR1 (by omega)))).trans
              (Nat.le_mul_of_pos_right _ hW1)
          linarith [show (2 * R ^ 2) * (322 * R ^ 7 * wireSize C_in + 4 * R ^ 7 * wireSize C_in) =
            652 * R ^ 9 * wireSize C_in by ring]
        dsimp only [evalGAt]
        have h1 := wireSize_addCircuit_le ![1, h₁.eval z₀ ^ (2 * d + 1) * z₀]
          ![subsetLowPartNodesCircuit nodes_Rw univ d C_msum, constCircuit 1]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          wireSize_constCircuit] at h1
        have h660 : 660 * R ^ 9 ≤ R ^ 16 := by
          have h7 : 660 ≤ R ^ 7 :=
            le_trans (by norm_num : 660 ≤ 5 ^ 7) (Nat.pow_le_pow_left hR5 7)
          calc 660 * R ^ 9 ≤ R ^ 7 * R ^ 9 := Nat.mul_le_mul_right _ h7
            _ = R ^ 16 := by rw [← pow_add]
        have htail : 2 * n + 4 ≤ 5 * R ^ 9 * wireSize C_in :=
          ((h2n4_R.trans (Nat.mul_le_mul_right R (by omega : 2 ≤ 5))).trans
            (Nat.mul_le_mul_left 5
              (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 9)))).trans
                (Nat.le_mul_of_pos_right _ hW1)
        linarith [Nat.mul_le_mul_right (wireSize C_in) h660]
      have hgC_ws (s : Fin (D_z + 1)) : wireSize (gC s) ≤ R ^ 19 * wireSize C_in := by
        refine (wireSize_interpScalarCircuit_le nodes_Dz s.1 hevalG_ws).trans ?_
        have hmul := Nat.mul_le_mul_right (R ^ 16 * wireSize C_in) hDz_R
        have htail : (D_z + 1) + n + 1 ≤ 3 * R ^ 18 * wireSize C_in :=
          (hDzn_R2.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hR1 (by omega)))).trans
            (Nat.le_mul_of_pos_right _ hW1)
        have h5R : 5 * R ^ 18 ≤ R ^ 19 := by
          calc 5 * R ^ 18 ≤ R * R ^ 18 := Nat.mul_le_mul_right _ hR5
            _ = R ^ 19 := by rw [← pow_succ']
        linarith [Nat.mul_le_mul_right (wireSize C_in) h5R,
          show (2 * R ^ 2) * (R ^ 16 * wireSize C_in) = 2 * R ^ 18 * wireSize C_in by ring]
      have hconst_ws : n + 1 ≤ R ^ 19 * wireSize C_in :=
        (hn1_R.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 19))).trans
          (Nat.le_mul_of_pos_right _ hW1)
      have haw_cost : awUniversalCost m D_z ≤ R ^ 55 := by
        calc awUniversalCost m D_z ≤ 4 * (R ^ 3) ^ 18 := awUniversalCost_le_mul_pow hbase
          _ ≤ R * (R ^ 3) ^ 18 := Nat.mul_le_mul_right _ (by omega)
          _ = R ^ 55 := by rw [← pow_mul, ← pow_succ']
      have htr_step := wireSize_subsetLowPartNodesCircuit_le nodes_d2 univ d C_aw
      change wireSize C_tr ≤ _ at htr_step
      have hsc_step := wireSize_addCircuit_le ![(-1 : F) ^ m * c_m * c_den⁻¹] ![C_tr]
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hsc_step
      change wireSize C_scaled ≤ _ at hsc_step
      have hj_step := wireSize_substCircuit_le (affineInputCircuit id (fun _ => (1 : F)) (-b))
        C_scaled
      change wireSize C_j ≤ _ at hj_step
      have hC_aw_ws : wireSize C_aw ≤ R ^ 78 * wireSize C_in := by
        refine (wireSize_awGeneralCircuit_le m D_z hchar_aw
          (fun _ => by rw [wireSize_constCircuit]; exact hconst_ws) hgC_ws
          (fun _ => by rw [wireSize_constCircuit]; exact hconst_ws) m).trans ?_
        have hmul := Nat.mul_le_mul_right (R ^ 19 * wireSize C_in) hK_R
        have h1 : (5 * R ^ 2) * (R ^ 19 * wireSize C_in) ≤ R ^ 22 * wireSize C_in := by
          have h5_22 : 5 * R ^ 21 ≤ R ^ 22 := by
            calc 5 * R ^ 21 ≤ R * R ^ 21 := Nat.mul_le_mul_right _ hR5
              _ = R ^ 22 := by rw [← pow_succ']
          calc (5 * R ^ 2) * (R ^ 19 * wireSize C_in) = 5 * R ^ 21 * wireSize C_in := by ring
            _ ≤ R ^ 22 * wireSize C_in := Nat.mul_le_mul_right _ h5_22
        have h22_55 : R ^ 22 ≤ R ^ 55 := Nat.pow_le_pow_right hR1 (by omega)
        have ht1 : ((m + 1) + 2 * (D_z + 1)) * (R ^ 19 * wireSize C_in) ≤ R ^ 55 * wireSize C_in :=
          (hmul.trans h1).trans (Nat.mul_le_mul_right _ h22_55)
        have hn_55 : n ≤ R ^ 55 * wireSize C_in :=
          (hn_R.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 55))).trans
            (Nat.le_mul_of_pos_right _ hW1)
        have h5_78 : 5 * R ^ 55 ≤ R ^ 78 := by
          calc 5 * R ^ 55 ≤ R * R ^ 55 := Nat.mul_le_mul_right _ hR5
            _ = R ^ 56 := by rw [← pow_succ']
            _ ≤ R ^ 78 := Nat.pow_le_pow_right hR1 (by omega)
        have haw_w : 3 * awUniversalCost m D_z ≤ 3 * R ^ 55 * wireSize C_in :=
          (Nat.mul_le_mul_left 3 haw_cost).trans (Nat.le_mul_of_pos_right _ hW1)
        calc ((m + 1) + 2 * (D_z + 1)) * (R ^ 19 * wireSize C_in) + 3 * awUniversalCost m D_z + n
            ≤ R ^ 55 * wireSize C_in + 3 * R ^ 55 * wireSize C_in + R ^ 55 * wireSize C_in :=
              Nat.add_le_add (Nat.add_le_add ht1 haw_w) hn_55
          _ = 5 * R ^ 55 * wireSize C_in := by ring
          _ ≤ R ^ 78 * wireSize C_in := Nat.mul_le_mul_right _ h5_78
      generalize wireSize C_aw = ws_aw at hC_aw_ws htr_step
      generalize wireSize C_tr = ws_tr at htr_step hsc_step
      generalize wireSize C_scaled = ws_sc at hsc_step hj_step
      generalize wireSize C_j = ws_j at hj_step ⊢
      have hC_tr_ws : ws_tr ≤ 3 * R ^ 80 * wireSize C_in := by
        have hn2 : 4 * (n + 1) ^ 2 ≤ R ^ 78 * wireSize C_in := by
          have h4_3 : 4 * R ^ 2 ≤ R ^ 3 := by
            calc 4 * R ^ 2 ≤ R * R ^ 2 := Nat.mul_le_mul_right _ (by omega)
              _ = R ^ 3 := by rw [← pow_succ']
          exact (((Nat.mul_le_mul_left 4 hn1_sq_R2).trans h4_3).trans
            (Nat.pow_le_pow_right hR1 (by omega))).trans (Nat.le_mul_of_pos_right _ hW1)
        have hmul := Nat.mul_le_mul hd2_R2 (Nat.add_le_add hC_aw_ws hn2)
        have htail : (d ^ 2 + 1) + n + 1 ≤ R ^ 80 * wireSize C_in := by
          have h2_3 : 2 * R ^ 2 ≤ R ^ 3 := by
            calc 2 * R ^ 2 ≤ R * R ^ 2 := Nat.mul_le_mul_right _ (by omega)
              _ = R ^ 3 := by rw [← pow_succ']
          exact ((hd2n_R2.trans h2_3).trans (Nat.pow_le_pow_right hR1 (by omega))).trans
            (Nat.le_mul_of_pos_right _ hW1)
        have hm2 : R ^ 2 * (R ^ 78 * wireSize C_in + R ^ 78 * wireSize C_in) =
            2 * R ^ 80 * wireSize C_in := by ring
        calc ws_tr ≤ (d ^ 2 + 1) * (ws_aw + 4 * (n + 1) ^ 2) + ((d ^ 2 + 1) + n + 1) := by
              exact htr_step.trans_eq (by ring)
          _ ≤ R ^ 2 * (R ^ 78 * wireSize C_in + R ^ 78 * wireSize C_in) +
                R ^ 80 * wireSize C_in := Nat.add_le_add hmul htail
          _ = 3 * R ^ 80 * wireSize C_in := by rw [hm2]; ring
      have hC_sc_ws : ws_sc ≤ 4 * R ^ 80 * wireSize C_in := by
        have hn2_80 : n + 2 ≤ R ^ 80 * wireSize C_in :=
          (hn2_R.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 80))).trans
            (Nat.le_mul_of_pos_right _ hW1)
        calc ws_sc ≤ ws_tr + (n + 2) := hsc_step.trans_eq (by ring)
          _ ≤ 3 * R ^ 80 * wireSize C_in + R ^ 80 * wireSize C_in := Nat.add_le_add hC_tr_ws hn2_80
          _ = 4 * R ^ 80 * wireSize C_in := by ring
      have haff : (∑ i : Fin n, wireSize (affineInputCircuit id (fun _ => (1 : F)) (-b) i)) + n ≤
          R ^ 80 * wireSize C_in := by
        have hs : ∑ i : Fin n, wireSize (affineInputCircuit id (fun _ => (1 : F)) (-b) i) ≤
            n * (3 * n + 4) := by
          calc _ ≤ ∑ _i : Fin n, (3 * n + 4) :=
                sum_le_sum fun i _ => wireSize_affineInputCircuit_le _ _ _ i
            _ = n * (3 * n + 4) := by rw [sum_const, card_fin, smul_eq_mul]
        have h4_3 : 4 * R ^ 2 ≤ R ^ 3 := by
          calc 4 * R ^ 2 ≤ R * R ^ 2 := Nat.mul_le_mul_right _ (by omega)
            _ = R ^ 3 := by rw [← pow_succ']
        exact ((Nat.add_le_add_right hs n).trans haff_R2).trans
          ((h4_3.trans (Nat.pow_le_pow_right hR1 (by omega))).trans
            (Nat.le_mul_of_pos_right _ hW1))
      have h5_82 : 5 * R ^ 80 * wireSize C_in ≤ R ^ 82 * wireSize C_in := by
        refine Nat.mul_le_mul_right _ ?_
        calc 5 * R ^ 80 ≤ R * R ^ 80 := Nat.mul_le_mul_right _ hR5
          _ = R ^ 81 := by rw [← pow_succ']
          _ ≤ R ^ 82 := Nat.pow_le_pow_right hR1 (by omega)
      calc ws_j ≤ ws_sc +
        ((∑ i : Fin n, wireSize (affineInputCircuit id (fun _ => (1 : F)) (-b) i)) + n) :=
            hj_step.trans_eq (by ring)
        _ ≤ 4 * R ^ 80 * wireSize C_in + R ^ 80 * wireSize C_in := Nat.add_le_add hC_sc_ws haff
        _ = 5 * R ^ 80 * wireSize C_in := by ring
        _ ≤ R ^ 82 * wireSize C_in := h5_82
    exact ⟨C_j, hC_j_poly, hC_j_pdepth, hC_j_depth, hC_j_ws⟩
  choose C_irr hC_irr_poly hC_irr_pdepth hC_irr_depth hC_irr_ws using hirr_step
  let C_prod : SPCircuit F n := prodOnCircuit univ C_irr
  let C_out : SPCircuit F n := addCircuit ![c_g] ![C_prod]
  refine ⟨C_out, ?_, ?_, ?_, ?_⟩
  · simp [C_out, C_prod, polynomial_prodOnCircuit, hC_irr_poly, ← hg_eq]
  · refine productDepth_addCircuit_le _ _ fun idx => ?_
    fin_cases idx; dsimp only [Matrix.cons_val_zero]
    exact (productDepth_prodOnCircuit_le (Δ := C_in.productDepth + 7)
      fun j _ => hC_irr_pdepth j).trans (by omega)
  · refine depth_addCircuit_le (D := C_in.depth + 41) _ _ fun idx => ?_
    fin_cases idx; dsimp only [Matrix.cons_val_zero]
    exact depth_prodOnCircuit_le (D := C_in.depth + 40) fun j _ => hC_irr_depth j
  · rw [factorClosureCircuitCost]
    have hk_d : k_irr ≤ d := hk_le.trans hg_deg
    generalize hR_def : d + n + 5 = R at hC_irr_ws ⊢
    have hR5 : 5 ≤ R := by omega
    have hR1 : 1 ≤ R := by omega
    have htail_R : k_irr + 2 * n + 3 ≤ 2 * R := by omega
    have hd2_R : d + 2 ≤ R := by omega
    clear hR_def
    have hW1 : 1 ≤ wireSize C_in := wireSize_pos C_in
    have h1 := wireSize_addCircuit_le ![c_g] ![C_prod]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h1
    change wireSize C_out ≤ _ at h1
    have h2 := wireSize_prodOnCircuit_le univ C_irr
    have hsum : ∑ j ∈ (univ : Finset (Fin k_irr)), wireSize (C_irr j) ≤
        d * (R ^ 82 * wireSize C_in) := by
      calc _ ≤ ∑ _j ∈ (univ : Finset (Fin k_irr)), (R ^ 82 * wireSize C_in) :=
            sum_le_sum fun j _ => hC_irr_ws j
        _ = k_irr * (R ^ 82 * wireSize C_in) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ d * (R ^ 82 * wireSize C_in) := Nat.mul_le_mul_right _ hk_d
    rw [card_univ, Fintype.card_fin] at h2
    have htail : k_irr + 2 * n + 3 ≤ 2 * R ^ 82 * wireSize C_in :=
      (htail_R.trans (Nat.mul_le_mul_left 2
        (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 82)))).trans
          (Nat.le_mul_of_pos_right _ hW1)
    have hd2 : (d + 2) * R ^ 82 ≤ R ^ 84 := by
      calc (d + 2) * R ^ 82 ≤ R * R ^ 82 := Nat.mul_le_mul_right _ hd2_R
        _ = R ^ 83 := by rw [← pow_succ']
        _ ≤ R ^ 84 := Nat.pow_le_pow_right hR1 (by omega)
    linarith [Nat.mul_le_mul_right (wireSize C_in) hd2,
      show d * (R ^ 82 * wireSize C_in) + 2 * R ^ 82 * wireSize C_in =
        (d + 2) * R ^ 82 * wireSize C_in by ring]

/-- **Binary arithmetic `Formula` closure under multivariate factorization** in zero or large
characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`). -/
theorem exists_arithFormula_of_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    {f g : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d) (hdvd : g ∣ f)
    (F_in : Formula (arithSignature F) n) (hF_in : arithFormulaPoly F_in = f) :
    ∃ F_out : Formula (arithSignature F) n,
      arithFormulaPoly F_out = g ∧
      F_out.nodeCount ≤ 5 * factorClosureFormulaCost d * F_in.nodeCount := by
  obtain ⟨F_sp, hpoly, -, hnc⟩ := exists_spFormula_of_dvd hchar hf0 hd hdvd
    (arithFormulaToSPFormula F_in)
    ((polynomial_arithFormulaToSPFormula F_in).trans hF_in)
  refine ⟨spFormulaToArithFormula F_sp,
    (arithFormulaPoly_spFormulaToArithFormula F_sp).trans hpoly, ?_⟩
  rw [nodeCount_arithFormulaToSPFormula] at hnc
  exact (nodeCount_spFormulaToArithFormula_le F_sp).trans
    ((Nat.mul_le_mul_left 5 hnc).trans_eq (by ring))

end LargeCharClosure

end PaperLib.Computability.Circuit
