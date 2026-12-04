/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import PaperLib.Computability.Circuit.BorderAlgebra
public import PaperLib.Computability.Circuit.ImplicitRootClosure
public import PaperLib.Computability.Circuit.SymmetricRootFormula
public import PaperLib.RingTheory.PowerSeries.BlowupFurstenberg
public import PaperLib.RingTheory.PowerSeries.MultivariateHensel

import CslibFrontier.Computability.Circuit.Arithmetic.Gradient
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Logic.Equiv.Option
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Border Complexity Closure Under Polynomial Factorization

This module proves Bürgisser's border complexity closure theorem in characteristic zero inside
`namespace PaperLib.Computability.Circuit`: if a nonzero multivariate polynomial $f$ (of
arbitrarily high degree) is computed within $s$ arithmetic circuit nodes over a field $\mathbb{F}$
of characteristic zero and $g \mid f$ has total degree at most $d$, then $g$ is approximated within
$\mathrm{poly}(s, d)$ arithmetic circuit nodes in border complexity (`ApproximatedWithin`).

## Main definitions

* `PaperLib.Computability.Circuit.borderFactorCost`: explicit polynomial node bound
  `(s + d + 6) ^ 80` for border-complexity factorization closure.

## Main results

* `PaperLib.Computability.Circuit.approximatedWithin_of_dvd`: border complexity closure under
  polynomial factorization in characteristic zero (`ApproximatedWithin g (borderFactorCost s d)`).

## References

* P. Bürgisser, *The complexity of factors of multivariate polynomials*, Foundations of
  Computational Mathematics **4** (2004), 369--396. `doi:10.1007/s10208-002-0059-5`.
* H. Furstenberg, *Algebraic functions over finite fields*, Journal of Algebra **7** (1967),
  271--277. `doi:10.1016/0021-8693(67)90061-0`.
-/

public section

namespace PaperLib.Computability.Circuit

open Finset MvPolynomial PaperLib.PowerSeries Cslib.Circuits Cslib.Circuits.Arithmetic
open scoped LaurentSeries

universe u

/-- Explicit polynomial node bound for border complexity closure under polynomial factorization in
characteristic zero. -/
@[expose] def borderFactorCost (s d : ℕ) : ℕ :=
  (s + d + 6) ^ 80

section ActiveVariableReduction

private theorem exists_active_fin_factor {F : Type*} [Field F] {σ : Type*}
    {f g : MvPolynomial σ F} {s d : ℕ} (hf0 : f ≠ 0) (hd : g.totalDegree ≤ d) (hdvd : g ∣ f)
    (hf : ComputedWithin f s) :
    ∃ (n : ℕ) (x : Fin n → σ) (c : Circuit (arithSignature F) n 1)
      (f_fin g_fin : MvPolynomial (Fin n) F),
      n + c.size ≤ s ∧
      c.polynomial 0 = f_fin ∧
      MvPolynomial.rename x f_fin = f ∧
      MvPolynomial.rename x g_fin = g ∧
      f_fin ≠ 0 ∧ g_fin ∣ f_fin ∧ g_fin.totalDegree ≤ d := by
  classical
  obtain ⟨n₀, x₀, c₀, hn₀, hcf₀⟩ := hf
  let S_vars : Finset σ := univ.image x₀
  let n : ℕ := #S_vars
  have hn_le : n ≤ n₀ := card_image_le.trans (by simp)
  let eS : Fin n ≃ S_vars := S_vars.equivFin.symm
  let x : Fin n → σ := fun i => (eS i).1
  have hx_inj : Function.Injective x := fun i j hij => eS.injective (Subtype.ext hij)
  let idx : Fin n₀ → Fin n := fun k => eS.symm ⟨x₀ k, mem_image_of_mem x₀ (mem_univ k)⟩
  have hx_idx : x ∘ idx = x₀ := funext fun k => by simp [x, idx]
  let c : Circuit (arithSignature F) n 1 := c₀.mapInputs idx
  let f_fin : MvPolynomial (Fin n) F := c.polynomial 0
  have hc_size : n + c.size ≤ s := by rw [Circuit.mapInputs_size]; omega
  have hf_fin_eq : f_fin = MvPolynomial.rename idx (c₀.polynomial 0) := by
    rw [show f_fin = c.polynomial 0 from rfl, Circuit.polynomial, Circuit.eval_mapInputs,
      Circuit.rename_polynomial]
  have hren_f : MvPolynomial.rename x f_fin = f := by
    rw [hf_fin_eq, rename_rename, hx_idx, hcf₀]
  have hf_fin0 : f_fin ≠ 0 := fun h0 => hf0 (by rw [← hren_f, h0, map_zero])
  obtain ⟨u, hfu⟩ := hdvd
  have hg0 : g ≠ 0 := fun h0 => hf0 (by rw [hfu, h0, zero_mul])
  have hu0 : u ≠ 0 := fun h0 => hf0 (by rw [hfu, h0, mul_zero])
  have hg_vars : ∀ w ∈ g.vars, w ∈ Set.range x := by
    intro w hw
    by_contra hnot
    let eqw : MvPolynomial σ F ≃ₐ[F] Polynomial (MvPolynomial {v : σ // v ≠ w} F) :=
      (MvPolynomial.renameEquiv F (Equiv.optionSubtypeNe w).symm).trans
        (MvPolynomial.optionEquivLeft F {v : σ // v ≠ w})
    have heqw_X_w : eqw (X w) = Polynomial.X := by simp [eqw]
    have heqw_X_ne (v : σ) (hvw : v ≠ w) : eqw (X v) = Polynomial.C (X ⟨v, hvw⟩) := by
      have hsymm : (Equiv.optionSubtypeNe w).symm v = some ⟨v, hvw⟩ := by
        apply (Equiv.optionSubtypeNe w).injective
        rw [Equiv.apply_symm_apply]; rfl
      simp [eqw, hsymm]
    have hef_deg : (eqw f).natDegree = 0 := by
      rw [← hren_f]
      have hcomp : eqw.toAlgHom.comp (MvPolynomial.rename x) =
          (Polynomial.CAlgHom (A := MvPolynomial {v : σ // v ≠ w} F) (R := F)).comp
            (MvPolynomial.rename (fun i : Fin n =>
              (⟨x i, fun h => hnot ⟨i, h⟩⟩ : {v // v ≠ w}))) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [heqw_X_ne (x i) (fun h => hnot ⟨i, h⟩)]
      have hEq := AlgHom.congr_fun hcomp f_fin
      change eqw (MvPolynomial.rename x f_fin) = Polynomial.C _ at hEq
      rw [hEq, Polynomial.natDegree_C]
    have heg_ne : eqw g ≠ 0 := fun h0 => hg0 (eqw.injective (by simpa using h0))
    have heu_ne : eqw u ≠ 0 := fun h0 => hu0 (eqw.injective (by simpa using h0))
    have hmul_deg := Polynomial.natDegree_mul heg_ne heu_ne
    rw [← map_mul, ← hfu, hef_deg] at hmul_deg
    have heg_deg : (eqw g).natDegree = 0 := by omega
    have hconst : eqw g = Polynomial.C ((eqw g).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero heg_deg
    obtain ⟨m, hm_supp, hm_pos⟩ := (MvPolynomial.mem_vars_iff_mem_support w).mp hw
    have hm_ne : m w ≠ 0 := Finsupp.mem_support_iff.mp hm_pos
    have hcoeff_ne : (eqw g).coeff (m w) ≠ 0 := by
      have hterm : ((eqw g).coeff (m w)).coeff
          (Finsupp.comapDomain Subtype.val m Subtype.val_injective.injOn) = g.coeff m := by
        have hsum : eqw g = ∑ e ∈ g.support,
            Polynomial.C (monomial (Finsupp.comapDomain Subtype.val e Subtype.val_injective.injOn)
              (g.coeff e)) * Polynomial.X ^ (e w) := by
          conv_lhs => rw [g.as_sum, map_sum]
          refine sum_congr rfl fun e _ => ?_
          rw [monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Finsupp.prod,
            map_prod]
          have hsplit : e.support = (if e w = 0 then ∅ else {w}) ∪ e.support.erase w := by
            ext v; by_cases hvw : v = w
            · subst hvw; by_cases he0 : e v = 0 <;> simp [he0, Finsupp.mem_support_iff]
            · by_cases he0 : e w = 0 <;> simp [he0]
          have hdisj : Disjoint (if e w = 0 then (∅ : Finset σ) else {w}) (e.support.erase w) := by
            split_ifs <;> simp
          conv_lhs => rw [hsplit, prod_union hdisj]
          have h1 : ∏ v ∈ (if e w = 0 then (∅ : Finset σ) else {w}), eqw (X v) ^ e v =
              Polynomial.X ^ e w := by
            split_ifs with h0
            · simp [h0]
            · simp [heqw_X_w]
          have h2 : ∏ v ∈ e.support.erase w, eqw (X v) ^ e v =
              Polynomial.C (∏ v ∈
                (Finsupp.comapDomain Subtype.val e Subtype.val_injective.injOn).support,
                (X v : MvPolynomial {v : σ // v ≠ w} F) ^
                  (Finsupp.comapDomain Subtype.val e Subtype.val_injective.injOn) v) := by
            rw [map_prod]
            refine Finset.prod_bij (fun (v : σ) (hv : v ∈ e.support.erase w) =>
                (⟨v, (mem_erase.mp hv).1⟩ : {v // v ≠ w})) ?_ ?_ ?_ ?_
            · intro v hv; simp [Finsupp.mem_support_iff.mp (mem_erase.mp hv).2]
            · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
            · intro ⟨v, hv⟩ hmem
              refine ⟨v, mem_erase.mpr ⟨hv, ?_⟩, rfl⟩
              exact Finsupp.mem_support_iff.mpr (by simpa using hmem)
            · intro v hv
              rw [map_pow, heqw_X_ne v (mem_erase.mp hv).1]; rfl
          simp_rw [map_pow]
          rw [h1, h2, show (algebraMap F (Polynomial (MvPolynomial {v : σ // v ≠ w} F)))
              (g.coeff e) = Polynomial.C (C (g.coeff e)) from rfl,
            mul_left_comm (Polynomial.C (C (g.coeff e))), mul_comm (Polynomial.X ^ e w),
            ← map_mul, monomial_eq]; rfl
        rw [hsum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum, Finset.sum_eq_single m]
        · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, coeff_monomial, ite_eq_left rfl]
        · intro e _ hem
          rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs with hew
          · rw [coeff_monomial, ite_eq_right]
            intro hcomap; apply hem; ext v
            by_cases hvw : v = w
            · exact hvw ▸ hew.symm
            · simpa using DFunLike.congr_fun hcomap ⟨v, hvw⟩
          · simp
        · intro hm'; exact False.elim (hm' hm_supp)
      intro h0
      rw [h0, AddMonoidAlgebra.coeff_zero] at hterm
      exact Finsupp.mem_support_iff.mp hm_supp hterm.symm
    rw [hconst, Polynomial.coeff_C, ite_eq_right hm_ne] at hcoeff_ne
    exact hcoeff_ne rfl
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have hgv : g.vars = ∅ := by
      ext w; simp only [notMem_empty, iff_false]
      intro hw; obtain ⟨i, _⟩ := hg_vars w hw; exact absurd i.isLt (by omega)
    have hg_deg0 : g.totalDegree = 0 := by
      rw [totalDegree_eq_zero_iff]
      intro m hm w; by_contra hmw
      have : w ∈ g.vars := (MvPolynomial.mem_vars_iff_mem_support w).mpr
        ⟨m, hm, Finsupp.mem_support_iff.mpr hmw⟩
      rw [hgv] at this; exact notMem_empty w this
    let g_fin : MvPolynomial (Fin n) F := C (constantCoeff g)
    have hren_g : MvPolynomial.rename x g_fin = g := by
      simpa [g_fin] using (eq_C_of_totalDegree_eq_zero hg_deg0).symm
    have hg_fin0 : g_fin ≠ 0 := fun h0 => hg0 (by rw [← hren_g, h0, map_zero])
    have hdvd_fin : g_fin ∣ f_fin :=
      ((isUnit_iff_totalDegree_eq_zero hg_fin0).mpr (by simp [g_fin])).dvd
    exact ⟨n, x, c, f_fin, g_fin, hc_size, rfl, hren_f, hren_g, hf_fin0, hdvd_fin,
      by simp [g_fin]⟩
  · let retract : σ → Fin n := fun w =>
      if hw : w ∈ Set.range x then hw.choose else ⟨0, hn_pos⟩
    have hret_x (i : Fin n) : retract (x i) = i := by
      have hw : x i ∈ Set.range x := ⟨i, rfl⟩
      simp only [retract, dite_eq_left hw]
      exact hx_inj hw.choose_spec
    have hx_ret {w : σ} (hw : w ∈ Set.range x) : x (retract w) = w := by
      obtain ⟨i, rfl⟩ := hw; rw [hret_x]
    let g_fin : MvPolynomial (Fin n) F := MvPolynomial.rename retract g
    have hret_f : MvPolynomial.rename retract f = f_fin := by
      rw [← hren_f, rename_rename]
      have : retract ∘ x = id := funext hret_x
      rw [this, rename_id, AlgHom.id_apply]
    have hren_g : MvPolynomial.rename x g_fin = g := by
      rw [show g_fin = MvPolynomial.rename retract g from rfl, rename_rename]
      have h1 : MvPolynomial.rename (x ∘ retract) g = MvPolynomial.rename id g := by
        conv_lhs => rw [g.as_sum, map_sum]
        conv_rhs => rw [g.as_sum, map_sum]
        refine sum_congr rfl fun e he => ?_
        rw [rename_monomial, rename_monomial]
        congr 2
        exact Finsupp.mapDomain_congr fun v hv => by
          simp only [Function.comp_apply, id_eq]
          exact hx_ret (hg_vars v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨e, he, hv⟩))
      rw [h1, rename_id, AlgHom.id_apply]
    have hdvd_fin : g_fin ∣ f_fin := by
      rw [← hret_f]; exact map_dvd (MvPolynomial.rename retract) ⟨u, hfu⟩
    have hg_fin_deg : g_fin.totalDegree ≤ d :=
      (MvPolynomial.totalDegree_rename_le retract g).trans hd
    exact ⟨n, x, c, f_fin, g_fin, hc_size, rfl, hren_f, hren_g, hf_fin0, hdvd_fin, hg_fin_deg⟩

end ActiveVariableReduction

section BorderClosureMain

private theorem computedWithin_preproc_and_deriv {F : Type*} [Field F] {n s : ℕ}
    (a b : Fin n → F) (c : Circuit (arithSignature F) n 1) (hs : n + c.size ≤ s) :
    ComputedWithin (preprocPoly a b (c.polynomial 0)) (26 * s + 3) ∧
    ComputedWithin (MvPolynomial.pderiv (Fin.last n) (preprocPoly a b (c.polynomial 0)))
      (26 * s + 3) := by
  let U := MvPolynomial (Fin (n + 1)) F
  let I : Interpretation (arithSignature F) U := arithInterpretationWith F MvPolynomial.C
  let aff (i : Fin n) : (Fin (n + 1) → U) → U :=
    fun z => z i.castSucc + MvPolynomial.C (a i) * z (Fin.last n) + MvPolynomial.C (b i)
  have haff (i : Fin n) : Synthesis I (inputs (n + 1)) {aff i} 5 := by
    have hxi : Synthesis I (inputs (n + 1)) {fun z => z i.castSucc} 0 :=
      Synthesis.of_mem (Set.mem_range_self i.castSucc)
    have hxy : Synthesis I (inputs (n + 1)) {fun z => z (Fin.last n)} 0 :=
      Synthesis.of_mem (Set.mem_range_self (Fin.last n))
    have ha := Synthesis.arith_const (R := U) (constant := MvPolynomial.C)
      (s := inputs (n + 1)) (a i)
    have hb := Synthesis.arith_const (R := U) (constant := MvPolynomial.C)
      (s := inputs (n + 1)) (b i)
    have hmul := Synthesis.combine (result := fun z => MvPolynomial.C (a i) * z (Fin.last n))
      ha hxy (Synthesis.arith_mul (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hadd1 := Synthesis.combine
      (result := fun z => z i.castSucc + MvPolynomial.C (a i) * z (Fin.last n))
      hxi hmul (Synthesis.arith_add (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact (Synthesis.combine (result := aff i) hadd1 hb
      (Synthesis.arith_add (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))).mono le_rfl le_rfl (by omega)
  obtain ⟨d_pre, hd_comp, hd_size⟩ :=
    (Synthesis.family aff (fun _ => 5) haff).exists_circuit_outputs
  let c_Pf : Circuit (arithSignature F) (n + 1) 1 := c.comp d_pre
  have hcPf_poly : c_Pf.polynomial 0 = preprocPoly a b (c.polynomial 0) := by
    rw [Circuit.polynomial, Circuit.eval_comp, hd_comp, ← Circuit.aeval_polynomial_mvPolynomial]
    rfl
  have hcPf_size : c_Pf.size ≤ 5 * s := by
    rw [Circuit.size_comp]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hd_size; omega
  obtain ⟨c_grad, hcg_size, -, hcg0, hcg_der⟩ := c_Pf.exists_gradient 0
  let c_val : Circuit (arithSignature F) (n + 1) 1 := ⟨c_grad.program, fun _ => c_grad.outputs 0⟩
  let c_der : Circuit (arithSignature F) (n + 1) 1 :=
    ⟨c_grad.program, fun _ => c_grad.outputs (Fin.last n).succ⟩
  refine ⟨⟨n + 1, id, c_val, ?_, ?_⟩, ⟨n + 1, id, c_der, ?_, ?_⟩⟩
  · change n + 1 + c_grad.size ≤ 26 * s + 3; omega
  · rw [rename_id, AlgHom.id_apply]; exact hcg0.trans hcPf_poly
  · change n + 1 + c_grad.size ≤ 26 * s + 3; omega
  · rw [rename_id, AlgHom.id_apply]; exact (hcg_der (Fin.last n)).trans (by rw [hcPf_poly])

private theorem pderiv_last_shift_last {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    {n : ℕ} (α : E) (P : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial.pderiv (Fin.last n)
      (aeval (Fin.lastCases (X (Fin.last n) + C α) fun k => X k.castSucc)
        (MvPolynomial.map (algebraMap F E) P)) =
    aeval (Fin.lastCases (X (Fin.last n) + C α) fun k => X k.castSucc)
      (MvPolynomial.map (algebraMap F E) (MvPolynomial.pderiv (Fin.last n) P)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul, Derivation.leibniz, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hp, map_add, map_mul, map_mul,
      map_add, map_mul, map_mul, MvPolynomial.map_X, pderiv_X]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp
    · simp

private theorem evalLaurentLastTwo_blow_eq_affine {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (α α_i β_j : E) (P : MvPolynomial (Fin (n + 1)) F) :
    evalLaurentLastTwo α_i β_j
      (blowPoly (aeval (Fin.lastCases (X (Fin.last n) + C α) fun k => X k.castSucc)
        (MvPolynomial.map (algebraMap F E) P))) =
    aeval (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 β_j + HahnSeries.C α))
        fun k : Fin n => MvPolynomial.C (HahnSeries.single 2 (α_i * β_j)) * X k)
      (MvPolynomial.map ((HahnSeries.C : E →+* E⸨X⸩).comp (algebraMap F E)) P) := by
  let Φ₁ : MvPolynomial (Fin (n + 1)) F →+* MvPolynomial (Fin n) E⸨X⸩ :=
    (evalLaurentLastTwo α_i β_j).comp
      ((blowPoly : MvPolynomial (Fin (n + 1)) E →ₐ[E] _).toRingHom.comp
        ((aeval (Fin.lastCases (X (Fin.last n) + C α) fun k => X k.castSucc) :
          MvPolynomial (Fin (n + 1)) E →ₐ[E] _).toRingHom.comp
            (MvPolynomial.map (algebraMap F E))))
  let Φ₂ : MvPolynomial (Fin (n + 1)) F →+* MvPolynomial (Fin n) E⸨X⸩ :=
    (aeval (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 β_j + HahnSeries.C α))
        fun k : Fin n => MvPolynomial.C (HahnSeries.single 2 (α_i * β_j)) * X k) :
      MvPolynomial (Fin (n + 1)) E⸨X⸩ →ₐ[E⸨X⸩] _).toRingHom.comp
        (MvPolynomial.map ((HahnSeries.C : E →+* E⸨X⸩).comp (algebraMap F E)))
  have hhom : Φ₁ = Φ₂ := MvPolynomial.ringHom_ext
    (fun c => by simp [Φ₁, Φ₂])
    (fun k => Fin.lastCases
      (by simp [Φ₁, Φ₂])
      (fun i => by
        simp only [Φ₁, Φ₂, RingHom.coe_comp, AlgHom.toRingHom_eq_coe, Function.comp_apply,
          RingHom.coe_coe, MvPolynomial.map_X, aeval_X, Fin.lastCases_castSucc,
          blowPoly_X_castSucc, map_mul, evalLaurentLastTwo_X_castSucc_castSucc,
          evalLaurentLastTwo_X_castSucc_last, evalLaurentLastTwo_X_last]
        rw [mul_assoc, ← MvPolynomial.C_mul, HahnSeries.single_mul_single, mul_comm (X i)]
        rfl) k)
  simpa only [Φ₁, Φ₂, RingHom.coe_comp, AlgHom.toRingHom_eq_coe, Function.comp_apply,
    RingHom.coe_coe] using RingHom.congr_fun hhom P

private lemma list_map_prod_eq_fin_prod {α M : Type*} [CommMonoid M] (l : List α) (f : α → M) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ (fun i : Fin (tl.length + 1) => f ((a :: tl).get i))).symm

private lemma multiset_map_finset_sum_prod {ι α M : Type*} [CommMonoid M] (s : Finset ι)
    (g : ι → Multiset α) (f : α → M) :
    ((∑ i ∈ s, g i).map f).prod = ∏ i ∈ s, ((g i).map f).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]

private lemma coeff_zero_prod_X_sub_C {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).coeff 0 = (-1) ^ #s * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih, Finset.card_insert_of_notMem ha,
      Finset.prod_insert ha, pow_succ']
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
    ring

private lemma totalDegree_le_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : Type*} {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    p.totalDegree ≤ (MvPolynomial.map f p).totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => ?_
  have hs' : s ∈ (MvPolynomial.map f p).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    exact MvPolynomial.mem_support_iff.mp hs (hf (by simpa using h0))
  exact MvPolynomial.le_totalDegree hs'

private lemma degree_eq_sum {α : Type*} (u : α →₀ ℕ) :
    u.degree = u.sum fun _ e => e := by
  rw [Finsupp.degree_apply]; rfl

private lemma truncTotal_coe_of_totalDegree_le {R : Type*} [CommSemiring R] {n d : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p.totalDegree ≤ d) :
    MvPowerSeries.truncTotal (d + 1) (p : MvPowerSeries (Fin n) R) = p := by
  ext u
  rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPolynomial.coeff_coe]
  split_ifs with hu
  · rfl
  · by_contra hne
    have hmem : u ∈ p.support := MvPolynomial.mem_support_iff.mpr (Ne.symm hne)
    have hle := (MvPolynomial.le_totalDegree hmem).trans hp
    rw [← degree_eq_sum] at hle
    omega

private lemma totalDegree_truncTotal_le {R : Type*} [CommSemiring R] {n : ℕ} (d : ℕ)
    (φ : MvPowerSeries (Fin n) R) : (MvPowerSeries.truncTotal (d + 1) φ).totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun u hu => ?_
  rw [← degree_eq_sum]
  by_contra hgt
  have hne := MvPolynomial.mem_support_iff.mp hu
  rw [MvPowerSeries.coeff_truncTotal_eq_ite, ite_eq_right (by omega)] at hne
  exact hne rfl

private lemma truncTotal_prod_eq_truncateTotalDegree {R : Type*} [CommRing R] {ι : Type*}
    {n : ℕ} (s : Finset ι) (f : ι → MvPowerSeries (Fin n) R) (d : ℕ) :
    MvPowerSeries.truncTotal (d + 1) (∏ i ∈ s, f i) =
      truncateTotalDegree d (∏ i ∈ s, MvPowerSeries.truncTotal (d + 1) (f i)) := by
  classical
  have hmul_tr (A B : MvPowerSeries (Fin n) R) :
      MvPowerSeries.truncTotal (d + 1) (A * B) =
        truncateTotalDegree d
          (MvPowerSeries.truncTotal (d + 1) A * MvPowerSeries.truncTotal (d + 1) B) := by
    ext u
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, coeff_truncateTotalDegree]
    split_ifs with h1 h2
    · rw [MvPowerSeries.coeff_mul, MvPolynomial.coeff_mul]
      refine sum_congr rfl fun ab hab => ?_
      have hdeg : ab.1.degree + ab.2.degree = u.degree := by
        rw [← map_add, HasAntidiagonal.mem_antidiagonal.mp hab]
      rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite,
        ite_eq_left (by omega), ite_eq_left (by omega)]
    · omega
    · omega
    · rfl
  have htr_mul (p q : MvPolynomial (Fin n) R) :
      truncateTotalDegree d (truncateTotalDegree d p * q) = truncateTotalDegree d (p * q) := by
    ext u
    rw [coeff_truncateTotalDegree, coeff_truncateTotalDegree]
    split_ifs with hu
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine sum_congr rfl fun ab hab => ?_
      have hdeg : ab.1.degree + ab.2.degree = u.degree := by
        rw [← map_add, HasAntidiagonal.mem_antidiagonal.mp hab]
      rw [coeff_truncateTotalDegree, ite_eq_left (by omega)]
    · rfl
  induction s using Finset.induction_on with
  | empty =>
    ext u; rw [Finset.prod_empty, Finset.prod_empty, MvPowerSeries.coeff_truncTotal_eq_ite,
      coeff_truncateTotalDegree, MvPowerSeries.coeff_one, coeff_one]
    by_cases hu : u.degree ≤ d <;> simp [hu, eq_comm]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hmul_tr, ih,
      mul_comm (MvPowerSeries.truncTotal (d + 1) (f a)), htr_mul, mul_comm]

private lemma border_hterm_arith {s R : ℕ} (hsR : s ≤ R) (hR6 : 6 ≤ R) :
    1 + (1 + (130 * s + 19) + 1 + (2 * R * (2 * R * (130 * R + 1) + 2) + 1) + 1) + 1 ≤
      800 * R ^ 3 := by
  have hR2 : 6 * R ≤ R ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right R hR6
  have hR3 : 6 * R ^ 2 ≤ R ^ 3 := (Nat.mul_le_mul_right (R ^ 2) hR6).trans_eq (pow_succ' R 2).symm
  nlinarith

private lemma truncateTotalDegree_eq_sum_scale {F : Type*} [Field F] {n D : ℕ}
    (nodes : Fin (D + 1) ↪ F) {p : MvPolynomial (Fin n) F} (hp : p.totalDegree ≤ D) (d : ℕ) :
    truncateTotalDegree d p =
      ∑ k : Fin (D + 1),
        MvPolynomial.C (∑ r ∈ range (d + 1), (Lagrange.basis univ nodes k).coeff r) *
          aeval (fun i : Fin n => MvPolynomial.C (nodes k) * X i) p := by
  let Q : Polynomial (MvPolynomial (Fin n) F) :=
    ∑ r ∈ range (D + 1), Polynomial.C (homogeneousComponent r p) * Polynomial.X ^ r
  have hQdeg : Q.natDegree < #(univ : Finset (Fin (D + 1))) := by
    rw [card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (mem_range_succ_iff.mp hr))
  have hQcoeff (r : ℕ) : Q.coeff r = homogeneousComponent r p := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    split_ifs with hr
    · rfl
    · symm; ext u; rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
      split_ifs with hu
      · by_cases hmem : u ∈ p.support
        · have hle := (MvPolynomial.le_totalDegree hmem).trans hp
          rw [← degree_eq_sum] at hle; omega
        · exact MvPolynomial.notMem_support_iff.mp hmem
      · rfl
  have hhom_sum (r : ℕ) :
      homogeneousComponent r p =
        ∑ s ∈ p.support with s.degree = r, monomial s (p.coeff s) := by
    classical
    ext u
    rw [coeff_homogeneousComponent, coeff_sum]
    simp only [coeff_monomial]
    split_ifs with hr
    · by_cases hu : u ∈ p.support
      · rw [sum_eq_single u]
        · simp
        · intro b _ hbu; exact ite_eq_right hbu
        · intro hnot; exact False.elim (hnot (mem_filter.mpr ⟨hu, hr⟩))
      · rw [notMem_support_iff.mp hu]
        exact (sum_eq_zero fun b hb => ite_eq_right fun (hbu : b = u) =>
          hu (hbu ▸ (mem_filter.mp hb).1)).symm
    · exact (sum_eq_zero fun b hb => ite_eq_right fun (hbu : b = u) =>
        hr (hbu ▸ (mem_filter.mp hb).2)).symm
  have hQeval (c : F) : Q.eval (MvPolynomial.C c) =
      aeval (fun i : Fin n => MvPolynomial.C c * X i) p := by
    have hmon (s : Fin n →₀ ℕ) :
        aeval (fun i : Fin n => MvPolynomial.C c * X i) (monomial s (p.coeff s)) =
          MvPolynomial.C c ^ s.degree * monomial s (p.coeff s) := by
      rw [aeval_monomial, algebraMap_eq, monomial_eq, Finsupp.prod, Finsupp.prod]
      have hprod : (∏ x ∈ s.support, ((MvPolynomial.C c : MvPolynomial (Fin n) F) * X x) ^ s x) =
          (∏ x ∈ s.support, (MvPolynomial.C c : MvPolynomial (Fin n) F) ^ s x) *
            ∏ x ∈ s.support, (X x : MvPolynomial (Fin n) F) ^ s x := by
        rw [← prod_mul_distrib]; exact prod_congr rfl fun x _ => mul_pow _ _ _
      rw [hprod, prod_pow_eq_pow_sum, ← Finsupp.degree_apply]; ring
    have hscale : aeval (fun i : Fin n => MvPolynomial.C c * X i) p =
        ∑ r ∈ range (D + 1), MvPolynomial.C c ^ r * homogeneousComponent r p := by
      calc aeval (fun i : Fin n => MvPolynomial.C c * X i) p
          = ∑ s ∈ p.support, MvPolynomial.C c ^ s.degree * monomial s (p.coeff s) := by
              conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
              exact sum_congr rfl fun s _ => hmon s
        _ = ∑ r ∈ range (D + 1), MvPolynomial.C c ^ r * homogeneousComponent r p := by
              rw [← sum_fiberwise_of_maps_to (g := Finsupp.degree)
                (fun s hs => by
                  have hle := (MvPolynomial.le_totalDegree hs).trans hp
                  rw [← degree_eq_sum] at hle
                  exact mem_range_succ_iff.mpr hle)]
              refine sum_congr rfl fun r _ => ?_
              rw [hhom_sum r, mul_sum]
              exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]
    rw [hscale, Polynomial.eval_finsetSum]
    exact sum_congr rfl fun r _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have htr_sum : truncateTotalDegree d p = ∑ r ∈ range (d + 1), homogeneousComponent r p := by
    ext u; rw [coeff_truncateTotalDegree, coeff_sum]
    simp only [coeff_homogeneousComponent]
    split_ifs with hu
    · rw [Finset.sum_eq_single u.degree]
      · simp
      · intro r _ hru; exact ite_eq_right hru.symm
      · intro hnot; exact False.elim (hnot (mem_range_succ_iff.mpr hu))
    · exact (sum_eq_zero fun r hr => ite_eq_right (by have := mem_range_succ_iff.mp hr; omega)).symm
  rw [htr_sum]
  have hstep (r : ℕ) : homogeneousComponent r p =
      ∑ k : Fin (D + 1), MvPolynomial.C ((Lagrange.basis univ nodes k).coeff r) *
        aeval (fun i : Fin n => MvPolynomial.C (nodes k) * X i) p := by
    rw [← hQcoeff r, Lagrange.coeff_eq_sum_coeff_basis_smul_eval nodes.injective.injOn hQdeg r]
    exact sum_congr rfl fun k _ => by rw [algebraMap_eq, hQeval, smul_eq_C_mul]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun k _ => by rw [map_sum, Finset.sum_mul]

private theorem border_approx_hensel_root {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] {n s d e : ℕ} (he1 : 1 ≤ e)
    {P_f P_h P_q : MvPolynomial (Fin (n + 1)) F}
    (hfac : P_f = P_h ^ e * P_q)
    (hsep : (specZeroPoly P_h).Separable)
    (hcop : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q))
    (hPf_cw : ComputedWithin P_f (26 * s + 3))
    (hdPf_cw : ComputedWithin (MvPolynomial.pderiv (Fin.last n) P_f) (26 * s + 3))
    {α : E} (hroot : ((specZeroPoly P_h).map (algebraMap F E)).eval α = 0) :
    ∃ Q_E : MvPolynomial (Fin n) E⸨X⸩,
      Approximates Q_E (MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h α)) ∧
      ComputedWithin Q_E ((s + d + 6) ^ 11) := by
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨Q_ps, hψ0, hQ0, hfac_ps⟩ := mvPoly_taylor_factor_pow hfac hsep hcop hroot
  set ψ : MvPowerSeries (Fin n) E := mvHenselRoot P_h α - MvPowerSeries.C α
  set P_sh : MvPolynomial (Fin (n + 1)) E :=
    aeval (Fin.lastCases (X (Fin.last n) + C α) fun k => X k.castSucc)
      (MvPolynomial.map (algebraMap F E) P_f)
  have hfac_sh : (P_sh : MvPowerSeries (Fin (n + 1)) E) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc ψ) ^ e * Q_ps := by
    simpa [P_sh, ψ] using hfac_ps.2
  obtain ⟨D_poly, N_poly, hD_poly, hN_poly, hH_extract⟩ :=
    blowup_furstenberg_extract he1 hψ0 hfac_ps.1 hfac_sh
  set γ : E := MvPowerSeries.constantCoeff Q_ps
  set R_poly : MvPolynomial (Fin (n + 2)) E := 1 - MvPolynomial.C γ⁻¹ * D_poly
  have heval_aff (α_i β_j : E) (P : MvPolynomial (Fin (n + 1)) F)
      (hP : ComputedWithin P (26 * s + 3)) :
      ComputedWithin
        (evalLaurentLastTwo α_i β_j
          (blowPoly (aeval (Fin.lastCases (X (Fin.last n) + C α) fun k => X k.castSucc)
            (MvPolynomial.map (algebraMap F E) P)))) (130 * s + 15) := by
    rw [evalLaurentLastTwo_blow_eq_affine]
    have hmap : ComputedWithin
        (MvPolynomial.map ((HahnSeries.C : E →+* E⸨X⸩).comp (algebraMap F E)) P)
        (26 * s + 3) := hP.map _
    refine (ComputedWithin.of_isAffineProjection hmap ⟨_, fun k => ?_, rfl⟩).mono (by omega)
    refine Fin.lastCases ?_ (fun i => ?_) k
    · exact Or.inl ⟨HahnSeries.single 1 β_j + HahnSeries.C α, Fin.lastCases_last⟩
    · exact Or.inr ⟨i, HahnSeries.single 2 (α_i * β_j), 0, by simp⟩
  have hDN_cw (α_i β_j : E) (hβ : β_j ≠ 0) :
      ComputedWithin (evalLaurentLastTwo α_i β_j D_poly) (130 * s + 17) ∧
      ComputedWithin (evalLaurentLastTwo α_i β_j N_poly) (130 * s + 19) := by
    have hpow_single (z : E) (m : ℕ) :
        (HahnSeries.single (1 : ℤ) z) ^ m = HahnSeries.single (m : ℤ) (z ^ m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ, ih, HahnSeries.single_mul_single]
        exact congrArg (fun t => HahnSeries.single t _) (by push_cast; ring)
    have hy_eval (m : ℕ) : evalLaurentLastTwo α_i β_j
        (X (Fin.last (n + 1)) ^ m : MvPolynomial (Fin (n + 2)) E) =
        MvPolynomial.C (HahnSeries.single (m : ℤ) (β_j ^ m)) := by
      rw [map_pow, evalLaurentLastTwo_X_last, ← C_pow, hpow_single]
    have hinv_e : HahnSeries.single (-(e : ℤ)) ((β_j ^ e)⁻¹) *
        HahnSeries.single (e : ℤ) (β_j ^ e) = 1 := by
      rw [HahnSeries.single_mul_single, neg_add_cancel, inv_mul_cancel₀ (pow_ne_zero e hβ)]; rfl
    have hD_eq : evalLaurentLastTwo α_i β_j D_poly =
        MvPolynomial.C (HahnSeries.single (-(e : ℤ)) ((β_j ^ e)⁻¹)) *
          evalLaurentLastTwo α_i β_j (blowPoly P_sh) := by
      rw [hD_poly, map_mul, hy_eval e, ← mul_assoc, ← map_mul, hinv_e, map_one, one_mul]
    have hN_eq : evalLaurentLastTwo α_i β_j N_poly =
        MvPolynomial.C (HahnSeries.single (2 - (e : ℤ)) (β_j ^ 2 * (β_j ^ e)⁻¹)) *
          evalLaurentLastTwo α_i β_j
            (blowPoly (aeval (Fin.lastCases (X (Fin.last n) + C α) fun k => X k.castSucc)
              (MvPolynomial.map (algebraMap F E) (MvPolynomial.pderiv (Fin.last n) P_f)))) := by
      have h1 := congrArg (evalLaurentLastTwo α_i β_j) hN_poly
      rw [map_mul, map_mul, hy_eval 2, hy_eval e, pderiv_last_shift_last] at h1
      have h2 := congrArg (fun u =>
        MvPolynomial.C (HahnSeries.single (-(e : ℤ)) ((β_j ^ e)⁻¹)) * u) h1
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hinv_e, map_one, one_mul,
        HahnSeries.single_mul_single] at h2
      rw [← h2, show (2 - (e : ℤ)) = -(e : ℤ) + ((2 : ℕ) : ℤ) by push_cast; ring,
        mul_comm (β_j ^ 2)]
    refine ⟨?_, ?_⟩
    · rw [hD_eq]; exact ((computedWithin_C _).mul (heval_aff α_i β_j P_f hPf_cw)).mono (by omega)
    · rw [hN_eq]; exact ((computedWithin_C _).mul
        (heval_aff α_i β_j (MvPolynomial.pderiv (Fin.last n) P_f) hdPf_cw)).mono (by omega)
  let nodes₁ (r : ℕ) : Fin (r + 1) ↪ E :=
    ⟨fun i => (i.1 : E), fun i j h => Fin.ext (Nat.cast_injective h)⟩
  let nodes₂ (r : ℕ) : Fin (r + 1) ↪ E :=
    ⟨fun j => (j.1 + 1 : E), fun i j h => Fin.ext (Nat.cast_injective (add_right_cancel h))⟩
  let H_poly (r : ℕ) : MvPolynomial (Fin (n + 2)) E :=
    MvPolynomial.C ((e : E) * γ)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k
  let Q_r (r : ℕ) : MvPolynomial (Fin n) E⸨X⸩ :=
    ∑ ij : Fin (r + 1) × Fin (r + 1),
      MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
        (borderInterpWeight (nodes₁ r) ij.1 * borderInterpWeight (nodes₂ r) ij.2)) *
      evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) (H_poly r)
  let Q_E : MvPolynomial (Fin n) E⸨X⸩ :=
    MvPolynomial.C (HahnSeries.C α) + ∑ r ∈ Icc 1 d, Q_r r
  have hQ_E_approx : Approximates Q_E (MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h α)) := by
    have hsum_target : MvPolynomial.C α + ∑ r ∈ Icc 1 d, bivarLastCoeff r r (H_poly r) =
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h α) := by
      ext u
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, MvPolynomial.coeff_sum,
        MvPowerSeries.coeff_truncTotal_eq_ite]
      have hdeg0 : (0 : Fin n →₀ ℕ).degree = 0 := by simp [Finsupp.degree_apply]
      by_cases hu0 : u = 0
      · subst hu0
        have h0 : ∑ r ∈ Icc 1 d, (bivarLastCoeff r r (H_poly r)).coeff 0 = 0 :=
          sum_eq_zero fun r hr => by
            have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
            rw [hH_extract r hr1 0, hdeg0, ite_eq_right (by omega)]
        rw [ite_eq_left rfl, h0, add_zero, ite_eq_left (by rw [hdeg0]; omega)]
        have hψ0' : MvPowerSeries.coeff 0 ψ = 0 := hψ0
        rw [show ψ = mvHenselRoot P_h α - MvPowerSeries.C α from rfl, map_sub,
          MvPowerSeries.coeff_zero_C] at hψ0'
        exact (sub_eq_zero.mp hψ0').symm
      · rw [ite_eq_right (Ne.symm hu0), zero_add]
        have hdeg_pos : 1 ≤ u.degree := by
          by_contra h0; apply hu0; ext i
          have hle : u i ≤ u.degree := by
            rw [Finsupp.degree_apply]
            change u i ≤ ∑ j ∈ u.support, u j
            by_cases hi : i ∈ u.support
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
            · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
          simp; omega
        by_cases hud : u.degree ≤ d
        · rw [ite_eq_left (Nat.lt_succ_of_le hud), Finset.sum_eq_single u.degree]
          · rw [hH_extract u.degree hdeg_pos u, ite_eq_left rfl,
              show ψ = mvHenselRoot P_h α - MvPowerSeries.C α from rfl, map_sub,
              MvPowerSeries.coeff_C, ite_eq_right hu0, sub_zero]
          · intro r hr hru
            rw [hH_extract r (mem_Icc.mp hr).1 u, ite_eq_right (Ne.symm hru)]
          · intro hnot; exact False.elim (hnot (mem_Icc.mpr ⟨hdeg_pos, hud⟩))
        · rw [ite_eq_right (by omega)]
          exact sum_eq_zero fun r hr => by
            have hrd : r ≤ d := (mem_Icc.mp hr).2
            rw [hH_extract r (mem_Icc.mp hr).1 u, ite_eq_right (by omega)]
    rw [← hsum_target]
    exact approximates_add (approximates_C_scalar α)
      (approximates_sum (Icc 1 d) fun r _ =>
        approximates_bivarBorderInterp (nodes₁ r) (nodes₂ r) (H_poly r))
  have hQ_E_cw : ComputedWithin Q_E ((s + d + 6) ^ 11) := by
    set R := s + d + 6
    have ⟨hR6, hR1⟩ : 6 ≤ R ∧ 1 ≤ R := by omega
    have hQr_cw : ∀ r ∈ Icc 1 d, ComputedWithin (Q_r r) (R ^ 9) := by
      intro r hr
      have hrd : r ≤ d := (mem_Icc.mp hr).2
      have hterm (ij : Fin (r + 1) × Fin (r + 1)) :
          ComputedWithin
            (MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
                (borderInterpWeight (nodes₁ r) ij.1 * borderInterpWeight (nodes₂ r) ij.2)) *
              evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) (H_poly r))
            (800 * R ^ 3) := by
        have hβ : nodes₂ r ij.2 ≠ 0 := by
          change ((ij.2.1 : E) + 1) ≠ 0
          rw [← Nat.cast_succ]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        obtain ⟨hD, hN⟩ := hDN_cw (nodes₁ r ij.1) (nodes₂ r ij.2) hβ
        have hR_ev : ComputedWithin (evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) R_poly)
            (130 * s + 22) := by
          have hR_eq : evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) R_poly =
              MvPolynomial.C 1 +
                MvPolynomial.C (HahnSeries.C (-γ⁻¹)) *
                  evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) D_poly := by
            dsimp only [R_poly]
            rw [map_sub, map_one, map_mul, evalLaurentLastTwo_C, map_one, sub_eq_add_neg, map_neg,
              map_neg, neg_mul]
          rw [hR_eq]
          exact ((computedWithin_C _).add ((computedWithin_C _).mul hD)).mono (by omega)
        have hpow_ev (k : ℕ) (hk : k ∈ range (2 * r + 1)) :
            ComputedWithin (evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) R_poly ^ k)
              (2 * R * (130 * R + 1) + 1) := by
          have hkr : k ≤ 2 * R := by have := mem_range.mp hk; omega
          have hprod := ComputedWithin.prod (range k) (f := fun _ =>
            evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) R_poly)
            (fun _ _ => hR_ev.mono (by omega : 130 * s + 22 ≤ 130 * R))
          simp only [prod_const, card_range] at hprod
          exact hprod.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hkr) 1)
        have hsum_ev : ComputedWithin
            (∑ k ∈ range (2 * r + 1),
              evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) R_poly ^ k)
            ((2 * R) * (2 * R * (130 * R + 1) + 2) + 1) := by
          have h1 := ComputedWithin.sum (range (2 * r + 1)) hpow_ev
          rw [card_range] at h1
          exact h1.mono (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (by omega : 2 * r + 1 ≤ 2 * R)) 1)
        have hH_eq : evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) (H_poly r) =
            MvPolynomial.C (HahnSeries.C ((e : E) * γ)⁻¹) *
              evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) N_poly *
              ∑ k ∈ range (2 * r + 1),
                evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) R_poly ^ k := by
          dsimp only [H_poly]
          rw [map_mul, map_mul, map_sum]
          simp_rw [map_pow]
          congr 2
          rw [evalLaurentLastTwo_C]
        rw [hH_eq]
        refine ((computedWithin_C _).mul
          (((computedWithin_C _).mul hN).mul hsum_ev)).mono ?_
        exact border_hterm_arith (by omega) hR6
      refine (ComputedWithin.sum (univ : Finset (Fin (r + 1) × Fin (r + 1)))
        (fun ij _ => hterm ij)).mono ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      have hr1_R : r + 1 ≤ R := by omega
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul hr1_R hr1_R)
        (show 800 * R ^ 3 + 1 ≤ 801 * R ^ 3 by have := Nat.one_le_pow 3 R hR1; omega)
      have h802 : 802 * R ^ 5 ≤ R ^ 9 := by
        have h1 : 802 ≤ R ^ 4 := le_trans (by norm_num : 802 ≤ 6 ^ 4) (Nat.pow_le_pow_left hR6 4)
        exact (Nat.mul_le_mul_right _ h1).trans_eq (by rw [← pow_add])
      have h1_5 : 1 ≤ R ^ 5 := Nat.one_le_pow 5 R hR1
      have hR2 : (R * R) * (801 * R ^ 3) = 801 * R ^ 5 := by
        rw [← sq, mul_left_comm, ← pow_add]
      omega
    refine ((computedWithin_C _).add (ComputedWithin.sum (Icc 1 d) hQr_cw)).mono ?_
    have hcard : #(Icc 1 d) ≤ R := by simp; omega
    have hmul := Nat.mul_le_mul hcard (show R ^ 9 + 1 ≤ 2 * R ^ 9 by
      have := Nat.one_le_pow 9 R hR1; omega)
    have h3 : 3 * R ^ 10 ≤ R ^ 11 :=
      (Nat.mul_le_mul_right _ (by omega : 3 ≤ R)).trans_eq (by rw [← pow_succ'])
    have h1_10 : 3 ≤ R ^ 10 := le_trans (by omega : 3 ≤ 6)
      (hR6.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 10)))
    have hR2 : R * (2 * R ^ 9) = 2 * R ^ 10 := by
      rw [mul_left_comm, ← pow_succ']
    omega
  exact ⟨Q_E, hQ_E_approx, hQ_E_cw⟩

private theorem border_approx_irred_factor_of_mu {F : Type u} [Field F] [CharZero F]
    {n s d e : ℕ} (he1 : 1 ≤ e)
    {P_f P_h P_q : MvPolynomial (Fin (n + 1)) F}
    (hfac : P_f = P_h ^ e * P_q)
    (hsep : (specZeroPoly P_h).Separable)
    (hcop : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q))
    (hPf_cw : ComputedWithin P_f (26 * s + 3))
    (hdPf_cw : ComputedWithin (MvPolynomial.pderiv (Fin.last n) P_f) (26 * s + 3))
    {μ : Polynomial F} (hμ_mon : μ.Monic) (hμ_irr : Irreducible μ)
    (hμ_dvd : μ ∣ specZeroPoly P_h) (hμ_deg : μ.natDegree ≤ d) (hn_s : n ≤ s) :
    let d_u := μ.natDegree
    ∃ (Q_u : MvPolynomial (Fin n) F⸨X⸩) (Φ_u : MvPolynomial (Fin n) F),
      Approximates Q_u Φ_u ∧
      ComputedWithin Q_u ((s + d + 6) ^ 47) ∧
      Φ_u.totalDegree ≤ d_u * d ∧
      ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra F L] (β : Fin d_u → L),
        μ.map (algebraMap F L) =
          ∏ i : Fin d_u, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) →
        MvPolynomial.map (algebraMap F L) Φ_u =
          ∏ i : Fin d_u, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β i)) := by
  classical
  have _ : Fact (Irreducible μ) := ⟨hμ_irr⟩
  let E := AdjoinRoot μ
  let pb : PowerBasis F E := AdjoinRoot.powerBasis' hμ_mon
  have hdim : pb.dim = μ.natDegree := AdjoinRoot.powerBasis'_dim hμ_mon
  let d_u := μ.natDegree
  let α : E := AdjoinRoot.root μ
  have hroot_μ : (μ.map (algebraMap F E)).eval α = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hroot_h : ((specZeroPoly P_h).map (algebraMap F E)).eval α = 0 := by
    obtain ⟨v, hv⟩ := hμ_dvd
    rw [hv, Polynomial.map_mul, Polynomial.eval_mul, hroot_μ, zero_mul]
  obtain ⟨Q_E, hQ_E_approx, hQ_E_cw⟩ :=
    border_approx_hensel_root (E := E) he1 hfac hsep hcop hPf_cw hdPf_cw hroot_h
  set P_E : MvPolynomial (Fin n) E := MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h α)
  let B : Module.Basis (Fin d_u) F E := pb.basis.reindex (finCongr hdim)
  have hB_eq (j : Fin d_u) : B j = α ^ (j : ℕ) := by
    simp [B, pb, AdjoinRoot.powerBasis'_gen]; rfl
  let coordE (j : Fin d_u) : E →ₗ[F] F := B.coord j
  let g_Q (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F⸨X⸩ :=
    if hs : s_idx.1 < d_u then
      mapMvLinear (mapLaurentLinear (coordE ⟨s_idx.1, hs⟩)) Q_E
    else 0
  let g_P (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F :=
    if hs : s_idx.1 < d_u then mapMvLinear (coordE ⟨s_idx.1, hs⟩) P_E else 0
  let a_Q (r_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F⸨X⸩ :=
    MvPolynomial.C (HahnSeries.C (μ.coeff r_idx.1))
  let a_P (r_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F := MvPolynomial.C (μ.coeff r_idx.1)
  let h_Q (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F⸨X⸩ :=
    MvPolynomial.C (HahnSeries.C (if s_idx.1 = 0 then (1 : F) else 0))
  let h_P (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F :=
    MvPolynomial.C (if s_idx.1 = 0 then (1 : F) else 0)
  have hchar_aw : CharZeroOrGt F (d_u ^ 2 * (d_u + 1) + d_u * d_u + d_u + d_u + 1) :=
    CharZeroOrGt.of_charZero F _
  let F_aw : SPFormula F ((d_u + 1) + (d_u + 1) + (d_u + 1)) :=
    awUniversalFormula d_u d_u hchar_aw d_u
  let Q_u : MvPolynomial (Fin n) F⸨X⸩ :=
    aeval (awInputs a_Q g_Q h_Q)
      (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) F_aw.polynomial)
  let Φ_u : MvPolynomial (Fin n) F := aeval (awInputs a_P g_P h_P) F_aw.polynomial
  have hQ_u_approx : Approximates Q_u Φ_u := by
    refine approximates_aeval_map_C (fun k => ?_) F_aw.polynomial
    refine Fin.addCases (fun k₁ => ?_) (fun s_idx => ?_) k
    · refine Fin.addCases (fun r_idx => ?_) (fun s_idx => ?_) k₁
      · rw [awInputs_left_left, awInputs_left_left]; exact approximates_C_scalar _
      · rw [awInputs_left_right, awInputs_left_right]; dsimp only [g_Q, g_P]
        split_ifs with hs
        · exact approximates_mapMvLinear _ hQ_E_approx
        · simpa using approximates_C_scalar (σ := Fin n) (0 : F)
    · rw [awInputs_right, awInputs_right]; exact approximates_C_scalar _
  have hQ_u_cw : ComputedWithin Q_u ((s + d + 6) ^ 47) := by
    set R := s + d + 6
    have ⟨hR6, hR1, hdu_R⟩ : 6 ≤ R ∧ 1 ≤ R ∧ d_u ≤ R := by omega
    have hS_in : ∀ k, ComputedWithin (awInputs a_Q g_Q h_Q k) (R ^ 16) := by
      intro k
      refine Fin.addCases (fun k₁ => ?_) (fun s_idx => ?_) k
      · refine Fin.addCases (fun r_idx => ?_) (fun s_idx => ?_) k₁
        · rw [awInputs_left_left]; exact (computedWithin_C _).mono (Nat.one_le_pow 16 R hR1)
        · rw [awInputs_left_right]; dsimp only [g_Q]
          split_ifs with hs
          · refine (computedWithin_coord_descent B hQ_E_cw ⟨s_idx.1, hs⟩).mono ?_
            have h4 : d_u * (4 * d_u ^ 2 + 2) ≤ 6 * R ^ 3 := by
              have h1 : d_u ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left hdu_R 2
              have h2 : 4 * d_u ^ 2 + 2 ≤ 6 * R ^ 2 := by
                have := Nat.one_le_pow 2 R hR1; omega
              exact (Nat.mul_le_mul hdu_R h2).trans_eq (by rw [mul_left_comm, ← pow_succ'])
            have hmul : R ^ 11 * (d_u * (4 * d_u ^ 2 + 2)) ≤ 6 * R ^ 14 :=
              (Nat.mul_le_mul_left _ h4).trans_eq (by rw [mul_left_comm, ← pow_add])
            have hn_14 : n ≤ R ^ 14 :=
              (show n ≤ R by omega).trans
                (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 14))
            have h7 : 7 * R ^ 14 ≤ R ^ 16 :=
              (Nat.mul_le_mul_right _ (le_trans (by norm_num : 7 ≤ 6 ^ 2)
                (Nat.pow_le_pow_left hR6 2))).trans_eq (by rw [← pow_add])
            omega
          · simpa using (computedWithin_C (0 : F⸨X⸩)).mono (Nat.one_le_pow 16 R hR1)
      · rw [awInputs_right]; exact (computedWithin_C _).mono (Nat.one_le_pow 16 R hR1)
    refine (computedWithin_aeval_spFormula (HahnSeries.C : F →+* F⸨X⸩) F_aw _ hS_in).mono ?_
    have hnc_Faw : 5 * F_aw.nodeCount ≤ 20 * (2 * R) ^ 18 := by
      have h1 := Nat.mul_le_mul_left 5 (nodeCount_awUniversalFormula_le d_u d_u hchar_aw d_u)
      have hcost : awUniversalCost d_u d_u ≤ 4 * (2 * R) ^ 18 :=
        awUniversalCost_le_mul_pow (by omega)
      exact h1.trans ((Nat.mul_le_mul_left 5 hcost).trans_eq (by rw [← mul_assoc]; rfl))
    have h20 : 20 * 2 ^ 18 * 2 ≤ R ^ 13 :=
      (by norm_num : 20 * 2 ^ 18 * 2 ≤ 6 ^ 13).trans (Nat.pow_le_pow_left hR6 13)
    have h1_16 : R ^ 16 + 1 ≤ 2 * R ^ 16 := by have := Nat.one_le_pow 16 R hR1; omega
    have hpow_eq : (20 * (2 * R) ^ 18) * (2 * R ^ 16) = (20 * 2 ^ 18 * 2) * R ^ 34 := by
      rw [mul_pow]
      calc 20 * (2 ^ 18 * R ^ 18) * (2 * R ^ 16)
          = (20 * 2 ^ 18 * 2) * (R ^ 18 * R ^ 16) := by
              simp only [mul_assoc, mul_left_comm (R ^ 18)]
        _ = (20 * 2 ^ 18 * 2) * R ^ 34 := by rw [← pow_add]
    calc 5 * F_aw.nodeCount * (R ^ 16 + 1) - 3
        ≤ 5 * F_aw.nodeCount * (R ^ 16 + 1) := Nat.sub_le _ _
      _ ≤ (20 * (2 * R) ^ 18) * (2 * R ^ 16) := Nat.mul_le_mul hnc_Faw h1_16
      _ = (20 * 2 ^ 18 * 2) * R ^ 34 := hpow_eq
      _ ≤ R ^ 13 * R ^ 34 := Nat.mul_le_mul_right _ h20
      _ = R ^ 47 := by rw [← pow_add]
  have hspec : ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra F L] (β : Fin d_u → L),
      μ.map (algebraMap F L) = ∏ i : Fin d_u, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) →
      MvPolynomial.map (algebraMap F L) Φ_u =
        ∏ i : Fin d_u, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β i)) := by
    intro L _ _ _ β hμ_split
    let ι : F →+* L := algebraMap F L
    let φ : MvPolynomial (Fin ((d_u + 1) + (d_u + 1) + (d_u + 1))) F →ₐ[F]
        MvPolynomial (Fin n) L :=
      (MvPolynomial.mapAlgHom (Algebra.ofId F L)).comp (aeval (awInputs a_P g_P h_P))
    have hφ_eq : MvPolynomial.map ι Φ_u = φ F_aw.polynomial := rfl
    rw [hφ_eq, show F_aw = awUniversalFormula d_u d_u hchar_aw d_u from rfl,
      polynomial_awUniversalFormula]
    have hfact : (d_u.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d_u)
    have hα_root (i : Fin d_u) : Polynomial.aeval (β i) μ = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hμ_split, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (mem_univ i) (by simp)
    have ha_cond : ∀ r ≤ d_u,
        φ (if hr : r < d_u + 1 then
            X ((Fin.castAdd (d_u + 1) ⟨r, hr⟩).castAdd (d_u + 1)) else 0) =
          (Polynomial.C (φ (if h : d_u < d_u + 1 then
            X ((Fin.castAdd (d_u + 1) ⟨d_u, h⟩).castAdd (d_u + 1)) else 0)) *
            ∏ i : Fin d_u, (Polynomial.X - Polynomial.C (MvPolynomial.C (β i)))).coeff r := by
      intro r hr
      have hr' : r < d_u + 1 := Nat.lt_succ_of_le hr
      have hdu' : d_u < d_u + 1 := Nat.lt_succ_self d_u
      rw [dite_eq_left hr', dite_eq_left hdu']
      have hval (j : Fin (d_u + 1)) :
          φ (X ((Fin.castAdd (d_u + 1) j).castAdd (d_u + 1))) =
            MvPolynomial.C (ι (μ.coeff j.1)) := by
        simp [φ, a_P, ι]
      rw [hval ⟨r, hr'⟩, hval ⟨d_u, hdu'⟩, hμ_mon.coeff_natDegree, map_one, map_one, map_one,
        one_mul]
      have hC_prod : (∏ i : Fin d_u, (Polynomial.X - Polynomial.C (MvPolynomial.C (β i)) :
          Polynomial (MvPolynomial (Fin n) L))) =
          Polynomial.map MvPolynomial.C (μ.map ι) := by
        rw [hμ_split, Polynomial.map_prod]
        exact prod_congr rfl fun i _ => by simp
      rw [hC_prod, Polynomial.coeff_map, Polynomial.coeff_map]
    have hu_cond (i : Fin d_u) :
        (∑ s_idx ∈ range (d_u + 1),
          φ (if hs : s_idx < d_u + 1 then
            X (Fin.natAdd ((d_u + 1) + (d_u + 1)) ⟨s_idx, hs⟩) else 0) *
            MvPolynomial.C (β i) ^ s_idx) * 1 = 1 := by
      rw [mul_one, Finset.sum_eq_single 0]
      · rw [dite_eq_left (Nat.succ_pos d_u)]
        simp only [φ, AlgHom.comp_apply, aeval_X, awInputs_right, h_P, ↓reduceIte, map_one,
          pow_zero, mul_one]
      · intro s_idx hs_mem hs0
        have hs' : s_idx < d_u + 1 := mem_range.mp hs_mem
        have hphi_h : φ (X (Fin.natAdd ((d_u + 1) + (d_u + 1)) ⟨s_idx, hs'⟩)) =
            MvPolynomial.map ι (h_P ⟨s_idx, hs'⟩) := by
          simp only [φ, AlgHom.comp_apply, aeval_X, awInputs_right,
            MvPolynomial.mapAlgHom_apply, ι]
          rfl
        rw [dite_eq_left hs', hphi_h]
        simp [h_P, hs0]
      · intro h0; exact False.elim (h0 (mem_range.mpr (Nat.succ_pos _)))
    have haw := (coeff_awPhiPoly_map F φ hfact
      (g := fun s_idx => if hs : s_idx < d_u + 1 then
        X ((Fin.natAdd (d_u + 1) ⟨s_idx, hs⟩).castAdd (d_u + 1)) else 0)
      (fun i => MvPolynomial.C (β i)) (fun _ => 1) ha_cond hu_cond).2 d_u
    have hden1 :
        φ (if h : d_u < d_u + 1 then
            X ((Fin.castAdd (d_u + 1) ⟨d_u, h⟩).castAdd (d_u + 1)) else 0) ^ (d_u * d_u) *
          ∏ i : Fin d_u, ∑ s_idx ∈ range (d_u + 1),
            φ (if hs : s_idx < d_u + 1 then
              X (Fin.natAdd ((d_u + 1) + (d_u + 1)) ⟨s_idx, hs⟩) else 0) *
              MvPolynomial.C (β i) ^ s_idx = 1 := by
      have hlead : φ (if h : d_u < d_u + 1 then
          X ((Fin.castAdd (d_u + 1) ⟨d_u, h⟩).castAdd (d_u + 1)) else 0) = 1 := by
        rw [dite_eq_left (Nat.lt_succ_self d_u)]
        simp only [φ, AlgHom.comp_apply, aeval_X, awInputs_left_left,
          MvPolynomial.mapAlgHom_apply, a_P]
        rw [show μ.coeff d_u = 1 from hμ_mon.coeff_natDegree, map_one, map_one]
      rw [hlead, one_pow, one_mul]
      exact prod_eq_one fun i _ => by simpa using hu_cond i
    have hval_i (i : Fin d_u) :
        (∑ s_idx ∈ range (d_u + 1),
          φ (if hs : s_idx < d_u + 1 then
            X ((Fin.natAdd (d_u + 1) ⟨s_idx, hs⟩).castAdd (d_u + 1)) else 0) *
            MvPolynomial.C (β i) ^ s_idx) * 1 =
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β i)) := by
      rw [mul_one]
      let lift_i : E →ₐ[F] L := AdjoinRoot.liftAlgHom μ (Algebra.ofId F L) (β i)
        (by simpa [Polynomial.aeval_def] using hα_root i)
      have hlift_α : lift_i α = β i :=
        AdjoinRoot.liftAlgHom_root (p := μ) (Algebra.ofId F L) (β i) _
      have hlift_hensel : (mvHenselRoot P_h α).map lift_i.toRingHom = mvHenselRoot P_h (β i) := by
        have hroot_β : ((specZeroPoly P_h).map ι).eval (β i) = 0 := by
          obtain ⟨v, hv⟩ := hμ_dvd
          rw [hv, Polynomial.map_mul, Polynomial.eval_mul, hμ_split, Polynomial.eval_prod,
            Finset.prod_eq_zero (mem_univ i) (by simp), zero_mul]
        have hderiv_β : ((specZeroPoly P_h).map ι).derivative.eval (β i) ≠ 0 := by
          have hsepL : ((specZeroPoly P_h).map ι).Separable := hsep.map
          intro hd0
          obtain ⟨u, v, huv⟩ := hsepL
          have h1 := congrArg (Polynomial.eval (β i)) huv
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
            hroot_β, hd0, mul_zero, add_zero] at h1
          exact zero_ne_one h1
        have hderiv_α : ((specZeroPoly P_h).map (algebraMap F E)).derivative.eval α ≠ 0 := by
          intro hd0
          have h1 := congrArg lift_i hd0
          rw [map_zero] at h1
          have hev : lift_i (((specZeroPoly P_h).map (algebraMap F E)).derivative.eval α) =
              ((specZeroPoly P_h).map ι).derivative.eval (β i) := by
            rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.derivative_map,
              Polynomial.eval_map]
            change lift_i.toRingHom _ = _
            rw [Polynomial.hom_eval₂]
            simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_algebraMap, hlift_α,
              ι]
          exact hderiv_β (hev.symm.trans h1)
        obtain ⟨hα0, hα_root'⟩ := mvHenselRoot_spec P_h hroot_h hderiv_α
        refine mvHenselRoot_unique P_h hroot_β hderiv_β ?_ ?_
        · rw [MvPowerSeries.constantCoeff_map, hα0]; exact hlift_α
        · have hmap_ev : (mvPolyToPowerSeriesPoly (L := L) P_h).eval
              ((mvHenselRoot P_h α).map lift_i.toRingHom) =
              ((mvPolyToPowerSeriesPoly (L := E) P_h).eval (mvHenselRoot P_h α)).map
                lift_i.toRingHom := by
            rw [eval_mvPolyToPowerSeriesPoly_eq_aeval, eval_mvPolyToPowerSeriesPoly_eq_aeval]
            have hhom : (MvPowerSeries.map lift_i.toRingHom).comp
                ((aeval (Fin.lastCases (mvHenselRoot P_h α) MvPowerSeries.X) :
                  MvPolynomial (Fin (n + 1)) E →ₐ[E] _).toRingHom.comp
                    (MvPolynomial.map (algebraMap F E))) =
                (aeval (Fin.lastCases ((mvHenselRoot P_h α).map lift_i.toRingHom) MvPowerSeries.X) :
                  MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp (MvPolynomial.map ι) := by
              apply MvPolynomial.ringHom_ext
              · intro c; simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C, ι]
              · intro k; refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [MvPowerSeries.map_X]
            exact (RingHom.congr_fun hhom P_h).symm
          rw [hmap_ev, hα_root', map_zero]
      rw [← hlift_hensel, ← map_truncTotal]
      ext u
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_map]
      have hterm_u (s_idx : ℕ) (hs_mem : s_idx ∈ range (d_u + 1)) :
          ((φ (if hs : s_idx < d_u + 1 then
              X ((Fin.natAdd (d_u + 1) ⟨s_idx, hs⟩).castAdd (d_u + 1)) else 0) *
            MvPolynomial.C (β i) ^ s_idx)).coeff u =
          if hs : s_idx < d_u then
            ι (coordE ⟨s_idx, hs⟩ (P_E.coeff u)) * β i ^ s_idx
          else 0 := by
        have hs' : s_idx < d_u + 1 := mem_range.mp hs_mem
        rw [dite_eq_left hs']
        have hφg : φ (X ((Fin.natAdd (d_u + 1) ⟨s_idx, hs'⟩).castAdd (d_u + 1))) =
            MvPolynomial.map ι (g_P ⟨s_idx, hs'⟩) := by
          simp only [φ, AlgHom.comp_apply, aeval_X, awInputs_left_right,
            MvPolynomial.mapAlgHom_apply, ι]
          rfl
        rw [hφg, ← C_pow, mul_comm, coeff_C_mul, MvPolynomial.coeff_map, mul_comm]
        dsimp only [g_P]
        split_ifs with hs
        · rw [coeff_mapMvLinear]
        · simp
      rw [Finset.sum_congr rfl hterm_u,
        show (∑ s_idx ∈ range (d_u + 1),
          if hs : s_idx < d_u then ι (coordE ⟨s_idx, hs⟩ (P_E.coeff u)) * β i ^ s_idx else 0) =
          ∑ j : Fin d_u, ι (coordE j (P_E.coeff u)) * β i ^ (j : ℕ) by
        rw [Finset.sum_range_succ, dite_eq_right (lt_irrefl d_u), add_zero,
          ← Fin.sum_univ_eq_sum_range]
        exact sum_congr rfl fun j _ => by rw [dite_eq_left j.isLt]]
      change _ = lift_i (P_E.coeff u)
      conv_rhs => rw [← B.sum_repr (P_E.coeff u), map_sum]
      exact sum_congr rfl fun j _ => by
        rw [map_smul, Algebra.smul_def, hB_eq j, map_pow, hlift_α]; rfl
    rw [haw, hden1, one_mul, Finset.esymm_map_val]
    have hcard : powersetCard d_u (univ : Finset (Fin d_u)) = {univ} := by
      convert powersetCard_self (univ : Finset (Fin d_u)); simp
    rw [hcard, sum_singleton]
    exact prod_congr rfl fun i _ => hval_i i
  have hΦ_deg : Φ_u.totalDegree ≤ d_u * d := by
    let L := AlgebraicClosure F
    have hsplit : Polynomial.Splits (μ.map (algebraMap F L)) := IsAlgClosed.splits _
    have hcard : (μ.map (algebraMap F L)).roots.card = d_u := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit,
        Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective]
    let rootsList := (μ.map (algebraMap F L)).roots.toList
    have hlen : rootsList.length = d_u := by rw [Multiset.length_toList, hcard]
    let β : Fin d_u → L := fun i => rootsList.get (Fin.cast hlen.symm i)
    have hμ_prod : μ.map (algebraMap F L) =
        ∏ i : Fin d_u, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) := by
      rw [Polynomial.Splits.eq_prod_roots_of_monic hsplit (hμ_mon.map _),
        show (μ.map (algebraMap F L)).roots = ↑rootsList from (Multiset.coe_toList _).symm,
        Multiset.map_coe, Multiset.prod_coe, list_map_prod_eq_fin_prod]
      exact Finset.prod_equiv (finCongr hlen) (fun _ => by simp) fun i _ => rfl
    refine (totalDegree_le_map_of_injective (algebraMap F L).injective Φ_u).trans ?_
    rw [hspec L β hμ_prod]
    exact (MvPolynomial.totalDegree_finsetProd _ _).trans
      ((sum_le_sum fun i _ => totalDegree_truncTotal_le d _).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]))
  exact ⟨Q_u, Φ_u, hQ_u_approx, hQ_u_cw, hΦ_deg, hspec⟩

/-- **Border complexity closure under polynomial factorization in characteristic zero**
(Bürgisser 2004; Bhattacharjee--Kumar--Rai--Ramanathan--Saptharishi--Saraf 2025).
If `f ≠ 0` is computed within `s` arithmetic circuit nodes over a characteristic-zero field `F`
(with arbitrarily high degree) and `g ∣ f` has `g.totalDegree ≤ d`, then `g` is approximated within
`borderFactorCost s d = (s + d + 6) ^ 80` nodes in border complexity over `F`. -/
theorem approximatedWithin_of_dvd {F : Type u} [Field F] [CharZero F] {σ : Type*}
    {f g : MvPolynomial σ F} {s d : ℕ} (hf0 : f ≠ 0) (hd : g.totalDegree ≤ d) (hdvd : g ∣ f)
    (hf : ComputedWithin f s) :
    ApproximatedWithin g (borderFactorCost s d) := by
  classical
  have _ : Infinite F := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨n, x, c_fin, f_fin, g_fin, hs_fin, hcf_fin, -, hren_g, hf_fin0, hdvd_fin, hg_fin_deg⟩ :=
    exists_active_fin_factor hf0 hd hdvd hf
  have hn_s : n ≤ s := by omega
  have hg_fin0 : g_fin ≠ 0 := fun h0 => hf_fin0 (zero_dvd_iff.mp (h0 ▸ hdvd_fin))
  obtain ⟨c_g, k_irr, hs, _, hk_le, hg_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hg_fin0
  have hk_d : k_irr ≤ d := hk_le.trans hg_fin_deg
  set R := s + d + 6
  have ⟨hR6, hR1⟩ : 6 ≤ R ∧ 1 ≤ R := by omega
  have hirr_approx : ∀ j : Fin k_irr, ApproximatedWithin (hs j) (R ^ 76) := by
    intro j
    obtain ⟨hh_irr, hm1, hh_dvd_g⟩ := hhs j
    set h := hs j; set m := h.totalDegree
    have hmd : m ≤ d := by
      obtain ⟨v, hv⟩ := hh_dvd_g
      have htot := hv ▸ hg_fin_deg
      rw [MvPolynomial.totalDegree_mul_of_isDomain hh_irr.ne_zero
        (right_ne_zero_of_mul (hv ▸ hg_fin0))] at htot; omega
    obtain ⟨e, q, he1, -, hq0, hndvd, hf_fac⟩ :=
      exists_pow_mul_not_dvd_of_irreducible hh_irr hf_fin0 (hh_dvd_g.trans hdvd_fin)
    have hpderiv : ∃ i₀ : Fin n, MvPolynomial.pderiv i₀ h ≠ 0 :=
      exists_pderiv_ne_zero_of_natCast_ne_zero hm1 fun k hk1 _ => Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨a, b, c_m, _, hc_m, hPh_mon, _, _, hspec_mon, hspec_deg, hspec_sep, _, hcop⟩ :=
      exists_valid_preproc_infinite hh_irr hq0 hndvd hpderiv
    change (specZeroPoly (MvPolynomial.C c_m⁻¹ * preprocPoly a b h)).natDegree = m at hspec_deg
    set P_f := preprocPoly a b f_fin
    set P_h := MvPolynomial.C c_m⁻¹ * preprocPoly a b h
    set P_q := MvPolynomial.C (c_m ^ e) * preprocPoly a b q
    have hP_fac : P_f = P_h ^ e * P_q := by
      dsimp only [P_f, P_h, P_q]
      rw [hf_fac, map_mul, map_pow, mul_pow, ← C_pow, ← mul_assoc,
        mul_right_comm (MvPolynomial.C (c_m⁻¹ ^ e)), ← C_mul, ← mul_pow,
        inv_mul_cancel₀ hc_m, one_pow, map_one, one_mul]
    have hcop_Pq : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q) := by
      dsimp only [P_q]
      rw [specZeroPoly_mul (MvPolynomial.C (c_m ^ e)), specZeroPoly_C]
      exact IsCoprime.mul_right
        ⟨0, Polynomial.C (c_m ^ e)⁻¹, by
          rw [zero_mul, zero_add, ← Polynomial.C_mul,
            inv_mul_cancel₀ (pow_ne_zero e hc_m), map_one]⟩
        hcop
    obtain ⟨hPf_cw, hdPf_cw⟩ := computedWithin_preproc_and_deriv a b c_fin hs_fin
    rw [hcf_fin] at hPf_cw hdPf_cw
    have hμ_fac : ∃ (r_fac : ℕ) (μ : Fin r_fac → Polynomial F),
        r_fac ≤ m ∧ specZeroPoly P_h = ∏ u : Fin r_fac, μ u ∧
        ∀ u : Fin r_fac, (μ u).Monic ∧ Irreducible (μ u) ∧ (μ u).natDegree ≤ m := by
      let facs := UniqueFactorizationMonoid.normalizedFactors (specZeroPoly P_h)
      let L_fac := facs.toList
      let r_fac := L_fac.length
      let μ : Fin r_fac → Polynomial F := fun u => L_fac.get u
      have hprod_assoc : Associated (∏ u : Fin r_fac, μ u) (specZeroPoly P_h) := by
        have hp : Associated facs.prod (specZeroPoly P_h) :=
          UniqueFactorizationMonoid.prod_normalizedFactors hspec_mon.ne_zero
        have hl : (L_fac.map id).prod = ∏ u : Fin r_fac, μ u := list_map_prod_eq_fin_prod L_fac id
        rw [List.map_id] at hl
        rw [show facs = ↑L_fac from (Multiset.coe_toList _).symm, Multiset.prod_coe, hl] at hp
        exact hp
      have hμ_mon_irr (u : Fin r_fac) : (μ u).Monic ∧ Irreducible (μ u) := by
        have hmem : μ u ∈ facs := Multiset.mem_toList.mp (List.get_mem _ _)
        have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hmem
        have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor _ hmem
        exact ⟨by rw [← hnorm]; exact Polynomial.monic_normalize hirr.ne_zero, hirr⟩
      have hprod_mon : (∏ u : Fin r_fac, μ u).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun u _ => (hμ_mon_irr u).1
      have hprod_eq : specZeroPoly P_h = ∏ u : Fin r_fac, μ u :=
        Polynomial.eq_of_monic_of_associated hspec_mon hprod_mon hprod_assoc.symm
      have hμ_deg (u : Fin r_fac) : (μ u).natDegree ≤ m := by
        rw [← hspec_deg, hprod_eq]
        exact Polynomial.natDegree_le_of_dvd (Finset.dvd_prod_of_mem _ (mem_univ u))
          hprod_mon.ne_zero
      have hr_le : r_fac ≤ m := by
        rw [← hspec_deg, hprod_eq,
          Polynomial.natDegree_prod_of_monic _ _ fun u _ => (hμ_mon_irr u).1]
        calc r_fac = ∑ _u : Fin r_fac, 1 := by simp [r_fac]
          _ ≤ ∑ u : Fin r_fac, (μ u).natDegree :=
              sum_le_sum fun u _ => by
                by_contra hlt
                have h0 : (μ u).natDegree = 0 := by omega
                have hc0 : (μ u).coeff 0 = 1 := h0 ▸ (hμ_mon_irr u).1.coeff_natDegree
                have h1 : μ u = 1 := by
                  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_one]
                exact (hμ_mon_irr u).2.not_isUnit (h1 ▸ isUnit_one)
      exact ⟨r_fac, μ, hr_le, hprod_eq, fun u => ⟨(hμ_mon_irr u).1, (hμ_mon_irr u).2, hμ_deg u⟩⟩
    obtain ⟨r_fac, μ, hr_le, hspec_prod, hμ_props⟩ := hμ_fac
    have hfactor_step : ∀ u : Fin r_fac,
        ∃ (Q_u : MvPolynomial (Fin n) F⸨X⸩) (Φ_u : MvPolynomial (Fin n) F),
          Approximates Q_u Φ_u ∧ ComputedWithin Q_u (R ^ 47) ∧
          Φ_u.totalDegree ≤ (μ u).natDegree * d ∧
          ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra F L] (β : Fin (μ u).natDegree → L),
            (μ u).map (algebraMap F L) =
              ∏ i : Fin (μ u).natDegree, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) →
            MvPolynomial.map (algebraMap F L) Φ_u =
              ∏ i : Fin (μ u).natDegree, MvPowerSeries.truncTotal (d + 1)
                (mvHenselRoot P_h (β i)) := by
      intro u
      obtain ⟨hmon_u, hirr_u, hdeg_u⟩ := hμ_props u
      have hdvd_u : μ u ∣ specZeroPoly P_h := by
        rw [hspec_prod]; exact Finset.dvd_prod_of_mem μ (mem_univ u)
      exact border_approx_irred_factor_of_mu he1 hP_fac hspec_sep hcop_Pq hPf_cw hdPf_cw
        hmon_u hirr_u hdvd_u (hdeg_u.trans hmd) hn_s
    choose Q_u Φ_u hQu_approx hQu_cw hΦu_deg hΦu_spec using hfactor_step
    let Q_all : MvPolynomial (Fin n) F⸨X⸩ := ∏ u : Fin r_fac, Q_u u
    let Φ_all : MvPolynomial (Fin n) F := ∏ u : Fin r_fac, Φ_u u
    have hQall_approx : Approximates Q_all Φ_all :=
      approximates_prod univ fun u _ => hQu_approx u
    have hQall_cw : ComputedWithin Q_all (R ^ 49) := by
      refine (ComputedWithin.prod univ fun u _ => hQu_cw u).mono ?_
      rw [card_univ, Fintype.card_fin]
      have hmul := Nat.mul_le_mul (by omega : r_fac ≤ R)
        (show R ^ 47 + 1 ≤ 2 * R ^ 47 by have := Nat.one_le_pow 47 R hR1; omega)
      have h3 : 3 * R ^ 48 ≤ R ^ 49 :=
        (Nat.mul_le_mul_right _ (by omega : 3 ≤ R)).trans_eq (by rw [← pow_succ'])
      have h1_48 : 1 ≤ R ^ 48 := Nat.one_le_pow 48 R hR1
      have hR2 : R * (2 * R ^ 47) = 2 * R ^ 48 := by rw [mul_left_comm, ← pow_succ']
      omega
    have hΦall_deg : Φ_all.totalDegree ≤ d ^ 2 := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc ∑ u : Fin r_fac, (Φ_u u).totalDegree
          ≤ ∑ u : Fin r_fac, (μ u).natDegree * d := sum_le_sum fun u _ => hΦu_deg u
        _ = (∑ u : Fin r_fac, (μ u).natDegree) * d := (Finset.sum_mul _ _ _).symm
        _ = m * d := by
            rw [← hspec_deg, hspec_prod,
              Polynomial.natDegree_prod_of_monic _ _ fun u _ => (hμ_props u).1]
        _ ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right d hmd
    have hrec_h : (MvPolynomial.shift (-b))
        (MvPolynomial.C ((-1 : F) ^ m * c_m) * truncateTotalDegree d Φ_all) = h := by
      let L := AlgebraicClosure F
      let ι : F →+* L := algebraMap F L
      apply MvPolynomial.map_injective ι ι.injective
      have hΦ_L : MvPolynomial.map ι Φ_all =
          ∏ γ ∈ ((specZeroPoly P_h).map ι).roots.toFinset,
            MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h γ) := by
        have hroot_u (u : Fin r_fac) :
            ∃ β : Fin (μ u).natDegree → L,
              (μ u).map ι = ∏ i : Fin (μ u).natDegree,
                ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) := by
          have hsp := IsAlgClosed.splits ((μ u).map ι)
          have hcard : ((μ u).map ι).roots.card = (μ u).natDegree := by
            rw [← Polynomial.Splits.natDegree_eq_card_roots hsp,
              Polynomial.natDegree_map_eq_of_injective ι.injective]
          let ls := ((μ u).map ι).roots.toList
          have hlen : ls.length = (μ u).natDegree := by rw [Multiset.length_toList, hcard]
          refine ⟨fun i => ls.get (Fin.cast hlen.symm i), ?_⟩
          rw [Polynomial.Splits.eq_prod_roots_of_monic hsp ((hμ_props u).1.map ι),
            show ((μ u).map ι).roots = ↑ls from (Multiset.coe_toList _).symm,
            Multiset.map_coe, Multiset.prod_coe, list_map_prod_eq_fin_prod]
          exact Finset.prod_equiv (finCongr hlen) (fun _ => by simp) fun i _ => rfl
        choose β_u hβ_u using hroot_u
        have hspec_split : (specZeroPoly P_h).map ι =
            ∏ u : Fin r_fac, ∏ i : Fin (μ u).natDegree,
              ((Polynomial.X : Polynomial L) - Polynomial.C (β_u u i)) := by
          rw [hspec_prod, Polynomial.map_prod]
          exact prod_congr rfl fun u _ => hβ_u u
        have hroots_eq : ((specZeroPoly P_h).map ι).roots =
            ∑ u : Fin r_fac, ∑ i : Fin (μ u).natDegree, ({β_u u i} : Multiset L) := by
          rw [hspec_split, Polynomial.roots_prod]
          · refine sum_congr rfl fun u _ => ?_
            rw [Polynomial.roots_prod]
            · exact sum_congr rfl fun i _ => Polynomial.roots_X_sub_C _
            · exact prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
          · exact prod_ne_zero_iff.mpr fun u _ => prod_ne_zero_iff.mpr fun i _ =>
              Polynomial.X_sub_C_ne_zero _
        have hΦ_map : MvPolynomial.map ι Φ_all =
            ∏ u : Fin r_fac, ∏ i : Fin (μ u).natDegree,
              MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β_u u i)) := by
          rw [show Φ_all = ∏ u, Φ_u u from rfl, map_prod]
          exact prod_congr rfl fun u _ => hΦu_spec u L (β_u u) (hβ_u u)
        rw [hΦ_map]
        have hmultiset_prod :
            (∏ u : Fin r_fac, ∏ i : Fin (μ u).natDegree,
              MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β_u u i))) =
            (((specZeroPoly P_h).map ι).roots.map fun γ =>
              MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h γ)).prod := by
          rw [hroots_eq, multiset_map_finset_sum_prod]
          refine prod_congr rfl fun u _ => ?_
          rw [multiset_map_finset_sum_prod]
          exact prod_congr rfl fun i _ => by simp
        rw [hmultiset_prod, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
          Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hspec_sep.map)]
      have hhensel := prod_X_sub_C_mvHenselRoot (L := L) hPh_mon hspec_sep
      have hcoeff0 := congrArg (fun P => P.coeff 0) hhensel
      have hlhs0 : (mvPolyToPowerSeriesPoly (L := L) P_h).coeff 0 =
          (((MvPolynomial.C (ι c_m⁻¹) * MvPolynomial.shift (ι ∘ b) (MvPolynomial.map ι h) :
            MvPolynomial (Fin n) L)) : MvPowerSeries (Fin n) L) := by
        rw [Polynomial.coeff_zero_eq_eval_zero, eval_mvPolyToPowerSeriesPoly_eq_aeval]
        simp only [P_h, map_mul, MvPolynomial.map_C, aeval_C, MvPowerSeries.algebraMap_apply,
          MvPolynomial.coe_mul, MvPolynomial.coe_C]
        congr 1
        let Ω₁ : MvPolynomial (Fin n) F →+* MvPowerSeries (Fin n) L :=
          (aeval (Fin.lastCases (0 : MvPowerSeries (Fin n) L) MvPowerSeries.X) :
            MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp
              ((MvPolynomial.map ι).comp (preprocPoly a b).toRingHom)
        let Ω₂ : MvPolynomial (Fin n) F →+* MvPowerSeries (Fin n) L :=
          MvPolynomial.coeToMvPowerSeries.ringHom.comp
            ((MvPolynomial.shift (ι ∘ b)).toRingHom.comp (MvPolynomial.map ι))
        have hΩ : Ω₁ = Ω₂ := MvPolynomial.ringHom_ext
          (fun c => by simp [Ω₁, Ω₂, MvPolynomial.shift,
            MvPowerSeries.algebraMap_apply])
          (fun i => by simp [Ω₁, Ω₂, MvPolynomial.shift,
            MvPowerSeries.algebraMap_apply])
        exact RingHom.congr_fun hΩ h
      have hZ_card : #((specZeroPoly P_h).map ι).roots.toFinset = m := by
        rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hspec_sep.map),
          ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _),
          Polynomial.natDegree_map_eq_of_injective ι.injective, hspec_deg]
      have hrhs0 : (∏ γ ∈ ((specZeroPoly P_h).map ι).roots.toFinset,
            (Polynomial.X - Polynomial.C (mvHenselRoot P_h γ) :
              Polynomial (MvPowerSeries (Fin n) L))).coeff 0 =
          (-1 : MvPowerSeries (Fin n) L) ^ m *
            ∏ γ ∈ ((specZeroPoly P_h).map ι).roots.toFinset, mvHenselRoot P_h γ := by
        rw [coeff_zero_prod_X_sub_C, hZ_card]
      have hcoeff0' : (mvPolyToPowerSeriesPoly (L := L) P_h).coeff 0 =
          (∏ γ ∈ ((specZeroPoly P_h).map ι).roots.toFinset,
            (Polynomial.X - Polynomial.C (mvHenselRoot P_h γ) :
              Polynomial (MvPowerSeries (Fin n) L))).coeff 0 := by convert hcoeff0
      have htrunc := congrArg (MvPowerSeries.truncTotal (d + 1))
        (hlhs0.symm.trans (hcoeff0'.trans hrhs0))
      have hdeg_lhs : (MvPolynomial.C (ι c_m⁻¹) *
          MvPolynomial.shift (ι ∘ b) (MvPolynomial.map ι h)).totalDegree ≤ d := by
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        refine (totalDegree_aeval_le (fun i => ?_) _).trans
          ((MvPolynomial.totalDegree_map_le ι h).trans hmd)
        exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le _)
          ((totalDegree_C _).trans_le (Nat.zero_le 1)))
      rw [truncTotal_coe_of_totalDegree_le hdeg_lhs] at htrunc
      have htr_rhs : MvPowerSeries.truncTotal (d + 1)
          ((-1 : MvPowerSeries (Fin n) L) ^ m *
            ∏ γ ∈ ((specZeroPoly P_h).map ι).roots.toFinset, mvHenselRoot P_h γ) =
          MvPolynomial.C ((-1 : L) ^ m) *
            truncateTotalDegree d (MvPolynomial.map ι Φ_all) := by
        rw [hΦ_L, ← truncTotal_prod_eq_truncateTotalDegree]
        ext u
        rw [MvPowerSeries.coeff_truncTotal_eq_ite, coeff_C_mul,
          MvPowerSeries.coeff_truncTotal_eq_ite,
          show (-1 : MvPowerSeries (Fin n) L) ^ m = MvPowerSeries.C ((-1 : L) ^ m) by simp,
          MvPowerSeries.coeff_C_mul]
        split_ifs <;> simp
      rw [htr_rhs] at htrunc
      have hmap_tr : MvPolynomial.map ι (truncateTotalDegree d Φ_all) =
          truncateTotalDegree d (MvPolynomial.map ι Φ_all) := by
        ext u
        rw [MvPolynomial.coeff_map, coeff_truncateTotalDegree, coeff_truncateTotalDegree,
          MvPolynomial.coeff_map]
        split_ifs <;> simp
      have hmap_shift : MvPolynomial.map ι (MvPolynomial.shift (-b)
          (MvPolynomial.C ((-1 : F) ^ m * c_m) * truncateTotalDegree d Φ_all)) =
          MvPolynomial.shift (ι ∘ (-b)) (MvPolynomial.C ((-1 : L) ^ m * ι c_m) *
            truncateTotalDegree d (MvPolynomial.map ι Φ_all)) := by
        have hcomm : ∀ p : MvPolynomial (Fin n) F,
            MvPolynomial.map ι (MvPolynomial.shift (-b) p) =
              MvPolynomial.shift (ι ∘ (-b)) (MvPolynomial.map ι p) := fun p => by
          have hhom : (MvPolynomial.map ι).comp (MvPolynomial.shift (-b)).toRingHom =
              (MvPolynomial.shift (ι ∘ (-b))).toRingHom.comp (MvPolynomial.map ι) :=
            MvPolynomial.ringHom_ext (fun a => by simp [MvPolynomial.shift])
              (fun i => by simp [MvPolynomial.shift])
          exact RingHom.congr_fun hhom p
        rw [hcomm]; congr 1
        rw [map_mul, MvPolynomial.map_C, map_mul, map_pow, map_neg, map_one, hmap_tr]
      rw [hmap_shift]
      have hmul_eq : MvPolynomial.C ((-1 : L) ^ m * ι c_m) *
          truncateTotalDegree d (MvPolynomial.map ι Φ_all) =
          MvPolynomial.shift (ι ∘ b) (MvPolynomial.map ι h) := by
        have h2 := congrArg (fun p => MvPolynomial.C (ι c_m) * p) htrunc
        rw [← mul_assoc, ← C_mul, ← map_mul, mul_inv_cancel₀ hc_m, map_one, map_one, one_mul,
          ← mul_assoc, ← C_mul, mul_comm (ι c_m)] at h2
        exact h2.symm
      rw [hmul_eq, show (ι ∘ (-b)) = (fun i => -(ι ∘ b) i) from funext fun i => map_neg ι (b i),
        MvPolynomial.shift_neg_shift]
    let nodes_tr : Fin (d ^ 2 + 1) ↪ F :=
      ⟨fun i => (i.1 : F), fun i j h => Fin.ext (Nat.cast_injective h)⟩
    let w_tr (k : Fin (d ^ 2 + 1)) : F :=
      ∑ r ∈ range (d + 1), (Lagrange.basis univ nodes_tr k).coeff r
    let Q_tr : MvPolynomial (Fin n) F⸨X⸩ :=
      ∑ k : Fin (d ^ 2 + 1), MvPolynomial.C (HahnSeries.C (w_tr k)) *
        aeval (fun i : Fin n => MvPolynomial.C (HahnSeries.C (nodes_tr k)) * X i) Q_all
    have htr_exact : truncateTotalDegree d Φ_all =
        ∑ k : Fin (d ^ 2 + 1), MvPolynomial.C (w_tr k) *
          aeval (fun i : Fin n => MvPolynomial.C (nodes_tr k) * X i) Φ_all :=
      truncateTotalDegree_eq_sum_scale nodes_tr hΦall_deg d
    have hQtr_approx : Approximates Q_tr (truncateTotalDegree d Φ_all) := by
      rw [htr_exact]
      exact approximates_sum univ fun k _ =>
        approximates_mul (approximates_C_scalar (w_tr k))
          (approximates_scale (nodes_tr k) hQall_approx)
    have hQtr_cw : ComputedWithin Q_tr (R ^ 53) := by
      have hterm (k : Fin (d ^ 2 + 1)) :
          ComputedWithin
            (MvPolynomial.C (HahnSeries.C (w_tr k) : F⸨X⸩) *
              aeval (fun i : Fin n => MvPolynomial.C (HahnSeries.C (nodes_tr k) : F⸨X⸩) * X i)
                Q_all)
            (5 * R ^ 49 + 2) := by
        have hsc : ComputedWithin
            (aeval (fun i : Fin n => MvPolynomial.C (HahnSeries.C (nodes_tr k) : F⸨X⸩) * X i)
              Q_all)
            (5 * R ^ 49) :=
          ComputedWithin.of_isAffineProjection hQall_cw
            ⟨_, fun i => Or.inr ⟨i, (HahnSeries.C (nodes_tr k) : F⸨X⸩), 0, by simp⟩, rfl⟩
        exact ((computedWithin_C _).mul hsc).mono (by omega)
      refine (ComputedWithin.sum univ fun k _ => hterm k).mono ?_
      rw [card_univ, Fintype.card_fin]
      have hd2 : d ^ 2 + 1 ≤ R ^ 2 := by dsimp only [R]; nlinarith
      have h6 : 5 * R ^ 49 + 2 + 1 ≤ 6 * R ^ 49 := by
        have : 3 ≤ R ^ 49 := (by omega : 3 ≤ 6).trans
          (hR6.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 49)))
        omega
      have hmul := Nat.mul_le_mul hd2 h6
      have h7 : 7 * R ^ 51 ≤ R ^ 53 :=
        (Nat.mul_le_mul_right _ (le_trans (by norm_num : 7 ≤ 6 ^ 2)
          (Nat.pow_le_pow_left hR6 2))).trans_eq (by rw [← pow_add])
      have h1_51 : 1 ≤ R ^ 51 := Nat.one_le_pow 51 R hR1
      have hR2 : R ^ 2 * (6 * R ^ 49) = 6 * R ^ 51 := by rw [mul_left_comm, ← pow_add]
      omega
    have hscaled : ApproximatedWithin
        (MvPolynomial.C ((-1 : F) ^ m * c_m) * truncateTotalDegree d Φ_all) (R ^ 55) := by
      refine ⟨MvPolynomial.C (HahnSeries.C ((-1 : F) ^ m * c_m)) * Q_tr,
        approximates_mul (approximates_C_scalar _) hQtr_approx,
        ((computedWithin_C _).mul hQtr_cw).mono ?_⟩
      have h1 : 2 ≤ R ^ 53 := le_trans (by omega : 2 ≤ 6)
        (hR6.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 53)))
      have h2 : 2 * R ^ 53 ≤ R ^ 55 :=
        ((Nat.mul_le_mul_right _ (by omega : 2 ≤ R)).trans_eq (by rw [← pow_succ'])).trans
          (Nat.pow_le_pow_right hR1 (by omega))
      omega
    have hshift_aff : IsAffineProjection h
        (MvPolynomial.C ((-1 : F) ^ m * c_m) * truncateTotalDegree d Φ_all) :=
      ⟨fun i => X i + MvPolynomial.C (-b i), fun i => Or.inr ⟨i, 1, -b i, by simp⟩, hrec_h⟩
    refine (ApproximatedWithin.of_isAffineProjection hscaled hshift_aff).mono ?_
    exact ((Nat.mul_le_mul_right _ (by omega : 5 ≤ R)).trans_eq (by rw [← pow_succ'])).trans
      (Nat.pow_le_pow_right hR1 (by omega))
  choose Q_j hQj_approx hQj_cw using hirr_approx
  let Q_fin : MvPolynomial (Fin n) F⸨X⸩ :=
    MvPolynomial.C (HahnSeries.C c_g) * ∏ j : Fin k_irr, Q_j j
  have hQfin_approx : Approximates Q_fin g_fin := by
    rw [hg_eq]
    exact approximates_mul (approximates_C_scalar c_g)
      (approximates_prod univ fun j _ => hQj_approx j)
  have hQfin_cw : ComputedWithin Q_fin (borderFactorCost s d) := by
    rw [borderFactorCost]
    refine ((computedWithin_C _).mul (ComputedWithin.prod univ fun j _ => hQj_cw j)).mono ?_
    rw [card_univ, Fintype.card_fin]
    have hmul := Nat.mul_le_mul (by omega : k_irr ≤ R)
      (show R ^ 76 + 1 ≤ 2 * R ^ 76 by have := Nat.one_le_pow 76 R hR1; omega)
    have h1_77 : 3 ≤ R ^ 77 := le_trans (by omega : 3 ≤ 6)
      (hR6.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 77)))
    have h3 : 3 * R ^ 77 ≤ R ^ 80 :=
      ((Nat.mul_le_mul_right _ (by omega : 3 ≤ R)).trans_eq (by rw [← pow_succ'])).trans
        (Nat.pow_le_pow_right hR1 (by omega))
    have hR2 : R * (2 * R ^ 76) = 2 * R ^ 77 := by
      rw [mul_left_comm, ← pow_succ']
    change _ ≤ R ^ 80
    omega
  exact ⟨MvPolynomial.rename x Q_fin, hren_g ▸ approximates_rename x hQfin_approx,
    hQfin_cw.rename x⟩

end BorderClosureMain

end PaperLib.Computability.Circuit
