/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Maps.OpenQuotient
public import PaperLib.Dynamics.PlanarPolynomial.PoincareCompactification

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import PaperLib.Dynamics.Flow.ParallelPullbackOrbits
import PaperLib.Dynamics.PlanarPolynomial.GlobalEquivalence
import PaperLib.Geometry.RealAlgebraic.BivariateIrreducibility
import PaperLib.Geometry.RealAlgebraic.PlaneCurveConnected
import TauCeti.Topology.Circle.Degree

/-!
# Planar Białynicki-Birula–Rosenlicht Surjectivity Theorem

Proves the planar Białynicki-Birula–Rosenlicht theorem under standard Lean axioms: every injective
real polynomial open map $F = (P, Q) : \mathbb{R}^2 \to \mathbb{R}^2$ with nonzero Jacobian
determinant—in particular, every injective polynomial local diffeomorphism of $\mathbb{R}^2$—is
surjective.

## Main results

* `PaperLib.RealAlgebraic.exists_nonzero_relation_three`,
  `PaperLib.RealAlgebraic.exists_elimination_poly_of_open_range`,
  `PaperLib.RealAlgebraic.exists_nonzero_poly_vanishing_on_compl_range`: elimination relations and
  Zariski closure of the complement of the range.
* `PaperLib.RealAlgebraic.not_homeomorph_compl_finite_nonempty`: $\mathbb{R}^2 \not\cong
  \mathbb{R}^2 \setminus V$ for nonempty finite $V$.
* `PaperLib.RealAlgebraic.exists_const_dvd_sub_of_dvd_planarJacobian`,
  `PaperLib.RealAlgebraic.exists_finite_bad_u_proper_on_curve`,
  `PaperLib.RealAlgebraic.finite_range_inter_realCurve_of_infinite_compl`: constancy, properness,
  and conjugation-parity obstruction on irreducible plane curves.
* `PaperLib.RealAlgebraic.surjective_of_injective_isOpenMap_planarPolyMap`,
  `PaperLib.RealAlgebraic.surjective_of_injective_planarPolyMap_of_jacobian_ne_zero`: main
  surjectivity theorems.

## References

* A. Białynicki-Birula and M. Rosenlicht, *Injective morphisms of real algebraic varieties*,
  Proc. Amer. Math. Soc. **13** (1962), 200–203.
-/

namespace PaperLib.RealAlgebraic

open Polynomial Filter Topology
open MvPolynomial (planarJacobian pderiv rename)

public section

/-! ### Shared polynomial and Cauchy root-bound helpers -/

private abbrev ev {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 2) R) (z : R × R) : R :=
  MvPolynomial.eval ![z.1, z.2] p

private noncomputable abbrev toC (p : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) p

private noncomputable abbrev realEmbed (w : ℝ × ℝ) : ℂ × ℂ :=
  (algebraMap ℝ ℂ w.1, algebraMap ℝ ℂ w.2)

private lemma realEmbed_injective : Function.Injective realEmbed := fun _ _ h =>
  Prod.ext (Complex.ofReal_injective (congrArg Prod.fst h))
    (Complex.ofReal_injective (congrArg Prod.snd h))

private lemma eval_map_hom {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial ι R) (x : ι → R) :
    MvPolynomial.eval (φ ∘ x) (MvPolynomial.map φ p) = φ (MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, hp]; rfl

private lemma eval_realEmbed (p : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    ev (toC p) (realEmbed z) = algebraMap ℝ ℂ (ev p z) := by
  have hc : ![(realEmbed z).1, (realEmbed z).2] = algebraMap ℝ ℂ ∘ ![z.1, z.2] := by
    funext i; fin_cases i <;> rfl
  change MvPolynomial.eval ![(realEmbed z).1, (realEmbed z).2] (toC p) = _; rw [hc, eval_map_hom]

private lemma map_pderiv_fin2 {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (i : Fin 2) (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.map φ (pderiv i p) = pderiv i (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [Derivation.leibniz, map_add, map_mul, MvPolynomial.map_X, hp, MvPolynomial.pderiv_X,
      smul_eq_mul]
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

private lemma map_planarJacobian {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (P Q : MvPolynomial (Fin 2) R) :
    MvPolynomial.map φ (planarJacobian P Q) =
      planarJacobian (MvPolynomial.map φ P) (MvPolynomial.map φ Q) := by
  simp only [MvPolynomial.planarJacobian_def, map_sub, map_mul, map_pderiv_fin2]

private lemma eval_aeval_fin2 {R : Type*} [CommRing R]
    (P Q r : MvPolynomial (Fin 2) R) (z : R × R) :
    ev r (ev P z, ev Q z) = ev (MvPolynomial.aeval ![P, Q] r) z := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add p q hp hq => simp only [ev, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [ev, map_mul] at hp ⊢; rw [hp]; fin_cases i <;> simp

private lemma map_aeval_fin2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P Q r : MvPolynomial (Fin 2) R) :
    MvPolynomial.map φ (MvPolynomial.aeval ![P, Q] r) =
      MvPolynomial.aeval ![MvPolynomial.map φ P, MvPolynomial.map φ Q] (MvPolynomial.map φ r) := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, map_mul, hp]; fin_cases i <;> simp

private lemma pderiv_one_rename_swap {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    pderiv 1 (rename (Equiv.swap (0 : Fin 2) 1) p) =
      rename (Equiv.swap (0 : Fin 2) 1) (pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, MvPolynomial.rename_X,
      MvPolynomial.pderiv_X]; fin_cases i <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]

private lemma pos_natDegree_toPolyPoly {K : Type*} [Field K]
    (h : MvPolynomial (Fin 2) K) (hd : pderiv 1 h ≠ 0) : 0 < (toPolyPoly K h).natDegree := by
  by_contra h0; obtain ⟨a, ha⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
  have hder : (toPolyPoly K h).derivative = 0 := by rw [← ha, derivative_C]
  rw [← toPolyPoly_pderiv_one] at hder; exact hd ((toPolyPoly K).injective (by rw [hder, map_zero]))

private lemma natDegree_map_eq_of_lc_ne {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (p : Polynomial R) (hlc : φ p.leadingCoeff ≠ 0) :
    (p.map φ).natDegree = p.natDegree ∧ (p.map φ).leadingCoeff = φ p.leadingCoeff ∧
      p.map φ ≠ 0 := by
  have hdeg : (p.map φ).natDegree = p.natDegree :=
    le_antisymm natDegree_map_le (Polynomial.le_natDegree_of_ne_zero (by rwa [coeff_map]))
  have hlc' : (p.map φ).leadingCoeff = φ p.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg, coeff_map, Polynomial.leadingCoeff]
  exact ⟨hdeg, hlc', fun h0 => hlc (by rw [← hlc', h0, leadingCoeff_zero])⟩

private lemma cauchy_bound_on_compact {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) (d : ℕ) (P : α → Polynomial ℂ) (c : ℕ → α → ℂ)
    (hc_cont : ∀ j, Continuous (c j)) (hlc_ne : ∀ a ∈ K, c d a ≠ 0)
    (hdeg : ∀ a ∈ K, (P a).natDegree = d) (hcoeff : ∀ a ∈ K, ∀ j ≤ d, (P a).coeff j = c j a) :
    ∃ M : ℝ, ∀ a ∈ K, ∀ v : ℂ, (P a).eval v = 0 → ‖v‖ ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ h0 => False.elim h0⟩
  obtain ⟨a_min, ha_minK, ha_min⟩ := hK.exists_isMinOn hKne (hc_cont d).norm.continuousOn
  have hm_pos : 0 < ‖c d a_min‖ := norm_pos_iff.mpr (hlc_ne a_min ha_minK)
  have hsc : Continuous (fun a => ∑ j ∈ Finset.range (d + 1), ‖c j a‖) := by fun_prop
  obtain ⟨a_max, _, ha_max⟩ := hK.exists_isMaxOn hKne hsc.continuousOn
  refine ⟨(∑ j ∈ Finset.range (d + 1), ‖c j a_max‖) / ‖c d a_min‖, fun a ha v hv => ?_⟩
  have hlc_eq : (P a).leadingCoeff = c d a := by
    rw [Polynomial.leadingCoeff, hdeg a ha, hcoeff a ha d le_rfl]
  have hroot := norm_leadingCoeff_mul_root_le
    (fun h0 => hlc_ne a ha (by rw [← hlc_eq, h0, leadingCoeff_zero])) hv
  rw [hlc_eq, hdeg a ha, norm_mul, Finset.sum_congr rfl fun j hj => by
    rw [hcoeff a ha j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]] at hroot
  rw [le_div_iff₀ hm_pos]
  calc ‖v‖ * ‖c d a_min‖ ≤ ‖v‖ * ‖c d a‖ := mul_le_mul_of_nonneg_left (ha_min ha) (norm_nonneg _)
    _ = ‖c d a‖ * ‖v‖ := mul_comm _ _
    _ ≤ ∑ j ∈ Finset.range (d + 1), ‖c j a_max‖ := hroot.trans (ha_max ha)

private lemma continuous_eval_mvPolynomial_real (p : MvPolynomial (Fin 2) ℝ) : Continuous (ev p) :=
  continuous_fst.comp (_root_.Dynamics.contDiff_eval_planarPolyPair (P := p) (Q := 0) (n := 0)
    (fun _ => rfl)).continuous

private lemma toC_ne_zero {p : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0) : toC p ≠ 0 := fun h0 =>
  hp (MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    (by simpa [toC] using h0))

private lemma eq_zero_of_eval_eq_zero_on_prod {K : Type*} [Field K] (r : MvPolynomial (Fin 2) K)
    {S₁ S₂ : Set K} (h₁ : S₁.Infinite) (h₂ : S₂.Infinite)
    (hvan : ∀ x ∈ S₁, ∀ y ∈ S₂, ev r (x, y) = 0) : r = 0 := by
  apply (toPolyPoly K).injective; rw [map_zero]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_); change (toPolyPoly K r).coeff k = 0
  have hslice : ∀ x ∈ S₁, (toPolyPoly K r).map (evalRingHom x) = 0 := fun x hx =>
    eq_zero_of_infinite_isRoot _ <| h₂.mono fun y hy => by
      change ((toPolyPoly K r).map (evalRingHom x)).eval y = 0
      rw [← eval_eq_eval_map_toPolyPoly]; exact hvan x hx y hy
  exact eq_zero_of_infinite_isRoot _ <| h₁.mono fun x hx => by
    change ((toPolyPoly K r).coeff k).eval x = 0
    simpa [coeff_map] using congrArg (fun p : Polynomial K => p.coeff k) (hslice x hx)

/-! ### Algebraic relations and elimination -/

/-- Any three planar polynomials `P, Q, h : MvPolynomial (Fin 2) ℝ` satisfy a nontrivial trivariate
polynomial relation `E(P, Q, h) = 0`. -/
theorem exists_nonzero_relation_three (P Q h : MvPolynomial (Fin 2) ℝ) :
    ∃ E : MvPolynomial (Fin 3) ℝ, E ≠ 0 ∧ MvPolynomial.aeval ![P, Q, h] E = 0 := by
  classical
  let D : ℕ := max (max P.totalDegree Q.totalDegree) (max h.totalDegree 1)
  have hD_pos : 1 ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  let N : ℕ := 9 * D ^ 2; let M : ℕ := 3 * D * N
  let Dom := Fin (N + 1) × Fin (N + 1) × Fin (N + 1); let Cod := Fin (M + 1) × Fin (M + 1)
  let mon : Dom → MvPolynomial (Fin 2) ℝ :=
    fun t => P ^ (t.1 : ℕ) * Q ^ (t.2.1 : ℕ) * h ^ (t.2.2 : ℕ)
  let T : (Dom → ℝ) →ₗ[ℝ] (Cod → ℝ) :=
    { toFun := fun c ab =>
        (∑ t : Dom, c t • mon t).coeff (Finsupp.single 0 (ab.1 : ℕ) + Finsupp.single 1 (ab.2 : ℕ))
      map_add' := fun _ _ => by ext ab; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext ab; simp [mul_smul, ← Finset.smul_sum] }
  have hcard : Module.finrank ℝ (Cod → ℝ) < Module.finrank ℝ (Dom → ℝ) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_prod, Fintype.card_fin, Dom, Cod]
    have h1 : M + 1 ≤ 3 * D * (N + 1) := by dsimp only [M]; nlinarith
    have h2 := Nat.mul_le_mul h1 h1; dsimp only [N] at h2 ⊢; nlinarith
  have hnot_inj : ¬ Function.Injective T := fun hinj =>
    (not_le_of_gt hcard) (LinearMap.finrank_le_finrank_of_injective hinj)
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨c₁, c₂, hTeq, hcne⟩ := hnot_inj
  let c : Dom → ℝ := c₁ - c₂; have hc0 : c ≠ 0 := sub_ne_zero.mpr hcne
  have hTc : T c = 0 := by dsimp only [c]; rw [map_sub, hTeq, sub_self]
  have hsum_zero : ∑ t : Dom, c t • mon t = 0 := by
    ext m; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; by_cases hm : m 0 ≤ M ∧ m 1 ≤ M
    · have hmeq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
        ext i; fin_cases i <;> simp
      simpa [T, ← hmeq] using
        congrFun hTc (⟨m 0, Nat.lt_succ_of_le hm.1⟩, ⟨m 1, Nat.lt_succ_of_le hm.2⟩)
    · rw [MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun t _ => ?_
      have hdeg_mon : (mon t).totalDegree ≤ M := (((MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _)).trans
          (Nat.add_le_add (Nat.add_le_add (MvPolynomial.totalDegree_pow _ _)
            (MvPolynomial.totalDegree_pow _ _)) (MvPolynomial.totalDegree_pow _ _))).trans <|
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.le_of_lt_succ t.1.isLt)
              (le_trans (le_max_left _ _) (le_max_left _ _)))
            (Nat.mul_le_mul (Nat.le_of_lt_succ t.2.1.isLt)
              (le_trans (le_max_right _ _) (le_max_left _ _))))
            (Nat.mul_le_mul (Nat.le_of_lt_succ t.2.2.isLt)
              (le_trans (le_max_left _ _) (le_max_right _ _)))).trans
            (by dsimp only [M]; ring_nf; exact le_rfl)
      have hm_not : m ∉ (mon t).support := fun hmem => by
        have hle := MvPolynomial.le_totalDegree hmem
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
        exact hm ⟨by omega, by omega⟩
      rw [MvPolynomial.coeff_smul, MvPolynomial.notMem_support_iff.mp hm_not, smul_zero]
  let expOf : Dom → Fin 3 →₀ ℕ := fun t =>
    Finsupp.single 0 (t.1 : ℕ) + Finsupp.single 1 (t.2.1 : ℕ) + Finsupp.single 2 (t.2.2 : ℕ)
  have hexp_inj : Function.Injective expOf := fun t₁ t₂ heq =>
    Prod.ext (Fin.ext (by simpa [expOf] using DFunLike.congr_fun heq 0))
      (Prod.ext (Fin.ext (by simpa [expOf] using DFunLike.congr_fun heq 1))
        (Fin.ext (by simpa [expOf] using DFunLike.congr_fun heq 2)))
  refine ⟨∑ t : Dom, MvPolynomial.monomial (expOf t) (c t), fun hE0 => hc0 (funext fun t => ?_), ?_⟩
  · have hcoeff := congrArg (fun p : MvPolynomial (Fin 3) ℝ => p.coeff (expOf t)) hE0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum,
      Finset.sum_eq_single t (fun s _ hst => by simp [MvPolynomial.coeff_monomial, hexp_inj.ne hst])
        (fun h => (h (Finset.mem_univ t)).elim)] at hcoeff
    simpa [MvPolynomial.coeff_monomial] using hcoeff
  · rw [map_sum, ← hsum_zero]; refine Finset.sum_congr rfl fun t _ => ?_
    rw [MvPolynomial.aeval_monomial, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    congr 1; rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    simp [expOf, mon]

private lemma eq_zero_of_eval_eq_zero_on_open (r : MvPolynomial (Fin 2) ℝ)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hvan : ∀ w ∈ U, ev r w = 0) : r = 0 := by
  obtain ⟨z₀, hz₀⟩ := hU_ne; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
  refine eq_zero_of_eval_eq_zero_on_prod r (Set.Ioo_infinite (by linarith : z₀.1 - ε < z₀.1 + ε))
    (Set.Ioo_infinite (by linarith : z₀.2 - ε < z₀.2 + ε)) fun x hx y hy => hvan (x, y) (hball ?_)
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

private noncomputable def fin3ToPolyFin2 :
    MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin 2) ℝ) :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval ![C (MvPolynomial.X 0), C (MvPolynomial.X 1), X])
    { toRingHom := eval₂RingHom
        (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 3), MvPolynomial.X 1]).toRingHom
        (MvPolynomial.X 2)
      commutes' := fun r => by simp }
    (AlgHom.toRingHom_injective (ringHom_ext'
      (MvPolynomial.ringHom_ext' (by ext r; simp) fun i => by fin_cases i <;> simp) (by simp)))
    (MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp)

private lemma eval₂_fin3ToPolyFin2 (P Q h : MvPolynomial (Fin 2) ℝ) (E : MvPolynomial (Fin 3) ℝ) :
    eval₂ (MvPolynomial.aeval ![P, Q]).toRingHom h (fin3ToPolyFin2 E) =
      MvPolynomial.aeval ![P, Q, h] E := by
  induction E using MvPolynomial.induction_on with
  | C r => simp [fin3ToPolyFin2]
  | add p q hp hq => rw [map_add, eval₂_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, eval₂_mul, map_mul, hp]; fin_cases i <;> simp [fin3ToPolyFin2]

/-- If `F(x, y) = (P(x, y), Q(x, y))` has nonempty interior in `ℝ × ℝ` and `h ≠ 0`, then `h`
satisfies a polynomial relation `R(P, Q, h) = 0` of positive degree with nonzero leading and
constant coefficients. -/
theorem exists_elimination_poly_of_open_range (P Q h : MvPolynomial (Fin 2) ℝ) (hh : h ≠ 0)
    (hopen : (interior (Set.range (fun z : ℝ × ℝ =>
      (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q)))).Nonempty) :
    ∃ R : Polynomial (MvPolynomial (Fin 2) ℝ),
      0 < R.natDegree ∧ R.leadingCoeff ≠ 0 ∧ R.coeff 0 ≠ 0 ∧
      Polynomial.eval₂ (MvPolynomial.aeval ![P, Q]).toRingHom h R = 0 := by
  have hind : ∀ r : MvPolynomial (Fin 2) ℝ, MvPolynomial.aeval ![P, Q] r = 0 → r = 0 := fun r hr =>
    eq_zero_of_eval_eq_zero_on_open r isOpen_interior hopen fun _ hw => by
      obtain ⟨z, rfl⟩ := interior_subset hw; rw [eval_aeval_fin2, hr, ev, map_zero]
  obtain ⟨E, hE_ne, hE_eq⟩ := exists_nonzero_relation_three P Q h; let E' := fin3ToPolyFin2 E
  have hex_c0 : ∀ n : ℕ, ∀ R : Polynomial (MvPolynomial (Fin 2) ℝ), R.natDegree ≤ n → R ≠ 0 →
      eval₂ (MvPolynomial.aeval ![P, Q]).toRingHom h R = 0 →
      ∃ R' : Polynomial (MvPolynomial (Fin 2) ℝ), R' ≠ 0 ∧ R'.coeff 0 ≠ 0 ∧
        eval₂ (MvPolynomial.aeval ![P, Q]).toRingHom h R' = 0 := by
    intro n; induction n with
    | zero =>
      intro R hdeg hRne hReq; refine ⟨R, hRne, fun hc0 => hRne ?_, hReq⟩
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), hc0, map_zero]
    | succ n ih =>
      intro R hdeg hRne hReq; by_cases hc0 : R.coeff 0 = 0
      · obtain ⟨R₁, hR₁⟩ := X_dvd_iff.mpr hc0
        have hR₁_ne : R₁ ≠ 0 := fun h0 => hRne (by rw [hR₁, h0, mul_zero])
        have hR₁_deg : R₁.natDegree ≤ n := by
          have : R.natDegree = R₁.natDegree + 1 := by rw [hR₁, natDegree_X_mul hR₁_ne]
          omega
        exact ih R₁ hR₁_deg hR₁_ne <| (mul_eq_zero.mp (by
          rwa [hR₁, eval₂_mul, eval₂_X] at hReq)).resolve_left hh
      · exact ⟨R, hRne, hc0, hReq⟩
  obtain ⟨R, hRne, hc0, hReq⟩ := hex_c0 E'.natDegree E' le_rfl
    ((map_ne_zero_iff _ fin3ToPolyFin2.injective).mpr hE_ne) (by rw [eval₂_fin3ToPolyFin2, hE_eq])
  have hdeg_pos : 0 < R.natDegree := by
    by_contra h0; rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0),
      eval₂_C] at hReq; exact hc0 (hind (R.coeff 0) hReq)
  exact ⟨R, hdeg_pos, leadingCoeff_ne_zero.mpr hRne, hc0, hReq⟩

/-! ### Complexification, Zariski density, and conjugation parity -/

private lemma eval_map_relation_eq_zero
    {P Q h : MvPolynomial (Fin 2) ℝ} {R : Polynomial (MvPolynomial (Fin 2) ℝ)}
    (hR : eval₂ (MvPolynomial.aeval ![P, Q]).toRingHom h R = 0) (z : ℂ × ℂ) :
    (R.map (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) ![ev (toC P) z, ev (toC Q) z])).eval
      (ev (toC h) z) = 0 := by
  let ψ : MvPolynomial (Fin 2) ℝ →+* ℂ := MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) ![z.1, z.2]
  have hψ : ∀ p, ψ p = ev (toC p) z := fun p => by
    dsimp only [ψ]; rw [ev, toC, MvPolynomial.eval_map]; rfl
  have hcomp : ψ.comp (MvPolynomial.aeval ![P, Q]).toRingHom =
      MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) ![ev (toC P) z, ev (toC Q) z] :=
    MvPolynomial.ringHom_ext' (by ext r; simp [ψ]) fun i => by fin_cases i <;> simpa using hψ _
  have h0 := congrArg ψ hR; rw [map_zero] at h0; rw [eval_map, ← hψ h, ← hcomp]
  have hev : ∀ S : Polynomial (MvPolynomial (Fin 2) ℝ),
      ψ (eval₂ (MvPolynomial.aeval ![P, Q]).toRingHom h S) =
      eval₂ (ψ.comp (MvPolynomial.aeval ![P, Q]).toRingHom) (ψ h) S := fun S => by
    induction S using Polynomial.induction_on' with
    | add p q hp hq => rw [eval₂_add, map_add, eval₂_add, hp, hq]
    | monomial n a => simp [eval₂_monomial]
  rwa [← hev R]

private lemma isConnected_compl_zeroLocus_complex (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) :
    IsConnected {w : ℂ × ℂ | ev H w ≠ 0} := by
  classical
  let W : Set (ℂ × ℂ) := {w : ℂ × ℂ | ev H w ≠ 0}
  have hne : W.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hH (eq_zero_of_eval_eq_zero_on_prod H Set.infinite_univ Set.infinite_univ
      fun x _ y _ => by by_contra h0; have hw : (x, y) ∈ W := h0; rw [hemp] at hw; exact hw)
  refine ⟨hne, fun U V hU hV hcov ⟨w₁, hw₁W, hw₁U⟩ ⟨w₂, hw₂W, hw₂V⟩ => ?_⟩
  let L : ℂ → ℂ × ℂ := fun t => (w₁.1 + (w₂.1 - w₁.1) * t, w₁.2 + (w₂.2 - w₁.2) * t)
  let q : Polynomial ℂ := MvPolynomial.aeval ![C w₁.1 + C (w₂.1 - w₁.1) * X,
      C w₁.2 + C (w₂.2 - w₁.2) * X] H
  have hq_eval : ∀ t : ℂ, q.eval t = ev H (L t) := fun t => by
    have hgen : ∀ p : MvPolynomial (Fin 2) ℂ, (MvPolynomial.aeval
          ![C w₁.1 + C (w₂.1 - w₁.1) * X,
            C w₁.2 + C (w₂.2 - w₁.2) * X] p).eval t =
          ev p (L t) := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a => simp [ev]
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [ev, map_add, eval_add] at hp₁ hp₂ ⊢; rw [hp₁, hp₂]
      | mul_X p i hp =>
        simp only [ev, map_mul, eval_mul] at hp ⊢; rw [hp]; fin_cases i <;> simp [L]
    exact hgen H
  have hL0 : L 0 = w₁ := by simp [L]
  have hL1 : L 1 = w₂ := by ext <;> simp [L]
  have hq_ne : q ≠ 0 := fun h0 => hw₁W <| by
    have := hq_eval 0; rw [h0, eval_zero, hL0] at this; exact this.symm
  let S : Set ℂ := (q.roots.toFinset : Set ℂ); have hS_conn : IsConnected Sᶜ :=
    (Finset.finite_toSet _).countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have hmemS : ∀ t, t ∈ Sᶜ ↔ ev H (L t) ≠ 0 := fun t => by
    simp [S, mem_roots hq_ne, IsRoot, hq_eval]
  have hL_sub : L '' Sᶜ ⊆ W := by rintro _ ⟨t, ht, rfl⟩; exact (hmemS t).mp ht
  obtain ⟨w, hwImg, hwUV⟩ :=
    (hS_conn.isPreconnected.image L (by fun_prop : Continuous L).continuousOn) U V hU hV
      (hL_sub.trans hcov) ⟨w₁, ⟨0, (hmemS 0).mpr (by rwa [hL0]), hL0⟩, hw₁U⟩
      ⟨w₂, ⟨1, (hmemS 1).mpr (by rwa [hL1]), hL1⟩, hw₂V⟩
  exact ⟨w, hL_sub hwImg, hwUV⟩

private noncomputable def linear2x2EquivComplex {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  { toFun := fun z => (a * z.1 + b * z.2, c * z.1 + d * z.2), invFun := fun z =>
      ((a * d - b * c)⁻¹ * (d * z.1 - b * z.2), (a * d - b * c)⁻¹ * (-c * z.1 + a * z.2))
    map_add' := fun _ _ => Prod.ext (by simp; ring) (by simp; ring)
    map_smul' := fun _ _ => Prod.ext (by simp; ring) (by simp; ring)
    left_inv := fun ⟨x, y⟩ => Prod.ext (by dsimp only; linear_combination x * inv_mul_cancel₀ hdet)
      (by dsimp only; linear_combination y * inv_mul_cancel₀ hdet)
    right_inv := fun ⟨x, y⟩ => Prod.ext (by dsimp only; linear_combination x * inv_mul_cancel₀ hdet)
      (by dsimp only; linear_combination y * inv_mul_cancel₀ hdet)
    continuous_toFun := (by fun_prop), continuous_invFun := (by fun_prop) }

private lemma hasStrictFDerivAt_eval_pair_complex (P Q : MvPolynomial (Fin 2) ℂ) (w : ℂ × ℂ)
    (hdet : ev (planarJacobian P Q) w ≠ 0) :
    HasStrictFDerivAt (fun z : ℂ × ℂ => (ev P z, ev Q z)) (linear2x2EquivComplex
        (a := ev (pderiv 0 P) w) (b := ev (pderiv 1 P) w)
        (c := ev (pderiv 0 Q) w) (d := ev (pderiv 1 Q) w)
        (by simpa [ev, MvPolynomial.eval_planarJacobian] using hdet) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
      w := by
  have hEq : (linear2x2EquivComplex (a := ev (pderiv 0 P) w) (b := ev (pderiv 1 P) w)
      (c := ev (pderiv 0 Q) w) (d := ev (pderiv 1 Q) w)
      (by simpa [ev, MvPolynomial.eval_planarJacobian] using hdet) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) =
      (ev (pderiv 0 P) w • ContinuousLinearMap.fst ℂ ℂ ℂ +
        ev (pderiv 1 P) w • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
      (ev (pderiv 0 Q) w • ContinuousLinearMap.fst ℂ ℂ ℂ +
        ev (pderiv 1 Q) w • ContinuousLinearMap.snd ℂ ℂ ℂ) := by
    apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; ext <;> simp [linear2x2EquivComplex]
  rw [hEq]
  exact (hasStrictFDerivAt_eval_mvPolynomial P w).prodMk (hasStrictFDerivAt_eval_mvPolynomial Q w)

private lemma card_mod_two_of_involution {α : Type*} [DecidableEq α]
    (S : Finset α) (τ : α → α) (hmaps : ∀ x ∈ S, τ x ∈ S) (hinv : ∀ x ∈ S, τ (τ x) = x) :
    S.card % 2 = (S.filter (fun x => τ x = x)).card % 2 := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rw [← hn]; rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · by_cases hfix : τ x = x
      · let S' := S.erase x
        have hrec := ih S'.card (hn ▸ Finset.card_erase_lt_of_mem hx) S'
          (fun y hy => Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hy).1
            (by rw [← hinv y (Finset.mem_erase.mp hy).2, heq, hfix]),
            hmaps y (Finset.mem_erase.mp hy).2⟩)
          (fun y hy => hinv y (Finset.mem_of_mem_erase hy)) rfl
        have hfilt : S.filter (fun y => τ y = y) = insert x (S'.filter (fun y => τ y = y)) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, S']
          by_cases hyx : y = x
          · subst hyx; simp [hx, hfix]
          · simp [hyx]
        have hcard1 : S.card = S'.card + 1 := (Finset.card_erase_add_one hx).symm
        rw [hcard1, hfilt, Finset.card_insert_of_notMem (by simp [S'])]; omega
      · let S' := (S.erase x).erase (τ x)
        have hcard1 : S.card = S'.card + 2 := by
          have := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hfix, hmaps x hx⟩)
          have := Finset.card_erase_add_one hx; dsimp only [S']; omega
        have hrec := ih S'.card (by omega) S' (fun y hy => by
            rw [Finset.mem_erase, Finset.mem_erase] at hy ⊢
            exact ⟨fun h => hy.2.1 (by rw [← hinv y hy.2.2, h, hinv x hx]),
              fun h => hy.1 (by rw [← hinv y hy.2.2, h]), hmaps y hy.2.2⟩)
          (fun y hy => hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))) rfl
        have hfilt : S.filter (fun y => τ y = y) = S'.filter (fun y => τ y = y) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_erase, S']
          refine ⟨fun ⟨hyS, hyf⟩ => ⟨⟨?_, ?_, hyS⟩, hyf⟩, fun ⟨⟨_, _, hyS⟩, hyf⟩ => ⟨hyS, hyf⟩⟩
          · rintro rfl; exact hfix (by rw [hinv x hx] at hyf; exact hyf.symm)
          · rintro rfl; exact hfix hyf
        rw [hcard1, hfilt]; omega

private lemma fiber_real_card_mod_two (P Q : MvPolynomial (Fin 2) ℝ) (w : ℝ × ℝ)
    (hfin : ({z : ℂ × ℂ | (ev (toC P) z, ev (toC Q) z) = realEmbed w}).Finite)
    (hinj : Function.Injective (fun z : ℝ × ℝ => (ev P z, ev Q z))) :
    (w ∈ Set.range (fun z : ℝ × ℝ => (ev P z, ev Q z)) →
      Nat.card ({z : ℂ × ℂ | (ev (toC P) z, ev (toC Q) z) = realEmbed w} : Set _) % 2 = 1) ∧
    (w ∉ Set.range (fun z : ℝ × ℝ => (ev P z, ev Q z)) →
      Nat.card ({z : ℂ × ℂ | (ev (toC P) z, ev (toC Q) z) = realEmbed w} : Set _) % 2 = 0) := by
  classical
  let ι := algebraMap ℝ ℂ; let F : ℝ × ℝ → ℝ × ℝ := fun z => (ev P z, ev Q z)
  let FC : ℂ × ℂ → ℂ × ℂ := fun z => (ev (toC P) z, ev (toC Q) z)
  let S := hfin.toFinset; let τ : ℂ × ℂ → ℂ × ℂ := fun z => (starRingEnd ℂ z.1, starRingEnd ℂ z.2)
  have hconj : ∀ (p : MvPolynomial (Fin 2) ℝ) (z : ℂ × ℂ),
      ev (toC p) (τ z) = starRingEnd ℂ (ev (toC p) z) := fun p z => by
    have h1 : ![(τ z).1, (τ z).2] = starRingEnd ℂ ∘ ![z.1, z.2] := by funext i; fin_cases i <;> rfl
    have h2 : MvPolynomial.map (starRingEnd ℂ) (toC p) = toC p := by
      rw [MvPolynomial.map_map,
        show (starRingEnd ℂ).comp ι = ι from RingHom.ext fun r => by simp [ι]]
    change MvPolynomial.eval ![(τ z).1, (τ z).2] (toC p) = _; conv_lhs => rw [h1, ← h2]
    exact eval_map_hom (starRingEnd ℂ) (toC p) _
  have hmaps : ∀ z ∈ S, τ z ∈ S := fun z hz => by
    rw [Set.Finite.mem_toFinset] at hz ⊢
    have h1 : ev (toC P) z = ι w.1 := congrArg Prod.fst hz
    have h2 : ev (toC Q) z = ι w.2 := congrArg Prod.snd hz
    exact Prod.ext (by change ev (toC P) (τ z) = ι w.1; rw [hconj, h1]; simp [ι])
      (by change ev (toC Q) (τ z) = ι w.2; rw [hconj, h2]; simp [ι])
  have hreal_of_fix : ∀ z : ℂ × ℂ, τ z = z → FC z = realEmbed w →
      ∃ zr : ℝ × ℝ, z = realEmbed zr ∧ F zr = w := fun z hfix hfz => by
    have hz1 : z.1.im = 0 := by
      have := congrArg Complex.im (congrArg Prod.fst hfix); simp [τ] at this; linarith
    have hz2 : z.2.im = 0 := by
      have := congrArg Complex.im (congrArg Prod.snd hfix); simp [τ] at this; linarith
    let zr : ℝ × ℝ := (z.1.re, z.2.re)
    have hzeq : z = realEmbed zr := Prod.ext (Complex.ext (by simp [zr]) (by simp [hz1]))
      (Complex.ext (by simp [zr]) (by simp [hz2]))
    rw [hzeq] at hfz; exact ⟨zr, hzeq, Prod.ext (Complex.ofReal_injective (by
        change ι (ev P zr) = ι w.1; rw [← eval_realEmbed]; exact congrArg Prod.fst hfz))
      (Complex.ofReal_injective (by
        change ι (ev Q zr) = ι w.2; rw [← eval_realEmbed]; exact congrArg Prod.snd hfz))⟩
  have hNatCard : Nat.card ({z : ℂ × ℂ | FC z = realEmbed w} : Set _) = S.card := by
    rw [Nat.card_coe_set_eq]; exact Set.ncard_eq_toFinset_card _ hfin
  have hmod := card_mod_two_of_involution S τ hmaps
    (fun z _ => Prod.ext (by simp [τ]) (by simp [τ]))
  refine ⟨fun ⟨z₀, hz₀⟩ => ?_, fun hw => ?_⟩
  · have hfilt : S.filter (fun z => τ z = z) = {realEmbed z₀} := by
      ext z; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_singleton, S]
      refine ⟨fun ⟨hzf, hfix⟩ => ?_, fun h => ?_⟩
      · obtain ⟨zr, hzeq, hFzr⟩ := hreal_of_fix z hfix hzf; rw [hzeq, hinj (hFzr.trans hz₀.symm)]
      · subst h
        have h1 : ev P z₀ = w.1 := congrArg Prod.fst hz₀
        have h2 : ev Q z₀ = w.2 := congrArg Prod.snd hz₀
        exact ⟨Prod.ext (by change ev (toC P) (realEmbed z₀) = ι w.1; rw [eval_realEmbed, h1])
          (by change ev (toC Q) (realEmbed z₀) = ι w.2; rw [eval_realEmbed, h2]),
          Prod.ext (by simp [τ]) (by simp [τ])⟩
    rw [hNatCard, hmod, hfilt, Finset.card_singleton]
  · have hfilt : S.filter (fun z => τ z = z) = ∅ := Finset.filter_eq_empty_iff.mpr fun z hzS hfix =>
      let ⟨zr, _, hFzr⟩ := hreal_of_fix z hfix ((Set.Finite.mem_toFinset _).mp hzS); hw ⟨zr, hFzr⟩
    rw [hNatCard, hmod, hfilt, Finset.card_empty]

/-- For an injective real polynomial open map `F(x, y) = (P(x, y), Q(x, y))` with nonzero Jacobian
polynomial `J(P, Q) ≠ 0`, there exists a nonzero polynomial `H : MvPolynomial (Fin 2) ℝ` vanishing
on the entire complement of `Set.range F`. -/
theorem exists_nonzero_poly_vanishing_on_compl_range
    (P Q : MvPolynomial (Fin 2) ℝ) (hJ : MvPolynomial.planarJacobian P Q ≠ 0)
    (hinj : Function.Injective (fun z : ℝ × ℝ =>
      (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q)))
    (hopen : IsOpenMap (fun z : ℝ × ℝ =>
      (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q))) :
    ∃ H : MvPolynomial (Fin 2) ℝ, H ≠ 0 ∧ ∀ w : ℝ × ℝ, w ∉ Set.range (fun z : ℝ × ℝ =>
          (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q)) →
        MvPolynomial.eval ![w.1, w.2] H = 0 := by
  let ι := algebraMap ℝ ℂ; let F : ℝ × ℝ → ℝ × ℝ := fun z => (ev P z, ev Q z)
  let FC : ℂ × ℂ → ℂ × ℂ := fun z => (ev (toC P) z, ev (toC Q) z)
  have hU_open : IsOpen (Set.range F) := Set.image_univ (f := F) ▸ hopen Set.univ isOpen_univ
  have hint : (interior (Set.range F)).Nonempty := by rw [hU_open.interior_eq]; exact ⟨F 0, 0, rfl⟩
  obtain ⟨Rx, _, hRx_lc, _, hRx_eq⟩ :=
    exists_elimination_poly_of_open_range P Q (MvPolynomial.X 0) (MvPolynomial.X_ne_zero 0) hint
  obtain ⟨Ry, _, hRy_lc, _, hRy_eq⟩ :=
    exists_elimination_poly_of_open_range P Q (MvPolynomial.X 1) (MvPolynomial.X_ne_zero 1) hint
  obtain ⟨RJ, _, _, hRJ_c0, hRJ_eq⟩ :=
    exists_elimination_poly_of_open_range P Q (planarJacobian P Q) hJ hint
  let H : MvPolynomial (Fin 2) ℝ := Rx.leadingCoeff * Ry.leadingCoeff * RJ.coeff 0
  have hH_ne : H ≠ 0 := mul_ne_zero (mul_ne_zero hRx_lc hRy_lc) hRJ_c0
  let W : Set (ℂ × ℂ) := {w : ℂ × ℂ | ev (toC H) w ≠ 0}
  have hFC_cont : Continuous FC :=
    (continuous_eval_mvPolynomial (toC P)).prodMk (continuous_eval_mvPolynomial (toC Q))
  have hloc : IsLocalHomeomorphOn FC (FC ⁻¹' W) := fun z hz => by
    have hJz_ne : ev (planarJacobian (toC P) (toC Q)) z ≠ 0 := fun h0 => by
      have hroot := eval_map_relation_eq_zero hRJ_eq z
      rw [toC, map_planarJacobian, h0, ← coeff_zero_eq_eval_zero, coeff_map] at hroot
      have hφ : MvPolynomial.eval₂Hom ι ![(FC z).1, (FC z).2] (RJ.coeff 0) =
          ev (toC (RJ.coeff 0)) (FC z) := by rw [ev, toC, MvPolynomial.eval_map]; rfl
      rw [hφ] at hroot; exact hz (by simp [ev, toC, H, map_mul, hroot])
    have hderiv := hasStrictFDerivAt_eval_pair_complex (toC P) (toC Q) z hJz_ne
    exact ⟨hderiv.toOpenPartialHomeomorph FC, hderiv.mem_toOpenPartialHomeomorph_source, rfl⟩
  have hprop : ∀ K ⊆ W, IsCompact K → IsCompact (FC ⁻¹' K) := fun K hKW hK => by
    have hbd : ∀ (h : MvPolynomial (Fin 2) ℝ) (R : Polynomial (MvPolynomial (Fin 2) ℝ)),
        eval₂ (MvPolynomial.aeval ![P, Q]).toRingHom h R = 0 →
        (∀ w ∈ K, ev (toC R.leadingCoeff) w ≠ 0) →
        ∃ M : ℝ, ∀ z ∈ FC ⁻¹' K, ‖ev (toC h) z‖ ≤ M := fun h R hR hlc => by
      obtain ⟨M, hM⟩ := cauchy_bound_on_compact hK R.natDegree
        (fun w => R.map (MvPolynomial.eval₂Hom ι ![w.1, w.2]))
        (fun j w => ev (toC (R.coeff j)) w) (fun j => continuous_eval_mvPolynomial _) hlc
        (fun w hw => (natDegree_map_eq_of_lc_ne _ R (by
          change MvPolynomial.eval₂ ι ![w.1, w.2] R.leadingCoeff ≠ 0
          rw [← MvPolynomial.eval_map]; exact hlc w hw)).1)
        (fun w _ j _ => by rw [coeff_map, ev, toC, MvPolynomial.eval_map]; rfl)
      exact ⟨M, fun z hz => hM (FC z) hz _ (eval_map_relation_eq_zero hR z)⟩
    obtain ⟨Mx, hMx⟩ := hbd (MvPolynomial.X 0) Rx hRx_eq fun w hw h0 =>
      hKW hw (by simp [ev, toC, H, map_mul, h0])
    obtain ⟨My, hMy⟩ := hbd (MvPolynomial.X 1) Ry hRy_eq fun w hw h0 =>
      hKW hw (by simp [ev, toC, H, map_mul, h0])
    refine (isCompact_closedBall (0 : ℂ × ℂ) (max Mx My)).of_isClosed_subset
      (hK.isClosed.preimage hFC_cont) fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨(show ‖z.1‖ ≤ Mx by simpa [ev, toC] using hMx z hz).trans (le_max_left _ _),
      (show ‖z.2‖ ≤ My by simpa [ev, toC] using hMy z hz).trans (le_max_right _ _)⟩
  obtain ⟨hfin, hcard_eq⟩ := card_fiber_eq_of_isLocalHomeomorphOn_of_isCompact_preimage
    (isOpen_ne_fun (continuous_eval_mvPolynomial (toC H)) continuous_const)
    (isConnected_compl_zeroLocus_complex (toC H) (toC_ne_zero hH_ne)) hloc hprop
  obtain ⟨w₁, hw₁U, hw₁H⟩ : ∃ w₁ ∈ Set.range F, ev H w₁ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hH_ne (eq_zero_of_eval_eq_zero_on_open H hU_open ⟨F 0, 0, rfl⟩ hall)
  have hw₁W : realEmbed w₁ ∈ W := by
    change ev (toC H) (realEmbed w₁) ≠ 0; rw [eval_realEmbed]; exact Complex.ofReal_ne_zero.mpr hw₁H
  refine ⟨H, hH_ne, fun w hw => ?_⟩; by_contra hwH
  have hwW : realEmbed w ∈ W := by
    change ev (toC H) (realEmbed w) ≠ 0; rw [eval_realEmbed]; exact Complex.ofReal_ne_zero.mpr hwH
  exact Nat.one_ne_zero (((fiber_real_card_mod_two P Q w₁ (hfin _ hw₁W) hinj).1 hw₁U).symm.trans
    ((congrArg (· % 2) (hcard_eq _ hw₁W _ hwW)).trans
      ((fiber_real_card_mod_two P Q w (hfin _ hwW) hinj).2 hw)))

/-! ### Eliminating finite complements via Brouwer circle degree -/

/-- No continuous injective open map `F : ℝ × ℝ → ℝ × ℝ` has range equal to the complement of a
nonempty finite set `V`. -/
theorem not_homeomorph_compl_finite_nonempty
    {V : Set (ℝ × ℝ)} (hV_fin : V.Finite) (hV_ne : V.Nonempty)
    {F : ℝ × ℝ → ℝ × ℝ} (hF_cont : Continuous F) (hF_inj : Function.Injective F)
    (hF_open : IsOpenMap F) (hF_range : Set.range F = Vᶜ) : False := by
  let e : (ℝ × ℝ) ≃ (Vᶜ : Set (ℝ × ℝ)) :=
    Equiv.ofBijective (fun z => ⟨F z, hF_range ▸ Set.mem_range_self z⟩)
      ⟨fun _ _ h => hF_inj (congrArg Subtype.val h), fun ⟨_, hw⟩ =>
        let ⟨z, hz⟩ := hF_range ▸ hw; ⟨z, Subtype.ext hz⟩⟩
  let h : (ℝ × ℝ) ≃ₜ (Vᶜ : Set (ℝ × ℝ)) :=
    { toEquiv := e, continuous_toFun := hF_cont.subtype_mk _
      continuous_invFun := continuous_def.mpr fun U hU => by
        change IsOpen (e.symm ⁻¹' U)
        rw [show (e.symm ⁻¹' U : Set _) = Subtype.val ⁻¹' (F '' U) by
          ext ⟨w, hw⟩; simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun hm => ⟨e.symm ⟨w, hw⟩, hm, congrArg Subtype.val (e.apply_symm_apply _)⟩,
            fun ⟨z, hzU, hFz⟩ => by
              rwa [show e.symm ⟨w, hw⟩ = z from e.symm_apply_eq.mpr (Subtype.ext hFz.symm)]⟩]
        exact (hF_open U hU).preimage continuous_subtype_val }
  obtain ⟨q₀, hq₀V⟩ := hV_ne
  obtain ⟨r, hr_pos, hr_not⟩ := ((Set.Ioi_infinite (0 : ℝ)).sdiff
    (((hV_fin.subset Set.sdiff_subset).image
      (fun q : ℝ × ℝ => PaperLib.Dynamics.eucNorm (q - q₀))) :
      ((fun q : ℝ × ℝ => PaperLib.Dynamics.eucNorm (q - q₀)) '' (V \ {q₀})).Finite)).nonempty
  rw [Set.mem_Ioi] at hr_pos; let γ : unitInterval → ℝ × ℝ := fun t =>
    (q₀.1 + r * Real.cos (2 * Real.pi * (t : ℝ)), q₀.2 + r * Real.sin (2 * Real.pi * (t : ℝ)))
  have hγ_norm : ∀ t : unitInterval, PaperLib.Dynamics.eucNorm (γ t - q₀) = r := fun t => by
    rw [PaperLib.Dynamics.eucNorm_eq_sqrt, show γ t - q₀ = (r * Real.cos (2 * Real.pi * (t : ℝ)),
        r * Real.sin (2 * Real.pi * (t : ℝ))) from Prod.ext (by simp [γ]) (by simp [γ]),
      show (r * Real.cos (2 * Real.pi * (t : ℝ))) ^ 2 +
        (r * Real.sin (2 * Real.pi * (t : ℝ))) ^ 2 = r ^ 2 by
          nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * (t : ℝ))], Real.sqrt_sq hr_pos.le]
  have hγ_mem : ∀ t : unitInterval, γ t ∈ Vᶜ := fun t hm =>
    hr_not ⟨γ t, ⟨hm, fun h0 => hr_pos.ne <| by
      have h0' : γ t = q₀ := Set.mem_singleton_iff.mp h0; have := hγ_norm t
      rwa [h0', sub_self, PaperLib.Dynamics.eucNorm_eq_zero_iff.mpr rfl] at this⟩, hγ_norm t⟩
  let γt : unitInterval → ℝ × ℝ := fun t => h.symm ⟨γ t, hγ_mem t⟩
  have hγt_cont : Continuous γt :=
    h.symm.continuous.comp ((by fun_prop : Continuous γ).subtype_mk _)
  have hγt_01 : γt 0 = γt 1 := congrArg h.symm (Subtype.ext (Prod.ext (by simp [γ]) (by simp [γ])))
  let H : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun st => Complex.equivRealProdCLM.symm (F ((1 - (st.1 : ℝ)) • γt st.2) - q₀),
      Complex.equivRealProdCLM.symm.continuous.comp ((hF_cont.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (hγt_cont.comp continuous_snd)))).sub continuous_const)⟩
  have hH_ne : ∀ st : unitInterval × unitInterval, H st ≠ 0 := fun st h0 =>
    (hF_range ▸ ⟨_, sub_eq_zero.mp (Complex.equivRealProdCLM.symm.injective
      (by simpa [H] using h0))⟩ : q₀ ∈ Vᶜ) hq₀V
  have hH_0 : ∀ t : unitInterval,
      H (0, t) = (r : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) := fun t => by
    have hFγ : F (γt t) = γ t := congrArg Subtype.val (h.apply_symm_apply ⟨γ t, hγ_mem t⟩)
    change Complex.equivRealProdCLM.symm (F ((1 - (0 : ℝ)) • γt t) - q₀) = _
    rw [sub_zero, one_smul, hFγ, Circle.coe_exp]
    have hce := Complex.exp_ofReal_mul_I_re (2 * Real.pi * (t : ℝ))
    have hsi := Complex.exp_ofReal_mul_I_im (2 * Real.pi * (t : ℝ))
    push_cast at hce hsi; apply Complex.ext <;> simp [γ, hce, hsi]
  let loop₁ : Path (1 : Circle) (1 : Circle) :=
    ⟨⟨fun t => Circle.exp (2 * Real.pi * (t : ℝ)), by fun_prop⟩, by simp, by simp⟩
  let b : Circle :=
    ⟨H (1, 0) / (‖H (1, 0)‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [hH_ne (1, 0)])⟩
  have hdeg_eq : Circle.degree loop₁ = Circle.degree (Path.refl b) :=
    Circle.degree_eq_of_homotopy_div_norm loop₁ (Path.refl b) H hH_ne (fun t => by
        rw [hH_0 t, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Circle.norm_coe, mul_one]; change (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) = _
        rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')])
      (fun t => by
        change (b : ℂ) = H (1, t) / (‖H (1, t)‖ : ℂ); rw [show H (1, t) = H (1, 0) by simp [H]])
      (fun s => by simp [H, hγt_01])
  have hdeg1 : Circle.degree loop₁ = 1 := by
    have hsub := Circle.sub_eq_degree_mul loop₁
      (θ := fun t : unitInterval => 2 * Real.pi * (t : ℝ)) (by fun_prop) (fun _ => rfl)
    simp only [Set.Icc.coe_one, mul_one, Set.Icc.coe_zero, mul_zero, sub_zero] at hsub
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne'
      (by linarith : (Circle.degree loop₁ : ℝ) * (2 * Real.pi) = 1 * (2 * Real.pi))
  have hdeg0 : Circle.degree (Path.refl b) = 0 := by
    obtain ⟨θ, hθ⟩ := Circle.exists_lift (Path.refl b)
    have hsub := Circle.sub_eq_degree_mul (Path.refl b) (θ := fun _ : unitInterval => θ 0)
      continuous_const (fun _ => by simpa using hθ 0)
    rw [sub_self] at hsub
    exact_mod_cast (mul_eq_zero.mp hsub.symm).resolve_right Real.two_pi_pos.ne'
  rw [hdeg1, hdeg0] at hdeg_eq; exact one_ne_zero hdeg_eq

/-! ### Constancy and properness along irreducible complex plane curves -/

private lemma exists_linear_of_irreducible_pderiv_one_eq_zero
    (h : MvPolynomial (Fin 2) ℂ) (hh : Irreducible h) (hd : pderiv 1 h = 0) :
    ∃ (a x₀ : ℂ), a ≠ 0 ∧ h = MvPolynomial.C a * (MvPolynomial.X 0 - MvPolynomial.C x₀) := by
  obtain ⟨f, hf⟩ := natDegree_eq_zero.mp ((derivative_eq_zero
    (p := toPolyPoly ℂ h)).mp (by rw [← toPolyPoly_pderiv_one, hd, map_zero]))
  have hH_irr : Irreducible (toPolyPoly ℂ h) :=
    (MulEquiv.irreducible_iff (toPolyPoly ℂ).toMulEquiv).mpr hh
  have hf_irr : Irreducible f := by
    rw [← hf] at hH_irr; exact ⟨fun hu => hH_irr.not_isUnit (hu.map C), fun _ _ hab =>
      (hH_irr.isUnit_or_isUnit (by rw [hab, map_mul])).imp isUnit_C.mp isUnit_C.mp⟩
  have hf_deg_pos : 0 < f.degree := by
    by_contra hle; obtain ⟨c, hc⟩ := natDegree_eq_zero.mp
      (natDegree_eq_zero_iff_degree_le_zero.mpr (not_lt.mp hle))
    exact hf_irr.not_isUnit (by
      rw [← hc]
      exact (Ne.isUnit fun h0 => hf_irr.ne_zero (by rw [← hc, h0, map_zero])).map C)
  obtain ⟨x₀, hx₀⟩ := Complex.exists_root hf_deg_pos; obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hx₀
  obtain ⟨a, ha_u, ha_eq⟩ := isUnit_iff.mp ((hf_irr.isUnit_or_isUnit hq).resolve_left
    fun hu => (one_ne_zero : (1 : ℕ) ≠ 0) (by
      simpa [natDegree_X_sub_C] using natDegree_eq_zero_of_isUnit hu))
  refine ⟨a, x₀, ha_u.ne_zero, (toPolyPoly ℂ).injective ?_⟩
  rw [← hf, hq, ← ha_eq, map_mul, map_mul, toPolyPoly_C, map_sub, map_sub, toPolyPoly_X_zero,
    toPolyPoly_C, mul_comm]

private lemma infinite_zeroLocus_of_pderiv_one_ne_zero
    (h : MvPolynomial (Fin 2) ℂ) (hh : pderiv 1 h ≠ 0) (B : Set ℂ) (hB : B.Finite) :
    {w : ℂ × ℂ | ev h w = 0 ∧ w.1 ∉ B}.Infinite := by
  let H := toPolyPoly ℂ h; have hk_pos : 0 < H.natDegree := pos_natDegree_toPolyPoly h hh
  have hlc_ne : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 => by simp [h0] at hk_pos)
  let B' : Set ℂ := B ∪ (H.leadingCoeff.roots.toFinset : Set ℂ)
  have hsub : Set.univ \ B' ⊆ Prod.fst '' {w : ℂ × ℂ | ev h w = 0 ∧ w.1 ∉ B} := fun u ⟨_, hu⟩ => by
    have hlc_u : H.leadingCoeff.eval u ≠ 0 := fun h0 => hu (Or.inr (by
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hlc_ne]; exact h0))
    obtain ⟨hdeg_Hu, _, hHu_ne⟩ := natDegree_map_eq_of_lc_ne (evalRingHom u) H hlc_u
    obtain ⟨v, hv⟩ := Complex.exists_root (by
      rw [degree_eq_natDegree hHu_ne, hdeg_Hu]; exact_mod_cast hk_pos)
    exact ⟨(u, v), ⟨by rw [ev, eval_eq_eval_map_toPolyPoly]; exact hv,
      fun hm => hu (Or.inl hm)⟩, rfl⟩
  exact ((Set.infinite_univ.sdiff (hB.union (Finset.finite_toSet _))).mono hsub).of_image Prod.fst

/-- If `h : MvPolynomial (Fin 2) ℂ` is irreducible and divides `J(h, P)`, then `h` divides
`P - C c` for some constant `c : ℂ`. -/
theorem exists_const_dvd_sub_of_dvd_planarJacobian
    (h P : MvPolynomial (Fin 2) ℂ) (hh : Irreducible h)
    (hdvd : h ∣ MvPolynomial.planarJacobian h P) :
    ∃ c : ℂ, h ∣ P - MvPolynomial.C c := by
  by_cases hd1 : pderiv 1 h = 0
  · obtain ⟨a, x₀, ha0, hh_eq⟩ := exists_linear_of_irreducible_pderiv_one_eq_zero h hh hd1
    have hJ : planarJacobian h P = MvPolynomial.C a * pderiv 1 P := by
      have hp0 : pderiv 0 h = MvPolynomial.C a := by
        rw [hh_eq, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, map_sub,
          MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C, sub_zero, smul_eq_mul, mul_one]
      rw [MvPolynomial.planarJacobian_def, hp0, hd1, zero_mul, sub_zero]
    let q : Polynomial ℂ := (toPolyPoly ℂ P).map (evalRingHom x₀)
    obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (derivative_eq_zero.mp
      (eq_zero_of_infinite_isRoot q.derivative <| Set.infinite_univ.mono fun y _ => by
        change q.derivative.eval y = 0
        rw [derivative_map, ← toPolyPoly_pderiv_one, ← eval_eq_eval_map_toPolyPoly]
        obtain ⟨r, hr⟩ := hdvd; have hev := congrArg (MvPolynomial.eval ![x₀, y]) hr
        rw [hJ, map_mul, map_mul, MvPolynomial.eval_C, hh_eq] at hev
        simp only [map_mul, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_X,
          Matrix.cons_val_zero, sub_self, mul_zero, zero_mul] at hev
        exact (mul_eq_zero.mp hev).resolve_left ha0))
    refine ⟨c, ?_⟩; by_contra hndvd
    refine (Set.infinite_range_of_injective (f := fun y : ℂ => (x₀, y))
      fun _ _ heq => congrArg Prod.snd heq)
      ((finite_common_zeros_of_irreducible_not_dvd h (P - MvPolynomial.C c) hh hndvd).subset ?_)
    rintro _ ⟨y, rfl⟩; refine ⟨by rw [hh_eq]; simp, ?_⟩
    rw [map_sub, MvPolynomial.eval_C, eval_eq_eval_map_toPolyPoly]
    change q.eval y - c = 0; rw [← hc, eval_C, sub_self]
  · obtain ⟨B, hB_fin, _, hC_conn, hpderiv⟩ :=
      exists_finite_bad_u_isConnected_complexPlaneCurve h hh hd1 ∅ Set.finite_empty
    let C : Set (ℂ × ℂ) := {w : ℂ × ℂ | ev h w = 0 ∧ w.1 ∉ B}; let f : C → ℂ := fun w => ev P w.1
    have hf_loc : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_eventually_eq]; intro w₀
      obtain ⟨φ, hw₀_src, hw₀_tgt, hφ_eq, hφ_symm_w₀, _⟩ :=
        exists_openPartialHomeomorph_of_pderiv_ne_zero h w₀.1 w₀.2.1 (hpderiv w₀.1 w₀.2.1 w₀.2.2)
      let Φ : ℂ × ℂ → ℂ × ℂ := fun z => (z.1, ev h z); let ψ : ℂ → ℂ × ℂ := fun u => φ.symm (u, 0)
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp
        (((continuous_eval_mvPolynomial (pderiv 1 h)).comp_continuousOn
          (φ.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ hu => hu)).isOpen_inter_preimage
          (φ.open_target.preimage (continuous_id.prodMk continuous_const)) isOpen_ne)
        w₀.1.1 ⟨hw₀_tgt, by change ev (pderiv 1 h) (φ.symm (w₀.1.1, 0)) ≠ 0
                            rw [hφ_symm_w₀]; exact hpderiv w₀.1 w₀.2.1 w₀.2.2⟩
      have hderiv0 : ∀ u ∈ Metric.ball w₀.1.1 r, HasDerivAt (fun t : ℂ => ev P (ψ t)) 0 u := by
        intro u hu; have hu_tgt : (u, (0 : ℂ)) ∈ φ.target := (hball hu).1
        have hb_ne : ev (pderiv 1 h) (ψ u) ≠ 0 := (hball hu).2
        let a := ev (pderiv 0 h) (ψ u); let b := ev (pderiv 1 h) (ψ u)
        have hJ_X0 : ev (planarJacobian (MvPolynomial.X 0) h) (ψ u) ≠ 0 := by
          simpa [ev, MvPolynomial.planarJacobian_def, MvPolynomial.pderiv_X] using hb_ne
        have hΦ_deriv := hasStrictFDerivAt_eval_pair_complex (MvPolynomial.X 0) h (ψ u) hJ_X0
        rw [show (fun z : ℂ × ℂ => (ev (MvPolynomial.X 0) z, ev h z)) = Φ by
          ext z <;> simp [ev, Φ]] at hΦ_deriv
        have hleft : ∀ᶠ p in 𝓝 (u, (0 : ℂ)), Φ (φ.symm p) = p := by
          filter_upwards [φ.open_target.mem_nhds hu_tgt] with p hp
          change ((φ.symm p).1, ev h (φ.symm p)) = p
          rw [← hφ_eq (φ.symm p) (φ.map_target hp), φ.right_inv hp]
        let L := linear2x2EquivComplex (a := ev (pderiv 0 (MvPolynomial.X 0)) (ψ u))
          (b := ev (pderiv 1 (MvPolynomial.X 0)) (ψ u)) (c := a) (d := b)
          (by simpa [ev, MvPolynomial.eval_planarJacobian] using hJ_X0)
        have hψ_deriv : HasDerivAt ψ (L.symm (1, 0)) u := by
          change HasDerivAt (φ.symm ∘ fun t : ℂ => (t, (0 : ℂ)))
            ((L.symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) ((1 : ℂ), (0 : ℂ))) u
          exact (HasStrictFDerivAt.of_local_left_inverse
            (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hu_tgt))
            hΦ_deriv hleft).hasFDerivAt.comp_hasDerivAt u
            ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : ℂ)))
        have hP_d :=
          (hasStrictFDerivAt_eval_mvPolynomial P (ψ u)).hasFDerivAt.comp_hasDerivAt u hψ_deriv
        have hval0 : (ev (pderiv 0 P) (ψ u) • ContinuousLinearMap.fst ℂ ℂ ℂ +
            ev (pderiv 1 P) (ψ u) • ContinuousLinearMap.snd ℂ ℂ ℂ)
            (L.symm (1, 0)) = 0 := by
          have hLs : L.symm (1, 0) = (1, -b⁻¹ * a) := L.injective <| by
            rw [L.apply_symm_apply]
            refine Prod.ext (by simp [L, linear2x2EquivComplex, ev, MvPolynomial.pderiv_X]) ?_
            change (0 : ℂ) = a * 1 + b * (-b⁻¹ * a); linear_combination a * mul_inv_cancel₀ hb_ne
          have hhz : ev h (ψ u) = 0 :=
            congrArg Prod.snd ((hφ_eq (ψ u) (φ.map_target hu_tgt)).symm.trans (φ.right_inv hu_tgt))
          have hJ0 : ev (planarJacobian h P) (ψ u) = 0 := by
            obtain ⟨q, hq⟩ := hdvd; rw [ev, hq, map_mul]; rw [ev] at hhz; rw [hhz, zero_mul]
          rw [ev, MvPolynomial.eval_planarJacobian] at hJ0
          rw [hLs]; simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
          apply mul_left_cancel₀ hb_ne; rw [mul_zero]
          linear_combination -hJ0 - ev (pderiv 1 P) (ψ u) * a * mul_inv_cancel₀ hb_ne
        rwa [hval0] at hP_d
      have hconst_ball : ∀ u ∈ Metric.ball w₀.1.1 r, ev P (ψ u) = ev P w₀.1 := fun u hu => by
        simpa [ψ, hφ_symm_w₀] using (convex_ball w₀.1.1 r).is_const_of_fderivWithin_eq_zero
          (f := fun t : ℂ => ev P (ψ t))
          (fun t ht => (hderiv0 t ht).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [fderivWithin_of_isOpen Metric.isOpen_ball ht, (hderiv0 t ht).hasFDerivAt.fderiv]
            simp) hu (Metric.mem_ball_self hr_pos)
      filter_upwards [((φ.open_source.inter (Metric.isOpen_ball.preimage continuous_fst)).preimage
        continuous_subtype_val).mem_nhds ⟨hw₀_src, Metric.mem_ball_self hr_pos⟩] with w hw
      have hψw : ψ w.1.1 = w.1 := by
        dsimp only [ψ]
        rw [← show φ w.1 = (w.1.1, 0) by rw [hφ_eq w.1 hw.1]; exact Prod.ext rfl w.2.1,
          φ.left_inv hw.1]
      simpa [f, hψw] using hconst_ball w.1.1 hw.2
    obtain ⟨w₀, hw₀⟩ := hC_conn.nonempty
    have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC_conn.isPreconnected
    refine ⟨f ⟨w₀, hw₀⟩, ?_⟩; by_contra hndvd
    refine (infinite_zeroLocus_of_pderiv_one_ne_zero h hd1 B hB_fin)
      ((finite_common_zeros_of_irreducible_not_dvd h (P - MvPolynomial.C (f ⟨w₀, hw₀⟩))
        hh hndvd).subset fun w hw => ⟨hw.1, ?_⟩)
    rw [map_sub, MvPolynomial.eval_C, sub_eq_zero]
    exact hf_loc.apply_eq_of_preconnectedSpace ⟨w, hw⟩ ⟨w₀, hw₀⟩

private lemma exists_finite_bad_u_bdd_fst_on_curve
    (h P : MvPolynomial (Fin 2) ℂ) (hh : Irreducible h)
    (hnc : ∀ c : ℂ, ¬ h ∣ P - MvPolynomial.C c) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ K : Set ℂ, K ⊆ Bᶜ → IsCompact K →
        ∃ M : ℝ, ∀ z : ℂ × ℂ, ev h z = 0 → ev P z ∈ K → ‖z.1‖ ≤ M := by
  classical
  by_cases hd1h : pderiv 1 h = 0
  · obtain ⟨a, x₀, ha0, hh_eq⟩ := exists_linear_of_irreducible_pderiv_one_eq_zero h hh hd1h
    refine ⟨∅, Set.finite_empty, fun _ _ _ => ⟨‖x₀‖, fun z hz _ => ?_⟩⟩
    rw [ev, hh_eq, map_mul, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_X,
      Matrix.cons_val_zero, MvPolynomial.eval_C] at hz
    rw [sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha0)]
  · by_cases hd1P : pderiv 1 P = 0
    · obtain ⟨p, hp⟩ := natDegree_eq_zero.mp ((derivative_eq_zero
        (p := toPolyPoly ℂ P)).mp (by rw [← toPolyPoly_pderiv_one, hd1P, map_zero]))
      have hp_pos : 0 < p.natDegree := by
        by_contra h0; obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
        exact hnc c (by
          rw [show P = MvPolynomial.C c from
            (toPolyPoly ℂ).injective (by rw [← hp, ← hc, toPolyPoly_C]), sub_self]
          exact dvd_zero h)
      have hlc_ne : p.leadingCoeff ≠ 0 :=
        leadingCoeff_ne_zero.mpr (fun h0 => by simp [h0] at hp_pos)
      refine ⟨∅, Set.finite_empty, fun K _ hK => ?_⟩
      obtain ⟨M, hM⟩ := cauchy_bound_on_compact hK p.natDegree (fun u => p - C u)
        (fun j u => p.coeff j - if j = 0 then u else 0)
        (fun j => by by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte] <;> fun_prop)
        (fun _ _ => by simpa [hp_pos.ne'] using hlc_ne)
        (fun _ _ => by
          rw [natDegree_sub_eq_left_of_natDegree_lt]; rw [natDegree_C]; exact hp_pos)
        (fun _ _ j _ => by
          rw [coeff_sub]; by_cases hj : j = 0 <;> simp [hj, coeff_C_of_ne_zero])
      refine ⟨M, fun z _ hzP => hM _ hzP z.1 ?_⟩
      have h1 := eval_eq_eval_map_toPolyPoly P z.1 z.2
      rw [← hp, map_C, eval_C] at h1; simp [ev, h1]
    · let A := Polynomial (Polynomial ℂ)
      let lift : Polynomial ℂ →+* A := mapRingHom C
      let Hy : Polynomial A := (toPolyPoly ℂ h).map lift
      let Qy : Polynomial A := (toPolyPoly ℂ P).map lift - C (C X)
      have hlift_inj : Function.Injective lift := map_injective C C_injective
      have hdegH_pos : 0 < (toPolyPoly ℂ h).natDegree := pos_natDegree_toPolyPoly h hd1h
      have hdegP_pos : 0 < (toPolyPoly ℂ P).natDegree := pos_natDegree_toPolyPoly P hd1P
      have hHy_deg : Hy.natDegree = (toPolyPoly ℂ h).natDegree :=
        natDegree_map_eq_of_injective hlift_inj _
      have hQy_deg : Qy.natDegree = (toPolyPoly ℂ P).natDegree := by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · exact natDegree_map_eq_of_injective hlift_inj _
        · rw [natDegree_C, natDegree_map_eq_of_injective hlift_inj]
          exact hdegP_pos
      have hmap_lift : ∀ u : ℂ, (mapRingHom (evalRingHom u)).comp lift =
            RingHom.id (Polynomial ℂ) := fun u =>
        ringHom_ext' (RingHom.ext fun c => by
            change ((C c).map C).map (evalRingHom u) = C c; simp)
          (by change (X.map C).map (evalRingHom u) = X
              simp)
      let res : A := Hy.resultant Qy; have hres_ne : res ≠ 0 := by
        let ev0 : A →+* Polynomial ℂ := mapRingHom (evalRingHom (0 : ℂ))
        have hHy0 : Hy.map ev0 = toPolyPoly ℂ h := by
          dsimp only [Hy]; rw [Polynomial.map_map, hmap_lift 0, Polynomial.map_id]
        have hQy0 : Qy.map ev0 = toPolyPoly ℂ P := by
          dsimp only [Qy]
          rw [Polynomial.map_sub, Polynomial.map_map, hmap_lift 0, Polynomial.map_id, map_C,
            show ev0 (C X) = 0 by change (C X).map (evalRingHom (0 : ℂ)) = 0; simp,
            map_zero, sub_zero]
        have hndvd0 : ¬ toPolyPoly ℂ h ∣ toPolyPoly ℂ P := fun ⟨r, hr⟩ =>
          hnc 0 ⟨(toPolyPoly ℂ).symm r, (toPolyPoly ℂ).injective (by simpa using hr)⟩
        intro h0
        apply resultant_ne_zero_of_irreducible_not_dvd
          ((MulEquiv.irreducible_iff (toPolyPoly ℂ).toMulEquiv).mpr hh) hdegH_pos hndvd0
        change (toPolyPoly ℂ h).resultant (toPolyPoly ℂ P)
          (toPolyPoly ℂ h).natDegree (toPolyPoly ℂ P).natDegree = 0
        rw [← hHy_deg, ← hQy_deg, ← hHy0, ← hQy0, resultant_map_map]
        change ev0 res = 0; rw [h0, map_zero]
      obtain ⟨_, _, -, -, hbez⟩ :=
        exists_mul_add_mul_eq_C_resultant Hy Qy le_rfl le_rfl (Or.inl (by omega))
      have hres_van : ∀ z : ℂ × ℂ, ev h z = 0 →
          (res.map (evalRingHom (ev P z))).eval z.1 = 0 := fun z hz => by
        let u := ev P z; let evxu : A →+* ℂ := (evalRingHom z.1).comp (mapRingHom (evalRingHom u))
        have hevxu_lift : evxu.comp lift = evalRingHom z.1 := by
          rw [RingHom.comp_assoc, hmap_lift u, RingHom.comp_id]
        have hHy_ev : (Hy.map evxu).eval z.2 = 0 := by
          dsimp only [Hy]; rw [Polynomial.map_map, hevxu_lift, ← eval_eq_eval_map_toPolyPoly]
          exact hz
        have hQy_ev : (Qy.map evxu).eval z.2 = 0 := by
          dsimp only [Qy]
          rw [Polynomial.map_sub, Polynomial.map_map, hevxu_lift, map_C,
            show evxu (C X) = u by change ((C X).map (evalRingHom u)).eval z.1 = u; simp,
            eval_sub, eval_C, ← eval_eq_eval_map_toPolyPoly, sub_self]
        have hmap := congrArg (fun F => (F.map evxu).eval z.2) hbez
        simp only [Polynomial.map_add, Polynomial.map_mul, map_C, eval_add,
          eval_mul, eval_C, hHy_ev, hQy_ev, zero_mul, add_zero] at hmap
        exact hmap.symm
      have hres_deg_pos : 0 < res.natDegree := by
        by_contra h0; obtain ⟨r, hr⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
        have hr_ne : r ≠ 0 := fun hz => hres_ne (by rw [← hr, hz, map_zero])
        refine (infinite_zeroLocus_of_pderiv_one_ne_zero h hd1h ∅ Set.finite_empty)
          (((Finset.finite_toSet r.roots.toFinset).biUnion fun c _ =>
            finite_common_zeros_of_irreducible_not_dvd h (P - MvPolynomial.C c) hh
              (hnc c)).subset fun w hw => ?_)
        have hv := hres_van w hw.1; rw [← hr, map_C, eval_C] at hv; exact Set.mem_biUnion (by
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hr_ne]; exact hv)
          ⟨hw.1, by simp [ev]⟩
      let L : Polynomial ℂ := res.leadingCoeff
      have hL_ne : L ≠ 0 := leadingCoeff_ne_zero.mpr hres_ne
      refine ⟨(L.roots.toFinset : Set ℂ), Finset.finite_toSet _, fun K hKB hK => ?_⟩
      have hLu_ne : ∀ u ∈ K, L.eval u ≠ 0 := fun u hu h0 =>
        hKB hu (by rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hL_ne]; exact h0)
      obtain ⟨M, hM⟩ := cauchy_bound_on_compact hK res.natDegree
        (fun u => res.map (evalRingHom u))
        (fun j u => (res.coeff j).eval u) (fun j => (res.coeff j).continuous) hLu_ne
        (fun u hu => (natDegree_map_eq_of_lc_ne (evalRingHom u) res (hLu_ne u hu)).1)
        (fun u _ j _ => by rw [coeff_map]; rfl)
      exact ⟨M, fun z hzh hzP => hM _ hzP z.1 (hres_van z hzh)⟩

/-- Along an irreducible complex plane curve `Z(h)` on which `P` is nonconstant
(`∀ c, ¬ h ∣ P - C c`), `P` is proper away from a finite bad set `B ⊆ ℂ`. -/
theorem exists_finite_bad_u_proper_on_curve (h P : MvPolynomial (Fin 2) ℂ) (hh : Irreducible h)
    (hnc : ∀ c : ℂ, ¬ h ∣ P - MvPolynomial.C c) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ K : Set ℂ, K ⊆ Bᶜ → IsCompact K →
        IsCompact {z : ℂ × ℂ | MvPolynomial.eval ![z.1, z.2] h = 0 ∧
          MvPolynomial.eval ![z.1, z.2] P ∈ K} := by
  obtain ⟨Bx, hBx_fin, hBx⟩ := exists_finite_bad_u_bdd_fst_on_curve h P hh hnc
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1; let sw := MvPolynomial.renameEquiv ℂ e
  obtain ⟨By, hBy_fin, hBy⟩ := exists_finite_bad_u_bdd_fst_on_curve (sw h) (sw P)
    ((MulEquiv.irreducible_iff sw.toMulEquiv).mpr hh)
    (fun c ⟨r, hr⟩ => hnc c ⟨sw.symm r, sw.injective (by simpa [map_sub, map_mul, sw] using hr)⟩)
  refine ⟨Bx ∪ By, hBx_fin.union hBy_fin, fun K hKB hK => ?_⟩
  obtain ⟨Mx, hMx⟩ := hBx K (fun u hu hm => hKB hu (Or.inl hm)) hK
  obtain ⟨My, hMy⟩ := hBy K (fun u hu hm => hKB hu (Or.inr hm)) hK
  refine (isCompact_closedBall (0 : ℂ × ℂ) (max Mx My)).of_isClosed_subset
    ((isClosed_eq (continuous_eval_mvPolynomial h) continuous_const).inter
      (hK.isClosed.preimage (continuous_eval_mvPolynomial P))) fun z hz => ?_
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  have hcomp : ![z.2, z.1] ∘ e = ![z.1, z.2] := by funext i; fin_cases i <;> rfl
  exact ⟨(hMx z hz.1 hz.2).trans (le_max_left _ _), (hMy (z.2, z.1)
      (by change MvPolynomial.eval ![z.2, z.1] (rename e h) = 0
          rw [MvPolynomial.eval_rename, hcomp]; exact hz.1)
      (by change MvPolynomial.eval ![z.2, z.1] (rename e P) ∈ K
          rw [MvPolynomial.eval_rename, hcomp]; exact hz.2)).trans (le_max_right _ _)⟩

/-! ### Parity obstruction on irreducible real algebraic curves -/

private lemma exists_irreducible_factors_mvPoly {K : Type*} [Field K]
    (G : MvPolynomial (Fin 2) K) (hG : G ≠ 0) :
    ∃ hs : Finset (MvPolynomial (Fin 2) K), (∀ h ∈ hs, Irreducible h ∧ h ∣ G) ∧
      (∀ h₁ ∈ hs, ∀ h₂ ∈ hs, h₁ ≠ h₂ → ¬ h₁ ∣ h₂) ∧
      (∀ z : K × K, ev G z = 0 → ∃ h ∈ hs, ev h z = 0) := by
  classical
  let e := toPolyPoly K; have hG' : e G ≠ 0 := (map_ne_zero_iff _ e.injective).mpr hG
  let fs := UniqueFactorizationMonoid.factors (e G)
  let as : Finset (Associates (Polynomial (Polynomial K))) := (fs.map Associates.mk).toFinset
  let rep : Associates (Polynomial (Polynomial K)) → MvPolynomial (Fin 2) K :=
    fun a => e.symm (Quotient.out a)
  have hrep_ass : ∀ a ∈ as, ∃ q ∈ fs, Associated (Quotient.out a) q := fun a ha => by
    obtain ⟨q, hq, hqa⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp ha)
    exact ⟨q, hq, Associates.mk_eq_mk_iff_associated.mp ((Quotient.out_eq a).trans hqa.symm)⟩
  refine ⟨as.image rep, ?_, ?_, ?_⟩
  · intro h hh; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨q, hq, hass⟩ := hrep_ass a ha; obtain ⟨r, hr⟩ := dvd_trans hass.dvd
      (dvd_trans (Multiset.dvd_prod hq) (UniqueFactorizationMonoid.factors_prod hG').dvd)
    exact ⟨(MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr
        (hass.symm.irreducible_iff.mp (UniqueFactorizationMonoid.irreducible_of_factor q hq)),
      ⟨e.symm r, by simpa [rep, ← map_mul] using congrArg e.symm hr⟩⟩
  · intro h₁ hh₁ h₂ hh₂ hne ⟨r, hr⟩
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hh₁
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hh₂
    obtain ⟨q₁, hq₁, hass₁⟩ := hrep_ass a₁ ha₁; obtain ⟨q₂, hq₂, hass₂⟩ := hrep_ass a₂ ha₂
    have hirr₁ := (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr
      (hass₁.symm.irreducible_iff.mp (UniqueFactorizationMonoid.irreducible_of_factor q₁ hq₁))
    have hirr₂ := (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr
      (hass₂.symm.irreducible_iff.mp (UniqueFactorizationMonoid.irreducible_of_factor q₂ hq₂))
    have hr_u : IsUnit r := (hirr₂.isUnit_or_isUnit hr).resolve_left hirr₁.not_isUnit
    have hass : Associated (Quotient.out a₁) (Quotient.out a₂) :=
      (by simpa [rep, map_mul] using congrArg e hr : Quotient.out a₂ = Quotient.out a₁ * e r) ▸
        associated_mul_unit_right _ _ (hr_u.map e.toMonoidHom)
    exact hne (congrArg rep (by
      rw [← Quotient.out_eq a₁, ← Quotient.out_eq a₂]
      exact Associates.mk_eq_mk_iff_associated.mpr hass))
  · intro z hz; obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hG'
    have hev_G : ev (e.symm fs.prod) z = 0 := by
      rw [ev, ← show e.symm fs.prod * e.symm (u : Polynomial (Polynomial K)) = G by
        simpa [map_mul] using congrArg e.symm hu, map_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_right
        ((u.isUnit.map e.symm.toMonoidHom).map (MvPolynomial.eval ![z.1, z.2])).ne_zero
    rw [ev, map_multiset_prod e.symm fs, map_multiset_prod] at hev_G
    obtain ⟨h₀, hh₀, hh₀0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hev_G)
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hh₀; let a := Associates.mk q
    obtain ⟨v, hv⟩ := Associates.mk_eq_mk_iff_associated.mp (Quotient.out_eq a).symm
    refine ⟨rep a, Finset.mem_image_of_mem rep
      (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨q, hq, rfl⟩)), ?_⟩
    have := congrArg (fun p => ev (e.symm p) z) hv
    rw [ev, map_mul, map_mul, hh₀0, zero_mul] at this; exact this.symm

private lemma exists_pderiv_ne_zero_of_irreducible {K : Type*} [Field K] [CharZero K]
    (g : MvPolynomial (Fin 2) K) (hg : Irreducible g) :
    pderiv 0 g ≠ 0 ∨ pderiv 1 g ≠ 0 := by
  by_contra hboth; push Not at hboth
  obtain ⟨f, hf⟩ := natDegree_eq_zero.mp ((derivative_eq_zero
    (p := toPolyPoly K g)).mp (by rw [← toPolyPoly_pderiv_one, hboth.2, map_zero]))
  have hto_eval₂ : ∀ p : Polynomial K,
      toPolyPoly K (eval₂ MvPolynomial.C (MvPolynomial.X 0) p) = C p := by
    intro p; induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [eval₂_add, map_add, map_add, ha, hb]
    | monomial n a => simp [toPolyPoly_C, toPolyPoly_X_zero, ← C_mul_X_pow_eq_monomial]
  have hsw_eval₂ : ∀ p : Polynomial K, toPolyPoly K (rename (Equiv.swap (0 : Fin 2) 1)
        (eval₂ MvPolynomial.C (MvPolynomial.X 0) p)) = p.map C := by
    intro p; induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [eval₂_add, map_add, map_add, Polynomial.map_add, ha, hb]
    | monomial n a =>
      simp [toPolyPoly_C, toPolyPoly_X_one, Equiv.swap_apply_left, ← C_mul_X_pow_eq_monomial]
  have hf_der : (f.map C).derivative = 0 := by
    rw [← hsw_eval₂ f, ← show g = eval₂ MvPolynomial.C (MvPolynomial.X 0) f from
      (toPolyPoly K).injective (by rw [← hf, hto_eval₂]), ← toPolyPoly_pderiv_one,
      pderiv_one_rename_swap, hboth.1, map_zero, map_zero]
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp <| by
    have h0 := derivative_eq_zero.mp hf_der; rwa [natDegree_map_eq_of_injective C_injective] at h0
  have hg_c : g = MvPolynomial.C c := (toPolyPoly K).injective (by rw [← hf, ← hc, toPolyPoly_C])
  exact hg.not_isUnit (by
    rw [hg_c]
    exact (Ne.isUnit fun h0 => hg.ne_zero (by rw [hg_c, h0, map_zero])).map MvPolynomial.C)

private lemma finite_range_inter_realCurve_of_pderiv_one_ne_zero (P Q : MvPolynomial (Fin 2) ℝ)
    (hinj : Function.Injective (fun z : ℝ × ℝ => (ev P z, ev Q z)))
    (hopen : (interior (Set.range (fun z : ℝ × ℝ => (ev P z, ev Q z)))).Nonempty)
    (g : MvPolynomial (Fin 2) ℝ) (hg : Irreducible g) (hpd1 : pderiv 1 g ≠ 0)
    (hinf : ((Set.range (fun z : ℝ × ℝ => (ev P z, ev Q z)))ᶜ ∩
      {w : ℝ × ℝ | ev g w = 0}).Infinite) :
    (Set.range (fun z : ℝ × ℝ => (ev P z, ev Q z)) ∩ {w : ℝ × ℝ | ev g w = 0}).Finite := by
  classical
  let ι := algebraMap ℝ ℂ; let PC := toC P; let QC := toC Q; let gC := toC g
  let FC : ℂ × ℂ → ℂ × ℂ := fun z => (ev PC z, ev QC z); have hgC_irr : Irreducible gC :=
    irreducible_map_real_to_complex_of_infinite_zeros g hg (hinf.mono Set.inter_subset_right)
  have hgC_pd1 : pderiv 1 gC ≠ 0 := by rw [← map_pderiv_fin2]; exact toC_ne_zero hpd1
  let G : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval ![PC, QC] gC
  have hG_ne : G ≠ 0 := fun h0 => hg.ne_zero <|
    eq_zero_of_eval_eq_zero_on_open g isOpen_interior hopen fun _ hw => by
      obtain ⟨z, rfl⟩ := interior_subset hw
      have hGr : MvPolynomial.aeval ![P, Q] g = 0 :=
        MvPolynomial.map_injective ι Complex.ofReal_injective
          (by rw [map_zero, map_aeval_fin2]; exact h0)
      rw [eval_aeval_fin2, hGr, ev, map_zero]
  obtain ⟨hs, hhs_irr, hhs_ndvd, hhs_cov⟩ := exists_irreducible_factors_mvPoly G hG_ne
  let Ivert := hs.filter (fun h => ∃ c : ℂ, h ∣ PC - MvPolynomial.C c)
  let Idom := hs.filter (fun h => ∀ c : ℂ, ¬ h ∣ PC - MvPolynomial.C c)
  let B_of : ∀ h ∈ Idom, Set ℂ := fun h hh =>
    (exists_finite_bad_u_proper_on_curve h PC (hhs_irr h (Finset.mem_filter.mp hh).1).1
      (Finset.mem_filter.mp hh).2).choose
  have hB_spec : ∀ (h) (hh : h ∈ Idom), (B_of h hh).Finite ∧ ∀ K ⊆ (B_of h hh)ᶜ, IsCompact K →
      IsCompact {z : ℂ × ℂ | ev h z = 0 ∧ ev PC z ∈ K} := fun h hh =>
    (exists_finite_bad_u_proper_on_curve h PC (hhs_irr h (Finset.mem_filter.mp hh).1).1
      (Finset.mem_filter.mp hh).2).choose_spec
  let T₁ : Set ℂ :=
    ⋃ h ∈ (Ivert : Set (MvPolynomial (Fin 2) ℂ)), {c : ℂ | h ∣ PC - MvPolynomial.C c}
  let T₂ : Set ℂ := ⋃ (h) (hh : h ∈ Idom), B_of h hh
  let T₃ : Set ℂ := ⋃ h ∈ (Idom : Set (MvPolynomial (Fin 2) ℂ)),
    ev PC '' {z | ev h z = 0 ∧ ev (planarJacobian h PC) z = 0}
  let T₄ : Set ℂ := ⋃ h₁ ∈ (hs : Set (MvPolynomial (Fin 2) ℂ)),
    ⋃ h₂ ∈ (hs.erase h₁ : Set (MvPolynomial (Fin 2) ℂ)), ev PC '' {z | ev h₁ z = 0 ∧ ev h₂ z = 0}
  have hT_fin : (T₁ ∪ T₂ ∪ T₃ ∪ T₄).Finite := by
    have h1 : T₁.Finite := (Finset.finite_toSet Ivert).biUnion fun h hh => by
      obtain ⟨c₀, hc₀⟩ := (Finset.mem_filter.mp hh).2
      refine (Set.finite_singleton c₀).subset fun c (hc : h ∣ PC - MvPolynomial.C c) => ?_
      rw [Set.mem_singleton_iff]; by_contra hne
      have hd : h ∣ MvPolynomial.C (c₀ - c) := by
        rw [show MvPolynomial.C (c₀ - c) = (PC - MvPolynomial.C c) - (PC - MvPolynomial.C c₀) by
          rw [map_sub]; ring]; exact dvd_sub hc hc₀
      exact (hhs_irr h (Finset.mem_filter.mp hh).1).1.not_isUnit
        (isUnit_of_dvd_unit hd ((Ne.isUnit (sub_ne_zero.mpr (Ne.symm hne))).map MvPolynomial.C))
    refine ((h1.union (by
        rw [show T₂ = ⋃ p : {h // h ∈ Idom}, B_of p.1 p.2 by ext u; simp [T₂]]
        exact Set.finite_iUnion fun p => (hB_spec p.1 p.2).1)).union
      ((Finset.finite_toSet Idom).biUnion fun h hh =>
        (finite_common_zeros_of_irreducible_not_dvd h _ (hhs_irr h (Finset.mem_filter.mp hh).1).1
          fun hd => by
            obtain ⟨c, hc⟩ := exists_const_dvd_sub_of_dvd_planarJacobian h PC
              (hhs_irr h (Finset.mem_filter.mp hh).1).1 hd
            exact (Finset.mem_filter.mp hh).2 c hc).image _)).union
      ((Finset.finite_toSet hs).biUnion fun h₁ hh₁ =>
        (Finset.finite_toSet (hs.erase h₁)).biUnion fun h₂ hh₂ =>
          (finite_common_zeros_of_irreducible_not_dvd h₁ h₂ (hhs_irr h₁ hh₁).1
            (hhs_ndvd h₁ hh₁ h₂ (Finset.mem_erase.mp hh₂).2
              (Finset.mem_erase.mp hh₂).1.symm)).image _)
  obtain ⟨B, hB_fin, hTB, hC_conn, hpderiv_gC⟩ :=
    exists_finite_bad_u_isConnected_complexPlaneCurve gC hgC_irr hgC_pd1 (T₁ ∪ T₂ ∪ T₃ ∪ T₄) hT_fin
  let C : Set (ℂ × ℂ) := {w : ℂ × ℂ | ev gC w = 0 ∧ w.1 ∉ B}
  have : LocallyCompactSpace C :=
    ((isClosed_eq (continuous_eval_mvPolynomial gC) continuous_const).isLocallyClosed.inter
      ((hB_fin.isClosed.isOpen_compl).preimage continuous_fst).isLocallyClosed).locallyCompactSpace
  have hFC_cont : Continuous FC :=
    (continuous_eval_mvPolynomial PC).prodMk (continuous_eval_mvPolynomial QC)
  have hmem_Idom : ∀ z : ℂ × ℂ, FC z ∈ C →
      ∃ h ∈ Idom, ev h z = 0 ∧ ∀ h' ∈ hs.erase h, ev h' z ≠ 0 := fun z hzC => by
    have hGz : ev G z = 0 := by
      change ev (MvPolynomial.aeval ![PC, QC] gC) z = 0; rw [← eval_aeval_fin2]; exact hzC.1
    obtain ⟨h, hh_hs, hzh⟩ := hhs_cov z hGz
    have hh_dom : h ∈ Idom := Finset.mem_filter.mpr ⟨hh_hs, fun c hc => by
      have ⟨q, hq⟩ := hc; have hPc : ev PC z = c := sub_eq_zero.mp <| by
        have := congrArg (MvPolynomial.eval ![z.1, z.2]) hq
        rw [ev] at hzh; rwa [map_sub, MvPolynomial.eval_C, map_mul, hzh, zero_mul] at this
      exact hzC.2 (hTB (Or.inl (Or.inl (Or.inl
        (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hh_hs, c, hc⟩)
          (by change h ∣ PC - MvPolynomial.C (ev PC z); rwa [hPc]))))))⟩
    exact ⟨h, hh_dom, hzh, fun h' hh' hzh' => hzC.2 (hTB (Or.inr
      (Set.mem_biUnion hh_hs (Set.mem_biUnion hh' ⟨z, ⟨hzh, hzh'⟩, rfl⟩))))⟩
  let X : Set (ℂ × ℂ) := {z : ℂ × ℂ | FC z ∈ C}; let f : X → C := fun z => ⟨FC z.1, z.2⟩
  have hprop : ∀ K ⊆ (Set.univ : Set C), IsCompact K → IsCompact (f ⁻¹' K) := fun K _ hK => by
    let K' : Set (ℂ × ℂ) := Subtype.val '' K
    have hK'_c : IsCompact K' := hK.image continuous_subtype_val
    have hunion_c : IsCompact (⋃ (h) (hh : h ∈ Idom),
        {z : ℂ × ℂ | ev h z = 0 ∧ ev PC z ∈ Prod.fst '' K'}) := by
      have hEqU : (⋃ (h) (hh : h ∈ Idom), {z : ℂ × ℂ | ev h z = 0 ∧ ev PC z ∈ Prod.fst '' K'}) =
          ⋃ p : {h // h ∈ Idom}, {z : ℂ × ℂ | ev p.1 z = 0 ∧ ev PC z ∈ Prod.fst '' K'} := by
        ext z; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
      rw [hEqU]; refine isCompact_iUnion fun p => (hB_spec p.1 p.2).2 (Prod.fst '' K') ?_
        (hK'_c.image continuous_fst)
      rintro _ ⟨_, ⟨w, _, rfl⟩, rfl⟩ hm
      exact w.2.2 (hTB (Or.inl (Or.inl (Or.inr
        (Set.mem_iUnion.mpr ⟨p.1, Set.mem_iUnion.mpr ⟨p.2, hm⟩⟩)))))
    have hval_img : Subtype.val '' (f ⁻¹' K) = {z : ℂ × ℂ | FC z ∈ K'} := by
      ext z; simp only [Set.mem_image, Set.mem_preimage, K']
      refine ⟨fun ⟨⟨_, hzC⟩, hm, rfl⟩ => ⟨⟨FC z, hzC⟩, hm, rfl⟩,
        fun ⟨w, hwK, hwEq⟩ => ⟨⟨z, by change FC z ∈ C; rw [← hwEq]; exact w.2⟩, ?_, rfl⟩⟩
      have hEq : (⟨FC z, by rw [← hwEq]; exact w.2⟩ : C) = w := Subtype.ext hwEq.symm
      change (⟨FC z, by rw [← hwEq]; exact w.2⟩ : C) ∈ K; rwa [hEq]
    refine Topology.IsInducing.subtypeVal.isCompact_iff.mpr <| hval_img ▸
      hunion_c.of_isClosed_subset (hK'_c.isClosed.preimage hFC_cont) fun z ⟨w, hwK, hwEq⟩ => ?_
    obtain ⟨h, hh, hzh, _⟩ := hmem_Idom z (by rw [← hwEq]; exact w.2)
    exact Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨hh, hzh, ⟨FC z, ⟨w, hwK, hwEq⟩, rfl⟩⟩⟩
  have hloc : IsLocalHomeomorphOn f (f ⁻¹' Set.univ) := fun z₀ _ => by
    let w₀ : C := f z₀; obtain ⟨h, hh, hzh₀, hother⟩ := hmem_Idom z₀.1 z₀.2
    have hJhP : ev (planarJacobian h PC) z₀.1 ≠ 0 :=
      fun h0 => w₀.2.2 (hTB (Or.inl (Or.inr (Set.mem_biUnion hh ⟨z₀.1, ⟨hzh₀, h0⟩, rfl⟩))))
    let Φ : ℂ × ℂ → ℂ × ℂ := fun z => (ev h z, ev PC z)
    have hΦ_d := hasStrictFDerivAt_eval_pair_complex h PC z₀.1 hJhP
    let φ := hΦ_d.toOpenPartialHomeomorph Φ; have hΦz₀ : Φ z₀.1 = (0, w₀.1.1) := Prod.ext hzh₀ rfl
    have hφ_symm_z₀ : φ.symm (0, w₀.1.1) = z₀.1 :=
      hΦz₀ ▸ φ.left_inv hΦ_d.mem_toOpenPartialHomeomorph_source
    obtain ⟨ψ, hw₀_src, hu₀0_tgt, hψ_eq, _, _⟩ :=
      exists_openPartialHomeomorph_of_pderiv_ne_zero gC w₀.1 w₀.2.1 (hpderiv_gC w₀.1 w₀.2.1 w₀.2.2)
    let O : Set (ℂ × ℂ) := ⋂ h' ∈ (hs.erase h : Set (MvPolynomial (Fin 2) ℂ)),
      {z : ℂ × ℂ | ev h' z ≠ 0}
    have hO_open : IsOpen O := (Finset.finite_toSet _).isOpen_biInter fun h' _ =>
      isOpen_ne_fun (continuous_eval_mvPolynomial h') continuous_const
    have hz₀_O : z₀.1 ∈ O := Set.mem_iInter₂.mpr hother
    have hO_eq_h : ∀ z : ℂ × ℂ, z ∈ O → FC z ∈ C → ev h z = 0 := fun z hzO hzC => by
      have hGz : ev G z = 0 := by
        change ev (MvPolynomial.aeval ![PC, QC] gC) z = 0; rw [← eval_aeval_fin2]; exact hzC.1
      obtain ⟨h', hh', hzh'⟩ := hhs_cov z hGz; by_cases heq : h' = h
      · exact heq ▸ hzh'
      · exact False.elim (Set.mem_iInter₂.mp hzO h' (Finset.mem_erase.mpr ⟨heq, hh'⟩) hzh')
    let W₀ : Set ℂ := {u : ℂ | u ∉ B ∧ ((0 : ℂ), u) ∈ φ.target ∧ (u, (0 : ℂ)) ∈ ψ.target ∧
      φ.symm (0, u) ∈ O ∧ FC (φ.symm (0, u)) ∈ ψ.source}
    have hW₀_open : IsOpen W₀ := by
      have h2O : IsOpen ({u : ℂ | ((0 : ℂ), u) ∈ φ.target} ∩
          (fun u : ℂ => φ.symm (0, u)) ⁻¹' (O ∩ FC ⁻¹' ψ.source)) :=
        (φ.continuousOn_symm.comp (s := {u : ℂ | ((0 : ℂ), u) ∈ φ.target})
          (continuous_const.prodMk continuous_id).continuousOn fun _ hu => hu).isOpen_inter_preimage
          (φ.open_target.preimage (continuous_const.prodMk continuous_id))
          (hO_open.inter (ψ.open_source.preimage hFC_cont))
      rw [show W₀ = {u : ℂ | u ∉ B} ∩ ({u : ℂ | ((0 : ℂ), u) ∈ φ.target} ∩
          (fun u : ℂ => φ.symm (0, u)) ⁻¹' (O ∩ FC ⁻¹' ψ.source)) ∩
          {u : ℂ | (u, (0 : ℂ)) ∈ ψ.target} by ext u; simp [W₀]; tauto]
      exact (hB_fin.isClosed.isOpen_compl.inter h2O).inter
        (ψ.open_target.preimage (continuous_id.prodMk continuous_const))
    have hmagic : ∀ u ∈ W₀, FC (φ.symm (0, u)) = ψ.symm (u, 0) := fun u hu => by
      have hΦeq : Φ (φ.symm (0, u)) = (0, u) := φ.right_inv hu.2.1
      have hzh : ev h (φ.symm (0, u)) = 0 := congrArg Prod.fst hΦeq
      have hg_val : ev gC (FC (φ.symm (0, u))) = 0 := by
        rw [eval_aeval_fin2]; change ev G (φ.symm (0, u)) = 0
        obtain ⟨q, hq⟩ := (hhs_irr h (Finset.mem_filter.mp hh).1).2
        rw [ev, hq, map_mul]; rw [ev] at hzh; rw [hzh, zero_mul]
      have hψF : ψ (FC (φ.symm (0, u))) = (u, 0) := by
        rw [hψ_eq _ hu.2.2.2.2]; exact Prod.ext (congrArg Prod.snd hΦeq) hg_val
      rw [← hψF, ψ.left_inv hu.2.2.2.2]
    let U : Set X := {z : X | z.1 ∈ φ.source ∧ z.1 ∈ O ∧ FC z.1 ∈ ψ.source ∧ (FC z.1).1 ∈ W₀}
    let V : Set C := {w : C | w.1 ∈ ψ.source ∧ w.1.1 ∈ W₀}
    have hF_of_V : ∀ w : C, w ∈ V → FC (φ.symm (0, w.1.1)) = w.1 := fun w hw => by
      rw [hmagic w.1.1 hw.2,
        ← show ψ w.1 = (w.1.1, 0) by rw [hψ_eq w.1 hw.1]; exact Prod.ext rfl w.2.1,
        ψ.left_inv hw.1]
    let inv : C → X := fun w => if hw : w ∈ V then
      ⟨φ.symm (0, w.1.1), by change FC (φ.symm (0, w.1.1)) ∈ C; rw [hF_of_V w hw]; exact w.2⟩
      else z₀
    have hinv_cont : ContinuousOn inv V := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hbase : Continuous (fun w : V => φ.symm (0, w.1.1.1)) :=
        continuousOn_iff_continuous_domRestrict.mp (φ.continuousOn_symm.comp
          (continuous_const.prodMk (continuous_fst.comp continuous_subtype_val)).continuousOn
          fun (w : C) (hw : w ∈ V) => hw.2.2.1)
      have hval : Continuous (fun w : V => (inv w.1).1) := hbase.congr fun w => by simp [inv, w.2]
      exact hval.subtype_mk _
    let e_loc : OpenPartialHomeomorph X C :=
      { toFun := f, invFun := inv, source := U, target := V
        map_source' := fun _ hz => ⟨hz.2.2.1, hz.2.2.2⟩
        map_target' := fun w hw => by
          change (inv w).1 ∈ φ.source ∧ (inv w).1 ∈ O ∧ FC (inv w).1 ∈ ψ.source ∧
            (FC (inv w).1).1 ∈ W₀
          simp only [inv, hw, ↓reduceDIte]; rw [hF_of_V w hw]
          exact ⟨φ.map_target hw.2.2.1, hw.2.2.2.2.1, hw.1, hw.2⟩
        left_inv' := fun z hz => Subtype.ext <| by
          have hfzV : f z ∈ V := ⟨hz.2.2.1, hz.2.2.2⟩; simp only [inv, hfzV, ↓reduceDIte]
          rw [← show Φ z.1 = (0, (f z).1.1) from Prod.ext (hO_eq_h z.1 hz.2.1 z.2) rfl]
          exact φ.left_inv hz.1
        right_inv' := fun w hw => Subtype.ext <| by
          simp only [f, inv, hw, ↓reduceDIte]; exact hF_of_V w hw
        open_source := (φ.open_source.preimage continuous_subtype_val).inter
          ((hO_open.preimage continuous_subtype_val).inter
            ((ψ.open_source.preimage (hFC_cont.comp continuous_subtype_val)).inter
              (hW₀_open.preimage (continuous_fst.comp (hFC_cont.comp continuous_subtype_val)))))
        open_target := (ψ.open_source.preimage continuous_subtype_val).inter
          (hW₀_open.preimage (continuous_fst.comp continuous_subtype_val))
        continuousOn_toFun := ((hFC_cont.comp continuous_subtype_val).subtype_mk _).continuousOn
        continuousOn_invFun := hinv_cont }
    exact ⟨e_loc, ⟨hΦ_d.mem_toOpenPartialHomeomorph_source, hz₀_O, hw₀_src, w₀.2.2,
      hΦz₀ ▸ hΦ_d.image_mem_toOpenPartialHomeomorph_target, hu₀0_tgt,
      hφ_symm_z₀.symm ▸ hz₀_O, hφ_symm_z₀.symm ▸ hw₀_src⟩, rfl⟩
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp hC_conn
  obtain ⟨hfin, heq⟩ := card_fiber_eq_of_isLocalHomeomorphOn_of_isCompact_preimage
    (f := f) (s := (Set.univ : Set C)) isOpen_univ isConnected_univ hloc hprop
  have hfib_eq : ∀ w : C, (FC ⁻¹' {w.1}).Finite ∧
      Nat.card (FC ⁻¹' {w.1} : Set (ℂ × ℂ)) = Nat.card (f ⁻¹' {w} : Set X) := fun w => by
    have himg : Subtype.val '' (f ⁻¹' {w}) = FC ⁻¹' {w.1} := by
      ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, f]
      exact ⟨fun ⟨_, hF, hz⟩ => hz ▸ hF,
        fun hF => ⟨⟨z, by change FC z ∈ C; rw [hF]; exact w.2⟩, hF, rfl⟩⟩
    exact ⟨himg ▸ (hfin w trivial).image Subtype.val, Nat.card_congr
      { toFun := fun z => ⟨⟨z.1, by change FC z.1 ∈ C; rw [Set.mem_preimage.mp z.2]; exact w.2⟩,
          Subtype.ext (Set.mem_preimage.mp z.2)⟩
        invFun := fun z => ⟨z.1.1, congrArg Subtype.val z.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }⟩
  have hbad_fin : {w : ℂ × ℂ | ev gC w = 0 ∧ w.1 ∈ B}.Finite := by
    rw [show {w : ℂ × ℂ | ev gC w = 0 ∧ w.1 ∈ B} =
      ⋃ u ∈ B, {w | ev gC w = 0 ∧ ev (MvPolynomial.X 0 - MvPolynomial.C u) w = 0} by
      ext w; simp [ev, sub_eq_zero]]
    refine hB_fin.biUnion fun u _ =>
      finite_common_zeros_of_irreducible_not_dvd gC _ hgC_irr fun ⟨r, hr⟩ => ?_
    have h1 := congrArg (toPolyPoly ℂ) hr
    rw [map_sub, toPolyPoly_X_zero, toPolyPoly_C, map_mul, ← map_sub] at h1
    have hle := natDegree_le_of_dvd ⟨toPolyPoly ℂ r, h1⟩
      (fun h0 => X_sub_C_ne_zero u (C_injective (h0.trans (map_zero _).symm)))
    rw [natDegree_C] at hle; exact absurd hle (not_le_of_gt (pos_natDegree_toPolyPoly gC hgC_pd1))
  have hbad_real : {w : ℝ × ℝ | ev g w = 0 ∧ ι w.1 ∈ B}.Finite :=
    (hbad_fin.preimage realEmbed_injective.injOn).subset fun w ⟨hg0, hB⟩ =>
      ⟨by rw [eval_realEmbed, hg0, map_zero], hB⟩
  obtain ⟨w₀, ⟨hw₀_notU, hw₀_g⟩, hw₀_notB⟩ := (hinf.sdiff hbad_real).nonempty
  have hw₀C : realEmbed w₀ ∈ C :=
    ⟨by rw [eval_realEmbed, hw₀_g, map_zero], fun hB => hw₀_notB ⟨hw₀_g, hB⟩⟩
  refine hbad_real.subset fun w ⟨hwU, hwg⟩ => ⟨hwg, ?_⟩; by_contra hw_notB
  have hwC : realEmbed w ∈ C := ⟨by rw [eval_realEmbed, hwg, map_zero], hw_notB⟩
  have hm0 := (fiber_real_card_mod_two P Q w₀ (hfib_eq ⟨_, hw₀C⟩).1 hinj).2 hw₀_notU
  have hm1 := (fiber_real_card_mod_two P Q w (hfib_eq ⟨_, hwC⟩).1 hinj).1 hwU
  have hce : Nat.card (FC ⁻¹' {realEmbed w₀} : Set _) = Nat.card (FC ⁻¹' {realEmbed w} : Set _) :=
    (hfib_eq ⟨_, hw₀C⟩).2.trans
      ((heq ⟨_, hw₀C⟩ trivial ⟨_, hwC⟩ trivial).trans (hfib_eq ⟨_, hwC⟩).2.symm)
  exact zero_ne_one (hm0.symm.trans ((congrArg (· % 2) hce).trans hm1))

/-- If `F(x, y) = (P(x, y), Q(x, y))` is injective with nonempty interior of its range, and an
irreducible real polynomial `g` has infinitely many zeros outside `Set.range F`, then `g` has only
finitely many zeros inside `Set.range F`. -/
theorem finite_range_inter_realCurve_of_infinite_compl (P Q : MvPolynomial (Fin 2) ℝ)
    (hinj : Function.Injective (fun z : ℝ × ℝ =>
      (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q)))
    (hopen : (interior (Set.range (fun z : ℝ × ℝ =>
      (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q)))).Nonempty)
    (g : MvPolynomial (Fin 2) ℝ) (hg : Irreducible g)
    (hinf : ((Set.range (fun z : ℝ × ℝ =>
      (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q)))ᶜ ∩
      {w : ℝ × ℝ | MvPolynomial.eval ![w.1, w.2] g = 0}).Infinite) :
    (Set.range (fun z : ℝ × ℝ =>
      (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q)) ∩
      {w : ℝ × ℝ | MvPolynomial.eval ![w.1, w.2] g = 0}).Finite := by
  rcases exists_pderiv_ne_zero_of_irreducible g hg with hpd0 | hpd1
  · let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let sw := MvPolynomial.renameEquiv ℝ e; let swapP : ℝ × ℝ ≃ₜ ℝ × ℝ := Homeomorph.prodComm ℝ ℝ
    have hev_sw : ∀ w : ℝ × ℝ, ev (sw g) (w.2, w.1) = ev g w := fun w => by
      change MvPolynomial.eval ![w.2, w.1] (rename e g) = _
      rw [MvPolynomial.eval_rename,
        show ![w.2, w.1] ∘ e = ![w.1, w.2] by funext i; fin_cases i <;> rfl]
    have hpd1_sw : pderiv 1 (sw g) ≠ 0 := by
      change pderiv 1 (rename e g) ≠ 0
      rw [pderiv_one_rename_swap]; exact (map_ne_zero_iff _ sw.injective).mpr hpd0
    have hfin' := finite_range_inter_realCurve_of_pderiv_one_ne_zero Q P
      (fun _ _ h => hinj (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
      (by
        rw [show Set.range (fun z : ℝ × ℝ => (ev Q z, ev P z)) =
          swapP '' Set.range (fun z : ℝ × ℝ => (ev P z, ev Q z)) by ext ⟨a, b⟩; simp [swapP],
          ← swapP.image_interior]
        exact hopen.image swapP)
      (sw g) ((MulEquiv.irreducible_iff sw.toMulEquiv).mpr hg) hpd1_sw
      ((hinf.image swapP.injective.injOn).mono <| by
        rintro _ ⟨w, ⟨hwU, hwg⟩, rfl⟩
        exact ⟨fun ⟨z, hz⟩ => hwU ⟨z, Prod.ext (congrArg Prod.snd hz) (congrArg Prod.fst hz)⟩,
          by change ev (sw g) (w.2, w.1) = 0; rw [hev_sw]; exact hwg⟩)
    exact (hfin'.preimage swapP.injective.injOn).subset fun w ⟨⟨z, hz⟩, hwg⟩ =>
      ⟨⟨z, Prod.ext (congrArg Prod.snd hz) (congrArg Prod.fst hz)⟩,
        by change ev (sw g) (w.2, w.1) = 0; rw [hev_sw]; exact hwg⟩
  · exact finite_range_inter_realCurve_of_pderiv_one_ne_zero P Q hinj hopen g hg hpd1 hinf

/-! ### Main planar Białynicki-Birula–Rosenlicht surjectivity theorems -/

private lemma exists_sign_change_of_pderiv_ne_zero (g : MvPolynomial (Fin 2) ℝ)
    (q : ℝ × ℝ) (hq0 : ev g q = 0) (k : Fin 2) (hpk : ev (pderiv k g) q ≠ 0) :
    (∃ q₁ : ℝ × ℝ, 0 < ev g q₁) ∧ (∃ q₂ : ℝ × ℝ, ev g q₂ < 0) := by
  let line : ℝ → ℝ × ℝ := fun t => if k = 0 then (q.1 + t, q.2) else (q.1, q.2 + t)
  have hval0 : line 0 = q := by fin_cases k <;> simp [line]
  let f : ℝ → ℝ := fun t => ev g (line t); let d := ev (pderiv k g) q
  have hf_deriv : HasDerivAt f d 0 := by
    have hgen : ∀ p : MvPolynomial (Fin 2) ℝ,
        HasDerivAt (fun t : ℝ => ev p (line t)) (ev (pderiv k p) q) 0 := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a => simpa [ev] using hasDerivAt_const (0 : ℝ) a
      | add p₁ p₂ hp₁ hp₂ =>
        rw [show (fun t => ev (p₁ + p₂) (line t)) = fun t => ev p₁ (line t) + ev p₂ (line t) by
          ext t; simp [ev], map_add, ev, map_add]; exact hp₁.add hp₂
      | mul_X p i hp =>
        have hli : HasDerivAt (fun t : ℝ => ![(line t).1, (line t).2] i)
            (if i = k then 1 else 0) 0 := by
          fin_cases k <;> fin_cases i
          · simpa [line] using (hasDerivAt_id (0 : ℝ)).const_add q.1
          · simpa [line] using hasDerivAt_const (0 : ℝ) q.2
          · simpa [line] using hasDerivAt_const (0 : ℝ) q.1
          · simpa [line] using (hasDerivAt_id (0 : ℝ)).const_add q.2
        have hpi : ev (pderiv k (MvPolynomial.X i)) q = if i = k then 1 else 0 := by
          fin_cases k <;> fin_cases i <;> simp [ev, MvPolynomial.pderiv_X]
        rw [show (fun t => ev (p * MvPolynomial.X i) (line t)) =
            fun t => ev p (line t) * ![(line t).1, (line t).2] i by ext t; simp [ev],
          Derivation.leibniz, ev, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          MvPolynomial.eval_X]
        change HasDerivAt _ (ev p q * ev (pderiv k (MvPolynomial.X i)) q +
          ![q.1, q.2] i * ev (pderiv k p) q) 0
        rw [hpi]; have hmul := hp.mul hli; rw [hval0] at hmul; convert hmul using 1; ring
    exact hgen g
  have hf0 : f 0 = 0 := by simp [f, hval0, hq0]
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < d * (t⁻¹ * f t) := by
    have ht := hasDerivAt_iff_tendsto_slope.mp hf_deriv
    rw [show slope f 0 = fun t : ℝ => (t - 0)⁻¹ * (f t - f 0) by
      ext t; simp [slope_def_field, div_eq_inv_mul]] at ht
    filter_upwards [(ht.const_mul d).eventually (Ioi_mem_nhds (mul_self_pos.mpr hpk))] with t ht
    simpa [hf0] using ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev; have h1 : 0 < d * f (δ / 2) := by
    have := mul_pos (hδ_prop (y := δ / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith) (half_pos hδ).ne')
      (half_pos hδ)
    rwa [show d * ((δ / 2)⁻¹ * f (δ / 2)) * (δ / 2) = d * f (δ / 2) by
      field_simp [(half_pos hδ).ne']] at this
  have h2 : d * f (-(δ / 2)) < 0 := by
    have := mul_neg_of_pos_of_neg (hδ_prop (y := -(δ / 2))
      (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
      (neg_ne_zero.mpr (half_pos hδ).ne')) (neg_neg_of_pos (half_pos hδ))
    rwa [show d * ((-(δ / 2))⁻¹ * f (-(δ / 2))) * (-(δ / 2)) = d * f (-(δ / 2)) by
      field_simp [neg_ne_zero.mpr (half_pos hδ).ne']] at this
  rcases lt_or_gt_of_ne hpk with hd_neg | hd_pos
  · exact ⟨⟨line (-(δ / 2)), by nlinarith⟩, ⟨line (δ / 2), by nlinarith⟩⟩
  · exact ⟨⟨line (δ / 2), by nlinarith⟩, ⟨line (-(δ / 2)), by nlinarith⟩⟩

/-- **Planar Białynicki-Birula–Rosenlicht theorem**: every injective real polynomial open map
`F(x, y) = (P(x, y), Q(x, y))` with nonzero Jacobian polynomial `J(P, Q) ≠ 0` is surjective. -/
theorem surjective_of_injective_isOpenMap_planarPolyMap
    (P Q : MvPolynomial (Fin 2) ℝ) (hJ : MvPolynomial.planarJacobian P Q ≠ 0)
    (hinj : Function.Injective (fun z : ℝ × ℝ =>
      (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q)))
    (hopen : IsOpenMap (fun z : ℝ × ℝ =>
      (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q))) :
    Function.Surjective (fun z : ℝ × ℝ =>
      (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q)) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun z => (ev P z, ev Q z)
  let U : Set (ℝ × ℝ) := Set.range F; let V : Set (ℝ × ℝ) := Uᶜ; by_contra hnsurj
  have hV_ne : V.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp => hnsurj fun w => by
    by_contra hw; have hmem : w ∈ V := hw; rw [hemp] at hmem; exact hmem
  have hF_cont : Continuous F :=
    (continuous_eval_mvPolynomial_real P).prodMk (continuous_eval_mvPolynomial_real Q)
  have hV_inf : V.Infinite := fun hV_fin =>
    not_homeomorph_compl_finite_nonempty hV_fin hV_ne hF_cont hinj hopen (compl_compl U).symm
  have hU_open : IsOpen U := by
    change IsOpen (Set.range F); rw [← Set.image_univ]; exact hopen Set.univ isOpen_univ
  have hU_int : (interior U).Nonempty := by rw [hU_open.interior_eq]; exact ⟨F 0, 0, rfl⟩
  obtain ⟨H, hH_ne, hH_van⟩ := exists_nonzero_poly_vanishing_on_compl_range P Q hJ hinj hopen
  have hU_dense : Dense U := dense_iff_inter_open.mpr fun O hO hOne => by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hH_ne (eq_zero_of_eval_eq_zero_on_open H hO hOne fun w hwO =>
      hH_van w fun hwU => by have hm : w ∈ O ∩ U := ⟨hwO, hwU⟩; rw [hemp] at hm; exact hm)
  obtain ⟨hs, hhs_irr, _, hhs_cov⟩ := exists_irreducible_factors_mvPoly H hH_ne
  obtain ⟨g, hg_hs, hg_inf⟩ : ∃ g ∈ hs, (V ∩ {w : ℝ × ℝ | ev g w = 0}).Infinite := by
    by_contra hall; push Not at hall
    exact hV_inf (((Finset.finite_toSet hs).biUnion fun g hg => hall g hg).subset fun w hwV =>
      let ⟨g, hg, hgw⟩ := hhs_cov w (hH_van w hwV); Set.mem_biUnion hg ⟨hwV, hgw⟩)
  have hg_irr : Irreducible g := (hhs_irr g hg_hs).1
  let S : Set (ℝ × ℝ) := U ∩ {w : ℝ × ℝ | ev g w = 0}
  have hS_fin : S.Finite :=
    finite_range_inter_realCurve_of_infinite_compl P Q hinj hU_int g hg_irr hg_inf
  have hZg_inf : {w : ℝ × ℝ | ev g w = 0}.Infinite := hg_inf.mono Set.inter_subset_right
  have hgC_irr : Irreducible (toC g) :=
    irreducible_map_real_to_complex_of_infinite_zeros g hg_irr hZg_inf
  have hex_reg : ∃ (k : Fin 2) (q : ℝ × ℝ), ev g q = 0 ∧ ev (pderiv k g) q ≠ 0 := by
    have hndvd_pd1 : ∀ (p : MvPolynomial (Fin 2) ℂ), pderiv 1 p ≠ 0 →
        ¬ p ∣ pderiv 1 p := fun p hp ⟨r, hr⟩ => by
      have h1 : toPolyPoly ℂ p ∣ (toPolyPoly ℂ p).derivative :=
        ⟨toPolyPoly ℂ r, by rw [← toPolyPoly_pderiv_one, hr, map_mul]⟩
      have hder_ne : (toPolyPoly ℂ p).derivative ≠ 0 := by
        rw [← toPolyPoly_pderiv_one]; exact (map_ne_zero_iff _ (toPolyPoly ℂ).injective).mpr hp
      have hle := natDegree_le_of_dvd h1 hder_ne
      have hlt := natDegree_derivative_lt (pos_natDegree_toPolyPoly p hp).ne'; omega
    have hfind : ∀ k : Fin 2, ¬ toC g ∣ toC (pderiv k g) →
        ∃ q : ℝ × ℝ, ev g q = 0 ∧ ev (pderiv k g) q ≠ 0 := fun k hnd => by
      have hfin_s : {q : ℝ × ℝ | ev g q = 0 ∧ ev (pderiv k g) q = 0}.Finite :=
        ((finite_common_zeros_of_irreducible_not_dvd _ _ hgC_irr hnd).preimage
          realEmbed_injective.injOn).subset fun q ⟨h1, h2⟩ =>
            ⟨by change ev (toC g) (realEmbed q) = 0; rw [eval_realEmbed, h1, map_zero],
             by change ev (toC (pderiv k g)) (realEmbed q) = 0
                rw [eval_realEmbed, h2, map_zero]⟩
      obtain ⟨q, hqg, hqns⟩ := (hZg_inf.sdiff hfin_s).nonempty
      exact ⟨q, hqg, fun h0 => hqns ⟨hqg, h0⟩⟩
    rcases exists_pderiv_ne_zero_of_irreducible g hg_irr with hk0 | hk1
    · refine ⟨0, hfind 0 ?_⟩
      change ¬ toC g ∣ MvPolynomial.map (algebraMap ℝ ℂ) (pderiv 0 g)
      rw [map_pderiv_fin2]; intro ⟨r, hr⟩
      let sw := MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)
      have hk0C : pderiv 0 (toC g) ≠ 0 := by rw [toC, ← map_pderiv_fin2]; exact toC_ne_zero hk0
      refine hndvd_pd1 (sw (toC g)) ?_ ⟨sw r, ?_⟩
      · change pderiv 1 (rename _ _) ≠ 0
        rw [pderiv_one_rename_swap]; exact (map_ne_zero_iff _ sw.injective).mpr hk0C
      · change pderiv 1 (rename _ _) = _
        rw [pderiv_one_rename_swap, ← map_mul]; exact congrArg sw hr
    · refine ⟨1, hfind 1 ?_⟩
      change ¬ toC g ∣ MvPolynomial.map (algebraMap ℝ ℂ) (pderiv 1 g)
      rw [map_pderiv_fin2]; exact hndvd_pd1 _ (by rw [← map_pderiv_fin2]; exact toC_ne_zero hk1)
  obtain ⟨k, q, hqg, hqpk⟩ := hex_reg
  obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := exists_sign_change_of_pderiv_ne_zero g q hqg k hqpk
  have hgc : Continuous (ev g) := continuous_eval_mvPolynomial_real g
  obtain ⟨u₁, hu₁_pos, hu₁_U⟩ := hU_dense.inter_open_nonempty
    {w : ℝ × ℝ | 0 < ev g w} (isOpen_lt continuous_const hgc) ⟨q₁, hq₁⟩
  obtain ⟨u₂, hu₂_neg, hu₂_U⟩ := hU_dense.inter_open_nonempty
    {w : ℝ × ℝ | ev g w < 0} (isOpen_lt hgc continuous_const) ⟨q₂, hq₂⟩
  have hcompl_conn : IsConnected (F ⁻¹' S)ᶜ :=
    (hS_fin.preimage hinj.injOn).countable.isConnected_compl_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank ℝ (ℝ × ℝ), Module.finrank_prod, Module.finrank_self]
          norm_num)
  have hUS_eq : U \ S = F '' (F ⁻¹' S)ᶜ := by
    ext w; simp only [Set.mem_sdiff, Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, U]
    exact ⟨fun ⟨⟨z, hz⟩, h⟩ => ⟨z, by rwa [hz], hz⟩, fun ⟨z, h, hz⟩ => ⟨⟨z, hz⟩, by rwa [← hz]⟩⟩
  obtain ⟨u₀, ⟨hu₀U, hu₀_notS⟩, hu₀g⟩ :=
    ((hUS_eq ▸ hcompl_conn.isPreconnected.image F hF_cont.continuousOn).image _
      hgc.continuousOn).Icc_subset
      ⟨u₂, ⟨hu₂_U, fun h => hu₂_neg.ne h.2⟩, rfl⟩ ⟨u₁, ⟨hu₁_U, fun h => hu₁_pos.ne' h.2⟩, rfl⟩
      ⟨hu₂_neg.le, hu₁_pos.le⟩
  exact hu₀_notS ⟨hu₀U, hu₀g⟩

/-- **Planar Białynicki-Birula–Rosenlicht theorem for local diffeomorphisms**: every injective real
polynomial map `F(x, y) = (P(x, y), Q(x, y))` with nowhere-vanishing Jacobian determinant is
surjective. -/
theorem surjective_of_injective_planarPolyMap_of_jacobian_ne_zero (P Q : MvPolynomial (Fin 2) ℝ)
    (hJ : ∀ z : ℝ × ℝ, MvPolynomial.eval ![z.1, z.2] (MvPolynomial.planarJacobian P Q) ≠ 0)
    (hinj : Function.Injective (fun z : ℝ × ℝ =>
      (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q))) :
    Function.Surjective (fun z : ℝ × ℝ =>
      (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q)) :=
  surjective_of_injective_isOpenMap_planarPolyMap P Q
    (fun h0 => hJ (0, 0) (by rw [h0, map_zero])) hinj
    (PaperLib.Dynamics.isOpenMap_of_contDiff_isInvertible
      (_root_.Dynamics.contDiff_eval_planarPolyPair (fun _ => rfl))
      fun z => (_root_.Dynamics.isInvertible_fderiv_eval_iff_planarJacobian_ne_zero
        (fun _ => rfl) z).mpr (hJ z))

end

end PaperLib.RealAlgebraic
