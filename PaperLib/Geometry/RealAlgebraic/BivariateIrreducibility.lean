/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.IsLocalHomeomorph

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.Covering.Proper

/-!
# Bivariate Polynomial Irreducibility, Resultant Finiteness, and Covering Fiber Constancy

This module establishes foundational algebraic and topological properties of bivariate polynomials
over `ℝ` and `ℂ` and of proper local homeomorphisms, proved under standard Lean axioms:

1. **Bivariate polynomial currying**: `PaperLib.RealAlgebraic.toPolyPoly` identifies
   `MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (Polynomial R)` compatibly with evaluation and
   partial differentiation.
2. **Finite intersection of bivariate complex polynomials**: two bivariate complex polynomials
   `p, q : MvPolynomial (Fin 2) ℂ` with `p` irreducible and `¬ p ∣ q` have only finitely many
   common zeros in `ℂ × ℂ`.
3. **Real-to-complex irreducibility**: an irreducible real bivariate polynomial
   `g : MvPolynomial (Fin 2) ℝ` with infinitely many real zeros remains irreducible over `ℂ`.
4. **Constant finite fiber cardinality**: a proper local homeomorphism over a connected open base
   has finite fibers of constant cardinality.

## Main definitions

* `PaperLib.RealAlgebraic.toPolyPoly`: canonical algebra equivalence between bivariate polynomials
  and iterated univariate polynomials.

## Main results

* `PaperLib.RealAlgebraic.resultant_ne_zero_of_irreducible_not_dvd`: non-vanishing resultant of
  an irreducible polynomial of positive degree and a non-multiple.
* `PaperLib.RealAlgebraic.finite_common_zeros_of_irreducible_not_dvd`: finiteness of the common
  zero locus of an irreducible bivariate complex polynomial and any polynomial it does not divide.
* `PaperLib.RealAlgebraic.irreducible_map_real_to_complex_of_infinite_zeros`: irreducibility over
  `ℂ` of an irreducible bivariate real polynomial having infinitely many real zeros.
* `PaperLib.RealAlgebraic.card_fiber_eq_of_isLocalHomeomorphOn_of_isCompact_preimage`: finiteness
  and constancy of fiber cardinality for a proper local homeomorphism over a connected open set.

## References

* A. Białynicki-Birula and M. Rosenlicht, *Injective morphisms of real algebraic varieties*,
  Proc. Amer. Math. Soc. **13** (1962), 200–203.
* R. J. Walker, *Algebraic Curves*, Princeton Univ. Press, 1950.
-/

namespace PaperLib.RealAlgebraic

open Polynomial

public section

/-! ### Bivariate polynomial equivalence and resultant finiteness -/

private noncomputable def toPolyPolyHom (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] Polynomial (Polynomial R) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def fromPolyPolyHom (R : Type*) [CommRing R] :
    Polynomial (Polynomial R) →ₐ[R] MvPolynomial (Fin 2) R :=
  { toRingHom :=
      Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
        (MvPolynomial.X 1)
    commutes' := fun r => by
      change Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
        (MvPolynomial.X 1) (Polynomial.C (Polynomial.C r)) = MvPolynomial.C r
      simp }

/-- Canonical `R`-algebra isomorphism identifying bivariate polynomials `MvPolynomial (Fin 2) R`
with iterated univariate polynomials `Polynomial (Polynomial R)`, sending `X 0 ↦ C X` and
`X 1 ↦ X`. -/
noncomputable def toPolyPoly (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (Polynomial R) :=
  AlgEquiv.ofAlgHom (toPolyPolyHom R) (fromPolyPolyHom R)
    (by
      apply AlgHom.toRingHom_injective
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext r; simp [toPolyPolyHom, fromPolyPolyHom]
        · simp [toPolyPolyHom, fromPolyPolyHom]
      · simp [toPolyPolyHom, fromPolyPolyHom])
    (by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [toPolyPolyHom, fromPolyPolyHom])

theorem toPolyPoly_C {R : Type*} [CommRing R] (r : R) :
    toPolyPoly R (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
  simp [toPolyPoly, toPolyPolyHom]

theorem toPolyPoly_X_zero {R : Type*} [CommRing R] :
    toPolyPoly R (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [toPolyPoly, toPolyPolyHom]

theorem toPolyPoly_X_one {R : Type*} [CommRing R] :
    toPolyPoly R (MvPolynomial.X 1) = Polynomial.X := by
  simp [toPolyPoly, toPolyPolyHom]

theorem eval_eq_eval_map_toPolyPoly {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin 2) R) (u v : R) :
    MvPolynomial.eval ![u, v] p =
      ((toPolyPoly R p).map (Polynomial.evalRingHom u)).eval v := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [toPolyPoly_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp [map_mul, toPolyPoly_X_zero, hp]
    · simp [map_mul, toPolyPoly_X_one, hp]

theorem toPolyPoly_pderiv_one {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin 2) R) :
    toPolyPoly R (MvPolynomial.pderiv 1 p) = (toPolyPoly R p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [toPolyPoly_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [Fin.zero_eta, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply,
        h01, ↓reduceIte, smul_eq_mul, mul_zero, zero_add, map_mul, toPolyPoly_X_zero,
        hp, Polynomial.derivative_mul, Polynomial.derivative_C, add_zero]
      ring
    · simp only [Fin.mk_one, Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul,
        mul_one, map_add, map_mul, toPolyPoly_X_one, hp, Polynomial.derivative_mul,
        Polynomial.derivative_X]
      ring

private lemma mulEquiv_dvd_iff {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) {a b : M} : e a ∣ e b ↔ a ∣ b :=
  ⟨fun ⟨c, hc⟩ => ⟨e.symm c, by simpa using congrArg e.symm hc⟩,
   fun ⟨c, hc⟩ => ⟨e c, by rw [hc, map_mul]⟩⟩

private lemma mulEquiv_isUnit_iff {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) {a : M} : IsUnit (e a) ↔ IsUnit a :=
  ⟨fun h => by simpa using h.map e.symm.toMonoidHom, fun h => h.map e.toMonoidHom⟩

private lemma mulEquiv_associated_iff {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) {a b : M} : Associated (e a) (e b) ↔ Associated a b :=
  ⟨fun ⟨u, hu⟩ => ⟨Units.map e.symm.toMonoidHom u, by simpa using congrArg e.symm hu⟩,
   fun ⟨u, hu⟩ => ⟨Units.map e.toMonoidHom u, by simpa using congrArg e hu⟩⟩

/-- Every irreducible polynomial over `ℂ[X]` of positive `Y`-degree is primitive. -/
theorem isPrimitive_of_irreducible_of_pos_natDegree
    {P : Polynomial (Polynomial ℂ)} (hP : Irreducible P) (hdeg : 0 < P.natDegree) :
    P.IsPrimitive := by
  classical
  rcases hP.isUnit_or_isUnit P.eq_C_content_mul_primPart with hC | hprim
  · rw [Polynomial.isPrimitive_iff_content_eq_one, ← Polynomial.normalize_content (p := P),
      normalize_eq_one.mpr (Polynomial.isUnit_C.mp hC)]
  · exfalso
    have h0 : P.primPart.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hprim
    rw [Polynomial.natDegree_primPart] at h0
    omega

theorem resultant_ne_zero_of_irreducible_not_dvd
    {P Q : Polynomial (Polynomial ℂ)} (hP : Irreducible P) (hdeg : 0 < P.natDegree)
    (hndvd : ¬ P ∣ Q) : P.resultant Q ≠ 0 := by
  classical
  let K := FractionRing (Polynomial ℂ)
  let φ : Polynomial ℂ →+* K := algebraMap (Polynomial ℂ) K
  have hφ : Function.Injective φ := IsFractionRing.injective (Polynomial ℂ) K
  have hprim : P.IsPrimitive := isPrimitive_of_irreducible_of_pos_natDegree hP hdeg
  have hP_K : Irreducible (P.map φ) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hP
  have hndvd_K : ¬ P.map φ ∣ Q.map φ :=
    fun h => hndvd ((hprim.dvd_iff_fraction_map_dvd_fraction_map (K := K)).mpr h)
  have hres_K : (P.map φ).resultant (Q.map φ) ≠ 0 :=
    Polynomial.resultant_ne_zero _ _ ((Irreducible.coprime_iff_not_dvd hP_K).mpr hndvd_K)
  have hdegP : (P.map φ).natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective hφ _
  have hdegQ : (Q.map φ).natDegree = Q.natDegree := Polynomial.natDegree_map_eq_of_injective hφ _
  intro hzero
  apply hres_K
  change (P.map φ).resultant (Q.map φ) (P.map φ).natDegree (Q.map φ).natDegree = 0
  rw [hdegP, hdegQ, Polynomial.resultant_map_map]
  change φ (P.resultant Q) = 0
  rw [hzero, map_zero]

private lemma finite_fst_common_zeros_of_irreducible_not_dvd
    (p q : MvPolynomial (Fin 2) ℂ) (hp : Irreducible p) (hndvd : ¬ p ∣ q) :
    (Prod.fst '' {z : ℂ × ℂ | MvPolynomial.eval ![z.1, z.2] p = 0 ∧
      MvPolynomial.eval ![z.1, z.2] q = 0}).Finite := by
  classical
  let P := toPolyPoly ℂ p
  let Q := toPolyPoly ℂ q
  have hP : Irreducible P := (MulEquiv.irreducible_iff (toPolyPoly ℂ).toMulEquiv).mpr hp
  have hndvdP : ¬ P ∣ Q := fun h => hndvd ((mulEquiv_dvd_iff (toPolyPoly ℂ).toMulEquiv).mp h)
  by_cases hdeg : P.natDegree = 0
  · obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    have ha0 : a ≠ 0 := fun h0 => hP.ne_zero (by rw [← ha, h0, map_zero])
    refine (Finset.finite_toSet a.roots.toFinset).subset ?_
    rintro u ⟨⟨u', v⟩, ⟨hpz, _⟩, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots ha0, Polynomial.IsRoot]
    rw [eval_eq_eval_map_toPolyPoly] at hpz
    change ((P.map (Polynomial.evalRingHom u')).eval v) = 0 at hpz
    rwa [← ha, Polynomial.map_C, Polynomial.eval_C] at hpz
  · have hres0 : P.resultant Q ≠ 0 :=
      resultant_ne_zero_of_irreducible_not_dvd hP (Nat.pos_of_ne_zero hdeg) hndvdP
    obtain ⟨A, B, -, -, hbez⟩ :=
      Polynomial.exists_mul_add_mul_eq_C_resultant P Q le_rfl le_rfl (Or.inl hdeg)
    refine (Finset.finite_toSet (P.resultant Q).roots.toFinset).subset ?_
    rintro u ⟨⟨u', v⟩, ⟨hpz, hqz⟩, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hres0, Polynomial.IsRoot]
    rw [eval_eq_eval_map_toPolyPoly] at hpz hqz
    have hmap := congrArg (fun F => (F.map (Polynomial.evalRingHom u')).eval v) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.coe_evalRingHom] at hmap
    change (P.map (Polynomial.evalRingHom u')).eval v = 0 at hpz
    change (Q.map (Polynomial.evalRingHom u')).eval v = 0 at hqz
    rw [hpz, hqz] at hmap
    simpa using hmap.symm

/-- Two bivariate complex polynomials `p, q : MvPolynomial (Fin 2) ℂ` with `p` irreducible and
`¬ p ∣ q` have only finitely many common zeros in `ℂ × ℂ`. -/
theorem finite_common_zeros_of_irreducible_not_dvd
    (p q : MvPolynomial (Fin 2) ℂ) (hp : Irreducible p) (hndvd : ¬ p ∣ q) :
    {z : ℂ × ℂ | MvPolynomial.eval ![z.1, z.2] p = 0 ∧
      MvPolynomial.eval ![z.1, z.2] q = 0}.Finite := by
  let S := {z : ℂ × ℂ | MvPolynomial.eval ![z.1, z.2] p = 0 ∧
    MvPolynomial.eval ![z.1, z.2] q = 0}
  have h1 : (Prod.fst '' S).Finite :=
    finite_fst_common_zeros_of_irreducible_not_dvd p q hp hndvd
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let sw := MvPolynomial.renameEquiv ℂ e
  have h2' := finite_fst_common_zeros_of_irreducible_not_dvd (sw p) (sw q)
    ((MulEquiv.irreducible_iff sw.toMulEquiv).mpr hp)
    (fun h => hndvd ((mulEquiv_dvd_iff sw.toMulEquiv).mp h))
  have h2 : (Prod.snd '' S).Finite := by
    refine h2'.subset ?_
    rintro v ⟨⟨u, v'⟩, ⟨hpz, hqz⟩, rfl⟩
    have hcomp : ![v', u] ∘ e = ![u, v'] := by funext i; fin_cases i <;> rfl
    refine ⟨(v', u), ⟨?_, ?_⟩, rfl⟩
    · change MvPolynomial.eval ![v', u] (MvPolynomial.rename e p) = 0
      rwa [MvPolynomial.eval_rename, hcomp]
    · change MvPolynomial.eval ![v', u] (MvPolynomial.rename e q) = 0
      rwa [MvPolynomial.eval_rename, hcomp]
  exact (h1.prod h2).subset fun z hz => ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩

/-! ### Real-to-complex irreducibility -/

private lemma map_conj_map_real {σ : Type*} (p : MvPolynomial σ ℝ) :
    MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.map (algebraMap ℝ ℂ) p) =
      MvPolynomial.map (algebraMap ℝ ℂ) p := by
  rw [MvPolynomial.map_map]
  have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext r; simp
  rw [hcomp]

private lemma exists_real_of_map_conj_eq {σ : Type*} (p : MvPolynomial σ ℂ)
    (hp : MvPolynomial.map (starRingEnd ℂ) p = p) :
    ∃ q : MvPolynomial σ ℝ, MvPolynomial.map (algebraMap ℝ ℂ) q = p := by
  classical
  refine ⟨∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m).re, ?_⟩
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hcoeff : (starRingEnd ℂ) (p.coeff m) = p.coeff m := by
    simpa [MvPolynomial.coeff_map] using congrArg (fun f : MvPolynomial σ ℂ => f.coeff m) hp
  have him : (p.coeff m).im = 0 := by
    have := congrArg Complex.im hcoeff
    simp at this
    linarith
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m (fun b _ hbm => by simp [hbm]) (fun h => (h hm).elim)]
    simp only [↓reduceIte]
    exact Complex.ext (by simp) (by simp [him])
  · rw [Finset.sum_eq_zero fun b hb => by simp [show b ≠ m from fun h => hm (h ▸ hb)]]
    simp [MvPolynomial.notMem_support_iff.mp hm]

private lemma dvd_of_map_real_dvd {σ : Type*} (a b : MvPolynomial σ ℝ)
    (h : MvPolynomial.map (algebraMap ℝ ℂ) a ∣ MvPolynomial.map (algebraMap ℝ ℂ) b) :
    a ∣ b := by
  obtain ⟨c, hc⟩ := h
  have hc' : MvPolynomial.map (algebraMap ℝ ℂ) b =
      MvPolynomial.map (algebraMap ℝ ℂ) a * MvPolynomial.map (starRingEnd ℂ) c := by
    simpa [map_mul, map_conj_map_real] using congrArg (MvPolynomial.map (starRingEnd ℂ)) hc
  let c₀C : MvPolynomial σ ℂ :=
    MvPolynomial.C (2⁻¹ : ℂ) * (c + MvPolynomial.map (starRingEnd ℂ) c)
  have hc₀_conj : MvPolynomial.map (starRingEnd ℂ) c₀C = c₀C := by
    simp only [c₀C, map_mul, map_add, MvPolynomial.map_C, MvPolynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext z; simp
    rw [hcomp, MvPolynomial.map_id, add_comm]
    congr 1; simp [map_inv₀, map_ofNat]
  obtain ⟨c₀, hc₀⟩ := exists_real_of_map_conj_eq c₀C hc₀_conj
  refine ⟨c₀, MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective ?_⟩
  rw [map_mul, hc₀]
  have hcalc : MvPolynomial.map (algebraMap ℝ ℂ) a * c₀C =
      MvPolynomial.C (2⁻¹ : ℂ) *
        (MvPolynomial.map (algebraMap ℝ ℂ) a * c +
          MvPolynomial.map (algebraMap ℝ ℂ) a * MvPolynomial.map (starRingEnd ℂ) c) := by
    dsimp only [c₀C]; ring
  rw [hcalc, ← hc, ← hc']
  have h2 : MvPolynomial.map (algebraMap ℝ ℂ) b + MvPolynomial.map (algebraMap ℝ ℂ) b =
      MvPolynomial.C (2 : ℂ) * MvPolynomial.map (algebraMap ℝ ℂ) b := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]; ring
  rw [h2, ← mul_assoc, ← map_mul]; norm_num

private lemma isUnit_map_real_iff {σ : Type*} (a : MvPolynomial σ ℝ) :
    IsUnit (MvPolynomial.map (algebraMap ℝ ℂ) a) ↔ IsUnit a :=
  ⟨fun hu => isUnit_of_dvd_one (dvd_of_map_real_dvd a 1 (by rw [map_one]; exact hu.dvd)),
   fun hu => hu.map (MvPolynomial.map (algebraMap ℝ ℂ))⟩

private lemma eq_C_of_isUnit_mvPolynomial_fin2 (u : MvPolynomial (Fin 2) ℂ) (hu : IsUnit u) :
    ∃ α : ℂ, α ≠ 0 ∧ u = MvPolynomial.C α := by
  obtain ⟨r, hr_u, hr_eq⟩ :=
    Polynomial.isUnit_iff.mp ((mulEquiv_isUnit_iff (toPolyPoly ℂ).toMulEquiv).mpr hu)
  obtain ⟨α, hα_u, hα_eq⟩ := Polynomial.isUnit_iff.mp hr_u
  refine ⟨α, hα_u.ne_zero, (toPolyPoly ℂ).injective ?_⟩
  rw [toPolyPoly_C, hα_eq]
  exact hr_eq.symm

private lemma exists_real_associated_of_associated_conj
    (h : MvPolynomial (Fin 2) ℂ) (hh : h ≠ 0)
    (ha : Associated h (MvPolynomial.map (starRingEnd ℂ) h)) :
    ∃ h₀ : MvPolynomial (Fin 2) ℝ, Associated (MvPolynomial.map (algebraMap ℝ ℂ) h₀) h := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨α, _, hα⟩ := eq_C_of_isUnit_mvPolynomial_fin2 (u : MvPolynomial (Fin 2) ℂ) u.isUnit
  have hmul : h * MvPolynomial.C α = MvPolynomial.map (starRingEnd ℂ) h := by rw [← hα]; exact hu
  have hnorm : α * starRingEnd ℂ α = 1 := by
    have h2 := congrArg (MvPolynomial.map (starRingEnd ℂ)) hmul
    simp only [map_mul, MvPolynomial.map_C, MvPolynomial.map_map] at h2
    have hcomp : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext z; simp
    rw [hcomp, MvPolynomial.map_id, ← hmul, mul_assoc, ← map_mul] at h2
    exact MvPolynomial.C_injective _ _ (mul_left_cancel₀ hh (by simpa using h2))
  let c : ℂ := if α = -1 then Complex.I else 1 + α
  have hc0 : c ≠ 0 := by
    simp only [c]
    split_ifs with h1
    · exact Complex.I_ne_zero
    · intro h0; exact h1 (by linear_combination h0)
  have hconj_c : starRingEnd ℂ c * α = c := by
    simp only [c]
    split_ifs with h1
    · subst h1; simp
    · simp only [map_add, map_one, add_mul, one_mul]
      rw [mul_comm (starRingEnd ℂ α) α, hnorm, add_comm]
  have hinv : MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.C c * h) =
      MvPolynomial.C c * h := by
    rw [map_mul, MvPolynomial.map_C, ← hmul, ← mul_assoc,
      mul_comm (MvPolynomial.C (starRingEnd ℂ c)) h, mul_assoc, ← map_mul, hconj_c, mul_comm]
  obtain ⟨h₀, hh₀⟩ := exists_real_of_map_conj_eq (MvPolynomial.C c * h) hinv
  exact ⟨h₀, by rw [hh₀, mul_comm]; exact associated_mul_unit_left h _ (Ne.isUnit hc0 |>.map _)⟩

private lemma eval_map_hom {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) (x : σ → R) :
    MvPolynomial.eval (φ ∘ x) (MvPolynomial.map φ p) = φ (MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- An irreducible bivariate real polynomial `g : MvPolynomial (Fin 2) ℝ` with infinitely many
real zeros remains irreducible when mapped into `MvPolynomial (Fin 2) ℂ`. -/
theorem irreducible_map_real_to_complex_of_infinite_zeros
    (g : MvPolynomial (Fin 2) ℝ) (hg : Irreducible g)
    (hinf : {z : ℝ × ℝ | MvPolynomial.eval ![z.1, z.2] g = 0}.Infinite) :
    Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) g) := by
  classical
  let ι := algebraMap ℝ ℂ
  let conj := starRingEnd ℂ
  let gC := MvPolynomial.map ι g
  by_contra hnot
  have hgC_ne : gC ≠ 0 := fun h0 =>
    hg.ne_zero (MvPolynomial.map_injective ι Complex.ofReal_injective (by simpa [gC] using h0))
  have hgC_nu : ¬ IsUnit gC := by rw [isUnit_map_real_iff]; exact hg.not_isUnit
  let G := toPolyPoly ℂ gC
  have hG_ne : G ≠ 0 := (map_ne_zero_iff _ (toPolyPoly ℂ).injective).mpr hgC_ne
  have hG_nu : ¬ IsUnit G :=
    fun hu => hgC_nu ((mulEquiv_isUnit_iff (toPolyPoly ℂ).toMulEquiv).mp hu)
  have hG_not : ¬ Irreducible G :=
    fun hi => hnot ((MulEquiv.irreducible_iff (toPolyPoly ℂ).toMulEquiv).mp hi)
  rw [irreducible_iff] at hG_not
  push Not at hG_not
  obtain ⟨a, b, hab, hna, hnb⟩ := hG_not hG_nu
  have ha0 : a ≠ 0 := fun h0 => hG_ne (by rw [hab, h0, zero_mul])
  obtain ⟨H, hH_irr, hH_dvd_a⟩ := WfDvdMonoid.exists_irreducible_factor hna ha0
  have hH_prime : Prime H := UniqueFactorizationMonoid.irreducible_iff_prime.mp hH_irr
  have hH_dvd_G : H ∣ G := dvd_trans hH_dvd_a ⟨b, hab⟩
  have hH_not_assoc_G : ¬ Associated H G := by
    intro hass
    obtain ⟨r, hr⟩ := dvd_trans hass.symm.dvd hH_dvd_a
    have hbr : b * r = 1 :=
      mul_left_cancel₀ ha0 (by rw [← mul_assoc, ← hab, ← hr, mul_one])
    exact hnb (isUnit_of_dvd_one ⟨r, hbr.symm⟩)
  let h : MvPolynomial (Fin 2) ℂ := (toPolyPoly ℂ).symm H
  have hh_irr : Irreducible h :=
    (MulEquiv.irreducible_iff (toPolyPoly ℂ).symm.toMulEquiv).mpr hH_irr
  have hh_dvd : h ∣ gC := by
    simpa [h, G] using (mulEquiv_dvd_iff (toPolyPoly ℂ).symm.toMulEquiv).mpr hH_dvd_G
  have hh_not_assoc : ¬ Associated h gC := fun hass =>
    hH_not_assoc_G (by
      simpa [h, G] using (mulEquiv_associated_iff (toPolyPoly ℂ).toMulEquiv).mpr hass)
  let hbar : MvPolynomial (Fin 2) ℂ := MvPolynomial.map conj h
  by_cases hass : Associated h hbar
  · obtain ⟨h₀, hh₀⟩ := exists_real_associated_of_associated_conj h hh_irr.ne_zero hass
    obtain ⟨r, hr⟩ := dvd_of_map_real_dvd h₀ g (dvd_trans hh₀.dvd hh_dvd)
    rcases hg.isUnit_or_isUnit hr with hu | hr_u
    · exact hh_irr.not_isUnit (hh₀.isUnit_iff.mp ((isUnit_map_real_iff h₀).mpr hu))
    · have hass0 : Associated h₀ g := hr ▸ associated_mul_unit_right h₀ r hr_u
      exact hh_not_assoc (hh₀.symm.trans (hass0.map (MvPolynomial.map ι)))
  · have hhbar_irr : Irreducible hbar :=
      (MulEquiv.irreducible_iff
        (MvPolynomial.mapEquiv (Fin 2) Complex.conjAe.toRingEquiv).toMulEquiv).mpr hh_irr
    have hndvd_bar : ¬ h ∣ hbar := by
      rintro ⟨r, hr⟩
      rcases hhbar_irr.isUnit_or_isUnit hr with hu | hr_u
      · exact hh_irr.not_isUnit hu
      · exact hass (hr ▸ associated_mul_unit_right h r hr_u)
    have hbar_dvd : hbar ∣ gC := by
      obtain ⟨r, hr⟩ := hh_dvd
      refine ⟨MvPolynomial.map conj r, ?_⟩
      have h1 := congrArg (MvPolynomial.map conj) hr
      rw [map_mul] at h1
      change MvPolynomial.map conj (MvPolynomial.map ι g) = hbar * MvPolynomial.map conj r at h1
      rwa [map_conj_map_real] at h1
    have hmul_dvd : h * hbar ∣ gC := by
      obtain ⟨r, hr⟩ := hbar_dvd
      have hH_dvd_prod : H ∣ toPolyPoly ℂ hbar * toPolyPoly ℂ r := by
        rw [← map_mul, ← hr]; exact hH_dvd_G
      rcases hH_prime.dvd_or_dvd hH_dvd_prod with h1 | h2
      · exfalso
        have h1' : toPolyPoly ℂ h ∣ toPolyPoly ℂ hbar := by simpa [h] using h1
        exact hndvd_bar ((mulEquiv_dvd_iff (toPolyPoly ℂ).toMulEquiv).mp h1')
      · have h2' : toPolyPoly ℂ h ∣ toPolyPoly ℂ r := by simpa [h] using h2
        obtain ⟨s, hs⟩ := (mulEquiv_dvd_iff (toPolyPoly ℂ).toMulEquiv).mp h2'
        exact ⟨s, by rw [hr, hs]; ring⟩
    have hmul_conj : MvPolynomial.map conj (h * hbar) = h * hbar := by
      simp only [hbar, map_mul, MvPolynomial.map_map]
      have hcomp : conj.comp conj = RingHom.id ℂ := by ext z; simp [conj]
      rw [hcomp, MvPolynomial.map_id, mul_comm]
    obtain ⟨q, hq⟩ := exists_real_of_map_conj_eq (h * hbar) hmul_conj
    have hq_nu : ¬ IsUnit q := by
      rw [← isUnit_map_real_iff, hq, IsUnit.mul_iff]
      exact fun hu => hh_irr.not_isUnit hu.1
    obtain ⟨u, hu⟩ := dvd_of_map_real_dvd q g (hq.symm ▸ hmul_dvd)
    have hu_unit : IsUnit u := (hg.isUnit_or_isUnit hu).resolve_left hq_nu
    have hfin := finite_common_zeros_of_irreducible_not_dvd h hbar hh_irr hndvd_bar
    let emb : ℝ × ℝ → ℂ × ℂ := fun z => (ι z.1, ι z.2)
    have hemb_inj : Function.Injective emb := fun x y hxy =>
      Prod.ext (Complex.ofReal_injective (congrArg Prod.fst hxy))
        (Complex.ofReal_injective (congrArg Prod.snd hxy))
    have hmaps : Set.MapsTo emb {z : ℝ × ℝ | MvPolynomial.eval ![z.1, z.2] g = 0}
        {w : ℂ × ℂ | MvPolynomial.eval ![w.1, w.2] h = 0 ∧
          MvPolynomial.eval ![w.1, w.2] hbar = 0} := by
      intro z hz
      have hgz : MvPolynomial.eval ![ι z.1, ι z.2] gC = 0 := by
        have hcomp : ![ι z.1, ι z.2] = ι ∘ ![z.1, z.2] := by funext i; fin_cases i <;> rfl
        rw [hcomp, eval_map_hom, hz, map_zero]
      have hmul_z : MvPolynomial.eval ![ι z.1, ι z.2] (h * hbar) = 0 := by
        have hgu : gC = h * hbar * MvPolynomial.map ι u := by rw [← hq, ← map_mul, ← hu]
        rw [hgu, map_mul] at hgz
        have hu_ne : MvPolynomial.eval ![ι z.1, ι z.2] (MvPolynomial.map ι u) ≠ 0 :=
          (((isUnit_map_real_iff u).mpr hu_unit).map (MvPolynomial.eval ![ι z.1, ι z.2])).ne_zero
        exact (mul_eq_zero.mp hgz).resolve_right hu_ne
      have hbar_z : MvPolynomial.eval ![ι z.1, ι z.2] hbar =
          conj (MvPolynomial.eval ![ι z.1, ι z.2] h) := by
        have hcomp : ![ι z.1, ι z.2] = conj ∘ ![ι z.1, ι z.2] := by
          funext i; fin_cases i <;> simp [ι, conj]
        calc MvPolynomial.eval ![ι z.1, ι z.2] (MvPolynomial.map conj h)
            = MvPolynomial.eval (conj ∘ ![ι z.1, ι z.2]) (MvPolynomial.map conj h) := by
              rw [← hcomp]
          _ = conj (MvPolynomial.eval ![ι z.1, ι z.2] h) := eval_map_hom conj h _
      rw [map_mul, hbar_z] at hmul_z
      have hh0 : MvPolynomial.eval ![ι z.1, ι z.2] h = 0 :=
        (mul_eq_zero.mp hmul_z).elim id (map_eq_zero conj).mp
      exact ⟨hh0, by rw [hbar_z, hh0, map_zero]⟩
    exact hinf ((hfin.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hemb_inj.injOn)

/-! ### Constant finite fiber cardinality for proper local homeomorphisms -/

/-- A proper local homeomorphism `f : X → Y` over a connected open subset `s ⊆ Y` has finite
fibers of constant cardinality over `s`. -/
theorem card_fiber_eq_of_isLocalHomeomorphOn_of_isCompact_preimage
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [LocallyCompactSpace Y]
    {f : X → Y} {s : Set Y}
    (hs_open : IsOpen s) (hs_conn : IsConnected s)
    (hloc : IsLocalHomeomorphOn f (f ⁻¹' s))
    (hprop : ∀ K ⊆ s, IsCompact K → IsCompact (f ⁻¹' K)) :
    (∀ y ∈ s, (f ⁻¹' {y}).Finite) ∧
      ∀ y₁ ∈ s, ∀ y₂ ∈ s, Nat.card (f ⁻¹' {y₁}) = Nat.card (f ⁻¹' {y₂}) := by
  have hcov : IsCoveringMapOn f s :=
    IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage hs_open hloc hprop
  have hfin : ∀ y ∈ s, (f ⁻¹' {y}).Finite := fun y hy =>
    (hprop {y} (Set.singleton_subset_iff.mpr hy) isCompact_singleton).finite
      ⟨(hcov y hy).discreteTopology_fiber⟩
  refine ⟨hfin, ?_⟩
  let g : s → ℕ := fun y => Nat.card (f ⁻¹' {y.1})
  have hloc_const : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    rcases hcov y.1 y.2 with ⟨_, U, hyU, hUopen, _, H, hH⟩
    filter_upwards [(hUopen.preimage continuous_subtype_val).mem_nhds hyU] with y' hy'
    have hy'U : y'.1 ∈ U := hy'
    have hmem : ∀ x : f ⁻¹' {y'.1}, f x.1 ∈ U := fun x => by
      have hx : f x.1 = y'.1 := x.2
      rwa [hx]
    let e : (f ⁻¹' {y'.1}) ≃ (f ⁻¹' {y.1}) :=
      { toFun := fun x => (H ⟨x.1, hmem x⟩).2
        invFun := fun i => ⟨(H.symm (⟨y'.1, hy'U⟩, i)).1, by
          change f (H.symm (⟨y'.1, hy'U⟩, i)).1 = y'.1
          simpa using (hH (H.symm (⟨y'.1, hy'U⟩, i))).symm⟩
        left_inv := fun x => by
          apply Subtype.ext
          have h1 : (H ⟨x.1, hmem x⟩).1 = ⟨y'.1, hy'U⟩ := Subtype.ext (by rw [hH]; exact x.2)
          have h2 : (⟨y'.1, hy'U⟩, (H ⟨x.1, hmem x⟩).2) = H ⟨x.1, hmem x⟩ :=
            Prod.ext h1.symm rfl
          simp [h2]
        right_inv := fun i => congrArg Prod.snd (H.apply_symm_apply (⟨y'.1, hy'U⟩, i)) }
    exact Nat.card_congr e
  intro y₁ hy₁ y₂ hy₂
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs_conn.isPreconnected
  exact hloc_const.apply_eq_of_preconnectedSpace ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩


end

end PaperLib.RealAlgebraic
