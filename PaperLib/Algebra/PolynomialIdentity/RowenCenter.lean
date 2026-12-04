module

public import PaperLib.Algebra.PolynomialIdentity.Defs.Variety
public import PaperLib.RingTheory.Nilpotent.Levitzki
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import PaperLib.Algebra.Algebra.Central.PrimeSquareRank
import PaperLib.Algebra.PolynomialIdentity.AmitsurLevitzki
import PaperLib.Algebra.PolynomialIdentity.Formanek
import PaperLib.Algebra.PolynomialIdentity.Kaplansky
import PaperLib.Algebra.PolynomialIdentity.Multilinearization
import PaperLib.RingTheory.SimpleRing.Primitive
import PaperLib.RingTheory.TwoSidedIdeal.Prime
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Nilpotent
import TauCeti.RingTheory.Ideal.Primitive
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Amitsur's Polynomial Radical Theorem and Rowen's Center Theorem for PI-Rings

We establish two foundational theorems in the structure theory of noncommutative rings and
polynomial identity (PI) rings, both completely unconditional under standard Lean axioms:

1. **Quotient by Kőthe's upper nilradical and Amitsur's polynomial radical theorem**:
   - `Ring.upperNilradical_quotient_eq_bot`: the quotient `R ⧸ Ring.upperNilradical R` has trivial
     upper nilradical.
   - `Ring.jacobson_polynomial_eq_bot_of_upperNilradical_eq_bot`: Amitsur's theorem (1956) that if
     a ring `R` has no nonzero two-sided nil ideals (`Ring.upperNilradical R = ⊥`), then the
     polynomial ring `R[X]` is Jacobson semisimple (`Ring.jacobson R[X] = ⊥`).
2. **Rowen's Center Theorem**:
   - `Algebra.IsPI.exists_mem_center_ne_zero_of_upperNilradical_eq_bot` (and its `TwoSidedIdeal`
     variant `Algebra.IsPI.exists_mem_center_ne_zero_of_upperNilradical_eq_bot'`): Rowen's theorem
     (1973; Rowen 1980, Theorem 1.6.14) that in any ring `R` satisfying a proper integer polynomial
     identity (`Algebra.IsPI ℤ R`) with `Ring.upperNilradical R = ⊥`, every nonzero two-sided
     ideal `I` of `R` contains a nonzero central element (`∃ c ∈ I, c ∈ Subring.center R ∧ c ≠ 0`).
3. **Concrete `[Nontrivial]` witnesses**:
   - `Matrix.exists_mem_center_ne_zero_fin_two_rat`: noncommutative PI witness on
     `Matrix (Fin 2) (Fin 2) ℚ`.
   - `Int.exists_mem_center_ne_zero`: commutative PI witness on `ℤ`.

## Main declarations

* `Ring.upperNilradical_quotient_eq_bot`: `Ring.upperNilradical (R ⧸ Ring.upperNilradical R) = ⊥`.
* `Ring.jacobson_polynomial_eq_bot_of_upperNilradical_eq_bot`: Amitsur's theorem
  `Ring.upperNilradical R = ⊥ → Ring.jacobson R[X] = ⊥`.
* `Algebra.IsPI.exists_mem_center_ne_zero_of_upperNilradical_eq_bot`: Rowen's center theorem for
  two-sided `Ideal R`.
* `Algebra.IsPI.exists_mem_center_ne_zero_of_upperNilradical_eq_bot'`: Rowen's center theorem for
  `TwoSidedIdeal R`.
* `Matrix.exists_mem_center_ne_zero_fin_two_rat`, `Int.exists_mem_center_ne_zero`: concrete
  `[Nontrivial]` witnesses.
-/

public section

open Polynomial
open scoped TensorProduct

/-! ### 1. Quotient by Upper Nilradical and Amitsur's Theorem -/

namespace Ring

private lemma isTwoSided_jacobson (R : Type*) [Ring R] : (Ring.jacobson R).IsTwoSided := by
  refine ⟨fun {a b} ha ↦ ?_⟩
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right] at ha ⊢
  intro y
  simpa [mul_assoc] using ha (b * y)

/-- Passing to the quotient by Kőthe's upper nilradical kills all nonzero two-sided nil ideals:
`Ring.upperNilradical (R ⧸ Ring.upperNilradical R) = ⊥`. -/
theorem upperNilradical_quotient_eq_bot (R : Type*) [Ring R] :
    Ring.upperNilradical (R ⧸ Ring.upperNilradical R) = ⊥ := by
  rw [eq_bot_iff]
  conv_lhs => rw [Ring.upperNilradical_def]
  refine sSup_le ?_
  rintro I ⟨hI2, hInil⟩
  let N := Ring.upperNilradical R
  let π := Ideal.Quotient.mk N
  let J : Ideal R := I.comap π
  have hJ2 : J.IsTwoSided := ⟨fun {a b} ha ↦ by
    change π (a * b) ∈ I
    rw [map_mul]
    exact hI2.mul_mem_of_left (π b) ha⟩
  have hJnil : ∀ x ∈ J, IsNilpotent x := by
    intro x hx
    obtain ⟨k, hk⟩ := hInil (π x) hx
    have hxk : x ^ k ∈ N := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
      exact hk
    obtain ⟨m, hm⟩ := Ring.isNilpotent_of_mem_upperNilradical hxk
    exact ⟨k * m, by rwa [pow_mul]⟩
  have hJle : J ≤ N := @Ring.le_upperNilradical_of_forall_isNilpotent R _ J hJ2 hJnil
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hxN : x ∈ N := hJle hy
  rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  exact hxN

private lemma jacobson_poly_coeff_zero_contradiction {R : Type*} [Ring R]
    (hN : Ring.upperNilradical R = ⊥) {f : R[X]} (hfJ : f ∈ Ring.jacobson R[X])
    (hf0 : f ≠ 0) (hfdeg : f.natDegree = 0) : False := by
  have hJ2 : (Ring.jacobson R[X]).IsTwoSided := isTwoSided_jacobson R[X]
  let I : Ideal R := (Ring.jacobson R[X]).comap Polynomial.C
  have hI2 : I.IsTwoSided := ⟨fun {a b} ha ↦ by
    change C (a * b) ∈ Ring.jacobson R[X]
    rw [map_mul]
    exact hJ2.mul_mem_of_left (C b) ha⟩
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have hfc : f.coeff 0 ∈ I := by
      change C (f.coeff 0) ∈ Ring.jacobson R[X]
      rwa [← Polynomial.eq_C_of_natDegree_eq_zero hfdeg]
    rw [hbot, Ideal.mem_bot] at hfc
    exact hf0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hfdeg, hfc, map_zero])
  have hInil : ∀ a ∈ I, IsNilpotent a := by
    intro a ha
    have hunit : IsUnit (1 - C a * X) := by
      have hu := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp ha) (-X)
      simpa [sub_eq_add_neg, mul_neg] using hu
    obtain ⟨u, hu⟩ := hunit
    let g : R[X] := ↑u⁻¹
    have hmul : (1 - C a * X) * g = 1 := by rw [← hu]; exact u.mul_inv
    have hcoeff : ∀ k : ℕ, g.coeff k = a ^ k := by
      intro k
      induction k with
      | zero =>
        have h0 := congrArg (fun p : R[X] ↦ p.coeff 0) hmul
        simpa [sub_mul, mul_assoc] using h0
      | succ k ih =>
        have hk := congrArg (fun p : R[X] ↦ p.coeff (k + 1)) hmul
        have h1 : (1 : R[X]).coeff (k + 1) = 0 := by simp [Polynomial.coeff_one]
        have h2 : (C a * (X * g)).coeff (k + 1) = a * g.coeff k := by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, h2, h1, sub_eq_zero] at hk
        rw [hk, ih, pow_succ']
    refine ⟨g.natDegree + 1, ?_⟩
    rw [← hcoeff (g.natDegree + 1)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self g.natDegree)
  have hIle : I ≤ Ring.upperNilradical R :=
    @Ring.le_upperNilradical_of_forall_isNilpotent R _ I hI2 hInil
  rw [hN, le_bot_iff] at hIle
  exact hI_ne hIle

private lemma exists_mapRingHom_eq_of_forall_mem_range {Z R : Type*} [Ring Z] [Ring R]
    (ι : Z →+* R) {q : R[X]} (hq : ∀ k : ℕ, q.coeff k ∈ Set.range ι) :
    ∃ qZ : Z[X], Polynomial.mapRingHom ι qZ = q := by
  classical
  choose c hc using hq
  refine ⟨∑ k ∈ q.support, Polynomial.monomial k (c k), ?_⟩
  ext k
  rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  have hsum : (∑ i ∈ q.support, Polynomial.monomial i (c i)).coeff k =
      ∑ i ∈ q.support, (Polynomial.monomial i (c i)).coeff k := by simp
  rw [hsum]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  by_cases hk : k ∈ q.support
  · simp [hk, hc k]
  · simp [hk, Polynomial.notMem_support_iff.mp hk]

/-- **Amitsur's Theorem**: if Kőthe's upper nilradical of `R` is trivial
(`Ring.upperNilradical R = ⊥`), then the polynomial ring `R[X]` has trivial Jacobson radical
(`Ring.jacobson R[X] = ⊥`). -/
theorem jacobson_polynomial_eq_bot_of_upperNilradical_eq_bot {R : Type*} [Ring R]
    (hN : Ring.upperNilradical R = ⊥) : Ring.jacobson R[X] = ⊥ := by
  classical
  by_contra hJne
  have hJ2 : (Ring.jacobson R[X]).IsTwoSided := isTwoSided_jacobson R[X]
  have hex : ∃ n : ℕ, ∃ f ∈ Ring.jacobson R[X], f ≠ 0 ∧ f.natDegree = n := by
    have hnot : ¬ ∀ f ∈ Ring.jacobson R[X], f = 0 := fun h ↦
      hJne (eq_bot_iff.mpr fun f hf ↦ Ideal.mem_bot.mpr (h f hf))
    push Not at hnot
    obtain ⟨f, hfJ, hf0⟩ := hnot
    exact ⟨f.natDegree, f, hfJ, hf0, rfl⟩
  let n : ℕ := Nat.find hex
  obtain ⟨f, hfJ, hf0, hfdeg⟩ := Nat.find_spec hex
  have hmin : ∀ p ∈ Ring.jacobson R[X], p.natDegree ≤ n → p.coeff n = 0 → p = 0 := by
    intro p hpJ hpdeg hpn
    by_contra hp0
    have hle : n ≤ p.natDegree := Nat.find_min' hex ⟨p, hpJ, hp0, rfl⟩
    have heq : p.natDegree = n := le_antisymm hpdeg hle
    have hlc : p.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hpn]
    exact hp0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · exact jacobson_poly_coeff_zero_contradiction hN hfJ hf0 (hfdeg.trans hn0)
  · let B : Ideal R :=
      { carrier := {a : R | ∃ p ∈ Ring.jacobson R[X], p.natDegree ≤ n ∧ p.coeff n = a}
        zero_mem' := ⟨0, Ideal.zero_mem _, by simp, by simp⟩
        add_mem' := by
          rintro a b ⟨p, hpJ, hpdeg, rfl⟩ ⟨q, hqJ, hqdeg, rfl⟩
          exact ⟨p + q, Ideal.add_mem _ hpJ hqJ,
            (Polynomial.natDegree_add_le p q).trans (max_le hpdeg hqdeg), by simp⟩
        smul_mem' := by
          rintro r a ⟨p, hpJ, hpdeg, rfl⟩
          refine ⟨C r * p, Ideal.mul_mem_left _ (C r) hpJ, ?_, by simp⟩
          exact (Polynomial.natDegree_C_mul_le r p).trans hpdeg }
    have hB2 : B.IsTwoSided := ⟨fun {a r} ha ↦ by
      rcases ha with ⟨p, hpJ, hpdeg, rfl⟩
      refine ⟨p * C r, hJ2.mul_mem_of_left (C r) hpJ, ?_, by simp⟩
      exact (Polynomial.natDegree_mul_C_le p r).trans hpdeg⟩
    have hBne : B ≠ ⊥ := by
      intro hbot
      have hfB : f.coeff n ∈ B := ⟨f, hfJ, hfdeg.le, rfl⟩
      rw [hbot, Ideal.mem_bot] at hfB
      exact hf0 (hmin f hfJ hfdeg.le hfB)
    have hBnil : ∀ a ∈ B, IsNilpotent a := by
      intro a ha
      by_cases ha0 : a = 0
      · rw [ha0]; exact IsNilpotent.zero
      · rcases ha with ⟨p, hpJ, hpdeg, hpn⟩
        have hcomm_a : p * C a = C a * p := by
          have hqJ : p * C a - C a * p ∈ Ring.jacobson R[X] :=
            Ideal.sub_mem _ (hJ2.mul_mem_of_left (C a) hpJ) (Ideal.mul_mem_left _ (C a) hpJ)
          have hqdeg : (p * C a - C a * p).natDegree ≤ n :=
            (Polynomial.natDegree_sub_le _ _).trans <| max_le
              ((Polynomial.natDegree_mul_C_le p a).trans hpdeg)
              ((Polynomial.natDegree_C_mul_le a p).trans hpdeg)
          have hqn : (p * C a - C a * p).coeff n = 0 := by simp [hpn]
          exact sub_eq_zero.mp (hmin _ hqJ hqdeg hqn)
        have hcomm_p_coeff : ∀ i : ℕ, p.coeff i * a = a * p.coeff i := fun i ↦ by
          simpa using congrArg (fun q : R[X] ↦ q.coeff i) hcomm_a
        have hcomm_all : ∀ i j : ℕ, p.coeff j * p.coeff i = p.coeff i * p.coeff j := by
          intro i
          have hqJ : p * C (p.coeff i) - C (p.coeff i) * p ∈ Ring.jacobson R[X] :=
            Ideal.sub_mem _ (hJ2.mul_mem_of_left (C (p.coeff i)) hpJ)
              (Ideal.mul_mem_left _ (C (p.coeff i)) hpJ)
          have hqdeg : (p * C (p.coeff i) - C (p.coeff i) * p).natDegree ≤ n :=
            (Polynomial.natDegree_sub_le _ _).trans <| max_le
              ((Polynomial.natDegree_mul_C_le p (p.coeff i)).trans hpdeg)
              ((Polynomial.natDegree_C_mul_le (p.coeff i) p).trans hpdeg)
          have hqn : (p * C (p.coeff i) - C (p.coeff i) * p).coeff n = 0 := by
            simp [hpn, hcomm_p_coeff i]
          have hq0 : p * C (p.coeff i) = C (p.coeff i) * p :=
            sub_eq_zero.mp (hmin _ hqJ hqdeg hqn)
          intro j
          simpa using congrArg (fun q : R[X] ↦ q.coeff j) hq0
        let S : Set R := Set.range p.coeff
        let C₀ : Subring R := Subring.centralizer S
        let Z : Subring C₀ := Subring.center C₀
        let ι : Z →+* R := C₀.subtype.comp Z.subtype
        have hι_inj : Function.Injective ι :=
          Subtype.val_injective.comp Subtype.val_injective
        have hp_mem_range : ∀ k : ℕ, (1 - p).coeff k ∈ Set.range ι := by
          intro k
          have hpk_C0 : p.coeff k ∈ C₀ := Subring.mem_centralizer_iff.mpr fun g hg ↦ by
            rcases hg with ⟨j, rfl⟩; exact hcomm_all k j
          have hpk_Z : (⟨p.coeff k, hpk_C0⟩ : C₀) ∈ Z :=
            Subring.mem_center_iff.mpr fun g ↦ Subtype.ext <|
              (Subring.mem_centralizer_iff.mp g.2 (p.coeff k) ⟨k, rfl⟩).symm
          by_cases hk0 : k = 0
          · subst hk0
            refine ⟨1 - ⟨⟨p.coeff 0, hpk_C0⟩, hpk_Z⟩, ?_⟩
            simp [ι]
          · refine ⟨-⟨⟨p.coeff k, hpk_C0⟩, hpk_Z⟩, ?_⟩
            simp [ι, Polynomial.coeff_one, hk0]
        have hunit : IsUnit (1 - p) := by
          have hu := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hpJ) (-1)
          simpa [sub_eq_add_neg] using hu
        obtain ⟨u, hu⟩ := hunit
        let v : R[X] := ↑u⁻¹
        have huv : (1 - p) * v = 1 := by rw [← hu]; exact u.mul_inv
        have hvu : v * (1 - p) = 1 := by rw [← hu]; exact u.inv_mul
        have hv_comm : ∀ c ∈ C₀, ∀ k : ℕ, c * v.coeff k = v.coeff k * c := by
          intro c hc
          have hcp : C c * p = p * C c := by
            ext k
            simpa using (Subring.mem_centralizer_iff.mp hc (p.coeff k) ⟨k, rfl⟩).symm
          have hcu : C c * (1 - p) = (1 - p) * C c := by
            rw [mul_sub, sub_mul, mul_one, one_mul, hcp]
          have hcv : C c * v = v * C c := calc
            C c * v = (v * (1 - p)) * (C c * v) := by rw [hvu, one_mul]
            _ = v * ((1 - p) * C c) * v := by simp only [mul_assoc]
            _ = v * (C c * (1 - p)) * v := by rw [hcu]
            _ = v * C c * ((1 - p) * v) := by simp only [mul_assoc]
            _ = v * C c := by rw [huv, mul_one]
          intro k
          simpa using congrArg (fun q : R[X] ↦ q.coeff k) hcv
        have hv_mem_range : ∀ k : ℕ, v.coeff k ∈ Set.range ι := by
          intro k
          have hvk_C0 : v.coeff k ∈ C₀ := Subring.mem_centralizer_iff.mpr fun g hg ↦ by
            rcases hg with ⟨j, rfl⟩
            have hj_C0 : p.coeff j ∈ C₀ := Subring.mem_centralizer_iff.mpr fun h hh ↦ by
              rcases hh with ⟨l, rfl⟩; exact hcomm_all j l
            exact hv_comm (p.coeff j) hj_C0 k
          have hvk_Z : (⟨v.coeff k, hvk_C0⟩ : C₀) ∈ Z :=
            Subring.mem_center_iff.mpr fun g ↦ Subtype.ext (hv_comm g.1 g.2 k)
          exact ⟨⟨⟨v.coeff k, hvk_C0⟩, hvk_Z⟩, rfl⟩
        obtain ⟨pZ, hpZ⟩ := exists_mapRingHom_eq_of_forall_mem_range ι hp_mem_range
        obtain ⟨vZ, hvZ⟩ := exists_mapRingHom_eq_of_forall_mem_range ι hv_mem_range
        have hpv : pZ * vZ = 1 := Polynomial.map_injective ι hι_inj <| by
          change Polynomial.mapRingHom ι (pZ * vZ) = Polynomial.mapRingHom ι 1
          rw [map_mul, hpZ, hvZ, huv, map_one]
        have hvp : vZ * pZ = 1 := Polynomial.map_injective ι hι_inj <| by
          change Polynomial.mapRingHom ι (vZ * pZ) = Polynomial.mapRingHom ι 1
          rw [map_mul, hvZ, hpZ, hvu, map_one]
        have hpZ_unit : IsUnit pZ := ⟨⟨pZ, vZ, hpv, hvp⟩, rfl⟩
        have hnil_Z : IsNilpotent (pZ.coeff n) :=
          (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp hpZ_unit).2 n hn_pos.ne'
        have hnil_neg : IsNilpotent (-a) := by
          have hmap : ι (pZ.coeff n) = -a := by
            have := congrArg (fun q : R[X] ↦ q.coeff n) hpZ
            rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_sub,
              Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ (hn_pos.ne' h).elim,
              zero_sub, hpn] at this
            exact this
          rw [← hmap]
          exact hnil_Z.map ι
        simpa using hnil_neg.neg
    have hBle : B ≤ Ring.upperNilradical R :=
      @Ring.le_upperNilradical_of_forall_isNilpotent R _ B hB2 hBnil
    rw [hN, le_bot_iff] at hBle
    exact hBne hBle

end Ring

/-! ### 2. Primitive Quotients of `R[X]` for Proper Integer PI-Rings -/

namespace Algebra

section PrimitiveQuotientStructure

universe u

private lemma satisfiesPoly_polynomial_of_multilinear {K A : Type*} [CommSemiring K]
    [Ring A] [Algebra K A] {m : ℕ} {c : Equiv.Perm (Fin m) → K}
    (hsat : SatisfiesPoly K A (FreeAlgebra.multilinearPoly K c)) :
    SatisfiesPoly K A[X] (FreeAlgebra.multilinearPoly K c) := by
  rw [Algebra.satisfiesPoly_multilinearPoly_iff] at hsat ⊢
  ext p
  rw [zero_apply]
  suffices h0 : Algebra.multilinearEval K A[X] c p = 0 by simp [h0]
  have hmono : ∀ (e : Fin m → ℕ) (a : Fin m → A),
      Algebra.multilinearEval K A[X] c (fun i ↦ Polynomial.monomial (e i) (a i)) = 0 := by
    intro e a
    rw [Algebra.multilinearEval_apply]
    have hprod : ∀ σ : Equiv.Perm (Fin m),
        (List.ofFn fun i : Fin m ↦ Polynomial.monomial (e (σ i)) (a (σ i))).prod =
          Polynomial.monomial (∑ i : Fin m, e i) (List.ofFn fun i : Fin m ↦ a (σ i)).prod := by
      intro σ
      have haux : ∀ (k : ℕ) (ek : Fin k → ℕ) (ak : Fin k → A),
          (List.ofFn fun i : Fin k ↦ Polynomial.monomial (ek i) (ak i)).prod =
            Polynomial.monomial (∑ i : Fin k, ek i) (List.ofFn ak).prod := by
        intro k; induction k with
        | zero => intro ek ak; simp
        | succ k ihk =>
          intro ek ak
          rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ,
            ihk (fun i ↦ ek i.succ) (fun i ↦ ak i.succ), Polynomial.monomial_mul_monomial]
      rw [haux m (fun i ↦ e (σ i)) (fun i ↦ a (σ i)), Equiv.sum_comp σ e]
    simp_rw [hprod, Polynomial.smul_monomial, ← map_sum (Polynomial.monomial (∑ i, e i))]
    have h0 : ∑ σ : Equiv.Perm (Fin m), c σ • (List.ofFn fun i : Fin m ↦ a (σ i)).prod = 0 := by
      simpa [Algebra.multilinearEval_apply] using congrArg (fun f ↦ f a) hsat
    rw [h0, map_zero]
  suffices hrec : ∀ (k : ℕ) (hk : k ≤ m) (w : Fin m → A[X]),
      (∀ i : Fin m, k ≤ i.1 → ∃ (ei : ℕ) (ai : A), w i = Polynomial.monomial ei ai) →
      Algebra.multilinearEval K A[X] c w = 0 from
    hrec m le_rfl p (fun i hi ↦ absurd i.2 (not_lt_of_ge hi))
  intro k; induction k with
  | zero =>
    intro _ w hw
    choose e a hea using fun i : Fin m ↦ hw i (Nat.zero_le _)
    rw [funext hea]; exact hmono e a
  | succ k ih =>
    intro hk w hw
    let ik : Fin m := ⟨k, hk⟩
    have hstep : ∀ q : A[X],
        Algebra.multilinearEval K A[X] c (Function.update w ik q) = 0 := by
      intro q
      refine Polynomial.induction_on' q (fun p₁ p₂ hp₁ hp₂ ↦ ?_) (fun n r ↦ ?_)
      · rw [MultilinearMap.map_update_add, hp₁, hp₂, add_zero]
      · refine ih (Nat.le_of_succ_le hk) (Function.update w ik (Polynomial.monomial n r)) ?_
        intro i hi
        by_cases hik : i = ik
        · subst hik; exact ⟨n, r, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne hik]
          exact hw i (Nat.lt_of_le_of_ne hi fun hval ↦ hik (Fin.ext hval.symm))
    simpa using hstep (w ik)

private lemma ringChar_eq_zero_or_prime_of_isPrimeRing (Q : Type*) [Ring Q] [IsPrimeRing Q] :
    ringChar Q = 0 ∨ Nat.Prime (ringChar Q) := by
  by_cases h0 : ringChar Q = 0
  · exact Or.inl h0
  · right
    have hne1 : ringChar Q ≠ 1 := by
      intro h1
      have h10 : (1 : Q) = 0 := by
        simpa using (ringChar.spec Q 1).mpr (h1 ▸ dvd_rfl)
      exact one_ne_zero h10
    refine Nat.prime_def.mpr ⟨by omega, fun a ha ↦ ?_⟩
    obtain ⟨b, hab⟩ := ha
    have hab0 : ((a : Q) * (b : Q)) = 0 := by
      rw [← Nat.cast_mul, ← hab]; exact (ringChar.spec Q (ringChar Q)).mpr dvd_rfl
    have hprime : (a : Q) = 0 ∨ (b : Q) = 0 := by
      refine (isPrimeRing_iff_forall_mul_mul_eq_zero.mp ‹IsPrimeRing Q›).2
        (a : Q) (b : Q) fun r ↦ ?_
      rw [Nat.cast_comm, mul_assoc, hab0, mul_zero]
    rcases hprime with ha0 | hb0
    · have hdvd : ringChar Q ∣ a := (ringChar.spec Q a).mp ha0
      have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h ↦ h0 (by simp [hab, h])
      exact Or.inr (le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) ⟨b, hab⟩)
        (Nat.le_of_dvd ha_pos hdvd))
    · have hdvd : ringChar Q ∣ b := (ringChar.spec Q b).mp hb0
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h ↦ h0 (by simp [hab, h])
      have hle : ringChar Q ≤ b := Nat.le_of_dvd hb_pos hdvd
      have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h ↦ h0 (by simp [hab, h])
      have ha1 : a = 1 := by nlinarith
      exact Or.inl ha1

private lemma satisfiesPoly_rat_tensor_of_int {R₀ : Type*} [Ring R₀] {f : FreeAlgebra ℤ ℕ}
    (hsat : SatisfiesPoly ℤ R₀ f) :
    SatisfiesPoly ℚ (ℚ ⊗[ℤ] R₀) (FreeAlgebra.mapRingHom (Int.castRingHom ℚ) f) := by
  classical
  intro v
  let supp := (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support
  let Svars : Finset ℕ := supp.biUnion fun w ↦ w.toList.toFinset
  have hex_clear : ∀ z : ℚ ⊗[ℤ] R₀, ∃ (n : ℕ) (a : R₀), n ≠ 0 ∧ (n : ℚ) • z = (1 : ℚ) ⊗ₜ[ℤ] a := by
    intro z
    refine TensorProduct.inductionOn z (fun q r ↦ ?_)
      (fun z₁ z₂ ⟨n₁, a₁, hn₁, h₁⟩ ⟨n₂, a₂, hn₂, h₂⟩ ↦ ?_)
    · refine ⟨q.den, q.num • r, q.den_ne_zero, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num,
        ← mul_one (q.num : ℚ), ← zsmul_eq_mul, TensorProduct.smul_tmul]
    · refine ⟨n₁ * n₂, n₂ • a₁ + n₁ • a₂, mul_ne_zero hn₁ hn₂, ?_⟩
      rw [Nat.cast_mul, smul_add, mul_comm (n₁ : ℚ), mul_smul, h₁, mul_comm (n₂ : ℚ), mul_smul, h₂,
        TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
        ← nsmul_eq_mul, ← nsmul_eq_mul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
  choose n_of a_of hn_of ha_of using fun x : ℕ ↦ hex_clear (v x)
  let M : ℕ := ∏ x ∈ Svars, n_of x
  have hM_ne : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hn_of x
  have hM_q : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_ne
  let a : ℕ → R₀ := fun x ↦
    if hx : x ∈ Svars then (∏ y ∈ Svars.erase x, n_of y) • a_of x else 0
  have ha_eq : ∀ x ∈ Svars, (M : ℚ) • v x = (1 : ℚ) ⊗ₜ[ℤ] a x := by
    intro x hx
    have hM_split : M = (∏ y ∈ Svars.erase x, n_of y) * n_of x := by
      rw [mul_comm]; exact (Finset.mul_prod_erase Svars n_of hx).symm
    simp only [a, hx, ↓reduceDIte]
    rw [hM_split, Nat.cast_mul, mul_smul, ha_of x, ← TensorProduct.smul_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, ← nsmul_eq_mul, TensorProduct.smul_tmul]
  let d : ℕ := f.totalDegree
  let f_part : ℕ → FreeAlgebra ℤ ℕ := fun j ↦
    ∑ w ∈ supp.filter (fun w ↦ w.toList.length = j),
      FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι ℤ)).prod
  have hf_sum : f = ∑ j ∈ Finset.range (d + 1), f_part j := by
    have hfg := FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm_apply_apply f
    conv_lhs => rw [← hfg]
    have hsum_all : ∑ w ∈ supp, FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι ℤ)).prod =
        f := by
      apply FreeAlgebra.ext; intro w
      rw [FreeAlgebra.wordCoeff_sum]
      let wcHom : FreeAlgebra ℤ ℕ →+ ℤ :=
        { toFun := fun g ↦ FreeAlgebra.wordCoeff g w
          map_zero' := FreeAlgebra.wordCoeff_zero w
          map_add' := fun g₁ g₂ ↦ FreeAlgebra.wordCoeff_add g₁ g₂ w }
      have hterm : ∀ u ∈ supp, FreeAlgebra.wordCoeff
          (FreeAlgebra.wordCoeff f u • (u.toList.map (FreeAlgebra.ι ℤ)).prod) w =
          if w = u then FreeAlgebra.wordCoeff f u else 0 := fun u _ ↦ by
        change wcHom (FreeAlgebra.wordCoeff f u • (u.toList.map (FreeAlgebra.ι ℤ)).prod) = _
        rw [map_zsmul, zsmul_eq_mul]
        change FreeAlgebra.wordCoeff f u *
          FreeAlgebra.wordCoeff (u.toList.map (FreeAlgebra.ι ℤ)).prod w = _
        rw [FreeAlgebra.wordCoeff_list_prod_map_ι]
        by_cases hwu : w = u
        · subst hwu; simp
        · simp [hwu, show w.toList ≠ u.toList from fun h ↦ hwu (FreeMonoid.ext h)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      by_cases hw : w ∈ supp
      · simp [hw]
      · simp only [hw, ↓reduceIte]
        rw [FreeAlgebra.wordCoeff_def]
        exact (Finsupp.notMem_support_iff.mp hw).symm
    rw [hfg, ← hsum_all]
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun w hw ↦ ?_) _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (FreeAlgebra.length_le_totalDegree
      (Finsupp.mem_support_iff.mp hw)))
  let cvec : ℕ → ℚ ⊗[ℤ] R₀ := fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] FreeAlgebra.lift ℤ a (f_part j)
  have hvan_int : ∀ t : ℤ, ∑ j ∈ Finset.range (d + 1), (t : ℚ) ^ j • cvec j = 0 := by
    intro t
    have h0 : FreeAlgebra.lift ℤ (fun x ↦ t • a x) f = 0 := hsat (fun x ↦ t • a x)
    have hscale : ∀ j : ℕ, FreeAlgebra.lift ℤ (fun x ↦ t • a x) (f_part j) =
        t ^ j • FreeAlgebra.lift ℤ a (f_part j) := by
      intro j
      simp only [f_part, map_sum, map_zsmul, map_list_prod, List.map_map, Function.comp_def,
        FreeAlgebra.lift_ι_apply]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hlen : w.toList.length = j := (Finset.mem_filter.mp hw).2
      have hlprod : ∀ l : List ℕ, (l.map fun x ↦ t • a x).prod = t ^ l.length • (l.map a).prod := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ', smul_mul_smul_comm]
          rfl
      rw [hlprod, hlen, smul_comm]
    rw [hf_sum, map_sum] at h0
    simp_rw [hscale] at h0
    have htmul : ((1 : ℚ) ⊗ₜ[ℤ] (∑ j ∈ Finset.range (d + 1),
        t ^ j • FreeAlgebra.lift ℤ a (f_part j)) : ℚ ⊗[ℤ] R₀) = 0 := by
      rw [h0, TensorProduct.tmul_zero]
    rw [TensorProduct.tmul_sum] at htmul
    rw [← htmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      ← Int.cast_pow, ← zsmul_eq_mul, TensorProduct.smul_tmul]
  have hcvec_zero : ∀ j ∈ Finset.range (d + 1), cvec j = 0 := by
    intro j hj
    rw [← Module.forall_dual_apply_eq_zero_iff ℚ]
    intro φ
    let poly : ℚ[X] := ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (φ (cvec i))
    have hroots : ∀ t : ℤ, poly.IsRoot (t : ℚ) := by
      intro t
      rw [Polynomial.IsRoot, ← Polynomial.coe_evalRingHom, map_sum]
      have hφ := congrArg φ (hvan_int t)
      rw [map_sum, map_zero] at hφ
      rw [← hφ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Polynomial.eval_monomial, mul_comm]
    have hinf : Set.Infinite {q : ℚ | poly.IsRoot q} :=
      Set.Infinite.mono (s := Set.range (Int.cast : ℤ → ℚ))
        (by rintro _ ⟨t, rfl⟩; exact hroots t)
        (Set.infinite_range_of_injective Int.cast_injective)
    have hpoly0 : poly = 0 := Polynomial.eq_zero_of_infinite_isRoot poly hinf
    have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff j) hpoly0
    have hsum : (∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (φ (cvec i))).coeff j =
        ∑ i ∈ Finset.range (d + 1), (Polynomial.monomial i (φ (cvec i))).coeff j := by
      simp
    rw [hsum, Polynomial.coeff_zero] at hcoeff
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply] at hcoeff
    simpa [Finset.sum_ite_eq', hj] using hcoeff
  rw [hf_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hpart_eq : (M : ℚ) ^ j • FreeAlgebra.lift ℚ v
      (FreeAlgebra.mapRingHom (Int.castRingHom ℚ) (f_part j)) = cvec j := by
    rw [FreeAlgebra.lift_mapRingHom_intCast]
    simp only [cvec, f_part, map_sum, map_zsmul, map_list_prod, List.map_map, Function.comp_def,
      FreeAlgebra.lift_ι_apply, TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwsupp : w ∈ supp := (Finset.mem_filter.mp hw).1
    have hlen : w.toList.length = j := (Finset.mem_filter.mp hw).2
    have hlist : (M : ℚ) ^ w.toList.length • (w.toList.map v).prod =
        (1 : ℚ) ⊗ₜ[ℤ] (w.toList.map a).prod := by
      have haux : ∀ l : List ℕ, (∀ x ∈ l, x ∈ Svars) →
          (M : ℚ) ^ l.length • (l.map v).prod = (1 : ℚ) ⊗ₜ[ℤ] (l.map a).prod := by
        intro l; induction l with
        | nil => intro _; simp [Algebra.TensorProduct.one_def]
        | cons x xs ih =>
          intro hxs
          have hxS : x ∈ Svars := hxs x List.mem_cons_self
          have hxsS : ∀ y ∈ xs, y ∈ Svars := fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
          rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons, List.map_cons,
            List.prod_cons, ← smul_mul_smul_comm, ha_eq x hxS, ih hxsS,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact haux w.toList fun x hx ↦
        Finset.mem_biUnion.mpr ⟨w, hwsupp, List.mem_toFinset.mpr hx⟩
    rw [← hlen, smul_comm, hlist, TensorProduct.tmul_smul]
  have h0 : (M : ℚ) ^ j • FreeAlgebra.lift ℚ v
      (FreeAlgebra.mapRingHom (Int.castRingHom ℚ) (f_part j)) = 0 :=
    hpart_eq.trans (hcvec_zero j hj)
  exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero j hM_q)

private lemma exists_center_pi_of_primitive_quotient {R : Type u} [Ring R]
    {f : FreeAlgebra ℤ ℕ} (hunit : f.HasUnitWordCoeff) (hsat : SatisfiesPoly ℤ R f)
    (P : Ideal R[X]) (hP : P.IsPrimitive) :
    have : P.IsTwoSided := hP.isTwoSided
    IsSimpleRing (R[X] ⧸ P) ∧
      ∃ (d : ℕ) (fZ : FreeAlgebra (Subring.center (R[X] ⧸ P)) (Fin d)),
        fZ ≠ 0 ∧ fZ.totalDegree ≤ f.totalDegree ∧
        SatisfiesPoly (Subring.center (R[X] ⧸ P)) (R[X] ⧸ P) fZ := by
  classical
  have : P.IsTwoSided := hP.isTwoSided
  let Q := R[X] ⧸ P
  let π := Ideal.Quotient.mk P
  have hprimQ : IsLeftPrimitiveRing Q :=
    (Ideal.Quotient.isLeftPrimitiveRing_iff_isPrimitive P).mpr hP
  have : IsPrimeRing Q := inferInstance
  rcases ringChar_eq_zero_or_prime_of_isPrimeRing Q with hchar0 | hcharP
  · -- Characteristic 0 case: quotient `R` by integer torsion and base-change to `ℚ`
    have hQ_tf : ∀ (n : ℕ), n ≠ 0 → ∀ q : Q, (n : Q) * q = 0 → q = 0 := by
      intro n hn q hnq
      have hne : (n : Q) ≠ 0 := by
        intro h0; exact hn (Nat.eq_zero_of_zero_dvd (hchar0 ▸ (ringChar.spec Q n).mp h0))
      refine ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp ‹IsPrimeRing Q›).2 (n : Q) q
        fun r ↦ ?_).resolve_left hne
      rw [Nat.cast_comm, mul_assoc, hnq, mul_zero]
    let T : Ideal R :=
      { carrier := {r : R | ∃ n : ℕ, n ≠ 0 ∧ (n : R) * r = 0}
        zero_mem' := ⟨1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro a b ⟨n₁, hn₁, h₁⟩ ⟨n₂, hn₂, h₂⟩
          refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, ?_⟩
          rw [Nat.cast_mul, mul_add]
          have h1' : (n₁ : R) * (n₂ : R) * a = 0 := by
            rw [← Nat.cast_mul, mul_comm n₁ n₂, Nat.cast_mul, mul_assoc, h₁, mul_zero]
          have h2' : (n₁ : R) * (n₂ : R) * b = 0 := by rw [mul_assoc, h₂, mul_zero]
          rw [h1', h2', add_zero]
        smul_mem' := by
          rintro s a ⟨n, hn, ha⟩
          exact ⟨n, hn, by rw [smul_eq_mul, ← mul_assoc, Nat.cast_comm, mul_assoc, ha, mul_zero]⟩ }
    have hT2 : T.IsTwoSided := ⟨fun {a b} ha ↦ by
      rcases ha with ⟨n, hn, hna⟩
      exact ⟨n, hn, by rw [← mul_assoc, hna, zero_mul]⟩⟩
    let R₀ := R ⧸ T
    have hR₀_tf : ∀ u : nonZeroDivisors ℤ, Function.Injective ((u : ℤ) • · : R₀ → R₀) := by
      rintro ⟨z, hz⟩ x y hxy
      rw [← sub_eq_zero] at hxy ⊢
      rw [← smul_sub] at hxy
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x - y)
      rw [← hr] at hxy ⊢
      rw [← map_zsmul, Ideal.Quotient.eq_zero_iff_mem] at hxy
      obtain ⟨n, hn, hnzr⟩ := hxy
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine ⟨n * z.natAbs,
        mul_ne_zero hn (Int.natAbs_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz)), ?_⟩
      have h1 : (n : R) * (z • r) = 0 := hnzr
      rcases Int.natAbs_eq z with hz_eq | hz_eq
      · rw [Nat.cast_mul, mul_assoc, show (z.natAbs : R) * r = z • r by
          conv_rhs => rw [hz_eq]
          rw [natCast_zsmul, nsmul_eq_mul]]
        exact h1
      · have hneg : (n : R) * (-(z • r)) = 0 := by rw [mul_neg, h1, neg_zero]
        rw [Nat.cast_mul, mul_assoc, show (z.natAbs : R) * r = -(z • r) by
          conv_rhs => rw [hz_eq]
          rw [neg_zsmul, neg_neg, natCast_zsmul, nsmul_eq_mul]]
        exact hneg
    have hsat_R₀ : SatisfiesPoly ℤ R₀ f :=
      hsat.of_surjective (Ideal.Quotient.mkₐ ℤ T) Ideal.Quotient.mk_surjective
    have hsat_RQ : SatisfiesPoly ℚ (ℚ ⊗[ℤ] R₀) (FreeAlgebra.mapRingHom (Int.castRingHom ℚ) f) :=
      satisfiesPoly_rat_tensor_of_int hsat_R₀
    let fQ : FreeAlgebra ℚ ℕ := FreeAlgebra.mapRingHom (Int.castRingHom ℚ) f
    have hfQ_ne : fQ ≠ 0 := by
      obtain ⟨w₀, hw₀⟩ := hunit
      intro h0
      have hwc := congrArg (fun g ↦ FreeAlgebra.wordCoeff g w₀) h0
      rw [FreeAlgebra.wordCoeff_mapRingHom, FreeAlgebra.wordCoeff_zero] at hwc
      have h1 : ((FreeAlgebra.wordCoeff f w₀ : ℤ) : ℚ) = 0 := hwc
      exact hw₀.ne_zero (Int.cast_eq_zero.mp h1)
    have hfQ_deg : fQ.totalDegree ≤ f.totalDegree := by
      rw [FreeAlgebra.totalDegree_le_iff]; intro w hw
      rw [FreeAlgebra.wordCoeff_mapRingHom] at hw
      exact FreeAlgebra.length_le_totalDegree fun h0 ↦ hw (by simp [h0])
    obtain ⟨⟨cQ, hcQ1, hsat_cQ⟩, _, _⟩ :=
      Algebra.exists_multilinear_satisfiesPoly_of_ne_zero hfQ_ne hfQ_deg hsat_RQ
    let m' : ℕ := fQ.totalDegree
    have hsat_RQX : SatisfiesPoly ℚ (ℚ ⊗[ℤ] R₀)[X] (FreeAlgebra.multilinearPoly ℚ cQ) :=
      satisfiesPoly_polynomial_of_multilinear hsat_cQ
    let D : ℕ := ∏ σ : Equiv.Perm (Fin m'), (cQ σ).den
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ ↦ (cQ σ).den_ne_zero
    let cZ : Equiv.Perm (Fin m') → ℤ := fun σ ↦
      (∏ τ ∈ Finset.univ.erase σ, ((cQ τ).den : ℤ)) * (cQ σ).num
    have hcZ_cast : ∀ σ : Equiv.Perm (Fin m'), (cZ σ : ℚ) = (D : ℚ) * cQ σ := by
      intro σ
      have hD_split : D = (∏ τ ∈ Finset.univ.erase σ, (cQ τ).den) * (cQ σ).den := by
        rw [mul_comm]
        exact (Finset.mul_prod_erase Finset.univ (fun τ ↦ (cQ τ).den) (Finset.mem_univ σ)).symm
      rw [hD_split, Nat.cast_mul, mul_assoc, mul_comm _ (cQ σ), Rat.mul_den_eq_num]
      simp [cZ]
    have hcZ1 : cZ 1 = (D : ℤ) := by
      have h := hcZ_cast 1
      rw [hcQ1, mul_one] at h
      exact Int.cast_injective (α := ℚ) (by simpa using h)
    have hsat_cZ_R₀X : SatisfiesPoly ℤ R₀[X] (FreeAlgebra.multilinearPoly ℤ cZ) := by
      let emb : R₀ →+* ℚ ⊗[ℤ] R₀ :=
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := R₀)).toRingHom
      have hemb_inj : Function.Injective emb :=
        PaperLib.IsLocalization.includeRight_injective (nonZeroDivisors ℤ) hR₀_tf
      let embX : R₀[X] →+* (ℚ ⊗[ℤ] R₀)[X] := Polynomial.mapRingHom emb
      have hembX_inj : Function.Injective embX := Polynomial.map_injective emb hemb_inj
      intro v
      apply hembX_inj
      rw [map_zero, FreeAlgebra.lift_multilinearPoly, map_sum]
      have hlhs : ∑ σ : Equiv.Perm (Fin m'),
          embX (cZ σ • (List.ofFn fun i : Fin m' ↦ v (σ i)).prod) =
          (D : ℚ) • FreeAlgebra.lift ℚ (embX ∘ v) (FreeAlgebra.multilinearPoly ℚ cQ) := by
        rw [FreeAlgebra.lift_multilinearPoly, Finset.smul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [map_zsmul, map_list_prod, List.map_ofFn, smul_smul, ← hcZ_cast σ,
          Int.cast_smul_eq_zsmul]
        rfl
      rw [hlhs, hsat_RQX, smul_zero]
    -- Factor `π : R[X] →+* Q` through `R₀[X]`
    have hker_T : ∀ p : R[X], Polynomial.mapRingHom (Ideal.Quotient.mk T) p = 0 → π p = 0 := by
      intro p hp
      have hcoeff_T : ∀ k : ℕ, p.coeff k ∈ T := fun k ↦ by
        have hk := congrArg (fun q : R₀[X] ↦ q.coeff k) hp
        rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero,
          Ideal.Quotient.eq_zero_iff_mem] at hk
        exact hk
      rw [p.as_sum_range, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul]
      obtain ⟨n, hn, hna⟩ := hcoeff_T k
      have hπC : π (C (p.coeff k)) = 0 := by
        apply hQ_tf n hn
        rw [← map_natCast π, ← map_mul, ← map_natCast C, ← map_mul, hna, map_zero, map_zero]
      rw [hπC, zero_mul]
    have hsat_Q : SatisfiesPoly ℤ Q (FreeAlgebra.multilinearPoly ℤ cZ) := by
      intro v
      choose u hu using fun i : Fin m' ↦ Ideal.Quotient.mk_surjective (I := P) (v i)
      have h0 := hsat_cZ_R₀X (fun i ↦ Polynomial.mapRingHom (Ideal.Quotient.mk T) (u i))
      have hmap : Polynomial.mapRingHom (Ideal.Quotient.mk T)
          (FreeAlgebra.lift ℤ u (FreeAlgebra.multilinearPoly ℤ cZ)) = 0 := by
        rw [← h0, FreeAlgebra.lift_multilinearPoly, FreeAlgebra.lift_multilinearPoly, map_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [map_zsmul, map_list_prod, List.map_ofFn]; rfl
      have hπ0 := hker_T _ hmap
      rw [FreeAlgebra.lift_multilinearPoly, map_sum] at hπ0
      rw [FreeAlgebra.lift_multilinearPoly, ← hπ0]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [map_zsmul, map_list_prod, List.map_ofFn]
      congr 2
      exact congrArg List.ofFn (funext fun i ↦ (hu (σ i)).symm)
    have hm'_pos : 1 ≤ m' := by
      by_contra h0
      have hm'0 : m' = 0 := by omega
      have h1 : FreeAlgebra.lift ℤ (fun _ : Fin m' ↦ (0 : Q))
          (FreeAlgebra.multilinearPoly ℤ cZ) = 0 := hsat_Q _
      rw [FreeAlgebra.lift_multilinearPoly] at h1
      have : IsEmpty (Fin m') := ⟨fun i ↦ by have := i.isLt; omega⟩
      have hsub : Subsingleton (Equiv.Perm (Fin m')) := inferInstance
      have huniq : Finset.univ = ({1} : Finset (Equiv.Perm (Fin m'))) := by
        ext σ; simp [Subsingleton.elim σ 1]
      rw [huniq, Finset.sum_singleton, hcZ1] at h1
      have hnil : (List.ofFn fun _ : Fin m' ↦ (0 : Q)).prod = 1 := by
        have hlen : (List.ofFn fun _ : Fin m' ↦ (0 : Q)).length = 0 := by
          rw [List.length_ofFn, hm'0]
        rw [List.eq_nil_of_length_eq_zero hlen, List.prod_nil]
      rw [hnil, natCast_zsmul, nsmul_eq_mul, mul_one] at h1
      exact hD_ne (Nat.eq_zero_of_zero_dvd (hchar0 ▸ (ringChar.spec Q D).mp h1))
    obtain ⟨M, instG, instM, hSimpleM, hFaithM⟩ := isLeftPrimitiveRing_iff.mp hprimQ
    let _ : AddCommGroup M := instG
    let _ : Module Q M := instM
    have : IsSimpleModule Q M := hSimpleM
    have : FaithfulSMul Q M := hFaithM
    have hcZ1_ne : algebraMap ℤ (Module.End Q M) (cZ 1) ≠ 0 := by
      intro h0
      have hD_Q : (D : Q) = 0 := by
        apply eq_of_smul_eq_smul (α := M)
        intro x
        rw [zero_smul]
        have hx := LinearMap.congr_fun h0 x
        rw [hcZ1, Module.algebraMap_end_apply, natCast_zsmul, ← Nat.cast_smul_eq_nsmul Q] at hx
        exact hx
      exact hD_ne (Nat.eq_zero_of_zero_dvd (hchar0 ▸ (ringChar.spec Q D).mp hD_Q))
    have hSimpleQ : IsSimpleRing Q :=
      (Algebra.finrank_end_op_and_algEquiv_matrix_of_multilinear (R := ℤ) (A := Q) (M := M)
        hm'_pos le_rfl hsat_Q hcZ1_ne).2.2.2.2.2.2.1
    let Z := Subring.center Q
    let fZ : FreeAlgebra Z (Fin m') :=
      FreeAlgebra.mapRingHom (Int.castRingHom Z) (FreeAlgebra.multilinearPoly ℤ cZ)
    refine ⟨hSimpleQ, m', fZ, ?_, ?_, ?_⟩
    · intro h0
      have hwc := congrArg (fun g ↦ FreeAlgebra.wordCoeff g
        (FreeMonoid.ofList (List.ofFn (1 : Equiv.Perm (Fin m'))))) h0
      rw [FreeAlgebra.wordCoeff_mapRingHom, FreeAlgebra.wordCoeff_multilinearPoly_ofFn,
        hcZ1, FreeAlgebra.wordCoeff_zero] at hwc
      have hDQ : (D : Q) = 0 := by simpa using congrArg Subtype.val hwc
      exact hD_ne (Nat.eq_zero_of_zero_dvd (hchar0 ▸ (ringChar.spec Q D).mp hDQ))
    · rw [FreeAlgebra.totalDegree_le_iff]; intro w hw
      rw [FreeAlgebra.wordCoeff_mapRingHom] at hw
      have hw0 : FreeAlgebra.wordCoeff (FreeAlgebra.multilinearPoly ℤ cZ) w ≠ 0 :=
        fun h ↦ hw (by rw [h, map_zero])
      by_cases hex : ∃ σ : Equiv.Perm (Fin m'), w = FreeMonoid.ofList (List.ofFn σ)
      · obtain ⟨σ, rfl⟩ := hex
        simpa only [FreeMonoid.toList_ofList, List.length_ofFn] using hfQ_deg
      · push Not at hex
        exact absurd (FreeAlgebra.wordCoeff_multilinearPoly_eq_zero_of_forall_ne ℤ cZ hex) hw0
    · intro v; rw [FreeAlgebra.lift_mapRingHom_intCast]; exact hsat_Q v
  · -- Prime characteristic `p = ringChar Q` case
    have hcharQ : CharP Q (ringChar Q) := ringChar.charP Q
    generalize ringChar Q = p at hcharP hcharQ
    have : Fact p.Prime := ⟨hcharP⟩
    have : CharP Q p := hcharQ
    let : Algebra (ZMod p) Q := ZMod.algebra Q p
    let pR : Ideal R :=
      { carrier := {r : R | ∃ a : R, r = (p : R) * a}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by rw [mul_add]⟩
        smul_mem' := by
          rintro s _ ⟨a, rfl⟩
          exact ⟨s * a, by rw [smul_eq_mul, ← mul_assoc, ← Nat.cast_comm, mul_assoc]⟩ }
    have hpR2 : pR.IsTwoSided := ⟨fun {a b} ha ↦ by
      rcases ha with ⟨x, rfl⟩; exact ⟨x * b, by rw [mul_assoc]⟩⟩
    let Rp := R ⧸ pR
    have hp_Rp : ∀ x : Rp, (p : Rp) * x = 0 := by
      intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← map_natCast (Ideal.Quotient.mk pR), ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨a, rfl⟩
    have : CharP Rp p := by
      rw [charP_iff]
      intro n
      constructor
      · intro hn
        by_contra hndvd
        have hcop : Nat.Coprime n p := (hcharP.coprime_iff_not_dvd.mpr hndvd).symm
        have huv : (1 : ℤ) = (n : ℤ) * Nat.gcdA n p + (p : ℤ) * Nat.gcdB n p := by
          have h := Nat.gcd_eq_gcd_ab n p
          rw [hcop.gcd_eq_one, Nat.cast_one] at h
          exact h
        have h1 : (1 : Rp) = 0 := by
          have h := congrArg (Int.castRingHom Rp) huv
          have hp0 : (p : Rp) = 0 := by simpa using hp_Rp 1
          simp only [map_one, map_add, map_mul, map_natCast, hn, hp0, zero_mul, add_zero] at h
          exact h
        have h1_mem : (1 : R) ∈ pR := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact h1
        rcases h1_mem with ⟨a, ha⟩
        have hQ1 : (1 : Q) = 0 := by
          have h := congrArg (fun r : R ↦ π (C r)) ha
          simp only [map_one, map_mul, map_natCast, CharP.cast_eq_zero Q p, zero_mul] at h
          exact h
        exact one_ne_zero hQ1
      · rintro ⟨k, rfl⟩
        rw [Nat.cast_mul, hp_Rp]
    let : Algebra (ZMod p) Rp := ZMod.algebra Rp p
    have hsat_Rp_Z : SatisfiesPoly ℤ Rp f :=
      hsat.of_surjective (Ideal.Quotient.mkₐ ℤ pR) Ideal.Quotient.mk_surjective
    let fp : FreeAlgebra (ZMod p) ℕ := FreeAlgebra.mapRingHom (Int.castRingHom (ZMod p)) f
    have hsat_Rp : SatisfiesPoly (ZMod p) Rp fp := fun v ↦ by
      rw [FreeAlgebra.lift_mapRingHom_intCast]; exact hsat_Rp_Z v
    have hfp_ne : fp ≠ 0 := by
      obtain ⟨w₀, hw₀⟩ := hunit
      intro h0
      have hwc := congrArg (fun g ↦ FreeAlgebra.wordCoeff g w₀) h0
      rw [FreeAlgebra.wordCoeff_mapRingHom, FreeAlgebra.wordCoeff_zero] at hwc
      have hu := hw₀.map (Int.castRingHom (ZMod p))
      rw [hwc] at hu
      exact not_isUnit_zero hu
    have hfp_deg : fp.totalDegree ≤ f.totalDegree := by
      rw [FreeAlgebra.totalDegree_le_iff]; intro w hw
      rw [FreeAlgebra.wordCoeff_mapRingHom] at hw
      exact FreeAlgebra.length_le_totalDegree fun h0 ↦ hw (by simp [h0])
    obtain ⟨w_top, hw_top_ne, hw_top_len⟩ :=
      FreeAlgebra.exists_wordCoeff_ne_zero_length_eq_totalDegree hfp_ne
    have hw_top_unit : IsUnit (FreeAlgebra.wordCoeff fp w_top) := by
      set c₀ : ZMod p := FreeAlgebra.wordCoeff fp w_top
      have hv_ne : c₀.val ≠ 0 := fun h0 ↦ hw_top_ne ((ZMod.val_eq_zero c₀).mp h0)
      have hv_lt : c₀.val < p := ZMod.val_lt c₀
      have hcop : Nat.Coprime c₀.val p :=
        (hcharP.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hv_ne) hv_lt)).symm
      have hbez : (1 : ZMod p) = (c₀.val : ZMod p) * (Nat.gcdA c₀.val p : ZMod p) +
          (p : ZMod p) * (Nat.gcdB c₀.val p : ZMod p) := by
        have h := congrArg (Int.castRingHom (ZMod p)) (Nat.gcd_eq_gcd_ab c₀.val p)
        simpa [hcop.gcd_eq_one] using h
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] at hbez
      exact ⟨⟨c₀, (Nat.gcdA c₀.val p : ZMod p), hbez.symm, (mul_comm _ _).trans hbez.symm⟩, rfl⟩
    obtain ⟨⟨cp, hcp1, hsat_cp⟩, _, hnt_m'⟩ :=
      Algebra.exists_multilinear_satisfiesPoly_of_satisfiesPoly (R := ZMod p) (A := Rp)
        le_rfl hfp_deg hw_top_len hw_top_unit hsat_Rp
    let m' : ℕ := fp.totalDegree
    have hsat_RpX : SatisfiesPoly (ZMod p) Rp[X] (FreeAlgebra.multilinearPoly (ZMod p) cp) :=
      satisfiesPoly_polynomial_of_multilinear hsat_cp
    have hker_pR : ∀ g : R[X], Polynomial.mapRingHom (Ideal.Quotient.mk pR) g = 0 → π g = 0 := by
      intro g hg
      rw [g.as_sum_range, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul]
      have hk := congrArg (fun q : Rp[X] ↦ q.coeff k) hg
      rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero,
        Ideal.Quotient.eq_zero_iff_mem] at hk
      rcases hk with ⟨a, ha⟩
      have hπC : π (C (g.coeff k)) = 0 := by
        rw [ha, map_mul, map_natCast, map_mul, map_natCast, CharP.cast_eq_zero Q p, zero_mul]
      rw [hπC, zero_mul]
    have hsat_Q : SatisfiesPoly (ZMod p) Q (FreeAlgebra.multilinearPoly (ZMod p) cp) := by
      intro v
      choose u hu using fun i : Fin m' ↦ Ideal.Quotient.mk_surjective (I := P) (v i)
      let liftC : Equiv.Perm (Fin m') → ℤ := fun σ ↦ (cp σ).val
      have hcastC : ∀ σ, ((liftC σ : ℤ) : ZMod p) = cp σ := fun σ ↦ by
        simp [liftC]
      have h0 := hsat_RpX (fun i ↦ Polynomial.mapRingHom (Ideal.Quotient.mk pR) (u i))
      have hmap : Polynomial.mapRingHom (Ideal.Quotient.mk pR)
          (FreeAlgebra.lift ℤ u (FreeAlgebra.multilinearPoly ℤ liftC)) = 0 := by
        rw [← h0, FreeAlgebra.lift_multilinearPoly, FreeAlgebra.lift_multilinearPoly, map_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [map_zsmul, map_list_prod, List.map_ofFn, ← hcastC σ, zsmul_eq_mul,
          Algebra.smul_def (r := ((liftC σ : ℤ) : ZMod p)), map_intCast]
        rfl
      have hπ0 := hker_pR _ hmap
      rw [FreeAlgebra.lift_multilinearPoly, map_sum] at hπ0
      rw [FreeAlgebra.lift_multilinearPoly, ← hπ0]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [map_zsmul, map_list_prod, List.map_ofFn, ← hcastC σ, zsmul_eq_mul,
        Algebra.smul_def (r := ((liftC σ : ℤ) : ZMod p)), map_intCast]
      congr 2
      exact congrArg List.ofFn (funext fun i ↦ (hu (σ i)).symm)
    have hcp_deg : (FreeAlgebra.multilinearPoly (ZMod p) cp).totalDegree ≤ f.totalDegree := by
      rw [FreeAlgebra.totalDegree_le_iff]; intro w hw
      by_cases hex : ∃ σ : Equiv.Perm (Fin m'), w = FreeMonoid.ofList (List.ofFn σ)
      · obtain ⟨σ, rfl⟩ := hex
        simpa only [FreeMonoid.toList_ofList, List.length_ofFn] using hfp_deg
      · push Not at hex
        exact absurd (FreeAlgebra.wordCoeff_multilinearPoly_eq_zero_of_forall_ne (ZMod p) cp hex) hw
    have hSimpleQ : IsSimpleRing Q := by
      obtain ⟨M, hM_max, hM_core⟩ :=
        (isLeftPrimitiveRing_iff_exists_isMaximal_forall_mul_mem (R := Q)).mp hprimQ
      let N := Q ⧸ M
      have : IsSimpleModule Q N :=
        isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM_max)
      have : FaithfulSMul Q N := by
        rw [← Module.annihilator_eq_bot, Submodule.eq_bot_iff]
        intro r hr
        refine hM_core r fun x ↦ (Submodule.Quotient.mk_eq_zero M).mp
          (Module.mem_annihilator.mp hr (Submodule.Quotient.mk x))
      let : Module (ZMod p) N := Module.compHom N (algebraMap (ZMod p) Q)
      have : IsScalarTower (ZMod p) Q N :=
        IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      have hRp_nt : Nontrivial Rp := ⟨⟨1, 0, fun h10 ↦ by
        have h1 : Polynomial.mapRingHom (Ideal.Quotient.mk pR) (1 : R[X]) = 0 := by
          rw [map_one]; simpa using congrArg C h10
        exact (one_ne_zero : (1 : Q) ≠ 0) (by simpa using hker_pR 1 h1)⟩⟩
      have hm'_pos : 1 ≤ m' := (hnt_m' hRp_nt).1
      have : Nontrivial (Module.End Q N) := by
        have : Nontrivial N := IsSimpleModule.nontrivial Q N
        refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
        obtain ⟨x, hx⟩ := exists_ne (0 : N)
        have h0 := congrArg (fun g : Module.End Q N ↦ g x) h
        exact hx (by simpa using h0)
      have hc1_ne : algebraMap (ZMod p) (Module.End Q N) (cp 1) ≠ 0 := by
        rw [hcp1, map_one]; exact one_ne_zero
      exact (Algebra.finrank_end_op_and_algEquiv_matrix_of_multilinear (R := ZMod p) (A := Q)
        (M := N) hm'_pos le_rfl hsat_Q (τ := 1) hc1_ne).2.2.2.2.2.2.1
    let Z := Subring.center Q
    have : CharP Z p := by
      rw [charP_iff]
      intro n
      have hsub : (n : Z) = 0 ↔ (n : Q) = 0 := by
        constructor <;> intro h
        · simpa using congrArg Subtype.val h
        · exact Subtype.ext h
      rw [hsub, CharP.cast_eq_zero_iff Q p]
    let φZ : ZMod p →+* Z := ZMod.castHom (dvd_refl p) Z
    let fZ : FreeAlgebra Z (Fin m') :=
      FreeAlgebra.mapRingHom φZ (FreeAlgebra.multilinearPoly (ZMod p) cp)
    refine ⟨hSimpleQ, m', fZ, ?_, ?_, ?_⟩
    · intro h0
      have hwc := congrArg (fun g ↦ FreeAlgebra.wordCoeff g
        (FreeMonoid.ofList (List.ofFn (1 : Equiv.Perm (Fin m'))))) h0
      rw [FreeAlgebra.wordCoeff_mapRingHom, FreeAlgebra.wordCoeff_multilinearPoly_ofFn,
        hcp1, map_one, FreeAlgebra.wordCoeff_zero] at hwc
      exact one_ne_zero hwc
    · rw [FreeAlgebra.totalDegree_le_iff]; intro w hw
      rw [FreeAlgebra.wordCoeff_mapRingHom] at hw
      have hw0 : FreeAlgebra.wordCoeff (FreeAlgebra.multilinearPoly (ZMod p) cp) w ≠ 0 :=
        fun h ↦ hw (by rw [h, map_zero])
      exact (FreeAlgebra.totalDegree_le_iff.mp hcp_deg) w hw0
    · intro v
      have hZ_lift : FreeAlgebra.lift Z v fZ =
          FreeAlgebra.lift (ZMod p) v (FreeAlgebra.multilinearPoly (ZMod p) cp) := by
        simp only [fZ, FreeAlgebra.multilinearPoly_def, map_sum, map_smul, map_list_prod,
          List.map_ofFn]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Algebra.smul_def, map_mul, FreeAlgebra.mapRingHom_algebraMap, map_mul,
          AlgHom.commutes, Algebra.smul_def]
        congr 1
        · obtain ⟨n, hn⟩ := ZMod.intCast_surjective (cp σ)
          rw [← hn]
          simp [φZ]
        · simp [map_list_prod, List.map_ofFn, Function.comp_def, FreeAlgebra.mapRingHom_ι]
      rw [hZ_lift]
      exact hsat_Q v

end PrimitiveQuotientStructure

/-! ### 3. Rowen's Center Theorem -/

section RowenCenter

universe u

private lemma formanekEval_eq_zero_baseChange_of_infinite {Z Q : Type*} [Field Z] [Infinite Z]
    [Ring Q] [Algebra Z Q] [FiniteDimensional Z Q] {n : ℕ}
    (hvan : ∀ (x : Q) (y : Fin n → Q), Algebra.formanekEval n x y = 0)
    (L : Type*) [Field L] [Algebra Z L] :
    ∀ (xL : L ⊗[Z] Q) (yL : Fin n → L ⊗[Z] Q), Algebra.formanekEval n xL yL = 0 := by
  let r : ℕ := Module.finrank Z Q
  let b : Module.Basis (Fin r) Z Q := Module.finBasis Z Q
  let P := MvPolynomial (Fin r) Z
  let coord : Fin r → (P ⊗[Z] Q →ₗ[Z] P) := fun ℓ ↦
    _root_.TensorProduct.lift <|
      LinearMap.mk₂ Z (fun (p : P) (q : Q) ↦ b.coord ℓ q • p)
        (fun p₁ p₂ q ↦ smul_add _ p₁ p₂)
        (fun z p q ↦ (smul_comm z (b.coord ℓ q) p).symm)
        (fun p q₁ q₂ ↦ by rw [map_add, add_smul])
        (fun z p q ↦ by rw [map_smul, smul_eq_mul, mul_smul])
  have hcoord_tmul : ∀ ℓ (p : P) (q : Q), coord ℓ (p ⊗ₜ[Z] q) = b.coord ℓ q • p :=
    fun _ _ _ ↦ rfl
  have hsum_coord : ∀ z : P ⊗[Z] Q, ∑ ℓ : Fin r, coord ℓ z ⊗ₜ[Z] b ℓ = z := by
    intro z
    refine TensorProduct.inductionOn z (fun p q ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ ?_)
    · simp_rw [hcoord_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
      exact congrArg (p ⊗ₜ[Z] ·) (b.sum_repr q)
    · simp_rw [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, h₁, h₂]
  have hpure_y : ∀ (y : Fin n → Q) (xL : L ⊗[Z] Q),
      Algebra.formanekEval n xL (fun i ↦ (1 : L) ⊗ₜ[Z] y i) = 0 := by
    intro y
    let X_gen : P ⊗[Z] Q := ∑ j : Fin r, MvPolynomial.X j ⊗ₜ[Z] b j
    let Y_gen : Fin n → P ⊗[Z] Q := fun i ↦ (1 : P) ⊗ₜ[Z] y i
    let W : P ⊗[Z] Q := Algebra.formanekEval n X_gen Y_gen
    have hW_zero : W = 0 := by
      rw [← hsum_coord W]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      have hcoord0 : coord ℓ W = 0 := by
        apply MvPolynomial.funext
        intro t
        rw [map_zero]
        let ev : P ⊗[Z] Q →ₐ[Z] Q :=
          Algebra.TensorProduct.lift ((Algebra.ofId Z Q).comp (MvPolynomial.aeval t))
            (AlgHom.id Z Q) (fun _ _ ↦ Algebra.commutes _ _)
        have hcomm : ∀ z : P ⊗[Z] Q, MvPolynomial.eval t (coord ℓ z) = b.coord ℓ (ev z) := by
          intro z
          refine TensorProduct.inductionOn z (fun p q ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ ?_)
          · rw [hcoord_tmul, ← MvPolynomial.aeval_eq_eval, map_smul, smul_eq_mul]
            change b.coord ℓ q * MvPolynomial.aeval t p =
              b.coord ℓ (algebraMap Z Q (MvPolynomial.aeval t p) * q)
            rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
          · simp [h₁, h₂]
        rw [hcomm W]
        have hevW : ev W = Algebra.formanekEval n (ev X_gen) (fun i ↦ ev (Y_gen i)) :=
          RingHom.map_formanekEval ev.toRingHom n X_gen Y_gen
        rw [hevW, hvan, map_zero]
      rw [hcoord0, TensorProduct.zero_tmul]
    have hxL_repr : ∀ xL : L ⊗[Z] Q, ∃ t : Fin r → L, xL = ∑ j : Fin r, t j ⊗ₜ[Z] b j := by
      intro xL
      refine TensorProduct.inductionOn xL (fun l q ↦ ?_)
        (fun _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ ⟨t₁ + t₂, by
          simp_rw [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib, ← ht₁, ← ht₂]⟩)
      refine ⟨fun j ↦ b.coord j q • l, ?_⟩
      simp_rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, Module.Basis.coord_apply,
        b.sum_repr]
    intro xL
    obtain ⟨t, rfl⟩ := hxL_repr xL
    let φ : P ⊗[Z] Q →ₐ[Z] L ⊗[Z] Q :=
      Algebra.TensorProduct.map (MvPolynomial.aeval t) (AlgHom.id Z Q)
    have hφX : φ X_gen = ∑ j : Fin r, t j ⊗ₜ[Z] b j := by
      simp [X_gen, φ, P]
    have hφY : (fun i ↦ φ (Y_gen i)) = fun i ↦ (1 : L) ⊗ₜ[Z] y i := by
      ext i; simp [Y_gen, φ]
    have hφW : φ W = Algebra.formanekEval n (∑ j : Fin r, t j ⊗ₜ[Z] b j)
        (fun i ↦ (1 : L) ⊗ₜ[Z] y i) := by
      rw [← hφX, ← hφY]; exact RingHom.map_formanekEval φ.toRingHom n X_gen Y_gen
    rw [← hφW, hW_zero, map_zero]
  intro xL yL
  rw [← Algebra.formanekMultilinearMap_apply (R := L) n xL yL]
  suffices hrec : ∀ (k : ℕ) (hk : k ≤ n) (w : Fin n → L ⊗[Z] Q),
      (∀ i : Fin n, k ≤ i.1 → ∃ qi : Q, w i = (1 : L) ⊗ₜ[Z] qi) →
      Algebra.formanekMultilinearMap L n xL w = 0 from
    hrec n le_rfl yL (fun i hi ↦ absurd i.2 (not_lt_of_ge hi))
  intro k; induction k with
  | zero =>
    intro _ w hw
    choose y hy using fun i : Fin n ↦ hw i (Nat.zero_le _)
    rw [funext hy, Algebra.formanekMultilinearMap_apply]
    exact hpure_y y xL
  | succ k ih =>
    intro hk w hw
    let ik : Fin n := ⟨k, hk⟩
    have hstep : ∀ z : L ⊗[Z] Q,
        Algebra.formanekMultilinearMap L n xL (Function.update w ik z) = 0 := by
      intro z
      refine TensorProduct.inductionOn z (fun l q ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ ?_)
      · have hsmul : l ⊗ₜ[Z] q = l • ((1 : L) ⊗ₜ[Z] q) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsmul, MultilinearMap.map_update_smul]
        have h0 : Algebra.formanekMultilinearMap L n xL
            (Function.update w ik ((1 : L) ⊗ₜ[Z] q)) = 0 := by
          refine ih (Nat.le_of_succ_le hk) _ fun i hi ↦ ?_
          by_cases hik : i = ik
          · subst hik; exact ⟨q, Function.update_self _ _ _⟩
          · rw [Function.update_of_ne hik]
            exact hw i (Nat.lt_of_le_of_ne hi fun hval ↦ hik (Fin.ext hval.symm))
        rw [h0, smul_zero]
      · rw [MultilinearMap.map_update_add, h₁, h₂, add_zero]
    simpa using hstep (w ik)

private lemma exists_formanekEval_ne_zero_of_simple_pi {Q : Type u} [Ring Q] [IsSimpleRing Q]
    {d m₀ : ℕ} {fZ : FreeAlgebra (Subring.center Q) (Fin d)}
    (hfZ : fZ ≠ 0) (hfZ_deg : fZ.totalDegree ≤ m₀)
    (hsat_Z : SatisfiesPoly (Subring.center Q) Q fZ) :
    let _ : Field (Subring.center Q) := (IsSimpleRing.isField_center Q).toField
    let _ : Algebra.IsCentral (Subring.center Q) Q :=
      ⟨fun x hx ↦ ⟨⟨x, Subring.mem_center_iff.mpr fun g ↦
        Subalgebra.mem_center_iff.mp hx g⟩, rfl⟩⟩
    ∃ (x : Q) (y : Fin (TauCeti.Algebra.deg (Subring.center Q) Q) → Q),
      Algebra.formanekEval (TauCeti.Algebra.deg (Subring.center Q) Q) x y ≠ 0 := by
  classical
  let Z := Subring.center Q
  let _ : Field Z := (IsSimpleRing.isField_center Q).toField
  have hZ_cent : Algebra.IsCentral Z Q :=
    ⟨fun x hx ↦ ⟨⟨x, Subring.mem_center_iff.mpr fun g ↦
      Subalgebra.mem_center_iff.mp hx g⟩, rfl⟩⟩
  obtain ⟨hfin, hdeg_pos, hfinrank, _, ⟨eSplit⟩⟩ :=
    IsSimpleRing.finiteDimensional_center_of_satisfiesPoly hfZ hfZ_deg hsat_Z
  let nP : ℕ := TauCeti.Algebra.deg Z Q
  change ∃ (x : Q) (y : Fin nP → Q), Algebra.formanekEval nP x y ≠ 0
  by_contra hvan
  push Not at hvan
  by_cases hfinZ : Finite Z
  · have hfinQ : Finite Q := Module.finite_of_finite Z
    obtain ⟨_, _, m, D, hD_div, hD_alg, hm_pos, _, ⟨eQD⟩⟩ :=
      IsLeftPrimitiveRing.exists_algEquiv_matrix_divisionRing_of_satisfiesPoly (K := Z) (A := Q)
        hfZ hfZ_deg hsat_Z
    let _ : DivisionRing D := hD_div
    let _ : Algebra Z D := hD_alg
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    have hMat_cent : Algebra.IsCentral Z (Matrix (Fin m) (Fin m) D) :=
      Algebra.IsCentral.of_algEquiv Z Q _ eQD
    have hD_cent : Algebra.IsCentral Z D := Algebra.IsCentral.of_matrix Z D (Fin m)
    have hscal_inj : Function.Injective
        (Matrix.scalarAlgHom (Fin m) Z : D →ₐ[Z] Matrix (Fin m) (Fin m) D) :=
      fun _ _ h ↦ Matrix.scalar_inj.mp (by simpa only [Matrix.scalarAlgHom_apply] using h)
    have hfinM : Finite (Matrix (Fin m) (Fin m) D) := Finite.of_equiv Q eQD.toEquiv
    have hfinD : Finite D := Finite.of_injective _ hscal_inj
    let _ : Field D := littleWedderburn D
    have hbij : Function.Bijective (algebraMap Z D) := by
      refine ⟨(algebraMap Z D).injective, fun d ↦ ?_⟩
      have hd_cent : d ∈ Subalgebra.center Z D :=
        Subalgebra.mem_center_iff.mpr fun g ↦ mul_comm g d
      exact hD_cent.out hd_cent
    let eZD : Z ≃ₐ[Z] D := AlgEquiv.ofBijective (Algebra.ofId Z D) hbij
    let eMatZ : Q ≃ₐ[Z] Matrix (Fin m) (Fin m) Z :=
      eQD.trans eZD.symm.mapMatrix
    have hm_eq : m = nP := by
      have h1 : Module.finrank Z Q = m ^ 2 := by
        rw [eMatZ.toLinearEquiv.finrank_eq, Module.finrank_matrix]
        simp [sq]
      have hsq : m ^ 2 = nP ^ 2 := h1.symm.trans hfinrank
      nlinarith
    subst hm_eq
    obtain ⟨X, Y, hne⟩ := Matrix.exists_formanekEval_ne_zero Z hdeg_pos
    have h0 : Algebra.formanekEval nP X Y = 0 := by
      have := congrArg eMatZ.toRingHom (hvan (eMatZ.symm X) (fun i ↦ eMatZ.symm (Y i)))
      rw [RingHom.map_formanekEval eMatZ.toRingHom, map_zero] at this
      simpa [Function.comp_def] using this
    exact hne h0
  · have : Infinite Z := not_finite_iff_infinite.mp hfinZ
    have hvanL := formanekEval_eq_zero_baseChange_of_infinite (Z := Z) hvan (AlgebraicClosure Z)
    obtain ⟨X, Y, hne⟩ := Matrix.exists_formanekEval_ne_zero (AlgebraicClosure Z) hdeg_pos
    have h0 : Algebra.formanekEval nP X Y = 0 := by
      have := congrArg eSplit.toRingHom (hvanL (eSplit.symm X) (fun i ↦ eSplit.symm (Y i)))
      rw [RingHom.map_formanekEval eSplit.toRingHom, map_zero] at this
      simpa [Function.comp_def] using this
    exact hne h0

private lemma formanekEval_mem_twoSidedIdeal {A : Type*} [Ring A] {I : Ideal A} [hI2 : I.IsTwoSided]
    {n : ℕ} (hn : 1 ≤ n) (x : A) {y : Fin n → A} (hy : ∀ i, y i ∈ I) :
    Algebra.formanekEval n x y ∈ I := by
  rw [Algebra.formanekEval_def]
  refine Ideal.sum_mem I fun k _ ↦ ?_
  rw [Algebra.formanekPolyEval_def]
  refine Ideal.sum_mem I fun e _ ↦ ?_
  refine zsmul_mem ?_ _
  rw [Algebra.formanekMonomialEval_def]
  refine Ideal.mul_mem_left I _ ?_
  rcases n with _ | m
  · omega
  · rw [List.ofFn_succ, List.prod_cons]
    refine hI2.mul_mem_of_left _ (hI2.mul_mem_of_left _ ?_)
    exact hy _

/-- **Rowen's Center Theorem**: let `R` be a ring satisfying a proper integer polynomial identity
(`Algebra.IsPI ℤ R`) with trivial upper nilradical (`Ring.upperNilradical R = ⊥`). Then every
nonzero two-sided ideal `I` of `R` contains a nonzero element of the center `Subring.center R`. -/
theorem IsPI.exists_mem_center_ne_zero_of_upperNilradical_eq_bot
    {R : Type u} [Ring R] [Algebra.IsPI ℤ R] (hN : Ring.upperNilradical R = ⊥)
    {I : Ideal R} [hI2 : I.IsTwoSided] (hI : I ≠ ⊥) :
    ∃ c ∈ I, c ∈ Subring.center R ∧ c ≠ 0 := by
  classical
  have hJ_RX : Ring.jacobson R[X] = ⊥ :=
    Ring.jacobson_polynomial_eq_bot_of_upperNilradical_eq_bot hN
  obtain ⟨f₀, hunit₀, hsat₀⟩ := Algebra.IsPI.exists_satisfiesPoly (R := ℤ) (A := R)
  let m₀ : ℕ := f₀.totalDegree
  let IX : Ideal R[X] :=
    { carrier := {p : R[X] | ∀ k : ℕ, p.coeff k ∈ I}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun hp hq k ↦ by simpa using Ideal.add_mem I (hp k) (hq k)
      smul_mem' := fun q p hp k ↦ by
        change (q * p).coeff k ∈ I
        rw [Polynomial.coeff_mul]
        exact Ideal.sum_mem I fun ij _ ↦ Ideal.mul_mem_left I _ (hp ij.2) }
  have hIX2 : IX.IsTwoSided := ⟨fun {p q} hp k ↦ by
    change (p * q).coeff k ∈ I
    rw [Polynomial.coeff_mul]
    exact Ideal.sum_mem I fun ij _ ↦ hI2.mul_mem_of_left _ (hp ij.1)⟩
  have hex_a : ∃ a ∈ I, a ≠ 0 := by
    by_contra h; push Not at h
    exact hI (eq_bot_iff.mpr fun a ha ↦ Ideal.mem_bot.mpr (h a ha))
  obtain ⟨a₀, ha₀I, ha₀_ne⟩ := hex_a
  have hCa₀_IX : C a₀ ∈ IX := fun k ↦ by
    rw [Polynomial.coeff_C]; split_ifs
    · exact ha₀I
    · exact Ideal.zero_mem I
  have hCa₀_ne : (C a₀ : R[X]) ≠ 0 := by simpa using ha₀_ne
  -- Formanek vanishing for `n > m₀ / 2` on all of `R[X]`
  have hform_high : ∀ (n : ℕ), m₀ / 2 < n → ∀ (x : R[X]) (y : Fin n → R[X]),
      Algebra.formanekEval n x y = 0 := by
    intro n hn x y
    by_contra hne
    obtain ⟨P, hP, hnotP⟩ :=
      (TauCeti.Ring.jacobson_eq_bot_iff_forall_ne_zero_exists_isPrimitive_notMem R[X]).mp
        hJ_RX _ hne
    have : P.IsTwoSided := hP.isTwoSided
    let Q := R[X] ⧸ P
    obtain ⟨hSimpleQ, dP, fZ, hfZ_ne, hfZ_deg, hfZ_sat⟩ :=
      exists_center_pi_of_primitive_quotient hunit₀ hsat₀ P hP
    let Z := Subring.center Q
    let _ : Field Z := (IsSimpleRing.isField_center Q).toField
    obtain ⟨_, _, _, h2nP, ⟨eSplit⟩⟩ :=
      IsSimpleRing.finiteDimensional_center_of_satisfiesPoly hfZ_ne hfZ_deg hfZ_sat
    have hnP_lt : TauCeti.Algebra.deg Z Q < n := by
      change 2 * TauCeti.Algebra.deg Z Q ≤ m₀ at h2nP
      omega
    let φ : Q →ₐ[Z] AlgebraicClosure Z ⊗[Z] Q := Algebra.TensorProduct.includeRight
    have hφ_inj : Function.Injective φ :=
      Algebra.TensorProduct.includeRight_injective (algebraMap Z (AlgebraicClosure Z)).injective
    let ψ : Q →+* Matrix (Fin (TauCeti.Algebra.deg Z Q))
        (Fin (TauCeti.Algebra.deg Z Q)) (AlgebraicClosure Z) :=
      eSplit.toRingHom.comp φ.toRingHom
    have hψ_inj : Function.Injective ψ := eSplit.injective.comp hφ_inj
    have h0_mat : ψ (Ideal.Quotient.mk P (Algebra.formanekEval n x y)) = 0 := by
      rw [RingHom.map_formanekEval (Ideal.Quotient.mk P), RingHom.map_formanekEval ψ]
      exact Matrix.formanekEval_eq_zero_of_lt hnP_lt _ _
    have h0_Q : Ideal.Quotient.mk P (Algebra.formanekEval n x y) = 0 :=
      hψ_inj (h0_mat.trans (map_zero ψ).symm)
    exact hnotP ((Ideal.Quotient.eq_zero_iff_mem).mp h0_Q)
  -- Check `1 ≤ m₀ / 2`
  have h1_le_half : 1 ≤ m₀ / 2 := by
    by_contra hlt
    have h0 : Algebra.formanekEval 1 (0 : R[X]) (fun _ ↦ C a₀) = 0 :=
      hform_high 1 (by omega) 0 (fun _ ↦ C a₀)
    rw [Algebra.formanekEval_one] at h0
    exact hCa₀_ne h0
  -- Choose maximum `n ∈ [1, m₀ / 2]` where `formanekEval n` does not vanish on `IX`
  let S : Finset ℕ := (Finset.Icc 1 (m₀ / 2)).filter fun n ↦
    ∃ x ∈ IX, ∃ y : Fin n → R[X], (∀ i, y i ∈ IX) ∧ Algebra.formanekEval n x y ≠ 0
  have h1_mem_S : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, h1_le_half⟩,
      0, Ideal.zero_mem IX, fun _ ↦ C a₀, fun _ ↦ hCa₀_IX, ?_⟩
    simpa [Algebra.formanekEval_one] using hCa₀_ne
  let n : ℕ := S.max' ⟨1, h1_mem_S⟩
  have hn_mem : n ∈ S := Finset.max'_mem S ⟨1, h1_mem_S⟩
  have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_mem).1).1
  obtain ⟨x₀, hx₀, y₀, hy₀, hg_ne⟩ := (Finset.mem_filter.mp hn_mem).2
  let g : R[X] := Algebra.formanekEval n x₀ y₀
  have hg_IX : g ∈ IX := formanekEval_mem_twoSidedIdeal hn_pos x₀ hy₀
  have hvan_above : ∀ k : ℕ, n < k → ∀ x ∈ IX, ∀ y : Fin k → R[X], (∀ i, y i ∈ IX) →
      Algebra.formanekEval k x y = 0 := by
    intro k hk x hx y hy
    by_cases hkh : k ≤ m₀ / 2
    · by_contra hne
      have hkS : k ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkh⟩, x, hx, y, hy, hne⟩
      have hle : k ≤ n := Finset.le_max' S k hkS
      omega
    · exact hform_high k (by omega) x y
  -- Prove `g ∈ Subring.center R[X]`
  have hg_cent : g ∈ Subring.center R[X] := by
    rw [Subring.mem_center_iff]
    intro s
    rw [← sub_eq_zero]
    by_contra hcomm_ne
    obtain ⟨P, hP, hnotP⟩ :=
      (TauCeti.Ring.jacobson_eq_bot_iff_forall_ne_zero_exists_isPrimitive_notMem R[X]).mp
        hJ_RX _ hcomm_ne
    have : P.IsTwoSided := hP.isTwoSided
    let Q := R[X] ⧸ P
    let π := Ideal.Quotient.mk P
    obtain ⟨hSimpleQ, dP, fZ, hfZ_ne, hfZ_deg, hfZ_sat⟩ :=
      exists_center_pi_of_primitive_quotient hunit₀ hsat₀ P hP
    let Z := Subring.center Q
    let _ : Field Z := (IsSimpleRing.isField_center Q).toField
    obtain ⟨_, _, _, _, ⟨eSplit⟩⟩ :=
      IsSimpleRing.finiteDimensional_center_of_satisfiesPoly hfZ_ne hfZ_deg hfZ_sat
    let nP : ℕ := TauCeti.Algebra.deg Z Q
    let IQ : Ideal Q := IX.map π
    have hIQ2 : IQ.IsTwoSided := ⟨fun {a b} ha ↦ by
      obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp ha
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul]
      exact Ideal.mem_map_of_mem π (hIX2.mul_mem_of_left _ hp)⟩
    rcases eq_bot_or_eq_top IQ.toTwoSided with hIQ_bot | hIQ_top
    · have hbot : IQ = ⊥ := by
        simpa [Ideal.asIdeal_toTwoSided] using congrArg TwoSidedIdeal.asIdeal hIQ_bot
      have hπg : π g = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem π hg_IX)
      have h0 : π (s * g - g * s) = 0 := by
        rw [map_sub, map_mul, map_mul, hπg, mul_zero, zero_mul, sub_self]
      exact hnotP ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    · have htop : IQ = ⊤ := by
        simpa [Ideal.asIdeal_toTwoSided] using congrArg TwoSidedIdeal.asIdeal hIQ_top
      have hIX_surj : ∀ q : Q, ∃ p ∈ IX, π p = q := fun q ↦ by
        have hmem : q ∈ IQ := htop.symm ▸ Submodule.mem_top
        exact (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hmem
      have hnP_le : nP ≤ n := by
        by_contra hlt
        push Not at hlt
        obtain ⟨xq, yq, hq_ne⟩ := exists_formanekEval_ne_zero_of_simple_pi hfZ_ne hfZ_deg hfZ_sat
        obtain ⟨xp, hxp, hπx⟩ := hIX_surj xq
        choose yp hyp hπy using fun i : Fin nP ↦ hIX_surj (yq i)
        have h0 := hvan_above nP hlt xp hxp yp hyp
        have hq0 : Algebra.formanekEval nP xq yq = 0 := by
          have := congrArg π h0
          rw [RingHom.map_formanekEval π, map_zero, hπx] at this
          have hcomp : π ∘ yp = yq := funext hπy
          rwa [hcomp] at this
        exact hq_ne hq0
      let φ : Q →ₐ[Z] AlgebraicClosure Z ⊗[Z] Q := Algebra.TensorProduct.includeRight
      have hφ_inj : Function.Injective φ :=
        Algebra.TensorProduct.includeRight_injective (algebraMap Z (AlgebraicClosure Z)).injective
      let ψ : Q →+* Matrix (Fin nP) (Fin nP) (AlgebraicClosure Z) :=
        eSplit.toRingHom.comp φ.toRingHom
      have hψ_inj : Function.Injective ψ := eSplit.injective.comp hφ_inj
      have hψ_comm : ψ (π (s * g - g * s)) = 0 := by
        rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul]
        rcases lt_or_eq_of_le hnP_le with hlt | heq
        · have hψg : ψ (π g) = 0 := by
            rw [RingHom.map_formanekEval π, RingHom.map_formanekEval ψ]
            exact Matrix.formanekEval_eq_zero_of_lt hlt _ _
          rw [hψg, mul_zero, zero_mul, sub_self]
        · have hmem : ∀ (k : ℕ) (hk : k = nP)
              (y : Fin k → Matrix (Fin nP) (Fin nP) (AlgebraicClosure Z)),
              Algebra.formanekEval k (ψ (π x₀)) y ∈ Subalgebra.center (AlgebraicClosure Z)
                (Matrix (Fin nP) (Fin nP) (AlgebraicClosure Z)) := by
            rintro _ rfl y; exact Matrix.formanekEval_mem_center _ _
          have hcent : ψ (π g) ∈ Subalgebra.center (AlgebraicClosure Z)
              (Matrix (Fin nP) (Fin nP) (AlgebraicClosure Z)) := by
            rw [RingHom.map_formanekEval π, RingHom.map_formanekEval ψ]
            exact hmem n heq.symm _
          rw [Subalgebra.mem_center_iff.mp hcent (ψ (π s)), sub_self]
      exact hnotP ((Ideal.Quotient.eq_zero_iff_mem).mp (hψ_inj (hψ_comm.trans (map_zero ψ).symm)))
  -- Extract a nonzero coefficient of `g`
  have hex_k : ∃ k : ℕ, g.coeff k ≠ 0 := by
    by_contra h; push Not at h
    exact hg_ne (by ext k; rw [h k, Polynomial.coeff_zero])
  obtain ⟨k, hk_ne⟩ := hex_k
  refine ⟨g.coeff k, hg_IX k, Subring.mem_center_iff.mpr fun r ↦ ?_, hk_ne⟩
  have hcomm := Subring.mem_center_iff.mp hg_cent (C r)
  simpa using congrArg (fun q : R[X] ↦ q.coeff k) hcomm

/-- `TwoSidedIdeal` variant of Rowen's Center Theorem: in any ring `R` with `[Algebra.IsPI ℤ R]`
and `Ring.upperNilradical R = ⊥`, every nonzero `TwoSidedIdeal R` contains a nonzero central
element. -/
theorem IsPI.exists_mem_center_ne_zero_of_upperNilradical_eq_bot'
    {R : Type u} [Ring R] [Algebra.IsPI ℤ R] (hN : Ring.upperNilradical R = ⊥)
    {I : TwoSidedIdeal R} (hI : I ≠ ⊥) :
    ∃ c ∈ I, c ∈ Subring.center R ∧ c ≠ 0 := by
  have hI_ne : I.asIdeal ≠ ⊥ := fun h ↦ hI (TwoSidedIdeal.asIdeal_injective (by simpa using h))
  obtain ⟨c, hcI, hcZ, hc0⟩ :=
    IsPI.exists_mem_center_ne_zero_of_upperNilradical_eq_bot hN hI_ne
  exact ⟨c, hcI, hcZ, hc0⟩

end RowenCenter

end Algebra

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

/-- Noncommutative `[Nontrivial]` witness for Rowen's Center Theorem on `Matrix (Fin 2) (Fin 2) ℚ`:
it is a noncommutative `ℤ`-PI ring with trivial upper nilradical, so every nonzero two-sided ideal
contains a nonzero central element. -/
theorem Matrix.exists_mem_center_ne_zero_fin_two_rat :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℚ) ∧
      (∃ A B : Matrix (Fin 2) (Fin 2) ℚ, A * B ≠ B * A) ∧
      Algebra.IsPI ℤ (Matrix (Fin 2) (Fin 2) ℚ) ∧
      Ring.upperNilradical (Matrix (Fin 2) (Fin 2) ℚ) = ⊥ ∧
      ∀ (I : Ideal (Matrix (Fin 2) (Fin 2) ℚ)) [I.IsTwoSided], I ≠ ⊥ →
        ∃ c ∈ I, c ∈ Subring.center (Matrix (Fin 2) (Fin 2) ℚ) ∧ c ≠ 0 := by
  have hnc : ∃ A B : Matrix (Fin 2) (Fin 2) ℚ, A * B ≠ B * A := by
    refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hpi : Algebra.IsPI ℤ (Matrix (Fin 2) (Fin 2) ℚ) := by
    have hsatQ := PaperLib.Matrix.satisfiesPoly_standardPoly_two_mul ℚ 2
    have hsatZ : Algebra.SatisfiesPoly ℤ (Matrix (Fin 2) (Fin 2) ℚ)
        (FreeAlgebra.standardPoly ℤ (2 * 2)) := by
      intro v
      have hv := hsatQ v
      rw [FreeAlgebra.standardPoly_def, map_sum] at hv ⊢
      rw [← hv]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [Units.smul_def]
    exact Algebra.IsPI.of_satisfiesPoly_fin
      (PaperLib.FreeAlgebra.hasUnitWordCoeff_standardPoly ℤ (2 * 2))
      hsatZ
  have hN : Ring.upperNilradical (Matrix (Fin 2) (Fin 2) ℚ) = ⊥ := by
    rw [eq_bot_iff]
    intro M hM
    rw [Ideal.mem_bot]
    by_contra hM0
    have hex : ∃ i j : Fin 2, M i j ≠ 0 := by
      by_contra h; push Not at h
      exact hM0 (Matrix.ext fun i j ↦ h i j)
    obtain ⟨i, j, hij⟩ := hex
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ Ring.upperNilradical (Matrix (Fin 2) (Fin 2) ℚ) := by
      have hsum : ∑ k : Fin 2,
          Matrix.single k i (1 : ℚ) * M * Matrix.single j k (M i j)⁻¹ = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Fin.sum_univ_two, hij]
      rw [← hsum]
      refine Ideal.sum_mem _ fun k _ ↦ ?_
      exact (Ring.instIsTwoSidedUpperNilradical _).mul_mem_of_left _
        (Ideal.mul_mem_left _ _ hM)
    obtain ⟨k, hk⟩ := Ring.isNilpotent_of_mem_upperNilradical h1
    rw [one_pow] at hk
    exact one_ne_zero hk
  refine ⟨inferInstance, hnc, hpi, hN, fun I _ hI ↦
    @Algebra.IsPI.exists_mem_center_ne_zero_of_upperNilradical_eq_bot _ _ hpi hN I _ hI⟩

/-- Commutative `[Nontrivial]` witness for Rowen's Center Theorem on `ℤ`: `ℤ` is a `ℤ`-PI ring
with trivial upper nilradical, and every nonzero ideal contains a nonzero central element. -/
theorem Int.exists_mem_center_ne_zero :
    Nontrivial ℤ ∧
      Algebra.IsPI ℤ ℤ ∧
      Ring.upperNilradical ℤ = ⊥ ∧
      ∀ I : Ideal ℤ, I ≠ ⊥ → ∃ c ∈ I, c ∈ Subring.center ℤ ∧ c ≠ 0 := by
  have hN : Ring.upperNilradical ℤ = ⊥ := Ring.upperNilradical_int
  refine ⟨inferInstance, Algebra.isPI_int_self, hN, fun I hI ↦
    Algebra.IsPI.exists_mem_center_ne_zero_of_upperNilradical_eq_bot hN hI⟩
