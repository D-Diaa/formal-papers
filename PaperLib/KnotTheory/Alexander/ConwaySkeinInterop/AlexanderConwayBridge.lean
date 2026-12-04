/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Braid.MarkovClosureInterop.BurauRepresentationClosure
public import TauCeti.Algebra.Polynomial.Laurent.Injective
public import TauCeti.KnotTheory.Markov.Alexander
public import TauCeti.KnotTheory.Markov.Conway
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.Burau.Skein
import TauCeti.KnotTheory.Markov.Skein

/-!
# Alexander–Conway Substitution Bridge, Skein Parity, and Palindromic Reciprocity

This module connects the reduced/normalized Burau Alexander invariant of a closed braid with the
Seifert-matrix Conway polynomial across the Laurent polynomial ring `ℤ[T;T⁻¹]` and arbitrary
commutative rings `R`.

## Main definitions

* `KnotTheory.BraidMarkovInterop.markovAlexanderLaurent`: the Conway-normalized Alexander Laurent
  polynomial `Δ_L(s) ∈ ℤ[T;T⁻¹]` in the half-power variable `s = t^{1/2} = T`.
* `KnotTheory.BraidMarkovInterop.evenHalfPoly`: the compressed polynomial `q` extracting the
  even-degree coefficients of a polynomial `p ∈ ℤ[X]`, satisfying `p = q(X²)` when all odd
  coefficients vanish.
* `KnotTheory.BraidMarkovInterop.knotAlexanderLaurent`: the integer-variable Alexander Laurent
  polynomial `Δ_L(t) ∈ ℤ[T;T⁻¹]` obtained by evaluating `evenHalfPoly (∇_L)` at
  `t - 2 + t⁻¹ = (t^{1/2} - t^{-1/2})²`.

## Main results

* `KnotTheory.BraidMarkovInterop.alexander_eq_conway_substitution_bridge`: canonical substitution
  identity `Δ_L(s) = ∇_L(s⁻¹ - s)` in `ℤ[T;T⁻¹]`, together with its universal specialization
  `alexander_eq_conway_substitution_eval₂` over any commutative ring `R` and the bidirectional
  uniqueness theorem `conwayPolynomial_eq_iff_markovAlexanderLaurent_eq`.
* `KnotTheory.BraidMarkovInterop.conwayPolynomial_comp_neg_X` and
  `KnotTheory.BraidMarkovInterop.conwayPolynomial_coeff_parity`: sign symmetry
  `∇_L(-z) = (-1)^(c(L) - 1) ∇_L(z)` and exact degree-parity vanishing of Conway coefficients.
* `KnotTheory.BraidMarkovInterop.conwayPolynomial_eval_zero` and
  `KnotTheory.BraidMarkovInterop.normalizedBurauAlexander_eval_one`: constant-term and `s = 1`
  evaluation theorem (`1` for knots, `0` for multi-component links).
* `KnotTheory.BraidMarkovInterop.alexander_palindromic_symmetry`,
  `KnotTheory.BraidMarkovInterop.alexander_reciprocity_signed`, and
  `KnotTheory.BraidMarkovInterop.invert_knotAlexanderLaurent`: palindromic reciprocity
  `Δ_L(t⁻¹) = Δ_L(t)` for odd-component links (in particular every knot) and signed reciprocity
  `Δ_L(s⁻¹) = (-1)^(c(L) - 1) Δ_L(s)` in full generality.
* `KnotTheory.BraidMarkovInterop.conway_skeinRelation_trefoil_figureEight` and closed-form
  Conway/Alexander evaluations for the unknot, `2`-component unlink, positive and negative Hopf
  links, right- and left-handed trefoil knots, and the figure-eight knot, yielding Markov
  inequivalence witnesses separating them.

## References

* J. H. Conway, *An enumeration of knots and links, and some of their algebraic properties*, in
  *Computational Problems in Abstract Algebra*, Pergamon Press (1970), 329–358.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175,
  Springer (1997), Chapters 6 and 8 (Theorem 8.6).
* J. S. Birman, *Braids, Links, and Mapping Class Groups*, Annals of Mathematics Studies 82,
  Princeton University Press (1974), Chapter 3.
-/

public section

noncomputable section

open scoped LaurentPolynomial Polynomial

open LaurentPolynomial TauCeti TauCeti.BraidGroup TauCeti.KnotTheory

namespace KnotTheory.BraidMarkovInterop

/-! ### Half-power Alexander Laurent polynomial and Conway substitution bridge -/

section AlexanderConwayBridge

/-- The Conway-normalized Alexander Laurent polynomial of a closed braid `β` in the half-power
variable `s = t^{1/2} = T ∈ ℤ[T;T⁻¹]`. -/
def markovAlexanderLaurent (β : MarkovBraid) : ℤ[T;T⁻¹] :=
  β.normalizedBurauAlexander (genericUnit ℤ)

/-- Definitional unfolding of `markovAlexanderLaurent`. -/
theorem markovAlexanderLaurent_def (β : MarkovBraid) :
    markovAlexanderLaurent β = β.normalizedBurauAlexander (genericUnit ℤ) := (rfl)

/-- Markov-equivalent braids have equal Alexander Laurent polynomials. -/
theorem markovAlexanderLaurent_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    markovAlexanderLaurent β = markovAlexanderLaurent γ :=
  h.normalizedBurauAlexander_eq (genericUnit ℤ)

@[simp]
theorem markovAlexanderLaurent_one_strand : markovAlexanderLaurent ⟨0, 1⟩ = 1 := by
  simp [markovAlexanderLaurent_def]

@[simp]
theorem markovAlexanderLaurent_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    markovAlexanderLaurent ⟨n + 1, strandIncl b⟩ = 0 := by
  simp [markovAlexanderLaurent_def]

/-- The Alexander Laurent polynomial satisfies the oriented skein relation
`Δ₊(s) - Δ₋(s) = (s⁻¹ - s) Δ₀(s)` in `ℤ[T;T⁻¹]`. -/
theorem markovAlexanderLaurent_skein {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    markovAlexanderLaurent ⟨n, b * sigma (n := n + 1) i * c⟩ -
        markovAlexanderLaurent ⟨n, b * (sigma (n := n + 1) i)⁻¹ * c⟩ =
      (T (-1) - T 1) * markovAlexanderLaurent ⟨n, b * c⟩ := by
  simpa only [markovAlexanderLaurent_def, genericUnit_inv, genericUnit_val] using
    MarkovBraid.normalizedBurauAlexander_skein b c i (genericUnit ℤ)

/-- **Alexander–Conway substitution bridge**: for every Markov braid `β`, its Conway-normalized
Alexander Laurent polynomial in `s = t^{1/2} = T` equals the Seifert-matrix Conway polynomial
evaluated at `z = s⁻¹ - s = T⁻¹ - T`. -/
theorem alexander_eq_conway_substitution_bridge (β : MarkovBraid) :
    markovAlexanderLaurent β =
      Polynomial.eval₂ LaurentPolynomial.C (T (-1) - T 1) β.conwayPolynomial := by
  have h := MarkovBraid.normalizedBurauAlexander_eq_eval₂_conwayPolynomial β (genericUnit ℤ)
  have hc : Int.castRingHom ℤ[T;T⁻¹] = LaurentPolynomial.C := RingHom.ext_int _ _
  simpa only [markovAlexanderLaurent_def, hc, genericUnit_inv, genericUnit_val] using h

/-- Universal commutative-ring form of the Alexander–Conway substitution bridge at any unit
`s : Rˣ`. -/
theorem alexander_eq_conway_substitution_eval₂ {R : Type*} [CommRing R]
    (β : MarkovBraid) (s : Rˣ) :
    β.normalizedBurauAlexander s =
      Polynomial.eval₂ (Int.castRingHom R) (((s⁻¹ : Rˣ) : R) - (s : R)) β.conwayPolynomial :=
  MarkovBraid.normalizedBurauAlexander_eq_eval₂_conwayPolynomial β s

/-- Specializing `markovAlexanderLaurent β` at any unit `s : Rˣ` of any commutative ring `R`
recovers `β.normalizedBurauAlexander s`. -/
theorem eval₂_markovAlexanderLaurent {R : Type*} [CommRing R] (β : MarkovBraid) (s : Rˣ) :
    LaurentPolynomial.eval₂ (Int.castRingHom R) s (markovAlexanderLaurent β) =
      β.normalizedBurauAlexander s := by
  rw [alexander_eq_conway_substitution_bridge, alexander_eq_conway_substitution_eval₂,
    Polynomial.hom_eval₂]
  have hcomp : (LaurentPolynomial.eval₂ (Int.castRingHom R) s).comp LaurentPolynomial.C =
      Int.castRingHom R := by
    ext
    simp
  rw [hcomp, map_sub, eval₂_T, eval₂_T, zpow_neg_one, zpow_one]

/-- **Bidirectional equivalence**: two closed braids have the same Conway polynomial if and only
if they have the same normalized Alexander Laurent polynomial. -/
theorem conwayPolynomial_eq_iff_markovAlexanderLaurent_eq (β γ : MarkovBraid) :
    β.conwayPolynomial = γ.conwayPolynomial ↔
      markovAlexanderLaurent β = markovAlexanderLaurent γ := by
  rw [alexander_eq_conway_substitution_bridge, alexander_eq_conway_substitution_bridge]
  exact (eval₂_C_T_neg_sub_T_injective (R := ℤ)).eq_iff.symm

end AlexanderConwayBridge

/-! ### Conway skein parity, coefficient degree constraints, and evaluation at zero -/

section ConwayParity

private theorem coeff_comp_neg_X (p : ℤ[X]) (k : ℕ) :
    (p.comp (-Polynomial.X)).coeff k = (-1 : ℤ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    have hneg : (-Polynomial.X : ℤ[X]) ^ n = Polynomial.C ((-1 : ℤ) ^ n) * Polynomial.X ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow, Polynomial.C_pow, Polynomial.C_neg, map_one]
    rw [Polynomial.monomial_comp, hneg, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial_apply]
    by_cases h : k = n
    · subst h
      simp [mul_comm]
    · have h' : n ≠ k := Ne.symm h
      simp [h, h']

/-- **Conway sign-symmetry theorem**: negating the Conway variable multiplies `∇_β(z)` by
`(-1)^(c(β) - 1)`, where `c(β)` is the number of components of the closure of `β`. -/
theorem conwayPolynomial_comp_neg_X (β : MarkovBraid) :
    β.conwayPolynomial.comp (-Polynomial.X) =
      (-1 : ℤ) ^ (β.componentCount - 1) • β.conwayPolynomial := by
  let F : MarkovBraid → ℤ[X] := fun γ => γ.conwayPolynomial
  let G : MarkovBraid → ℤ[X] := fun γ =>
    (-1 : ℤ) ^ (γ.componentCount - 1) • γ.conwayPolynomial.comp (-Polynomial.X)
  have hFG : F = G := by
    refine MarkovBraid.eq_of_skein (R := ℤ[X]) (M := ℤ[X]) 1 Polynomial.X 0
      (fun _ _ h => h.conwayPolynomial_eq)
      (fun _ _ h => by dsimp only [G]; rw [h.componentCount_eq, h.conwayPolynomial_eq])
      (fun n c i => by simpa [F] using MarkovBraid.conwayPolynomial_skein 1 c i)
      (fun n c i => ?_)
      (fun n b => by simp [F])
      (fun n b => by simp [G])
      (by simp [F, G])
    dsimp only [G]
    have hc_eq := componentCount_mul_sigma_eq_mul_sigma_inv 1 c i
    have hflip := neg_one_pow_componentCount_skein_flip 1 c i
    have hskein := congrArg (fun p : ℤ[X] => p.comp (-Polynomial.X))
      (MarkovBraid.conwayPolynomial_skein 1 c i)
    simp only [one_mul, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp] at hskein
    simp only [one_mul] at hc_eq hflip
    simp only [inv_one, Units.val_one, smul_eq_mul, one_mul]
    rw [← hc_eq, ← smul_sub, hskein, hflip, neg_smul, neg_mul, smul_neg, neg_neg, ← mul_smul_comm]
  have hβ := congrFun hFG β
  dsimp only [F, G] at hβ
  have hmul := congrArg (fun p : ℤ[X] => (-1 : ℤ) ^ (β.componentCount - 1) • p) hβ
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at hmul
  exact hmul.symm

/-- For every closed braid with an odd number of components (in particular every knot), the Conway
polynomial is an even polynomial: `∇_β(-z) = ∇_β(z)`. -/
theorem conwayPolynomial_comp_neg_X_of_odd {β : MarkovBraid} (h : Odd β.componentCount) :
    β.conwayPolynomial.comp (-Polynomial.X) = β.conwayPolynomial := by
  rw [conwayPolynomial_comp_neg_X]
  obtain ⟨k, hk⟩ := h
  have hsub : β.componentCount - 1 = 2 * k := by omega
  rw [hsub, pow_mul, neg_one_sq, one_pow, one_smul]

/-- For every closed braid with an even number of components, the Conway polynomial is an odd
polynomial: `∇_β(-z) = -∇_β(z)`. -/
theorem conwayPolynomial_comp_neg_X_of_even {β : MarkovBraid} (h : Even β.componentCount) :
    β.conwayPolynomial.comp (-Polynomial.X) = -β.conwayPolynomial := by
  rw [conwayPolynomial_comp_neg_X]
  have hpos := closure_componentCount_pos β
  obtain ⟨k, hk⟩ := h
  have hodd : Odd (β.componentCount - 1) := ⟨k - 1, by omega⟩
  rw [hodd.neg_one_pow, neg_one_smul]

/-- **Conway coefficient degree-parity constraint**: the `k`-th coefficient of `∇_β(z)` vanishes
whenever `k` and `c(β) - 1` have opposite parity. -/
theorem conwayPolynomial_coeff_parity (β : MarkovBraid) (k : ℕ)
    (hk : k % 2 ≠ (β.componentCount - 1) % 2) :
    β.conwayPolynomial.coeff k = 0 := by
  have h := congrArg (fun p : ℤ[X] => p.coeff k) (conwayPolynomial_comp_neg_X β)
  rw [coeff_comp_neg_X, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h
  have hk_pow : (-1 : ℤ) ^ k = if k % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · simp [pow_mul]
    · simp [pow_succ, pow_mul]
  have hc_pow : (-1 : ℤ) ^ (β.componentCount - 1) =
      if (β.componentCount - 1) % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd' (β.componentCount - 1) with ⟨m, hm | hm⟩
    · rw [hm]; simp [pow_mul]
    · rw [hm]; simp [pow_succ, pow_mul]
  rw [hk_pow, hc_pow] at h
  split_ifs at h with h1 h2
  · exact absurd (h1.trans h2.symm) hk
  · omega
  · omega
  · have hmod1 : k % 2 = 1 := by omega
    have hmod2 : (β.componentCount - 1) % 2 = 1 := by omega
    exact absurd (hmod1.trans hmod2.symm) hk

/-- Every odd-degree coefficient of the Conway polynomial of a knot vanishes. -/
theorem conwayPolynomial_coeff_odd_eq_zero_of_knot {β : MarkovBraid}
    (hβ : β.componentCount = 1) {k : ℕ} (hk : Odd k) :
    β.conwayPolynomial.coeff k = 0 := by
  refine conwayPolynomial_coeff_parity β k ?_
  obtain ⟨m, rfl⟩ := hk
  rw [hβ]
  omega

/-- Every even-degree coefficient of the Conway polynomial of a link with an even number of
components vanishes. -/
theorem conwayPolynomial_coeff_even_eq_zero_of_even_components {β : MarkovBraid}
    (hβ : Even β.componentCount) {k : ℕ} (hk : Even k) :
    β.conwayPolynomial.coeff k = 0 := by
  refine conwayPolynomial_coeff_parity β k ?_
  have hpos := closure_componentCount_pos β
  obtain ⟨m, hm⟩ := hβ
  obtain ⟨r, rfl⟩ := hk
  omega

/-- **Constant-term evaluation of the Conway polynomial**: `∇_β(0) = 1` if the closure of `β` is a
knot (`c(β) = 1`), and `∇_β(0) = 0` for every multi-component link (`c(β) ≥ 2`). -/
theorem conwayPolynomial_eval_zero (β : MarkovBraid) :
    β.conwayPolynomial.eval 0 = if β.componentCount = 1 then 1 else 0 := by
  let F : MarkovBraid → ℤ := fun γ => γ.conwayPolynomial.eval 0
  let G : MarkovBraid → ℤ := fun γ => if γ.componentCount = 1 then 1 else 0
  have hFG : F = G := by
    refine MarkovBraid.eq_of_skein (R := ℤ) (M := ℤ) 1 0 0
      (fun _ _ h => by dsimp only [F]; rw [h.conwayPolynomial_eq])
      (fun _ _ h => by dsimp only [G]; rw [h.componentCount_eq])
      (fun n c i => ?_)
      (fun n c i => ?_)
      (fun n b => by simp [F])
      (fun n b => ?_)
      (by simp [F, G])
    · have hs := congrArg (Polynomial.eval 0) (MarkovBraid.conwayPolynomial_skein 1 c i)
      simp only [one_mul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        zero_mul] at hs
      simpa [F] using hs
    · have hc := componentCount_mul_sigma_eq_mul_sigma_inv 1 c i
      simp only [one_mul] at hc
      simp [G, hc]
    · have hpos := closure_componentCount_pos ⟨n, b⟩
      have hne : MarkovBraid.componentCount ⟨n, b⟩ ≠ 0 := by omega
      simp [G, componentCount_strandIncl, hne]
  exact congrFun hFG β

/-- Evaluating the normalized Burau Alexander invariant at `s = 1` gives `1` for every knot and
`0` for every multi-component link. -/
theorem normalizedBurauAlexander_eval_one {R : Type*} [CommRing R] (β : MarkovBraid) :
    β.normalizedBurauAlexander (1 : Rˣ) = if β.componentCount = 1 then 1 else 0 := by
  rw [alexander_eq_conway_substitution_eval₂]
  simp only [inv_one, Units.val_one, sub_self]
  have heval : Polynomial.eval₂ (Int.castRingHom R) (0 : R) β.conwayPolynomial =
      Int.castRingHom R (β.conwayPolynomial.eval 0) := by
    rw [Polynomial.eval, Polynomial.hom_eval₂]
    simp
  rw [heval, conwayPolynomial_eval_zero]
  split_ifs <;> simp

/-- Every knot has a nonzero Conway polynomial. -/
theorem conwayPolynomial_ne_zero_of_knot {β : MarkovBraid} (hβ : β.componentCount = 1) :
    β.conwayPolynomial ≠ 0 := by
  intro h0
  have h1 := conwayPolynomial_eval_zero β
  rw [h0, hβ] at h1
  simp at h1

end ConwayParity

/-! ### Palindromic reciprocity and integer-variable knot Alexander polynomial -/

section PalindromicReciprocity

private theorem invert_eval₂_C_T_neg_sub_T (p : ℤ[X]) :
    LaurentPolynomial.invert (Polynomial.eval₂ LaurentPolynomial.C (T (-1) - T 1) p) =
      Polynomial.eval₂ LaurentPolynomial.C (T (-1) - T 1) (p.comp (-Polynomial.X)) := by
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_neg, Polynomial.eval₂_X]
  have hhom := Polynomial.hom_eval₂ p LaurentPolynomial.C
    (LaurentPolynomial.invert (R := ℤ)).toRingHom (T (-1) - T 1)
  have hc : (LaurentPolynomial.invert (R := ℤ)).toRingHom.comp LaurentPolynomial.C =
      LaurentPolynomial.C := by
    ext r
    simp
  have hvar : (LaurentPolynomial.invert (R := ℤ)).toRingHom (T (-1) - T 1) = -(T (-1) - T 1) := by
    simp
  rw [hc, hvar] at hhom
  exact hhom

/-- **Signed palindromic reciprocity**: inverting the half-power Laurent variable `s ↦ s⁻¹`
multiplies `Δ_β(s)` by `(-1)^(c(β) - 1)`. -/
theorem alexander_reciprocity_signed (β : MarkovBraid) :
    LaurentPolynomial.invert (markovAlexanderLaurent β) =
      (-1 : ℤ) ^ (β.componentCount - 1) • markovAlexanderLaurent β := by
  rw [alexander_eq_conway_substitution_bridge, invert_eval₂_C_T_neg_sub_T,
    conwayPolynomial_comp_neg_X]
  rw [zsmul_eq_mul, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.eval₂_mul,
    Polynomial.eval₂_C]
  simp

/-- Universal ring-unit reciprocity `Δ_β(s⁻¹) = (-1)^(c(β) - 1) Δ_β(s)` over any commutative
ring `R`. -/
theorem normalizedBurauAlexander_inv_eq {R : Type*} [CommRing R] (β : MarkovBraid) (s : Rˣ) :
    β.normalizedBurauAlexander s⁻¹ =
      (-1 : R) ^ (β.componentCount - 1) * β.normalizedBurauAlexander s := by
  rw [alexander_eq_conway_substitution_eval₂, alexander_eq_conway_substitution_eval₂]
  have hneg : (((s⁻¹)⁻¹ : Rˣ) : R) - ((s⁻¹ : Rˣ) : R) = -((((s⁻¹ : Rˣ) : R) - (s : R))) := by
    simp
  have hcomp : Polynomial.eval₂ (Int.castRingHom R) (-((((s⁻¹ : Rˣ) : R) - (s : R))))
      β.conwayPolynomial =
      Polynomial.eval₂ (Int.castRingHom R) (((s⁻¹ : Rˣ) : R) - (s : R))
        (β.conwayPolynomial.comp (-Polynomial.X)) := by
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_neg, Polynomial.eval₂_X]
  rw [hneg, hcomp, conwayPolynomial_comp_neg_X, zsmul_eq_mul, ← Polynomial.C_eq_intCast,
    Polynomial.eval₂_mul, Polynomial.eval₂_C]
  simp

/-- **Palindromic symmetry of the Alexander polynomial**: for every closed braid with an odd
number of components (in particular every knot), `Δ_β(s⁻¹) = Δ_β(s)`. -/
theorem alexander_palindromic_symmetry (β : MarkovBraid) (h : Odd β.componentCount) :
    LaurentPolynomial.invert (markovAlexanderLaurent β) = markovAlexanderLaurent β := by
  rw [alexander_reciprocity_signed]
  obtain ⟨k, hk⟩ := h
  have hsub : β.componentCount - 1 = 2 * k := by omega
  rw [hsub, pow_mul, neg_one_sq, one_pow, one_smul]

/-- Palindromic symmetry specialized to knots (`c(β) = 1`). -/
theorem alexander_palindromic_symmetry_of_knot {β : MarkovBraid} (h : β.componentCount = 1) :
    LaurentPolynomial.invert (markovAlexanderLaurent β) = markovAlexanderLaurent β :=
  alexander_palindromic_symmetry β ⟨0, by omega⟩

/-- Anti-palindromic symmetry for links with an even number of components:
`Δ_β(s⁻¹) = -Δ_β(s)`. -/
theorem alexander_antipalindromic_of_even_components {β : MarkovBraid}
    (h : Even β.componentCount) :
    LaurentPolynomial.invert (markovAlexanderLaurent β) = -markovAlexanderLaurent β := by
  rw [alexander_reciprocity_signed]
  have hpos := closure_componentCount_pos β
  obtain ⟨k, hk⟩ := h
  have hodd : Odd (β.componentCount - 1) := ⟨k - 1, by omega⟩
  rw [hodd.neg_one_pow, neg_one_smul]

/-- For every odd-component link (in particular every knot), substituting either `s - s⁻¹` or
`s⁻¹ - s` into the Conway polynomial yields the exact same Alexander Laurent polynomial. -/
theorem alexander_eq_conway_sub_inv_of_odd_componentCount {β : MarkovBraid}
    (h : Odd β.componentCount) :
    markovAlexanderLaurent β =
      Polynomial.eval₂ LaurentPolynomial.C (T 1 - T (-1)) β.conwayPolynomial := by
  have hsym := alexander_palindromic_symmetry β h
  rw [← hsym, alexander_eq_conway_substitution_bridge, invert_eval₂_C_T_neg_sub_T,
    Polynomial.eval₂_comp, Polynomial.eval₂_neg, Polynomial.eval₂_X, neg_sub]

private theorem coeff_invert_eq (p : ℤ[T;T⁻¹]) (k : ℤ) :
    (LaurentPolynomial.invert p).coeff k = p.coeff (-k) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihp, ihq]
  | C_mul_T n a =>
    rw [map_mul, invert_C, invert_T, coeff_C_mul, coeff_C_mul, T, T, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single]
    by_cases h : -n = k
    · subst h
      simp
    · have h' : n ≠ -k := fun heq => h (by omega)
      simp [h, h']

/-- Coefficient-level reciprocity: the `(-k)`-th Laurent coefficient of `Δ_β(s)` equals
`(-1)^(c(β) - 1)` times the `k`-th coefficient. -/
theorem alexander_coeff_neg_eq (β : MarkovBraid) (k : ℤ) :
    (markovAlexanderLaurent β).coeff (-k) =
      (-1 : ℤ) ^ (β.componentCount - 1) * (markovAlexanderLaurent β).coeff k := by
  have h := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff k) (alexander_reciprocity_signed β)
  rw [coeff_invert_eq] at h
  simpa only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] using h

/-- The polynomial extracting the even-degree coefficients of `p ∈ ℤ[X]`, sending
`∑ a_{2i} X^{2i}` to `∑ a_{2i} X^i`. -/
def evenHalfPoly (p : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (p.natDegree / 2 + 1), Polynomial.monomial i (p.coeff (2 * i))

/-- Definitional unfolding of `evenHalfPoly`. -/
theorem evenHalfPoly_def (p : ℤ[X]) :
    evenHalfPoly p =
      ∑ i ∈ Finset.range (p.natDegree / 2 + 1), Polynomial.monomial i (p.coeff (2 * i)) := (rfl)

/-- The `i`-th coefficient of `evenHalfPoly p` equals the `(2i)`-th coefficient of `p`. -/
@[simp]
theorem coeff_evenHalfPoly (p : ℤ[X]) (i : ℕ) :
    (evenHalfPoly p).coeff i = p.coeff (2 * i) := by
  rw [evenHalfPoly_def]
  change Polynomial.lcoeff ℤ i
      (∑ j ∈ Finset.range (p.natDegree / 2 + 1), Polynomial.monomial j (p.coeff (2 * j))) =
    p.coeff (2 * i)
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hi : i < p.natDegree / 2 + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Polynomial.coeff_monomial, hji]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [Finset.sum_eq_zero]
    · have hgt : p.natDegree < 2 * i := by omega
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
    · intro j hj
      have hjlt : j < p.natDegree / 2 + 1 := Finset.mem_range.mp hj
      have hne : j ≠ i := by omega
      simp [Polynomial.coeff_monomial, hne]

/-- If every odd-degree coefficient of `p ∈ ℤ[X]` vanishes, then `p = (evenHalfPoly p)(X²)`. -/
theorem evenHalfPoly_comp_X_sq {p : ℤ[X]} (h : ∀ k : ℕ, Odd k → p.coeff k = 0) :
    (evenHalfPoly p).comp (Polynomial.X ^ 2) = p := by
  ext n
  have hcomp : ∀ (q : ℤ[X]) (m : ℕ),
      (q.comp (Polynomial.X ^ 2)).coeff m = if m % 2 = 0 then q.coeff (m / 2) else 0 := by
    intro q m
    induction q using Polynomial.induction_on' generalizing m with
    | add q₁ q₂ ih₁ ih₂ =>
      simp only [Polynomial.add_comp, Polynomial.coeff_add, ih₁, ih₂]
      split_ifs <;> ring
    | monomial j a =>
      rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_monomial_apply]
      split_ifs with h1 h2 h3
      · rfl
      · omega
      · omega
      · omega
      · omega
      · rfl
  rw [hcomp, coeff_evenHalfPoly]
  split_ifs with hn
  · have hmul : 2 * (n / 2) = n := by omega
    rw [hmul]
  · exact (h n ⟨n / 2, by omega⟩).symm

/-- The integer-variable Alexander Laurent polynomial `Δ_β(t) ∈ ℤ[T;T⁻¹]` associated to the even
part of the Conway polynomial via `t - 2 + t⁻¹ = (t^{1/2} - t^{-1/2})²`. For every odd-component
link (in particular every knot), substituting `t = s²` recovers `markovAlexanderLaurent β`. -/
def knotAlexanderLaurent (β : MarkovBraid) : ℤ[T;T⁻¹] :=
  Polynomial.eval₂ LaurentPolynomial.C (T 1 - 2 + T (-1)) (evenHalfPoly β.conwayPolynomial)

/-- Definitional unfolding of `knotAlexanderLaurent`. -/
theorem knotAlexanderLaurent_def (β : MarkovBraid) :
    knotAlexanderLaurent β =
      Polynomial.eval₂ LaurentPolynomial.C (T 1 - 2 + T (-1))
        (evenHalfPoly β.conwayPolynomial) := (rfl)

/-- Markov-equivalent braids have equal integer-variable Alexander Laurent polynomials. -/
theorem knotAlexanderLaurent_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    knotAlexanderLaurent β = knotAlexanderLaurent γ := by
  rw [knotAlexanderLaurent_def, knotAlexanderLaurent_def, h.conwayPolynomial_eq]

/-- **Unconditional palindromic reciprocity in the integer Alexander variable `t`**:
`Δ_β(t⁻¹) = Δ_β(t)` in `ℤ[T;T⁻¹]`. -/
theorem invert_knotAlexanderLaurent (β : MarkovBraid) :
    LaurentPolynomial.invert (knotAlexanderLaurent β) = knotAlexanderLaurent β := by
  rw [knotAlexanderLaurent_def]
  have hhom := Polynomial.hom_eval₂ (evenHalfPoly β.conwayPolynomial) LaurentPolynomial.C
    (LaurentPolynomial.invert (R := ℤ)).toRingHom (T 1 - 2 + T (-1))
  have hc : (LaurentPolynomial.invert (R := ℤ)).toRingHom.comp LaurentPolynomial.C =
      LaurentPolynomial.C := by
    ext r
    simp
  have hvar : (LaurentPolynomial.invert (R := ℤ)).toRingHom (T 1 - 2 + T (-1)) =
      T 1 - 2 + T (-1) := by
    change LaurentPolynomial.invert (T 1 - 2 + T (-1)) = T 1 - 2 + T (-1)
    simp only [map_add, map_sub, map_ofNat, invert_T, neg_neg]
    ring
  rw [hc, hvar] at hhom
  exact hhom

/-- **Exact square-variable bridge `Δ_β(s²) = ∇_β(s⁻¹ - s)`**: for every odd-component link
(in particular every knot), substituting `t = s²` into `knotAlexanderLaurent β` recovers
`markovAlexanderLaurent β`. -/
theorem eval₂_sq_knotAlexanderLaurent_of_odd {β : MarkovBraid} (h : Odd β.componentCount) :
    LaurentPolynomial.eval₂ LaurentPolynomial.C (genericUnit ℤ ^ 2) (knotAlexanderLaurent β) =
      markovAlexanderLaurent β := by
  rw [knotAlexanderLaurent_def, alexander_eq_conway_substitution_bridge, Polynomial.hom_eval₂]
  have hc : (LaurentPolynomial.eval₂ LaurentPolynomial.C (genericUnit ℤ ^ 2)).comp
      LaurentPolynomial.C = LaurentPolynomial.C := by
    ext r
    simp
  have hvar : LaurentPolynomial.eval₂ LaurentPolynomial.C (genericUnit ℤ ^ 2)
      (T 1 - 2 + T (-1)) = (T (-1) - T 1) ^ 2 := by
    have hpos : ((genericUnit ℤ ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = (T 1 : ℤ[T;T⁻¹]) ^ 2 := by
      rw [Units.val_pow_eq_pow_val, genericUnit_val]
    have hneg : (((genericUnit ℤ ^ 2)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = (T (-1) : ℤ[T;T⁻¹]) ^ 2 := by
      rw [← inv_pow, Units.val_pow_eq_pow_val, genericUnit_inv]
    have hmul : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by
      rw [← T_add]
      simp
    simp only [map_add, map_sub, eval₂_T, map_ofNat, zpow_one, zpow_neg_one, hpos, hneg]
    linear_combination 2 * hmul
  have heven : (evenHalfPoly β.conwayPolynomial).comp (Polynomial.X ^ 2) = β.conwayPolynomial := by
    refine evenHalfPoly_comp_X_sq fun k hk => ?_
    refine conwayPolynomial_coeff_parity β k ?_
    obtain ⟨m, hm⟩ := h
    obtain ⟨r, rfl⟩ := hk
    omega
  rw [hc, hvar]
  conv_rhs => rw [← heven]
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X]

end PalindromicReciprocity

/-! ### Conway skein recursions and exact closed-form evaluations -/

section CanonicalEvaluations

/-- Conway polynomial of the `1`-strand unknot: `∇(unknot) = 1`. -/
@[simp]
theorem conwayPolynomial_unknotBraid : unknotBraid.conwayPolynomial = 1 := by
  rw [unknotBraid_def]
  simp

/-- Conway polynomial of the positively stabilized `2`-strand unknot: `∇(σ₀) = 1`. -/
@[simp]
theorem conwayPolynomial_stabilizedUnknotBraid :
    stabilizedUnknotBraid.conwayPolynomial = 1 := by
  have h : MarkovEquiv stabilizedUnknotBraid unknotBraid := by
    rw [stabilizedUnknotBraid_def, unknotBraid_def]
    exact markovEquiv_sigma_last_one_one
  rw [h.conwayPolynomial_eq, conwayPolynomial_unknotBraid]

/-- Conway polynomial of the `2`-component unlink: `∇(unlink₂) = 0`. -/
@[simp]
theorem conwayPolynomial_unlinkTwoBraid : unlinkTwoBraid.conwayPolynomial = 0 := by
  rw [unlinkTwoBraid_def]
  simp

/-- Conway polynomial of the positive Hopf link `σ₀² ∈ B_2`: `∇(H₊) = X`. -/
@[simp]
theorem conwayPolynomial_hopfLinkBraid : hopfLinkBraid.conwayPolynomial = Polynomial.X := by
  have hs := MarkovBraid.conwayPolynomial_skein (n := 1) (sigma (n := 2) 0) 1 0
  simp only [mul_one, mul_inv_cancel] at hs
  have hsq : sigma (n := 2) 0 * sigma (n := 2) 0 = sigma (n := 2) 0 ^ 2 := (pow_two _).symm
  rw [hsq, ← hopfLinkBraid_def, ← unlinkTwoBraid_def, ← stabilizedUnknotBraid_def,
    conwayPolynomial_unlinkTwoBraid, conwayPolynomial_stabilizedUnknotBraid, sub_zero,
    mul_one] at hs
  exact hs

/-- Conway polynomial of the negative Hopf link `σ₀⁻² ∈ B_2`: `∇(H₋) = -X`. -/
@[simp]
theorem conwayPolynomial_negHopfLinkBraid :
    negHopfLinkBraid.conwayPolynomial = -Polynomial.X := by
  have hnegUnknot : MarkovEquiv ⟨1, (sigma (n := 2) 0)⁻¹⟩ unknotBraid := by
    have h := (IsMarkovMove.stabilizeInv (1 : BraidGroup 1)).markovEquiv
    rw [unknotBraid_def]
    simpa using h
  have hs := MarkovBraid.conwayPolynomial_skein (n := 1) (sigma (n := 2) 0)⁻¹ 1 0
  simp only [mul_one, inv_mul_cancel] at hs
  have hsq : (sigma (n := 2) 0)⁻¹ * (sigma (n := 2) 0)⁻¹ = (sigma (n := 2) 0)⁻¹ ^ 2 :=
    (pow_two _).symm
  rw [hsq, ← unlinkTwoBraid_def, ← negHopfLinkBraid_def, conwayPolynomial_unlinkTwoBraid,
    hnegUnknot.conwayPolynomial_eq, conwayPolynomial_unknotBraid, zero_sub, mul_one] at hs
  exact neg_eq_iff_eq_neg.mp hs

/-- Conway polynomial of the right-handed trefoil `σ₀³ ∈ B_2`: `∇(3₁) = 1 + X²`. -/
@[simp]
theorem conwayPolynomial_trefoilBraid :
    trefoilBraid.conwayPolynomial = 1 + Polynomial.X ^ 2 := by
  rw [trefoilBraid_def]
  exact MarkovBraid.conwayPolynomial_sigma_pow_three

/-- Conway polynomial of the left-handed trefoil `σ₀⁻³ ∈ B_2`: `∇(3₁*) = 1 + X²`. -/
@[simp]
theorem conwayPolynomial_leftTrefoilBraid :
    leftTrefoilBraid.conwayPolynomial = 1 + Polynomial.X ^ 2 := by
  have hnegUnknot : MarkovEquiv ⟨1, (sigma (n := 2) 0)⁻¹⟩ unknotBraid := by
    have h := (IsMarkovMove.stabilizeInv (1 : BraidGroup 1)).markovEquiv
    rw [unknotBraid_def]
    simpa using h
  have hs := MarkovBraid.conwayPolynomial_skein (n := 1) ((sigma (n := 2) 0)⁻¹ ^ 2) 1 0
  have hplus : (sigma (n := 2) 0)⁻¹ ^ 2 * sigma (n := 2) 0 * 1 = (sigma (n := 2) 0)⁻¹ := by
    rw [mul_one, pow_two, mul_assoc, inv_mul_cancel, mul_one]
  have hminus : (sigma (n := 2) 0)⁻¹ ^ 2 * (sigma (n := 2) 0)⁻¹ * 1 =
      (sigma (n := 2) 0)⁻¹ ^ 3 := by
    rw [mul_one, ← pow_succ]
  rw [hplus, hminus, mul_one, ← leftTrefoilBraid_def, ← negHopfLinkBraid_def,
    hnegUnknot.conwayPolynomial_eq, conwayPolynomial_unknotBraid,
    conwayPolynomial_negHopfLinkBraid] at hs
  linear_combination -hs

/-- Helper: the negative crossing resolution of the figure-eight braid is Markov equivalent to
the `1`-strand unknot. -/
private theorem markovEquiv_figureEight_negResolution_unknot :
    MarkovEquiv
      ⟨2, (sigma (n := 3) 0)⁻¹ * (sigma (n := 3) 1)⁻¹ *
        sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹⟩
      unknotBraid := by
  have hbraid : sigma (n := 3) 0 * sigma (n := 3) 1 * sigma (n := 3) 0 =
      sigma (n := 3) 1 * sigma (n := 3) 0 * sigma (n := 3) 1 :=
    sigma_braid (n := 3) (i := 0) (j := 1) (Or.inl rfl)
  -- From σ₀ σ₁ σ₀ = σ₁ σ₀ σ₁ we derive σ₀⁻¹ σ₁⁻¹ σ₀ = σ₁ σ₀⁻¹ σ₁⁻¹.
  have hrel : (sigma (n := 3) 0)⁻¹ * (sigma (n := 3) 1)⁻¹ * sigma (n := 3) 0 =
      sigma (n := 3) 1 * (sigma (n := 3) 0)⁻¹ * (sigma (n := 3) 1)⁻¹ := by
    have h1 : sigma (n := 3) 1 * sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹ =
        (sigma (n := 3) 0)⁻¹ * sigma (n := 3) 1 * sigma (n := 3) 0 := by
      have htmp := congrArg (fun g => (sigma (n := 3) 0)⁻¹ * g * (sigma (n := 3) 1)⁻¹) hbraid
      simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using htmp
    have h2 := congrArg Inv.inv h1
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using h2.symm
  have heq : (sigma (n := 3) 0)⁻¹ * (sigma (n := 3) 1)⁻¹ *
        sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹ =
      sigma (n := 3) 1 *
        ((sigma (n := 3) 0)⁻¹ * (sigma (n := 3) 1)⁻¹) * (sigma (n := 3) 1)⁻¹ := by
    rw [hrel]
    simp only [mul_assoc]
  rw [heq]
  have hconj : MarkovEquiv
      ⟨2, sigma (n := 3) 1 *
        ((sigma (n := 3) 0)⁻¹ * (sigma (n := 3) 1)⁻¹) * (sigma (n := 3) 1)⁻¹⟩
      ⟨2, (sigma (n := 3) 0)⁻¹ * (sigma (n := 3) 1)⁻¹⟩ :=
    (IsMarkovMove.conj ((sigma (n := 3) 0)⁻¹ * (sigma (n := 3) 1)⁻¹) (sigma (n := 3) 1)).markovEquiv
  have hstab1 : MarkovEquiv
      ⟨2, (sigma (n := 3) 0)⁻¹ * (sigma (n := 3) 1)⁻¹⟩
      ⟨1, (sigma (n := 2) 0)⁻¹⟩ := by
    have h := (IsMarkovMove.stabilizeInv (n := 1) (sigma (n := 2) 0)⁻¹).markovEquiv
    have hs0 : strandIncl (n := 1) (sigma (n := 2) 0)⁻¹ = (sigma (n := 3) 0)⁻¹ := by
      rw [map_inv, strandIncl_sigma]
      rfl
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    simpa only [hs0, hlast] using h
  have hstab2 : MarkovEquiv ⟨1, (sigma (n := 2) 0)⁻¹⟩ unknotBraid := by
    have h := (IsMarkovMove.stabilizeInv (n := 0) (1 : BraidGroup 1)).markovEquiv
    rw [unknotBraid_def]
    simpa using h
  exact hconj.trans (hstab1.trans hstab2)

/-- Helper: the smoothed resolution `σ₁⁻¹ σ₀ σ₁⁻¹ ∈ B_3` of the figure-eight braid has Conway
polynomial `-X`. -/
private theorem conwayPolynomial_figureEight_smoothing :
    (⟨2, (sigma (n := 3) 1)⁻¹ * sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹⟩ :
      MarkovBraid).conwayPolynomial = -Polynomial.X := by
  have hconj : MarkovEquiv
      ⟨2, (sigma (n := 3) 1)⁻¹ * sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹⟩
      ⟨2, sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹ * (sigma (n := 3) 1)⁻¹⟩ := by
    have h := (IsMarkovMove.conj
      (sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹ * (sigma (n := 3) 1)⁻¹)
      (sigma (n := 3) 1)⁻¹).markovEquiv
    simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one] using h
  rw [hconj.conwayPolynomial_eq]
  have hs := MarkovBraid.conwayPolynomial_skein (n := 2)
    (sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹) 1 1
  simp only [mul_one, mul_assoc, inv_mul_cancel] at hs
  have hsplit : (⟨2, sigma (n := 3) 0⟩ : MarkovBraid).conwayPolynomial = 0 := by
    have hs0 : strandIncl (n := 1) (sigma (n := 2) 0) = sigma (n := 3) 0 := by
      rw [strandIncl_sigma]
      rfl
    rw [← hs0, MarkovBraid.conwayPolynomial_strandIncl]
  have hunknot : MarkovEquiv ⟨2, sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹⟩ unknotBraid := by
    have hstab1 :
        MarkovEquiv ⟨2, sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹⟩ stabilizedUnknotBraid := by
      have h := (IsMarkovMove.stabilizeInv (n := 1) (sigma (n := 2) 0)).markovEquiv
      have hs0 : strandIncl (n := 1) (sigma (n := 2) 0) = sigma (n := 3) 0 := by
        rw [strandIncl_sigma]
        rfl
      have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
      rw [stabilizedUnknotBraid_def]
      simpa only [hs0, hlast] using h
    have hstab2 : MarkovEquiv stabilizedUnknotBraid unknotBraid := by
      rw [stabilizedUnknotBraid_def, unknotBraid_def]
      exact markovEquiv_sigma_last_one_one
    exact hstab1.trans hstab2
  rw [hsplit, hunknot.conwayPolynomial_eq, conwayPolynomial_unknotBraid, zero_sub, mul_one] at hs
  have hneg := neg_eq_iff_eq_neg.mp hs
  simpa only [mul_assoc] using hneg

/-- Conway polynomial of the figure-eight knot `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹ ∈ B_3`: `∇(4₁) = 1 - X²`. -/
@[simp]
theorem conwayPolynomial_figureEightBraid :
    figureEightBraid.conwayPolynomial = 1 - Polynomial.X ^ 2 := by
  have hs := MarkovBraid.conwayPolynomial_skein (n := 2)
    1 ((sigma (n := 3) 1)⁻¹ * sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹) 0
  simp only [one_mul, mul_assoc] at hs
  have hfig : (⟨2, sigma (n := 3) 0 * ((sigma (n := 3) 1)⁻¹ *
      (sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹))⟩ : MarkovBraid) = figureEightBraid := by
    rw [figureEightBraid_def]
    simp only [mul_assoc]
  have hneg : (⟨2, (sigma (n := 3) 0)⁻¹ * ((sigma (n := 3) 1)⁻¹ *
      (sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹))⟩ : MarkovBraid).conwayPolynomial = 1 := by
    have heq : (sigma (n := 3) 0)⁻¹ * ((sigma (n := 3) 1)⁻¹ *
        (sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹)) =
        (sigma (n := 3) 0)⁻¹ * (sigma (n := 3) 1)⁻¹ * sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹ := by
      simp only [mul_assoc]
    rw [heq, markovEquiv_figureEight_negResolution_unknot.conwayPolynomial_eq,
      conwayPolynomial_unknotBraid]
  have hsmooth : (⟨2, (sigma (n := 3) 1)⁻¹ * (sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹)⟩ :
      MarkovBraid).conwayPolynomial = -Polynomial.X := by
    have heq : (sigma (n := 3) 1)⁻¹ * (sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹) =
        (sigma (n := 3) 1)⁻¹ * sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹ := by
      simp only [mul_assoc]
    rw [heq]
    exact conwayPolynomial_figureEight_smoothing
  rw [hfig, hneg, hsmooth] at hs
  have hres := sub_eq_iff_eq_add.mp hs
  rw [hres]
  ring

/-- **Conway skein recursion and closed-form evaluations for the trefoil and figure-eight knots**:
records both the exact skein-triple recursions and the resulting polynomials
`∇(3₁) = 1 + X²` and `∇(4₁) = 1 - X²`. -/
theorem conway_skeinRelation_trefoil_figureEight :
    (trefoilBraid.conwayPolynomial - stabilizedUnknotBraid.conwayPolynomial =
        Polynomial.X * hopfLinkBraid.conwayPolynomial) ∧
      (figureEightBraid.conwayPolynomial -
          (⟨2, (sigma (n := 3) 0)⁻¹ * (sigma (n := 3) 1)⁻¹ *
            sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹⟩ : MarkovBraid).conwayPolynomial =
        Polynomial.X *
          (⟨2, (sigma (n := 3) 1)⁻¹ * sigma (n := 3) 0 *
            (sigma (n := 3) 1)⁻¹⟩ : MarkovBraid).conwayPolynomial) ∧
      trefoilBraid.conwayPolynomial = 1 + Polynomial.X ^ 2 ∧
      figureEightBraid.conwayPolynomial = 1 - Polynomial.X ^ 2 := by
  refine ⟨?_, ?_, conwayPolynomial_trefoilBraid, conwayPolynomial_figureEightBraid⟩
  · have hs := MarkovBraid.conwayPolynomial_skein (n := 1) (sigma (n := 2) 0 ^ 2) 1 0
    have hplus : sigma (n := 2) 0 ^ 2 * sigma (n := 2) 0 * 1 = sigma (n := 2) 0 ^ 3 := by
      rw [mul_one, ← pow_succ]
    have hminus : sigma (n := 2) 0 ^ 2 * (sigma (n := 2) 0)⁻¹ * 1 = sigma (n := 2) 0 := by
      rw [mul_one, pow_two, mul_assoc, mul_inv_cancel, mul_one]
    rw [hplus, hminus, mul_one, ← trefoilBraid_def, ← stabilizedUnknotBraid_def,
      ← hopfLinkBraid_def] at hs
    exact hs
  · have hs := MarkovBraid.conwayPolynomial_skein (n := 2)
      1 ((sigma (n := 3) 1)⁻¹ * sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹) 0
    rw [figureEightBraid_def]
    simpa only [one_mul, mul_assoc] using hs

/-! ### Exact closed-form Alexander Laurent polynomial evaluations -/

@[simp]
theorem markovAlexanderLaurent_unknotBraid : markovAlexanderLaurent unknotBraid = 1 := by
  rw [alexander_eq_conway_substitution_bridge, conwayPolynomial_unknotBraid, Polynomial.eval₂_one]

@[simp]
theorem markovAlexanderLaurent_unlinkTwoBraid : markovAlexanderLaurent unlinkTwoBraid = 0 := by
  rw [alexander_eq_conway_substitution_bridge, conwayPolynomial_unlinkTwoBraid,
    Polynomial.eval₂_zero]

@[simp]
theorem markovAlexanderLaurent_hopfLinkBraid :
    markovAlexanderLaurent hopfLinkBraid = T (-1) - T 1 := by
  rw [alexander_eq_conway_substitution_bridge, conwayPolynomial_hopfLinkBraid, Polynomial.eval₂_X]

@[simp]
theorem markovAlexanderLaurent_negHopfLinkBraid :
    markovAlexanderLaurent negHopfLinkBraid = T 1 - T (-1) := by
  rw [alexander_eq_conway_substitution_bridge, conwayPolynomial_negHopfLinkBraid,
    Polynomial.eval₂_neg, Polynomial.eval₂_X, neg_sub]

/-- Exact closed-form Alexander Laurent polynomial of the right-handed trefoil:
`Δ(3₁; s) = s² - 1 + s⁻²`. -/
@[simp]
theorem markovAlexanderLaurent_trefoilBraid :
    markovAlexanderLaurent trefoilBraid = T 2 - 1 + T (-2) := by
  rw [alexander_eq_conway_substitution_bridge, conwayPolynomial_trefoilBraid]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hmul : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
  have hp2 : (T 1 : ℤ[T;T⁻¹]) ^ 2 = T 2 := by rw [T_pow]; norm_num
  have hm2 : (T (-1) : ℤ[T;T⁻¹]) ^ 2 = T (-2) := by rw [T_pow]; norm_num
  linear_combination hm2 + hp2 - 2 * hmul

/-- Exact closed-form Alexander Laurent polynomial of the left-handed trefoil:
`Δ(3₁*; s) = s² - 1 + s⁻²`. -/
@[simp]
theorem markovAlexanderLaurent_leftTrefoilBraid :
    markovAlexanderLaurent leftTrefoilBraid = T 2 - 1 + T (-2) := by
  rw [alexander_eq_conway_substitution_bridge, conwayPolynomial_leftTrefoilBraid,
    ← conwayPolynomial_trefoilBraid, ← alexander_eq_conway_substitution_bridge,
    markovAlexanderLaurent_trefoilBraid]

/-- Exact closed-form Alexander Laurent polynomial of the figure-eight knot:
`Δ(4₁; s) = -s² + 3 - s⁻²`. -/
@[simp]
theorem markovAlexanderLaurent_figureEightBraid :
    markovAlexanderLaurent figureEightBraid = -T 2 + 3 - T (-2) := by
  rw [alexander_eq_conway_substitution_bridge, conwayPolynomial_figureEightBraid]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hmul : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
  have hp2 : (T 1 : ℤ[T;T⁻¹]) ^ 2 = T 2 := by rw [T_pow]; norm_num
  have hm2 : (T (-1) : ℤ[T;T⁻¹]) ^ 2 = T (-2) := by rw [T_pow]; norm_num
  linear_combination -hm2 - hp2 + 2 * hmul

/-- Universal ring-unit Alexander evaluation of the positive Hopf link: `s⁻¹ - s`. -/
theorem normalizedBurauAlexander_hopfLinkBraid {R : Type*} [CommRing R] (s : Rˣ) :
    hopfLinkBraid.normalizedBurauAlexander s = ((s⁻¹ : Rˣ) : R) - (s : R) := by
  rw [alexander_eq_conway_substitution_eval₂, conwayPolynomial_hopfLinkBraid, Polynomial.eval₂_X]

/-- Universal ring-unit Alexander evaluation of the figure-eight knot: `-s² + 3 - s⁻²`. -/
theorem normalizedBurauAlexander_figureEightBraid {R : Type*} [CommRing R] (s : Rˣ) :
    figureEightBraid.normalizedBurauAlexander s =
      -((s ^ 2 : Rˣ) : R) + 3 - ((s ^ (-2 : ℤ) : Rˣ) : R) := by
  rw [alexander_eq_conway_substitution_eval₂, conwayPolynomial_figureEightBraid]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hinv : ((s⁻¹ : Rˣ) : R) * (s : R) = 1 := Units.inv_mul s
  have hp2 : (s : R) ^ 2 = ((s ^ 2 : Rˣ) : R) := (Units.val_pow_eq_pow_val s 2).symm
  have hm2 : ((s⁻¹ : Rˣ) : R) ^ 2 = ((s ^ (-2 : ℤ) : Rˣ) : R) := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg]
    rfl
  linear_combination -hm2 - hp2 + 2 * hinv

/-- Integer-variable Alexander polynomial of the unknot: `Δ(unknot; t) = 1`. -/
@[simp]
theorem knotAlexanderLaurent_unknotBraid : knotAlexanderLaurent unknotBraid = 1 := by
  have he : evenHalfPoly unknotBraid.conwayPolynomial = 1 := by
    ext i
    rw [coeff_evenHalfPoly, conwayPolynomial_unknotBraid, Polynomial.coeff_one,
      Polynomial.coeff_one]
    cases i <;> simp
  rw [knotAlexanderLaurent_def, he, Polynomial.eval₂_one]

/-- Integer-variable Alexander polynomial of the trefoil: `Δ(3₁; t) = t - 1 + t⁻¹`. -/
@[simp]
theorem knotAlexanderLaurent_trefoilBraid :
    knotAlexanderLaurent trefoilBraid = T 1 - 1 + T (-1) := by
  have he : evenHalfPoly trefoilBraid.conwayPolynomial = 1 + Polynomial.X := by
    ext i
    rw [coeff_evenHalfPoly, conwayPolynomial_trefoilBraid]
    match i with
    | 0 => simp
    | 1 => simp [Polynomial.coeff_one]
    | n + 2 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow,
        Polynomial.coeff_X]
      have h1 : 2 * (n + 2) ≠ 0 := by omega
      have h2 : 2 * (n + 2) ≠ 2 := by omega
      simp [h1, h2]
  rw [knotAlexanderLaurent_def, he]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
  ring

/-- Integer-variable Alexander polynomial of the figure-eight knot:
`Δ(4₁; t) = -t + 3 - t⁻¹`. -/
@[simp]
theorem knotAlexanderLaurent_figureEightBraid :
    knotAlexanderLaurent figureEightBraid = -T 1 + 3 - T (-1) := by
  have he : evenHalfPoly figureEightBraid.conwayPolynomial = 1 - Polynomial.X := by
    ext i
    rw [coeff_evenHalfPoly, conwayPolynomial_figureEightBraid]
    match i with
    | 0 => simp
    | 1 => simp [Polynomial.coeff_one]
    | n + 2 =>
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow,
        Polynomial.coeff_X]
      have h1 : 2 * (n + 2) ≠ 0 := by omega
      have h2 : 2 * (n + 2) ≠ 2 := by omega
      simp [h1, h2]
  rw [knotAlexanderLaurent_def, he]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]
  ring

/-! ### Non-vacuous topological separation witnesses -/

/-- The right-handed trefoil and the figure-eight knot are not Markov equivalent, distinguished
by their Conway polynomials `1 + X² ≠ 1 - X²`. -/
theorem not_markovEquiv_trefoil_figureEight : ¬ MarkovEquiv trefoilBraid figureEightBraid := by
  intro h
  have hc := congrArg (fun p : ℤ[X] => p.coeff 2) h.conwayPolynomial_eq
  simp only [conwayPolynomial_trefoilBraid, conwayPolynomial_figureEightBraid,
    Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hc
  norm_num at hc

/-- The figure-eight knot and the unknot are not Markov equivalent, distinguished by their Conway
polynomials `1 - X² ≠ 1`. -/
theorem not_markovEquiv_figureEight_unknot : ¬ MarkovEquiv figureEightBraid unknotBraid := by
  intro h
  have hc := congrArg (fun p : ℤ[X] => p.coeff 2) h.conwayPolynomial_eq
  simp only [conwayPolynomial_figureEightBraid, conwayPolynomial_unknotBraid,
    Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hc
  norm_num at hc

/-- The positive Hopf link and the `2`-component unlink are not Markov equivalent, even though
both have two components (`X ≠ 0`). -/
theorem not_markovEquiv_hopfLink_unlinkTwo : ¬ MarkovEquiv hopfLinkBraid unlinkTwoBraid := by
  intro h
  have hc := congrArg (fun p : ℤ[X] => p.coeff 1) h.conwayPolynomial_eq
  simp only [conwayPolynomial_hopfLinkBraid, conwayPolynomial_unlinkTwoBraid,
    Polynomial.coeff_X, Polynomial.coeff_zero] at hc
  norm_num at hc

/-- The positive and negative oriented Hopf links are not Markov equivalent (`X ≠ -X`). -/
theorem not_markovEquiv_hopfLink_negHopfLink : ¬ MarkovEquiv hopfLinkBraid negHopfLinkBraid := by
  intro h
  have hc := congrArg (fun p : ℤ[X] => p.coeff 1) h.conwayPolynomial_eq
  simp only [conwayPolynomial_hopfLinkBraid, conwayPolynomial_negHopfLinkBraid,
    Polynomial.coeff_neg, Polynomial.coeff_X] at hc
  norm_num at hc

end CanonicalEvaluations

end KnotTheory.BraidMarkovInterop
