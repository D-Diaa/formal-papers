module

public import PaperLib.KnotTheory.Homfly.Parity
public import TauCeti.KnotTheory.Burau.Normalization

import PaperLib.KnotTheory.Homfly.DegreeBounds
import PaperLib.KnotTheory.JonesPolynomial.SpecialValues
import TauCeti.KnotTheory.Markov.Alexander
import TauCeti.KnotTheory.Markov.Skein

/-!
# Diagonal Trivialization, Lickorish–Millett Congruence, and Universal Specializations of HOMFLY-PT

Universal commutative-ring specializations of `intReducedHomfly`, `intHomfly`, `ringReducedHomfly`,
and `ringHomfly`: positive-diagonal trivialization at $u = x - x^{-1}$, the signed-diagonal
component-parity identity at $u = x^{-1} - x$, component-count parity recovery, the
Lickorish–Millett constant-$z$ knot congruence $(a - a^{-1})^2 \mid (p_0(\beta)(a) - 1)$ with exact
quotient formula and $a = \pm 1$ evaluations, and division-free specializations over arbitrary
commutative rings to the writhe-normalized $\mathfrak{sl}_N$ Jimbo trace, Temperley–Lieb trace and
reduced Jones polynomial, normalized Burau–Alexander invariant, and Seifert-matrix Conway
polynomial.

## Main declarations

- `TauCeti.KnotTheory.eval₂_homflyNegAEquiv`, `TauCeti.KnotTheory.eval₂_homflyNegZEquiv`:
  intertwining of `homflyNegAEquiv` and `homflyNegZEquiv` with iterated Laurent evaluation.
- `TauCeti.KnotTheory.eval₂_ringHomflyUnknot_diagonal`,
  `TauCeti.MarkovBraid.eval₂_ringReducedHomfly_diagonal`,
  `TauCeti.MarkovBraid.eval₂_ringHomfly_diagonal`,
  `TauCeti.KnotTheory.eval₂_ringHomflyUnknot_signed_diagonal`,
  `TauCeti.MarkovBraid.eval₂_ringReducedHomfly_signed_diagonal`,
  `TauCeti.MarkovBraid.eval₂_ringHomfly_signed_diagonal`: positive- and signed-diagonal evaluations.
- `TauCeti.MarkovBraid.even_componentCount_iff_of_ringReducedHomfly_eq`,
  `TauCeti.MarkovBraid.even_componentCount_iff_of_intReducedHomfly_eq`,
  `TauCeti.MarkovBraid.IsKnot.odd_componentCount_of_intReducedHomfly_eq`: parity recovery of
  `componentCount` from `ringReducedHomfly` and `intReducedHomfly`.
- `TauCeti.MarkovBraid.IsKnot.homflyZSlice_zero_intReducedHomfly_sub_one_eq`,
  `MarkovBraid.IsKnot.T_one_sub_T_neg_one_sq_dvd_homflyZSlice_zero_intReducedHomfly_sub_one`,
  `TauCeti.MarkovBraid.IsKnot.eval₂_one_homflyZSlice_zero_intReducedHomfly`,
  `TauCeti.MarkovBraid.IsKnot.eval₂_neg_one_homflyZSlice_zero_intReducedHomfly`: Lickorish–Millett
  constant-$z$ knot congruence, exact quotient formula, and $a = \pm 1$ evaluations.
- `TauCeti.MarkovBraid.jimboTrace_strandIncl`, `TauCeti.KnotTheory.eval₂_ringHomflyUnknot_jimbo`,
  `TauCeti.MarkovBraid.eval₂_ringHomfly_jimbo`,
  `TauCeti.MarkovBraid.sum_jimboWeight_mul_eval₂_ringReducedHomfly_jimbo`,
  `TauCeti.MarkovBraid.eval₂_ringReducedHomfly_jimbo_of_unit`: universal $\mathfrak{sl}_N$ Jimbo
  specialization over commutative rings.
- `TauCeti.KnotTheory.eval₂_ringHomflyUnknot_jones`, `TauCeti.MarkovBraid.eval₂_ringHomfly_jones`,
  `TauCeti.MarkovBraid.jonesDelta_mul_eval₂_ringReducedHomfly_jones`,
  `TauCeti.MarkovBraid.eval₂_ringReducedHomfly_eq_eval₂_jonesPolynomial`,
  `TauCeti.BraidWord.eval₂_ringReducedHomfly_toBraid`: universal Temperley–Lieb and reduced Jones
  specializations without invertibility assumptions on $\delta$.
- `TauCeti.MarkovBraid.eval₂_ringReducedHomfly_eq_normalizedBurauAlexander`,
  `TauCeti.MarkovBraid.eval₂_one_homflyZSlice_intReducedHomfly_of_neg`,
  `TauCeti.MarkovBraid.conwayPolynomial_eq_sum_homflyZSupport`,
  `TauCeti.MarkovBraid.coeff_conwayPolynomial_eq_eval₂_one_homflyZSlice`,
  `TauCeti.MarkovBraid.coeff_conwayPolynomial_zero`: universal Burau–Alexander specialization and
  exact integral Conway polynomial recovery from `homflyZSlice`.
-/

public noncomputable section

open scoped BigOperators LaurentPolynomial Polynomial

namespace TauCeti

/-! ### 1. Sign-automorphism evaluation, diagonal trivialization, and parity recovery -/

namespace KnotTheory

open LaurentPolynomial

section SignEvalAndDiagonal

private theorem units_neg_zpow_val {A : Type*} [CommRing A] (u : Aˣ) (k : ℤ) :
    (((-u : Aˣ) ^ k : Aˣ) : A) = (-1 : A) ^ k.natAbs * ↑(u ^ k) := by
  rw [show (-u : Aˣ) = (-1 : Aˣ) * u from Units.ext (by simp), mul_zpow, Units.val_mul]
  cases k with
  | ofNat _ => simp
  | negSucc _ => simp [zpow_negSucc]

private theorem eval₂_rescale_neg_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (u : Sˣ) (p : R[T;T⁻¹]) :
    eval₂ f u (rescale R (-1 : Rˣ) p) = eval₂ f (-u) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k r =>
    simp only [map_mul, rescale_C, rescale_T, eval₂_C, eval₂_T, map_pow, map_neg, map_one,
      units_neg_zpow_val, one_zpow, Units.val_one, one_mul, mul_assoc]

/-- Evaluating `homflyNegAEquiv R P` at `(a, u)` equals evaluating `P` at `(-a, u)`. -/
theorem eval₂_homflyNegAEquiv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a u : Sˣ)
    (P : R[T;T⁻¹][T;T⁻¹]) :
    eval₂ (eval₂ f u) a (homflyNegAEquiv R P) = eval₂ (eval₂ f u) (-a) P := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | C_mul_T j p =>
    simp only [map_mul, homflyNegAEquiv_C, homflyNegAEquiv_T, map_pow, map_neg, map_one,
      eval₂_C, eval₂_T, units_neg_zpow_val, mul_left_comm]

/-- Evaluating `homflyNegZEquiv R P` at `(a, u)` equals evaluating `P` at `(a, -u)`. -/
theorem eval₂_homflyNegZEquiv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a u : Sˣ)
    (P : R[T;T⁻¹][T;T⁻¹]) :
    eval₂ (eval₂ f u) a (homflyNegZEquiv R P) = eval₂ (eval₂ f (-u)) a P := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | C_mul_T j p =>
    simp only [map_mul, homflyNegZEquiv_C, homflyNegZEquiv_T, eval₂_C, eval₂_T,
      eval₂_rescale_neg_one]

/-- **Positive-diagonal trivialization of `ringHomflyUnknot`**: over any commutative ring `R`, if
`(u : R) = x - x⁻¹`, then `ringHomflyUnknot R` evaluates at `(x, u)` to `1`. -/
theorem eval₂_ringHomflyUnknot_diagonal {R : Type*} [CommRing R] (x u : Rˣ)
    (hu : (u : R) = (x : R) - ((x⁻¹ : Rˣ) : R)) :
    eval₂ (eval₂ (RingHom.id R) u) x (ringHomflyUnknot R) = 1 := by
  rw [ringHomflyUnknot_def]
  simp only [map_mul, map_sub, eval₂_T, eval₂_C, zpow_one, zpow_neg_one, ← hu, Units.mul_inv]

/-- **Signed-diagonal identity for `ringHomflyUnknot`**: over any commutative ring `R`, if
`(u : R) = x⁻¹ - x`, then `ringHomflyUnknot R` evaluates at `(x, u)` to `-1`. -/
theorem eval₂_ringHomflyUnknot_signed_diagonal {R : Type*} [CommRing R] (x u : Rˣ)
    (hu : (u : R) = ((x⁻¹ : Rˣ) : R) - (x : R)) :
    eval₂ (eval₂ (RingHom.id R) u) x (ringHomflyUnknot R) = -1 := by
  rw [ringHomflyUnknot_def]
  simp only [map_mul, map_sub, eval₂_T, eval₂_C, zpow_one, zpow_neg_one,
    show (x : R) - ((x⁻¹ : Rˣ) : R) = -(u : R) by rw [hu]; ring, neg_mul, Units.mul_inv]

end SignEvalAndDiagonal

end KnotTheory

namespace MarkovBraid

open BraidGroup KnotTheory LaurentPolynomial

section DiagonalAndParity

private theorem eval₂_ringReducedHomfly_hom_eq {S R : Type*} [CommRing S] [CommRing R]
    (g : S →+* R) (u a : Rˣ) (β : MarkovBraid) :
    eval₂ (eval₂ g u) a (β.ringReducedHomfly S) =
      eval₂ (eval₂ (RingHom.id R) u) a (β.ringReducedHomfly R) := by
  rw [← homflyMapRingHom_ringReducedHomfly g β, eval₂_homflyMapRingHom, RingHom.id_comp]

/-- **Positive-diagonal trivialization of `ringReducedHomfly`**: over any commutative ring `R`, for
units `x, u : Rˣ` with `(u : R) = x - x⁻¹`, evaluating `β.ringReducedHomfly R` at `(x, u)` gives
`1`. -/
theorem eval₂_ringReducedHomfly_diagonal {R : Type*} [CommRing R] (x u : Rˣ)
    (hu : (u : R) = (x : R) - ((x⁻¹ : Rˣ) : R)) (β : MarkovBraid) :
    eval₂ (eval₂ (RingHom.id R) u) x (β.ringReducedHomfly R) = 1 := by
  let e : R[T;T⁻¹][T;T⁻¹] →+* R := eval₂ (eval₂ (RingHom.id R) u) x
  have hδ : e (ringHomflyUnknot R) = 1 := eval₂_ringHomflyUnknot_diagonal x u hu
  refine congrFun (eq_of_skein (R := R) (M := R) x (u : R) 1
    (F := fun γ ↦ e (γ.ringReducedHomfly R)) (G := fun _ ↦ 1)
    (fun _ _ h ↦ congrArg e (h.ringReducedHomfly_eq R)) (fun _ _ _ ↦ rfl)
    (fun n c i ↦ ?_) (fun _ _ _ ↦ by simp [smul_eq_mul, hu])
    (fun n b ↦ by rw [ringReducedHomfly_strandIncl, map_mul, hδ, one_smul, one_mul])
    (fun _ _ ↦ (one_smul R 1).symm) (by simp [e])) β
  have hsk := congrArg e (ringReducedHomfly_skein R 1 c i)
  simpa only [e, one_mul, map_sub, map_mul, eval₂_T, eval₂_C, zpow_one, zpow_neg_one,
    smul_eq_mul] using hsk

/-- Scalar-homomorphism form of positive-diagonal trivialization for `ringReducedHomfly` along any
ring homomorphism `g : S →+* R`. -/
theorem eval₂_ringReducedHomfly_hom_diagonal {S R : Type*} [CommRing S] [CommRing R] (g : S →+* R)
    (x u : Rˣ) (hu : (u : R) = (x : R) - ((x⁻¹ : Rˣ) : R)) (β : MarkovBraid) :
    eval₂ (eval₂ g u) x (β.ringReducedHomfly S) = 1 := by
  rw [eval₂_ringReducedHomfly_hom_eq, eval₂_ringReducedHomfly_diagonal x u hu]

/-- Integral form of positive-diagonal trivialization for `β.intReducedHomfly`. -/
theorem eval₂_intReducedHomfly_diagonal {R : Type*} [CommRing R] (f : ℤ →+* R) (x u : Rˣ)
    (hu : (u : R) = (x : R) - ((x⁻¹ : Rˣ) : R)) (β : MarkovBraid) :
    eval₂ (eval₂ f u) x β.intReducedHomfly = 1 := by
  rw [← ringReducedHomfly_int, eval₂_ringReducedHomfly_hom_diagonal f x u hu]

/-- **Positive-diagonal trivialization of `ringHomfly`** at `(u : R) = x - x⁻¹`. -/
theorem eval₂_ringHomfly_diagonal {R : Type*} [CommRing R] (x u : Rˣ)
    (hu : (u : R) = (x : R) - ((x⁻¹ : Rˣ) : R)) (β : MarkovBraid) :
    eval₂ (eval₂ (RingHom.id R) u) x (β.ringHomfly R) = 1 := by
  rw [← ringHomflyUnknot_mul_ringReducedHomfly, map_mul,
    eval₂_ringHomflyUnknot_diagonal x u hu, eval₂_ringReducedHomfly_diagonal x u hu, mul_one]

/-- **Signed-diagonal identity for `ringReducedHomfly`**: at `(u : R) = x⁻¹ - x`, evaluating
`β.ringReducedHomfly R` at `(x, u)` yields `(-1) ^ (β.componentCount - 1)`. -/
theorem eval₂_ringReducedHomfly_signed_diagonal {R : Type*} [CommRing R] (x u : Rˣ)
    (hu : (u : R) = ((x⁻¹ : Rˣ) : R) - (x : R)) (β : MarkovBraid) :
    eval₂ (eval₂ (RingHom.id R) u) x (β.ringReducedHomfly R) =
      (-1 : R) ^ (β.componentCount - 1) := by
  calc
    eval₂ (eval₂ (RingHom.id R) u) x (β.ringReducedHomfly R)
      = eval₂ (eval₂ (RingHom.id R) (-u)) x (homflyNegZEquiv R (β.ringReducedHomfly R)) := by
          rw [eval₂_homflyNegZEquiv, neg_neg]
    _ = (-1 : R) ^ (β.componentCount - 1) *
          eval₂ (eval₂ (RingHom.id R) (-u)) x (β.ringReducedHomfly R) := by
          rw [homflyNegZEquiv_ringReducedHomfly, map_mul, map_pow, map_neg, map_one]
    _ = (-1 : R) ^ (β.componentCount - 1) := by
          rw [eval₂_ringReducedHomfly_diagonal x (-u) (by rw [Units.val_neg, hu]; ring), mul_one]

/-- **Signed-diagonal identity for `ringHomfly`**: at `(u : R) = x⁻¹ - x`, evaluating
`β.ringHomfly R` at `(x, u)` yields `(-1) ^ β.componentCount`. -/
theorem eval₂_ringHomfly_signed_diagonal {R : Type*} [CommRing R] (x u : Rˣ)
    (hu : (u : R) = ((x⁻¹ : Rˣ) : R) - (x : R)) (β : MarkovBraid) :
    eval₂ (eval₂ (RingHom.id R) u) x (β.ringHomfly R) = (-1 : R) ^ β.componentCount := by
  have hc : β.componentCount = (β.componentCount - 1) + 1 :=
    (Nat.sub_add_cancel β.componentCount_pos).symm
  rw [← ringHomflyUnknot_mul_ringReducedHomfly, map_mul,
    eval₂_ringHomflyUnknot_signed_diagonal x u hu,
    eval₂_ringReducedHomfly_signed_diagonal x u hu]
  conv_rhs => rw [hc, pow_succ]
  ring

private theorem even_iff_even_of_neg_one_pow_eq {R : Type*} [CommRing R] (hchar : (2 : R) ≠ 0)
    {m n : ℕ} (hpow : (-1 : R) ^ m = (-1 : R) ^ n) : Even m ↔ Even n := by
  have h1 : (1 : R) ≠ -1 := fun h ↦ hchar (by linear_combination h)
  constructor
  · intro hm; by_contra hn
    rw [Even.neg_one_pow hm, (Nat.not_even_iff_odd.mp hn).neg_one_pow] at hpow; exact h1 hpow
  · intro hn; by_contra hm
    rw [(Nat.not_even_iff_odd.mp hm).neg_one_pow, Even.neg_one_pow hn] at hpow; exact h1 hpow.symm

private theorem even_pred_iff_odd_of_pos {c : ℕ} (hc : 0 < c) : Even (c - 1) ↔ Odd c := by
  rcases Nat.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · constructor <;> (rintro ⟨r, hr⟩; omega)
  · simp

/-- **Component-count parity recovery over commutative rings**: in any commutative ring `R` with
`(2 : R) ≠ 0` admitting units `x, u : Rˣ` with `(u : R) = x⁻¹ - x`, equality of
`ringReducedHomfly R` forces equal component-count parity. -/
theorem even_componentCount_iff_of_ringReducedHomfly_eq {R : Type*} [CommRing R]
    (hchar : (2 : R) ≠ 0) (x u : Rˣ) (hu : (u : R) = ((x⁻¹ : Rˣ) : R) - (x : R))
    {β γ : MarkovBraid} (hP : β.ringReducedHomfly R = γ.ringReducedHomfly R) :
    Even β.componentCount ↔ Even γ.componentCount := by
  have hev := congrArg (eval₂ (eval₂ (RingHom.id R) u) x) hP
  rw [eval₂_ringReducedHomfly_signed_diagonal x u hu,
    eval₂_ringReducedHomfly_signed_diagonal x u hu] at hev
  have hsub := even_iff_even_of_neg_one_pow_eq hchar hev
  rwa [even_pred_iff_odd_of_pos β.componentCount_pos,
    even_pred_iff_odd_of_pos γ.componentCount_pos, ← Nat.not_even_iff_odd,
    ← Nat.not_even_iff_odd, not_iff_not] at hsub

/-- Unreduced component-count parity recovery over commutative rings when `(2 : R) ≠ 0` and
`(u : R) = x⁻¹ - x`. -/
theorem even_componentCount_iff_of_ringHomfly_eq {R : Type*} [CommRing R] (hchar : (2 : R) ≠ 0)
    (x u : Rˣ) (hu : (u : R) = ((x⁻¹ : Rˣ) : R) - (x : R)) {β γ : MarkovBraid}
    (hP : β.ringHomfly R = γ.ringHomfly R) :
    Even β.componentCount ↔ Even γ.componentCount := by
  have hev := congrArg (eval₂ (eval₂ (RingHom.id R) u) x) hP
  rw [eval₂_ringHomfly_signed_diagonal x u hu, eval₂_ringHomfly_signed_diagonal x u hu] at hev
  exact even_iff_even_of_neg_one_pow_eq hchar hev

/-- **Unconditional integral component-count parity recovery**: equality of `intReducedHomfly`
forces $c(\beta) \equiv c(\gamma) \pmod 2$. -/
theorem even_componentCount_iff_of_intReducedHomfly_eq {β γ : MarkovBraid}
    (hP : β.intReducedHomfly = γ.intReducedHomfly) :
    Even β.componentCount ↔ Even γ.componentCount := by
  set s : ℤ[T;T⁻¹] := T 1 - T (-1)
  let S := Localization.Away s
  have hinj : Function.Injective (algebraMap (ℤ[T;T⁻¹]) S) :=
    IsLocalization.injective S
      (powers_le_nonZeroDivisors_of_noZeroDivisors
        (T_sub_T_ne_zero (R := ℤ) (by decide : (1 : ℤ) ≠ -1)))
  have hchar : (2 : S) ≠ 0 := fun h2 ↦ by
    rw [← map_ofNat (algebraMap (ℤ[T;T⁻¹]) S) 2, ← map_zero (algebraMap (ℤ[T;T⁻¹]) S)] at h2
    have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 0) (hinj h2)
    rw [show (2 : ℤ[T;T⁻¹]) = C 2 from rfl, ← single_eq_C, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    omega
  let x : Sˣ := Units.map (algebraMap (ℤ[T;T⁻¹]) S).toMonoidHom (genericUnit ℤ)
  let u : Sˣ := -(IsLocalization.Away.algebraMap_isUnit s).unit
  have hu : (u : S) = ((x⁻¹ : Sˣ) : S) - (x : S) := by
    rw [Units.val_neg, IsUnit.unit_spec, show (x : S) = algebraMap (ℤ[T;T⁻¹]) S (T 1) by simp [x],
      show ((x⁻¹ : Sˣ) : S) = algebraMap (ℤ[T;T⁻¹]) S (T (-1)) by simp [x], ← map_sub, ← map_neg]
    exact congrArg (algebraMap (ℤ[T;T⁻¹]) S) (by simp [s])
  refine even_componentCount_iff_of_ringReducedHomfly_eq hchar x u hu ?_
  rw [ringReducedHomfly_def, ringReducedHomfly_def, hP]

/-- Odd component-count parity recovery from `intReducedHomfly`. -/
theorem odd_componentCount_iff_of_intReducedHomfly_eq {β γ : MarkovBraid}
    (hP : β.intReducedHomfly = γ.intReducedHomfly) :
    Odd β.componentCount ↔ Odd γ.componentCount := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd,
    even_componentCount_iff_of_intReducedHomfly_eq hP]

/-- If `β` is a knot presentation and `β.intReducedHomfly = γ.intReducedHomfly`, then `γ` has an
odd number of link components. -/
theorem IsKnot.odd_componentCount_of_intReducedHomfly_eq {β γ : MarkovBraid} (hβ : β.IsKnot)
    (hP : β.intReducedHomfly = γ.intReducedHomfly) : Odd γ.componentCount :=
  (odd_componentCount_iff_of_intReducedHomfly_eq hP).mp
    (by rw [(isKnot_iff β).mp hβ]; exact odd_one)

/-- Field-level component-count parity recovery over any field `K` with `(2 : K) ≠ 0`. -/
theorem even_componentCount_iff_of_reducedHomfly_eq {K : Type*} [Field K] (hchar : (2 : K) ≠ 0)
    {β γ : MarkovBraid} (hP : β.reducedHomfly K = γ.reducedHomfly K) :
    Even β.componentCount ↔ Even γ.componentCount := by
  have hcharR : (2 : RatFunc K) ≠ 0 := fun h2 ↦ hchar <|
    (algebraMap K (RatFunc K)).injective (by simpa only [map_ofNat, map_zero] using h2)
  let x : (RatFunc K)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let u : (RatFunc K)ˣ :=
    -Units.mk0 (RatFunc.X - RatFunc.X⁻¹) (transcendental_ratFunc_X_sub_inv K).ne_zero
  refine even_componentCount_iff_of_ringReducedHomfly_eq hcharR x u (by simp [x, u]) ?_
  rw [ringReducedHomfly_eq_reducedHomfly, ringReducedHomfly_eq_reducedHomfly,
    ← homflyMapRingHom_reducedHomfly (algebraMap K (RatFunc K)) β,
    ← homflyMapRingHom_reducedHomfly (algebraMap K (RatFunc K)) γ, hP]

end DiagonalAndParity

end MarkovBraid

namespace MarkovQuotient

open KnotTheory LaurentPolynomial PaperLib PaperLib.MarkovQuotient

/-- Positive-diagonal trivialization of `MarkovQuotient.ringReducedHomfly`. -/
theorem eval₂_ringReducedHomfly_diagonal {R : Type*} [CommRing R] (x u : Rˣ)
    (hu : (u : R) = (x : R) - ((x⁻¹ : Rˣ) : R)) (q : MarkovQuotient) :
    eval₂ (eval₂ (RingHom.id R) u) x (ringReducedHomfly R q) = 1 := by
  obtain ⟨β, rfl⟩ := PaperLib.MarkovBraid.toMarkovQuotient_surjective q
  simpa only [ringReducedHomfly_toMarkovQuotient] using
    MarkovBraid.eval₂_ringReducedHomfly_diagonal x u hu β

/-- Positive-diagonal trivialization of `MarkovQuotient.ringHomfly`. -/
theorem eval₂_ringHomfly_diagonal {R : Type*} [CommRing R] (x u : Rˣ)
    (hu : (u : R) = (x : R) - ((x⁻¹ : Rˣ) : R)) (q : MarkovQuotient) :
    eval₂ (eval₂ (RingHom.id R) u) x (ringHomfly R q) = 1 := by
  obtain ⟨β, rfl⟩ := PaperLib.MarkovBraid.toMarkovQuotient_surjective q
  simpa only [ringHomfly_toMarkovQuotient] using MarkovBraid.eval₂_ringHomfly_diagonal x u hu β

/-- Signed-diagonal identity for `MarkovQuotient.ringReducedHomfly`. -/
theorem eval₂_ringReducedHomfly_signed_diagonal {R : Type*} [CommRing R] (x u : Rˣ)
    (hu : (u : R) = ((x⁻¹ : Rˣ) : R) - (x : R)) (q : MarkovQuotient) :
    eval₂ (eval₂ (RingHom.id R) u) x (ringReducedHomfly R q) =
      (-1 : R) ^ (q.componentCount - 1) := by
  obtain ⟨β, rfl⟩ := PaperLib.MarkovBraid.toMarkovQuotient_surjective q
  simpa only [ringReducedHomfly_toMarkovQuotient, componentCount_toMarkovQuotient] using
    MarkovBraid.eval₂_ringReducedHomfly_signed_diagonal x u hu β

/-- Signed-diagonal identity for `MarkovQuotient.ringHomfly`. -/
theorem eval₂_ringHomfly_signed_diagonal {R : Type*} [CommRing R] (x u : Rˣ)
    (hu : (u : R) = ((x⁻¹ : Rˣ) : R) - (x : R)) (q : MarkovQuotient) :
    eval₂ (eval₂ (RingHom.id R) u) x (ringHomfly R q) = (-1 : R) ^ q.componentCount := by
  obtain ⟨β, rfl⟩ := PaperLib.MarkovBraid.toMarkovQuotient_surjective q
  simpa only [ringHomfly_toMarkovQuotient, componentCount_toMarkovQuotient] using
    MarkovBraid.eval₂_ringHomfly_signed_diagonal x u hu β

/-- Component-count parity recovery on `MarkovQuotient` from `intReducedHomfly`. -/
theorem even_componentCount_iff_of_intReducedHomfly_eq {q₁ q₂ : MarkovQuotient}
    (hP : intReducedHomfly q₁ = intReducedHomfly q₂) :
    Even q₁.componentCount ↔ Even q₂.componentCount := by
  obtain ⟨β, rfl⟩ := PaperLib.MarkovBraid.toMarkovQuotient_surjective q₁
  obtain ⟨γ, rfl⟩ := PaperLib.MarkovBraid.toMarkovQuotient_surjective q₂
  rw [intReducedHomfly_toMarkovQuotient, intReducedHomfly_toMarkovQuotient] at hP
  simpa only [componentCount_toMarkovQuotient] using
    MarkovBraid.even_componentCount_iff_of_intReducedHomfly_eq hP

end MarkovQuotient

/-! ### 2. Lickorish–Millett constant-$z$ knot congruence and trefoil witness -/

namespace MarkovBraid

open KnotTheory LaurentPolynomial

section LickorishMillettCongruence

private theorem homflyZSlice_zero_eq_zero_of_zero_notMem_image {R : Type*} [CommSemiring R]
    {Q : R[T;T⁻¹][T;T⁻¹]} (h0 : 0 ∉ (homflyZSupport Q).image fun k ↦ (k / 2).toNat) :
    homflyZSlice R 0 Q = 0 := by
  by_contra hne; exact h0 (Finset.mem_image.mpr ⟨0, mem_homflyZSupport_iff.mpr hne, rfl⟩)

/-- **Diagonal identity for `homflyEvenZCompress` on knots over `ℤ`**: for every knot presentation
`β`, evaluating `homflyEvenZCompress ℤ β.intReducedHomfly` at $(a - a^{-1})^2$ gives `1`. -/
theorem IsKnot.eval₂_sq_homflyEvenZCompress_intReducedHomfly {β : MarkovBraid} (hβ : β.IsKnot) :
    Polynomial.eval₂ (RingHom.id (ℤ[T;T⁻¹])) ((T 1 - T (-1)) ^ 2)
      (homflyEvenZCompress ℤ β.intReducedHomfly) = 1 := by
  set s : ℤ[T;T⁻¹] := T 1 - T (-1)
  let S := Localization.Away s
  let ι : ℤ[T;T⁻¹] →+* S := algebraMap (ℤ[T;T⁻¹]) S
  have hinj : Function.Injective ι :=
    IsLocalization.injective S
      (powers_le_nonZeroDivisors_of_noZeroDivisors
        (T_sub_T_ne_zero (R := ℤ) (by decide : (1 : ℤ) ≠ -1)))
  let x : Sˣ := Units.map ι.toMonoidHom (genericUnit ℤ)
  let v : Sˣ := (IsLocalization.Away.algebraMap_isUnit s).unit
  have hv : (v : S) = (x : S) - ((x⁻¹ : Sˣ) : S) := by
    rw [IsUnit.unit_spec, show (x : S) = ι (T 1) by simp [x],
      show ((x⁻¹ : Sˣ) : S) = ι (T (-1)) by simp [x], ← map_sub]
  let evS : ℤ[T;T⁻¹][T;T⁻¹] →+* S := eval₂ (eval₂ (Int.castRingHom S) v) x
  have hevA : evS.comp (homflyIncludeA ℤ) = ι := by
    refine RingHom.ext fun p ↦ ?_
    rw [RingHom.comp_apply, eval₂_homflyIncludeA]
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T j m =>
      have hm : ι (C m) = Int.castRingHom S m := by
        simp only [← RingHom.comp_apply, RingHom.ext_int (ι.comp C) (Int.castRingHom S)]
      have hTj : (↑(x ^ j) : S) = ι (T j) := by
        rw [← map_zpow (Units.map ι.toMonoidHom), Units.coe_map, genericUnit_zpow_val]; rfl
      rw [map_mul, eval₂_C, eval₂_T, map_mul, hm, hTj]
  have hevZ : evS (C (T 2)) = ι (s ^ 2) := by
    rw [show evS (C (T 2)) = eval₂ (Int.castRingHom S) v (T 2) from eval₂_C _ _ _,
      eval₂_T, zpow_two, Units.val_mul, ← sq, IsUnit.unit_spec, map_pow]
  apply hinj
  rw [Polynomial.hom_eval₂, RingHom.comp_id, ← hevZ, ← hevA, ← Polynomial.hom_eval₂,
    hβ.eval₂_homflyIncludeA_C_T_two_homflyEvenZCompress_intReducedHomfly, map_one]
  exact eval₂_intReducedHomfly_diagonal (Int.castRingHom S) x v hv β

/-- **Diagonal identity for `homflyEvenZCompress` on knots over any commutative ring `R`**. -/
theorem IsKnot.eval₂_sq_homflyEvenZCompress_ringReducedHomfly {β : MarkovBraid} (hβ : β.IsKnot)
    (R : Type*) [CommRing R] :
    Polynomial.eval₂ (RingHom.id (R[T;T⁻¹])) ((T 1 - T (-1)) ^ 2)
      (homflyEvenZCompress R (β.ringReducedHomfly R)) = 1 := by
  let φ : ℤ[T;T⁻¹] →+* R[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R)
  have hZ : φ (T 1 - T (-1) : ℤ[T;T⁻¹]) = (T 1 - T (-1) : R[T;T⁻¹]) := by
    simp only [φ, map_sub, T, AddMonoidAlgebra.mapRingHom_single, map_one]
  have h := congrArg φ hβ.eval₂_sq_homflyEvenZCompress_intReducedHomfly
  rwa [Polynomial.hom_eval₂, RingHom.comp_id, map_pow, hZ, map_one,
    Polynomial.eval₂_eq_eval_map, map_homflyEvenZCompress, ← ringReducedHomfly_def,
    ← Polynomial.eval₂_id] at h

/-- Exact quotient formula for the Lickorish–Millett constant-$z$ knot congruence over any
commutative ring `R`. -/
theorem IsKnot.homflyZSlice_zero_ringReducedHomfly_sub_one_eq {β : MarkovBraid} (hβ : β.IsKnot)
    (R : Type*) [CommRing R] :
    homflyZSlice R 0 (β.ringReducedHomfly R) - 1 =
      (T 1 - T (-1)) ^ 2 *
        (- ∑ m ∈ ((homflyZSupport (β.ringReducedHomfly R)).image
            (fun k ↦ (k / 2).toNat)).erase (0 : ℕ),
          homflyZSlice R (2 * (m : ℤ)) (β.ringReducedHomfly R) *
            (T 1 - T (-1)) ^ (2 * m - 2)) := by
  set s : R[T;T⁻¹] := T 1 - T (-1)
  set M : Finset ℕ := (homflyZSupport (β.ringReducedHomfly R)).image (fun k ↦ (k / 2).toNat)
  have hev := hβ.eval₂_sq_homflyEvenZCompress_ringReducedHomfly R
  rw [homflyEvenZCompress_def, ← Polynomial.eval₂AddMonoidHom_apply, map_sum] at hev
  simp only [Polynomial.eval₂AddMonoidHom_apply, Polynomial.eval₂_monomial,
    RingHom.id_apply] at hev
  have hsplit : (∑ m ∈ M, homflyZSlice R (2 * (m : ℤ)) (β.ringReducedHomfly R) * (s ^ 2) ^ m) =
      homflyZSlice R 0 (β.ringReducedHomfly R) +
        ∑ m ∈ M.erase 0, homflyZSlice R (2 * (m : ℤ)) (β.ringReducedHomfly R) * (s ^ 2) ^ m := by
    by_cases h0 : 0 ∈ M
    · rw [← Finset.add_sum_erase M _ h0]; simp
    · rw [homflyZSlice_zero_eq_zero_of_zero_notMem_image h0, zero_add,
        Finset.erase_eq_of_notMem h0]
  have htail :
      (∑ m ∈ M.erase 0, homflyZSlice R (2 * (m : ℤ)) (β.ringReducedHomfly R) * (s ^ 2) ^ m) =
        s ^ 2 * ∑ m ∈ M.erase 0,
          homflyZSlice R (2 * (m : ℤ)) (β.ringReducedHomfly R) * s ^ (2 * m - 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hm)
    conv_lhs => rw [← pow_mul, show 2 * m = 2 + (2 * m - 2) by omega, pow_add]
    ring
  rw [hsplit, htail] at hev
  linear_combination hev

/-- **Exact quotient formula for the Lickorish–Millett constant-$z$ knot congruence over `ℤ`**:
for every knot presentation `β`, `p_0(β)(a) - 1` factors in $\mathbb{Z}[a, a^{-1}]$ as
$(a - a^{-1})^2$ times $-\sum_{m \ge 1} p_{2m}(\beta)(a) (a - a^{-1})^{2m - 2}$. -/
theorem IsKnot.homflyZSlice_zero_intReducedHomfly_sub_one_eq {β : MarkovBraid} (hβ : β.IsKnot) :
    homflyZSlice ℤ 0 β.intReducedHomfly - 1 =
      (T 1 - T (-1)) ^ 2 *
        (- ∑ m ∈ ((homflyZSupport β.intReducedHomfly).image (fun k ↦ (k / 2).toNat)).erase (0 : ℕ),
          homflyZSlice ℤ (2 * (m : ℤ)) β.intReducedHomfly * (T 1 - T (-1)) ^ (2 * m - 2)) := by
  simpa only [ringReducedHomfly_int] using hβ.homflyZSlice_zero_ringReducedHomfly_sub_one_eq ℤ

/-- **Lickorish–Millett constant-$z$ knot congruence over `ℤ`**. -/
theorem IsKnot.T_one_sub_T_neg_one_sq_dvd_homflyZSlice_zero_intReducedHomfly_sub_one
    {β : MarkovBraid} (hβ : β.IsKnot) :
    ((T 1 - T (-1) : ℤ[T;T⁻¹]) ^ 2) ∣ (homflyZSlice ℤ 0 β.intReducedHomfly - 1) :=
  ⟨_, hβ.homflyZSlice_zero_intReducedHomfly_sub_one_eq⟩

/-- **Lickorish–Millett constant-$z$ knot congruence over any commutative ring `R`**. -/
theorem IsKnot.T_one_sub_T_neg_one_sq_dvd_homflyZSlice_zero_ringReducedHomfly_sub_one
    {β : MarkovBraid} (hβ : β.IsKnot) (R : Type*) [CommRing R] :
    ((T 1 - T (-1) : R[T;T⁻¹]) ^ 2) ∣ (homflyZSlice R 0 (β.ringReducedHomfly R) - 1) :=
  ⟨_, hβ.homflyZSlice_zero_ringReducedHomfly_sub_one_eq R⟩

/-- For any knot `β`, evaluating `homflyZSlice R 0 (β.ringReducedHomfly R)` at `a = 1` gives `1`. -/
theorem IsKnot.eval₂_one_homflyZSlice_zero_ringReducedHomfly {β : MarkovBraid} (hβ : β.IsKnot)
    (R : Type*) [CommRing R] :
    eval₂ (RingHom.id R) (1 : Rˣ) (homflyZSlice R 0 (β.ringReducedHomfly R)) = 1 := by
  obtain ⟨q, hq⟩ := hβ.T_one_sub_T_neg_one_sq_dvd_homflyZSlice_zero_ringReducedHomfly_sub_one R
  have hev := congrArg (eval₂ (RingHom.id R) (1 : Rˣ)) hq
  rw [map_sub, map_one, map_mul, map_pow, map_sub, eval₂_T, eval₂_T, one_zpow, one_zpow, sub_self,
    zero_pow (by decide), zero_mul] at hev
  exact sub_eq_zero.mp hev

/-- For any knot `β`, evaluating `homflyZSlice R 0 (β.ringReducedHomfly R)` at `a = -1` is `1`. -/
theorem IsKnot.eval₂_neg_one_homflyZSlice_zero_ringReducedHomfly {β : MarkovBraid} (hβ : β.IsKnot)
    (R : Type*) [CommRing R] :
    eval₂ (RingHom.id R) (-1 : Rˣ) (homflyZSlice R 0 (β.ringReducedHomfly R)) = 1 := by
  obtain ⟨q, hq⟩ := hβ.T_one_sub_T_neg_one_sq_dvd_homflyZSlice_zero_ringReducedHomfly_sub_one R
  have hev := congrArg (eval₂ (RingHom.id R) (-1 : Rˣ)) hq
  have hinv : ((-1 : Rˣ) ^ (-1 : ℤ) : Rˣ) = -1 := by rw [zpow_neg_one]; exact Units.ext (by simp)
  rw [map_sub, map_one, map_mul, map_pow, map_sub, eval₂_T, eval₂_T, zpow_one, hinv, sub_self,
    zero_pow (by decide), zero_mul] at hev
  exact sub_eq_zero.mp hev

/-- For every knot presentation `β`, `homflyZSlice ℤ 0 β.intReducedHomfly` at `a = 1` is `1`. -/
theorem IsKnot.eval₂_one_homflyZSlice_zero_intReducedHomfly {β : MarkovBraid} (hβ : β.IsKnot) :
    eval₂ (Int.castRingHom ℤ) (1 : ℤˣ) (homflyZSlice ℤ 0 β.intReducedHomfly) = 1 := by
  rw [RingHom.ext_int (Int.castRingHom ℤ) (RingHom.id ℤ), ← ringReducedHomfly_int]
  exact hβ.eval₂_one_homflyZSlice_zero_ringReducedHomfly ℤ

/-- For every knot presentation `β`, `homflyZSlice ℤ 0 β.intReducedHomfly` at `a = -1` is `1`. -/
theorem IsKnot.eval₂_neg_one_homflyZSlice_zero_intReducedHomfly {β : MarkovBraid} (hβ : β.IsKnot) :
    eval₂ (Int.castRingHom ℤ) (-1 : ℤˣ) (homflyZSlice ℤ 0 β.intReducedHomfly) = 1 := by
  rw [RingHom.ext_int (Int.castRingHom ℤ) (RingHom.id ℤ), ← ringReducedHomfly_int]
  exact hβ.eval₂_neg_one_homflyZSlice_zero_ringReducedHomfly ℤ

private theorem neg_T_neg_two_mul_T_one_sub_T_neg_one_sq :
    (-T (-2) * (T 1 - T (-1)) ^ 2 : ℤ[T;T⁻¹]) = 2 * T (-2) - T (-4) - 1 := by
  have hsq : (T 1 - T (-1) : ℤ[T;T⁻¹]) ^ 2 = T 2 - 2 * T 0 + T (-2) := by
    linear_combination (by ring : (T 1 - T (-1) : ℤ[T;T⁻¹]) ^ 2 =
      T 1 * T 1 - T 1 * T (-1) - T (-1) * T 1 + T (-1) * T (-1)) +
      (by rw [← T_add]; norm_num : (T 1 : ℤ[T;T⁻¹]) * T 1 = T 2) -
      (by rw [← T_add]; norm_num : (T 1 : ℤ[T;T⁻¹]) * T (-1) = T 0) -
      (by rw [← T_add]; norm_num : (T (-1) : ℤ[T;T⁻¹]) * T 1 = T 0) +
      (by rw [← T_add]; norm_num : (T (-1) : ℤ[T;T⁻¹]) * T (-1) = T (-2))
  rw [hsq]
  linear_combination -(by rw [← T_add]; simp : (T (-2) : ℤ[T;T⁻¹]) * T 2 = 1) +
    2 * (by simp : (T (-2) : ℤ[T;T⁻¹]) * T 0 = T (-2)) -
    (by rw [← T_add]; norm_num : (T (-2) : ℤ[T;T⁻¹]) * T (-2) = T (-4))

/-- **Explicit Lickorish–Millett quotient on the right-handed trefoil `twoStrand 3`**:
$p_0(\beta_2(3))(a) - 1 = 2 a^{-2} - a^{-4} - 1 = -a^{-2} (a - a^{-1})^2$. -/
theorem homflyZSlice_zero_intReducedHomfly_twoStrand_three_sub_one :
    homflyZSlice ℤ 0 (twoStrand 3).intReducedHomfly - 1 = -T (-2) * (T 1 - T (-1)) ^ 2 := by
  rw [intReducedHomfly_twoStrand_three, map_sub, map_add, homflyZSlice_T_mul, homflyZSlice_C_T,
    show (2 : ℤ[T;T⁻¹][T;T⁻¹]) * T (-2) = (2 : ℤ) • T (-2) by simp [two_smul, two_mul],
    map_zsmul, homflyZSlice_T, homflyZSlice_T]
  simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add, two_smul, ← two_mul]
  exact neg_T_neg_two_mul_T_one_sub_T_neg_one_sq.symm

/-- **Non-vacuity witness for the Lickorish–Millett congruence**: on the knot `twoStrand 3`,
`homflyZSlice ℤ 0 (twoStrand 3).intReducedHomfly - 1` is nonzero while divisible by
`(T 1 - T (-1)) ^ 2`. -/
theorem homflyZSlice_zero_intReducedHomfly_twoStrand_three_sub_one_ne_zero :
    (twoStrand 3).IsKnot ∧ homflyZSlice ℤ 0 (twoStrand 3).intReducedHomfly - 1 ≠ 0 := by
  refine ⟨(isKnot_twoStrand_iff 3).mpr ⟨1, by omega⟩, fun h0 ↦ ?_⟩
  rw [homflyZSlice_zero_intReducedHomfly_twoStrand_three_sub_one,
    neg_T_neg_two_mul_T_one_sub_T_neg_one_sq, two_mul, ← T_zero] at h0
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff (-4)) h0
  simp [T_apply] at hc

end LickorishMillettCongruence

end MarkovBraid

/-! ### 3. Universal $\mathfrak{sl}_N$ Jimbo specialization -/

namespace MarkovBraid

open KnotTheory

/-- Adding an uncrossed top strand multiplies `MarkovBraid.jimboTrace` by the $\mathfrak{sl}_N$
quantum dimension `∑ j : Fin N, jimboWeight q j`. -/
@[simp] theorem jimboTrace_strandIncl {R : Type*} [CommRing R] {N n : ℕ} (q : Rˣ)
    (b : BraidGroup (n + 1)) :
    jimboTrace (N := N) ⟨n + 1, BraidGroup.strandIncl b⟩ q =
      (∑ j : Fin N, jimboWeight q j) * jimboTrace (N := N) ⟨n, b⟩ q := by
  rw [jimboTrace_def, jimboTrace_def]; dsimp only
  rw [BraidGroup.exponentSum_strandIncl, jimboWeightedTrace_strandIncl]; ring

end MarkovBraid

namespace KnotTheory

open LaurentPolynomial

/-- **Universal $\mathfrak{sl}_N$ specialization of `ringHomflyUnknot`**: at `(u : R) = q - q⁻¹`,
evaluating `ringHomflyUnknot R` at `(q ^ N, u)` gives `∑ j : Fin N, jimboWeight q j`. -/
theorem eval₂_ringHomflyUnknot_jimbo {R : Type*} [CommRing R] (N : ℕ) (q u : Rˣ)
    (hu : (u : R) = (q : R) - ((q⁻¹ : Rˣ) : R)) :
    eval₂ (eval₂ (RingHom.id R) u) (q ^ N) (ringHomflyUnknot R) = ∑ j : Fin N, jimboWeight q j := by
  rw [ringHomflyUnknot_def]
  simp only [map_mul, map_sub, eval₂_T, eval₂_C, zpow_one, zpow_neg_one]
  rw [← inv_pow, ← jimboWeight_sum (N := N) q, ← hu, mul_right_comm, Units.mul_inv, one_mul]

end KnotTheory

namespace MarkovBraid

open BraidGroup KnotTheory LaurentPolynomial

section JimboSpecialization

/-- **Universal $\mathfrak{sl}_N$ specialization of `ringHomfly`**: over any commutative ring `R`,
for `N : ℕ` and units `q, u : Rˣ` with `(u : R) = q - q⁻¹`, evaluating `β.ringHomfly R` at
`(q ^ N, u)` recovers `β.jimboTrace (N := N) q`. -/
theorem eval₂_ringHomfly_jimbo {R : Type*} [CommRing R] (N : ℕ) (q u : Rˣ)
    (hu : (u : R) = (q : R) - ((q⁻¹ : Rˣ) : R)) (β : MarkovBraid) :
    eval₂ (eval₂ (RingHom.id R) u) (q ^ N) (β.ringHomfly R) = β.jimboTrace (N := N) q := by
  let e : R[T;T⁻¹][T;T⁻¹] →+* R := eval₂ (eval₂ (RingHom.id R) u) (q ^ N)
  have hδ : e (ringHomflyUnknot R) = ∑ j : Fin N, jimboWeight q j :=
    eval₂_ringHomflyUnknot_jimbo N q u hu
  refine congrFun (eq_of_skein (R := R) (M := R) (q ^ N) (u : R) (∑ j : Fin N, jimboWeight q j)
    (F := fun γ ↦ e (γ.ringHomfly R)) (G := fun γ ↦ γ.jimboTrace (N := N) q)
    (fun _ _ h ↦ congrArg e (h.ringHomfly_eq R)) (fun _ _ h ↦ h.jimboTrace_eq q) (fun n c i ↦ ?_)
    (fun n c i ↦ by
      simpa only [one_mul, inv_pow, smul_eq_mul, ← hu] using jimboTrace_skein (N := N) q 1 c i)
    (fun n b ↦ by rw [ringHomfly_strandIncl, map_mul, hδ, smul_eq_mul])
    (fun n b ↦ by rw [jimboTrace_strandIncl, smul_eq_mul])
    (by rw [ringHomfly_one_strand, hδ, jimboTrace_one, zero_add, pow_one])) β
  have hsk := congrArg e (ringHomfly_skein R 1 c i)
  simpa only [e, one_mul, map_sub, map_mul, eval₂_T, eval₂_C, zpow_one, zpow_neg_one,
    smul_eq_mul] using hsk

/-- **Division-free universal $\mathfrak{sl}_N$ specialization of `ringReducedHomfly`**. -/
theorem sum_jimboWeight_mul_eval₂_ringReducedHomfly_jimbo {R : Type*} [CommRing R] (N : ℕ)
    (q u : Rˣ) (hu : (u : R) = (q : R) - ((q⁻¹ : Rˣ) : R)) (β : MarkovBraid) :
    (∑ j : Fin N, jimboWeight q j) *
        eval₂ (eval₂ (RingHom.id R) u) (q ^ N) (β.ringReducedHomfly R) =
      β.jimboTrace (N := N) q := by
  rw [← eval₂_ringHomflyUnknot_jimbo N q u hu, ← map_mul, ringHomflyUnknot_mul_ringReducedHomfly,
    eval₂_ringHomfly_jimbo N q u hu]

/-- Unit quantum-dimension specialization of `ringReducedHomfly` to `d⁻¹ * β.jimboTrace q`. -/
theorem eval₂_ringReducedHomfly_jimbo_of_unit {R : Type*} [CommRing R] (N : ℕ) (q u d : Rˣ)
    (hu : (u : R) = (q : R) - ((q⁻¹ : Rˣ) : R)) (hd : (d : R) = ∑ j : Fin N, jimboWeight q j)
    (β : MarkovBraid) :
    eval₂ (eval₂ (RingHom.id R) u) (q ^ N) (β.ringReducedHomfly R) =
      ((d⁻¹ : Rˣ) : R) * β.jimboTrace (N := N) q := by
  rw [← sum_jimboWeight_mul_eval₂_ringReducedHomfly_jimbo N q u hu β, ← hd, ← mul_assoc,
    Units.inv_mul, one_mul]

/-- Field-level specialization of `reducedHomfly` to `jimboReducedTrace` when `[N]_q ≠ 0`. -/
theorem eval₂_reducedHomfly_jimbo {K : Type*} [Field K] (N : ℕ) (q u : Kˣ)
    (hu : (u : K) = (q : K) - ((q⁻¹ : Kˣ) : K)) (hδ : (∑ j : Fin N, jimboWeight q j) ≠ 0)
    (β : MarkovBraid) :
    eval₂ (eval₂ (RingHom.id K) u) (q ^ N) (β.reducedHomfly K) =
      β.jimboReducedTrace (N := N) q := by
  rw [← ringReducedHomfly_eq_reducedHomfly, jimboReducedTrace_def, eq_div_iff hδ, mul_comm]
  exact sum_jimboWeight_mul_eval₂_ringReducedHomfly_jimbo N q u hu β

end JimboSpecialization

end MarkovBraid

/-! ### 4. Universal Temperley–Lieb and Jones specialization -/

namespace KnotTheory

open LaurentPolynomial TemperleyLieb

/-- **Universal Jones specialization of `ringHomflyUnknot`**: at `(u : R) = A⁻² - A²`, evaluating
`ringHomflyUnknot R` at `(A ^ 4, u)` gives `jonesDelta A = -(A² + A⁻²)`. -/
theorem eval₂_ringHomflyUnknot_jones {R : Type*} [CommRing R] (A u : Rˣ)
    (hu : (u : R) = ((A⁻¹ : Rˣ) : R) ^ 2 - (A : R) ^ 2) :
    eval₂ (eval₂ (RingHom.id R) u) (A ^ 4) (ringHomflyUnknot R) = jonesDelta A := by
  simp only [ringHomflyUnknot_def, map_mul, map_sub, eval₂_C, eval₂_T, zpow_one, zpow_neg_one]
  rw [Units.mul_inv_eq_iff_eq_mul, hu, jonesDelta_def]
  simp only [Units.val_pow_eq_pow_val, ← inv_pow]; ring

end KnotTheory

namespace MarkovBraid

open BraidGroup KnotTheory LaurentPolynomial TemperleyLieb

section JonesSpecialization

/-- **Universal Temperley–Lieb specialization of `ringHomfly`**: over any commutative ring `R`,
for units `A, u : Rˣ` with `(u : R) = A⁻² - A²`, evaluating `β.ringHomfly R` at `(A ^ 4, u)`
recovers `β.jonesTrace A`. -/
theorem eval₂_ringHomfly_jones {R : Type*} [CommRing R] (A u : Rˣ)
    (hu : (u : R) = ((A⁻¹ : Rˣ) : R) ^ 2 - (A : R) ^ 2) (β : MarkovBraid) :
    eval₂ (eval₂ (RingHom.id R) u) (A ^ 4) (β.ringHomfly R) = β.jonesTrace A := by
  let e : R[T;T⁻¹][T;T⁻¹] →+* R := eval₂ (eval₂ (RingHom.id R) u) (A ^ 4)
  have hδ : e (ringHomflyUnknot R) = jonesDelta A := eval₂_ringHomflyUnknot_jones A u hu
  refine congrFun (eq_of_skein (R := R) (M := R) (A ^ 4) (u : R) (jonesDelta A)
    (F := fun γ ↦ e (γ.ringHomfly R)) (G := fun γ ↦ γ.jonesTrace A)
    (fun _ _ h ↦ congrArg e (h.ringHomfly_eq R)) (fun _ _ h ↦ h.jonesTrace_eq A)
    (fun n c i ↦ ?_) (fun n c i ↦ by simpa [← hu] using jonesTrace_skein A 1 c i)
    (fun n b ↦ by rw [ringHomfly_strandIncl, map_mul, hδ, smul_eq_mul])
    (fun n b ↦ jonesTrace_strandIncl A b)
    (by rw [ringHomfly_one_strand, hδ, jonesTrace_one_strand])) β
  have hsk := congrArg e (ringHomfly_skein R 1 c i)
  simpa only [e, one_mul, map_sub, map_mul, eval₂_T, eval₂_C, zpow_one, zpow_neg_one,
    smul_eq_mul] using hsk

/-- **Loop-multiplied universal Jones specialization of `ringReducedHomfly`** over any commutative
ring `R`. -/
theorem jonesDelta_mul_eval₂_ringReducedHomfly_jones {R : Type*} [CommRing R] (A u : Rˣ)
    (hu : (u : R) = ((A⁻¹ : Rˣ) : R) ^ 2 - (A : R) ^ 2) (β : MarkovBraid) :
    jonesDelta A * eval₂ (eval₂ (RingHom.id R) u) (A ^ 4) (β.ringReducedHomfly R) =
      β.jonesTrace A := by
  rw [← eval₂_ringHomflyUnknot_jones A u hu, ← map_mul, ringHomflyUnknot_mul_ringReducedHomfly,
    eval₂_ringHomfly_jones A u hu]

/-- **Universal reduced Jones specialization of `ringReducedHomfly`**: over **every** commutative
ring `R` (with no invertibility hypothesis on `jonesDelta A`), for units `A, u : Rˣ` with
`(u : R) = A⁻² - A²`, evaluating `β.ringReducedHomfly R` at `(A ^ 4, u)` equals `β.jonesPolynomial`
evaluated at `A⁻¹ ^ 2`. -/
theorem eval₂_ringReducedHomfly_eq_eval₂_jonesPolynomial {R : Type*} [CommRing R] (A u : Rˣ)
    (hu : (u : R) = ((A⁻¹ : Rˣ) : R) ^ 2 - (A : R) ^ 2) (β : MarkovBraid) :
    eval₂ (eval₂ (RingHom.id R) u) (A ^ 4) (β.ringReducedHomfly R) =
      eval₂ (Int.castRingHom R) (A⁻¹ ^ 2) β.jonesPolynomial := by
  let eH : R[T;T⁻¹][T;T⁻¹] →+* R := eval₂ (eval₂ (RingHom.id R) u) (A ^ 4)
  let eJ : ℤ[T;T⁻¹] →+* R := eval₂ (Int.castRingHom R) (A⁻¹ ^ 2)
  have hδH : eH (ringHomflyUnknot R) = jonesDelta A := eval₂_ringHomflyUnknot_jones A u hu
  have hAinv : (((A⁻¹ ^ 2)⁻¹ : Rˣ) : R) = (A : R) ^ 2 := by
    rw [show (A⁻¹ ^ 2 : Rˣ)⁻¹ = A ^ 2 by group, Units.val_pow_eq_pow_val]
  have hδJ : eJ (-(T 1 + T (-1))) = jonesDelta A := by
    rw [map_neg, map_add, show eJ (T 1) = ↑((A⁻¹ ^ 2) ^ (1 : ℤ)) from eval₂_T _ _ _,
      show eJ (T (-1)) = ↑((A⁻¹ ^ 2) ^ (-1 : ℤ)) from eval₂_T _ _ _, zpow_one, zpow_neg_one,
      Units.val_pow_eq_pow_val, hAinv, jonesDelta_def]
    ring
  refine congrFun (eq_of_skein (R := R) (M := R) (A ^ 4) (u : R) (jonesDelta A)
    (F := fun γ ↦ eH (γ.ringReducedHomfly R)) (G := fun γ ↦ eJ γ.jonesPolynomial)
    (fun _ _ h ↦ congrArg eH (h.ringReducedHomfly_eq R))
    (fun _ _ h ↦ congrArg eJ h.jonesPolynomial_eq) (fun n c i ↦ ?_) (fun n c i ↦ ?_)
    (fun n b ↦ by rw [ringReducedHomfly_strandIncl, map_mul, hδH, smul_eq_mul])
    (fun n b ↦ by rw [jonesPolynomial_strandIncl, map_mul, hδJ, smul_eq_mul]) (by simp [eH, eJ])) β
  · have hsk := congrArg eH (ringReducedHomfly_skein R 1 c i)
    simpa only [eH, one_mul, map_sub, map_mul, eval₂_T, eval₂_C, zpow_one, zpow_neg_one,
      smul_eq_mul] using hsk
  · have hsk := congrArg eJ (jonesPolynomial_skein 1 c i)
    have hp : eJ (T (-2)) = ((A ^ 4 : Rˣ) : R) := by
      rw [show eJ (T (-2)) = ↑((A⁻¹ ^ 2) ^ (-2 : ℤ)) from eval₂_T _ _ _]; congr 1; group
    have hn : eJ (T 2) = (((A ^ 4)⁻¹ : Rˣ) : R) := by
      rw [show eJ (T 2) = ↑((A⁻¹ ^ 2) ^ (2 : ℤ)) from eval₂_T _ _ _]; congr 1; group
    have hz : eJ (T 1 - T (-1)) = (u : R) := by
      rw [map_sub, show eJ (T 1) = ↑((A⁻¹ ^ 2) ^ (1 : ℤ)) from eval₂_T _ _ _,
        show eJ (T (-1)) = ↑((A⁻¹ ^ 2) ^ (-1 : ℤ)) from eval₂_T _ _ _, zpow_one, zpow_neg_one,
        Units.val_pow_eq_pow_val, hAinv, hu]
    simpa only [one_mul, map_sub, map_mul, hp, hn, hz, smul_eq_mul] using hsk

end JonesSpecialization

end MarkovBraid

namespace BraidWord

open KnotTheory LaurentPolynomial

/-- **Universal closed-diagram Jones specialization of `ringReducedHomfly`**: over any commutative
ring `R`, for any `w : BraidWord (n + 1)` and units `A, u : Rˣ` with `(u : R) = A⁻² - A²`,
evaluating `(⟨n, w.toBraid⟩).ringReducedHomfly R` at `(A ^ 4, u)` recovers
`w.closure.jonesPolynomial` at `A⁻¹ ^ 2`. -/
theorem eval₂_ringReducedHomfly_toBraid {R : Type*} [CommRing R] (A u : Rˣ)
    (hu : (u : R) = ((A⁻¹ : Rˣ) : R) ^ 2 - (A : R) ^ 2) {n : ℕ} (w : BraidWord (n + 1)) :
    eval₂ (eval₂ (RingHom.id R) u) (A ^ 4) ((⟨n, w.toBraid⟩ : MarkovBraid).ringReducedHomfly R) =
      eval₂ (Int.castRingHom R) (A⁻¹ ^ 2) w.closure.jonesPolynomial := by
  rw [MarkovBraid.eval₂_ringReducedHomfly_eq_eval₂_jonesPolynomial A u hu ⟨n, w.toBraid⟩,
    MarkovBraid.jonesPolynomial_mk]

end BraidWord

/-! ### 5. Universal Burau–Alexander specialization and integral Conway recovery -/

namespace KnotTheory

open LaurentPolynomial

/-- Evaluating `ringHomflyUnknot R` at outer parameter `a = 1` gives `0` for every unit `u : Rˣ`. -/
@[simp] theorem eval₂_one_ringHomflyUnknot {R : Type*} [CommRing R] (u : Rˣ) :
    eval₂ (eval₂ (RingHom.id R) u) 1 (ringHomflyUnknot R) = 0 := by
  rw [ringHomflyUnknot_def, map_mul, map_sub, eval₂_T, eval₂_T, one_zpow, one_zpow, sub_self,
    zero_mul]

end KnotTheory

namespace MarkovBraid

open BraidGroup KnotTheory LaurentPolynomial

section BurauAndConway

/-- Evaluating `β.ringHomfly R` at `a = 1` gives `0` for every unit `u : Rˣ`. -/
@[simp] theorem eval₂_one_ringHomfly {R : Type*} [CommRing R] (u : Rˣ) (β : MarkovBraid) :
    eval₂ (eval₂ (RingHom.id R) u) 1 (β.ringHomfly R) = 0 := by
  rw [← ringHomflyUnknot_mul_ringReducedHomfly, map_mul, eval₂_one_ringHomflyUnknot, zero_mul]

/-- **Universal Conway specialization of `ringReducedHomfly`**: over any commutative ring `R` and
unit `u : Rˣ`, evaluating `β.ringReducedHomfly R` at `(1, u)` recovers `β.conwayPolynomial` at
`u`. -/
theorem eval₂_one_ringReducedHomfly_eq_eval₂_conwayPolynomial {R : Type*} [CommRing R]
    (β : MarkovBraid) (u : Rˣ) :
    eval₂ (eval₂ (RingHom.id R) u) 1 (β.ringReducedHomfly R) =
      Polynomial.eval₂ (Int.castRingHom R) (u : R) β.conwayPolynomial := by
  let e : R[T;T⁻¹][T;T⁻¹] →+* R := eval₂ (eval₂ (RingHom.id R) u) 1
  refine congrFun (eq_of_skein (R := R) (M := R) 1 (u : R) 0
    (F := fun γ ↦ e (γ.ringReducedHomfly R))
    (G := fun γ ↦ Polynomial.eval₂ (Int.castRingHom R) (u : R) γ.conwayPolynomial)
    (fun _ _ h ↦ congrArg e (h.ringReducedHomfly_eq R))
    (fun _ _ h ↦ by rw [h.conwayPolynomial_eq]) (fun n c i ↦ ?_) (fun n c i ↦ ?_)
    (fun n b ↦ by simp [e]) (fun n b ↦ by simp) (by simp [e])) β
  · have hsk := congrArg e (ringReducedHomfly_skein R 1 c i)
    simpa only [e, one_mul, inv_one, map_sub, map_mul, eval₂_T, eval₂_C, one_zpow, Units.val_one,
      zpow_one, smul_eq_mul] using hsk
  · have hsk := congrArg (Polynomial.eval₂ (Int.castRingHom R) (u : R))
      (conwayPolynomial_skein 1 c i)
    simpa only [one_mul, inv_one, Units.val_one, smul_eq_mul, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_X] using hsk

/-- **Universal Burau–Alexander specialization of `ringReducedHomfly`**: over any commutative ring
`R`, for units `s, u : Rˣ` with `(u : R) = s⁻¹ - s`, evaluating `β.ringReducedHomfly R` at `(1, u)`
recovers `β.normalizedBurauAlexander s`. -/
theorem eval₂_ringReducedHomfly_eq_normalizedBurauAlexander {R : Type*} [CommRing R]
    (β : MarkovBraid) (s u : Rˣ) (hu : (u : R) = ((s⁻¹ : Rˣ) : R) - (s : R)) :
    eval₂ (eval₂ (RingHom.id R) u) 1 (β.ringReducedHomfly R) = β.normalizedBurauAlexander s := by
  rw [eval₂_one_ringReducedHomfly_eq_eval₂_conwayPolynomial β u, hu,
    ← β.normalizedBurauAlexander_eq_eval₂_conwayPolynomial s]

/-- **Vanishing of negative-$z$ slices at `a = 1` over `ℤ`** for all `k < 0`. -/
theorem eval₂_one_homflyZSlice_intReducedHomfly_of_neg (β : MarkovBraid) {k : ℤ} (hk : k < 0) :
    eval₂ (Int.castRingHom ℤ) (1 : ℤˣ) (homflyZSlice ℤ k β.intReducedHomfly) = 0 := by
  obtain ⟨q, hq⟩ := β.T_one_sub_T_neg_one_dvd_homflyZSlice_intReducedHomfly_of_neg hk
  rw [hq, map_mul, map_sub, eval₂_T, eval₂_T, one_zpow, one_zpow, sub_self, zero_mul]

/-- **Vanishing of negative-$z$ slices at `a = 1` over any commutative ring `R`** (`k < 0`). -/
theorem eval₂_one_homflyZSlice_ringReducedHomfly_of_neg (R : Type*) [CommRing R] (β : MarkovBraid)
    {k : ℤ} (hk : k < 0) :
    eval₂ (RingHom.id R) (1 : Rˣ) (homflyZSlice R k (β.ringReducedHomfly R)) = 0 := by
  obtain ⟨q, hq⟩ := β.T_one_sub_T_neg_one_dvd_homflyZSlice_ringReducedHomfly_of_neg R hk
  rw [hq, map_mul, map_sub, eval₂_T, eval₂_T, one_zpow, one_zpow, sub_self, zero_mul]

/-- Evaluating the outer variable $a \mapsto 1$ in `β.intReducedHomfly` embeds `β.conwayPolynomial`
into $\mathbb{Z}[z, z^{-1}]$. -/
theorem eval₂_one_intReducedHomfly_eq_eval₂_conwayPolynomial (β : MarkovBraid) :
    eval₂ (RingHom.id (ℤ[T;T⁻¹])) 1 β.intReducedHomfly =
      Polynomial.eval₂ C (T 1) β.conwayPolynomial := by
  have h := eval₂_one_ringReducedHomfly_eq_eval₂_conwayPolynomial (R := ℤ[T;T⁻¹]) β (genericUnit ℤ)
  have hid : eval₂ (Int.castRingHom (ℤ[T;T⁻¹])) (genericUnit ℤ) = RingHom.id (ℤ[T;T⁻¹]) := by
    refine RingHom.ext fun p ↦ ?_
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | C_mul_T k m =>
      rw [map_mul, eval₂_C, RingHom.congr_fun (RingHom.ext_int (Int.castRingHom (ℤ[T;T⁻¹])) C) m,
        eval₂_T, genericUnit_zpow_val, RingHom.id_apply]
  rwa [ringReducedHomfly_def, eval₂_homflyMapRingHom, RingHom.id_comp, hid,
    RingHom.ext_int (Int.castRingHom (ℤ[T;T⁻¹])) C, genericUnit_val] at h

private theorem coeff_eval₂_C_T_one (P : ℤ[X]) (k : ℕ) :
    (Polynomial.eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (T 1) P).coeff (k : ℤ) = P.coeff k := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  have hsum : (∑ m ∈ P.support, C (P.coeff m) * (T 1 : ℤ[T;T⁻¹]) ^ m).coeff (k : ℤ) =
      ∑ m ∈ P.support, (C (P.coeff m) * (T 1 : ℤ[T;T⁻¹]) ^ m).coeff (k : ℤ) := by
    simp [AddMonoidAlgebra.coeff_sum]
  have hterm (m : ℕ) :
      (C (P.coeff m) * (T 1 : ℤ[T;T⁻¹]) ^ m).coeff (k : ℤ) = if m = k then P.coeff k else 0 := by
    rw [T_pow, mul_one, coeff_C_mul]
    by_cases hmk : m = k
    · subst hmk; simp [T_apply]
    · simp [T_apply, hmk]
  rw [hsum]; simp only [hterm, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact (Polynomial.notMem_support_iff.mp hk).symm

/-- **Conway coefficient extraction from `homflyZSlice`**: for every Markov braid `β` and `k : ℕ`,
`β.conwayPolynomial.coeff k` equals `homflyZSlice ℤ k β.intReducedHomfly` evaluated at `a = 1`. -/
theorem coeff_conwayPolynomial_eq_eval₂_one_homflyZSlice (β : MarkovBraid) (k : ℕ) :
    β.conwayPolynomial.coeff k =
      eval₂ (Int.castRingHom ℤ) (1 : ℤˣ) (homflyZSlice ℤ (k : ℤ) β.intReducedHomfly) := by
  rw [← coeff_eval₂_C_T_one, ← eval₂_one_intReducedHomfly_eq_eval₂_conwayPolynomial]
  conv_lhs => rw [← sum_homflyZSupport_mul_C_T β.intReducedHomfly]
  let f (m : ℤ) : ℤ[T;T⁻¹] :=
    eval₂ (RingHom.id (ℤ[T;T⁻¹])) 1
      (homflyIncludeA ℤ (homflyZSlice ℤ m β.intReducedHomfly) * C (T m))
  have hsum : (∑ m ∈ homflyZSupport β.intReducedHomfly, f m).coeff (k : ℤ) =
      ∑ m ∈ homflyZSupport β.intReducedHomfly, (f m).coeff (k : ℤ) := by
    simp [AddMonoidAlgebra.coeff_sum]
  rw [map_sum, hsum]
  have hevA (p : ℤ[T;T⁻¹]) :
      eval₂ (RingHom.id (ℤ[T;T⁻¹])) 1 (homflyIncludeA ℤ p) =
        C (eval₂ (Int.castRingHom ℤ) (1 : ℤˣ) p) := by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T j r =>
      have hr : C (Int.castRingHom ℤ r) = C r := by
        rw [RingHom.ext_int (Int.castRingHom ℤ) (RingHom.id ℤ), RingHom.id_apply]
      simp only [map_mul, homflyIncludeA_C, homflyIncludeA_T, eval₂_C, RingHom.id_apply,
        eval₂_T, one_zpow, Units.val_one, mul_one, hr]
  have hterm (m : ℤ) : (f m).coeff (k : ℤ) = if m = (k : ℤ) then
      eval₂ (Int.castRingHom ℤ) (1 : ℤˣ) (homflyZSlice ℤ (k : ℤ) β.intReducedHomfly) else 0 := by
    dsimp [f]
    rw [map_mul, hevA, eval₂_C, RingHom.id_apply, coeff_C_mul, T_apply, mul_ite, mul_one, mul_zero]
    by_cases hmk : m = (k : ℤ)
    · subst hmk; simp
    · simp [hmk]
  simp only [hterm, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · symm
    have h0 : homflyZSlice ℤ (k : ℤ) β.intReducedHomfly = 0 := by
      by_contra hne; exact hk (mem_homflyZSupport_iff.mpr hne)
    rw [h0, map_zero]

/-- **Exact integral Conway polynomial recovery from `intReducedHomfly`**: `β.conwayPolynomial` is
the finite sum over non-negative $z$-exponents in `homflyZSupport β.intReducedHomfly` of
`homflyZSlice ℤ k β.intReducedHomfly` evaluated at `a = 1` times `X ^ k.toNat`. -/
theorem conwayPolynomial_eq_sum_homflyZSupport (β : MarkovBraid) :
    β.conwayPolynomial =
      ∑ k ∈ (homflyZSupport β.intReducedHomfly).filter (0 ≤ ·),
        Polynomial.C (eval₂ (Int.castRingHom ℤ) (1 : ℤˣ)
          (homflyZSlice ℤ k β.intReducedHomfly)) * Polynomial.X ^ k.toNat := by
  ext n
  let c (k : ℤ) : ℤ := eval₂ (Int.castRingHom ℤ) (1 : ℤˣ) (homflyZSlice ℤ k β.intReducedHomfly)
  have hsum :
      (∑ k ∈ (homflyZSupport β.intReducedHomfly).filter (0 ≤ ·),
          Polynomial.C (c k) * Polynomial.X ^ k.toNat).coeff n =
        ∑ k ∈ (homflyZSupport β.intReducedHomfly).filter (0 ≤ ·),
          (Polynomial.C (c k) * Polynomial.X ^ k.toNat).coeff n :=
    map_sum (Polynomial.lcoeff ℤ n) _ _
  rw [coeff_conwayPolynomial_eq_eval₂_one_homflyZSlice, hsum]
  have hterm : ∀ k ∈ (homflyZSupport β.intReducedHomfly).filter (0 ≤ ·),
      (Polynomial.C (c k) * Polynomial.X ^ k.toNat).coeff n =
        if k = (n : ℤ) then c (n : ℤ) else 0 := fun k hk ↦ by
    have hk0 : 0 ≤ k := (Finset.mem_filter.mp hk).2
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hkn : k = (n : ℤ)
    · subst hkn; simp
    · simp [hkn, show n ≠ k.toNat from fun h ↦ hkn (by omega)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · have hnot : (n : ℤ) ∉ homflyZSupport β.intReducedHomfly := fun hm ↦
      hn (Finset.mem_filter.mpr ⟨hm, Int.natCast_nonneg n⟩)
    have h0 : homflyZSlice ℤ (n : ℤ) β.intReducedHomfly = 0 := by
      by_contra hne; exact hnot (mem_homflyZSupport_iff.mpr hne)
    simp [h0]

/-- **Constant term of `conwayPolynomial`**: `[z^0] ∇(β) = 1` when `β` has `1` component and `0`
when `β` has `2` or more components. -/
theorem coeff_conwayPolynomial_zero (β : MarkovBraid) :
    β.conwayPolynomial.coeff 0 = if β.componentCount = 1 then 1 else 0 := by
  refine congrFun (eq_of_skein (R := ℤ) (M := ℤ) 1 0 0
    (F := fun γ ↦ γ.conwayPolynomial.coeff 0)
    (G := fun γ ↦ if γ.componentCount = 1 then 1 else 0)
    (fun _ _ h ↦ by rw [h.conwayPolynomial_eq]) (fun _ _ h ↦ by rw [h.componentCount_eq])
    (fun n c i ↦ ?_) (fun n c i ↦ ?_) (fun n b ↦ by simp) (fun n b ↦ ?_) (by simp)) β
  · have h := congrArg (fun p : ℤ[X] ↦ p.coeff 0) (conwayPolynomial_skein 1 c i)
    simpa only [one_mul, inv_one, Units.val_one, smul_eq_mul, zero_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_mul_zero] using h
  · simp only [inv_one, Units.val_one, smul_eq_mul, one_mul, zero_mul,
      componentCount_sigma_mul_eq_sigma_inv_mul, sub_self]
  · simp only [zero_smul, componentCount_strandIncl]
    have hpos := (MarkovBraid.mk n b).componentCount_pos
    exact ite_eq_right (by omega)

/-- Evaluating `homflyZSlice ℤ 0 β.intReducedHomfly` at `a = 1` gives `1` if `β.componentCount = 1`
and `0` otherwise. -/
theorem eval₂_one_homflyZSlice_zero_intReducedHomfly (β : MarkovBraid) :
    eval₂ (Int.castRingHom ℤ) (1 : ℤˣ) (homflyZSlice ℤ 0 β.intReducedHomfly) =
      if β.componentCount = 1 then 1 else 0 := by
  conv_lhs => rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl]
  rw [← coeff_conwayPolynomial_eq_eval₂_one_homflyZSlice, coeff_conwayPolynomial_zero]

/-- Over any commutative ring `R`, evaluating `homflyZSlice R 0 (β.ringReducedHomfly R)` at `a = 1`
gives `1` if `β.componentCount = 1` and `0` otherwise. -/
theorem eval₂_one_homflyZSlice_zero_ringReducedHomfly (R : Type*) [CommRing R] (β : MarkovBraid) :
    eval₂ (RingHom.id R) (1 : Rˣ) (homflyZSlice R 0 (β.ringReducedHomfly R)) =
      if β.componentCount = 1 then 1 else 0 := by
  have h : eval₂ (RingHom.id R) (1 : Rˣ) (homflyZSlice R 0 (β.ringReducedHomfly R)) =
      Int.castRingHom R (eval₂ (Int.castRingHom ℤ) (1 : ℤˣ)
        (homflyZSlice ℤ 0 β.intReducedHomfly)) := by
    rw [ringReducedHomfly_def, ← mapRingHom_homflyZSlice, eval₂_mapRingHom, RingHom.id_comp,
      hom_eval₂, RingHom.ext_int ((Int.castRingHom R).comp (Int.castRingHom ℤ)) (Int.castRingHom R),
      map_one]
  rw [h, eval₂_one_homflyZSlice_zero_intReducedHomfly]
  split_ifs <;> simp

end BurauAndConway

end MarkovBraid

end TauCeti
