module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Horadam Polynomials and Characteristic-$p$ Factorizations

This module develops the algebraic theory of the **Horadam polynomials**
`PaperLib.Polynomial.horadamPolyW f g n` ($W_n(f, g)$) and
`PaperLib.Polynomial.horadamPolyw f g n` ($w_n(f, g)$) over an arbitrary commutative ring `R`,
defined as the Fibonacci-type and Lucas-type sequences satisfying
$X_{n+2} = f \cdot X_{n+1} + g \cdot X_n$ with initial values $(W_0, W_1) = (0, 1)$ and
$(w_0, w_1) = (2, f)$.

## Main definitions

* `PaperLib.Polynomial.horadamPolyW`, `PaperLib.Polynomial.horadamPolyw`: Fibonacci-type and
  Lucas-type Horadam polynomials over an arbitrary commutative ring.

## Main results

* `PaperLib.Polynomial.horadamPolyW_def`, `PaperLib.Polynomial.horadamPolyw_def`,
  `PaperLib.Polynomial.map_horadamPolyW`, `PaperLib.Polynomial.map_horadamPolyw`:
  identifications with Lucas sequences and coefficient base change.
* `PaperLib.Polynomial.horadamPolyW_X_one_eq_fibonacciPoly`,
  `PaperLib.Polynomial.horadamPolyW_X_neg_one_eq_chebyshevS`,
  `PaperLib.Polynomial.horadamPolyW_two_X_neg_one_eq_chebyshevU`,
  `PaperLib.Polynomial.horadamPolyw_X_neg_one_eq_chebyshevC`,
  `PaperLib.Polynomial.horadamPolyw_two_X_neg_one_eq_two_mul_chebyshevT`: bridges to Fibonacci
  (`Polynomial.fibonacciPoly`) and Chebyshev (`Polynomial.Chebyshev.S`, `U`, `C`, `T`) polynomials.
* `PaperLib.Polynomial.horadamPolyW_prime_pow_of_odd`, `PaperLib.Polynomial.horadamPolyW_two_pow`,
  `PaperLib.Polynomial.horadamPolyw_prime_pow`, `PaperLib.Polynomial.horadamPolyW_prime_pow_mul`,
  `PaperLib.Polynomial.horadamPolyw_prime_pow_mul`: universal characteristic-$p$ Frobenius
  factorizations.
* `PaperLib.Polynomial.dvd_horadamPolyW_sub_of_odd`,
  `PaperLib.Polynomial.dvd_horadamPolyW_sub_of_even`,
  `PaperLib.Polynomial.dvd_two_mul_horadamPolyW_sub_of_even`,
  `PaperLib.Polynomial.dvd_horadamPolyW_sub_of_even_of_invertible`,
  `PaperLib.Polynomial.dvd_horadamPolyW_sub_of_even_field`: Flórez–Higuita–Ramírez congruences
  modulo $f^2 + 4g$.
* `PaperLib.Polynomial.horadamPolyW_succ_eq_sum`,
  `PaperLib.Polynomial.exists_coeff_horadamPolyW_eq_sum`,
  `PaperLib.Polynomial.dvd_horadamPolyW_of_even`,
  `PaperLib.Polynomial.isCoprime_horadamPolyW_of_odd_of_isCoprime`,
  `PaperLib.Polynomial.isCoprime_horadamPolyW_of_odd`,
  `PaperLib.Polynomial.horadamPolyW_two_mul_add_one`,
  `PaperLib.Polynomial.horadamPolyW_two_mul_charTwo`,
  `PaperLib.Polynomial.horadamPolyW_two_mul_add_one_charTwo`: binomial expansion, parity
  divisibility/coprimality, and characteristic-$2$ squaring.
* `PaperLib.Polynomial.natDegree_horadamPolyW_linear`,
  `PaperLib.Polynomial.leadingCoeff_horadamPolyW_linear`,
  `PaperLib.Polynomial.natDegree_horadamPolyw_linear`,
  `PaperLib.Polynomial.leadingCoeff_horadamPolyw_linear`,
  `PaperLib.Polynomial.natDegree_horadamPolyW_one_linear`,
  `PaperLib.Polynomial.leadingCoeff_horadamPolyW_one_linear`: degree and leading-coefficient
  formulas over integral domains.

## References

* A. F. Horadam, *Basic Properties of a Certain Generalized Sequence of Numbers*,
  The Fibonacci Quarterly **3** (1965), 161–176, DOI `10.1080/00150517.1965.12431416`.
* V. E. Hoggatt and C. T. Long, *Divisibility Properties of Generalized Fibonacci Polynomials*,
  The Fibonacci Quarterly **12** (1974), 113–120, DOI `10.1080/00150517.1974.12430744`.
* A. F. Horadam and J. M. Mahon, *Pell and Pell-Lucas Polynomials*,
  The Fibonacci Quarterly **23** (1985), 7–20, DOI `10.1080/00150517.1985.12429849`.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, John Wiley & Sons, New York, 2001,
  DOI `10.1002/9781118033067`.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Horadam polynomials and basic API -/

section Basic

variable {R : Type*} [CommRing R]

/-- The Fibonacci-type Horadam polynomial sequence `W_n(f, g) ∈ R[X]`, satisfying
`W_0 = 0`, `W_1 = 1`, and `W_{n + 2} = f * W_{n + 1} + g * W_n`. -/
noncomputable def horadamPolyW (f g : R[X]) (n : ℕ) : R[X] :=
  LinearRecurrence.lucasU f (-g) n

/-- The Lucas-type Horadam polynomial sequence `w_n(f, g) ∈ R[X]`, satisfying
`w_0 = 2`, `w_1 = f`, and `w_{n + 2} = f * w_{n + 1} + g * w_n`. -/
noncomputable def horadamPolyw (f g : R[X]) (n : ℕ) : R[X] :=
  LinearRecurrence.lucasV f (-g) n

/-- Definitional identification of `horadamPolyW f g n` with `LinearRecurrence.lucasU f (-g) n`. -/
theorem horadamPolyW_def (f g : R[X]) (n : ℕ) :
    horadamPolyW f g n = LinearRecurrence.lucasU f (-g) n := by
  rfl

/-- Definitional identification of `horadamPolyw f g n` with `LinearRecurrence.lucasV f (-g) n`. -/
theorem horadamPolyw_def (f g : R[X]) (n : ℕ) :
    horadamPolyw f g n = LinearRecurrence.lucasV f (-g) n := by
  rfl

/-- The zeroth Fibonacci-type Horadam polynomial is `0`. -/
@[simp, grind =]
theorem horadamPolyW_zero (f g : R[X]) : horadamPolyW f g 0 = 0 :=
  LinearRecurrence.lucasU_zero f (-g)

/-- The first Fibonacci-type Horadam polynomial is `1`. -/
@[simp, grind =]
theorem horadamPolyW_one (f g : R[X]) : horadamPolyW f g 1 = 1 :=
  LinearRecurrence.lucasU_one f (-g)

/-- Three-term recurrence `W_{n + 2}(f, g) = f * W_{n + 1}(f, g) + g * W_n(f, g)`. -/
@[simp, grind =]
theorem horadamPolyW_add_two (f g : R[X]) (n : ℕ) :
    horadamPolyW f g (n + 2) = f * horadamPolyW f g (n + 1) + g * horadamPolyW f g n := by
  rw [horadamPolyW_def, horadamPolyW_def, horadamPolyW_def, LinearRecurrence.lucasU_add_two,
    neg_mul, sub_neg_eq_add]

/-- The zeroth Lucas-type Horadam polynomial is `2`. -/
@[simp, grind =]
theorem horadamPolyw_zero (f g : R[X]) : horadamPolyw f g 0 = 2 :=
  LinearRecurrence.lucasV_zero f (-g)

/-- The first Lucas-type Horadam polynomial is `f`. -/
@[simp, grind =]
theorem horadamPolyw_one (f g : R[X]) : horadamPolyw f g 1 = f :=
  LinearRecurrence.lucasV_one f (-g)

/-- Three-term recurrence `w_{n + 2}(f, g) = f * w_{n + 1}(f, g) + g * w_n(f, g)`. -/
@[simp, grind =]
theorem horadamPolyw_add_two (f g : R[X]) (n : ℕ) :
    horadamPolyw f g (n + 2) = f * horadamPolyw f g (n + 1) + g * horadamPolyw f g n := by
  rw [horadamPolyw_def, horadamPolyw_def, horadamPolyw_def, LinearRecurrence.lucasV_add_two,
    neg_mul, sub_neg_eq_add]

/-- The second Fibonacci-type Horadam polynomial is `f`. -/
theorem horadamPolyW_two (f g : R[X]) : horadamPolyW f g 2 = f := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, horadamPolyW_add_two, horadamPolyW_one, horadamPolyW_zero]
  ring

/-- The third Fibonacci-type Horadam polynomial is `f ^ 2 + g`. -/
theorem horadamPolyW_three (f g : R[X]) : horadamPolyW f g 3 = f ^ 2 + g := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, horadamPolyW_add_two, horadamPolyW_two, horadamPolyW_one]
  ring

/-- The second Lucas-type Horadam polynomial is `f ^ 2 + 2 * g`. -/
theorem horadamPolyw_two (f g : R[X]) : horadamPolyw f g 2 = f ^ 2 + 2 * g := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, horadamPolyw_add_two, horadamPolyw_one, horadamPolyw_zero]
  ring

/-- The third Lucas-type Horadam polynomial is `f ^ 3 + 3 * f * g`. -/
theorem horadamPolyw_three (f g : R[X]) : horadamPolyw f g 3 = f ^ 3 + 3 * f * g := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, horadamPolyw_add_two, horadamPolyw_two, horadamPolyw_one]
  ring

private lemma map_lucasU {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (p q : A)
    (n : ℕ) : φ (LinearRecurrence.lucasU p q n) = LinearRecurrence.lucasU (φ p) (φ q) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp only [LinearRecurrence.lucasU_add_two, map_sub, map_mul, ih0, ih1]

private lemma map_lucasV {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (p q : A)
    (n : ℕ) : φ (LinearRecurrence.lucasV p q n) = LinearRecurrence.lucasV (φ p) (φ q) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [LinearRecurrence.lucasV_zero, map_ofNat]
  | one => simp
  | more n ih0 ih1 =>
    simp only [LinearRecurrence.lucasV_add_two, map_sub, map_mul, ih0, ih1]

/-- Mapping coefficients along a ring homomorphism preserves `horadamPolyW`. -/
@[simp]
theorem map_horadamPolyW {S : Type*} [CommRing S] (φ : R →+* S) (f g : R[X]) (n : ℕ) :
    (horadamPolyW f g n).map φ = horadamPolyW (f.map φ) (g.map φ) n := by
  rw [horadamPolyW_def, horadamPolyW_def, ← coe_mapRingHom φ, map_lucasU, map_neg]

/-- Mapping coefficients along a ring homomorphism preserves `horadamPolyw`. -/
@[simp]
theorem map_horadamPolyw {S : Type*} [CommRing S] (φ : R →+* S) (f g : R[X]) (n : ℕ) :
    (horadamPolyw f g n).map φ = horadamPolyw (f.map φ) (g.map φ) n := by
  rw [horadamPolyw_def, horadamPolyw_def, ← coe_mapRingHom φ, map_lucasV, map_neg]

end Basic

/-! ### Bridges to Fibonacci and Chebyshev polynomials -/

section Bridges

variable {R : Type*} [CommRing R]

private lemma horadamPolyW_eq_of_rec {f g : R[X]} {u : ℕ → R[X]} (h0 : u 0 = 0)
    (h1 : u 1 = 1) (hrec : ∀ n, u (n + 2) = f * u (n + 1) + g * u n) (n : ℕ) :
    horadamPolyW f g n = u n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1]
  | more n ih0 ih1 => rw [horadamPolyW_add_two, hrec, ih0, ih1]

private lemma horadamPolyw_eq_of_rec {f g : R[X]} {v : ℕ → R[X]} (h0 : v 0 = 2)
    (h1 : v 1 = f) (hrec : ∀ n, v (n + 2) = f * v (n + 1) + g * v n) (n : ℕ) :
    horadamPolyw f g n = v n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1]
  | more n ih0 ih1 => rw [horadamPolyw_add_two, hrec, ih0, ih1]

/-- Specialization `W_n(X, 1)` equals the `n`-th Fibonacci polynomial `fibonacciPoly R n`. -/
theorem horadamPolyW_X_one_eq_fibonacciPoly (n : ℕ) :
    horadamPolyW (X : R[X]) 1 n = fibonacciPoly R n :=
  horadamPolyW_eq_of_rec (fibonacciPoly_zero R) (fibonacciPoly_one R)
    (fun m ↦ by rw [fibonacciPoly_add_two, one_mul]) n

/-- Specialization `W_{n + 1}(X, -1)` equals the rescaled Chebyshev polynomial of the second
kind `Chebyshev.S R n`. -/
theorem horadamPolyW_X_neg_one_eq_chebyshevS (n : ℕ) :
    horadamPolyW (X : R[X]) (-1) (n + 1) = Chebyshev.S R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, horadamPolyW_add_two, ih0, ih1]
    push_cast
    rw [Chebyshev.S_add_two]
    ring

/-- Specialization `W_{n + 1}(2 * X, -1)` equals the Chebyshev polynomial of the second kind
`Chebyshev.U R n`. -/
theorem horadamPolyW_two_X_neg_one_eq_chebyshevU (n : ℕ) :
    horadamPolyW (2 * X : R[X]) (-1) (n + 1) = Chebyshev.U R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, horadamPolyW_add_two, ih0, ih1]
    push_cast
    rw [Chebyshev.U_add_two]
    ring

/-- Specialization `w_n(X, -1)` equals the rescaled Chebyshev polynomial of the first kind
`Chebyshev.C R n`. -/
theorem horadamPolyw_X_neg_one_eq_chebyshevC (n : ℕ) :
    horadamPolyw (X : R[X]) (-1) n = Chebyshev.C R n :=
  horadamPolyw_eq_of_rec (v := fun m ↦ Chebyshev.C R m)
    (by simp) (by simp) (fun m ↦ by push_cast; rw [Chebyshev.C_add_two]; ring) n

/-- Specialization `w_n(2 * X, -1)` equals `2 * Chebyshev.T R n`. -/
theorem horadamPolyw_two_X_neg_one_eq_two_mul_chebyshevT (n : ℕ) :
    horadamPolyw (2 * X : R[X]) (-1) n = 2 * Chebyshev.T R n :=
  horadamPolyw_eq_of_rec (v := fun m ↦ 2 * Chebyshev.T R m)
    (by simp) (by simp) (fun m ↦ by push_cast; rw [Chebyshev.T_add_two]; ring) n

end Bridges

/-! ### Universal characteristic-`p` Frobenius and prime-power factorizations -/

section CharPUniversal

private abbrev UnivPoly (p : ℕ) : Type := MvPolynomial (Fin 2) (ZMod p)

private noncomputable def univSplitPoly (p : ℕ) (K : Type) [Field K] [Algebra (UnivPoly p) K] :
    K[X] :=
  X ^ 2 - C (algebraMap (UnivPoly p) K (MvPolynomial.X 0)) * X -
    C (algebraMap (UnivPoly p) K (MvPolynomial.X 1))

private lemma exists_splitting_roots_universal (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [Algebra (UnivPoly p) K] [IsFractionRing (UnivPoly p) K] :
    ∃ α β : (univSplitPoly p K).SplittingField,
      α + β = algebraMap K (univSplitPoly p K).SplittingField
        (algebraMap (UnivPoly p) K (MvPolynomial.X 0)) ∧
      α * β = -(algebraMap K (univSplitPoly p K).SplittingField
        (algebraMap (UnivPoly p) K (MvPolynomial.X 1))) ∧
      α - β ≠ 0 := by
  set U := UnivPoly p
  set P := univSplitPoly p K
  set L := P.SplittingField
  have hP_deg : P.degree = 2 := by
    have hdeg1 : (C (algebraMap U K (MvPolynomial.X 0)) * (X : K[X])).degree ≤ 1 := by
      refine (degree_mul_le _ _).trans ?_
      have h0 : (C (algebraMap U K (MvPolynomial.X 0))).degree + (X : K[X]).degree ≤ 0 + 1 :=
        add_le_add degree_C_le degree_X_le
      simpa using h0
    have hdeg2 : (C (algebraMap U K (MvPolynomial.X 0)) * (X : K[X]) +
        C (algebraMap U K (MvPolynomial.X 1))).degree ≤ 1 :=
      (degree_add_le _ _).trans (max_le hdeg1 (degree_C_le.trans (by norm_num)))
    have hlt : (C (algebraMap U K (MvPolynomial.X 0)) * (X : K[X]) +
        C (algebraMap U K (MvPolynomial.X 1))).degree < ((X : K[X]) ^ 2).degree := by
      rw [degree_X_pow]
      exact lt_of_le_of_lt hdeg2 (by norm_num)
    have hP_eq : P = X ^ 2 - (C (algebraMap U K (MvPolynomial.X 0)) * X +
        C (algebraMap U K (MvPolynomial.X 1))) := by
      dsimp [P, univSplitPoly]; ring
    rw [hP_eq, degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
    rfl
  have hP_natDeg : P.natDegree = 2 := natDegree_eq_of_degree_eq_some hP_deg
  have hP_map_natDeg : (P.map (algebraMap K L)).natDegree = 2 := by
    rw [natDegree_map_eq_of_injective (algebraMap K L).injective, hP_natDeg]
  have hcards : (P.map (algebraMap K L)).roots.card = 2 := by
    rw [← hP_map_natDeg]
    exact (SplittingField.splits P).natDegree_eq_card_roots.symm
  have hne_zero : (P.map (algebraMap K L)).roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcards
    norm_num at hcards
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne_zero
  have hP_map_ne : P.map (algebraMap K L) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hP_map_natDeg
    norm_num at hP_map_natDeg
  have hroot : (P.map (algebraMap K L)).eval α = 0 :=
    (mem_roots hP_map_ne).mp hα
  have hα_eq : α ^ 2 - algebraMap K L (algebraMap U K (MvPolynomial.X 0)) * α -
      algebraMap K L (algebraMap U K (MvPolynomial.X 1)) = 0 := by
    simpa [P, univSplitPoly] using hroot
  refine ⟨α, algebraMap K L (algebraMap U K (MvPolynomial.X 0)) - α, by ring, ?_, ?_⟩
  · calc
      α * (algebraMap K L (algebraMap U K (MvPolynomial.X 0)) - α)
          = -(α ^ 2 - algebraMap K L (algebraMap U K (MvPolynomial.X 0)) * α) := by ring
      _ = -(algebraMap K L (algebraMap U K (MvPolynomial.X 1))) := by
          rw [sub_eq_zero.mp hα_eq]
  · have hdisc_ne : (MvPolynomial.X 0 : U) ^ 2 + 4 * MvPolynomial.X 1 ≠ 0 := by
      intro h0
      have hev := congr_arg (MvPolynomial.eval (![1, 0] : Fin 2 → ZMod p)) h0
      simp only [map_add, map_pow, map_mul, map_ofNat, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_zero, add_zero, map_zero] at hev
      exact one_ne_zero hev
    have hu_inj : Function.Injective ((algebraMap K L).comp (algebraMap U K)) :=
      (algebraMap K L).injective.comp (IsFractionRing.injective U K)
    have hsq_ne : (α - (algebraMap K L (algebraMap U K (MvPolynomial.X 0)) - α)) ^ 2 ≠ 0 := by
      have hsq :
          (α - (algebraMap K L (algebraMap U K (MvPolynomial.X 0)) - α)) ^ 2 =
            ((algebraMap K L).comp (algebraMap U K))
              ((MvPolynomial.X 0 : U) ^ 2 + 4 * MvPolynomial.X 1) := by
        have hmul : α * (algebraMap K L (algebraMap U K (MvPolynomial.X 0)) - α) =
            -(algebraMap K L (algebraMap U K (MvPolynomial.X 1))) := by
          calc
            α * (algebraMap K L (algebraMap U K (MvPolynomial.X 0)) - α)
                = -(α ^ 2 - algebraMap K L (algebraMap U K (MvPolynomial.X 0)) * α) := by ring
            _ = -(algebraMap K L (algebraMap U K (MvPolynomial.X 1))) := by
                rw [sub_eq_zero.mp hα_eq]
        calc
          (α - (algebraMap K L (algebraMap U K (MvPolynomial.X 0)) - α)) ^ 2
              = (algebraMap K L (algebraMap U K (MvPolynomial.X 0))) ^ 2 -
                  4 * (α * (algebraMap K L (algebraMap U K (MvPolynomial.X 0)) - α)) := by ring
          _ = ((algebraMap K L).comp (algebraMap U K))
                ((MvPolynomial.X 0 : U) ^ 2 + 4 * MvPolynomial.X 1) := by
              rw [hmul]
              simp [RingHom.comp_apply, sub_neg_eq_add, map_ofNat]
      rw [hsq]
      exact fun h0 ↦ hdisc_ne (hu_inj (by simpa using h0))
    exact fun h0 ↦ hsq_ne (by rw [h0, zero_pow two_ne_zero])

private noncomputable def evalHoradamHom {A : Type*} [CommRing A] {p : ℕ} [CharP A p]
    (a b : A) : UnivPoly p →+* A :=
  MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) A) ![a, b]

private lemma evalHoradamHom_X0 {A : Type*} [CommRing A] {p : ℕ} [CharP A p] (a b : A) :
    evalHoradamHom (p := p) a b (MvPolynomial.X 0) = a := by
  simp [evalHoradamHom]

private lemma evalHoradamHom_X1 {A : Type*} [CommRing A] {p : ℕ} [CharP A p] (a b : A) :
    evalHoradamHom (p := p) a b (MvPolynomial.X 1) = b := by
  simp [evalHoradamHom]

private lemma universal_lucas_identities_field (p : ℕ) [Fact p.Prime]
    (L : Type) [Field L] [CharP L p] (ι : UnivPoly p →+* L)
    (hι_inj : Function.Injective ι) {α β : L}
    (hadd : α + β = ι (MvPolynomial.X 0))
    (hmul : α * β = -(ι (MvPolynomial.X 1)))
    (hne : α - β ≠ 0) :
    (p ≠ 2 → ∀ k,
      LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k) =
      ((MvPolynomial.X 0 : UnivPoly p) ^ 2 + 4 * MvPolynomial.X 1) ^ ((p ^ k - 1) / 2)) ∧
    (p = 2 → ∀ k,
      LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (2 ^ k) =
      (MvPolynomial.X 0 : UnivPoly p) ^ (2 ^ k - 1)) ∧
    (∀ k,
      LinearRecurrence.lucasV (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k) =
      (MvPolynomial.X 0 : UnivPoly p) ^ (p ^ k)) ∧
    (∀ k m,
      LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k * m) =
      LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k) *
        LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) m ^ (p ^ k)) ∧
    (∀ k m,
      LinearRecurrence.lucasV (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k * m) =
      LinearRecurrence.lucasV (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) m ^ (p ^ k)) := by
  set x₀ : UnivPoly p := MvPolynomial.X 0
  set x₁ : UnivPoly p := MvPolynomial.X 1
  have hp : p.Prime := Fact.out
  have hι0 : ι x₀ = α + β := hadd.symm
  have hι1 : -(ι x₁) = α * β := hmul.symm
  have hU_binet (n : ℕ) : (α - β) * ι (LinearRecurrence.lucasU x₀ (-x₁) n) = α ^ n - β ^ n := by
    rw [map_lucasU, map_neg, hι0, hι1]
    exact LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β n
  have hV_binet (n : ℕ) : ι (LinearRecurrence.lucasV x₀ (-x₁) n) = α ^ n + β ^ n := by
    rw [map_lucasV, map_neg, hι0, hι1]
    exact LinearRecurrence.lucasV_eq_add_pow α β n
  have hsq_disc : (α - β) ^ 2 = ι (x₀ ^ 2 + 4 * x₁) := by
    calc
      (α - β) ^ 2 = (α + β) ^ 2 - 4 * (α * β) := by ring
      _ = (ι x₀) ^ 2 + 4 * (ι x₁) := by rw [← hι0, ← hι1]; ring
      _ = ι (x₀ ^ 2 + 4 * x₁) := by simp [map_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hp2 k
    apply hι_inj
    apply mul_left_cancel₀ hne
    rw [hU_binet (p ^ k), ← sub_pow_char_pow]
    have hpow_odd : Odd (p ^ k) := (hp.odd_of_ne_two hp2).pow
    have hexp : p ^ k = 1 + 2 * ((p ^ k - 1) / 2) := by
      rcases hpow_odd with ⟨r, hr⟩
      omega
    calc
      (α - β) ^ (p ^ k) = (α - β) ^ (1 + 2 * ((p ^ k - 1) / 2)) := by rw [← hexp]
      _ = (α - β) * ((α - β) ^ 2) ^ ((p ^ k - 1) / 2) := by rw [pow_add, pow_one, pow_mul]
      _ = (α - β) * ι ((x₀ ^ 2 + 4 * x₁) ^ ((p ^ k - 1) / 2)) := by rw [hsq_disc, map_pow]
  · intro hp2 k
    subst hp2
    apply hι_inj
    apply mul_left_cancel₀ hne
    have _ : CharP L 2 := ‹CharP L 2›
    have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
    have hsub_eq : α - β = ι x₀ := by
      calc
        α - β = 2 * α - (α + β) := by ring
        _ = 0 * α - ι x₀ := by rw [h2L, ← hι0]
        _ = -ι x₀ := by ring
        _ = ι x₀ := by rw [CharTwo.neg_eq]
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [hU_binet (2 ^ k), ← sub_pow_char_pow, hsub_eq, map_pow]
    conv_lhs => rw [← Nat.sub_add_cancel h2k_pos, pow_succ']
  · intro k
    apply hι_inj
    rw [hV_binet (p ^ k), ← add_pow_char_pow, ← hι0, map_pow]
  · intro k m
    apply hι_inj
    apply mul_left_cancel₀ hne
    rw [hU_binet (p ^ k * m), map_mul, map_pow, ← mul_assoc, hU_binet (p ^ k)]
    calc
      α ^ (p ^ k * m) - β ^ (p ^ k * m)
          = (α ^ m) ^ (p ^ k) - (β ^ m) ^ (p ^ k) := by rw [mul_comm (p ^ k) m, pow_mul, pow_mul]
      _ = (α ^ m - β ^ m) ^ (p ^ k) := (sub_pow_char_pow (α ^ m) (β ^ m) k).symm
      _ = ((α - β) * ι (LinearRecurrence.lucasU x₀ (-x₁) m)) ^ (p ^ k) := by rw [hU_binet m]
      _ = (α - β) ^ (p ^ k) * ι (LinearRecurrence.lucasU x₀ (-x₁) m) ^ (p ^ k) := mul_pow _ _ _
      _ = (α ^ (p ^ k) - β ^ (p ^ k)) * ι (LinearRecurrence.lucasU x₀ (-x₁) m) ^ (p ^ k) := by
          rw [sub_pow_char_pow]
  · intro k m
    apply hι_inj
    rw [hV_binet (p ^ k * m), map_pow, hV_binet m, mul_comm (p ^ k) m, pow_mul, pow_mul,
      add_pow_char_pow]

private lemma universal_lucas_identities_aux (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [Algebra (UnivPoly p) K] [IsFractionRing (UnivPoly p) K] :
    (p ≠ 2 → ∀ k,
      LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k) =
      ((MvPolynomial.X 0 : UnivPoly p) ^ 2 + 4 * MvPolynomial.X 1) ^ ((p ^ k - 1) / 2)) ∧
    (p = 2 → ∀ k,
      LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (2 ^ k) =
      (MvPolynomial.X 0 : UnivPoly p) ^ (2 ^ k - 1)) ∧
    (∀ k,
      LinearRecurrence.lucasV (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k) =
      (MvPolynomial.X 0 : UnivPoly p) ^ (p ^ k)) ∧
    (∀ k m,
      LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k * m) =
      LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k) *
        LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) m ^ (p ^ k)) ∧
    (∀ k m,
      LinearRecurrence.lucasV (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k * m) =
      LinearRecurrence.lucasV (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) m ^ (p ^ k)) := by
  let L := (univSplitPoly p K).SplittingField
  let ι : UnivPoly p →+* L := (algebraMap K L).comp (algebraMap (UnivPoly p) K)
  have hι_inj : Function.Injective ι :=
    (algebraMap K L).injective.comp (IsFractionRing.injective (UnivPoly p) K)
  have _ : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective (UnivPoly p) K) p
  obtain ⟨α, β, hadd, hmul, hne⟩ := exists_splitting_roots_universal p K
  exact universal_lucas_identities_field p L ι hι_inj hadd hmul hne

private lemma universal_lucas_identities (p : ℕ) [Fact p.Prime] :
    (p ≠ 2 → ∀ k,
      LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k) =
      ((MvPolynomial.X 0 : UnivPoly p) ^ 2 + 4 * MvPolynomial.X 1) ^ ((p ^ k - 1) / 2)) ∧
    (p = 2 → ∀ k,
      LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (2 ^ k) =
      (MvPolynomial.X 0 : UnivPoly p) ^ (2 ^ k - 1)) ∧
    (∀ k,
      LinearRecurrence.lucasV (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k) =
      (MvPolynomial.X 0 : UnivPoly p) ^ (p ^ k)) ∧
    (∀ k m,
      LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k * m) =
      LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k) *
        LinearRecurrence.lucasU (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) m ^ (p ^ k)) ∧
    (∀ k m,
      LinearRecurrence.lucasV (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) (p ^ k * m) =
      LinearRecurrence.lucasV (MvPolynomial.X 0 : UnivPoly p) (-MvPolynomial.X 1) m ^ (p ^ k)) :=
  universal_lucas_identities_aux p (FractionRing (UnivPoly p))

end CharPUniversal

section CharP

variable {R : Type*} [CommRing R]

/-- **Prime-power Frobenius factorization for `horadamPolyW` (odd prime `p`).**
Over any commutative ring `R` of prime characteristic `p ≠ 2`,
`horadamPolyW f g (p ^ k) = (f ^ 2 + 4 * g) ^ ((p ^ k - 1) / 2)`. -/
theorem horadamPolyW_prime_pow_of_odd {p : ℕ} [CharP R p] (hp : p.Prime) (hp2 : p ≠ 2)
    (f g : R[X]) (k : ℕ) :
    horadamPolyW f g (p ^ k) = (f ^ 2 + 4 * g) ^ ((p ^ k - 1) / 2) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have h := congr_arg (evalHoradamHom (p := p) f g)
    ((universal_lucas_identities p).1 hp2 k)
  simpa [horadamPolyW_def, map_lucasU, evalHoradamHom_X0, evalHoradamHom_X1, map_ofNat] using h

/-- **Prime-power factorization for `horadamPolyW` in characteristic `2`.**
Over any commutative ring `R` of characteristic `2`,
`horadamPolyW f g (2 ^ k) = f ^ (2 ^ k - 1)`. -/
theorem horadamPolyW_two_pow [CharP R 2] (f g : R[X]) (k : ℕ) :
    horadamPolyW f g (2 ^ k) = f ^ (2 ^ k - 1) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := congr_arg (evalHoradamHom (p := 2) f g)
    ((universal_lucas_identities 2).2.1 rfl k)
  simpa [horadamPolyW_def, map_lucasU, evalHoradamHom_X0, evalHoradamHom_X1] using h

/-- **Prime-power Frobenius identity for `horadamPolyw`.**
Over any commutative ring `R` of prime characteristic `p`,
`horadamPolyw f g (p ^ k) = f ^ (p ^ k)`. -/
theorem horadamPolyw_prime_pow {p : ℕ} [CharP R p] (hp : p.Prime) (f g : R[X]) (k : ℕ) :
    horadamPolyw f g (p ^ k) = f ^ (p ^ k) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have h := congr_arg (evalHoradamHom (p := p) f g)
    ((universal_lucas_identities p).2.2.1 k)
  simpa [horadamPolyw_def, map_lucasV, evalHoradamHom_X0, evalHoradamHom_X1] using h

/-- **Multiplicative Frobenius factorization for `horadamPolyW`.**
Over any commutative ring `R` of prime characteristic `p`,
`horadamPolyW f g (p ^ k * m) = horadamPolyW f g (p ^ k) * horadamPolyW f g m ^ (p ^ k)`. -/
theorem horadamPolyW_prime_pow_mul {p : ℕ} [CharP R p] (hp : p.Prime) (f g : R[X]) (k m : ℕ) :
    horadamPolyW f g (p ^ k * m) = horadamPolyW f g (p ^ k) * horadamPolyW f g m ^ (p ^ k) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have h := congr_arg (evalHoradamHom (p := p) f g)
    ((universal_lucas_identities p).2.2.2.1 k m)
  simpa [horadamPolyW_def, map_lucasU, evalHoradamHom_X0, evalHoradamHom_X1] using h

/-- **Multiplicative Frobenius identity for `horadamPolyw`.**
Over any commutative ring `R` of prime characteristic `p`,
`horadamPolyw f g (p ^ k * m) = horadamPolyw f g m ^ (p ^ k)`. -/
theorem horadamPolyw_prime_pow_mul {p : ℕ} [CharP R p] (hp : p.Prime) (f g : R[X]) (k m : ℕ) :
    horadamPolyw f g (p ^ k * m) = horadamPolyw f g m ^ (p ^ k) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have h := congr_arg (evalHoradamHom (p := p) f g)
    ((universal_lucas_identities p).2.2.2.2 k m)
  simpa [horadamPolyw_def, map_lucasV, evalHoradamHom_X0, evalHoradamHom_X1] using h

end CharP

/-! ### Flórez–Higuita–Ramírez congruences modulo `f ^ 2 + 4 * g` -/

section FlorezMod

variable {R : Type*} [CommRing R]

private lemma dvd_horadamPolyW_sub_pair (f g : R[X]) (k : ℕ) :
    (f ^ 2 + 4 * g ∣
      horadamPolyW f g (2 * k) - (-1) ^ (k + 1) * (k : R[X]) * f * g ^ (k - 1)) ∧
    (f ^ 2 + 4 * g ∣
      horadamPolyW f g (2 * k + 1) - ((2 * k + 1 : ℕ) : R[X]) * (-g) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih_even, ih_odd⟩ := ih
    have heven_step : f ^ 2 + 4 * g ∣
        horadamPolyW f g (2 * (k + 1)) -
          (-1) ^ (k + 1 + 1) * ((k + 1 : ℕ) : R[X]) * f * g ^ (k + 1 - 1) := by
      rw [show 2 * (k + 1) = 2 * k + 2 from rfl, horadamPolyW_add_two]
      cases k with
      | zero => simp
      | succ j =>
        rcases ih_odd with ⟨q1, hq1⟩
        rcases ih_even with ⟨q0, hq0⟩
        rw [Nat.add_sub_cancel] at hq0
        have hW1 : horadamPolyW f g (2 * (j + 1) + 1) =
            ((2 * (j + 1) + 1 : ℕ) : R[X]) * (-g) ^ (j + 1) + (f ^ 2 + 4 * g) * q1 := by
          linear_combination hq1
        have hW0 : horadamPolyW f g (2 * (j + 1)) =
            (-1) ^ (j + 1 + 1) * ((j + 1 : ℕ) : R[X]) * f * g ^ j + (f ^ 2 + 4 * g) * q0 := by
          linear_combination hq0
        refine ⟨f * q1 + g * q0, ?_⟩
        rw [hW1, hW0, Nat.add_sub_cancel]
        push_cast
        have hpow : (-g) ^ (j + 1) = (-1 : R[X]) ^ (j + 1) * g ^ (j + 1) := by
          rw [← neg_one_mul g, mul_pow]
        have hsign1 : (-1 : R[X]) ^ (j + 1 + 1) = -((-1 : R[X]) ^ (j + 1)) := by ring
        have hsign2 : (-1 : R[X]) ^ (j + 1 + 1 + 1) = (-1 : R[X]) ^ (j + 1) := by ring
        rw [hpow, hsign1, hsign2]
        have hg : g * g ^ j = g ^ (j + 1) := by rw [← pow_succ']
        linear_combination -((-1 : R[X]) ^ (j + 1) * ((j : R[X]) + 1) * f * hg)
    refine ⟨heven_step, ?_⟩
    rcases heven_step with ⟨q2, hq2⟩
    rcases ih_odd with ⟨q1, hq1⟩
    rw [Nat.add_sub_cancel] at hq2
    have hW2 : horadamPolyW f g (2 * (k + 1)) =
        (-1) ^ (k + 1 + 1) * ((k + 1 : ℕ) : R[X]) * f * g ^ k + (f ^ 2 + 4 * g) * q2 := by
      linear_combination hq2
    have hW1 : horadamPolyW f g (2 * k + 1) =
        ((2 * k + 1 : ℕ) : R[X]) * (-g) ^ k + (f ^ 2 + 4 * g) * q1 := by
      linear_combination hq1
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from rfl, horadamPolyW_add_two,
      show 2 * k + 1 + 1 = 2 * (k + 1) from rfl, hW2, hW1]
    refine ⟨f * q2 + g * q1 + (-1) ^ k * ((k + 1 : ℕ) : R[X]) * g ^ k, ?_⟩
    push_cast
    have hpow : (-g) ^ k = (-1 : R[X]) ^ k * g ^ k := by rw [← neg_one_mul g, mul_pow]
    have hpow1 : (-g) ^ (k + 1) = -((-1 : R[X]) ^ k * g ^ (k + 1)) := by
      rw [pow_succ', hpow]; ring
    have hsign : (-1 : R[X]) ^ (k + 1 + 1) = (-1 : R[X]) ^ k := by ring
    rw [hpow, hpow1, hsign]
    ring

/-- **Flórez–Higuita–Ramírez congruence for odd indices.** Over any commutative ring `R`,
`f ^ 2 + 4 * g ∣ horadamPolyW f g n - (n : R[X]) * (-g) ^ ((n - 1) / 2)` for every odd `n`. -/
theorem dvd_horadamPolyW_sub_of_odd (f g : R[X]) {n : ℕ} (hn : Odd n) :
    f ^ 2 + 4 * g ∣ horadamPolyW f g n - (n : R[X]) * (-g) ^ ((n - 1) / 2) := by
  rcases hn with ⟨k, rfl⟩
  have h := (dvd_horadamPolyW_sub_pair f g k).2
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  simpa only [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h

/-- **Division-free Flórez–Higuita–Ramírez congruence for even indices.** Over any commutative
ring `R`, `f ^ 2 + 4 * g` divides
`horadamPolyW f g n - (-1) ^ (n / 2 + 1) * ((n / 2 : ℕ) : R[X]) * f * g ^ ((n - 2) / 2)`
for every even `n`. -/
theorem dvd_horadamPolyW_sub_of_even (f g : R[X]) {n : ℕ} (hn : Even n) :
    f ^ 2 + 4 * g ∣
      horadamPolyW f g n -
        (-1) ^ (n / 2 + 1) * ((n / 2 : ℕ) : R[X]) * f * g ^ ((n - 2) / 2) := by
  rcases even_iff_exists_two_mul.mp hn with ⟨k, rfl⟩
  have h := (dvd_horadamPolyW_sub_pair f g k).1
  have hk1 : 2 * k / 2 = k := by omega
  have hk2 : (2 * k - 2) / 2 = k - 1 := by omega
  simpa only [hk1, hk2] using h

/-- **Flórez–Higuita–Ramírez congruence for even indices (doubled form).** Over any commutative
ring `R`, `f ^ 2 + 4 * g` divides
`2 * horadamPolyW f g n - (-1) ^ (n / 2 + 1) * (n : R[X]) * f * g ^ ((n - 2) / 2)`
for every even `n`. -/
theorem dvd_two_mul_horadamPolyW_sub_of_even (f g : R[X]) {n : ℕ} (hn : Even n) :
    f ^ 2 + 4 * g ∣
      2 * horadamPolyW f g n -
        (-1) ^ (n / 2 + 1) * (n : R[X]) * f * g ^ ((n - 2) / 2) := by
  have h := (dvd_horadamPolyW_sub_of_even f g hn).mul_left 2
  rcases even_iff_exists_two_mul.mp hn with ⟨k, rfl⟩
  have hk1 : 2 * k / 2 = k := by omega
  rw [hk1] at h ⊢
  convert h using 1
  push_cast
  ring

/-- **Flórez–Higuita–Ramírez congruence for even indices when `2` is invertible.**
When `Invertible (2 : R)`, for every even `n`, `f ^ 2 + 4 * g` divides
`horadamPolyW f g n - (-1) ^ (n / 2 + 1) * C (⅟2 * (n : R)) * f * g ^ ((n - 2) / 2)`. -/
theorem dvd_horadamPolyW_sub_of_even_of_invertible [Invertible (2 : R)] (f g : R[X]) {n : ℕ}
    (hn : Even n) :
    f ^ 2 + 4 * g ∣
      horadamPolyW f g n -
        (-1) ^ (n / 2 + 1) * C (⅟2 * (n : R)) * f * g ^ ((n - 2) / 2) := by
  have h := dvd_horadamPolyW_sub_of_even f g hn
  rcases even_iff_exists_two_mul.mp hn with ⟨k, rfl⟩
  have hhalf : (⅟(2 : R)) * ((2 * k : ℕ) : R) = (k : R) := by
    push_cast
    rw [← mul_assoc, invOf_mul_self, one_mul]
  have hk1 : 2 * k / 2 = k := by omega
  simpa only [hk1, hhalf, map_natCast] using h

/-- **Flórez–Higuita–Ramírez congruence for even indices over a field of characteristic `≠ 2`.** -/
theorem dvd_horadamPolyW_sub_of_even_field {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (f g : K[X]) {n : ℕ} (hn : Even n) :
    f ^ 2 + 4 * g ∣
      horadamPolyW f g n -
        (-1) ^ (n / 2 + 1) * C ((n : K) / 2) * f * g ^ ((n - 2) / 2) := by
  have _ : Invertible (2 : K) := invertibleOfNonzero h2
  have h := dvd_horadamPolyW_sub_of_even_of_invertible f g hn
  simpa only [div_eq_inv_mul, invOf_eq_inv] using h

end FlorezMod

/-! ### Polynomial expansion, parity coprimality, and characteristic-`2` squaring -/

section Expansion

variable {R : Type*} [CommRing R]

private lemma sum_Ico_one_succ (n : ℕ) (φ : ℕ → R[X]) :
    ∑ k ∈ Finset.Ico 1 (n + 1), φ k = ∑ k ∈ Finset.range n, φ (k + 1) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm]

/-- **Explicit binomial expansion of `horadamPolyW f g (m + 1)`.** Over any commutative ring `R`,
`horadamPolyW f g (m + 1)` equals
`∑ k ∈ Finset.range (m / 2 + 1), ((m - k).choose k : R[X]) * f ^ (m - 2 * k) * g ^ k`. -/
theorem horadamPolyW_succ_eq_sum (f g : R[X]) (m : ℕ) :
    horadamPolyW f g (m + 1) =
      ∑ k ∈ Finset.range (m / 2 + 1),
        (((m - k).choose k : ℕ) : R[X]) * f ^ (m - 2 * k) * g ^ k := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [show m + 2 + 1 = (m + 1) + 2 from rfl, horadamPolyW_add_two, ih1, ih0,
      Finset.mul_sum, Finset.mul_sum]
    have hfirst :
        ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
          f * ((((m + 1 - k).choose k : ℕ) : R[X]) * f ^ (m + 1 - 2 * k) * g ^ k) =
          ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
            (((m + 1 - k).choose k : ℕ) : R[X]) * f ^ (m + 2 - 2 * k) * g ^ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have h2k : 2 * k ≤ m + 1 := by omega
      rw [show m + 2 - 2 * k = (m + 1 - 2 * k) + 1 by omega, pow_succ]
      ring
    have hsecond :
        ∑ k ∈ Finset.range (m / 2 + 1),
          g * ((((m - k).choose k : ℕ) : R[X]) * f ^ (m - 2 * k) * g ^ k) =
          ∑ k ∈ Finset.Ico 1 (m / 2 + 2),
            (((m + 1 - k).choose (k - 1) : ℕ) : R[X]) * f ^ (m + 2 - 2 * k) * g ^ k := by
      rw [sum_Ico_one_succ (m / 2 + 1)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_cancel, show m + 1 - (k + 1) = m - k by omega,
        show m + 2 - 2 * (k + 1) = m - 2 * k by omega, pow_succ]
      ring
    rw [hfirst, hsecond]
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨r, rfl⟩ := hm
      have h1 : (r + r + 1) / 2 + 1 = r + 1 := by omega
      have h2 : (r + r) / 2 + 2 = r + 2 := by omega
      have h3 : (r + r + 2) / 2 + 1 = r + 2 := by omega
      rw [h1, h2, h3, Finset.sum_range_succ' _ r, Finset.sum_Ico_succ_top (by omega),
        sum_Ico_one_succ r, Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
        Nat.add_sub_cancel]
      have htop :
          (((r + r + 1 - (r + 1)).choose r : ℕ) : R[X]) * f ^ (r + r + 2 - 2 * (r + 1)) *
            g ^ (r + 1) =
          (((r + r + 2 - (r + 1)).choose (r + 1) : ℕ) : R[X]) * f ^ (r + r + 2 - 2 * (r + 1)) *
            g ^ (r + 1) := by
        rw [show r + r + 1 - (r + 1) = r by omega, show r + r + 2 - (r + 1) = r + 1 by omega,
          Nat.choose_self, Nat.choose_self]
      have hmid :
          ∑ x ∈ Finset.range r,
              (((r + r + 1 - (x + 1)).choose (x + 1) : ℕ) : R[X]) *
                f ^ (r + r + 2 - 2 * (x + 1)) * g ^ (x + 1) +
            ∑ x ∈ Finset.range r,
              (((r + r + 1 - (x + 1)).choose x : ℕ) : R[X]) *
                f ^ (r + r + 2 - 2 * (x + 1)) * g ^ (x + 1) =
          ∑ x ∈ Finset.range r,
            (((r + r + 2 - (x + 1)).choose (x + 1) : ℕ) : R[X]) *
              f ^ (r + r + 2 - 2 * (x + 1)) * g ^ (x + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        rw [show r + r + 2 - (x + 1) = (r + r + 1 - (x + 1)) + 1 by omega,
          Nat.choose_succ_succ, add_comm ((r + r + 1 - (x + 1)).choose x)]
        push_cast
        ring
      rw [← htop, ← hmid]
      ring
    · obtain ⟨r, rfl⟩ := hm
      have h1 : (2 * r + 1 + 1) / 2 + 1 = r + 2 := by omega
      have h2 : (2 * r + 1) / 2 + 2 = r + 2 := by omega
      have h3 : (2 * r + 1 + 2) / 2 + 1 = r + 2 := by omega
      rw [h1, h2, h3, Finset.sum_range_succ' _ (r + 1), sum_Ico_one_succ (r + 1),
        Finset.sum_range_succ' _ (r + 1)]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
        Nat.add_sub_cancel]
      have hmid :
          ∑ x ∈ Finset.range (r + 1),
              (((2 * r + 1 + 1 - (x + 1)).choose (x + 1) : ℕ) : R[X]) *
                f ^ (2 * r + 1 + 2 - 2 * (x + 1)) * g ^ (x + 1) +
            ∑ x ∈ Finset.range (r + 1),
              (((2 * r + 1 + 1 - (x + 1)).choose x : ℕ) : R[X]) *
                f ^ (2 * r + 1 + 2 - 2 * (x + 1)) * g ^ (x + 1) =
          ∑ x ∈ Finset.range (r + 1),
            (((2 * r + 1 + 2 - (x + 1)).choose (x + 1) : ℕ) : R[X]) *
              f ^ (2 * r + 1 + 2 - 2 * (x + 1)) * g ^ (x + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        rw [show 2 * r + 1 + 2 - (x + 1) = (2 * r + 1 + 1 - (x + 1)) + 1 by omega,
          Nat.choose_succ_succ, add_comm ((2 * r + 1 + 1 - (x + 1)).choose x)]
        push_cast
        ring
      rw [← hmid]
      ring

/-- **Polynomial expansion of `horadamPolyW f g n` for `1 ≤ n`.**
There exists an integer coefficient sequence `c : ℕ → ℤ` with `c ((n - 1) / 2) = 1` for odd `n`
such that
`horadamPolyW f g n = ∑ k ∈ Finset.range ((n + 1) / 2), (c k : R[X]) * f ^ (n - 1 - 2 * k) * g ^ k`.
-/
theorem exists_coeff_horadamPolyW_eq_sum (f g : R[X]) {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℕ → ℤ, (Odd n → c ((n - 1) / 2) = 1) ∧
      horadamPolyW f g n =
        ∑ k ∈ Finset.range ((n + 1) / 2), (c k : R[X]) * f ^ (n - 1 - 2 * k) * g ^ k := by
  refine ⟨fun k ↦ ((n - 1 - k).choose k : ℤ), ?_, ?_⟩
  · rintro ⟨r, rfl⟩
    dsimp only
    have h1 : (2 * r + 1 - 1) / 2 = r := by omega
    have h2 : 2 * r + 1 - 1 - r = r := by omega
    rw [h1, h2, Nat.choose_self]
    norm_num
  · cases n with
    | zero => omega
    | succ m =>
      have hlen : (m + 1 + 1) / 2 = m / 2 + 1 := by omega
      simp only [hlen, Nat.add_sub_cancel, Int.cast_natCast]
      exact horadamPolyW_succ_eq_sum f g m

/-- For every even `n : ℕ`, `f` divides `horadamPolyW f g n`. -/
theorem dvd_horadamPolyW_of_even (f g : R[X]) {n : ℕ} (hn : Even n) :
    f ∣ horadamPolyW f g n := by
  rcases even_iff_exists_two_mul.mp hn with ⟨k, rfl⟩
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 from rfl, horadamPolyW_add_two]
    exact dvd_add (dvd_mul_right f _) (ih.mul_left g)

/-- Over any commutative ring `R`, if `IsCoprime g f` and `n` is odd, then
`IsCoprime (horadamPolyW f g n) f`. -/
theorem isCoprime_horadamPolyW_of_odd_of_isCoprime {f g : R[X]} (hg : IsCoprime g f) {n : ℕ}
    (hn : Odd n) : IsCoprime (horadamPolyW f g n) f := by
  rcases hn with ⟨k, rfl⟩
  induction k with
  | zero =>
    rw [mul_zero, zero_add, horadamPolyW_one]
    exact isCoprime_one_left
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from rfl, horadamPolyW_add_two]
    have hmul : IsCoprime (g * horadamPolyW f g (2 * k + 1)) f := hg.mul_left ih
    rcases hmul with ⟨a, b, hab⟩
    refine ⟨a, b - a * horadamPolyW f g (2 * k + 2), ?_⟩
    linear_combination hab

/-- Over a field `K`, if `b ≠ 0` and `n` is odd, then `IsCoprime (horadamPolyW f (C b) n) f`. -/
theorem isCoprime_horadamPolyW_of_odd {K : Type*} [Field K] (f : K[X]) {b : K} (hb : b ≠ 0)
    {n : ℕ} (hn : Odd n) : IsCoprime (horadamPolyW f (C b) n) f := by
  refine isCoprime_horadamPolyW_of_odd_of_isCoprime ⟨C b⁻¹, 0, ?_⟩ hn
  rw [← C_mul, inv_mul_cancel₀ hb, map_one, zero_mul, add_zero]

/-- **Odd-index squaring decomposition over any commutative ring.**
`horadamPolyW f g (2 * n + 1) = horadamPolyW f g (n + 1) ^ 2 + g * horadamPolyW f g n ^ 2`. -/
theorem horadamPolyW_two_mul_add_one (f g : R[X]) (n : ℕ) :
    horadamPolyW f g (2 * n + 1) = horadamPolyW f g (n + 1) ^ 2 + g * horadamPolyW f g n ^ 2 := by
  rw [horadamPolyW_def, horadamPolyW_def, horadamPolyW_def, two_mul,
    LinearRecurrence.lucasU_add_one]
  ring

/-- **Even-index squaring identity in characteristic `2`.** Over any commutative ring `R` of
characteristic `2`, `horadamPolyW f g (2 * n) = f * horadamPolyW f g n ^ 2`. -/
theorem horadamPolyW_two_mul_charTwo [CharP R 2] (f g : R[X]) (n : ℕ) :
    horadamPolyW f g (2 * n) = f * horadamPolyW f g n ^ 2 := by
  have h := horadamPolyW_prime_pow_mul Nat.prime_two f g 1 n
  have h2 : horadamPolyW f g 2 = f := horadamPolyW_two f g
  simpa only [pow_one, h2] using h

/-- **Odd-index squaring identity in characteristic `2` for integer constants `g : ℤ`.**
Over any commutative ring `R` of characteristic `2`,
`horadamPolyW f (C (g : R)) (2 * n + 1) =`
`(horadamPolyW f (C (g : R)) (n + 1) + C (g : R) * horadamPolyW f (C (g : R)) n) ^ 2`. -/
theorem horadamPolyW_two_mul_add_one_charTwo [CharP R 2] (f : R[X]) (g : ℤ) (n : ℕ) :
    horadamPolyW f (C (g : R)) (2 * n + 1) =
      (horadamPolyW f (C (g : R)) (n + 1) +
        C (g : R) * horadamPolyW f (C (g : R)) n) ^ 2 := by
  have hg2 : (g : R) ^ 2 = (g : R) := by
    have hsq : ∀ x : ZMod 2, x ^ 2 = x := by decide
    have hcast := congr_arg (ZMod.castHom (dvd_refl 2) R) (hsq (g : ZMod 2))
    simpa only [map_pow, map_intCast] using hcast
  have hCg2 : C (g : R) ^ 2 = C (g : R) := by rw [← map_pow, hg2]
  have _ : CharP R[X] 2 := inferInstance
  rw [horadamPolyW_two_mul_add_one, add_pow_char (R := R[X]) (p := 2), mul_pow, hCg2]

end Expansion

/-! ### Degree and leading-coefficient formulas over integral domains -/

section DegreeHelpers

variable {R : Type*} [CommRing R]

private lemma degree_C_mul_X_add_C_eq_one {a : R} (ha : a ≠ 0) (c : R) :
    (C a * X + C c).degree = 1 := by
  have h1 : (C a * X).degree = 1 := degree_C_mul_X ha
  have hlt : (C c).degree < (C a * X).degree := by
    rw [h1]
    exact degree_C_le.trans_lt (by norm_num)
  rw [degree_add_eq_left_of_degree_lt hlt, h1]

private lemma natDegree_C_mul_X_add_C_eq_one {a : R} (ha : a ≠ 0) (c : R) :
    (C a * X + C c).natDegree = 1 :=
  natDegree_eq_of_degree_eq_some (degree_C_mul_X_add_C_eq_one ha c)

private lemma leadingCoeff_C_mul_X_add_C_eq {a : R} (ha : a ≠ 0) (c : R) :
    (C a * X + C c).leadingCoeff = a := by
  have h1 : (C a * X).degree = 1 := degree_C_mul_X ha
  have hlt : (C c).degree < (C a * X).degree := by
    rw [h1]
    exact degree_C_le.trans_lt (by norm_num)
  rw [leadingCoeff_add_of_degree_lt' hlt, leadingCoeff_C_mul_X]

private lemma horadamPolyW_one_linear_eq_sum (a : R) (m : ℕ) :
    horadamPolyW (1 : R[X]) (C a * X) (m + 1) =
      ∑ k ∈ Finset.range (m / 2 + 1), C (((m - k).choose k : R) * a ^ k) * X ^ k := by
  rw [horadamPolyW_succ_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast, ← mul_assoc, ← C_mul]

private lemma natDegree_horadamPolyW_one_linear_le (a : R) (m : ℕ) :
    (horadamPolyW (1 : R[X]) (C a * X) (m + 1)).natDegree ≤ m / 2 := by
  rw [horadamPolyW_one_linear_eq_sum]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le k).trans (by omega))

private lemma coeff_horadamPolyW_one_linear_top {a : R} {n : ℕ} (hn : 1 ≤ n) :
    (horadamPolyW (1 : R[X]) (C a * X) n).coeff ((n + 1) / 2 - 1) =
      if Odd n then a ^ (n / 2) else ((n / 2 : ℕ) : R) * a ^ (n / 2 - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [horadamPolyW_one_linear_eq_sum, finsetSum_coeff]
    have htop : (m + 1 + 1) / 2 - 1 = m / 2 := by omega
    rw [htop, Finset.sum_eq_single (m / 2)]
    · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one]
      rcases Nat.even_or_odd (m + 1) with hm | hm
      · have hnot : ¬Odd (m + 1) := Nat.not_odd_iff_even.mpr hm
        simp only [hnot, ↓reduceIte]
        rcases even_iff_exists_two_mul.mp hm with ⟨r, hr⟩
        have hm1 : m / 2 = r - 1 := by omega
        have hm2 : (m + 1) / 2 = r := by omega
        have hm3 : m - (r - 1) = r := by omega
        rw [hm1, hm2, hm3, show r = (r - 1) + 1 by omega, Nat.add_sub_cancel,
          Nat.choose_succ_self_right]
      · simp only [hm, ↓reduceIte]
        rcases hm with ⟨r, hr⟩
        have hm1 : m / 2 = r := by omega
        have hm2 : (m + 1) / 2 = r := by omega
        have hm3 : m - r = r := by omega
        rw [hm1, hm2, hm3, Nat.choose_self, Nat.cast_one, one_mul]
    · intro k hk hne
      have _ := hk
      simp only [coeff_C_mul, coeff_X_pow, hne.symm, ↓reduceIte, mul_zero]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega

end DegreeHelpers

section Degree

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma linear_step_degree_and_leadingCoeff {f p q : R[X]} {a : R} {d : ℕ}
    (hf_deg : f.natDegree = 1) (hf_lc : f.leadingCoeff = a)
    (hp_deg : p.natDegree = d) (hp_lc : p.leadingCoeff = a ^ d)
    (hq_deg : q.natDegree ≤ d - 1) (ha : a ≠ 0) (b : R) :
    (f * p + C b * q).natDegree = d + 1 ∧ (f * p + C b * q).leadingCoeff = a ^ (d + 1) := by
  have hlc_mul : f.leadingCoeff * p.leadingCoeff ≠ 0 := by
    rw [hf_lc, hp_lc, ← pow_succ']
    exact pow_ne_zero (d + 1) ha
  have hfp_natDeg : (f * p).natDegree = d + 1 := by
    rw [natDegree_mul' hlc_mul, hf_deg, hp_deg, add_comm]
  have hfp_lc : (f * p).leadingCoeff = a ^ (d + 1) := by
    rw [leadingCoeff_mul' hlc_mul, hf_lc, hp_lc, ← pow_succ']
  have hfp_ne : f * p ≠ 0 := by
    intro h0
    rw [h0, leadingCoeff_zero] at hfp_lc
    exact pow_ne_zero (d + 1) ha hfp_lc.symm
  have hfp_deg : (f * p).degree = (d + 1 : ℕ) := by
    rw [degree_eq_natDegree hfp_ne, hfp_natDeg]
  have hq_deg' : (C b * q).degree < (f * p).degree := by
    have hmul : (C b * q).degree ≤ (C b).degree + q.degree := degree_mul_le _ _
    have hq_le : q.degree ≤ ((d - 1 : ℕ) : WithBot ℕ) :=
      degree_le_natDegree.trans (Nat.cast_le.mpr hq_deg)
    have hsum : (C b).degree + q.degree ≤ 0 + ((d - 1 : ℕ) : WithBot ℕ) :=
      add_le_add degree_C_le hq_le
    rw [zero_add] at hsum
    have hlt : ((d - 1 : ℕ) : WithBot ℕ) < ((d + 1 : ℕ) : WithBot ℕ) :=
      Nat.cast_lt.mpr (by omega)
    exact (hmul.trans hsum).trans_lt (hfp_deg ▸ hlt)
  refine ⟨?_, ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt hq_deg', hfp_natDeg]
  · rw [leadingCoeff_add_of_degree_lt' hq_deg', hfp_lc]

private lemma natDegree_and_leadingCoeff_horadamPolyW_linear {a : R} (ha : a ≠ 0) (c b : R)
    (m : ℕ) :
    (horadamPolyW (C a * X + C c) (C b) (m + 1)).natDegree = m ∧
      (horadamPolyW (C a * X + C c) (C b) (m + 1)).leadingCoeff = a ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, horadamPolyW_two, pow_one]
    exact ⟨natDegree_C_mul_X_add_C_eq_one ha c, leadingCoeff_C_mul_X_add_C_eq ha c⟩
  | more m ih0 ih1 =>
    rw [show m + 2 + 1 = (m + 1) + 2 from rfl, horadamPolyW_add_two]
    exact linear_step_degree_and_leadingCoeff
      (natDegree_C_mul_X_add_C_eq_one ha c) (leadingCoeff_C_mul_X_add_C_eq ha c)
      ih1.1 ih1.2 (by rw [ih0.1]; omega) ha b

/-- Degree of `horadamPolyW (C a * X + C c) (C b) n` over an integral domain for `a ≠ 0` and
`1 ≤ n`. -/
theorem natDegree_horadamPolyW_linear {a : R} (ha : a ≠ 0) (c b : R) {n : ℕ} (hn : 1 ≤ n) :
    (horadamPolyW (C a * X + C c) (C b) n).natDegree = n - 1 := by
  cases n with
  | zero => omega
  | succ m => exact (natDegree_and_leadingCoeff_horadamPolyW_linear ha c b m).1

/-- Leading coefficient of `horadamPolyW (C a * X + C c) (C b) n` over an integral domain for
`a ≠ 0` and `1 ≤ n`. -/
theorem leadingCoeff_horadamPolyW_linear {a : R} (ha : a ≠ 0) (c b : R) {n : ℕ} (hn : 1 ≤ n) :
    (horadamPolyW (C a * X + C c) (C b) n).leadingCoeff = a ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m => exact (natDegree_and_leadingCoeff_horadamPolyW_linear ha c b m).2

private lemma natDegree_and_leadingCoeff_horadamPolyw_linear {a : R} (ha : a ≠ 0) (c b : R)
    (m : ℕ) :
    (horadamPolyw (C a * X + C c) (C b) (m + 1)).natDegree = m + 1 ∧
      (horadamPolyw (C a * X + C c) (C b) (m + 1)).leadingCoeff = a ^ (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp only [zero_add, horadamPolyw_one, pow_one]
    exact ⟨natDegree_C_mul_X_add_C_eq_one ha c, leadingCoeff_C_mul_X_add_C_eq ha c⟩
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, horadamPolyw_two]
    set f := C a * X + C c
    have hf_deg : f.natDegree = 1 := natDegree_C_mul_X_add_C_eq_one ha c
    have hf_lc : f.leadingCoeff = a := leadingCoeff_C_mul_X_add_C_eq ha c
    have ha2 : f.leadingCoeff ^ 2 ≠ 0 := by
      rw [hf_lc]
      exact pow_ne_zero 2 ha
    have hf2_natDeg : (f ^ 2).natDegree = 2 := by
      rw [natDegree_pow' ha2, hf_deg]
    have hf2_lc : (f ^ 2).leadingCoeff = a ^ 2 := by
      rw [leadingCoeff_pow' ha2, hf_lc]
    have hf2_ne : f ^ 2 ≠ 0 := by
      intro h0
      rw [h0, leadingCoeff_zero] at hf2_lc
      exact pow_ne_zero 2 ha hf2_lc.symm
    have hlt : (2 * C b).degree < (f ^ 2).degree := by
      rw [← map_ofNat C 2, ← C_mul, degree_eq_natDegree hf2_ne, hf2_natDeg]
      exact degree_C_le.trans_lt (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [natDegree_add_eq_left_of_degree_lt hlt, hf2_natDeg]
    · rw [leadingCoeff_add_of_degree_lt' hlt, hf2_lc]
  | more m ih0 ih1 =>
    rw [show m + 2 + 1 = (m + 1) + 2 from rfl, horadamPolyw_add_two]
    exact linear_step_degree_and_leadingCoeff
      (natDegree_C_mul_X_add_C_eq_one ha c) (leadingCoeff_C_mul_X_add_C_eq ha c)
      ih1.1 ih1.2 (by rw [ih0.1]; omega) ha b

/-- Degree of `horadamPolyw (C a * X + C c) (C b) n` over an integral domain for `a ≠ 0` and
`1 ≤ n`. -/
theorem natDegree_horadamPolyw_linear {a : R} (ha : a ≠ 0) (c b : R) {n : ℕ} (hn : 1 ≤ n) :
    (horadamPolyw (C a * X + C c) (C b) n).natDegree = n := by
  cases n with
  | zero => omega
  | succ m => exact (natDegree_and_leadingCoeff_horadamPolyw_linear ha c b m).1

/-- Leading coefficient of `horadamPolyw (C a * X + C c) (C b) n` over an integral domain for
`a ≠ 0` and `1 ≤ n`. -/
theorem leadingCoeff_horadamPolyw_linear {a : R} (ha : a ≠ 0) (c b : R) {n : ℕ} (hn : 1 ≤ n) :
    (horadamPolyw (C a * X + C c) (C b) n).leadingCoeff = a ^ n := by
  cases n with
  | zero => omega
  | succ m => exact (natDegree_and_leadingCoeff_horadamPolyw_linear ha c b m).2

/-- Degree of the Jacobsthal-type Horadam polynomial `horadamPolyW 1 (C a * X) n` over an
integral domain, assuming `a ≠ 0`, `1 ≤ n`, and `((n / 2 : ℕ) : R) ≠ 0` when `n` is even. -/
theorem natDegree_horadamPolyW_one_linear {a : R} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (heven : Even n → ((n / 2 : ℕ) : R) ≠ 0) :
    (horadamPolyW (1 : R[X]) (C a * X) n).natDegree = (n + 1) / 2 - 1 := by
  cases n with
  | zero => omega
  | succ m =>
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [show (m + 1 + 1) / 2 - 1 = m / 2 by omega]
      exact natDegree_horadamPolyW_one_linear_le a m
    · rw [coeff_horadamPolyW_one_linear_top hn]
      split_ifs with hodd
      · exact pow_ne_zero _ ha
      · exact mul_ne_zero (heven (Nat.not_odd_iff_even.mp hodd)) (pow_ne_zero _ ha)

/-- Leading coefficient of the Jacobsthal-type Horadam polynomial `horadamPolyW 1 (C a * X) n`
over an integral domain, assuming `a ≠ 0`, `1 ≤ n`, and `((n / 2 : ℕ) : R) ≠ 0` when `n` is even. -/
theorem leadingCoeff_horadamPolyW_one_linear {a : R} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (heven : Even n → ((n / 2 : ℕ) : R) ≠ 0) :
    (horadamPolyW (1 : R[X]) (C a * X) n).leadingCoeff =
      if Odd n then a ^ (n / 2) else ((n / 2 : ℕ) : R) * a ^ (n / 2 - 1) := by
  rw [leadingCoeff, natDegree_horadamPolyW_one_linear ha hn heven,
    coeff_horadamPolyW_one_linear_top hn]

end Degree

/-! ### Concrete positive and sharpness witnesses on `ℤ[X]` and `(ZMod p)[X]` -/

/-- Positive witness on `ℤ[X]`: specialization at `(X, 1)` matches `fibonacciPoly ℤ 4`, and at
`(2 * X, -1)` matches `Chebyshev.U ℤ 2`. -/
example :
    horadamPolyW (X : ℤ[X]) 1 4 = X ^ 3 + 2 * X ∧
      horadamPolyW (2 * X : ℤ[X]) (-1) 3 = 4 * X ^ 2 - 1 := by
  constructor
  · rw [horadamPolyW_X_one_eq_fibonacciPoly, fibonacciPoly_four]
  · rw [horadamPolyW_two_X_neg_one_eq_chebyshevU 2]
    norm_cast
    exact Chebyshev.U_two ℤ

/-- Positive Flórez–Higuita–Ramírez witness on `ℤ[X]` and `ℚ[X]` for odd `n = 5` and even
`n = 4`. -/
example :
    ((X : ℤ[X]) ^ 2 + 4 * 1 ∣
      horadamPolyW (X : ℤ[X]) 1 5 - (5 : ℤ[X]) * (-1 : ℤ[X]) ^ ((5 - 1) / 2)) ∧
    ((X : ℚ[X]) ^ 2 + 4 * 1 ∣
      horadamPolyW (X : ℚ[X]) 1 4 -
        (-1) ^ (4 / 2 + 1) * C ((4 : ℚ) / 2) * X * 1 ^ ((4 - 2) / 2)) :=
  ⟨dvd_horadamPolyW_sub_of_odd (X : ℤ[X]) 1 (by decide),
    dvd_horadamPolyW_sub_of_even_field (by norm_num : (2 : ℚ) ≠ 0) (X : ℚ[X]) 1 (by decide)⟩

/-- Positive degree and leading-coefficient witnesses on `ℤ[X]` for linear and Jacobsthal-type
Horadam polynomials. -/
example :
    (horadamPolyW (2 * X + 1 : ℤ[X]) 3 4).natDegree = 3 ∧
      (horadamPolyW (2 * X + 1 : ℤ[X]) 3 4).leadingCoeff = 8 ∧
      (horadamPolyw (2 * X + 1 : ℤ[X]) 3 4).natDegree = 4 ∧
      (horadamPolyw (2 * X + 1 : ℤ[X]) 3 4).leadingCoeff = 16 ∧
      (horadamPolyW (1 : ℤ[X]) (2 * X) 5).natDegree = 2 ∧
      (horadamPolyW (1 : ℤ[X]) (2 * X) 5).leadingCoeff = 4 := by
  have hWdeg := natDegree_horadamPolyW_linear (R := ℤ) (a := 2) (by norm_num) 1 3 (n := 4)
    (by norm_num)
  have hWlc := leadingCoeff_horadamPolyW_linear (R := ℤ) (a := 2) (by norm_num) 1 3 (n := 4)
    (by norm_num)
  have hwdeg := natDegree_horadamPolyw_linear (R := ℤ) (a := 2) (by norm_num) 1 3 (n := 4)
    (by norm_num)
  have hwlc := leadingCoeff_horadamPolyw_linear (R := ℤ) (a := 2) (by norm_num) 1 3 (n := 4)
    (by norm_num)
  have hJdeg := natDegree_horadamPolyW_one_linear (R := ℤ) (a := 2) (by norm_num) (n := 5)
    (by norm_num) (by intro he; cases he with | intro k hk => omega)
  have hJlc := leadingCoeff_horadamPolyW_one_linear (R := ℤ) (a := 2) (by norm_num) (n := 5)
    (by norm_num) (by intro he; cases he with | intro k hk => omega)
  have hf : (C (2 : ℤ) * X + C 1 : ℤ[X]) = 2 * X + 1 := by simp
  have hg : (C (3 : ℤ) : ℤ[X]) = 3 := by simp
  have hg2 : (C (2 : ℤ) * X : ℤ[X]) = 2 * X := by simp
  rw [hf, hg] at hWdeg hWlc hwdeg hwlc
  rw [hg2] at hJdeg hJlc
  rw [show (4 - 1 : ℕ) = 3 from rfl] at hWdeg
  rw [show (4 - 1 : ℕ) = 3 from rfl, show (2 : ℤ) ^ 3 = 8 from by norm_num] at hWlc
  rw [show (2 : ℤ) ^ 4 = 16 from by norm_num] at hwlc
  rw [show (5 + 1) / 2 - 1 = 2 from rfl] at hJdeg
  rw [show (if Odd 5 then (2 : ℤ) ^ (5 / 2) else ((5 / 2 : ℕ) : ℤ) * 2 ^ (5 / 2 - 1)) = 4 from
    by decide] at hJlc
  exact ⟨hWdeg, hWlc, hwdeg, hwlc, hJdeg, hJlc⟩

/-- Positive characteristic-`p` factorization witnesses over `(ZMod 3)[X]` and `(ZMod 2)[X]`. -/
example :
    horadamPolyW (X : (ZMod 3)[X]) 1 6 = (X ^ 2 + 1) * X ^ 3 ∧
      horadamPolyw (X : (ZMod 3)[X]) 1 3 = X ^ 3 ∧
      horadamPolyW (X : (ZMod 2)[X]) 1 4 = X ^ 3 ∧
      horadamPolyW (X : (ZMod 2)[X]) 1 5 = (X ^ 2 + X + 1) ^ 2 := by
  have h3_6 := horadamPolyW_prime_pow_mul (R := ZMod 3) Nat.prime_three (X : (ZMod 3)[X]) 1 1 2
  have h3_3 := horadamPolyW_prime_pow_of_odd (R := ZMod 3) Nat.prime_three (by decide)
    (X : (ZMod 3)[X]) 1 1
  have hw3 := horadamPolyw_prime_pow (R := ZMod 3) Nat.prime_three (X : (ZMod 3)[X]) 1 1
  have h2_4 := horadamPolyW_two_pow (R := ZMod 2) (X : (ZMod 2)[X]) 1 2
  have h2_5 := horadamPolyW_two_mul_add_one_charTwo (R := ZMod 2) (X : (ZMod 2)[X]) 1 2
  rw [pow_one] at h3_6 h3_3 hw3
  rw [h3_3, horadamPolyW_two] at h3_6
  have h4mod3 : (4 : (ZMod 3)[X]) = 1 := by
    rw [← map_ofNat (C : ZMod 3 →+* (ZMod 3)[X]) 4, show (4 : ZMod 3) = 1 from by decide, map_one]
  rw [h4mod3, show (3 - 1) / 2 = 1 from rfl, pow_one, mul_one,
    show (3 * 2 : ℕ) = 6 from rfl] at h3_6
  have hW3 : horadamPolyW (X : (ZMod 2)[X]) 1 3 = X ^ 2 + 1 := horadamPolyW_three _ _
  have hW2 : horadamPolyW (X : (ZMod 2)[X]) 1 2 = X := horadamPolyW_two _ _
  simp only [Int.cast_one, map_one, one_mul] at h2_5
  rw [hW3, hW2] at h2_5
  refine ⟨h3_6, by simpa using hw3, by simpa using h2_4, ?_⟩
  convert h2_5 using 2
  ring

/-- Sharpness witness 1: in `(ZMod 2)[X]`, the odd-prime formula
`(f ^ 2 + 4 * g) ^ ((2 ^ 2 - 1) / 2)` fails (`X ^ 2 ≠ X ^ 3 = W_4(X, 1)`). -/
example :
    horadamPolyW (X : (ZMod 2)[X]) 1 4 ≠ ((X : (ZMod 2)[X]) ^ 2 + 4 * 1) ^ ((2 ^ 2 - 1) / 2) := by
  have h2_4 := horadamPolyW_two_pow (R := ZMod 2) (X : (ZMod 2)[X]) 1 2
  have h4zero : (4 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 4, show (4 : ZMod 2) = 0 from by decide, map_zero]
  rw [show (2 ^ 2 : ℕ) = 4 from rfl] at h2_4
  rw [h2_4, h4zero, zero_mul, add_zero]
  intro heq
  have hdeg := congr_arg natDegree heq
  norm_num at hdeg

/-- Sharpness witness 2: in `(ZMod 3)[X]`, `Even 6` has `((6 / 2 : ℕ) : ZMod 3) = 0`, and indeed
`natDegree (horadamPolyW 1 (2 * X) 6) = 1 ≠ (6 + 1) / 2 - 1 = 2`, showing the hypothesis
`Even n → ((n / 2 : ℕ) : R) ≠ 0` in `natDegree_horadamPolyW_one_linear` is sharp. -/
example :
    (horadamPolyW (1 : (ZMod 3)[X]) (2 * X) 6).natDegree ≠ (6 + 1) / 2 - 1 := by
  have hW6 : horadamPolyW (1 : (ZMod 3)[X]) (2 * X) 6 = C (2 : ZMod 3) * X + C 1 := by
    have h := horadamPolyW_prime_pow_mul (R := ZMod 3) Nat.prime_three
      (1 : (ZMod 3)[X]) (2 * X) 1 2
    rw [pow_one, show (3 * 2 : ℕ) = 6 from rfl, horadamPolyW_three, horadamPolyW_two] at h
    simpa [← map_ofNat C 2, add_comm] using h
  rw [hW6, natDegree_C_mul_X_add_C_eq_one (by decide : (2 : ZMod 3) ≠ 0) 1]
  decide

/-- Sharpness witness 3: in `(ZMod 2)[X]`, taking non-constant `g = X` breaks the squaring
identity `horadamPolyW f g (2 * n + 1) = (horadamPolyW f g (n + 1) + g * horadamPolyW f g n) ^ 2`.
-/
example :
    horadamPolyW (X : (ZMod 2)[X]) X 3 ≠
      (horadamPolyW (X : (ZMod 2)[X]) X 2 + X * horadamPolyW (X : (ZMod 2)[X]) X 1) ^ 2 := by
  rw [horadamPolyW_three, horadamPolyW_two, horadamPolyW_one, mul_one,
    show (X : (ZMod 2)[X]) + X = 2 * X from (two_mul X).symm]
  have h2zero : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2, show (2 : ZMod 2) = 0 from by decide, map_zero]
  rw [h2zero, zero_mul, zero_pow two_ne_zero]
  intro heq
  have hc := congr_arg (fun p : (ZMod 2)[X] ↦ p.coeff 2) heq
  rw [coeff_add, coeff_X_pow, coeff_X] at hc
  norm_num at hc

/-- Sharpness witness 4: `Odd n` in `isCoprime_horadamPolyW_of_odd` and the factor `2` / `n / 2` in
the even Flórez–Higuita–Ramírez congruence are both necessary on `ℤ[X]`. -/
example :
    ¬IsCoprime (horadamPolyW (X : ℤ[X]) 1 4) X ∧
      ¬((X : ℤ[X]) ^ 2 + 4 * 1 ∣
        horadamPolyW (X : ℤ[X]) 1 4 - (-1) ^ (4 / 2 + 1) * (4 : ℤ[X]) * X * 1 ^ ((4 - 2) / 2)) := by
  constructor
  · intro hcop
    have hdvd : X ∣ horadamPolyW (X : ℤ[X]) 1 4 :=
      dvd_horadamPolyW_of_even (X : ℤ[X]) 1 (by decide)
    have hunit : IsUnit (X : ℤ[X]) := hcop.isUnit_of_dvd' hdvd dvd_rfl
    have hdeg := natDegree_eq_zero_of_isUnit hunit
    simp at hdeg
  · have hW4 : horadamPolyW (X : ℤ[X]) 1 4 = X ^ 3 + 2 * X := by
      rw [horadamPolyW_X_one_eq_fibonacciPoly, fibonacciPoly_four]
    rw [hW4]
    intro hdvd
    rcases hdvd with ⟨q, hq⟩
    have hq_eval1 := congr_arg (eval 1) hq
    simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat, eval_one,
      eval_neg, one_pow, mul_one] at hq_eval1
    norm_num at hq_eval1
    omega

end PaperLib.Polynomial
