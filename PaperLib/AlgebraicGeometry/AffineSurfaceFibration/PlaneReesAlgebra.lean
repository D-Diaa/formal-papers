module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneQuillenAxiom

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Extended Rees Algebra Embedding and Origin-Preserving Plane Automorphisms

This module provides the extended Rees embedding
`reesEmbed : MvPolynomial (Fin 2) K[X] →+* LaurentPolynomial (MvPolynomial (Fin 2) K)` sending
`X ↦ T 1` and `X_i ↦ T (-1) * C (X_i)`, together with homogenization lifts `xiOf` and
`reesLift`, subring predicates `poly2Sub`, linear-part normalizations `linAut`, and elementary
rank bounds for `Fin 2 → K`.

## Main declarations

- `Polynomial.PlaneFibration.reesEmbed`: extended Rees embedding into Laurent polynomials.
- `Polynomial.PlaneFibration.laurentEvalOne`, `Polynomial.PlaneFibration.laurentMap`:
  evaluation at `T = 1` and coefficient-wise functoriality on Laurent polynomials.
- `Polynomial.PlaneFibration.xiOf`, `Polynomial.PlaneFibration.zeroReesOf`,
  `Polynomial.PlaneFibration.reesLift`: Rees homogenization lifts and automorphism lifting.
- `Polynomial.PlaneFibration.poly2Sub`, `Polynomial.PlaneFibration.shiftAut`,
  `Polynomial.PlaneFibration.linAut`: two-variable coefficient subrings, translations, and linear
  automorphisms.
-/

open scoped Polynomial

namespace Polynomial.PlaneFibration

universe u

section ReesEmbedding

variable {K : Type u} [Field K]

/-- Map `K[X] →+* LaurentPolynomial (MvPolynomial (Fin 2) K)` sending `X ↦ T 1`. -/
private noncomputable def coeffToLaurent :
    K[X] →+* LaurentPolynomial (MvPolynomial (Fin 2) K) :=
  Polynomial.eval₂RingHom (LaurentPolynomial.C.comp MvPolynomial.C) (LaurentPolynomial.T 1)

private lemma coeffToLaurent_C (c : K) :
    coeffToLaurent (Polynomial.C c) = LaurentPolynomial.C (MvPolynomial.C c) := by
  simp [coeffToLaurent]

private lemma coeffToLaurent_X :
    coeffToLaurent (Polynomial.X : K[X]) = LaurentPolynomial.T 1 := by
  simp [coeffToLaurent]

private lemma coeffToLaurent_monomial (k : ℕ) (c : K) :
    coeffToLaurent (Polynomial.monomial k c) =
      LaurentPolynomial.C (MvPolynomial.C c) * LaurentPolynomial.T (k : ℤ) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, coeffToLaurent_C, coeffToLaurent_X,
    LaurentPolynomial.T_pow, mul_one]

/-- Extended Rees embedding into Laurent polynomials sending `X ↦ T 1` and
`X_i ↦ T (-1) * C (X_i)`. -/
public noncomputable def reesEmbed :
    MvPolynomial (Fin 2) K[X] →+* LaurentPolynomial (MvPolynomial (Fin 2) K) :=
  MvPolynomial.eval₂Hom coeffToLaurent fun i ↦
    (LaurentPolynomial.T (-1) : LaurentPolynomial (MvPolynomial (Fin 2) K)) *
      LaurentPolynomial.C (MvPolynomial.X i)

@[simp]
public theorem reesEmbed_C_C (c : K) :
    reesEmbed (MvPolynomial.C (Polynomial.C c)) = LaurentPolynomial.C (MvPolynomial.C c) := by
  simp [reesEmbed, coeffToLaurent]

@[simp]
public theorem reesEmbed_C_X :
    reesEmbed (MvPolynomial.C (Polynomial.X : K[X])) =
      (LaurentPolynomial.T 1 : LaurentPolynomial (MvPolynomial (Fin 2) K)) := by
  simp [reesEmbed, coeffToLaurent]

@[simp]
public theorem reesEmbed_X (i : Fin 2) :
    reesEmbed (MvPolynomial.X i) =
      (LaurentPolynomial.T (-1) : LaurentPolynomial (MvPolynomial (Fin 2) K)) *
        LaurentPolynomial.C (MvPolynomial.X i) := by
  simp [reesEmbed]

private lemma reesEmbed_C (p : K[X]) :
    reesEmbed (MvPolynomial.C p) = coeffToLaurent p := by
  simp [reesEmbed]

private lemma laurent_coeff_C_mul_T {R₀ : Type u} [CommRing R₀] (a : R₀) (n k : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T n).coeff k = if n = k then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

public theorem laurent_coeff_C_mul {R₀ : Type u} [CommRing R₀]
    (a : R₀) (g : LaurentPolynomial R₀) (n : ℤ) :
    (LaurentPolynomial.C a * g).coeff n = a * g.coeff n := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | C_mul_T m b =>
    rw [← mul_assoc, ← map_mul, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T]
    split_ifs <;> simp

private lemma reesEmbed_monomial_monomial (m : Fin 2 →₀ ℕ) (k : ℕ) (c : K) :
    reesEmbed (MvPolynomial.monomial m (Polynomial.monomial k c)) =
      LaurentPolynomial.C (MvPolynomial.monomial m c) *
        LaurentPolynomial.T ((k : ℤ) - ((m 0 + m 1 : ℕ) : ℤ)) := by
  rw [MvPolynomial.monomial_eq, map_mul, reesEmbed_C, coeffToLaurent_monomial]
  have hprod : (∏ i ∈ m.support, reesEmbed (MvPolynomial.X i) ^ m i) =
      LaurentPolynomial.C (∏ i ∈ m.support, (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ m i) *
        LaurentPolynomial.T (-((m 0 + m 1 : ℕ) : ℤ)) := by
    have hfin : ∀ (f : Fin 2 → LaurentPolynomial (MvPolynomial (Fin 2) K)),
        (∏ i ∈ m.support, f i ^ m i) = f 0 ^ m 0 * f 1 ^ m 1 := by
      intro f
      have hsub : m.support ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.prod_subset hsub (fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi])]
      simp [Fin.prod_univ_two]
    have hfinM : (∏ i ∈ m.support, (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ m i) =
        MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
      have hsub : m.support ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.prod_subset hsub (fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi])]
      simp [Fin.prod_univ_two]
    rw [hfin, hfinM, reesEmbed_X, reesEmbed_X, mul_pow, mul_pow,
      LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, map_mul, map_pow, map_pow]
    have hT : (LaurentPolynomial.T ((m 0 : ℤ) * -1) :
          LaurentPolynomial (MvPolynomial (Fin 2) K)) *
        LaurentPolynomial.T ((m 1 : ℤ) * -1) =
        LaurentPolynomial.T (-((m 0 + m 1 : ℕ) : ℤ)) := by
      rw [← LaurentPolynomial.T_add]
      congr 1; push_cast; ring
    calc (LaurentPolynomial.T ((m 0 : ℤ) * -1) : LaurentPolynomial (MvPolynomial (Fin 2) K)) *
          LaurentPolynomial.C (MvPolynomial.X 0) ^ m 0 *
          (LaurentPolynomial.T ((m 1 : ℤ) * -1) *
            LaurentPolynomial.C (MvPolynomial.X 1) ^ m 1)
        = (LaurentPolynomial.C (MvPolynomial.X 0) ^ m 0 *
            LaurentPolynomial.C (MvPolynomial.X 1) ^ m 1) *
          (LaurentPolynomial.T ((m 0 : ℤ) * -1) *
            LaurentPolynomial.T ((m 1 : ℤ) * -1)) := by ring
      _ = _ := by rw [hT]
  rw [map_finsuppProd, Finsupp.prod]
  simp only [map_pow]
  rw [hprod, MvPolynomial.monomial_eq]
  have hT : (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial (MvPolynomial (Fin 2) K)) *
      LaurentPolynomial.T (-((m 0 + m 1 : ℕ) : ℤ)) =
      LaurentPolynomial.T ((k : ℤ) - ((m 0 + m 1 : ℕ) : ℤ)) := by
    rw [← LaurentPolynomial.T_add, sub_eq_add_neg]
  calc LaurentPolynomial.C (MvPolynomial.C c) * LaurentPolynomial.T (k : ℤ) *
        (LaurentPolynomial.C
            (∏ i ∈ m.support, (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ m i) *
          LaurentPolynomial.T (-((m 0 + m 1 : ℕ) : ℤ)))
      = (LaurentPolynomial.C (MvPolynomial.C c) *
          LaurentPolynomial.C
            (∏ i ∈ m.support, (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ m i)) *
        (LaurentPolynomial.T (k : ℤ) *
          LaurentPolynomial.T (-((m 0 + m 1 : ℕ) : ℤ))) := by ring
    _ = LaurentPolynomial.C (MvPolynomial.C c *
          (∏ i ∈ m.support, (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ m i)) *
        LaurentPolynomial.T ((k : ℤ) - ((m 0 + m 1 : ℕ) : ℤ)) := by
        rw [← map_mul, hT]
    _ = LaurentPolynomial.C (MvPolynomial.C c *
          m.prod fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ e) *
        LaurentPolynomial.T ((k : ℤ) - ((m 0 + m 1 : ℕ) : ℤ)) := rfl

public theorem coeff_coeff_reesEmbed
    (F : MvPolynomial (Fin 2) K[X]) (n : ℤ) (m : Fin 2 →₀ ℕ) :
    ((reesEmbed F).coeff n).coeff m =
      if 0 ≤ n + ((m 0 + m 1 : ℕ) : ℤ) then
        (F.coeff m).coeff (n + ((m 0 + m 1 : ℕ) : ℤ)).toNat
      else 0 := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp
  | monomial m₀ p =>
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp₁, hp₂]
      split_ifs <;> simp
    | monomial k c =>
      rw [reesEmbed_monomial_monomial, laurent_coeff_C_mul_T]
      by_cases hm : m₀ = m
      · subst hm
        by_cases hkn : (k : ℤ) - ((m₀ 0 + m₀ 1 : ℕ) : ℤ) = n
        · simp only [hkn, ↓reduceIte, MvPolynomial.coeff_monomial]
          have hsum : n + ((m₀ 0 + m₀ 1 : ℕ) : ℤ) = (k : ℤ) := by omega
          simp only [hsum, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
            Polynomial.coeff_monomial_apply]
        · simp only [hkn, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
            MvPolynomial.coeff_monomial]
          split_ifs with hnn
          · rw [Polynomial.coeff_monomial_apply]
            have hne : k ≠ (n + ((m₀ 0 + m₀ 1 : ℕ) : ℤ)).toNat := by
              intro hkeq
              apply hkn
              have hcast := congr_arg (Nat.cast (R := ℤ)) hkeq
              rw [Int.toNat_of_nonneg hnn] at hcast
              omega
            simp only [hne, ↓reduceIte]
          · rfl
      · simp only [MvPolynomial.coeff_monomial, hm, ↓reduceIte]
        split_ifs <;> simp [MvPolynomial.coeff_monomial, hm]

public theorem reesEmbed_injective : Function.Injective (reesEmbed (K := K)) := by
  intro F₁ F₂ h
  ext m k
  have h1 := congr_arg (fun g : LaurentPolynomial (MvPolynomial (Fin 2) K) ↦
    (g.coeff ((k : ℤ) - ((m 0 + m 1 : ℕ) : ℤ))).coeff m) h
  rw [coeff_coeff_reesEmbed, coeff_coeff_reesEmbed] at h1
  have hsum :
      (k : ℤ) - ((m 0 + m 1 : ℕ) : ℤ) + ((m 0 + m 1 : ℕ) : ℤ) = (k : ℤ) := by ring
  simpa only [hsum, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] using h1

/-- Evaluation of Laurent polynomials at `T = 1`. -/
public noncomputable def laurentEvalOne {R₀ : Type u} [CommRing R₀] :
    LaurentPolynomial R₀ →+* R₀ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id R₀) (1 : Multiplicative ℤ →* R₀)
    (fun _ _ ↦ Commute.all _ _)

@[simp]
public theorem laurentEvalOne_C {R₀ : Type u} [CommRing R₀] (a : R₀) :
    laurentEvalOne (LaurentPolynomial.C a) = a := by
  rw [← LaurentPolynomial.single_eq_C, laurentEvalOne, AddMonoidAlgebra.liftNCRingHom_single]
  simp

@[simp]
public theorem laurentEvalOne_T {R₀ : Type u} [CommRing R₀] (n : ℤ) :
    laurentEvalOne (LaurentPolynomial.T n : LaurentPolynomial R₀) = 1 := by
  rw [LaurentPolynomial.T, laurentEvalOne, AddMonoidAlgebra.liftNCRingHom_single]
  simp

public theorem laurentEvalOne_eq_sum {R₀ : Type u} [CommRing R₀]
    (g : LaurentPolynomial R₀) :
    laurentEvalOne g = ∑ n ∈ g.coeff.support, g.coeff n := by
  have hrep : g = ∑ n ∈ g.coeff.support,
      LaurentPolynomial.C (g.coeff n) * LaurentPolynomial.T n := by
    ext k
    let evalk : LaurentPolynomial R₀ →+ R₀ :=
      { toFun := fun p ↦ p.coeff k
        map_zero' := by simp
        map_add' := fun p q ↦ by
          change (p + q).coeff k = p.coeff k + q.coeff k
          simp }
    change g.coeff k = evalk (∑ n ∈ g.coeff.support,
      LaurentPolynomial.C (g.coeff n) * LaurentPolynomial.T n)
    rw [map_sum]
    change g.coeff k = ∑ n ∈ g.coeff.support,
      (LaurentPolynomial.C (g.coeff n) * LaurentPolynomial.T n).coeff k
    simp only [laurent_coeff_C_mul_T]
    by_cases hk : k ∈ g.coeff.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk]
      · intro h; exact absurd hk h
    · rw [Finsupp.notMem_support_iff.mp hk]
      symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
      simp [hbk]
  conv_lhs => rw [hrep]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, laurentEvalOne_C, laurentEvalOne_T, mul_one]

public theorem laurentEvalOne_reesEmbed (F : MvPolynomial (Fin 2) K[X]) :
    laurentEvalOne (reesEmbed F) = evalAtMap 1 F := by
  induction F using MvPolynomial.induction_on with
  | C p =>
    rw [reesEmbed_C, evalAtMap_C]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
    | monomial k c =>
      rw [coeffToLaurent_monomial, map_mul, laurentEvalOne_C, laurentEvalOne_T, mul_one,
        Polynomial.eval_monomial, one_pow, mul_one]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, reesEmbed_X, evalAtMap_X, map_mul,
      laurentEvalOne_T, laurentEvalOne_C, one_mul]

/-- Coefficient-wise ring homomorphism `LaurentPolynomial R₁ →+* LaurentPolynomial R₂`. -/
public noncomputable def laurentMap {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (φ : R₁ →+* R₂) : LaurentPolynomial R₁ →+* LaurentPolynomial R₂ :=
  AddMonoidAlgebra.liftNCRingHom (LaurentPolynomial.C.comp φ)
    { toFun := fun n ↦ LaurentPolynomial.T (Multiplicative.toAdd n)
      map_one' := LaurentPolynomial.T_zero
      map_mul' := fun _ _ ↦ LaurentPolynomial.T_add _ _ }
    (fun _ _ ↦ Commute.all _ _)

@[simp]
public theorem laurentMap_C {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (φ : R₁ →+* R₂) (a : R₁) :
    laurentMap φ (LaurentPolynomial.C a) = LaurentPolynomial.C (φ a) := by
  rw [← LaurentPolynomial.single_eq_C, laurentMap, AddMonoidAlgebra.liftNCRingHom_single]
  simp

@[simp]
public theorem laurentMap_T {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (φ : R₁ →+* R₂) (n : ℤ) :
    laurentMap φ (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  rw [LaurentPolynomial.T, laurentMap, AddMonoidAlgebra.liftNCRingHom_single]
  simp

@[simp]
public theorem coeff_laurentMap {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (φ : R₁ →+* R₂) (g : LaurentPolynomial R₁) (n : ℤ) :
    (laurentMap φ g).coeff n = φ (g.coeff n) := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | C_mul_T m a =>
    rw [map_mul, laurentMap_C, laurentMap_T, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T]
    split_ifs <;> simp

/-- Homogenized lift of `a ∈ MvPolynomial (Fin 2) K` to `MvPolynomial (Fin 2) K[X]` whose
`reesEmbed` image is `T (-1) * C a` whenever `a.coeff 0 = 0`. -/
public noncomputable def xiOf (a : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K[X] :=
  ∑ m ∈ a.support, MvPolynomial.monomial m (Polynomial.monomial (m 0 + m 1 - 1) (a.coeff m))

@[simp]
public theorem xiOf_zero : xiOf (0 : MvPolynomial (Fin 2) K) = 0 := by
  simp [xiOf]

public theorem reesEmbed_xiOf {a : MvPolynomial (Fin 2) K} (ha0 : a.coeff 0 = 0) :
    reesEmbed (xiOf a) =
      (LaurentPolynomial.T (-1) : LaurentPolynomial (MvPolynomial (Fin 2) K)) *
        LaurentPolynomial.C a := by
  rw [xiOf, map_sum]
  have hterm : ∀ m ∈ a.support,
      reesEmbed (MvPolynomial.monomial m (Polynomial.monomial (m 0 + m 1 - 1) (a.coeff m))) =
        (LaurentPolynomial.T (-1) : LaurentPolynomial (MvPolynomial (Fin 2) K)) *
          LaurentPolynomial.C (MvPolynomial.monomial m (a.coeff m)) := by
    intro m hm
    have hm0 : m ≠ 0 := by
      intro h0
      exact MvPolynomial.mem_support_iff.mp hm (h0 ▸ ha0)
    have hpos : 1 ≤ m 0 + m 1 := by
      by_contra hlt
      push Not at hlt
      apply hm0
      ext i
      fin_cases i <;> simp <;> omega
    rw [reesEmbed_monomial_monomial]
    have hexp : ((m 0 + m 1 - 1 : ℕ) : ℤ) - ((m 0 + m 1 : ℕ) : ℤ) = -1 := by omega
    rw [hexp, mul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← MvPolynomial.as_sum a]

/-- Degree-zero Rees lift whose `reesEmbed` image is `LaurentPolynomial.C a`. -/
public noncomputable def zeroReesOf (a : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K[X] :=
  ∑ m ∈ a.support, MvPolynomial.monomial m (Polynomial.monomial (m 0 + m 1) (a.coeff m))

@[simp]
public theorem reesEmbed_zeroReesOf (a : MvPolynomial (Fin 2) K) :
    reesEmbed (zeroReesOf a) = LaurentPolynomial.C a := by
  rw [zeroReesOf, map_sum]
  have hterm : ∀ m ∈ a.support,
      reesEmbed (MvPolynomial.monomial m (Polynomial.monomial (m 0 + m 1) (a.coeff m))) =
        LaurentPolynomial.C (MvPolynomial.monomial m (a.coeff m)) := by
    intro m _
    rw [reesEmbed_monomial_monomial, sub_self, LaurentPolynomial.T_zero, mul_one]
  rw [Finset.sum_congr rfl hterm, ← map_sum, ← MvPolynomial.as_sum a]

public theorem evalAtMap_monomial (c : K) (m : Fin 2 →₀ ℕ) (p : K[X]) :
    evalAtMap c (MvPolynomial.monomial m p) = MvPolynomial.monomial m (p.eval c) := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, evalAtMap_C]
  congr 1
  rw [map_finsuppProd, Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, evalAtMap_X]

public theorem evalAtMap_zero_xiOf {a : MvPolynomial (Fin 2) K} (ha0 : a.coeff 0 = 0) :
    evalAtMap 0 (xiOf a) =
      MvPolynomial.C (a.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
        MvPolynomial.C (a.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 := by
  rw [xiOf, map_sum]
  ext m
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  have hterm : ∀ m' ∈ a.support,
      (evalAtMap 0 (MvPolynomial.monomial m'
        (Polynomial.monomial (m' 0 + m' 1 - 1) (a.coeff m')))).coeff m =
        if m' = m then
          if m' 0 + m' 1 - 1 = 0 then a.coeff m' else 0
        else 0 := by
    intro m' _
    rw [evalAtMap_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h1 h2
    · rw [h2, Polynomial.eval_monomial, pow_zero, mul_one]
    · rw [Polynomial.eval_monomial, zero_pow h2, mul_zero]
    · rfl
  rw [Finset.sum_congr rfl hterm]
  have hsum : (∑ m' ∈ a.support, if m' = m then
        if m' 0 + m' 1 - 1 = 0 then a.coeff m' else 0 else 0) =
      if m ∈ a.support then if m 0 + m 1 - 1 = 0 then a.coeff m else 0 else 0 := by
    by_cases hm : m ∈ a.support
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm]
      · intro h; exact absurd hm h
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbm : b ≠ m := fun h ↦ hm (h ▸ hb)
      simp [hbm]
  rw [hsum]
  by_cases hm0 : m = Finsupp.single 0 1
  · subst hm0
    have hne : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
      intro h
      have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      simp at this
    simp only [↓reduceIte, hne, mul_one, mul_zero, add_zero]
    by_cases hmem : Finsupp.single (0 : Fin 2) 1 ∈ a.support
    · simp [hmem]
    · simp [hmem, MvPolynomial.notMem_support_iff.mp hmem]
  · by_cases hm1 : m = Finsupp.single 1 1
    · subst hm1
      have hne0 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := fun h ↦ hm0 h.symm
      simp only [hne0, ↓reduceIte, mul_zero, mul_one, zero_add]
      by_cases hmem : Finsupp.single (1 : Fin 2) 1 ∈ a.support
      · simp [hmem]
      · simp [hmem, MvPolynomial.notMem_support_iff.mp hmem]
    · have hne0 : (Finsupp.single (0 : Fin 2) 1) ≠ m := fun h ↦ hm0 h.symm
      have hne1 : (Finsupp.single (1 : Fin 2) 1) ≠ m := fun h ↦ hm1 h.symm
      simp only [hne0, hne1, ↓reduceIte, mul_zero, add_zero]
      split_ifs with hmem hdeg
      · exfalso
        have hnz : m ≠ 0 := fun h0 ↦ MvPolynomial.mem_support_iff.mp hmem (h0 ▸ ha0)
        have hge1 : 1 ≤ m 0 + m 1 := by
          by_contra hlt; push Not at hlt; apply hnz
          ext i; fin_cases i <;> simp <;> omega
        rcases Nat.eq_zero_or_pos (m 0) with h0 | hpos
        · apply hm1; ext i; fin_cases i <;> simp <;> omega
        · apply hm0; ext i; fin_cases i <;> simp <;> omega
      · rfl
      · rfl

/-- Lifting a `K`-algebra endomorphism `β` of `MvPolynomial (Fin 2) K` to `K[X]` via `xiOf`. -/
private noncomputable def reesLiftEnd
    (β : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 2) K[X] →ₐ[K[X]] MvPolynomial (Fin 2) K[X] :=
  MvPolynomial.aeval fun i ↦ xiOf (β (MvPolynomial.X i))

private lemma reesEmbed_reesLiftEnd
    (β : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K)
    (hβ0 : ∀ i : Fin 2, (β (MvPolynomial.X i)).coeff 0 = 0)
    (F : MvPolynomial (Fin 2) K[X]) :
    reesEmbed (reesLiftEnd β F) = laurentMap β.toRingHom (reesEmbed F) := by
  induction F using MvPolynomial.induction_on with
  | C p =>
    rw [← MvPolynomial.algebraMap_eq, (reesLiftEnd β).commutes, MvPolynomial.algebraMap_eq,
      reesEmbed_C]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, ← hp₁, ← hp₂]
    | monomial k c =>
      rw [coeffToLaurent_monomial, map_mul, laurentMap_C, laurentMap_T]
      congr 2
      change MvPolynomial.C c = β (MvPolynomial.C c)
      rw [← MvPolynomial.algebraMap_eq, β.commutes, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, reesEmbed_X, map_mul, laurentMap_T, laurentMap_C]
    congr 1
    simp only [reesLiftEnd, MvPolynomial.aeval_X]
    exact reesEmbed_xiOf (hβ0 i)

/-- Lifting an origin-preserving `K`-automorphism `β` of `MvPolynomial (Fin 2) K` to a
`K[X]`-automorphism of `MvPolynomial (Fin 2) K[X]`. -/
public noncomputable def reesLift
    (β : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (hβ0 : ∀ i : Fin 2, (β (MvPolynomial.X i)).coeff 0 = 0)
    (hβ0' : ∀ i : Fin 2, (β.symm (MvPolynomial.X i)).coeff 0 = 0) :
    MvPolynomial (Fin 2) K[X] ≃ₐ[K[X]] MvPolynomial (Fin 2) K[X] :=
  AlgEquiv.ofAlgHom (reesLiftEnd β.toAlgHom) (reesLiftEnd β.symm.toAlgHom)
    (by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      apply reesEmbed_injective
      change reesEmbed (reesLiftEnd β.toAlgHom (reesLiftEnd β.symm.toAlgHom (MvPolynomial.X i))) =
        reesEmbed (MvPolynomial.X i)
      rw [reesEmbed_reesLiftEnd β.toAlgHom hβ0, reesEmbed_reesLiftEnd β.symm.toAlgHom hβ0',
        reesEmbed_X, map_mul, laurentMap_T, laurentMap_C, map_mul, laurentMap_T, laurentMap_C]
      simp)
    (by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      apply reesEmbed_injective
      change reesEmbed (reesLiftEnd β.symm.toAlgHom (reesLiftEnd β.toAlgHom (MvPolynomial.X i))) =
        reesEmbed (MvPolynomial.X i)
      rw [reesEmbed_reesLiftEnd β.symm.toAlgHom hβ0', reesEmbed_reesLiftEnd β.toAlgHom hβ0,
        reesEmbed_X, map_mul, laurentMap_T, laurentMap_C, map_mul, laurentMap_T, laurentMap_C]
      simp)

@[simp]
public theorem reesEmbed_reesLift
    (β : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (hβ0 : ∀ i : Fin 2, (β (MvPolynomial.X i)).coeff 0 = 0)
    (hβ0' : ∀ i : Fin 2, (β.symm (MvPolynomial.X i)).coeff 0 = 0)
    (F : MvPolynomial (Fin 2) K[X]) :
    reesEmbed (reesLift β hβ0 hβ0' F) = laurentMap β.toRingHom (reesEmbed F) :=
  reesEmbed_reesLiftEnd β.toAlgHom hβ0 F

public theorem reesLift_xiOf
    (β : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (hβ0 : ∀ i : Fin 2, (β (MvPolynomial.X i)).coeff 0 = 0)
    (hβ0' : ∀ i : Fin 2, (β.symm (MvPolynomial.X i)).coeff 0 = 0)
    {a : MvPolynomial (Fin 2) K} (ha0 : a.coeff 0 = 0) (hβa0 : (β a).coeff 0 = 0) :
    reesLift β hβ0 hβ0' (xiOf a) = xiOf (β a) := by
  apply reesEmbed_injective
  rw [reesEmbed_reesLift, reesEmbed_xiOf ha0, map_mul, laurentMap_T, laurentMap_C,
    reesEmbed_xiOf hβa0]
  rfl

end ReesEmbedding

section SubringsAndLinear

variable {K : Type u} [Field K]

/-- Subring of `MvPolynomial (Fin 2) K` with coefficients in a subring `T ⊆ K`. -/
public noncomputable def poly2Sub (T : Subring K) : Subring (MvPolynomial (Fin 2) K) :=
  (MvPolynomial.map T.subtype).range

@[simp]
public theorem mem_poly2Sub_iff {T : Subring K} {P : MvPolynomial (Fin 2) K} :
    P ∈ poly2Sub T ↔ ∀ m : Fin 2 →₀ ℕ, P.coeff m ∈ T := by
  constructor
  · rintro ⟨Q, rfl⟩ m
    rw [MvPolynomial.coeff_map]
    exact (Q.coeff m).2
  · intro hP
    refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (⟨P.coeff m, hP m⟩ : T), ?_⟩
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Subring.coe_subtype]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm]
      · intro h; exact absurd hm h
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      have h0 : (∑ b ∈ P.support, if b = m then (⟨P.coeff b, hP b⟩ : T) else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          have hbm : b ≠ m := fun h ↦ hm (h ▸ hb)
          simp [hbm]
      rw [h0]; rfl

public theorem mem_polySub_iff_reesEmbed {T : Subring K} {F : MvPolynomial (Fin 2) K[X]} :
    F ∈ polySub T ↔ ∀ n : ℤ, (reesEmbed F).coeff n ∈ poly2Sub T := by
  rw [mem_polySub_iff]
  constructor
  · intro hF n
    rw [mem_poly2Sub_iff]
    intro m
    rw [coeff_coeff_reesEmbed]
    split_ifs
    · exact hF m _
    · exact T.zero_mem
  · intro hR m k
    have h1 := mem_poly2Sub_iff.mp (hR ((k : ℤ) - ((m 0 + m 1 : ℕ) : ℤ))) m
    rw [coeff_coeff_reesEmbed] at h1
    have hsum :
        (k : ℤ) - ((m 0 + m 1 : ℕ) : ℤ) + ((m 0 + m 1 : ℕ) : ℤ) = (k : ℤ) := by ring
    simpa only [hsum, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] using h1

/-- Translation automorphism `X_i ↦ X_i + C (u i)` of `MvPolynomial (Fin 2) S`. -/
public noncomputable def shiftAut {S : Type u} [CommRing S] (u : Fin 2 → S) :
    MvPolynomial (Fin 2) S ≃ₐ[S] MvPolynomial (Fin 2) S :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (u i))
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X i - MvPolynomial.C (u i))
    (MvPolynomial.algHom_ext fun i ↦ by simp)
    (MvPolynomial.algHom_ext fun i ↦ by simp)

@[simp]
public theorem shiftAut_X {S : Type u} [CommRing S] (u : Fin 2 → S) (i : Fin 2) :
    shiftAut u (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (u i) := by
  simp [shiftAut]

private lemma coeff_zero_mul_eq (P Q : MvPolynomial (Fin 2) K) :
    (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by
  rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
    MvPolynomial.constantCoeff_eq]

private lemma coeff_zero_mul_of_coeff_zero {P Q : MvPolynomial (Fin 2) K}
    (hP : P.coeff 0 = 0) : (P * Q).coeff 0 = 0 := by
  rw [coeff_zero_mul_eq, hP, zero_mul]

public theorem coeff_single_mul_of_coeff_zero {P Q : MvPolynomial (Fin 2) K}
    (hP : P.coeff 0 = 0) (hQ : Q.coeff 0 = 0) (i : Fin 2) :
    (P * Q).coeff (Finsupp.single i 1) = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have hadd : pq.1 + pq.2 = Finsupp.single i 1 := Finset.mem_antidiagonal.mp hpq
  have hor : pq.1 = 0 ∨ pq.2 = 0 := by
    have hi : pq.1 i + pq.2 i = 1 := by
      have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f i) hadd
      simpa using this
    have hj : ∀ j : Fin 2, j ≠ i → pq.1 j = 0 ∧ pq.2 j = 0 := by
      intro j hji
      have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f j) hadd
      simp [hji.symm] at this
      exact ⟨by omega, by omega⟩
    by_cases h1 : pq.1 i = 0
    · left; ext j
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hji : j = i
      · subst hji; exact h1
      · exact (hj j hji).1
    · right; ext j
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hji : j = i
      · subst hji; omega
      · exact (hj j hji).2
  rcases hor with h1 | h2
  · rw [h1, hP, zero_mul]
  · rw [h2, hQ, mul_zero]

public theorem coeff_zero_map_of_origin
    (φ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K)
    (hφ : ∀ i : Fin 2, (φ (MvPolynomial.X i)).coeff 0 = 0)
    (P : MvPolynomial (Fin 2) K) :
    (φ P).coeff 0 = P.coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, φ.commutes, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | mul_X p i _ =>
    rw [map_mul, coeff_zero_mul_eq, hφ i, mul_zero,
      coeff_zero_mul_eq, MvPolynomial.coeff_zero_X, mul_zero]

public theorem coeff_single_map_eq_zero_of_origin
    (φ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K)
    (hφ : ∀ i : Fin 2, (φ (MvPolynomial.X i)).coeff 0 = 0)
    {P : MvPolynomial (Fin 2) K} (hP0 : P.coeff 0 = 0)
    (hP1 : ∀ i : Fin 2, P.coeff (Finsupp.single i 1) = 0) (j : Fin 2) :
    (φ P).coeff (Finsupp.single j 1) = 0 := by
  rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hdeg : 2 ≤ m 0 + m 1 := by
    by_contra hlt
    push Not at hlt
    have hnz : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rcases Nat.eq_zero_or_pos (m 0 + m 1) with h0 | hpos
    · have hm0 : m = 0 := by
        ext i; fin_cases i <;> simp <;> omega
      exact hnz (hm0 ▸ hP0)
    · rcases Nat.eq_zero_or_pos (m 0) with hm0 | hm0pos
      · have heq : m = Finsupp.single 1 1 := by
          ext i; fin_cases i <;> simp <;> omega
        exact hnz (heq ▸ hP1 1)
      · have heq : m = Finsupp.single 0 1 := by
          ext i; fin_cases i <;> simp <;> omega
        exact hnz (heq ▸ hP1 0)
  obtain ⟨a, b, m', hm'⟩ : ∃ (a b : Fin 2) (m' : Fin 2 →₀ ℕ),
      m = Finsupp.single a 1 + Finsupp.single b 1 + m' := by
    by_cases h02 : 2 ≤ m 0
    · refine ⟨0, 0, Finsupp.single 0 (m 0 - 2) + Finsupp.single 1 (m 1), ?_⟩
      ext i; fin_cases i <;> simp; omega
    · by_cases h01 : 1 ≤ m 0
      · refine ⟨0, 1, Finsupp.single 1 (m 1 - 1), ?_⟩
        ext i; fin_cases i <;> simp <;> omega
      · refine ⟨1, 1, Finsupp.single 1 (m 1 - 2), ?_⟩
        ext i; fin_cases i <;> simp <;> omega
  have hmon : MvPolynomial.monomial m (P.coeff m) =
      MvPolynomial.X a * (MvPolynomial.X b * MvPolynomial.monomial m' (P.coeff m)) := by
    rw [hm', MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, one_mul, add_assoc]
  rw [hmon, map_mul, map_mul]
  exact coeff_single_mul_of_coeff_zero (hφ a)
    (coeff_zero_mul_of_coeff_zero (hφ b)) j

public theorem coeff_single_map_linear
    (φ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K)
    (hφ : ∀ i : Fin 2, (φ (MvPolynomial.X i)).coeff 0 = 0)
    {P : MvPolynomial (Fin 2) K} (hP0 : P.coeff 0 = 0) (j : Fin 2) :
    (φ P).coeff (Finsupp.single j 1) =
      P.coeff (Finsupp.single 0 1) * (φ (MvPolynomial.X 0)).coeff (Finsupp.single j 1) +
        P.coeff (Finsupp.single 1 1) * (φ (MvPolynomial.X 1)).coeff (Finsupp.single j 1) := by
  let L : MvPolynomial (Fin 2) K :=
    MvPolynomial.C (P.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
      MvPolynomial.C (P.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1
  have hR0 : (P - L).coeff 0 = 0 := by
    simp [L, hP0]
  have hR1 : ∀ i : Fin 2, (P - L).coeff (Finsupp.single i 1) = 0 := by
    intro i
    have hne : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by
      intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
    fin_cases i
    · simp [L, MvPolynomial.coeff_X, hne.symm]
    · simp [L, MvPolynomial.coeff_X, hne]
  have hdiff := coeff_single_map_eq_zero_of_origin φ hφ hR0 hR1 j
  rw [map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at hdiff
  rw [hdiff]
  have hC : ∀ c : K, φ (MvPolynomial.C c) = MvPolynomial.C c := fun c ↦ by
    rw [← MvPolynomial.algebraMap_eq, φ.commutes, MvPolynomial.algebraMap_eq]
  simp only [L, map_add, map_mul, hC, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_C_mul]

/-- If two `2 × 2` matrices `N, M` over a field `K` satisfy `N * M = I`, then `M * N = I`. -/
public theorem two_by_two_mul_comm_one {M N : Fin 2 → Fin 2 → K}
    (hNM : ∀ k j : Fin 2, N k 0 * M 0 j + N k 1 * M 1 j = if k = j then 1 else 0) :
    ∀ k j : Fin 2, M k 0 * N 0 j + M k 1 * N 1 j = if k = j then 1 else 0 := by
  have h00 := hNM 0 0; have h01 := hNM 0 1; have h10 := hNM 1 0; have h11 := hNM 1 1
  simp only [↓reduceIte, Fin.reduceEq] at h00 h01 h10 h11
  have hdet : (N 0 0 * N 1 1 - N 0 1 * N 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 1 := by
    calc (N 0 0 * N 1 1 - N 0 1 * N 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)
        = (N 0 0 * M 0 0 + N 0 1 * M 1 0) * (N 1 0 * M 0 1 + N 1 1 * M 1 1) -
            (N 0 0 * M 0 1 + N 0 1 * M 1 1) * (N 1 0 * M 0 0 + N 1 1 * M 1 0) := by ring
      _ = 1 * 1 - 0 * 0 := by rw [h00, h11, h01, h10]
      _ = 1 := by ring
  have hdetM : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdet; exact zero_ne_one hdet
  have hN00 : N 0 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = M 1 1 := by
    linear_combination M 1 1 * h00 - M 1 0 * h01
  have hN01 : N 0 1 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = -M 0 1 := by
    linear_combination M 0 0 * h01 - M 0 1 * h00
  have hN10 : N 1 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = -M 1 0 := by
    linear_combination M 1 1 * h10 - M 1 0 * h11
  have hN11 : N 1 1 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = M 0 0 := by
    linear_combination M 0 0 * h11 - M 0 1 * h10
  intro k j
  apply mul_right_cancel₀ hdetM
  fin_cases k <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq]
  · linear_combination M 0 0 * hN00 + M 0 1 * hN10
  · linear_combination M 0 0 * hN01 + M 0 1 * hN11
  · linear_combination M 1 0 * hN00 + M 1 1 * hN10
  · linear_combination M 1 0 * hN01 + M 1 1 * hN11

/-- Linear `K`-automorphism of `MvPolynomial (Fin 2) K` given inverse `2 × 2` matrices `N, M`. -/
public noncomputable def linAut {M N : Fin 2 → Fin 2 → K}
    (hNM : ∀ k j : Fin 2, N k 0 * M 0 j + N k 1 * M 1 j = if k = j then 1 else 0) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  have hMN := two_by_two_mul_comm_one hNM
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i ↦
      MvPolynomial.C (N i 0) * MvPolynomial.X 0 + MvPolynomial.C (N i 1) * MvPolynomial.X 1)
    (MvPolynomial.aeval fun i ↦
      MvPolynomial.C (M i 0) * MvPolynomial.X 0 + MvPolynomial.C (M i 1) * MvPolynomial.X 1)
    (MvPolynomial.algHom_ext fun k ↦ by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
      calc MvPolynomial.C (M k 0) *
              (MvPolynomial.C (N 0 0) * MvPolynomial.X 0 +
                MvPolynomial.C (N 0 1) * MvPolynomial.X 1) +
            MvPolynomial.C (M k 1) *
              (MvPolynomial.C (N 1 0) * MvPolynomial.X 0 +
                MvPolynomial.C (N 1 1) * MvPolynomial.X 1)
          = MvPolynomial.C (M k 0 * N 0 0 + M k 1 * N 1 0) * MvPolynomial.X 0 +
              MvPolynomial.C (M k 0 * N 0 1 + M k 1 * N 1 1) * MvPolynomial.X 1 := by
            simp only [map_add, map_mul]; ring
        _ = MvPolynomial.X k := by rw [hMN k 0, hMN k 1]; fin_cases k <;> simp)
    (MvPolynomial.algHom_ext fun k ↦ by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
      calc MvPolynomial.C (N k 0) *
              (MvPolynomial.C (M 0 0) * MvPolynomial.X 0 +
                MvPolynomial.C (M 0 1) * MvPolynomial.X 1) +
            MvPolynomial.C (N k 1) *
              (MvPolynomial.C (M 1 0) * MvPolynomial.X 0 +
                MvPolynomial.C (M 1 1) * MvPolynomial.X 1)
          = MvPolynomial.C (N k 0 * M 0 0 + N k 1 * M 1 0) * MvPolynomial.X 0 +
              MvPolynomial.C (N k 0 * M 0 1 + N k 1 * M 1 1) * MvPolynomial.X 1 := by
            simp only [map_add, map_mul]; ring
        _ = MvPolynomial.X k := by rw [hNM k 0, hNM k 1]; fin_cases k <;> simp)

@[simp]
public theorem linAut_X {M N : Fin 2 → Fin 2 → K}
    (hNM : ∀ k j : Fin 2, N k 0 * M 0 j + N k 1 * M 1 j = if k = j then 1 else 0) (i : Fin 2) :
    linAut hNM (MvPolynomial.X i) =
      MvPolynomial.C (N i 0) * MvPolynomial.X 0 + MvPolynomial.C (N i 1) * MvPolynomial.X 1 := by
  simp [linAut]

@[simp]
public theorem linAut_symm_X {M N : Fin 2 → Fin 2 → K}
    (hNM : ∀ k j : Fin 2, N k 0 * M 0 j + N k 1 * M 1 j = if k = j then 1 else 0) (i : Fin 2) :
    (linAut hNM).symm (MvPolynomial.X i) =
      MvPolynomial.C (M i 0) * MvPolynomial.X 0 + MvPolynomial.C (M i 1) * MvPolynomial.X 1 := by
  simp [linAut]

/-- Any `K`-linearly independent family in `Fin 2 → K` indexed by `Fin n` has `n ≤ 2`. -/
public theorem card_le_two_of_linearIndependent_fin_two {n : ℕ} {v : Fin n → (Fin 2 → K)}
    (hv : LinearIndependent K v) : n ≤ 2 := by
  by_contra hgt
  push Not at hgt
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := by intro h; have := congr_arg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := by intro h; have := congr_arg Fin.val h; simp [i1, i2] at this
  let c0 : K := v i1 0 * v i2 1 - v i1 1 * v i2 0
  let c1 : K := v i2 0 * v i0 1 - v i2 1 * v i0 0
  let c2 : K := v i0 0 * v i1 1 - v i0 1 * v i1 0
  have hlin : c0 • v i0 + c1 • v i1 + c2 • v i2 = 0 := by
    ext j
    fin_cases j
    · change c0 * v i0 0 + c1 * v i1 0 + c2 * v i2 0 = 0
      simp only [c0, c1, c2]; ring
    · change c0 * v i0 1 + c1 * v i1 1 + c2 * v i2 1 = 0
      simp only [c0, c1, c2]; ring
  have hzero : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
    let f : Fin n →₀ K :=
      Finsupp.single i0 c0 + Finsupp.single i1 c1 + Finsupp.single i2 c2
    have hsum : Finsupp.linearCombination K v f = 0 := by
      simp only [f, map_add, Finsupp.linearCombination_single]
      exact hlin
    have hf0 : f = 0 := linearIndependent_iff.mp hv f hsum
    refine ⟨?_, ?_, ?_⟩
    · have := congr_arg (fun g : Fin n →₀ K ↦ g i0) hf0
      simpa [f, Finsupp.single_apply, h01.symm, h02.symm] using this
    · have := congr_arg (fun g : Fin n →₀ K ↦ g i1) hf0
      simpa [f, Finsupp.single_apply, h01, h12.symm] using this
    · have := congr_arg (fun g : Fin n →₀ K ↦ g i2) hf0
      simpa [f, Finsupp.single_apply, h02, h12] using this
  have hc2 : v i0 0 * v i1 1 = v i0 1 * v i1 0 := sub_eq_zero.mp hzero.2.2
  have hv0_ne : v i0 ≠ 0 := hv.ne_zero i0
  have hex : v i0 0 ≠ 0 ∨ v i0 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0_ne
    ext j; fin_cases j <;> [exact hall.1; exact hall.2]
  rcases hex with hne0 | hne1
  · let g : Fin n →₀ K := Finsupp.single i0 (v i1 0) + Finsupp.single i1 (-v i0 0)
    have hsum : Finsupp.linearCombination K v g = 0 := by
      simp only [g, map_add, Finsupp.linearCombination_single]
      ext j; fin_cases j
      · change v i1 0 * v i0 0 + (-v i0 0) * v i1 0 = 0; ring
      · change v i1 0 * v i0 1 + (-v i0 0) * v i1 1 = 0; linear_combination -hc2
    have hg0 := linearIndependent_iff.mp hv g hsum
    have := congr_arg (fun f : Fin n →₀ K ↦ f i1) hg0
    exact hne0 (by simpa [g, h01] using this)
  · let g : Fin n →₀ K := Finsupp.single i0 (v i1 1) + Finsupp.single i1 (-v i0 1)
    have hsum : Finsupp.linearCombination K v g = 0 := by
      simp only [g, map_add, Finsupp.linearCombination_single]
      ext j; fin_cases j
      · change v i1 1 * v i0 0 + (-v i0 1) * v i1 0 = 0; linear_combination hc2
      · change v i1 1 * v i0 1 + (-v i0 1) * v i1 1 = 0; ring
    have hg0 := linearIndependent_iff.mp hv g hsum
    have := congr_arg (fun f : Fin n →₀ K ↦ f i1) hg0
    exact hne1 (by simpa [g, h01] using this)

end SubringsAndLinear

end Polynomial.PlaneFibration
