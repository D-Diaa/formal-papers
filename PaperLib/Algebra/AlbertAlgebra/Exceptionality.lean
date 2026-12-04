module

public import PaperLib.Algebra.NonAssociative.Jordan.Basic
public import TauCeti.Algebra.AlbertAlgebra.Basic
public import TauCeti.Algebra.AlbertAlgebra.Compact

import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Fin.Basic

/-!
# Special Jordan Algebras and Albert's Exceptionality Theorem

Speciality versus exceptionality for commutative Jordan algebras and Albert's 1934 exceptionality
theorem for `27`-dimensional `3 × 3` Hermitian octonion Jordan algebras:

1. **Special Jordan algebras (`CommJordan.IsSpecialJordan`)**: over a commutative nonassociative
   ring `J`, `CommJordan.IsSpecialJordan J` expresses the existence of an associative unital ring
   `A` with `Invertible (2 : A)` and an injective non-unital ring homomorphism `f : J →ₙ+* Aˢʸᵐ`
   into its symmetrized Jordan algebra. Speciality pulls back along injective non-unital ring
   homomorphisms (`IsSpecialJordan.of_injective`) and transfers across ring equivalences
   (`isSpecialJordan_congr`), and is witnessed positively on `Aˢʸᵐ` (`isSpecialJordan_symAlg`) and
   on `(Matrix (Fin 3) (Fin 3) R)ˢʸᵐ` (`isSpecialJordan_matrix_symAlg`).
2. **Abstract `3 × 3` Hermitian Peirce-frame obstruction**:
   `CommJordan.not_injective_nonUnitalRingHom_symAlg_of_peirceFrame` and
   `CommJordan.not_isSpecialJordan_of_peirceFrame` establish Albert's matrix-unit exceptionality
   criterion: if a commutative nonassociative ring `J` carries three pairwise orthogonal
   idempotents `E : Fin 3 → J` and three additive Peirce slots `F : Fin 3 → C →+ J` over a unital
   nonassociative ring `C` with anti-automorphism involution satisfying the `3 × 3` Hermitian
   Peirce relations and `∃ x y z : C, F 2 ((x * y) * z - x * (y * z)) ≠ 0`, then no non-unital ring
   homomorphism `J →ₙ+* Aˢʸᵐ` into any associative ring `A` with `Invertible (2 : A)` can be
   injective, so `¬ CommJordan.IsSpecialJordan J`.
3. **Exceptionality of split and compact Albert algebras**: instantiating the `3 × 3` Hermitian
   Peirce frame for both `TauCeti.AlbertAlgebra R` (over Zorn's split octonion algebra
   `TauCeti.Octonion R`) and `TauCeti.CompactAlbertAlgebra R` (over the Cayley--Dickson octonion
   algebra `TauCeti.CayleyDickson ℍ[R]`) over every nontrivial commutative ring `R` with
   `Invertible (2 : R)` establishes that neither Albert algebra embeds into `Aˢʸᵐ`, neither is a
   special Jordan algebra (`¬ CommJordan.IsSpecialJordan`), and neither admits a ring isomorphism
   with `Aˢʸᵐ`.

## Main declarations

- `CommJordan.IsSpecialJordan`, `CommJordan.isSpecialJordan_def`, `CommJordan.isSpecialJordan_iff`,
  `CommJordan.isSpecialJordan_of_injective_nonUnitalRingHom`,
  `CommJordan.IsSpecialJordan.of_injective`, `CommJordan.isSpecialJordan_congr`,
  `CommJordan.isSpecialJordan_symAlg`, `CommJordan.isSpecialJordan_matrix_symAlg`
- `CommJordan.not_injective_nonUnitalRingHom_symAlg_of_peirceFrame`,
  `CommJordan.not_isSpecialJordan_of_peirceFrame`
- `AlbertAlgebra.not_injective_nonUnitalRingHom_symAlg`,
  `AlbertAlgebra.not_isSpecialJordan`,
  `AlbertAlgebra.instIsEmptyRingEquivSymAlg`
- `CompactAlbertAlgebra.not_injective_nonUnitalRingHom_symAlg`,
  `CompactAlbertAlgebra.not_isSpecialJordan`,
  `CompactAlbertAlgebra.instIsEmptyRingEquivSymAlg`
-/

public section

open scoped Quaternion

namespace CommJordan

universe u

/-! ### 1. Special Jordan algebras and positive speciality witnesses -/

/-- A commutative nonassociative ring `J` is a *special Jordan algebra* if it embeds via an
injective non-unital ring homomorphism `f : J →ₙ+* Aˢʸᵐ` into the symmetrized Jordan algebra of
some associative unital ring `A` in which `2` is invertible. -/
def IsSpecialJordan (J : Type u) [NonUnitalNonAssocCommRing J] : Prop :=
  ∃ (A : Type u) (_ : Ring A) (_ : Invertible (2 : A)) (f : J →ₙ+* Aˢʸᵐ), Function.Injective f

/-- Definition of `CommJordan.IsSpecialJordan`. -/
theorem isSpecialJordan_def (J : Type u) [NonUnitalNonAssocCommRing J] :
    IsSpecialJordan J =
      ∃ (A : Type u) (_ : Ring A) (_ : Invertible (2 : A)) (f : J →ₙ+* Aˢʸᵐ),
        Function.Injective f := by rfl

/-- Existential characterization of `CommJordan.IsSpecialJordan`. -/
@[grind =]
theorem isSpecialJordan_iff (J : Type u) [NonUnitalNonAssocCommRing J] :
    IsSpecialJordan J ↔
      ∃ (A : Type u) (_ : Ring A) (_ : Invertible (2 : A)) (f : J →ₙ+* Aˢʸᵐ),
        Function.Injective f :=
  Iff.rfl

/-- Any commutative nonassociative ring admitting an injective non-unital ring homomorphism into
`Aˢʸᵐ` (in the same universe) is a special Jordan algebra. -/
theorem isSpecialJordan_of_injective_nonUnitalRingHom {J A : Type u}
    [NonUnitalNonAssocCommRing J] [Ring A] [Invertible (2 : A)]
    (f : J →ₙ+* Aˢʸᵐ) (hf : Function.Injective f) :
    IsSpecialJordan J :=
  ⟨A, inferInstance, inferInstance, f, hf⟩

/-- Any commutative nonassociative ring admitting an injective non-unital ring homomorphism into a
special Jordan algebra (in the same universe) is itself special. -/
theorem IsSpecialJordan.of_injective {J₁ J₂ : Type u} [NonUnitalNonAssocCommRing J₁]
    [NonUnitalNonAssocCommRing J₂] (hJ₂ : IsSpecialJordan J₂) (g : J₁ →ₙ+* J₂)
    (hg : Function.Injective g) :
    IsSpecialJordan J₁ := by
  rcases hJ₂ with ⟨A, instR, instI, f, hf⟩
  exact ⟨A, instR, instI, f.comp g, hf.comp hg⟩

/-- Speciality transfers across ring equivalences. -/
theorem isSpecialJordan_congr {J₁ J₂ : Type u} [NonUnitalNonAssocCommRing J₁]
    [NonUnitalNonAssocCommRing J₂] (e : J₁ ≃+* J₂) :
    IsSpecialJordan J₁ ↔ IsSpecialJordan J₂ :=
  ⟨fun h ↦ h.of_injective e.symm.toNonUnitalRingHom e.symm.injective,
   fun h ↦ h.of_injective e.toNonUnitalRingHom e.injective⟩

/-- Every symmetrized associative algebra `Aˢʸᵐ` with `Invertible (2 : A)` is special. -/
theorem isSpecialJordan_symAlg (A : Type u) [Ring A] [Invertible (2 : A)] :
    IsSpecialJordan Aˢʸᵐ :=
  ⟨A, inferInstance, inferInstance, NonUnitalRingHom.id Aˢʸᵐ, Function.injective_id⟩

/-- Concrete nontrivial witness: over any commutative ring `R` in which `2` is invertible, the
symmetrized `3 × 3` matrix algebra `(Matrix (Fin 3) (Fin 3) R)ˢʸᵐ` is a special Jordan algebra. -/
theorem isSpecialJordan_matrix_symAlg (R : Type u) [CommRing R] [Invertible (2 : R)] :
    let inv2 : Invertible (2 : Matrix (Fin 3) (Fin 3) R) :=
      Invertible.map (Matrix.scalar (Fin 3)) 2
    @IsSpecialJordan (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ
      (@NonAssocCommRing.toNonUnitalNonAssocCommRing _ (@instNonAssocCommRingSymAlg _ _ inv2)) := by
  intro inv2
  exact @isSpecialJordan_symAlg (Matrix (Fin 3) (Fin 3) R) _ inv2

/-! ### 2. Abstract `3 × 3` Hermitian Peirce-frame obstruction -/

section AlbertObstruction

private lemma eq_zero_of_two_nsmul_eq_zero_ring {A : Type*} [Ring A] [Invertible (2 : A)]
    {a : A} (ha : (2 : ℕ) • a = 0) : a = 0 := by
  have h2 : (2 : A) * a = 0 := by rwa [two_nsmul, ← two_mul] at ha
  rw [← one_mul a, ← invOf_mul_self (2 : A), mul_assoc, h2, mul_zero]

private lemma idempotent_of_symAlg_idempotent {A : Type*} [Ring A] [Invertible (2 : A)]
    {x : Aˢʸᵐ} (hx : x * x = x) : SymAlg.unsym x * SymAlg.unsym x = SymAlg.unsym x := by
  rw [← SymAlg.unsym_mul_self, hx]

private lemma mul_eq_zero_of_symAlg_orthog_idempotent {A : Type*} [Ring A] [Invertible (2 : A)]
    {x y : Aˢʸᵐ} (hx : x * x = x) (hxy : x * y = 0) :
    SymAlg.unsym x * SymAlg.unsym y = 0 ∧ SymAlg.unsym y * SymAlg.unsym x = 0 := by
  set e := SymAlg.unsym x
  set u := SymAlg.unsym y
  have he : e * e = e := idempotent_of_symAlg_idempotent hx
  have hsum : e * u + u * e = 0 := by
    have h0 := congrArg SymAlg.unsym hxy
    rw [SymAlg.unsym_mul, SymAlg.unsym_zero] at h0
    rw [← one_mul (e * u + u * e), ← mul_invOf_self (2 : A), mul_assoc, h0, mul_zero]
  have heue_L : e * u + e * u * e = 0 := by
    have hL := congrArg (e * ·) hsum
    simpa only [mul_add, mul_zero, ← mul_assoc, he] using hL
  have heue_R : e * u * e + u * e = 0 := by
    have hR := congrArg (· * e) hsum
    simpa only [add_mul, zero_mul, ← mul_assoc, mul_assoc u e e, he] using hR
  have h2eue : (2 : ℕ) • (e * u * e) = 0 := by
    rw [two_nsmul]
    linear_combination (norm := abel) heue_L + heue_R - hsum
  have heue : e * u * e = 0 := eq_zero_of_two_nsmul_eq_zero_ring h2eue
  exact ⟨by simpa only [heue, add_zero] using heue_L,
    by simpa only [heue, zero_add] using heue_R⟩

private lemma peirce_zero_of_two_nsmul_mul_eq_zero {A : Type*} [Ring A] [Invertible (2 : A)]
    {x y : Aˢʸᵐ} (hx : x * x = x) (hxy : (2 : ℕ) • (x * y) = 0) :
    SymAlg.unsym x * SymAlg.unsym y = 0 ∧ SymAlg.unsym y * SymAlg.unsym x = 0 := by
  have h0 : x * y = 0 := by
    apply SymAlg.unsym_injective
    rw [SymAlg.unsym_zero]
    apply eq_zero_of_two_nsmul_eq_zero_ring
    have h := congrArg SymAlg.unsym hxy
    rwa [two_nsmul, SymAlg.unsym_add, SymAlg.unsym_zero, ← two_nsmul] at h
  exact mul_eq_zero_of_symAlg_orthog_idempotent hx h0

private lemma peirce_half_of_two_nsmul_mul_eq_self {A : Type*} [Ring A] [Invertible (2 : A)]
    {x y : Aˢʸᵐ} (hx : x * x = x) (hxy : (2 : ℕ) • (x * y) = y) :
    SymAlg.unsym x * SymAlg.unsym y + SymAlg.unsym y * SymAlg.unsym x = SymAlg.unsym y ∧
      SymAlg.unsym x * SymAlg.unsym y * SymAlg.unsym x = 0 := by
  set e := SymAlg.unsym x
  set u := SymAlg.unsym y
  have he : e * e = e := idempotent_of_symAlg_idempotent hx
  have hsum : e * u + u * e = u := by
    have h0 := congrArg SymAlg.unsym hxy
    rw [two_nsmul, SymAlg.unsym_add, ← two_mul, SymAlg.unsym_mul, ← mul_assoc, mul_invOf_self,
      one_mul] at h0
    exact h0
  refine ⟨hsum, ?_⟩
  have hL : e * u + e * u * e = e * u := by
    have h := congrArg (e * ·) hsum
    simpa only [mul_add, ← mul_assoc, he] using h
  linear_combination (norm := abel) hL

private def cornerU {C A : Type*} [Ring A] (e : Fin 3 → A) (φ : Fin 3 → C → A)
    (j : Fin 3) (a : C) : A :=
  e (j + 1) * φ j a * e (j + 2)

private def cornerV {C A : Type*} [Ring A] (e : Fin 3 → A) (φ : Fin 3 → C → A)
    (j : Fin 3) (a : C) : A :=
  e (j + 2) * φ j a * e (j + 1)

private lemma peirce_corner_mul_laws {C A : Type*} [NonAssocRing C] [Ring A]
    (e : Fin 3 → A) (φ : Fin 3 → C → A) (conj : C →+ C)
    (he_idem : ∀ i : Fin 3, e i * e i = e i)
    (he_orth : ∀ {i j : Fin 3}, i ≠ j → e i * e j = 0)
    (hpeirce_self : ∀ (i : Fin 3) (a : C), e i * φ i a = 0)
    (hpeirce_ne : ∀ {i j : Fin 3}, i ≠ j → ∀ a : C, e i * φ j a + φ j a * e i = φ j a)
    (hsq : ∀ i : Fin 3, φ i 1 * φ i 1 = e (i + 1) + e (i + 2))
    (hadj : ∀ (i : Fin 3) (a b : C),
      φ i a * φ (i + 1) b + φ (i + 1) b * φ i a = φ (i + 2) (conj (a * b))) :
    (∀ (j : Fin 3) (a : C), φ j a = cornerU e φ j a + cornerV e φ j a) ∧
      (∀ (i : Fin 3) (a b : C),
        cornerU e φ i a * cornerU e φ (i + 1) b = cornerV e φ (i + 2) (conj (a * b))) ∧
      (∀ (i : Fin 3) (a b : C),
        cornerV e φ (i + 1) b * cornerV e φ i a = cornerU e φ (i + 2) (conj (a * b))) ∧
      ∀ i : Fin 3, cornerU e φ i 1 * cornerV e φ i 1 = e (i + 1) ∧
        cornerV e φ i 1 * cornerU e φ i 1 = e (i + 2) := by
  set u := cornerU e φ
  set v := cornerV e φ
  have hu_left : ∀ (j : Fin 3) (a : C), u j a = e (j + 1) * φ j a := fun j a ↦ by
    have hj2 : j + 2 ≠ j := by fin_cases j <;> decide
    have hj12 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
    simpa only [u, cornerU, mul_add, ← mul_assoc, he_orth hj12, zero_mul, zero_add] using
      congrArg (e (j + 1) * ·) (hpeirce_ne hj2 a)
  have hu_right : ∀ (j : Fin 3) (a : C), u j a = φ j a * e (j + 2) := fun j a ↦ by
    have hj1 : j + 1 ≠ j := by fin_cases j <;> decide
    have hj12 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
    simpa only [u, cornerU, add_mul, mul_assoc (φ j a) (e (j + 1)) (e (j + 2)), he_orth hj12,
      mul_zero, add_zero] using congrArg (· * e (j + 2)) (hpeirce_ne hj1 a)
  have hv_left : ∀ (j : Fin 3) (a : C), v j a = e (j + 2) * φ j a := fun j a ↦ by
    have hj1 : j + 1 ≠ j := by fin_cases j <;> decide
    have hj21 : j + 2 ≠ j + 1 := by fin_cases j <;> decide
    simpa only [v, cornerV, mul_add, ← mul_assoc, he_orth hj21, zero_mul, zero_add] using
      congrArg (e (j + 2) * ·) (hpeirce_ne hj1 a)
  have hv_right : ∀ (j : Fin 3) (a : C), v j a = φ j a * e (j + 1) := fun j a ↦ by
    have hj2 : j + 2 ≠ j := by fin_cases j <;> decide
    have hj21 : j + 2 ≠ j + 1 := by fin_cases j <;> decide
    simpa only [v, cornerV, add_mul, mul_assoc (φ j a) (e (j + 2)) (e (j + 1)), he_orth hj21,
      mul_zero, add_zero] using congrArg (· * e (j + 1)) (hpeirce_ne hj2 a)
  have hdecomp : ∀ (j : Fin 3) (a : C), φ j a = u j a + v j a := fun j a ↦ by
    have hj1 : j + 1 ≠ j := by fin_cases j <;> decide
    rw [hu_left, hv_right, hpeirce_ne hj1 a]
  refine ⟨hdecomp, fun i a b ↦ ?_, fun i a b ↦ ?_, fun i ↦ ?_⟩
  · have h := congrArg (fun z ↦ e (i + 1) * z * e i) (hadj i a b)
    have hidx1 : i + 1 + 2 = i := TauCeti.add_one_add_two_fin_three i
    have hidx2 : i + 2 + 2 = i + 1 := TauCeti.add_two_add_two_fin_three i
    have hidx3 : i + 2 + 1 = i := TauCeti.add_two_add_one_fin_three i
    have h1 : e (i + 1) * (φ i a * φ (i + 1) b) * e i = u i a * u (i + 1) b := by
      calc
        e (i + 1) * (φ i a * φ (i + 1) b) * e i
          = (e (i + 1) * φ i a) * (φ (i + 1) b * e i) := by simp only [mul_assoc]
        _ = u i a * (φ (i + 1) b * e (i + 1 + 2)) := by rw [← hu_left, hidx1]
        _ = u i a * u (i + 1) b := by rw [← hu_right]
    have h2 : e (i + 1) * (φ (i + 1) b * φ i a) * e i = 0 := by
      rw [← mul_assoc (e (i + 1)) (φ (i + 1) b), hpeirce_self (i + 1) b, zero_mul, zero_mul]
    have h3 : e (i + 1) * φ (i + 2) (conj (a * b)) * e i = v (i + 2) (conj (a * b)) := by
      change e (i + 1) * φ (i + 2) (conj (a * b)) * e i =
        e (i + 2 + 2) * φ (i + 2) (conj (a * b)) * e (i + 2 + 1)
      rw [hidx2, hidx3]
    simpa only [mul_add, add_mul, h1, h2, h3, add_zero] using h
  · have h := congrArg (fun z ↦ e i * z * e (i + 1)) (hadj i a b)
    have hidx1 : i + 1 + 2 = i := TauCeti.add_one_add_two_fin_three i
    have hidx2 : i + 2 + 2 = i + 1 := TauCeti.add_two_add_two_fin_three i
    have hidx3 : i + 2 + 1 = i := TauCeti.add_two_add_one_fin_three i
    have h1 : e i * (φ i a * φ (i + 1) b) * e (i + 1) = 0 := by
      rw [← mul_assoc (e i) (φ i a), hpeirce_self i a, zero_mul, zero_mul]
    have h2 : e i * (φ (i + 1) b * φ i a) * e (i + 1) = v (i + 1) b * v i a := by
      calc
        e i * (φ (i + 1) b * φ i a) * e (i + 1)
          = (e i * φ (i + 1) b) * (φ i a * e (i + 1)) := by simp only [mul_assoc]
        _ = (e (i + 1 + 2) * φ (i + 1) b) * v i a := by rw [hidx1, ← hv_right]
        _ = v (i + 1) b * v i a := by rw [← hv_left]
    have h3 : e i * φ (i + 2) (conj (a * b)) * e (i + 1) = u (i + 2) (conj (a * b)) := by
      change e i * φ (i + 2) (conj (a * b)) * e (i + 1) =
        e (i + 2 + 1) * φ (i + 2) (conj (a * b)) * e (i + 2 + 2)
      rw [hidx3, hidx2]
    simpa only [mul_add, add_mul, h1, h2, h3, zero_add] using h
  · have hsq_i := hsq i
    have hj12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    have hui_ui : u i 1 * u i 1 = 0 := by
      calc
        u i 1 * u i 1 = e (i + 1) * φ i 1 * (e (i + 2) * e (i + 1)) * φ i 1 * e (i + 2) := by
            simp only [u, cornerU, mul_assoc]
        _ = 0 := by rw [he_orth hj12.symm, mul_zero, zero_mul, zero_mul]
    have hvi_vi : v i 1 * v i 1 = 0 := by
      calc
        v i 1 * v i 1 = e (i + 2) * φ i 1 * (e (i + 1) * e (i + 2)) * φ i 1 * e (i + 1) := by
            simp only [v, cornerV, mul_assoc]
        _ = 0 := by rw [he_orth hj12, mul_zero, zero_mul, zero_mul]
    have hexp : u i 1 * v i 1 + v i 1 * u i 1 = e (i + 1) + e (i + 2) := by
      rw [hdecomp i 1] at hsq_i
      simp only [mul_add, add_mul, hui_ui, hvi_vi, zero_add, add_zero] at hsq_i
      rwa [add_comm] at hsq_i
    refine ⟨?_, ?_⟩
    · have hL := congrArg (e (i + 1) * ·) hexp
      have h1 : e (i + 1) * (u i 1 * v i 1) = u i 1 * v i 1 := by
        calc
          e (i + 1) * (u i 1 * v i 1) =
              (e (i + 1) * e (i + 1)) * (φ i 1 * e (i + 2) * v i 1) := by
            simp only [u, cornerU, mul_assoc]
          _ = u i 1 * v i 1 := by rw [he_idem]; simp only [u, cornerU, mul_assoc]
      have h2 : e (i + 1) * (v i 1 * u i 1) = 0 := by
        calc
          e (i + 1) * (v i 1 * u i 1) =
              (e (i + 1) * e (i + 2)) * (φ i 1 * e (i + 1) * u i 1) := by
            simp only [v, cornerV, mul_assoc]
          _ = 0 := by rw [he_orth hj12, zero_mul]
      simpa only [mul_add, h1, h2, he_idem, he_orth hj12, add_zero] using hL
    · have hL := congrArg (e (i + 2) * ·) hexp
      have h1 : e (i + 2) * (u i 1 * v i 1) = 0 := by
        calc
          e (i + 2) * (u i 1 * v i 1) =
              (e (i + 2) * e (i + 1)) * (φ i 1 * e (i + 2) * v i 1) := by
            simp only [u, cornerU, mul_assoc]
          _ = 0 := by rw [he_orth hj12.symm, zero_mul]
      have h2 : e (i + 2) * (v i 1 * u i 1) = v i 1 * u i 1 := by
        calc
          e (i + 2) * (v i 1 * u i 1) =
              (e (i + 2) * e (i + 2)) * (φ i 1 * e (i + 1) * u i 1) := by
            simp only [v, cornerV, mul_assoc]
          _ = v i 1 * u i 1 := by rw [he_idem]; simp only [v, cornerV, mul_assoc]
      simpa only [mul_add, h1, h2, he_idem, he_orth hj12.symm, zero_add] using hL

private lemma peirce_slot_two_mul_assoc {C A : Type*} [NonAssocRing C] [Ring A]
    (e : Fin 3 → A) (φ : Fin 3 → C → A) (conj : C →+ C)
    (hconj_one : conj 1 = 1)
    (hconj_invol : ∀ a : C, conj (conj a) = a)
    (hconj_mul : ∀ a b : C, conj (a * b) = conj b * conj a)
    (he_idem : ∀ i : Fin 3, e i * e i = e i)
    (he_orth : ∀ {i j : Fin 3}, i ≠ j → e i * e j = 0)
    (hpeirce_self : ∀ (i : Fin 3) (a : C), e i * φ i a = 0)
    (hpeirce_ne : ∀ {i j : Fin 3}, i ≠ j → ∀ a : C, e i * φ j a + φ j a * e i = φ j a)
    (hsq : ∀ i : Fin 3, φ i 1 * φ i 1 = e (i + 1) + e (i + 2))
    (hadj : ∀ (i : Fin 3) (a b : C),
      φ i a * φ (i + 1) b + φ (i + 1) b * φ i a = φ (i + 2) (conj (a * b)))
    (x y z : C) :
    φ 2 (x * y * z) = φ 2 (x * (y * z)) := by
  obtain ⟨hdecomp, hu_mul, hv_mul, huv_one⟩ :=
    peirce_corner_mul_laws e φ conj he_idem he_orth hpeirce_self hpeirce_ne hsq hadj
  set u := cornerU e φ
  set v := cornerV e φ
  have he_v0 : ∀ c : C, e 2 * v 0 c = v 0 c := fun c ↦ by
    change e (0 + 2) * (e (0 + 2) * φ 0 c * e (0 + 1)) = e (0 + 2) * φ 0 c * e (0 + 1)
    rw [← mul_assoc, ← mul_assoc, he_idem]
  have hv1_e : ∀ c : C, v 1 c * e 2 = v 1 c := fun c ↦ by
    change (e (1 + 2) * φ 1 c * e (1 + 1)) * e 2 = e (1 + 2) * φ 1 c * e (1 + 1)
    have h11 : (1 : Fin 3) + 1 = 2 := rfl
    rw [h11, mul_assoc, he_idem]
  have hu0_e : ∀ c : C, u 0 c * e 2 = u 0 c := fun c ↦ by
    change (e (0 + 1) * φ 0 c * e (0 + 2)) * e (0 + 2) = e (0 + 1) * φ 0 c * e (0 + 2)
    rw [mul_assoc, he_idem]
  have he_u1 : ∀ c : C, e 2 * u 1 c = u 1 c := fun c ↦ by
    change e 2 * (e (1 + 1) * φ 1 c * e (1 + 2)) = e (1 + 1) * φ 1 c * e (1 + 2)
    have h11 : (1 : Fin 3) + 1 = 2 := rfl
    rw [h11, ← mul_assoc, ← mul_assoc, he_idem]
  have hu2_mul : ∀ a b : C, u 2 (a * b) = u 2 a * v 2 1 * u 2 b := fun a b ↦ by
    have hv0 : v 0 (conj b) = u 1 1 * u 2 b := by
      have h1 : v 1 1 * v 0 (conj b) = u 2 b := by
        simpa only [zero_add, mul_one, hconj_invol] using hv_mul 0 (conj b) 1
      have h2 := congrArg (u 1 1 * ·) h1
      have h11 : (1 : Fin 3) + 1 = 2 := rfl
      rwa [← mul_assoc, (huv_one 1).1, h11, he_v0] at h2
    have hv1 : v 1 (conj a) = u 2 a * u 0 1 := by
      have h1 : v 1 (conj a) * v 0 1 = u 2 a := by
        simpa only [zero_add, one_mul, hconj_invol] using hv_mul 0 1 (conj a)
      have h2 := congrArg (· * u 0 1) h1
      have h02 : (0 : Fin 3) + 2 = 2 := rfl
      rwa [mul_assoc, (huv_one 0).2, h02, hv1_e] at h2
    have hab : v 1 (conj a) * v 0 (conj b) = u 2 (a * b) := by
      simpa only [zero_add, hconj_mul, hconj_invol] using hv_mul 0 (conj b) (conj a)
    have hu01 : u 0 1 * u 1 1 = v 2 1 := by
      simpa only [zero_add, mul_one, hconj_one] using hu_mul 0 1 1
    calc
      u 2 (a * b) = (u 2 a * u 0 1) * (u 1 1 * u 2 b) := by rw [← hab, hv1, hv0]
      _ = u 2 a * (u 0 1 * u 1 1) * u 2 b := by simp only [mul_assoc]
      _ = u 2 a * v 2 1 * u 2 b := by rw [hu01]
  have hv2_mul : ∀ a b : C, v 2 (a * b) = v 2 b * u 2 1 * v 2 a := fun a b ↦ by
    have hu0 : u 0 (conj b) = v 2 b * v 1 1 := by
      have h1 : u 0 (conj b) * u 1 1 = v 2 b := by
        simpa only [zero_add, mul_one, hconj_invol] using hu_mul 0 (conj b) 1
      have h2 := congrArg (· * v 1 1) h1
      have h11 : (1 : Fin 3) + 1 = 2 := rfl
      rwa [mul_assoc, (huv_one 1).1, h11, hu0_e] at h2
    have hu1 : u 1 (conj a) = v 0 1 * v 2 a := by
      have h1 : u 0 1 * u 1 (conj a) = v 2 a := by
        simpa only [zero_add, one_mul, hconj_invol] using hu_mul 0 1 (conj a)
      have h2 := congrArg (v 0 1 * ·) h1
      have h02 : (0 : Fin 3) + 2 = 2 := rfl
      rwa [← mul_assoc, (huv_one 0).2, h02, he_u1] at h2
    have hab : u 0 (conj b) * u 1 (conj a) = v 2 (a * b) := by
      simpa only [zero_add, hconj_mul, hconj_invol] using hu_mul 0 (conj b) (conj a)
    have hv10 : v 1 1 * v 0 1 = u 2 1 := by
      simpa only [zero_add, mul_one, hconj_one] using hv_mul 0 1 1
    calc
      v 2 (a * b) = (v 2 b * v 1 1) * (v 0 1 * v 2 a) := by rw [← hab, hu0, hu1]
      _ = v 2 b * (v 1 1 * v 0 1) * v 2 a := by simp only [mul_assoc]
      _ = v 2 b * u 2 1 * v 2 a := by rw [hv10]
  rw [hdecomp 2 (x * y * z), hdecomp 2 (x * (y * z)), hu2_mul, hu2_mul, hu2_mul, hu2_mul,
    hv2_mul, hv2_mul, hv2_mul, hv2_mul]
  simp only [mul_assoc]

/-- **Albert's Hermitian matrix-unit exceptionality criterion (1934)**: let `J` be a commutative
nonassociative ring equipped with three pairwise orthogonal idempotents `E : Fin 3 → J` and three
additive Peirce embeddings `F : Fin 3 → C →+ J` from a unital nonassociative ring `C` carrying an
anti-automorphism involution `conj : C →+ C` (`conj 1 = 1`, `conj (conj a) = a`,
`conj (a * b) = conj b * conj a`), such that:
- `E i * E j = if i = j then E i else 0`,
- `(2 : ℕ) • (E i * F j a) = if i = j then 0 else F j a`,
- `F i 1 * F i 1 = E (i + 1) + E (i + 2)`,
- `(2 : ℕ) • (F i a * F (i + 1) b) = F (i + 2) (conj (a * b))`, and
- `∃ x y z : C, F 2 ((x * y) * z - x * (y * z)) ≠ 0`.

Then for every associative unital ring `A` with `Invertible (2 : A)`, no non-unital ring
homomorphism `f : J →ₙ+* Aˢʸᵐ` is injective. -/
theorem not_injective_nonUnitalRingHom_symAlg_of_peirceFrame
    {J C A : Type*} [NonUnitalNonAssocCommRing J] [NonAssocRing C] [Ring A] [Invertible (2 : A)]
    (E : Fin 3 → J) (F : Fin 3 → C →+ J) (conj : C →+ C)
    (hconj_one : conj 1 = 1)
    (hconj_invol : ∀ a : C, conj (conj a) = a)
    (hconj_mul : ∀ a b : C, conj (a * b) = conj b * conj a)
    (hE : ∀ i j : Fin 3, E i * E j = if i = j then E i else 0)
    (hEF : ∀ (i j : Fin 3) (a : C), (2 : ℕ) • (E i * F j a) = if i = j then 0 else F j a)
    (hFF_one : ∀ i : Fin 3, F i 1 * F i 1 = E (i + 1) + E (i + 2))
    (hFF_adj : ∀ (i : Fin 3) (a b : C),
      (2 : ℕ) • (F i a * F (i + 1) b) = F (i + 2) (conj (a * b)))
    (hnonassoc : ∃ x y z : C, F 2 (x * y * z - x * (y * z)) ≠ 0)
    (f : J →ₙ+* Aˢʸᵐ) :
    ¬ Function.Injective f := by
  intro hf
  let e : Fin 3 → A := fun i ↦ SymAlg.unsym (f (E i))
  let φ : Fin 3 → C → A := fun j a ↦ SymAlg.unsym (f (F j a))
  have hf_two : ∀ x y : J, SymAlg.unsym (f ((2 : ℕ) • (x * y))) =
      SymAlg.unsym (f x) * SymAlg.unsym (f y) + SymAlg.unsym (f y) * SymAlg.unsym (f x) := by
    intro x y
    rw [map_nsmul, two_nsmul, SymAlg.unsym_add, ← two_mul, map_mul, SymAlg.unsym_mul,
      ← mul_assoc, mul_invOf_self, one_mul]
  have he_idem_sym : ∀ i : Fin 3, f (E i) * f (E i) = f (E i) := fun i ↦ by
    rw [← map_mul, hE i i, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have he_idem : ∀ i : Fin 3, e i * e i = e i :=
    fun i ↦ idempotent_of_symAlg_idempotent (he_idem_sym i)
  have he_orth : ∀ {i j : Fin 3}, i ≠ j → e i * e j = 0 := fun {i j} hij ↦ by
    refine (mul_eq_zero_of_symAlg_orthog_idempotent (he_idem_sym i) ?_).1
    rw [← map_mul, hE i j, ite_eq_right_iff.mpr fun h ↦ (hij h).elim, map_zero]
  have hpeirce_self : ∀ (i : Fin 3) (a : C), e i * φ i a = 0 := fun i a ↦ by
    refine (peirce_zero_of_two_nsmul_mul_eq_zero (he_idem_sym i) ?_).1
    rw [← map_mul, ← map_nsmul, hEF i i a, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, map_zero]
  have hpeirce_ne : ∀ {i j : Fin 3}, i ≠ j → ∀ a : C, e i * φ j a + φ j a * e i = φ j a :=
    fun {i j} hij a ↦ by
      refine (peirce_half_of_two_nsmul_mul_eq_self (he_idem_sym i) ?_).1
      rw [← map_mul, ← map_nsmul, hEF i j a, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
  have hsq : ∀ i : Fin 3, φ i 1 * φ i 1 = e (i + 1) + e (i + 2) := fun i ↦ by
    simpa only [map_mul, SymAlg.unsym_mul_self, map_add, SymAlg.unsym_add] using
      congrArg (fun x ↦ SymAlg.unsym (f x)) (hFF_one i)
  have hadj : ∀ (i : Fin 3) (a b : C),
      φ i a * φ (i + 1) b + φ (i + 1) b * φ i a = φ (i + 2) (conj (a * b)) := fun i a b ↦ by
    simpa only [hf_two] using congrArg (fun x ↦ SymAlg.unsym (f x)) (hFF_adj i a b)
  obtain ⟨x, y, z, hxyz⟩ := hnonassoc
  have hphi_eq : φ 2 (x * y * z) = φ 2 (x * (y * z)) :=
    peirce_slot_two_mul_assoc e φ conj hconj_one hconj_invol hconj_mul
      he_idem he_orth hpeirce_self hpeirce_ne hsq hadj x y z
  have hf_eq : f (F 2 (x * y * z - x * (y * z))) = f 0 := by
    apply SymAlg.unsym_injective
    rw [map_sub, map_sub, SymAlg.unsym_sub, map_zero, SymAlg.unsym_zero]
    exact sub_eq_zero.mpr hphi_eq
  exact hxyz (hf hf_eq)

/-- Any commutative nonassociative ring `J` carrying a `3 × 3` Hermitian Peirce frame over a unital
nonassociative ring `C` with anti-automorphism involution whose `2`-slot detects a nonzero
associator is an exceptional Jordan algebra (`¬ IsSpecialJordan J`). -/
theorem not_isSpecialJordan_of_peirceFrame
    {J : Type u} {C : Type*} [NonUnitalNonAssocCommRing J] [NonAssocRing C]
    (E : Fin 3 → J) (F : Fin 3 → C →+ J) (conj : C →+ C)
    (hconj_one : conj 1 = 1)
    (hconj_invol : ∀ a : C, conj (conj a) = a)
    (hconj_mul : ∀ a b : C, conj (a * b) = conj b * conj a)
    (hE : ∀ i j : Fin 3, E i * E j = if i = j then E i else 0)
    (hEF : ∀ (i j : Fin 3) (a : C), (2 : ℕ) • (E i * F j a) = if i = j then 0 else F j a)
    (hFF_one : ∀ i : Fin 3, F i 1 * F i 1 = E (i + 1) + E (i + 2))
    (hFF_adj : ∀ (i : Fin 3) (a b : C),
      (2 : ℕ) • (F i a * F (i + 1) b) = F (i + 2) (conj (a * b)))
    (hnonassoc : ∃ x y z : C, F 2 (x * y * z - x * (y * z)) ≠ 0) :
    ¬ IsSpecialJordan J := by
  rintro ⟨A, instR, instI, f, hf⟩
  exact not_injective_nonUnitalRingHom_symAlg_of_peirceFrame
    E F conj hconj_one hconj_invol hconj_mul hE hEF hFF_one hFF_adj hnonassoc f hf

end AlbertObstruction

end CommJordan

/-! ### 3. Split Albert algebra exceptionality -/

namespace AlbertAlgebra

open TauCeti.AlbertAlgebra
open TauCeti (Octonion)

private def offDiagSingleAddMonoidHom (R : Type*) [AddCommMonoid R] (j : Fin 3) :
    Octonion R →+ TauCeti.AlbertAlgebra R where
  toFun := offDiagSingle j
  map_zero' := offDiagSingle_zero j
  map_add' := offDiagSingle_add j

private lemma offDiagSingleAddMonoidHom_apply {R : Type*} [AddCommMonoid R] (j : Fin 3)
    (a : Octonion R) : offDiagSingleAddMonoidHom R j a = offDiagSingle j a := rfl

/-- **Albert's 1934 exceptionality theorem for `TauCeti.AlbertAlgebra R`**: over any nontrivial
commutative ring `R` in which `2` is invertible, no non-unital ring homomorphism
`f : TauCeti.AlbertAlgebra R →ₙ+* Aˢʸᵐ` into the symmetrization of an associative ring `A` with
`Invertible (2 : A)` is injective. -/
theorem not_injective_nonUnitalRingHom_symAlg {R A : Type*} [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] [Ring A] [Invertible (2 : A)] (f : TauCeti.AlbertAlgebra R →ₙ+* Aˢʸᵐ) :
    ¬ Function.Injective f := by
  refine CommJordan.not_injective_nonUnitalRingHom_symAlg_of_peirceFrame
    (diagIdempotent R) (offDiagSingleAddMonoidHom R) Octonion.conj.toAddMonoidHom
    Octonion.conj_one Octonion.conj_conj Octonion.conj_mul
    diagIdempotent_mul_diagIdempotent ?_ ?_ ?_ ?_ f
  · intro i j a
    rw [offDiagSingleAddMonoidHom_apply, diagIdempotent_mul_offDiagSingle]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, ite_eq_right_iff.mpr fun h ↦ (hij h).elim,
        ← Nat.cast_smul_eq_nsmul R, Nat.cast_two, smul_smul, mul_invOf_self, one_smul]
  · intro i
    have h1 : QuadraticMap.associated (Octonion.normQuadraticForm R) (1 : Octonion R) 1 = 1 := by
      rw [QuadraticMap.associated_eq_self_apply, Octonion.normQuadraticForm_apply,
        Octonion.norm_one]
    rw [offDiagSingleAddMonoidHom_apply, offDiagSingle_mul_offDiagSingle, h1, one_smul]
  · intro i a b
    simp only [offDiagSingleAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
      offDiagSingle_mul_offDiagSingle_add_one, ← Nat.cast_smul_eq_nsmul R, Nat.cast_two,
      smul_smul, mul_invOf_self, one_smul]
  · let x : Octonion R := ⟨0, 0, ![1, 0, 0], 0⟩
    let y : Octonion R := ⟨0, 0, 0, ![1, 0, 0]⟩
    let z : Octonion R := ⟨0, 0, ![0, 1, 0], 0⟩
    refine ⟨x, y, z, fun h ↦ ?_⟩
    have hv := congrArg (fun W : TauCeti.AlbertAlgebra R ↦ (W.offDiag 2).v 1) h
    simp only [x, y, z, offDiagSingleAddMonoidHom_apply, offDiagSingle_offDiag, Pi.single_eq_same,
      zero_offDiag, Pi.zero_apply, Octonion.zero_v, Octonion.sub_v, Pi.sub_apply, Octonion.mul_v,
      Octonion.mul_a, Octonion.mul_b, Octonion.mul_w, mul_zero, Matrix.dotProduct_cons,
      Matrix.head_cons, Matrix.tail_cons, Matrix.dotProduct_of_isEmpty, mul_one, add_zero,
      zero_add, one_smul, zero_smul, smul_zero, LinearMap.zero_apply, map_zero, sub_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero] at hv
    exact one_ne_zero hv

/-- **The split Albert algebra is exceptional**: over any nontrivial commutative ring `R` in which
`2` is invertible, `¬ CommJordan.IsSpecialJordan (TauCeti.AlbertAlgebra R)`. -/
theorem not_isSpecialJordan (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)] :
    ¬ CommJordan.IsSpecialJordan (TauCeti.AlbertAlgebra R) := by
  rintro ⟨A, instR, instI, f, hf⟩
  exact not_injective_nonUnitalRingHom_symAlg f hf

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)` and any associative ring `A`
with `Invertible (2 : A)`, `TauCeti.AlbertAlgebra R` is not ring-isomorphic to `Aˢʸᵐ`. -/
instance instIsEmptyRingEquivSymAlg (R A : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)]
    [Ring A] [Invertible (2 : A)] :
    IsEmpty (TauCeti.AlbertAlgebra R ≃+* Aˢʸᵐ) :=
  ⟨fun e ↦ not_injective_nonUnitalRingHom_symAlg e.toRingHom.toNonUnitalRingHom e.injective⟩

end AlbertAlgebra

/-! ### 4. Compact Albert algebra exceptionality -/

namespace CompactAlbertAlgebra

open TauCeti.CompactAlbertAlgebra
open TauCeti (CayleyDickson)

private def offDiagSingleAddMonoidHom (R : Type*) [CommRing R] (j : Fin 3) :
    CayleyDickson ℍ[R] →+ TauCeti.CompactAlbertAlgebra R where
  toFun := offDiagSingle j
  map_zero' := offDiagSingle_zero j
  map_add' := offDiagSingle_add j

private lemma offDiagSingleAddMonoidHom_apply {R : Type*} [CommRing R] (j : Fin 3)
    (a : CayleyDickson ℍ[R]) : offDiagSingleAddMonoidHom R j a = offDiagSingle j a := rfl

/-- **Albert's 1934 exceptionality theorem for `TauCeti.CompactAlbertAlgebra R`**: over any
nontrivial commutative ring `R` in which `2` is invertible, no non-unital ring homomorphism
`f : TauCeti.CompactAlbertAlgebra R →ₙ+* Aˢʸᵐ` into the symmetrization of an associative ring `A`
with `Invertible (2 : A)` is injective. -/
theorem not_injective_nonUnitalRingHom_symAlg {R A : Type*} [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] [Ring A] [Invertible (2 : A)]
    (f : TauCeti.CompactAlbertAlgebra R →ₙ+* Aˢʸᵐ) :
    ¬ Function.Injective f := by
  let conjHom : CayleyDickson ℍ[R] →+ CayleyDickson ℍ[R] :=
    (starAddEquiv : CayleyDickson ℍ[R] ≃+ CayleyDickson ℍ[R]).toAddMonoidHom
  refine CommJordan.not_injective_nonUnitalRingHom_symAlg_of_peirceFrame
    (diagIdempotent R) (offDiagSingleAddMonoidHom R) conjHom
    (by simp [conjHom]) star_star star_mul
    diagIdempotent_mul_diagIdempotent ?_ ?_ ?_ ?_ f
  · intro i j a
    rw [offDiagSingleAddMonoidHom_apply, diagIdempotent_mul_offDiagSingle]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, ite_eq_right_iff.mpr fun h ↦ (hij h).elim,
        ← Nat.cast_smul_eq_nsmul R, Nat.cast_two, smul_smul, mul_invOf_self, one_smul]
  · intro i
    rw [offDiagSingleAddMonoidHom_apply, offDiagSingle_mul_offDiagSingle, star_one, mul_one,
      CayleyDickson.trace_one, invOf_mul_self, one_smul]
  · intro i a b
    simp only [conjHom, offDiagSingleAddMonoidHom_apply, AddEquiv.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, starAddEquiv_apply, offDiagSingle_mul_offDiagSingle_add_one,
      ← Nat.cast_smul_eq_nsmul R, Nat.cast_two, smul_smul, mul_invOf_self, one_smul]
  · let x : CayleyDickson ℍ[R] := ⟨⟨0, 1, 0, 0⟩, 0⟩
    let y : CayleyDickson ℍ[R] := ⟨⟨0, 0, 1, 0⟩, 0⟩
    let z : CayleyDickson ℍ[R] := ⟨0, 1⟩
    refine ⟨x, y, z, fun h ↦ ?_⟩
    have hk := congrArg (fun W : TauCeti.CompactAlbertAlgebra R ↦ (W.offDiag 2).snd.imK) h
    simp only [x, y, z, offDiagSingleAddMonoidHom_apply, offDiagSingle_offDiag, Pi.single_eq_same,
      zero_offDiag, Pi.zero_apply, CayleyDickson.zero_snd, Quaternion.imK_zero,
      CayleyDickson.sub_snd, Quaternion.imK_sub, CayleyDickson.mul_fst, CayleyDickson.mul_snd,
      star_zero, mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul,
      QuaternionAlgebra.star_mk, Quaternion.imK_mul, mul_one, neg_zero] at hk
    have h2 : (2 : R) = 0 := by linear_combination hk - (one_add_one_eq_two (R := R))
    have h1 : (1 : R) = 0 := by linear_combination -mul_invOf_self (2 : R) + ⅟(2 : R) * h2
    exact one_ne_zero h1

/-- **The compact Albert algebra is exceptional**: over any nontrivial commutative ring `R` in
which `2` is invertible, `¬ CommJordan.IsSpecialJordan (TauCeti.CompactAlbertAlgebra R)`. -/
theorem not_isSpecialJordan (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)] :
    ¬ CommJordan.IsSpecialJordan (TauCeti.CompactAlbertAlgebra R) := by
  rintro ⟨A, instR, instI, f, hf⟩
  exact not_injective_nonUnitalRingHom_symAlg f hf

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)` and any associative ring `A`
with `Invertible (2 : A)`, `TauCeti.CompactAlbertAlgebra R` is not ring-isomorphic to `Aˢʸᵐ`. -/
instance instIsEmptyRingEquivSymAlg (R A : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)]
    [Ring A] [Invertible (2 : A)] :
    IsEmpty (TauCeti.CompactAlbertAlgebra R ≃+* Aˢʸᵐ) :=
  ⟨fun e ↦ not_injective_nonUnitalRingHom_symAlg e.toRingHom.toNonUnitalRingHom e.injective⟩

end CompactAlbertAlgebra

end
