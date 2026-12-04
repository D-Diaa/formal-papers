/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.Ring

/-!
# Torus Eigenbasis of the Modular Group Algebra `K[K^s]`

This module establishes the algebraic foundation for Quillen's Lemma 11 (Annals of Mathematics
96 (1972), Section 11): for a finite field `K` of prime characteristic `p = ringChar K` and
cardinality `p ^ m`, we construct a `Kˣ`-eigenbasis of the modular group algebra `K[K^s]`
consisting of truncated-polynomial monomials in `s * m` eigenvectors `y_{a,j}` with
`y_{a,j} ^ p = 0` and `t · y_{a,j} = t^{p^j} y_{a,j}`.

## Main results

* `baseP_digitSum_ge_of_dvd`: any nonzero tuple `c : Fin m → ℕ` whose base-`p` value
  `∑ j, c j * p ^ j` is divisible by `p ^ m - 1` satisfies `(p - 1) * m ≤ ∑ j, c j`.
* `mulAddHom`: the scalar multiplication automorphism `v ↦ t • v` of `Multiplicative (Fin s → K)`.
* `pow_ringChar_eq_zero_of_augHom_eq_zero`: every element `z` of the augmentation ideal of
  `K[K^s]` satisfies `z ^ p = 0`.
* `koszulElem`, `koszulMonom`, `koszulMonomBasis`: the `Kˣ`-eigenvectors of `K[K^s]` and the
  resulting monomial `K`-basis `{∏ y_i^{f i} : 0 ≤ f i < p}` of `K[K^s]`.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) 96 (1972), 552–586, Section 11 (Lemma 11).
-/

public section

noncomputable section

open scoped MonoidAlgebra

namespace PaperLib.Algebra.KTheory.QuillenFiniteField.AdditiveGroupAlgebra

/-! ## 1. Base-`p` Digit-Sum Lower Bound -/

section DigitSum

private lemma sum_mul_pow_eq_pow_sub_one {p m : ℕ} (hp : 2 ≤ p) :
    ∑ j : Fin m, (p - 1) * p ^ (j : ℕ) = p ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
    have h2 : p ^ (m + 1) = p ^ m + (p - 1) * p ^ m := by
      rw [pow_succ']
      calc p * p ^ m = (1 + (p - 1)) * p ^ m := by
            congr 1
            omega
        _ = p ^ m + (p - 1) * p ^ m := by rw [add_mul, one_mul]
    omega

private lemma sum_pair_decomp {m : ℕ} {j₀ j₁ : Fin m} (hjne : j₁ ≠ j₀) (f : Fin m → ℕ) :
    ∑ j : Fin m, f j =
      (∑ j ∈ (Finset.univ.erase j₀).erase j₁, f j) + f j₀ + f j₁ := by
  have h1 : j₁ ∈ Finset.univ.erase j₀ := Finset.mem_erase.2 ⟨hjne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ← Finset.add_sum_erase _ _ h1]
  omega

/-- **Base-`p` digit-sum lower bound**: if `p ≥ 2`, `m ≥ 1`, and a nonzero tuple `c : Fin m → ℕ`
satisfies `(p ^ m - 1) ∣ ∑ j : Fin m, c j * p ^ (j : ℕ)`, then `(p - 1) * m ≤ ∑ j, c j`. -/
theorem baseP_digitSum_ge_of_dvd {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (c : Fin m → ℕ)
    (hpos : 0 < ∑ j : Fin m, c j)
    (hdvd : p ^ m - 1 ∣ ∑ j : Fin m, c j * p ^ (j : ℕ)) :
    (p - 1) * m ≤ ∑ j : Fin m, c j := by
  generalize hS : ∑ j : Fin m, c j = S
  induction S using Nat.strong_induction_on generalizing c with
  | _ S ih =>
    by_cases hex : ∃ j₀ : Fin m, p ≤ c j₀
    · obtain ⟨j₀, hj₀⟩ := hex
      by_cases hm1 : m = 1
      · subst hm1
        have hle : p ≤ ∑ j : Fin 1, c j := by
          rw [Fin.sum_univ_one]
          rwa [Fin.eq_zero j₀] at hj₀
        omega
      · let j₁ : Fin m := ⟨(j₀.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
        have hjne : j₁ ≠ j₀ := fun h ↦ by
          have hv : (j₀.1 + 1) % m = j₀.1 := congrArg Fin.val h
          by_cases hlt : j₀.1 + 1 < m
          · rw [Nat.mod_eq_of_lt hlt] at hv
            omega
          · rw [show j₀.1 + 1 = m by omega, Nat.mod_self] at hv
            omega
        let c' : Fin m → ℕ := fun j ↦
          if j = j₀ then c j₀ - p else if j = j₁ then c j₁ + 1 else c j
        have hrest_c : ∀ g : Fin m → ℕ → ℕ,
            ∑ j ∈ (Finset.univ.erase j₀).erase j₁, g j (c' j) =
              ∑ j ∈ (Finset.univ.erase j₀).erase j₁, g j (c j) := fun g ↦
          Finset.sum_congr rfl fun j hj ↦ by
            have hne1 : j ≠ j₁ := (Finset.mem_erase.1 hj).1
            have hne0 : j ≠ j₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
            simp [c', hne0, hne1]
        have hsum_c' : ∑ j : Fin m, c' j + p = ∑ j : Fin m, c j + 1 := by
          rw [sum_pair_decomp hjne c', sum_pair_decomp hjne c, hrest_c (fun _ v ↦ v)]
          simp only [c', ↓reduceIte, hjne]
          omega
        have hpos' : 0 < ∑ j : Fin m, c' j := by
          have hle := Finset.single_le_sum (f := c') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₁)
          have hval : c' j₁ = c j₁ + 1 := by simp [c', hjne]
          omega
        have hdvd' : p ^ m - 1 ∣ ∑ j : Fin m, c' j * p ^ (j : ℕ) := by
          have hwc' : ∑ j : Fin m, c' j * p ^ (j : ℕ) =
              (∑ j ∈ (Finset.univ.erase j₀).erase j₁, c j * p ^ (j : ℕ)) +
                (c j₀ - p) * p ^ j₀.1 + (c j₁ + 1) * p ^ j₁.1 := by
            rw [sum_pair_decomp hjne (fun j ↦ c' j * p ^ (j : ℕ)),
              hrest_c (fun j v ↦ v * p ^ (j : ℕ))]
            simp only [c', ↓reduceIte, hjne]
          have hwc := sum_pair_decomp hjne (fun j ↦ c j * p ^ (j : ℕ))
          by_cases hlt : j₀.1 + 1 < m
          · have hj1v : j₁.1 = j₀.1 + 1 := Nat.mod_eq_of_lt hlt
            have heq : ∑ j : Fin m, c' j * p ^ (j : ℕ) = ∑ j : Fin m, c j * p ^ (j : ℕ) := by
              rw [hwc', hwc, hj1v, pow_succ', Nat.sub_mul, add_mul, one_mul]
              have hle : p * p ^ j₀.1 ≤ c j₀ * p ^ j₀.1 := Nat.mul_le_mul_right _ hj₀
              omega
            rwa [heq]
          · have hlast : j₀.1 + 1 = m := by omega
            have hj1v : j₁.1 = 0 := by
              change (j₀.1 + 1) % m = 0
              rw [hlast, Nat.mod_self]
            have hdiff : ∑ j : Fin m, c' j * p ^ (j : ℕ) + (p ^ m - 1) =
                ∑ j : Fin m, c j * p ^ (j : ℕ) := by
              rw [hwc', hwc, hj1v, pow_zero, Nat.sub_mul, add_mul, one_mul]
              have hpm : p * p ^ j₀.1 = p ^ m := by rw [← pow_succ', hlast]
              have hle : p ^ m ≤ c j₀ * p ^ j₀.1 := hpm ▸ Nat.mul_le_mul_right _ hj₀
              have h1pm : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
              omega
            exact (Nat.dvd_add_left (dvd_refl _)).1 (hdiff.symm ▸ hdvd)
        have hih := ih (∑ j, c' j) (by omega) c' hpos' hdvd' rfl
        omega
    · push Not at hex
      have hle_j : ∀ j : Fin m, c j ≤ p - 1 := fun j ↦ Nat.le_sub_one_of_lt (hex j)
      have hsum_le : ∑ j : Fin m, c j * p ^ (j : ℕ) ≤ ∑ j : Fin m, (p - 1) * p ^ (j : ℕ) :=
        Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (hle_j j)
      rw [sum_mul_pow_eq_pow_sub_one hp] at hsum_le
      have hw_pos : 0 < ∑ j : Fin m, c j * p ^ (j : ℕ) := by
        obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
        exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hj) (pow_pos (by omega) _))
          (Finset.single_le_sum (f := fun i : Fin m ↦ c i * p ^ (i : ℕ))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      have heq : ∑ j : Fin m, c j * p ^ (j : ℕ) = ∑ j : Fin m, (p - 1) * p ^ (j : ℕ) := by
        rw [sum_mul_pow_eq_pow_sub_one hp]
        exact le_antisymm hsum_le (Nat.le_of_dvd hw_pos hdvd)
      have hall := (Finset.sum_eq_sum_iff_of_le fun j _ ↦
        Nat.mul_le_mul_right _ (hle_j j)).1 heq
      have hcj : ∀ j : Fin m, c j = p - 1 := fun j ↦
        Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) _) (hall j (Finset.mem_univ j))
      rw [← hS]
      simp [hcj, mul_comm]

end DigitSum

/-! ## 2. Modular Group Algebra `K[K^s]` and Augmentation Ideal -/

section GroupAlgebra

/-- Multiplicative scaling automorphism `v ↦ t • v` on `Multiplicative (Fin s → K)`. -/
def mulAddHom {K : Type} [Field K] (s : ℕ) (t : Kˣ) :
    Multiplicative (Fin s → K) →* Multiplicative (Fin s → K) where
  toFun g := Multiplicative.ofAdd ((t : K) • Multiplicative.toAdd g)
  map_one' := by simp
  map_mul' g h := by
    simp [toAdd_mul, smul_add, ofAdd_add]

@[simp]
theorem mulAddHom_apply {K : Type} [Field K] (s : ℕ) (t : Kˣ) (v : Fin s → K) :
    mulAddHom s t (Multiplicative.ofAdd v) = Multiplicative.ofAdd ((t : K) • v) := by
  rfl

/-- The characteristic of a finite field is prime. -/
theorem ringChar_prime_of_finiteField (F : Type*) [Field F] [Finite F] :
    (ringChar F).Prime := by
  obtain ⟨p, hp⟩ := CharP.exists F
  rw [ringChar.eq F p]
  refine (CharP.char_is_prime_or_zero F p).resolve_right fun h0 ↦ ?_
  subst h0
  have : CharZero F := CharP.charP_to_charZero F
  exact (not_finite_iff_infinite.2 (Infinite.of_injective _ (Nat.cast_injective (R := F))))
    inferInstance

/-- Additive induction principle for elements of a monoid algebra `K[G]`. -/
@[elab_as_elim]
theorem monoidAlgebra_induction {K : Type} [Field K] {G : Type} [Monoid G]
    {P : MonoidAlgebra K G → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsingle : ∀ g r, P (MonoidAlgebra.single g r)) (a : MonoidAlgebra K G) : P a := by
  classical
  rw [← a.sum_coeff_single]
  exact Finsupp.induction a.coeff (by simpa using h0) fun g r f _ _ ih ↦ by
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp),
      Finsupp.sum_single_index (by simp)]
    exact hadd _ _ (hsingle g r) ih

private def coeffLinearEquiv {K : Type} [Field K] (s : ℕ) :
    MonoidAlgebra K (Multiplicative (Fin s → K)) ≃ₗ[K] (Multiplicative (Fin s → K) →₀ K) :=
  { MonoidAlgebra.coeffAddEquiv with map_smul' := fun r x ↦ MonoidAlgebra.coeff_smul r x }

/-- The augmentation `K`-algebra homomorphism `K[K^s] → K`. -/
def augHom {K : Type} [Field K] (s : ℕ) :
    MonoidAlgebra K (Multiplicative (Fin s → K)) →ₐ[K] K :=
  MonoidAlgebra.lift K K (Multiplicative (Fin s → K)) (1 : Multiplicative (Fin s → K) →* K)

@[simp]
theorem augHom_single {K : Type} [Field K] (s : ℕ) (g : Multiplicative (Fin s → K)) (r : K) :
    augHom (K := K) s (MonoidAlgebra.single g r) = r := by
  simp [augHom, MonoidAlgebra.lift_single]

/-- The `K`-algebra automorphism of `K[K^s]` induced by scalar multiplication by `t ∈ Kˣ`. -/
def mulAlgHom {K : Type} [Field K] (s : ℕ) (t : Kˣ) :
    MonoidAlgebra K (Multiplicative (Fin s → K)) →ₐ[K]
      MonoidAlgebra K (Multiplicative (Fin s → K)) :=
  MonoidAlgebra.mapDomainAlgHom K K (mulAddHom s t)

@[simp]
theorem mulAlgHom_single {K : Type} [Field K] (s : ℕ) (t : Kˣ)
    (g : Multiplicative (Fin s → K)) (r : K) :
    mulAlgHom (K := K) s t (MonoidAlgebra.single g r) =
      MonoidAlgebra.single (mulAddHom s t g) r := by
  simp [mulAlgHom, MonoidAlgebra.mapDomainAlgHom_apply]

/-- Every element of the augmentation ideal of `K[K^s]` has `p`-th power equal to zero, where
`p = ringChar K`. -/
theorem pow_ringChar_eq_zero_of_augHom_eq_zero {K : Type} [Field K] [Finite K] (s : ℕ)
    {z : MonoidAlgebra K (Multiplicative (Fin s → K))} (hz : augHom (K := K) s z = 0) :
    z ^ ringChar K = 0 := by
  classical
  have hp : (ringChar K).Prime := ringChar_prime_of_finiteField K
  have : Fact (ringChar K).Prime := ⟨hp⟩
  have : CharP (MonoidAlgebra K (Multiplicative (Fin s → K))) (ringChar K) :=
    charP_of_injective_algebraMap (algebraMap K _).injective (ringChar K)
  have hsupp : z = ∑ g ∈ z.coeff.support, MonoidAlgebra.single g (z.coeff g) := by
    simpa [Finsupp.sum] using z.sum_coeff_single.symm
  have hgp : ∀ g : Multiplicative (Fin s → K), g ^ ringChar K = 1 := fun g ↦
    Multiplicative.toAdd.injective (by
      rw [toAdd_pow, toAdd_one]
      ext i
      simp [CharP.cast_eq_zero])
  have haug : ∑ g ∈ z.coeff.support, z.coeff g = 0 := by
    have h1 := congrArg (augHom (K := K) s) hsupp
    rw [hz, map_sum] at h1
    simpa using h1.symm
  rw [hsupp, sum_pow_char]
  calc ∑ g ∈ z.coeff.support, (MonoidAlgebra.single g (z.coeff g)) ^ ringChar K
      = ∑ g ∈ z.coeff.support, MonoidAlgebra.single (1 : Multiplicative (Fin s → K))
          (z.coeff g ^ ringChar K) :=
        Finset.sum_congr rfl fun g _ ↦ by rw [MonoidAlgebra.single_pow, hgp g]
    _ = MonoidAlgebra.single (1 : Multiplicative (Fin s → K))
          ((∑ g ∈ z.coeff.support, z.coeff g) ^ ringChar K) := by
        rw [sum_pow_char]
        exact (map_sum (MonoidAlgebra.singleAddHom (1 : Multiplicative (Fin s → K))) _ _).symm
    _ = 0 := by rw [haug, zero_pow hp.ne_zero, MonoidAlgebra.single_zero]

end GroupAlgebra

/-! ## 3. Torus Eigenvectors and Truncated-Polynomial Monomial Basis -/

section Eigenbasis

private def unitsFinset (K : Type) [Field K] [Fintype K] : Finset Kˣ :=
  @Finset.univ Kˣ (Fintype.ofFinite Kˣ)

private lemma unitsFinset_eq_univ {K : Type} [Field K] [Fintype K] [DecidableEq K] :
    unitsFinset K = Finset.univ := by
  unfold unitsFinset
  congr 1
  exact Subsingleton.elim _ _

/-- The `Kˣ`-eigenvector `y_{a,j} = ∑_{x ∈ Kˣ} x^{-p^j} ([e_a(x)] - 1)` in `K[K^s]`. -/
def eigenElem {K : Type} [Field K] [Fintype K] (s m : ℕ) (α : Fin s × Fin m) :
    MonoidAlgebra K (Multiplicative (Fin s → K)) :=
  ∑ x ∈ unitsFinset K, ((x : K) ^ (ringChar K ^ α.2.1))⁻¹ •
    (MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single α.1 (x : K))) (1 : K) - 1)

@[simp]
theorem augHom_eigenElem {K : Type} [Field K] [Fintype K] (s m : ℕ) (α : Fin s × Fin m) :
    augHom (K := K) s (eigenElem (K := K) s m α) = 0 := by
  simp [eigenElem, map_sum, map_smul, map_sub]

/-- Each eigenvector `y_{a,j}` lies in the augmentation ideal and therefore satisfies
`y_{a,j} ^ p = 0`. -/
theorem eigenElem_pow_char {K : Type} [Field K] [Fintype K] (s m : ℕ) (α : Fin s × Fin m) :
    eigenElem (K := K) s m α ^ ringChar K = 0 :=
  pow_ringChar_eq_zero_of_augHom_eq_zero s (augHom_eigenElem s m α)

/-- Scaling by `t ∈ Kˣ` acts on `eigenElem s m (a, j)` with eigenvalue `t^{p^j}`. -/
theorem mulAlgHom_eigenElem {K : Type} [Field K] [Fintype K] (s m : ℕ) (t : Kˣ)
    (α : Fin s × Fin m) :
    mulAlgHom (K := K) s t (eigenElem (K := K) s m α) =
      (t : K) ^ (ringChar K ^ α.2.1) • eigenElem (K := K) s m α := by
  classical
  unfold eigenElem
  rw [unitsFinset_eq_univ, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun x ↦ ?_
  rw [map_smul, map_sub, mulAlgHom_single, map_one, mulAddHom_apply]
  change ((x : K) ^ (ringChar K ^ α.2.1))⁻¹ •
      (MonoidAlgebra.single (Multiplicative.ofAdd ((t : K) • Pi.single α.1 (x : K))) (1 : K) - 1) =
    (t : K) ^ (ringChar K ^ α.2.1) • (((t * x : Kˣ) : K) ^ (ringChar K ^ α.2.1))⁻¹ •
      (MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single α.1 ((t * x : Kˣ) : K))) (1 : K) - 1)
  have hpi : (t : K) • Pi.single (M := fun _ : Fin s ↦ K) α.1 (x : K) =
      Pi.single α.1 ((t * x : Kˣ) : K) := by
    ext j
    by_cases h : j = α.1
    · subst h
      simp [smul_eq_mul]
    · simp [Pi.single_eq_of_ne h]
  rw [hpi, smul_smul]
  congr 1
  have ht : (t : K) ^ ringChar K ^ α.2.1 ≠ 0 := pow_ne_zero _ (Units.ne_zero t)
  rw [Units.val_mul, mul_pow, mul_inv]
  field_simp [ht]

private def derivMap {K : Type} [Field K] (s : ℕ) (a : Fin s) (j : ℕ) :
    MonoidAlgebra K (Multiplicative (Fin s → K)) →ₗ[K] K :=
  (Finsupp.linearCombination K fun g : Multiplicative (Fin s → K) ↦
    (Multiplicative.toAdd g a) ^ (ringChar K ^ j)).comp (coeffLinearEquiv (K := K) s).toLinearMap

@[simp]
private lemma derivMap_single {K : Type} [Field K] (s : ℕ) (a : Fin s) (j : ℕ)
    (g : Multiplicative (Fin s → K)) (r : K) :
    derivMap (K := K) s a j (MonoidAlgebra.single g r) =
      r * (Multiplicative.toAdd g a) ^ (ringChar K ^ j) := by
  simp [derivMap, coeffLinearEquiv, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, smul_eq_mul]

private lemma derivMap_mul {K : Type} [Field K] [Finite K] (s : ℕ) (a : Fin s) (j : ℕ)
    (z₁ z₂ : MonoidAlgebra K (Multiplicative (Fin s → K))) :
    derivMap (K := K) s a j (z₁ * z₂) =
      derivMap (K := K) s a j z₁ * augHom (K := K) s z₂ +
        augHom (K := K) s z₁ * derivMap (K := K) s a j z₂ := by
  have hp : (ringChar K).Prime := ringChar_prime_of_finiteField K
  have : Fact (ringChar K).Prime := ⟨hp⟩
  induction z₁ using monoidAlgebra_induction with
  | h0 => simp
  | hadd x y hx hy =>
    simp [add_mul, map_add, hx, hy]
    ring
  | hsingle g₁ r₁ =>
    induction z₂ using monoidAlgebra_induction with
    | h0 => simp
    | hadd x y hx hy =>
      simp [mul_add, map_add, hx, hy]
      ring
    | hsingle g₂ r₂ =>
      rw [MonoidAlgebra.single_mul_single, derivMap_single, derivMap_single, derivMap_single,
        augHom_single, augHom_single, toAdd_mul, Pi.add_apply, add_pow_char_pow]
      ring

private lemma derivMap_eigenElem {K : Type} [Field K] [Fintype K] {s m : ℕ}
    (hm : Fintype.card K = ringChar K ^ m) (α β : Fin s × Fin m) :
    derivMap (K := K) s β.1 β.2.1 (eigenElem (K := K) s m α) = if β = α then -1 else 0 := by
  classical
  have hp : (ringChar K).Prime := ringChar_prime_of_finiteField K
  have h1 :
      derivMap (K := K) s β.1 β.2.1 (1 : MonoidAlgebra K (Multiplicative (Fin s → K))) = 0 := by
    change derivMap (K := K) s β.1 β.2.1 (MonoidAlgebra.single 1 1) = 0
    rw [derivMap_single, toAdd_one, Pi.zero_apply,
      zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero]
  unfold eigenElem
  rw [unitsFinset_eq_univ, map_sum]
  have hterm : ∀ x : Kˣ,
      derivMap (K := K) s β.1 β.2.1 (((x : K) ^ (ringChar K ^ α.2.1))⁻¹ •
        (MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single α.1 (x : K))) (1 : K) - 1)) =
      ((x : K) ^ (ringChar K ^ α.2.1))⁻¹ *
        ((Pi.single (M := fun _ : Fin s ↦ K) α.1 (x : K)) β.1) ^ (ringChar K ^ β.2.1) := fun x ↦ by
    rw [map_smul, map_sub, derivMap_single, h1, sub_zero, one_mul, smul_eq_mul]
    rfl
  simp_rw [hterm]
  by_cases ha : β.1 = α.1
  · simp_rw [ha, Pi.single_eq_same]
    by_cases hj : β.2 = α.2
    · rw [ite_eq_left (Prod.ext ha hj), hj]
      simp_rw [inv_mul_cancel₀ (pow_ne_zero _ (Units.ne_zero _)), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_units, hm]
      have hm0 : m ≠ 0 := fun h ↦
        (Fintype.one_lt_card (α := K)).ne' (by simpa [h] using hm)
      rw [Nat.cast_sub (Nat.one_le_pow m _ hp.pos), Nat.cast_pow, CharP.cast_eq_zero,
        zero_pow hm0, Nat.cast_one, zero_sub]
    · rw [ite_eq_right fun h ↦ hj (congrArg Prod.snd h)]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
      set S : K := ∑ x : Kˣ, ((x : K) ^ (ringChar K ^ α.2.1))⁻¹ * (x : K) ^ (ringChar K ^ β.2.1)
      set c : K := ((g : K) ^ (ringChar K ^ α.2.1))⁻¹ * (g : K) ^ (ringChar K ^ β.2.1)
      have hcS : c * S = S := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x ↦ ?_
        change c * (((x : K) ^ (ringChar K ^ α.2.1))⁻¹ * (x : K) ^ (ringChar K ^ β.2.1)) =
          (((g * x : Kˣ) : K) ^ (ringChar K ^ α.2.1))⁻¹ *
            ((g * x : Kˣ) : K) ^ (ringChar K ^ β.2.1)
        simp only [Units.val_mul, mul_pow, mul_inv, c]
        ring
      have hc_ne : c ≠ 1 := fun hc1 ↦ by
        have hpeq : (g : K) ^ (ringChar K ^ β.2.1) = (g : K) ^ (ringChar K ^ α.2.1) := by
          have := congrArg ((g : K) ^ (ringChar K ^ α.2.1) * ·) hc1
          simp only [c, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero g)), one_mul,
            mul_one] at this
          exact this
        have hgueq : g ^ (ringChar K ^ β.2.1) = g ^ (ringChar K ^ α.2.1) :=
          Units.ext (by simpa using hpeq)
        have hord : orderOf g = ringChar K ^ m - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            Fintype.card_units, hm]
        have hlt_ord : ∀ u v : Fin m, u.1 < v.1 →
            g ^ (ringChar K ^ v.1) ≠ g ^ (ringChar K ^ u.1) := fun u v huv hgv ↦ by
          have hpow1 : g ^ (ringChar K ^ v.1 - ringChar K ^ u.1) = 1 :=
            mul_right_cancel (by
              rw [← pow_add, Nat.sub_add_cancel (Nat.pow_le_pow_right hp.pos huv.le), hgv, one_mul])
          have hle_ord := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.one_lt huv))
            (orderOf_dvd_of_pow_eq_one hpow1)
          rw [hord] at hle_ord
          have h1 : ringChar K ^ v.1 < ringChar K ^ m := Nat.pow_lt_pow_right hp.one_lt v.2
          have h2 : 1 ≤ ringChar K ^ u.1 := Nat.one_le_pow _ _ hp.pos
          have h3 : ringChar K ^ u.1 ≤ ringChar K ^ v.1 := Nat.pow_le_pow_right hp.pos huv.le
          omega
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
        · exact hlt_ord β.2 α.2 hlt hgueq.symm
        · exact hlt_ord α.2 β.2 hgt hgueq
      exact (mul_eq_zero.1 (by rw [sub_mul, one_mul, hcS, sub_self])).resolve_left
        (sub_ne_zero.2 hc_ne)
  · rw [ite_eq_right fun h ↦ ha (congrArg Prod.fst h)]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Pi.single_eq_of_ne ha, zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero]

/-- Canonical flattening equivalence `Fin (s * m) ≃ Fin s × Fin m` indexing the `s * m`
`Kˣ`-eigenvectors of `K[K^s]`. -/
def koszulIdx (s m : ℕ) : Fin (s * m) ≃ Fin s × Fin m :=
  finProdFinEquiv.symm

/-- The `i`-th `Kˣ`-eigenvector of `K[K^s]`. -/
def koszulElem {K : Type} [Field K] [Fintype K] (s m : ℕ) (i : Fin (s * m)) :
    MonoidAlgebra K (Multiplicative (Fin s → K)) :=
  eigenElem (K := K) s m (koszulIdx s m i)

/-- The truncated-polynomial monomial `∏ i, y_i ^ (f i)` in `K[K^s]`. -/
def koszulMonom {K : Type} [Field K] [Fintype K] (s m : ℕ)
    (f : Fin (s * m) → Fin (ringChar K)) :
    MonoidAlgebra K (Multiplicative (Fin s → K)) :=
  ∏ i : Fin (s * m), koszulElem (K := K) s m i ^ (f i).1

theorem koszulElem_pow_char {K : Type} [Field K] [Fintype K] (s m : ℕ) (i : Fin (s * m)) :
    koszulElem (K := K) s m i ^ ringChar K = 0 :=
  eigenElem_pow_char s m (koszulIdx s m i)

@[simp]
theorem augHom_koszulElem {K : Type} [Field K] [Fintype K] (s m : ℕ) (i : Fin (s * m)) :
    augHom (K := K) s (koszulElem (K := K) s m i) = 0 :=
  augHom_eigenElem s m (koszulIdx s m i)

/-- Scaling by `t ∈ Kˣ` acts on `koszulElem s m i` with eigenvalue
`t ^ (ringChar K ^ (koszulIdx s m i).2)`. -/
theorem mulAlgHom_koszulElem {K : Type} [Field K] [Fintype K] (s m : ℕ) (t : Kˣ)
    (i : Fin (s * m)) :
    mulAlgHom (K := K) s t (koszulElem (K := K) s m i) =
      (t : K) ^ (ringChar K ^ (koszulIdx s m i).2.1) • koszulElem (K := K) s m i :=
  mulAlgHom_eigenElem s m t (koszulIdx s m i)

/-- The zero-exponent monomial equals `1` in `K[K^s]`. -/
theorem koszulMonom_eq_one_of_forall_zero {K : Type} [Field K] [Fintype K] (s m : ℕ)
    (f : Fin (s * m) → Fin (ringChar K)) (hf : ∀ i, (f i).1 = 0) :
    koszulMonom (K := K) s m f = 1 := by
  unfold koszulMonom
  exact Finset.prod_eq_one fun i _ ↦ by rw [hf i, pow_zero]

/-- Any non-constant monomial lies in the augmentation ideal of `K[K^s]`. -/
theorem augHom_koszulMonom_eq_zero {K : Type} [Field K] [Fintype K] (s m : ℕ)
    (f : Fin (s * m) → Fin (ringChar K)) {j : Fin (s * m)} (hj : (f j).1 ≠ 0) :
    augHom (K := K) s (koszulMonom (K := K) s m f) = 0 := by
  unfold koszulMonom
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [map_pow, augHom_koszulElem, zero_pow hj])

/-- Product of two truncated-polynomial monomials in `K[K^s]`. -/
theorem koszulMonom_mul {K : Type} [Field K] [Fintype K] (s m : ℕ)
    (f g : Fin (s * m) → Fin (ringChar K)) :
    koszulMonom (K := K) s m f * koszulMonom (K := K) s m g =
      if h : ∀ i, (f i).1 + (g i).1 < ringChar K then
        koszulMonom (K := K) s m fun i ↦ ⟨(f i).1 + (g i).1, h i⟩
      else 0 := by
  classical
  unfold koszulMonom
  rw [← Finset.prod_mul_distrib]
  simp_rw [← pow_add]
  split_ifs with h
  · rfl
  · push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hi
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [hr, pow_add, koszulElem_pow_char, zero_mul])

/-- Multiplying a truncated-polynomial monomial by a power of a single generator `y_i ^ r`. -/
theorem koszulMonom_mul_pow {K : Type} [Field K] [Fintype K] (s m : ℕ)
    (f : Fin (s * m) → Fin (ringChar K)) (i : Fin (s * m)) (r : ℕ) :
    koszulMonom (K := K) s m f * koszulElem (K := K) s m i ^ r =
      if h : (f i).1 + r < ringChar K then
        koszulMonom (K := K) s m (Function.update f i ⟨(f i).1 + r, h⟩)
      else 0 := by
  classical
  unfold koszulMonom
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    mul_comm (koszulElem (K := K) s m i ^ (f i).1), mul_assoc, ← pow_add]
  split_ifs with h
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
  · push Not at h
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    rw [ht, pow_add, koszulElem_pow_char, zero_mul, mul_zero]

/-- The truncated-polynomial monomials `koszulMonom s m` span the entire group algebra `K[K^s]`. -/
theorem koszulMonom_span_top {K : Type} [Field K] [Fintype K] {s m : ℕ}
    (hm : Fintype.card K = ringChar K ^ m) :
    (⊤ : Submodule K (MonoidAlgebra K (Multiplicative (Fin s → K)))) ≤
      Submodule.span K (Set.range (koszulMonom (K := K) s m)) := by
  classical
  have hp : (ringChar K).Prime := ringChar_prime_of_finiteField K
  have : Fact (ringChar K).Prime := ⟨hp⟩
  let := ZMod.algebra K (ringChar K)
  let A := MonoidAlgebra K (Multiplicative (Fin s → K))
  let I : Ideal A := RingHom.ker (augHom (K := K) s).toRingHom
  let S : Submodule K A := Submodule.span K (Set.range (koszulMonom (K := K) s m))
  let Sp : Submodule K A := S ⊓ I.restrictScalars K
  have h1S : (1 : A) ∈ S :=
    Submodule.subset_span ⟨fun _ ↦ ⟨0, hp.pos⟩, by simp [koszulMonom]⟩
  have hSmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := fun x hx y hy ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g, rfl⟩ := hy
        rw [koszulMonom_mul]
        split_ifs
        · exact Submodule.subset_span ⟨_, rfl⟩
        · exact Submodule.zero_mem _
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        rw [mul_add]
        exact Submodule.add_mem _ ih₁ ih₂
      | smul r y _ ih =>
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ r ih
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [add_mul]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul r x _ ih =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r ih
  have hfinK : Module.finrank (ZMod (ringChar K)) K = m :=
    Nat.pow_right_injective hp.one_lt ((FiniteField.pow_finrank_eq_card (ringChar K) K).trans hm)
  have hfinV : Module.finrank (ZMod (ringChar K)) (Fin s → K) = s * m := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hfinK]
  let bV : Module.Basis (Fin (s * m)) (ZMod (ringChar K)) (Fin s → K) :=
    (Module.finBasis (ZMod (ringChar K)) (Fin s → K)).reindex (finCongr hfinV)
  let u : Fin (s * m) → A := fun r ↦
    MonoidAlgebra.single (Multiplicative.ofAdd (bV r)) (1 : K) - 1
  have huI : ∀ r, u r ∈ I := fun r ↦ by
    change augHom (K := K) s (u r) = 0
    simp [u]
  have hI_le_span_u : I ≤ Ideal.span (Set.range u) := by
    intro z hz
    have h1 : z = ∑ g ∈ z.coeff.support, z.coeff g • MonoidAlgebra.single g (1 : K) := by
      simpa [Finsupp.sum, MonoidAlgebra.smul_single, smul_eq_mul, mul_one] using
        z.sum_coeff_single.symm
    have haug : ∑ g ∈ z.coeff.support, z.coeff g = 0 := by
      have h2 := congrArg (augHom (K := K) s) h1
      rw [show augHom (K := K) s z = 0 from hz, map_sum] at h2
      simpa [map_smul, smul_eq_mul] using h2.symm
    have hsupp : z = ∑ g ∈ z.coeff.support, z.coeff g • (MonoidAlgebra.single g (1 : K) - 1) := by
      conv_lhs => rw [h1]
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, haug, zero_smul, sub_zero]
    rw [hsupp]
    refine Ideal.sum_mem _ fun g _ ↦ ?_
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_left _ (algebraMap K A (z.coeff g)) ?_
    have hgen : ∀ (w : Fin s → K) (T : Finset (Fin (s * m))),
        MonoidAlgebra.single (Multiplicative.ofAdd (∑ r ∈ T, bV.repr w r • bV r)) (1 : K) - 1 ∈
          Ideal.span (Set.range u) := fun w T ↦ by
      induction T using Finset.induction_on with
      | empty => simp [ofAdd_zero, ← MonoidAlgebra.one_def]
      | @insert r T hr ih =>
        rw [Finset.sum_insert hr, ofAdd_add, ← one_mul (1 : K),
          ← MonoidAlgebra.single_mul_single]
        rw [show ∀ a b : A, a * b - 1 = (a - 1) * b + (b - 1) from fun a b ↦ by ring]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ?_) ih
        obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (bV.repr w r)
        rw [← hk, Nat.cast_smul_eq_nsmul]
        have hpow : MonoidAlgebra.single (Multiplicative.ofAdd (k • bV r)) (1 : K) =
            (1 + u r) ^ k := by
          rw [show 1 + u r = MonoidAlgebra.single (Multiplicative.ofAdd (bV r)) (1 : K) by simp [u],
            MonoidAlgebra.single_pow, one_pow, ofAdd_nsmul]
        rw [hpow]
        clear ih hk hpow
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, show (1 + u r) ^ k * (1 + u r) - 1 =
              ((1 + u r) ^ k - 1) * (1 + u r) + u r by ring]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ihk) (Ideal.subset_span ⟨r, rfl⟩)
    simpa [bV.sum_repr] using hgen (Multiplicative.toAdd g) Finset.univ
  have hI_pow_span : ∀ k : ℕ, (Ideal.span (Set.range u)) ^ k ≤
      Ideal.span { x : A | ∃ c : Fin (s * m) → ℕ, ∑ r, c r = k ∧ x = ∏ r, u r ^ c r } := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff]
      refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
      exact Ideal.subset_span ⟨fun _ ↦ 0, by simp, by simp⟩
    | succ k ih =>
      rw [pow_succ, Ideal.mul_le]
      intro x hx y hy
      have hx' := ih hx
      refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by
          rw [add_mul]
          exact Ideal.add_mem _ ha hb)
        (fun c a _ ha ↦ by
          rw [smul_eq_mul, mul_assoc]
          exact Ideal.mul_mem_left _ c ha) hx'
      obtain ⟨c, hc_sum, rfl⟩ := ha
      refine Submodule.span_induction (fun b hb ↦ ?_) (by simp)
        (fun b₁ b₂ _ _ h₁ h₂ ↦ by
          rw [mul_add]
          exact Ideal.add_mem _ h₁ h₂)
        (fun r b _ hb ↦ by
          rw [smul_eq_mul, mul_left_comm]
          exact Ideal.mul_mem_left _ r hb) hy
      obtain ⟨i, rfl⟩ := hb
      refine Ideal.subset_span ⟨Function.update c i (c i + 1), ?_, ?_⟩
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
          Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.1 hj).1 _ _,
          ← hc_sum, ← Finset.add_sum_erase _ c (Finset.mem_univ i)]
        omega
      · rw [← Finset.mul_prod_erase _ (fun r ↦ u r ^ c r) (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun r ↦ u r ^ Function.update c i (c i + 1) r)
            (Finset.mem_univ i),
          Function.update_self, pow_succ, mul_right_comm]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
  have hI_nilp : I ^ (s * m * (ringChar K - 1) + 1) = ⊥ := by
    rw [eq_bot_iff]
    refine le_trans (Ideal.pow_right_mono hI_le_span_u _) (le_trans (hI_pow_span _) ?_)
    rw [Ideal.span_le]
    rintro x ⟨c, hc_sum, rfl⟩
    have hex : ∃ r : Fin (s * m), ringChar K ≤ c r := by
      by_contra h
      push Not at h
      have hle : ∑ r : Fin (s * m), c r ≤ ∑ _r : Fin (s * m), (ringChar K - 1) :=
        Finset.sum_le_sum fun r _ ↦ Nat.le_sub_one_of_lt (h r)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    obtain ⟨r, hr⟩ := hex
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
    have hzero : ∏ i : Fin (s * m), u i ^ c i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r)
        (by rw [hd, pow_add, pow_ringChar_eq_zero_of_augHom_eq_zero s (huI r), zero_mul])
    simp [hzero]
  have hI_le_Sp_sq : I.restrictScalars K ≤ Sp ⊔ (I ^ 2).restrictScalars K := by
    let Q := I.restrictScalars K ⧸ ((I ^ 2).restrictScalars K).comap (I.restrictScalars K).subtype
    let mkQ : I.restrictScalars K →ₗ[K] Q := Submodule.mkQ _
    have huI' : ∀ r, u r ∈ I.restrictScalars K := huI
    have hspan_uQ : (⊤ : Submodule K Q) ≤
        Submodule.span K (Set.range fun r ↦ mkQ ⟨u r, huI' r⟩) := by
      intro q _
      obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hI_le_span_u hz)
      have hdiff : z - ∑ r : Fin (s * m), augHom (K := K) s (c r) • u r ∈ I ^ 2 := by
        rw [← hc, ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun r _ ↦ ?_
        rw [show c r * u r - augHom (K := K) s (c r) • u r =
              (c r - algebraMap K A (augHom (K := K) s (c r))) * u r by
            rw [sub_mul, Algebra.smul_def], sq]
        refine Ideal.mul_mem_mul ?_ (huI r)
        change augHom (K := K) s (c r - algebraMap K A (augHom (K := K) s (c r))) = 0
        rw [map_sub, AlgHom.commutes]
        simp
      have hmk_eq : mkQ ⟨z, hz⟩ =
          ∑ r : Fin (s * m), augHom (K := K) s (c r) • mkQ ⟨u r, huI' r⟩ := by
        rw [← sub_eq_zero]
        simp_rw [← map_smul]
        rw [← map_sum, ← map_sub]
        exact (Submodule.Quotient.mk_eq_zero _).2 (by simpa using hdiff)
      change mkQ ⟨z, hz⟩ ∈ Submodule.span K (Set.range fun r ↦ mkQ ⟨u r, huI' r⟩)
      rw [hmk_eq]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hfinQ_inst : Module.Finite K Q := Module.Finite.of_surjective
      (Finsupp.linearCombination K fun r ↦ mkQ ⟨u r, huI' r⟩)
      (LinearMap.range_eq_top.1 (top_le_iff.1 (by
        simpa [Finsupp.range_linearCombination] using hspan_uQ)))
    have hfinQ : Module.finrank K Q ≤ s * m := by
      have hle := finrank_range_le_card (R := K) (b := fun r : Fin (s * m) ↦ mkQ ⟨u r, huI' r⟩)
      rw [Set.finrank, top_le_iff.1 hspan_uQ, finrank_top] at hle
      simpa using hle
    have hkosI' : ∀ i, koszulElem (K := K) s m i ∈ I.restrictScalars K := augHom_koszulElem s m
    let eQ : Fin (s * m) → Q := fun i ↦ mkQ ⟨koszulElem (K := K) s m i, hkosI' i⟩
    have hlinQ : LinearIndependent K eQ := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have hmem2 : ∑ i : Fin (s * m), g i • koszulElem (K := K) s m i ∈ I ^ 2 := by
        have hmk : mkQ (∑ i : Fin (s * m), g i • ⟨koszulElem (K := K) s m i, hkosI' i⟩) = 0 := by
          rw [map_sum]
          simp_rw [map_smul]
          exact hg
        simpa using (Submodule.Quotient.mk_eq_zero _).1 hmk
      have hder0 : ∀ w ∈ I ^ 2,
          derivMap (K := K) s (koszulIdx s m j).1 (koszulIdx s m j).2.1 w = 0 := fun w hw ↦ by
        rw [sq] at hw
        exact Submodule.mul_induction_on hw
          (fun a ha b hb ↦ by
            rw [derivMap_mul, show augHom (K := K) s a = 0 from ha,
              show augHom (K := K) s b = 0 from hb]
            simp)
          (fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero])
      have hval := hder0 _ hmem2
      rw [map_sum] at hval
      have hterm : ∀ i : Fin (s * m),
          derivMap (K := K) s (koszulIdx s m j).1 (koszulIdx s m j).2.1
            (g i • koszulElem (K := K) s m i) = if j = i then -g i else 0 := fun i ↦ by
        rw [map_smul, koszulElem, derivMap_eigenElem hm, smul_eq_mul]
        simp only [(koszulIdx s m).apply_eq_iff_eq]
        split_ifs <;> ring
      simp_rw [hterm] at hval
      simpa only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_eq_zero] using hval
    have hspan_eQ : (⊤ : Submodule K Q) = Submodule.span K (Set.range eQ) :=
      (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hlinQ).trans (by
        have hge : s * m ≤ Module.finrank K Q := by
          simpa using hlinQ.fintype_card_le_finrank
        simpa using le_antisymm hge hfinQ))).symm
    intro z hz
    have hmem : mkQ ⟨z, hz⟩ ∈ Submodule.span K (Set.range eQ) := by
      rw [← hspan_eQ]
      trivial
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
    have hdiff : z - ∑ i : Fin (s * m), c i • koszulElem (K := K) s m i ∈ I ^ 2 := by
      have hmk : mkQ (⟨z, hz⟩ - ∑ i : Fin (s * m), c i • ⟨koszulElem (K := K) s m i, hkosI' i⟩) =
          0 := by
        rw [map_sub, ← hc, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum]
        simp_rw [map_smul]
        exact sub_self _
      simpa using (Submodule.Quotient.mk_eq_zero _).1 hmk
    have helem_Sp : ∀ i : Fin (s * m), koszulElem (K := K) s m i ∈ Sp := fun i ↦
      ⟨Submodule.subset_span ⟨fun j ↦ if j = i then ⟨1, hp.one_lt⟩ else ⟨0, hp.pos⟩, by
        unfold koszulMonom
        rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj])
          (fun h ↦ False.elim (h (Finset.mem_univ i)))]
        simp⟩, augHom_koszulElem s m i⟩
    rw [show z = (∑ i : Fin (s * m), c i • koszulElem (K := K) s m i) +
        (z - ∑ i : Fin (s * m), c i • koszulElem (K := K) s m i) by abel]
    exact Submodule.add_mem_sup
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (helem_Sp i)) hdiff
  have hpow_step : ∀ k : ℕ,
      (I ^ (k + 1)).restrictScalars K ≤ Sp ⊔ (I ^ (k + 2)).restrictScalars K := fun k ↦ by
    induction k with
    | zero => simpa using hI_le_Sp_sq
    | succ k ih =>
      have hsplit : I ^ (k + 1 + 1) = I * I ^ (k + 1) := pow_succ' I (k + 1)
      have hsplit3 : I ^ (k + 1 + 2) = I ^ 2 * I ^ (k + 1) := by
        rw [← pow_add]
        congr 1
        omega
      intro z hz
      change z ∈ I ^ (k + 1 + 1) at hz
      rw [hsplit] at hz
      refine Submodule.mul_induction_on hz (fun x hx y hy ↦ ?_)
        (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      have hx' : x ∈ I.restrictScalars K := hx
      have hy' : y ∈ (I ^ (k + 1)).restrictScalars K := hy
      obtain ⟨s₁, hs₁, w₁, hw₁, rfl⟩ := Submodule.mem_sup.1 (hI_le_Sp_sq hx')
      obtain ⟨s₂, hs₂, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1 (ih hy')
      rw [show (s₁ + w₁) * (s₂ + w₂) = s₁ * s₂ + (s₁ * w₂ + w₁ * (s₂ + w₂)) by ring]
      refine Submodule.add_mem_sup ⟨hSmul s₁ hs₁.1 s₂ hs₂.1, I.mul_mem_left s₁ hs₂.2⟩ ?_
      change s₁ * w₂ + w₁ * (s₂ + w₂) ∈ I ^ (k + 1 + 2)
      refine Ideal.add_mem _ ?_ ?_
      · rw [show I ^ (k + 1 + 2) = I * I ^ (k + 2) from pow_succ' I (k + 2)]
        exact Ideal.mul_mem_mul hs₁.2 hw₂
      · rw [hsplit3]
        exact Ideal.mul_mem_mul hw₁ hy
  have hI_le_Sp_pow : ∀ k : ℕ,
      I.restrictScalars K ≤ Sp ⊔ (I ^ (k + 1)).restrictScalars K := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => exact le_trans ih (sup_le le_sup_left (hpow_step k))
  have hI_le_S : I.restrictScalars K ≤ S := by
    have h := hI_le_Sp_pow (s * m * (ringChar K - 1))
    rw [hI_nilp] at h
    exact le_trans h (sup_le inf_le_left bot_le)
  intro z _
  have hzI : z - algebraMap K A (augHom (K := K) s z) ∈ I := by
    change augHom (K := K) s (z - algebraMap K A (augHom (K := K) s z)) = 0
    rw [map_sub, AlgHom.commutes]
    simp
  rw [show z = augHom (K := K) s z • (1 : A) + (z - algebraMap K A (augHom (K := K) s z)) by
    rw [Algebra.smul_def, mul_one, add_sub_cancel]]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1S) (hI_le_S hzI)

/-- The truncated-polynomial monomials `{∏ y_i^{f i} : 0 ≤ f i < p}` form a `K`-basis of the
modular group algebra `K[K^s]`. -/
def koszulMonomBasis {K : Type} [Field K] [Fintype K] {s m : ℕ}
    (hm : Fintype.card K = ringChar K ^ m) :
    Module.Basis (Fin (s * m) → Fin (ringChar K)) K
      (MonoidAlgebra K (Multiplicative (Fin s → K))) :=
  basisOfTopLeSpanOfCardEqFinrank (koszulMonom (K := K) s m) (koszulMonom_span_top hm) <| by
    have hcardG : Fintype.card (Multiplicative (Fin s → K)) = ringChar K ^ (s * m) := by
      rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, hm, Fintype.card_fin,
        ← pow_mul, mul_comm]
    have hfin : Module.finrank K (MonoidAlgebra K (Multiplicative (Fin s → K))) =
        Fintype.card (Multiplicative (Fin s → K)) := by
      rw [LinearEquiv.finrank_eq (coeffLinearEquiv (K := K) s)]
      exact Module.finrank_finsupp_self (R := K) (ι := Multiplicative (Fin s → K))
    rw [hfin, hcardG, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

@[simp]
theorem koszulMonomBasis_apply {K : Type} [Field K] [Fintype K] {s m : ℕ}
    (hm : Fintype.card K = ringChar K ^ m) (f : Fin (s * m) → Fin (ringChar K)) :
    koszulMonomBasis (K := K) hm f = koszulMonom (K := K) s m f := by
  rw [koszulMonomBasis, coe_basisOfTopLeSpanOfCardEqFinrank]

end Eigenbasis

end PaperLib.Algebra.KTheory.QuillenFiniteField.AdditiveGroupAlgebra
