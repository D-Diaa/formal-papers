module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.AffineLineDescent
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Proof of the Sathaye–Kambayashi–Miyanishi–Takeuchi $\mathbb{A}^1$-Fibration Theorem

This module proves the $\mathbb{A}^1$-fibration theorem over any principal ideal domain with
schematic affine line fibers, and combines it with characteristic-zero Galois descent
(`Algebra.nonempty_algEquiv_polynomial_of_algebraicClosure`) to prove the characteristic-zero
Sathaye–Kambayashi–Miyanishi–Takeuchi $\mathbb{A}^1$-fibration theorem over `Polynomial k`.

The proof proceeds in three stages:
1. Generic-fiber embedding of a flat `R`-algebra with affine line fibers into `K[X]`, where
   `K = (⊥ : Ideal R).ResidueField` is the fraction field of `R`.
2. A discrete valuation ring $\mathbb{A}^1$-fibration lemma over localizations at nonzero primes.
3. Globalization over a PID via UFD factorization, single-prime partial fractions, and conductor
   ideals.

## Main declarations

- `Algebra.nonempty_algEquiv_polynomial_of_pid_affineLineFibers`: affine line fibration theorem
  over any principal ideal domain with schematic affine line fibers.
- `Algebra.nonempty_algEquiv_polynomial_of_charZero_geometricAffineLineFibers`: characteristic-zero
  Sathaye–Kambayashi–Miyanishi–Takeuchi $\mathbb{A}^1$-fibration theorem over `Polynomial k`.
-/

open scoped TensorProduct

universe u

namespace Algebra

/-! ### 1. PID arithmetic, DVR localizations, and polynomial helpers -/

section PIDHelpers

private theorem eq_C_mul_X_add_C_of_natDegree_eq_one {K : Type*} [CommRing K]
    {p : Polynomial K} (hp : p.natDegree = 1) :
    p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private theorem exists_eq_pow_mul_and_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {π : R} (hπ : Prime π) {r : R} (hr : r ≠ 0) :
    ∃ (n : ℕ) (u : R), r = π ^ n * u ∧ ¬ π ∣ u := by
  refine (wellFounded_dvdNotUnit (α := R)).induction
    (C := fun r ↦ r ≠ 0 → ∃ (n : ℕ) (u : R), r = π ^ n * u ∧ ¬ π ∣ u) r (fun r ih hr ↦ ?_) hr
  by_cases hdvd : π ∣ r
  · obtain ⟨r', rfl⟩ := hdvd
    have hr' : r' ≠ 0 := right_ne_zero_of_mul hr
    have hlt : DvdNotUnit r' (π * r') := ⟨hr', π, hπ.not_isUnit, mul_comm π r'⟩
    obtain ⟨n, u, hu, hnd⟩ := ih r' hlt hr'
    exact ⟨n + 1, u, by rw [pow_succ', mul_assoc, ← hu], hnd⟩
  · exact ⟨0, r, by simp, hdvd⟩

private theorem exists_prime_generator {R : Type*} [CommRing R]
    [IsPrincipalIdealRing R] (p : Ideal R) [p.IsPrime] (hp : p ≠ ⊥) :
    ∃ π : R, Prime π ∧ p = Ideal.span {π} := by
  let π := Submodule.IsPrincipal.generator p
  have hspan : p = Ideal.span {π} := (Submodule.IsPrincipal.span_singleton_generator p).symm
  have hπ0 : π ≠ 0 := fun h0 ↦ hp (by rw [hspan, h0, Ideal.span_singleton_eq_bot])
  have hπ : Prime π := (Ideal.span_singleton_prime hπ0).mp (hspan ▸ inferInstance)
  exact ⟨π, hπ, hspan⟩

private theorem isMaximal_of_isPrime_ne_bot {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (p : Ideal R) [p.IsPrime] (hp : p ≠ ⊥) :
    p.IsMaximal := by
  obtain ⟨π, hπ, hspan⟩ := exists_prime_generator p hp
  rw [hspan]
  exact PrincipalIdealRing.isMaximal_of_irreducible hπ.irreducible

private def localRingAt {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (p : Ideal R) [p.IsPrime] : Subalgebra R K where
  carrier := {x : K | ∃ r s : R, s ∉ p ∧ x * algebraMap R K s = algebraMap R K r}
  mul_mem' := by
    rintro x y ⟨r₁, s₁, hs₁, h₁⟩ ⟨r₂, s₂, hs₂, h₂⟩
    refine ⟨r₁ * r₂, s₁ * s₂, (inferInstance : p.IsPrime).mul_notMem hs₁ hs₂, ?_⟩
    calc
      x * y * algebraMap R K (s₁ * s₂) =
          (x * algebraMap R K s₁) * (y * algebraMap R K s₂) := by rw [map_mul]; ring
      _ = algebraMap R K (r₁ * r₂) := by rw [h₁, h₂, map_mul]
  one_mem' := ⟨1, 1, (inferInstance : p.IsPrime).one_notMem, by simp⟩
  add_mem' := by
    rintro x y ⟨r₁, s₁, hs₁, h₁⟩ ⟨r₂, s₂, hs₂, h₂⟩
    refine ⟨r₁ * s₂ + r₂ * s₁, s₁ * s₂, (inferInstance : p.IsPrime).mul_notMem hs₁ hs₂, ?_⟩
    calc
      (x + y) * algebraMap R K (s₁ * s₂) =
          (x * algebraMap R K s₁) * algebraMap R K s₂ +
            (y * algebraMap R K s₂) * algebraMap R K s₁ := by rw [map_mul]; ring
      _ = algebraMap R K (r₁ * s₂ + r₂ * s₁) := by rw [h₁, h₂, map_add, map_mul, map_mul]
  zero_mem' := ⟨0, 1, (inferInstance : p.IsPrime).one_notMem, by simp⟩
  algebraMap_mem' r := ⟨r, 1, (inferInstance : p.IsPrime).one_notMem, by simp⟩

private theorem div_mem_localRingAt {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {p : Ideal R} [p.IsPrime] {r s : R} (hs : s ∉ p) :
    algebraMap R K r / algebraMap R K s ∈ localRingAt (K := K) p := by
  have hs0 : s ≠ 0 := fun h0 ↦ hs (h0 ▸ p.zero_mem)
  have hsK : algebraMap R K s ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs0
  exact ⟨r, s, hs, div_mul_cancel₀ _ hsK⟩

private theorem isLocalization_localRingAt {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (p : Ideal R) [p.IsPrime] :
    IsLocalization p.primeCompl (localRingAt (K := K) p) where
  map_units s := by
    have hs0 : (s : R) ≠ 0 := fun h0 ↦ s.2 (h0 ▸ p.zero_mem)
    have hsK : algebraMap R K (s : R) ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs0
    have hinv : (algebraMap R K (s : R))⁻¹ ∈ localRingAt (K := K) p := by
      refine ⟨1, s, s.2, ?_⟩
      rw [map_one, inv_mul_cancel₀ hsK]
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hsK)⟩
  surj x := by
    obtain ⟨r, s, hs, h⟩ := x.2
    exact ⟨⟨r, ⟨s, hs⟩⟩, Subtype.ext h⟩
  exists_of_eq {x y} h := by
    have hK : algebraMap R K x = algebraMap R K y :=
      congr_arg (Subtype.val : localRingAt (K := K) p → K) h
    exact ⟨1, by rw [IsFractionRing.injective R K hK]⟩

private noncomputable def resAt {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (p : Ideal R) [p.IsPrime] :
    localRingAt (K := K) p →+* p.ResidueField := by
  have : IsLocalization p.primeCompl (localRingAt (K := K) p) :=
    isLocalization_localRingAt (K := K) p
  exact IsLocalization.lift (M := p.primeCompl) (S := localRingAt (K := K) p)
    (g := algebraMap R p.ResidueField) fun s ↦ isUnit_iff_ne_zero.mpr (by
      rw [ne_eq, Ideal.algebraMap_residueField_eq_zero]
      exact s.2)

private theorem resAt_algebraMap {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (p : Ideal R) [p.IsPrime] (r : R) :
    resAt (K := K) p (algebraMap R (localRingAt (K := K) p) r) =
      algebraMap R p.ResidueField r := by
  have : IsLocalization p.primeCompl (localRingAt (K := K) p) :=
    isLocalization_localRingAt (K := K) p
  exact IsLocalization.lift_eq (M := p.primeCompl) (S := localRingAt (K := K) p) _ r

private theorem resAt_surjective {R K : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (p : Ideal R) [p.IsPrime] (hp : p ≠ ⊥) :
    Function.Surjective (resAt (K := K) p) := by
  have : p.IsMaximal := isMaximal_of_isPrime_ne_bot p hp
  intro a
  obtain ⟨r, rfl⟩ := Ideal.algebraMap_residueField_surjective p a
  exact ⟨algebraMap R _ r, resAt_algebraMap p r⟩

private theorem resAt_eq_zero_iff {R K : Type*} [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {p : Ideal R} [p.IsPrime] {π : R}
    (hspan : p = Ideal.span {π}) (x : localRingAt (K := K) p) :
    resAt (K := K) p x = 0 ↔
      ∃ y : localRingAt (K := K) p, x = algebraMap R (localRingAt (K := K) p) π * y := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨r, s, hs, hxs⟩ := x.2
    have hmul : resAt (K := K) p x * algebraMap R p.ResidueField s =
        algebraMap R p.ResidueField r := by
      have h1 : x * algebraMap R (localRingAt (K := K) p) s =
          algebraMap R (localRingAt (K := K) p) r := Subtype.ext hxs
      have h2 := congr_arg (resAt (K := K) p) h1
      simpa [map_mul, resAt_algebraMap] using h2
    rw [hx, zero_mul] at hmul
    have hr_mem : r ∈ p := Ideal.algebraMap_residueField_eq_zero.mp hmul.symm
    rw [hspan, Ideal.mem_span_singleton] at hr_mem
    obtain ⟨r', rfl⟩ := hr_mem
    have hs0 : s ≠ 0 := fun h0 ↦ hs (h0 ▸ p.zero_mem)
    have hsK : algebraMap R K s ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs0
    refine ⟨⟨algebraMap R K r' / algebraMap R K s, div_mem_localRingAt hs⟩, Subtype.ext ?_⟩
    apply mul_right_cancel₀ hsK
    calc
      (x : K) * algebraMap R K s = algebraMap R K (π * r') := hxs
      _ = algebraMap R K π * algebraMap R K r' := map_mul _ _ _
      _ = algebraMap R K π * (algebraMap R K r' / algebraMap R K s) * algebraMap R K s := by
        rw [mul_assoc, div_mul_cancel₀ _ hsK]
  · rintro ⟨y, rfl⟩
    rw [map_mul, resAt_algebraMap]
    have hπ0 : algebraMap R p.ResidueField π = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr (hspan ▸ Ideal.subset_span rfl)
    rw [hπ0, zero_mul]

private theorem exists_pow_mul_mem_localRingAt {R K : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {p : Ideal R} [p.IsPrime] {π : R} (hπ : Prime π) (hspan : p = Ideal.span {π}) (c : K) :
    ∃ m : ℕ, (algebraMap R K π) ^ m * c ∈ localRingAt (K := K) p := by
  obtain ⟨⟨r, s⟩, hcs⟩ := IsLocalization.surj (nonZeroDivisors R) c
  have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
  obtain ⟨m, u, hsu, hnd⟩ := exists_eq_pow_mul_and_not_dvd hπ hs0
  have hu : u ∉ p := by
    rw [hspan, Ideal.mem_span_singleton]
    exact hnd
  refine ⟨m, r, u, hu, ?_⟩
  calc
    (algebraMap R K π) ^ m * c * algebraMap R K u =
        c * algebraMap R K (π ^ m * u) := by rw [map_mul, map_pow]; ring
    _ = algebraMap R K r := by rw [← hsu]; exact hcs

private theorem exists_pow_mul_coeffs_mem_localRingAt {R K : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {p : Ideal R} [p.IsPrime] {π : R} (hπ : Prime π) (hspan : p = Ideal.span {π})
    (q : Polynomial K) :
    ∃ M : ℕ, ∀ j : ℕ, (algebraMap R K π) ^ M * q.coeff j ∈ localRingAt (K := K) p := by
  classical
  choose m hm using fun j : ℕ ↦ exists_pow_mul_mem_localRingAt hπ hspan (q.coeff j)
  refine ⟨q.support.sup m, fun j ↦ ?_⟩
  by_cases hj : j ∈ q.support
  · have hle : m j ≤ q.support.sup m := Finset.le_sup hj
    have hpow : (algebraMap R K π) ^ (q.support.sup m) * q.coeff j =
        algebraMap R K (π ^ (q.support.sup m - m j)) *
          ((algebraMap R K π) ^ (m j) * q.coeff j) := by
      rw [map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hpow]
    exact (localRingAt (K := K) p).mul_mem ((localRingAt (K := K) p).algebraMap_mem _) (hm j)
  · rw [Polynomial.notMem_support_iff.mp hj, mul_zero]
    exact (localRingAt (K := K) p).zero_mem

private theorem comp_eq_zero_of_natDegree_pos {F : Type*} [Field F] {p q : Polynomial F}
    (hq : 1 ≤ q.natDegree) (h : p.comp q = 0) : p = 0 := by
  by_contra hp
  by_cases hdeg : p.natDegree = 0
  · have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    rw [hpC, Polynomial.C_comp] at h
    exact hp (hpC.trans h)
  · have hpos : 1 ≤ (p.comp q).natDegree := by
      rw [Polynomial.natDegree_comp]
      exact Nat.mul_pos (Nat.pos_of_ne_zero hdeg) hq
    rw [h, Polynomial.natDegree_zero] at hpos
    omega

private noncomputable def linearPolyEquiv {K : Type*} [Field K] {x : Polynomial K}
    (hx : x.natDegree = 1) : Polynomial K ≃ₐ[K] Polynomial K := by
  let a : K := x.coeff 1
  let b : K := x.coeff 0
  have ha0 : a ≠ 0 := by
    have hlc : x.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
    simpa [a, Polynomial.leadingCoeff, hx] using hlc
  have hx_eq : x = Polynomial.C a * Polynomial.X + Polynomial.C b :=
    eq_C_mul_X_add_C_of_natDegree_eq_one hx
  exact AlgEquiv.ofAlgHom
    (Polynomial.aeval x)
    (Polynomial.aeval (Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b)))
    (Polynomial.algHom_ext <| by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, Polynomial.aeval_X,
        map_mul, map_sub, Polynomial.aeval_C, Polynomial.algebraMap_eq]
      rw [hx_eq]
      calc
        Polynomial.C a⁻¹ * (Polynomial.C a * Polynomial.X + Polynomial.C b - Polynomial.C b) =
            Polynomial.C (a⁻¹ * a) * Polynomial.X := by rw [map_mul]; ring
        _ = Polynomial.X := by rw [inv_mul_cancel₀ ha0, map_one, one_mul])
    (Polynomial.algHom_ext <| by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, Polynomial.aeval_X]
      rw [hx_eq]
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.algebraMap_eq]
      calc
        Polynomial.C a * (Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b)) + Polynomial.C b =
            Polynomial.C (a * a⁻¹) * (Polynomial.X - Polynomial.C b) + Polynomial.C b := by
          rw [map_mul]; ring
        _ = Polynomial.X := by rw [mul_inv_cancel₀ ha0, map_one, one_mul]; ring)

private theorem linearPolyEquiv_apply {K : Type*} [Field K] {x : Polynomial K}
    (hx : x.natDegree = 1) (p : Polynomial K) :
    linearPolyEquiv hx p = p.comp x := rfl

private theorem lift_poly_of_coeffs_mem {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (O : Subalgebra R K) (q : Polynomial K) (hq : ∀ j : ℕ, q.coeff j ∈ O) :
    ∃ P₀ : Polynomial O, P₀.map O.val.toRingHom = q := by
  classical
  refine ⟨∑ j ∈ q.support, Polynomial.monomial j ⟨q.coeff j, hq j⟩, ?_⟩
  ext j
  rw [Polynomial.map_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.map_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Subalgebra.coe_val, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact (Polynomial.notMem_support_iff.mp hj).symm

private theorem map_subalgebra_comp_eq_aeval {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (O : Subalgebra R K) (P₀ : Polynomial O) (x : Polynomial K) :
    (P₀.map O.val.toRingHom).comp x = Polynomial.aeval x P₀ := by
  induction P₀ using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, Polynomial.add_comp, map_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.map_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Subalgebra.coe_val, Polynomial.monomial_comp, Polynomial.aeval_monomial]
    rfl

private theorem aeval_eq_map_comp {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (P : Polynomial R) (z : Polynomial K) :
    Polynomial.aeval z P = (P.map (algebraMap R K)).comp z := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add, Polynomial.map_add, Polynomial.add_comp, h₁, h₂]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.monomial_comp]
    rfl

private theorem coe_aeval_subalgebra {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
    {T : Subalgebra O A} (x : T) (P : Polynomial O) :
    (Polynomial.aeval x P : T).1 = Polynomial.aeval x.1 P := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, Subalgebra.coe_add, ha, hb]
  | monomial n c => simp [Polynomial.aeval_monomial]

private def localizeSubalgebra {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (S : Subalgebra R (Polynomial K)) (p : Ideal R) [p.IsPrime] :
    Subalgebra (localRingAt (K := K) p) (Polynomial K) where
  carrier := {f : Polynomial K | ∃ s : R, s ∉ p ∧ Polynomial.C (algebraMap R K s) * f ∈ S}
  mul_mem' := by
    rintro f g ⟨s₁, hs₁, hf⟩ ⟨s₂, hs₂, hg⟩
    refine ⟨s₁ * s₂, (inferInstance : p.IsPrime).mul_notMem hs₁ hs₂, ?_⟩
    have heq : Polynomial.C (algebraMap R K (s₁ * s₂)) * (f * g) =
        (Polynomial.C (algebraMap R K s₁) * f) * (Polynomial.C (algebraMap R K s₂) * g) := by
      rw [map_mul, map_mul]; ring
    rw [heq]
    exact S.mul_mem hf hg
  one_mem' := ⟨1, (inferInstance : p.IsPrime).one_notMem, by simp⟩
  add_mem' := by
    rintro f g ⟨s₁, hs₁, hf⟩ ⟨s₂, hs₂, hg⟩
    refine ⟨s₁ * s₂, (inferInstance : p.IsPrime).mul_notMem hs₁ hs₂, ?_⟩
    have heq : Polynomial.C (algebraMap R K (s₁ * s₂)) * (f + g) =
        algebraMap R (Polynomial K) s₂ * (Polynomial.C (algebraMap R K s₁) * f) +
          algebraMap R (Polynomial K) s₁ * (Polynomial.C (algebraMap R K s₂) * g) := by
      have hC : ∀ t : R, algebraMap R (Polynomial K) t = Polynomial.C (algebraMap R K t) :=
        fun _ ↦ rfl
      rw [hC, hC, map_mul, map_mul]; ring
    rw [heq]
    exact S.add_mem (S.mul_mem (S.algebraMap_mem s₂) hf) (S.mul_mem (S.algebraMap_mem s₁) hg)
  zero_mem' := ⟨1, (inferInstance : p.IsPrime).one_notMem, by simp⟩
  algebraMap_mem' c := by
    obtain ⟨r, s, hs, hcs⟩ := c.2
    refine ⟨s, hs, ?_⟩
    have heq :
        Polynomial.C (algebraMap R K s) *
            algebraMap (localRingAt (K := K) p) (Polynomial K) c =
          algebraMap R (Polynomial K) r := by
      change Polynomial.C (algebraMap R K s) * Polynomial.C (c : K) =
        Polynomial.C (algebraMap R K r)
      rw [← map_mul, mul_comm, hcs]
    rw [heq]
    exact S.algebraMap_mem r

private theorem mem_localizeSubalgebra_of_mem {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {S : Subalgebra R (Polynomial K)} {p : Ideal R} [p.IsPrime] {f : Polynomial K} (hf : f ∈ S) :
    f ∈ localizeSubalgebra (K := K) S p :=
  ⟨1, (inferInstance : p.IsPrime).one_notMem, by simpa using hf⟩

private theorem adjoin_linear_eq {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (O : Subalgebra R K) (x : Polynomial K) {u v : K}
    (hu : u ∈ O) (hu_inv : u⁻¹ ∈ O) (hu0 : u ≠ 0) (hv : v ∈ O) :
    Algebra.adjoin O {Polynomial.C u * x + Polynomial.C v} = Algebra.adjoin O {x} := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    have h1 : Polynomial.C u = algebraMap O (Polynomial K) ⟨u, hu⟩ := rfl
    have h2 : Polynomial.C v = algebraMap O (Polynomial K) ⟨v, hv⟩ := rfl
    rw [h1, h2]
    exact Subalgebra.add_mem _
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl))
      (Subalgebra.algebraMap_mem _ _)
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    have hx : x = algebraMap O (Polynomial K) ⟨u⁻¹, hu_inv⟩ *
        (Polynomial.C u * x + Polynomial.C v) -
        algebraMap O (Polynomial K) ⟨u⁻¹ * v, O.mul_mem hu_inv hv⟩ := by
      change x = Polynomial.C u⁻¹ * (Polynomial.C u * x + Polynomial.C v) -
        Polynomial.C (u⁻¹ * v)
      calc
        x = Polynomial.C (u⁻¹ * u) * x := by rw [inv_mul_cancel₀ hu0, map_one, one_mul]
        _ = Polynomial.C u⁻¹ * (Polynomial.C u * x + Polynomial.C v) -
            Polynomial.C (u⁻¹ * v) := by rw [map_mul, map_mul]; ring
    have hmem : algebraMap O (Polynomial K) ⟨u⁻¹, hu_inv⟩ *
        (Polynomial.C u * x + Polynomial.C v) -
        algebraMap O (Polynomial K) ⟨u⁻¹ * v, O.mul_mem hu_inv hv⟩ ∈
        Algebra.adjoin O {Polynomial.C u * x + Polynomial.C v} :=
      Subalgebra.sub_mem _
        (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl))
        (Subalgebra.algebraMap_mem _ _)
    rwa [← hx] at hmem

end PIDHelpers

/-! ### 2. Discrete valuation ring $\mathbb{A}^1$-fibration lemma -/

section DVRLemma

private theorem exists_reduction_map {R K : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Subalgebra R (Polynomial K)) (p : Ideal R) [p.IsPrime] {π : R}
    (hπ : Prime π) (hspan : p = Ideal.span {π})
    (φ : (p.ResidueField ⊗[R] S) ≃ₐ[p.ResidueField] Polynomial p.ResidueField) :
    ∃ ρ : localizeSubalgebra (K := K) S p →+* Polynomial p.ResidueField,
      Function.Surjective ρ ∧
      (∀ c : localRingAt (K := K) p,
        ρ (algebraMap (localRingAt (K := K) p) (localizeSubalgebra (K := K) S p) c) =
          Polynomial.C (resAt (K := K) p c)) ∧
      (∀ f : localizeSubalgebra (K := K) S p,
        ρ f = 0 ↔ ∃ f' : localizeSubalgebra (K := K) S p,
          f.1 = Polynomial.C (algebraMap R K π) * f'.1) := by
  have hp0 : p ≠ ⊥ := fun h0 ↦ hπ.ne_zero (by
    have hmem : π ∈ (⊥ : Ideal R) := h0 ▸ hspan ▸ Ideal.subset_span rfl
    exact Ideal.mem_bot.mp hmem)
  have : p.IsMaximal := isMaximal_of_isPrime_ne_bot p hp0
  let κ := p.ResidueField
  let Sp := localizeSubalgebra (K := K) S p
  let Op := localRingAt (K := K) p
  let incl : S →+* Sp :=
    { toFun := fun g ↦ ⟨g.1, mem_localizeSubalgebra_of_mem g.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let : Algebra S Sp := incl.toAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid S p.primeCompl) Sp :=
    { map_units := by
        rintro ⟨_, s, hs, rfl⟩
        have hs0 : s ≠ 0 := fun h0 ↦ hs (h0 ▸ p.zero_mem)
        have hsK : algebraMap R K s ≠ 0 :=
          (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs0
        have hinv : Polynomial.C (algebraMap R K s)⁻¹ ∈ Sp := by
          refine ⟨s, hs, ?_⟩
          rw [← map_mul, mul_inv_cancel₀ hsK, map_one]
          exact S.one_mem
        refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
        change Polynomial.C (algebraMap R K s) * Polynomial.C (algebraMap R K s)⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hsK, map_one]
      surj := by
        intro f
        obtain ⟨s, hs, hsf⟩ := f.2
        refine ⟨⟨⟨_, hsf⟩, ⟨algebraMap R S s, s, hs, rfl⟩⟩, Subtype.ext ?_⟩
        change f.1 * Polynomial.C (algebraMap R K s) = Polynomial.C (algebraMap R K s) * f.1
        ring
      exists_of_eq := by
        intro x y h
        have hxy : x = y := Subtype.ext (congr_arg (Subtype.val : Sp → Polynomial K) h)
        exact ⟨1, by rw [hxy]⟩ }
  let ρ₀ : S →+* Polynomial κ :=
    ((φ.restrictScalars R).toAlgHom.comp Algebra.TensorProduct.includeRight).toRingHom
  have hρ₀_alg : ∀ r : R, ρ₀ (algebraMap R S r) = Polynomial.C (algebraMap R κ r) := fun r ↦ by
    change φ ((1 : κ) ⊗ₜ[R] algebraMap R S r) = Polynomial.C (algebraMap R κ r)
    have h1 : (1 : κ) ⊗ₜ[R] algebraMap R S r = algebraMap κ (κ ⊗[R] S) (algebraMap R κ r) := by
      rw [Algebra.algebraMap_eq_smul_one, _root_.TensorProduct.tmul_smul,
        _root_.TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      rfl
    rw [h1, φ.commutes]
    rfl
  let ρ : Sp →+* Polynomial κ :=
    IsLocalization.lift (M := Algebra.algebraMapSubmonoid S p.primeCompl) (S := Sp) (g := ρ₀) (by
      rintro ⟨_, s, hs, rfl⟩
      rw [hρ₀_alg]
      have hsκ : algebraMap R κ s ≠ 0 := by
        rw [ne_eq, Ideal.algebraMap_residueField_eq_zero]
        exact hs
      exact hsκ.isUnit.map Polynomial.C)
  have hρ_incl : ∀ g : S, ρ (incl g) = ρ₀ g := fun g ↦
    IsLocalization.lift_eq (M := Algebra.algebraMapSubmonoid S p.primeCompl) (S := Sp) _ g
  have hρ_C : ∀ c : Op, ρ (algebraMap Op Sp c) = Polynomial.C (resAt (K := K) p c) := by
    intro c
    obtain ⟨r, s, hs, hcs⟩ := c.2
    have hsκ : algebraMap R κ s ≠ 0 := by
      rw [ne_eq, Ideal.algebraMap_residueField_eq_zero]
      exact hs
    have hCs_ne : Polynomial.C (algebraMap R κ s) ≠ 0 :=
      (map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr hsκ
    apply mul_right_cancel₀ hCs_ne
    have h1 : algebraMap Op Sp c * incl (algebraMap R S s) = incl (algebraMap R S r) := by
      apply Subtype.ext
      change Polynomial.C (c : K) * Polynomial.C (algebraMap R K s) =
        Polynomial.C (algebraMap R K r)
      rw [← map_mul, hcs]
    have h2 := congr_arg ρ h1
    rw [ρ.map_mul, hρ_incl, hρ_incl, hρ₀_alg, hρ₀_alg] at h2
    have h3 : resAt (K := K) p c * algebraMap R κ s = algebraMap R κ r := by
      have hc1 : c * algebraMap R (localRingAt (K := K) p) s =
          algebraMap R (localRingAt (K := K) p) r := Subtype.ext hcs
      simpa [map_mul, resAt_algebraMap] using congr_arg (resAt (K := K) p) hc1
    rw [h2, ← map_mul, h3]
  have hρ_surj : Function.Surjective ρ := by
    intro q
    have htmul : ∀ t : κ ⊗[R] S, ∃ g : S, (1 : κ) ⊗ₜ[R] g = t := fun t ↦ by
      induction t using _root_.TensorProduct.inductionOn with
      | tmul a g =>
        obtain ⟨r, rfl⟩ := Ideal.algebraMap_residueField_surjective p a
        refine ⟨r • g, ?_⟩
        rw [_root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul',
          Algebra.smul_def, mul_one]
      | add t₁ t₂ ih₁ ih₂ =>
        obtain ⟨g₁, rfl⟩ := ih₁
        obtain ⟨g₂, rfl⟩ := ih₂
        exact ⟨g₁ + g₂, by rw [_root_.TensorProduct.tmul_add]⟩
    obtain ⟨g, hg⟩ := htmul (φ.symm q)
    refine ⟨incl g, ?_⟩
    rw [hρ_incl]
    change φ ((1 : κ) ⊗ₜ[R] g) = q
    rw [hg, φ.apply_symm_apply]
  have hker : ∀ f : Sp, ρ f = 0 ↔ ∃ f' : Sp, f.1 = Polynomial.C (algebraMap R K π) * f'.1 := by
    intro f
    refine ⟨fun hf ↦ ?_, ?_⟩
    · obtain ⟨s, hs, hsf⟩ := f.2
      let g : S := ⟨Polynomial.C (algebraMap R K s) * f.1, hsf⟩
      have hfg : incl (algebraMap R S s) * f = incl g := Subtype.ext rfl
      have hρg : ρ₀ g = 0 := by
        rw [← hρ_incl, ← hfg, ρ.map_mul, hf, mul_zero]
      have htmul0 : (1 : κ) ⊗ₜ[R] g = 0 := φ.injective (hρg.trans (map_zero φ).symm)
      -- Map `κ ⊗[R] S → S ⧸ (π S)` to extract `π ∣ g` in `S`.
      let Iπ : Ideal S := Ideal.span {algebraMap R S π}
      let eQuot : (R ⧸ p) ≃ₐ[R] κ :=
        AlgEquiv.ofBijective ((Algebra.ofId (R ⧸ p) κ).restrictScalars R)
          (Ideal.bijective_algebraMap_quotient_residueField p)
      let leftMap₀ : (R ⧸ p) →ₐ[R] (S ⧸ Iπ) :=
        Ideal.Quotient.liftₐ p ((Ideal.Quotient.mkₐ R Iπ).comp (Algebra.ofId R S)) fun r hr ↦ by
          rw [hspan, Ideal.mem_span_singleton] at hr
          obtain ⟨t, rfl⟩ := hr
          change Ideal.Quotient.mk Iπ (algebraMap R S (π * t)) = 0
          rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
          exact Iπ.mul_mem_right _ (Ideal.subset_span rfl)
      let leftMap : κ →ₐ[R] (S ⧸ Iπ) := leftMap₀.comp eQuot.symm.toAlgHom
      let ψ : (κ ⊗[R] S) →ₐ[R] (S ⧸ Iπ) :=
        Algebra.TensorProduct.lift leftMap (Ideal.Quotient.mkₐ R Iπ) (fun _ _ ↦ mul_comm _ _)
      have hg_mem : g ∈ Iπ := by
        have h0 : ψ ((1 : κ) ⊗ₜ[R] g) = 0 := by rw [htmul0, map_zero]
        have h1 : ψ ((1 : κ) ⊗ₜ[R] g) = Ideal.Quotient.mk Iπ g := by
          change leftMap 1 * Ideal.Quotient.mkₐ R Iπ g = Ideal.Quotient.mk Iπ g
          rw [map_one, one_mul]
          rfl
        rw [h1, Ideal.Quotient.eq_zero_iff_mem] at h0
        exact h0
      rw [Ideal.mem_span_singleton] at hg_mem
      obtain ⟨g', hg'⟩ := hg_mem
      have hs0 : s ≠ 0 := fun h0 ↦ hs (h0 ▸ p.zero_mem)
      have hsK : algebraMap R K s ≠ 0 :=
        (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs0
      have hf'_mem : Polynomial.C (algebraMap R K s)⁻¹ * g'.1 ∈ Sp := by
        refine ⟨s, hs, ?_⟩
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hsK, map_one, one_mul]
        exact g'.2
      refine ⟨⟨_, hf'_mem⟩, ?_⟩
      have hgs : Polynomial.C (algebraMap R K s) * f.1 =
          Polynomial.C (algebraMap R K π) * g'.1 := congr_arg Subtype.val hg'
      calc
        f.1 = Polynomial.C (algebraMap R K s)⁻¹ * (Polynomial.C (algebraMap R K s) * f.1) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsK, map_one, one_mul]
        _ = Polynomial.C (algebraMap R K π) * (Polynomial.C (algebraMap R K s)⁻¹ * g'.1) := by
          rw [hgs]; ring
    · rintro ⟨f', hf'⟩
      have hmul : f = algebraMap Op Sp (algebraMap R (localRingAt (K := K) p) π) * f' :=
        Subtype.ext hf'
      rw [hmul, ρ.map_mul, hρ_C, resAt_algebraMap]
      have hπ0 : algebraMap R κ π = 0 :=
        Ideal.algebraMap_residueField_eq_zero.mpr (hspan ▸ Ideal.subset_span rfl)
      rw [hπ0, map_zero, zero_mul]
  exact ⟨ρ, hρ_surj, hρ_C, hker⟩

private theorem aeval_map_eq_comp_reduction {R K : Type*} [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {S : Subalgebra R (Polynomial K)}
    {p : Ideal R} [p.IsPrime]
    (ρ : localizeSubalgebra (K := K) S p →+* Polynomial p.ResidueField)
    (hρC : ∀ c : localRingAt (K := K) p,
      ρ (algebraMap (localRingAt (K := K) p) (localizeSubalgebra (K := K) S p) c) =
        Polynomial.C (resAt (K := K) p c))
    (P₀ : Polynomial (localRingAt (K := K) p)) (x : localizeSubalgebra (K := K) S p) :
    ρ (Polynomial.aeval x P₀) = (P₀.map (resAt (K := K) p)).comp (ρ x) := by
  induction P₀ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, ρ.map_add, Polynomial.map_add, Polynomial.add_comp, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, ρ.map_mul, ρ.map_pow, hρC,
      Polynomial.map_monomial, Polynomial.monomial_comp]

private theorem exists_natDegree_one_adjoin_eq_localizeSubalgebra {R K : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Subalgebra R (Polynomial K))
    (hgen : ∀ f : Polynomial K, ∃ d : R, d ≠ 0 ∧ Polynomial.C (algebraMap R K d) * f ∈ S)
    (p : Ideal R) [p.IsPrime] (hp0 : p ≠ ⊥)
    (φ : (p.ResidueField ⊗[R] S) ≃ₐ[p.ResidueField] Polynomial p.ResidueField) :
    ∃ x : Polynomial K, x.natDegree = 1 ∧
      localizeSubalgebra (K := K) S p = Algebra.adjoin (localRingAt (K := K) p) {x} := by
  obtain ⟨π, hπ, hspan⟩ := exists_prime_generator p hp0
  have hπK : algebraMap R K π ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hπ.ne_zero
  obtain ⟨ρ, hρ_surj, hρC, hker⟩ := exists_reduction_map (K := K) S p hπ hspan φ
  let Op := localRingAt (K := K) p
  let Sp := localizeSubalgebra (K := K) S p
  -- Claim A: Any constant polynomial in `S_p` has its value in `O_p`.
  have hconst_mem : ∀ c : K, Polynomial.C c ∈ Sp → c ∈ Op := by
    intro c hc
    by_contra hnot
    have hc0 : c ≠ 0 := fun h0 ↦ hnot (h0 ▸ Op.zero_mem)
    obtain ⟨⟨a, b⟩, hcb⟩ := IsLocalization.surj (nonZeroDivisors R) c
    have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
    have ha0 : a ≠ 0 := by
      intro ha0
      rw [ha0, map_zero] at hcb
      have hbK : algebraMap R K (b : R) ≠ 0 :=
        (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb0
      exact hc0 ((mul_eq_zero.mp hcb).resolve_right hbK)
    obtain ⟨k, a', ha', hnda⟩ := exists_eq_pow_mul_and_not_dvd hπ ha0
    obtain ⟨m, b', hb', hndb⟩ := exists_eq_pow_mul_and_not_dvd hπ hb0
    have ha'_not : a' ∉ p := by rw [hspan, Ideal.mem_span_singleton]; exact hnda
    have hb'_not : b' ∉ p := by rw [hspan, Ideal.mem_span_singleton]; exact hndb
    have hlt : k < m := by
      by_contra hge
      push Not at hge
      apply hnot
      refine ⟨π ^ (k - m) * a', b', hb'_not, ?_⟩
      have hbm : algebraMap R K π ^ m ≠ 0 := pow_ne_zero m hπK
      apply mul_right_cancel₀ hbm
      calc
        c * algebraMap R K b' * algebraMap R K π ^ m = c * algebraMap R K (π ^ m * b') := by
          rw [map_mul, map_pow]; ring
        _ = algebraMap R K (π ^ k * a') := by rw [← hb', hcb, ha']
        _ = algebraMap R K (π ^ (k - m) * a') * algebraMap R K π ^ m := by
          simp only [map_mul, map_pow]
          rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hge]
    let n : ℕ := m - k - 1
    have hmn : m = k + (n + 1) := by omega
    have hu_mem : algebraMap R K a' / algebraMap R K b' ∈ Op := div_mem_localRingAt hb'_not
    let u : Op := ⟨algebraMap R K a' / algebraMap R K b', hu_mem⟩
    have hu_eq : (algebraMap R K π) ^ (n + 1) * c = (u : K) := by
      have hb'0 : b' ≠ 0 := fun h0 ↦ hb'_not (h0 ▸ p.zero_mem)
      have hb'K : algebraMap R K b' ≠ 0 :=
        (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb'0
      have hkK : algebraMap R K π ^ k ≠ 0 := pow_ne_zero k hπK
      apply mul_right_cancel₀ hb'K
      apply mul_right_cancel₀ hkK
      calc
        algebraMap R K π ^ (n + 1) * c * algebraMap R K b' * algebraMap R K π ^ k =
            c * algebraMap R K (π ^ m * b') := by
          rw [hmn, map_mul, map_pow, pow_add]; ring
        _ = algebraMap R K (π ^ k * a') := by rw [← hb', hcb, ha']
        _ = (u : K) * algebraMap R K b' * algebraMap R K π ^ k := by
          change algebraMap R K (π ^ k * a') =
            algebraMap R K a' / algebraMap R K b' * algebraMap R K b' * algebraMap R K π ^ k
          rw [div_mul_cancel₀ _ hb'K, map_mul, map_pow, mul_comm]
    have hCu_ker : ρ (algebraMap Op Sp u) = 0 := by
      rw [hker]
      have hCπn : Polynomial.C (algebraMap R K π ^ n) =
          algebraMap Op (Polynomial K) (algebraMap R Op (π ^ n)) := by
        rw [← map_pow]; rfl
      have hf'_mem : Polynomial.C (algebraMap R K π ^ n) * Polynomial.C c ∈ Sp := by
        rw [hCπn]
        exact Sp.mul_mem (Sp.algebraMap_mem (algebraMap R Op (π ^ n))) hc
      refine ⟨⟨_, hf'_mem⟩, ?_⟩
      change Polynomial.C (u : K) =
        Polynomial.C (algebraMap R K π) * (Polynomial.C (algebraMap R K π ^ n) * Polynomial.C c)
      rw [← hu_eq, pow_succ', map_mul, map_mul, mul_assoc]
    rw [hρC] at hCu_ker
    have hru0 : resAt (K := K) p u = 0 := Polynomial.C_injective (hCu_ker.trans (map_zero _).symm)
    have hru_mul : resAt (K := K) p u * algebraMap R p.ResidueField b' =
        algebraMap R p.ResidueField a' := by
      have hb'0 : b' ≠ 0 := fun h0 ↦ hb'_not (h0 ▸ p.zero_mem)
      have hb'K : algebraMap R K b' ≠ 0 :=
        (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb'0
      have h1 : u * algebraMap R (localRingAt (K := K) p) b' =
          algebraMap R (localRingAt (K := K) p) a' :=
        Subtype.ext (div_mul_cancel₀ _ hb'K)
      simpa [map_mul, resAt_algebraMap] using congr_arg (resAt (K := K) p) h1
    rw [hru0, zero_mul] at hru_mul
    exact ha'_not (Ideal.algebraMap_residueField_eq_zero.mp hru_mul.symm)
  -- Pick a lift `y ∈ S_p` of `Polynomial.X ∈ Polynomial κ`.
  obtain ⟨y, hy⟩ := hρ_surj Polynomial.X
  -- Induction on the denominator bound `M` to find `x ∈ S_p` of degree 1 with
  -- nonconstant reduction.
  have hind : ∀ M : ℕ, ∀ (x : Sp) (hx : x.1.natDegree = 1),
      (∀ j : ℕ, 1 ≤ j →
        (algebraMap R K π) ^ M * ((linearPolyEquiv hx).symm y.1).coeff j ∈ Op) →
      ∃ (x₁ : Sp), x₁.1.natDegree = 1 ∧ 1 ≤ (ρ x₁).natDegree := by
    intro M
    induction M with
    | zero =>
      intro x hx hcoeffs
      by_cases hρx : 1 ≤ (ρ x).natDegree
      · exact ⟨x, hx, hρx⟩
      · exfalso
        have hρx0 : (ρ x).natDegree = 0 := by omega
        let q := (linearPolyEquiv hx).symm y.1
        have hq_ge1 : ∀ j : ℕ, 1 ≤ j → q.coeff j ∈ Op := fun j hj ↦ by
          simpa using hcoeffs j hj
        let q₁ := q - Polynomial.C (q.coeff 0)
        have hq₁_mem : ∀ j : ℕ, q₁.coeff j ∈ Op := fun j ↦ by
          match j with
          | 0 => simp [q₁, Op.zero_mem]
          | j + 1 =>
            have hc : q₁.coeff (j + 1) = q.coeff (j + 1) := by simp [q₁]
            rw [hc]
            exact hq_ge1 (j + 1) (Nat.succ_pos j)
        obtain ⟨P₁, hP₁⟩ := lift_poly_of_coeffs_mem Op q₁ hq₁_mem
        have hq₁_comp : q₁.comp x.1 = (Polynomial.aeval x P₁ : Sp).1 := by
          rw [coe_aeval_subalgebra, ← hP₁, map_subalgebra_comp_eq_aeval]
        have hq0_mem : q.coeff 0 ∈ Op := by
          apply hconst_mem
          have hCeq : Polynomial.C (q.coeff 0) = y.1 - (Polynomial.aeval x P₁ : Sp).1 := by
            rw [← hq₁_comp]
            have hqy : q.comp x.1 = y.1 := (linearPolyEquiv hx).apply_symm_apply y.1
            simp only [q₁, Polynomial.sub_comp, Polynomial.C_comp, hqy, sub_sub_cancel]
          rw [hCeq]
          exact Sp.sub_mem y.2 (Polynomial.aeval x P₁).2
        have hq_all : ∀ j : ℕ, q.coeff j ∈ Op := fun j ↦ by
          match j with
          | 0 => exact hq0_mem
          | j + 1 => exact hq_ge1 (j + 1) (Nat.succ_pos j)
        obtain ⟨Q₀, hQ₀⟩ := lift_poly_of_coeffs_mem Op q hq_all
        have hy_eq : y = Polynomial.aeval x Q₀ := by
          apply Subtype.ext
          rw [coe_aeval_subalgebra, ← map_subalgebra_comp_eq_aeval, hQ₀]
          exact ((linearPolyEquiv hx).apply_symm_apply y.1).symm
        have hdegX : (Polynomial.X : Polynomial p.ResidueField).natDegree = 0 := by
          rw [← hy, hy_eq, aeval_map_eq_comp_reduction ρ hρC, Polynomial.natDegree_comp, hρx0,
            mul_zero]
        simp at hdegX
    | succ M ih =>
      intro x hx hcoeffs
      by_cases hρx : 1 ≤ (ρ x).natDegree
      · exact ⟨x, hx, hρx⟩
      · have hρx0 : (ρ x).natDegree = 0 := by omega
        obtain ⟨c, hc⟩ := resAt_surjective (K := K) p hp0 ((ρ x).coeff 0)
        have hdiff0 : ρ (x - algebraMap Op Sp c) = 0 := by
          rw [ρ.map_sub, hρC, hc, ← Polynomial.eq_C_of_natDegree_eq_zero hρx0, sub_self]
        obtain ⟨x', hx'_eq⟩ := (hker _).mp hdiff0
        have hx'_eq' : x.1 - Polynomial.C (c : K) = Polynomial.C (algebraMap R K π) * x'.1 :=
          hx'_eq
        have hx_rel : x.1 = Polynomial.C (algebraMap R K π) * x'.1 + Polynomial.C (c : K) := by
          linear_combination hx'_eq'
        have hx'_deg : x'.1.natDegree = 1 := by
          have h1 : x'.1 = Polynomial.C (algebraMap R K π)⁻¹ * (x.1 - Polynomial.C (c : K)) := by
            calc
              x'.1 = Polynomial.C ((algebraMap R K π)⁻¹ * algebraMap R K π) * x'.1 := by
                rw [inv_mul_cancel₀ hπK, map_one, one_mul]
              _ = Polynomial.C (algebraMap R K π)⁻¹ * (x.1 - Polynomial.C (c : K)) := by
                rw [map_mul, mul_assoc, ← hx'_eq']
          have hsub_deg : (x.1 - Polynomial.C (c : K)).natDegree = 1 := by
            rw [sub_eq_add_neg, ← map_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
            · exact hx
            · rw [Polynomial.natDegree_C, hx]; omega
          rw [h1, Polynomial.natDegree_C_mul (inv_ne_zero hπK), hsub_deg]
        let q := (linearPolyEquiv hx).symm y.1
        let q' := (linearPolyEquiv hx'_deg).symm y.1
        have hq'_eq : q' = q.comp (Polynomial.C (algebraMap R K π) * Polynomial.X +
            Polynomial.C (c : K)) := by
          apply (linearPolyEquiv hx'_deg).injective
          rw [(linearPolyEquiv hx'_deg).apply_symm_apply, linearPolyEquiv_apply,
            Polynomial.comp_assoc]
          have hcomp_lin :
              (Polynomial.C (algebraMap R K π) * Polynomial.X + Polynomial.C (c : K)).comp x'.1 =
                x.1 := by
            simp [Polynomial.add_comp, Polynomial.mul_comp, hx_rel]
          rw [hcomp_lin]
          exact ((linearPolyEquiv hx).apply_symm_apply y.1).symm
        let P : Polynomial K :=
          Polynomial.C ((algebraMap R K π) ^ (M + 1)) * (q - Polynomial.C (q.coeff 0))
        have hP_mem : ∀ j : ℕ, P.coeff j ∈ Op := fun j ↦ by
          match j with
          | 0 =>
            have h0 : P.coeff 0 = 0 := by
              dsimp only [P]
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self,
                mul_zero]
            rw [h0]
            exact Op.zero_mem
          | j + 1 =>
            have hcP : P.coeff (j + 1) = (algebraMap R K π) ^ (M + 1) * q.coeff (j + 1) := by
              dsimp only [P]
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero]
            rw [hcP]
            exact hcoeffs (j + 1) (Nat.succ_pos j)
        obtain ⟨P₀, hP₀⟩ := lift_poly_of_coeffs_mem Op P hP_mem
        let Q₀ : Polynomial Op :=
          P₀.comp (Polynomial.C (algebraMap R Op π) * Polynomial.X + Polynomial.C c)
        have hQ₀_mapK : Q₀.map Op.val.toRingHom =
            Polynomial.C ((algebraMap R K π) ^ (M + 1)) * (q' - Polynomial.C (q.coeff 0)) := by
          have h1 : Q₀.map Op.val.toRingHom =
              (P₀.map Op.val.toRingHom).comp
                ((Polynomial.C (algebraMap R Op π) * Polynomial.X + Polynomial.C c).map
                  Op.val.toRingHom) := Polynomial.map_comp _ _ _
          rw [h1, hP₀]
          have hlin : (Polynomial.C (algebraMap R Op π) * Polynomial.X + Polynomial.C c).map
              Op.val.toRingHom =
              Polynomial.C (algebraMap R K π) * Polynomial.X + Polynomial.C (c : K) := by
            simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
          rw [hlin]
          dsimp only [P]
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
            Polynomial.C_comp, ← hq'_eq]
        have hQ₀_red : Q₀.map (resAt (K := K) p) =
            Polynomial.C ((P₀.map (resAt (K := K) p)).eval (resAt (K := K) p c)) := by
          rw [Polynomial.map_comp]
          have hlin : (Polynomial.C (algebraMap R Op π) * Polynomial.X + Polynomial.C c).map
              (resAt (K := K) p) = Polynomial.C (resAt (K := K) p c) := by
            dsimp only [Op]
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
              resAt_algebraMap]
            have hπ0 : algebraMap R p.ResidueField π = 0 :=
              Ideal.algebraMap_residueField_eq_zero.mpr (hspan ▸ Ideal.subset_span rfl)
            rw [hπ0, map_zero, zero_mul, zero_add]
          rw [hlin, Polynomial.comp_C]
        refine ih x' hx'_deg fun i hi ↦ ?_
        have hres0 : resAt (K := K) p (Q₀.coeff i) = 0 := by
          rw [← Polynomial.coeff_map, hQ₀_red, Polynomial.coeff_C,
            ite_eq_right_iff.mpr (fun h0 ↦ by omega)]
        obtain ⟨w, hw⟩ := (resAt_eq_zero_iff hspan (Q₀.coeff i)).mp hres0
        have hcoeff_eq : (algebraMap R K π) ^ (M + 1) * q'.coeff i =
            algebraMap R K π * (w : K) := by
          have h1 := congr_arg (fun f : Polynomial K ↦ f.coeff i) hQ₀_mapK
          have h2 : (Q₀.map Op.val.toRingHom).coeff i = (Q₀.coeff i : K) := by
            rw [Polynomial.coeff_map]; rfl
          have h3 : (Polynomial.C ((algebraMap R K π) ^ (M + 1)) *
              (q' - Polynomial.C (q.coeff 0))).coeff i =
              (algebraMap R K π) ^ (M + 1) * q'.coeff i := by
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C,
              ite_eq_right_iff.mpr (fun h0 ↦ by omega), sub_zero]
          rw [h2, h3] at h1
          rw [← h1, hw]
          rfl
        have hdiv : (algebraMap R K π) ^ M * q'.coeff i = (w : K) := by
          apply mul_left_cancel₀ hπK
          calc
            algebraMap R K π * ((algebraMap R K π) ^ M * q'.coeff i) =
                (algebraMap R K π) ^ (M + 1) * q'.coeff i := by rw [pow_succ', mul_assoc]
            _ = algebraMap R K π * (w : K) := hcoeff_eq
        rw [hdiv]
        exact w.2
  -- Start with `x₀ = C d₀ * X ∈ S ⊆ S_p` and run the induction to obtain `x ∈ S_p`
  -- with `deg(ρ x) ≥ 1`.
  obtain ⟨d₀, hd₀, hd₀X⟩ := hgen Polynomial.X
  have hd₀K : algebraMap R K d₀ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hd₀
  let x₀ : Sp := ⟨Polynomial.C (algebraMap R K d₀) * Polynomial.X,
    mem_localizeSubalgebra_of_mem hd₀X⟩
  have hx₀ : x₀.1.natDegree = 1 := by
    change (Polynomial.C (algebraMap R K d₀) * Polynomial.X).natDegree = 1
    rw [Polynomial.natDegree_C_mul hd₀K, Polynomial.natDegree_X]
  obtain ⟨M₀, hM₀⟩ :=
    exists_pow_mul_coeffs_mem_localRingAt hπ hspan ((linearPolyEquiv hx₀).symm y.1)
  obtain ⟨x, hx, hρx⟩ := hind M₀ x₀ hx₀ (fun j _ ↦ hM₀ j)
  -- Now prove `S_p = O_p[x]`.
  refine ⟨x.1, hx, le_antisymm ?_ ?_⟩
  · intro z hz
    let zS : Sp := ⟨z, hz⟩
    let q := (linearPolyEquiv hx).symm z
    have hclear : ∀ M : ℕ,
        (∀ j : ℕ, (algebraMap R K π) ^ M * q.coeff j ∈ Op) → ∀ j : ℕ, q.coeff j ∈ Op := by
      intro M
      induction M with
      | zero => intro h j; simpa using h j
      | succ M ih =>
        intro h
        let P : Polynomial K := Polynomial.C ((algebraMap R K π) ^ (M + 1)) * q
        have hP_mem : ∀ j : ℕ, P.coeff j ∈ Op := fun j ↦ by
          dsimp only [P]
          rw [Polynomial.coeff_C_mul]
          exact h j
        obtain ⟨P₀, hP₀⟩ := lift_poly_of_coeffs_mem Op P hP_mem
        have haeval_eq : Polynomial.aeval x P₀ =
            algebraMap Op Sp (algebraMap R (localRingAt (K := K) p) (π ^ (M + 1))) * zS := by
          apply Subtype.ext
          rw [coe_aeval_subalgebra, ← map_subalgebra_comp_eq_aeval, hP₀]
          change (Polynomial.C ((algebraMap R K π) ^ (M + 1)) * q).comp x.1 =
            Polynomial.C (algebraMap R K (π ^ (M + 1))) * z
          have hqz : q.comp x.1 = z := (linearPolyEquiv hx).apply_symm_apply z
          rw [Polynomial.mul_comp, Polynomial.C_comp, hqz]
          simp only [map_pow]
        have hcomp0 : (P₀.map (resAt (K := K) p)).comp (ρ x) = 0 := by
          rw [← aeval_map_eq_comp_reduction ρ hρC, haeval_eq, ρ.map_mul, hρC, resAt_algebraMap]
          have hπ0 : algebraMap R p.ResidueField π = 0 :=
            Ideal.algebraMap_residueField_eq_zero.mpr (hspan ▸ Ideal.subset_span rfl)
          rw [map_pow, hπ0, zero_pow (Nat.succ_ne_zero M), map_zero, zero_mul]
        have hP₀_red0 : P₀.map (resAt (K := K) p) = 0 :=
          comp_eq_zero_of_natDegree_pos hρx hcomp0
        refine ih fun j ↦ ?_
        have hres0 : resAt (K := K) p (P₀.coeff j) = 0 := by
          rw [← Polynomial.coeff_map, hP₀_red0, Polynomial.coeff_zero]
        obtain ⟨w, hw⟩ := (resAt_eq_zero_iff hspan (P₀.coeff j)).mp hres0
        have hcoeff_eq : (algebraMap R K π) ^ (M + 1) * q.coeff j =
            algebraMap R K π * (w : K) := by
          have h1 := congr_arg (fun f : Polynomial K ↦ f.coeff j) hP₀
          have h2 : (P₀.map Op.val.toRingHom).coeff j = (P₀.coeff j : K) := by
            rw [Polynomial.coeff_map]; rfl
          rw [h2] at h1
          have h3 : P.coeff j = (algebraMap R K π) ^ (M + 1) * q.coeff j := by
            dsimp only [P]
            rw [Polynomial.coeff_C_mul]
          rw [← h3, ← h1, hw]
          rfl
        have hdiv : (algebraMap R K π) ^ M * q.coeff j = (w : K) := by
          apply mul_left_cancel₀ hπK
          calc
            algebraMap R K π * ((algebraMap R K π) ^ M * q.coeff j) =
                (algebraMap R K π) ^ (M + 1) * q.coeff j := by rw [pow_succ', mul_assoc]
            _ = algebraMap R K π * (w : K) := hcoeff_eq
        rw [hdiv]
        exact w.2
    obtain ⟨M, hM⟩ := exists_pow_mul_coeffs_mem_localRingAt hπ hspan q
    obtain ⟨Q₀, hQ₀⟩ := lift_poly_of_coeffs_mem Op q (hclear M hM)
    have hz_eq : z = Polynomial.aeval x.1 Q₀ := by
      rw [← map_subalgebra_comp_eq_aeval, hQ₀]
      exact ((linearPolyEquiv hx).apply_symm_apply z).symm
    rw [hz_eq, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨Q₀, rfl⟩
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact x.2

end DVRLemma

/-! ### 3. PID globalization via partial fractions and conductor ideals -/

section PIDGlobalization

private theorem exists_partial_fraction {R K : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {p : Ideal R} [p.IsPrime] {π : R} (hπ : Prime π) (hspan : p = Ideal.span {π}) (c : K) :
    ∃ w : K, w - c ∈ localRingAt (K := K) p ∧
      ∀ (q : Ideal R) [q.IsPrime], q ≠ ⊥ → q ≠ p → w ∈ localRingAt (K := K) q := by
  have hp0 : p ≠ ⊥ := fun h0 ↦ hπ.ne_zero (by
    have hmem : π ∈ (⊥ : Ideal R) := h0 ▸ hspan ▸ Ideal.subset_span rfl
    exact Ideal.mem_bot.mp hmem)
  have hp_max : p.IsMaximal := isMaximal_of_isPrime_ne_bot p hp0
  obtain ⟨⟨r, s⟩, hcs⟩ := IsLocalization.surj (nonZeroDivisors R) c
  have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
  obtain ⟨n, t, hst, hndt⟩ := exists_eq_pow_mul_and_not_dvd hπ hs0
  have hcop : IsCoprime (π ^ n) t := (hπ.coprime_iff_not_dvd.mpr hndt).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  let w : K := algebraMap R K (r * v) / algebraMap R K (π ^ n)
  have ht_not : t ∉ p := by rw [hspan, Ideal.mem_span_singleton]; exact hndt
  have ht0 : t ≠ 0 := fun h0 ↦ ht_not (h0 ▸ p.zero_mem)
  have hπn0 : π ^ n ≠ 0 := pow_ne_zero n hπ.ne_zero
  have htK : algebraMap R K t ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ht0
  have hπnK : algebraMap R K (π ^ n) ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hπn0
  refine ⟨w, ?_, ?_⟩
  · have hdiff : w - c = algebraMap R K (-(r * u)) / algebraMap R K t := by
      apply mul_right_cancel₀ htK
      apply mul_right_cancel₀ hπnK
      have hcs' : c * (algebraMap R K (π ^ n) * algebraMap R K t) = algebraMap R K r := by
        rw [← map_mul, ← hst]; exact hcs
      have huvK : algebraMap R K u * algebraMap R K (π ^ n) +
          algebraMap R K v * algebraMap R K t = 1 := by
        simpa [map_add, map_mul] using congr_arg (algebraMap R K) huv
      calc
        (w - c) * algebraMap R K t * algebraMap R K (π ^ n) =
            (w * algebraMap R K (π ^ n)) * algebraMap R K t -
              c * (algebraMap R K (π ^ n) * algebraMap R K t) := by ring
        _ = algebraMap R K r * (algebraMap R K v * algebraMap R K t - 1) := by
          simp only [w, div_mul_cancel₀ _ hπnK, hcs', map_mul]; ring
        _ = algebraMap R K r * (-(algebraMap R K u * algebraMap R K (π ^ n))) := by
          congr 1; linear_combination huvK
        _ = algebraMap R K (-(r * u)) / algebraMap R K t * algebraMap R K t *
              algebraMap R K (π ^ n) := by
          rw [div_mul_cancel₀ _ htK, map_neg, map_mul]; ring
    rw [hdiff]
    exact div_mem_localRingAt ht_not
  · intro q _ _ hqp
    have hπ_not_q : π ∉ q := by
      intro hπq
      have hle : p ≤ q := by rw [hspan, Ideal.span_singleton_le_iff_mem]; exact hπq
      exact hqp (hp_max.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
    have hπn_not_q : π ^ n ∉ q := fun h ↦ hπ_not_q (Ideal.IsPrime.mem_of_pow_mem inferInstance n h)
    exact div_mem_localRingAt hπn_not_q

private theorem mem_subalgebra_of_local_denominators {R K : Type*} [CommRing R]
    [Field K] [Algebra R K] (T : Subalgebra R (Polynomial K)) (f : Polynomial K)
    (hgen : ∃ d : R, d ≠ 0 ∧ Polynomial.C (algebraMap R K d) * f ∈ T)
    (hloc : ∀ (m : Ideal R) [m.IsMaximal], m ≠ ⊥ →
      ∃ s : R, s ∉ m ∧ Polynomial.C (algebraMap R K s) * f ∈ T) :
    f ∈ T := by
  let I : Ideal R :=
    { carrier := {r : R | Polynomial.C (algebraMap R K r) * f ∈ T}
      add_mem' := fun {a b} ha hb ↦ by
        change Polynomial.C (algebraMap R K (a + b)) * f ∈ T
        rw [map_add, map_add, add_mul]
        exact T.add_mem ha hb
      zero_mem' := by change Polynomial.C (algebraMap R K 0) * f ∈ T; simp
      smul_mem' := fun a {b} hb ↦ by
        change Polynomial.C (algebraMap R K (a * b)) * f ∈ T
        rw [map_mul, map_mul, mul_assoc]
        have ha : Polynomial.C (algebraMap R K a) = algebraMap R (Polynomial K) a := rfl
        rw [ha]
        exact T.mul_mem (T.algebraMap_mem a) hb }
  have hItop : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal I hne
    by_cases hm0 : m = ⊥
    · obtain ⟨d, hd0, hdf⟩ := hgen
      have hd_bot : d ∈ (⊥ : Ideal R) := hm0 ▸ hle hdf
      exact hd0 (Ideal.mem_bot.mp hd_bot)
    · obtain ⟨s, hs_not, hsf⟩ := hloc m hm0
      exact hs_not (hle hsf)
  have h1 : (1 : R) ∈ I := hItop ▸ Submodule.mem_top
  simpa [I] using h1

/-- **PID affine line fibration theorem**: over any principal ideal domain `R`, every flat
finite-type `R`-algebra `B` with schematic affine line fibers over $\mathrm{Spec}(R)$ is
isomorphic over `R` to `Polynomial R`. -/
public theorem nonempty_algEquiv_polynomial_of_pid_affineLineFibers
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {B : Type u} [CommRing B] [Algebra R B] [Algebra.FiniteType R B] [Module.Flat R B]
    (hfib : ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((p.ResidueField ⊗[R] B) ≃ₐ[p.ResidueField] Polynomial p.ResidueField)) :
    Nonempty (B ≃ₐ[R] Polynomial R) := by
  classical
  let K := (⊥ : Ideal R).ResidueField
  obtain ⟨φ₀⟩ := hfib (⊥ : Ideal R)
  -- Flatness embeds `B` into the generic fiber `K ⊗[R] B ≃ₐ[K] Polynomial K`.
  have hinj_ι : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B) := by
    have hinj_alg : Function.Injective (Algebra.linearMap R K) := IsFractionRing.injective R K
    have hinj_rT : Function.Injective (LinearMap.rTensor B (Algebra.linearMap R K)) :=
      Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap R K) hinj_alg
    intro b₁ b₂ hb
    apply (_root_.TensorProduct.lid R B).symm.injective
    apply hinj_rT
    simpa [Algebra.TensorProduct.includeRight_apply] using hb
  let j : B →ₐ[R] Polynomial K :=
    (φ₀.restrictScalars R).toAlgHom.comp Algebra.TensorProduct.includeRight
  have hj_inj : Function.Injective j := φ₀.injective.comp hinj_ι
  let S : Subalgebra R (Polynomial K) := j.range
  let eBS : B ≃ₐ[R] S := AlgEquiv.ofInjective j hj_inj
  have hFT_S : Algebra.FiniteType R S :=
    Algebra.FiniteType.of_surjective eBS.toAlgHom eBS.surjective
  have hgen : ∀ f : Polynomial K, ∃ d : R, d ≠ 0 ∧ Polynomial.C (algebraMap R K d) * f ∈ S := by
    intro f
    have htmul : ∀ t : K ⊗[R] B, ∃ (d : R) (b : B), d ≠ 0 ∧ d • t = (1 : K) ⊗ₜ[R] b := by
      intro t
      induction t using _root_.TensorProduct.inductionOn with
      | tmul c b =>
        obtain ⟨⟨r, s⟩, hcs⟩ := IsLocalization.surj (nonZeroDivisors R) c
        refine ⟨(s : R), r • b, nonZeroDivisors.ne_zero s.2, ?_⟩
        rw [_root_.TensorProduct.smul_tmul', Algebra.smul_def, mul_comm, hcs,
          _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul',
          Algebra.smul_def, mul_one]
      | add t₁ t₂ ih₁ ih₂ =>
        obtain ⟨d₁, b₁, hd₁, h₁⟩ := ih₁
        obtain ⟨d₂, b₂, hd₂, h₂⟩ := ih₂
        refine ⟨d₁ * d₂, d₂ • b₁ + d₁ • b₂, mul_ne_zero hd₁ hd₂, ?_⟩
        calc
          (d₁ * d₂) • (t₁ + t₂) = (d₁ * d₂) • t₁ + (d₁ * d₂) • t₂ := smul_add _ _ _
          _ = d₂ • (d₁ • t₁) + d₁ • (d₂ • t₂) := by
            congr 1
            · rw [mul_comm, mul_smul]
            · rw [mul_smul]
          _ = d₂ • ((1 : K) ⊗ₜ[R] b₁) + d₁ • ((1 : K) ⊗ₜ[R] b₂) := by rw [h₁, h₂]
          _ = (1 : K) ⊗ₜ[R] (d₂ • b₁ + d₁ • b₂) := by
            rw [_root_.TensorProduct.tmul_add, _root_.TensorProduct.tmul_smul,
              _root_.TensorProduct.tmul_smul]
    obtain ⟨d, b, hd0, hdb⟩ := htmul (φ₀.symm f)
    refine ⟨d, hd0, ⟨b, ?_⟩⟩
    change φ₀ ((1 : K) ⊗ₜ[R] b) = Polynomial.C (algebraMap R K d) * f
    rw [← hdb, Algebra.smul_def, map_mul]
    have h1 : φ₀ (algebraMap R (K ⊗[R] B) d) = Polynomial.C (algebraMap R K d) := by
      rw [IsScalarTower.algebraMap_apply R K (K ⊗[R] B), φ₀.commutes]
      rfl
    rw [h1, φ₀.apply_symm_apply]
  -- Transfer `hfib` from `B` to `S`.
  have hfib_S : ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((p.ResidueField ⊗[R] S) ≃ₐ[p.ResidueField] Polynomial p.ResidueField) := by
    intro p _
    obtain ⟨φp⟩ := hfib p
    exact ⟨(Algebra.TensorProduct.congr
      (AlgEquiv.refl : p.ResidueField ≃ₐ[p.ResidueField] p.ResidueField) eBS.symm).trans φp⟩
  -- Choose a single nonzero `h ∈ R` outside whose prime factors `S_q = O_q[X]`.
  obtain ⟨d₀, hd₀_ne, hd₀X⟩ := hgen Polynomial.X
  obtain ⟨G, hG⟩ := hFT_S.out
  have hdenom : ∀ g : S, ∃ d : R, d ≠ 0 ∧
      ∀ n : ℕ, ∃ r : R, algebraMap R K d * g.1.coeff n = algebraMap R K r := by
    intro g
    have hcoeff : ∀ n : ℕ, ∃ s : R, s ≠ 0 ∧ ∃ r : R,
        algebraMap R K s * g.1.coeff n = algebraMap R K r := fun n ↦ by
      obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) (g.1.coeff n)
      exact ⟨s.1, nonZeroDivisors.ne_zero s.2, r, by rw [mul_comm]; exact hs⟩
    choose s hs_ne r hr using hcoeff
    refine ⟨∏ n ∈ g.1.support, s n, Finset.prod_ne_zero_iff.mpr (fun n _ ↦ hs_ne n), fun n ↦ ?_⟩
    by_cases hn : n ∈ g.1.support
    · let rest := ∏ m ∈ g.1.support.erase n, s m
      refine ⟨rest * r n, ?_⟩
      have hprod : (∏ m ∈ g.1.support, s m) = rest * s n := by
        rw [← Finset.mul_prod_erase g.1.support s hn, mul_comm]
      rw [hprod, map_mul, mul_assoc, hr n, ← map_mul]
    · refine ⟨0, ?_⟩
      rw [Polynomial.notMem_support_iff.mp hn, mul_zero, map_zero]
  choose dg hdg_ne hdg using hdenom
  let h : R := d₀ * ∏ g ∈ G, dg g
  have hh_ne : h ≠ 0 :=
    mul_ne_zero hd₀_ne (Finset.prod_ne_zero_iff.mpr fun g _ ↦ hdg_ne g)
  have haway : ∀ (q : Ideal R) [q.IsPrime], h ∉ q →
      localizeSubalgebra (K := K) S q = Algebra.adjoin (localRingAt (K := K) q) {Polynomial.X} := by
    intro q _ hhq
    have hd₀_not : d₀ ∉ q := fun h0 ↦ hhq (q.mul_mem_right _ h0)
    have hdg_not : ∀ g ∈ G, dg g ∉ q := fun g hg h0 ↦
      hhq (q.mul_mem_left d₀ (by
        rw [← Finset.mul_prod_erase G dg hg]
        exact q.mul_mem_right _ h0))
    apply le_antisymm
    · intro f ⟨s, hs, hsf⟩
      have hS_le : S ≤
          (Algebra.adjoin (localRingAt (K := K) q) {Polynomial.X}).restrictScalars R := by
        have htop : (⊤ : Subalgebra R S) ≤
            ((Algebra.adjoin (localRingAt (K := K) q) {Polynomial.X}).restrictScalars R).comap
              S.val := by
          rw [← hG, Algebra.adjoin_le_iff]
          intro g hg
          change g.1 ∈ Algebra.adjoin (localRingAt (K := K) q) {Polynomial.X}
          have hg_coeffs : ∀ n : ℕ, g.1.coeff n ∈ localRingAt (K := K) q := fun n ↦ by
            obtain ⟨r, hr⟩ := hdg g n
            exact ⟨r, dg g, hdg_not g hg, by rw [mul_comm]; exact hr⟩
          obtain ⟨P₀, hP₀⟩ := lift_poly_of_coeffs_mem (localRingAt (K := K) q) g.1 hg_coeffs
          have hg_eq : g.1 = Polynomial.aeval Polynomial.X P₀ := by
            rw [← map_subalgebra_comp_eq_aeval, hP₀, Polynomial.comp_X]
          rw [hg_eq, Algebra.adjoin_singleton_eq_range_aeval]
          exact ⟨P₀, rfl⟩
        intro a ha
        exact htop (Algebra.mem_top : (⟨a, ha⟩ : S) ∈ ⊤)
      have hsf_adj : Polynomial.C (algebraMap R K s) * f ∈
          Algebra.adjoin (localRingAt (K := K) q) {Polynomial.X} := hS_le hsf
      have hs0 : s ≠ 0 := fun h0 ↦ hs (h0 ▸ q.zero_mem)
      have hsK : algebraMap R K s ≠ 0 :=
        (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs0
      have hsinv : (algebraMap R K s)⁻¹ ∈ localRingAt (K := K) q := by
        simpa using (div_mem_localRingAt (K := K) (r := 1) hs)
      have hf_eq : f = algebraMap (localRingAt (K := K) q) (Polynomial K) ⟨_, hsinv⟩ *
          (Polynomial.C (algebraMap R K s) * f) := by
        change f = Polynomial.C (algebraMap R K s)⁻¹ * (Polynomial.C (algebraMap R K s) * f)
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsK, map_one, one_mul]
      rw [hf_eq]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hsf_adj
    · rw [Algebra.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨d₀, hd₀_not, hd₀X⟩
  -- Finite set `P` of nonzero prime ideals dividing `h`.
  let P : Finset (Ideal R) :=
    (UniqueFactorizationMonoid.factors h).toFinset.image fun f ↦ Ideal.span {f}
  have hP_prime : ∀ p ∈ P, p.IsPrime ∧ p ≠ ⊥ := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    have hfirr : Irreducible f :=
      UniqueFactorizationMonoid.irreducible_of_factor f (Multiset.mem_toFinset.mp hf)
    have hfprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hfirr
    refine ⟨(Ideal.span_singleton_prime hfprime.ne_zero).mpr hfprime, fun hbot ↦ ?_⟩
    exact hfprime.ne_zero (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
  have hnot_mem_P : ∀ (q : Ideal R) [q.IsPrime], q ≠ ⊥ → q ∉ P → h ∉ q := by
    intro q _ _ hqP hhq
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hh_ne
    have hprod_mem : (UniqueFactorizationMonoid.factors h).prod ∈ q := by
      have h1 : (UniqueFactorizationMonoid.factors h).prod = h * (u⁻¹ : Rˣ) := by
        calc
          (UniqueFactorizationMonoid.factors h).prod =
              (UniqueFactorizationMonoid.factors h).prod * (u : R) * (u⁻¹ : Rˣ) :=
            (Units.mul_inv_cancel_right _ u).symm
          _ = h * (u⁻¹ : Rˣ) := by rw [hu]
      rw [h1]
      exact q.mul_mem_right _ hhq
    obtain ⟨f, hf_mem, hfq⟩ :=
      (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem inferInstance _).mp hprod_mem
    have hfirr : Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor f hf_mem
    have hfmax : (Ideal.span {f}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hfirr
    have hle : Ideal.span {f} ≤ q := by rw [Ideal.span_singleton_le_iff_mem]; exact hfq
    have heq : Ideal.span {f} = q :=
      hfmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle
    exact hqP (Finset.mem_image.mpr ⟨f, Multiset.mem_toFinset.mpr hf_mem, heq⟩)
  -- For each `p ∈ P`, get prime generator `π_p` and DVR generator `x_p`.
  have hP_data : ∀ p : P, ∃ (π : R) (x : Polynomial K),
      Prime π ∧ p.1 = Ideal.span {π} ∧ x.natDegree = 1 ∧
        ∀ [p.1.IsPrime],
          localizeSubalgebra (K := K) S p.1 = Algebra.adjoin (localRingAt (K := K) p.1) {x} := by
    intro p
    have : p.1.IsPrime := (hP_prime p.1 p.2).1
    have hp0 : p.1 ≠ ⊥ := (hP_prime p.1 p.2).2
    obtain ⟨π, hπ, hspan⟩ := exists_prime_generator p.1 hp0
    obtain ⟨φp⟩ := hfib_S p.1
    obtain ⟨x, hx, hadj⟩ :=
      exists_natDegree_one_adjoin_eq_localizeSubalgebra (K := K) S hgen p.1 hp0 φp
    exact ⟨π, x, hπ, hspan, hx, hadj⟩
  choose πP xP hπP hspanP hxP_deg hSP using hP_data
  have haP_ne : ∀ p : P, (xP p).coeff 1 ≠ 0 := fun p ↦ by
    have hlc : (xP p).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr
        (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hxP_deg p]; omega))
    simpa [Polynomial.leadingCoeff, hxP_deg p] using hlc
  -- Extract the exact `π_p`-adic exponent `eP p : ℤ` of `a_p = (xP p).coeff 1`.
  have haP_decomp : ∀ p : P, ∃ (e : ℤ) (r' s' : R),
      ¬ πP p ∣ r' ∧ ¬ πP p ∣ s' ∧
        (xP p).coeff 1 =
          (algebraMap R K (πP p)) ^ e * (algebraMap R K r' / algebraMap R K s') := by
    intro p
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors R) ((xP p).coeff 1)
    have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hrs
      have hsK : algebraMap R K (s : R) ≠ 0 :=
        (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs0
      exact haP_ne p ((mul_eq_zero.mp hrs).resolve_right hsK)
    obtain ⟨m, r', hr', hndr⟩ := exists_eq_pow_mul_and_not_dvd (hπP p) hr0
    obtain ⟨n, s', hs', hnds⟩ := exists_eq_pow_mul_and_not_dvd (hπP p) hs0
    refine ⟨(m : ℤ) - (n : ℤ), r', s', hndr, hnds, ?_⟩
    have hs'0 : s' ≠ 0 := fun h0 ↦ hnds (h0 ▸ dvd_zero _)
    have hs'K : algebraMap R K s' ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs'0
    have hπK : algebraMap R K (πP p) ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr (hπP p).ne_zero
    have hsK : algebraMap R K (s : R) ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs0
    apply mul_right_cancel₀ hsK
    rw [hrs, hr', hs', map_mul, map_mul, map_pow, map_pow, zpow_sub₀ hπK, zpow_natCast,
      zpow_natCast]
    field_simp [hπK, hs'K]
  choose eP r'P s'P hndrP hndsP haP_eq using haP_decomp
  -- Define global scaling `a ∈ Kˣ`.
  let a : K := ∏ p : P, (algebraMap R K (πP p)) ^ (eP p)
  have ha_ne : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦
    zpow_ne_zero (eP p)
      ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr (hπP p).ne_zero)
  have hπ_unit_other : ∀ (p : P) (q : Ideal R) [q.IsPrime], q ≠ p.1 →
      (algebraMap R K (πP p)) ^ (eP p) ∈ localRingAt (K := K) q ∧
        ((algebraMap R K (πP p)) ^ (eP p))⁻¹ ∈ localRingAt (K := K) q := by
    intro p q _ hqp
    have : p.1.IsPrime := (hP_prime p.1 p.2).1
    have hp_max : p.1.IsMaximal := isMaximal_of_isPrime_ne_bot p.1 (hP_prime p.1 p.2).2
    have hπ_not_q : πP p ∉ q := by
      intro hmem
      have hle : p.1 ≤ q := by rw [hspanP p, Ideal.span_singleton_le_iff_mem]; exact hmem
      exact hqp (hp_max.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
    have hmem : algebraMap R K (πP p) ∈ localRingAt (K := K) q :=
      (localRingAt (K := K) q).algebraMap_mem (πP p)
    have hinv : (algebraMap R K (πP p))⁻¹ ∈ localRingAt (K := K) q := by
      simpa using (div_mem_localRingAt (K := K) (r := 1) hπ_not_q)
    have hzpow_mem : ∀ k : ℤ, (algebraMap R K (πP p)) ^ k ∈ localRingAt (K := K) q := by
      intro k
      cases k with
      | ofNat n =>
        simpa using (localRingAt (K := K) q).pow_mem hmem n
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow]
        exact (localRingAt (K := K) q).pow_mem hinv (n + 1)
    exact ⟨hzpow_mem (eP p), by rw [← zpow_neg]; exact hzpow_mem (-(eP p))⟩
  have ha_unit_away : ∀ (q : Ideal R) [q.IsPrime], q ∉ P →
      a ∈ localRingAt (K := K) q ∧ a⁻¹ ∈ localRingAt (K := K) q := by
    intro q _ hqP
    refine ⟨Subalgebra.prod_mem _ fun p _ ↦ (hπ_unit_other p q (fun h ↦ hqP (h ▸ p.2))).1, ?_⟩
    dsimp only [a]
    rw [← Finset.prod_inv_distrib]
    exact Subalgebra.prod_mem _ fun p _ ↦ (hπ_unit_other p q (fun h ↦ hqP (h ▸ p.2))).2
  have ha_div_unit_P : ∀ (p₀ : P) [p₀.1.IsPrime],
      a / (xP p₀).coeff 1 ∈ localRingAt (K := K) p₀.1 ∧
        (a / (xP p₀).coeff 1)⁻¹ ∈ localRingAt (K := K) p₀.1 := by
    intro p₀ _
    have hr'_not : r'P p₀ ∉ p₀.1 := by
      rw [hspanP p₀, Ideal.mem_span_singleton]; exact hndrP p₀
    have hs'_not : s'P p₀ ∉ p₀.1 := by
      rw [hspanP p₀, Ideal.mem_span_singleton]; exact hndsP p₀
    have hr'0 : r'P p₀ ≠ 0 := fun h0 ↦ hr'_not (h0 ▸ p₀.1.zero_mem)
    have hs'0 : s'P p₀ ≠ 0 := fun h0 ↦ hs'_not (h0 ▸ p₀.1.zero_mem)
    have hr'K : algebraMap R K (r'P p₀) ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr'0
    have hs'K : algebraMap R K (s'P p₀) ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs'0
    have hπK : algebraMap R K (πP p₀) ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr (hπP p₀).ne_zero
    have hπeK : (algebraMap R K (πP p₀)) ^ (eP p₀) ≠ 0 := zpow_ne_zero (eP p₀) hπK
    let rest := ∏ p ∈ Finset.univ.erase p₀, (algebraMap R K (πP p)) ^ (eP p)
    have hsplit : a = rest * (algebraMap R K (πP p₀)) ^ (eP p₀) := by
      dsimp only [a, rest]
      rw [← Finset.mul_prod_erase Finset.univ (fun p : P ↦ (algebraMap R K (πP p)) ^ (eP p))
        (Finset.mem_univ p₀), mul_comm]
    have hratio : a / (xP p₀).coeff 1 =
        rest * (algebraMap R K (s'P p₀) / algebraMap R K (r'P p₀)) := by
      rw [hsplit, haP_eq p₀]
      field_simp [hπeK, hr'K, hs'K]
    have hrest_mem : rest ∈ localRingAt (K := K) p₀.1 :=
      Subalgebra.prod_mem _ fun p hp ↦
        (hπ_unit_other p p₀.1 (fun h ↦ (Finset.mem_erase.mp hp).1 (Subtype.ext h.symm))).1
    have hrest_inv : rest⁻¹ ∈ localRingAt (K := K) p₀.1 := by
      dsimp only [rest]
      rw [← Finset.prod_inv_distrib]
      exact Subalgebra.prod_mem _ fun p hp ↦
        (hπ_unit_other p p₀.1 (fun h ↦ (Finset.mem_erase.mp hp).1 (Subtype.ext h.symm))).2
    refine ⟨?_, ?_⟩
    · rw [hratio]
      exact (localRingAt (K := K) p₀.1).mul_mem hrest_mem (div_mem_localRingAt hr'_not)
    · rw [hratio, mul_inv, inv_div]
      exact (localRingAt (K := K) p₀.1).mul_mem hrest_inv (div_mem_localRingAt hs'_not)
  -- Construct global shift `b ∈ K` by summing partial fractions over `P`.
  have hpf : ∀ p : P, ∃ w : K,
      (∀ [p.1.IsPrime], w - (a / (xP p).coeff 1) * (xP p).coeff 0 ∈ localRingAt (K := K) p.1) ∧
      ∀ (q : Ideal R) [q.IsPrime], q ≠ ⊥ → q ≠ p.1 → w ∈ localRingAt (K := K) q := by
    intro p
    have : p.1.IsPrime := (hP_prime p.1 p.2).1
    obtain ⟨w, h1, h2⟩ :=
      exists_partial_fraction (hπP p) (hspanP p) ((a / (xP p).coeff 1) * (xP p).coeff 0)
    exact ⟨w, h1, h2⟩
  choose wP hwP_at hwP_other using hpf
  let b : K := ∑ p : P, wP p
  -- Set `z = C a * X + C b` and verify `S_q = O_q[z]` for every nonzero prime `q`.
  let z : Polynomial K := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hz_deg : z.natDegree = 1 := by
    have h1 : (Polynomial.C a * Polynomial.X).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul ha_ne, Polynomial.natDegree_X]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [Polynomial.natDegree_C, h1]; omega
  have hlocal_eq : ∀ (q : Ideal R) [q.IsPrime], q ≠ ⊥ →
      localizeSubalgebra (K := K) S q = Algebra.adjoin (localRingAt (K := K) q) {z} := by
    intro q _ hq0
    by_cases hqP : q ∈ P
    · let p₀ : P := ⟨q, hqP⟩
      have hSq : localizeSubalgebra (K := K) S q =
          Algebra.adjoin (localRingAt (K := K) q) {xP p₀} := hSP p₀
      rw [hSq]
      have hu := ha_div_unit_P p₀
      have hu0 : a / (xP p₀).coeff 1 ≠ 0 := div_ne_zero ha_ne (haP_ne p₀)
      have hv : b - (a / (xP p₀).coeff 1) * (xP p₀).coeff 0 ∈ localRingAt (K := K) q := by
        have hsplit : b - (a / (xP p₀).coeff 1) * (xP p₀).coeff 0 =
            (wP p₀ - (a / (xP p₀).coeff 1) * (xP p₀).coeff 0) +
              ∑ p ∈ Finset.univ.erase p₀, wP p := by
          dsimp only [b]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
          ring
        rw [hsplit]
        refine (localRingAt (K := K) q).add_mem (hwP_at p₀) (Subalgebra.sum_mem _ fun p hp ↦ ?_)
        exact hwP_other p q hq0 (fun heq ↦ (Finset.mem_erase.mp hp).1 (Subtype.ext heq.symm))
      have hz_eq : z = Polynomial.C (a / (xP p₀).coeff 1) * xP p₀ +
          Polynomial.C (b - (a / (xP p₀).coeff 1) * (xP p₀).coeff 0) := by
        let ap : K := (xP p₀).coeff 1
        let bp : K := (xP p₀).coeff 0
        have hxP_lin : xP p₀ = Polynomial.C ap * Polynomial.X + Polynomial.C bp :=
          eq_C_mul_X_add_C_of_natDegree_eq_one (hxP_deg p₀)
        change z = Polynomial.C (a / ap) * xP p₀ + Polynomial.C (b - a / ap * bp)
        rw [hxP_lin]
        dsimp only [z]
        have hcancel : a / ap * ap = a := div_mul_cancel₀ a (haP_ne p₀)
        calc
          Polynomial.C a * Polynomial.X + Polynomial.C b =
              Polynomial.C (a / ap * ap) * Polynomial.X +
                Polynomial.C (a / ap * bp + (b - a / ap * bp)) := by rw [hcancel]; ring_nf
          _ = Polynomial.C (a / ap) * (Polynomial.C ap * Polynomial.X + Polynomial.C bp) +
                Polynomial.C (b - a / ap * bp) := by
            simp only [map_add, map_mul]; ring
      rw [hz_eq]
      exact (adjoin_linear_eq (localRingAt (K := K) q) (xP p₀) hu.1 hu.2 hu0 hv).symm
    · rw [haway q (hnot_mem_P q hq0 hqP)]
      have hu := ha_unit_away q hqP
      have hb_mem : b ∈ localRingAt (K := K) q :=
        Subalgebra.sum_mem _ fun p _ ↦ hwP_other p q hq0 (fun heq ↦ hqP (heq ▸ p.2))
      exact (adjoin_linear_eq (localRingAt (K := K) q) Polynomial.X hu.1 hu.2 ha_ne hb_mem).symm
  -- Local-to-global equality `S = Algebra.adjoin R {z}` via conductor ideals.
  have hz_mem_S : z ∈ S := by
    refine mem_subalgebra_of_local_denominators S z (hgen z) fun m hm_max hm0 ↦ ?_
    have : m.IsPrime := hm_max.isPrime
    have hz_loc : z ∈ localizeSubalgebra (K := K) S m := by
      rw [hlocal_eq m hm0]
      exact Algebra.subset_adjoin rfl
    exact hz_loc
  have hS_eq_adjoin : S = Algebra.adjoin R {z} := by
    apply le_antisymm
    · intro f hf
      refine mem_subalgebra_of_local_denominators (Algebra.adjoin R {z}) f ?_ ?_
      · let q := (linearPolyEquiv hz_deg).symm f
        have hcoeff : ∀ n : ℕ, ∃ s : R, s ≠ 0 ∧ ∃ r : R,
            algebraMap R K s * q.coeff n = algebraMap R K r := fun n ↦ by
          obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) (q.coeff n)
          exact ⟨s.1, nonZeroDivisors.ne_zero s.2, r, by rw [mul_comm]; exact hs⟩
        choose s hs_ne r hr using hcoeff
        let d : R := ∏ n ∈ q.support, s n
        have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ ↦ hs_ne n
        refine ⟨d, hd_ne, ?_⟩
        let P₀ : Polynomial R :=
          ∑ n ∈ q.support, Polynomial.monomial n ((∏ m ∈ q.support.erase n, s m) * r n)
        have hP₀ : Polynomial.aeval z P₀ = Polynomial.C (algebraMap R K d) * f := by
          have hmap : P₀.map (algebraMap R K) = Polynomial.C (algebraMap R K d) * q := by
            ext n
            rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
            simp only [P₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
              Finset.sum_ite_eq']
            split_ifs with hn
            · have hprod : d = (∏ m ∈ q.support.erase n, s m) * s n := by
                dsimp only [d]
                rw [← Finset.mul_prod_erase q.support s hn, mul_comm]
              rw [hprod, map_mul, map_mul, mul_assoc, hr n]
            · rw [Polynomial.notMem_support_iff.mp hn, mul_zero, map_zero]
          rw [aeval_eq_map_comp, hmap, Polynomial.mul_comp, Polynomial.C_comp]
          have hqf : q.comp z = f := (linearPolyEquiv hz_deg).apply_symm_apply f
          rw [hqf]
        rw [← hP₀, Algebra.adjoin_singleton_eq_range_aeval]
        exact ⟨P₀, rfl⟩
      · intro m hm_max hm0
        have : m.IsPrime := hm_max.isPrime
        have hf_loc : f ∈ Algebra.adjoin (localRingAt (K := K) m) {z} := by
          rw [← hlocal_eq m hm0]
          exact mem_localizeSubalgebra_of_mem hf
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hf_loc
        obtain ⟨P₀, hP₀⟩ := hf_loc
        have hcoeff : ∀ n : ℕ, ∃ s : R, s ∉ m ∧ ∃ r : R,
            (P₀.coeff n : K) * algebraMap R K s = algebraMap R K r := fun n ↦ by
          obtain ⟨r, s, hs, hrs⟩ := (P₀.coeff n).2
          exact ⟨s, hs, r, hrs⟩
        choose s hs_not r hr using hcoeff
        let sProd : R := ∏ n ∈ P₀.support, s n
        have hsProd_not : sProd ∉ m := m.primeCompl.prod_mem fun n _ ↦ hs_not n
        refine ⟨sProd, hsProd_not, ?_⟩
        let Q₀ : Polynomial R :=
          ∑ n ∈ P₀.support, Polynomial.monomial n ((∏ k ∈ P₀.support.erase n, s k) * r n)
        have hQ₀ : Polynomial.aeval z Q₀ = Polynomial.C (algebraMap R K sProd) * f := by
          have hmap : Q₀.map (algebraMap R K) =
              Polynomial.C (algebraMap R K sProd) *
                (P₀.map (localRingAt (K := K) m).val.toRingHom) := by
            ext n
            rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map]
            simp only [Q₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
              Finset.sum_ite_eq']
            split_ifs with hn
            · have hprod : sProd = (∏ k ∈ P₀.support.erase n, s k) * s n := by
                dsimp only [sProd]
                rw [← Finset.mul_prod_erase P₀.support s hn, mul_comm]
              rw [hprod, map_mul, map_mul, mul_assoc]
              change algebraMap R K (∏ k ∈ P₀.support.erase n, s k) * algebraMap R K (r n) =
                algebraMap R K (∏ k ∈ P₀.support.erase n, s k) *
                  (algebraMap R K (s n) * (P₀.coeff n : K))
              rw [mul_comm (algebraMap R K (s n)), hr n]
            · have h0 : P₀.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
              rw [h0, map_zero, map_zero, mul_zero]
          have hP₀' : Polynomial.aeval z P₀ = f := hP₀
          rw [aeval_eq_map_comp, hmap, Polynomial.mul_comp, Polynomial.C_comp,
            map_subalgebra_comp_eq_aeval, hP₀']
        rw [← hQ₀, Algebra.adjoin_singleton_eq_range_aeval]
        exact ⟨Q₀, rfl⟩
    · rw [Algebra.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact hz_mem_S
  -- Conclude `B ≃ₐ[R] S = R[z] ≃ₐ[R] Polynomial R`.
  let ψz : Polynomial R →ₐ[R] Polynomial K := Polynomial.aeval z
  have hψz_inj : Function.Injective ψz := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hcomp : (p.map (algebraMap R K)).comp z = 0 := by
      rw [← aeval_eq_map_comp]
      exact hp
    have hmap0 : p.map (algebraMap R K) = 0 :=
      comp_eq_zero_of_natDegree_pos (by omega) hcomp
    exact Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
      (hmap0.trans (Polynomial.map_zero _).symm)
  have hrange : ψz.range = S := by
    rw [hS_eq_adjoin, Algebra.adjoin_singleton_eq_range_aeval]
  let ePoly : Polynomial R ≃ₐ[R] S :=
    (AlgEquiv.ofInjective ψz hψz_inj).trans (Subalgebra.equivOfEq _ _ hrange)
  exact ⟨eBS.trans ePoly.symm⟩

/-- **Characteristic-zero Sathaye–Kambayashi–Miyanishi–Takeuchi $\mathbb{A}^1$-Fibration Theorem**:
over a characteristic-zero field `k`, every flat finite-type `k[T]`-algebra `B` whose geometric
fibers over $\mathrm{Spec}(k[T])$ are affine lines is isomorphic over `k[T]` to
`Polynomial (Polynomial k)`. -/
public theorem nonempty_algEquiv_polynomial_of_charZero_geometricAffineLineFibers
    {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B]
    [Algebra (Polynomial k) B] [Algebra.FiniteType (Polynomial k) B]
    [Module.Flat (Polynomial k) B]
    (hfib : ∀ (p : Ideal (Polynomial k)) [p.IsPrime],
      Nonempty
        ((AlgebraicClosure p.ResidueField ⊗[Polynomial k] B) ≃ₐ[AlgebraicClosure p.ResidueField]
          Polynomial (AlgebraicClosure p.ResidueField))) :
    Nonempty (B ≃ₐ[Polynomial k] Polynomial (Polynomial k)) := by
  refine nonempty_algEquiv_polynomial_of_pid_affineLineFibers fun p _ ↦ ?_
  have : CharZero p.ResidueField := by
    let ι : k →+* p.ResidueField := (algebraMap (Polynomial k) p.ResidueField).comp Polynomial.C
    exact ⟨fun m n hmn ↦ Nat.cast_injective (R := k) (ι.injective (by simpa using hmn))⟩
  obtain ⟨φ⟩ := hfib p
  let F := p.ResidueField
  let L := AlgebraicClosure F
  let φ' : (L ⊗[F] (F ⊗[Polynomial k] B)) ≃ₐ[L] Polynomial L :=
    (Algebra.TensorProduct.cancelBaseChange (Polynomial k) F L L B).trans φ
  exact nonempty_algEquiv_polynomial_of_algebraicClosure φ'

end PIDGlobalization

end Algebra
