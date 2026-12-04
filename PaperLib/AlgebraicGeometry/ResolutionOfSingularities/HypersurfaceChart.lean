/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.BlowupStalkChart
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronTransform
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.TangentCone.Basic
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.TangentCone.RegularBlowup
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform
public import TauCeti.RingTheory.Derivation.Localization

import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.AwayFromCenter
import TauCeti.RingTheory.Ideal.AffineBlowup

/-!
# Blowup Charts, Derivation Invariance, and Strict Transforms of 3D Hypersurfaces

This module develops the affine-chart and local-stalk machinery for permissible blowups
(at closed points and regular 1-dimensional curves) of a reduced integral hypersurface
`X ↪ W` inside a 3-dimensional regular ambient scheme `W`:

1. **Derivation invariance across localizations and affine blowup charts**
   (`derivationLocalization`, `derivationAffineBlowup`, `derivation_strictTransform_notMem`):
   any `ℤ`-derivation `E : Derivation ℤ R R` extends to `a • E_loc` on every affine blowup
   algebra `R[I / a]`, preserving the condition `E f ∉ Ideal.span {f}` for the strict transform
   `f₁` (`φ f = φ a ^ m * f₁`).
2. **Vanishing-order bound in `k[X₀, X₁]` over arbitrary fields**
   (`not_mem_pow_succ_of_totalDegree_le`): a nonzero polynomial of total degree `≤ m` cannot lie
   in `𝔫 ^ (m + 1)` for any prime ideal `𝔫`.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Localization

namespace AlgebraicGeometry

/-! ### 1. Derivation Extension and Strict-Transform Invariance -/

section DerivationBlowup

variable {R : Type u} [CommRing R]

/-- Extend a `ℤ`-derivation `E : Derivation ℤ R R` to any localization `S` of `R` at a
submonoid `M`. -/
noncomputable def derivationLocalization (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization M S] (E : Derivation ℤ R R) : Derivation ℤ S S :=
  ((Algebra.linearMap R S).compDer E).extendOfIsLocalization M

@[simp]
theorem derivationLocalization_algebraMap (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization M S] (E : Derivation ℤ R R) (r : R) :
    derivationLocalization M S E (algebraMap R S r) = algebraMap R S (E r) := by
  simp [derivationLocalization]

theorem derivationLocalization_mul (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization M S] (E : Derivation ℤ R R) (x y : S) :
    derivationLocalization M S E (x * y) =
      x * derivationLocalization M S E y + y * derivationLocalization M S E x := by
  simpa only [smul_eq_mul] using (derivationLocalization M S E).leibniz x y

theorem derivationLocalization_zsmul (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization M S] (E : Derivation ℤ R R) (n : ℤ) (x : S) :
    derivationLocalization M S E (n • x) = n • derivationLocalization M S E x :=
  map_zsmul (derivationLocalization M S E) n x

/-- Transport a `ℤ`-derivation along a ring isomorphism `e : R ≃+* T`. -/
noncomputable def derivationRingEquiv {T : Type u} [CommRing T] (e : R ≃+* T)
    (E : Derivation ℤ R R) : Derivation ℤ T T where
  toFun t := e (E (e.symm t))
  map_add' x y := by simp
  map_smul' n x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change e (E (e.symm (x * y))) = x • e (E (e.symm y)) + y • e (E (e.symm x))
    rw [map_mul, E.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      e.apply_symm_apply, e.apply_symm_apply, smul_eq_mul, smul_eq_mul]

@[simp]
theorem derivationRingEquiv_apply {T : Type u} [CommRing T] (e : R ≃+* T)
    (E : Derivation ℤ R R) (r : R) :
    derivationRingEquiv e E (e r) = e (E r) := by
  change e (E (e.symm (e r))) = e (E r)
  rw [e.symm_apply_apply]

private lemma derivation_away_smul_mem_affineBlowup (I : Ideal R) (a : R)
    (E : Derivation ℤ R R) :
    let S := Localization.Away a
    let E_S := derivationLocalization (Submonoid.powers a) S E
    ∀ b ∈ I.affineBlowup a S, algebraMap R S a * E_S b ∈ I.affineBlowup a S := by
  intro S E_S b hb
  rw [Ideal.affineBlowup_def] at hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, hy, rfl⟩
    have hmul : algebraMap R S a * (divBy y a : S) = algebraMap R S y :=
      algebraMap_mul_divBy y a
    have hleib := congrArg E_S hmul
    rw [derivationLocalization_mul, derivationLocalization_algebraMap,
      derivationLocalization_algebraMap] at hleib
    have heq : algebraMap R S a * E_S (divBy y a : S) =
        algebraMap R S (E y) - (divBy y a : S) * algebraMap R S (E a) := by
      linear_combination hleib
    rw [heq]
    exact sub_mem (Subalgebra.algebraMap_mem _ (E y))
      (mul_mem (Ideal.divBy_mem_affineBlowup hy) (Subalgebra.algebraMap_mem _ (E a)))
  | algebraMap r =>
    rw [derivationLocalization_algebraMap, ← map_mul]
    exact Subalgebra.algebraMap_mem _ (a * E r)
  | add x y _ _ ihx ihy =>
    rw [map_add, mul_add]
    exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [derivationLocalization_mul, mul_add]
    have hx' : x ∈ I.affineBlowup a S := by rwa [Ideal.affineBlowup_def]
    have hy' : y ∈ I.affineBlowup a S := by rwa [Ideal.affineBlowup_def]
    have h1 : algebraMap R S a * (x * E_S y) = x * (algebraMap R S a * E_S y) := by ring
    have h2 : algebraMap R S a * (y * E_S x) = y * (algebraMap R S a * E_S x) := by ring
    rw [h1, h2]
    exact add_mem (mul_mem hx' ihy) (mul_mem hy' ihx)

/-- Extend `a • E` from `R` to a `ℤ`-derivation on the affine blowup algebra
`I.affineBlowup a (Localization.Away a)`. On generators `y / a` (`y ∈ I`), this acts by
`D (y / a) = E y - (y / a) * E a`. -/
noncomputable def derivationAffineBlowup (I : Ideal R) (a : R) (E : Derivation ℤ R R) :
    Derivation ℤ (I.affineBlowup a (Localization.Away a))
      (I.affineBlowup a (Localization.Away a)) where
  toFun b := ⟨algebraMap R (Localization.Away a) a *
    derivationLocalization (Submonoid.powers a) (Localization.Away a) E b.1,
    derivation_away_smul_mem_affineBlowup I a E b.1 b.2⟩
  map_add' x y := Subtype.ext <| by simp [mul_add]
  map_smul' n x := Subtype.ext <| by
    dsimp only [RingHom.id_apply]
    rw [Algebra.smul_def, Subalgebra.coe_mul,
      eq_intCast (algebraMap ℤ (I.affineBlowup a (Localization.Away a))) n]
    have hcast : ((n : I.affineBlowup a (Localization.Away a)) : Localization.Away a) =
        (n : Localization.Away a) :=
      map_intCast (I.affineBlowup a (Localization.Away a)).val n
    rw [hcast, ← zsmul_eq_mul, derivationLocalization_zsmul, mul_smul_comm]
    rfl
  map_one_eq_zero' := Subtype.ext <| by simp
  leibniz' x y := Subtype.ext <| by
    let E_S := derivationLocalization (Submonoid.powers a) (Localization.Away a) E
    change algebraMap R (Localization.Away a) a * E_S (x.1 * y.1) =
      x.1 * (algebraMap R (Localization.Away a) a * E_S y.1) +
      y.1 * (algebraMap R (Localization.Away a) a * E_S x.1)
    rw [derivationLocalization_mul]; ring

@[simp]
theorem derivationAffineBlowup_algebraMap (I : Ideal R) (a : R) (E : Derivation ℤ R R) (r : R) :
    derivationAffineBlowup I a E (algebraMap R (I.affineBlowup a (Localization.Away a)) r) =
      algebraMap R (I.affineBlowup a (Localization.Away a)) a *
        algebraMap R (I.affineBlowup a (Localization.Away a)) (E r) :=
  Subtype.ext <| by
    change algebraMap R (Localization.Away a) a *
      derivationLocalization (Submonoid.powers a) (Localization.Away a) E
        (algebraMap R (Localization.Away a) r) =
      algebraMap R (Localization.Away a) a * algebraMap R (Localization.Away a) (E r)
    rw [derivationLocalization_algebraMap]

theorem derivationAffineBlowup_divBy (I : Ideal R) (a : R) (E : Derivation ℤ R R)
    {y : R} (hy : y ∈ I) :
    derivationAffineBlowup I a E
        ⟨divBy y a, Ideal.divBy_mem_affineBlowup hy⟩ =
      algebraMap R (I.affineBlowup a (Localization.Away a)) (E y) -
        ⟨divBy y a, Ideal.divBy_mem_affineBlowup hy⟩ *
          algebraMap R (I.affineBlowup a (Localization.Away a)) (E a) := by
  let S := Localization.Away a
  let E_S := derivationLocalization (Submonoid.powers a) S E
  refine Subtype.ext ?_
  change algebraMap R S a * E_S (divBy y a : S) =
    algebraMap R S (E y) - (divBy y a : S) * algebraMap R S (E a)
  have hmul : algebraMap R S a * (divBy y a : S) = algebraMap R S y := algebraMap_mul_divBy y a
  have hleib := congrArg E_S hmul
  rw [derivationLocalization_mul, derivationLocalization_algebraMap,
    derivationLocalization_algebraMap] at hleib
  linear_combination hleib

/-- **Strict-transform derivation invariance**: if `φ : R →+* T` maps into an integral domain `T`,
`D : Derivation ℤ T T` extends `φ a • E`, `φ f = φ a ^ m * f'`, and `(Ideal.span {f'}).comap φ =
Ideal.span {f}`, then `E f ∉ Ideal.span {f}` implies `D f' ∉ Ideal.span {f'}` (assuming `m ≥ 1`,
or `Prime f' ∧ φ a ∉ Ideal.span {f'}` when `m = 0`). -/
theorem derivation_strictTransform_notMem {T : Type u} [CommRing T] [IsDomain T]
    (φ : R →+* T) {E : Derivation ℤ R R} {D : Derivation ℤ T T}
    {a f : R} {f' : T} {m : ℕ}
    (hD : ∀ r : R, D (φ r) = φ a * φ (E r))
    (ha0 : φ a ≠ 0)
    (hf_eq : φ f = φ a ^ m * f')
    (hcomap : (Ideal.span {f'}).comap φ = Ideal.span {f})
    (hEf : E f ∉ Ideal.span {f})
    (hm : 1 ≤ m ∨ (Prime f' ∧ φ a ∉ Ideal.span {f'})) :
    D f' ∉ Ideal.span {f'} := by
  intro hDf'
  have hstep : φ a * φ (E f) =
      φ a ^ m * ((m : T) * φ (E a) * f' + D f') := by
    have h1 := congrArg D hf_eq
    rw [hD f, D.leibniz, D.leibniz_pow, hD a] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    rcases m with _ | k
    · simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul, zero_add, mul_zero, add_zero] at h1 ⊢
      exact h1
    · rw [Nat.add_sub_cancel] at h1
      rw [pow_succ] at h1 ⊢
      linear_combination h1
  have hmem_Ef : φ (E f) ∈ Ideal.span {f'} := by
    rcases hm with hm1 | ⟨hf'_prime, ha_not⟩
    · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
      rw [pow_succ'] at hstep
      have hcancel : φ (E f) = φ a ^ k * (((k + 1 : ℕ) : T) * φ (E a) * f' + D f') :=
        mul_left_cancel₀ ha0 (by linear_combination hstep)
      rw [hcancel]
      exact Ideal.mul_mem_left _ _ (add_mem
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f'))) hDf')
    · have hprod : φ a * φ (E f) ∈ Ideal.span {f'} := by
        rw [hstep]
        exact Ideal.mul_mem_left _ _ (add_mem
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f'))) hDf')
      have hprime : (Ideal.span {f'}).IsPrime :=
        (Ideal.span_singleton_prime hf'_prime.ne_zero).mpr hf'_prime
      exact (hprime.mem_or_mem hprod).resolve_left ha_not
  exact hEf (hcomap ▸ hmem_Ef)

private theorem exists_derivation_loc_of_raw {B T : Type u} [CommRing B]
    [IsDomain B] [CommRing T] [Algebra R B] [Algebra B T] [Algebra R T] [IsScalarTower R B T]
    (Q : Ideal B) [Q.IsPrime] [IsLocalization.AtPrime T Q]
    {E : Derivation ℤ R R} {a f : R} {f_B : B} {m : ℕ}
    (dB : B → B) (hdB_add : ∀ x y, dB (x + y) = dB x + dB y)
    (hdB_one : dB 1 = 0) (hdB_leib : ∀ x y, dB (x * y) = x * dB y + y * dB x)
    (hdB_alg : ∀ r : R, dB (algebraMap R B r) = algebraMap R B a * algebraMap R B (E r))
    (haB0 : algebraMap R B a ≠ 0)
    (hf_eq : algebraMap R B f = algebraMap R B a ^ m * f_B)
    (hcomap : (Ideal.span {(algebraMap B T f_B)}).comap (algebraMap R T) = Ideal.span {f})
    (hEf : E f ∉ Ideal.span {f})
    (hm : 1 ≤ m ∨
      (Prime (algebraMap B T f_B) ∧
        algebraMap R T a ∉ Ideal.span {(algebraMap B T f_B)})) :
    ∃ D : Derivation ℤ T T, D (algebraMap B T f_B) ∉ Ideal.span {(algebraMap B T f_B)} := by
  have _ : IsDomain T :=
    IsLocalization.isDomain_of_le_nonZeroDivisors T Q.primeCompl_le_nonZeroDivisors
  let dB_add : B →+ B := AddMonoidHom.mk' dB hdB_add
  let D_B : Derivation ℤ B B :=
    { toFun := dB
      map_add' := hdB_add
      map_smul' := fun n x ↦ by
        change dB_add (n • x) = n • dB_add x
        exact map_zsmul dB_add n x
      map_one_eq_zero' := hdB_one
      leibniz' := fun x y ↦ by simpa [smul_eq_mul] using hdB_leib x y }
  let D : Derivation ℤ T T := derivationLocalization Q.primeCompl T D_B
  refine ⟨D, derivation_strictTransform_notMem (algebraMap R T) (E := E) (D := D) (a := a)
    (f := f) (f' := algebraMap B T f_B) (m := m) ?_ ?_ ?_ hcomap hEf hm⟩
  · intro r
    rw [IsScalarTower.algebraMap_apply R B T r, derivationLocalization_algebraMap]
    change algebraMap B T (dB (algebraMap R B r)) = _
    rw [hdB_alg, map_mul, ← IsScalarTower.algebraMap_apply R B T a,
      ← IsScalarTower.algebraMap_apply R B T (E r)]
  · rw [IsScalarTower.algebraMap_apply R B T a]
    intro h0
    exact haB0 (IsLocalization.injective T Q.primeCompl_le_nonZeroDivisors (by simpa using h0))
  · rw [IsScalarTower.algebraMap_apply R B T f, hf_eq, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply R B T a]

/-- **Affine-blowup localized strict-transform derivation invariance**: lifts a `ℤ`-derivation
`E : Derivation ℤ R R` with `E f ∉ (f)` along an affine blowup chart `B = I.affineBlowup a` and
any localization `T` at a prime `Q ⊂ B` to a `ℤ`-derivation `D` on `T` with `D f' ∉ (f')`. -/
theorem exists_derivation_strictTransform_notMem_affineBlowup_atPrime [IsDomain R]
    (I : Ideal R) {a f : R} (ha0 : a ≠ 0) (Q : Ideal (I.affineBlowup a (Localization.Away a)))
    [Q.IsPrime] {T : Type u} [CommRing T]
    [Algebra (I.affineBlowup a (Localization.Away a)) T] [Algebra R T]
    [IsScalarTower R (I.affineBlowup a (Localization.Away a)) T]
    [IsLocalization.AtPrime T Q] {E : Derivation ℤ R R}
    {f_B : I.affineBlowup a (Localization.Away a)} {m : ℕ}
    (hf_eq : algebraMap R _ f = algebraMap R _ a ^ m * f_B)
    (hcomap : (Ideal.span {(algebraMap (I.affineBlowup a (Localization.Away a)) T f_B)}).comap
        (algebraMap R T) = Ideal.span {f})
    (hEf : E f ∉ Ideal.span {f})
    (hm : 1 ≤ m ∨
      (Prime (algebraMap (I.affineBlowup a (Localization.Away a)) T f_B) ∧
        algebraMap R T a ∉
          Ideal.span {(algebraMap (I.affineBlowup a (Localization.Away a)) T f_B)})) :
    ∃ D : Derivation ℤ T T,
      D (algebraMap (I.affineBlowup a (Localization.Away a)) T f_B) ∉
        Ideal.span {(algebraMap (I.affineBlowup a (Localization.Away a)) T f_B)} := by
  have hle_nz : Submonoid.powers a ≤ nonZeroDivisors R := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n ha0)
  have _ : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a) hle_nz
  have _ : IsDomain (I.affineBlowup a (Localization.Away a)) := inferInstance
  let D_B0 := derivationAffineBlowup I a E
  exact exists_derivation_loc_of_raw Q D_B0
    (fun x y ↦ D_B0.map_add x y) D_B0.map_one_eq_zero
    (fun x y ↦ by simp [smul_eq_mul])
    (fun r ↦ derivationAffineBlowup_algebraMap I a E r)
    (fun haB ↦ ha0 (IsLocalization.injective (Localization.Away a) hle_nz
      (by simpa using congrArg Subtype.val haB)))
    hf_eq hcomap hEf hm

end DerivationBlowup

/-! ### 2. Vanishing Order Bound in `k[X₀, X₁]` over an Arbitrary Field -/

section PolyOrderBound

private lemma coeff_eq_zero_of_mem_origin_pow {K : Type*} [CommRing K]
    (n : ℕ) {p : MvPolynomial (Fin 2) K}
    (hp : p ∈ (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) K))) ^ n)
    {s : Fin 2 →₀ ℕ} (hs : s 0 + s 1 < n) : p.coeff s = 0 := by
  induction n generalizing p s with
  | zero => omega
  | succ k ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp (fun a ha b hb ↦ ?_)
      (fun a b ha hb ↦ by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, add_zero])
    rw [Ideal.mem_span_pair] at hb
    obtain ⟨c, d, rfl⟩ := hb
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h0 : (a * (c * X 0)).coeff s = 0 := by
      rw [show a * (c * X 0) = (a * c) * X 0 by ring, coeff_mul_X']
      split_ifs with h
      · exact ih (Ideal.mul_mem_right c _ ha) (by
          have h0pos : 0 < s 0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
          have hne : (1 : Fin 2) ≠ 0 := by decide
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
          omega)
      · rfl
    have h1 : (a * (d * X 1)).coeff s = 0 := by
      rw [show a * (d * X 1) = (a * d) * X 1 by ring, coeff_mul_X']
      split_ifs with h
      · exact ih (Ideal.mul_mem_right d _ ha) (by
          have h1pos : 0 < s 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
          have hne : (0 : Fin 2) ≠ 1 := by decide
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
          omega)
      · rfl
    rw [h0, h1, add_zero]

private lemma totalDegree_sum_le {ι K : Type*} [CommRing K] (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) K) (m : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ m) :
    (∑ i ∈ s, f i).totalDegree ≤ m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (totalDegree_add _ _).trans (max_le
      (h a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_aeval_translate_le {K : Type*} [CommRing K] [Nontrivial K] (a b : K)
    (p : MvPolynomial (Fin 2) K) :
    (aeval (![X 0 + C a, X 1 + C b] : Fin 2 → MvPolynomial (Fin 2) K) p).totalDegree ≤
      p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_sum_le _ _ _ fun s hs ↦ ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hx0 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) K) + C a).totalDegree ≤ 1 :=
    (totalDegree_add (X (0 : Fin 2)) (C a)).trans
      (max_le (by rw [totalDegree_X]) (by simp [totalDegree_C]))
  have hx1 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) K) + C b).totalDegree ≤ 1 :=
    (totalDegree_add (X (1 : Fin 2)) (C b)).trans
      (max_le (by rw [totalDegree_X]) (by simp [totalDegree_C]))
  have h1 : (C (p.coeff s) *
      (((X (0 : Fin 2) : MvPolynomial (Fin 2) K) + C a) ^ s 0 *
       ((X (1 : Fin 2) : MvPolynomial (Fin 2) K) + C b) ^ s 1)).totalDegree ≤
      0 + (s 0 * 1 + s 1 * 1) := by
    refine (totalDegree_mul _ _).trans (add_le_add (by simp [totalDegree_C]) ?_)
    exact (totalDegree_mul _ _).trans (add_le_add
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hx0))
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hx1)))
  have hsle : s 0 + s 1 ≤ p.totalDegree := by
    have h := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    exact h
  omega

private lemma mem_origin_of_eval_zero {K : Type*} [CommRing K] {q : MvPolynomial (Fin 2) K}
    (hq : eval ![0, 0] q = 0) :
    q ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) K)) := by
  have hsub : q - C (eval ![0, 0] q) ∈
      Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) K)) := by
    rw [q.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun s _ ↦ ?_
    rw [eval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h0 : s 0 = 0
    · by_cases h1 : s 1 = 0
      · simp [h0, h1]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
        simp only [h0, pow_zero, one_mul, hk, zero_pow (Nat.succ_ne_zero _), mul_zero, map_zero,
          sub_zero, pow_succ]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp only [hk, zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, map_zero, sub_zero,
        pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
  simpa [hq] using hsub

private lemma coeff_eq_zero_of_mul_mem_origin_pow {K : Type*} [Field K]
    (n : ℕ) {p q : MvPolynomial (Fin 2) K} (hp0 : p.coeff 0 ≠ 0)
    (hpq : p * q ∈ (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) K))) ^ n) :
    ∀ {s : Fin 2 →₀ ℕ}, s 0 + s 1 < n → q.coeff s = 0 := by
  classical
  have hstrong : ∀ d < n, ∀ s : Fin 2 →₀ ℕ, s 0 + s 1 = d → q.coeff s = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdn s hsd
      have h0 := coeff_eq_zero_of_mem_origin_pow n hpq (hsd.symm ▸ hdn)
      rw [coeff_mul] at h0
      have hsplit : ∑ ab ∈ Finset.antidiagonal s, p.coeff ab.1 * q.coeff ab.2 =
          p.coeff 0 * q.coeff s := by
        refine Finset.sum_eq_single (0, s) (fun ab hab hne ↦ ?_) (fun hnot ↦ ?_)
        · have hab_eq : ab.1 + ab.2 = s := Finset.mem_antidiagonal.mp hab
          have hab1_ne : ab.1 ≠ 0 := fun h1 ↦ hne (Prod.ext h1 (by simpa [h1] using hab_eq))
          have hlt : ab.2 0 + ab.2 1 < d := by
            have h0eq : ab.1 0 + ab.2 0 = s 0 := by simpa using congrArg (fun f ↦ f 0) hab_eq
            have h1eq : ab.1 1 + ab.2 1 = s 1 := by simpa using congrArg (fun f ↦ f 1) hab_eq
            have hpos : 0 < ab.1 0 + ab.1 1 := by
              by_contra hle
              apply hab1_ne; ext i; fin_cases i
              · change ab.1 0 = 0; omega
              · change ab.1 1 = 0; omega
            omega
          rw [ih (ab.2 0 + ab.2 1) hlt (by omega) ab.2 rfl, mul_zero]
        · exact absurd (Finset.mem_antidiagonal.mpr (zero_add s)) hnot
      rw [hsplit] at h0
      exact (mul_eq_zero.mp h0).resolve_left hp0
  exact fun {s} hs ↦ hstrong _ hs _ rfl

private lemma mul_not_mem_pow_succ_aux {k K : Type u} [Field k] [Field K]
    (ψ : k →+* K) (a b : K) {s g : MvPolynomial (Fin 2) k} (hg0 : g ≠ 0) {m : ℕ}
    (hdeg : g.totalDegree ≤ m) {𝔫 : Ideal (MvPolynomial (Fin 2) k)}
    (hker : ∀ p ∈ 𝔫, eval₂ ψ ![a, b] p = 0)
    (hs : eval₂ ψ ![a, b] s ≠ 0) :
    s * g ∉ 𝔫 ^ (m + 1) := by
  intro hmem
  let tr : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval ![X 0 + C a, X 1 + C b]
  let trInv : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval ![X 0 - C a, X 1 - C b]
  have htr_inv : trInv.comp tr = AlgHom.id K _ := by
    ext i; fin_cases i <;> simp [tr, trInv]
  let φ : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) K :=
    tr.toRingHom.comp (MvPolynomial.map ψ)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have h1 : MvPolynomial.map ψ x = MvPolynomial.map ψ y := by
      have h2 := congrArg trInv hxy
      change (trInv.comp tr) (MvPolynomial.map ψ x) =
        (trInv.comp tr) (MvPolynomial.map ψ y) at h2
      simpa [htr_inv] using h2
    exact MvPolynomial.map_injective ψ ψ.injective h1
  have hcomp : (eval (![0, 0] : Fin 2 → K)).comp φ = eval₂Hom ψ ![a, b] := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp [φ, tr, algebraMap_eq]
    · fin_cases i <;> simp [φ, tr]
  have hφ_map : ∀ p ∈ 𝔫, φ p ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) K)) := by
    intro p hp
    refine mem_origin_of_eval_zero ?_
    change ((eval (![0, 0] : Fin 2 → K)).comp φ) p = 0
    rw [hcomp]
    exact hker p hp
  have hφsg_mem : φ s * φ g ∈
      (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) K))) ^ (m + 1) := by
    rw [← map_mul]
    have hle_map : Ideal.map φ (𝔫 ^ (m + 1)) ≤
        (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) K))) ^ (m + 1) := by
      rw [Ideal.map_pow]
      exact pow_le_pow_left' (Ideal.map_le_iff_le_comap.mpr hφ_map) (m + 1)
    exact hle_map (Ideal.mem_map_of_mem φ hmem)
  have hφs0 : (φ s).coeff 0 ≠ 0 := by
    have hvec : (![0, 0] : Fin 2 → K) = 0 := by ext i; fin_cases i <;> rfl
    have hcoeff0 : (φ s).coeff 0 = eval (![0, 0] : Fin 2 → K) (φ s) := by
      rw [hvec, eval_zero]; rfl
    rw [hcoeff0]
    change ((eval (![0, 0] : Fin 2 → K)).comp φ) s ≠ 0
    rw [hcomp]; exact hs
  have hφg_ne : φ g ≠ 0 := fun h0 ↦ hg0 (hφ_inj (h0.trans (map_zero φ).symm))
  have hφg_deg : (φ g).totalDegree ≤ m := by
    have h1 : (φ g).totalDegree ≤ (MvPolynomial.map ψ g).totalDegree := by
      change (aeval (![X 0 + C a, X 1 + C b] : Fin 2 → MvPolynomial (Fin 2) K)
        (MvPolynomial.map ψ g)).totalDegree ≤ (MvPolynomial.map ψ g).totalDegree
      exact totalDegree_aeval_translate_le a b (MvPolynomial.map ψ g)
    have h2 : (MvPolynomial.map ψ g).totalDegree ≤ g.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun s hs ↦
        le_totalDegree (MvPolynomial.support_map_subset ψ g hs)
    exact h1.trans (h2.trans hdeg)
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hφg_ne)
  have ht_lt : t 0 + t 1 < m + 1 := by
    have h := le_totalDegree ht
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  exact mem_support_iff.mp ht
    (coeff_eq_zero_of_mul_mem_origin_pow (m + 1) hφs0 hφsg_mem ht_lt)

/-- **Arbitrary-field localized vanishing-order bound in `k[X₀, X₁]`**: if `g ≠ 0` has total
degree `≤ m` over any field `k`, `𝔫` is a prime ideal, and `s ∉ 𝔫`, then `s * g ∉ 𝔫 ^ (m + 1)`. -/
theorem mul_not_mem_pow_succ_of_totalDegree_le {k : Type u} [Field k]
    {s g : MvPolynomial (Fin 2) k} (hg0 : g ≠ 0) {m : ℕ} (hdeg : g.totalDegree ≤ m)
    (𝔫 : Ideal (MvPolynomial (Fin 2) k)) [𝔫.IsPrime] (hs : s ∉ 𝔫) :
    s * g ∉ 𝔫 ^ (m + 1) := by
  let D := MvPolynomial (Fin 2) k ⧸ 𝔫
  let K := FractionRing D
  let qmap : MvPolynomial (Fin 2) k →+* K := (algebraMap D K).comp (Ideal.Quotient.mk 𝔫)
  let ψ : k →+* K := qmap.comp C
  have hcomp : eval₂Hom ψ ![qmap (X 0), qmap (X 1)] = qmap := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp [ψ]
    · fin_cases i <;> simp
  have hker : ∀ p ∈ 𝔫, eval₂ ψ ![qmap (X 0), qmap (X 1)] p = 0 := by
    intro p hp
    change eval₂Hom ψ ![qmap (X 0), qmap (X 1)] p = 0
    rw [hcomp]
    simp [qmap, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  have hs_ne : eval₂ ψ ![qmap (X 0), qmap (X 1)] s ≠ 0 := by
    change eval₂Hom ψ ![qmap (X 0), qmap (X 1)] s ≠ 0
    rw [hcomp]
    intro h0
    have hmk0 : Ideal.Quotient.mk 𝔫 s = 0 :=
      IsFractionRing.injective D K (by simpa [qmap] using h0)
    exact hs (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
  exact mul_not_mem_pow_succ_aux ψ _ _ hg0 hdeg hker hs_ne

/-- **Arbitrary-field vanishing-order bound in `k[X₀, X₁]`**: a nonzero polynomial `g` of total
degree `≤ m` over any field `k` cannot lie in `𝔫 ^ (m + 1)` for any prime ideal `𝔫`. -/
theorem not_mem_pow_succ_of_totalDegree_le {k : Type u} [Field k]
    {g : MvPolynomial (Fin 2) k} (hg0 : g ≠ 0) {m : ℕ} (hdeg : g.totalDegree ≤ m)
    (𝔫 : Ideal (MvPolynomial (Fin 2) k)) [𝔫.IsPrime] :
    g ∉ 𝔫 ^ (m + 1) := by
  simpa using mul_not_mem_pow_succ_of_totalDegree_le (s := 1) hg0 hdeg 𝔫 ‹𝔫.IsPrime›.one_notMem

end PolyOrderBound

/-! ### 3. Point Blowup Affine Charts of 3D Regular Local Rings -/

section PointBlowupChart

variable {S : Type u} [CommRing S] [IsRegularLocalRing S]

/-- Bijection between `Fin 2` and `{i : Fin 3 // i ≠ j}` matching `dehomogChart k j`
(`0 ↦ swap j 2 0`, `1 ↦ swap j 2 1`). -/
private def chartIndexEquiv (j : Fin 3) : Fin 2 ≃ {i : Fin 3 // i ≠ j} where
  toFun k := ⟨Equiv.swap j 2 (Fin.castSucc k), fun h ↦ by
    have := (Equiv.swap j 2).injective (h.trans (Equiv.swap_apply_right j 2).symm)
    exact Fin.castSucc_ne_last k this⟩
  invFun i :=
    have hlt : (Equiv.swap j 2 i.1 : ℕ) < 2 := by
      have hne : Equiv.swap j 2 i.1 ≠ 2 := fun h ↦ i.2 <|
        (Equiv.swap j 2).injective (h.trans (Equiv.swap_apply_left j 2).symm)
      omega
    ⟨(Equiv.swap j 2 i.1 : ℕ), hlt⟩
  left_inv k := by
    ext; simp [Equiv.swap_apply_self]
  right_inv i := by
    ext; simp

private lemma span_paramTuple_image_lt_three {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    maximalIdeal S = Ideal.span (paramTuple u v z '' {j : Fin 3 | (j : ℕ) < 3}) := by
  have hset : ({j : Fin 3 | (j : ℕ) < 3} : Set (Fin 3)) = Set.univ := by
    ext j; exact ⟨fun _ ↦ trivial, fun _ ↦ j.2⟩
  rw [hset, Set.image_univ, span_range_paramTuple hspan]

/-- Regularity of each affine chart of the point blowup of a 3D regular local ring. -/
theorem isRegularRing_pointBlowup (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3) :
    IsRegularRing ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))) :=
  IsRegularLocalRing.isRegularRing_affineBlowup_of_regularSystem (le_refl 3)
    (span_range_paramTuple hspan) (spanFinrank_maximalIdeal_eq_three hdim)
    (span_paramTuple_image_lt_three hspan) j

/-- Ring isomorphism identifying the exceptional fiber `B ⧸ (a_B)` of the `j`-th affine chart of
the point blowup of `(S, 𝔪)` with `k[X₀, X₁]` in coordinates matching `dehomogChart k j`. -/
noncomputable def pointBlowupQuotEquiv (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3) :
    let a := paramTuple u v z j
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    (B ⧸ Ideal.span {algebraMap S B a}) ≃+* MvPolynomial (Fin 2) (ResidueField S) :=
  let a := paramTuple u v z (Fin.castLE (le_refl 3) j)
  let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
  have ha : a ∈ maximalIdeal S :=
    span_range_paramTuple hspan ▸ Ideal.subset_span ⟨Fin.castLE (le_refl 3) j, rfl⟩
  let _ : Algebra (S ⧸ maximalIdeal S) (B ⧸ Ideal.span {algebraMap S B a}) :=
    IsRegularLocalRing.affineBlowupQuotientAlgebra ha
  let e1 := IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient (le_refl 3)
    (span_range_paramTuple hspan) (spanFinrank_maximalIdeal_eq_three hdim)
    (span_paramTuple_image_lt_three hspan) j
  e1.symm.toRingEquiv.trans
    (MvPolynomial.renameEquiv (ResidueField S) (chartIndexEquiv j).symm).toRingEquiv

theorem pointBlowupQuotEquiv_algebraMap (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3) (r : S) :
    let a := paramTuple u v z j
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    pointBlowupQuotEquiv hdim hspan j
        (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}) (algebraMap S B r)) =
      C (residue S r) := by
  let a := paramTuple u v z (Fin.castLE (le_refl 3) j)
  let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
  have ha : a ∈ maximalIdeal S :=
    span_range_paramTuple hspan ▸ Ideal.subset_span ⟨Fin.castLE (le_refl 3) j, rfl⟩
  let _ : Algebra (S ⧸ maximalIdeal S) (B ⧸ Ideal.span {algebraMap S B a}) :=
    IsRegularLocalRing.affineBlowupQuotientAlgebra ha
  let e1 := IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient (le_refl 3)
    (span_range_paramTuple hspan) (spanFinrank_maximalIdeal_eq_three hdim)
    (span_paramTuple_image_lt_three hspan) j
  have hmk : Ideal.Quotient.mk (Ideal.span {algebraMap S B a}) (algebraMap S B r) =
      algebraMap (S ⧸ maximalIdeal S) (B ⧸ Ideal.span {algebraMap S B a})
        (Ideal.Quotient.mk (maximalIdeal S) r) := rfl
  change (MvPolynomial.renameEquiv (ResidueField S) (chartIndexEquiv j).symm)
    (e1.symm (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}) (algebraMap S B r))) = _
  rw [hmk, e1.symm.commutes]
  exact (MvPolynomial.renameEquiv_apply (ResidueField S) (chartIndexEquiv j).symm
    (C (residue S r))).trans (rename_C _ _)

theorem pointBlowupQuotEquiv_divBy (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3) (k : Fin 2) :
    let a := paramTuple u v z j
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    let y := paramTuple u v z (Equiv.swap j 2 (Fin.castSucc k))
    have hy : y ∈ maximalIdeal S :=
      span_range_paramTuple hspan ▸ Ideal.subset_span ⟨_, rfl⟩
    pointBlowupQuotEquiv hdim hspan j
        (Ideal.Quotient.mk (Ideal.span {algebraMap S B a})
          ⟨divBy y a, Ideal.divBy_mem_affineBlowup hy⟩) = X k := by
  intro _ _ y hy
  let a := paramTuple u v z (Fin.castLE (le_refl 3) j)
  let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
  have ha : a ∈ maximalIdeal S :=
    span_range_paramTuple hspan ▸ Ideal.subset_span ⟨Fin.castLE (le_refl 3) j, rfl⟩
  let _ : Algebra (S ⧸ maximalIdeal S) (B ⧸ Ideal.span {algebraMap S B a}) :=
    IsRegularLocalRing.affineBlowupQuotientAlgebra ha
  have hsymm := IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient_symm_mk (le_refl 3)
    (span_range_paramTuple hspan) (spanFinrank_maximalIdeal_eq_three hdim)
    (span_paramTuple_image_lt_three hspan) j (chartIndexEquiv j k)
  exact (congrArg (MvPolynomial.renameEquiv (ResidueField S) (chartIndexEquiv j).symm) hsymm).trans
    ((MvPolynomial.renameEquiv_apply (ResidueField S) (chartIndexEquiv j).symm
      (X (chartIndexEquiv j k))).trans (by simp [rename_X]))

private lemma mem_span_algebraMap_pow_of_mem_maximalIdeal_pow {a : S} (ha : a ∈ maximalIdeal S)
    {m : ℕ} {g : S} (hg : g ∈ maximalIdeal S ^ m) :
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    algebraMap S B g ∈ Ideal.span {algebraMap S B a ^ m} := by
  intro B
  have hmap : Ideal.map (algebraMap S B) (maximalIdeal S) = Ideal.span {algebraMap S B a} :=
    Ideal.map_algebraMap_affineBlowup ha
  have hpow : Ideal.map (algebraMap S B) (maximalIdeal S ^ m) =
      Ideal.span {algebraMap S B a ^ m} := by
    rw [Ideal.map_pow, hmap, Ideal.span_singleton_pow]
  rw [← hpow]
  exact Ideal.mem_map_of_mem _ hg

private lemma dehomog2_eq {k : Type*} [CommSemiring k] (P : MvPolynomial (Fin 3) k) :
    dehomog2 k P = aeval ![X 0, X 1, (1 : MvPolynomial (Fin 2) k)] P := rfl

private lemma dehomogChart_eq {k : Type*} [CommSemiring k] (j : Fin 3)
    (P : MvPolynomial (Fin 3) k) :
    dehomogChart k j P = dehomog2 k (rename (Equiv.swap j 2) P) := rfl

private lemma linForm_eq {k : Type*} [CommSemiring k] (L : Fin 3 → k) :
    lipLinF L = ∑ i : Fin 3, C (L i) * X i := rfl

private lemma dehomog2_X_castSucc {k : Type*} [CommSemiring k] (k' : Fin 2) :
    dehomog2 k (X (Fin.castSucc k')) = X k' := by
  fin_cases k' <;> rw [dehomog2_eq] <;> simp

private lemma dehomog2_X_two {k : Type*} [CommSemiring k] :
    dehomog2 k (X (2 : Fin 3)) = 1 := by
  rw [dehomog2_eq]; simp

private lemma dehomog2_C {k : Type*} [CommSemiring k] (c : k) :
    dehomog2 k (C c) = C c := by
  rw [dehomog2_eq, aeval_C, algebraMap_eq]

/-- **Strict transform on a point-blowup affine chart**: for `f ∈ 𝔪^m`, there exists a unique
`f_B : B` with `algebraMap S B f = algebraMap S B a ^ m * f_B`, and its reduction modulo `(a_B)`
under `pointBlowupQuotEquiv` equals `dehomogChart (ResidueField S) j (initialForm ... f)`. -/
theorem existsUnique_strictTransform_pointBlowup (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3) {m : ℕ} {f : S}
    (hf : f ∈ maximalIdeal S ^ m) :
    let a := paramTuple u v z j
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    ∃! f_B : B,
      algebraMap S B f = algebraMap S B a ^ m * f_B ∧
      pointBlowupQuotEquiv hdim hspan j
          (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}) f_B) =
        dehomogChart (ResidueField S) j (initialForm hdim hspan m hf) := by
  classical
  intro a B
  have ha : a ∈ maximalIdeal S :=
    span_range_paramTuple hspan ▸ Ideal.subset_span ⟨j, rfl⟩
  have hreg_a : IsRegular (algebraMap S B a) := Ideal.isRegular_algebraMap_affineBlowup
  have hreg_pow : IsRegular (algebraMap S B a ^ m) := hreg_a.pow m
  obtain ⟨f_B, hf_B⟩ := Ideal.mem_span_singleton.mp
    (mem_span_algebraMap_pow_of_mem_maximalIdeal_pow ha hf)
  refine ⟨f_B, ⟨hf_B, ?_⟩, fun g ⟨hg, _⟩ ↦ hreg_pow.left (hg.symm.trans hf_B)⟩
  let F := initialForm hdim hspan m hf
  have hF_hom : F.IsHomogeneous m := initialForm_isHomogeneous hdim hspan m hf
  let P : MvPolynomial (Fin 3) S :=
    ∑ s ∈ F.support, monomial s (residueSection S (F.coeff s))
  have hP_coeff (s : Fin 3 →₀ ℕ) : P.coeff s = residueSection S (F.coeff s) := by
    dsimp only [P]; rw [coeff_sum]
    by_cases hs : s ∈ F.support
    · rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [coeff_monomial, hts])
        (fun h ↦ absurd hs h), coeff_monomial]; simp
    · rw [Finset.sum_eq_zero fun t ht ↦ by
        simp [coeff_monomial, show t ≠ s from fun h ↦ hs (h ▸ ht)],
        notMem_support_iff.mp hs, residueSection_zero]
  have hP_map : MvPolynomial.map (residue S) P = F := by
    ext s; rw [coeff_map, hP_coeff, residue_residueSection]
  have hP_hom : P.IsHomogeneous m := fun s hs ↦ by
    rw [hP_coeff] at hs
    exact hF_hom fun h0 ↦ hs (by rw [h0, residueSection_zero])
  have hdiff : f - eval (paramTuple u v z) P ∈ maximalIdeal S ^ (m + 1) :=
    sub_eval_lift_mem_pow_succ hdim hspan hf hP_hom hP_map
  let v_B : Fin 3 → B := fun i ↦
    ⟨divBy (paramTuple u v z i) a, Ideal.divBy_mem_affineBlowup
      (span_range_paramTuple hspan ▸ Ideal.subset_span ⟨i, rfl⟩)⟩
  have hv_B_mul (i : Fin 3) : algebraMap S B a * v_B i = algebraMap S B (paramTuple u v z i) :=
    Subtype.ext (algebraMap_mul_divBy (paramTuple u v z i) a)
  have heval_eq : algebraMap S B (eval (paramTuple u v z) P) =
      algebraMap S B a ^ m * eval₂ (algebraMap S B) v_B P := by
    conv_lhs => rw [P.as_sum, map_sum, map_sum]
    conv_rhs => rw [P.as_sum, eval₂_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hdeg : s 0 + s 1 + s 2 = m := by
      have := hP_hom (mem_support_iff.mp hs)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
    rw [eval_monomial, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three,
      map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      ← hv_B_mul 0, ← hv_B_mul 1, ← hv_B_mul 2]
    rw [mul_pow, mul_pow, mul_pow, ← hdeg]
    ring
  obtain ⟨r_B, hr_B⟩ := Ideal.mem_span_singleton.mp
    (mem_span_algebraMap_pow_of_mem_maximalIdeal_pow ha hdiff)
  have hsub_eq : f_B - eval₂ (algebraMap S B) v_B P = algebraMap S B a * r_B := by
    apply hreg_pow.left
    change algebraMap S B a ^ m * (f_B - eval₂ (algebraMap S B) v_B P) =
      algebraMap S B a ^ m * (algebraMap S B a * r_B)
    rw [mul_sub, ← hf_B, ← heval_eq, ← map_sub, hr_B, pow_succ]; ring
  have hmk_eq : Ideal.Quotient.mk (Ideal.span {algebraMap S B a}) f_B =
      Ideal.Quotient.mk (Ideal.span {algebraMap S B a}) (eval₂ (algebraMap S B) v_B P) := by
    rw [← sub_eq_zero, ← map_sub, hsub_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right r_B _ (Ideal.subset_span (Set.mem_singleton _))
  rw [hmk_eq]
  change pointBlowupQuotEquiv hdim hspan j
      (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}) (eval₂ (algebraMap S B) v_B P)) =
    dehomogChart (ResidueField S) j F
  rw [← hP_map]
  let ψ : B →+* MvPolynomial (Fin 2) (ResidueField S) :=
    (pointBlowupQuotEquiv hdim hspan j).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}))
  change ψ (eval₂ (algebraMap S B) v_B P) =
    dehomogChart (ResidueField S) j (MvPolynomial.map (residue S) P)
  have hhom : eval₂Hom (ψ.comp (algebraMap S B)) (fun i ↦ ψ (v_B i)) =
      (dehomogChart (ResidueField S) j).toRingHom.comp (MvPolynomial.map (residue S)) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [dehomogChart_eq, rename_C, dehomog2_C]
      exact pointBlowupQuotEquiv_algebraMap hdim hspan j r
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', map_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [dehomogChart_eq, rename_X]
      by_cases hij : i = j
      · subst hij
        rw [Equiv.swap_apply_left, dehomog2_X_two]
        have hv1 : v_B i = 1 := Subtype.ext <| by
          change divBy a a = 1
          exact (IsLocalization.map_units (Localization.Away a)
            (⟨a, 1, pow_one a⟩ : Submonoid.powers a)).mul_left_cancel <| by
            simp
        rw [hv1, map_one]
      · let k : Fin 2 := (chartIndexEquiv j).symm ⟨i, hij⟩
        have hi_eq : i = Equiv.swap j 2 (Fin.castSucc k) := by
          have := congrArg Subtype.val ((chartIndexEquiv j).apply_symm_apply ⟨i, hij⟩)
          exact this.symm
        have hswap_i : Equiv.swap j 2 i = Fin.castSucc k := by
          rw [hi_eq, Equiv.swap_apply_self]
        rw [hswap_i, dehomog2_X_castSucc]
        have hv_eq : v_B i = ⟨divBy (paramTuple u v z (Equiv.swap j 2 (Fin.castSucc k))) a,
            Ideal.divBy_mem_affineBlowup
              (span_range_paramTuple hspan ▸ Ideal.subset_span ⟨_, rfl⟩)⟩ :=
          Subtype.ext (by rw [← hi_eq])
        rw [hv_eq]
        exact pointBlowupQuotEquiv_divBy hdim hspan j k
  have h1 : ψ (eval₂ (algebraMap S B) v_B P) =
      eval₂Hom (ψ.comp (algebraMap S B)) (fun i ↦ ψ (v_B i)) P := by
    rw [hom_eval₂]; rfl
  rw [h1, hhom]; rfl

private lemma dehomogChart_ne_zero_of_isHomogeneous {k : Type*} [Field k]
    {F : MvPolynomial (Fin 3) k} {m : ℕ} (hF : F.IsHomogeneous m) (hF0 : F ≠ 0) (j : Fin 3) :
    dehomogChart k j F ≠ 0 := by
  classical
  let σ : Equiv.Perm (Fin 3) := Equiv.swap j 2
  let F' : MvPolynomial (Fin 3) k := rename σ F
  have hF' : F'.IsHomogeneous m := by
    dsimp only [F']; rw [F.as_sum, map_sum]; refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    rw [rename_monomial]; intro t ht; rw [coeff_monomial] at ht; split_ifs at ht with hts
    · subst hts
      have hdeg := hF (mem_support_iff.mp hs)
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp),
        ← Finsupp.weight_apply]; exact hdeg
    · exact absurd rfl ht
  have hF'0 : F' ≠ 0 := fun h0 ↦ hF0 <| by
    have := congrArg (rename σ.symm) h0; simpa [F', rename_rename] using this
  obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hF'0)
  have hs_deg : s 0 + s 1 + s 2 = m := by
    have := hF' (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  let s2 : Fin 2 →₀ ℕ := Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)
  have hcoeff : (dehomogChart k j F).coeff s2 = F'.coeff s := by
    change (dehomog2 k F').coeff s2 = F'.coeff s
    conv_lhs => rw [F'.as_sum, map_sum]
    rw [show (∑ x ∈ F'.support, dehomog2 k (monomial x (F'.coeff x))).coeff s2 =
        ∑ x ∈ F'.support, (dehomog2 k (monomial x (F'.coeff x))).coeff s2 from
      map_sum (MvPolynomial.lcoeff (σ := Fin 2) k s2) _ _]
    refine (Finset.sum_eq_single s (fun u hu hus ↦ ?_) (fun hnot ↦ absurd hs hnot)).trans ?_
    · have hu_deg : u 0 + u 1 + u 2 = m := by
        have := hF' (mem_support_iff.mp hu)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
      rw [dehomog2_eq, aeval_monomial, algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
      have hmon : C (F'.coeff u) *
          ((X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ u 0 *
           (X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ u 1) =
          monomial (Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1)) (F'.coeff u) := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [hmon, coeff_monomial]
      refine ite_eq_right_iff.mpr fun heq ↦ False.elim <| hus ?_
      have h0 : u 0 = s 0 := by
        simpa [s2, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using
          congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
      have h1 : u 1 = s 1 := by
        simpa [s2, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using
          congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
      ext i; fin_cases i
      · exact h0
      · exact h1
      · change u 2 = s 2; omega
    · rw [dehomog2_eq, aeval_monomial, algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
      have hmon : C (F'.coeff s) *
          ((X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ s 0 *
           (X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ s 1) =
          monomial s2 (F'.coeff s) := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp [s2, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [hmon, coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  intro h0
  rw [h0] at hcoeff
  have hzero : (0 : MvPolynomial (Fin 2) k).coeff s2 = 0 := by simp
  exact mem_support_iff.mp hs (hzero.symm.trans hcoeff).symm

private lemma dehomogChart_totalDegree_le {k : Type*} [Field k]
    {F : MvPolynomial (Fin 3) k} {m : ℕ} (hF : F.IsHomogeneous m) (j : Fin 3) :
    (dehomogChart k j F).totalDegree ≤ m := by
  classical
  rw [F.as_sum, map_sum]
  refine totalDegree_sum_le _ _ _ fun s hs ↦ ?_
  have hdeg : s 0 + s 1 + s 2 = m := by
    have := hF (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  rw [dehomogChart_eq, rename_monomial, dehomog2_eq, aeval_monomial, algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  set t := Finsupp.mapDomain (Equiv.swap j 2) s
  have ht_sum : t 0 + t 1 + t 2 = m := by
    have hsum : t.sum (fun _ n ↦ n) = s.sum (fun _ n ↦ n) :=
      Finsupp.sum_mapDomain_index (by simp) (by intros; simp)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
      Fin.sum_univ_three, Fin.sum_univ_three] at hsum
    omega
  have h0 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ t 0).totalDegree ≤ t 0 := by
    refine (totalDegree_pow _ _).trans ?_; simp [totalDegree_X]
  have h1 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ t 1).totalDegree ≤ t 1 := by
    refine (totalDegree_pow _ _).trans ?_; simp [totalDegree_X]
  have hmul : (C (F.coeff s) *
      ((X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ t 0 *
       (X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ t 1)).totalDegree ≤ t 0 + t 1 := by
    refine (totalDegree_mul _ _).trans ?_
    simpa [totalDegree_C] using (totalDegree_mul _ _).trans (add_le_add h0 h1)
  exact hmul.trans (by omega)

theorem exists_notMem_mul_mem_pow_of_mem_loc_pow {B : Type*} [CommRing B]
    (Q : Ideal B) [Q.IsPrime] {g : B} {n : ℕ}
    (hmem : algebraMap B (Localization.AtPrime Q) g ∈
      maximalIdeal (Localization.AtPrime Q) ^ n) :
    ∃ r ∉ Q, r * g ∈ Q ^ n := by
  have hmap_eq : Ideal.map (algebraMap B (Localization.AtPrime Q)) Q =
      maximalIdeal (Localization.AtPrime Q) :=
    IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q)
  rw [← hmap_eq, ← Ideal.map_pow] at hmem
  obtain ⟨⟨⟨x, hx⟩, ⟨s, hsQ⟩⟩, hxs⟩ :=
    (IsLocalization.mem_map_algebraMap_iff Q.primeCompl (Localization.AtPrime Q)).mp hmem
  have hxs' : algebraMap B (Localization.AtPrime Q) (g * s) =
      algebraMap B (Localization.AtPrime Q) x := by
    rw [map_mul]; exact hxs
  obtain ⟨⟨t, htQ⟩, ht_eq⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) hxs'
  refine ⟨t * s, ‹Q.IsPrime›.mul_notMem htQ hsQ, ?_⟩
  have hmul : (t * s) * g = t * x := by
    have : t * (g * s) = t * x := ht_eq
    linear_combination this
  rw [hmul]
  exact Ideal.mul_mem_left _ t hx

theorem comap_map_of_surjective_ker_le {B C : Type*} [CommRing B] [CommRing C]
    {ψ : B →+* C} (hsurj : Function.Surjective ψ) {Q : Ideal B} (hker : RingHom.ker ψ ≤ Q) :
    (Q.map ψ).comap ψ = Q := by
  ext b; simp only [Ideal.mem_comap]
  constructor
  · intro hb
    obtain ⟨q, hq, hqb⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).mp hb
    have hdiff : b - q ∈ Q := hker (by simp [RingHom.mem_ker, hqb])
    simpa using add_mem hdiff hq
  · exact fun hb ↦ Ideal.mem_map_of_mem ψ hb

theorem isPrime_map_of_surjective_ker_le {B C : Type*} [CommRing B] [CommRing C]
    {ψ : B →+* C} (hsurj : Function.Surjective ψ) {Q : Ideal B} [Q.IsPrime]
    (hker : RingHom.ker ψ ≤ Q) : (Q.map ψ).IsPrime := by
  have hcomap := comap_map_of_surjective_ker_le hsurj hker
  refine ⟨fun htop ↦ ‹Q.IsPrime›.ne_top (by rw [← hcomap, htop, Ideal.comap_top]),
    fun {x y} hxy ↦ ?_⟩
  obtain ⟨bx, rfl⟩ := hsurj x; obtain ⟨by_, rfl⟩ := hsurj y
  rw [← map_mul, ← Ideal.mem_comap, hcomap] at hxy
  exact (‹Q.IsPrime›.mem_or_mem hxy).imp (Ideal.mem_map_of_mem ψ) (Ideal.mem_map_of_mem ψ)

theorem isMaximal_map_of_surjective_ker_le {B C : Type*} [CommRing B] [CommRing C]
    {ψ : B →+* C} (hsurj : Function.Surjective ψ) {Q : Ideal B} [Q.IsMaximal]
    (hker : RingHom.ker ψ ≤ Q) : (Q.map ψ).IsMaximal := by
  have hcomap := comap_map_of_surjective_ker_le hsurj hker
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ‹Q.IsMaximal›.ne_top ((Ideal.eq_top_iff_one Q).mpr <| by
    rw [← hcomap, Ideal.mem_comap, map_one]; exact h1), fun J x hle hx hxJ ↦ ?_⟩
  obtain ⟨bx, rfl⟩ := hsurj x
  have hbxQ : bx ∉ Q := fun h ↦ hx (Ideal.mem_map_of_mem ψ h)
  have hsup_top : Q ⊔ Ideal.span {bx} = ⊤ :=
    ‹Q.IsMaximal›.out.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
      hbxQ (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)))
  have hle_comap : Q ⊔ Ideal.span {bx} ≤ J.comap ψ :=
    sup_le (by rw [← hcomap]; exact Ideal.comap_mono hle)
      ((Ideal.span_singleton_le_iff_mem _).mpr hxJ)
  have h1 : (1 : B) ∈ J.comap ψ := hle_comap (hsup_top ▸ trivial)
  simpa [Ideal.mem_comap] using h1

private lemma pointBlowup_fiberHom_ker_le (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3)
    (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))))
    (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S) :
    let a := paramTuple u v z j
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    RingHom.ker ((pointBlowupQuotEquiv hdim hspan j).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}))) ≤ Q := by
  intro a B b hb
  have ha_Q : algebraMap S B a ∈ Q := by
    rw [← Ideal.mem_comap, hQ_over]
    exact span_range_paramTuple hspan ▸ Ideal.subset_span ⟨j, rfl⟩
  let e := pointBlowupQuotEquiv hdim hspan j
  have hmk0 : Ideal.Quotient.mk (Ideal.span {algebraMap S B a}) b = 0 :=
    e.injective (by change e (Ideal.Quotient.mk _ b) = e 0; rw [map_zero]; exact hb)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk0
  obtain ⟨c, rfl⟩ := hmk0
  exact Ideal.mul_mem_right c Q ha_Q

private noncomputable abbrev pointBlowupFiberHom (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3) :
    (maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j)) →+* MvPolynomial (Fin 2) (ResidueField S) :=
  (pointBlowupQuotEquiv hdim hspan j).toRingHom.comp
    (Ideal.Quotient.mk (Ideal.span {algebraMap S _ (paramTuple u v z j)}))

private lemma pointBlowup_fiberHom_props (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3)
    (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))))
    (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S) :
    let ψ := pointBlowupFiberHom hdim hspan j
    Function.Surjective ψ ∧ RingHom.ker ψ ≤ Q ∧ (Q.map ψ).comap ψ = Q := by
  have hsurj : Function.Surjective (pointBlowupFiberHom hdim hspan j) :=
    (pointBlowupQuotEquiv hdim hspan j).surjective.comp Ideal.Quotient.mk_surjective
  have hker := pointBlowup_fiberHom_ker_le hdim hspan j Q hQ_over
  exact ⟨hsurj, hker, comap_map_of_surjective_ker_le hsurj hker⟩

/-- **Multiplicity non-increase under point blowup** (for ANY prime `Q` over `𝔪` on any affine
chart): if `ordMax f = m` and `algebraMap S B f = algebraMap S B a ^ m * f_B`, then for every
prime `Q ⊂ B` lying over `𝔪`, `ordMax (algebraMap B (Localization.AtPrime Q) f_B) ≤ m`. -/
theorem ordMax_pointBlowup_le (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3) {f : S} (hf0 : f ≠ 0)
    {f_B : (maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))}
    (hf_eq : algebraMap S _ f =
      algebraMap S _ (paramTuple u v z j) ^ ordMax f * f_B)
    (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))))
    [Q.IsPrime] (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S) :
    ordMax (algebraMap _ (Localization.AtPrime Q) f_B) ≤ ordMax f := by
  let a := paramTuple u v z j
  let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
  let m := ordMax f
  have hf_mem : f ∈ maximalIdeal S ^ m := mem_maximalIdeal_pow_ordMax hf0
  have hF0 : initialForm hdim hspan m hf_mem ≠ 0 := by
    rw [Ne, initialForm_eq_zero_iff]; exact notMem_maximalIdeal_pow_ordMax_succ hf0
  have hF_hom := initialForm_isHomogeneous hdim hspan m hf_mem
  obtain ⟨g_B, ⟨hg_eq, hg_img⟩, _⟩ :=
    existsUnique_strictTransform_pointBlowup hdim hspan j hf_mem
  have hfB_eq : f_B = g_B :=
    ((Ideal.isRegular_algebraMap_affineBlowup (I := maximalIdeal S) (a := a)).pow m).left
      (hf_eq.symm.trans hg_eq)
  rw [hfB_eq]
  by_cases h0 : algebraMap B (Localization.AtPrime Q) g_B = 0
  · rw [h0, ordMax_zero]; exact Nat.zero_le m
  have _ : IsRegularRing B := isRegularRing_pointBlowup hdim hspan j
  have _ : IsRegularLocalRing (Localization.AtPrime Q) := inferInstance
  by_contra hgt
  change ¬ ordMax (algebraMap B (Localization.AtPrime Q) g_B) ≤ m at hgt
  obtain ⟨r, hrQ, hrg⟩ := exists_notMem_mul_mem_pow_of_mem_loc_pow Q
    ((le_ordMax_iff h0 (m + 1)).mp (by omega))
  let ψ : B →+* MvPolynomial (Fin 2) (ResidueField S) :=
    (pointBlowupQuotEquiv hdim hspan j).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}))
  obtain ⟨hψ_surj, hker, h𝔫_comap⟩ := pointBlowup_fiberHom_props hdim hspan j Q hQ_over
  have _ : (Q.map ψ).IsPrime := isPrime_map_of_surjective_ker_le hψ_surj hker
  have hψrg : ψ r * ψ g_B ∈ (Q.map ψ) ^ (m + 1) := by
    rw [← map_mul, ← Ideal.map_pow ψ Q (m + 1)]
    exact Ideal.mem_map_of_mem ψ hrg
  have hψr_not : ψ r ∉ Q.map ψ := fun h ↦ hrQ (h𝔫_comap ▸ h)
  exact mul_not_mem_pow_succ_of_totalDegree_le
    (dehomogChart_ne_zero_of_isHomogeneous hF_hom hF0 j)
    (dehomogChart_totalDegree_le hF_hom j) (Q.map ψ) hψr_not
    ((hg_img : ψ g_B = _) ▸ hψrg)

/-- For a maximal ideal `Q` on a point-blowup chart lying over `𝔪`, if `ordMax f = m` and
`ordMax f_B = m` in `B_Q`, then `dehomogChart (ResidueField S) j (initialForm f) ∈ 𝔫 ^ m`,
where `𝔫` is the corresponding maximal ideal of `k[X₀, X₁]`. -/
theorem dehomogChart_mem_pow_of_ordMax_eq (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3) {f : S} (hf0 : f ≠ 0)
    {f_B : (maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))}
    (hf_eq : algebraMap S _ f =
      algebraMap S _ (paramTuple u v z j) ^ ordMax f * f_B)
    (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))))
    [Q.IsMaximal] (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S)
    (hord : ordMax (algebraMap _ (Localization.AtPrime Q) f_B) = ordMax f) :
    let a := paramTuple u v z j
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    let ψ : B →+* MvPolynomial (Fin 2) (ResidueField S) :=
      (pointBlowupQuotEquiv hdim hspan j).toRingHom.comp
        (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}))
    let 𝔫 : Ideal (MvPolynomial (Fin 2) (ResidueField S)) := Q.map ψ
    𝔫.IsMaximal ∧
      dehomogChart (ResidueField S) j
        (initialForm hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0)) ∈ 𝔫 ^ ordMax f := by
  let a := paramTuple u v z j
  let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
  let m := ordMax f
  have hf_mem : f ∈ maximalIdeal S ^ m := mem_maximalIdeal_pow_ordMax hf0
  obtain ⟨g_B, ⟨hg_eq, hg_img⟩, _⟩ :=
    existsUnique_strictTransform_pointBlowup hdim hspan j hf_mem
  have hfB_eq : f_B = g_B :=
    ((Ideal.isRegular_algebraMap_affineBlowup (I := maximalIdeal S) (a := a)).pow m).left
      (hf_eq.symm.trans hg_eq)
  let ψ := pointBlowupFiberHom hdim hspan j
  obtain ⟨hψ_surj, hker, h𝔫_comap⟩ := pointBlowup_fiberHom_props hdim hspan j Q hQ_over
  have h𝔫_max : (Q.map ψ).IsMaximal := isMaximal_map_of_surjective_ker_le hψ_surj hker
  refine ⟨h𝔫_max, ?_⟩
  by_cases hm0 : ordMax f = 0
  · have htop : (Q.map ψ) ^ ordMax f = ⊤ := by rw [hm0, pow_zero]; exact Ideal.one_eq_top
    rw [htop]; trivial
  have h0 : algebraMap B (Localization.AtPrime Q) f_B ≠ 0 := fun hzero ↦ by
    rw [hzero, ordMax_zero] at hord; exact hm0 hord.symm
  have _ : IsRegularRing B := isRegularRing_pointBlowup hdim hspan j
  have _ : IsRegularLocalRing (Localization.AtPrime Q) := inferInstance
  have hg_mem_loc : algebraMap B (Localization.AtPrime Q) g_B ∈
      maximalIdeal (Localization.AtPrime Q) ^ m := by
    rw [← hfB_eq]; exact (le_ordMax_iff h0 m).mp hord.ge
  obtain ⟨r, hrQ, hrg⟩ := exists_notMem_mul_mem_pow_of_mem_loc_pow Q hg_mem_loc
  have hψrg : ψ r * ψ g_B ∈ (Q.map ψ) ^ m := by
    rw [← map_mul, ← Ideal.map_pow ψ Q m]; exact Ideal.mem_map_of_mem ψ hrg
  have hψr_not : ψ r ∉ Q.map ψ := fun h ↦ hrQ (h𝔫_comap ▸ h)
  have hcop : IsCoprime (Ideal.span {ψ r}) ((Q.map ψ) ^ m) := by
    have h1 : IsCoprime (Ideal.span {ψ r}) (Q.map ψ) := by
      rw [Ideal.isCoprime_iff_sup_eq]
      exact h𝔫_max.out.2 _ (lt_of_le_of_ne le_sup_right fun heq ↦
        hψr_not (heq ▸ Ideal.mem_sup_left (Ideal.subset_span rfl)))
    exact h1.pow_right
  rw [Ideal.isCoprime_iff_exists] at hcop
  obtain ⟨u1, hu1, u2, hu2, hsum1⟩ := hcop
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hu1
  have hmul_g : ψ g_B = c * (ψ r * ψ g_B) + u2 * ψ g_B := by
    have := congrArg (· * ψ g_B) hsum1; linear_combination -this
  have hψg_mem : ψ g_B ∈ (Q.map ψ) ^ m := by
    rw [hmul_g]; exact add_mem (Ideal.mul_mem_left _ c hψrg) (Ideal.mul_mem_right _ _ hu2)
  exact (hg_img : ψ g_B = _) ▸ hψg_mem

/-- **Ridge Theorem Corollary (`dim Dir(F) = 3`) on Point-Blowup Affine Charts**: if `1 ≤ ordMax f`
and `Module.finrank (ResidueField S) (directrix (initialForm f)) = 3`, then at EVERY maximal ideal
`Q` over `𝔪` on every chart, the multiplicity strictly drops: `ordMax f_B < ordMax f`. -/
theorem ordMax_pointBlowup_lt_of_finrank_directrix_eq_three (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3) {f : S} (hf0 : f ≠ 0)
    (hm1 : 1 ≤ ordMax f)
    (hdir : Module.finrank (ResidueField S)
      (directrix (initialForm hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0))) = 3)
    {f_B : (maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))}
    (hf_eq : algebraMap S _ f =
      algebraMap S _ (paramTuple u v z j) ^ ordMax f * f_B)
    (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))))
    [Q.IsMaximal] (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S) :
    ordMax (algebraMap _ (Localization.AtPrime Q) f_B) < ordMax f := by
  have hle := ordMax_pointBlowup_le hdim hspan j hf0 hf_eq Q hQ_over
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨h𝔫_max, hmem⟩ :=
    dehomogChart_mem_pow_of_ordMax_eq hdim hspan j hf0 hf_eq Q hQ_over heq
  let F := initialForm hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0)
  have hF_hom : F.IsHomogeneous (ordMax f) :=
    initialForm_isHomogeneous hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0)
  have hF0 : F ≠ 0 := by
    rw [Ne, initialForm_eq_zero_iff]; exact notMem_maximalIdeal_pow_ordMax_succ hf0
  have hridge := ridge_theorem_proj2 hF_hom hF0 hm1 j _ hmem
  have htop : directrix F = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using hdir)
  have h1 := hridge _ (htop ▸ trivial : (Pi.single j (1 : ResidueField S)) ∈ directrix F)
  have hlin1 : dehomogChart (ResidueField S) j
      (lipLinF (Pi.single j (1 : ResidueField S))) = 1 := by
    have hlin : lipLinF (Pi.single j (1 : ResidueField S)) = X j := by
      rw [linForm_eq]; simp [Pi.single_apply]
    rw [hlin, dehomogChart_eq, rename_X, Equiv.swap_apply_left, dehomog2_X_two]
  rw [hlin1] at h1
  exact h𝔫_max.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- **Ridge Theorem Corollary (`dim Dir(F) = 2`) on Point-Blowup Affine Charts**: if `1 ≤ ordMax f`
and `Module.finrank (ResidueField S) (directrix (initialForm f)) = 2`, then at EVERY maximal ideal
`Q` over `𝔪` on chart `j` where `ordMax f_B = ordMax f`, the image `Q.map ψ` in `k[X₀, X₁]` is a
UNIQUE `k`-rational point `Ideal.span {X 0 - C α, X 1 - C β}` (no residue field extension). -/
theorem pointBlowup_eq_span_rational_of_finrank_directrix_eq_two (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3) {f : S} (hf0 : f ≠ 0)
    (hm1 : 1 ≤ ordMax f)
    (hdir : Module.finrank (ResidueField S)
      (directrix (initialForm hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0))) = 2)
    {f_B : (maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))}
    (hf_eq : algebraMap S _ f =
      algebraMap S _ (paramTuple u v z j) ^ ordMax f * f_B)
    (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))))
    [Q.IsMaximal] (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S)
    (hord : ordMax (algebraMap _ (Localization.AtPrime Q) f_B) = ordMax f) :
    let a := paramTuple u v z j
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    let ψ : B →+* MvPolynomial (Fin 2) (ResidueField S) :=
      (pointBlowupQuotEquiv hdim hspan j).toRingHom.comp
        (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}))
    ∃! p : ResidueField S × ResidueField S,
      Q.map ψ = Ideal.span {X 0 - C p.1, X 1 - C p.2} := by
  let k := ResidueField S
  let ψ := pointBlowupFiberHom hdim hspan j
  let 𝔫 : Ideal (MvPolynomial (Fin 2) k) := Q.map ψ
  obtain ⟨h𝔫_max, hmem⟩ :=
    dehomogChart_mem_pow_of_ordMax_eq hdim hspan j hf0 hf_eq Q hQ_over hord
  let F := initialForm hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0)
  have hF_hom : F.IsHomogeneous (ordMax f) :=
    initialForm_isHomogeneous hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0)
  have hF0 : F ≠ 0 := by
    rw [Ne, initialForm_eq_zero_iff]; exact notMem_maximalIdeal_pow_ordMax_succ hf0
  have hridge := ridge_theorem_proj2 hF_hom hF0 hm1 j 𝔫 hmem
  let σ : Equiv.Perm (Fin 3) := Equiv.swap j 2
  have hdehom_lin (L : Fin 3 → k) :
      dehomogChart k j (lipLinF L) =
        C (L (σ 0)) * X 0 + C (L (σ 1)) * X 1 + C (L j) := by
    rw [dehomogChart_eq, linForm_eq, map_sum, map_sum, ← Equiv.sum_comp σ, Fin.sum_univ_three]
    simp only [map_mul, rename_C, rename_X, σ, Equiv.swap_apply_self, Equiv.swap_apply_left,
      Equiv.swap_apply_right, dehomog2_C, dehomog2_X_two, mul_one]
    rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl, show (1 : Fin 3) = Fin.castSucc 1 from rfl,
      dehomog2_X_castSucc, dehomog2_X_castSucc]
  let W : Submodule k (Fin 3 → k) :=
    { carrier := {L | dehomogChart k j (lipLinF L) ∈ 𝔫}
      zero_mem' := by simp [linForm_zero]
      add_mem' := fun {x y} hx hy ↦ by
        change dehomogChart k j (lipLinF (x + y)) ∈ 𝔫
        have hadd : lipLinF (x + y) = lipLinF x + lipLinF y := by
          rw [linForm_eq, linForm_eq, linForm_eq]
          simp [add_mul, Finset.sum_add_distrib]
        rw [hadd, map_add]; exact add_mem hx hy
      smul_mem' := fun c {x} hx ↦ by
        change dehomogChart k j (lipLinF (c • x)) ∈ 𝔫
        have hsmul : lipLinF (c • x) = C c * lipLinF x := by
          rw [linForm_eq, linForm_eq]
          simp [Finset.mul_sum, mul_assoc]
        rw [hsmul, map_mul]; exact Ideal.mul_mem_left _ _ hx }
  have hC_zero : ∀ c : k, C c ∈ 𝔫 → c = 0 := fun c hc ↦ by
    by_contra hc0
    exact h𝔫_max.ne_top (Ideal.eq_top_of_isUnit_mem _ hc ((isUnit_iff_ne_zero.mpr hc0).map C))
  let ev : W →ₗ[k] (Fin 2 → k) :=
    { toFun := fun L i ↦ L.1 (σ (Fin.castSucc i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro ⟨L, hL⟩ h0
    have h00 : L (σ 0) = 0 := congrFun h0 0
    have h01 : L (σ 1) = 0 := congrFun h0 1
    have hLj : L j = 0 := hC_zero (L j) <| by
      have hmL : dehomogChart k j (lipLinF L) ∈ 𝔫 := hL
      rw [hdehom_lin, h00, h01] at hmL; simpa using hmL
    refine Subtype.ext (funext fun r ↦ ?_)
    have hr : r = σ (σ r) := by simp [σ]
    rw [hr]
    generalize σ r = i
    fin_cases i
    · exact h00
    · exact h01
    · simpa [σ] using hLj
  have hfin_W_ge : 2 ≤ Module.finrank k W := hdir ▸ Submodule.finrank_mono hridge
  have hfin_W_le : Module.finrank k W ≤ 2 := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hev_inj
  have hev_surj : Function.Surjective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun]; omega)).mp hev_inj
  obtain ⟨⟨L0, hL0⟩, hL0_ev⟩ := hev_surj ![1, 0]
  obtain ⟨⟨L1, hL1⟩, hL1_ev⟩ := hev_surj ![0, 1]
  let α : k := -L0 j
  let β : k := -L1 j
  have hX0 : X 0 - C α ∈ 𝔫 := by
    have h1 : dehomogChart k j (lipLinF L0) ∈ 𝔫 := hL0
    rw [hdehom_lin, show L0 (σ 0) = 1 from congrFun hL0_ev 0,
      show L0 (σ 1) = 0 from congrFun hL0_ev 1] at h1
    simpa [α, sub_neg_eq_add] using h1
  have hX1 : X 1 - C β ∈ 𝔫 := by
    have h1 : dehomogChart k j (lipLinF L1) ∈ 𝔫 := hL1
    rw [hdehom_lin, show L1 (σ 0) = 0 from congrFun hL1_ev 0,
      show L1 (σ 1) = 1 from congrFun hL1_ev 1] at h1
    simpa [β, sub_neg_eq_add] using h1
  have hle_𝔫 : Ideal.span ({X 0 - C α, X 1 - C β} : Set (MvPolynomial (Fin 2) k)) ≤ 𝔫 :=
    Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption)
  have hspan_max :
      (Ideal.span ({X 0 - C α, X 1 - C β} : Set (MvPolynomial (Fin 2) k))).IsMaximal := by
    let φ : MvPolynomial (Fin 2) k →+* k := MvPolynomial.eval ![α, β]
    have hsurj : Function.Surjective φ := fun c ↦ ⟨C c, by simp [φ]⟩
    have hkerφ : RingHom.ker φ = Ideal.span {X 0 - C α, X 1 - C β} := by
      refine le_antisymm (fun g hg ↦ ?_)
        (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> simp [φ]))
      have hsub : g - C (φ g) ∈ Ideal.span {X 0 - C α, X 1 - C β} := by
        rw [g.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun s _ ↦ ?_
        rw [show φ (monomial s (g.coeff s)) = g.coeff s * (α ^ s 0 * β ^ s 1) by
          simp [φ, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]]
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          map_mul, map_mul, map_pow, map_pow, ← mul_sub]
        refine Ideal.mul_mem_left _ _ ?_
        obtain ⟨q0, hq0⟩ := sub_dvd_pow_sub_pow (X 0 : MvPolynomial (Fin 2) k) (C α) (s 0)
        obtain ⟨q1, hq1⟩ := sub_dvd_pow_sub_pow (X 1 : MvPolynomial (Fin 2) k) (C β) (s 1)
        rw [show (X 0 ^ s 0 * X 1 ^ s 1 - C α ^ s 0 * C β ^ s 1 : MvPolynomial (Fin 2) k) =
            (X 0 ^ s 0 - C α ^ s 0) * X 1 ^ s 1 + C α ^ s 0 * (X 1 ^ s 1 - C β ^ s 1) by ring,
          hq0, hq1]
        exact add_mem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
            (Ideal.subset_span (by simp))))
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
      simpa [RingHom.mem_ker.mp hg] using hsub
    exact hkerφ ▸ RingHom.ker_isMaximal_of_surjective φ hsurj
  have h𝔫_eq : 𝔫 = Ideal.span {X 0 - C α, X 1 - C β} :=
    (hspan_max.eq_of_le h𝔫_max.ne_top hle_𝔫).symm
  refine ⟨(α, β), h𝔫_eq, fun ⟨α', β'⟩ h' ↦ ?_⟩
  have h'eq : 𝔫 = Ideal.span {X 0 - C α', X 1 - C β'} := h'
  have hα' : X 0 - C α' ∈ 𝔫 := h'eq ▸ Ideal.subset_span (by simp)
  have hβ' : X 1 - C β' ∈ 𝔫 := h'eq ▸ Ideal.subset_span (by simp)
  have hd0 : C (α - α') ∈ 𝔫 := by
    rw [map_sub, show (C α - C α' : MvPolynomial (Fin 2) k) = (X 0 - C α') - (X 0 - C α) by ring]
    exact sub_mem hα' hX0
  have hd1 : C (β - β') ∈ 𝔫 := by
    rw [map_sub, show (C β - C β' : MvPolynomial (Fin 2) k) = (X 1 - C β') - (X 1 - C β) by ring]
    exact sub_mem hβ' hX1
  exact Prod.ext (sub_eq_zero.mp (hC_zero _ hd0)).symm (sub_eq_zero.mp (hC_zero _ hd1)).symm

/-- **`τ = 1` (`initialForm f = c · Z^m`): `z`-chart unit theorem**: on the `z`-chart (`j = 2`),
the strict transform `f_B` is a UNIT in `B_Q` for every prime `Q` over `𝔪`. -/
theorem pointBlowup_zChart_isUnit_of_initialForm_X2 (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {f : S} (hf0 : f ≠ 0)
    {c : ResidueField S} (hc : c ≠ 0)
    (hF : initialForm hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0) =
      C c * X 2 ^ ordMax f)
    {f_B : (maximalIdeal S).affineBlowup (paramTuple u v z 2)
      (Localization.Away (paramTuple u v z 2))}
    (hf_eq : algebraMap S _ f =
      algebraMap S _ (paramTuple u v z 2) ^ ordMax f * f_B)
    (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z 2)
      (Localization.Away (paramTuple u v z 2))))
    [Q.IsPrime] (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S) :
    IsUnit (algebraMap _ (Localization.AtPrime Q) f_B) := by
  let a := paramTuple u v z 2
  let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
  let m := ordMax f
  obtain ⟨g_B, ⟨hg_eq, hg_img⟩, _⟩ :=
    existsUnique_strictTransform_pointBlowup hdim hspan 2 (mem_maximalIdeal_pow_ordMax hf0)
  have hfB_eq : f_B = g_B :=
    ((Ideal.isRegular_algebraMap_affineBlowup (I := maximalIdeal S) (a := a)).pow m).left
      (hf_eq.symm.trans hg_eq)
  rw [hfB_eq]
  have hg_notQ : g_B ∉ Q := fun hgQ ↦ by
    let ψ : B →+* MvPolynomial (Fin 2) (ResidueField S) :=
      (pointBlowupQuotEquiv hdim hspan 2).toRingHom.comp
        (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}))
    have hψ_surj : Function.Surjective ψ :=
      (pointBlowupQuotEquiv hdim hspan 2).surjective.comp Ideal.Quotient.mk_surjective
    have h𝔫_prime := isPrime_map_of_surjective_ker_le hψ_surj
      (pointBlowup_fiberHom_ker_le hdim hspan 2 Q hQ_over)
    have hψg : ψ g_B = C c := by
      change pointBlowupQuotEquiv hdim hspan 2 _ = _
      rw [hg_img, hF, map_mul, map_pow, dehomogChart_eq, dehomogChart_eq, rename_C, rename_X,
        Equiv.swap_self, Equiv.refl_apply, dehomog2_C, dehomog2_X_two, one_pow, mul_one]
    exact h𝔫_prime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (hψg ▸ Ideal.mem_map_of_mem ψ hgQ) ((isUnit_iff_ne_zero.mpr hc).map C))
  exact IsLocalization.map_units (Localization.AtPrime Q) (⟨g_B, hg_notQ⟩ : Q.primeCompl)

/-- **`τ = 1` (`initialForm f = c · Z^m`): `u`-chart / `v`-chart ridge line**: on chart `j = 0`
(or `j = 1`), any maximal ideal `Q` over `𝔪` where `ordMax f_B = ordMax f` contains `z / x_j`. -/
theorem pointBlowup_divBy_z_mem_of_initialForm_X2 (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {j : Fin 3} (hj : j ≠ 2)
    {f : S} (hf0 : f ≠ 0) (hm1 : 1 ≤ ordMax f)
    {c : ResidueField S} (hc : c ≠ 0)
    (hF : initialForm hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0) =
      C c * X 2 ^ ordMax f)
    {f_B : (maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))}
    (hf_eq : algebraMap S _ f =
      algebraMap S _ (paramTuple u v z j) ^ ordMax f * f_B)
    (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))))
    [Q.IsMaximal] (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S)
    (hord : ordMax (algebraMap _ (Localization.AtPrime Q) f_B) = ordMax f) :
    have hz : z ∈ maximalIdeal S := span_range_paramTuple hspan ▸ Ideal.subset_span ⟨2, rfl⟩
    (⟨divBy z (paramTuple u v z j), Ideal.divBy_mem_affineBlowup hz⟩ :
      (maximalIdeal S).affineBlowup (paramTuple u v z j)
        (Localization.Away (paramTuple u v z j))) ∈ Q := by
  intro hz
  let a := paramTuple u v z j
  let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
  obtain ⟨h𝔫_max, hmem⟩ :=
    dehomogChart_mem_pow_of_ordMax_eq hdim hspan j hf0 hf_eq Q hQ_over hord
  let ψ : B →+* MvPolynomial (Fin 2) (ResidueField S) :=
    (pointBlowupQuotEquiv hdim hspan j).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}))
  obtain ⟨_, _, h𝔫_comap⟩ := pointBlowup_fiberHom_props hdim hspan j Q hQ_over
  let k : Fin 2 := ⟨(j : ℕ), by omega⟩
  have hjk : Fin.castSucc k = j := Fin.ext rfl
  have hdehom : dehomogChart (ResidueField S) j (C c * X 2 ^ ordMax f) =
      C c * X k ^ ordMax f := by
    rw [map_mul, map_pow, dehomogChart_eq, dehomogChart_eq, rename_C, rename_X,
      Equiv.swap_apply_right, ← hjk, dehomog2_C, dehomog2_X_castSucc]
  rw [hF, hdehom] at hmem
  have hXk_pow : X k ^ ordMax f ∈ Q.map ψ :=
    (h𝔫_max.isPrime.mem_or_mem (Ideal.pow_le_self (by omega) hmem)).resolve_left fun hc_mem ↦
      h𝔫_max.ne_top (Ideal.eq_top_of_isUnit_mem _ hc_mem ((isUnit_iff_ne_zero.mpr hc).map C))
  have hXk_mem : X k ∈ Q.map ψ := h𝔫_max.isPrime.mem_of_pow_mem (ordMax f) hXk_pow
  have hψ_z : ψ ⟨divBy z a, Ideal.divBy_mem_affineBlowup hz⟩ = X k := by
    have hswap : Equiv.swap j 2 (Fin.castSucc k) = 2 := by rw [hjk, Equiv.swap_apply_left]
    have hy_eq : paramTuple u v z (Equiv.swap j 2 (Fin.castSucc k)) = z := by
      rw [hswap]; rfl
    have hsub : (⟨divBy z a, Ideal.divBy_mem_affineBlowup hz⟩ : B) =
        ⟨divBy (paramTuple u v z (Equiv.swap j 2 (Fin.castSucc k))) a,
          Ideal.divBy_mem_affineBlowup (by rw [hy_eq]; exact hz)⟩ :=
      Subtype.ext (by dsimp only; rw [hy_eq])
    rw [hsub]
    exact pointBlowupQuotEquiv_divBy hdim hspan j k
  rw [← h𝔫_comap, Ideal.mem_comap, hψ_z]
  exact hXk_mem

end PointBlowupChart

end AlgebraicGeometry
