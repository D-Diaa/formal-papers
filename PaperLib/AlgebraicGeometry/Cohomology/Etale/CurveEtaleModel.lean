/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.Kaehler.FormallyEtale

/-! # Truncated Étale Jets, Iterated Tensors, and Standard Étale Curve Models
Constructs truncated polynomial jet rings `R[ε]/(ε^m)`, formal étale jet lifts and shift
identities, iterated étale tensor products over `Ω`, rational-place evaluations, uniformizer
criteria, and standard étale Dedekind models of algebraic function fields over an algebraically
closed field `Ω`. -/
public section
noncomputable section
open scoped TensorProduct Polynomial IntermediateField
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### Section 1: Truncated Polynomial Jets and Iterated Étale Tensors -/
section JetAndTensor

/-- The `m`-th truncated polynomial jet ring `R[ε]/(ε^m)`. -/
abbrev TruncatedJetRing (R : Type u) [CommRing R] (m : ℕ) :=
  Polynomial R ⧸ Ideal.span ({(Polynomial.X : Polynomial R) ^ m} : Set (Polynomial R))

/-- Quotient projection `R[X] →+* R[ε]/(ε^m)` onto the `m`-th truncated jet ring. -/
@[expose] def truncatedJetMk (R : Type u) [CommRing R] (m : ℕ) :
    Polynomial R →+* TruncatedJetRing R m :=
  Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial R) ^ m} : Set (Polynomial R)))

private lemma jet_coeff_eq_zero_of_mem {R : Type u} [CommRing R] {m j : ℕ} (hj : j < m)
    {p : Polynomial R}
    (hp : p ∈ Ideal.span ({(Polynomial.X : Polynomial R) ^ m} : Set (Polynomial R))) :
    p.coeff j = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [Polynomial.coeff_X_pow_mul']
  exact ite_eq_right (not_le.mpr hj)

/-- Extraction of the `j`-th jet coefficient (`j < m`) from `R[ε]/(ε^m)`. -/
@[expose] def truncatedJetCoeff {R : Type u} [CommRing R] (m j : ℕ) (hj : j < m) :
    TruncatedJetRing R m →ₗ[R] R where
  toFun := Quotient.lift (fun p : Polynomial R ↦ p.coeff j) fun p q h ↦ by
    have hmem : p - q ∈ Ideal.span ({(Polynomial.X : Polynomial R) ^ m} : Set (Polynomial R)) :=
      Ideal.Quotient.eq.mp (Quotient.sound h)
    have h0 := jet_coeff_eq_zero_of_mem hj hmem
    rwa [Polynomial.coeff_sub, sub_eq_zero] at h0
  map_add' x y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Polynomial.coeff_add p q j
  map_smul' r x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (r • p).coeff j = r * p.coeff j
    simp [smul_eq_mul]

/-- The `j`-th coefficient of `truncatedJetMk R m p` is `p.coeff j`. -/
@[simp] theorem truncatedJetCoeff_mk {R : Type u} [CommRing R] (m j : ℕ) (hj : j < m)
    (p : Polynomial R) : truncatedJetCoeff m j hj (truncatedJetMk R m p) = p.coeff j := rfl

/-- Constant-term projection `R[ε]/(ε^m) →ₐ[R] R` sending `ε ↦ 0`. -/
@[expose] def truncatedJetProj0 {R : Type u} [CommRing R] (m : ℕ) (hm : 0 < m) :
    TruncatedJetRing R m →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ (Polynomial.aeval (0 : R)) fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [zero_pow hm.ne']

/-- Evaluating `truncatedJetProj0` on `truncatedJetMk R m p` yields `p.eval 0`. -/
@[simp] theorem truncatedJetProj0_mk {R : Type u} [CommRing R] (m : ℕ) (hm : 0 < m)
    (p : Polynomial R) : truncatedJetProj0 m hm (truncatedJetMk R m p) = p.eval 0 := by
  simp [truncatedJetProj0, truncatedJetMk]

private lemma truncatedJetProj0_surjective {R : Type u} [CommRing R] (m : ℕ) (hm : 0 < m) :
    Function.Surjective (truncatedJetProj0 (R := R) m hm) := fun r ↦
  ⟨truncatedJetMk R m (Polynomial.C r), by rw [truncatedJetProj0_mk, Polynomial.eval_C]⟩

/-- The augmentation ideal `ker(R[ε]/(ε^m) → R)` is nilpotent. -/
theorem isNilpotent_ker_truncatedJetProj0 {R : Type u} [CommRing R] (m : ℕ) (hm : 0 < m) :
    IsNilpotent (RingHom.ker (truncatedJetProj0 (R := R) m hm : TruncatedJetRing R m →+* R)) := by
  refine ⟨m, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hle : RingHom.ker (truncatedJetProj0 (R := R) m hm : TruncatedJetRing R m →+* R) ≤
      Ideal.span ({truncatedJetMk R m Polynomial.X} : Set (TruncatedJetRing R m)) := by
    intro y hy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hp0 : p.eval 0 = 0 := by
      rw [← truncatedJetProj0_mk m hm p]; exact RingHom.mem_ker.mp hy
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hp0
    rw [Polynomial.C_0, sub_zero] at hq
    change truncatedJetMk R m p ∈ _
    rw [hq, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hx' :
      x ∈ (Ideal.span ({truncatedJetMk R m Polynomial.X} : Set (TruncatedJetRing R m))) ^ m :=
    Ideal.pow_right_mono hle m hx
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx'
  obtain ⟨c, rfl⟩ := hx'
  have hXm : (truncatedJetMk R m Polynomial.X) ^ m = 0 := by
    rw [← map_pow, truncatedJetMk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rw [hXm, zero_mul]; exact Ideal.zero_mem _

/-- Functoriality of `TruncatedJetRing` along a ring homomorphism `φ : R →+* S`. -/
@[expose] def truncatedJetMap {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ) :
    TruncatedJetRing R m →+* TruncatedJetRing S m :=
  Ideal.Quotient.lift _ ((truncatedJetMk S m).comp (Polynomial.mapRingHom φ)) fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_X,
      map_mul]
    have h0 : truncatedJetMk S m (Polynomial.X ^ m) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h0, zero_mul]

/-- Coefficient extraction commutes with `truncatedJetMap`. -/
theorem truncatedJetCoeff_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {m j : ℕ} (hj : j < m) (x : TruncatedJetRing R m) :
    truncatedJetCoeff m j hj (truncatedJetMap φ m x) = φ (truncatedJetCoeff m j hj x) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change (p.map φ).coeff j = φ (p.coeff j)
  exact Polynomial.coeff_map φ j

/-- Taylor-shift homomorphism `R[ε]/(ε^{n+2}) →+* (R[η]/(η²))[ε]/(ε^{n+1})`. -/
@[expose] def truncatedJetShift {R : Type u} [CommRing R] (n : ℕ) :
    TruncatedJetRing R (n + 2) →+* TruncatedJetRing (TruncatedJetRing R 2) (n + 1) :=
  let toS : R →+* TruncatedJetRing R 2 := (truncatedJetMk R 2).comp Polynomial.C
  let ε : TruncatedJetRing R 2 := truncatedJetMk R 2 Polynomial.X
  let incl : R →+* TruncatedJetRing (TruncatedJetRing R 2) (n + 1) :=
    (truncatedJetMk (TruncatedJetRing R 2) (n + 1)).comp (Polynomial.C.comp toS)
  let ev : Polynomial R →+* TruncatedJetRing (TruncatedJetRing R 2) (n + 1) :=
    Polynomial.eval₂RingHom incl
      (truncatedJetMk (TruncatedJetRing R 2) (n + 1) (Polynomial.X + Polynomial.C ε))
  Ideal.Quotient.lift _ ev fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul]
    have hε2 : ε ^ 2 = 0 := by
      rw [← map_pow, truncatedJetMk, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
    have hε : (truncatedJetMk (TruncatedJetRing R 2) (n + 1) (Polynomial.C ε)) ^ 2 = 0 := by
      rw [← map_pow, ← map_pow, hε2, map_zero, map_zero]
    have hδ : (truncatedJetMk (TruncatedJetRing R 2) (n + 1) Polynomial.X) ^ (n + 1) = 0 := by
      rw [← map_pow, truncatedJetMk, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
    have hpow : ev (Polynomial.X ^ (n + 2)) = 0 := by
      rw [map_pow]
      have hevX : ev Polynomial.X =
          truncatedJetMk (TruncatedJetRing R 2) (n + 1) Polynomial.X +
            truncatedJetMk (TruncatedJetRing R 2) (n + 1) (Polynomial.C ε) := by
        simp [ev, map_add]
      rw [hevX, add_pow]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      by_cases hk2 : 2 ≤ n + 2 - k
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk2
        have h0 : (truncatedJetMk (TruncatedJetRing R 2) (n + 1) (Polynomial.C ε)) ^
            (n + 2 - k) = 0 := by rw [hr, pow_add, hε, zero_mul]
        rw [h0, mul_zero, zero_mul]
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ k by omega)
        have h0 : (truncatedJetMk (TruncatedJetRing R 2) (n + 1) Polynomial.X) ^ k = 0 := by
          rw [hr, pow_add, hδ, zero_mul]
        rw [h0, zero_mul, zero_mul]
    rw [hpow, zero_mul]

/-- First-order shift identity on truncated jets: `D₁(Dⱼ x) = (j + 1) • Dⱼ₊₁ x`. -/
theorem truncatedJetCoeff_shift {R : Type u} [CommRing R] (n j : ℕ) (hj : j ≤ n)
    (x : TruncatedJetRing R (n + 2)) :
    truncatedJetCoeff 2 1 (by omega)
      (truncatedJetCoeff (n + 1) j (by omega) (truncatedJetShift n x)) =
      (j + 1 : ℕ) • truncatedJetCoeff (n + 2) (j + 1) (by omega) x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  let ε : TruncatedJetRing R 2 := truncatedJetMk R 2 Polynomial.X
  have hε2 : ε ^ 2 = 0 := by
    rw [← map_pow, truncatedJetMk, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  let toJ2 : R →+* TruncatedJetRing R 2 := (truncatedJetMk R 2).comp Polynomial.C
  have hshift_eq (q : Polynomial R) : truncatedJetShift n (truncatedJetMk R (n + 2) q) =
      truncatedJetMk (TruncatedJetRing R 2) (n + 1)
        (Polynomial.eval₂ (Polynomial.C.comp toJ2) (Polynomial.X + Polynomial.C ε) q) := by
    change Polynomial.eval₂
      ((truncatedJetMk (TruncatedJetRing R 2) (n + 1)).comp (Polynomial.C.comp toJ2))
      (truncatedJetMk (TruncatedJetRing R 2) (n + 1) (Polynomial.X + Polynomial.C ε)) q = _
    rw [Polynomial.hom_eval₂]
  change truncatedJetCoeff 2 1 (by omega)
    (truncatedJetCoeff (n + 1) j (by omega) (truncatedJetShift n (truncatedJetMk R (n + 2) p))) =
    (j + 1) • truncatedJetCoeff (n + 2) (j + 1) (by omega) (truncatedJetMk R (n + 2) p)
  rw [hshift_eq p, truncatedJetCoeff_mk, truncatedJetCoeff_mk]
  clear hshift_eq
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, Polynomial.coeff_add, map_add] at hp hq ⊢
    rw [hp, hq, smul_add]
  | monomial k a =>
    rw [Polynomial.eval₂_monomial, RingHom.comp_apply, Polynomial.coeff_monomial]
    have hpow : ((Polynomial.X : Polynomial (TruncatedJetRing R 2)) + Polynomial.C ε) ^ k =
        Polynomial.X ^ k + Polynomial.C ((k : ℕ) • ε) * Polynomial.X ^ (k - 1) := by
      cases k with
      | zero => simp
      | succ k =>
        have hadd :=
          add_pow (Polynomial.X : Polynomial (TruncatedJetRing R 2)) (Polynomial.C ε) (k + 1)
        rw [hadd, Finset.sum_range_succ, Finset.sum_range_succ]
        have hrest : ∑ i ∈ Finset.range k, (Polynomial.X : Polynomial (TruncatedJetRing R 2)) ^ i *
            Polynomial.C ε ^ (k + 1 - i) * ↑((k + 1).choose i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [Finset.mem_range] at hi
            obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k + 1 - i by omega)
            rw [hr, pow_add, ← map_pow, hε2, map_zero, zero_mul, mul_zero, zero_mul]
        rw [hrest, zero_add, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
          mul_one, show k + 1 - k = 1 by omega, pow_one, Nat.choose_succ_self_right,
          Nat.add_sub_cancel, nsmul_eq_mul, map_mul, map_natCast, add_comm]
        ring
    rw [hpow, mul_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k = j + 1
    · subst hk
      rw [ite_eq_right (by omega : ¬ j = j + 1), ite_eq_left (by omega : j = j + 1 - 1),
        mul_zero, zero_add, mul_one, Finsupp.single_eq_same]
      have h1 : toJ2 a * (j + 1) • ε =
          truncatedJetMk R 2 (Polynomial.C a * ((j + 1 : ℕ) • Polynomial.X)) := by
        simp only [toJ2, ε, RingHom.comp_apply, map_mul, map_nsmul]
      rw [h1, truncatedJetCoeff_mk, nsmul_eq_mul, ← Polynomial.C_eq_natCast, ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul_X, ite_eq_left rfl, nsmul_eq_mul, mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hk), smul_zero]
      by_cases h1 : j = k
      · subst h1
        have h2 : ¬ j = j - 1 ∨ j = 0 := by omega
        rcases h2 with h2 | rfl
        · rw [ite_eq_left rfl, ite_eq_right h2, mul_one, mul_zero, add_zero]
          change truncatedJetCoeff 2 1 (by omega) (truncatedJetMk R 2 (Polynomial.C a)) = 0
          rw [truncatedJetCoeff_mk, Polynomial.coeff_C]; simp
        · simp [toJ2, truncatedJetCoeff_mk]
      · have h2 : ¬ j = k - 1 := by omega
        rw [ite_eq_right h1, ite_eq_right h2, mul_zero, mul_zero, add_zero, map_zero]

/-- Formal étale jet lifting `A →ₐ[Ω] A[ε]/(ε^m)` over `Ω[X] → A`. -/
theorem exists_etale_truncatedJet {Ω A : Type u} [Field Ω] [CommRing A] [Algebra Ω A]
    [Algebra (Polynomial Ω) A] [IsScalarTower Ω (Polynomial Ω) A] [Algebra.Etale (Polynomial Ω) A]
    (m : ℕ) (hm : 0 < m) :
    ∃ jet : A →ₐ[Ω] TruncatedJetRing A m,
      jet (algebraMap (Polynomial Ω) A Polynomial.X) =
        truncatedJetMk A m
          (Polynomial.C (algebraMap (Polynomial Ω) A Polynomial.X) + Polynomial.X) ∧
      ∀ a : A, truncatedJetProj0 m hm (jet a) = a := by
  let t : A := algebraMap (Polynomial Ω) A Polynomial.X
  let base : Polynomial Ω →ₐ[Ω] TruncatedJetRing A m :=
    Polynomial.aeval (truncatedJetMk A m (Polynomial.C t + Polynomial.X))
  let _ : Algebra (Polynomial Ω) (TruncatedJetRing A m) := base.toRingHom.toAlgebra
  let π0 : TruncatedJetRing A m →ₐ[Polynomial Ω] A :=
    { truncatedJetProj0 m hm with
      commutes' := fun p ↦ by
        change truncatedJetProj0 m hm (base p) = algebraMap (Polynomial Ω) A p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp only [map_add, hp, hq]
        | monomial k c =>
          simp only [base, Polynomial.aeval_monomial, map_mul, map_pow]
          rw [show truncatedJetProj0 m hm
              (truncatedJetMk A m (Polynomial.C t + Polynomial.X)) = t by
            rw [truncatedJetProj0_mk, Polynomial.eval_add, Polynomial.eval_C,
              Polynomial.eval_X, add_zero]]
          have hc : truncatedJetProj0 m hm (algebraMap Ω (TruncatedJetRing A m) c) =
              algebraMap Ω A c :=
            (truncatedJetProj0 m hm).commutes (algebraMap Ω A c)
          rw [hc, IsScalarTower.algebraMap_apply Ω (Polynomial Ω) A c, ← map_pow, ← map_mul,
            Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial] }
  let j := Algebra.FormallySmooth.liftOfSurjective (R := Polynomial Ω) (AlgHom.id (Polynomial Ω) A)
    π0 (truncatedJetProj0_surjective m hm) (isNilpotent_ker_truncatedJetProj0 m hm)
  refine ⟨{ j.toRingHom with
    commutes' := fun c ↦ by
      change j (algebraMap Ω A c) = algebraMap Ω (TruncatedJetRing A m) c
      rw [IsScalarTower.algebraMap_apply Ω (Polynomial Ω) A c, j.commutes]
      exact base.commutes c },
    (j.commutes Polynomial.X).trans (Polynomial.aeval_X _), fun a ↦ ?_⟩
  exact AlgHom.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective (R := Polynomial Ω)
    (AlgHom.id (Polynomial Ω) A) π0 (truncatedJetProj0_surjective m hm)
    (isNilpotent_ker_truncatedJetProj0 m hm)) a

/-- Uniqueness of étale lifts modulo a nilpotent kernel determined on `X`. -/
theorem etale_truncatedJet_unique {Ω A B : Type u} [Field Ω] [CommRing A] [Algebra Ω A]
    [Algebra (Polynomial Ω) A] [IsScalarTower Ω (Polynomial Ω) A] [Algebra.Etale (Polynomial Ω) A]
    [CommRing B] [Algebra Ω B] {C : Type u} [CommRing C] (π : B →+* C)
    (hπ : IsNilpotent (RingHom.ker π)) {f₁ f₂ : A →ₐ[Ω] B}
    (ht : f₁ (algebraMap (Polynomial Ω) A Polynomial.X) =
      f₂ (algebraMap (Polynomial Ω) A Polynomial.X))
    (hmod : ∀ a, π (f₁ a) = π (f₂ a)) : f₁ = f₂ := by
  let _ : Algebra (Polynomial Ω) B :=
    (f₁.comp (IsScalarTower.toAlgHom Ω (Polynomial Ω) A)).toRingHom.toAlgebra
  have h12 : f₁.comp (IsScalarTower.toAlgHom Ω (Polynomial Ω) A) =
      f₂.comp (IsScalarTower.toAlgHom Ω (Polynomial Ω) A) := Polynomial.algHom_ext ht
  let g₁ : A →ₐ[Polynomial Ω] B := { f₁ with commutes' := fun _ ↦ rfl }
  let g₂ : A →ₐ[Polynomial Ω] B := { f₂ with commutes' := fun p ↦ (AlgHom.congr_fun h12 p).symm }
  exact AlgHom.ext fun a ↦
    AlgHom.congr_fun (Algebra.FormallyUnramified.ext' (R := Polynomial Ω) π hπ g₁ g₂ hmod) a

/-- Recursive `k`-fold tensor product object `A^{⊗k}` in `CommAlgCat Ω`. -/
@[expose] def iteratedTensorObj (Ω A : Type u) [CommRing Ω] [CommRing A] [Algebra Ω A] :
    ℕ → CommAlgCat.{u} Ω
  | 0 => CommAlgCat.of Ω Ω
  | k + 1 => CommAlgCat.of Ω ((iteratedTensorObj Ω A k : Type u) ⊗[Ω] A)

/-- Carrier of the `k`-fold tensor product `A^{⊗k}` over `Ω`. -/
abbrev IteratedTensor (Ω A : Type u) [CommRing Ω] [CommRing A] [Algebra Ω A] (k : ℕ) :
    Type u := (iteratedTensorObj Ω A k : Type u)

/-- Canonical `i`-th factor embedding `A →ₐ[Ω] A^{⊗k}`. -/
@[expose] def iteratedTensorIn {Ω A : Type u} [CommRing Ω] [CommRing A] [Algebra Ω A] :
    ∀ {k : ℕ}, Fin k → A →ₐ[Ω] IteratedTensor Ω A k
  | 0, i => i.elim0
  | k + 1, i =>
    Fin.lastCases (Algebra.TensorProduct.includeRight (R := Ω) (A := IteratedTensor Ω A k) (B := A))
      (fun j ↦
        (Algebra.TensorProduct.includeLeft (R := Ω) (A := IteratedTensor Ω A k) (B := A)).comp
        (iteratedTensorIn j)) i

/-- Universal `Ω`-algebra homomorphism `A^{⊗k} →ₐ[Ω] B` from `k` maps `A →ₐ[Ω] B`. -/
@[expose] def iteratedTensorLift {Ω A B : Type u} [CommRing Ω] [CommRing A] [Algebra Ω A]
    [CommRing B] [Algebra Ω B] :
    ∀ {k : ℕ}, (Fin k → A →ₐ[Ω] B) → IteratedTensor Ω A k →ₐ[Ω] B
  | 0, _ => Algebra.ofId Ω B
  | k + 1, f =>
    Algebra.TensorProduct.lift (iteratedTensorLift (fun j : Fin k ↦ f j.castSucc)) (f (Fin.last k))
      (fun _ _ ↦ Commute.all _ _)

/-- Precomposing `iteratedTensorLift` with the `i`-th factor gives the `i`-th map. -/
theorem iteratedTensorLift_in {Ω A B : Type u} [CommRing Ω] [CommRing A] [Algebra Ω A]
    [CommRing B] [Algebra Ω B] :
    ∀ {k : ℕ} (f : Fin k → A →ₐ[Ω] B) (i : Fin k) (a : A),
      iteratedTensorLift f (iteratedTensorIn i a) = f i a
  | 0, _, i, _ => i.elim0
  | k + 1, f, i, a => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h1 : iteratedTensorIn (Ω := Ω) (A := A) (Fin.last k) a =
          (1 : IteratedTensor Ω A k) ⊗ₜ[Ω] a := by
        change (Fin.lastCases (motive := fun _ ↦ A →ₐ[Ω] IteratedTensor Ω A k ⊗[Ω] A)
          Algebra.TensorProduct.includeRight
          (fun j ↦ Algebra.TensorProduct.includeLeft.comp (iteratedTensorIn j)) (Fin.last k)) a = _
        rw [Fin.lastCases_last]; rfl
      rw [h1]
      exact (Algebra.TensorProduct.lift_tmul (iteratedTensorLift fun j : Fin k ↦ f j.castSucc)
        (f (Fin.last k)) (fun _ _ ↦ Commute.all _ _) (1 : IteratedTensor Ω A k) a).trans
        (by rw [map_one, one_mul])
    · have h1 : iteratedTensorIn (Ω := Ω) (A := A) j.castSucc a =
          iteratedTensorIn j a ⊗ₜ[Ω] (1 : A) := by
        change (Fin.lastCases (motive := fun _ ↦ A →ₐ[Ω] IteratedTensor Ω A k ⊗[Ω] A)
          Algebra.TensorProduct.includeRight
          (fun j ↦ Algebra.TensorProduct.includeLeft.comp (iteratedTensorIn j)) j.castSucc) a = _
        rw [Fin.lastCases_castSucc]; rfl
      rw [h1]
      exact (Algebra.TensorProduct.lift_tmul (iteratedTensorLift fun j : Fin k ↦ f j.castSucc)
        (f (Fin.last k)) (fun _ _ ↦ Commute.all _ _) (iteratedTensorIn j a) (1 : A)).trans
        (by rw [map_one, mul_one, iteratedTensorLift_in])

private lemma etale_tensorMap_left {Ω R S T : Type u} [Field Ω] [CommRing R] [CommRing S]
    [CommRing T] [Algebra Ω R] [Algebra Ω S] [Algebra Ω T] [Algebra R S] [IsScalarTower Ω R S]
    [Algebra.Etale R S] :
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom Ω R S) (AlgHom.id Ω T)).toRingHom.Etale := by
  let m : R ⊗[Ω] T →ₐ[Ω] S ⊗[Ω] T :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom Ω R S) (AlgHom.id Ω T)
  have _ : SMulCommClass Ω R R := ⟨fun a b c ↦ by simp [Algebra.smul_def, mul_left_comm]⟩
  have _ : SMulCommClass Ω R S := ⟨fun a b c ↦ by simp [Algebra.smul_def, mul_left_comm]⟩
  let mR : R ⊗[Ω] T →ₐ[R] S ⊗[Ω] T :=
    { m with commutes' := fun x ↦ by simp [m, Algebra.TensorProduct.algebraMap_apply] }
  let iL : S →ₐ[R] S ⊗[Ω] T :=
    { Algebra.TensorProduct.includeLeft (R := Ω) (S := R) (A := S) (B := T) with
      commutes' := fun x ↦ by simp [Algebra.TensorProduct.algebraMap_apply] }
  let fwd : (R ⊗[Ω] T) ⊗[R] S →ₐ[R] S ⊗[Ω] T :=
    Algebra.TensorProduct.lift mR iL (fun _ _ ↦ Commute.all _ _)
  let bwd : S ⊗[Ω] T →ₐ[Ω] (R ⊗[Ω] T) ⊗[R] S :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeRight (R := R) (A := R ⊗[Ω] T) (B := S)).restrictScalars Ω)
      (((Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R ⊗[Ω] T) (B := S)
        ).restrictScalars Ω).comp
        (Algebra.TensorProduct.includeRight (R := Ω) (A := R) (B := T)))
      (fun _ _ ↦ Commute.all _ _)
  have hfb : ∀ z, fwd (bwd z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul s t => simp [fwd, bwd, mR, iL, m]
    | add x y hx hy => simp [map_add, hx, hy]
  have hbf : ∀ z, bwd (fwd z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x s =>
      induction x using TensorProduct.inductionOn with
      | tmul r t =>
        have h1 : bwd (fwd ((r ⊗ₜ[Ω] t) ⊗ₜ[R] s)) =
            ((1 : R ⊗[Ω] T) ⊗ₜ[R] (algebraMap R S r * s)) * ((1 ⊗ₜ[Ω] t) ⊗ₜ[R] (1 : S)) := by
          simp [fwd, bwd, mR, iL, m, mul_comm]
        rw [h1, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def,
          Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply]
      | add x₁ x₂ hx₁ hx₂ => rw [TensorProduct.add_tmul, map_add, map_add, hx₁, hx₂]
    | add x y hx hy => simp [map_add, hx, hy]
  have _ : Algebra.Etale (R ⊗[Ω] T) ((R ⊗[Ω] T) ⊗[R] S) := inferInstance
  let _ : Algebra (R ⊗[Ω] T) (S ⊗[Ω] T) := m.toRingHom.toAlgebra
  let eL : (R ⊗[Ω] T) ⊗[R] S ≃ₐ[R ⊗[Ω] T] S ⊗[Ω] T :=
    { toFun := fwd
      invFun := bwd
      left_inv := hbf
      right_inv := hfb
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add
      commutes' := fun x ↦ by
        change fwd (x ⊗ₜ[R] (1 : S)) = m x
        simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl }
  have _ : Algebra.Etale (R ⊗[Ω] T) (S ⊗[Ω] T) := Algebra.Etale.of_equiv eL
  exact RingHom.etale_algebraMap.mpr inferInstance

private lemma etale_tensorMap_right {Ω R S T : Type u} [Field Ω] [CommRing R] [CommRing S]
    [CommRing T] [Algebra Ω R] [Algebra Ω S] [Algebra Ω T] [Algebra R S] [IsScalarTower Ω R S]
    [Algebra.Etale R S] :
    (Algebra.TensorProduct.map (AlgHom.id Ω T) (IsScalarTower.toAlgHom Ω R S)).toRingHom.Etale := by
  let c1 := Algebra.TensorProduct.comm Ω T R
  let c2 := Algebra.TensorProduct.comm Ω S T
  have h1 : c1.toAlgHom.toRingHom.Etale :=
    RingHom.Etale.of_bijective (f := c1.toRingEquiv.toRingHom) c1.bijective
  have h2 : c2.toAlgHom.toRingHom.Etale :=
    RingHom.Etale.of_bijective (f := c2.toRingEquiv.toRingHom) c2.bijective
  have hm := etale_tensorMap_left (Ω := Ω) (R := R) (S := S) (T := T)
  have heqAlg : Algebra.TensorProduct.map (AlgHom.id Ω T) (IsScalarTower.toAlgHom Ω R S) =
      c2.toAlgHom.comp ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom Ω R S)
        (AlgHom.id Ω T)).comp c1.toAlgHom) := by
    apply Algebra.TensorProduct.ext <;> ext x <;> simp [c1, c2]
  rw [congrArg AlgHom.toRingHom heqAlg]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.stableUnderComposition _ _ h1 hm) h2

/-- If `A` is étale over `Ω[X]`, then `A^{⊗k}` is étale over `Ω[X₀,…,X_{k-1}]`. -/
theorem iteratedTensor_etale_mvPolynomial {Ω A : Type u} [Field Ω] [CommRing A] [Algebra Ω A]
    [Algebra (Polynomial Ω) A] [IsScalarTower Ω (Polynomial Ω) A] [Algebra.Etale (Polynomial Ω) A] :
    ∀ (k : ℕ), (MvPolynomial.aeval (R := Ω) fun i : Fin k ↦
      iteratedTensorIn (Ω := Ω) (A := A) i
        (algebraMap (Polynomial Ω) A Polynomial.X)).toRingHom.Etale
  | 0 => by
    have heq : (MvPolynomial.aeval (R := Ω) (fun i : Fin 0 ↦
        iteratedTensorIn (Ω := Ω) (A := A) i (algebraMap (Polynomial Ω) A Polynomial.X))) =
        (MvPolynomial.isEmptyAlgEquiv Ω (Fin 0)).toAlgHom := by
      apply MvPolynomial.algHom_ext; intro i; exact i.elim0
    rw [heq]; exact RingHom.Etale.of_bijective (MvPolynomial.isEmptyAlgEquiv Ω (Fin 0)).bijective
  | k + 1 => by
    have hIH := iteratedTensor_etale_mvPolynomial (Ω := Ω) (A := A) k
    let tA : A := algebraMap (Polynomial Ω) A Polynomial.X
    let S := IteratedTensor Ω A k
    let _ : Algebra (MvPolynomial (Fin k) Ω) S :=
      (MvPolynomial.aeval (R := Ω) fun i : Fin k ↦ iteratedTensorIn i tA).toRingHom.toAlgebra
    have _ : IsScalarTower Ω (MvPolynomial (Fin k) Ω) S :=
      IsScalarTower.of_algebraMap_eq fun c ↦ by simp [RingHom.algebraMap_toAlgebra, S]
    have _ : Algebra.Etale (MvPolynomial (Fin k) Ω) S := RingHom.etale_algebraMap.mp hIH
    let eFin : Fin (k + 1) ≃ Option (Fin k) :=
      { toFun := Fin.lastCases none some
        invFun := Option.elim' (Fin.last k) Fin.castSucc
        left_inv := fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
        right_inv := fun o ↦ by cases o <;> simp }
    let e1 := MvPolynomial.renameEquiv Ω eFin
    let e2 := MvPolynomial.optionEquivLeft Ω (Fin k)
    let f3 : Polynomial (MvPolynomial (Fin k) Ω) →ₐ[Ω] MvPolynomial (Fin k) Ω ⊗[Ω] Polynomial Ω :=
      (Polynomial.aeval (R := MvPolynomial (Fin k) Ω)
        ((1 : MvPolynomial (Fin k) Ω) ⊗ₜ[Ω] (Polynomial.X : Polynomial Ω))).restrictScalars Ω
    let g3 : MvPolynomial (Fin k) Ω ⊗[Ω] Polynomial Ω →ₐ[Ω] Polynomial (MvPolynomial (Fin k) Ω) :=
      Algebra.TensorProduct.lift (Polynomial.CAlgHom (R := Ω) (A := MvPolynomial (Fin k) Ω))
        (Polynomial.mapAlgHom (Algebra.ofId Ω (MvPolynomial (Fin k) Ω)))
        (fun _ _ ↦ Commute.all _ _)
    let e3 : Polynomial (MvPolynomial (Fin k) Ω) ≃ₐ[Ω] MvPolynomial (Fin k) Ω ⊗[Ω] Polynomial Ω :=
      AlgEquiv.ofAlgHom f3 g3
        (by
          apply Algebra.TensorProduct.ext
          · apply MvPolynomial.algHom_ext; intro x
            change f3 (g3 (MvPolynomial.X x ⊗ₜ[Ω] (1 : Polynomial Ω))) = _
            simp [f3, g3]
          · apply Polynomial.algHom_ext
            change f3 (g3 ((1 : MvPolynomial (Fin k) Ω) ⊗ₜ[Ω] Polynomial.X)) = _
            simp [f3, g3, Polynomial.coe_mapAlgHom])
        (by
          apply Polynomial.algHom_ext'
          · apply MvPolynomial.algHom_ext; intro x
            change g3 (f3 (Polynomial.C (MvPolynomial.X x))) = _
            rw [show f3 (Polynomial.C (MvPolynomial.X x)) =
              MvPolynomial.X x ⊗ₜ[Ω] (1 : Polynomial Ω) from Polynomial.aeval_C _ _]
            simp [g3]
          · change g3 (f3 Polynomial.X) = _
            rw [show f3 Polynomial.X = (1 : MvPolynomial (Fin k) Ω) ⊗ₜ[Ω] Polynomial.X from
              Polynomial.aeval_X _]
            simp [g3, Polynomial.coe_mapAlgHom])
    let eM : MvPolynomial (Fin (k + 1)) Ω ≃ₐ[Ω] MvPolynomial (Fin k) Ω ⊗[Ω] Polynomial Ω :=
      (e1.trans e2).trans e3
    let m1 : MvPolynomial (Fin k) Ω ⊗[Ω] Polynomial Ω →ₐ[Ω] S ⊗[Ω] Polynomial Ω :=
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom Ω _ S) (AlgHom.id Ω (Polynomial Ω))
    let m2 : S ⊗[Ω] Polynomial Ω →ₐ[Ω] S ⊗[Ω] A :=
      Algebra.TensorProduct.map (AlgHom.id Ω S) (IsScalarTower.toAlgHom Ω (Polynomial Ω) A)
    have hcomp : MvPolynomial.aeval (R := Ω) (fun i : Fin (k + 1) ↦
        iteratedTensorIn (Ω := Ω) (A := A) i tA) = m2.comp (m1.comp eM.toAlgHom) := by
      apply MvPolynomial.algHom_ext; intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [MvPolynomial.aeval_X]
        have hL : iteratedTensorIn (Ω := Ω) (A := A) (Fin.last k) tA = (1 : S) ⊗ₜ[Ω] tA := by
          change (Fin.lastCases (motive := fun _ ↦ A →ₐ[Ω] S ⊗[Ω] A)
            Algebra.TensorProduct.includeRight
            (fun j ↦ Algebra.TensorProduct.includeLeft.comp
              (iteratedTensorIn j)) (Fin.last k)) tA = _
          rw [Fin.lastCases_last]; rfl
        have h1 : e1 (MvPolynomial.X (Fin.last k)) = MvPolynomial.X none := by simp [e1, eFin]
        have h2 : e2 (MvPolynomial.X none) = Polynomial.X := by simp [e2]
        have h3 : e3 Polynomial.X = (1 : MvPolynomial (Fin k) Ω) ⊗ₜ[Ω] Polynomial.X := by
          change Polynomial.aeval ((1 : MvPolynomial (Fin k) Ω) ⊗ₜ[Ω] Polynomial.X) Polynomial.X = _
          exact Polynomial.aeval_X _
        rw [hL]; change _ = m2 (m1 (e3 (e2 (e1 (MvPolynomial.X (Fin.last k))))))
        rw [h1, h2, h3]; simp [m1, m2, tA]
      · rw [MvPolynomial.aeval_X]
        have hL : iteratedTensorIn (Ω := Ω) (A := A) j.castSucc tA =
            iteratedTensorIn j tA ⊗ₜ[Ω] (1 : A) := by
          change (Fin.lastCases (motive := fun _ ↦ A →ₐ[Ω] S ⊗[Ω] A)
            Algebra.TensorProduct.includeRight
            (fun j ↦ Algebra.TensorProduct.includeLeft.comp (iteratedTensorIn j)) j.castSucc) tA = _
          rw [Fin.lastCases_castSucc]; rfl
        have h1 : e1 (MvPolynomial.X j.castSucc) = MvPolynomial.X (some j) := by simp [e1, eFin]
        have h2 : e2 (MvPolynomial.X (some j)) = Polynomial.C (MvPolynomial.X j) := by simp [e2]
        have h3 : e3 (Polynomial.C (MvPolynomial.X j)) =
            MvPolynomial.X j ⊗ₜ[Ω] (1 : Polynomial Ω) := by
          change Polynomial.aeval ((1 : MvPolynomial (Fin k) Ω) ⊗ₜ[Ω] Polynomial.X)
            (Polynomial.C (MvPolynomial.X j)) = _
          rw [Polynomial.aeval_C]; rfl
        rw [hL]; change _ = m2 (m1 (e3 (e2 (e1 (MvPolynomial.X j.castSucc)))))
        rw [h1, h2, h3]; simp [m1, m2, tA, RingHom.algebraMap_toAlgebra]
    rw [hcomp]
    have heM : eM.toAlgHom.toRingHom.Etale :=
      RingHom.Etale.of_bijective (f := eM.toRingEquiv.toRingHom) eM.bijective
    exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.stableUnderComposition _ _ heM
        (etale_tensorMap_left (Ω := Ω) (R := MvPolynomial (Fin k) Ω) (S := S) (T := Polynomial Ω)))
      (etale_tensorMap_right (Ω := Ω) (R := Polynomial Ω) (S := A) (T := S))

end JetAndTensor

/-! ### Section 2: Rational Evaluation and Standard Étale Dedekind Models -/
section FunctionFieldModel

/-- Evaluation `𝒪_P →ₐ[Ω] Ω` at a place `P` over an algebraically closed field `Ω`. -/
@[expose] def ratPlaceEvalHom {Ω F : Type u} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]
    (hF : IsFunctionField Ω F) (P : Place Ω F) : P.integers →ₐ[Ω] Ω :=
  (P.residueFieldEquivOfDegreeEqOne
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom Ω P.integers P.ResidueField)

/-- Value of a rational function at a place `P` (zero if not integral at `P`). -/
@[expose] def ratPlaceVal {Ω F : Type u} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]
    (hF : IsFunctionField Ω F) (P : Place Ω F) (z : F) : Ω :=
  let _ := Classical.dec (z ∈ P.integers)
  if hz : z ∈ P.integers then ratPlaceEvalHom hF P ⟨z, hz⟩ else 0

/-- On `x ∈ 𝒪_P`, `ratPlaceVal` agrees with `ratPlaceEvalHom`. -/
theorem ratPlaceVal_of_mem {Ω F : Type u} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]
    (hF : IsFunctionField Ω F) (P : Place Ω F) {z : F} (hz : z ∈ P.integers) :
    ratPlaceVal hF P z = ratPlaceEvalHom hF P ⟨z, hz⟩ := dite_eq_left hz

/-- `ratPlaceEvalHom hF P x = 0` iff `v_P(x) < 1`. -/
theorem ratPlaceEvalHom_eq_zero_iff {Ω F : Type u} [Field Ω] [IsAlgClosed Ω] [Field F]
    [Algebra Ω F] (hF : IsFunctionField Ω F) (P : Place Ω F) (x : P.integers) :
    ratPlaceEvalHom hF P x = 0 ↔ P.valuation (x : F) < 1 := by
  have h : ratPlaceEvalHom hF P x = 0 ↔ IsLocalRing.residue P.integers x = 0 :=
    map_eq_zero_iff _ (P.residueFieldEquivOfDegreeEqOne
      (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)).symm.injective
  exact h.trans P.residue_eq_zero_iff_valuation_lt_one

/-- `ratPlaceEvalHom hF P x = c` iff `v_P(x - c) < 1`. -/
theorem ratPlaceEvalHom_eq_iff {Ω F : Type u} [Field Ω] [IsAlgClosed Ω] [Field F]
    [Algebra Ω F] (hF : IsFunctionField Ω F) (P : Place Ω F) (x : P.integers) (c : Ω) :
    ratPlaceEvalHom hF P x = c ↔ P.valuation ((x : F) - algebraMap Ω F c) < 1 := by
  have hc : ratPlaceEvalHom hF P (algebraMap Ω P.integers c) = c :=
    (ratPlaceEvalHom hF P).commutes c
  rw [← sub_eq_zero, ← hc, ← map_sub, ratPlaceEvalHom_eq_zero_iff, hc]; rfl

/-- At every place finite on a Dedekind algebra étale over `Ω[X]`, `t - t(P)` is a uniformizer. -/
theorem ord_sub_eq_one_of_etale {Ω F A : Type u} [Field Ω] [IsAlgClosed Ω] [Field F]
    [Algebra Ω F] [CommRing A] [IsDedekindDomain A] [Algebra Ω A] [Algebra A F]
    [IsScalarTower Ω A F] [IsFractionRing A F] [Algebra (Polynomial Ω) A]
    [IsScalarTower Ω (Polynomial Ω) A] [Algebra.Etale (Polynomial Ω) A]
    (hF : IsFunctionField Ω F) (P : Place Ω F) (hPA : ∀ a : A, algebraMap A F a ∈ P.integers) :
    let t : F := algebraMap A F (algebraMap (Polynomial Ω) A Polynomial.X)
    P.ord (t - algebraMap Ω F (ratPlaceVal hF P t)) = 1 := by
  intro t
  let tA : A := algebraMap (Polynomial Ω) A Polynomial.X
  have htP : t ∈ P.integers := hPA tA
  let a : Ω := ratPlaceVal hF P t
  have hnot2 : t - algebraMap Ω F a ∉ P.filtration 2 := by
    intro hsub2
    obtain ⟨π, hπv⟩ := P.valuation_surjective (WithZero.exp (-1 : ℤ))
    have hπ_mem : π ∈ P.integers :=
      P.mem_integers_iff.mpr (by rw [hπv]; exact WithZero.exp_le_one_iff.mpr (by omega))
    obtain ⟨c, hc⟩ := IsDedekindDomain.HeightOneSpectrum.exists_valuation_sub_lt_of_integer
      (P.center hPA) (by rw [P.valuation_center hPA]; exact P.mem_integers_iff.mp hπ_mem)
      (Units.mk0 (WithZero.exp (-1 : ℤ)) WithZero.coe_ne_zero)
    have hc_val : P.valuation (algebraMap A F c - π) < WithZero.exp (-1 : ℤ) := by
      rw [P.valuation_center hPA] at hc; exact hc
    have hcv : P.valuation (algebraMap A F c) = WithZero.exp (-1 : ℤ) := by
      have hle : P.valuation (algebraMap A F c) ≤ WithZero.exp (-1 : ℤ) := by
        have hsum : algebraMap A F c = (algebraMap A F c - π) + π := by ring
        rw [hsum]; exact le_trans (P.valuation.map_add _ _) (max_le hc_val.le hπv.le)
      have hge : WithZero.exp (-1 : ℤ) ≤ P.valuation (algebraMap A F c) := by
        by_contra hlt
        have hlt' : P.valuation (algebraMap A F c) < WithZero.exp (-1 : ℤ) := not_le.mp hlt
        have hsum : π = algebraMap A F c - (algebraMap A F c - π) := by ring
        have hbad : P.valuation π < WithZero.exp (-1 : ℤ) := by
          rw [hsum]; exact lt_of_le_of_lt (P.valuation.map_sub _ _) (max_lt hlt' hc_val)
        exact hbad.ne hπv
      exact le_antisymm hle hge
    have hcne : algebraMap A F c ≠ 0 := fun h ↦ by
      rw [h, map_zero] at hcv; exact WithZero.coe_ne_zero hcv.symm
    have hc_ord : P.ord (algebraMap A F c) = 1 := (P.ord_eq_iff_valuation_eq_exp_neg hcne).mpr hcv
    let m := IsLocalRing.maximalIdeal P.integers
    let I2 : Ideal P.integers :=
      { carrier := {x : P.integers | (x : F) ∈ P.filtration 2}
        add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
        zero_mem' := Submodule.zero_mem _
        smul_mem' := fun r x hx ↦ by
          have := P.mul_mem_filtration (P.mem_filtration_zero_iff.mpr r.2) hx
          simpa using this }
    let Q := P.integers ⧸ I2
    let mkQ : P.integers →ₐ[Ω] Q := Ideal.Quotient.mkₐ Ω I2
    let toInt : A →ₐ[Ω] P.integers :=
      { (algebraMap A F).codRestrict P.integers hPA with
        commutes' := fun r ↦ Subtype.ext (IsScalarTower.algebraMap_apply Ω A F r).symm }
    let evA : A →ₐ[Ω] Ω := (ratPlaceEvalHom hF P).comp toInt
    let f1 : A →ₐ[Ω] Q := mkQ.comp toInt
    let f2 : A →ₐ[Ω] Q := (Algebra.ofId Ω Q).comp evA
    let _ : Algebra (Polynomial Ω) Q :=
      (f2.comp (IsScalarTower.toAlgHom Ω (Polynomial Ω) A)).toRingHom.toAlgebra
    have hf1_eq : f1.comp (IsScalarTower.toAlgHom Ω (Polynomial Ω) A) =
        f2.comp (IsScalarTower.toAlgHom Ω (Polynomial Ω) A) := by
      apply Polynomial.algHom_ext
      change mkQ (toInt tA) = Algebra.ofId Ω Q (evA tA)
      have hevt : evA tA = a := (ratPlaceVal_of_mem hF P htP).symm
      rw [hevt, show Algebra.ofId Ω Q a = mkQ (algebraMap Ω P.integers a) from
          (mkQ.commutes a).symm,
        ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hsub2
    let f1P : A →ₐ[Polynomial Ω] Q :=
      { f1 with
        commutes' := fun p ↦ by
          have h := AlgHom.congr_fun hf1_eq p
          simpa [RingHom.algebraMap_toAlgebra] using h }
    let f2P : A →ₐ[Polynomial Ω] Q :=
      { f2 with commutes' := fun p ↦ by simp [RingHom.algebraMap_toAlgebra] }
    let J : Ideal Q := m.map mkQ.toRingHom
    have hmem_m (x : P.integers) (hx : x ∈ m) : (x : F) ∈ P.filtration 1 := by
      have hlt := P.residue_eq_zero_iff_valuation_lt_one.mp
        (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
      by_cases h0 : (x : F) = 0
      · rw [h0]; exact Submodule.zero_mem _
      · exact (P.mem_filtration_iff_le_ord h0).mpr ((P.valuation_lt_one_iff_ord_pos h0).mp hlt)
    have hJ2 : J ^ 2 = ⊥ := by
      rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, sq]
      refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
      rw [RingHom.mem_ker]; refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
      change ((x * y : P.integers) : F) ∈ P.filtration 2
      have := P.mul_mem_filtration (hmem_m x hx) (hmem_m y hy)
      simpa using this
    have hmod : (Ideal.Quotient.mkₐ (Polynomial Ω) J).comp f1P =
        (Ideal.Quotient.mkₐ (Polynomial Ω) J).comp f2P := by
      apply AlgHom.ext; intro x
      change Ideal.Quotient.mk J (f1 x) = Ideal.Quotient.mk J (f2 x)
      rw [Ideal.Quotient.eq]; refine Ideal.mem_map_of_mem mkQ.toRingHom ?_
      exact Ideal.Quotient.eq_zero_iff_mem.mp (P.residue_eq_zero_iff_valuation_lt_one.mpr
        ((ratPlaceEvalHom_eq_iff hF P (toInt x) (evA x)).mp rfl))
    have heq : f1P = f2P := Algebra.FormallyUnramified.comp_injective J hJ2 hmod
    have hc_ev : evA c = 0 := (ratPlaceEvalHom_eq_zero_iff hF P (toInt c)).mpr <|
      (P.valuation_lt_one_iff_ord_pos hcne).mpr (by omega)
    have hc_I2 : (algebraMap A F c) ∈ P.filtration 2 := by
      have h := AlgHom.congr_fun heq c
      change mkQ (toInt c) = Algebra.ofId Ω Q (evA c) at h
      rw [hc_ev, map_zero] at h; exact Ideal.Quotient.eq_zero_iff_mem.mp h
    have h2le : 2 ≤ P.ord (algebraMap A F c) := (P.mem_filtration_iff_le_ord hcne).mp hc_I2
    omega
  have hsub_ne : t - algebraMap Ω F a ≠ 0 := fun h0 ↦ hnot2 (h0 ▸ Submodule.zero_mem _)
  have hsub_val : P.valuation (t - algebraMap Ω F a) < 1 := by
    rw [← ratPlaceEvalHom_eq_iff hF P ⟨t, htP⟩ a]; exact (ratPlaceVal_of_mem hF P htP).symm
  have hge1 : 1 ≤ P.ord (t - algebraMap Ω F a) :=
    (P.valuation_lt_one_iff_ord_pos hsub_ne).mp hsub_val
  have hlt2 : ¬ 2 ≤ P.ord (t - algebraMap Ω F a) :=
    fun h ↦ hnot2 ((P.mem_filtration_iff_le_ord hsub_ne).mpr h)
  change P.ord (t - algebraMap Ω F a) = 1
  omega

/-- Evaluation of a polynomial at a place has valuation `1` when nonzero on the residue value. -/
theorem valuation_aeval_eq_one_of_eval_ne_zero {Ω F : Type u} [Field Ω] [IsAlgClosed Ω]
    [Field F] [Algebra Ω F] (hF : IsFunctionField Ω F) (P : Place Ω F) {t : F}
    (htP : t ∈ P.integers)
    {g : Polynomial Ω} (hgP : Polynomial.aeval t g ∈ P.integers)
    (hevg : ∀ c : Ω, P.valuation (t - algebraMap Ω F c) < 1 → g.eval c ≠ 0) :
    P.valuation (Polynomial.aeval t g) = 1 := by
  refine le_antisymm (P.mem_integers_iff.mp hgP) (not_lt.mp fun hlt ↦ ?_)
  have hev0 : ratPlaceEvalHom hF P ⟨Polynomial.aeval t g, hgP⟩ = 0 :=
    (ratPlaceEvalHom_eq_zero_iff hF P _).mpr hlt
  have hsub : (⟨Polynomial.aeval t g, hgP⟩ : P.integers) = Polynomial.aeval ⟨t, htP⟩ g :=
    Subtype.ext (by
      exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom Ω P.integers F) ⟨t, htP⟩ g)
  rw [hsub, ← Polynomial.aeval_algHom_apply, ← ratPlaceVal_of_mem hF P htP,
    Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at hev0
  exact hevg (ratPlaceVal hF P t)
    ((ratPlaceEvalHom_eq_iff hF P ⟨t, htP⟩ _).mp (ratPlaceVal_of_mem hF P htP).symm) hev0

/-- A Dedekind affine model `A ⊂ F` étale over `Ω[X]` away from a nonzero polynomial `hPol`. -/
structure StandardEtaleAffineRing (Ω F : Type u) [Field Ω] [Field F] [Algebra Ω F] where
  /-- Separating transcendence element `t ∈ F` over `Ω`. -/
  t : F
  htr : Transcendental Ω t
  hsep : Algebra.IsSeparable Ω⟮t⟯ F
  /-- Nonzero polynomial `hPol ∈ Ω[X]` whose vanishing locus contains the excluded places. -/
  hPol : Polynomial Ω
  hh_pol : hPol ≠ 0
  /-- Dedekind subring `A ⊂ F` étale over `Ω[X]` with fraction field `F`. -/
  A : Type u
  [instCR : CommRing A]
  [instDD : IsDedekindDomain A]
  [instAlgΩ : Algebra Ω A]
  [instFT : Algebra.FiniteType Ω A]
  [instAlgF : Algebra A F]
  [instTowerF : IsScalarTower Ω A F]
  [instFrac : IsFractionRing A F]
  [instAlgP : Algebra (Polynomial Ω) A]
  [instTowerP : IsScalarTower Ω (Polynomial Ω) A]
  [instEtale : Algebra.Etale (Polynomial Ω) A]
  algebraMap_X : algebraMap A F (algebraMap (Polynomial Ω) A Polynomial.X) = t
  mem_integers_of_eval_ne_zero : ∀ (P : Place Ω F), t ∈ P.integers →
    (∀ c : Ω, P.valuation (t - algebraMap Ω F c) < 1 → hPol.eval c ≠ 0) →
    ∀ a : A, algebraMap A F a ∈ P.integers
  mem_range_of_mul_pow : ∀ (z : F) (m : ℕ),
    (∀ P : Place Ω F, t ∈ P.integers → (Polynomial.aeval t hPol) ^ m * z ∈ P.integers) →
    z ∈ Set.range (algebraMap A F)
attribute [instance] StandardEtaleAffineRing.instCR StandardEtaleAffineRing.instDD
  StandardEtaleAffineRing.instAlgΩ StandardEtaleAffineRing.instFT StandardEtaleAffineRing.instAlgF
  StandardEtaleAffineRing.instTowerF StandardEtaleAffineRing.instFrac
  StandardEtaleAffineRing.instAlgP
  StandardEtaleAffineRing.instTowerP StandardEtaleAffineRing.instEtale
private lemma smooth_of_dedekindDomain_finiteType {Ω Rt : Type u} [Field Ω] [PerfectField Ω]
    [CommRing Rt] [IsDedekindDomain Rt] [Algebra Ω Rt] [Algebra.FiniteType Ω Rt] :
    Algebra.Smooth Ω Rt := by
  let f : Spec (.of Rt) ⟶ Spec (.of Ω) := Spec.map (CommRingCat.ofHom (algebraMap Ω Rt))
  have _ : LocallyOfFiniteType f :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have _ (x : Spec (.of Rt)) : IsRegularLocalRing ((Spec (.of Rt)).presheaf.stalk x) := by
    let p : PrimeSpectrum Rt := x
    let e := (StructureSheaf.stalkIso Rt p).toRingEquiv
    have _ : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := by
      by_cases hx : p.asIdeal = ⊥
      · let e0 : Localization.AtPrime p.asIdeal ≃+* FractionRing Rt :=
          IsLocalization.ringEquivOfRingEquiv (M := p.asIdeal.primeCompl) (T := nonZeroDivisors Rt)
            (S := Localization.AtPrime p.asIdeal) (Q := FractionRing Rt) (RingEquiv.refl Rt)
            (by ext r; simp [hx, Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero])
        exact IsRegularLocalRing.of_ringEquiv e0.symm
      · have _ : IsDiscreteValuationRing (Localization.AtPrime p.asIdeal) :=
          IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain Rt hx
            (Localization.AtPrime p.asIdeal)
        infer_instance
    exact IsRegularLocalRing.of_ringEquiv e
  have hf : Smooth f := Scheme.Hom.smooth_of_isRegularLocalRing_stalk f
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hf)

/-- Localizing a domain away from a nonzero element preserves its fraction field. -/
theorem isFractionRing_away {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] (x : R) (hx : x ≠ 0) :
    let A := Localization.Away x
    have hxU : IsUnit (algebraMap R F x) :=
      IsUnit.mk0 _ fun h ↦ hx (IsFractionRing.injective R F (by simpa using h))
    let _ : Algebra A F := (IsLocalization.Away.lift (x := x) (g := algebraMap R F) hxU).toAlgebra
    have _ : IsScalarTower R A F :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (IsLocalization.Away.lift_eq (x := x) hxU r).symm
    IsFractionRing A F := by
  intro A hxU _ _
  have hle : Submonoid.powers x ≤ nonZeroDivisors R := by
    rintro _ ⟨k, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero hx) k
  have _ : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A hle
  refine ⟨fun ⟨a, ha⟩ ↦ IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.ne_zero ha ?_, fun z ↦ ?_,
    fun {a b} h ↦ ?_⟩
  · obtain ⟨⟨r, s⟩, hr⟩ := IsLocalization.surj (Submonoid.powers x) a
    have hr0 : algebraMap R F r = 0 := by
      have := congrArg (algebraMap A F) hr
      rw [map_mul, h0, zero_mul, ← IsScalarTower.algebraMap_apply R A F] at this; exact this.symm
    have : r = 0 := IsFractionRing.injective R F (by simpa using hr0)
    rw [this, map_zero] at hr
    exact (IsLocalization.map_units A s).mul_left_eq_zero.mp hr
  · obtain ⟨⟨r, s, hs⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors R) z
    have hsA : algebraMap R A s ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero hs (IsFractionRing.injective R F <| by
        rw [IsScalarTower.algebraMap_apply R A F, h0, map_zero, map_zero])
    refine ⟨(algebraMap R A r, ⟨algebraMap R A s, hsA⟩), ?_⟩
    simpa [← IsScalarTower.algebraMap_apply R A F] using hz
  · refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, one_mul]
    obtain ⟨⟨r₁, s₁⟩, h₁⟩ := IsLocalization.surj (Submonoid.powers x) a
    obtain ⟨⟨r₂, s₂⟩, h₂⟩ := IsLocalization.surj (Submonoid.powers x) b
    have heqF : algebraMap R F (r₁ * s₂.1) = algebraMap R F (r₂ * s₁.1) := by
      have ha' := congrArg (algebraMap A F) h₁
      have hb' := congrArg (algebraMap A F) h₂
      simp only [map_mul, ← IsScalarTower.algebraMap_apply R A F] at ha' hb'
      rw [map_mul, map_mul, ← ha', ← hb', h]; ring
    have heqR : r₁ * s₂.1 = r₂ * s₁.1 := IsFractionRing.injective R F heqF
    have heqA := congrArg (algebraMap R A) heqR
    simp only [map_mul, ← h₁, ← h₂] at heqA
    have hu1 : IsUnit (algebraMap R A s₁.1) := IsLocalization.map_units A s₁
    have hu2 : IsUnit (algebraMap R A s₂.1) := IsLocalization.map_units A s₂
    exact hu1.mul_right_cancel (hu2.mul_right_cancel (by linear_combination heqA))

private lemma exists_etale_away_of_dedekind {Ω F Rt : Type u} [Field Ω] [IsAlgClosed Ω] [Field F]
    [Algebra Ω F] [CommRing Rt] [IsDedekindDomain Rt] [Algebra Ω Rt] [Algebra.FiniteType Ω Rt]
    [Algebra Rt F] [IsScalarTower Ω Rt F] [IsFractionRing Rt F]
    [Algebra (Polynomial Ω) Rt] [IsScalarTower Ω (Polynomial Ω) Rt]
    [Algebra (RatFunc Ω) F] [Algebra.IsSeparable (RatFunc Ω) F]
    [Algebra (Polynomial Ω) F] [IsScalarTower Ω (Polynomial Ω) F]
    [IsScalarTower (Polynomial Ω) (RatFunc Ω) F] [IsScalarTower (Polynomial Ω) Rt F]
    (hF : IsFunctionField Ω F) (t : F) (htr : Transcendental Ω t)
    (hsep : Algebra.IsSeparable Ω⟮t⟯ F)
    (halgP : ∀ p : Polynomial Ω, algebraMap (Polynomial Ω) F p = Polynomial.aeval t p)
    (hRt_int : ∀ r : Rt, IsIntegral (Polynomial Ω) (algebraMap Rt F r))
    (hmem_Rt : ∀ z : F, z ∈ Set.range (algebraMap Rt F) ↔
      ∀ P : Place Ω F, t ∈ P.integers → z ∈ P.integers) :
    Nonempty (StandardEtaleAffineRing Ω F) := by
  classical
  have _ : Algebra.Smooth Ω Rt := smooth_of_dedekindDomain_finiteType
  let e1 : MvPolynomial PUnit.{u + 1} Ω ≃ₐ[Ω] Polynomial Ω :=
    AlgEquiv.ofAlgHom (MvPolynomial.aeval fun _ : PUnit ↦ Polynomial.X)
      (Polynomial.aeval (MvPolynomial.X PUnit.unit))
      (Polynomial.algHom_ext (by simp))
      (MvPolynomial.algHom_ext fun u ↦ by cases u; simp)
  let _ : Algebra (MvPolynomial PUnit.{u + 1} Ω) (Polynomial Ω) := e1.toRingHom.toAlgebra
  have _ : IsScalarTower Ω (MvPolynomial PUnit.{u + 1} Ω) (Polynomial Ω) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e1.commutes c).symm
  let _ : Algebra (MvPolynomial PUnit.{u + 1} Ω) F :=
    ((algebraMap (Polynomial Ω) F).comp e1.toRingHom).toAlgebra
  have _ : IsScalarTower Ω (MvPolynomial PUnit.{u + 1} Ω) F :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap Ω F c = algebraMap (Polynomial Ω) F (e1 (algebraMap Ω _ c))
      rw [e1.commutes, ← IsScalarTower.algebraMap_apply Ω (Polynomial Ω) F]
  have _ : IsScalarTower (MvPolynomial PUnit.{u + 1} Ω) (Polynomial Ω) F :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.FormallyEtale (MvPolynomial PUnit.{u + 1} Ω) (Polynomial Ω) :=
    Algebra.FormallyEtale.of_equiv { e1 with commutes' := fun _ ↦ rfl }
  have _ : Algebra.FormallyEtale (Polynomial Ω) (RatFunc Ω) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial Ω))
  have _ : Algebra.FormallyEtale (RatFunc Ω) F := Algebra.FormallyEtale.of_isSeparable (RatFunc Ω) F
  have _ : Algebra.FormallyEtale (Polynomial Ω) F :=
    Algebra.FormallyEtale.comp (Polynomial Ω) (RatFunc Ω) F
  have _ : Algebra.FormallyEtale (MvPolynomial PUnit.{u + 1} Ω) F :=
    Algebra.FormallyEtale.comp (MvPolynomial PUnit.{u + 1} Ω) (Polynomial Ω) F
  let bF : Module.Basis PUnit.{u + 1} F (KaehlerDifferential Ω F) :=
    TauCeti.kaehlerBasisOfFormallyEtale Ω (MvPolynomial PUnit.{u + 1} Ω) F
      (KaehlerDifferential.mvPolynomialBasis Ω PUnit.{u + 1})
  have hbF : bF PUnit.unit = KaehlerDifferential.D Ω F t := by
    rw [TauCeti.kaehlerBasisOfFormallyEtale_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
    congr 1; change algebraMap (Polynomial Ω) F (e1 (MvPolynomial.X PUnit.unit)) = t
    rw [halgP]; simp [e1]
  let tRt : Rt := algebraMap (Polynomial Ω) Rt Polynomial.X
  let ι : KaehlerDifferential Ω Rt →ₗ[Rt] KaehlerDifferential Ω F :=
    { toFun := KaehlerDifferential.map Ω Ω Rt F
      map_add' := map_add _
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, map_smulₛₗ] }
  have _ : Module.Finite Rt (KaehlerDifferential Ω Rt) := inferInstance
  obtain ⟨S_d, hS_d⟩ := Module.Finite.fg_top (R := Rt) (M := KaehlerDifferential Ω Rt)
  obtain ⟨S_k, hS_k⟩ := IsNoetherian.noetherian (LinearMap.ker ι)
  have htor (x : KaehlerDifferential Ω Rt) (hx : x ∈ LinearMap.ker ι) :
      ∃ s : Rt, s ≠ 0 ∧ s • x = 0 := by
    have _ : Algebra.FormallyEtale Rt F :=
      Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors Rt)
    have htm : (1 : F) ⊗ₜ[Rt] x = 0 := by
      apply (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale Ω Rt F).injective
      rw [map_zero, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul]
      exact LinearMap.mem_ker.mp hx
    have h0 : (TensorProduct.mk Rt F (KaehlerDifferential Ω Rt) 1) x =
        (TensorProduct.mk Rt F (KaehlerDifferential Ω Rt) 1) 0 := by
      simpa using htm
    have ⟨⟨s, hs⟩, hs0⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors Rt) h0
    exact ⟨s, nonZeroDivisors.ne_zero hs, by simpa using hs0⟩
  choose s_k hs_k_ne hs_k_zero using fun x : S_k ↦ htor x.1 (hS_k ▸ Submodule.subset_span x.2)
  let s_tor : Rt := ∏ x : S_k, s_k x
  have hs_tor : s_tor ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hs_k_ne x
  have hs_tor_kill : ∀ x ∈ LinearMap.ker ι, s_tor • x = 0 := by
    intro x hx
    rw [← hS_k] at hx
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [smul_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [smul_comm, ha, smul_zero]) hx
    let y' : S_k := ⟨y, hy⟩
    rw [show s_tor = (∏ z ∈ Finset.univ.erase y', s_k z) * s_k y' from
      (Finset.mul_prod_erase Finset.univ s_k (Finset.mem_univ y')).symm.trans (mul_comm _ _),
      mul_smul, hs_k_zero y', smul_zero]
  have hsec_d (g : S_d) : ∃ a b : Rt, b ≠ 0 ∧
      algebraMap Rt F b * bF.repr (ι g.1) PUnit.unit = algebraMap Rt F a := by
    let sec := IsLocalization.sec (nonZeroDivisors Rt) (bF.repr (ι g.1) PUnit.unit)
    refine ⟨sec.1, sec.2.1, nonZeroDivisors.ne_zero sec.2.2, ?_⟩
    rw [mul_comm]
    exact IsLocalization.sec_spec (nonZeroDivisors Rt) (bF.repr (ι g.1) PUnit.unit)
  choose a_d b_d hb_d_ne hab_d using hsec_d
  let s_tot : Rt := s_tor * ∏ g : S_d, b_d g
  have hs_tot : s_tot ≠ 0 :=
    mul_ne_zero hs_tor (Finset.prod_ne_zero_iff.mpr fun g _ ↦ hb_d_ne g)
  let p_s : Polynomial (Polynomial Ω) := minpoly (Polynomial Ω) (algebraMap Rt F s_tot)
  have hp_s_K : p_s.map (algebraMap (Polynomial Ω) (RatFunc Ω)) =
      minpoly (RatFunc Ω) (algebraMap Rt F s_tot) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc Ω) (hRt_int s_tot)).symm
  let h₀ : Polynomial Ω := p_s.coeff 0
  have hh₀ : h₀ ≠ 0 := by
    intro h0
    have hK0 : (minpoly (RatFunc Ω) (algebraMap Rt F s_tot)).coeff 0 = 0 := by
      rw [← hp_s_K, Polynomial.coeff_map]; change algebraMap (Polynomial Ω) (RatFunc Ω) h₀ = 0
      rw [h0, map_zero]
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hK0
    have hirr := minpoly.irreducible
      (IsIntegral.tower_top (R := Polynomial Ω) (A := RatFunc Ω) (hRt_int s_tot))
    rcases hirr.isUnit_or_isUnit hq with hXu | hqu
    · exact Polynomial.not_isUnit_X hXu
    · have hs0 : algebraMap Rt F s_tot = 0 := by
        have hev := minpoly.aeval (RatFunc Ω) (algebraMap Rt F s_tot)
        rw [hq, map_mul, Polynomial.aeval_X] at hev
        obtain ⟨u, hu⟩ := hqu
        have hqne : Polynomial.aeval (algebraMap Rt F s_tot) q ≠ 0 := by
          intro hq0
          have h1 := congrArg (Polynomial.aeval (algebraMap Rt F s_tot)) (Units.mul_inv u)
          rw [map_mul, map_one, hu, hq0, zero_mul] at h1; exact zero_ne_one h1
        exact (mul_eq_zero.mp hev).resolve_right hqne
      exact hs_tot (IsFractionRing.injective Rt F (by simpa using hs0))
  let h₀Rt : Rt := algebraMap (Polynomial Ω) Rt h₀
  have hs_dvd : s_tot ∣ h₀Rt := by
    have hev : Polynomial.aeval s_tot p_s = 0 := by
      apply IsFractionRing.injective Rt F; rw [map_zero]
      have h1 : algebraMap Rt F (Polynomial.aeval s_tot p_s) =
          Polynomial.aeval (algebraMap Rt F s_tot) p_s := by
        simp only [Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1; exact RingHom.ext fun p ↦
          (IsScalarTower.algebraMap_apply (Polynomial Ω) Rt F p).symm
      rw [h1]; exact minpoly.aeval (Polynomial Ω) (algebraMap Rt F s_tot)
    have hsplit : p_s = Polynomial.C h₀ + Polynomial.X * p_s.divX := by
      rw [add_comm, mul_comm, Polynomial.divX_mul_X_add]
    have h1 := congrArg (Polynomial.aeval s_tot) hsplit
    rw [hev, map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at h1
    exact ⟨-(Polynomial.aeval s_tot p_s.divX), by linear_combination -h1⟩
  have hh₀Rt : h₀Rt ≠ 0 := fun h ↦ hh₀ <|
    IsFractionRing.injective (Polynomial Ω) (RatFunc Ω) <|
      (algebraMap (RatFunc Ω) F).injective <| by
        rw [map_zero, map_zero, ← IsScalarTower.algebraMap_apply (Polynomial Ω) (RatFunc Ω) F,
          IsScalarTower.algebraMap_apply (Polynomial Ω) Rt F]
        dsimp only [h₀Rt] at h; rw [h, map_zero]
  let A₀ := Localization.Away h₀Rt
  have hle_nzd : Submonoid.powers h₀Rt ≤ nonZeroDivisors Rt := by
    rintro _ ⟨k, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero hh₀Rt) k
  have _ : IsDomain A₀ := IsLocalization.isDomain_of_le_nonZeroDivisors A₀ hle_nzd
  have _ : IsDedekindDomain A₀ := IsLocalization.isDedekindDomain Rt hle_nzd A₀
  have hh₀F : IsUnit (algebraMap Rt F h₀Rt) :=
    IsUnit.mk0 _ fun h ↦ hh₀Rt (IsFractionRing.injective Rt F (by simpa using h))
  let toF : A₀ →ₐ[Ω] F :=
    { IsLocalization.Away.lift (x := h₀Rt) (g := algebraMap Rt F) hh₀F with
      commutes' := fun c ↦ by
        change IsLocalization.Away.lift (x := h₀Rt) hh₀F (algebraMap Rt A₀ (algebraMap Ω Rt c)) =
          algebraMap Ω F c
        rw [IsLocalization.Away.lift_eq, ← IsScalarTower.algebraMap_apply Ω Rt F] }
  let _ : Algebra A₀ F := toF.toRingHom.toAlgebra
  have _ : IsScalarTower Ω A₀ F := IsScalarTower.of_algebraMap_eq fun c ↦ (toF.commutes c).symm
  have _ : IsScalarTower Rt A₀ F := IsScalarTower.of_algebraMap_eq fun r ↦
    (IsLocalization.Away.lift_eq (x := h₀Rt) hh₀F r).symm
  have _ : IsFractionRing A₀ F := isFractionRing_away h₀Rt hh₀Rt
  have _ : Algebra.Smooth Ω A₀ := Algebra.Smooth.comp Ω Rt A₀
  have _ : Algebra.FiniteType Ω A₀ :=
    Algebra.FiniteType.trans (R := Ω) (S := Rt) (A := A₀) inferInstance inferInstance
  let tA : A₀ := algebraMap (Polynomial Ω) A₀ Polynomial.X
  have hs_unit : IsUnit (algebraMap Rt A₀ s_tot) := by
    obtain ⟨c, hc⟩ := hs_dvd
    have hu : IsUnit (algebraMap Rt A₀ (s_tot * c)) :=
      hc ▸ IsLocalization.Away.algebraMap_isUnit (S := A₀) h₀Rt
    rw [map_mul] at hu; exact isUnit_of_mul_isUnit_left hu
  have hli : LinearIndependent A₀ (fun _ : PUnit.{u + 1} ↦ KaehlerDifferential.D Ω A₀ tA) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hF0 := congrArg (KaehlerDifferential.map Ω Ω A₀ F) hc
    simp only [map_zero, Fintype.sum_unique, map_smul, KaehlerDifferential.map_D] at hF0
    have htF : algebraMap A₀ F tA = t := by
      dsimp only [tA]
      rw [IsScalarTower.algebraMap_apply (Polynomial Ω) Rt A₀,
        ← IsScalarTower.algebraMap_apply Rt A₀ F,
        ← IsScalarTower.algebraMap_apply (Polynomial Ω) Rt F]; simpa using halgP Polynomial.X
    rw [htF, ← hbF, ← algebraMap_smul (R := A₀) F (c PUnit.unit)] at hF0
    have hcoeff : algebraMap A₀ F (c PUnit.unit) = 0 :=
      (smul_eq_zero.mp hF0).resolve_right (bF.ne_zero PUnit.unit)
    exact Subsingleton.elim i PUnit.unit ▸ IsFractionRing.injective A₀ F (by simpa using hcoeff)
  have hspan : ⊤ ≤
      Submodule.span A₀ (Set.range fun _ : PUnit.{u + 1} ↦ KaehlerDifferential.D Ω A₀ tA) := by
    intro ω hω; clear hω
    have _ : Algebra.FormallyEtale Rt A₀ :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers h₀Rt)
    obtain ⟨z, rfl⟩ := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale Ω Rt A₀).surjective ω
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul a ω₀ =>
      rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul]
      refine Submodule.smul_mem _ a ?_
      have hω₀ : ω₀ ∈ Submodule.span Rt (S_d : Set (KaehlerDifferential Ω Rt)) :=
        hS_d.symm ▸ trivial
      refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun r x _ hx ↦ by
          rw [map_smul, ← algebraMap_smul A₀ r]; exact Submodule.smul_mem _ _ hx) hω₀
      let g' : S_d := ⟨g, hg⟩
      have hker : b_d g' • g - a_d g' • KaehlerDifferential.D Ω Rt tRt ∈ LinearMap.ker ι := by
        rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, ← algebraMap_smul F (b_d g'),
          ← algebraMap_smul F (a_d g')]
        have hDt : ι (KaehlerDifferential.D Ω Rt tRt) = KaehlerDifferential.D Ω F t := by
          change KaehlerDifferential.map Ω Ω Rt F (KaehlerDifferential.D Ω Rt tRt) = _
          rw [KaehlerDifferential.map_D, show algebraMap Rt F tRt = t by
            rw [← IsScalarTower.algebraMap_apply (Polynomial Ω) Rt F]
            simpa using halgP Polynomial.X]
        have hιg : ι g = bF.repr (ι g) PUnit.unit • KaehlerDifferential.D Ω F t := by
          rw [← hbF]; simpa using (bF.sum_repr (ι g)).symm
        rw [hDt, hιg, smul_smul, hab_d g', sub_self]
      have hkill := hs_tor_kill _ hker
      rw [smul_sub, smul_smul, smul_smul, sub_eq_zero] at hkill
      have hmap := congrArg (KaehlerDifferential.map Ω Ω Rt A₀) hkill
      simp only [map_smul, KaehlerDifferential.map_D] at hmap
      rw [← algebraMap_smul A₀ (s_tor * b_d g'), ← algebraMap_smul A₀ (s_tor * a_d g')] at hmap
      have hbu : IsUnit (algebraMap Rt A₀ (s_tor * b_d g')) := by
        have h1 : s_tor * b_d g' ∣ s_tot := by
          refine ⟨∏ g'' ∈ Finset.univ.erase g', b_d g'', ?_⟩
          dsimp only [s_tot]
          rw [mul_assoc, mul_comm (b_d g'),
            Finset.prod_erase_mul Finset.univ b_d (Finset.mem_univ g')]
        obtain ⟨c, hc⟩ := h1
        rw [hc, map_mul] at hs_unit; exact isUnit_of_mul_isUnit_left hs_unit
      obtain ⟨u, hu⟩ := hbu
      have hsol : KaehlerDifferential.map Ω Ω Rt A₀ g =
          ((↑u⁻¹ : A₀) * algebraMap Rt A₀ (s_tor * a_d g')) • KaehlerDifferential.D Ω A₀ tA := by
        have htA : algebraMap Rt A₀ tRt = tA :=
          (IsScalarTower.algebraMap_apply (Polynomial Ω) Rt A₀ Polynomial.X).symm
        rw [htA] at hmap
        rw [mul_smul, ← hmap, ← hu, ← mul_smul, Units.inv_mul, one_smul]
      rw [hsol]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨PUnit.unit, rfl⟩)
  let bA₀ : Module.Basis PUnit.{u + 1} A₀ (KaehlerDifferential Ω A₀) := Module.Basis.mk hli hspan
  have het_mv : (MvPolynomial.aeval (R := Ω) fun _ : PUnit.{u + 1} ↦ tA).toRingHom.Etale :=
    TauCeti.etale_aeval_of_basis (fun _ : PUnit.{u + 1} ↦ tA) bA₀ fun _ ↦ by simp [bA₀]
  have het_P : (algebraMap (Polynomial Ω) A₀).Etale := by
    have hcompAlg : IsScalarTower.toAlgHom Ω (Polynomial Ω) A₀ =
        (MvPolynomial.aeval (R := Ω) fun _ : PUnit.{u + 1} ↦ tA).comp e1.symm.toAlgHom := by
      apply Polynomial.algHom_ext
      change tA = MvPolynomial.aeval (fun _ : PUnit.{u + 1} ↦ tA) (e1.symm Polynomial.X)
      have hX : e1.symm Polynomial.X = MvPolynomial.X PUnit.unit := by
        apply e1.injective; rw [e1.apply_symm_apply]; simp [e1]
      rw [hX, MvPolynomial.aeval_X]
    rw [show algebraMap (Polynomial Ω) A₀ = (IsScalarTower.toAlgHom Ω (Polynomial Ω) A₀).toRingHom
      from rfl, congrArg AlgHom.toRingHom hcompAlg]
    exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective (f := e1.symm.toRingEquiv.toRingHom) e1.symm.bijective) het_mv
  have _ : Algebra.Etale (Polynomial Ω) A₀ := RingHom.etale_algebraMap.mp het_P
  refine ⟨⟨t, htr, hsep, h₀, hh₀, A₀, ?_, ?_, ?_⟩⟩
  · rw [IsScalarTower.algebraMap_apply (Polynomial Ω) Rt A₀,
      ← IsScalarTower.algebraMap_apply Rt A₀ F,
      ← IsScalarTower.algebraMap_apply (Polynomial Ω) Rt F]; simpa using halgP Polynomial.X
  · intro P htP heval a
    obtain ⟨⟨r, s, k, hk⟩, ha⟩ := IsLocalization.surj (Submonoid.powers h₀Rt) a
    have hrP : algebraMap Rt F r ∈ P.integers := (hmem_Rt _).mp ⟨r, rfl⟩ P htP
    have hh₀_val : P.valuation (algebraMap (Polynomial Ω) F h₀) = 1 := by
      have hmem0 : Polynomial.aeval t h₀ ∈ P.integers :=
        halgP h₀ ▸ (hmem_Rt _).mp ⟨h₀Rt,
          (IsScalarTower.algebraMap_apply (Polynomial Ω) Rt F h₀).symm⟩ P htP
      rw [halgP]; exact valuation_aeval_eq_one_of_eval_ne_zero hF P htP hmem0 heval
    have hha := congrArg (algebraMap A₀ F) ha
    rw [map_mul, ← IsScalarTower.algebraMap_apply Rt A₀ F,
      ← IsScalarTower.algebraMap_apply Rt A₀ F] at hha
    have hpow : P.valuation (algebraMap A₀ F a) *
        P.valuation (algebraMap Rt F s) = P.valuation (algebraMap Rt F r) := by
      rw [← map_mul, hha]
    have h1 : P.valuation (algebraMap Rt F s) = 1 := by
      rw [← hk, map_pow, ← IsScalarTower.algebraMap_apply (Polynomial Ω) Rt F, map_pow, hh₀_val,
        one_pow]
    rw [h1, mul_one] at hpow
    exact P.mem_integers_iff.mpr (hpow.trans_le (P.mem_integers_iff.mp hrP))
  · intro z m hz
    obtain ⟨r, hr⟩ := (hmem_Rt _).mpr fun P htP ↦ hz P htP
    let den : Submonoid.powers h₀Rt := ⟨h₀Rt ^ m, m, rfl⟩
    refine ⟨IsLocalization.mk' A₀ r den, ?_⟩
    have hspec := congrArg (algebraMap A₀ F) (IsLocalization.mk'_spec' A₀ r den)
    rw [map_mul, ← IsScalarTower.algebraMap_apply Rt A₀ F,
      ← IsScalarTower.algebraMap_apply Rt A₀ F, hr] at hspec
    have hne : algebraMap Rt F (h₀Rt ^ m) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero m fun h ↦ hh₀Rt (IsFractionRing.injective Rt F (by simpa using h))
    have hmul : algebraMap Rt F (h₀Rt ^ m) * z =
        algebraMap Rt F (h₀Rt ^ m) * algebraMap A₀ F (IsLocalization.mk' A₀ r den) := by
      rw [show algebraMap Rt F (h₀Rt ^ m) = (Polynomial.aeval t h₀) ^ m by
        rw [map_pow, ← IsScalarTower.algebraMap_apply (Polynomial Ω) Rt F, halgP]]
      exact hspec.symm.trans (by
        rw [show (den : Rt) = h₀Rt ^ m from rfl, map_pow,
          ← IsScalarTower.algebraMap_apply (Polynomial Ω) Rt F, halgP])
    exact (mul_left_cancel₀ hne hmul).symm

/-- Every function field over an algebraically closed field has an étale Dedekind model. -/
theorem exists_standardEtaleCurveModel {Ω F : Type u} [Field Ω] [IsAlgClosed Ω] [Field F]
    [Algebra Ω F] (hF : IsFunctionField Ω F) : Nonempty (StandardEtaleAffineRing Ω F) := by
  obtain ⟨t, htr, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := ratFuncAlgebraOfTranscendental htr
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental htr
  have _ : FiniteDimensional Ω⟮t⟯ F := hF.finiteDimensional_adjoin htr
  have _ : FiniteDimensional (RatFunc Ω) F := finiteDimensional_ratFuncAlgebraOfTranscendental htr
  have _ : Algebra.IsSeparable (RatFunc Ω) F := isSeparable_ratFuncAlgebraOfTranscendental htr
  let _ : Algebra (Polynomial Ω) F :=
    ((algebraMap (RatFunc Ω) F).comp (algebraMap (Polynomial Ω) (RatFunc Ω))).toAlgebra
  have _ : IsScalarTower (Polynomial Ω) (RatFunc Ω) F :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Ω (Polynomial Ω) F :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap Ω F c = algebraMap (RatFunc Ω) F (algebraMap (Polynomial Ω) (RatFunc Ω)
        (algebraMap Ω (Polynomial Ω) c))
      rw [← IsScalarTower.algebraMap_apply Ω (Polynomial Ω) (RatFunc Ω),
        ← IsScalarTower.algebraMap_apply Ω (RatFunc Ω) F]
  have halgP (p : Polynomial Ω) : algebraMap (Polynomial Ω) F p = Polynomial.aeval t p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply Ω (Polynomial Ω) F]
      congr 2
      change algebraMap (RatFunc Ω) F (algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X) = t
      rw [RatFunc.algebraMap_X, algebraMap_ratFuncAlgebraOfTranscendental_X]
  let Rt : Subalgebra Ω F := (integralClosure (Algebra.adjoin Ω {t}) F).restrictScalars Ω
  let eP : Polynomial Ω ≃ₐ[Ω] Algebra.adjoin Ω {t} := Polynomial.algEquivOfTranscendental Ω t htr
  have heP (p : Polynomial Ω) : (eP p : F) = algebraMap (Polynomial Ω) F p := by
    rw [halgP]
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, Subalgebra.coe_add, map_add, hp, hq]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, ← Polynomial.algebraMap_eq, AlgEquiv.commutes]
      simp [eP, Polynomial.algEquivOfTranscendental]
  let _ : Algebra (Polynomial Ω) Rt :=
    ((algebraMap (Algebra.adjoin Ω {t}) (integralClosure (Algebra.adjoin Ω {t}) F)).comp
      eP.toRingHom).toAlgebra
  have _ : IsScalarTower Ω (Polynomial Ω) Rt :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
      change algebraMap Ω F c = (eP (algebraMap Ω (Polynomial Ω) c) : F)
      rw [heP, ← IsScalarTower.algebraMap_apply Ω (Polynomial Ω) F]
  have _ : IsScalarTower (Polynomial Ω) Rt F :=
    IsScalarTower.of_algebraMap_eq fun p ↦ (heP p).symm
  have _ : IsDedekindDomain Rt := isDedekindDomain_integralClosure_adjoin hF t
  have _ : IsFractionRing Rt F := isFractionRing_integralClosure_adjoin hF htr
  have _ : Algebra.FiniteType Ω Rt := by
    have _ := finiteType_holomorphyRing_setOf_mem hF t
    let e := Subalgebra.equivOfEq _ _
      (restrictScalars_integralClosure_adjoin_eq_holomorphyRing hF t).symm
    exact Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  refine exists_etale_away_of_dedekind (Rt := Rt) hF t htr hsep halgP (fun r ↦ ?_) (fun z ↦ ?_)
  · obtain ⟨q, hqm, hq0⟩ := r.2
    refine ⟨q.map eP.symm.toRingHom, hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hq0 using 2
    · ext p
      change (algebraMap (Polynomial Ω) F) (eP.symm p) = (p : F)
      rw [← heP (eP.symm p), eP.apply_symm_apply]
    · rfl
  · constructor
    · rintro ⟨r, rfl⟩; exact (mem_integralClosure_adjoin_iff hF).mp r.2
    · intro hz; exact ⟨⟨z, (mem_integralClosure_adjoin_iff hF).mpr hz⟩, rfl⟩

end FunctionFieldModel

end PaperLib.AlgebraicGeometry.Cohomology.Etale
