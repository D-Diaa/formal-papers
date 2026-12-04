module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.RegularSequenceLift
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Algebra.Polynomial.Div

/-!
# Artinian Flat Lifting and Normal-Bundle Obstruction Cocycles

This module builds the Artinian deformation-theory engine on top of `RegularSequenceLift`:

1. **Truncated polynomial thickenings**: `TruncPoly A n := A[X] ⧸ (X ^ (n + 1))`, with
   `truncEps`, `truncC`, `truncProj`, `truncToBase`, `truncMap`, and localization stability
   `isLocalization_truncPoly_away`.
2. **Koszul flat lifting**: `truncPoly_flat_exact`, `IsKoszulLift`, exactness of the quotient
   projection `truncProj_quotient_ker`, and the coordinate-free normal-module equivalence
   `normalEquivOfKoszul : (I₀ →ₗ[A] (A ⧸ I₀)) ≃ₗ[A] (Fin m → (A ⧸ I₀))`.
3. **Canonical obstruction cocycle**: `normalDiff`, the cocycle identity `normalDiff_add`,
   functoriality `normalDiff_map`, equality criterion `eq_of_normalDiff_eq_zero`, and shifting
   `exists_shift_koszulLift`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section TruncatedPolynomialLift

/-- The Artinian thickening `A[ε] / (ε ^ (n + 1))` of a commutative ring `A`. -/
abbrev TruncPoly (A : Type*) [CommRing A] (n : ℕ) : Type _ :=
  A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ (n + 1)}

/-- The nilpotent generator `ε` in `TruncPoly A n`. -/
noncomputable def truncEps (A : Type*) [CommRing A] (n : ℕ) : TruncPoly A n :=
  Ideal.Quotient.mk _ (Polynomial.X : A[X])

/-- Base embedding `A →+* TruncPoly A n`. -/
noncomputable def truncC (A : Type*) [CommRing A] (n : ℕ) : A →+* TruncPoly A n :=
  (Ideal.Quotient.mk _).comp Polynomial.C

/-- Reduction map `TruncPoly A (n + 1) →+* TruncPoly A n` modulo `ε ^ (n + 1)`. -/
noncomputable def truncProj (A : Type*) [CommRing A] (n : ℕ) :
    TruncPoly A (n + 1) →+* TruncPoly A n :=
  Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow (Polynomial.X : A[X]) (Nat.le_succ _)))

/-- Reduction map `TruncPoly A n →+* A` modulo `ε`. -/
noncomputable def truncToBase (A : Type*) [CommRing A] (n : ℕ) : TruncPoly A n →+* A :=
  Ideal.Quotient.lift _ (Polynomial.evalRingHom 0) (fun p hp ↦ by
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    simp [zero_pow (Nat.succ_ne_zero n)])

private theorem mem_span_X_pow_iff {A : Type*} [CommRing A] (n : ℕ) (p : A[X]) :
    p ∈ Ideal.span {(Polynomial.X : A[X]) ^ n} ↔ ∀ j < n, p.coeff j = 0 := by
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]

@[simp]
theorem truncToBase_truncC {A : Type*} [CommRing A] (n : ℕ) (a : A) :
    truncToBase A n (truncC A n a) = a := by
  simp [truncToBase, truncC]

@[simp]
theorem truncToBase_truncEps {A : Type*} [CommRing A] (n : ℕ) :
    truncToBase A n (truncEps A n) = 0 := by
  simp [truncToBase, truncEps]

@[simp]
theorem truncProj_truncC {A : Type*} [CommRing A] (n : ℕ) (a : A) :
    truncProj A n (truncC A (n + 1) a) = truncC A n a :=
  rfl

@[simp]
theorem truncProj_truncEps {A : Type*} [CommRing A] (n : ℕ) :
    truncProj A n (truncEps A (n + 1)) = truncEps A n :=
  rfl

theorem truncProj_surjective (A : Type*) [CommRing A] (n : ℕ) :
    Function.Surjective (truncProj A n) :=
  Ideal.Quotient.factor_surjective _

theorem truncToBase_comp_truncProj (A : Type*) [CommRing A] (n : ℕ) (x : TruncPoly A (n + 1)) :
    truncToBase A n (truncProj A n x) = truncToBase A (n + 1) x := by
  induction x using Quotient.inductionOn with
  | h p => rfl

/-- Exact kernel of `truncProj A n`: `truncProj A n x = 0` iff
`x = truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) a` for some `a : A`. -/
theorem truncProj_eq_zero_iff {A : Type*} [CommRing A] (n : ℕ) (x : TruncPoly A (n + 1)) :
    truncProj A n x = 0 ↔ ∃ a : A, x = truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) a := by
  induction x using Quotient.inductionOn with
  | h p =>
    constructor
    · intro hp
      have hmem := (mem_span_X_pow_iff (n + 1) p).mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
      refine ⟨p.coeff (n + 1), ?_⟩
      change Ideal.Quotient.mk _ p =
        Ideal.Quotient.mk _ (Polynomial.X ^ (n + 1) * Polynomial.C (p.coeff (n + 1)))
      rw [Ideal.Quotient.eq, mem_span_X_pow_iff]
      intro j hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
      by_cases hlt : j < n + 1
      · have hge : ¬ n + 1 ≤ j := by omega
        simp [hmem j hlt, hge]
      · have heq : j = n + 1 := by omega
        subst heq; simp
    · rintro ⟨a, ha⟩
      rw [ha, map_mul, map_pow, truncProj_truncEps, truncProj_truncC]
      have h0 : truncEps A n ^ (n + 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, zero_mul]

/-- Uniqueness of the top coefficient `a` in `ε ^ (n + 1) * a`. -/
theorem truncEps_pow_mul_truncC_injective (A : Type*) [CommRing A] (n : ℕ) :
    Function.Injective (fun a : A ↦ truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) a) := by
  intro a b hab
  have hmem : Polynomial.X ^ (n + 1) * Polynomial.C a -
      Polynomial.X ^ (n + 1) * Polynomial.C b ∈ Ideal.span {Polynomial.X ^ (n + 2)} :=
    Ideal.Quotient.eq.mp hab
  have hc := (mem_span_X_pow_iff (n + 2) _).mp hmem (n + 1) (by omega)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', le_refl, ↓reduceIte, Nat.sub_self,
    Polynomial.coeff_C_zero, sub_eq_zero] at hc
  exact hc

/-- Multiplying by `ε ^ (n + 1)` depends only on the constant term `truncToBase`. -/
theorem truncEps_pow_mul_eq_truncToBase {A : Type*} [CommRing A] (n : ℕ)
    (x : TruncPoly A (n + 1)) :
    truncEps A (n + 1) ^ (n + 1) * x =
      truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) (truncToBase A (n + 1) x) := by
  induction x using Quotient.inductionOn with
  | h p =>
    change Ideal.Quotient.mk _ (Polynomial.X ^ (n + 1) * p) =
      Ideal.Quotient.mk _ (Polynomial.X ^ (n + 1) * Polynomial.C (p.eval 0))
    rw [Ideal.Quotient.eq, mem_span_X_pow_iff]
    intro l hl
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    by_cases hlt : l < n + 1
    · have hge : ¬ n + 1 ≤ l := by omega
      simp [hge]
    · have heq : l = n + 1 := by omega
      subst heq
      simp [Polynomial.coeff_zero_eq_eval_zero]

private theorem finset_sum_coeff {ι R : Type*} [Semiring R] (t : Finset ι)
    (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ t, f i).coeff n = ∑ i ∈ t, (f i).coeff n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha]

private theorem skew_double_sum_eq_zero {R : Type*} [CommRing R] {m : ℕ}
    (M : Fin m → Fin m → R) (hskew : ∀ i j, M i j = -M j i) (hdiag : ∀ i, M i i = 0)
    (h : Fin m → R) :
    ∑ j : Fin m, (∑ i : Fin m, M i j * h i) * h j = 0 := by
  classical
  let f : Fin m → Fin m → R := fun i j ↦ M i j * (h i * h j)
  have h2 : ∑ j : Fin m, ∑ i : Fin m, f i j = 0 := by
    have hsplit : ∑ j : Fin m, ∑ i : Fin m, f i j =
        (∑ j : Fin m, ∑ i ∈ Finset.univ.filter (· < j), f i j) +
        (∑ j : Fin m, ∑ i ∈ Finset.univ.filter (· = j), f i j) +
        (∑ j : Fin m, ∑ i ∈ Finset.univ.filter (j < ·), f i j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpart : (Finset.univ : Finset (Fin m)) =
          (Finset.univ.filter (· < j)) ∪ (Finset.univ.filter (· = j)) ∪
            (Finset.univ.filter (j < ·)) := by ext i; simp [lt_trichotomy]
      have hd1 : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (· = j)) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hd2 : Disjoint ((Finset.univ.filter (· < j)) ∪ (Finset.univ.filter (· = j)))
          (Finset.univ.filter (j < ·)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
    rw [hsplit]
    have hmid : ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (· = j), f i j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2]; simp [f, hdiag j]
    have hcancel : (∑ j : Fin m, ∑ i ∈ Finset.univ.filter (· < j), f i j) +
        (∑ j : Fin m, ∑ i ∈ Finset.univ.filter (j < ·), f i j) = 0 := by
      have hswap : (∑ j : Fin m, ∑ i ∈ Finset.univ.filter (j < ·), f i j) =
          ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), f i j := by
        simp_rw [Finset.sum_filter]; exact Finset.sum_comm
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [f, hskew i j, neg_mul, mul_comm (h i) (h j), neg_add_cancel]
    rw [hmid, add_zero, hcancel]
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _

/-- **Artinian flat lifting exactness** for Koszul-acyclic ideals: if `h₀ : Fin m → A` has
trivial Koszul syzygies and `h : Fin m → TruncPoly A (n + 1)` lifts `h₀`, then for any `a : A`,
`ε ^ (n + 1) * a ∈ Ideal.span (Set.range h)` implies `a ∈ Ideal.span (Set.range h₀)`. -/
theorem truncPoly_flat_exact {A : Type*} [CommRing A] {m : ℕ} {h₀ : Fin m → A}
    (hh₀ : HasKoszulSyzygies h₀) (n : ℕ) (h : Fin m → TruncPoly A (n + 1))
    (hlift : ∀ j, truncToBase A (n + 1) (h j) = h₀ j) (a : A)
    (ha : truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) a ∈ Ideal.span (Set.range h)) :
    a ∈ Ideal.span (Set.range h₀) := by
  rw [Ideal.mem_span_range_iff_exists_fun] at ha ⊢
  obtain ⟨C, hC⟩ := ha
  have hpush : ∀ k ≤ n + 1, ∃ D : Fin m → TruncPoly A (n + 1),
      truncEps A (n + 1) ^ k * (∑ j : Fin m, D j * h j) =
        truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) a := by
    intro k hk
    induction k with
    | zero => exact ⟨C, by simpa using hC⟩
    | succ k ih =>
      obtain ⟨D, hD⟩ := ih (Nat.le_of_succ_le hk)
      have hsyz : ∑ j : Fin m, truncToBase A (n + 1) (D j) * h₀ j = 0 := by
        choose pD hpD using fun j ↦ Ideal.Quotient.mk_surjective (D j)
        choose ph hph using fun j ↦ Ideal.Quotient.mk_surjective (h j)
        have heq_poly : Polynomial.X ^ k * (∑ j : Fin m, pD j * ph j) -
            Polynomial.X ^ (n + 1) * Polynomial.C a ∈
              Ideal.span {(Polynomial.X : A[X]) ^ (n + 1 + 1)} := by
          apply Ideal.Quotient.eq.mp
          simp only [map_mul, map_pow, map_sum]
          change truncEps A (n + 1) ^ k *
              (∑ j : Fin m, Ideal.Quotient.mk _ (pD j) * Ideal.Quotient.mk _ (ph j)) =
            truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) a
          simp only [hpD, hph]; exact hD
        have hc := (mem_span_X_pow_iff (n + 1 + 1) _).mp heq_poly k (by omega)
        have hlt : ¬ n + 1 ≤ k := by omega
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', le_refl, ↓reduceIte,
          Nat.sub_self, hlt, sub_zero] at hc
        rw [← hc, finset_sum_coeff]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.mul_coeff_zero]
        have hD0 : truncToBase A (n + 1) (D j) = (pD j).coeff 0 := by
          rw [← hpD j]
          exact Polynomial.coeff_zero_eq_eval_zero (pD j) |>.symm
        have hh0' : h₀ j = (ph j).coeff 0 := by
          rw [← hlift j, ← hph j]
          exact Polynomial.coeff_zero_eq_eval_zero (ph j) |>.symm
        rw [hD0, hh0']
      obtain ⟨M, hM_skew, hM_diag, hM_eq⟩ := hh₀ _ hsyz
      let D' : Fin m → TruncPoly A (n + 1) := fun j ↦
        D j - ∑ i : Fin m, truncC A (n + 1) (M i j) * h i
      have hD'_zero : ∀ j, truncToBase A (n + 1) (D' j) = 0 := fun j ↦ by
        simp only [D', map_sub, map_sum, map_mul, truncToBase_truncC, hlift]
        rw [hM_eq j, sub_self]
      have hD'_div : ∀ j, ∃ E : TruncPoly A (n + 1),
          D' j = truncEps A (n + 1) * E := fun j ↦ by
        obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (D' j)
        have hp0 : p.coeff 0 = 0 := by
          have h0 := hD'_zero j
          rw [← hp] at h0
          exact (Polynomial.coeff_zero_eq_eval_zero p).trans h0
        rcases Polynomial.X_dvd_iff.mpr hp0 with ⟨q, rfl⟩
        exact ⟨Ideal.Quotient.mk _ q, by rw [← hp]; rfl⟩
      choose E hE using hD'_div
      have hskew_sum :
          ∑ j : Fin m, (∑ i : Fin m, truncC A (n + 1) (M i j) * h i) * h j = 0 :=
        skew_double_sum_eq_zero (fun i j ↦ truncC A (n + 1) (M i j))
          (fun i j ↦ by rw [hM_skew i j, map_neg])
          (fun i ↦ by rw [hM_diag i, map_zero]) h
      refine ⟨E, ?_⟩
      have hsum_E : truncEps A (n + 1) * ∑ j : Fin m, E j * h j = ∑ j : Fin m, D j * h j := by
        calc truncEps A (n + 1) * ∑ j : Fin m, E j * h j
            = ∑ j : Fin m, (truncEps A (n + 1) * E j) * h j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : Fin m, D' j * h j := by simp_rw [← hE]
          _ = (∑ j : Fin m, D j * h j) -
                ∑ j : Fin m, (∑ i : Fin m, truncC A (n + 1) (M i j) * h i) * h j := by
              simp only [D', sub_mul, Finset.sum_sub_distrib]
          _ = ∑ j : Fin m, D j * h j := by rw [hskew_sum, sub_zero]
      rw [pow_succ (truncEps A (n + 1)) k, mul_assoc, hsum_E]
      exact hD
  obtain ⟨D, hD⟩ := hpush (n + 1) le_rfl
  refine ⟨fun j ↦ truncToBase A (n + 1) (D j), ?_⟩
  apply truncEps_pow_mul_truncC_injective A n
  dsimp only
  rw [← hD, Finset.mul_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [truncEps_pow_mul_eq_truncToBase n (D j * h j), map_mul (truncToBase A (n + 1)), hlift j]

/-- Lifting a ring homomorphism `f : A →+* B` to `TruncPoly A n →+* TruncPoly B n`. -/
noncomputable def truncMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ) :
    TruncPoly A n →+* TruncPoly B n :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (Polynomial.mapRingHom f)) (fun p hp ↦ by
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    change Ideal.Quotient.mk _ (Polynomial.map f (Polynomial.X ^ (n + 1) * q)) = 0
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

@[simp]
theorem truncMap_truncC {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ) (a : A) :
    truncMap f n (truncC A n a) = truncC B n (f a) := by
  simp [truncMap, truncC]

@[simp]
theorem truncMap_truncEps {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ) :
    truncMap f n (truncEps A n) = truncEps B n := by
  simp [truncMap, truncEps]

theorem truncMap_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (g : B →+* C) (f : A →+* B) (n : ℕ) (x : TruncPoly A n) :
    truncMap (g.comp f) n x = truncMap g n (truncMap f n x) := by
  induction x using Quotient.inductionOn with
  | h p =>
    change Ideal.Quotient.mk _ (Polynomial.map (g.comp f) p) =
      Ideal.Quotient.mk _ (Polynomial.map g (Polynomial.map f p))
    rw [Polynomial.map_map]

theorem truncMap_id {A : Type*} [CommRing A] (n : ℕ) (x : TruncPoly A n) :
    truncMap (RingHom.id A) n x = x := by
  induction x using Quotient.inductionOn with
  | h p =>
    change Ideal.Quotient.mk _ (Polynomial.map (RingHom.id A) p) = Ideal.Quotient.mk _ p
    rw [Polynomial.map_id]

theorem truncProj_truncMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ)
    (x : TruncPoly A (n + 1)) :
    truncProj B n (truncMap f (n + 1) x) = truncMap f n (truncProj A n x) := by
  induction x using Quotient.inductionOn with
  | h p => rfl

theorem truncToBase_truncMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ)
    (x : TruncPoly A n) :
    truncToBase B n (truncMap f n x) = f (truncToBase A n x) := by
  induction x using Quotient.inductionOn with
  | h p =>
    change (Polynomial.map f p).eval 0 = f (p.eval 0)
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_map]

/-- `TruncPoly (Localization.Away s) n` is a localization of `TruncPoly A n` away from
`truncC A n s`. -/
theorem isLocalization_truncPoly_away {A : Type*} [CommRing A] (s : A) (n : ℕ) :
    let _ : Algebra (TruncPoly A n) (TruncPoly (Localization.Away s) n) :=
      (truncMap (algebraMap A (Localization.Away s)) n).toAlgebra
    IsLocalization.Away (truncC A n s) (TruncPoly (Localization.Away s) n) := by
  intro
  refine IsLocalization.Away.mk (r := truncC A n s) ?_ ?_ ?_
  · have hu : IsUnit (algebraMap A (Localization.Away s) s) :=
      IsLocalization.Away.algebraMap_isUnit s
    change IsUnit (truncMap (algebraMap A (Localization.Away s)) n (truncC A n s))
    rw [truncMap_truncC]
    exact hu.map (truncC _ n)
  · intro y
    induction y using Quotient.inductionOn with
    | h p =>
      have hcoeff : ∀ j : Fin (n + 1), ∃ (k : ℕ) (a : A),
          algebraMap A (Localization.Away s) s ^ k * p.coeff j.val =
            algebraMap A (Localization.Away s) a := fun j ↦ by
        obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hmk⟩ :=
          IsLocalization.surj (Submonoid.powers s) (p.coeff j.val)
        refine ⟨k, a, ?_⟩
        rw [← map_pow, mul_comm]
        exact hmk
      choose kj aj haj using hcoeff
      let K : ℕ := Finset.univ.sup kj
      let q : A[X] := ∑ j : Fin (n + 1),
        Polynomial.C (s ^ (K - kj j) * aj j) * Polynomial.X ^ j.val
      refine ⟨K, Ideal.Quotient.mk _ q, ?_⟩
      change Ideal.Quotient.mk _ p *
          truncMap (algebraMap A (Localization.Away s)) n (truncC A n s) ^ K =
        Ideal.Quotient.mk _ (Polynomial.map (algebraMap A (Localization.Away s)) q)
      rw [truncMap_truncC, mul_comm]
      have hpow : truncC (Localization.Away s) n (algebraMap A (Localization.Away s) s) ^ K =
          Ideal.Quotient.mk _ (Polynomial.C (algebraMap A (Localization.Away s) s ^ K)) := by
        simp only [truncC, RingHom.comp_apply, ← map_pow]
      rw [hpow]
      symm
      change Ideal.Quotient.mk _ (Polynomial.map (algebraMap A (Localization.Away s)) q) =
        Ideal.Quotient.mk _ (Polynomial.C (algebraMap A (Localization.Away s) s ^ K) * p)
      rw [Ideal.Quotient.eq, mem_span_X_pow_iff]
      intro j hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_mul]
      have hqj : q.coeff j = s ^ (K - kj ⟨j, hj⟩) * aj ⟨j, hj⟩ := by
        dsimp only [q]
        rw [finset_sum_coeff, Finset.sum_eq_single ⟨j, hj⟩]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp
        · intro l _ hlj
          have hne : j ≠ l.val := fun h ↦ hlj (Fin.ext h.symm)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hqj, map_mul, map_pow, ← haj ⟨j, hj⟩, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ (⟨j, hj⟩ : Fin (n + 1)))), sub_self]
  · intro x y hxy
    induction x using Quotient.inductionOn with
    | h p =>
      induction y using Quotient.inductionOn with
      | h q =>
        have hmem : Polynomial.map (algebraMap A (Localization.Away s)) (p - q) ∈
            Ideal.span {(Polynomial.X : (Localization.Away s)[X]) ^ (n + 1)} := by
          rw [Polynomial.map_sub]; exact Ideal.Quotient.eq.mp hxy
        have hcoeff : ∀ j : Fin (n + 1),
            ∃ k : ℕ, s ^ k * (p - q).coeff j.val = 0 := fun j ↦ by
          have hc := (mem_span_X_pow_iff (n + 1) _).mp hmem j.val j.isLt
          rw [Polynomial.coeff_map] at hc
          obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s)
            (Localization.Away s) _).mp hc
          exact ⟨k, hk⟩
        choose kj hkj using hcoeff
        let K : ℕ := Finset.univ.sup kj
        refine ⟨K, ?_⟩
        rw [show truncC A n s ^ K = Ideal.Quotient.mk _ (Polynomial.C (s ^ K)) by
          simp only [truncC, RingHom.comp_apply, ← map_pow]]
        change Ideal.Quotient.mk _ (Polynomial.C (s ^ K) * p) =
          Ideal.Quotient.mk _ (Polynomial.C (s ^ K) * q)
        rw [Ideal.Quotient.eq, ← mul_sub, mem_span_X_pow_iff]
        intro j hj
        have hle : kj ⟨j, hj⟩ ≤ K := Finset.le_sup (Finset.mem_univ (⟨j, hj⟩ : Fin (n + 1)))
        rw [Polynomial.coeff_C_mul, ← Nat.sub_add_cancel hle, pow_add, mul_assoc,
          hkj ⟨j, hj⟩, mul_zero]

end TruncatedPolynomialLift

section ArtinianObstruction

/-- A Koszul-acyclic flat lift of an ideal `I₀ ⊆ A` to `TruncPoly A n` is an ideal generated by
lifts of a `HasKoszulSyzygies` generating tuple of `I₀`. -/
def IsKoszulLift {A : Type*} [CommRing A] (I₀ : Ideal A) (n : ℕ) (I : Ideal (TruncPoly A n)) :
    Prop :=
  ∃ (m : ℕ) (h₀ : Fin m → A) (h : Fin m → TruncPoly A n),
    HasKoszulSyzygies h₀ ∧ Ideal.span (Set.range h₀) = I₀ ∧
      (∀ j, truncToBase A n (h j) = h₀ j) ∧ Ideal.span (Set.range h) = I

/-- Functoriality of `IsKoszulLift` under localization from a regular sequence. -/
theorem IsKoszulLift.localization {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (S : Submonoid A) [IsLocalization S B] {I₀ : Ideal A} {n : ℕ} {I : Ideal (TruncPoly A n)}
    (hI : ∃ (m : ℕ) (h₀ : Fin m → A) (h : Fin m → TruncPoly A n),
      IsRegSeq h₀ ∧ Ideal.span (Set.range h₀) = I₀ ∧
        (∀ j, truncToBase A n (h j) = h₀ j) ∧ Ideal.span (Set.range h) = I) :
    IsKoszulLift (Ideal.map (algebraMap A B) I₀) n
      (Ideal.map (truncMap (algebraMap A B) n) I) := by
  rcases hI with ⟨m, h₀, h, hreg, hspan0, hlift, hspan⟩
  refine ⟨m, algebraMap A B ∘ h₀, truncMap (algebraMap A B) n ∘ h,
    (hreg.localization S).hasKoszulSyzygies, ?_, ?_, ?_⟩
  · rw [← hspan0, Ideal.map_span, Set.range_comp]
  · intro j; rw [Function.comp_apply, Function.comp_apply, truncToBase_truncMap, hlift j]
  · rw [← hspan, Ideal.map_span, Set.range_comp]

/-- If `I` is a Koszul lift of `I₀` to `TruncPoly A (n + 1)`, then `ε ^ (n + 1) * a ∈ I` iff
`a ∈ I₀`. -/
theorem IsKoszulLift.eps_pow_mul_mem_iff {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I : Ideal (TruncPoly A (n + 1))} (hI : IsKoszulLift I₀ (n + 1) I) (a : A) :
    truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) a ∈ I ↔ a ∈ I₀ := by
  rcases hI with ⟨m, h₀, h, hkosz, rfl, hlift, rfl⟩
  refine ⟨truncPoly_flat_exact hkosz n h hlift a, fun ha ↦ ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  rw [← hc, map_sum, Finset.mul_sum]
  refine Ideal.sum_mem _ fun j _ ↦ ?_
  have hterm : truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) (c j * h₀ j) =
      (truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) (c j)) * h j := by
    symm
    rw [mul_assoc, truncEps_pow_mul_eq_truncToBase n (truncC A (n + 1) (c j) * h j),
      map_mul, truncToBase_truncC, hlift j]
  rw [hterm]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- If `I` is a Koszul lift of `I₀` to `TruncPoly A n`, then `truncToBase A n` maps `I` onto
`I₀`. -/
theorem IsKoszulLift.map_truncToBase {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I : Ideal (TruncPoly A n)} (hI : IsKoszulLift I₀ n I) :
    Ideal.map (truncToBase A n) I = I₀ := by
  rcases hI with ⟨m, h₀, h, _, rfl, hlift, rfl⟩
  rw [Ideal.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_range]
  exact ⟨fun ⟨_, ⟨j, rfl⟩, hzj⟩ ↦ ⟨j, hzj ▸ (hlift j).symm⟩,
    fun ⟨j, hzj⟩ ↦ ⟨h j, ⟨j, rfl⟩, hzj ▸ hlift j⟩⟩

/-- Short exact sequence on quotients: for an ideal `I ⊆ TruncPoly A (n + 1)` with reduction
`Ī = Ideal.map (truncProj A n) I`, the quotient map
`TruncPoly A (n + 1) ⧸ I →+* TruncPoly A n ⧸ Ī` has kernel consisting precisely of classes
`Ideal.Quotient.mk I (ε ^ (n + 1) * truncC a)`. -/
theorem truncProj_quotient_ker {A : Type*} [CommRing A] {n : ℕ}
    (I : Ideal (TruncPoly A (n + 1))) (x : TruncPoly A (n + 1) ⧸ I) :
    Ideal.quotientMap (Ideal.map (truncProj A n) I) (truncProj A n) Ideal.le_comap_map x = 0 ↔
      ∃ a : A, x = Ideal.Quotient.mk I (truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) a) := by
  induction x using Quotient.inductionOn with
  | h f =>
    change Ideal.Quotient.mk (Ideal.map (truncProj A n) I) (truncProj A n f) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hf
      obtain ⟨g, hgI, hgf⟩ :=
        (Ideal.mem_map_iff_of_surjective _ (truncProj_surjective A n)).mp hf
      obtain ⟨a, ha⟩ := (truncProj_eq_zero_iff n (f - g)).mp (by rw [map_sub, hgf, sub_self])
      refine ⟨a, Ideal.Quotient.eq.mpr ?_⟩
      rw [show f - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) a = g by rw [← ha]; ring]
      exact hgI
    · rintro ⟨a, ha⟩
      have hdiff : f - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) a ∈ I :=
        Ideal.Quotient.eq.mp ha
      have hmap := Ideal.mem_map_of_mem (truncProj A n) hdiff
      have h0 : truncEps A n ^ (n + 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simpa [h0] using hmap

/-- Coordinate-free normal module isomorphism: if `h₀ : Fin m → A` has `HasKoszulSyzygies` and
generates `I₀`, then evaluation on `h₀` gives an `A`-linear equivalence
`(I₀ →ₗ[A] (A ⧸ I₀)) ≃ₗ[A] (Fin m → (A ⧸ I₀))`. -/
noncomputable def normalEquivOfKoszul {A : Type*} [CommRing A] {m : ℕ} (h₀ : Fin m → A)
    (hkosz : HasKoszulSyzygies h₀) :
    (Ideal.span (Set.range h₀) →ₗ[A] (A ⧸ Ideal.span (Set.range h₀))) ≃ₗ[A]
      (Fin m → (A ⧸ Ideal.span (Set.range h₀))) := by
  classical
  let I₀ : Ideal A := Ideal.span (Set.range h₀)
  refine LinearEquiv.ofBijective
    { toFun := fun φ j ↦ φ ⟨h₀ j, Ideal.subset_span ⟨j, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } ⟨?_, ?_⟩
  · intro φ₁ φ₂ hφ
    ext x
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp x.2
    have hx : x = ∑ j : Fin m, c j • (⟨h₀ j, Ideal.subset_span ⟨j, rfl⟩⟩ : I₀) :=
      Subtype.ext (by simpa [smul_eq_mul] using hc.symm)
    rw [hx, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hj : φ₁ ⟨h₀ j, Ideal.subset_span ⟨j, rfl⟩⟩ = φ₂ ⟨h₀ j, Ideal.subset_span ⟨j, rfl⟩⟩ :=
        congrFun hφ j
      rw [LinearMap.map_smul, LinearMap.map_smul, hj]
  · intro v
    have hcoeff : ∀ x : I₀, ∃ c : Fin m → A, ∑ j : Fin m, c j * h₀ j = x.1 :=
      fun x ↦ Ideal.mem_span_range_iff_exists_fun.mp x.2
    choose c hc using hcoeff
    have hwd : ∀ (c₁ c₂ : Fin m → A),
        (∑ j : Fin m, c₁ j * h₀ j) = ∑ j : Fin m, c₂ j * h₀ j →
        (∑ j : Fin m, c₁ j • v j) = ∑ j : Fin m, c₂ j • v j := fun c₁ c₂ hsum ↦ by
      have h0 : ∑ j : Fin m, (c₁ j - c₂ j) * h₀ j = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib, hsum, sub_self]
      obtain ⟨M, _, _, hM_eq⟩ := hkosz _ h0
      apply sub_eq_zero.mp
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← sub_smul, hM_eq j]
      have hmem : (∑ i : Fin m, M i j * h₀ i) ∈ I₀ :=
        Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul]
    let φ : I₀ →ₗ[A] (A ⧸ I₀) :=
      { toFun := fun x ↦ ∑ j : Fin m, c x j • v j
        map_add' := fun x y ↦ by
          rw [← Finset.sum_add_distrib]
          have hadd : ∑ j : Fin m, (c x j + c y j) • v j =
              ∑ j : Fin m, (c x j • v j + c y j • v j) :=
            Finset.sum_congr rfl fun j _ ↦ add_smul _ _ _
          rw [← hadd]
          exact hwd (c (x + y)) (fun j ↦ c x j + c y j) (by
            simp only [add_mul, Finset.sum_add_distrib, hc]; rfl)
        map_smul' := fun a x ↦ by
          simp only [RingHom.id_apply]
          rw [Finset.smul_sum]
          have hsmul : ∑ j : Fin m, (a * c x j) • v j = ∑ j : Fin m, a • (c x j • v j) :=
            Finset.sum_congr rfl fun j _ ↦ mul_smul _ _ _
          rw [← hsmul]
          exact hwd (c (a • x)) (fun j ↦ a * c x j) (by
            simp only [mul_assoc, ← Finset.mul_sum, hc]; rfl) }
    refine ⟨φ, funext fun j ↦ ?_⟩
    have hdelta : ∑ i : Fin m, (if i = j then (1 : A) else 0) * h₀ i = h₀ j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have h := hwd (c ⟨h₀ j, Ideal.subset_span ⟨j, rfl⟩⟩)
      (fun i ↦ if i = j then (1 : A) else 0) (by rw [hc, hdelta])
    simpa [φ] using h

/-- **Canonical normal-bundle difference** between two Koszul lifts `I, I'` of `I₀` to
`TruncPoly A (n + 1)` that agree modulo `ε ^ (n + 1)`: returns the unique `A`-linear map
`φ : I₀ →ₗ[A] (A ⧸ I₀)` such that for every `g ∈ I'` with base reduction `g₀`,
`g - ε ^ (n + 1) * d ∈ I` iff `Ideal.Quotient.mk I₀ d = φ ⟨g₀, _⟩`. -/
theorem exists_unique_normalDiff {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I I' : Ideal (TruncPoly A (n + 1))} (hI : IsKoszulLift I₀ (n + 1) I)
    (hI' : IsKoszulLift I₀ (n + 1) I')
    (hagree : Ideal.map (truncProj A n) I = Ideal.map (truncProj A n) I') :
    ∃! φ : I₀ →ₗ[A] (A ⧸ I₀),
      ∀ (g : TruncPoly A (n + 1)) (hg : g ∈ I') (d : A),
        Ideal.Quotient.mk I₀ d =
          φ ⟨truncToBase A (n + 1) g, hI'.map_truncToBase ▸ Ideal.mem_map_of_mem _ hg⟩ ↔
        g - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d ∈ I := by
  classical
  have hex : ∀ g ∈ I',
      ∃ d : A, g - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d ∈ I := by
    intro g hg
    have hmem : truncProj A n g ∈ Ideal.map (truncProj A n) I :=
      hagree.symm ▸ Ideal.mem_map_of_mem _ hg
    obtain ⟨f, hfI, hfg⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (truncProj_surjective A n)).mp hmem
    obtain ⟨d, hd⟩ := (truncProj_eq_zero_iff n (g - f)).mp (by rw [map_sub, hfg, sub_self])
    refine ⟨d, ?_⟩
    rw [show g - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d = f by rw [← hd]; ring]
    exact hfI
  have huniq : ∀ (g₁ g₂ : TruncPoly A (n + 1)), g₁ ∈ I' → g₂ ∈ I' → ∀ (d₁ d₂ : A),
      truncToBase A (n + 1) g₁ = truncToBase A (n + 1) g₂ →
      g₁ - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d₁ ∈ I →
      g₂ - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d₂ ∈ I →
      Ideal.Quotient.mk I₀ d₁ = Ideal.Quotient.mk I₀ d₂ := by
    intro g₁ g₂ hg₁ hg₂ d₁ d₂ hbase h1 h2
    suffices hker0 : ∀ g ∈ I', truncToBase A (n + 1) g = 0 → g ∈ I by
      have hdiff_in : g₁ - g₂ ∈ I := hker0 (g₁ - g₂) (Ideal.sub_mem I' hg₁ hg₂)
        (by rw [map_sub, hbase, sub_self])
      have heps : truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) (d₁ - d₂) ∈ I := by
        rw [map_sub, mul_sub]
        have hsum : truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d₁ -
            truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d₂ =
            ((g₁ - g₂) - (g₁ - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d₁)) +
              (g₂ - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d₂) := by ring
        rw [hsum]
        exact Ideal.add_mem I (Ideal.sub_mem I hdiff_in h1) h2
      exact Ideal.Quotient.eq.mpr ((hI.eps_pow_mul_mem_iff (d₁ - d₂)).mp heps)
    intro g hg hg0
    rcases hI' with ⟨m, h₀', h', hkosz', hspan0', hlift', hspan'⟩
    rw [← hspan', Ideal.mem_span_range_iff_exists_fun] at hg
    obtain ⟨c, hc⟩ := hg
    have hsyz : ∑ j : Fin m, truncToBase A (n + 1) (c j) * h₀' j = 0 := by
      rw [← hg0, ← hc, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, hlift' j]
    obtain ⟨M, hM_skew, hM_diag, hM_eq⟩ := hkosz' _ hsyz
    have hdiv : ∀ j, ∃ e : TruncPoly A (n + 1),
        c j - ∑ i : Fin m, truncC A (n + 1) (M i j) * h' i =
          truncEps A (n + 1) * e := fun j ↦ by
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
        (c j - ∑ i : Fin m, truncC A (n + 1) (M i j) * h' i)
      have hp0 : p.coeff 0 = 0 := by
        have h0 : truncToBase A (n + 1) (Ideal.Quotient.mk _ p) = 0 := by
          rw [hp, map_sub, map_sum]
          simp only [map_mul, truncToBase_truncC, hlift']
          rw [hM_eq j, sub_self]
        exact (Polynomial.coeff_zero_eq_eval_zero p).trans h0
      rcases Polynomial.X_dvd_iff.mpr hp0 with ⟨q, rfl⟩
      exact ⟨Ideal.Quotient.mk _ q, by rw [← hp]; rfl⟩
    choose e he using hdiv
    have hskew :
        ∑ j : Fin m, (∑ i : Fin m, truncC A (n + 1) (M i j) * h' i) * h' j = 0 :=
      skew_double_sum_eq_zero (fun i j ↦ truncC A (n + 1) (M i j))
        (fun i j ↦ by rw [hM_skew i j, map_neg])
        (fun i ↦ by rw [hM_diag i, map_zero]) h'
    have hg_eq : g = ∑ j : Fin m, e j * (truncEps A (n + 1) * h' j) := by
      rw [← hc]
      calc ∑ j : Fin m, c j * h' j
          = (∑ j : Fin m, c j * h' j) -
              ∑ j : Fin m, (∑ i : Fin m, truncC A (n + 1) (M i j) * h' i) * h' j := by
            rw [hskew, sub_zero]
        _ = ∑ j : Fin m, (c j - ∑ i : Fin m, truncC A (n + 1) (M i j) * h' i) * h' j := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin m, (truncEps A (n + 1) * e j) * h' j := by simp_rw [he]
        _ = ∑ j : Fin m, e j * (truncEps A (n + 1) * h' j) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hg_eq]
    refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ ?_
    obtain ⟨dj, hdj⟩ := hex (h' j) (hspan' ▸ Ideal.subset_span ⟨j, rfl⟩)
    have heps0 : truncEps A (n + 1) * (truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) dj) = 0 := by
      rw [← mul_assoc, ← pow_succ']
      have h0 : truncEps A (n + 1) ^ (n + 2) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, zero_mul]
    rw [show truncEps A (n + 1) * h' j =
      truncEps A (n + 1) * (h' j - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) dj) by
      rw [mul_sub, heps0, sub_zero]]
    exact Ideal.mul_mem_left _ _ hdj
  have hlift_el : ∀ x : I₀,
      ∃ g : TruncPoly A (n + 1), g ∈ I' ∧ truncToBase A (n + 1) g = x.1 := fun x ↦ by
    have hx : x.1 ∈ Ideal.map (truncToBase A (n + 1)) I' := hI'.map_truncToBase.symm ▸ x.2
    have hsurj : Function.Surjective (truncToBase A (n + 1)) :=
      fun a ↦ ⟨truncC A (n + 1) a, truncToBase_truncC (n + 1) a⟩
    exact (Ideal.mem_map_iff_of_surjective _ hsurj).mp hx
  choose gl hgl_mem hgl_base using hlift_el
  choose dl hdl using fun x : I₀ ↦ hex (gl x) (hgl_mem x)
  let φ : I₀ →ₗ[A] (A ⧸ I₀) :=
    { toFun := fun x ↦ Ideal.Quotient.mk I₀ (dl x)
      map_add' := fun x y ↦ by
        rw [← map_add]
        exact huniq (gl (x + y)) (gl x + gl y) (hgl_mem _)
          (Ideal.add_mem I' (hgl_mem x) (hgl_mem y)) (dl (x + y)) (dl x + dl y)
          (by rw [hgl_base, map_add, hgl_base, hgl_base]; rfl) (hdl (x + y))
          (by
            have hadd := Ideal.add_mem I (hdl x) (hdl y)
            convert hadd using 1
            rw [map_add]; ring)
      map_smul' := fun a x ↦ by
        change Ideal.Quotient.mk I₀ (dl (a • x)) = a • Ideal.Quotient.mk I₀ (dl x)
        rw [Algebra.smul_def]
        change Ideal.Quotient.mk I₀ (dl (a • x)) = Ideal.Quotient.mk I₀ (a * dl x)
        exact huniq (gl (a • x)) (truncC A (n + 1) a * gl x) (hgl_mem _)
          (Ideal.mul_mem_left I' _ (hgl_mem x)) (dl (a • x)) (a * dl x)
          (by rw [hgl_base, map_mul, truncToBase_truncC, hgl_base]; rfl) (hdl (a • x))
          (by
            have hmul := Ideal.mul_mem_left I (truncC A (n + 1) a) (hdl x)
            convert hmul using 1
            rw [map_mul]; ring) }
  have hspec : ∀ (g : TruncPoly A (n + 1)) (hg : g ∈ I') (d : A),
      Ideal.Quotient.mk I₀ d =
        φ ⟨truncToBase A (n + 1) g, hI'.map_truncToBase ▸ Ideal.mem_map_of_mem _ hg⟩ ↔
      g - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d ∈ I := by
    intro g hg d
    let x : I₀ := ⟨truncToBase A (n + 1) g, hI'.map_truncToBase ▸ Ideal.mem_map_of_mem _ hg⟩
    constructor
    · intro hmk
      obtain ⟨d₀, hd₀⟩ := hex g hg
      have heq : Ideal.Quotient.mk I₀ d₀ = Ideal.Quotient.mk I₀ (dl x) :=
        huniq g (gl x) hg (hgl_mem x) d₀ (dl x) (hgl_base x).symm hd₀ (hdl x)
      have hdd₀ : d - d₀ ∈ I₀ := Ideal.Quotient.eq.mp (hmk.trans heq.symm)
      have heps : truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) (d - d₀) ∈ I :=
        (hI.eps_pow_mul_mem_iff (d - d₀)).mpr hdd₀
      rw [show g - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d =
        (g - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d₀) -
          truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) (d - d₀) by
        rw [map_sub, mul_sub]; ring]
      exact Ideal.sub_mem I hd₀ heps
    · intro hmem
      exact huniq g (gl x) hg (hgl_mem x) d (dl x) (hgl_base x).symm hmem (hdl x)
  refine ⟨φ, hspec, fun ψ hψ ↦ ?_⟩
  ext x
  have hx_eq :
      (⟨truncToBase A (n + 1) (gl x),
        hI'.map_truncToBase ▸ Ideal.mem_map_of_mem _ (hgl_mem x)⟩ : I₀) = x :=
    Subtype.ext (hgl_base x)
  rw [← hx_eq, ← (hψ (gl x) (hgl_mem x) (dl x)).mpr (hdl x),
    (hspec (gl x) (hgl_mem x) (dl x)).mpr (hdl x)]

/-- Canonical normal-bundle difference between two Koszul lifts `I, I'` agreeing mod `ε^(n+1)`. -/
noncomputable def normalDiff {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I I' : Ideal (TruncPoly A (n + 1))} (hI : IsKoszulLift I₀ (n + 1) I)
    (hI' : IsKoszulLift I₀ (n + 1) I')
    (hagree : Ideal.map (truncProj A n) I = Ideal.map (truncProj A n) I') :
    I₀ →ₗ[A] (A ⧸ I₀) :=
  (exists_unique_normalDiff hI hI' hagree).choose

theorem normalDiff_spec {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I I' : Ideal (TruncPoly A (n + 1))} (hI : IsKoszulLift I₀ (n + 1) I)
    (hI' : IsKoszulLift I₀ (n + 1) I')
    (hagree : Ideal.map (truncProj A n) I = Ideal.map (truncProj A n) I')
    (g : TruncPoly A (n + 1)) (hg : g ∈ I') (d : A) :
    Ideal.Quotient.mk I₀ d =
      normalDiff hI hI' hagree
        ⟨truncToBase A (n + 1) g, hI'.map_truncToBase ▸ Ideal.mem_map_of_mem _ hg⟩ ↔
    g - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d ∈ I :=
  (exists_unique_normalDiff hI hI' hagree).choose_spec.1 g hg d

/-- **Cocycle identity** for `normalDiff`. -/
theorem normalDiff_add {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I₁ I₂ I₃ : Ideal (TruncPoly A (n + 1))}
    (h₁ : IsKoszulLift I₀ (n + 1) I₁) (h₂ : IsKoszulLift I₀ (n + 1) I₂)
    (h₃ : IsKoszulLift I₀ (n + 1) I₃)
    (h12 : Ideal.map (truncProj A n) I₁ = Ideal.map (truncProj A n) I₂)
    (h23 : Ideal.map (truncProj A n) I₂ = Ideal.map (truncProj A n) I₃) :
    normalDiff h₁ h₂ h12 + normalDiff h₂ h₃ h23 = normalDiff h₁ h₃ (h12.trans h23) := by
  refine (exists_unique_normalDiff h₁ h₃ (h12.trans h23)).choose_spec.2
    (normalDiff h₁ h₂ h12 + normalDiff h₂ h₃ h23) (fun g hg d ↦ ?_)
  let x : I₀ := ⟨truncToBase A (n + 1) g, h₃.map_truncToBase ▸ Ideal.mem_map_of_mem _ hg⟩
  obtain ⟨d₂₃, hd₂₃⟩ := Ideal.Quotient.mk_surjective (normalDiff h₂ h₃ h23 x)
  have hg₂ : g - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d₂₃ ∈ I₂ :=
    (normalDiff_spec h₂ h₃ h23 g hg d₂₃).mp hd₂₃
  have hg₂_base : truncToBase A (n + 1)
      (g - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d₂₃) = x.1 := by
    simp [x, zero_pow (Nat.succ_ne_zero n)]
  have hx₂ :
      (⟨truncToBase A (n + 1) (g - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d₂₃),
        h₂.map_truncToBase ▸ Ideal.mem_map_of_mem _ hg₂⟩ : I₀) = x := Subtype.ext hg₂_base
  have hiff := normalDiff_spec h₁ h₂ h12 _ hg₂ (d - d₂₃)
  rw [hx₂] at hiff
  constructor
  · intro hmk
    have hmk' : Ideal.Quotient.mk I₀ (d - d₂₃) = normalDiff h₁ h₂ h12 x := by
      rw [map_sub, hmk, hd₂₃, LinearMap.add_apply, add_sub_cancel_right]
    simpa [map_sub, mul_sub, sub_sub, add_comm] using hiff.mp hmk'
  · intro hmem
    have hmem' : (g - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d₂₃) -
        truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) (d - d₂₃) ∈ I₁ := by
      simpa [map_sub, mul_sub, sub_sub, add_comm] using hmem
    have hmk' := hiff.mpr hmem'
    rw [map_sub] at hmk'
    rw [LinearMap.add_apply, ← hmk', ← hd₂₃, sub_add_cancel]

/-- **Functoriality of `normalDiff`** under a ring homomorphism `f : A →+* B`. -/
theorem normalDiff_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {I₀ : Ideal A} {n : ℕ} {I I' : Ideal (TruncPoly A (n + 1))}
    (hI : IsKoszulLift I₀ (n + 1) I) (hI' : IsKoszulLift I₀ (n + 1) I')
    (hagree : Ideal.map (truncProj A n) I = Ideal.map (truncProj A n) I')
    (hIB : IsKoszulLift (Ideal.map f I₀) (n + 1) (Ideal.map (truncMap f (n + 1)) I))
    (hI'B : IsKoszulLift (Ideal.map f I₀) (n + 1) (Ideal.map (truncMap f (n + 1)) I'))
    (hagreeB : Ideal.map (truncProj B n) (Ideal.map (truncMap f (n + 1)) I) =
      Ideal.map (truncProj B n) (Ideal.map (truncMap f (n + 1)) I'))
    (x : I₀) :
    normalDiff hIB hI'B hagreeB ⟨f x.1, Ideal.mem_map_of_mem f x.2⟩ =
      Ideal.quotientMap (Ideal.map f I₀) f Ideal.le_comap_map (normalDiff hI hI' hagree x) := by
  have hx : x.1 ∈ Ideal.map (truncToBase A (n + 1)) I' := hI'.map_truncToBase.symm ▸ x.2
  have hsurj : Function.Surjective (truncToBase A (n + 1)) :=
    fun a ↦ ⟨truncC A (n + 1) a, truncToBase_truncC (n + 1) a⟩
  obtain ⟨g, hgI', hgx⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hx
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (normalDiff hI hI' hagree x)
  have hx_eq :
      (⟨truncToBase A (n + 1) g, hI'.map_truncToBase ▸ Ideal.mem_map_of_mem _ hgI'⟩ : I₀) = x :=
    Subtype.ext hgx
  have hsub : g - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) d ∈ I :=
    (normalDiff_spec hI hI' hagree g hgI' d).mp (hx_eq.symm ▸ hd)
  have hsubB : truncMap f (n + 1) g -
      truncEps B (n + 1) ^ (n + 1) * truncC B (n + 1) (f d) ∈
      Ideal.map (truncMap f (n + 1)) I := by
    have := Ideal.mem_map_of_mem (truncMap f (n + 1)) hsub
    simpa [map_sub, map_mul, map_pow] using this
  have hspecB := (normalDiff_spec hIB hI'B hagreeB (truncMap f (n + 1) g)
    (Ideal.mem_map_of_mem _ hgI') (f d)).mpr hsubB
  have hbaseB : truncToBase B (n + 1) (truncMap f (n + 1) g) = f x.1 := by
    rw [truncToBase_truncMap, hgx]
  have hxB :
      (⟨truncToBase B (n + 1) (truncMap f (n + 1) g),
        hI'B.map_truncToBase ▸ Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hgI')⟩ :
        Ideal.map f I₀) = ⟨f x.1, Ideal.mem_map_of_mem f x.2⟩ := Subtype.ext hbaseB
  rw [hxB] at hspecB
  rw [← hspecB, ← hd]
  rfl

/-- **Equality criterion**: two Koszul lifts agreeing mod `ε^(n+1)` are equal iff
`normalDiff = 0`. -/
theorem eq_of_normalDiff_eq_zero {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I I' : Ideal (TruncPoly A (n + 1))} (hI : IsKoszulLift I₀ (n + 1) I)
    (hI' : IsKoszulLift I₀ (n + 1) I')
    (hagree : Ideal.map (truncProj A n) I = Ideal.map (truncProj A n) I')
    (h0 : normalDiff hI hI' hagree = 0) : I = I' := by
  have hle : ∀ {J J' : Ideal (TruncPoly A (n + 1))} (hJ : IsKoszulLift I₀ (n + 1) J)
      (hJ' : IsKoszulLift I₀ (n + 1) J')
      (ha : Ideal.map (truncProj A n) J = Ideal.map (truncProj A n) J'),
      normalDiff hJ hJ' ha = 0 → J' ≤ J := fun hJ hJ' ha hzero g hg ↦ by
    have hmem := (normalDiff_spec hJ hJ' ha g hg 0).mp (by simp [hzero])
    simpa using hmem
  have hrev : normalDiff hI' hI hagree.symm = 0 := by
    have hself : normalDiff hI hI rfl = 0 := by
      symm
      refine (exists_unique_normalDiff hI hI rfl).choose_spec.2 0 fun g hg d ↦ ?_
      simp only [LinearMap.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · intro hd; exact Ideal.sub_mem I hg ((hI.eps_pow_mul_mem_iff d).mpr hd)
      · intro hsub
        exact (hI.eps_pow_mul_mem_iff d).mp (by simpa using Ideal.sub_mem I hg hsub)
    have hsum := normalDiff_add hI hI' hI hagree hagree.symm
    rw [h0, zero_add, hself] at hsum
    exact hsum
  exact le_antisymm (hle hI' hI hagree.symm hrev) (hle hI hI' hagree h0)

/-- **Shifting a Koszul lift** by any `τ : I₀ →ₗ[A] (A ⧸ I₀)` produces a new Koszul lift with
the same reduction mod `ε^(n+1)` and `normalDiff = τ`. -/
theorem exists_shift_koszulLift {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I : Ideal (TruncPoly A (n + 1))} (hI : IsKoszulLift I₀ (n + 1) I)
    (τ : I₀ →ₗ[A] (A ⧸ I₀)) :
    ∃ (I' : Ideal (TruncPoly A (n + 1))) (hI' : IsKoszulLift I₀ (n + 1) I')
      (hagree : Ideal.map (truncProj A n) I = Ideal.map (truncProj A n) I'),
      normalDiff hI hI' hagree = τ := by
  classical
  rcases hI with ⟨m, h₀, h, hkosz, hspan0, hlift, hspan⟩
  have hI_copy : IsKoszulLift I₀ (n + 1) I := ⟨m, h₀, h, hkosz, hspan0, hlift, hspan⟩
  choose t ht using fun j : Fin m ↦
    Ideal.Quotient.mk_surjective (τ ⟨h₀ j, hspan0 ▸ Ideal.subset_span ⟨j, rfl⟩⟩)
  let h' : Fin m → TruncPoly A (n + 1) :=
    fun j ↦ h j + truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) (t j)
  let I' : Ideal (TruncPoly A (n + 1)) := Ideal.span (Set.range h')
  have hI' : IsKoszulLift I₀ (n + 1) I' :=
    ⟨m, h₀, h', hkosz, hspan0,
      fun j ↦ by simp [h', hlift j, zero_pow (Nat.succ_ne_zero n)], rfl⟩
  have hproj_eq : ∀ j, truncProj A n (h' j) = truncProj A n (h j) := fun j ↦ by
    have h0 : truncEps A n ^ (n + 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp [h', h0]
  have hagree : Ideal.map (truncProj A n) I = Ideal.map (truncProj A n) I' := by
    rw [← hspan, Ideal.map_span, Ideal.map_span]
    congr 1; ext z; simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨j, rfl⟩, hzj⟩ ↦ ⟨h' j, ⟨j, rfl⟩, (hproj_eq j).trans hzj⟩,
      fun ⟨_, ⟨j, rfl⟩, hzj⟩ ↦ ⟨h j, ⟨j, rfl⟩, (hproj_eq j).symm.trans hzj⟩⟩
  refine ⟨I', hI', hagree, ?_⟩
  ext x
  have hx : x.1 ∈ Ideal.span (Set.range h₀) := by rw [hspan0]; exact x.2
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  have hx_eq :
      x = ∑ j : Fin m, c j • (⟨h₀ j, hspan0 ▸ Ideal.subset_span ⟨j, rfl⟩⟩ : I₀) :=
    Subtype.ext (by rw [Submodule.coe_sum]; simpa [smul_eq_mul] using hc.symm)
  rw [hx_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smul, LinearMap.map_smul]
  congr 1
  have hj_mem : h' j ∈ I' := Ideal.subset_span ⟨j, rfl⟩
  have hj_base : truncToBase A (n + 1) (h' j) = h₀ j := by
    simp [h', hlift j, zero_pow (Nat.succ_ne_zero n)]
  have hsub : h' j - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) (t j) ∈ I := by
    rw [show h' j - truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) (t j) = h j by simp [h']]
    exact hspan ▸ Ideal.subset_span ⟨j, rfl⟩
  have hspec := (normalDiff_spec hI_copy hI' hagree (h' j) hj_mem (t j)).mpr hsub
  have heq_sub : (⟨truncToBase A (n + 1) (h' j),
      hI'.map_truncToBase ▸ Ideal.mem_map_of_mem _ hj_mem⟩ : I₀) =
      ⟨h₀ j, hspan0 ▸ Ideal.subset_span ⟨j, rfl⟩⟩ := Subtype.ext hj_base
  rw [heq_sub] at hspec
  exact hspec.symm.trans (ht j)

end ArtinianObstruction

end AlgebraicGeometry
