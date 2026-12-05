module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneApproxRoot
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneDiskMatrix
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PolynomialLuroth
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.AlgebraTower

/-!
# Sathaye Disk Tower and Mixed-Radix Infrastructure

This module builds the core tower structures and basis theorems for Sathaye's degree divisibility
theorem in `PlaneDiskRigidity.lean`:
1. Non-dependent mixed-radix combinatorics (`towerDeg`, `towerExp`, `towerDigit`, `monomProd`,
   and the exponent inequality `sum_towerDigit_mul_towerExp_le`).
2. `DvrPlaneRing` and `DiskTower`: the inductive tower `(Z_0, ..., Z_t)` in `A ⊆ K[X][Y]` with
   monic polynomials `Q_j = π^{R_j} Z_j ∈ V[X][Y]`, residue subalgebras `C_j ⊆ κ[X]`, and
   intermediate fields `K_j ⊆ RatFunc κ`.
3. `exists_monic_lift_of_pow_eq`: approximate-root extraction of a `d`-th root in a char-0
   subring (used in both `exists_baseDiskTower` and the induction step).
4. `Q_props`, `Z_natDegree`, `Z_leadingCoeff`, `towerSubalg_span`, `towerField_basis`, and
   `towerDeg_dvd_natDegree_f`.
-/

open scoped Polynomial

namespace Polynomial.PlaneFibration

/-! ### 1. Non-Dependent Mixed-Radix Combinatorics -/

/-- Cumulative degree product `D_j = ∏_{i < j} e_i`. -/
@[expose] public def towerDeg (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => e j * towerDeg e j

/-- Cumulative `π`-exponent `R_j` defined by `R_0 = 0`, `R_{j+1} = e_j * R_j + r_{j+1}`. -/
@[expose] public def towerExp (e r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => e j * towerExp e r j + r (j + 1)

/-- Mixed-radix `i`-th digit of `n` with radices `e`: `(n / D_i) % e_i`. -/
@[expose] public def towerDigit (e : ℕ → ℕ) (i n : ℕ) : ℕ :=
  (n / towerDeg e i) % e i

/-- Mixed-radix monomial product `∏_{i < t} (Z i) ^ (towerDigit e i n)`. -/
@[expose] public noncomputable def monomProd {R : Type*} [CommRing R]
    (e : ℕ → ℕ) (Z : ℕ → R)
    (t n : ℕ) : R :=
  ∏ i ∈ Finset.range t, (Z i) ^ (towerDigit e i n)

public theorem towerDeg_zero (e : ℕ → ℕ) : towerDeg e 0 = 1 := rfl

public theorem towerDeg_succ (e : ℕ → ℕ) (j : ℕ) :
    towerDeg e (j + 1) = e j * towerDeg e j := rfl

public theorem towerExp_zero (e r : ℕ → ℕ) : towerExp e r 0 = 0 := rfl

public theorem towerExp_succ (e r : ℕ → ℕ) (j : ℕ) :
    towerExp e r (j + 1) = e j * towerExp e r j + r (j + 1) := rfl

public theorem towerDigit_eq (e : ℕ → ℕ) (i n : ℕ) :
    towerDigit e i n = (n / towerDeg e i) % e i := rfl

public theorem monomProd_eq {R : Type*} [CommRing R] (e : ℕ → ℕ) (Z : ℕ → R) (t n : ℕ) :
    monomProd e Z t n = ∏ i ∈ Finset.range t, (Z i) ^ (towerDigit e i n) := rfl

public theorem towerDeg_pos {e : ℕ → ℕ} {t : ℕ} (he : ∀ i < t, 0 < e i) : 0 < towerDeg e t := by
  induction t with
  | zero => exact Nat.one_pos
  | succ j ih =>
    exact Nat.mul_pos (he j (Nat.lt_succ_self j)) (ih fun i hi ↦ he i (Nat.lt_succ_of_lt hi))

public theorem towerDeg_dvd_of_le (e : ℕ → ℕ) {i t : ℕ} (hit : i ≤ t) :
    towerDeg e i ∣ towerDeg e t := by
  induction t with
  | zero => rw [Nat.le_zero.mp hit]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hit with rfl | hlt
    · exact dvd_rfl
    · exact dvd_mul_of_dvd_right (ih (Nat.lt_succ_iff.mp hlt)) (e j)

public theorem towerDigit_lt {e : ℕ → ℕ} {i : ℕ} (he : 0 < e i) (n : ℕ) :
    towerDigit e i n < e i :=
  Nat.mod_lt _ he

public theorem towerDigit_add_mul_towerDeg_lt {e : ℕ → ℕ} {i t : ℕ} (hit : i < t)
    (he : ∀ j < t, 0 < e j) (n k : ℕ) :
    towerDigit e i (n + k * towerDeg e t) = towerDigit e i n := by
  have hDi_pos : 0 < towerDeg e i := towerDeg_pos fun j hj ↦ he j (lt_trans hj hit)
  have hdvd_succ : towerDeg e (i + 1) ∣ towerDeg e t :=
    towerDeg_dvd_of_le e (Nat.succ_le_of_lt hit)
  obtain ⟨q, hq⟩ := hdvd_succ
  have hmul : k * towerDeg e t = (k * e i * q) * towerDeg e i := by
    rw [hq, towerDeg]; ring
  simp only [towerDigit]
  rw [hmul, Nat.add_mul_div_right _ _ hDi_pos]
  have : k * e i * q = e i * (k * q) := by ring
  rw [this, Nat.add_mul_mod_self_left]

public theorem towerDigit_add_mul_towerDeg_eq {e : ℕ → ℕ} {t : ℕ} (he : ∀ j < t, 0 < e j)
    {n k : ℕ} (hn : n < towerDeg e t) (hk : k < e t) :
    towerDigit e t (n + k * towerDeg e t) = k := by
  have hDt_pos : 0 < towerDeg e t := towerDeg_pos he
  simp only [towerDigit]
  rw [Nat.add_mul_div_right _ _ hDt_pos, Nat.div_eq_of_lt hn, zero_add, Nat.mod_eq_of_lt hk]

public theorem monomProd_succ_add_mul {R : Type*} [CommRing R]
    {e : ℕ → ℕ} (Z : ℕ → R) {t : ℕ}
    (he : ∀ j < t, 0 < e j) {n k : ℕ} (hn : n < towerDeg e t) (hk : k < e t) :
    monomProd e Z (t + 1) (n + k * towerDeg e t) = monomProd e Z t n * (Z t) ^ k := by
  simp only [monomProd, Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [towerDigit_add_mul_towerDeg_lt (Finset.mem_range.mp hi) he]
  · rw [towerDigit_add_mul_towerDeg_eq he hn hk]

public theorem monomProd_zero_eq_one {R : Type*} [CommRing R]
    (e : ℕ → ℕ) (Z : ℕ → R) (t : ℕ) :
    monomProd e Z t 0 = 1 := by
  simp [monomProd, towerDigit]

public theorem map_monomProd {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (e : ℕ → ℕ)
    (Z : ℕ → R) (t n : ℕ) :
    φ (monomProd e Z t n) = monomProd e (fun i ↦ φ (Z i)) t n := by
  simp only [monomProd, map_prod, map_pow]

public theorem sum_towerDigit_mul_towerDeg {e : ℕ → ℕ} {t : ℕ} (he : ∀ i < t, 0 < e i)
    {n : ℕ} (hn : n < towerDeg e t) :
    ∑ i ∈ Finset.range t, towerDigit e i n * towerDeg e i = n := by
  induction t generalizing n with
  | zero =>
    simp only [towerDeg] at hn
    simp only [Finset.range_zero, Finset.sum_empty]
    omega
  | succ j ih =>
    have hej : ∀ i < j, 0 < e i := fun i hi ↦ he i (Nat.lt_succ_of_lt hi)
    have hDj : 0 < towerDeg e j := towerDeg_pos hej
    set r := n % towerDeg e j
    set q := n / towerDeg e j
    have hr : r < towerDeg e j := Nat.mod_lt n hDj
    have hq : q < e j := (Nat.div_lt_iff_lt_mul hDj).mpr hn
    have hn_eq : n = r + q * towerDeg e j := by
      rw [mul_comm q, Nat.mod_add_div]
    rw [Finset.sum_range_succ, hn_eq]
    have h1 : ∑ i ∈ Finset.range j, towerDigit e i (r + q * towerDeg e j) * towerDeg e i =
        ∑ i ∈ Finset.range j, towerDigit e i r * towerDeg e i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [towerDigit_add_mul_towerDeg_lt (Finset.mem_range.mp hi) hej]
    rw [h1, ih hej hr, towerDigit_add_mul_towerDeg_eq hej hr hq]

public theorem towerDigit_of_sum {e d : ℕ → ℕ} {t : ℕ} (hd : ∀ i < t, d i < e i) :
    (∑ i ∈ Finset.range t, d i * towerDeg e i) < towerDeg e t ∧
      ∀ i < t, towerDigit e i (∑ j ∈ Finset.range t, d j * towerDeg e j) = d i := by
  induction t with
  | zero =>
    simp [towerDeg]
  | succ j ih =>
    have hdj : ∀ i < j, d i < e i := fun i hi ↦ hd i (Nat.lt_succ_of_lt hi)
    have hej : ∀ i < j, 0 < e i := fun i hi ↦ lt_of_le_of_lt (Nat.zero_le _) (hdj i hi)
    obtain ⟨hsum_lt, hdig⟩ := ih hdj
    rw [Finset.sum_range_succ]
    set S := ∑ i ∈ Finset.range j, d i * towerDeg e i
    have hdjt : d j < e j := hd j (Nat.lt_succ_self j)
    constructor
    · simp only [towerDeg]
      have h1 : d j + 1 ≤ e j := hdjt
      calc S + d j * towerDeg e j
          < towerDeg e j + d j * towerDeg e j := Nat.add_lt_add_right hsum_lt _
        _ = (d j + 1) * towerDeg e j := by ring
        _ ≤ e j * towerDeg e j := Nat.mul_le_mul_right _ h1
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · rw [towerDigit_add_mul_towerDeg_lt hlt hej, hdig i hlt]
      · exact towerDigit_add_mul_towerDeg_eq hej hsum_lt hdjt

public theorem sum_towerDigit_mul_towerExp_le (e r : ℕ → ℕ) (j : ℕ)
    (he : ∀ i ≤ j, 0 < e i) (n : ℕ) :
    ∑ i ∈ Finset.range (j + 1), towerDigit e i n * towerExp e r i ≤ e j * towerExp e r j := by
  induction j with
  | zero =>
    simp [towerExp]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ Finset.range (k + 1), towerDigit e i n * towerExp e r i ≤
        e k * towerExp e r k := ih fun i hi ↦ he i (Nat.le_succ_of_le hi)
    have h2 : e k * towerExp e r k ≤ towerExp e r (k + 1) := by
      simp [towerExp]
    have h3 : towerDigit e (k + 1) n + 1 ≤ e (k + 1) :=
      towerDigit_lt (he (k + 1) le_rfl) n
    calc (∑ i ∈ Finset.range (k + 1), towerDigit e i n * towerExp e r i) +
            towerDigit e (k + 1) n * towerExp e r (k + 1)
        ≤ towerExp e r (k + 1) + towerDigit e (k + 1) n * towerExp e r (k + 1) :=
          Nat.add_le_add_right (le_trans h1 h2) _
      _ = (towerDigit e (k + 1) n + 1) * towerExp e r (k + 1) := by ring
      _ ≤ e (k + 1) * towerExp e r (k + 1) := Nat.mul_le_mul_right _ h3

public theorem towerDeg_congr {e₁ e₂ : ℕ → ℕ} {t : ℕ} (h : ∀ i < t, e₁ i = e₂ i) :
    towerDeg e₁ t = towerDeg e₂ t := by
  induction t with
  | zero => rfl
  | succ j ih =>
    rw [towerDeg_succ, towerDeg_succ, h j (Nat.lt_succ_self j),
      ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]

public theorem towerExp_congr {e₁ e₂ r₁ r₂ : ℕ → ℕ} {t : ℕ}
    (he : ∀ i < t, e₁ i = e₂ i) (hr : ∀ i, 1 ≤ i → i ≤ t → r₁ i = r₂ i) :
    towerExp e₁ r₁ t = towerExp e₂ r₂ t := by
  induction t with
  | zero => rfl
  | succ j ih =>
    rw [towerExp_succ, towerExp_succ, he j (Nat.lt_succ_self j), hr (j + 1) (Nat.succ_pos j) le_rfl,
      ih (fun i hi ↦ he i (Nat.lt_succ_of_lt hi)) (fun i h1 h2 ↦ hr i h1 (Nat.le_succ_of_le h2))]

public theorem monomProd_congr {R : Type*} [CommRing R]
    {e₁ e₂ : ℕ → ℕ} {Z₁ Z₂ : ℕ → R} {t : ℕ}
    (he : ∀ i < t, e₁ i = e₂ i) (hZ : ∀ i < t, Z₁ i = Z₂ i) (n : ℕ) :
    monomProd e₁ Z₁ t n = monomProd e₂ Z₂ t n := by
  simp only [monomProd]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hit : i < t := Finset.mem_range.mp hi
  rw [hZ i hit]
  congr 1
  simp only [towerDigit, he i hit, towerDeg_congr fun j hj ↦ he j (lt_trans hj hit)]

/-! ### 2. Ambient DVR Plane Data and `DiskTower` -/

/-- If `A` is a finite-type `V`-subalgebra of `K[X][X]` containing `C X` and `X`, then some
power `π^N` clears denominators for the `Y`-derivative on all of `A`. -/
public theorem exists_pow_mul_derivative_mem_of_finiteType {V K : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    {π : V} (hπ : Irreducible π)
    (A : Subalgebra V K[X][X])
    (hX : Polynomial.C Polynomial.X ∈ A) (hY : Polynomial.X ∈ A)
    [Algebra.FiniteType V A] :
    ∃ N : ℕ, ∀ a ∈ A,
      Polynomial.C (Polynomial.C (algebraMap V K (π ^ N))) * a.derivative ∈ A := by
  have hclear_K : ∀ x : K, ∃ m : ℕ, ∃ v : V,
      algebraMap V K (π ^ m) * x = algebraMap V K v := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := V) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hπ
    refine ⟨m, a * (u⁻¹ : Vˣ), ?_⟩
    have hu0 : algebraMap V K (u : V) ≠ 0 :=
      fun h ↦ u.ne_zero (IsFractionRing.injective V K (h.trans (map_zero _).symm))
    have hπm0 : algebraMap V K (π ^ m) ≠ 0 :=
      fun h ↦ pow_ne_zero m hπ.ne_zero (IsFractionRing.injective V K (h.trans (map_zero _).symm))
    rw [map_mul, map_mul, mul_div_assoc', div_eq_iff (mul_ne_zero hu0 hπm0)]
    have hu_inv : algebraMap V K (u⁻¹ : Vˣ) * algebraMap V K (u : V) = 1 := by
      rw [← map_mul]; simp
    calc algebraMap V K (π ^ m) * algebraMap V K a
        = algebraMap V K a * (algebraMap V K (u⁻¹ : Vˣ) * algebraMap V K (u : V)) *
            algebraMap V K (π ^ m) := by rw [hu_inv, mul_one, mul_comm]
      _ = algebraMap V K a * algebraMap V K (u⁻¹ : Vˣ) *
            (algebraMap V K (u : V) * algebraMap V K (π ^ m)) := by ring
  have hclear_KX : ∀ p : K[X], ∃ m : ℕ, ∃ q : V[X],
      Polynomial.C (algebraMap V K (π ^ m)) * p = q.map (algebraMap V K) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨m₁, q₁, hq₁⟩ := h₁
      obtain ⟨m₂, q₂, hq₂⟩ := h₂
      refine ⟨m₁ + m₂,
        Polynomial.C (π ^ m₂) * q₁ + Polynomial.C (π ^ m₁) * q₂, ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_C, ← hq₁, ← hq₂, mul_add]
      have h1 : Polynomial.C (algebraMap V K (π ^ (m₁ + m₂))) =
          Polynomial.C (algebraMap V K (π ^ m₂)) *
            Polynomial.C (algebraMap V K (π ^ m₁)) := by
        rw [← map_mul, ← map_mul, ← pow_add, add_comm]
      rw [h1]; ring
    | monomial n c =>
      obtain ⟨m, v, hv⟩ := hclear_K c
      refine ⟨m, Polynomial.monomial n v, ?_⟩
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, hv]
  have hclear_A : ∀ P : K[X][X], ∃ m : ℕ,
      Polynomial.C (Polynomial.C (algebraMap V K (π ^ m))) * P ∈ A := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      obtain ⟨m₁, hm₁⟩ := h₁
      obtain ⟨m₂, hm₂⟩ := h₂
      refine ⟨m₁ + m₂, ?_⟩
      have hEq : Polynomial.C (Polynomial.C (algebraMap V K (π ^ (m₁ + m₂)))) * (P₁ + P₂) =
          Polynomial.C (Polynomial.C (algebraMap V K (π ^ m₂))) *
            (Polynomial.C (Polynomial.C (algebraMap V K (π ^ m₁))) * P₁) +
          Polynomial.C (Polynomial.C (algebraMap V K (π ^ m₁))) *
            (Polynomial.C (Polynomial.C (algebraMap V K (π ^ m₂))) * P₂) := by
        have hpow : algebraMap V K (π ^ (m₁ + m₂)) =
            algebraMap V K (π ^ m₂) * algebraMap V K (π ^ m₁) := by
          rw [← map_mul, ← pow_add, add_comm]
        rw [hpow, map_mul, map_mul]; ring
      rw [hEq]
      exact add_mem (mul_mem (A.algebraMap_mem _) hm₁) (mul_mem (A.algebraMap_mem _) hm₂)
    | monomial n p =>
      obtain ⟨m, q, hq⟩ := hclear_KX p
      refine ⟨m, ?_⟩
      have hEq : Polynomial.C (Polynomial.C (algebraMap V K (π ^ m))) * Polynomial.monomial n p =
          Polynomial.C (q.map (algebraMap V K)) * Polynomial.X ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, hq]
      rw [hEq]
      have hq_mem : Polynomial.C (q.map (algebraMap V K)) ∈ A := by
        clear hq hEq
        induction q using Polynomial.induction_on' with
        | add a b ha hb => rw [Polynomial.map_add, map_add]; exact add_mem ha hb
        | monomial k c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow]
          exact mul_mem (A.algebraMap_mem c) (pow_mem hX k)
      exact mul_mem hq_mem (pow_mem hY n)
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType V A›.out
  let kFn : A → ℕ := fun a ↦ Classical.choose (hclear_A (a : K[X][X]).derivative)
  have hkFn : ∀ a : A, Polynomial.C (Polynomial.C (algebraMap V K (π ^ kFn a))) *
      (a : K[X][X]).derivative ∈ A := fun a ↦ Classical.choose_spec (hclear_A _)
  let N : ℕ := s.sup kFn
  refine ⟨N, ?_⟩
  let S : Subalgebra V A :=
    { carrier := { a : A | Polynomial.C (Polynomial.C (algebraMap V K (π ^ N))) *
        (a : K[X][X]).derivative ∈ A }
      mul_mem' := by
        intro a b ha hb
        change Polynomial.C (Polynomial.C (algebraMap V K (π ^ N))) *
          ((a : K[X][X]) * (b : K[X][X])).derivative ∈ A
        rw [Polynomial.derivative_mul, mul_add]
        have h1 : Polynomial.C (Polynomial.C (algebraMap V K (π ^ N))) *
            ((a : K[X][X]).derivative * (b : K[X][X])) =
            (Polynomial.C (Polynomial.C (algebraMap V K (π ^ N))) * (a : K[X][X]).derivative) *
              (b : K[X][X]) := by ring
        have h2 : Polynomial.C (Polynomial.C (algebraMap V K (π ^ N))) *
            ((a : K[X][X]) * (b : K[X][X]).derivative) =
            (a : K[X][X]) *
              (Polynomial.C (Polynomial.C (algebraMap V K (π ^ N))) *
                (b : K[X][X]).derivative) := by ring
        rw [h1, h2]
        exact add_mem (mul_mem ha b.2) (mul_mem a.2 hb)
      one_mem' := by
        change Polynomial.C (Polynomial.C (algebraMap V K (π ^ N))) *
          (1 : K[X][X]).derivative ∈ A
        simp
      add_mem' := by
        intro a b ha hb
        change Polynomial.C (Polynomial.C (algebraMap V K (π ^ N))) *
          ((a : K[X][X]) + (b : K[X][X])).derivative ∈ A
        rw [Polynomial.derivative_add, mul_add]
        exact add_mem ha hb
      zero_mem' := by
        change Polynomial.C (Polynomial.C (algebraMap V K (π ^ N))) *
          (0 : K[X][X]).derivative ∈ A
        simp
      algebraMap_mem' := fun c ↦ by
        change Polynomial.C (Polynomial.C (algebraMap V K (π ^ N))) *
          (Polynomial.C (Polynomial.C (algebraMap V K c))).derivative ∈ A
        simp }
  have hs_le : Algebra.adjoin V (s : Set A) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    intro a ha
    have hle : kFn a ≤ N := Finset.le_sup ha
    change Polynomial.C (Polynomial.C (algebraMap V K (π ^ N))) *
      (a : K[X][X]).derivative ∈ A
    have hpow : π ^ N = π ^ (N - kFn a) * π ^ kFn a := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, map_mul, map_mul, map_mul, mul_assoc]
    exact mul_mem (A.algebraMap_mem _) (hkFn a)
  rw [hs] at hs_le
  intro a ha
  exact hs_le (show (⟨a, ha⟩ : A) ∈ (⊤ : Subalgebra V A) from trivial)

/-- Bundled ambient DVR plane subalgebra for Sathaye's degree divisibility theorem over `V`. -/
public structure DvrPlaneRing (V K κ : Type*)
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    [Field κ] [CharZero κ] where
  /-- Uniformizer of the DVR `V`. -/
  π : V
  hπ : Irreducible π
  /-- Residue map `V →+* κ`. -/
  res : V →+* κ
  hres_surj : Function.Surjective res
  hker : RingHom.ker res = Ideal.span {π}
  /-- `V`-subalgebra `A ⊆ K[X][Y]`. -/
  A : Subalgebra V K[X][X]
  hX : Polynomial.C Polynomial.X ∈ A
  hY : Polynomial.X ∈ A
  /-- Special-fiber surjection `ρ : A →+* κ[X][Y]`. -/
  ρ : A →+* κ[X][X]
  hρ_surj : Function.Surjective ρ
  hρ_alg : ∀ a : V, ρ (algebraMap V A a) = Polynomial.C (Polynomial.C (res a))
  hρ_ker : RingHom.ker ρ = Ideal.span {algebraMap V A π}
  /-- Residue image `f ∈ κ[X]` of `X`. -/
  f : κ[X]
  /-- Residue image `g ∈ κ[X]` of `Y`. -/
  g : κ[X]
  hf : 0 < f.natDegree
  hg : 0 < g.natDegree
  hρX : ρ ⟨Polynomial.C Polynomial.X, hX⟩ = Polynomial.C f
  hρY : ρ ⟨Polynomial.X, hY⟩ = Polynomial.C g
  /-- Uniform denominator exponent clearing `Y`-derivatives on `A`. -/
  N : ℕ
  hderiv : ∀ a ∈ A, Polynomial.C (Polynomial.C (algebraMap V K (π ^ N))) * a.derivative ∈ A

namespace DvrPlaneRing

variable {V K κ : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K] [Field κ] [CharZero κ]

/-- The base rational function field `K₀ = κ(f) ⊆ RatFunc κ`. -/
@[expose] public noncomputable def K0 (D : DvrPlaneRing V K κ) :
    IntermediateField κ (RatFunc κ) :=
  IntermediateField.adjoin κ ({algebraMap κ[X] (RatFunc κ) D.f} : Set (RatFunc κ))

public theorem K0_eq_adjoin (D : DvrPlaneRing V K κ) :
    D.K0 = IntermediateField.adjoin κ
      ({algebraMap κ[X] (RatFunc κ) D.f} : Set (RatFunc κ)) := rfl

/-- The canonical embedding `ι : κ[X] →+* K₀`, `p ↦ p.comp f`. -/
@[expose] public noncomputable def ι (D : DvrPlaneRing V K κ) : κ[X] →+* D.K0 where
  toFun p := ⟨algebraMap κ[X] (RatFunc κ) (p.comp D.f), by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [Polynomial.add_comp, map_add]; exact add_mem hp₁ hp₂
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow]
      exact mul_mem (D.K0.algebraMap_mem c)
        (pow_mem (IntermediateField.subset_adjoin κ _ rfl) n)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p q := Subtype.ext (by simp [Polynomial.mul_comp])
  map_zero' := Subtype.ext (by simp)
  map_add' p q := Subtype.ext (by simp [Polynomial.add_comp])

@[simp] public theorem ι_val (D : DvrPlaneRing V K κ) (p : κ[X]) :
    (D.ι p : RatFunc κ) = algebraMap κ[X] (RatFunc κ) (p.comp D.f) := rfl

public theorem ι_injective (D : DvrPlaneRing V K κ) : Function.Injective D.ι := by
  intro p q hpq
  have hcomp : p.comp D.f = q.comp D.f :=
    IsFractionRing.injective κ[X] (RatFunc κ) (congrArg Subtype.val hpq)
  have hsub : (p - q).comp D.f = 0 := by rw [Polynomial.sub_comp, hcomp, sub_self]
  by_contra hne
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hne
  by_cases hd0 : (p - q).natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.C_comp] at hsub
    exact hd (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hsub])
  · have hdeg := Polynomial.natDegree_comp (p := p - q) (q := D.f)
    rw [hsub, Polynomial.natDegree_zero] at hdeg
    have hpos : 0 < (p - q).natDegree * D.f.natDegree :=
      Nat.mul_pos (Nat.pos_of_ne_zero hd0) D.hf
    omega

/-- Embedding `V[X][X] →+* K[X][X]`. -/
@[expose] public noncomputable def embedV (_D : DvrPlaneRing V K κ) : V[X][X] →+* K[X][X] :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap V K))

@[simp] public theorem embedV_apply (D : DvrPlaneRing V K κ) (P : V[X][X]) :
    D.embedV P = P.map (Polynomial.mapRingHom (algebraMap V K)) := rfl

/-- Embedding `V[X] →+* K[X][X]` sending `p ↦ C (p.map (algebraMap V K))`. -/
@[expose] public noncomputable def embedVX (_D : DvrPlaneRing V K κ) : V[X] →+* K[X][X] :=
  Polynomial.C.comp (Polynomial.mapRingHom (algebraMap V K))

@[simp] public theorem embedVX_apply (D : DvrPlaneRing V K κ) (p : V[X]) :
    D.embedVX p = Polynomial.C (p.map (algebraMap V K)) := rfl

public theorem embedVX_mem (D : DvrPlaneRing V K κ) (p : V[X]) : D.embedVX p ∈ D.A := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hC : D.embedVX (Polynomial.C c) = algebraMap V K[X][X] c := by simp [embedVX]
    have hX : D.embedVX Polynomial.X = Polynomial.C Polynomial.X := by simp [embedVX]
    rw [hC, hX]; exact mul_mem (D.A.algebraMap_mem c) (pow_mem D.hX n)

public theorem ρ_embedVX (D : DvrPlaneRing V K κ) (p : V[X]) :
    D.ρ ⟨D.embedVX p, D.embedVX_mem p⟩ = Polynomial.C ((p.map D.res).comp D.f) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    have hsub : (⟨D.embedVX (a + b), D.embedVX_mem (a + b)⟩ : D.A) =
        ⟨D.embedVX a, D.embedVX_mem a⟩ + ⟨D.embedVX b, D.embedVX_mem b⟩ :=
      Subtype.ext (map_add D.embedVX a b)
    rw [hsub, map_add, ha, hb, Polynomial.map_add, Polynomial.add_comp, map_add]
  | monomial n c =>
    have hsub : (⟨D.embedVX (Polynomial.monomial n c),
        D.embedVX_mem (Polynomial.monomial n c)⟩ : D.A) =
        algebraMap V D.A c * ⟨Polynomial.C Polynomial.X, D.hX⟩ ^ n := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow, embedVX, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_C, Polynomial.map_X]
      rfl
    rw [hsub, map_mul, map_pow, D.hρ_alg, D.hρX, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      map_mul, map_pow]

public theorem embedVX_C (D : DvrPlaneRing V K κ) (a : V) :
    D.embedVX (Polynomial.C a) = Polynomial.C (Polynomial.C (algebraMap V K a)) := by
  simp [embedVX]

public theorem πK_ne_zero (D : DvrPlaneRing V K κ) : algebraMap V K D.π ≠ 0 :=
  fun h ↦ D.hπ.ne_zero (IsFractionRing.injective V K (h.trans (map_zero _).symm))

@[simp] public theorem res_π (D : DvrPlaneRing V K κ) : D.res D.π = 0 := by
  rw [← RingHom.mem_ker, D.hker]; exact Ideal.subset_span rfl

/-- Residue subalgebra `C_j = κ[f, z_0, ..., z_{j-1}] ⊆ κ[X]`. -/
@[expose] public noncomputable def towerSubalg (D : DvrPlaneRing V K κ)
    (z : ℕ → κ[X]) (j : ℕ) : Subalgebra κ κ[X] :=
  Algebra.adjoin κ (insert D.f (z '' {i : ℕ | i < j}))

/-- Residue intermediate field `K_j = K₀(z_0, ..., z_{j-1}) ⊆ RatFunc κ`. -/
@[expose] public noncomputable def towerField (D : DvrPlaneRing V K κ)
    (z : ℕ → κ[X]) (j : ℕ) : IntermediateField D.K0 (RatFunc κ) :=
  IntermediateField.adjoin D.K0
    ((fun i ↦ algebraMap κ[X] (RatFunc κ) (z i)) '' {i : ℕ | i < j})

@[simp] public theorem towerField_zero (D : DvrPlaneRing V K κ) (z : ℕ → κ[X]) :
    D.towerField z 0 = ⊥ := by
  unfold towerField
  have hempty : ((fun i ↦ algebraMap κ[X] (RatFunc κ) (z i)) '' {i : ℕ | i < 0}) = ∅ := by
    ext y; simp
  rw [hempty, IntermediateField.adjoin_empty]

@[simp] public theorem towerSubalg_one (D : DvrPlaneRing V K κ) (z : ℕ → κ[X]) :
    D.towerSubalg z 1 = Algebra.adjoin κ ({D.f, z 0} : Set κ[X]) := by
  unfold towerSubalg; congr 1; ext x
  simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (by congr 1; omega)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨0, Nat.zero_lt_one, rfl⟩

public theorem towerSubalg_congr (D : DvrPlaneRing V K κ) {z₁ z₂ : ℕ → κ[X]} {j : ℕ}
    (h : ∀ i < j, z₁ i = z₂ i) : D.towerSubalg z₁ j = D.towerSubalg z₂ j := by
  unfold towerSubalg; congr 2; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, by rw [← hx, h i hi]⟩,
    fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, by rw [← hx, h i hi]⟩⟩

public theorem towerField_congr (D : DvrPlaneRing V K κ) {z₁ z₂ : ℕ → κ[X]} {j : ℕ}
    (h : ∀ i < j, z₁ i = z₂ i) : D.towerField z₁ j = D.towerField z₂ j := by
  unfold towerField; congr 1; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, by rw [← hx, h i hi]⟩,
    fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, by rw [← hx, h i hi]⟩⟩

public theorem towerSubalg_mem_towerField (D : DvrPlaneRing V K κ) (z : ℕ → κ[X]) (j : ℕ)
    {p : κ[X]} (hp : p ∈ D.towerSubalg z j) :
    algebraMap κ[X] (RatFunc κ) p ∈ D.towerField z j := by
  let S : Subalgebra κ κ[X] :=
    { carrier := {q : κ[X] | algebraMap κ[X] (RatFunc κ) q ∈ D.towerField z j}
      mul_mem' := fun {a b} ha hb ↦ by simpa [map_mul] using mul_mem ha hb
      one_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by simpa [map_add] using add_mem ha hb
      zero_mem' := by simp
      algebraMap_mem' := fun c ↦ by
        have h1 : algebraMap κ[X] (RatFunc κ) (Polynomial.C c) =
            algebraMap D.K0 (RatFunc κ) (algebraMap κ D.K0 c) := by
          simp [IsScalarTower.algebraMap_apply κ κ[X] (RatFunc κ)]
        change algebraMap κ[X] (RatFunc κ) (Polynomial.C c) ∈ D.towerField z j
        rw [h1]; exact IntermediateField.algebraMap_mem _ _ }
  have hle : D.towerSubalg z j ≤ S := by
    rw [towerSubalg, Algebra.adjoin_le_iff]; intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, hi, rfl⟩
    · exact IntermediateField.algebraMap_mem (D.towerField z j)
        ⟨algebraMap κ[X] (RatFunc κ) D.f, IntermediateField.subset_adjoin κ _ rfl⟩
    · exact IntermediateField.subset_adjoin D.K0 _ ⟨i, hi, rfl⟩
  exact hle hp

public theorem mem_towerSubalg_of_comp_f (D : DvrPlaneRing V K κ) (z : ℕ → κ[X]) (j : ℕ)
    (p : κ[X]) : p.comp D.f ∈ D.towerSubalg z j := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.add_comp]; exact add_mem ha hb
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    exact mul_mem (Subalgebra.algebraMap_mem _ c)
      (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) n)

public theorem towerSubalg_mono (D : DvrPlaneRing V K κ) (z : ℕ → κ[X]) {j₁ j₂ : ℕ}
    (h : j₁ ≤ j₂) : D.towerSubalg z j₁ ≤ D.towerSubalg z j₂ := by
  apply Algebra.adjoin_mono
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, hi, rfl⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨i, lt_of_lt_of_le hi h, rfl⟩

public theorem towerField_mono (D : DvrPlaneRing V K κ) (z : ℕ → κ[X]) {j₁ j₂ : ℕ}
    (h : j₁ ≤ j₂) : D.towerField z j₁ ≤ D.towerField z j₂ := by
  rw [towerField, IntermediateField.adjoin_le_iff]
  rintro x ⟨i, hi, rfl⟩
  exact IntermediateField.subset_adjoin D.K0 _ ⟨i, lt_of_lt_of_le hi h, rfl⟩

public theorem mem_towerSubalg_of_lt (D : DvrPlaneRing V K κ) (z : ℕ → κ[X]) {i j : ℕ}
    (hi : i < j) : z i ∈ D.towerSubalg z j :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)

public theorem mem_towerField_of_lt (D : DvrPlaneRing V K κ) (z : ℕ → κ[X]) {i j : ℕ}
    (hi : i < j) : algebraMap κ[X] (RatFunc κ) (z i) ∈ D.towerField z j :=
  IntermediateField.subset_adjoin D.K0 _ ⟨i, hi, rfl⟩

/-- `towerField D z (j + 1)` has the same carrier as `(towerField D z j)(z j)`. -/
public theorem mem_towerField_succ_iff (D : DvrPlaneRing V K κ) (z : ℕ → κ[X]) (j : ℕ)
    (x : RatFunc κ) :
    x ∈ D.towerField z (j + 1) ↔
      x ∈ IntermediateField.adjoin (D.towerField z j)
        ({algebraMap κ[X] (RatFunc κ) (z j)} : Set (RatFunc κ)) := by
  let E := D.towerField z j
  let E' : IntermediateField D.K0 (RatFunc κ) :=
    (IntermediateField.adjoin E
      ({algebraMap κ[X] (RatFunc κ) (z j)} : Set (RatFunc κ))).restrictScalars
      D.K0
  have h1 : D.towerField z (j + 1) ≤ E' := by
    rw [towerField, IntermediateField.adjoin_le_iff]
    rintro y ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact IntermediateField.algebraMap_mem _
        (⟨algebraMap κ[X] (RatFunc κ) (z i), D.mem_towerField_of_lt z hlt⟩ : E)
    · exact IntermediateField.subset_adjoin E _ rfl
  let F' : IntermediateField E (RatFunc κ) :=
    { carrier := D.towerField z (j + 1)
      mul_mem' := fun ha hb ↦ mul_mem ha hb
      one_mem' := one_mem _
      add_mem' := fun ha hb ↦ add_mem ha hb
      zero_mem' := zero_mem _
      inv_mem' := fun _ ha ↦ inv_mem ha
      algebraMap_mem' := fun y ↦ D.towerField_mono z (Nat.le_succ j) y.2 }
  have h2 : IntermediateField.adjoin E
      ({algebraMap κ[X] (RatFunc κ) (z j)} : Set (RatFunc κ)) ≤ F' := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy; subst hy
    exact D.mem_towerField_of_lt z (Nat.lt_succ_self j)
  exact ⟨fun hx ↦ h1 hx, fun hx ↦ h2 hx⟩

/-- Double-sum factorization of a range of length `a * b`. -/
public theorem sum_range_mul_eq {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ n ∈ Finset.range (a * b), f n =
      ∑ k ∈ Finset.range a, ∑ m ∈ Finset.range b, f (m + k * b) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_comm]

/-- Every element of `C_{t+1} = C_t[z_t]` writes as a `C_t`-linear combination of
`1, z_t, ..., z_t^{e_t - 1}` once `z_t` satisfies a monic degree-`e_t` equation over `C_t`. -/
public theorem towerSubalg_succ_span (D : DvrPlaneRing V K κ) {e : ℕ → ℕ} {z : ℕ → κ[X]}
    (t : ℕ) (he : ∀ i ≤ t, 0 < e i)
    (hspan_t : ∀ h ∈ D.towerSubalg z t, ∃ a : ℕ → κ[X],
      h = ∑ n ∈ Finset.range (towerDeg e t), (a n).comp D.f * monomProd e z t n)
    (hmonic : ∃ b : ℕ → κ[X], (z t) ^ (e t) =
      ∑ n ∈ Finset.range (towerDeg e (t + 1)), (b n).comp D.f * monomProd e z (t + 1) n) :
    ∀ h ∈ D.towerSubalg z (t + 1), ∃ a : ℕ → κ[X],
      h = ∑ n ∈ Finset.range (towerDeg e (t + 1)),
        (a n).comp D.f * monomProd e z (t + 1) n := by
  have het : ∀ i < t, 0 < e i := fun i hi ↦ he i (le_of_lt hi)
  have hDt_pos : 0 < towerDeg e t := towerDeg_pos het
  let M : Set κ[X] := { h | ∃ c : ℕ → κ[X],
    (∀ k < e t, c k ∈ D.towerSubalg z t) ∧ h = ∑ k ∈ Finset.range (e t), c k * z t ^ k }
  have hM_iff : ∀ h : κ[X], h ∈ M ↔ ∃ a : ℕ → κ[X],
      h = ∑ n ∈ Finset.range (towerDeg e (t + 1)),
        (a n).comp D.f * monomProd e z (t + 1) n := by
    intro h
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hex : ∀ k : ℕ, ∃ a : ℕ → κ[X], k < e t →
          c k = ∑ m ∈ Finset.range (towerDeg e t), (a m).comp D.f * monomProd e z t m := by
        intro k
        by_cases hk : k < e t
        · obtain ⟨a, ha⟩ := hspan_t (c k) (hc k hk)
          exact ⟨a, fun _ ↦ ha⟩
        · exact ⟨fun _ ↦ 0, fun h' ↦ (hk h').elim⟩
      let aFn : ℕ → ℕ → κ[X] := fun k ↦ Classical.choose (hex k)
      have haFn : ∀ k < e t,
          c k = ∑ m ∈ Finset.range (towerDeg e t), (aFn k m).comp D.f * monomProd e z t m :=
        fun k hk ↦ Classical.choose_spec (hex k) hk
      refine ⟨fun n ↦ aFn (n / towerDeg e t) (n % towerDeg e t), ?_⟩
      rw [towerDeg, sum_range_mul_eq]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hke : k < e t := Finset.mem_range.mp hk
      rw [haFn k hke, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmt : m < towerDeg e t := Finset.mem_range.mp hm
      dsimp only
      rw [Nat.add_mul_div_right _ _ hDt_pos, Nat.div_eq_of_lt hmt, zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmt,
        monomProd_succ_add_mul z het hmt hke, mul_assoc]
    · rintro ⟨a, rfl⟩
      refine ⟨fun k ↦ ∑ m ∈ Finset.range (towerDeg e t),
        (a (m + k * towerDeg e t)).comp D.f * monomProd e z t m, fun k _ ↦ ?_, ?_⟩
      · refine Subalgebra.sum_mem _ fun m _ ↦ mul_mem (D.mem_towerSubalg_of_comp_f z t _) ?_
        exact Subalgebra.prod_mem _ fun i hi ↦
          pow_mem (D.mem_towerSubalg_of_lt z (Finset.mem_range.mp hi)) _
      · rw [towerDeg, sum_range_mul_eq]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [monomProd_succ_add_mul z het (Finset.mem_range.mp hm) (Finset.mem_range.mp hk),
          mul_assoc]
  have hM_add : ∀ {h₁ h₂}, h₁ ∈ M → h₂ ∈ M → h₁ + h₂ ∈ M := by
    rintro h₁ h₂ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨fun k ↦ c₁ k + c₂ k, fun k hk ↦ add_mem (hc₁ k hk) (hc₂ k hk), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hM_zero : (0 : κ[X]) ∈ M := ⟨fun _ ↦ 0, fun _ _ ↦ zero_mem _, by simp⟩
  have hM_mul_Ct : ∀ c ∈ D.towerSubalg z t, ∀ {h}, h ∈ M → c * h ∈ M := by
    rintro c hc h ⟨d, hd, rfl⟩
    refine ⟨fun k ↦ c * d k, fun k hk ↦ mul_mem hc (hd k hk), ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hM_zt_pow : (z t) ^ (e t) ∈ M := (hM_iff _).mpr hmonic
  have hM_mul_zt : ∀ {h}, h ∈ M → z t * h ∈ M := by
    rintro h ⟨c, hc, rfl⟩
    rw [Finset.mul_sum]
    have hsum_mem : ∀ s : Finset ℕ, (∀ k ∈ s, k < e t) →
        ∑ k ∈ s, z t * (c k * z t ^ k) ∈ M := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simpa using hM_zero
      | insert k s hks ih =>
        intro hs
        rw [Finset.sum_insert hks]
        refine hM_add ?_ (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
        have hke : k < e t := hs k (Finset.mem_insert_self k s)
        have hck : c k ∈ D.towerSubalg z t := hc k hke
        have hEq : z t * (c k * z t ^ k) = c k * z t ^ (k + 1) := by ring
        rw [hEq]
        by_cases hlt : k + 1 < e t
        · refine ⟨fun j ↦ if j = k + 1 then c k else 0, fun j _ ↦ ?_, ?_⟩
          · by_cases hj : j = k + 1 <;> simp [hj, hck]
          · rw [Finset.sum_eq_single (k + 1)]
            · simp
            · intro j _ hj; simp [hj]
            · intro h'; exact (h' (Finset.mem_range.mpr hlt)).elim
        · have heq_k : k + 1 = e t := by omega
          rw [heq_k]
          exact hM_mul_Ct (c k) hck hM_zt_pow
    exact hsum_mem (Finset.range (e t)) fun k hk ↦ Finset.mem_range.mp hk
  have hM_mul_zt_pow : ∀ (k : ℕ) {h}, h ∈ M → z t ^ k * h ∈ M := by
    intro k
    induction k with
    | zero => intro h hh; simpa using hh
    | succ k ih =>
      intro h hh
      rw [pow_succ', mul_assoc]
      exact hM_mul_zt (ih hh)
  have hM_sub_t : ∀ c ∈ D.towerSubalg z t, c ∈ M := by
    intro c hc
    refine ⟨fun k ↦ if k = 0 then c else 0, fun k _ ↦ ?_, ?_⟩
    · by_cases hk : k = 0 <;> simp [hk, hc]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h'; exact (h' (Finset.mem_range.mpr (he t le_rfl))).elim
  let S : Subalgebra κ κ[X] :=
    { carrier := M
      mul_mem' := by
        rintro h₁ h₂ ⟨c, hc, rfl⟩ hh₂
        rw [Finset.sum_mul]
        have hsum : ∀ s : Finset ℕ, (∀ k ∈ s, k < e t) →
            ∑ k ∈ s, c k * z t ^ k * h₂ ∈ M := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simpa using hM_zero
          | insert k s hks ih =>
            intro hs
            rw [Finset.sum_insert hks]
            have hke := hs k (Finset.mem_insert_self k s)
            refine hM_add ?_ (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
            rw [mul_assoc]
            exact hM_mul_Ct (c k) (hc k hke) (hM_mul_zt_pow k hh₂)
        exact hsum (Finset.range (e t)) fun k hk ↦ Finset.mem_range.mp hk
      one_mem' := hM_sub_t 1 (one_mem _)
      add_mem' := fun ha hb ↦ hM_add ha hb
      zero_mem' := hM_zero
      algebraMap_mem' := fun a ↦ hM_sub_t (Polynomial.C a) (Subalgebra.algebraMap_mem _ a) }
  have hle : D.towerSubalg z (t + 1) ≤ S := by
    rw [towerSubalg, Algebra.adjoin_le_iff]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, hi, rfl⟩
    · exact hM_sub_t D.f (Algebra.subset_adjoin (Set.mem_insert _ _))
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hM_sub_t (z i) (D.mem_towerSubalg_of_lt z hlt)
      · change z i ∈ M
        simpa using hM_mul_zt (hM_sub_t 1 (one_mem _))
  intro h hh
  exact (hM_iff h).mp (hle hh)

end DvrPlaneRing

/-! ### 3. Approximate-Root Extraction of a `d`-th Root in a Subring -/

/-- If `φ : S →+* F` is an injective ring hom into a field `F`, `Φ ∈ S[X]` is monic,
`M ∈ F[X]` is monic, `0 < d`, `IsUnit (d : S)`, and `Φ.map φ = M ^ d`, then `M` lifts to a monic
polynomial `M₀ ∈ S[X]` with `M₀.map φ = M`. -/
public theorem exists_monic_lift_of_pow_eq {S F : Type*} [CommRing S] [Nontrivial S] [Field F]
    (φ : S →+* F) (hφ : Function.Injective φ) {d : ℕ} (hd : 0 < d) (hd_unit : IsUnit (d : S))
    {Φ : S[X]} (hΦ : Φ.Monic) {M : F[X]} (hM : M.Monic) (hpow : Φ.map φ = M ^ d) :
    ∃ M₀ : S[X], M₀.Monic ∧ M₀.map φ = M := by
  set q := M.natDegree
  have hΦ_deg : Φ.natDegree = d * q := by
    rw [← Polynomial.natDegree_map_eq_of_injective hφ Φ, hpow,
      Polynomial.natDegree_pow' (by simp [hM.leadingCoeff])]
  obtain ⟨M₀, hM₀_monic, hM₀_deg, hrem⟩ :=
    PlaneApproxRoot.exists_approxRoot hd hd_unit hΦ hΦ_deg
  refine ⟨M₀, hM₀_monic, ?_⟩
  have hM₀_map_monic : (M₀.map φ).Monic := hM₀_monic.map φ
  have hM₀_map_deg : (M₀.map φ).natDegree = q := by
    rw [Polynomial.natDegree_map_eq_of_injective hφ, hM₀_deg]
  have hrem_map : (M ^ d - (M₀.map φ) ^ d).degree < ((d - 1) * q : ℕ) := by
    have heq : M ^ d - (M₀.map φ) ^ d = (Φ - M₀ ^ d).map φ := by
      rw [Polynomial.map_sub, Polynomial.map_pow, hpow]
    rw [heq]; exact lt_of_le_of_lt Polynomial.degree_map_le hrem
  have hrem_M : (M ^ d - M ^ d).degree < ((d - 1) * q : ℕ) := by
    rw [sub_self, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  have hd_reg : IsRegular (d : F) := by
    have hu : IsUnit (d : F) := by rw [← map_natCast φ d]; exact hd_unit.map φ
    exact hu.isRegular
  exact PlaneApproxRoot.approxRoot_unique hd hd_reg hM₀_map_monic hM
    hM₀_map_deg rfl hrem_map hrem_M

/-! ### 4. The `DiskTower` Structure and Structural Properties -/

/-- Inductive Sathaye disk tower of height `t ≥ 1` over `D : DvrPlaneRing V K κ`. -/
public structure DiskTower {V K κ : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] [Field κ] [CharZero κ]
    (D : DvrPlaneRing V K κ) where
  /-- Height `t ≥ 1` of the disk tower. -/
  t : ℕ
  ht : 1 ≤ t
  /-- Degree jump sequence `e_j ≥ 2` for `j < t`. -/
  e : ℕ → ℕ
  /-- Valuation jump sequence `r_j ≥ 1` for `1 ≤ j ≤ t`. -/
  r : ℕ → ℕ
  /-- Residue tower generators `z_j ∈ κ[X]`. -/
  z : ℕ → κ[X]
  /-- Lifted tower generators `Z_j ∈ A ⊆ K[X][Y]`. -/
  Z : ℕ → K[X][X]
  hZ_mem : ∀ j ≤ t, Z j ∈ D.A
  /-- Monic-relation coefficients `c_j,n ∈ V[X]`. -/
  c : ℕ → ℕ → V[X]
  he_ge : ∀ j < t, 2 ≤ e j
  hr_pos : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ r j
  hZ0 : Z 0 = Polynomial.X
  hz0 : z 0 = D.g
  hρZ : ∀ j (hj : j < t), D.ρ ⟨Z j, hZ_mem j (le_of_lt hj)⟩ = Polynomial.C (z j)
  hrel : ∀ j < t,
    Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ r (j + 1)))) * Z (j + 1) =
      (Z j) ^ (e j) + ∑ n ∈ Finset.range (towerDeg e (j + 1)),
        D.embedVX (c j n) * monomProd e Z (j + 1) n
  hmin_deg : ∀ j < t,
    (minpoly (D.towerField z j) (algebraMap κ[X] (RatFunc κ) (z j))).natDegree = e j
  hρZt_not_mem : ∀ h : κ[X],
    D.ρ ⟨Z t, hZ_mem t le_rfl⟩ = Polynomial.C h → h ∉ D.towerSubalg z t
  /-- Witness element `w ∈ K_t \ C_t`. -/
  w : κ[X]
  hw_mem : algebraMap κ[X] (RatFunc κ) w ∈ D.towerField z t
  hw_not_mem : w ∉ D.towerSubalg z t

namespace DiskTower

variable {V K κ : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K] [Field κ] [CharZero κ]
  {D : DvrPlaneRing V K κ}

public theorem he_pos (T : DiskTower D) {j : ℕ} (hj : j < T.t) : 0 < T.e j :=
  lt_of_lt_of_le (by omega) (T.he_ge j hj)

private noncomputable def QStep (T : DiskTower D) : ℕ → (ℕ → V[X][X])
  | 0 => fun _ ↦ Polynomial.X
  | j + 1 =>
    let prev := T.QStep j
    let next := (prev j) ^ (T.e j) +
      ∑ n ∈ Finset.range (towerDeg T.e (j + 1)),
        Polynomial.C (Polynomial.C (D.π ^ (T.e j * towerExp T.e T.r j -
          ∑ i ∈ Finset.range (j + 1), towerDigit T.e i n * towerExp T.e T.r i)) * T.c j n) *
          monomProd T.e prev (j + 1) n
    fun i ↦ if i = j + 1 then next else prev i

/-- The cleared monic bivariate polynomials `Q_j = π^{R_j} Z_j ∈ V[X][Y]`. -/
public noncomputable def Q (T : DiskTower D) (j : ℕ) : V[X][X] := T.QStep j j

private theorem QStep_eq_of_le (T : DiskTower D) : ∀ j i, i ≤ j → T.QStep j i = T.Q i := by
  intro j; induction j with
  | zero => intro i hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl
  | succ k ih =>
    intro i hi; rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · simp only [QStep, Nat.ne_of_lt hlt, ↓reduceIte]; exact ih i (Nat.lt_succ_iff.mp hlt)

@[simp] public theorem Q_zero (T : DiskTower D) : T.Q 0 = Polynomial.X := by rfl

public theorem Q_succ (T : DiskTower D) (j : ℕ) :
    T.Q (j + 1) = (T.Q j) ^ (T.e j) +
      ∑ n ∈ Finset.range (towerDeg T.e (j + 1)),
        Polynomial.C (Polynomial.C (D.π ^ (T.e j * towerExp T.e T.r j -
          ∑ i ∈ Finset.range (j + 1), towerDigit T.e i n * towerExp T.e T.r i)) * T.c j n) *
          monomProd T.e T.Q (j + 1) n := by
  change T.QStep (j + 1) (j + 1) = _
  simp only [QStep, ↓reduceIte]; rw [T.QStep_eq_of_le j j le_rfl]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [T.QStep_eq_of_le j i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Product of monic polynomials is monic with `natDegree` equal to the sum of `natDegree`s. -/
public theorem monic_and_natDegree_prod {R ι : Type*} [CommRing R]
    (s : Finset ι) (P : ι → R[X]) (hP : ∀ i ∈ s, (P i).Monic) :
    (∏ i ∈ s, P i).Monic ∧ (∏ i ∈ s, P i).natDegree = ∑ i ∈ s, (P i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have haM : (P a).Monic := hP a (Finset.mem_insert_self a s)
    obtain ⟨hsM, hsD⟩ := ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    exact ⟨haM.mul hsM, by rw [haM.natDegree_mul hsM, hsD]⟩

/-- For monic polynomials `P i` of degrees `towerDeg e i`, each mixed-radix monomial product
`monomProd e P m n` (`n < towerDeg e m`) is monic of `natDegree = n`. -/
public theorem monic_and_natDegree_monomProd {R : Type*} [CommRing R]
    {e : ℕ → ℕ} {P : ℕ → R[X]} {m : ℕ} (he : ∀ i < m, 0 < e i)
    (hP : ∀ i < m, (P i).Monic ∧ (P i).natDegree = towerDeg e i) {n : ℕ}
    (hn : n < towerDeg e m) :
    (monomProd e P m n).Monic ∧ (monomProd e P m n).natDegree = n := by
  have hfac : ∀ i ∈ Finset.range m, ((P i) ^ towerDigit e i n).Monic := fun i hi ↦
    (hP i (Finset.mem_range.mp hi)).1.pow _
  obtain ⟨hM, hD⟩ := monic_and_natDegree_prod (Finset.range m)
    (fun i ↦ (P i) ^ towerDigit e i n) hfac
  refine ⟨hM, ?_⟩
  rw [monomProd, hD]
  have hsum : ∑ i ∈ Finset.range m, ((P i) ^ towerDigit e i n).natDegree =
      ∑ i ∈ Finset.range m, towerDigit e i n * towerDeg e i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hPiM, hPiD⟩ := hP i (Finset.mem_range.mp hi)
    rw [hPiM.natDegree_pow, hPiD]
  rw [hsum, sum_towerDigit_mul_towerDeg he hn]

private theorem degree_C_mul_lt_of_monic_natDegree_lt {R : Type*} [CommRing R]
    (a : R) {P : R[X]} {d : ℕ} (hd : P.natDegree < d) :
    (Polynomial.C a * P).degree < (d : WithBot ℕ) := by
  by_cases h0 : Polynomial.C a * P = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree h0]
    exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le a P) hd)

public theorem Q_props (T : DiskTower D) : ∀ j ≤ T.t,
    (T.Q j).Monic ∧ (T.Q j).natDegree = towerDeg T.e j ∧
      Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ towerExp T.e T.r j))) * T.Z j =
        D.embedV (T.Q j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjt
    cases j with
    | zero =>
      refine ⟨by rw [Q_zero]; exact Polynomial.monic_X, by simp [Q_zero, towerDeg], ?_⟩
      simp [Q_zero, towerExp, T.hZ0, DvrPlaneRing.embedV]
    | succ k =>
      have hkt : k < T.t := hjt
      have hk_all : ∀ i ≤ k, (T.Q i).Monic ∧ (T.Q i).natDegree = towerDeg T.e i ∧
          Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ towerExp T.e T.r i))) * T.Z i =
            D.embedV (T.Q i) :=
        fun i hi ↦ ih i (Nat.lt_succ_of_le hi) (le_trans hi (le_of_lt hkt))
      have he_le : ∀ i ≤ k, 0 < T.e i := fun i hi ↦ T.he_pos (lt_of_le_of_lt hi hkt)
      have he_lt : ∀ i < k + 1, 0 < T.e i := fun i hi ↦ he_le i (Nat.lt_succ_iff.mp hi)
      let main : V[X][X] := (T.Q k) ^ (T.e k)
      let rest : V[X][X] :=
        ∑ n ∈ Finset.range (towerDeg T.e (k + 1)),
          Polynomial.C (Polynomial.C (D.π ^ (T.e k * towerExp T.e T.r k -
            ∑ i ∈ Finset.range (k + 1), towerDigit T.e i n * towerExp T.e T.r i)) * T.c k n) *
            monomProd T.e T.Q (k + 1) n
      have hmainM : main.Monic := (hk_all k le_rfl).1.pow (T.e k)
      have hmainD : main.natDegree = towerDeg T.e (k + 1) := by
        rw [(hk_all k le_rfl).1.natDegree_pow, (hk_all k le_rfl).2.1, towerDeg]
      have hrest_deg : rest.degree < main.degree := by
        rw [Polynomial.degree_eq_natDegree hmainM.ne_zero, hmainD]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro n hn
        have hnlt : n < towerDeg T.e (k + 1) := Finset.mem_range.mp hn
        obtain ⟨_, hmnD⟩ := monic_and_natDegree_monomProd he_lt
          (fun i hi ↦ ⟨(hk_all i (Nat.lt_succ_iff.mp hi)).1,
            (hk_all i (Nat.lt_succ_iff.mp hi)).2.1⟩) hnlt
        exact degree_C_mul_lt_of_monic_natDegree_lt _ (by omega)
      have hQ_eq : T.Q (k + 1) = main + rest := T.Q_succ k
      refine ⟨?_, ?_, ?_⟩
      · rw [hQ_eq]; exact hmainM.add_of_left hrest_deg
      · rw [hQ_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hrest_deg, hmainD]
      · rw [towerExp, pow_add, map_mul, map_mul, map_mul, mul_assoc, T.hrel k hkt, mul_add]
        rw [hQ_eq, map_add, map_pow, map_sum]
        congr 1
        · have hpow_k : Polynomial.C (Polynomial.C (algebraMap V K
              (D.π ^ (T.e k * towerExp T.e T.r k)))) =
              (Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ towerExp T.e T.r k)))) ^
                T.e k := by
            rw [mul_comm, pow_mul, map_pow, map_pow, map_pow]
          rw [← map_pow, hpow_k, ← mul_pow, (hk_all k le_rfl).2.2]
          exact (map_pow D.embedV _ _).symm
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          set S := ∑ i ∈ Finset.range (k + 1), towerDigit T.e i n * towerExp T.e T.r i
          have hS_le : S ≤ T.e k * towerExp T.e T.r k :=
            sum_towerDigit_mul_towerExp_le T.e T.r k he_le n
          have hπ_split : D.π ^ (T.e k * towerExp T.e T.r k) =
              D.π ^ (T.e k * towerExp T.e T.r k - S) *
                ∏ i ∈ Finset.range (k + 1),
                  (D.π ^ towerExp T.e T.r i) ^ towerDigit T.e i n := by
            have hprod : ∏ i ∈ Finset.range (k + 1),
                (D.π ^ towerExp T.e T.r i) ^ towerDigit T.e i n = D.π ^ S := by
              rw [← Finset.prod_pow_eq_pow_sum]
              refine Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
            rw [hprod, ← pow_add, Nat.sub_add_cancel hS_le]
          have hC_split : Polynomial.C (Polynomial.C (algebraMap V K
              (D.π ^ (T.e k * towerExp T.e T.r k)))) =
              Polynomial.C (Polynomial.C (algebraMap V K
                (D.π ^ (T.e k * towerExp T.e T.r k - S)))) *
              ∏ i ∈ Finset.range (k + 1),
                (Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ towerExp T.e T.r i)))) ^
                  towerDigit T.e i n := by
            rw [hπ_split, map_mul, map_mul, map_mul, map_prod, map_prod, map_prod]
            congr 1
            refine Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, map_pow, map_pow]
          have hprod_Z : (∏ i ∈ Finset.range (k + 1),
              (Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ towerExp T.e T.r i)))) ^
                towerDigit T.e i n) * monomProd T.e T.Z (k + 1) n =
              D.embedV (monomProd T.e T.Q (k + 1) n) := by
            rw [monomProd, ← Finset.prod_mul_distrib, map_monomProd, monomProd]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            rw [← mul_pow, (hk_all i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2.2]
          have hcoeff : Polynomial.C (Polynomial.C (algebraMap V K
              (D.π ^ (T.e k * towerExp T.e T.r k - S)))) * D.embedVX (T.c k n) =
              D.embedV (Polynomial.C (Polynomial.C (D.π ^ (T.e k * towerExp T.e T.r k - S)) *
                T.c k n)) := by
            simp only [DvrPlaneRing.embedVX, DvrPlaneRing.embedV, RingHom.comp_apply,
              Polynomial.coe_mapRingHom, Polynomial.map_C, map_mul]
          rw [← map_pow, map_mul, ← hcoeff, ← hprod_Z, hC_split]
          ring

public theorem Q_monic (T : DiskTower D) {j : ℕ} (hj : j ≤ T.t) : (T.Q j).Monic :=
  (T.Q_props j hj).1

public theorem Q_natDegree (T : DiskTower D) {j : ℕ} (hj : j ≤ T.t) :
    (T.Q j).natDegree = towerDeg T.e j :=
  (T.Q_props j hj).2.1

public theorem embedV_Q (T : DiskTower D) {j : ℕ} (hj : j ≤ T.t) :
    Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ towerExp T.e T.r j))) * T.Z j =
      D.embedV (T.Q j) :=
  (T.Q_props j hj).2.2

public theorem Z_eq_C_inv_mul_embedV_Q (T : DiskTower D) {j : ℕ} (hj : j ≤ T.t) :
    T.Z j = Polynomial.C (Polynomial.C ((algebraMap V K (D.π ^ towerExp T.e T.r j))⁻¹)) *
      D.embedV (T.Q j) := by
  have hc : algebraMap V K (D.π ^ towerExp T.e T.r j) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ D.πK_ne_zero
  rw [← T.embedV_Q hj, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc,
    map_one, map_one, one_mul]

public theorem Z_natDegree (T : DiskTower D) {j : ℕ} (hj : j ≤ T.t) :
    (T.Z j).natDegree = towerDeg T.e j := by
  have hc : algebraMap V K (D.π ^ towerExp T.e T.r j) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ D.πK_ne_zero
  have hC : (Polynomial.C ((algebraMap V K (D.π ^ towerExp T.e T.r j))⁻¹) : K[X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (inv_ne_zero hc)
  rw [T.Z_eq_C_inv_mul_embedV_Q hj, Polynomial.natDegree_C_mul hC]
  change ((T.Q j).map _).natDegree = towerDeg T.e j
  rw [(T.Q_monic hj).natDegree_map, T.Q_natDegree hj]

public theorem Z_leadingCoeff (T : DiskTower D) {j : ℕ} (hj : j ≤ T.t) :
    (T.Z j).leadingCoeff =
      Polynomial.C ((algebraMap V K (D.π ^ towerExp T.e T.r j))⁻¹) := by
  have hM : (D.embedV (T.Q j)).Monic := (T.Q_monic hj).map _
  rw [T.Z_eq_C_inv_mul_embedV_Q hj, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    hM.leadingCoeff, mul_one]

public theorem monomProd_Z_eq_C_inv_mul_embedV_Q (T : DiskTower D)
    {k : ℕ} (hk : k ≤ T.t) (n : ℕ) :
    monomProd T.e T.Z k n =
      Polynomial.C (Polynomial.C ((algebraMap V K
        (D.π ^ ∑ i ∈ Finset.range k, towerDigit T.e i n * towerExp T.e T.r i))⁻¹)) *
        D.embedV (monomProd T.e T.Q k n) := by
  rw [monomProd, map_monomProd, monomProd]
  have h1 : ∀ i ∈ Finset.range k, (T.Z i) ^ towerDigit T.e i n =
      Polynomial.C (Polynomial.C
        ((algebraMap V K (D.π ^ (towerDigit T.e i n * towerExp T.e T.r i)))⁻¹)) *
        (D.embedV (T.Q i)) ^ towerDigit T.e i n := by
    intro i hi
    have hit : i ≤ T.t := le_trans (le_of_lt (Finset.mem_range.mp hi)) hk
    rw [T.Z_eq_C_inv_mul_embedV_Q hit, mul_pow, ← map_pow, ← map_pow, inv_pow, ← map_pow,
      ← pow_mul, mul_comm (towerExp T.e T.r i)]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
  congr 1
  rw [← map_prod, ← map_prod]
  congr 2
  rw [Finset.prod_inv_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]

public theorem monomProd_Z_natDegree (T : DiskTower D) {k : ℕ} (hk : k ≤ T.t) {n : ℕ}
    (hn : n < towerDeg T.e k) :
    (monomProd T.e T.Z k n).natDegree = n := by
  have hc : algebraMap V K
      (D.π ^ ∑ i ∈ Finset.range k, towerDigit T.e i n * towerExp T.e T.r i) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ D.πK_ne_zero
  have hC : (Polynomial.C ((algebraMap V K
      (D.π ^ ∑ i ∈ Finset.range k,
        towerDigit T.e i n * towerExp T.e T.r i))⁻¹) : K[X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (inv_ne_zero hc)
  obtain ⟨hQM, hQD⟩ := monic_and_natDegree_monomProd
    (fun i hi ↦ T.he_pos (lt_of_lt_of_le hi hk))
    (fun i hi ↦ ⟨T.Q_monic (le_trans (le_of_lt hi) hk),
      T.Q_natDegree (le_trans (le_of_lt hi) hk)⟩) hn
  rw [T.monomProd_Z_eq_C_inv_mul_embedV_Q hk n, Polynomial.natDegree_C_mul hC]
  change ((monomProd T.e T.Q k n).map _).natDegree = n
  rw [hQM.natDegree_map, hQD]

public theorem monomProd_Z_leadingCoeff (T : DiskTower D) {k : ℕ} (hk : k ≤ T.t) {n : ℕ}
    (hn : n < towerDeg T.e k) :
    (monomProd T.e T.Z k n).leadingCoeff =
      Polynomial.C ((algebraMap V K
        (D.π ^ ∑ i ∈ Finset.range k, towerDigit T.e i n * towerExp T.e T.r i))⁻¹) := by
  obtain ⟨hQM, _⟩ := monic_and_natDegree_monomProd
    (fun i hi ↦ T.he_pos (lt_of_lt_of_le hi hk))
    (fun i hi ↦ ⟨T.Q_monic (le_trans (le_of_lt hi) hk),
      T.Q_natDegree (le_trans (le_of_lt hi) hk)⟩) hn
  have hM : (D.embedV (monomProd T.e T.Q k n)).Monic := hQM.map _
  rw [T.monomProd_Z_eq_C_inv_mul_embedV_Q hk n, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, hM.leadingCoeff, mul_one]

/-- Helper: reduction of `monomProd e Z m n` under `D.ρ`. -/
public theorem ρ_monomProd_eq {e : ℕ → ℕ} {z : ℕ → κ[X]} {Z : ℕ → K[X][X]} {m : ℕ}
    (hZ_mem : ∀ i < m, Z i ∈ D.A)
    (hρZ : ∀ i (hi : i < m), D.ρ ⟨Z i, hZ_mem i hi⟩ = Polynomial.C (z i)) (n : ℕ) :
    ∃ hmem : monomProd e Z m n ∈ D.A,
      D.ρ ⟨monomProd e Z m n, hmem⟩ = Polynomial.C (monomProd e z m n) := by
  have hmem : monomProd e Z m n ∈ D.A :=
    Subalgebra.prod_mem D.A fun i hi ↦ pow_mem (hZ_mem i (Finset.mem_range.mp hi)) _
  refine ⟨hmem, ?_⟩
  have hprod : ∀ s : Finset ℕ, (hs : ∀ i ∈ s, i < m) →
      ∃ hm : (∏ i ∈ s, (Z i) ^ towerDigit e i n) ∈ D.A,
        D.ρ ⟨∏ i ∈ s, (Z i) ^ towerDigit e i n, hm⟩ =
          Polynomial.C (∏ i ∈ s, (z i) ^ towerDigit e i n) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨one_mem D.A, ?_⟩
      change D.ρ 1 = Polynomial.C 1
      rw [map_one, map_one]
    | insert a s ha ih =>
      intro hs
      obtain ⟨hms, hρs⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      have ha_lt : a < m := hs a (Finset.mem_insert_self a s)
      have hma : (Z a) ^ towerDigit e a n ∈ D.A := pow_mem (hZ_mem a ha_lt) _
      refine ⟨by rw [Finset.prod_insert ha]; exact mul_mem hma hms, ?_⟩
      have hEq : (⟨∏ i ∈ insert a s, (Z i) ^ towerDigit e i n, by
          rw [Finset.prod_insert ha]; exact mul_mem hma hms⟩ : D.A) =
          (⟨Z a, hZ_mem a ha_lt⟩ : D.A) ^ towerDigit e a n *
            ⟨∏ i ∈ s, (Z i) ^ towerDigit e i n, hms⟩ := by
        apply Subtype.ext; simp [Finset.prod_insert ha]
      rw [hEq, map_mul, map_pow, hρZ a ha_lt, hρs, ← map_pow, ← map_mul,
        Finset.prod_insert ha]
  obtain ⟨_, hρ'⟩ := hprod (Finset.range m) fun i hi ↦ Finset.mem_range.mp hi
  exact hρ'

/-- Reducing `T.hrel j` modulo `π` expresses `z j ^ e j` as a `κ[f]`-linear combination of
`monomProd e z (j + 1) n` for `n < D_{j+1}`. -/
public theorem z_pow_eq_sum (T : DiskTower D) {j : ℕ} (hj : j < T.t) :
    (T.z j) ^ (T.e j) =
      ∑ n ∈ Finset.range (towerDeg T.e (j + 1)),
        ((-T.c j n).map D.res).comp D.f * monomProd T.e T.z (j + 1) n := by
  have hZ_lt : ∀ i < j + 1, T.Z i ∈ D.A :=
    fun i hi ↦ T.hZ_mem i (le_trans (Nat.lt_succ_iff.mp hi) (le_of_lt hj))
  have hρ_lt : ∀ i (hi : i < j + 1), D.ρ ⟨T.Z i, hZ_lt i hi⟩ = Polynomial.C (T.z i) :=
    fun i hi ↦ T.hρZ i (lt_of_le_of_lt (Nat.lt_succ_iff.mp hi) hj)
  have hLHS_mem : Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ T.r (j + 1)))) *
      T.Z (j + 1) ∈ D.A :=
    mul_mem (D.A.algebraMap_mem _) (T.hZ_mem (j + 1) hj)
  have hLHS_ρ : D.ρ ⟨_, hLHS_mem⟩ = 0 := by
    have hsub : (⟨Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ T.r (j + 1)))) *
        T.Z (j + 1), hLHS_mem⟩ : D.A) =
        algebraMap V D.A (D.π ^ T.r (j + 1)) * ⟨T.Z (j + 1), T.hZ_mem (j + 1) hj⟩ :=
      Subtype.ext rfl
    rw [hsub, map_mul, D.hρ_alg, map_pow, D.res_π,
      zero_pow (Nat.ne_of_gt (T.hr_pos (j + 1) (Nat.succ_pos j) hj)), map_zero, map_zero,
      zero_mul]
  have hsum_mem : ∀ s : Finset ℕ,
      ∃ hm : (∑ n ∈ s, D.embedVX (T.c j n) * monomProd T.e T.Z (j + 1) n) ∈ D.A,
        D.ρ ⟨∑ n ∈ s, D.embedVX (T.c j n) * monomProd T.e T.Z (j + 1) n, hm⟩ =
          Polynomial.C (∑ n ∈ s, ((T.c j n).map D.res).comp D.f *
            monomProd T.e T.z (j + 1) n) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨zero_mem D.A, ?_⟩
      change D.ρ 0 = Polynomial.C 0
      rw [map_zero, map_zero]
    | insert a s ha ih =>
      obtain ⟨hms, hρs⟩ := ih
      obtain ⟨hmm, hρm⟩ := ρ_monomProd_eq hZ_lt hρ_lt a
      have hma : D.embedVX (T.c j a) * monomProd T.e T.Z (j + 1) a ∈ D.A :=
        mul_mem (D.embedVX_mem _) hmm
      refine ⟨by rw [Finset.sum_insert ha]; exact add_mem hma hms, ?_⟩
      have hEq : (⟨∑ n ∈ insert a s, D.embedVX (T.c j n) * monomProd T.e T.Z (j + 1) n, by
          rw [Finset.sum_insert ha]; exact add_mem hma hms⟩ : D.A) =
          ⟨D.embedVX (T.c j a), D.embedVX_mem _⟩ * ⟨monomProd T.e T.Z (j + 1) a, hmm⟩ +
            ⟨∑ n ∈ s, D.embedVX (T.c j n) * monomProd T.e T.Z (j + 1) n, hms⟩ := by
        apply Subtype.ext; simp [Finset.sum_insert ha]
      rw [hEq, map_add, map_mul, D.ρ_embedVX, hρm, hρs, ← map_mul, ← map_add,
        Finset.sum_insert ha]
  obtain ⟨hsm, hρs⟩ := hsum_mem (Finset.range (towerDeg T.e (j + 1)))
  have hRHS_eq : (⟨Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ T.r (j + 1)))) *
      T.Z (j + 1), hLHS_mem⟩ : D.A) =
      (⟨T.Z j, T.hZ_mem j (le_of_lt hj)⟩ : D.A) ^ T.e j +
        ⟨∑ n ∈ Finset.range (towerDeg T.e (j + 1)),
          D.embedVX (T.c j n) * monomProd T.e T.Z (j + 1) n, hsm⟩ := by
    apply Subtype.ext; exact T.hrel j hj
  rw [hRHS_eq, map_add, map_pow, T.hρZ j hj, hρs, ← map_pow, ← map_add] at hLHS_ρ
  have hzero : (T.z j) ^ (T.e j) + ∑ n ∈ Finset.range (towerDeg T.e (j + 1)),
      ((T.c j n).map D.res).comp D.f * monomProd T.e T.z (j + 1) n = 0 :=
    Polynomial.C_injective (by simpa using hLHS_ρ)
  calc (T.z j) ^ (T.e j)
      = -(∑ n ∈ Finset.range (towerDeg T.e (j + 1)),
          ((T.c j n).map D.res).comp D.f * monomProd T.e T.z (j + 1) n) :=
        eq_neg_of_add_eq_zero_left hzero
    _ = ∑ n ∈ Finset.range (towerDeg T.e (j + 1)),
          ((-T.c j n).map D.res).comp D.f * monomProd T.e T.z (j + 1) n := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Polynomial.map_neg, Polynomial.neg_comp, neg_mul]

/-- Characterization of `D.towerSubalg z 0 = κ[f]`. -/
public theorem mem_towerSubalg_zero_iff (D : DvrPlaneRing V K κ) (z : ℕ → κ[X]) (h : κ[X]) :
    h ∈ D.towerSubalg z 0 ↔ ∃ a : κ[X], h = a.comp D.f := by
  constructor
  · intro hh
    let S : Subalgebra κ κ[X] :=
      { carrier := {q : κ[X] | ∃ a : κ[X], q = a.comp D.f}
        mul_mem' := by
          rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
          exact ⟨a * b, (Polynomial.mul_comp a b D.f).symm⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
          exact ⟨a + b, by rw [Polynomial.add_comp]⟩
        zero_mem' := ⟨0, by simp⟩
        algebraMap_mem' := fun c ↦ ⟨Polynomial.C c, by simp⟩ }
    have hle : D.towerSubalg z 0 ≤ S := by
      rw [DvrPlaneRing.towerSubalg, Algebra.adjoin_le_iff]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, hi, _⟩
      · exact ⟨Polynomial.X, by simp⟩
      · exact (Nat.not_lt_zero i hi).elim
    exact hle hh
  · rintro ⟨a, rfl⟩
    exact D.mem_towerSubalg_of_comp_f z 0 a

/-- Every element of `C_j` (`j ≤ T.t`) is a `κ[f]`-linear combination of the mixed-radix
monomials `monomProd e z j n` (`n < D_j`). -/
public theorem towerSubalg_span (T : DiskTower D) : ∀ j ≤ T.t, ∀ h ∈ D.towerSubalg T.z j,
    ∃ a : ℕ → κ[X],
      h = ∑ n ∈ Finset.range (towerDeg T.e j), (a n).comp D.f * monomProd T.e T.z j n := by
  intro j
  induction j with
  | zero =>
    intro _ h hh
    obtain ⟨a, rfl⟩ := mem_towerSubalg_zero_iff D T.z h |>.mp hh
    exact ⟨fun _ ↦ a, by simp [towerDeg, monomProd]⟩
  | succ k ih =>
    intro hk1
    have hkt : k < T.t := hk1
    refine D.towerSubalg_succ_span k (fun i hi ↦ T.he_pos (lt_of_le_of_lt hi hkt))
      (ih (le_of_lt hkt)) ⟨fun n ↦ (-T.c k n).map D.res, T.z_pow_eq_sum hkt⟩

private theorem isIntegral_z_towerField (T : DiskTower D) {k : ℕ} (hkt : k < T.t) :
    IsIntegral (D.towerField T.z k) (algebraMap κ[X] (RatFunc κ) (T.z k)) := by
  let Ek := D.towerField T.z k
  let α : RatFunc κ := algebraMap κ[X] (RatFunc κ) (T.z k)
  have hek : ∀ i < k, 0 < T.e i := fun i hi ↦ T.he_pos (lt_trans hi hkt)
  let coeffK : ℕ → κ[X] := fun r ↦
    ∑ m ∈ Finset.range (towerDeg T.e k),
      ((-T.c k (m + r * towerDeg T.e k)).map D.res).comp D.f * monomProd T.e T.z k m
  have hcoeffK_mem : ∀ r, algebraMap κ[X] (RatFunc κ) (coeffK r) ∈ Ek := fun r ↦ by
    refine D.towerSubalg_mem_towerField T.z k ?_
    refine Subalgebra.sum_mem _ fun m _ ↦ mul_mem (D.mem_towerSubalg_of_comp_f T.z k _) ?_
    exact Subalgebra.prod_mem _ fun i hi ↦
      pow_mem (D.mem_towerSubalg_of_lt T.z (Finset.mem_range.mp hi)) _
  let P : Ek[X] := Polynomial.X ^ T.e k - ∑ r ∈ Finset.range (T.e k),
    Polynomial.C (⟨algebraMap κ[X] (RatFunc κ) (coeffK r), hcoeffK_mem r⟩ : Ek) *
      Polynomial.X ^ r
  have hP_monic : P.Monic := by
    have hdeg : (∑ r ∈ Finset.range (T.e k),
        Polynomial.C (⟨algebraMap κ[X] (RatFunc κ) (coeffK r), hcoeffK_mem r⟩ : Ek) *
          Polynomial.X ^ r).degree < (Polynomial.X ^ T.e k : Ek[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro r hr
      exact degree_C_mul_lt_of_monic_natDegree_lt _
        (by rw [Polynomial.natDegree_X_pow]; exact Finset.mem_range.mp hr)
    exact (Polynomial.monic_X_pow (T.e k)).sub_of_left hdeg
  refine ⟨P, hP_monic, ?_⟩
  change Polynomial.aeval α P = 0
  simp only [P, map_sub, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [sub_eq_zero]
  have hpow := congrArg (algebraMap κ[X] (RatFunc κ)) (T.z_pow_eq_sum hkt)
  rw [map_pow, towerDeg, DvrPlaneRing.sum_range_mul_eq, map_sum] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrew : ∑ m ∈ Finset.range (towerDeg T.e k),
      ((-T.c k (m + r * towerDeg T.e k)).map D.res).comp D.f *
        monomProd T.e T.z (k + 1) (m + r * towerDeg T.e k) =
      coeffK r * T.z k ^ r := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [monomProd_succ_add_mul T.z hek (Finset.mem_range.mp hm) (Finset.mem_range.mp hr),
      mul_assoc]
  change algebraMap κ[X] (RatFunc κ) _ = algebraMap κ[X] (RatFunc κ) (coeffK r) * α ^ r
  rw [hrew, map_mul, map_pow]

private theorem towerField_basis_step (T : DiskTower D) {k : ℕ} (hkt : k < T.t)
    (bk : Module.Basis (Fin (towerDeg T.e k)) D.K0 (D.towerField T.z k))
    (hbk : ∀ n : Fin (towerDeg T.e k),
      (bk n : RatFunc κ) = algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z k n.1)) :
    ∃ b : Module.Basis (Fin (towerDeg T.e (k + 1))) D.K0 (D.towerField T.z (k + 1)),
      ∀ n : Fin (towerDeg T.e (k + 1)),
        (b n : RatFunc κ) = algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z (k + 1) n.1) := by
  let Ek := D.towerField T.z k
  let Ek1 := D.towerField T.z (k + 1)
  let α : RatFunc κ := algebraMap κ[X] (RatFunc κ) (T.z k)
  have hek : ∀ i < k, 0 < T.e i := fun i hi ↦ T.he_pos (lt_trans hi hkt)
  have hDk_pos : 0 < towerDeg T.e k := towerDeg_pos hek
  have hα_int : IsIntegral Ek α := T.isIntegral_z_towerField hkt
  let Eα := IntermediateField.adjoin Ek ({α} : Set (RatFunc κ))
  let pb := IntermediateField.adjoin.powerBasis hα_int
  have hpb_dim : pb.dim = T.e k := by
    rw [IntermediateField.adjoin.powerBasis_dim, T.hmin_deg k hkt]
  have hpb_gen : (pb.gen : RatFunc κ) = α := rfl
  have hpb_li : LinearIndependent Ek (fun r : Fin (T.e k) ↦ α ^ r.1) := by
    have h2 := LinearIndependent.map' pb.basis.linearIndependent Eα.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    convert h2.comp (finCongr hpb_dim.symm) (finCongr hpb_dim.symm).injective using 1
    ext r; simp [PowerBasis.coe_basis, hpb_gen]
  let v : Fin (towerDeg T.e (k + 1)) → Ek1 := fun n ↦
    ⟨algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z (k + 1) n.1),
      D.towerSubalg_mem_towerField T.z (k + 1) (Subalgebra.prod_mem _ fun i hi ↦
        pow_mem (D.mem_towerSubalg_of_lt T.z (Finset.mem_range.mp hi)) _)⟩
  let idxEquiv : Fin (T.e k) × Fin (towerDeg T.e k) ≃ Fin (towerDeg T.e (k + 1)) :=
    { toFun := fun p ↦ ⟨p.2.1 + p.1.1 * towerDeg T.e k, by
        simp only [towerDeg]
        have h1 : p.1.1 + 1 ≤ T.e k := p.1.2
        calc p.2.1 + p.1.1 * towerDeg T.e k
            < towerDeg T.e k + p.1.1 * towerDeg T.e k := Nat.add_lt_add_right p.2.2 _
          _ = (p.1.1 + 1) * towerDeg T.e k := by ring
          _ ≤ T.e k * towerDeg T.e k := Nat.mul_le_mul_right _ h1⟩
      invFun := fun n ↦
        (⟨n.1 / towerDeg T.e k, (Nat.div_lt_iff_lt_mul hDk_pos).mpr
          (by have := n.2; simp only [towerDeg] at this; exact this)⟩,
         ⟨n.1 % towerDeg T.e k, Nat.mod_lt _ hDk_pos⟩)
      left_inv := fun ⟨r, m⟩ ↦ by
        ext
        · simp [Nat.add_mul_div_right _ _ hDk_pos, Nat.div_eq_of_lt m.2]
        · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.2]
      right_inv := fun n ↦ by
        ext; dsimp only; linarith [Nat.mod_add_div n.1 (towerDeg T.e k)] }
  have hv_idx : ∀ (r : Fin (T.e k)) (m : Fin (towerDeg T.e k)),
      (v (idxEquiv (r, m)) : RatFunc κ) = (bk m : RatFunc κ) * α ^ r.1 := fun r m ↦ by
    change algebraMap κ[X] (RatFunc κ)
        (monomProd T.e T.z (k + 1) (m.1 + r.1 * towerDeg T.e k)) =
      (bk m : RatFunc κ) * α ^ r.1
    rw [monomProd_succ_add_mul T.z hek m.2 r.2, map_mul, map_pow, hbk m]
  have hcoe_sum : ∀ (f : Fin (towerDeg T.e (k + 1)) → D.K0)
      (g : Fin (towerDeg T.e (k + 1)) → Ek1),
      ((∑ n : Fin (towerDeg T.e (k + 1)), f n • g n : Ek1) : RatFunc κ) =
        ∑ n : Fin (towerDeg T.e (k + 1)), (f n : RatFunc κ) * (g n : RatFunc κ) :=
    fun f g ↦ by simp [Algebra.smul_def]
  have hv_li : LinearIndependent D.K0 v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc n
    have hc_val : ∑ j : Fin (towerDeg T.e (k + 1)),
        (c j : RatFunc κ) * (v j : RatFunc κ) = 0 := by
      rw [← hcoe_sum c v, hc]; rfl
    rw [← Equiv.sum_comp idxEquiv, Fintype.sum_prod_type] at hc_val
    have hcomb : ∑ r : Fin (T.e k),
        (∑ m : Fin (towerDeg T.e k), c (idxEquiv (r, m)) • bk m) • (α ^ r.1) = 0 := by
      rw [← hc_val]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hval : ((∑ m : Fin (towerDeg T.e k),
          c (idxEquiv (r, m)) • bk m : Ek) : RatFunc κ) =
          ∑ m : Fin (towerDeg T.e k),
            (c (idxEquiv (r, m)) : RatFunc κ) * (bk m : RatFunc κ) := by
        simp [Algebra.smul_def]
      rw [Algebra.smul_def]
      change ((∑ m : Fin (towerDeg T.e k), c (idxEquiv (r, m)) • bk m : Ek) : RatFunc κ) *
          α ^ r.1 = _
      rw [hval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [hv_idx r m, mul_assoc]
    have hcoeff_zero := Fintype.linearIndependent_iff.mp hpb_li _ hcomb
    have hbk_li := Fintype.linearIndependent_iff.mp bk.linearIndependent
    have hpair : c (idxEquiv (idxEquiv.symm n)) = 0 :=
      hbk_li (fun m ↦ c (idxEquiv ((idxEquiv.symm n).1, m)))
        (hcoeff_zero (idxEquiv.symm n).1) (idxEquiv.symm n).2
    simpa using hpair
  have hv_sp : ⊤ ≤ Submodule.span D.K0 (Set.range v) := by
    intro x _
    let y : Eα := ⟨x.1, (D.mem_towerField_succ_iff T.z k x.1).mp x.2⟩
    have hx_val : x.1 = ∑ r : Fin (T.e k),
        ((pb.basis.repr y (finCongr hpb_dim.symm r) : Ek) : RatFunc κ) * α ^ r.1 := by
      have h1 := congrArg Eα.val (pb.basis.sum_repr y).symm
      rw [map_sum] at h1
      change x.1 = _ at h1
      rw [h1, ← Equiv.sum_comp (finCongr hpb_dim.symm)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Algebra.smul_def, map_mul]; simp [PowerBasis.coe_basis, hpb_gen]
    let a : Fin (towerDeg T.e (k + 1)) → D.K0 := fun n ↦
      bk.repr (pb.basis.repr y (finCongr hpb_dim.symm (idxEquiv.symm n).1)) (idxEquiv.symm n).2
    have hx_sum : x = ∑ n : Fin (towerDeg T.e (k + 1)), a n • v n := by
      apply Subtype.ext
      rw [hcoe_sum a v, ← Equiv.sum_comp idxEquiv, Fintype.sum_prod_type, hx_val]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hbk_r := congrArg Ek.val (bk.sum_repr (pb.basis.repr y (finCongr hpb_dim.symm r))).symm
      rw [map_sum] at hbk_r
      have hbk_val : ((pb.basis.repr y (finCongr hpb_dim.symm r) : Ek) : RatFunc κ) =
          ∑ m : Fin (towerDeg T.e k),
            (bk.repr (pb.basis.repr y (finCongr hpb_dim.symm r)) m : RatFunc κ) *
              (bk m : RatFunc κ) := by simpa [Algebra.smul_def] using hbk_r
      rw [hbk_val, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have ha_eq : (a (idxEquiv (r, m)) : RatFunc κ) =
          (bk.repr (pb.basis.repr y (finCongr hpb_dim.symm r)) m : RatFunc κ) := by
        simp [a]
      rw [ha_eq, hv_idx r m, mul_assoc]
    rw [hx_sum]
    exact Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  exact ⟨Module.Basis.mk hv_li hv_sp, fun n ↦ by rw [Module.Basis.coe_mk]⟩

/-- For any `j ≤ T.t`, the mixed-radix monomials `monomProd T.e T.z j n` (`n < D_j`) form a
`D.K0`-basis of `D.towerField T.z j`. -/
public theorem towerField_basis (T : DiskTower D) : ∀ j ≤ T.t,
    ∃ b : Module.Basis (Fin (towerDeg T.e j)) D.K0 (D.towerField T.z j),
      ∀ n : Fin (towerDeg T.e j),
        (b n : RatFunc κ) = algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z j n.1) := by
  intro j
  induction j with
  | zero =>
    intro _
    let v : Fin (towerDeg T.e 0) → D.towerField T.z 0 := fun _ ↦ 1
    have hfin0 : ∀ a : Fin (towerDeg T.e 0), a = ⟨0, Nat.one_pos⟩ := fun a ↦
      Fin.ext (Nat.lt_one_iff.mp a.2)
    have hv_li : LinearIndependent D.K0 v := by
      rw [Fintype.linearIndependent_iff]; intro c hc i; rw [hfin0 i]
      have h1 : ∑ n : Fin (towerDeg T.e 0), c n • v n = c ⟨0, Nat.one_pos⟩ • (1 : _) :=
        Finset.sum_eq_single ⟨0, Nat.one_pos⟩ (fun b _ hb ↦ (hb (hfin0 b)).elim)
          (fun h' ↦ (h' (Finset.mem_univ _)).elim)
      rw [h1, Algebra.smul_def, mul_one] at hc
      exact (algebraMap D.K0 (D.towerField T.z 0)).injective (by simpa using hc)
    have hv_sp : ⊤ ≤ Submodule.span D.K0 (Set.range v) := by
      intro x _
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (by rw [← D.towerField_zero T.z]; exact x.2)
      have hx_eq : x = c • v ⟨0, Nat.one_pos⟩ :=
        Subtype.ext (by change x.1 = (c : RatFunc κ) * 1; rw [mul_one]; exact hc.symm)
      rw [hx_eq]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨0, Nat.one_pos⟩, rfl⟩)
    exact ⟨Module.Basis.mk hv_li hv_sp, fun n ↦ by rw [Module.Basis.coe_mk]; simp [v, monomProd]⟩
  | succ k ih =>
    intro hk1
    obtain ⟨bk, hbk⟩ := ih (le_of_lt hk1)
    exact T.towerField_basis_step hk1 bk hbk

private theorem finrank_dvd_of_finite_aux {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L] :
    Module.finrank F E ∣ Module.finrank F L :=
  ⟨Module.finrank E L, (Module.finrank_mul_finrank F E L).symm⟩

/-- The degree of `K_j / K_0` is `towerDeg T.e j`, and it divides `D.f.natDegree`. -/
public theorem towerDeg_dvd_natDegree_f (T : DiskTower D) {j : ℕ} (hj : j ≤ T.t) :
    towerDeg T.e j ∣ D.f.natDegree := by
  obtain ⟨b, _⟩ := T.towerField_basis j hj
  obtain ⟨_, hfin_K0, _⟩ := charpoly_multMatrix_field D.f D.hf
  have hfin_j : Module.finrank D.K0 (D.towerField T.z j) = towerDeg T.e j := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  change Module.finrank D.K0 (RatFunc κ) = D.f.natDegree at hfin_K0
  rw [← hfin_j, ← hfin_K0]
  exact @finrank_dvd_of_finite_aux D.K0 (D.towerField T.z j) (RatFunc κ) _ _ _ _ _ _ _

end DiskTower

end Polynomial.PlaneFibration
