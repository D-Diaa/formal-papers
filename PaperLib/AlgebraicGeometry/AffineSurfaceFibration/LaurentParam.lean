module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.ApproximateRoot
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-!
# Laurent Parametrization and Galois Automorphisms

This module builds the Laurent-series parametrization and Galois-conjugate factorization used in
the characteristic-zero proof of the Abhyankar–Moh–Suzuki epimorphism theorem:

1. **Power-series inversion & Laurent embedding** (`exists_laurent_param`): for a monic polynomial
   `x ∈ k[T]` of positive degree `m` over a characteristic-zero field `k`, constructs a Laurent
   series `t_u ∈ HahnSeries ℤ k` of order `-1` and leading coefficient `1` such that
   `Polynomial.aeval t_u x = HahnSeries.single (-m) 1`, and `Polynomial.aeval t_u p` has order
   `-p.natDegree` for every nonzero `p ∈ k[T]`.
2. **Galois automorphisms and factorization** (`sigmaAut`, `IsSigmaInv`, `PolyIsSigmaInv`,
   `sigmaAut_injective_of_X_mem_adjoin`, `factor_and_derivative_bound`): using a primitive `m`-th
   root of unity `ω`, defines the automorphism group `σ_r : HahnSeries ℤ k ≃+* HahnSeries ℤ k`,
   shows the `m` conjugates `σ_r Y₀` are pairwise distinct when `T ∈ k[x, y]`, factors
   `F_L = ∏_r (Y - σ_r Y₀)`, and establishes `-(m - 1) ≤ (F_L'(Y₀)).order`.
-/

@[expose] public section

namespace AbhyankarMohSuzuki

open Polynomial

/-! ### 0. Small HahnSeries helpers -/

lemma hahn_order_eq_of_orderTop_eq {Γ R : Type*} [LinearOrder Γ] [Zero Γ] [Zero R]
    {x : HahnSeries Γ R} {a : Γ} (h : x.orderTop = (a : WithTop Γ)) :
    x.order = a := by
  have hx : x ≠ 0 := HahnSeries.orderTop_ne_top.mp (by rw [h]; exact WithTop.coe_ne_top)
  rw [HahnSeries.order_of_ne hx]
  exact WithTop.coe_injective ((HahnSeries.orderTop_of_ne_zero hx).symm.trans h)

lemma hahn_algebraMap_eq_C {k : Type*} [Field k] (c : k) :
    algebraMap k (HahnSeries ℤ k) c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply']
  exact HahnSeries.ofPowerSeries_C c

private lemma hahn_C_orderTop {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [Semiring R] {c : R} (hc : c ≠ 0) :
    (HahnSeries.C c : HahnSeries Γ R).orderTop = (0 : Γ) := by
  simpa [HahnSeries.C_apply] using HahnSeries.orderTop_single (Γ := Γ) (a := (0 : Γ)) hc

lemma hahn_C_leadingCoeff {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [Semiring R] (c : R) :
    (HahnSeries.C c : HahnSeries Γ R).leadingCoeff = c := by
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.order_C, HahnSeries.C_apply,
    HahnSeries.coeff_single_same]

/-! ### 1. Power-series inversion and Laurent embedding -/

/-- Reciprocal polynomial `∑_{i=0}^m x_{m - i} S^i` of a polynomial `x` of degree `m`. -/
noncomputable def revPoly {k : Type*} [Semiring k] (x : Polynomial k) : Polynomial k :=
  ∑ i ∈ Finset.range (x.natDegree + 1), C (x.coeff (x.natDegree - i)) * X ^ i

private lemma revPoly_coeff_zero {k : Type*} [Semiring k] {x : Polynomial k} (hx : x.Monic) :
    (revPoly x).coeff 0 = 1 := by
  unfold revPoly
  change (lcoeff k 0) (∑ i ∈ Finset.range (x.natDegree + 1),
      C (x.coeff (x.natDegree - i)) * X ^ i) = 1
  rw [map_sum, Finset.sum_eq_single 0]
  · simp [hx.coeff_natDegree]
  · intro i _ hi
    simp [hi.symm]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

private lemma pow_mul_aeval_inv_eq_aeval_revPoly {k : Type*} [Field k] (x : Polynomial k)
    {s : HahnSeries ℤ k} (hs : s ≠ 0) :
    s ^ x.natDegree * Polynomial.aeval s⁻¹ x = Polynomial.aeval s (revPoly x) := by
  set m := x.natDegree
  have hxsum : x = ∑ i ∈ Finset.range (m + 1), C (x.coeff i) * X ^ i :=
    as_sum_range_C_mul_X_pow x
  conv_lhs => rw [hxsum]
  unfold revPoly
  change s ^ m * Polynomial.aeval s⁻¹ (∑ i ∈ Finset.range (m + 1), C (x.coeff i) * X ^ i) =
    Polynomial.aeval s (∑ i ∈ Finset.range (m + 1), C (x.coeff (m - i)) * X ^ i)
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, Finset.mul_sum]
  rw [← Finset.sum_range_reflect
    (fun j ↦ (algebraMap k (HahnSeries ℤ k) (x.coeff (m - j))) * s ^ j) (m + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub1 : m + 1 - 1 - i = m - i := by omega
  have hsub2 : m - (m - i) = i := by omega
  have hpow : s ^ m * (s⁻¹) ^ i = s ^ (m - i) := by
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero i hs), ← pow_add, Nat.sub_add_cancel him]
  rw [hsub1, hsub2, ← hpow]
  ring

private lemma powerSeries_coeff_mul_eq_zero_of_lt {k : Type*} [CommSemiring k]
    {A B : PowerSeries k} {M : ℕ} (hA : ∀ j < M, PowerSeries.coeff j A = 0) :
    ∀ j < M, PowerSeries.coeff j (A * B) = 0 := by
  intro j hj
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp1 : p.1 ≤ j := (Finset.HasAntidiagonal.mem_antidiagonal.mp hp) ▸ Nat.le_add_right p.1 p.2
  rw [hA p.1 (lt_of_le_of_lt hp1 hj), zero_mul]

private lemma powerSeries_coeff_eq_of_aeval_mod {k : Type*} [CommRing k]
    {S₁ S₂ : PowerSeries k} {M : ℕ}
    (hS : ∀ j < M, PowerSeries.coeff j S₁ = PowerSeries.coeff j S₂) (P : Polynomial k) :
    ∀ j < M, PowerSeries.coeff j (Polynomial.aeval S₁ P) =
      PowerSeries.coeff j (Polynomial.aeval S₂ P) := by
  have hsub : ∀ A B : PowerSeries k, (∀ j < M, PowerSeries.coeff j A = PowerSeries.coeff j B) →
      ∀ j < M, PowerSeries.coeff j (A - B) = 0 := by
    intro A B h j hj; rw [map_sub, h j hj, sub_self]
  have hmul : ∀ A₁ A₂ B₁ B₂ : PowerSeries k,
      (∀ j < M, PowerSeries.coeff j A₁ = PowerSeries.coeff j A₂) →
      (∀ j < M, PowerSeries.coeff j B₁ = PowerSeries.coeff j B₂) →
      ∀ j < M, PowerSeries.coeff j (A₁ * B₁) = PowerSeries.coeff j (A₂ * B₂) := by
    intro A₁ A₂ B₁ B₂ hA hB j hj
    have h1 : PowerSeries.coeff j ((A₁ - A₂) * B₁) = 0 :=
      powerSeries_coeff_mul_eq_zero_of_lt (hsub A₁ A₂ hA) j hj
    have h2 : PowerSeries.coeff j ((B₁ - B₂) * A₂) = 0 :=
      powerSeries_coeff_mul_eq_zero_of_lt (hsub B₁ B₂ hB) j hj
    have hdiff : A₁ * B₁ - A₂ * B₂ = (A₁ - A₂) * B₁ + (B₁ - B₂) * A₂ := by ring
    have h0 : PowerSeries.coeff j (A₁ * B₁ - A₂ * B₂) = 0 := by
      rw [hdiff, map_add, h1, h2, add_zero]
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  have hpow : ∀ n : ℕ, ∀ j < M, PowerSeries.coeff j (S₁ ^ n) = PowerSeries.coeff j (S₂ ^ n) := by
    intro n
    induction n with
    | zero => intro j _; rfl
    | succ n ihn =>
      intro j hj
      rw [pow_succ, pow_succ]
      exact hmul _ _ _ _ ihn hS j hj
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro j hj
    rw [map_add, map_add, map_add, map_add, ihp j hj, ihq j hj]
  | monomial n c =>
    intro j hj
    have he1 : Polynomial.aeval S₁ (monomial n c) = PowerSeries.C c * S₁ ^ n := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]; rfl
    have he2 : Polynomial.aeval S₂ (monomial n c) = PowerSeries.C c * S₂ ^ n := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]; rfl
    rw [he1, he2]
    exact hmul _ _ _ _ (fun _ _ ↦ rfl) (hpow n) j hj

private lemma powerSeries_coeff_aeval_zero_of_coeff_zero {k : Type*} [CommRing k]
    {S : PowerSeries k} (hS : PowerSeries.coeff 0 S = 0) (P : Polynomial k) :
    PowerSeries.coeff 0 (Polynomial.aeval S P) = P.coeff 0 := by
  have h0 : ∀ j < 1, PowerSeries.coeff j S = PowerSeries.coeff j (0 : PowerSeries k) := by
    intro j hj
    have : j = 0 := Nat.lt_one_iff.mp hj
    subst this
    simp [hS]
  rw [powerSeries_coeff_eq_of_aeval_mod h0 P 0 Nat.zero_lt_one]
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, Polynomial.coeff_add, ihp, ihq]
  | monomial n c =>
    have he : Polynomial.aeval (0 : PowerSeries k) (monomial n c) =
        PowerSeries.C c * (0 : PowerSeries k) ^ n := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]; rfl
    rw [he]
    cases n with
    | zero => simp
    | succ n => simp

private lemma powerSeries_coeff_mul_of_vanish {k : Type*} [CommRing k]
    {S R : PowerSeries k} {N : ℕ} (hR : ∀ j < N, PowerSeries.coeff j R = 0) :
    PowerSeries.coeff N (S * R) = PowerSeries.coeff 0 S * PowerSeries.coeff N R := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, N)]
  · intro p hp hne
    have hsum : p.1 + p.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp2 : p.2 < N := by
      rcases p with ⟨a, b⟩
      dsimp only at hsum hne ⊢
      have ha : a ≠ 0 := fun ha0 ↦ hne (Prod.ext ha0 (by omega))
      omega
    rw [hR p.2 hp2, mul_zero]
  · intro h; exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add N))).elim

private noncomputable def invPowerCoeff {k : Type*} [Field k] (x : Polynomial k) : ℕ → k
  | 0 => 1
  | N + 1 =>
    let qTrunc : PowerSeries k :=
      ∑ i : Fin (N + 1), PowerSeries.C (invPowerCoeff x i.1) * PowerSeries.X ^ i.1
    let c := PowerSeries.coeff (N + 1)
      (qTrunc ^ x.natDegree - Polynomial.aeval (PowerSeries.X * qTrunc) (revPoly x))
    (-c) / (x.natDegree : k)

private lemma invPowerCoeff_zero {k : Type*} [Field k] (x : Polynomial k) :
    invPowerCoeff x 0 = 1 := by
  rw [invPowerCoeff]

private lemma invPowerCoeff_succ {k : Type*} [Field k] (x : Polynomial k) (N : ℕ) :
    invPowerCoeff x (N + 1) =
      (-(PowerSeries.coeff (N + 1)
        ((∑ i : Fin (N + 1), PowerSeries.C (invPowerCoeff x i.1) * PowerSeries.X ^ i.1) ^
          x.natDegree -
          Polynomial.aeval
            (PowerSeries.X *
              ∑ i : Fin (N + 1), PowerSeries.C (invPowerCoeff x i.1) * PowerSeries.X ^ i.1)
            (revPoly x)))) / (x.natDegree : k) := by
  rw [invPowerCoeff]

private noncomputable def invPowerSeries {k : Type*} [Field k] (x : Polynomial k) :
    PowerSeries k :=
  PowerSeries.mk (invPowerCoeff x)

private lemma invPowerSeries_coeff_zero {k : Type*} [Field k] (x : Polynomial k) :
    PowerSeries.coeff 0 (invPowerSeries x) = 1 := by
  simp [invPowerSeries, invPowerCoeff_zero]

private lemma invPowerSeries_pow_eq_aeval_revPoly {k : Type*} [Field k] [CharZero k]
    {x : Polynomial k} (hx : x.Monic) (hm : 0 < x.natDegree) :
    (invPowerSeries x) ^ x.natDegree =
      Polynomial.aeval (PowerSeries.X * invPowerSeries x) (revPoly x) := by
  set Q := invPowerSeries x
  set m := x.natDegree
  ext N
  cases N with
  | zero =>
    have hQ0 : PowerSeries.coeff 0 Q = 1 := invPowerSeries_coeff_zero x
    have hLHS : PowerSeries.coeff 0 (Q ^ m) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hQ0, one_pow]
    have hXQ0 : PowerSeries.coeff 0 (PowerSeries.X * Q) = 0 := by
      simp [PowerSeries.coeff_zero_X_mul]
    rw [hLHS, powerSeries_coeff_aeval_zero_of_coeff_zero hXQ0, revPoly_coeff_zero hx]
  | succ N =>
    set qTrunc : PowerSeries k :=
      ∑ i : Fin (N + 1), PowerSeries.C (invPowerCoeff x i.1) * PowerSeries.X ^ i.1
    have hqTrunc_coeff : ∀ j, PowerSeries.coeff j qTrunc =
        if j < N + 1 then invPowerCoeff x j else 0 := by
      intro j
      simp only [qTrunc, map_sum, PowerSeries.coeff_C_mul_X_pow]
      by_cases hj : j < N + 1
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro i _ hi
          have hne : j ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : j ≠ i.1 := fun h ↦ hj (h ▸ i.2)
        simp [hne]
    have hR_vanish : ∀ j < N + 1, PowerSeries.coeff j (Q - qTrunc) = 0 := by
      intro j hj
      rw [map_sub, hqTrunc_coeff j]
      simp [hj, Q, invPowerSeries]
    have hR_succ : PowerSeries.coeff (N + 1) (Q - qTrunc) = invPowerCoeff x (N + 1) := by
      rw [map_sub, hqTrunc_coeff (N + 1)]
      simp [Q, invPowerSeries]
    have hXQ_mod : ∀ j < N + 2,
        PowerSeries.coeff j (PowerSeries.X * Q) = PowerSeries.coeff j (PowerSeries.X * qTrunc) := by
      intro j hj
      cases j with
      | zero => simp [PowerSeries.coeff_zero_X_mul]
      | succ j =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
        have h0 := hR_vanish j (by omega)
        rw [map_sub] at h0
        exact sub_eq_zero.mp h0
    have haeval_eq :
        PowerSeries.coeff (N + 1) (Polynomial.aeval (PowerSeries.X * Q) (revPoly x)) =
        PowerSeries.coeff (N + 1) (Polynomial.aeval (PowerSeries.X * qTrunc) (revPoly x)) :=
      powerSeries_coeff_eq_of_aeval_mod hXQ_mod (revPoly x) (N + 1) (by omega)
    have hgeom : Q ^ m - qTrunc ^ m =
        (∑ i ∈ Finset.range m, Q ^ i * qTrunc ^ (m - 1 - i)) * (Q - qTrunc) := by
      simpa [mul_comm] using (geom_sum₂_mul Q qTrunc m).symm
    have hS0 : PowerSeries.coeff 0 (∑ i ∈ Finset.range m, Q ^ i * qTrunc ^ (m - 1 - i)) =
        (m : k) := by
      have hq0 : PowerSeries.coeff 0 qTrunc = 1 := by
        rw [hqTrunc_coeff 0]
        simp [invPowerCoeff_zero]
      have hQ0 : PowerSeries.coeff 0 Q = 1 := invPowerSeries_coeff_zero x
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_sum, map_mul, map_pow]
      simp only [← PowerSeries.coeff_zero_eq_constantCoeff, hQ0, hq0, one_pow, mul_one,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hdiff : PowerSeries.coeff (N + 1) (Q ^ m - qTrunc ^ m) =
        (m : k) * invPowerCoeff x (N + 1) := by
      rw [hgeom, powerSeries_coeff_mul_of_vanish hR_vanish, hS0, hR_succ]
    have hm_ne : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [map_sub] at hdiff
    rw [haeval_eq]
    have hcoeff := invPowerCoeff_succ x N
    change invPowerCoeff x (N + 1) =
      (-(PowerSeries.coeff (N + 1)
        (qTrunc ^ m - Polynomial.aeval (PowerSeries.X * qTrunc) (revPoly x)))) / (m : k) at hcoeff
    rw [map_sub] at hcoeff
    have hmul_eq : (m : k) * invPowerCoeff x (N + 1) =
        -(PowerSeries.coeff (N + 1) (qTrunc ^ m) -
          PowerSeries.coeff (N + 1) (Polynomial.aeval (PowerSeries.X * qTrunc) (revPoly x))) := by
      rw [hcoeff, mul_div_cancel₀ _ hm_ne]
    linear_combination hdiff + hmul_eq

private lemma ofPowerSeries_aeval {k : Type*} [Field k] (S : PowerSeries k) (P : Polynomial k) :
    HahnSeries.ofPowerSeries ℤ k (Polynomial.aeval S P) =
      Polynomial.aeval (HahnSeries.ofPowerSeries ℤ k S) P := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial n c =>
    have he1 : Polynomial.aeval S (monomial n c) = PowerSeries.C c * S ^ n := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]; rfl
    have he2 : Polynomial.aeval (HahnSeries.ofPowerSeries ℤ k S) (monomial n c) =
        HahnSeries.C c * (HahnSeries.ofPowerSeries ℤ k S) ^ n := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, hahn_algebraMap_eq_C]
    rw [he1, he2, map_mul, map_pow, HahnSeries.ofPowerSeries_C]

private lemma ofPowerSeries_orderTop_zero_of_coeff_zero {k : Type*} [Field k]
    {Q : PowerSeries k} (hQ : PowerSeries.coeff 0 Q = 1) :
    (HahnSeries.ofPowerSeries ℤ k Q).orderTop = (0 : ℤ) ∧
      (HahnSeries.ofPowerSeries ℤ k Q).leadingCoeff = 1 := by
  set QL := HahnSeries.ofPowerSeries ℤ k Q
  have h0 : QL.coeff 0 = 1 := by
    simpa [QL] using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) Q 0 ▸ hQ
  have hne : QL ≠ 0 := fun h ↦ by simp [h] at h0
  have hneg : ∀ j : ℤ, j < 0 → QL.coeff j = 0 := by
    intro j hj
    dsimp only [QL]
    rw [HahnSeries.ofPowerSeries_apply]
    apply HahnSeries.embDomain_notin_image_support
    rintro ⟨n, -, hn⟩
    have : (n : ℤ) = j := hn
    omega
  have hle : QL.orderTop ≤ (0 : ℤ) :=
    HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [h0]; exact one_ne_zero)
  have hge : (0 : ℤ) ≤ QL.orderTop := by
    rw [HahnSeries.orderTop_of_ne_zero hne, WithTop.coe_le_coe, ← HahnSeries.order_of_ne hne]
    by_contra hlt
    push Not at hlt
    have hnz : QL.coeff QL.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hne
    exact hnz (hneg _ hlt)
  have hord : QL.orderTop = (0 : ℤ) := le_antisymm hle hge
  refine ⟨hord, ?_⟩
  have ho : QL.order = 0 := hahn_order_eq_of_orderTop_eq hord
  rw [HahnSeries.leadingCoeff_eq, ho, h0]

private lemma aeval_orderTop_of_orderTop_neg_one {k : Type*} [Field k]
    {t : HahnSeries ℤ k} (ht_ord : t.orderTop = (-1 : ℤ)) (ht_lc : t.leadingCoeff = 1)
    {p : Polynomial k} (hp : p ≠ 0) :
    (Polynomial.aeval t p).orderTop = (-(p.natDegree : ℤ) : ℤ) ∧
      (Polynomial.aeval t p).leadingCoeff = p.leadingCoeff := by
  have ht_pow : ∀ n : ℕ, (t ^ n).orderTop = (-(n : ℤ) : ℤ) ∧ (t ^ n).leadingCoeff = 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [HahnSeries.orderTop_one], by simp⟩
    | succ n ihn =>
      rw [pow_succ, HahnSeries.orderTop_mul, HahnSeries.leadingCoeff_mul, ihn.1, ihn.2, ht_ord,
        ht_lc, mul_one]
      refine ⟨?_, rfl⟩
      rw [← WithTop.coe_add, WithTop.coe_eq_coe]
      push_cast
      ring
  have hsplit : p = (∑ i ∈ Finset.range p.natDegree, C (p.coeff i) * X ^ i) +
      C p.leadingCoeff * X ^ p.natDegree := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow p]
    rw [Finset.sum_range_succ, Polynomial.leadingCoeff]
  have hlead_ord : (Polynomial.aeval t (C p.leadingCoeff * X ^ p.natDegree)).orderTop =
      (-(p.natDegree : ℤ) : ℤ) := by
    rw [map_mul, map_pow, aeval_C, aeval_X, hahn_algebraMap_eq_C, HahnSeries.orderTop_mul,
      (ht_pow p.natDegree).1]
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    rw [hahn_C_orderTop hlc, ← WithTop.coe_add, zero_add]
  have hlead_lc : (Polynomial.aeval t (C p.leadingCoeff * X ^ p.natDegree)).leadingCoeff =
      p.leadingCoeff := by
    rw [map_mul, map_pow, aeval_C, aeval_X, hahn_algebraMap_eq_C, HahnSeries.leadingCoeff_mul,
      (ht_pow p.natDegree).2, mul_one]
    exact hahn_C_leadingCoeff p.leadingCoeff
  have hlow : (-(p.natDegree : ℤ) : WithTop ℤ) <
      (Polynomial.aeval t (∑ i ∈ Finset.range p.natDegree, C (p.coeff i) * X ^ i)).orderTop := by
    rw [map_sum]
    have hsum_ge : ∀ s : Finset ℕ, (∀ i ∈ s, i < p.natDegree) →
        ((-(p.natDegree : ℤ) + 1 : ℤ) : WithTop ℤ) ≤
          (∑ i ∈ s, Polynomial.aeval t (C (p.coeff i) * X ^ i)).orderTop := by
      intro s hs
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine le_trans (le_min ?_ (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)))
          HahnSeries.min_orderTop_le_orderTop_add
        rw [map_mul, map_pow, aeval_C, aeval_X, hahn_algebraMap_eq_C]
        by_cases hc : p.coeff a = 0
        · simp [hc]
        · rw [HahnSeries.orderTop_mul, (ht_pow a).1, hahn_C_orderTop hc, ← WithTop.coe_add,
            zero_add, WithTop.coe_le_coe]
          have ha_lt : a < p.natDegree := hs a (Finset.mem_insert_self a s)
          have h1 : (a : ℤ) < (p.natDegree : ℤ) := by exact_mod_cast ha_lt
          linarith
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by linarith))
      (hsum_ge _ fun i hi ↦ Finset.mem_range.mp hi)
  have hlt : (Polynomial.aeval t (C p.leadingCoeff * X ^ p.natDegree)).orderTop <
      (Polynomial.aeval t (∑ i ∈ Finset.range p.natDegree, C (p.coeff i) * X ^ i)).orderTop := by
    rw [hlead_ord]; exact hlow
  constructor
  · conv_lhs => rw [hsplit, map_add, add_comm]
    exact (HahnSeries.orderTop_add_eq_left hlt).trans hlead_ord
  · conv_lhs => rw [hsplit, map_add, add_comm]
    exact (HahnSeries.leadingCoeff_add_eq_left hlt).trans hlead_lc

/-- **Laurent parametrization at infinity**: for any monic polynomial `x ∈ k[T]` of positive degree
`m` over a characteristic-zero field `k`, there exists a Laurent series `t_u ∈ HahnSeries ℤ k` of
order `-1` and leading coefficient `1` such that `x(t_u) = u⁻ᵐ`, and for every nonzero `p ∈ k[T]`,
`p(t_u)` has order `-p.natDegree` and leading coefficient `p.leadingCoeff`. -/
theorem exists_laurent_param {k : Type*} [Field k] [CharZero k]
    {x : Polynomial k} (hx : x.Monic) (hm : 0 < x.natDegree) :
    ∃ t_u : HahnSeries ℤ k,
      t_u.orderTop = (-1 : ℤ) ∧ t_u.leadingCoeff = 1 ∧
      Polynomial.aeval t_u x = HahnSeries.single (-(x.natDegree : ℤ)) 1 ∧
      ∀ p : Polynomial k, p ≠ 0 →
        (Polynomial.aeval t_u p).orderTop = (-(p.natDegree : ℤ) : ℤ) ∧
        (Polynomial.aeval t_u p).leadingCoeff = p.leadingCoeff := by
  set Q := invPowerSeries x
  set QL := HahnSeries.ofPowerSeries ℤ k Q
  have hQL : QL.orderTop = (0 : ℤ) ∧ QL.leadingCoeff = 1 :=
    ofPowerSeries_orderTop_zero_of_coeff_zero (invPowerSeries_coeff_zero x)
  have hQL_ne : QL ≠ 0 := fun h ↦ by simp [h] at hQL
  set s_u : HahnSeries ℤ k := HahnSeries.single (1 : ℤ) 1 * QL
  have hs_ord : s_u.orderTop = (1 : ℤ) := by
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero, hQL.1,
      ← WithTop.coe_add, add_zero]
  have hs_lc : s_u.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_mul, hQL.2, mul_one, HahnSeries.leadingCoeff_eq,
      HahnSeries.order_single one_ne_zero, HahnSeries.coeff_single_same]
  have hs_ne : s_u ≠ 0 := fun h ↦ by simp [h] at hs_lc
  set t_u : HahnSeries ℤ k := s_u⁻¹
  have ht_ne : t_u ≠ 0 := inv_ne_zero hs_ne
  have hst : s_u * t_u = 1 := mul_inv_cancel₀ hs_ne
  have ht_ord : t_u.orderTop = (-1 : ℤ) := by
    have hmul : s_u.orderTop + t_u.orderTop = ((0 : ℤ) : WithTop ℤ) := by
      rw [← HahnSeries.orderTop_mul, hst, HahnSeries.orderTop_one]
      rfl
    rw [hs_ord, HahnSeries.orderTop_of_ne_zero ht_ne, ← WithTop.coe_add, WithTop.coe_eq_coe] at hmul
    rw [HahnSeries.orderTop_of_ne_zero ht_ne, WithTop.coe_eq_coe]
    linarith
  have ht_lc : t_u.leadingCoeff = 1 := by
    have hmul : s_u.leadingCoeff * t_u.leadingCoeff = 1 := by
      rw [← HahnSeries.leadingCoeff_mul, hst]
      simp
    rwa [hs_lc, one_mul] at hmul
  have hx_eq : Polynomial.aeval t_u x = HahnSeries.single (-(x.natDegree : ℤ)) 1 := by
    have hpow := congrArg (HahnSeries.ofPowerSeries ℤ k)
      (invPowerSeries_pow_eq_aeval_revPoly hx hm)
    rw [map_pow, ofPowerSeries_aeval, map_mul, HahnSeries.ofPowerSeries_X] at hpow
    change QL ^ x.natDegree = Polynomial.aeval s_u (revPoly x) at hpow
    rw [← pow_mul_aeval_inv_eq_aeval_revPoly x hs_ne] at hpow
    have hspow : s_u ^ x.natDegree = HahnSeries.single (x.natDegree : ℤ) 1 * QL ^ x.natDegree := by
      dsimp only [s_u]
      rw [mul_pow]
      congr 1
      have h1 : ∀ n : ℕ, (HahnSeries.single (1 : ℤ) (1 : k)) ^ n =
          HahnSeries.single (n : ℤ) 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ, ihn, HahnSeries.single_mul_single, one_mul]
          rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
      exact h1 x.natDegree
    rw [hspow] at hpow
    have hQpow_ne : QL ^ x.natDegree ≠ 0 := pow_ne_zero _ hQL_ne
    have h1 : (1 : HahnSeries ℤ k) =
        HahnSeries.single (x.natDegree : ℤ) 1 * Polynomial.aeval t_u x := by
      apply mul_right_cancel₀ hQpow_ne
      rw [one_mul]
      calc QL ^ x.natDegree
          = HahnSeries.single (x.natDegree : ℤ) 1 * QL ^ x.natDegree * Polynomial.aeval t_u x :=
            hpow
        _ = HahnSeries.single (x.natDegree : ℤ) 1 * Polynomial.aeval t_u x * QL ^ x.natDegree := by
            ring
    have hmul := congrArg (HahnSeries.single (-(x.natDegree : ℤ)) (1 : k) * ·) h1
    rw [mul_one, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
      HahnSeries.single_zero_one, one_mul] at hmul
    exact hmul.symm
  exact ⟨t_u, ht_ord, ht_lc, hx_eq, fun p hp ↦
    aeval_orderTop_of_orderTop_neg_one ht_ord ht_lc hp⟩

/-! ### 2. Galois automorphisms `sigmaAut`, invariance, and factorization -/

/-- The Laurent-series automorphism `(σ_r f)_j = ω^{r j} f_j` induced by `ω ≠ 0`. -/
noncomputable def sigmaAut {k : Type*} [Field k] (ω : k) (hω0 : ω ≠ 0) (r : ℤ) :
    HahnSeries ℤ k ≃+* HahnSeries ℤ k where
  toFun f :=
    { coeff := fun j ↦ ω ^ (r * j) * f.coeff j
      isPWO_support' := by
        have hsupp : Function.support (fun j ↦ ω ^ (r * j) * f.coeff j) = f.support := by
          ext j
          simp [HahnSeries.mem_support, zpow_ne_zero _ hω0]
        rw [hsupp]
        exact f.isPWO_support }
  invFun f :=
    { coeff := fun j ↦ ω ^ ((-r) * j) * f.coeff j
      isPWO_support' := by
        have hsupp : Function.support (fun j ↦ ω ^ ((-r) * j) * f.coeff j) = f.support := by
          ext j
          simp [HahnSeries.mem_support, zpow_ne_zero _ hω0]
        rw [hsupp]
        exact f.isPWO_support }
  left_inv f := by
    ext j
    change ω ^ ((-r) * j) * (ω ^ (r * j) * f.coeff j) = f.coeff j
    rw [← mul_assoc, ← zpow_add₀ hω0]
    have h0 : (-r) * j + r * j = 0 := by ring
    rw [h0, zpow_zero, one_mul]
  right_inv f := by
    ext j
    change ω ^ (r * j) * (ω ^ ((-r) * j) * f.coeff j) = f.coeff j
    rw [← mul_assoc, ← zpow_add₀ hω0]
    have h0 : r * j + (-r) * j = 0 := by ring
    rw [h0, zpow_zero, one_mul]
  map_mul' f g := by
    ext a
    let sf : HahnSeries ℤ k :=
      { coeff := fun j ↦ ω ^ (r * j) * f.coeff j
        isPWO_support' := by
          have hsupp : Function.support (fun j ↦ ω ^ (r * j) * f.coeff j) = f.support := by
            ext j; simp [HahnSeries.mem_support, zpow_ne_zero _ hω0]
          rw [hsupp]; exact f.isPWO_support }
    let sg : HahnSeries ℤ k :=
      { coeff := fun j ↦ ω ^ (r * j) * g.coeff j
        isPWO_support' := by
          have hsupp : Function.support (fun j ↦ ω ^ (r * j) * g.coeff j) = g.support := by
            ext j; simp [HahnSeries.mem_support, zpow_ne_zero _ hω0]
          rw [hsupp]; exact g.isPWO_support }
    have hsf : sf.support = f.support := by
      ext j; simp [sf, HahnSeries.mem_support, zpow_ne_zero _ hω0]
    have hsg : sg.support = g.support := by
      ext j; simp [sg, HahnSeries.mem_support, zpow_ne_zero _ hω0]
    change ω ^ (r * a) * (f * g).coeff a = (sf * sg).coeff a
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun ij hij ↦ ?_
    · ext ij
      simp [Finset.mem_antidiagonal, hsf, hsg]
    · have ha : ij.1 + ij.2 = a := (Finset.mem_antidiagonal.mp hij).2.2
      change ω ^ (r * a) * (f.coeff ij.1 * g.coeff ij.2) =
        (ω ^ (r * ij.1) * f.coeff ij.1) * (ω ^ (r * ij.2) * g.coeff ij.2)
      rw [← ha, mul_add, zpow_add₀ hω0]
      ring
  map_add' f g := by
    ext j
    change ω ^ (r * j) * (f.coeff j + g.coeff j) =
      ω ^ (r * j) * f.coeff j + ω ^ (r * j) * g.coeff j
    rw [mul_add]

@[simp]
lemma sigmaAut_coeff {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0) (r : ℤ)
    (f : HahnSeries ℤ k) (j : ℤ) :
    (sigmaAut ω hω0 r f).coeff j = ω ^ (r * j) * f.coeff j := rfl

lemma sigmaAut_support {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0) (r : ℤ)
    (f : HahnSeries ℤ k) :
    (sigmaAut ω hω0 r f).support = f.support := by
  ext j
  simp [HahnSeries.mem_support, zpow_ne_zero _ hω0]

lemma sigmaAut_orderTop {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0) (r : ℤ)
    (f : HahnSeries ℤ k) :
    (sigmaAut ω hω0 r f).orderTop = f.orderTop := by
  by_cases hf : f = 0
  · simp [hf]
  · have hne : sigmaAut ω hω0 r f ≠ 0 := by
      intro h0
      exact hf ((sigmaAut ω hω0 r).injective (by simp [h0]))
    rw [HahnSeries.orderTop_of_ne_zero hne, HahnSeries.orderTop_of_ne_zero hf, WithTop.coe_eq_coe]
    have hsupp := sigmaAut_support hω0 r f
    simp only [hsupp]

lemma sigmaAut_order {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0) (r : ℤ)
    (f : HahnSeries ℤ k) :
    (sigmaAut ω hω0 r f).order = f.order := by
  by_cases hf : f = 0
  · simp [hf]
  · exact hahn_order_eq_of_orderTop_eq (by
      rw [sigmaAut_orderTop, HahnSeries.orderTop_of_ne_zero hf, ← HahnSeries.order_of_ne hf])

lemma sigmaAut_C {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0) (r : ℤ) (c : k) :
    sigmaAut ω hω0 r (HahnSeries.C c) = HahnSeries.C c := by
  ext j
  rw [sigmaAut_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with hj
  · subst hj; simp
  · simp

lemma sigmaAut_single {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0) (r a : ℤ) (c : k) :
    sigmaAut ω hω0 r (HahnSeries.single a c) = HahnSeries.single a (ω ^ (r * a) * c) := by
  ext j
  rw [sigmaAut_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with hj
  · subst hj; rfl
  · simp

@[simp]
lemma sigmaAut_zero {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0) (f : HahnSeries ℤ k) :
    sigmaAut ω hω0 0 f = f := by
  ext j; simp

lemma sigmaAut_add {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0) (r s : ℤ) (f : HahnSeries ℤ k) :
    sigmaAut ω hω0 (r + s) f = sigmaAut ω hω0 r (sigmaAut ω hω0 s f) := by
  ext j
  simp only [sigmaAut_coeff]
  rw [add_mul, zpow_add₀ hω0, mul_assoc]

lemma sigmaAut_period {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0) {m : ℕ}
    (hωm : ω ^ m = 1) (r : ℤ) (f : HahnSeries ℤ k) :
    sigmaAut ω hω0 (r + m) f = sigmaAut ω hω0 r f := by
  ext j
  simp only [sigmaAut_coeff]
  rw [add_mul, zpow_add₀ hω0]
  have h1 : ω ^ ((m : ℤ) * j) = 1 := by
    rw [zpow_mul, zpow_natCast, hωm, one_zpow]
  rw [h1, mul_one]

lemma sigmaAut_single_neg_m {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0) {m : ℕ}
    (hωm : ω ^ m = 1) (r : ℤ) :
    sigmaAut ω hω0 r (HahnSeries.single (-(m : ℤ)) 1) = HahnSeries.single (-(m : ℤ)) 1 := by
  rw [sigmaAut_single]
  have h1 : ω ^ (r * -(m : ℤ)) = 1 := by
    have : r * -(m : ℤ) = (m : ℤ) * (-r) := by ring
    rw [this, zpow_mul, zpow_natCast, hωm, one_zpow]
  rw [h1, mul_one]

lemma sigmaAut_eq_self_iff {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0) (r : ℤ)
    (f : HahnSeries ℤ k) :
    sigmaAut ω hω0 r f = f ↔ ∀ j ∈ f.support, ω ^ (r * j) = 1 := by
  constructor
  · intro h j hj
    have hcj := congrArg (fun g : HahnSeries ℤ k ↦ g.coeff j) h
    simp only [sigmaAut_coeff] at hcj
    have hne : f.coeff j ≠ 0 := (HahnSeries.mem_support f j).mp hj
    exact mul_right_cancel₀ hne (hcj.trans (one_mul _).symm)
  · intro h
    ext j
    rw [sigmaAut_coeff]
    by_cases hj : f.coeff j = 0
    · simp [hj]
    · rw [h j ((HahnSeries.mem_support f j).mpr hj), one_mul]

/-- A Laurent series is `σ`-invariant if it is fixed by `σ_1`. -/
def IsSigmaInv {k : Type*} [Field k] (ω : k) (hω0 : ω ≠ 0) (f : HahnSeries ℤ k) : Prop :=
  sigmaAut ω hω0 1 f = f

lemma IsSigmaInv.apply_all {k : Type*} [Field k] {ω : k} {hω0 : ω ≠ 0} {f : HahnSeries ℤ k}
    (hf : IsSigmaInv ω hω0 f) (r : ℤ) :
    sigmaAut ω hω0 r f = f := by
  unfold IsSigmaInv at hf
  rw [sigmaAut_eq_self_iff] at hf ⊢
  intro j hj
  have h1 : ω ^ j = 1 := by simpa using hf j hj
  rw [mul_comm, zpow_mul, h1, one_zpow]

/-- A polynomial over `HahnSeries ℤ k` is `σ`-invariant if `σ_1` fixes all of its coefficients. -/
def PolyIsSigmaInv {k : Type*} [Field k] (ω : k) (hω0 : ω ≠ 0)
    (P : Polynomial (HahnSeries ℤ k)) : Prop :=
  P.map (sigmaAut ω hω0 1).toRingHom = P

lemma PolyIsSigmaInv.map_all {k : Type*} [Field k] {ω : k} {hω0 : ω ≠ 0}
    {P : Polynomial (HahnSeries ℤ k)} (hP : PolyIsSigmaInv ω hω0 P) (r : ℤ) :
    P.map (sigmaAut ω hω0 r).toRingHom = P := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ ?_
  change (P.map (sigmaAut ω hω0 r).toRingHom).coeff i = P.coeff i
  rw [Polynomial.coeff_map]
  have hi : IsSigmaInv ω hω0 (P.coeff i) := by
    have h := congrArg (fun Q : Polynomial (HahnSeries ℤ k) ↦ Q.coeff i) hP
    simpa [IsSigmaInv] using h
  exact hi.apply_all r

lemma PolyIsSigmaInv.eval_sigmaAut {k : Type*} [Field k] {ω : k} {hω0 : ω ≠ 0}
    {P : Polynomial (HahnSeries ℤ k)} (hP : PolyIsSigmaInv ω hω0 P) (r : ℤ)
    (α : HahnSeries ℤ k) :
    P.eval (sigmaAut ω hω0 r α) = sigmaAut ω hω0 r (P.eval α) := by
  have h := Polynomial.hom_eval₂ P (RingHom.id _) (sigmaAut ω hω0 r).toRingHom α
  have h1 : P.eval₂ (RingHom.id _) α = P.eval α := rfl
  have h2 : P.eval₂ ((sigmaAut ω hω0 r).toRingHom.comp (RingHom.id _))
      ((sigmaAut ω hω0 r).toRingHom α) =
      (P.map (sigmaAut ω hω0 r).toRingHom).eval (sigmaAut ω hω0 r α) := by
    rw [RingHom.comp_id, Polynomial.eval_map]; rfl
  rw [h1, h2, hP.map_all r] at h
  exact h.symm

lemma PolyIsSigmaInv.map_aeval_single_neg_m {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0)
    {m : ℕ} (hωm : ω ^ m = 1) (P : Polynomial (Polynomial k)) :
    PolyIsSigmaInv ω hω0
      (P.map (Polynomial.aeval (R := k) (HahnSeries.single (-(m : ℤ)) (1 : k))).toRingHom) := by
  unfold PolyIsSigmaInv
  rw [Polynomial.map_map]
  have hcomp : (sigmaAut ω hω0 1).toRingHom.comp
      (Polynomial.aeval (R := k) (HahnSeries.single (-(m : ℤ)) (1 : k))).toRingHom =
      (Polynomial.aeval (R := k) (HahnSeries.single (-(m : ℤ)) (1 : k))).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
        hahn_algebraMap_eq_C]
      exact sigmaAut_C hω0 1 c
    · simp [sigmaAut_single_neg_m hω0 hωm]
  rw [hcomp]

lemma PolyIsSigmaInv.sub {k : Type*} [Field k] {ω : k} {hω0 : ω ≠ 0}
    {P Q : Polynomial (HahnSeries ℤ k)} (hP : PolyIsSigmaInv ω hω0 P)
    (hQ : PolyIsSigmaInv ω hω0 Q) : PolyIsSigmaInv ω hω0 (P - Q) := by
  unfold PolyIsSigmaInv at *; rw [Polynomial.map_sub, hP, hQ]

lemma PolyIsSigmaInv.pow {k : Type*} [Field k] {ω : k} {hω0 : ω ≠ 0}
    {P : Polynomial (HahnSeries ℤ k)} (hP : PolyIsSigmaInv ω hω0 P) (d : ℕ) :
    PolyIsSigmaInv ω hω0 (P ^ d) := by
  unfold PolyIsSigmaInv at *; rw [Polynomial.map_pow, hP]

lemma PolyIsSigmaInv.prod_sigmaAut_orbit {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0)
    {q : ℕ} (hq : 0 < q) {g : HahnSeries ℤ k} (hg : sigmaAut ω hω0 q g = g) :
    PolyIsSigmaInv ω hω0 (∏ r : Fin q, (X - C (sigmaAut ω hω0 r g))) := by
  unfold PolyIsSigmaInv
  rw [Polynomial.map_prod]
  let e : Fin q ≃ Fin q :=
    { toFun := fun r ↦ ⟨(r.1 + 1) % q, Nat.mod_lt _ hq⟩
      invFun := fun r ↦ ⟨(r.1 + (q - 1)) % q, Nat.mod_lt _ hq⟩
      left_inv := fun r ↦ by
        apply Fin.ext
        dsimp only
        rw [Nat.mod_add_mod]
        have : r.1 + 1 + (q - 1) = r.1 + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
      right_inv := fun r ↦ by
        apply Fin.ext
        dsimp only
        rw [Nat.mod_add_mod]
        have : r.1 + (q - 1) + 1 = r.1 + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.2] }
  refine Fintype.prod_equiv e _ _ fun r ↦ ?_
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  congr 2
  change sigmaAut ω hω0 1 (sigmaAut ω hω0 (r.1 : ℤ) g) = sigmaAut ω hω0 ((e r).1 : ℤ) g
  rw [← sigmaAut_add]
  by_cases hr : r.1 + 1 < q
  · have he : (e r : ℕ) = r.1 + 1 := Nat.mod_eq_of_lt hr
    rw [he, show (1 : ℤ) + (r.1 : ℤ) = ((r.1 + 1 : ℕ) : ℤ) by push_cast; ring]
  · have hr' : r.1 + 1 = q := by omega
    have he : (e r : ℕ) = 0 := by simp [e, hr']
    rw [he, Nat.cast_zero, sigmaAut_zero]
    have h1 : (1 : ℤ) + (r.1 : ℤ) = (q : ℤ) := by exact_mod_cast (by omega : 1 + r.1 = q)
    rw [h1, hg]

lemma PolyIsSigmaInv.divByMonic_and_modByMonic {k : Type*} [Field k] {ω : k} {hω0 : ω ≠ 0}
    {P Q : Polynomial (HahnSeries ℤ k)} (hP : PolyIsSigmaInv ω hω0 P)
    (hQ : PolyIsSigmaInv ω hω0 Q) (hQm : Q.Monic) :
    PolyIsSigmaInv ω hω0 (P /ₘ Q) ∧ PolyIsSigmaInv ω hω0 (P %ₘ Q) := by
  let σ := (sigmaAut ω hω0 1).toRingHom
  have hdiv := Polynomial.modByMonic_add_div P Q
  have hmap := congrArg (Polynomial.map σ) hdiv
  rw [Polynomial.map_add, Polynomial.map_mul, hP, hQ] at hmap
  have hdeg : ((P %ₘ Q).map σ).degree < Q.degree := by
    calc ((P %ₘ Q).map σ).degree ≤ (P %ₘ Q).degree := Polynomial.degree_map_le
      _ < Q.degree := Polynomial.degree_modByMonic_lt P hQm
  have hdiff : Q * ((P /ₘ Q).map σ - P /ₘ Q) = P %ₘ Q - (P %ₘ Q).map σ := by
    linear_combination hmap - hdiv
  have hq_eq : (P /ₘ Q).map σ = P /ₘ Q := by
    by_contra hne
    have hsub_ne : (P /ₘ Q).map σ - P /ₘ Q ≠ 0 := sub_ne_zero.mpr hne
    have hle : Q.degree ≤ (Q * ((P /ₘ Q).map σ - P /ₘ Q)).degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hQm.ne_zero,
        Polynomial.degree_eq_natDegree hsub_ne, ← Nat.cast_add]
      exact_mod_cast Nat.le_add_right Q.natDegree ((P /ₘ Q).map σ - P /ₘ Q).natDegree
    have hlt : (P %ₘ Q - (P %ₘ Q).map σ).degree < Q.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt (Polynomial.degree_modByMonic_lt P hQm) hdeg)
    rw [hdiff] at hle
    exact not_lt_of_ge hle hlt
  have hr_eq : (P %ₘ Q).map σ = P %ₘ Q := by
    rw [hq_eq, sub_self, mul_zero] at hdiff
    exact (sub_eq_zero.mp hdiff.symm).symm
  exact ⟨hq_eq, hr_eq⟩

private lemma sigmaAut_aeval_eq_of_mem_adjoin {k : Type*} [Field k] {ω : k} (hω0 : ω ≠ 0)
    (r : ℤ) (t_u : HahnSeries ℤ k) {x y : Polynomial k}
    (hx_fix : sigmaAut ω hω0 r (Polynomial.aeval t_u x) = Polynomial.aeval t_u x)
    (hy_fix : sigmaAut ω hω0 r (Polynomial.aeval t_u y) = Polynomial.aeval t_u y)
    {p : Polynomial k} (hp : p ∈ Algebra.adjoin k ({x, y} : Set (Polynomial k))) :
    sigmaAut ω hω0 r (Polynomial.aeval t_u p) = Polynomial.aeval t_u p := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
  · intro q hq
    rcases hq with rfl | rfl
    · exact hx_fix
    · exact hy_fix
  · intro c
    rw [AlgHom.commutes, hahn_algebraMap_eq_C]
    exact sigmaAut_C hω0 r c
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb]
  · intro a b _ _ ha hb
    rw [map_mul, map_mul, ha, hb]

/-- When `T ∈ k[x, y]` and `x(t_u) = u⁻ᵐ`, the `m` Galois conjugates `σ_r(y(t_u))` (`r : Fin m`)
are pairwise distinct. -/
theorem sigmaAut_injective_of_X_mem_adjoin {k : Type*} [Field k]
    {x y : Polynomial k} {ω : k} {t_u : HahnSeries ℤ k}
    (hm : 0 < x.natDegree) (hω : IsPrimitiveRoot ω x.natDegree)
    (ht_ord : t_u.orderTop = (-1 : ℤ)) (ht_lc : t_u.leadingCoeff = 1)
    (hx_eq : Polynomial.aeval t_u x = HahnSeries.single (-(x.natDegree : ℤ)) 1)
    (hX : X ∈ Algebra.adjoin k ({x, y} : Set (Polynomial k))) :
    Function.Injective
      (fun r : Fin x.natDegree ↦
        sigmaAut ω (hω.ne_zero hm.ne') r (Polynomial.aeval t_u y)) := by
  set m := x.natDegree
  have hω0 : ω ≠ 0 := hω.ne_zero hm.ne'
  intro r₁ r₂ hr
  have hfix_y : sigmaAut ω hω0 ((r₂ : ℤ) - (r₁ : ℤ)) (Polynomial.aeval t_u y) =
      Polynomial.aeval t_u y := by
    have h := congrArg (sigmaAut ω hω0 (-(r₁ : ℤ))) hr
    dsimp only at h
    rw [← sigmaAut_add, ← sigmaAut_add, neg_add_cancel, sigmaAut_zero] at h
    have hsub : -(r₁ : ℤ) + (r₂ : ℤ) = (r₂ : ℤ) - (r₁ : ℤ) := by ring
    rw [hsub] at h
    exact h.symm
  have hfix_x : sigmaAut ω hω0 ((r₂ : ℤ) - (r₁ : ℤ)) (Polynomial.aeval t_u x) =
      Polynomial.aeval t_u x := by
    rw [hx_eq]
    exact sigmaAut_single_neg_m hω0 hω.pow_eq_one _
  have hfix_t := sigmaAut_aeval_eq_of_mem_adjoin hω0 _ t_u hfix_x hfix_y hX
  rw [Polynomial.aeval_X] at hfix_t
  have ht_coeff : t_u.coeff (-1) = 1 := by
    have ho : t_u.order = -1 := hahn_order_eq_of_orderTop_eq ht_ord
    rw [← ho, ← HahnSeries.leadingCoeff_eq, ht_lc]
  have hc := congrArg (fun g : HahnSeries ℤ k ↦ g.coeff (-1)) hfix_t
  rw [sigmaAut_coeff, ht_coeff, mul_one] at hc
  have hpow1 : ω ^ ((r₂ : ℤ) - (r₁ : ℤ)) = 1 := by
    have : ((r₂ : ℤ) - (r₁ : ℤ)) * (-1) = -((r₂ : ℤ) - (r₁ : ℤ)) := by ring
    rw [this, zpow_neg, inv_eq_one] at hc
    exact hc
  have hdvd : (m : ℤ) ∣ (r₂ : ℤ) - (r₁ : ℤ) := (hω.zpow_eq_one_iff_dvd _).mp hpow1
  have hdiff_lt : |(r₂ : ℤ) - (r₁ : ℤ)| < m := by
    have hr1 := r₁.2
    have hr2 := r₂.2
    rw [abs_lt]
    constructor <;> omega
  have hzero : (r₂ : ℤ) - (r₁ : ℤ) = 0 := by
    rcases hdvd with ⟨c, hc⟩
    by_contra hne
    have hc_ne : c ≠ 0 := fun hc0 ↦ hne (by simp [hc, hc0])
    have habs : (m : ℤ) ≤ |(r₂ : ℤ) - (r₁ : ℤ)| := by
      rw [hc, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      have hc1 : 1 ≤ |c| := Int.one_le_abs hc_ne
      nlinarith
    omega
  exact Fin.ext (by omega)

/-- Injectivity of `Polynomial.aeval (single (-m) 1)` for `0 < m`. -/
lemma aeval_single_neg_m_injective {k : Type*} [Field k] {m : ℕ} (hm : 0 < m) :
    Function.Injective
      (Polynomial.aeval (R := k) (HahnSeries.single (-(m : ℤ)) (1 : k))).toRingHom := by
  let ψ := (Polynomial.aeval (R := k) (HahnSeries.single (-(m : ℤ)) (1 : k))).toRingHom
  have hu_pow : ∀ n : ℕ, (HahnSeries.single (-(m : ℤ)) (1 : k)) ^ n =
      HahnSeries.single (-((n : ℤ) * (m : ℤ))) 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [pow_succ, ihn, HahnSeries.single_mul_single, one_mul]
      rw [show -((n : ℤ) * (m : ℤ)) + -(m : ℤ) = -(((n + 1 : ℕ) : ℤ) * (m : ℤ)) by
        push_cast; ring]
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  set d := p.natDegree
  have hsplit : p = (∑ i ∈ Finset.range d, C (p.coeff i) * X ^ i) +
      C p.leadingCoeff * X ^ d := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow p]
    rw [Finset.sum_range_succ, Polynomial.leadingCoeff]
  have hcoeff : (ψ p).coeff (-((d : ℤ) * (m : ℤ))) = p.leadingCoeff := by
    have hlow : (∑ i ∈ Finset.range d,
        ψ (C (p.coeff i) * X ^ i)).coeff (-((d : ℤ) * (m : ℤ))) = 0 := by
      rw [HahnSeries.coeff_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hilt : i < d := Finset.mem_range.mp hi
      have hterm : ψ (C (p.coeff i) * X ^ i) =
          HahnSeries.C (p.coeff i) * (HahnSeries.single (-(m : ℤ)) (1 : k)) ^ i := by
        simp [ψ, hahn_algebraMap_eq_C]
      rw [hterm, hu_pow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
        HahnSeries.coeff_single]
      simp [hilt.ne', hm.ne']
    have hhi : (ψ (C p.leadingCoeff * X ^ d)).coeff (-((d : ℤ) * (m : ℤ))) =
        p.leadingCoeff := by
      have hterm : ψ (C p.leadingCoeff * X ^ d) =
          HahnSeries.C p.leadingCoeff * (HahnSeries.single (-(m : ℤ)) (1 : k)) ^ d := by
        simp [ψ, hahn_algebraMap_eq_C]
      rw [hterm, hu_pow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
        HahnSeries.coeff_single_same]
    have hpsi : ψ p = (∑ i ∈ Finset.range d, ψ (C (p.coeff i) * X ^ i)) +
        ψ (C p.leadingCoeff * X ^ d) := by
      conv_lhs => rw [hsplit, map_add, map_sum]
    rw [hpsi, HahnSeries.coeff_add, hlow, zero_add, hhi]
  rw [hp, HahnSeries.coeff_zero] at hcoeff
  exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hcoeff.symm

/-- Factorization of `F_L = F.map ψ_L` over `HahnSeries ℤ k` into its `m` distinct Galois
conjugates, together with minimality of `F` and the derivative order lower bound. -/
theorem factor_and_derivative_bound {k : Type*} [Field k] [CharZero k]
    {x y : Polynomial k} {ω : k} {t_u : HahnSeries ℤ k}
    (hm : 0 < x.natDegree) (hω : IsPrimitiveRoot ω x.natDegree)
    (ht_ord : t_u.orderTop = (-1 : ℤ)) (ht_lc : t_u.leadingCoeff = 1)
    (hx_eq : Polynomial.aeval t_u x = HahnSeries.single (-(x.natDegree : ℤ)) 1)
    (hord : ∀ p : Polynomial k, p ≠ 0 →
      (Polynomial.aeval t_u p).orderTop = (-(p.natDegree : ℤ) : ℤ) ∧
      (Polynomial.aeval t_u p).leadingCoeff = p.leadingCoeff)
    (hX : X ∈ Algebra.adjoin k ({x, y} : Set (Polynomial k)))
    {F : Polynomial (Polynomial k)}
    (hF_monic : F.Monic) (hF_deg : F.natDegree = x.natDegree)
    (hF_eval : F.eval₂ (Polynomial.aeval x).toRingHom y = 0) :
    let m := x.natDegree
    let hω0 : ω ≠ 0 := hω.ne_zero hm.ne'
    let ψ_L := (Polynomial.aeval (R := k) (HahnSeries.single (-(m : ℤ)) (1 : k))).toRingHom
    let F_L := F.map ψ_L
    let Y₀ := Polynomial.aeval t_u y
    F_L = ∏ r : Fin m, (X - C (sigmaAut ω hω0 r Y₀)) ∧
    F_L.derivative.eval Y₀ =
      ∏ r ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm⟩, (Y₀ - sigmaAut ω hω0 r Y₀) ∧
    -((m - 1 : ℕ) : ℤ) ≤ (F_L.derivative.eval Y₀).order ∧
    (∀ R : Polynomial (Polynomial k), R.degree < F.degree →
      R.eval₂ (Polynomial.aeval x).toRingHom y = 0 → R = 0) := by
  intro m hω0 ψ_L F_L Y₀
  have hcomp : (Polynomial.aeval t_u).toRingHom.comp (Polynomial.aeval x).toRingHom = ψ_L := by
    apply Polynomial.ringHom_ext
    · intro c; simp [ψ_L]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, ψ_L]
      exact hx_eq
  have heval_map : ∀ P : Polynomial (Polynomial k),
      (P.map ψ_L).eval Y₀ = Polynomial.aeval t_u (P.eval₂ (Polynomial.aeval x).toRingHom y) := by
    intro P
    rw [Polynomial.eval_map, ← hcomp]
    exact (Polynomial.hom_eval₂ P (Polynomial.aeval x).toRingHom (Polynomial.aeval t_u).toRingHom
      y).symm
  have hinj := sigmaAut_injective_of_X_mem_adjoin hm hω ht_ord ht_lc hx_eq hX
  set G : Polynomial (HahnSeries ℤ k) := ∏ r : Fin m, (X - C (sigmaAut ω hω0 r Y₀))
  have hG_monic : G.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hG_deg : G.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hG_dvd : ∀ P : Polynomial (Polynomial k),
      P.eval₂ (Polynomial.aeval x).toRingHom y = 0 → G ∣ P.map ψ_L := by
    intro P hP
    have hP_inv : PolyIsSigmaInv ω hω0 (P.map ψ_L) :=
      PolyIsSigmaInv.map_aeval_single_neg_m hω0 hω.pow_eq_one P
    have hP0 : (P.map ψ_L).eval Y₀ = 0 := by rw [heval_map, hP, map_zero]
    refine Finset.prod_dvd_of_coprime ?_ fun r _ ↦ ?_
    · intro r₁ _ r₂ _ hne
      apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ hne (hinj heq))
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, hP_inv.eval_sigmaAut, hP0, map_zero]
  have hFL_monic : F_L.Monic := hF_monic.map ψ_L
  have hFL_deg : F_L.natDegree = m := by rw [hF_monic.natDegree_map, hF_deg]
  have hFL_eq : F_L = G := by
    rcases hG_dvd F hF_eval with ⟨Q, hQ⟩
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hFL_monic.ne_zero (by dsimp only [F_L]; rw [hQ, h0, mul_zero])
    have hQ_deg : Q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hQ
      rw [hFL_deg, Polynomial.natDegree_mul hG_monic.ne_zero hQ_ne, hG_deg] at this
      omega
    have hQ_eq : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
    have hQ_lc : Q.coeff 0 = 1 := by
      have hlc := congrArg Polynomial.leadingCoeff hQ
      rw [hFL_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hG_monic.leadingCoeff, one_mul,
        hQ_eq, Polynomial.leadingCoeff_C] at hlc
      exact hlc.symm
    dsimp only [F_L]
    rw [hQ, hQ_eq, hQ_lc, map_one, mul_one]
  have hmin : ∀ R : Polynomial (Polynomial k), R.degree < F.degree →
      R.eval₂ (Polynomial.aeval x).toRingHom y = 0 → R = 0 := by
    intro R hRdeg hReval
    have hdvd := hG_dvd R hReval
    by_contra hR0
    have hRL_ne : R.map ψ_L ≠ 0 := by
      intro h0
      have hmap0 : R.map ψ_L = (0 : Polynomial (Polynomial k)).map ψ_L :=
        h0.trans (Polynomial.map_zero ψ_L).symm
      exact hR0 (Polynomial.map_injective ψ_L (aeval_single_neg_m_injective hm) hmap0)
    have hle : G.natDegree ≤ (R.map ψ_L).natDegree := Polynomial.natDegree_le_of_dvd hdvd hRL_ne
    have hlt : (R.map ψ_L).natDegree < m := by
      have h1 : (R.map ψ_L).natDegree ≤ R.natDegree := Polynomial.natDegree_map_le
      have h2 : R.natDegree < m := by
        rw [Polynomial.degree_eq_natDegree hR0,
          Polynomial.degree_eq_natDegree hF_monic.ne_zero] at hRdeg
        have : R.natDegree < F.natDegree := by exact_mod_cast hRdeg
        omega
      omega
    omega
  have hderiv_eval : F_L.derivative.eval Y₀ =
      ∏ r ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm⟩, (Y₀ - sigmaAut ω hω0 r Y₀) := by
    rw [hFL_eq]
    have hderiv_prod : G.derivative =
        ∑ r : Fin m, ∏ s ∈ Finset.univ.erase r, (X - C (sigmaAut ω hω0 s Y₀)) := by
      rw [Polynomial.derivative_prod_finset]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
    rw [hderiv_prod]
    change (Polynomial.evalRingHom Y₀)
      (∑ r : Fin m, ∏ s ∈ Finset.univ.erase r, (X - C (sigmaAut ω hω0 s Y₀))) = _
    rw [map_sum, Finset.sum_eq_single ⟨0, hm⟩]
    · simp [map_prod]
    · intro r _ hr
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hr, Finset.mem_univ _⟩) ?_
      simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hderiv_ord : -((m - 1 : ℕ) : ℤ) ≤ (F_L.derivative.eval Y₀).order := by
    have hdvd_poly :=
      Polynomial.derivative_eval₂_dvd_derivative_of_X_mem_adjoin hF_monic hF_eval hmin hX
    rcases hdvd_poly with ⟨q, hq⟩
    have hq_L := congrArg (Polynomial.aeval t_u) hq
    rw [map_mul] at hq_L
    have hderiv_map : F_L.derivative = F.derivative.map ψ_L := Polynomial.derivative_map F ψ_L
    have hF'_eq : F_L.derivative.eval Y₀ =
        Polynomial.aeval t_u (F.derivative.eval₂ (Polynomial.aeval x).toRingHom y) := by
      rw [hderiv_map, heval_map]
    rw [← hF'_eq] at hq_L
    have hx'_ne : x.derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial k ↦ p.coeff (m - 1)) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
      rw [hm1] at hc
      have hcm : x.coeff m ≠ 0 := by
        change x.leadingCoeff ≠ 0
        exact Polynomial.leadingCoeff_ne_zero.mpr (by
          intro hx0; simp [hx0] at hm)
      have hm_ne : ((m : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hcast : ((m - 1 : ℕ) : k) + 1 = (m : k) := by
        exact_mod_cast hm1
      rw [hcast] at hc
      exact mul_ne_zero hcm hm_ne hc
    have hord_x' := (hord x.derivative hx'_ne).1
    have hx'_ne_L : Polynomial.aeval t_u x.derivative ≠ 0 :=
      HahnSeries.orderTop_ne_top.mp (by rw [hord_x']; exact WithTop.coe_ne_top)
    have hq_ne : q ≠ 0 := by
      intro hq0; subst hq0; rw [map_zero, mul_zero] at hq_L; exact hx'_ne_L hq_L
    have hF'_ne : F_L.derivative.eval Y₀ ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hq_L; exact hx'_ne_L hq_L
    have hord_q := (hord q hq_ne).1
    have hq_ne_L : Polynomial.aeval t_u q ≠ 0 :=
      HahnSeries.orderTop_ne_top.mp (by rw [hord_q]; exact WithTop.coe_ne_top)
    have hord_mul := congrArg HahnSeries.order hq_L
    rw [HahnSeries.order_mul_of_ne_zero (mul_ne_zero
      (HahnSeries.leadingCoeff_ne_zero.mpr hF'_ne)
      (HahnSeries.leadingCoeff_ne_zero.mpr hq_ne_L))] at hord_mul
    have ho_x' : (Polynomial.aeval t_u x.derivative).order = -(x.derivative.natDegree : ℤ) :=
      hahn_order_eq_of_orderTop_eq hord_x'
    have ho_q : (Polynomial.aeval t_u q).order = -(q.natDegree : ℤ) :=
      hahn_order_eq_of_orderTop_eq hord_q
    have hdeg_x' : x.derivative.natDegree ≤ m - 1 := Polynomial.natDegree_derivative_le x
    rw [ho_x', ho_q] at hord_mul
    omega
  exact ⟨hFL_eq, hderiv_eval, hderiv_ord, hmin⟩

end AbhyankarMohSuzuki
