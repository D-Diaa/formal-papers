module

public import PaperLib.RingTheory.PowerSeries.LauricellaSeries.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# Lauricella System of Partial Differential Equations

This module defines the Lauricella `E_D` system of linear partial differential operators on both
multivariate formal power series `MvPowerSeries σ R` and multivariate polynomials
`MvPolynomial σ R` over an arbitrary commutative ring `R`, establishes exact coefficient extraction
formulas, proves that `PaperLib.MvPowerSeries.lauricellaD a b c` solves the entire `E_D` system
over characteristic-zero fields (`-c ∉ ℕ`), proves uniqueness up to constant scalar multiples, and
exhibits a concrete `ZMod 3` sharpness counterexample showing non-uniqueness in positive
characteristic.

## Main declarations

* `PaperLib.MvPowerSeries.lauricellaDiffOpL`, `PaperLib.MvPowerSeries.lauricellaDiffOpL_def`,
  `PaperLib.MvPowerSeries.lauricellaDiffOpL_apply`: the second-order Lauricella differential
  operator `L_l` on `MvPowerSeries σ R` as an `R`-linear map.
* `PaperLib.MvPowerSeries.lauricellaDiffOpPair`,
  `PaperLib.MvPowerSeries.lauricellaDiffOpPair_def`,
  `PaperLib.MvPowerSeries.lauricellaDiffOpPair_apply`,
  `PaperLib.MvPowerSeries.lauricellaDiffOpPair_self`,
  `PaperLib.MvPowerSeries.lauricellaDiffOpPair_symm`: the cross-derivative compatibility operator
  `D_{l, m}` on `MvPowerSeries σ R` as an `R`-linear map.
* `PaperLib.MvPowerSeries.coeff_lauricellaDiffOpL`,
  `PaperLib.MvPowerSeries.coeff_lauricellaDiffOpPair`: exact coefficient extraction formulas for
  `lauricellaDiffOpL` and `lauricellaDiffOpPair` over any commutative ring `R`.
* `PaperLib.MvPolynomial.lauricellaDiffOpLPoly`,
  `PaperLib.MvPolynomial.lauricellaDiffOpPairPoly`,
  `PaperLib.MvPolynomial.coe_lauricellaDiffOpLPoly`,
  `PaperLib.MvPolynomial.coe_lauricellaDiffOpPairPoly`,
  `PaperLib.MvPolynomial.coeff_lauricellaDiffOpLPoly`,
  `PaperLib.MvPolynomial.coeff_lauricellaDiffOpPairPoly`: polynomial counterparts on
  `MvPolynomial σ R` and coercion bridges to `MvPowerSeries σ R`.
* `PaperLib.MvPowerSeries.lauricellaDiffOpL_lauricellaD_eq_zero`,
  `PaperLib.MvPowerSeries.lauricellaDiffOpPair_lauricellaD_eq_zero`: annihilation of
  `lauricellaD a b c` by the Lauricella `E_D` PDE system over characteristic-zero fields
  (`-c ∉ ℕ`).
* `PaperLib.MvPowerSeries.eq_constantCoeff_smul_lauricellaD_of_lauricellaDiffOpL_eq_zero`:
  uniqueness of formal power series solutions to the `L_l` system up to constant scalar multiples
  in characteristic zero.
* `PaperLib.MvPowerSeries.zmod3CounterexampleSeries`,
  `PaperLib.MvPowerSeries.lauricellaDiffOpL_zmod3CounterexampleSeries_eq_zero`,
  `PaperLib.MvPowerSeries.zmod3CounterexampleSeries_ne_constantCoeff_smul_lauricellaD`: positive
  characteristic sharpness witness in `MvPowerSeries (Fin 1) (ZMod 3)`.
-/

public section

namespace PaperLib.MvPowerSeries

open _root_.MvPowerSeries

section Operators

private lemma pderiv_apply_comm {σ R : Type*} [CommRing R] (i j : σ)
    (F : _root_.MvPowerSeries σ R) : pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  ext n
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · simp [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij.symm, mul_right_comm]

section OpL

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The `l`-th second-order Lauricella differential operator on `MvPowerSeries σ R`:
`X l * (1 - X l) ∂_l² F + ∑_{k ≠ l} X k * (1 - X l) ∂_l ∂_k F +`
`(C c - C (a + b l + 1) * X l) ∂_l F - ∑_{k ≠ l} C (b l) * (X k ∂_k F) - C (a * b l) * F`. -/
@[expose] noncomputable def lauricellaDiffOpL (a : R) (b : σ → R) (c : R) (l : σ) :
    _root_.MvPowerSeries σ R →ₗ[R] _root_.MvPowerSeries σ R where
  toFun F :=
    X l * (1 - X l) * pderiv l (pderiv l F) +
      (∑ k with k ≠ l, X k * (1 - X l) * pderiv l (pderiv k F)) +
      (C c - C (a + b l + 1) * X l) * pderiv l F -
      (∑ k with k ≠ l, C (b l) * (X k * pderiv k F)) -
      C (a * b l) * F
  map_add' F G := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' r F := by
    simp only [Derivation.map_smul, RingHom.id_apply]
    simp only [smul_eq_C_mul]
    rw [show (∑ k with k ≠ l, X k * (1 - X l) * (C r * pderiv l (pderiv k F))) =
        C r * ∑ k with k ≠ l, X k * (1 - X l) * pderiv l (pderiv k F) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show (∑ k with k ≠ l, C (b l) * (X k * (C r * pderiv k F))) =
        C r * ∑ k with k ≠ l, C (b l) * (X k * pderiv k F) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    ring

/-- Definitional formula for `PaperLib.MvPowerSeries.lauricellaDiffOpL` as a function. -/
theorem lauricellaDiffOpL_def (a : R) (b : σ → R) (c : R) (l : σ) :
    ⇑(lauricellaDiffOpL a b c l) = fun F : _root_.MvPowerSeries σ R ↦
      X l * (1 - X l) * pderiv l (pderiv l F) +
        (∑ k with k ≠ l, X k * (1 - X l) * pderiv l (pderiv k F)) +
        (C c - C (a + b l + 1) * X l) * pderiv l F -
        (∑ k with k ≠ l, C (b l) * (X k * pderiv k F)) -
        C (a * b l) * F :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.MvPowerSeries.lauricellaDiffOpL`. -/
theorem lauricellaDiffOpL_apply (a : R) (b : σ → R) (c : R) (l : σ)
    (F : _root_.MvPowerSeries σ R) :
    lauricellaDiffOpL a b c l F =
      X l * (1 - X l) * pderiv l (pderiv l F) +
        (∑ k with k ≠ l, X k * (1 - X l) * pderiv l (pderiv k F)) +
        (C c - C (a + b l + 1) * X l) * pderiv l F -
        (∑ k with k ≠ l, C (b l) * (X k * pderiv k F)) -
        C (a * b l) * F :=
  rfl

@[simp]
theorem lauricellaDiffOpL_C (a : R) (b : σ → R) (c : R) (l : σ) (r : R) :
    lauricellaDiffOpL a b c l (C r) = -(C a * C (b l) * C r) := by
  simp [lauricellaDiffOpL_apply, mul_assoc]

@[simp]
theorem lauricellaDiffOpL_one (a : R) (b : σ → R) (c : R) (l : σ) :
    lauricellaDiffOpL a b c l (1 : _root_.MvPowerSeries σ R) = -(C a * C (b l)) := by
  simpa using lauricellaDiffOpL_C a b c l (1 : R)

@[simp]
theorem lauricellaDiffOpL_X_self (a : R) (b : σ → R) (c : R) (l : σ) :
    lauricellaDiffOpL a b c l (X l) = C c - (C a + 1) * (C (b l) + 1) * X l := by
  rw [lauricellaDiffOpL_apply, pderiv_X_self, pderiv_one]
  have hsum1 : (∑ k with k ≠ l,
      X k * (1 - X l) * pderiv l (pderiv k (X l : _root_.MvPowerSeries σ R))) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [pderiv_X_of_ne (Finset.mem_filter.mp hk).2.symm, map_zero, mul_zero]
  have hsum2 : (∑ k with k ≠ l,
      C (b l) * (X k * pderiv k (X l : _root_.MvPowerSeries σ R))) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [pderiv_X_of_ne (Finset.mem_filter.mp hk).2.symm, mul_zero, mul_zero]
  rw [hsum1, hsum2]
  simp only [mul_zero, zero_add, mul_one, sub_zero, map_add, map_mul, map_one]
  ring

@[simp]
theorem lauricellaDiffOpL_X_of_ne (a : R) (b : σ → R) (c : R) {j l : σ} (hjl : j ≠ l) :
    lauricellaDiffOpL a b c l (X j) = -((C a + 1) * C (b l) * X j) := by
  rw [lauricellaDiffOpL_apply, pderiv_X_of_ne hjl, map_zero, mul_zero, mul_zero, zero_add]
  have hsum1 : (∑ k with k ≠ l,
      X k * (1 - X l) * pderiv l (pderiv k (X j : _root_.MvPowerSeries σ R))) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases eq_or_ne j k with rfl | hjk
    · rw [pderiv_X_self, pderiv_one, mul_zero]
    · rw [pderiv_X_of_ne hjk, map_zero, mul_zero]
  have hsum2 : (∑ k with k ≠ l,
      C (b l) * (X k * pderiv k (X j : _root_.MvPowerSeries σ R))) = C (b l) * X j := by
    rw [Finset.sum_eq_single j]
    · rw [pderiv_X_self, mul_one]
    · intro k _ hkj
      rw [pderiv_X_of_ne hkj.symm, mul_zero, mul_zero]
    · intro hj
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjl⟩) hj
  rw [hsum1, hsum2]
  simp only [zero_add, map_mul]
  ring

end OpL

section OpPair

variable {R σ : Type*} [CommRing R]

/-- The `(l, m)` cross-derivative Lauricella compatibility operator on `MvPowerSeries σ R`:
`(X l - X m) * pderiv l (pderiv m F) + C (b l) * pderiv m F - C (b m) * pderiv l F`. -/
@[expose] noncomputable def lauricellaDiffOpPair (b : σ → R) (l m : σ) :
    _root_.MvPowerSeries σ R →ₗ[R] _root_.MvPowerSeries σ R where
  toFun F :=
    (X l - X m) * pderiv l (pderiv m F) + C (b l) * pderiv m F - C (b m) * pderiv l F
  map_add' F G := by
    simp only [map_add, mul_add]
    abel
  map_smul' r F := by
    simp only [Derivation.map_smul, RingHom.id_apply]
    simp only [smul_eq_C_mul]
    ring

/-- Definitional formula for `PaperLib.MvPowerSeries.lauricellaDiffOpPair` as a function. -/
theorem lauricellaDiffOpPair_def (b : σ → R) (l m : σ) :
    ⇑(lauricellaDiffOpPair b l m) = fun F : _root_.MvPowerSeries σ R ↦
      (X l - X m) * pderiv l (pderiv m F) + C (b l) * pderiv m F - C (b m) * pderiv l F :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.MvPowerSeries.lauricellaDiffOpPair`. -/
theorem lauricellaDiffOpPair_apply (b : σ → R) (l m : σ) (F : _root_.MvPowerSeries σ R) :
    lauricellaDiffOpPair b l m F =
      (X l - X m) * pderiv l (pderiv m F) + C (b l) * pderiv m F - C (b m) * pderiv l F :=
  rfl

@[simp]
theorem lauricellaDiffOpPair_self (b : σ → R) (l : σ) :
    lauricellaDiffOpPair b l l = 0 := by
  ext1 F
  rw [lauricellaDiffOpPair_apply, sub_self, zero_mul, zero_add, sub_self, LinearMap.zero_apply]

/-- Antisymmetry of `PaperLib.MvPowerSeries.lauricellaDiffOpPair`:
`lauricellaDiffOpPair b l m = -lauricellaDiffOpPair b m l`. -/
theorem lauricellaDiffOpPair_symm (b : σ → R) (l m : σ) :
    lauricellaDiffOpPair b l m = -lauricellaDiffOpPair b m l := by
  ext1 F
  rw [LinearMap.neg_apply, lauricellaDiffOpPair_apply, lauricellaDiffOpPair_apply,
    pderiv_apply_comm l m F]
  ring

@[simp]
theorem lauricellaDiffOpPair_C (b : σ → R) (l m : σ) (r : R) :
    lauricellaDiffOpPair b l m (C r) = 0 := by
  simp [lauricellaDiffOpPair_apply]

@[simp]
theorem lauricellaDiffOpPair_one (b : σ → R) (l m : σ) :
    lauricellaDiffOpPair b l m (1 : _root_.MvPowerSeries σ R) = 0 := by
  simpa using lauricellaDiffOpPair_C b l m (1 : R)

/-- Evaluation of `lauricellaDiffOpPair b l m` on the first coordinate `X l` when `l ≠ m`. -/
theorem lauricellaDiffOpPair_X_of_ne_left (b : σ → R) {l m : σ} (hlm : l ≠ m) :
    lauricellaDiffOpPair b l m (X l) = -C (b m) := by
  rw [lauricellaDiffOpPair_apply, pderiv_X_self, pderiv_X_of_ne hlm, map_zero, mul_zero,
    zero_add, mul_zero, zero_sub, mul_one]

/-- Evaluation of `lauricellaDiffOpPair b l m` on the second coordinate `X m` when `l ≠ m`. -/
theorem lauricellaDiffOpPair_X_of_ne_right (b : σ → R) {l m : σ} (hlm : l ≠ m) :
    lauricellaDiffOpPair b l m (X m) = C (b l) := by
  rw [lauricellaDiffOpPair_apply, pderiv_X_self, pderiv_X_of_ne hlm.symm, pderiv_one,
    mul_zero, zero_add, mul_one, mul_zero, sub_zero]

/-- Vanishing of `lauricellaDiffOpPair b l m` on any coordinate `X j` distinct from both `l` and
`m`. -/
theorem lauricellaDiffOpPair_X_of_ne (b : σ → R) {j l m : σ} (hjl : j ≠ l) (hjm : j ≠ m) :
    lauricellaDiffOpPair b l m (X j) = 0 := by
  rw [lauricellaDiffOpPair_apply, pderiv_X_of_ne hjl, pderiv_X_of_ne hjm, map_zero, mul_zero,
    mul_zero, mul_zero, add_zero, sub_zero]

@[simp]
theorem lauricellaDiffOpPair_X [DecidableEq σ] (b : σ → R) (l m j : σ) :
    lauricellaDiffOpPair b l m (X j) =
      (if j = m then C (b l) else 0) - (if j = l then C (b m) else 0) := by
  by_cases hlm : l = m
  · subst hlm
    simp
  · by_cases hjl : j = l
    · subst hjl
      simp [lauricellaDiffOpPair_X_of_ne_left b hlm, hlm]
    · by_cases hjm : j = m
      · subst hjm
        simp [lauricellaDiffOpPair_X_of_ne_right b hlm, hjl]
      · simp [lauricellaDiffOpPair_X_of_ne b hjl hjm, hjl, hjm]

end OpPair

section Coefficients

private lemma coeff_X_mul_eq {σ R : Type*} [CommRing R] (i : σ)
    (G : _root_.MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (X i * G) = if 1 ≤ n i then coeff (n - Finsupp.single i 1) G else 0 := by
  classical
  rw [X_def, coeff_monomial_mul, one_mul]
  simp only [Finsupp.single_le_iff]

private lemma coeff_X_mul_pderiv_self {σ R : Type*} [CommRing R] (i : σ)
    (G : _root_.MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (X i * pderiv i G) = (n i : R) * coeff n G := by
  classical
  rw [coeff_X_mul_eq]
  split_ifs with h
  · rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel (Nat.one_le_iff_ne_zero.mp h),
      Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
      Nat.cast_sub h, Nat.cast_one, sub_add_cancel, mul_comm]
  · have hn0 : n i = 0 := Nat.lt_one_iff.mp (not_le.mp h)
    rw [hn0, Nat.cast_zero, zero_mul]

private lemma coeff_X_mul_X_mul_pderiv_self {σ R : Type*} [CommRing R] (l : σ)
    (F : _root_.MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (X l * (X l * pderiv l (pderiv l F))) = (n l : R) * ((n l : R) - 1) * coeff n F := by
  classical
  rw [coeff_X_mul_eq]
  split_ifs with h
  · rw [coeff_X_mul_pderiv_self, coeff_pderiv,
      Finsupp.sub_add_single_one_cancel (Nat.one_le_iff_ne_zero.mp h),
      Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
      Nat.cast_sub h, Nat.cast_one, sub_add_cancel]
    ring
  · have hn0 : n l = 0 := Nat.lt_one_iff.mp (not_le.mp h)
    rw [hn0, Nat.cast_zero, zero_mul, zero_mul]

private lemma coeff_X_mul_X_mul_pderiv_of_ne {σ R : Type*} [CommRing R] {k l : σ} (hkl : k ≠ l)
    (F : _root_.MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (X l * (X k * pderiv k (pderiv l F))) = (n k : R) * (n l : R) * coeff n F := by
  classical
  rw [coeff_X_mul_eq]
  split_ifs with h
  · simp only [coeff_X_mul_pderiv_self, coeff_pderiv,
      Finsupp.sub_add_single_one_cancel (Nat.one_le_iff_ne_zero.mp h),
      Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hkl, tsub_zero,
      Finsupp.single_eq_same, Nat.cast_sub h, Nat.cast_one, sub_add_cancel]
    ring
  · have hn0 : n l = 0 := Nat.lt_one_iff.mp (not_le.mp h)
    rw [hn0, Nat.cast_zero, mul_zero, zero_mul]

/-- Exact `n`-th coefficient formula for `PaperLib.MvPowerSeries.lauricellaDiffOpL` acting on any
formal power series `F : MvPowerSeries σ R` over any commutative ring `R`. -/
@[simp, grind =]
theorem coeff_lauricellaDiffOpL {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (a : R) (b : σ → R) (c : R) (l : σ) (F : _root_.MvPowerSeries σ R) (n : σ →₀ ℕ) :
    (lauricellaDiffOpL a b c l F).coeff n =
      (1 + (n l : R)) * (c + (n.degree : R)) * F.coeff (n + Finsupp.single l 1) -
        (b l + (n l : R)) * (a + (n.degree : R)) * F.coeff n := by
  have hdeg : (n.degree : R) = ∑ k : σ, (n k : R) := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  have hsum_ne : (∑ k with k ≠ l, (n k : R)) = (n.degree : R) - (n l : R) := by
    rw [hdeg, ← Finset.add_sum_erase Finset.univ (fun k ↦ (n k : R)) (Finset.mem_univ l),
      Finset.filter_ne']
    ring
  have ht1 : coeff n (X l * (1 - X l) * pderiv l (pderiv l F)) =
      (n l : R) * (coeff (n + Finsupp.single l 1) F * ((n l : R) + 1)) -
        (n l : R) * ((n l : R) - 1) * coeff n F := by
    rw [show X l * (1 - X l) * pderiv l (pderiv l F) =
        X l * pderiv l (pderiv l F) - X l * (X l * pderiv l (pderiv l F)) by ring,
      map_sub, coeff_X_mul_pderiv_self, coeff_pderiv, coeff_X_mul_X_mul_pderiv_self]
  have ht2 : coeff n (∑ k with k ≠ l, X k * (1 - X l) * pderiv l (pderiv k F)) =
      (∑ k with k ≠ l, (n k : R)) * (coeff (n + Finsupp.single l 1) F * ((n l : R) + 1)) -
        (∑ k with k ≠ l, (n k : R)) * (n l : R) * coeff n F := by
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.univ.filter (· ≠ l),
        coeff n (X k * (1 - X l) * pderiv l (pderiv k F)) =
          (n k : R) * (coeff (n + Finsupp.single l 1) F * ((n l : R) + 1)) -
            (n k : R) * (n l : R) * coeff n F := fun k hk ↦ by
      have hkl : k ≠ l := (Finset.mem_filter.mp hk).2
      rw [show X k * (1 - X l) * pderiv l (pderiv k F) =
          X k * pderiv k (pderiv l F) - X l * (X k * pderiv k (pderiv l F)) by
          rw [pderiv_apply_comm l k F]; ring,
        map_sub, coeff_X_mul_pderiv_self, coeff_pderiv, coeff_X_mul_X_mul_pderiv_of_ne hkl]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, ← Finset.sum_mul]
  have ht3 : coeff n ((C c - C (a + b l + 1) * X l) * pderiv l F) =
      c * (coeff (n + Finsupp.single l 1) F * ((n l : R) + 1)) -
        (a + b l + 1) * ((n l : R) * coeff n F) := by
    rw [show (C c - C (a + b l + 1) * X l) * pderiv l F =
        C c * pderiv l F - C (a + b l + 1) * (X l * pderiv l F) by ring,
      map_sub, coeff_C_mul, coeff_C_mul, coeff_pderiv, coeff_X_mul_pderiv_self]
  have ht4 : coeff n (∑ k with k ≠ l, C (b l) * (X k * pderiv k F)) =
      b l * (∑ k with k ≠ l, (n k : R)) * coeff n F := by
    rw [map_sum]
    simp_rw [coeff_C_mul, coeff_X_mul_pderiv_self, ← mul_assoc, ← Finset.sum_mul,
      ← Finset.mul_sum]
  rw [lauricellaDiffOpL_apply, map_sub, map_sub, map_add, map_add, ht1, ht2, ht3, ht4,
    coeff_C_mul, hsum_ne]
  ring

/-- Exact `n`-th coefficient formula for `PaperLib.MvPowerSeries.lauricellaDiffOpPair` acting on
any formal power series `F : MvPowerSeries σ R` over any commutative ring `R` (valid for all
`l, m : σ`, and in particular for `l ≠ m`). -/
@[simp, grind =]
theorem coeff_lauricellaDiffOpPair {R σ : Type*} [CommRing R] (b : σ → R) (l m : σ)
    (F : _root_.MvPowerSeries σ R) (n : σ →₀ ℕ) :
    (lauricellaDiffOpPair b l m F).coeff n =
      (b l + (n l : R)) * (1 + (n m : R)) * F.coeff (n + Finsupp.single m 1) -
        (b m + (n m : R)) * (1 + (n l : R)) * F.coeff (n + Finsupp.single l 1) := by
  rw [lauricellaDiffOpPair_apply, show (X l - X m) * pderiv l (pderiv m F) +
      C (b l) * pderiv m F - C (b m) * pderiv l F =
      (X l * pderiv l (pderiv m F) + C (b l) * pderiv m F) -
        (X m * pderiv m (pderiv l F) + C (b m) * pderiv l F) by
      rw [pderiv_apply_comm l m F]; ring,
    map_sub, map_add, map_add, coeff_X_mul_pderiv_self, coeff_X_mul_pderiv_self,
    coeff_C_mul, coeff_C_mul, coeff_pderiv, coeff_pderiv]
  ring

end Coefficients

end Operators

end PaperLib.MvPowerSeries

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section PolyOperators

private lemma coe_sub_mv {R σ : Type*} [CommRing R] (p q : _root_.MvPolynomial σ R) :
    ((p - q : _root_.MvPolynomial σ R) : _root_.MvPowerSeries σ R) =
      (p : _root_.MvPowerSeries σ R) - (q : _root_.MvPowerSeries σ R) :=
  map_sub (coeToMvPowerSeries.ringHom (σ := σ) (R := R)) p q

private lemma coe_neg_mv {R σ : Type*} [CommRing R] (p : _root_.MvPolynomial σ R) :
    ((-p : _root_.MvPolynomial σ R) : _root_.MvPowerSeries σ R) =
      -(p : _root_.MvPowerSeries σ R) :=
  map_neg (coeToMvPowerSeries.ringHom (σ := σ) (R := R)) p

section PolyOpL

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- Polynomial counterpart of `PaperLib.MvPowerSeries.lauricellaDiffOpL` as an `R`-linear
endomorphism of `MvPolynomial σ R`. -/
@[expose] noncomputable def lauricellaDiffOpLPoly (a : R) (b : σ → R) (c : R) (l : σ) :
    _root_.MvPolynomial σ R →ₗ[R] _root_.MvPolynomial σ R where
  toFun P :=
    X l * (1 - X l) * pderiv l (pderiv l P) +
      (∑ k with k ≠ l, X k * (1 - X l) * pderiv l (pderiv k P)) +
      (C c - C (a + b l + 1) * X l) * pderiv l P -
      (∑ k with k ≠ l, C (b l) * (X k * pderiv k P)) -
      C (a * b l) * P
  map_add' P Q := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' r P := by
    simp only [Derivation.map_smul, RingHom.id_apply]
    simp only [smul_eq_C_mul]
    rw [show (∑ k with k ≠ l, X k * (1 - X l) * (C r * pderiv l (pderiv k P))) =
        C r * ∑ k with k ≠ l, X k * (1 - X l) * pderiv l (pderiv k P) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show (∑ k with k ≠ l, C (b l) * (X k * (C r * pderiv k P))) =
        C r * ∑ k with k ≠ l, C (b l) * (X k * pderiv k P) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    ring

/-- Definitional formula for `PaperLib.MvPolynomial.lauricellaDiffOpLPoly` as a function. -/
theorem lauricellaDiffOpLPoly_def (a : R) (b : σ → R) (c : R) (l : σ) :
    ⇑(lauricellaDiffOpLPoly a b c l) = fun P : _root_.MvPolynomial σ R ↦
      X l * (1 - X l) * pderiv l (pderiv l P) +
        (∑ k with k ≠ l, X k * (1 - X l) * pderiv l (pderiv k P)) +
        (C c - C (a + b l + 1) * X l) * pderiv l P -
        (∑ k with k ≠ l, C (b l) * (X k * pderiv k P)) -
        C (a * b l) * P :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.MvPolynomial.lauricellaDiffOpLPoly`. -/
theorem lauricellaDiffOpLPoly_apply (a : R) (b : σ → R) (c : R) (l : σ)
    (P : _root_.MvPolynomial σ R) :
    lauricellaDiffOpLPoly a b c l P =
      X l * (1 - X l) * pderiv l (pderiv l P) +
        (∑ k with k ≠ l, X k * (1 - X l) * pderiv l (pderiv k P)) +
        (C c - C (a + b l + 1) * X l) * pderiv l P -
        (∑ k with k ≠ l, C (b l) * (X k * pderiv k P)) -
        C (a * b l) * P :=
  rfl

/-- Coercion from `MvPolynomial σ R` to `MvPowerSeries σ R` intertwines
`PaperLib.MvPolynomial.lauricellaDiffOpLPoly` with `PaperLib.MvPowerSeries.lauricellaDiffOpL`. -/
@[simp, norm_cast]
theorem coe_lauricellaDiffOpLPoly (a : R) (b : σ → R) (c : R) (l : σ)
    (P : _root_.MvPolynomial σ R) :
    ((lauricellaDiffOpLPoly a b c l P : _root_.MvPolynomial σ R) : _root_.MvPowerSeries σ R) =
      PaperLib.MvPowerSeries.lauricellaDiffOpL a b c l (P : _root_.MvPowerSeries σ R) := by
  rw [lauricellaDiffOpLPoly_apply, PaperLib.MvPowerSeries.lauricellaDiffOpL_apply]
  have hsum : ∀ (s : Finset σ) (f : σ → _root_.MvPolynomial σ R),
      ((∑ k ∈ s, f k : _root_.MvPolynomial σ R) : _root_.MvPowerSeries σ R) =
        ∑ k ∈ s, (f k : _root_.MvPowerSeries σ R) := fun s f ↦
    map_sum (coeToMvPowerSeries.ringHom (σ := σ) (R := R)) f s
  simp only [coe_sub_mv, coe_add, coe_mul, coe_C, coe_X, coe_one, hsum,
    ← _root_.MvPowerSeries.pderiv_coe]

@[simp]
theorem lauricellaDiffOpLPoly_C (a : R) (b : σ → R) (c : R) (l : σ) (r : R) :
    lauricellaDiffOpLPoly a b c l (C r) = -(C a * C (b l) * C r) := by
  apply _root_.MvPolynomial.coe_injective σ R
  simp [coe_neg_mv]

@[simp]
theorem lauricellaDiffOpLPoly_one (a : R) (b : σ → R) (c : R) (l : σ) :
    lauricellaDiffOpLPoly a b c l (1 : _root_.MvPolynomial σ R) = -(C a * C (b l)) := by
  simpa using lauricellaDiffOpLPoly_C a b c l (1 : R)

@[simp]
theorem lauricellaDiffOpLPoly_X_self (a : R) (b : σ → R) (c : R) (l : σ) :
    lauricellaDiffOpLPoly a b c l (X l) = C c - (C a + 1) * (C (b l) + 1) * X l := by
  apply _root_.MvPolynomial.coe_injective σ R
  simp [coe_sub_mv]

@[simp]
theorem lauricellaDiffOpLPoly_X_of_ne (a : R) (b : σ → R) (c : R) {j l : σ} (hjl : j ≠ l) :
    lauricellaDiffOpLPoly a b c l (X j) = -((C a + 1) * C (b l) * X j) := by
  apply _root_.MvPolynomial.coe_injective σ R
  simp [hjl, coe_neg_mv]

/-- Exact `n`-th coefficient formula for `PaperLib.MvPolynomial.lauricellaDiffOpLPoly`. -/
@[simp, grind =]
theorem coeff_lauricellaDiffOpLPoly (a : R) (b : σ → R) (c : R) (l : σ)
    (P : _root_.MvPolynomial σ R) (n : σ →₀ ℕ) :
    (lauricellaDiffOpLPoly a b c l P).coeff n =
      (1 + (n l : R)) * (c + (n.degree : R)) * P.coeff (n + Finsupp.single l 1) -
        (b l + (n l : R)) * (a + (n.degree : R)) * P.coeff n := by
  rw [← coeff_coe, coe_lauricellaDiffOpLPoly, PaperLib.MvPowerSeries.coeff_lauricellaDiffOpL]
  simp only [coeff_coe]

end PolyOpL

section PolyOpPair

variable {R σ : Type*} [CommRing R]

/-- Polynomial counterpart of `PaperLib.MvPowerSeries.lauricellaDiffOpPair` as an `R`-linear
endomorphism of `MvPolynomial σ R`. -/
@[expose] noncomputable def lauricellaDiffOpPairPoly (b : σ → R) (l m : σ) :
    _root_.MvPolynomial σ R →ₗ[R] _root_.MvPolynomial σ R where
  toFun P :=
    (X l - X m) * pderiv l (pderiv m P) + C (b l) * pderiv m P - C (b m) * pderiv l P
  map_add' P Q := by
    simp only [map_add, mul_add]
    abel
  map_smul' r P := by
    simp only [Derivation.map_smul, RingHom.id_apply]
    simp only [smul_eq_C_mul]
    ring

/-- Definitional formula for `PaperLib.MvPolynomial.lauricellaDiffOpPairPoly` as a function. -/
theorem lauricellaDiffOpPairPoly_def (b : σ → R) (l m : σ) :
    ⇑(lauricellaDiffOpPairPoly b l m) = fun P : _root_.MvPolynomial σ R ↦
      (X l - X m) * pderiv l (pderiv m P) + C (b l) * pderiv m P - C (b m) * pderiv l P :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.MvPolynomial.lauricellaDiffOpPairPoly`. -/
theorem lauricellaDiffOpPairPoly_apply (b : σ → R) (l m : σ) (P : _root_.MvPolynomial σ R) :
    lauricellaDiffOpPairPoly b l m P =
      (X l - X m) * pderiv l (pderiv m P) + C (b l) * pderiv m P - C (b m) * pderiv l P :=
  rfl

/-- Coercion from `MvPolynomial σ R` to `MvPowerSeries σ R` intertwines
`PaperLib.MvPolynomial.lauricellaDiffOpPairPoly` with
`PaperLib.MvPowerSeries.lauricellaDiffOpPair`. -/
@[simp, norm_cast]
theorem coe_lauricellaDiffOpPairPoly (b : σ → R) (l m : σ) (P : _root_.MvPolynomial σ R) :
    ((lauricellaDiffOpPairPoly b l m P : _root_.MvPolynomial σ R) : _root_.MvPowerSeries σ R) =
      PaperLib.MvPowerSeries.lauricellaDiffOpPair b l m (P : _root_.MvPowerSeries σ R) := by
  rw [lauricellaDiffOpPairPoly_apply, PaperLib.MvPowerSeries.lauricellaDiffOpPair_apply]
  simp only [coe_sub_mv, coe_add, coe_mul, coe_C, coe_X, ← _root_.MvPowerSeries.pderiv_coe]

@[simp]
theorem lauricellaDiffOpPairPoly_self (b : σ → R) (l : σ) :
    lauricellaDiffOpPairPoly b l l = 0 := by
  refine LinearMap.ext fun P ↦ _root_.MvPolynomial.coe_injective σ R ?_
  simp

/-- Antisymmetry of `PaperLib.MvPolynomial.lauricellaDiffOpPairPoly`:
`lauricellaDiffOpPairPoly b l m = -lauricellaDiffOpPairPoly b m l`. -/
theorem lauricellaDiffOpPairPoly_symm (b : σ → R) (l m : σ) :
    lauricellaDiffOpPairPoly b l m = -lauricellaDiffOpPairPoly b m l := by
  refine LinearMap.ext fun P ↦ _root_.MvPolynomial.coe_injective σ R ?_
  rw [LinearMap.neg_apply, coe_neg_mv, coe_lauricellaDiffOpPairPoly, coe_lauricellaDiffOpPairPoly,
    PaperLib.MvPowerSeries.lauricellaDiffOpPair_symm, LinearMap.neg_apply]

@[simp]
theorem lauricellaDiffOpPairPoly_C (b : σ → R) (l m : σ) (r : R) :
    lauricellaDiffOpPairPoly b l m (C r) = 0 := by
  apply _root_.MvPolynomial.coe_injective σ R
  simp

@[simp]
theorem lauricellaDiffOpPairPoly_one (b : σ → R) (l m : σ) :
    lauricellaDiffOpPairPoly b l m (1 : _root_.MvPolynomial σ R) = 0 := by
  simpa using lauricellaDiffOpPairPoly_C b l m (1 : R)

@[simp]
theorem lauricellaDiffOpPairPoly_X [DecidableEq σ] (b : σ → R) (l m j : σ) :
    lauricellaDiffOpPairPoly b l m (X j) =
      (if j = m then C (b l) else 0) - (if j = l then C (b m) else 0) := by
  apply _root_.MvPolynomial.coe_injective σ R
  rw [coe_lauricellaDiffOpPairPoly, coe_X, PaperLib.MvPowerSeries.lauricellaDiffOpPair_X,
    coe_sub_mv]
  split_ifs <;> simp

/-- Exact `n`-th coefficient formula for `PaperLib.MvPolynomial.lauricellaDiffOpPairPoly`. -/
@[simp, grind =]
theorem coeff_lauricellaDiffOpPairPoly (b : σ → R) (l m : σ) (P : _root_.MvPolynomial σ R)
    (n : σ →₀ ℕ) :
    (lauricellaDiffOpPairPoly b l m P).coeff n =
      (b l + (n l : R)) * (1 + (n m : R)) * P.coeff (n + Finsupp.single m 1) -
        (b m + (n m : R)) * (1 + (n l : R)) * P.coeff (n + Finsupp.single l 1) := by
  rw [← coeff_coe, coe_lauricellaDiffOpPairPoly,
    PaperLib.MvPowerSeries.coeff_lauricellaDiffOpPair]
  simp only [coeff_coe]

end PolyOpPair

end PolyOperators

end PaperLib.MvPolynomial

namespace PaperLib.MvPowerSeries

open _root_.MvPowerSeries

section LauricellaSystemPDE

/-- **Main PDE theorem (`L_l` equations).** Over any field `K` of characteristic zero with
`-c ∉ ℕ`, the Lauricella series `lauricellaD a b c` is annihilated by `lauricellaDiffOpL a b c l`
for every coordinate `l : σ`. -/
theorem lauricellaDiffOpL_lauricellaD_eq_zero {K : Type*} [Field K] [CharZero K]
    {σ : Type*} [Fintype σ] [DecidableEq σ] (a : K) (b : σ → K) {c : K}
    (hc : ∀ k : ℕ, -c ≠ (k : K)) (l : σ) :
    lauricellaDiffOpL a b c l (lauricellaD a b c) = 0 := by
  ext n
  rw [coeff_lauricellaDiffOpL, coeff_lauricellaD, coeff_lauricellaD, coeff_zero,
    lauricellaCoeff_add_single_of_charZero a b hc n l, sub_self]

/-- **Main PDE theorem (`D_{l, m}` compatibility equations).** Over any field `K` of
characteristic zero with `-c ∉ ℕ`, the Lauricella series `lauricellaD a b c` is annihilated by
`lauricellaDiffOpPair b l m` for all coordinates `l, m : σ`. -/
theorem lauricellaDiffOpPair_lauricellaD_eq_zero {K : Type*} [Field K] [CharZero K]
    {σ : Type*} [Fintype σ] (a : K) (b : σ → K) {c : K}
    (hc : ∀ k : ℕ, -c ≠ (k : K)) (l m : σ) :
    lauricellaDiffOpPair b l m (lauricellaD a b c) = 0 := by
  ext n
  rw [coeff_lauricellaDiffOpPair, coeff_lauricellaD, coeff_lauricellaD, coeff_zero, sub_eq_zero]
  have hc_step : c + (n.degree : K) ≠ 0 :=
    fun h ↦ hc n.degree (eq_neg_of_add_eq_zero_right h).symm
  refine mul_left_cancel₀ hc_step ?_
  calc (c + (n.degree : K)) * ((b l + (n l : K)) * (1 + (n m : K)) *
        lauricellaCoeff a b c (n + Finsupp.single m 1))
      = (b l + (n l : K)) * ((1 + (n m : K)) * (c + (n.degree : K)) *
        lauricellaCoeff a b c (n + Finsupp.single m 1)) := by ring
    _ = (b l + (n l : K)) * ((b m + (n m : K)) * (a + (n.degree : K)) *
        lauricellaCoeff a b c n) := by
        rw [lauricellaCoeff_add_single_of_charZero a b hc n m]
    _ = (b m + (n m : K)) * ((1 + (n l : K)) * (c + (n.degree : K)) *
        lauricellaCoeff a b c (n + Finsupp.single l 1)) := by
        rw [lauricellaCoeff_add_single_of_charZero a b hc n l]; ring
    _ = (c + (n.degree : K)) * ((b m + (n m : K)) * (1 + (n l : K)) *
        lauricellaCoeff a b c (n + Finsupp.single l 1)) := by ring

/-- **Uniqueness theorem.** Over any field `K` of characteristic zero with `-c ∉ ℕ`, every formal
power series `F : MvPowerSeries σ K` annihilated by `lauricellaDiffOpL a b c l` for all `l : σ`
is the constant scalar multiple `F.constantCoeff • lauricellaD a b c`. -/
theorem eq_constantCoeff_smul_lauricellaD_of_lauricellaDiffOpL_eq_zero {K : Type*} [Field K]
    [CharZero K] {σ : Type*} [Fintype σ] [DecidableEq σ] (a : K) (b : σ → K) {c : K}
    (hc : ∀ k : ℕ, -c ≠ (k : K)) {F : _root_.MvPowerSeries σ K}
    (hF : ∀ l : σ, lauricellaDiffOpL a b c l F = 0) :
    F = F.constantCoeff • lauricellaD a b c := by
  ext n
  rw [coeff_smul, coeff_lauricellaD]
  suffices h : ∀ d : ℕ, ∀ n : σ →₀ ℕ, n.degree = d →
      coeff n F = constantCoeff F * lauricellaCoeff a b c n from
    h n.degree n rfl
  intro d
  induction d with
  | zero =>
    intro n hn
    have hn0 : n = 0 := (Finsupp.degree_eq_zero_iff n).mp hn
    subst hn0
    rw [coeff_zero_eq_constantCoeff_apply, lauricellaCoeff_zero, mul_one]
  | succ d ih =>
    intro n hn
    have hn_ne : n ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hn
      exact Nat.zero_ne_add_one d hn
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.mp hn_ne
    let m : σ →₀ ℕ := n - Finsupp.single l 1
    have hmn : m + Finsupp.single l 1 = n := Finsupp.sub_add_single_one_cancel hl
    have hm_deg : m.degree = d := by
      have hdeg := congrArg Finsupp.degree hmn
      rw [map_add, Finsupp.degree_single, hn] at hdeg
      exact Nat.add_right_cancel hdeg
    have hm_ih : coeff m F = constantCoeff F * lauricellaCoeff a b c m := ih m hm_deg
    have hcoeff := congrArg (coeff m) (hF l)
    rw [coeff_lauricellaDiffOpL, coeff_zero, hmn, sub_eq_zero] at hcoeff
    have h1 : (1 + (m l : K)) ≠ 0 := by
      rw [add_comm, ← Nat.cast_one, ← Nat.cast_add]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m l))
    have hc_step : c + (m.degree : K) ≠ 0 :=
      fun h ↦ hc m.degree (eq_neg_of_add_eq_zero_right h).symm
    refine mul_left_cancel₀ (mul_ne_zero h1 hc_step) ?_
    calc (1 + (m l : K)) * (c + (m.degree : K)) * coeff n F
        = (b l + (m l : K)) * (a + (m.degree : K)) * coeff m F := hcoeff
      _ = constantCoeff F * ((b l + (m l : K)) * (a + (m.degree : K)) *
          lauricellaCoeff a b c m) := by rw [hm_ih]; ring
      _ = constantCoeff F * ((1 + (m l : K)) * (c + (m.degree : K)) *
          lauricellaCoeff a b c n) := by
          rw [← hmn, lauricellaCoeff_add_single_of_charZero a b hc m l]
      _ = (1 + (m l : K)) * (c + (m.degree : K)) * (constantCoeff F * lauricellaCoeff a b c n) :=
          by ring

end LauricellaSystemPDE

section PositiveCharCounterexample

/-- Concrete `ZMod 3` power series `X 0 ^ 3 + X 0 ^ 4` demonstrating that uniqueness of solutions
to `lauricellaDiffOpL` fails in positive characteristic. -/
@[expose] noncomputable def zmod3CounterexampleSeries : _root_.MvPowerSeries (Fin 1) (ZMod 3) :=
  X 0 ^ 3 + X 0 ^ 4

/-- Defining formula for `PaperLib.MvPowerSeries.zmod3CounterexampleSeries`. -/
theorem zmod3CounterexampleSeries_def :
    zmod3CounterexampleSeries = (X 0 : _root_.MvPowerSeries (Fin 1) (ZMod 3)) ^ 3 + X 0 ^ 4 :=
  rfl

/-- `PaperLib.MvPowerSeries.zmod3CounterexampleSeries` has vanishing constant coefficient. -/
@[simp]
theorem constantCoeff_zmod3CounterexampleSeries :
    constantCoeff zmod3CounterexampleSeries = 0 := by
  rw [zmod3CounterexampleSeries_def, map_add, map_pow, map_pow, constantCoeff_X]
  norm_num

/-- `PaperLib.MvPowerSeries.zmod3CounterexampleSeries` is nonzero (`coeff (single 0 3) = 1`). -/
theorem zmod3CounterexampleSeries_ne_zero : zmod3CounterexampleSeries ≠ 0 := by
  intro h0
  have h := congrArg (coeff (Finsupp.single (0 : Fin 1) 3)) h0
  rw [zmod3CounterexampleSeries_def, X_pow_eq, X_pow_eq, map_add, coeff_monomial_same,
    coeff_monomial_ne (fun h34 ↦ by simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h34),
    coeff_zero, add_zero] at h
  exact one_ne_zero h

private lemma coeff_zmod3CounterexampleSeries (m : ℕ) :
    coeff (Finsupp.single (0 : Fin 1) m) zmod3CounterexampleSeries =
      (if m = 3 then 1 else 0) + (if m = 4 then 1 else 0) := by
  rw [zmod3CounterexampleSeries_def, X_pow_eq, X_pow_eq, map_add, coeff_monomial, coeff_monomial]
  congr 1 <;> refine if_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩ rfl rfl <;>
    simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h

/-- Sharpness witness in characteristic `3`: `zmod3CounterexampleSeries` is annihilated by
`lauricellaDiffOpL (2 : ZMod 3) ![2] 1 l` for all `l : Fin 1` despite having zero constant
coefficient and being nonzero. -/
theorem lauricellaDiffOpL_zmod3CounterexampleSeries_eq_zero (l : Fin 1) :
    lauricellaDiffOpL (2 : ZMod 3) ![2] 1 l zmod3CounterexampleSeries = 0 := by
  obtain rfl : l = 0 := Subsingleton.elim l 0
  ext n
  have hn : n = Finsupp.single (0 : Fin 1) (n 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
  rw [hn, coeff_lauricellaDiffOpL, coeff_zero, ← Finsupp.single_add, Finsupp.degree_single,
    Finsupp.single_eq_same, Matrix.cons_val_zero, coeff_zmod3CounterexampleSeries,
    coeff_zmod3CounterexampleSeries]
  set m : ℕ := n 0
  rcases m with _ | _ | _ | _ | _ | m
  · simp
  · simp
  · simp only [Nat.cast_ofNat, ↓reduceIte, Nat.reduceAdd, Nat.reduceEqDiff, add_zero, mul_one,
      mul_zero, sub_zero, mul_eq_zero]
    decide
  · simp only [Nat.cast_ofNat, Nat.reduceAdd, Nat.succ_ne_self, ↓reduceIte, Nat.reduceEqDiff,
      add_zero, mul_one]
    decide
  · simp only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, Nat.succ_ne_self,
      add_zero, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero]
    decide
  · have hm1 : m + 5 ≠ 3 := by omega
    have hm2 : m + 5 ≠ 4 := by omega
    have hm3 : m + 5 + 1 ≠ 3 := by omega
    have hm4 : m + 5 + 1 ≠ 4 := by omega
    simp [hm1, hm2, hm3, hm4]

/-- Direct non-uniqueness statement in `ZMod 3`: `zmod3CounterexampleSeries` solves the Lauricella
`L_l` system over `ZMod 3` with parameters `(a, b, c) = (2, ![2], 1)` (`= (1/2, ![1/2], 1)`),
yet `zmod3CounterexampleSeries ≠ constantCoeff zmod3CounterexampleSeries • lauricellaD ...`. -/
theorem zmod3CounterexampleSeries_ne_constantCoeff_smul_lauricellaD :
    (∀ l : Fin 1, lauricellaDiffOpL (2 : ZMod 3) ![2] 1 l zmod3CounterexampleSeries = 0) ∧
      zmod3CounterexampleSeries ≠
        zmod3CounterexampleSeries.constantCoeff •
          lauricellaD (2 : ZMod 3) ![2] (1 : ZMod 3) := by
  refine ⟨lauricellaDiffOpL_zmod3CounterexampleSeries_eq_zero, ?_⟩
  rw [constantCoeff_zmod3CounterexampleSeries, zero_smul]
  exact zmod3CounterexampleSeries_ne_zero

end PositiveCharCounterexample

end PaperLib.MvPowerSeries
