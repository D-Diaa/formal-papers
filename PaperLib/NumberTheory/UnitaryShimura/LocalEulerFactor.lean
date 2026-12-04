module

public import PaperLib.NumberTheory.UnitaryShimura.NormGaussSum
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Diagonal Hermitian Representation Counts and Local Euler Factors

This module formalizes the local representation counts $N_{D, u}(m; c)$, finite Fourier inversion
relating $N_{D, u}(m; c)$ to the diagonal hermitian Gauss sums $G_{D, u}(a, c)$, and exact
evaluation of the local Euler series
$L_{D, u}^{(p)}(m; s) = (1 - p^{2n - 1 - s}) \sum_{\nu = 0}^\infty N_{D, u}(m; p^\nu)\,p^{-\nu s}$
for self-dual hermitian lattices over imaginary quadratic rings
$\mathcal{O}_k = \mathbb{Z}[(1 + \sqrt{-D})/2]$ of odd squarefree discriminant $-D$
($D \equiv 3 \pmod 4$).

## Main declarations

* `UnitaryShimura.diagRepCount`, `UnitaryShimura.diagRepCount_eq_fourier`: local representation
  counts modulo $c$ and their finite Fourier inversion formula.
* `UnitaryShimura.localEulerSeries`, `UnitaryShimura.localEulerFactorEven`,
  `UnitaryShimura.localEulerFactorOdd`: local Euler series and closed-form even/odd local Euler
  factors valid for all $s \in \mathbb{C}$.
* `UnitaryShimura.localEulerFactorEven_eq_of_not_dvd_m`,
  `UnitaryShimura.localEulerFactorOdd_eq_of_not_dvd_m`: simplified local Euler factors when
  $p \nmid |m|$ (so $v_p(m) = 0$) for both $p \nmid D$ and $p \mid D$.
* `UnitaryShimura.localEulerSeries_even_of_not_dvd`, `UnitaryShimura.localEulerSeries_even_of_dvd`,
  `UnitaryShimura.localEulerSeries_eq_localEulerFactorEven`,
  `UnitaryShimura.localEulerSeries_odd_of_not_dvd`, `UnitaryShimura.localEulerSeries_odd_of_dvd`,
  `UnitaryShimura.localEulerSeries_eq_localEulerFactorOdd`: exact evaluation of the local Euler
  series for even and odd ranks $n$, with positive concrete witnesses for $D = 3$, $p \in \{3, 5\}$,
  and $n \in \{2, 3\}$.
-/

public section

namespace UnitaryShimura

open Complex Finset
open scoped Real

/-! ### Local representation counts, finite Fourier inversion, and local Euler factors -/

section LocalEulerDefs

/-- Local representation count
$N_{D, u}(m; c) = \#\left\{x \in (\mathbb{Z}/c\mathbb{Z})^{2n} \;\middle|\;
  \sum_{i} u_i Q_D(x_i) \equiv m \pmod c\right\}$. -/
def diagRepCount {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (m : ℤ) (c : ℕ) [NeZero c] : ℕ :=
  Fintype.card {x : Fin n → ZMod c × ZMod c //
    ((∑ i : Fin n, u i * quadNormForm D (x i).1.val (x i).2.val : ℤ) : ZMod c) = (m : ZMod c)}

/-- Defining cardinality formula for `UnitaryShimura.diagRepCount`. -/
theorem diagRepCount_def {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (m : ℤ) (c : ℕ) [NeZero c] :
    diagRepCount D u m c = Fintype.card {x : Fin n → ZMod c × ZMod c //
      ((∑ i : Fin n, u i * quadNormForm D (x i).1.val (x i).2.val : ℤ) : ZMod c) =
        (m : ZMod c)} := by rfl

/-- At modulus `c = 1`, `diagRepCount D u m 1 = 1`. -/
@[simp, grind =]
theorem diagRepCount_one_right {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (m : ℤ) :
    diagRepCount D u m 1 = 1 := by
  rw [diagRepCount_def, Fintype.card_subtype]
  have hall : (univ.filter (fun x : Fin n → ZMod 1 × ZMod 1 ↦
      ((∑ i : Fin n, u i * quadNormForm D (x i).1.val (x i).2.val : ℤ) : ZMod 1) = (m : ZMod 1))) =
      univ := by ext x; simp [Subsingleton.elim _ (m : ZMod 1)]
  rw [hall, card_univ]; simp

/-- **Finite Fourier inversion** for `diagRepCount`:
$N_{D, u}(m; c) = c^{-1} \sum_{a \in \mathbb{Z}/c\mathbb{Z}} G_{D, u}(a, c)\,e(-a m / c)$. -/
theorem diagRepCount_eq_fourier {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (m : ℤ) (c : ℕ) [NeZero c] :
    (diagRepCount D u m c : ℂ) =
      (c : ℂ)⁻¹ * ∑ a : ZMod c,
        diagHermitianGaussSum D u a.val c * (ZMod.stdAddChar (-a * (m : ZMod c)) : ℂ) := by
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hsum_eq : ∑ a : ZMod c,
        diagHermitianGaussSum D u a.val c * (ZMod.stdAddChar (-a * (m : ZMod c)) : ℂ) =
      (c : ℂ) * (diagRepCount D u m c : ℂ) := by
    simp_rw [diagHermitianGaussSum_eq_sum, sum_mul]; rw [sum_comm]
    have hinner (x : Fin n → ZMod c × ZMod c) :
        ∑ a : ZMod c, (ZMod.stdAddChar (((a.val : ℤ) * ∑ i : Fin n,
              u i * quadNormForm D (x i).1.val (x i).2.val : ℤ) : ZMod c) : ℂ) *
            (ZMod.stdAddChar (-a * (m : ZMod c)) : ℂ) =
          if ((∑ i : Fin n, u i * quadNormForm D (x i).1.val (x i).2.val : ℤ) : ZMod c) =
              (m : ZMod c) then (c : ℂ) else 0 := by
      set Qx : ZMod c :=
        ((∑ i : Fin n, u i * quadNormForm D (x i).1.val (x i).2.val : ℤ) : ZMod c)
      simp_rw [show ∀ a : ZMod c,
          (ZMod.stdAddChar (((a.val : ℤ) * ∑ i : Fin n,
              u i * quadNormForm D (x i).1.val (x i).2.val : ℤ) : ZMod c) : ℂ) *
            (ZMod.stdAddChar (-a * (m : ZMod c)) : ℂ) =
          (ZMod.stdAddChar (a * (Qx - (m : ZMod c))) : ℂ) from fun a ↦ by
        rw [← AddChar.map_add_eq_mul]; congr 1
        simp only [Qx, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]; ring]
      rw [AddChar.sum_mulShift (Qx - (m : ZMod c)) (ZMod.isPrimitive_stdAddChar c), ZMod.card]
      by_cases h : Qx = (m : ZMod c)
      · rw [ite_eq_left (sub_eq_zero.mpr h), ite_eq_left h]
      · rw [ite_eq_right (sub_ne_zero.mpr h), ite_eq_right h, Nat.cast_zero]
    simp_rw [hinner]
    rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, mul_comm, diagRepCount_def,
      Fintype.card_subtype]
  rw [hsum_eq, inv_mul_cancel_left₀ hc0]

/-- Local Euler factor series
$L_{D, u}^{(p)}(m; s) = (1 - p^{2n - 1 - s}) \sum_{\nu = 0}^\infty N_{D, u}(m; p^\nu)\,p^{-\nu s}$.
-/
noncomputable def localEulerSeries {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (m : ℤ) (p : ℕ) [Fact p.Prime]
    (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ ((2 * n - 1 : ℂ) - s)) *
    ∑' ν : ℕ, (diagRepCount D u m (p ^ ν) : ℂ) * (p : ℂ) ^ (-(ν : ℂ) * s)

/-- Defining series formula for `UnitaryShimura.localEulerSeries`. -/
theorem localEulerSeries_def {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (m : ℤ) (p : ℕ) [Fact p.Prime]
    (s : ℂ) :
    localEulerSeries D u m p s = (1 - (p : ℂ) ^ ((2 * n - 1 : ℂ) - s)) *
      ∑' ν : ℕ, (diagRepCount D u m (p ^ ν) : ℂ) * (p : ℂ) ^ (-(ν : ℂ) * s) := by rfl

/-- Closed-form polynomial/meromorphic local Euler factor for even rank `n`, valid for all `s : ℂ`.
-/
noncomputable def localEulerFactorEven {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (m : ℤ) (p : ℕ)
    [Fact p.Prime] (s : ℂ) : ℂ :=
  let β := padicValInt p m
  if ¬ p ∣ D then
    (1 - (p : ℂ) ^ ((n : ℂ) - s - 1)) * ∑ γ ∈ range (β + 1), (p : ℂ) ^ (((n : ℂ) - s) * (γ : ℂ))
  else
    1 - (legendreSym p (-1) : ℂ) ^ (n / 2) * (diagLocalInv p u : ℂ) *
        (p : ℂ) ^ ((n / 2 : ℕ) : ℂ) * (p : ℂ) ^ ((n : ℂ) - 1 - s) +
      (legendreSym p (-1) : ℂ) ^ (n / 2) * (diagLocalInv p u : ℂ) *
        (p : ℂ) ^ ((n / 2 : ℕ) : ℂ) * (1 - (p : ℂ) ^ ((n : ℂ) - 1 - s)) *
        ∑ γ ∈ Icc 1 β, (p : ℂ) ^ (((n : ℂ) - s) * (γ : ℂ))

/-- Defining formula for `UnitaryShimura.localEulerFactorEven`. -/
theorem localEulerFactorEven_def {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (m : ℤ) (p : ℕ) [Fact p.Prime]
    (s : ℂ) :
    localEulerFactorEven D u m p s =
      let β := padicValInt p m
      if ¬ p ∣ D then
        (1 - (p : ℂ) ^ ((n : ℂ) - s - 1)) *
          ∑ γ ∈ range (β + 1), (p : ℂ) ^ (((n : ℂ) - s) * (γ : ℂ))
      else
        1 - (legendreSym p (-1) : ℂ) ^ (n / 2) * (diagLocalInv p u : ℂ) *
            (p : ℂ) ^ ((n / 2 : ℕ) : ℂ) * (p : ℂ) ^ ((n : ℂ) - 1 - s) +
          (legendreSym p (-1) : ℂ) ^ (n / 2) * (diagLocalInv p u : ℂ) *
            (p : ℂ) ^ ((n / 2 : ℕ) : ℂ) * (1 - (p : ℂ) ^ ((n : ℂ) - 1 - s)) *
            ∑ γ ∈ Icc 1 β, (p : ℂ) ^ (((n : ℂ) - s) * (γ : ℂ)) := by rfl

/-- Unramified evaluation of `UnitaryShimura.localEulerFactorEven` when `p ∤ D`. -/
@[simp, grind =]
theorem localEulerFactorEven_of_not_dvd {n : ℕ} {D p : ℕ} [Fact p.Prime] (hpD : ¬ p ∣ D)
    (u : Fin n → ℤ) (m : ℤ) (s : ℂ) :
    localEulerFactorEven D u m p s =
      (1 - (p : ℂ) ^ ((n : ℂ) - s - 1)) *
        ∑ γ ∈ range (padicValInt p m + 1), (p : ℂ) ^ (((n : ℂ) - s) * (γ : ℂ)) := by
  simp [localEulerFactorEven_def, hpD]

/-- Ramified evaluation of `UnitaryShimura.localEulerFactorEven` when `p ∣ D`. -/
@[simp, grind =]
theorem localEulerFactorEven_of_dvd {n : ℕ} {D p : ℕ} [Fact p.Prime] (hpD : p ∣ D)
    (u : Fin n → ℤ) (m : ℤ) (s : ℂ) :
    localEulerFactorEven D u m p s =
      1 - (legendreSym p (-1) : ℂ) ^ (n / 2) * (diagLocalInv p u : ℂ) *
          (p : ℂ) ^ ((n / 2 : ℕ) : ℂ) * (p : ℂ) ^ ((n : ℂ) - 1 - s) +
        (legendreSym p (-1) : ℂ) ^ (n / 2) * (diagLocalInv p u : ℂ) *
          (p : ℂ) ^ ((n / 2 : ℕ) : ℂ) * (1 - (p : ℂ) ^ ((n : ℂ) - 1 - s)) *
          ∑ γ ∈ Icc 1 (padicValInt p m), (p : ℂ) ^ (((n : ℂ) - s) * (γ : ℂ)) := by
  simp [localEulerFactorEven_def, hpD]

/-- Simplification of `UnitaryShimura.localEulerFactorEven` when `p ∤ m.natAbs`
(so `padicValInt p m = 0`), covering both `p ∤ D` and `p ∣ D`. -/
theorem localEulerFactorEven_eq_of_not_dvd_m {n : ℕ} (D : ℕ) (u : Fin n → ℤ) {m : ℤ} {p : ℕ}
    [Fact p.Prime] (hpm : ¬ p ∣ m.natAbs) (s : ℂ) :
    localEulerFactorEven D u m p s =
      if ¬ p ∣ D then
        1 - (p : ℂ) ^ ((n : ℂ) - s - 1)
      else
        1 - (legendreSym p (-1) : ℂ) ^ (n / 2) * (diagLocalInv p u : ℂ) *
          (p : ℂ) ^ ((n / 2 : ℕ) : ℂ) * (p : ℂ) ^ ((n : ℂ) - 1 - s) := by
  have hβ : padicValInt p m = 0 := multiplicity_eq_zero_of_not_dvd hpm
  rw [localEulerFactorEven_def]
  simp only [hβ, zero_add, range_one, sum_singleton, Nat.cast_zero, mul_zero, Complex.cpow_zero,
    mul_one, show Icc 1 0 = ∅ from rfl, sum_empty, add_zero]

/-- Closed-form polynomial/meromorphic local Euler factor for odd rank `n`, valid for all `s : ℂ`.
-/
noncomputable def localEulerFactorOdd {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (m : ℤ) (p : ℕ)
    [Fact p.Prime] (s : ℂ) : ℂ :=
  let β := padicValInt p m; let m' := m / (p : ℤ) ^ β
  if ¬ p ∣ D then
    (1 - (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) * (p : ℂ) ^ ((n : ℂ) - s - 1)) *
      ∑ γ ∈ range (β + 1),
        (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ γ * (p : ℂ) ^ (((n : ℂ) - s) * (γ : ℂ))
  else
    1 + (diagLocalInv p u : ℂ) * (legendreSym p (-1) : ℂ) ^ (n / 2) *
      (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ β * (legendreSym p m' : ℂ) *
      (p : ℂ) ^ ((((β : ℂ) + 3 / 2) * (n : ℂ) - 1 / 2) - ((β : ℂ) + 1) * s)

/-- Defining formula for `UnitaryShimura.localEulerFactorOdd`. -/
theorem localEulerFactorOdd_def {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (m : ℤ) (p : ℕ) [Fact p.Prime]
    (s : ℂ) :
    localEulerFactorOdd D u m p s =
      let β := padicValInt p m; let m' := m / (p : ℤ) ^ β
      if ¬ p ∣ D then
        (1 - (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) * (p : ℂ) ^ ((n : ℂ) - s - 1)) *
          ∑ γ ∈ range (β + 1),
            (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ γ * (p : ℂ) ^ (((n : ℂ) - s) * (γ : ℂ))
      else
        1 + (diagLocalInv p u : ℂ) * (legendreSym p (-1) : ℂ) ^ (n / 2) *
          (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ β * (legendreSym p m' : ℂ) *
          (p : ℂ) ^ ((((β : ℂ) + 3 / 2) * (n : ℂ) - 1 / 2) - ((β : ℂ) + 1) * s) := by rfl

/-- Unramified evaluation of `UnitaryShimura.localEulerFactorOdd` when `p ∤ D`. -/
@[simp, grind =]
theorem localEulerFactorOdd_of_not_dvd {n : ℕ} {D p : ℕ} [Fact p.Prime] (hpD : ¬ p ∣ D)
    (u : Fin n → ℤ) (m : ℤ) (s : ℂ) :
    localEulerFactorOdd D u m p s =
      (1 - (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) * (p : ℂ) ^ ((n : ℂ) - s - 1)) *
        ∑ γ ∈ range (padicValInt p m + 1),
          (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ γ *
            (p : ℂ) ^ (((n : ℂ) - s) * (γ : ℂ)) := by
  simp [localEulerFactorOdd_def, hpD]

/-- Ramified evaluation of `UnitaryShimura.localEulerFactorOdd` when `p ∣ D`. -/
@[simp, grind =]
theorem localEulerFactorOdd_of_dvd {n : ℕ} {D p : ℕ} [Fact p.Prime] (hpD : p ∣ D)
    (u : Fin n → ℤ) (m : ℤ) (s : ℂ) :
    localEulerFactorOdd D u m p s =
      1 + (diagLocalInv p u : ℂ) * (legendreSym p (-1) : ℂ) ^ (n / 2) *
        (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ padicValInt p m *
        (legendreSym p (m / (p : ℤ) ^ padicValInt p m) : ℂ) *
        (p : ℂ) ^ ((((padicValInt p m : ℂ) + 3 / 2) * (n : ℂ) - 1 / 2) -
          ((padicValInt p m : ℂ) + 1) * s) := by
  simp [localEulerFactorOdd_def, hpD]

/-- Simplification of `UnitaryShimura.localEulerFactorOdd` when `p ∤ m.natAbs`
(so `padicValInt p m = 0`), covering both `p ∤ D` and `p ∣ D`. -/
theorem localEulerFactorOdd_eq_of_not_dvd_m {n : ℕ} (D : ℕ) (u : Fin n → ℤ) {m : ℤ} {p : ℕ}
    [Fact p.Prime] (hpm : ¬ p ∣ m.natAbs) (s : ℂ) :
    localEulerFactorOdd D u m p s =
      if ¬ p ∣ D then
        1 - (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) * (p : ℂ) ^ ((n : ℂ) - s - 1)
      else
        1 + (diagLocalInv p u : ℂ) * (legendreSym p (-1) : ℂ) ^ (n / 2) *
          (legendreSym p m : ℂ) * (p : ℂ) ^ (3 / 2 * (n : ℂ) - 1 / 2 - s) := by
  have hβ : padicValInt p m = 0 := multiplicity_eq_zero_of_not_dvd hpm
  rw [localEulerFactorOdd_def]
  simp only [hβ, zero_add, range_one, sum_singleton, pow_zero, Nat.cast_zero, mul_zero,
    Complex.cpow_zero, mul_one, Int.ediv_one, one_mul]

end LocalEulerDefs

/-! ### Valuation stratification, Ramanujan sums, twisted Gauss sums, and Cauchy convolution -/

section LocalEulerEval

private lemma zmod_ne_zero_of_isCoprime {p : ℕ} [Fact p.Prime] {a : ℤ}
    (ha : IsCoprime a (p : ℤ)) : (a : ZMod p) ≠ 0 := fun h0 ↦ by
  have hunit : IsUnit (p : ℤ) :=
    ha.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0) (dvd_refl _)
  exact (Fact.out : p.Prime).ne_one (by rcases Int.isUnit_iff.mp hunit with h | h <;> omega)

private lemma sum_zmod_prime_pow_eq_sum_units {p : ℕ} [Fact p.Prime] (ν : ℕ)
    (f : ZMod (p ^ ν) → ℂ) :
    ∑ a : ZMod (p ^ ν), f a = ∑ α ∈ range (ν + 1), ∑ a' : (ZMod (p ^ (ν - α)))ˣ,
      f ((p ^ α * (a' : ZMod (p ^ (ν - α))).val : ℕ) : ZMod (p ^ ν)) := by
  have hp : p.Prime := Fact.out
  let valOf : ZMod (p ^ ν) → ℕ := fun a ↦ if a = 0 then ν else multiplicity p a.val
  have hval_lt (a : ZMod (p ^ ν)) (ha : a ≠ 0) : multiplicity p a.val < ν := by
    by_contra hge
    exact ha ((ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt
      ((Nat.pow_dvd_pow p (not_lt.mp hge)).trans (pow_multiplicity_dvd p a.val)) a.val_lt))
  rw [← sum_fiberwise_of_maps_to (g := valOf) (fun a _ ↦ by
    dsimp only [valOf]; split_ifs with ha
    · exact mem_range.mpr (Nat.lt_succ_self ν)
    · exact mem_range.mpr (Nat.lt_succ_of_lt (hval_lt a ha)))]
  refine sum_congr rfl fun α hα ↦ ?_
  have hα_le : α ≤ ν := Nat.lt_succ_iff.mp (mem_range.mp hα)
  have hlt (u : (ZMod (p ^ (ν - α)))ˣ) : p ^ α * (u : ZMod (p ^ (ν - α))).val < p ^ ν := by
    have h := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (u : ZMod (p ^ (ν - α)))) (pow_pos hp.pos α)
    rwa [← pow_add, Nat.add_sub_cancel' hα_le] at h
  symm
  refine sum_bij (fun (a' : (ZMod (p ^ (ν - α)))ˣ) _ ↦
      ((p ^ α * (a' : ZMod (p ^ (ν - α))).val : ℕ) : ZMod (p ^ ν))) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro a' _; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases eq_or_lt_of_le hα_le with rfl | hα_lt
    · dsimp only [valOf]; rw [ite_eq_left (by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul])]
    · have ha'_cop : Nat.Coprime (a' : ZMod (p ^ (ν - α))).val (p ^ (ν - α)) := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact a'.isUnit
      have hpa' : ¬ p ∣ (a' : ZMod (p ^ (ν - α))).val := fun h ↦
        hp.not_isUnit (Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one (ha'_cop.gcd_eq_one ▸
          Nat.dvd_gcd h (dvd_pow_self p (by omega)))))
      have ha'_pos : 0 < (a' : ZMod (p ^ (ν - α))).val :=
        Nat.pos_of_ne_zero fun h0 ↦ hpa' (h0 ▸ dvd_zero p)
      have hval_eq : (((p ^ α * (a' : ZMod (p ^ (ν - α))).val : ℕ) : ZMod (p ^ ν))).val =
          p ^ α * (a' : ZMod (p ^ (ν - α))).val := ZMod.val_natCast_of_lt (hlt a')
      have hne0 : ((p ^ α * (a' : ZMod (p ^ (ν - α))).val : ℕ) : ZMod (p ^ ν)) ≠ 0 := by
        intro h0; have hv0 := congrArg ZMod.val h0; rw [hval_eq, ZMod.val_zero] at hv0
        exact (Nat.mul_pos (pow_pos hp.pos α) ha'_pos).ne' hv0
      dsimp only [valOf]
      rw [ite_eq_right hne0, hval_eq, Nat.multiplicity_mul (pow_ne_zero α hp.ne_zero) ha'_pos.ne',
        Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hpa', add_zero]
  · intro a₁ _ a₂ _ heq
    rcases eq_or_lt_of_le hα_le with rfl | hα_lt
    · have : Subsingleton (ZMod (p ^ (α - α))) := by rw [Nat.sub_self, pow_zero]; infer_instance
      exact Units.ext (Subsingleton.elim (a₁ : ZMod (p ^ (α - α))) (a₂ : ZMod (p ^ (α - α))))
    · have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (hlt a₁), ZMod.val_natCast_of_lt (hlt a₂)] at hval
      exact Units.ext ((ZMod.val_injective _).eq_iff.mp
        (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos α) hval))
  · intro a ha; have hα_eq : valOf a = α := (mem_filter.mp ha).2
    rcases eq_or_lt_of_le hα_le with rfl | hα_lt
    · have ha0 : a = 0 := by
        by_contra hne; dsimp only [valOf] at hα_eq; rw [ite_eq_right hne] at hα_eq
        exact (hval_lt a hne).ne hα_eq
      exact ⟨1, mem_univ _, by rw [ha0, Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
    · have ha_ne : a ≠ 0 := fun h0 ↦ by simp [valOf, h0] at hα_eq; omega
      dsimp only [valOf] at hα_eq; rw [ite_eq_right ha_ne] at hα_eq
      set q := a.val / p ^ α
      have hq_mul : p ^ α * q = a.val := Nat.mul_div_cancel' (hα_eq ▸ pow_multiplicity_dvd p a.val)
      have ha_pos : a.val ≠ 0 := fun h0 ↦ ha_ne ((ZMod.val_eq_zero a).mp h0)
      have hp_ndvd_q : ¬ p ∣ q := fun ⟨r, hr⟩ ↦ by
        have hle := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one ha_pos).mp
          (show p ^ (α + 1) ∣ a.val from ⟨r, by rw [← hq_mul, hr, pow_succ]; ring⟩); omega
      have hq_lt : q < p ^ (ν - α) := by
        have hlt' := a.val_lt
        rw [← hq_mul, show p ^ ν = p ^ α * p ^ (ν - α) by rw [← pow_add, Nat.add_sub_cancel' hα_le]]
          at hlt'
        exact Nat.lt_of_mul_lt_mul_left hlt'
      refine ⟨ZMod.unitOfCoprime q ((hp.coprime_iff_not_dvd.mpr hp_ndvd_q).symm.pow_right _),
        mem_univ _, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hq_lt, hq_mul, ZMod.natCast_zmod_val]

private lemma isUnit_zmod_prime_pow_iff {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (x : ZMod (p ^ k)) : IsUnit x ↔ ¬ p ∣ x.val := by
  have hp : p.Prime := Fact.out; conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_iff_coprime]
  exact ⟨fun hcop hdvd ↦ hp.not_isUnit (Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one
    (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_pow_self p (by omega))))),
    fun hndvd ↦ (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k⟩

private lemma stdAddChar_neg_prime_pow_shift {p ν α : ℕ} [Fact p.Prime] (hα : α ≤ ν)
    (a' : (ZMod (p ^ (ν - α)))ˣ) (m : ℤ) :
    (ZMod.stdAddChar (-((p ^ α * (a' : ZMod (p ^ (ν - α))).val : ℕ) : ZMod (p ^ ν)) *
        (m : ZMod (p ^ ν))) : ℂ) =
      (ZMod.stdAddChar (-(a' : ZMod (p ^ (ν - α))) * (m : ZMod (p ^ (ν - α)))) : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [show -((p ^ α * (a' : ZMod (p ^ (ν - α))).val : ℕ) : ZMod (p ^ ν)) * (m : ZMod (p ^ ν)) =
        (((-((p ^ α : ℕ) : ℤ) * ((a' : ZMod (p ^ (ν - α))).val : ℤ) * m : ℤ) : ZMod (p ^ ν))) by
        push_cast; ring,
    show -(a' : ZMod (p ^ (ν - α))) * (m : ZMod (p ^ (ν - α))) =
        (((-((a' : ZMod (p ^ (ν - α))).val : ℤ) * m : ℤ) : ZMod (p ^ (ν - α)))) by simp,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; congr 1
  rw [show ((p ^ ν : ℕ) : ℂ) = (p : ℂ) ^ α * (p : ℂ) ^ (ν - α) by
    rw [show p ^ ν = p ^ α * p ^ (ν - α) by rw [← pow_add, Nat.add_sub_cancel' hα]]; push_cast; rfl]
  push_cast; field_simp

private lemma unit_val_isCoprime_prime {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (a' : (ZMod (p ^ k))ˣ) : IsCoprime (((a' : ZMod (p ^ k)).val : ℕ) : ℤ) (p : ℤ) := by
  have hcop : (a' : ZMod (p ^ k)).val.Coprime (p ^ k) := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact a'.isUnit
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
  exact (hcop.coprime_dvd_right (dvd_pow_self p (by omega))).gcd_eq_one

private lemma sum_units_eq_filter_not_dvd {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (g : ZMod (p ^ k) → ℂ) :
    ∑ u : (ZMod (p ^ k))ˣ, g (u : ZMod (p ^ k)) =
      ∑ x ∈ univ.filter (fun x : ZMod (p ^ k) ↦ ¬ p ∣ x.val), g x :=
  sum_bij (fun u _ ↦ (u : ZMod (p ^ k)))
    (fun u _ ↦ mem_filter.mpr ⟨mem_univ _, (isUnit_zmod_prime_pow_iff hk _).mp u.isUnit⟩)
    (fun _ _ _ _ h ↦ Units.ext h)
    (fun x hx ↦ by
      obtain ⟨u, rfl⟩ := (isUnit_zmod_prime_pow_iff hk x).mpr (mem_filter.mp hx).2
      exact ⟨u, mem_univ _, rfl⟩) fun _ _ ↦ rfl

private lemma sum_zmod_stdAddChar_neg_mul {p : ℕ} [Fact p.Prime] {m : ℤ} (hm : m ≠ 0) (j : ℕ) :
    ∑ x : ZMod (p ^ j), (ZMod.stdAddChar (-x * (m : ZMod (p ^ j))) : ℂ) =
      if j ≤ padicValInt p m then (p : ℂ) ^ j else 0 := by
  rw [show ∑ x : ZMod (p ^ j), (ZMod.stdAddChar (-x * (m : ZMod (p ^ j))) : ℂ) =
      ∑ x : ZMod (p ^ j), (ZMod.stdAddChar (x * (-(m : ZMod (p ^ j)))) : ℂ) from
      sum_congr rfl fun x _ ↦ by congr 1; ring,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar (p ^ j)), ZMod.card]
  have hiff : -(m : ZMod (p ^ j)) = 0 ↔ j ≤ padicValInt p m := by
    rw [neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, padicValInt_dvd_iff,
      or_iff_right hm]
  by_cases h : j ≤ padicValInt p m
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, Nat.cast_pow]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, Nat.cast_zero]

private noncomputable def primePowRamanujan (p β k : ℕ) : ℂ :=
  if k = 0 then 1 else if k ≤ β then ((p : ℂ) ^ k - (p : ℂ) ^ (k - 1))
  else if k = β + 1 then -((p : ℂ) ^ (k - 1)) else 0

private lemma sum_units_stdAddChar_neg_mul {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    {m : ℤ} (hm : m ≠ 0) :
    ∑ u : (ZMod (p ^ k))ˣ, (ZMod.stdAddChar (-(u : ZMod (p ^ k)) * (m : ZMod (p ^ k))) : ℂ) =
      primePowRamanujan p (padicValInt p m) k := by
  have hp : p.Prime := Fact.out
  have hsplit : ∑ u : (ZMod (p ^ k))ˣ,
        (ZMod.stdAddChar (-(u : ZMod (p ^ k)) * (m : ZMod (p ^ k))) : ℂ) =
      (∑ x : ZMod (p ^ k), (ZMod.stdAddChar (-x * (m : ZMod (p ^ k))) : ℂ)) -
      ∑ x : ZMod (p ^ k),
        if p ∣ x.val then (ZMod.stdAddChar (-x * (m : ZMod (p ^ k))) : ℂ) else 0 := by
    rw [sum_units_eq_filter_not_dvd hk (fun x ↦ (ZMod.stdAddChar (-x * (m : ZMod (p ^ k))) : ℂ)),
      sum_filter, eq_sub_iff_add_eq, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by by_cases h : p ∣ x.val <;> simp [h]
  have hmult : ∑ x : ZMod (p ^ k),
        (if p ∣ x.val then (ZMod.stdAddChar (-x * (m : ZMod (p ^ k))) : ℂ) else 0) =
      if k - 1 ≤ padicValInt p m then (p : ℂ) ^ (k - 1) else 0 := by
    have hpk : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have hdvd : p ^ (k - 1) ∣ p ^ k := ⟨p, by rw [hpk, mul_comm]⟩
    have hdiv : p ^ k / p ^ (k - 1) = p := by
      rw [hpk, Nat.mul_div_cancel p (pow_pos hp.pos (k - 1))]
    have hrew (x : ZMod (p ^ k)) :
        (if p ∣ x.val then (ZMod.stdAddChar (-x * (m : ZMod (p ^ k))) : ℂ) else 0) =
          if p ^ k / p ^ (k - 1) ∣ x.val then
            (ZMod.stdAddChar (-((x.val / (p ^ k / p ^ (k - 1)) : ℕ) : ZMod (p ^ (k - 1))) *
              (m : ZMod (p ^ (k - 1)))) : ℂ) else 0 := by
      rw [hdiv]; split_ifs with hpx
      · obtain ⟨w, hw⟩ := hpx; rw [hw, Nat.mul_div_cancel_left w hp.pos]
        rw [show -x * (m : ZMod (p ^ k)) = (((-(x.val : ℤ) * m : ℤ) : ZMod (p ^ k))) by simp,
          show -((w : ℕ) : ZMod (p ^ (k - 1))) * (m : ZMod (p ^ (k - 1))) =
            (((-(w : ℤ) * m : ℤ) : ZMod (p ^ (k - 1)))) by simp,
          ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; congr 1
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hpk10 : ((p ^ (k - 1) : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (pow_ne_zero (k - 1) hp.ne_zero)
        have hpkC : ((p ^ k : ℕ) : ℂ) = (p : ℂ) * ((p ^ (k - 1) : ℕ) : ℂ) := by exact_mod_cast hpk
        rw [hw, hpkC]; push_cast; field_simp
      · rfl
    simp_rw [hrew]
    rw [ZMod.sum_ite_dvd_val hdvd (fun w ↦
      (ZMod.stdAddChar (-(w : ZMod (p ^ (k - 1))) * (m : ZMod (p ^ (k - 1)))) : ℂ))]
    simpa only [ZMod.natCast_zmod_val] using sum_zmod_stdAddChar_neg_mul hm (k - 1)
  rw [hsplit, sum_zmod_stdAddChar_neg_mul hm k, hmult, primePowRamanujan,
    ite_eq_right (by omega : k ≠ 0)]
  split_ifs <;> first | rfl | omega | ring

private lemma sum_units_legendreSym_mul_stdAddChar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {k : ℕ}
    (hk : 1 ≤ k) {m : ℤ} (hm : m ≠ 0) :
    ∑ u : (ZMod (p ^ k))ˣ, (legendreSym p (u : ZMod (p ^ k)).val : ℂ) *
          (ZMod.stdAddChar (-(u : ZMod (p ^ k)) * (m : ZMod (p ^ k))) : ℂ) =
      if k = padicValInt p m + 1 then (p : ℂ) ^ (k - 1) * oddGaussEpsilon p * (Real.sqrt p : ℂ) *
        (legendreSym p (-(m / (p : ℤ) ^ padicValInt p m)) : ℂ) else 0 := by
  have hp_prime : p.Prime := Fact.out
  have hpk : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hpk10 : ((p ^ (k - 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero (k - 1) hp_prime.ne_zero)
  have hpkC : ((p ^ k : ℕ) : ℂ) = (p : ℂ) * ((p ^ (k - 1) : ℕ) : ℂ) := by exact_mod_cast hpk
  have hfull : ∑ u : (ZMod (p ^ k))ˣ, (legendreSym p (u : ZMod (p ^ k)).val : ℂ) *
        (ZMod.stdAddChar (-(u : ZMod (p ^ k)) * (m : ZMod (p ^ k))) : ℂ) =
      ∑ x ∈ range (p ^ k), (legendreSym p x : ℂ) *
        (ZMod.stdAddChar (-(x : ZMod (p ^ k)) * (m : ZMod (p ^ k))) : ℂ) := by
    rw [sum_units_eq_filter_not_dvd hk (fun x ↦
      (legendreSym p x.val : ℂ) * (ZMod.stdAddChar (-x * (m : ZMod (p ^ k))) : ℂ))]
    have hsplit := sum_filter_add_sum_filter_not univ (fun x : ZMod (p ^ k) ↦ ¬ p ∣ x.val)
      (f := fun x ↦ (legendreSym p x.val : ℂ) * (ZMod.stdAddChar (-x * (m : ZMod (p ^ k))) : ℂ))
    have hzero : ∑ x ∈ univ.filter (fun x : ZMod (p ^ k) ↦ ¬ ¬ p ∣ x.val),
        (legendreSym p x.val : ℂ) * (ZMod.stdAddChar (-x * (m : ZMod (p ^ k))) : ℂ) = 0 :=
      sum_eq_zero fun x hx ↦ by
        rw [(legendreSym.eq_zero_iff p (x.val : ℤ)).mpr (by
          rw [Int.cast_natCast]
          exact (ZMod.natCast_eq_zero_iff x.val p).mpr (not_not.mp (mem_filter.mp hx).2)),
          Int.cast_zero, zero_mul]
    rw [hzero, add_zero] at hsplit; rw [hsplit]
    have hsr := ZMod.sum_val_eq_sum_range (n := p ^ k) (fun x : ℕ ↦
      (legendreSym p x : ℂ) * (ZMod.stdAddChar (-(x : ZMod (p ^ k)) * (m : ZMod (p ^ k))) : ℂ))
    simpa only [ZMod.natCast_zmod_val] using hsr
  rw [hfull, show range (p ^ k) = range (p * p ^ (k - 1)) by rw [hpk],
    Finset.sum_range_mul_eq_sum_sum _ p (p ^ (k - 1)), sum_comm]
  have hinner (r : ℕ) : ∑ j ∈ range (p ^ (k - 1)), (legendreSym p ((p * j + r : ℕ) : ℤ) : ℂ) *
        (ZMod.stdAddChar (-((p * j + r : ℕ) : ZMod (p ^ k)) * (m : ZMod (p ^ k))) : ℂ) =
      if k - 1 ≤ padicValInt p m then (p : ℂ) ^ (k - 1) * (legendreSym p r : ℂ) *
        (ZMod.stdAddChar (-(r : ZMod (p ^ k)) * (m : ZMod (p ^ k))) : ℂ) else 0 := by
    have hterm (j : ℕ) : (legendreSym p ((p * j + r : ℕ) : ℤ) : ℂ) *
          (ZMod.stdAddChar (-((p * j + r : ℕ) : ZMod (p ^ k)) * (m : ZMod (p ^ k))) : ℂ) =
        ((legendreSym p r : ℂ) * (ZMod.stdAddChar (-(r : ZMod (p ^ k)) * (m : ZMod (p ^ k))) : ℂ)) *
          (ZMod.stdAddChar (-(j : ZMod (p ^ (k - 1))) * (m : ZMod (p ^ (k - 1)))) : ℂ) := by
      rw [show legendreSym p ((p * j + r : ℕ) : ℤ) = legendreSym p (r : ℤ) by
          rw [legendreSym.mod, Nat.cast_add, Nat.cast_mul, Int.mul_add_emod_self_left,
            ← legendreSym.mod], mul_assoc]; congr 1
      have hstd : (ZMod.stdAddChar (-((p * j : ℕ) : ZMod (p ^ k)) * (m : ZMod (p ^ k))) : ℂ) =
          (ZMod.stdAddChar (-(j : ZMod (p ^ (k - 1))) * (m : ZMod (p ^ (k - 1)))) : ℂ) := by
        rw [show -((p * j : ℕ) : ZMod (p ^ k)) * (m : ZMod (p ^ k)) =
              (((-(p * (j : ℤ) * m) : ℤ) : ZMod (p ^ k))) by push_cast; ring,
          show -(j : ZMod (p ^ (k - 1))) * (m : ZMod (p ^ (k - 1))) =
              (((-(j : ℤ) * m : ℤ) : ZMod (p ^ (k - 1)))) by push_cast; ring,
          ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; congr 1; rw [hpkC]; push_cast; field_simp
      rw [← hstd, ← AddChar.map_add_eq_mul]; congr 1; push_cast; ring
    simp_rw [hterm, ← mul_sum]
    rw [← ZMod.sum_val_eq_sum_range (fun j : ℕ ↦
      (ZMod.stdAddChar (-(j : ZMod (p ^ (k - 1))) * (m : ZMod (p ^ (k - 1)))) : ℂ))]
    simp_rw [ZMod.natCast_zmod_val, sum_zmod_stdAddChar_neg_mul hm (k - 1)]; split_ifs <;> ring
  simp_rw [hinner]
  by_cases hle : k - 1 ≤ padicValInt p m
  · simp_rw [ite_eq_left hle, mul_assoc, ← mul_sum]
    set β := padicValInt p m; set m' := m / (p : ℤ) ^ β
    have hm_fac : m = (p : ℤ) ^ β * m' :=
      (Int.mul_ediv_cancel' ((padicValInt_dvd_iff β m).mpr (Or.inr le_rfl))).symm
    obtain ⟨t, ht_eq, ht_cases⟩ : ∃ t : ℤ, m = (p : ℤ) ^ (k - 1) * t ∧
        (t = m' ∧ k = β + 1 ∨ (p : ℤ) ∣ t ∧ k ≠ β + 1) := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact ⟨m', by rw [heq]; exact hm_fac, Or.inl ⟨rfl, by omega⟩⟩
      · exact ⟨(p : ℤ) ^ (β - (k - 1)) * m',
          by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]; exact hm_fac,
          Or.inr ⟨dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _, by omega⟩⟩
    have hred (r : ℕ) : (ZMod.stdAddChar (-(r : ZMod (p ^ k)) * (m : ZMod (p ^ k))) : ℂ) =
        (ZMod.stdAddChar (((-t : ℤ) : ZMod p) * (r : ZMod p)) : ℂ) := by
      rw [show -(r : ZMod (p ^ k)) * (m : ZMod (p ^ k)) =
            (((-(r : ℤ) * m : ℤ) : ZMod (p ^ k))) by push_cast; ring,
        show ((-t : ℤ) : ZMod p) * (r : ZMod p) = (((-t * (r : ℤ) : ℤ) : ZMod p)) by simp,
        ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ht_eq, hpkC]; congr 1; push_cast; field_simp
    simp_rw [hred]
    rw [← ZMod.sum_val_eq_sum_range (fun r : ℕ ↦
      (legendreSym p r : ℂ) * (ZMod.stdAddChar (((-t : ℤ) : ZMod p) * (r : ZMod p)) : ℂ))]
    simp_rw [ZMod.natCast_zmod_val]
    rcases ht_cases with ⟨rfl, hk_eq⟩ | ⟨hpt, hk_ne⟩
    · rw [ite_eq_left hk_eq]
      have hm'_ne : ((-m' : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_neg, neg_ne_zero]; intro h0
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m' p).mp h0
        rcases (padicValInt_dvd_iff (β + 1) m).mp ⟨q, by rw [hm_fac, hq, pow_succ]; ring⟩ with
          h0' | hle'
        · exact hm h0'
        · omega
      have hsq := TauCeti.sum_comp_mul_sq (by rwa [ZMod.ringChar_zmod_n]) one_ne_zero
        (fun y : ZMod p ↦ (ZMod.stdAddChar (((-m' : ℤ) : ZMod p) * y) : ℂ))
      simp_rw [one_mul, zsmul_eq_mul, Int.cast_add, Int.cast_one, add_mul, one_mul] at hsq
      have hzero_sum : ∑ y : ZMod p, (ZMod.stdAddChar (((-m' : ℤ) : ZMod p) * y) : ℂ) = 0 := by
        simp_rw [mul_comm ((-m' : ℤ) : ZMod p)]
        rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ite_eq_right hm'_ne,
          Nat.cast_zero]
      have hgauss : ∑ y : ZMod p,
            (legendreSym p y.val : ℂ) * (ZMod.stdAddChar (((-m' : ℤ) : ZMod p) * y) : ℂ) =
          ∑ x : ZMod p, (ZMod.stdAddChar (((-m' : ℤ) : ZMod p) * x ^ 2) : ℂ) := by
        rw [hsq, sum_add_distrib, hzero_sum, zero_add]
        refine sum_congr rfl fun y _ ↦ congrArg (· * _) (congrArg Int.cast ?_)
        rw [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hgauss, sum_stdAddChar_mul_sq_prime hp hm'_ne]; ring
    · rw [ite_eq_right hk_ne]
      have ht0 : ((-t : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_neg, neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hpt
      simp_rw [ht0, zero_mul, AddChar.map_zero_eq_one, mul_one,
        show ∀ y : ZMod p, legendreSym p y.val = quadraticChar (ZMod p) y from fun y ↦ by
          change quadraticChar (ZMod p) ((y.val : ℤ) : ZMod p) = quadraticChar (ZMod p) y
          rw [Int.cast_natCast, ZMod.natCast_zmod_val], ← Int.cast_sum]
      rw [quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n]), Int.cast_zero, mul_zero]
  · simp_rw [ite_eq_right hle, sum_const_zero, ite_eq_right (by omega : k ≠ padicValInt p m + 1)]

private lemma cpow_prime_mul_nat {p : ℕ} (z : ℂ) (k : ℕ) :
    (p : ℂ) ^ ((k : ℂ) * z) = ((p : ℂ) ^ z) ^ k := Complex.cpow_nat_mul (p : ℂ) k z

private lemma cpow_prime_add {p : ℕ} [Fact p.Prime] (a b : ℂ) :
    (p : ℂ) ^ (a + b) = (p : ℂ) ^ a * (p : ℂ) ^ b :=
  Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

private lemma cpow_prime_nat {p : ℕ} (k : ℕ) :
    (p : ℂ) ^ (k : ℂ) = (p : ℂ) ^ k := Complex.cpow_natCast (p : ℂ) k

private lemma cpow_q_norm_lt_one {n p : ℕ} [Fact p.Prime] {s : ℂ} (hs : (2 * (n : ℝ) - 1) < s.re) :
    ‖(p : ℂ) ^ ((2 * (n : ℂ) - 1) - s)‖ < 1 := by
  have hp_gt1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  refine Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 ?_
  simp only [sub_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, one_re, mul_zero, sub_zero]
  linarith

private lemma hasSum_cauchy_ramanujan (p β : ℕ) {q w : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun ν : ℕ ↦ ∑ α ∈ range (ν + 1), q ^ α * (primePowRamanujan p β (ν - α) * w ^ (ν - α)))
      (((1 - w) * ∑ γ ∈ range (β + 1), ((p : ℂ) * w) ^ γ) * (1 - q)⁻¹) := by
  let f : ℕ → ℂ := fun k ↦ primePowRamanujan p β k * w ^ k
  have hf_zero : ∀ k > β + 1, f k = 0 := fun k hk ↦ by
    simp only [f, primePowRamanujan, ite_eq_right (by omega : k ≠ 0),
      ite_eq_right (by omega : ¬ k ≤ β), ite_eq_right (by omega : k ≠ β + 1), zero_mul]
  have hf_sum : ∑ k ∈ range (β + 2), f k = (1 - w) * ∑ γ ∈ range (β + 1), ((p : ℂ) * w) ^ γ := by
    have hgen (N : ℕ) : (1 + ∑ k ∈ Icc 1 N, ((p : ℂ) ^ k - (p : ℂ) ^ (k - 1)) * w ^ k) -
          (p : ℂ) ^ N * w ^ (N + 1) = (1 - w) * ∑ γ ∈ range (N + 1), ((p : ℂ) * w) ^ γ := by
      induction N with
      | zero => simp
      | succ d ihd =>
        rw [show Icc 1 (d + 1) = insert (d + 1) (Icc 1 d) by
            ext x; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp), sum_range_succ, mul_add,
          show (d + 1 - 1 : ℕ) = d by omega, mul_pow, pow_succ w (d + 1), pow_succ w d]
        linear_combination ihd
    rw [sum_range_succ]; conv_lhs =>
      rw [show range (β + 1) = insert 0 (Icc 1 β) by
          ext x; simp only [mem_range, mem_insert, mem_Icc]; omega, sum_insert (by simp)]
    have hcongr : ∑ x ∈ Icc 1 β, f x = ∑ x ∈ Icc 1 β, ((p : ℂ) ^ x - (p : ℂ) ^ (x - 1)) * w ^ x :=
      sum_congr rfl fun x hx ↦ by
        rcases mem_Icc.mp hx with ⟨hx1, hxβ⟩
        simp only [f, primePowRamanujan, show x ≠ 0 by omega, hxβ, ↓reduceIte]
    rw [show f 0 = 1 by simp [f, primePowRamanujan],
      show f (β + 1) = -((p : ℂ) ^ β) * w ^ (β + 1) by
        simp only [f, primePowRamanujan, show β + 1 ≠ 0 by omega, show ¬ β + 1 ≤ β by omega,
          ↓reduceIte, Nat.add_sub_cancel], hcongr, ← hgen β]; ring
  rw [← hf_sum]
  have hterm_hasSum (k : ℕ) :
      HasSum (fun ν : ℕ ↦ if k ≤ ν then f k * q ^ (ν - k) else 0) (f k * (1 - q)⁻¹) := by
    rw [← hasSum_nat_add_iff' k,
      show (fun α : ℕ ↦ if k ≤ α + k then f k * q ^ (α + k - k) else 0) =
        fun α : ℕ ↦ f k * q ^ α from funext fun α ↦ by simp,
      sum_eq_zero fun i hi ↦ ite_eq_right (not_le.mpr (mem_range.mp hi)), sub_zero]
    exact (hasSum_geometric_of_norm_lt_one hq).mul_left (f k)
  have hsum_hasSum := hasSum_sum fun k (_ : k ∈ range (β + 2)) ↦ hterm_hasSum k
  rw [← sum_mul] at hsum_hasSum; refine hsum_hasSum.congr_fun fun ν ↦ ?_
  have hrew : ∑ α ∈ range (ν + 1), q ^ α * f (ν - α) = ∑ k ∈ range (ν + 1), f k * q ^ (ν - k) :=
    sum_bij (fun α _ ↦ ν - α) (fun α hα ↦ mem_range.mpr (by rw [mem_range] at hα; omega))
      (fun α₁ h₁ α₂ h₂ h ↦ by rw [mem_range] at h₁ h₂; omega)
      (fun k hk ↦ ⟨ν - k, mem_range.mpr (by rw [mem_range] at hk; omega), by
        rw [mem_range] at hk; omega⟩)
      (fun α hα ↦ by rw [mem_range] at hα; rw [Nat.sub_sub_self (by omega), mul_comm])
  rw [hrew, ← sum_filter]; symm
  refine sum_subset (fun k hk ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2))
    fun k hk hnot ↦ ?_
  have hk_le : k ≤ ν := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [hf_zero k (by by_contra hle; exact hnot (mem_filter.mpr ⟨mem_range.mpr (by omega), hk_le⟩)),
    zero_mul]

private lemma kroneckerSym_neg_sq_one {D p : ℕ} [Fact p.Prime] (hD : D % 4 = 3) (hpD : ¬ p ∣ D) :
    (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ 2 = 1 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [show ((2 : ℕ) : ℤ) = 2 from rfl, TauCeti.kroneckerSym_two_right,
      ZMod.χ₈_int_eq_if_mod_eight]
    rcases (by omega : (-(D : ℤ)) % 8 = 1 ∨ (-(D : ℤ)) % 8 = 5) with h1 | h5
    · rw [ite_eq_right (by omega), ite_eq_left (Or.inl h1)]; norm_num
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  · rw [TauCeti.kroneckerSym_eq_legendreSym (-(D : ℤ)) p hp2]
    exact_mod_cast legendreSym.sq_one p (by
      rw [Int.cast_neg, Int.cast_natCast, neg_ne_zero]
      exact (ZMod.natCast_eq_zero_iff D p).not.mpr hpD)

private lemma diagHermitian_unit_summand {n D p ν α : ℕ} [Fact p.Prime] (hα : α ≤ ν)
    (u : Fin n → ℤ) (m : ℤ) (a' : (ZMod (p ^ (ν - α)))ˣ) :
    diagHermitianGaussSum D u
        ((p ^ α * (a' : ZMod (p ^ (ν - α))).val : ℕ) : ZMod (p ^ ν)).val (p ^ ν) *
      (ZMod.stdAddChar (-((p ^ α * (a' : ZMod (p ^ (ν - α))).val : ℕ) : ZMod (p ^ ν)) *
        (m : ZMod (p ^ ν))) : ℂ) =
      diagHermitianGaussSum D u ((p : ℤ) ^ α * ((a' : ZMod (p ^ (ν - α))).val : ℤ)) (p ^ ν) *
        (ZMod.stdAddChar (-(a' : ZMod (p ^ (ν - α))) * (m : ZMod (p ^ (ν - α)))) : ℂ) := by
  rw [diagHermitianGaussSum_congr_left D u (p ^ ν)
      (show (((((p ^ α * (a' : ZMod (p ^ (ν - α))).val : ℕ) : ZMod (p ^ ν)).val : ℕ) : ℤ)) ≡
        (p : ℤ) ^ α * ((a' : ZMod (p ^ (ν - α))).val : ℤ) [ZMOD (p ^ ν : ℕ)] by
        rw [← ZMod.intCast_eq_intCast_iff]; simp),
    stdAddChar_neg_prime_pow_shift hα a' m]

private lemma top_term_eq_q_pow {n D p : ℕ} [Fact p.Prime] (u : Fin n → ℤ) (m : ℤ) (s : ℂ)
    (ν : ℕ) :
    ((p ^ ν : ℕ) : ℂ)⁻¹ * (∑ a' : (ZMod (p ^ (ν - ν)))ˣ, diagHermitianGaussSum D u
          ((p ^ ν * (a' : ZMod (p ^ (ν - ν))).val : ℕ) : ZMod (p ^ ν)).val (p ^ ν) *
        (ZMod.stdAddChar (-((p ^ ν * (a' : ZMod (p ^ (ν - ν))).val : ℕ) : ZMod (p ^ ν)) *
          (m : ZMod (p ^ ν))) : ℂ)) * (p : ℂ) ^ (-(ν : ℂ) * s) =
      ((p : ℂ) ^ ((2 * (n : ℂ) - 1) - s)) ^ ν := by
  have h1 : (univ : Finset (ZMod (p ^ (ν - ν)))ˣ) = {1} := by
    have : Subsingleton (ZMod (p ^ (ν - ν))) := by rw [Nat.sub_self, pow_zero]; infer_instance
    ext x; simp only [mem_univ, mem_singleton, true_iff]
    exact Units.ext (Subsingleton.elim (x : ZMod (p ^ (ν - ν))) (1 : ZMod (p ^ (ν - ν))))
  rw [h1, sum_singleton,
    show ((p ^ ν * ((1 : (ZMod (p ^ (ν - ν)))ˣ) : ZMod (p ^ (ν - ν))).val : ℕ) : ZMod (p ^ ν)) =
      0 by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul],
    ZMod.val_zero, Nat.cast_zero, neg_zero, zero_mul, AddChar.map_zero_eq_one, mul_one,
    show diagHermitianGaussSum D u 0 (p ^ ν) = (p : ℂ) ^ (2 * n * ν) by
      simpa using diagHermitianGaussSum_of_eq D u ν (0 : ℤ) (p := p),
    ← cpow_prime_mul_nat, Nat.cast_pow, ← cpow_prime_nat, ← cpow_prime_nat, ← Complex.cpow_neg,
    ← cpow_prime_add, ← cpow_prime_add]; congr 1; push_cast; ring

private lemma unramified_localEulerSeries {n D p : ℕ} [Fact p.Prime] (hD : D % 4 = 3)
    (hpD : ¬ p ∣ D) {u : Fin n → ℤ} (hu : ∀ i, IsCoprime (u i) (p : ℤ)) {m : ℤ} (hm : m ≠ 0)
    {s : ℂ} (hs : (2 * (n : ℝ) - 1) < s.re) :
    localEulerSeries D u m p s =
      (1 - (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ n * (p : ℂ) ^ ((n : ℂ) - s - 1)) *
        ∑ γ ∈ range (padicValInt p m + 1),
          ((TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ n) ^ γ *
            (p : ℂ) ^ (((n : ℂ) - s) * (γ : ℂ)) := by
  set χ : ℂ := (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ n
  set q : ℂ := (p : ℂ) ^ ((2 * (n : ℂ) - 1) - s); set w : ℂ := χ * (p : ℂ) ^ ((n : ℂ) - s - 1)
  have hq_norm : ‖q‖ < 1 := cpow_q_norm_lt_one hs
  have h1q : 1 - q ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ by rw [← h, norm_one] at hq_norm; exact lt_irrefl 1 hq_norm)
  have hrep (ν : ℕ) : (diagRepCount D u m (p ^ ν) : ℂ) * (p : ℂ) ^ (-(ν : ℂ) * s) =
      ∑ α ∈ range (ν + 1),
        q ^ α * (primePowRamanujan p (padicValInt p m) (ν - α) * w ^ (ν - α)) := by
    rw [diagRepCount_eq_fourier, sum_zmod_prime_pow_eq_sum_units, mul_sum, sum_mul,
      sum_range_succ, sum_range_succ, top_term_eq_q_pow, Nat.sub_self,
      show primePowRamanujan p (padicValInt p m) 0 = 1 by simp [primePowRamanujan], pow_zero,
      mul_one, mul_one]
    congr 1; refine sum_congr rfl fun α hα ↦ ?_
    have hα_lt : α < ν := mem_range.mp hα; have hpos : 1 ≤ ν - α := by omega
    simp_rw [diagHermitian_unit_summand hα_lt.le u m,
      fun a' ↦ diagHermitianGaussSum_of_not_dvd hD hpD hu hα_lt (unit_val_isCoprime_prime hpos a'),
      pow_mul, ← mul_sum, sum_units_stdAddChar_neg_mul hpos hm]
    have hpow_eq : ((p ^ ν : ℕ) : ℂ)⁻¹ * (p : ℂ) ^ (n * α + n * ν) * (p : ℂ) ^ (-(ν : ℂ) * s) =
        q ^ α * ((p : ℂ) ^ ((n : ℂ) - s - 1)) ^ (ν - α) := by
      dsimp only [q]
      rw [← cpow_prime_mul_nat, ← cpow_prime_mul_nat, ← cpow_prime_add, ← cpow_prime_nat,
        Nat.cast_pow, ← cpow_prime_nat, ← Complex.cpow_neg, ← cpow_prime_add, ← cpow_prime_add]
      congr 1; rw [Nat.cast_sub hα_lt.le]; push_cast; ring
    dsimp only [w, χ]; rw [mul_pow]
    linear_combination primePowRamanujan p (padicValInt p m) (ν - α) *
      ((TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ n) ^ (ν - α) * hpow_eq
  rw [localEulerSeries_def]; simp_rw [hrep]
  have hhas := hasSum_cauchy_ramanujan p (padicValInt p m) (w := w) hq_norm
  rw [show (1 - (p : ℂ) ^ ((2 * (n : ℂ) - 1) - s)) = 1 - q from rfl, hhas.tsum_eq,
    mul_comm (1 - q), mul_assoc, inv_mul_cancel₀ h1q, mul_one]
  congr 1; refine sum_congr rfl fun γ _ ↦ ?_; dsimp only [w]
  rw [show (p : ℂ) * (χ * (p : ℂ) ^ ((n : ℂ) - s - 1)) = χ * (p : ℂ) ^ ((n : ℂ) - s) by
    rw [mul_left_comm]; congr 1; conv_lhs => arg 1; rw [← Complex.cpow_one (p : ℂ)]
    rw [← cpow_prime_add]; congr 1; ring, mul_pow, ← cpow_prime_mul_nat, mul_comm (γ : ℂ)]

private lemma legendreSym_div_prime_sq {D p : ℕ} [Fact p.Prime] (hD_sf : Squarefree D)
    (hpD : p ∣ D) : (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ 2 = 1 := by
  have hndvd : ¬ p ∣ D / p := fun ⟨r, hr⟩ ↦
    (Fact.out : p.Prime).not_isUnit (hD_sf p ⟨r, by rw [← Nat.mul_div_cancel' hpD, hr]; ring⟩)
  exact_mod_cast legendreSym.sq_one p (by
    rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff (D / p) p).not.mpr hndvd)

/-- **Unramified even-rank local Euler factor**: for even `n`, `D % 4 = 3`, prime `p ∤ D`,
`u : Fin n → ℤ` coprime to `p`, `m ≠ 0`, and `(2 * n - 1 : ℝ) < s.re`,
$L_{D, u}^{(p)}(m; s) = (1 - p^{n - s - 1}) \sum_{\gamma = 0}^{v_p(m)} p^{(n - s)\gamma}$. -/
theorem localEulerSeries_even_of_not_dvd {n : ℕ} (hn : Even n) {D p : ℕ} [Fact p.Prime]
    (hD : D % 4 = 3) (hpD : ¬ p ∣ D) {u : Fin n → ℤ} (hu : ∀ i, IsCoprime (u i) (p : ℤ))
    {m : ℤ} (hm : m ≠ 0) {s : ℂ} (hs : (2 * (n : ℝ) - 1) < s.re) :
    localEulerSeries D u m p s =
      (1 - (p : ℂ) ^ ((n : ℂ) - s - 1)) *
        ∑ γ ∈ range (padicValInt p m + 1), (p : ℂ) ^ (((n : ℂ) - s) * (γ : ℂ)) := by
  obtain ⟨k, rfl⟩ := hn
  rw [unramified_localEulerSeries hD hpD hu hm hs,
    show (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ (k + k) = 1 by
      rw [show k + k = 2 * k by ring, pow_mul, kroneckerSym_neg_sq_one hD hpD, one_pow]]; simp

/-- **Ramified even-rank local Euler factor**: for even `n`, squarefree `D` with `D % 4 = 3`,
prime `p ∣ D`, `u : Fin n → ℤ` coprime to `p`, `m ≠ 0`, and `(2 * n - 1 : ℝ) < s.re`,
$L_{D, u}^{(p)}(m; s) = 1 - \left(\frac{-1}{p}\right)^{n/2}\mathrm{inv}_p(u) p^{n/2} p^{n-1-s}
  + \left(\frac{-1}{p}\right)^{n/2}\mathrm{inv}_p(u) p^{n/2}(1 - p^{n-1-s})
    \sum_{\gamma = 1}^{v_p(m)} p^{(n - s)\gamma}$. -/
theorem localEulerSeries_even_of_dvd {n : ℕ} (hn : Even n) {D p : ℕ} [Fact p.Prime]
    (hD_sf : Squarefree D) (hD : D % 4 = 3) (hpD : p ∣ D) {u : Fin n → ℤ}
    (hu : ∀ i, IsCoprime (u i) (p : ℤ)) {m : ℤ} (hm : m ≠ 0) {s : ℂ}
    (hs : (2 * (n : ℝ) - 1) < s.re) :
    localEulerSeries D u m p s =
      1 - (legendreSym p (-1) : ℂ) ^ (n / 2) * (diagLocalInv p u : ℂ) *
          (p : ℂ) ^ ((n / 2 : ℕ) : ℂ) * (p : ℂ) ^ ((n : ℂ) - 1 - s) +
        (legendreSym p (-1) : ℂ) ^ (n / 2) * (diagLocalInv p u : ℂ) *
          (p : ℂ) ^ ((n / 2 : ℕ) : ℂ) * (1 - (p : ℂ) ^ ((n : ℂ) - 1 - s)) *
          ∑ γ ∈ Icc 1 (padicValInt p m), (p : ℂ) ^ (((n : ℂ) - s) * (γ : ℂ)) := by
  have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨r, hr⟩ := hpD; omega
  obtain ⟨k, rfl⟩ := hn
  set C : ℂ := (legendreSym p (-1) : ℂ) ^ k * (diagLocalInv p u : ℂ) * (p : ℂ) ^ (k : ℂ)
  set q : ℂ := (p : ℂ) ^ ((2 * ((k + k : ℕ) : ℂ) - 1) - s)
  set w : ℂ := (p : ℂ) ^ (((k + k : ℕ) : ℂ) - 1 - s)
  have hq_norm : ‖q‖ < 1 := cpow_q_norm_lt_one hs
  have h1q : 1 - q ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ by rw [← h, norm_one] at hq_norm; exact lt_irrefl 1 hq_norm)
  have hD'_sq := legendreSym_div_prime_sq hD_sf hpD
  have hrep (ν : ℕ) : (diagRepCount D u m (p ^ ν) : ℂ) * (p : ℂ) ^ (-(ν : ℂ) * s) =
      (1 - C) * q ^ ν + C * ∑ α ∈ range (ν + 1),
        q ^ α * (primePowRamanujan p (padicValInt p m) (ν - α) * w ^ (ν - α)) := by
    rw [diagRepCount_eq_fourier, sum_zmod_prime_pow_eq_sum_units, mul_sum, sum_mul,
      sum_range_succ, sum_range_succ, top_term_eq_q_pow]
    have hlt_terms : ∑ α ∈ range ν, ((p ^ ν : ℕ) : ℂ)⁻¹ *
        (∑ a' : (ZMod (p ^ (ν - α)))ˣ,
          diagHermitianGaussSum D u ((p ^ α * (a' : ZMod (p ^ (ν - α))).val : ℕ) : ZMod (p ^ ν)).val
            (p ^ ν) *
          (ZMod.stdAddChar (-((p ^ α * (a' : ZMod (p ^ (ν - α))).val : ℕ) : ZMod (p ^ ν)) *
            (m : ZMod (p ^ ν))) : ℂ)) * (p : ℂ) ^ (-(ν : ℂ) * s) =
        C * ∑ α ∈ range ν,
          q ^ α * (primePowRamanujan p (padicValInt p m) (ν - α) * w ^ (ν - α)) := by
      rw [mul_sum]; refine sum_congr rfl fun α hα ↦ ?_
      have hα_lt : α < ν := mem_range.mp hα; have hpos : 1 ≤ ν - α := by omega
      have hgauss_eq (a' : (ZMod (p ^ (ν - α)))ˣ) :
          diagHermitianGaussSum D u ((p : ℤ) ^ α * ((a' : ZMod (p ^ (ν - α))).val : ℤ)) (p ^ ν) =
            C * (p : ℂ) ^ ((k + k) * α + (k + k) * ν) := by
        have ha'_cop := unit_val_isCoprime_prime hpos a'
        rw [diagHermitianGaussSum_of_dvd hD_sf hD hpD hu hα_lt ha'_cop,
          show oddGaussEpsilon p ^ (k + k) = (legendreSym p (-1) : ℂ) ^ k by
            rw [show k + k = 2 * k by ring, pow_mul, oddGaussEpsilon_sq_eq_legendreSym_neg_one hp2],
          show (Real.sqrt p : ℂ) ^ (k + k) = (p : ℂ) ^ (k : ℂ) by
            rw [show k + k = 2 * k by ring, pow_mul, ← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p),
              ofReal_natCast, cpow_prime_nat],
          show (legendreSym p ((a' : ZMod (p ^ (ν - α))).val : ℤ) : ℂ) ^ (k + k) = 1 by
            rw [show k + k = 2 * k by ring, pow_mul,
              show (legendreSym p ((a' : ZMod (p ^ (ν - α))).val : ℤ) : ℂ) ^ 2 = 1 by
                exact_mod_cast legendreSym.sq_one p (zmod_ne_zero_of_isCoprime ha'_cop), one_pow],
          show (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ ((k + k) * (ν - α - 1)) = 1 by
            rw [show (k + k) * (ν - α - 1) = 2 * (k * (ν - α - 1)) by ring, pow_mul, hD'_sq,
              one_pow], mul_one, mul_one]; dsimp only [C]; ring
      simp_rw [diagHermitian_unit_summand hα_lt.le u m, hgauss_eq, ← mul_sum,
        sum_units_stdAddChar_neg_mul hpos hm]
      have hpow_eq : ((p ^ ν : ℕ) : ℂ)⁻¹ * (p : ℂ) ^ ((k + k) * α + (k + k) * ν) *
          (p : ℂ) ^ (-(ν : ℂ) * s) = q ^ α * w ^ (ν - α) := by
        dsimp only [q, w]
        rw [← cpow_prime_mul_nat, ← cpow_prime_mul_nat, ← cpow_prime_add, ← cpow_prime_nat,
          Nat.cast_pow, ← cpow_prime_nat, ← Complex.cpow_neg, ← cpow_prime_add, ← cpow_prime_add]
        congr 1; rw [Nat.cast_sub hα_lt.le]; push_cast; ring
      linear_combination C * primePowRamanujan p (padicValInt p m) (ν - α) * hpow_eq
    rw [hlt_terms, Nat.sub_self, show primePowRamanujan p (padicValInt p m) 0 = 1 by
      simp [primePowRamanujan], pow_zero, mul_one, mul_one]; ring
  rw [localEulerSeries_def]; simp_rw [hrep]
  have hhas1 := (hasSum_geometric_of_norm_lt_one hq_norm).mul_left (1 - C)
  have hhas2 := (hasSum_cauchy_ramanujan p (padicValInt p m) (w := w) hq_norm).mul_left C
  rw [(hhas1.add hhas2).tsum_eq,
    show (1 - (p : ℂ) ^ ((2 * ((k + k : ℕ) : ℂ) - 1) - s)) = 1 - q from rfl,
    show (1 - q) * ((1 - C) * (1 - q)⁻¹ +
        C * (((1 - w) * ∑ γ ∈ range (padicValInt p m + 1), ((p : ℂ) * w) ^ γ) * (1 - q)⁻¹)) =
      (1 - C) + C * ((1 - w) * ∑ γ ∈ range (padicValInt p m + 1), ((p : ℂ) * w) ^ γ) by field_simp,
    show range (padicValInt p m + 1) = insert 0 (Icc 1 (padicValInt p m)) by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega,
    sum_insert (by simp), pow_zero, show (k + k) / 2 = k by omega]
  simp_rw [show ∀ γ : ℕ, ((p : ℂ) * w) ^ γ = (p : ℂ) ^ ((((k + k : ℕ) : ℂ) - s) * (γ : ℂ)) from
    fun γ ↦ by
      dsimp only [w]
      have hpw1 : (p : ℂ) * (p : ℂ) ^ (((k + k : ℕ) : ℂ) - 1 - s) =
          (p : ℂ) ^ (((k + k : ℕ) : ℂ) - s) := by
        conv_lhs => arg 1; rw [← Complex.cpow_one (p : ℂ)]
        rw [← cpow_prime_add]; congr 1; ring
      rw [hpw1, ← cpow_prime_mul_nat, mul_comm]]
  dsimp only [C, w]; ring

/-- Unified evaluation of `UnitaryShimura.localEulerSeries` as
`UnitaryShimura.localEulerFactorEven` for even `n`, squarefree `D` with `D % 4 = 3`,
`u` coprime to `p`, `m ≠ 0`, and `(2 * n - 1 : ℝ) < s.re`. -/
theorem localEulerSeries_eq_localEulerFactorEven {n : ℕ} (hn : Even n) {D p : ℕ} [Fact p.Prime]
    (hD_sf : Squarefree D) (hD : D % 4 = 3) {u : Fin n → ℤ} (hu : ∀ i, IsCoprime (u i) (p : ℤ))
    {m : ℤ} (hm : m ≠ 0) {s : ℂ} (hs : (2 * (n : ℝ) - 1) < s.re) :
    localEulerSeries D u m p s = localEulerFactorEven D u m p s := by
  by_cases hpD : p ∣ D
  · rw [localEulerFactorEven_of_dvd hpD]
    exact localEulerSeries_even_of_dvd hn hD_sf hD hpD hu hm hs
  · rw [localEulerFactorEven_of_not_dvd hpD]
    exact localEulerSeries_even_of_not_dvd hn hD hpD hu hm hs

/-- **Unramified odd-rank local Euler factor**: for odd `n`, `D % 4 = 3`, prime `p ∤ D`,
`u : Fin n → ℤ` coprime to `p`, `m ≠ 0`, and `(2 * n - 1 : ℝ) < s.re`,
$L_{D, u}^{(p)}(m; s) = \left(1 - \left(\frac{-D}{p}\right) p^{n - s - 1}\right)
  \sum_{\gamma = 0}^{v_p(m)} \left(\frac{-D}{p}\right)^\gamma p^{(n - s)\gamma}$. -/
theorem localEulerSeries_odd_of_not_dvd {n : ℕ} (hn : Odd n) {D p : ℕ} [Fact p.Prime]
    (hD : D % 4 = 3) (hpD : ¬ p ∣ D) {u : Fin n → ℤ} (hu : ∀ i, IsCoprime (u i) (p : ℤ))
    {m : ℤ} (hm : m ≠ 0) {s : ℂ} (hs : (2 * (n : ℝ) - 1) < s.re) :
    localEulerSeries D u m p s =
      (1 - (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) * (p : ℂ) ^ ((n : ℂ) - s - 1)) *
        ∑ γ ∈ range (padicValInt p m + 1),
          (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ γ * (p : ℂ) ^ (((n : ℂ) - s) * (γ : ℂ)) := by
  obtain ⟨k, rfl⟩ := hn
  rw [unramified_localEulerSeries hD hpD hu hm hs,
    show (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ (2 * k + 1) =
      (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) by
      rw [pow_succ, pow_mul, kroneckerSym_neg_sq_one hD hpD, one_pow, one_mul]]

/-- **Ramified odd-rank local Euler factor**: for odd `n`, squarefree `D` with `D % 4 = 3`,
prime `p ∣ D`, `u : Fin n → ℤ` coprime to `p`, `m ≠ 0`, `β = padicValInt p m`, `m' = m / p ^ β`,
and `(2 * n - 1 : ℝ) < s.re`,
$L_{D, u}^{(p)}(m; s) = 1 + \mathrm{inv}_p(u)\left(\frac{-1}{p}\right)^{(n-1)/2}
  \left(\frac{D/p}{p}\right)^\beta \left(\frac{m'}{p}\right)
  p^{(\beta + 3/2)n - 1/2 - (\beta + 1)s}$. -/
theorem localEulerSeries_odd_of_dvd {n : ℕ} (hn : Odd n) {D p : ℕ} [Fact p.Prime]
    (hD_sf : Squarefree D) (hD : D % 4 = 3) (hpD : p ∣ D) {u : Fin n → ℤ}
    (hu : ∀ i, IsCoprime (u i) (p : ℤ)) {m : ℤ} (hm : m ≠ 0) {s : ℂ}
    (hs : (2 * (n : ℝ) - 1) < s.re) :
    localEulerSeries D u m p s =
      1 + (diagLocalInv p u : ℂ) * (legendreSym p (-1) : ℂ) ^ (n / 2) *
        (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ padicValInt p m *
        (legendreSym p (m / (p : ℤ) ^ padicValInt p m) : ℂ) *
        (p : ℂ) ^ ((((padicValInt p m : ℂ) + 3 / 2) * (n : ℂ) - 1 / 2) -
          ((padicValInt p m : ℂ) + 1) * s) := by
  have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨r, hr⟩ := hpD; omega
  obtain ⟨k, rfl⟩ := hn
  set β := padicValInt p m; set m' := m / (p : ℤ) ^ β
  set q : ℂ := (p : ℂ) ^ ((2 * ((2 * k + 1 : ℕ) : ℂ) - 1) - s)
  have hq_norm : ‖q‖ < 1 := cpow_q_norm_lt_one hs
  have h1q : 1 - q ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ by rw [← h, norm_one] at hq_norm; exact lt_irrefl 1 hq_norm)
  have hD'_sq := legendreSym_div_prime_sq hD_sf hpD
  set A : ℂ := (diagLocalInv p u : ℂ) * (legendreSym p (-1) : ℂ) ^ k *
      (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ β * (legendreSym p m' : ℂ) *
      (p : ℂ) ^ ((1 - ((2 * k + 1 : ℕ) : ℂ)) * ((β : ℂ) + 1 / 2))
  have hrep (ν : ℕ) : (diagRepCount D u m (p ^ ν) : ℂ) * (p : ℂ) ^ (-(ν : ℂ) * s) =
      q ^ ν + if β < ν then A * q ^ ν else 0 := by
    rw [diagRepCount_eq_fourier, sum_zmod_prime_pow_eq_sum_units, mul_sum, sum_mul,
      sum_range_succ, top_term_eq_q_pow, add_comm]; congr 1
    have hterm_α (α : ℕ) (hα : α ∈ range ν) :
        ((p ^ ν : ℕ) : ℂ)⁻¹ * (∑ a' : (ZMod (p ^ (ν - α)))ˣ,
            diagHermitianGaussSum D u
              ((p ^ α * (a' : ZMod (p ^ (ν - α))).val : ℕ) : ZMod (p ^ ν)).val (p ^ ν) *
            (ZMod.stdAddChar (-((p ^ α * (a' : ZMod (p ^ (ν - α))).val : ℕ) : ZMod (p ^ ν)) *
              (m : ZMod (p ^ ν))) : ℂ)) * (p : ℂ) ^ (-(ν : ℂ) * s) =
          if ν - α = β + 1 then A * q ^ ν else 0 := by
      have hα_lt : α < ν := mem_range.mp hα; have hpos : 1 ≤ ν - α := by omega
      have hgauss_eq (a' : (ZMod (p ^ (ν - α)))ˣ) :
          diagHermitianGaussSum D u ((p : ℤ) ^ α * ((a' : ZMod (p ^ (ν - α))).val : ℤ)) (p ^ ν) =
            (oddGaussEpsilon p ^ (2 * k + 1) * (diagLocalInv p u : ℂ) *
              (p : ℂ) ^ ((2 * k + 1) * α + (2 * k + 1) * ν) * (Real.sqrt p : ℂ) ^ (2 * k + 1) *
              (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ (ν - α - 1)) *
            (legendreSym p (a' : ZMod (p ^ (ν - α))).val : ℂ) := by
        have ha'_cop := unit_val_isCoprime_prime hpos a'
        rw [diagHermitianGaussSum_of_dvd hD_sf hD hpD hu hα_lt ha'_cop,
          show (legendreSym p ((a' : ZMod (p ^ (ν - α))).val : ℤ) : ℂ) ^ (2 * k + 1) =
              (legendreSym p ((a' : ZMod (p ^ (ν - α))).val : ℤ) : ℂ) by
            rw [pow_succ, pow_mul,
              show (legendreSym p ((a' : ZMod (p ^ (ν - α))).val : ℤ) : ℂ) ^ 2 = 1 by
                exact_mod_cast legendreSym.sq_one p (zmod_ne_zero_of_isCoprime ha'_cop),
              one_pow, one_mul],
          show (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ ((2 * k + 1) * (ν - α - 1)) =
              (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ (ν - α - 1) by
            rw [show (2 * k + 1) * (ν - α - 1) = 2 * (k * (ν - α - 1)) + (ν - α - 1) by ring,
              pow_add, pow_mul, hD'_sq, one_pow, one_mul]]; ring
      simp_rw [diagHermitian_unit_summand hα_lt.le u m, hgauss_eq, mul_assoc, ← mul_sum,
        sum_units_legendreSym_mul_stdAddChar hp2 hpos hm]
      split_ifs with heq
      · rw [show ν - α - 1 = β by omega]
        have hsign : oddGaussEpsilon p ^ (2 * k + 1) * oddGaussEpsilon p *
            (legendreSym p (-m') : ℂ) = (legendreSym p (-1) : ℂ) ^ k * (legendreSym p m' : ℂ) := by
          have hneg1_sq : (legendreSym p (-1) : ℂ) ^ 2 = 1 := by
            exact_mod_cast legendreSym.sq_one p (by simp : ((-1 : ℤ) : ZMod p) ≠ 0)
          rw [← pow_succ, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul,
            oddGaussEpsilon_sq_eq_legendreSym_neg_one hp2,
            show (legendreSym p (-m') : ℂ) = (legendreSym p (-1) : ℂ) * (legendreSym p m' : ℂ) by
              rw [show -m' = (-1 : ℤ) * m' by ring, legendreSym.mul, Int.cast_mul], pow_succ]
          linear_combination (legendreSym p (-1) : ℂ) ^ k * (legendreSym p m' : ℂ) * hneg1_sq
        have hsqrt_pow : (Real.sqrt p : ℂ) ^ (2 * k + 1) * (Real.sqrt p : ℂ) =
            (p : ℂ) ^ (k + 1) := by
          rw [← pow_succ, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, ← ofReal_pow,
            Real.sq_sqrt (Nat.cast_nonneg p), ofReal_natCast]
        have hpow_p : ((p ^ ν : ℕ) : ℂ)⁻¹ * (p : ℂ) ^ ((2 * k + 1) * α + (2 * k + 1) * ν) *
            (p : ℂ) ^ (k + 1) * (p : ℂ) ^ β * (p : ℂ) ^ (-(ν : ℂ) * s) =
            (p : ℂ) ^ ((1 - ((2 * k + 1 : ℕ) : ℂ)) * ((β : ℂ) + 1 / 2)) * q ^ ν := by
          dsimp only [q]
          rw [← cpow_prime_mul_nat, Nat.cast_pow, ← cpow_prime_nat, ← cpow_prime_nat,
            ← cpow_prime_nat, ← cpow_prime_nat, ← Complex.cpow_neg, ← cpow_prime_add,
            ← cpow_prime_add, ← cpow_prime_add, ← cpow_prime_add, ← cpow_prime_add]
          congr 1; push_cast
          have hαC : (α : ℂ) + (β : ℂ) + 1 = (ν : ℂ) := by
            exact_mod_cast (by omega : α + β + 1 = ν)
          linear_combination (2 * (k : ℂ) + 1) * hαC
        dsimp only [A]
        have hfinal : ((p ^ ν : ℕ) : ℂ)⁻¹ * (oddGaussEpsilon p ^ (2 * k + 1) *
            ((diagLocalInv p u : ℂ) * ((p : ℂ) ^ ((2 * k + 1) * α + (2 * k + 1) * ν) *
              ((Real.sqrt p : ℂ) ^ (2 * k + 1) * ((legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ β *
                ((p : ℂ) ^ β * oddGaussEpsilon p * (Real.sqrt p : ℂ) *
                  (legendreSym p (-m') : ℂ)))))) * (p : ℂ) ^ (-(ν : ℂ) * s)) =
            (diagLocalInv p u : ℂ) * (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ β *
              (oddGaussEpsilon p ^ (2 * k + 1) * oddGaussEpsilon p * (legendreSym p (-m') : ℂ)) *
              (((p ^ ν : ℕ) : ℂ)⁻¹ * (p : ℂ) ^ ((2 * k + 1) * α + (2 * k + 1) * ν) *
                ((Real.sqrt p : ℂ) ^ (2 * k + 1) * (Real.sqrt p : ℂ)) * (p : ℂ) ^ β *
                (p : ℂ) ^ (-(ν : ℂ) * s)) := by ring
        rw [hfinal, hsign, hsqrt_pow, hpow_p]; ring
      · simp
    rw [sum_congr rfl hterm_α]
    split_ifs with hβν
    · rw [sum_eq_single (ν - β - 1)
        (fun α hα hne ↦ ite_eq_right (by rw [mem_range] at hα; omega))
        (fun hnot ↦ absurd (mem_range.mpr (by omega)) hnot), ite_eq_left (by omega)]
    · exact sum_eq_zero fun α hα ↦ ite_eq_right (by rw [mem_range] at hα; omega)
  rw [localEulerSeries_def]; simp_rw [hrep]
  have hsum1 : HasSum (fun ν : ℕ ↦ q ^ ν) (1 - q)⁻¹ := hasSum_geometric_of_norm_lt_one hq_norm
  have hsum2 : HasSum (fun ν : ℕ ↦ if β < ν then A * q ^ ν else 0)
      (A * q ^ (β + 1) * (1 - q)⁻¹) := by
    rw [← hasSum_nat_add_iff' (β + 1),
      show (fun j : ℕ ↦ if β < j + (β + 1) then A * q ^ (j + (β + 1)) else 0) =
        fun j : ℕ ↦ (A * q ^ (β + 1)) * q ^ j from
        funext fun j ↦ by rw [ite_eq_left (by omega), pow_add]; ring,
      sum_eq_zero fun i hi ↦ ite_eq_right (by rw [mem_range] at hi; omega), sub_zero]
    exact (hasSum_geometric_of_norm_lt_one hq_norm).mul_left (A * q ^ (β + 1))
  rw [(hsum1.add hsum2).tsum_eq,
    show (1 - (p : ℂ) ^ ((2 * ((2 * k + 1 : ℕ) : ℂ) - 1) - s)) = 1 - q from rfl,
    show (1 - q) * ((1 - q)⁻¹ + A * q ^ (β + 1) * (1 - q)⁻¹) = 1 + A * q ^ (β + 1) by field_simp,
    show (2 * k + 1) / 2 = k by omega]
  dsimp only [A, q]; rw [mul_assoc, ← cpow_prime_mul_nat, ← cpow_prime_add]
  rw [show (1 - ((2 * k + 1 : ℕ) : ℂ)) * ((β : ℂ) + 1 / 2) +
      ((β + 1 : ℕ) : ℂ) * (2 * ((2 * k + 1 : ℕ) : ℂ) - 1 - s) =
      (((β : ℂ) + 3 / 2) * ((2 * k + 1 : ℕ) : ℂ) - 1 / 2) - ((β : ℂ) + 1) * s by push_cast; ring]

/-- Unified evaluation of `UnitaryShimura.localEulerSeries` as
`UnitaryShimura.localEulerFactorOdd` for odd `n`, squarefree `D` with `D % 4 = 3`,
`u` coprime to `p`, `m ≠ 0`, and `(2 * n - 1 : ℝ) < s.re`. -/
theorem localEulerSeries_eq_localEulerFactorOdd {n : ℕ} (hn : Odd n) {D p : ℕ} [Fact p.Prime]
    (hD_sf : Squarefree D) (hD : D % 4 = 3) {u : Fin n → ℤ} (hu : ∀ i, IsCoprime (u i) (p : ℤ))
    {m : ℤ} (hm : m ≠ 0) {s : ℂ} (hs : (2 * (n : ℝ) - 1) < s.re) :
    localEulerSeries D u m p s = localEulerFactorOdd D u m p s := by
  by_cases hpD : p ∣ D
  · rw [localEulerFactorOdd_of_dvd hpD]
    exact localEulerSeries_odd_of_dvd hn hD_sf hD hpD hu hm hs
  · rw [localEulerFactorOdd_of_not_dvd hpD]
    exact localEulerSeries_odd_of_not_dvd hn hD hpD hu hm hs

end LocalEulerEval

/-! ### Concrete positive witnesses -/

section ConcreteWitnesses

/-- Concrete witness for the unramified even-rank local Euler factor
(`n = 2`, `D = 3`, `p = 5`, `m = 1`): $L_{3, (1, 1)}^{(5)}(1; s) = 1 - 5^{1 - s}$ for
$\mathrm{Re}(s) > 3$. -/
theorem localEulerSeries_witness_even_unramified {s : ℂ} (hs : (3 : ℝ) < s.re) :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    localEulerSeries 3 (fun _ : Fin 2 ↦ (1 : ℤ)) 1 5 s = 1 - (5 : ℂ) ^ (1 - s) := by
  intro _
  have h := localEulerSeries_even_of_not_dvd (n := 2) ⟨1, rfl⟩ (D := 3) (p := 5) (by decide)
    (by decide) (u := fun _ ↦ 1) (fun _ ↦ isCoprime_one_left) (m := 1) one_ne_zero
    (by norm_num; exact hs)
  rw [h, padicValInt.one, zero_add, range_one, sum_singleton]
  simp only [Nat.cast_zero, mul_zero, Complex.cpow_zero, mul_one, Nat.cast_ofNat]
  congr 2; ring

/-- Concrete witness for the ramified odd-rank local Euler factor
(`n = 3`, `D = 3`, `p = 3`, `m = 1`): $L_{3, (1, 1, 1)}^{(3)}(1; s) = 1 - 3^{4 - s}$ for
$\mathrm{Re}(s) > 5$. -/
theorem localEulerSeries_witness_odd_ramified {s : ℂ} (hs : (5 : ℝ) < s.re) :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    localEulerSeries 3 (fun _ : Fin 3 ↦ (1 : ℤ)) 1 3 s = 1 - (3 : ℂ) ^ (4 - s) := by
  intro _
  have hsf3 : Squarefree (3 : ℕ) :=
    (Nat.prime_iff.mp (by decide : Nat.Prime 3)).irreducible.squarefree
  have h := localEulerSeries_odd_of_dvd (n := 3) ⟨1, rfl⟩ (D := 3) (p := 3) hsf3 (by decide)
    (dvd_refl 3) (u := fun _ ↦ 1) (fun _ ↦ isCoprime_one_left) (m := 1) one_ne_zero
    (by norm_num; exact hs)
  have hleg : legendreSym 3 (-1) = -1 := by
    rw [legendreSym.at_neg_one (by decide), ZMod.χ₄_nat_three_mod_four (by decide)]
  rw [h, padicValInt.one, diagLocalInv_const_one, hleg]
  simp only [pow_zero, Int.ediv_one, legendreSym.at_one, Int.cast_one, Int.cast_neg, one_mul,
    mul_one, show (3 : ℕ) / 2 = 1 from rfl, pow_one, Nat.cast_zero, zero_add, Nat.cast_ofNat]
  rw [show (3 / 2 : ℂ) * 3 - 1 / 2 - s = 4 - s by ring]; ring

end ConcreteWitnesses

end UnitaryShimura
