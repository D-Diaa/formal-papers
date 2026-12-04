module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Coprime.Lemmas

import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoBidegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Bivariate Truncated Geometric Polynomials for Rank-Two Hilbert Series

Pure `MvPolynomial (Fin 2) ℚ` combinatorics, pairwise relative primality (`isRelPrime_qPoly`),
leading-coefficient extraction under `MvPolynomial.finSuccEquiv`, and the universal
bidegree-`(2, 2)` coefficient bound (`coeff_two_two_prod_qPoly_le_five`) used by `RankTwoHilbert`.

## Main declarations

- `NicholsAlgebra.bidegMon`: `Fin 2 →₀ ℕ` exponent for bidegree `(a, b)`.
- `NicholsAlgebra.qPoly`: bivariate truncated geometric polynomial `∑ s < N, (X₀^x X₁^y)^s`.
- `NicholsAlgebra.isRelPrime_qPoly`: pairwise relative primality for distinct slopes.
- `NicholsAlgebra.coeff_two_two_prod_qPoly_le_five`: sharp `(2, 2)`-coefficient upper bound `≤ 5`.
-/

@[expose] public section

namespace NicholsAlgebra

/-! ### 1. Pure polynomial combinatorics and coprime divisibility in `MvPolynomial (Fin 2) ℚ` -/

/-- The `Fin 2 →₀ ℕ` monomial exponent corresponding to bidegree `(a, b)`. -/
noncomputable def bidegMon (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

theorem bidegMon_apply_zero (a b : ℕ) : bidegMon a b 0 = a := by
  simp [bidegMon]

theorem bidegMon_apply_one (a b : ℕ) : bidegMon a b 1 = b := by
  simp [bidegMon]

theorem eq_bidegMon (d : Fin 2 →₀ ℕ) : d = bidegMon (d 0) (d 1) := by
  ext i
  rcases fin2_eq_zero_or_one i with rfl | rfl
  · simp [bidegMon_apply_zero]
  · simp [bidegMon_apply_one]

private theorem bidegMon_inj {a₁ b₁ a₂ b₂ : ℕ} (h : bidegMon a₁ b₁ = bidegMon a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨by simpa [bidegMon_apply_zero] using congrFun (congrArg DFunLike.coe h) 0,
   by simpa [bidegMon_apply_one] using congrFun (congrArg DFunLike.coe h) 1⟩

private theorem bidegMon_add (a₁ b₁ a₂ b₂ : ℕ) :
    bidegMon a₁ b₁ + bidegMon a₂ b₂ = bidegMon (a₁ + a₂) (b₁ + b₂) := by
  ext i
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    simp [bidegMon_apply_zero, bidegMon_apply_one]

theorem bidegMon_zero_zero : bidegMon 0 0 = 0 := by
  simp [bidegMon]

theorem X_zero_pow_mul_X_one_pow (a b : ℕ) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ a * MvPolynomial.X 1 ^ b =
      MvPolynomial.monomial (bidegMon a b) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, bidegMon]

theorem coeff_X_zero_pow_mul_X_one_pow (a b c d : ℕ) :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ a * MvPolynomial.X 1 ^ b).coeff (bidegMon c d) =
      if a = c ∧ b = d then 1 else 0 := by
  rw [X_zero_pow_mul_X_one_pow, MvPolynomial.coeff_monomial]
  by_cases h : a = c ∧ b = d
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hne : bidegMon a b ≠ bidegMon c d := fun heq ↦ h (bidegMon_inj heq)
    simp [h, hne]

/-- The truncated geometric polynomial `∑ s < N, (X₀^x X₁^y)^s` in `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def qPoly (N x y : ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∑ s ∈ Finset.range N, (MvPolynomial.X 0 ^ x * MvPolynomial.X 1 ^ y) ^ s

theorem qPoly_def (N x y : ℕ) :
    qPoly N x y = ∑ s ∈ Finset.range N, (MvPolynomial.X 0 ^ x * MvPolynomial.X 1 ^ y) ^ s := rfl

private theorem qPoly_mul_sub_one (N x y : ℕ) :
    qPoly N x y * (MvPolynomial.X 0 ^ x * MvPolynomial.X 1 ^ y - 1) =
      MvPolynomial.X 0 ^ (x * N) * MvPolynomial.X 1 ^ (y * N) - 1 := by
  rw [qPoly, geom_sum_mul, mul_pow, ← pow_mul, ← pow_mul]

private theorem coeff_qPoly (N x y a b : ℕ) :
    (qPoly N x y).coeff (bidegMon a b) =
      ∑ s ∈ Finset.range N, if x * s = a ∧ y * s = b then (1 : ℚ) else 0 := by
  rw [qPoly, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, coeff_X_zero_pow_mul_X_one_pow]

private theorem coeff_qPoly_eq_ite {N x y a b : ℕ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    (qPoly N x y).coeff (bidegMon a b) =
      if ∃ s < N, x * s = a ∧ y * s = b then 1 else 0 := by
  rw [coeff_qPoly]
  split_ifs with h
  · obtain ⟨s₀, hs₀, hax, hby⟩ := h
    rw [Finset.sum_eq_single s₀]
    · simp [hax, hby]
    · intro s _ hsne
      have hnot : ¬ (x * s = a ∧ y * s = b) := by
        rintro ⟨ha, hb⟩
        rcases hxy with hx | hy
        · exact hsne (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx) (ha.trans hax.symm))
        · exact hsne (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hy) (hb.trans hby.symm))
      simp [hnot]
    · intro hnot; exact absurd (Finset.mem_range.mpr hs₀) hnot
  · refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hnot : ¬ (x * s = a ∧ y * s = b) := fun hh ↦ h ⟨s, Finset.mem_range.mp hs, hh⟩
    simp [hnot]

theorem eval_zero_qPoly {N x y : ℕ} (hN : 1 ≤ N) (hxy : x ≠ 0 ∨ y ≠ 0) :
    MvPolynomial.eval 0 (qPoly N x y) = 1 := by
  rw [qPoly, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro s _ hs0
    rw [map_pow, map_mul, map_pow, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_X]
    have hz : (0 : ℚ) ^ x * (0 : ℚ) ^ y = 0 := by
      rcases hxy with hx | hy
      · rw [zero_pow hx, zero_mul]
      · rw [zero_pow hy, mul_zero]
    rw [Pi.zero_apply, Pi.zero_apply, hz, zero_pow hs0]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

theorem qPoly_ne_zero {N x y : ℕ} (hN : 1 ≤ N) (hxy : x ≠ 0 ∨ y ≠ 0) :
    qPoly N x y ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval 0) h
  rw [eval_zero_qPoly hN hxy, map_zero] at this
  exact one_ne_zero this

theorem degreeOf_zero_qPoly {N x y : ℕ} (hN : 1 ≤ N) (hxy : x ≠ 0 ∨ y ≠ 0) :
    (qPoly N x y).degreeOf 0 = x * (N - 1) := by
  refine le_antisymm ?_ ?_
  · rw [qPoly]
    refine (MvPolynomial.degreeOf_sum_le 0 _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    have hsl : s ≤ N - 1 := by have := Finset.mem_range.mp hs; omega
    rw [mul_pow, ← pow_mul, ← pow_mul, X_zero_pow_mul_X_one_pow,
      MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero, bidegMon_apply_zero]
    exact Nat.mul_le_mul_left x hsl
  · have hmem : bidegMon (x * (N - 1)) (y * (N - 1)) ∈ (qPoly N x y).support := by
      rw [MvPolynomial.mem_support_iff, coeff_qPoly_eq_ite hxy]
      have hex : ∃ s < N, x * s = x * (N - 1) ∧ y * s = y * (N - 1) :=
        ⟨N - 1, by omega, rfl, rfl⟩
      simp only [hex, ↓reduceIte]; exact one_ne_zero
    simpa [bidegMon_apply_zero] using MvPolynomial.le_degreeOf_of_mem_support 0 hmem

theorem degreeOf_one_qPoly {N x y : ℕ} (hN : 1 ≤ N) (hxy : x ≠ 0 ∨ y ≠ 0) :
    (qPoly N x y).degreeOf 1 = y * (N - 1) := by
  refine le_antisymm ?_ ?_
  · rw [qPoly]
    refine (MvPolynomial.degreeOf_sum_le 1 _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    have hsl : s ≤ N - 1 := by have := Finset.mem_range.mp hs; omega
    rw [mul_pow, ← pow_mul, ← pow_mul, X_zero_pow_mul_X_one_pow,
      MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero, bidegMon_apply_one]
    exact Nat.mul_le_mul_left y hsl
  · have hmem : bidegMon (x * (N - 1)) (y * (N - 1)) ∈ (qPoly N x y).support := by
      rw [MvPolynomial.mem_support_iff, coeff_qPoly_eq_ite hxy]
      have hex : ∃ s < N, x * s = x * (N - 1) ∧ y * s = y * (N - 1) :=
        ⟨N - 1, by omega, rfl, rfl⟩
      simp only [hex, ↓reduceIte]; exact one_ne_zero
    simpa [bidegMon_apply_one] using MvPolynomial.le_degreeOf_of_mem_support 1 hmem

private theorem isUnit_of_degreeOf_eq_zero {P : MvPolynomial (Fin 2) ℚ} (hP : P ≠ 0)
    (h0 : P.degreeOf 0 = 0) (h1 : P.degreeOf 1 = 0) : IsUnit P := by
  have htot : P.totalDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun d hd ↦ ?_
    have hd0 : d 0 = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.le_degreeOf_of_mem_support 0 hd).trans h0.le)
    have hd1 : d 1 = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.le_degreeOf_of_mem_support 1 hd).trans h1.le)
    have hdz : d = 0 := by
      ext i
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [hd0, hd1]
    simp [hdz]
  have hP_C : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htot
  have hc : P.coeff 0 ≠ 0 := fun hc0 ↦ hP (by rw [hP_C, hc0, map_zero])
  rw [hP_C]
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

private theorem isUnit_of_dvd_binomial_of_lt {A₁ B₁ A₂ B₂ : ℕ} (hlt : B₁ * A₂ < A₁ * B₂)
    {P : MvPolynomial (Fin 2) ℚ}
    (h1 : P ∣ MvPolynomial.X 0 ^ A₁ * MvPolynomial.X 1 ^ B₁ - 1)
    (h2 : P ∣ MvPolynomial.X 0 ^ A₂ * MvPolynomial.X 1 ^ B₂ - 1) : IsUnit P := by
  have hA1 : 1 ≤ A₁ := by
    by_contra h; have h0 : A₁ = 0 := by omega
    rw [h0, zero_mul] at hlt; omega
  have hB2 : 1 ≤ B₂ := by
    by_contra h; have h0 : B₂ = 0 := by omega
    rw [h0, mul_zero] at hlt; omega
  let X0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  have hcop0 : IsCoprime X0 P := by
    obtain ⟨r, hr⟩ := h1
    refine ⟨X0 ^ (A₁ - 1) * X1 ^ B₁, -r, ?_⟩
    have hpow : X0 ^ (A₁ - 1) * X0 = X0 ^ A₁ := by rw [← pow_succ, Nat.sub_add_cancel hA1]
    calc (X0 ^ (A₁ - 1) * X1 ^ B₁) * X0 + (-r) * P
        = (X0 ^ (A₁ - 1) * X0) * X1 ^ B₁ - P * r := by ring
      _ = X0 ^ A₁ * X1 ^ B₁ - (X0 ^ A₁ * X1 ^ B₁ - 1) := by rw [hpow, ← hr]
      _ = 1 := by ring
  have hcop1 : IsCoprime X1 P := by
    obtain ⟨r, hr⟩ := h2
    refine ⟨X0 ^ A₂ * X1 ^ (B₂ - 1), -r, ?_⟩
    have hpow : X1 ^ (B₂ - 1) * X1 = X1 ^ B₂ := by rw [← pow_succ, Nat.sub_add_cancel hB2]
    calc (X0 ^ A₂ * X1 ^ (B₂ - 1)) * X1 + (-r) * P
        = X0 ^ A₂ * (X1 ^ (B₂ - 1) * X1) - P * r := by ring
      _ = X0 ^ A₂ * X1 ^ B₂ - (X0 ^ A₂ * X1 ^ B₂ - 1) := by rw [hpow, ← hr]
      _ = 1 := by ring
  set D := A₁ * B₂ - B₁ * A₂
  have hDpos : 0 < D := by omega
  have hdvd0 : P ∣ X0 ^ D - 1 := by
    have hp1 : P ∣ X0 ^ (A₁ * B₂) * X1 ^ (B₁ * B₂) - 1 := by
      have := h1.trans (sub_dvd_pow_sub_pow (X0 ^ A₁ * X1 ^ B₁) 1 B₂)
      rwa [one_pow, mul_pow, ← pow_mul, ← pow_mul] at this
    have hp2 : P ∣ X0 ^ (A₂ * B₁) * X1 ^ (B₂ * B₁) - 1 := by
      have := h2.trans (sub_dvd_pow_sub_pow (X0 ^ A₂ * X1 ^ B₂) 1 B₁)
      rwa [one_pow, mul_pow, ← pow_mul, ← pow_mul] at this
    have hdiff : P ∣ X0 ^ (A₂ * B₁) * X1 ^ (B₁ * B₂) * (X0 ^ D - 1) := by
      have hsub := dvd_sub hp1 hp2
      have hfac : (X0 ^ (A₁ * B₂) * X1 ^ (B₁ * B₂) - 1) -
          (X0 ^ (A₂ * B₁) * X1 ^ (B₂ * B₁) - 1) =
          X0 ^ (A₂ * B₁) * X1 ^ (B₁ * B₂) * (X0 ^ D - 1) := by
        have hadd : A₂ * B₁ + D = A₁ * B₂ := by
          have : A₂ * B₁ = B₁ * A₂ := mul_comm _ _
          omega
        rw [← hadd, pow_add, mul_comm B₂ B₁]; ring
      rwa [hfac] at hsub
    exact ((hcop0.pow_left (m := A₂ * B₁)).mul_left
      (hcop1.pow_left (m := B₁ * B₂))).symm.dvd_of_dvd_mul_left hdiff
  have hdvd1 : P ∣ X1 ^ D - 1 := by
    have hp1 : P ∣ X0 ^ (A₂ * A₁) * X1 ^ (B₂ * A₁) - 1 := by
      have := h2.trans (sub_dvd_pow_sub_pow (X0 ^ A₂ * X1 ^ B₂) 1 A₁)
      rwa [one_pow, mul_pow, ← pow_mul, ← pow_mul] at this
    have hp2 : P ∣ X0 ^ (A₁ * A₂) * X1 ^ (B₁ * A₂) - 1 := by
      have := h1.trans (sub_dvd_pow_sub_pow (X0 ^ A₁ * X1 ^ B₁) 1 A₂)
      rwa [one_pow, mul_pow, ← pow_mul, ← pow_mul] at this
    have hdiff : P ∣ X0 ^ (A₁ * A₂) * X1 ^ (B₁ * A₂) * (X1 ^ D - 1) := by
      have hsub := dvd_sub hp1 hp2
      have hfac : (X0 ^ (A₂ * A₁) * X1 ^ (B₂ * A₁) - 1) -
          (X0 ^ (A₁ * A₂) * X1 ^ (B₁ * A₂) - 1) =
          X0 ^ (A₁ * A₂) * X1 ^ (B₁ * A₂) * (X1 ^ D - 1) := by
        have hadd : B₁ * A₂ + D = B₂ * A₁ := by
          have : B₂ * A₁ = A₁ * B₂ := mul_comm _ _
          omega
        rw [← hadd, pow_add, mul_comm A₂ A₁]; ring
      rwa [hfac] at hsub
    exact ((hcop0.pow_left (m := A₁ * A₂)).mul_left
      (hcop1.pow_left (m := B₁ * A₂))).symm.dvd_of_dvd_mul_left hdiff
  have hX0_ne : X0 ^ D - 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (MvPolynomial.eval 0) h0
    simp [X0, zero_pow (Nat.ne_of_gt hDpos)] at hc
  have hX1_ne : X1 ^ D - 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (MvPolynomial.eval 0) h0
    simp [X1, zero_pow (Nat.ne_of_gt hDpos)] at hc
  obtain ⟨R₀, hR₀⟩ := hdvd0
  obtain ⟨R₁, hR₁⟩ := hdvd1
  have hP_ne : P ≠ 0 := fun h0 ↦ hX0_ne (by simp [hR₀, h0])
  have hR0_ne : R₀ ≠ 0 := fun h0 ↦ hX0_ne (by simp [hR₀, h0])
  have hR1_ne : R₁ ≠ 0 := fun h0 ↦ hX1_ne (by simp [hR₁, h0])
  have hdeg1 : P.degreeOf 1 = 0 := by
    have hle : (X0 ^ D - 1).degreeOf 1 = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine (MvPolynomial.degreeOf_sub_le 1 _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.degreeOf_X_pow_of_ne D (by decide : (1 : Fin 2) ≠ 0)]
      · rw [MvPolynomial.degreeOf_one]
    rw [hR₀, MvPolynomial.degreeOf_mul_eq hP_ne hR0_ne] at hle
    omega
  have hdeg0 : P.degreeOf 0 = 0 := by
    have hle : (X1 ^ D - 1).degreeOf 0 = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine (MvPolynomial.degreeOf_sub_le 0 _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.degreeOf_X_pow_of_ne D (by decide : (0 : Fin 2) ≠ 1)]
      · rw [MvPolynomial.degreeOf_one]
    rw [hR₁, MvPolynomial.degreeOf_mul_eq hP_ne hR1_ne] at hle
    omega
  exact isUnit_of_degreeOf_eq_zero hP_ne hdeg0 hdeg1

/-- Truncated geometric polynomials along distinct primitive directions are relatively prime. -/
theorem isRelPrime_qPoly {N₁ N₂ a₁ b₁ a₂ b₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    (hdet : a₁ * b₂ ≠ b₁ * a₂) : IsRelPrime (qPoly N₁ a₁ b₁) (qPoly N₂ a₂ b₂) := by
  intro P h1 h2
  have h1' : P ∣ MvPolynomial.X 0 ^ (a₁ * N₁) * MvPolynomial.X 1 ^ (b₁ * N₁) - 1 := by
    rw [← qPoly_mul_sub_one]; exact dvd_mul_of_dvd_left h1 _
  have h2' : P ∣ MvPolynomial.X 0 ^ (a₂ * N₂) * MvPolynomial.X 1 ^ (b₂ * N₂) - 1 := by
    rw [← qPoly_mul_sub_one]; exact dvd_mul_of_dvd_left h2 _
  have hdet' : (a₁ * N₁) * (b₂ * N₂) ≠ (b₁ * N₁) * (a₂ * N₂) := by
    intro h
    have heq : (a₁ * b₂) * (N₁ * N₂) = (b₁ * a₂) * (N₁ * N₂) := by linarith
    have hpos : 0 < N₁ * N₂ := Nat.mul_pos (by omega) (by omega)
    exact hdet (Nat.eq_of_mul_eq_mul_right hpos heq)
  rcases lt_or_gt_of_ne hdet' with hlt | hgt
  · exact isUnit_of_dvd_binomial_of_lt (by linarith) h2' h1'
  · exact isUnit_of_dvd_binomial_of_lt hgt h1' h2'

theorem finSuccEquiv_qPoly_leadingCoeff {N x y : ℕ} (hN : 1 ≤ N) (hx : 0 < x) :
    let E := MvPolynomial.finSuccEquiv ℚ 1
    (E (qPoly N x y)).natDegree = x * (N - 1) ∧
      (E (qPoly N x y)).leadingCoeff = MvPolynomial.X 0 ^ (y * (N - 1)) := by
  intro E
  have hdeg : (E (qPoly N x y)).natDegree = x * (N - 1) := by
    rw [MvPolynomial.natDegree_finSuccEquiv, degreeOf_zero_qPoly hN (Or.inl (by omega))]
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg]
  ext m
  have hm : m = Finsupp.single 0 (m 0) :=
    Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  rw [hm, MvPolynomial.finSuccEquiv_coeff_coeff]
  have hcons : Finsupp.cons (x * (N - 1)) (Finsupp.single (0 : Fin 1) (m 0)) =
      bidegMon (x * (N - 1)) (m 0) := by
    ext i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp [bidegMon_apply_zero]
    · rw [bidegMon_apply_one, show (1 : Fin 2) = Fin.succ 0 from rfl, Finsupp.cons_succ,
        Finsupp.single_eq_same]
  rw [hcons, coeff_qPoly_eq_ite (Or.inl (by omega)), MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial]
  have hiff : (∃ s < N, x * s = x * (N - 1) ∧ y * s = m 0) ↔
      Finsupp.single (0 : Fin 1) (y * (N - 1)) = Finsupp.single 0 (m 0) := by
    constructor
    · rintro ⟨s, _, hxs, hys⟩
      have hs : s = N - 1 := Nat.eq_of_mul_eq_mul_left hx hxs
      subst hs; rw [hys]
    · intro h
      have heq : y * (N - 1) = m 0 := by
        simpa using congrFun (congrArg DFunLike.coe h) 0
      exact ⟨N - 1, by omega, rfl, heq⟩
  exact if_congr hiff rfl rfl

theorem finSuccEquiv_qPoly_zero_one (N : ℕ) :
    MvPolynomial.finSuccEquiv ℚ 1 (qPoly N 0 1) =
      Polynomial.C (∑ s ∈ Finset.range N, (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ s) := by
  rw [qPoly, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [pow_zero, one_mul, pow_one, map_pow,
    show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl, MvPolynomial.finSuccEquiv_X_succ,
    ← map_pow]

/-! ### 2. Monotonicity and the universal combinatorial `(2, 2)` bound `≤ 5` -/

private def nonnegCoeffs (f : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ d : Fin 2 →₀ ℕ, 0 ≤ f.coeff d

private def coeffLeOnBox (f g : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ a b : ℕ, a ≤ 2 → b ≤ 2 → f.coeff (bidegMon a b) ≤ g.coeff (bidegMon a b)

private theorem nonnegCoeffs_one : nonnegCoeffs 1 := by
  intro d
  rw [MvPolynomial.coeff_one]
  split_ifs <;> norm_num

private theorem nonnegCoeffs_qPoly (N x y : ℕ) : nonnegCoeffs (qPoly N x y) := by
  intro d
  rw [eq_bidegMon d, coeff_qPoly]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private theorem nonnegCoeffs_mul {f g : MvPolynomial (Fin 2) ℚ}
    (hf : nonnegCoeffs f) (hg : nonnegCoeffs g) : nonnegCoeffs (f * g) := by
  intro d
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

private theorem nonnegCoeffs_prod {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℚ) (hf : ∀ i ∈ s, nonnegCoeffs (f i)) :
    nonnegCoeffs (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nonnegCoeffs_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact nonnegCoeffs_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem coeffLeOnBox_refl (f : MvPolynomial (Fin 2) ℚ) : coeffLeOnBox f f :=
  fun _ _ _ _ ↦ le_rfl

private theorem coeffLeOnBox_mul {f₁ f₂ g₁ g₂ : MvPolynomial (Fin 2) ℚ}
    (_hf₁ : nonnegCoeffs f₁) (hf₂ : nonnegCoeffs f₂)
    (hg₁ : nonnegCoeffs g₁) (_hg₂ : nonnegCoeffs g₂)
    (h1 : coeffLeOnBox f₁ g₁) (h2 : coeffLeOnBox f₂ g₂) :
    coeffLeOnBox (f₁ * f₂) (g₁ * g₂) := by
  intro a b ha hb
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hp
  have hp0 : p.1 0 + p.2 0 = a := by
    simpa [bidegMon_apply_zero] using congrFun (congrArg DFunLike.coe hsum) 0
  have hp1 : p.1 1 + p.2 1 = b := by
    simpa [bidegMon_apply_one] using congrFun (congrArg DFunLike.coe hsum) 1
  have h1p : f₁.coeff p.1 ≤ g₁.coeff p.1 := by
    rw [eq_bidegMon p.1]; exact h1 (p.1 0) (p.1 1) (by omega) (by omega)
  have h2p : f₂.coeff p.2 ≤ g₂.coeff p.2 := by
    rw [eq_bidegMon p.2]; exact h2 (p.2 0) (p.2 1) (by omega) (by omega)
  exact mul_le_mul h1p h2p (hf₂ p.2) (hg₁ p.1)

private theorem coeffLeOnBox_qPoly_le_one {N x y : ℕ} (hbig : 2 < x ∨ 2 < y) :
    coeffLeOnBox (qPoly N x y) 1 := by
  intro a b ha hb
  rw [coeff_qPoly_eq_ite (by omega), MvPolynomial.coeff_one]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    obtain ⟨s, _, hxs, hys⟩ := h1
    have hs0 : s = 0 := by
      by_contra hne
      have hge1 : 1 ≤ s := Nat.pos_of_ne_zero hne
      rcases hbig with hx | hy
      · have : 2 < x * s := lt_of_lt_of_le hx (Nat.le_mul_of_pos_right x hge1); omega
      · have : 2 < y * s := lt_of_lt_of_le hy (Nat.le_mul_of_pos_right y hge1); omega
    subst hs0
    simp only [mul_zero] at hxs hys
    exact h2 (by rw [← hxs, ← hys, bidegMon_zero_zero])
  · norm_num
  · exact le_rfl

private theorem coeffLeOnBox_qPoly_le_three {N x y : ℕ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    coeffLeOnBox (qPoly N x y) (qPoly 3 x y) := by
  intro a b ha hb
  rw [coeff_qPoly_eq_ite hxy, coeff_qPoly_eq_ite hxy]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    obtain ⟨s, _, hxs, hys⟩ := h1
    have hs3 : s < 3 := by
      by_contra hge
      have h3 : 3 ≤ s := by omega
      rcases hxy with hx | hy
      · have : 3 ≤ x * s := le_trans h3 (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero hx)); omega
      · have : 3 ≤ y * s := le_trans h3 (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero hy)); omega
    exact h2 ⟨s, hs3, hxs, hys⟩
  · norm_num
  · exact le_rfl

private theorem coeffLeOnBox_one_le_qPoly {N x y : ℕ} (hN : 1 ≤ N) (hxy : x ≠ 0 ∨ y ≠ 0) :
    coeffLeOnBox 1 (qPoly N x y) := by
  intro a b _ _
  rw [MvPolynomial.coeff_one, coeff_qPoly_eq_ite hxy]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    have hab := bidegMon_inj (h1.symm.trans bidegMon_zero_zero.symm)
    exact h2 ⟨0, by omega, by simp [hab.1], by simp [hab.2]⟩
  · norm_num
  · exact le_rfl

private theorem coeff_two_two_five_factor_bound :
    (qPoly 3 1 0 * qPoly 3 0 1 * qPoly 3 1 1 * qPoly 3 2 1 * qPoly 3 1 2).coeff
      (bidegMon 2 2) = 5 := by
  have hexpand :
      qPoly 3 1 0 * qPoly 3 0 1 * qPoly 3 1 1 * qPoly 3 2 1 * qPoly 3 1 2 =
        ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, ∑ c ∈ Finset.range 3,
          ∑ d ∈ Finset.range 3, ∑ e ∈ Finset.range 3,
            (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (a + c + 2 * d + e) *
              MvPolynomial.X 1 ^ (b + c + d + 2 * e) := by
    rw [qPoly, qPoly, qPoly, qPoly, qPoly, mul_assoc, mul_assoc, mul_assoc]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
        Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [mul_pow, ← pow_mul, pow_zero, one_mul, mul_one]
    have hpow0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (a + c + 2 * d + e) =
        MvPolynomial.X 0 ^ a * MvPolynomial.X 0 ^ c * MvPolynomial.X 0 ^ (2 * d) *
          MvPolynomial.X 0 ^ e := by simp only [pow_add]
    have hpow1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (b + c + d + 2 * e) =
        MvPolynomial.X 1 ^ b * MvPolynomial.X 1 ^ c * MvPolynomial.X 1 ^ d *
          MvPolynomial.X 1 ^ (2 * e) := by simp only [pow_add]
    rw [hpow0, hpow1]; ring
  rw [hexpand]
  simp only [MvPolynomial.coeff_sum, coeff_X_zero_pow_mul_X_one_pow]
  have hnat : (∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, ∑ c ∈ Finset.range 3,
      ∑ d ∈ Finset.range 3, ∑ e ∈ Finset.range 3,
        if a + c + 2 * d + e = 2 ∧ b + c + d + 2 * e = 2 then (1 : ℕ) else 0) = 5 := by
    decide
  have hcast := congrArg (Nat.cast (R := ℚ)) hnat
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using hcast

/-- The `(2, 2)`-coefficient of any product of distinct-direction `qPoly` factors is at most `5`. -/
theorem coeff_two_two_prod_qPoly_le_five {L : ℕ} (N x y : ℕ → ℕ)
    (hcop : ∀ k < L + 1, Nat.Coprime (x k) (y k))
    (hinj : ∀ j k, j < L + 1 → k < L + 1 → x j = x k → y j = y k → j = k) :
    (∏ k ∈ Finset.range (L + 1), qPoly (N k) (x k) (y k)).coeff (bidegMon 2 2) ≤ 5 := by
  classical
  let S₅ : Finset (ℕ × ℕ) := {(1, 0), (0, 1), (1, 1), (2, 1), (1, 2)}
  let sSmall : Finset ℕ := (Finset.range (L + 1)).filter fun k ↦ x k ≤ 2 ∧ y k ≤ 2
  let sBig : Finset ℕ := (Finset.range (L + 1)).filter fun k ↦ ¬ (x k ≤ 2 ∧ y k ≤ 2)
  have hsplit : (∏ k ∈ Finset.range (L + 1), qPoly (N k) (x k) (y k)) =
      (∏ k ∈ sSmall, qPoly (N k) (x k) (y k)) * (∏ k ∈ sBig, qPoly (N k) (x k) (y k)) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hbig_le : coeffLeOnBox (∏ k ∈ sBig, qPoly (N k) (x k) (y k)) 1 := by
    have hgen : ∀ s : Finset ℕ, (∀ k ∈ s, 2 < x k ∨ 2 < y k) →
        coeffLeOnBox (∏ k ∈ s, qPoly (N k) (x k) (y k)) 1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _; simpa using coeffLeOnBox_refl 1
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, ← mul_one (1 : MvPolynomial (Fin 2) ℚ)]
        exact coeffLeOnBox_mul (nonnegCoeffs_qPoly _ _ _)
          (nonnegCoeffs_prod s _ fun _ _ ↦ nonnegCoeffs_qPoly _ _ _)
          nonnegCoeffs_one nonnegCoeffs_one
          (coeffLeOnBox_qPoly_le_one (hs a (Finset.mem_insert_self a s)))
          (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
    exact hgen sBig fun k hk ↦ by
      have hnot := (Finset.mem_filter.mp hk).2; omega
  let T : Finset (ℕ × ℕ) := sSmall.image fun k ↦ (x k, y k)
  have hT_sub : T ⊆ S₅ := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hkr, hle⟩ := Finset.mem_filter.mp hk
    have hc := hcop k (Finset.mem_range.mp hkr)
    rcases hle with ⟨hx2, hy2⟩
    interval_cases hx : x k <;> interval_cases hy : y k <;>
      simp [Nat.Coprime, S₅] at hc ⊢
  have hsmall_le_T : coeffLeOnBox (∏ k ∈ sSmall, qPoly (N k) (x k) (y k))
      (∏ v ∈ T, qPoly 3 v.1 v.2) := by
    have hprod_eq : (∏ v ∈ T, qPoly 3 v.1 v.2) = ∏ k ∈ sSmall, qPoly 3 (x k) (y k) := by
      rw [Finset.prod_image]
      intro j hj k hk hjk
      exact hinj j k (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
        (congrArg Prod.fst hjk) (congrArg Prod.snd hjk)
    rw [hprod_eq]
    have hgen : ∀ s : Finset ℕ, (∀ k ∈ s, x k ≠ 0 ∨ y k ≠ 0) →
        coeffLeOnBox (∏ k ∈ s, qPoly (N k) (x k) (y k))
          (∏ k ∈ s, qPoly 3 (x k) (y k)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _; simpa using coeffLeOnBox_refl 1
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact coeffLeOnBox_mul (nonnegCoeffs_qPoly _ _ _)
          (nonnegCoeffs_prod s _ fun _ _ ↦ nonnegCoeffs_qPoly _ _ _)
          (nonnegCoeffs_qPoly _ _ _)
          (nonnegCoeffs_prod s _ fun _ _ ↦ nonnegCoeffs_qPoly _ _ _)
          (coeffLeOnBox_qPoly_le_three (hs a (Finset.mem_insert_self a s)))
          (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
    exact hgen sSmall fun k hk ↦ by
      have hc := hcop k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      by_contra h0; push Not at h0
      rw [h0.1, h0.2] at hc; exact absurd hc (by decide)
  have hT_le_S5 : coeffLeOnBox (∏ v ∈ T, qPoly 3 v.1 v.2) (∏ v ∈ S₅, qPoly 3 v.1 v.2) := by
    have hdecomp : (∏ v ∈ S₅, qPoly 3 v.1 v.2) =
        (∏ v ∈ T, qPoly 3 v.1 v.2) * (∏ v ∈ S₅ \ T, qPoly 3 v.1 v.2) := by
      rw [mul_comm, Finset.prod_sdiff hT_sub]
    have hcompl : coeffLeOnBox 1 (∏ v ∈ S₅ \ T, qPoly 3 v.1 v.2) := by
      have hgen : ∀ s : Finset (ℕ × ℕ), (∀ v ∈ s, v.1 ≠ 0 ∨ v.2 ≠ 0) →
          coeffLeOnBox 1 (∏ v ∈ s, qPoly 3 v.1 v.2) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => intro _; simpa using coeffLeOnBox_refl 1
        | insert a s ha ih =>
          intro hs
          rw [Finset.prod_insert ha, ← mul_one (1 : MvPolynomial (Fin 2) ℚ)]
          exact coeffLeOnBox_mul nonnegCoeffs_one nonnegCoeffs_one
            (nonnegCoeffs_qPoly _ _ _)
            (nonnegCoeffs_prod s _ fun _ _ ↦ nonnegCoeffs_qPoly _ _ _)
            (coeffLeOnBox_one_le_qPoly (by omega) (hs a (Finset.mem_insert_self a s)))
            (ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv))
      exact hgen (S₅ \ T) fun v hv ↦ by
        have hv5 := (Finset.mem_sdiff.mp hv).1
        simp only [S₅, Finset.mem_insert, Finset.mem_singleton] at hv5
        rcases hv5 with rfl | rfl | rfl | rfl | rfl <;> decide
    have hmul : coeffLeOnBox ((∏ v ∈ T, qPoly 3 v.1 v.2) * 1)
        ((∏ v ∈ T, qPoly 3 v.1 v.2) * ∏ v ∈ S₅ \ T, qPoly 3 v.1 v.2) :=
      coeffLeOnBox_mul
        (nonnegCoeffs_prod T _ fun _ _ ↦ nonnegCoeffs_qPoly _ _ _) nonnegCoeffs_one
        (nonnegCoeffs_prod T _ fun _ _ ↦ nonnegCoeffs_qPoly _ _ _)
        (nonnegCoeffs_prod (S₅ \ T) _ fun _ _ ↦ nonnegCoeffs_qPoly _ _ _)
        (coeffLeOnBox_refl _) hcompl
    rw [mul_one, ← hdecomp] at hmul
    exact hmul
  have hall : coeffLeOnBox (∏ k ∈ Finset.range (L + 1), qPoly (N k) (x k) (y k))
      (∏ v ∈ S₅, qPoly 3 v.1 v.2) := by
    rw [hsplit]
    have h1 := coeffLeOnBox_mul
      (nonnegCoeffs_prod sSmall _ fun _ _ ↦ nonnegCoeffs_qPoly _ _ _)
      (nonnegCoeffs_prod sBig _ fun _ _ ↦ nonnegCoeffs_qPoly _ _ _)
      (nonnegCoeffs_prod T _ fun _ _ ↦ nonnegCoeffs_qPoly _ _ _)
      nonnegCoeffs_one hsmall_le_T hbig_le
    rw [mul_one] at h1
    exact fun a b ha hb ↦ (h1 a b ha hb).trans (hT_le_S5 a b ha hb)
  have hS5_prod : (∏ v ∈ S₅, qPoly 3 v.1 v.2) =
      qPoly 3 1 0 * qPoly 3 0 1 * qPoly 3 1 1 * qPoly 3 2 1 * qPoly 3 1 2 := by
    simp only [S₅]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  calc (∏ k ∈ Finset.range (L + 1), qPoly (N k) (x k) (y k)).coeff (bidegMon 2 2)
      ≤ (∏ v ∈ S₅, qPoly 3 v.1 v.2).coeff (bidegMon 2 2) := hall 2 2 le_rfl le_rfl
    _ = 5 := by rw [hS5_prod, coeff_two_two_five_factor_bound]


end NicholsAlgebra
