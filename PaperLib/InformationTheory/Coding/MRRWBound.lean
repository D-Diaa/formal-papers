module

public import PaperLib.InformationTheory.Coding.AsymptoticElias

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Krawtchouk Three-Term Recurrence, Hadamard Positivity, and the First MRRW Bound

This module establishes the three-term recurrence and Hadamard-product character-positivity
inequalities for $q$-ary Krawtchouk polynomials, proves the finite-length Christoffel--Darboux
linear programming bound on $A_q(n, d)$ via the finite Dirichlet shift identity and a strictly
positive trigonometric test vector, and derives the first $q$-ary
McEliece--Rodemich--Rumsey--Welch (MRRW) asymptotic rate bound under standard Lean axioms.

## Main declarations

* `InformationTheory.krawtchouk_zero_right`, `InformationTheory.krawtchouk_one`,
  `InformationTheory.krawtchouk_three_term`,
  `InformationTheory.sum_krawtchouk_mul_krawtchouk_nonneg`,
  `InformationTheory.hammingSphereVolume_mul_sq_le_sum_krawtchouk_sq`,
  `InformationTheory.maxHammingCodeCard_mrrw_le`.
* `InformationTheory.mrrwWeight`, `InformationTheory.mrrwWeight_def`,
  `InformationTheory.mrrwRateBound`, `InformationTheory.mrrwRateBound_def`,
  `InformationTheory.mrrwWeight_zero`, `InformationTheory.mrrwWeight_one_sub_inv`,
  `InformationTheory.mrrwRateBound_zero`, `InformationTheory.mrrwRateBound_one_sub_inv`,
  `InformationTheory.asymptoticHammingRate_zero_eq_mrrwRateBound`,
  `InformationTheory.asymptoticHammingRate_one_sub_inv_eq_mrrwRateBound`,
  `InformationTheory.mrrwRateBound_lt_asymptoticHammingRate_neg_one`,
  `InformationTheory.asymptoticHammingRate_le_mrrw`,
  `InformationTheory.asymptoticHammingRate_le_mrrw_of_le`.
-/

@[expose] public section

namespace InformationTheory

open Filter Finset Polynomial Set TauCeti
open scoped Topology

section FirstMRRWBound

private lemma isBoundedUnder_ge_hammingRateSeq {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ Real.logb q (maxHammingCodeCard q n ⌊δ * n⌋₊) / (n : ℝ)) := by
  refine ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hA1 : (1 : ℝ) ≤ maxHammingCodeCard q n ⌊δ * n⌋₊ := by
    exact_mod_cast maxHammingCodeCard_pos (by omega) n ⌊δ * n⌋₊
  exact div_nonneg (Real.logb_nonneg hq1 hA1) (Nat.cast_nonneg n)

private lemma tendsto_floor_mul_div_aux {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun n : ℕ ↦ ((⌊ρ * (n : ℝ)⌋₊ : ℕ) : ℝ) / (n : ℝ)) atTop (nhds ρ) := by
  have hlo : Tendsto (fun n : ℕ ↦ ρ - 1 / (n : ℝ)) atTop (nhds ρ) := by
    simpa using (tendsto_const_nhds (x := ρ)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    rw [le_div_iff₀ hn0, show (ρ - 1 / (n : ℝ)) * (n : ℝ) = ρ * (n : ℝ) - 1 by
      field_simp [hn0.ne']]
    linarith [Nat.lt_floor_add_one (ρ * (n : ℝ))]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    exact (div_le_iff₀ hn0).mpr (Nat.floor_le (mul_nonneg hρ hn0.le))

/-- At argument `x = 0`, `krawtchouk q n k 0 = hammingSphereVolume q n k` whenever `1 ≤ q`. -/
theorem krawtchouk_zero_right {q : ℕ} (hq : 1 ≤ q) (n k : ℕ) :
    krawtchouk q n k 0 = (hammingSphereVolume q n k : ℤ) := by
  rw [krawtchouk_def, Finset.sum_eq_single 0]
  · simp [hammingSphereVolume_def, Nat.cast_sub hq, mul_comm]
  · intro a _ ha0; rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ha0)]; simp
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hmem

/-- Degree-`1` evaluation of `TauCeti.krawtchouk`: for `i ≤ n`,
`krawtchouk q n 1 i = (q - 1) * n - q * i`. -/
theorem krawtchouk_one {q n i : ℕ} (hi : i ≤ n) :
    krawtchouk q n 1 i = ((q : ℤ) - 1) * (n : ℤ) - (q : ℤ) * (i : ℤ) := by
  rw [krawtchouk_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_mul, Nat.sub_zero, pow_one, Nat.choose_zero_right, Nat.cast_one,
    Nat.choose_one_right, Nat.sub_self, mul_one]
  rw [Nat.cast_sub hi]; ring

private lemma one_add_C_mul_X_mul_derivative_pow (c : ℤ) (k : ℕ) :
    (1 + C c * (X : Polynomial ℤ)) *
        Polynomial.derivative ((1 + C c * (X : Polynomial ℤ)) ^ k) =
      C (c * (k : ℤ)) * (1 + C c * (X : Polynomial ℤ)) ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_one,
      Polynomial.derivative_C_mul_X, zero_add, Nat.add_sub_cancel, pow_succ]
    simp only [map_mul]; ring

private lemma one_sub_X_mul_derivative_pow (k : ℕ) :
    (1 - (X : Polynomial ℤ)) * Polynomial.derivative ((1 - (X : Polynomial ℤ)) ^ k) =
      -C (k : ℤ) * (1 - (X : Polynomial ℤ)) ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, mul_neg_one, Nat.add_sub_cancel, pow_succ]
    push_cast; ring

/-- **Three-term recurrence for $q$-ary Krawtchouk polynomials**: for `i ≤ n` and every
degree `m + 1` (`m : ℕ`),
`K_1(i) K_{m+1}(i) = (m + 2) K_{m+2}(i) + (q - 2) (m + 1) K_{m+1}(i) + (q - 1) (n - m) K_m(i)`. -/
theorem krawtchouk_three_term {q n i : ℕ} (hi : i ≤ n) (m : ℕ) :
    krawtchouk q n 1 i * krawtchouk q n (m + 1) i =
      ((m : ℤ) + 2) * krawtchouk q n (m + 2) i +
        ((q : ℤ) - 2) * ((m : ℤ) + 1) * krawtchouk q n (m + 1) i +
        ((q : ℤ) - 1) * ((n : ℤ) - (m : ℤ)) * krawtchouk q n m i := by
  set c : ℤ := (q : ℤ) - 1
  let A : Polynomial ℤ := (1 + C c * X) ^ (n - i)
  let B : Polynomial ℤ := (1 - X) ^ i
  let G : Polynomial ℤ := A * B
  have hGcoeff (k : ℕ) : G.coeff k = krawtchouk q n k i := by
    have hq_poly : (q - 1 : Polynomial ℤ) = C c := by dsimp [c]; simp
    simpa [G, A, B, hq_poly] using coeff_krawtchouk_generating q n k i
  have hode :
      (1 + C ((q : ℤ) - 2) * X - C c * X ^ 2) * Polynomial.derivative G =
        (C (c * (n : ℤ) - (q : ℤ) * (i : ℤ)) - C (c * (n : ℤ)) * X) * G := by
    have hfac : (1 + C ((q : ℤ) - 2) * X - C c * (X : Polynomial ℤ) ^ 2) =
        (1 + C c * X) * (1 - X) := by
      have hc1 : C ((q : ℤ) - 2) = C c - 1 := by
        dsimp [c]; rw [show (q : ℤ) - 2 = ((q : ℤ) - 1) - 1 by ring, map_sub, map_one]
      rw [hc1]; ring
    have hderiv : Polynomial.derivative G =
        Polynomial.derivative A * B + A * Polynomial.derivative B := by
      simp [G, Polynomial.derivative_mul]
    rw [hfac, hderiv]
    calc (1 + C c * X) * (1 - X) * (Polynomial.derivative A * B + A * Polynomial.derivative B)
        = (1 - X) * ((1 + C c * X) * Polynomial.derivative A) * B +
            (1 + C c * X) * A * ((1 - X) * Polynomial.derivative B) := by ring
      _ = (1 - X) * (C (c * ((n - i : ℕ) : ℤ)) * A) * B +
            (1 + C c * X) * A * (-C (i : ℤ) * B) := by
          rw [one_add_C_mul_X_mul_derivative_pow c (n - i), one_sub_X_mul_derivative_pow i]
      _ = (C (c * (n : ℤ) - (q : ℤ) * (i : ℤ)) - C (c * (n : ℤ)) * X) * G := by
          have hcq : C (q : ℤ) = C c + 1 := by dsimp [c]; rw [map_sub, map_one, sub_add_cancel]
          rw [Nat.cast_sub hi, show G = A * B from rfl]
          simp only [map_sub, map_mul, hcq]; ring
  have hc_eq := congrArg (fun P : Polynomial ℤ ↦ P.coeff (m + 1)) hode
  have hLHS :
      ((1 + C ((q : ℤ) - 2) * X - C c * X ^ 2) * Polynomial.derivative G).coeff (m + 1) =
        ((m : ℤ) + 2) * krawtchouk q n (m + 2) i +
          ((q : ℤ) - 2) * ((m : ℤ) + 1) * krawtchouk q n (m + 1) i -
          c * (m : ℤ) * krawtchouk q n m i := by
    rw [sub_mul, add_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_derivative, hGcoeff (m + 2)]
    have hterm2 : (C ((q : ℤ) - 2) * X * Polynomial.derivative G).coeff (m + 1) =
        ((q : ℤ) - 2) * ((m : ℤ) + 1) * krawtchouk q n (m + 1) i := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_derivative, hGcoeff (m + 1)]
      ring
    have hterm3 : (C c * X ^ 2 * Polynomial.derivative G).coeff (m + 1) =
        c * (m : ℤ) * krawtchouk q n m i := by
      rw [mul_assoc, Polynomial.coeff_C_mul]
      rcases m with _ | l
      · simp [sq, mul_assoc, Polynomial.coeff_X_mul]
      · rw [show l + 1 + 1 = l + 2 from rfl, Polynomial.coeff_X_pow_mul,
          Polynomial.coeff_derivative, hGcoeff (l + 1)]
        push_cast; ring
    rw [hterm2, hterm3]; push_cast; ring
  have hRHS :
      ((C (c * (n : ℤ) - (q : ℤ) * (i : ℤ)) - C (c * (n : ℤ)) * X) * G).coeff (m + 1) =
        (c * (n : ℤ) - (q : ℤ) * (i : ℤ)) * krawtchouk q n (m + 1) i -
          c * (n : ℤ) * krawtchouk q n m i := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hGcoeff (m + 1), hGcoeff m]
  rw [hLHS, hRHS] at hc_eq; rw [krawtchouk_one hi]; dsimp [c] at hc_eq; linarith

private lemma sum_krawtchouk_mul_krawtchouk_eq_sum_norm_sq {q n : ℕ} [NeZero q]
    {ψ : AddChar (ZMod q) ℂ} (hψ : ψ.IsPrimitive) (hψ_norm : ∀ a : ZMod q, ‖ψ a‖ = 1)
    (B : Finset (Fin n → ZMod q)) (j k : ℕ) :
    (∑ x ∈ B, ∑ y ∈ B,
        (krawtchouk q n j (hammingDist x y) : ℝ) *
          (krawtchouk q n k (hammingDist x y) : ℝ)) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod q ↦ hammingNorm u = j),
        ∑ v ∈ Finset.univ.filter (fun v : Fin n → ZMod q ↦ hammingNorm v = k),
          ‖∑ x ∈ B, ψ (x ⬝ᵥ u) * star (ψ (x ⬝ᵥ v))‖ ^ 2 := by
  have hψ_mul_star (a : ZMod q) : ψ a * star (ψ a) = 1 := by
    rw [Complex.star_def, RCLike.mul_conj, hψ_norm a]; simp
  have hψ_neg (a : ZMod q) : ψ (-a) = star (ψ a) := by
    have h1 : ψ a * ψ (-a) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    calc ψ (-a) = (ψ a * star (ψ a)) * ψ (-a) := by rw [hψ_mul_star, one_mul]
      _ = star (ψ a) * (ψ a * ψ (-a)) := by ring
      _ = star (ψ a) := by rw [h1, mul_one]
  have hψ_sub (a b : ZMod q) : ψ (a - b) = ψ a * star (ψ b) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, hψ_neg]
  have hnorm_sub (x y : Fin n → ZMod q) : hammingNorm (x - y) = hammingDist x y := by
    simp [hammingNorm, hammingDist, sub_eq_zero]
  let Sj : Finset (Fin n → ZMod q) := Finset.univ.filter fun u ↦ hammingNorm u = j
  let Sk : Finset (Fin n → ZMod q) := Finset.univ.filter fun v ↦ hammingNorm v = k
  have hchar (x y : Fin n → ZMod q) (m : ℕ) :
      (∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod q ↦ hammingNorm w = m),
          ψ (x ⬝ᵥ w) * star (ψ (y ⬝ᵥ w))) =
        (krawtchouk q n m (hammingDist x y) : ℂ) := by
    have h := sum_hammingNorm_eq_addChar_dotProduct (ι := Fin n) hψ (x - y) m
    rw [ZMod.card, Fintype.card_fin, hnorm_sub] at h; rw [← h]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hdot : (x - y) ⬝ᵥ w = x ⬝ᵥ w - y ⬝ᵥ w := by
      simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [hdot, hψ_sub]
  have hchar_star (x y : Fin n → ZMod q) (m : ℕ) :
      (∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod q ↦ hammingNorm w = m),
          star (ψ (x ⬝ᵥ w)) * ψ (y ⬝ᵥ w)) =
        (krawtchouk q n m (hammingDist x y) : ℂ) := by
    simpa [map_sum, map_mul] using congrArg star (hchar x y m)
  have hC_eq :
      (∑ x ∈ B, ∑ y ∈ B,
          (krawtchouk q n j (hammingDist x y) : ℂ) *
            (krawtchouk q n k (hammingDist x y) : ℂ)) =
        ∑ u ∈ Sj, ∑ v ∈ Sk,
          (∑ x ∈ B, ψ (x ⬝ᵥ u) * star (ψ (x ⬝ᵥ v))) *
            star (∑ y ∈ B, ψ (y ⬝ᵥ u) * star (ψ (y ⬝ᵥ v))) := by
    calc (∑ x ∈ B, ∑ y ∈ B,
            (krawtchouk q n j (hammingDist x y) : ℂ) *
              (krawtchouk q n k (hammingDist x y) : ℂ))
        = ∑ x ∈ B, ∑ y ∈ B,
            (∑ u ∈ Sj, ψ (x ⬝ᵥ u) * star (ψ (y ⬝ᵥ u))) *
              (∑ v ∈ Sk, star (ψ (x ⬝ᵥ v)) * ψ (y ⬝ᵥ v)) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hchar x y j, hchar_star x y k]
      _ = ∑ x ∈ B, ∑ y ∈ B, ∑ u ∈ Sj, ∑ v ∈ Sk,
            (ψ (x ⬝ᵥ u) * star (ψ (x ⬝ᵥ v))) * (star (ψ (y ⬝ᵥ u)) * ψ (y ⬝ᵥ v)) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = ∑ u ∈ Sj, ∑ v ∈ Sk, ∑ x ∈ B, ∑ y ∈ B,
            (ψ (x ⬝ᵥ u) * star (ψ (x ⬝ᵥ v))) * (star (ψ (y ⬝ᵥ u)) * ψ (y ⬝ᵥ v)) := by
          simp_rw [Finset.sum_comm (s := B) (t := Sj)]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp_rw [Finset.sum_comm (s := B) (t := Sk)]
      _ = ∑ u ∈ Sj, ∑ v ∈ Sk,
            (∑ x ∈ B, ψ (x ⬝ᵥ u) * star (ψ (x ⬝ᵥ v))) *
              star (∑ y ∈ B, ψ (y ⬝ᵥ u) * star (ψ (y ⬝ᵥ v))) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by simp
  have hre := congrArg Complex.re hC_eq
  have hre_lhs :
      (∑ x ∈ B, ∑ y ∈ B,
          (krawtchouk q n j (hammingDist x y) : ℂ) *
            (krawtchouk q n k (hammingDist x y) : ℂ)).re =
        ∑ x ∈ B, ∑ y ∈ B,
          (krawtchouk q n j (hammingDist x y) : ℝ) *
            (krawtchouk q n k (hammingDist x y) : ℝ) := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      mul_zero, sub_zero]
  have hre_rhs :
      (∑ u ∈ Sj, ∑ v ∈ Sk,
          (∑ x ∈ B, ψ (x ⬝ᵥ u) * star (ψ (x ⬝ᵥ v))) *
            star (∑ y ∈ B, ψ (y ⬝ᵥ u) * star (ψ (y ⬝ᵥ v)))).re =
        ∑ u ∈ Sj, ∑ v ∈ Sk,
          ‖∑ x ∈ B, ψ (x ⬝ᵥ u) * star (ψ (x ⬝ᵥ v))‖ ^ 2 := by
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Complex.star_def, RCLike.mul_conj]; norm_cast
  exact hre_lhs.symm.trans (hre.trans hre_rhs)

/-- **Hadamard-product Krawtchouk positivity**: for `1 ≤ q`, any code `C ⊆ Fin n → Fin q`, and any
degrees `j, k : ℕ`,
`0 ≤ ∑ x ∈ C, ∑ y ∈ C, K_j(d_{\mathrm{H}}(x, y)) K_k(d_{\mathrm{H}}(x, y))`. -/
theorem sum_krawtchouk_mul_krawtchouk_nonneg {q n : ℕ} (hq : 1 ≤ q)
    (C : Finset (Fin n → Fin q)) (j k : ℕ) :
    (0 : ℝ) ≤ ∑ x ∈ C, ∑ y ∈ C,
      (krawtchouk q n j (hammingDist x y) : ℝ) *
        (krawtchouk q n k (hammingDist x y) : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  let e : Fin q ≃ ZMod q := Fintype.equivOfCardEq (by simp)
  let Φ : (Fin n → Fin q) ↪ (Fin n → ZMod q) :=
    ⟨fun x i ↦ e (x i), fun x y h ↦ funext fun i ↦ e.injective (congrFun h i)⟩
  have hdist (x y : Fin n → Fin q) : hammingDist (Φ x) (Φ y) = hammingDist x y := by
    change hammingDist (fun i ↦ e (x i)) (fun i ↦ e (y i)) = hammingDist x y
    simp [hammingDist]
  have hmap :
      (∑ x ∈ C, ∑ y ∈ C,
          (krawtchouk q n j (hammingDist x y) : ℝ) *
            (krawtchouk q n k (hammingDist x y) : ℝ)) =
        ∑ x ∈ C.map Φ, ∑ y ∈ C.map Φ,
          (krawtchouk q n j (hammingDist x y) : ℝ) *
            (krawtchouk q n k (hammingDist x y) : ℝ) := by
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun y _ ↦ by rw [hdist]
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hξ : IsPrimitiveRoot ξ q := Complex.isPrimitiveRoot_exp q (NeZero.ne q)
  let ψ : AddChar (ZMod q) ℂ := AddChar.zmodChar q ((IsPrimitiveRoot.iff_def ξ q).mp hξ).1
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root q hξ
  have hξ_norm : ‖ξ‖ = 1 := by
    have hexp : ξ = Complex.exp (((2 * Real.pi / q : ℝ) : ℂ) * Complex.I) := by
      dsimp [ξ]; push_cast; ring_nf
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hψ_norm (a : ZMod q) : ‖ψ a‖ = 1 := by
    dsimp [ψ]; rw [AddChar.zmodChar_apply, norm_pow, hξ_norm, one_pow]
  rw [hmap, sum_krawtchouk_mul_krawtchouk_eq_sum_norm_sq hψ hψ_norm]
  exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ sq_nonneg _

/-- **Diagonal Krawtchouk square lower bound**: for `1 ≤ q`, any code `C ⊆ Fin n → Fin q`, and any
degree `k : ℕ`,
`hammingSphereVolume q n k * |C|^2 ≤ ∑ x ∈ C, ∑ y ∈ C, K_k(d_{\mathrm{H}}(x, y))^2`. -/
theorem hammingSphereVolume_mul_sq_le_sum_krawtchouk_sq {q n : ℕ} (hq : 1 ≤ q)
    (C : Finset (Fin n → Fin q)) (k : ℕ) :
    (hammingSphereVolume q n k : ℝ) * (C.card : ℝ) ^ 2 ≤
      ∑ x ∈ C, ∑ y ∈ C, (krawtchouk q n k (hammingDist x y) : ℝ) ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  let e : Fin q ≃ ZMod q := Fintype.equivOfCardEq (by simp)
  let Φ : (Fin n → Fin q) ↪ (Fin n → ZMod q) :=
    ⟨fun x i ↦ e (x i), fun x y h ↦ funext fun i ↦ e.injective (congrFun h i)⟩
  have hdist (x y : Fin n → Fin q) : hammingDist (Φ x) (Φ y) = hammingDist x y := by
    change hammingDist (fun i ↦ e (x i)) (fun i ↦ e (y i)) = hammingDist x y
    simp [hammingDist]
  let B : Finset (Fin n → ZMod q) := C.map Φ
  have hBcard : B.card = C.card := Finset.card_map Φ
  have hmap :
      (∑ x ∈ C, ∑ y ∈ C, (krawtchouk q n k (hammingDist x y) : ℝ) ^ 2) =
        ∑ x ∈ B, ∑ y ∈ B,
          (krawtchouk q n k (hammingDist x y) : ℝ) *
            (krawtchouk q n k (hammingDist x y) : ℝ) := by
    dsimp [B]; rw [Finset.sum_map]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun y _ ↦ by rw [hdist, sq]
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hξ : IsPrimitiveRoot ξ q := Complex.isPrimitiveRoot_exp q (NeZero.ne q)
  let ψ : AddChar (ZMod q) ℂ := AddChar.zmodChar q ((IsPrimitiveRoot.iff_def ξ q).mp hξ).1
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root q hξ
  have hξ_norm : ‖ξ‖ = 1 := by
    have hexp : ξ = Complex.exp (((2 * Real.pi / q : ℝ) : ℂ) * Complex.I) := by
      dsimp [ξ]; push_cast; ring_nf
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hψ_norm (a : ZMod q) : ‖ψ a‖ = 1 := by
    dsimp [ψ]; rw [AddChar.zmodChar_apply, norm_pow, hξ_norm, one_pow]
  have hψ_mul_star (a : ZMod q) : ψ a * star (ψ a) = 1 := by
    rw [Complex.star_def, RCLike.mul_conj, hψ_norm a]; simp
  rw [hmap, ← hBcard, sum_krawtchouk_mul_krawtchouk_eq_sum_norm_sq hψ hψ_norm]
  let Sk : Finset (Fin n → ZMod q) := Finset.univ.filter fun u ↦ hammingNorm u = k
  have hSk_card : (Sk.card : ℝ) = (hammingSphereVolume q n k : ℝ) := by
    have h0 := sum_hammingNorm_eq_addChar_dotProduct (ι := Fin n) hψ (0 : Fin n → ZMod q) k
    simp only [zero_dotProduct, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      ZMod.card, Fintype.card_fin, hammingNorm_zero, krawtchouk_zero_right hq n k] at h0
    exact_mod_cast h0
  rw [← hSk_card, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have hdiag : (B.card : ℝ) ^ 2 = ‖∑ x ∈ B, ψ (x ⬝ᵥ u) * star (ψ (x ⬝ᵥ u))‖ ^ 2 := by
    simp_rw [hψ_mul_star]; simp
  rw [hdiag]
  exact Finset.single_le_sum
    (f := fun v ↦ ‖∑ x ∈ B, ψ (x ⬝ᵥ u) * star (ψ (x ⬝ᵥ v))‖ ^ 2)
    (fun v _ ↦ sq_nonneg _) hu

private noncomputable def normKrawtchouk (q n k i : ℕ) : ℝ :=
  (krawtchouk q n k i : ℝ) / Real.sqrt (hammingSphereVolume q n k : ℝ)

private noncomputable def mrrwBeta (q n m : ℕ) : ℝ :=
  Real.sqrt (((q : ℝ) - 1) * ((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ)))

private lemma hammingSphereVolume_pos_of_le {q n k : ℕ} (hq : 2 ≤ q) (hk : k ≤ n) :
    0 < hammingSphereVolume q n k := by
  rw [hammingSphereVolume_def]
  exact Nat.mul_pos (Nat.choose_pos hk) (Nat.pow_pos (by omega))

private lemma normKrawtchouk_eq_zero_of_lt {q n k i : ℕ} (hi : i ≤ n) (hk : n < k) :
    normKrawtchouk q n k i = 0 := by
  simp [normKrawtchouk, krawtchouk_eq_zero_of_lt q n k i hi hk]

private lemma normKrawtchouk_zero_right {q n k : ℕ} (hq : 2 ≤ q) (hk : k ≤ n) :
    normKrawtchouk q n k 0 = Real.sqrt (hammingSphereVolume q n k : ℝ) := by
  have hpos : (0 : ℝ) < hammingSphereVolume q n k :=
    Nat.cast_pos.mpr (hammingSphereVolume_pos_of_le hq hk)
  rw [normKrawtchouk, krawtchouk_zero_right (by omega) n k, Int.cast_natCast]
  nth_rw 1 [← Real.sq_sqrt (Nat.cast_nonneg (hammingSphereVolume q n k))]
  rw [sq, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hpos).ne']

private lemma hammingSphereVolume_mul_sub_eq {q n m : ℕ} (hq : 1 ≤ q) :
    (hammingSphereVolume q n m : ℝ) * (((q : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) =
      ((m : ℝ) + 1) * (hammingSphereVolume q n (m + 1) : ℝ) := by
  rcases le_or_gt m n with hmn | hmn
  · have hchoose : (n.choose m : ℝ) * ((n : ℝ) - (m : ℝ)) =
        (n.choose (m + 1) : ℝ) * ((m : ℝ) + 1) := by
      have hcast : ((n.choose m * (n - m) : ℕ) : ℝ) =
          ((n.choose (m + 1) * (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.choose_succ_right_eq n m).symm
      rwa [Nat.cast_mul, Nat.cast_sub hmn, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
    simp only [hammingSphereVolume_def, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq,
      Nat.cast_one]
    calc (n.choose m : ℝ) * ((q : ℝ) - 1) ^ m * (((q : ℝ) - 1) * ((n : ℝ) - (m : ℝ)))
        = ((n.choose m : ℝ) * ((n : ℝ) - (m : ℝ))) *
            (((q : ℝ) - 1) ^ m * ((q : ℝ) - 1)) := by ring
      _ = ((n.choose (m + 1) : ℝ) * ((m : ℝ) + 1)) *
            (((q : ℝ) - 1) ^ m * ((q : ℝ) - 1)) := by rw [hchoose]
      _ = ((m : ℝ) + 1) *
            ((n.choose (m + 1) : ℝ) * (((q : ℝ) - 1) ^ m * ((q : ℝ) - 1))) := by ring
  · simp [hammingSphereVolume_eq_zero_of_lt q hmn,
      hammingSphereVolume_eq_zero_of_lt q (Nat.lt_succ_of_lt hmn)]

private lemma normKrawtchouk_three_term {q n i m : ℕ} (hq : 2 ≤ q) (hi : i ≤ n)
    (hm : m + 1 ≤ n) :
    (krawtchouk q n 1 i : ℝ) * normKrawtchouk q n (m + 1) i =
      mrrwBeta q n (m + 1) * normKrawtchouk q n (m + 2) i +
        ((q : ℝ) - 2) * ((m : ℝ) + 1) * normKrawtchouk q n (m + 1) i +
        mrrwBeta q n m * normKrawtchouk q n m i := by
  have hrec : (krawtchouk q n 1 i : ℝ) * (krawtchouk q n (m + 1) i : ℝ) =
      ((m : ℝ) + 2) * (krawtchouk q n (m + 2) i : ℝ) +
        ((q : ℝ) - 2) * ((m : ℝ) + 1) * (krawtchouk q n (m + 1) i : ℝ) +
        ((q : ℝ) - 1) * ((n : ℝ) - (m : ℝ)) * (krawtchouk q n m i : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) (krawtchouk_three_term (q := q) hi m)
    push_cast at h; exact h
  have hSm1_pos : (0 : ℝ) < hammingSphereVolume q n (m + 1) :=
    Nat.cast_pos.mpr (hammingSphereVolume_pos_of_le hq hm)
  have hSm_pos : (0 : ℝ) < hammingSphereVolume q n m :=
    Nat.cast_pos.mpr (hammingSphereVolume_pos_of_le hq (by omega))
  have hq1_nonneg : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hnm_nonneg : (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast (by omega : m ≤ n))
  have hrel1 :
      (((q : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) /
          Real.sqrt (hammingSphereVolume q n (m + 1) : ℝ) =
        mrrwBeta q n m / Real.sqrt (hammingSphereVolume q n m : ℝ) := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr hSm1_pos).ne' (Real.sqrt_pos.mpr hSm_pos).ne']
    have hrad0 : 0 ≤ ((q : ℝ) - 1) * ((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ)) := by positivity
    have hsq :
        ((((q : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) *
            Real.sqrt (hammingSphereVolume q n m : ℝ)) ^ 2 =
          (mrrwBeta q n m * Real.sqrt (hammingSphereVolume q n (m + 1) : ℝ)) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt hSm_pos.le, Real.sq_sqrt hSm1_pos.le, mrrwBeta,
        Real.sq_sqrt hrad0]
      calc ((q : ℝ) - 1) ^ 2 * ((n : ℝ) - (m : ℝ)) ^ 2 * (hammingSphereVolume q n m : ℝ)
          = (((q : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) *
              ((hammingSphereVolume q n m : ℝ) * (((q : ℝ) - 1) * ((n : ℝ) - (m : ℝ)))) := by ring
        _ = (((q : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) *
              (((m : ℝ) + 1) * (hammingSphereVolume q n (m + 1) : ℝ)) := by
            rw [hammingSphereVolume_mul_sub_eq (by omega)]
        _ = ((q : ℝ) - 1) * ((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ)) *
              (hammingSphereVolume q n (m + 1) : ℝ) := by ring
    exact (sq_eq_sq₀ (by positivity)
      (mul_nonneg (by rw [mrrwBeta]; positivity) (by positivity))).mp hsq
  have hrel2 :
      ((m : ℝ) + 2) / Real.sqrt (hammingSphereVolume q n (m + 1) : ℝ) *
          (krawtchouk q n (m + 2) i : ℝ) =
        mrrwBeta q n (m + 1) * normKrawtchouk q n (m + 2) i := by
    rcases eq_or_lt_of_le hm with hmeq | hmlt
    · have hgt : n < m + 2 := by omega
      simp [normKrawtchouk_eq_zero_of_lt hi hgt, krawtchouk_eq_zero_of_lt q n (m + 2) i hi hgt]
    · have hSm2_pos : (0 : ℝ) < hammingSphereVolume q n (m + 2) :=
        Nat.cast_pos.mpr (hammingSphereVolume_pos_of_le hq hmlt)
      have hcoef :
          ((m : ℝ) + 2) * Real.sqrt (hammingSphereVolume q n (m + 2) : ℝ) =
            mrrwBeta q n (m + 1) * Real.sqrt (hammingSphereVolume q n (m + 1) : ℝ) := by
        have hnm1 : (0 : ℝ) ≤ (n : ℝ) - ((m : ℝ) + 1) := by
          have : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hm
          push_cast at this; linarith
        have hrad1 : 0 ≤ ((q : ℝ) - 1) * ((m : ℝ) + 1 + 1) * ((n : ℝ) - ((m : ℝ) + 1)) := by
          positivity
        refine (sq_eq_sq₀ (by positivity)
          (mul_nonneg (by rw [mrrwBeta]; positivity) (by positivity))).mp ?_
        simp only [mul_pow, Real.sq_sqrt hSm2_pos.le, Real.sq_sqrt hSm1_pos.le, mrrwBeta,
          Nat.cast_add, Nat.cast_one, Real.sq_sqrt hrad1]
        have hid := hammingSphereVolume_mul_sub_eq (q := q) (n := n) (m := m + 1) (by omega)
        push_cast at hid
        calc ((m : ℝ) + 2) ^ 2 * (hammingSphereVolume q n (m + 2) : ℝ)
            = ((m : ℝ) + 2) *
                (((m : ℝ) + 1 + 1) * (hammingSphereVolume q n (m + 2) : ℝ)) := by ring
          _ = ((m : ℝ) + 2) *
                ((hammingSphereVolume q n (m + 1) : ℝ) *
                  (((q : ℝ) - 1) * ((n : ℝ) - ((m : ℝ) + 1)))) := by rw [← hid]
          _ = ((q : ℝ) - 1) * ((m : ℝ) + 1 + 1) * ((n : ℝ) - ((m : ℝ) + 1)) *
                (hammingSphereVolume q n (m + 1) : ℝ) := by ring
      rw [normKrawtchouk, div_mul_eq_mul_div, mul_div_assoc',
        div_eq_div_iff (Real.sqrt_pos.mpr hSm1_pos).ne' (Real.sqrt_pos.mpr hSm2_pos).ne']
      calc ((m : ℝ) + 2) * (krawtchouk q n (m + 2) i : ℝ) *
              Real.sqrt (hammingSphereVolume q n (m + 2) : ℝ)
          = (((m : ℝ) + 2) * Real.sqrt (hammingSphereVolume q n (m + 2) : ℝ)) *
              (krawtchouk q n (m + 2) i : ℝ) := by ring
        _ = (mrrwBeta q n (m + 1) * Real.sqrt (hammingSphereVolume q n (m + 1) : ℝ)) *
              (krawtchouk q n (m + 2) i : ℝ) := by rw [hcoef]
        _ = mrrwBeta q n (m + 1) * (krawtchouk q n (m + 2) i : ℝ) *
              Real.sqrt (hammingSphereVolume q n (m + 1) : ℝ) := by ring
  calc (krawtchouk q n 1 i : ℝ) * normKrawtchouk q n (m + 1) i
      = ((krawtchouk q n 1 i : ℝ) * (krawtchouk q n (m + 1) i : ℝ)) /
          Real.sqrt (hammingSphereVolume q n (m + 1) : ℝ) := by
        rw [normKrawtchouk, mul_div_assoc]
    _ = ((m : ℝ) + 2) / Real.sqrt (hammingSphereVolume q n (m + 1) : ℝ) *
          (krawtchouk q n (m + 2) i : ℝ) +
        ((q : ℝ) - 2) * ((m : ℝ) + 1) * normKrawtchouk q n (m + 1) i +
        ((((q : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) /
          Real.sqrt (hammingSphereVolume q n (m + 1) : ℝ)) *
          (krawtchouk q n m i : ℝ) := by
        rw [hrec, normKrawtchouk]; ring
    _ = mrrwBeta q n (m + 1) * normKrawtchouk q n (m + 2) i +
          ((q : ℝ) - 2) * ((m : ℝ) + 1) * normKrawtchouk q n (m + 1) i +
          mrrwBeta q n m * normKrawtchouk q n m i := by
        rw [hrel2, hrel1, div_mul_eq_mul_div, mul_div_assoc, ← normKrawtchouk]

private noncomputable def mrrwTestVec (a r k : ℕ) : ℝ :=
  if a ≤ k ∧ k ≤ r then
    Real.sin (Real.pi * ((k - a + 1 : ℕ) : ℝ) / ((r - a + 2 : ℕ) : ℝ))
  else 0

private lemma mrrwTestVec_nonneg (a r k : ℕ) : 0 ≤ mrrwTestVec a r k := by
  dsimp [mrrwTestVec]; split_ifs with hk
  · refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    have hle : ((k - a + 1 : ℕ) : ℝ) ≤ ((r - a + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k - a + 1 ≤ r - a + 2)
    have hpos : (0 : ℝ) < ((r - a + 2 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos]; nlinarith [Real.pi_pos]
  · exact le_rfl

private lemma mrrwTestVec_pos {a r k : ℕ} (ha : a ≤ k) (hr : k ≤ r) :
    0 < mrrwTestVec a r k := by
  dsimp [mrrwTestVec]; simp only [ha, hr, and_self, ↓reduceIte]
  have h1 : (0 : ℝ) < ((k - a + 1 : ℕ) : ℝ) := by positivity
  have h2 : ((k - a + 1 : ℕ) : ℝ) < ((r - a + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k - a + 1 < r - a + 2)
  have hden : (0 : ℝ) < ((r - a + 2 : ℕ) : ℝ) := by positivity
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hden]; nlinarith [Real.pi_pos]

private lemma mrrwTestVec_eq_sin_of_ge {a r k : ℕ} (har : a ≤ r) (ha : a ≤ k + 1)
    (hr : k ≤ r + 1) :
    mrrwTestVec a r k =
      Real.sin (Real.pi * (((k + 1 - a : ℕ) : ℝ)) / ((r - a + 2 : ℕ) : ℝ)) := by
  dsimp [mrrwTestVec]; split_ifs with hk
  · rw [show k - a + 1 = k + 1 - a by omega]
  · by_cases hka : a ≤ k
    · have hkr : ¬ k ≤ r := fun h ↦ hk ⟨hka, h⟩
      have heq : k + 1 - a = r - a + 2 := by omega
      have hden : (((r - a + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
      rw [heq, mul_div_cancel_right₀ _ hden, Real.sin_pi]
    · have heq : k + 1 - a = 0 := by omega
      simp [heq]

private lemma mrrwTestVec_prev_add_succ {a r k : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ k) (hr : k ≤ r) :
    mrrwTestVec a r (k - 1) + mrrwTestVec a r (k + 1) =
      2 * Real.cos (Real.pi / ((r - a + 2 : ℕ) : ℝ)) * mrrwTestVec a r k := by
  have har : a ≤ r := ha.trans hr
  have hprev := mrrwTestVec_eq_sin_of_ge har (k := k - 1) (by omega) (by omega)
  have hcurr := mrrwTestVec_eq_sin_of_ge har (k := k) (by omega) (by omega)
  have hsucc := mrrwTestVec_eq_sin_of_ge har (k := k + 1) (by omega) (by omega)
  rw [hprev, hcurr, hsucc]
  set M : ℝ := ((r - a + 2 : ℕ) : ℝ)
  set s : ℝ := ((k + 1 - a : ℕ) : ℝ)
  have hprev_num : ((k - 1 + 1 - a : ℕ) : ℝ) = s - 1 := by
    dsimp [s]
    have h1 : k - 1 + 1 - a = (k + 1 - a) - 1 := by omega
    have h2 : 1 ≤ k + 1 - a := by omega
    rw [h1, Nat.cast_sub h2, Nat.cast_one]
  have hsucc_num : ((k + 1 + 1 - a : ℕ) : ℝ) = s + 1 := by
    dsimp [s]
    have h1 : k + 1 + 1 - a = (k + 1 - a) + 1 := by omega
    rw [h1, Nat.cast_add, Nat.cast_one]
  rw [hprev_num, hsucc_num]
  have harg1 : Real.pi * (s - 1) / M = Real.pi * s / M - Real.pi / M := by ring
  have harg2 : Real.pi * (s + 1) / M = Real.pi * s / M + Real.pi / M := by ring
  rw [harg1, harg2, Real.sin_sub, Real.sin_add]; ring

/-- **Finite-length explicit MRRW bound**: for `2 ≤ q`, `1 ≤ a ≤ r ≤ n`, and minimum Hamming
distance `d`, if
`Λ := (q - 2) * a + 2 * cos(π / (r - a + 2)) * √((q - 1) * a * (n - r)) > (q - 1) * n - q * d`,
then
`maxHammingCodeCard q n d ≤ (q * d / (Λ - ((q - 1) * n - q * d))) * hammingBallVolume q n r`. -/
theorem maxHammingCodeCard_mrrw_le {q n d a r : ℕ} (hq : 2 ≤ q) (ha1 : 1 ≤ a) (har : a ≤ r)
    (hrn : r ≤ n)
    (hΛ : ((q : ℝ) - 1) * (n : ℝ) - (q : ℝ) * (d : ℝ) <
      ((q : ℝ) - 2) * (a : ℝ) +
        2 * Real.cos (Real.pi / ((r - a + 2 : ℕ) : ℝ)) *
          Real.sqrt (((q : ℝ) - 1) * (a : ℝ) * ((n : ℝ) - (r : ℝ)))) :
    (maxHammingCodeCard q n d : ℝ) ≤
      (((q : ℝ) * (d : ℝ)) /
        (((q : ℝ) - 2) * (a : ℝ) +
          2 * Real.cos (Real.pi / ((r - a + 2 : ℕ) : ℝ)) *
            Real.sqrt (((q : ℝ) - 1) * (a : ℝ) * ((n : ℝ) - (r : ℝ))) -
          (((q : ℝ) - 1) * (n : ℝ) - (q : ℝ) * (d : ℝ)))) *
        (hammingBallVolume q n r : ℝ) := by
  obtain ⟨C, hsep, hcard⟩ := exists_hammingCode_card_eq_maxHammingCodeCard q n d
  rw [← hcard]
  set Λ : ℝ := ((q : ℝ) - 2) * (a : ℝ) +
    2 * Real.cos (Real.pi / ((r - a + 2 : ℕ) : ℝ)) *
      Real.sqrt (((q : ℝ) - 1) * (a : ℝ) * ((n : ℝ) - (r : ℝ)))
  set lam : ℝ := ((q : ℝ) - 1) * (n : ℝ) - (q : ℝ) * (d : ℝ)
  have hΔ_pos : 0 < Λ - lam := sub_pos.mpr hΛ
  let f : ℕ → ℝ := mrrwTestVec a r
  have hf_zero_below {k : ℕ} (hk : k < a) : f k = 0 := by
    dsimp [f, mrrwTestVec]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)
  have hf_zero_above {k : ℕ} (hk : r < k) : f k = 0 := by
    dsimp [f, mrrwTestVec]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)
  have hf0 : f 0 = 0 := hf_zero_below ha1
  have hfn1 : f (n + 1) = 0 := hf_zero_above (by omega)
  have hfn2 : f (n + 2) = 0 := hf_zero_above (by omega)
  let g : ℕ → ℝ := fun k ↦
    (if 1 ≤ k then mrrwBeta q n (k - 1) * f (k - 1) else 0) +
      (((q : ℝ) - 2) * (k : ℝ) - lam) * f k +
      mrrwBeta q n k * f (k + 1)
  have hq1_nonneg : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hq2_nonneg : (0 : ℝ) ≤ (q : ℝ) - 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hbeta_nonneg (m : ℕ) : 0 ≤ mrrwBeta q n m := by rw [mrrwBeta]; exact Real.sqrt_nonneg _
  have hbeta_ge {m : ℕ} (hma : a ≤ m + 1) (hmr : m < r) :
      Real.sqrt (((q : ℝ) - 1) * (a : ℝ) * ((n : ℝ) - (r : ℝ))) ≤ mrrwBeta q n m := by
    rw [mrrwBeta]; refine Real.sqrt_le_sqrt ?_
    have h1 : (a : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hma
    have h2 : (n : ℝ) - (r : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
      have : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr.le
      linarith
    have h3 : (0 : ℝ) ≤ (n : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast hrn)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hq1_nonneg) h2 h3
      (mul_nonneg hq1_nonneg (by positivity))
  have hg_ge (k : ℕ) : (Λ - lam) * f k ≤ g k := by
    by_cases hk : a ≤ k ∧ k ≤ r
    · rcases hk with ⟨hka, hkr⟩
      have hk1 : 1 ≤ k := ha1.trans hka
      dsimp [g]; simp only [hk1, ↓reduceIte]
      have hdiag : ((q : ℝ) - 2) * (a : ℝ) * f k ≤ ((q : ℝ) - 2) * (k : ℝ) * f k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hka) hq2_nonneg)
          (mrrwTestVec_nonneg a r k)
      have hprev_beta :
          Real.sqrt (((q : ℝ) - 1) * (a : ℝ) * ((n : ℝ) - (r : ℝ))) * f (k - 1) ≤
            mrrwBeta q n (k - 1) * f (k - 1) := by
        rcases eq_or_lt_of_le hka with h_eq | hlt
        · have h0 : f (k - 1) = 0 := hf_zero_below (by omega)
          rw [h0, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right (hbeta_ge (by omega) (by omega))
            (mrrwTestVec_nonneg a r (k - 1))
      have hsucc_beta :
          Real.sqrt (((q : ℝ) - 1) * (a : ℝ) * ((n : ℝ) - (r : ℝ))) * f (k + 1) ≤
            mrrwBeta q n k * f (k + 1) := by
        rcases eq_or_lt_of_le hkr with h_eq | hlt
        · have h0 : f (k + 1) = 0 := hf_zero_above (by omega)
          rw [h0, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right (hbeta_ge (by omega) hlt)
            (mrrwTestVec_nonneg a r (k + 1))
      have htrig : f (k - 1) + f (k + 1) =
          2 * Real.cos (Real.pi / ((r - a + 2 : ℕ) : ℝ)) * f k :=
        mrrwTestVec_prev_add_succ ha1 hka hkr
      have hcos_le :
          2 * Real.cos (Real.pi / ((r - a + 2 : ℕ) : ℝ)) *
              Real.sqrt (((q : ℝ) - 1) * (a : ℝ) * ((n : ℝ) - (r : ℝ))) * f k ≤
            mrrwBeta q n (k - 1) * f (k - 1) + mrrwBeta q n k * f (k + 1) := by
        calc 2 * Real.cos (Real.pi / ((r - a + 2 : ℕ) : ℝ)) *
                Real.sqrt (((q : ℝ) - 1) * (a : ℝ) * ((n : ℝ) - (r : ℝ))) * f k
            = Real.sqrt (((q : ℝ) - 1) * (a : ℝ) * ((n : ℝ) - (r : ℝ))) *
                (2 * Real.cos (Real.pi / ((r - a + 2 : ℕ) : ℝ)) * f k) := by ring
          _ = Real.sqrt (((q : ℝ) - 1) * (a : ℝ) * ((n : ℝ) - (r : ℝ))) *
                (f (k - 1) + f (k + 1)) := by rw [← htrig]
          _ = Real.sqrt (((q : ℝ) - 1) * (a : ℝ) * ((n : ℝ) - (r : ℝ))) * f (k - 1) +
                Real.sqrt (((q : ℝ) - 1) * (a : ℝ) * ((n : ℝ) - (r : ℝ))) * f (k + 1) := by ring
          _ ≤ mrrwBeta q n (k - 1) * f (k - 1) + mrrwBeta q n k * f (k + 1) :=
              add_le_add hprev_beta hsucc_beta
      dsimp [Λ]; linarith [hdiag, hcos_le]
    · have hfk : f k = 0 := by
        dsimp [f, mrrwTestVec]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)
      rw [hfk, mul_zero]; dsimp [g]; rw [hfk, mul_zero, add_zero]
      refine add_nonneg ?_ (mul_nonneg (hbeta_nonneg k) (mrrwTestVec_nonneg a r (k + 1)))
      split_ifs
      · exact mul_nonneg (hbeta_nonneg (k - 1)) (mrrwTestVec_nonneg a r (k - 1))
      · exact le_rfl
  have hg_nonneg (k : ℕ) : 0 ≤ g k :=
    (mul_nonneg hΔ_pos.le (mrrwTestVec_nonneg a r k)).trans (hg_ge k)
  let F : ℕ → ℝ := fun i ↦ ∑ k ∈ Finset.range (n + 2), f k * normKrawtchouk q n k i
  have hF_shift {i : ℕ} (hi : i ≤ n) :
      ((krawtchouk q n 1 i : ℝ) - lam) * F i =
        ∑ k ∈ Finset.range (n + 2), g k * normKrawtchouk q n k i := by
    have hsum1 :
        (∑ k ∈ Finset.range (n + 2),
            (if 1 ≤ k then mrrwBeta q n (k - 1) * f (k - 1) else 0) *
              normKrawtchouk q n k i) =
          ∑ k ∈ Finset.range (n + 2),
            f k * (mrrwBeta q n k * normKrawtchouk q n (k + 1) i) := by
      rw [Finset.sum_range_succ' (fun k ↦
        (if 1 ≤ k then mrrwBeta q n (k - 1) * f (k - 1) else 0) * normKrawtchouk q n k i) (n + 1)]
      simp only [not_le.mpr Nat.zero_lt_one, ↓reduceIte, zero_mul, add_zero]
      rw [Finset.sum_range_succ (fun k ↦ f k * (mrrwBeta q n k * normKrawtchouk q n (k + 1) i))
        (n + 1), hfn1, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      simp only [hk1, ↓reduceIte, Nat.add_sub_cancel]; ring
    have hsum3 :
        (∑ k ∈ Finset.range (n + 2),
            (mrrwBeta q n k * f (k + 1)) * normKrawtchouk q n k i) =
          ∑ k ∈ Finset.range (n + 2),
            f k * (if 1 ≤ k then mrrwBeta q n (k - 1) * normKrawtchouk q n (k - 1) i else 0) := by
      rw [Finset.sum_range_succ (fun k ↦ (mrrwBeta q n k * f (k + 1)) * normKrawtchouk q n k i)
        (n + 1), hfn2, mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ' (fun k ↦
        f k * (if 1 ≤ k then mrrwBeta q n (k - 1) * normKrawtchouk q n (k - 1) i else 0)) (n + 1)]
      simp only [not_le.mpr Nat.zero_lt_one, ↓reduceIte, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      simp only [hk1, ↓reduceIte, Nat.add_sub_cancel]; ring
    have hsplit :
        (∑ k ∈ Finset.range (n + 2), g k * normKrawtchouk q n k i) =
          (∑ k ∈ Finset.range (n + 2),
              (if 1 ≤ k then mrrwBeta q n (k - 1) * f (k - 1) else 0) *
                normKrawtchouk q n k i) +
            (∑ k ∈ Finset.range (n + 2),
                (((q : ℝ) - 2) * (k : ℝ) - lam) * f k * normKrawtchouk q n k i) +
            (∑ k ∈ Finset.range (n + 2),
                (mrrwBeta q n k * f (k + 1)) * normKrawtchouk q n k i) := by
      simp_rw [g, add_mul, Finset.sum_add_distrib]
    rw [hsplit, hsum1, hsum3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    dsimp [F]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [hf0]
    · have hkn1 : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases eq_or_lt_of_le hkn1 with rfl | hkn
      · simp [hfn1]
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have hrec := normKrawtchouk_three_term hq hi (by omega : m + 1 ≤ n)
        have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
        simp only [hm1, ↓reduceIte, Nat.add_sub_cancel]
        rw [show m + 1 + 1 = m + 2 from rfl, Nat.cast_add, Nat.cast_one]
        calc ((krawtchouk q n 1 i : ℝ) - lam) * (f (m + 1) * normKrawtchouk q n (m + 1) i)
            = f (m + 1) * ((krawtchouk q n 1 i : ℝ) * normKrawtchouk q n (m + 1) i) -
                lam * f (m + 1) * normKrawtchouk q n (m + 1) i := by ring
          _ = f (m + 1) * (mrrwBeta q n (m + 1) * normKrawtchouk q n (m + 2) i) +
                (((q : ℝ) - 2) * ((m : ℝ) + 1) - lam) * f (m + 1) *
                  normKrawtchouk q n (m + 1) i +
                f (m + 1) * (mrrwBeta q n m * normKrawtchouk q n m i) := by
              rw [hrec]; ring
  have hF0_sq :
      F 0 ^ 2 ≤ (∑ k ∈ Finset.range (n + 2), f k ^ 2) * (hammingBallVolume q n r : ℝ) := by
    have hF0_eq : F 0 = ∑ k ∈ Finset.range (r + 1),
        f k * Real.sqrt (hammingSphereVolume q n k : ℝ) := by
      dsimp [F]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ n + 2))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [normKrawtchouk_zero_right hq ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hrn)]
      · intro k _ hkr
        rw [Finset.mem_range, not_lt] at hkr; rw [hf_zero_above hkr, zero_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (r + 1)) f
      (fun k ↦ Real.sqrt (hammingSphereVolume q n k : ℝ))
    have hsum_f : (∑ k ∈ Finset.range (r + 1), f k ^ 2) =
        ∑ k ∈ Finset.range (n + 2), f k ^ 2 := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkr ↦ ?_
      rw [Finset.mem_range, not_lt] at hkr; rw [hf_zero_above hkr, sq, mul_zero]
    have hsum_S : (∑ k ∈ Finset.range (r + 1),
        Real.sqrt (hammingSphereVolume q n k : ℝ) ^ 2) = (hammingBallVolume q n r : ℝ) := by
      rw [hammingBallVolume_eq_sum_hammingSphereVolume, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    rw [hF0_eq, ← hsum_f, ← hsum_S]; exact hcs
  have hPair_nonneg (j k : ℕ) :
      0 ≤ ∑ x ∈ C, ∑ y ∈ C,
        normKrawtchouk q n j (hammingDist x y) * normKrawtchouk q n k (hammingDist x y) := by
    simp only [normKrawtchouk]
    have h := sum_krawtchouk_mul_krawtchouk_nonneg (by omega) C j k
    have hfac :
        (∑ x ∈ C, ∑ y ∈ C,
            ((krawtchouk q n j (hammingDist x y) : ℝ) /
                Real.sqrt (hammingSphereVolume q n j : ℝ)) *
              ((krawtchouk q n k (hammingDist x y) : ℝ) /
                Real.sqrt (hammingSphereVolume q n k : ℝ))) =
          (Real.sqrt (hammingSphereVolume q n j : ℝ) *
              Real.sqrt (hammingSphereVolume q n k : ℝ))⁻¹ *
            ∑ x ∈ C, ∑ y ∈ C,
              (krawtchouk q n j (hammingDist x y) : ℝ) *
                (krawtchouk q n k (hammingDist x y) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hfac]; exact mul_nonneg (inv_nonneg.mpr (by positivity)) h
  have hDiag_ge {k : ℕ} (hkr : k ≤ r) :
      (C.card : ℝ) ^ 2 ≤ ∑ x ∈ C, ∑ y ∈ C, normKrawtchouk q n k (hammingDist x y) ^ 2 := by
    have hSk_pos : (0 : ℝ) < hammingSphereVolume q n k :=
      Nat.cast_pos.mpr (hammingSphereVolume_pos_of_le hq (hkr.trans hrn))
    have h := hammingSphereVolume_mul_sq_le_sum_krawtchouk_sq (by omega) C k
    have hfac :
        (∑ x ∈ C, ∑ y ∈ C, normKrawtchouk q n k (hammingDist x y) ^ 2) =
          (hammingSphereVolume q n k : ℝ)⁻¹ *
            ∑ x ∈ C, ∑ y ∈ C, (krawtchouk q n k (hammingDist x y) : ℝ) ^ 2 := by
      simp only [normKrawtchouk, div_pow, Real.sq_sqrt hSk_pos.le]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hfac, le_inv_mul_iff₀ hSk_pos]; exact h
  have hLB :
      (Λ - lam) * (∑ k ∈ Finset.range (n + 2), f k ^ 2) * (C.card : ℝ) ^ 2 ≤
        ∑ x ∈ C, ∑ y ∈ C,
          ((krawtchouk q n 1 (hammingDist x y) : ℝ) - lam) * (F (hammingDist x y)) ^ 2 := by
    have hexpand :
        (∑ x ∈ C, ∑ y ∈ C,
            ((krawtchouk q n 1 (hammingDist x y) : ℝ) - lam) * (F (hammingDist x y)) ^ 2) =
          ∑ j ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 2),
            (g j * f k) *
              ∑ x ∈ C, ∑ y ∈ C,
                normKrawtchouk q n j (hammingDist x y) *
                  normKrawtchouk q n k (hammingDist x y) := by
      have hpt (x y : Fin n → Fin q) :
          ((krawtchouk q n 1 (hammingDist x y) : ℝ) - lam) * (F (hammingDist x y)) ^ 2 =
            ∑ j ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 2),
              (g j * f k) *
                (normKrawtchouk q n j (hammingDist x y) *
                  normKrawtchouk q n k (hammingDist x y)) := by
        have hd_le : hammingDist x y ≤ n := by
          simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := x) (y := y)
        rw [sq, ← mul_assoc, hF_shift hd_le]; dsimp [F]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hpt, Finset.sum_comm (s := C) (t := Finset.range (n + 2))]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum]
    rw [hexpand]
    calc (Λ - lam) * (∑ k ∈ Finset.range (n + 2), f k ^ 2) * (C.card : ℝ) ^ 2
        = ∑ j ∈ Finset.range (n + 2), ((Λ - lam) * f j ^ 2) * (C.card : ℝ) ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ j ∈ Finset.range (n + 2),
            (g j * f j) *
              ∑ x ∈ C, ∑ y ∈ C,
                normKrawtchouk q n j (hammingDist x y) *
                  normKrawtchouk q n j (hammingDist x y) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : a ≤ j ∧ j ≤ r
          · have h1 : (Λ - lam) * f j ^ 2 ≤ g j * f j := by
              rw [sq, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hg_ge j) (mrrwTestVec_nonneg a r j)
            have h2 := hDiag_ge hj.2
            simp_rw [← sq]
            exact mul_le_mul h1 h2 (sq_nonneg _)
              (mul_nonneg (hg_nonneg j) (mrrwTestVec_nonneg a r j))
          · have hfj : f j = 0 := by
              dsimp [f, mrrwTestVec]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)
            simp [hfj]
      _ ≤ ∑ j ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 2),
            (g j * f k) *
              ∑ x ∈ C, ∑ y ∈ C,
                normKrawtchouk q n j (hammingDist x y) *
                  normKrawtchouk q n k (hammingDist x y) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact Finset.single_le_sum
            (fun k _ ↦ mul_nonneg (mul_nonneg (hg_nonneg j) (mrrwTestVec_nonneg a r k))
              (hPair_nonneg j k)) hj
  have hUB :
      (∑ x ∈ C, ∑ y ∈ C,
          ((krawtchouk q n 1 (hammingDist x y) : ℝ) - lam) * (F (hammingDist x y)) ^ 2) ≤
        (C.card : ℝ) * ((q : ℝ) * (d : ℝ)) * (F 0) ^ 2 := by
    have hrow (x : Fin n → Fin q) (hx : x ∈ C) :
        (∑ y ∈ C,
            ((krawtchouk q n 1 (hammingDist x y) : ℝ) - lam) * (F (hammingDist x y)) ^ 2) ≤
          ((q : ℝ) * (d : ℝ)) * (F 0) ^ 2 := by
      rw [← Finset.add_sum_erase C _ hx]
      have hdiag : ((krawtchouk q n 1 (hammingDist x x) : ℝ) - lam) * (F (hammingDist x x)) ^ 2 =
          ((q : ℝ) * (d : ℝ)) * (F 0) ^ 2 := by
        rw [hammingDist_self, krawtchouk_one (Nat.zero_le n)]; dsimp [lam]; push_cast; ring
      rw [hdiag]
      have herase :
          (∑ y ∈ C.erase x,
              ((krawtchouk q n 1 (hammingDist x y) : ℝ) - lam) *
                (F (hammingDist x y)) ^ 2) ≤ 0 := by
        refine Finset.sum_nonpos fun y hy ↦ ?_
        have hyC : y ∈ C := Finset.mem_of_mem_erase hy
        have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        have hdist_ge : d ≤ hammingDist x y := hsep x hx y hyC hne
        have hdist_le : hammingDist x y ≤ n := by
          simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := x) (y := y)
        have hK1 : (krawtchouk q n 1 (hammingDist x y) : ℝ) - lam =
            (q : ℝ) * ((d : ℝ) - (hammingDist x y : ℝ)) := by
          rw [krawtchouk_one hdist_le]; dsimp [lam]; push_cast; ring
        rw [hK1]
        have hle0 : (q : ℝ) * ((d : ℝ) - (hammingDist x y : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q)
            (sub_nonpos.mpr (by exact_mod_cast hdist_ge))
        exact mul_nonpos_of_nonpos_of_nonneg hle0 (sq_nonneg _)
      linarith
    calc (∑ x ∈ C, ∑ y ∈ C,
            ((krawtchouk q n 1 (hammingDist x y) : ℝ) - lam) * (F (hammingDist x y)) ^ 2)
        ≤ ∑ _x ∈ C, ((q : ℝ) * (d : ℝ)) * (F 0) ^ 2 := Finset.sum_le_sum hrow
      _ = (C.card : ℝ) * ((q : ℝ) * (d : ℝ)) * (F 0) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hf_sum_pos : 0 < ∑ k ∈ Finset.range (n + 2), f k ^ 2 := by
    have ha_mem : a ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
    have hfa_pos : 0 < f a ^ 2 := sq_pos_of_pos (mrrwTestVec_pos le_rfl har)
    exact lt_of_lt_of_le hfa_pos (Finset.single_le_sum (fun k _ ↦ sq_nonneg _) ha_mem)
  have hC_pos : (0 : ℝ) < C.card := by
    exact_mod_cast (hcard.symm ▸ maxHammingCodeCard_pos (by omega) n d)
  have hcomb :
      (Λ - lam) * (∑ k ∈ Finset.range (n + 2), f k ^ 2) * (C.card : ℝ) ^ 2 ≤
        (C.card : ℝ) * ((q : ℝ) * (d : ℝ)) *
          ((∑ k ∈ Finset.range (n + 2), f k ^ 2) * (hammingBallVolume q n r : ℝ)) :=
    hLB.trans (hUB.trans (mul_le_mul_of_nonneg_left hF0_sq (by positivity)))
  rw [div_mul_eq_mul_div, le_div_iff₀ hΔ_pos]
  have hfac_pos : 0 < (C.card : ℝ) * (∑ k ∈ Finset.range (n + 2), f k ^ 2) :=
    mul_pos hC_pos hf_sum_pos
  refine le_of_mul_le_mul_left ?_ hfac_pos
  linarith

/-- The normalized $q$-ary MRRW weight function
$u_q(\delta) = \frac{1}{q}\bigl(q - 1 - (q - 2)\delta - 2\sqrt{\delta(1 - \delta)(q - 1)}\bigr)$. -/
noncomputable def mrrwWeight (q : ℕ) (δ : ℝ) : ℝ :=
  ((q : ℝ) - 1 - ((q : ℝ) - 2) * δ - 2 * Real.sqrt (δ * (1 - δ) * ((q : ℝ) - 1))) / q

/-- Definitional expansion of `InformationTheory.mrrwWeight`. -/
theorem mrrwWeight_def (q : ℕ) (δ : ℝ) :
    mrrwWeight q δ =
      ((q : ℝ) - 1 - ((q : ℝ) - 2) * δ - 2 * Real.sqrt (δ * (1 - δ) * ((q : ℝ) - 1))) / q := rfl

/-- The first $q$-ary McEliece--Rodemich--Rumsey--Welch (MRRW) asymptotic rate bound
$R_{\mathrm{MRRW}}(q, \delta) = H_q\bigl(u_q(\delta)\bigr)$. -/
noncomputable def mrrwRateBound (q : ℕ) (δ : ℝ) : ℝ :=
  Real.qaryEntropyBase q (mrrwWeight q δ)

/-- Definitional expansion of `InformationTheory.mrrwRateBound`. -/
theorem mrrwRateBound_def (q : ℕ) (δ : ℝ) :
    mrrwRateBound q δ = Real.qaryEntropyBase q (mrrwWeight q δ) := rfl

/-- At `δ = 0`, `mrrwWeight q 0 = 1 - 1 / q` for `1 ≤ q`. -/
@[simp]
theorem mrrwWeight_zero {q : ℕ} (hq : 1 ≤ q) : mrrwWeight q 0 = 1 - 1 / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mrrwWeight_def]; simp; field_simp [hq0]

/-- At `δ = 1 - q⁻¹`, `mrrwWeight q (1 - q⁻¹) = 0` for `1 ≤ q`. -/
@[simp]
theorem mrrwWeight_one_sub_inv {q : ℕ} (hq : 1 ≤ q) :
    mrrwWeight q (1 - (q : ℝ)⁻¹) = 0 := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : 0 ≤ (q : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ q by exact_mod_cast hq]
  rw [mrrwWeight_def]
  have hrad : (1 - (q : ℝ)⁻¹) * (1 - (1 - (q : ℝ)⁻¹)) * ((q : ℝ) - 1) =
      (((q : ℝ) - 1) / q) ^ 2 := by field_simp [hq0.ne']; ring
  rw [hrad, Real.sqrt_sq (div_nonneg hq1 hq0.le)]
  field_simp [hq0.ne']; ring

/-- At `δ = 0`, the MRRW rate bound evaluates to `1` for `2 ≤ q`. -/
@[simp]
theorem mrrwRateBound_zero {q : ℕ} (hq : 2 ≤ q) : mrrwRateBound q 0 = 1 := by
  rw [mrrwRateBound_def, mrrwWeight_zero (by omega), Real.qaryEntropyBase_one_sub_inv hq]

/-- At `δ = 1 - q⁻¹`, the MRRW rate bound evaluates to `0` for `1 ≤ q`. -/
@[simp]
theorem mrrwRateBound_one_sub_inv {q : ℕ} (hq : 1 ≤ q) :
    mrrwRateBound q (1 - (q : ℝ)⁻¹) = 0 := by
  rw [mrrwRateBound_def, mrrwWeight_one_sub_inv hq, Real.qaryEntropyBase_zero]

/-- **Base case (`δ = 0`)**: at `δ = 0`, the asymptotic Hamming rate and the MRRW bound both equal
`1` for every `2 ≤ q`. -/
theorem asymptoticHammingRate_zero_eq_mrrwRateBound {q : ℕ} (hq : 2 ≤ q) :
    asymptoticHammingRate q 0 = mrrwRateBound q 0 := by
  rw [asymptoticHammingRate_zero hq, mrrwRateBound_zero hq]

/-- **Threshold case (`δ = 1 - q⁻¹`)**: at the Plotkin threshold `δ = 1 - q⁻¹`, the asymptotic
Hamming rate and the MRRW bound both equal `0` for every `2 ≤ q`. -/
theorem asymptoticHammingRate_one_sub_inv_eq_mrrwRateBound {q : ℕ} (hq : 2 ≤ q) :
    asymptoticHammingRate q (1 - (q : ℝ)⁻¹) = mrrwRateBound q (1 - (q : ℝ)⁻¹) := by
  rw [asymptoticHammingRate_eq_zero_of_ge hq le_rfl, mrrwRateBound_one_sub_inv (by omega)]

/-- **Hypothesis-sharpness witness (dropping `0 ≤ δ` breaks
`asymptoticHammingRate ≤ mrrwRateBound`)**: for `q = 3` and `δ = -1 < 0`, one has
`mrrwRateBound 3 (-1) = H_3(1) < 1 = asymptoticHammingRate 3 (-1)`, so
`asymptoticHammingRate q δ ≤ mrrwRateBound q δ` fails when the hypothesis `0 ≤ δ` is omitted. -/
theorem mrrwRateBound_lt_asymptoticHammingRate_neg_one :
    mrrwRateBound 3 (-1) < asymptoticHammingRate 3 (-1) := by
  have heq : asymptoticHammingRate 3 (-1) = asymptoticHammingRate 3 0 := by
    have hfl (n : ℕ) : ⌊(-1 : ℝ) * n⌋₊ = ⌊(0 : ℝ) * n⌋₊ := by
      rw [zero_mul, Nat.floor_zero, Nat.floor_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    simp only [asymptoticHammingRate_def, hfl]
  have hrate : asymptoticHammingRate 3 (-1) = 1 :=
    heq.trans (asymptoticHammingRate_zero (by decide))
  have hrad : (-1 : ℝ) * (1 - -1) * (((3 : ℕ) : ℝ) - 1) ≤ 0 := by norm_num
  have hw : mrrwWeight 3 (-1) = 1 := by
    rw [mrrwWeight_def, Real.sqrt_eq_zero_of_nonpos hrad]; norm_num
  rw [hrate, mrrwRateBound_def, hw]
  exact Real.qaryEntropyBase_lt_one (q := 3) (by decide) zero_le_one le_rfl (by norm_num)

private lemma mul_mrrwWeight_eq_sq {q : ℕ} {x : ℝ} (hq : 2 ≤ q) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (q : ℝ) * mrrwWeight q x =
      (Real.sqrt (((q : ℝ) - 1) * (1 - x)) - Real.sqrt x) ^ 2 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  rw [mrrwWeight_def, mul_div_cancel₀ _ hq0, sub_sq,
    Real.sq_sqrt (mul_nonneg hq1 h1x), Real.sq_sqrt hx0, mul_assoc 2,
    ← Real.sqrt_mul (mul_nonneg hq1 h1x)]
  have hrad : ((q : ℝ) - 1) * (1 - x) * x = x * (1 - x) * ((q : ℝ) - 1) := by ring
  rw [hrad]; ring

private lemma mrrwWeight_strictAntiOn {q : ℕ} (hq : 2 ≤ q) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x < y) (hy1 : y ≤ 1 - (q : ℝ)⁻¹) :
    mrrwWeight q y < mrrwWeight q x := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hy_le1 : y ≤ 1 := by
    have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
    linarith
  have hx_le1 : x ≤ 1 := hxy.le.trans hy_le1
  have hy_bound : y ≤ ((q : ℝ) - 1) * (1 - y) := by
    have h2 : (1 - (q : ℝ)⁻¹) * (q : ℝ) = (q : ℝ) - 1 := by field_simp [hq_pos.ne']
    have h3 : y * (q : ℝ) ≤ (q : ℝ) - 1 := by nlinarith
    linarith
  have hphi_y_nonneg : 0 ≤ Real.sqrt (((q : ℝ) - 1) * (1 - y)) - Real.sqrt y :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt hy_bound)
  have hsqrt1 : Real.sqrt (((q : ℝ) - 1) * (1 - y)) < Real.sqrt (((q : ℝ) - 1) * (1 - x)) :=
    Real.sqrt_lt_sqrt (mul_nonneg hq1_pos.le (sub_nonneg.mpr hy_le1))
      (mul_lt_mul_of_pos_left (sub_lt_sub_left hxy 1) hq1_pos)
  have hsqrt2 : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx0 hxy
  have hphi_lt :
      Real.sqrt (((q : ℝ) - 1) * (1 - y)) - Real.sqrt y <
        Real.sqrt (((q : ℝ) - 1) * (1 - x)) - Real.sqrt x := by linarith
  have hsq_lt :
      (Real.sqrt (((q : ℝ) - 1) * (1 - y)) - Real.sqrt y) ^ 2 <
        (Real.sqrt (((q : ℝ) - 1) * (1 - x)) - Real.sqrt x) ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_nonneg hphi_y_nonneg,
      abs_of_pos (hphi_y_nonneg.trans_lt hphi_lt)])
  rw [← mul_mrrwWeight_eq_sq hq (hx0.trans hxy.le) hy_le1,
    ← mul_mrrwWeight_eq_sq hq hx0 hx_le1] at hsq_lt
  exact lt_of_mul_lt_mul_left hsq_lt hq_pos.le

private lemma mrrwWeight_pos_of_lt {q : ℕ} {δ : ℝ} (hq : 2 ≤ q) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1 - (q : ℝ)⁻¹) : 0 < mrrwWeight q δ := by
  rw [← mrrwWeight_one_sub_inv (q := q) (by omega)]
  exact mrrwWeight_strictAntiOn hq hδ0 hδ1 le_rfl

private lemma mrrwWeight_lt_one_sub_inv_of_pos {q : ℕ} {δ : ℝ} (hq : 2 ≤ q) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 - (q : ℝ)⁻¹) : mrrwWeight q δ < 1 - (q : ℝ)⁻¹ := by
  have h0 : mrrwWeight q 0 = 1 - (q : ℝ)⁻¹ := by
    simpa [one_div] using mrrwWeight_zero (q := q) (by omega)
  rw [← h0]; exact mrrwWeight_strictAntiOn hq le_rfl hδ0 hδ1

private lemma mrrwWeight_involutive {q : ℕ} {δ : ℝ} (hq : 2 ≤ q) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 - (q : ℝ)⁻¹) : mrrwWeight q (mrrwWeight q δ) = δ := by
  set u : ℝ := mrrwWeight q δ
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hδ_le1 : δ ≤ 1 := by
    have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
    linarith
  have hδ_bound : δ ≤ ((q : ℝ) - 1) * (1 - δ) := by
    have h2 : (1 - (q : ℝ)⁻¹) * (q : ℝ) = (q : ℝ) - 1 := by field_simp [hq_pos.ne']
    have h3 : δ * (q : ℝ) ≤ (q : ℝ) - 1 := by nlinarith
    linarith
  have hqu : (q : ℝ) * u = (Real.sqrt (((q : ℝ) - 1) * (1 - δ)) - Real.sqrt δ) ^ 2 :=
    mul_mrrwWeight_eq_sq hq hδ0 hδ_le1
  have hq1mu : (q : ℝ) * (1 - u) =
      (Real.sqrt (1 - δ) + Real.sqrt (((q : ℝ) - 1) * δ)) ^ 2 := by
    have h1 : (q : ℝ) * (1 - u) = (q : ℝ) - (q : ℝ) * u := by ring
    rw [h1, hqu, sub_sq, add_sq, Real.sq_sqrt (mul_nonneg hq1_pos.le (sub_nonneg.mpr hδ_le1)),
      Real.sq_sqrt hδ0, Real.sq_sqrt (sub_nonneg.mpr hδ_le1),
      Real.sq_sqrt (mul_nonneg hq1_pos.le hδ0),
      mul_assoc 2, ← Real.sqrt_mul (mul_nonneg hq1_pos.le (sub_nonneg.mpr hδ_le1)),
      mul_assoc 2, ← Real.sqrt_mul (sub_nonneg.mpr hδ_le1)]
    have hr1 : ((q : ℝ) - 1) * (1 - δ) * δ = (1 - δ) * (((q : ℝ) - 1) * δ) := by ring
    rw [hr1]; ring
  have hfac :
      ((q : ℝ) - 1) * (1 - 2 * δ) +
          ((q : ℝ) - 2) * Real.sqrt (δ * (1 - δ) * ((q : ℝ) - 1)) =
        (Real.sqrt (((q : ℝ) - 1) * (1 - δ)) - Real.sqrt δ) *
          (Real.sqrt (1 - δ) + Real.sqrt (((q : ℝ) - 1) * δ)) *
          Real.sqrt ((q : ℝ) - 1) := by
    have hA : Real.sqrt (((q : ℝ) - 1) * (1 - δ)) =
        Real.sqrt ((q : ℝ) - 1) * Real.sqrt (1 - δ) := Real.sqrt_mul hq1_pos.le (1 - δ)
    have hB : Real.sqrt (((q : ℝ) - 1) * δ) =
        Real.sqrt ((q : ℝ) - 1) * Real.sqrt δ := Real.sqrt_mul hq1_pos.le δ
    have hC : Real.sqrt (δ * (1 - δ) * ((q : ℝ) - 1)) =
        Real.sqrt δ * Real.sqrt (1 - δ) * Real.sqrt ((q : ℝ) - 1) := by
      rw [Real.sqrt_mul (mul_nonneg hδ0 (sub_nonneg.mpr hδ_le1)), Real.sqrt_mul hδ0]
    rw [hA, hB, hC]
    have hsq1 : Real.sqrt ((q : ℝ) - 1) * Real.sqrt ((q : ℝ) - 1) = (q : ℝ) - 1 :=
      Real.mul_self_sqrt hq1_pos.le
    have hsq2 : Real.sqrt (1 - δ) * Real.sqrt (1 - δ) = 1 - δ :=
      Real.mul_self_sqrt (sub_nonneg.mpr hδ_le1)
    have hsq3 : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ0
    calc ((q : ℝ) - 1) * (1 - 2 * δ) +
            ((q : ℝ) - 2) * (Real.sqrt δ * Real.sqrt (1 - δ) * Real.sqrt ((q : ℝ) - 1))
        = (Real.sqrt ((q : ℝ) - 1) * Real.sqrt ((q : ℝ) - 1)) *
            (Real.sqrt (1 - δ) * Real.sqrt (1 - δ) - Real.sqrt δ * Real.sqrt δ) +
          (Real.sqrt ((q : ℝ) - 1) * Real.sqrt ((q : ℝ) - 1) - 1) *
            (Real.sqrt δ * Real.sqrt (1 - δ) * Real.sqrt ((q : ℝ) - 1)) := by
          rw [hsq1, hsq2, hsq3]; ring
      _ = (Real.sqrt ((q : ℝ) - 1) * Real.sqrt (1 - δ) - Real.sqrt δ) *
            (Real.sqrt (1 - δ) + Real.sqrt ((q : ℝ) - 1) * Real.sqrt δ) *
            Real.sqrt ((q : ℝ) - 1) := by ring
  have hprod :
      (q : ℝ) ^ 2 * (u * (1 - u) * ((q : ℝ) - 1)) =
        (((q : ℝ) - 1) * (1 - 2 * δ) +
          ((q : ℝ) - 2) * Real.sqrt (δ * (1 - δ) * ((q : ℝ) - 1))) ^ 2 := by
    have hq1_sq : (q : ℝ) - 1 = Real.sqrt ((q : ℝ) - 1) ^ 2 := (Real.sq_sqrt hq1_pos.le).symm
    calc (q : ℝ) ^ 2 * (u * (1 - u) * ((q : ℝ) - 1))
        = ((q : ℝ) * u) * ((q : ℝ) * (1 - u)) * ((q : ℝ) - 1) := by ring
      _ = (Real.sqrt (((q : ℝ) - 1) * (1 - δ)) - Real.sqrt δ) ^ 2 *
            (Real.sqrt (1 - δ) + Real.sqrt (((q : ℝ) - 1) * δ)) ^ 2 *
            Real.sqrt ((q : ℝ) - 1) ^ 2 := by
          rw [hqu, hq1mu]; nth_rw 3 [hq1_sq]
      _ = ((Real.sqrt (((q : ℝ) - 1) * (1 - δ)) - Real.sqrt δ) *
            (Real.sqrt (1 - δ) + Real.sqrt (((q : ℝ) - 1) * δ)) *
            Real.sqrt ((q : ℝ) - 1)) ^ 2 := by ring
      _ = (((q : ℝ) - 1) * (1 - 2 * δ) +
            ((q : ℝ) - 2) * Real.sqrt (δ * (1 - δ) * ((q : ℝ) - 1))) ^ 2 := by rw [hfac]
  have hrhs_nonneg :
      0 ≤ ((q : ℝ) - 1) * (1 - 2 * δ) +
        ((q : ℝ) - 2) * Real.sqrt (δ * (1 - δ) * ((q : ℝ) - 1)) := by
    have h1 : 0 ≤ Real.sqrt (((q : ℝ) - 1) * (1 - δ)) - Real.sqrt δ :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt hδ_bound)
    rw [hfac]; positivity
  have hsqrt_u :
      (q : ℝ) * Real.sqrt (u * (1 - u) * ((q : ℝ) - 1)) =
        ((q : ℝ) - 1) * (1 - 2 * δ) +
           ((q : ℝ) - 2) * Real.sqrt (δ * (1 - δ) * ((q : ℝ) - 1)) := by
    have h1 := congrArg Real.sqrt hprod
    rw [Real.sqrt_mul (sq_nonneg (q : ℝ)), Real.sqrt_sq hq_pos.le,
      Real.sqrt_sq hrhs_nonneg] at h1
    exact h1
  rw [mrrwWeight_def]
  have hnum :
      (q : ℝ) * ((q : ℝ) - 1 - ((q : ℝ) - 2) * u -
          2 * Real.sqrt (u * (1 - u) * ((q : ℝ) - 1))) =
        (q : ℝ) ^ 2 * δ := by
    have hqu' : (q : ℝ) * u =
        (q : ℝ) - 1 - ((q : ℝ) - 2) * δ - 2 * Real.sqrt (δ * (1 - δ) * ((q : ℝ) - 1)) := by
      dsimp [u]; rw [mrrwWeight_def, mul_div_cancel₀ _ hq_pos.ne']
    calc (q : ℝ) * ((q : ℝ) - 1 - ((q : ℝ) - 2) * u -
            2 * Real.sqrt (u * (1 - u) * ((q : ℝ) - 1)))
        = (q : ℝ) * ((q : ℝ) - 1) - ((q : ℝ) - 2) * ((q : ℝ) * u) -
            2 * ((q : ℝ) * Real.sqrt (u * (1 - u) * ((q : ℝ) - 1))) := by ring
      _ = (q : ℝ) ^ 2 * δ := by rw [hqu', hsqrt_u]; ring
  rw [div_eq_iff hq_pos.ne']; nlinarith [hnum]

private lemma asymptoticHammingRate_le_qaryEntropyBase_of_gt_mrrwWeight {q : ℕ}
    {δ u : ℝ} (hq : 2 ≤ q) (hδ0 : 0 < δ) (hδ1 : δ < 1 - (q : ℝ)⁻¹)
    (hu_gt : mrrwWeight q δ < u) (hu_lt : u < 1 - (q : ℝ)⁻¹) :
    asymptoticHammingRate q δ ≤ Real.qaryEntropyBase q u := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hu0 : 0 < u := (mrrwWeight_pos_of_lt hq hδ0.le hδ1).trans hu_gt
  have hu1 : u < 1 := by
    have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
    linarith
  have hgap :
      (q : ℝ) - 1 - (q : ℝ) * δ <
        ((q : ℝ) - 2) * u + 2 * Real.sqrt (((q : ℝ) - 1) * u * (1 - u)) := by
    have hanti : mrrwWeight q u < mrrwWeight q (mrrwWeight q δ) :=
      mrrwWeight_strictAntiOn hq (mrrwWeight_pos_of_lt hq hδ0.le hδ1).le hu_gt hu_lt.le
    rw [mrrwWeight_involutive hq hδ0.le hδ1.le] at hanti
    rw [mrrwWeight_def, div_lt_iff₀ hq_pos] at hanti
    have hrad : u * (1 - u) * ((q : ℝ) - 1) = ((q : ℝ) - 1) * u * (1 - u) := by ring
    rw [hrad] at hanti; linarith
  have hcos_tendsto :
      Tendsto (fun m : ℕ ↦
        ((q : ℝ) - 2) * u +
          2 * Real.cos (Real.pi / ((m + 3 : ℕ) : ℝ)) *
            Real.sqrt (((q : ℝ) - 1) * u * (1 - u)))
        atTop (nhds (((q : ℝ) - 2) * u + 2 * Real.sqrt (((q : ℝ) - 1) * u * (1 - u)))) := by
    have hdiv : Tendsto (fun m : ℕ ↦ Real.pi / ((m + 3 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hnat : Tendsto (fun m : ℕ ↦ ((m + 3 : ℕ) : ℝ)) atTop atTop := by
        simpa [Nat.cast_add] using
          (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hnat
    have hcos : Tendsto (fun m : ℕ ↦ Real.cos (Real.pi / ((m + 3 : ℕ) : ℝ))) atTop (nhds 1) := by
      rw [← Real.cos_zero]; exact (Real.continuous_cos.tendsto 0).comp hdiv
    simpa [mul_one] using
      tendsto_const_nhds.add ((tendsto_const_nhds.mul hcos).mul tendsto_const_nhds)
  obtain ⟨m, hm_gap⟩ := (hcos_tendsto.eventually (lt_mem_nhds hgap)).exists
  set c_m : ℝ := Real.cos (Real.pi / ((m + 3 : ℕ) : ℝ))
  set Δ : ℝ := ((q : ℝ) - 2) * u + 2 * c_m * Real.sqrt (((q : ℝ) - 1) * u * (1 - u)) -
    ((q : ℝ) - 1 - (q : ℝ) * δ)
  have hΔ_pos : 0 < Δ := sub_pos.mpr hm_gap
  let rn : ℕ → ℕ := fun n ↦ ⌊u * (n : ℝ)⌋₊
  let an : ℕ → ℕ := fun n ↦ rn n - (m + 1)
  let dn : ℕ → ℕ := fun n ↦ ⌊δ * (n : ℝ)⌋₊
  have hrn_tendsto : Tendsto (fun n : ℕ ↦ (rn n : ℝ) / (n : ℝ)) atTop (nhds u) :=
    tendsto_floor_mul_div_aux hu0.le
  have hdn_tendsto : Tendsto (fun n : ℕ ↦ (dn n : ℝ) / (n : ℝ)) atTop (nhds δ) :=
    tendsto_floor_mul_div_aux hδ0.le
  have hrn_ge_ev : ∀ᶠ n : ℕ in atTop, m + 2 ≤ rn n := by
    have h1 : Tendsto (fun n : ℕ ↦ u * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hu0 (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [h1.eventually_ge_atTop ((m + 2 : ℕ) : ℝ)] with n hn
    exact Nat.le_floor hn
  have han_tendsto : Tendsto (fun n : ℕ ↦ (an n : ℝ) / (n : ℝ)) atTop (nhds u) := by
    have hsub : Tendsto (fun n : ℕ ↦ (rn n : ℝ) / (n : ℝ) - ((m + 1 : ℕ) : ℝ) / (n : ℝ))
        atTop (nhds (u - 0)) :=
      hrn_tendsto.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hrn_ge_ev] with n hn
    dsimp [an]; rw [Nat.cast_sub (by omega : m + 1 ≤ rn n), sub_div]
  have hDen_tendsto :
      Tendsto (fun n : ℕ ↦
        ((q : ℝ) - 2) * ((an n : ℝ) / n) +
          2 * c_m * Real.sqrt (((q : ℝ) - 1) * ((an n : ℝ) / n) * (1 - (rn n : ℝ) / n)) -
          ((q : ℝ) - 1 - (q : ℝ) * ((dn n : ℝ) / n)))
        atTop (nhds Δ) := by
    dsimp [Δ]
    have hrad : Tendsto (fun n : ℕ ↦ ((q : ℝ) - 1) * ((an n : ℝ) / n) * (1 - (rn n : ℝ) / n))
        atTop (nhds (((q : ℝ) - 1) * u * (1 - u))) :=
      (tendsto_const_nhds.mul han_tendsto).mul (tendsto_const_nhds.sub hrn_tendsto)
    exact ((tendsto_const_nhds.mul han_tendsto).add
      (tendsto_const_nhds.mul (Real.continuous_sqrt.tendsto _ |>.comp hrad))).sub
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hdn_tendsto))
  have hP_tendsto :
      Tendsto (fun n : ℕ ↦
        ((q : ℝ) * ((dn n : ℝ) / n)) /
          (((q : ℝ) - 2) * ((an n : ℝ) / n) +
            2 * c_m * Real.sqrt (((q : ℝ) - 1) * ((an n : ℝ) / n) * (1 - (rn n : ℝ) / n)) -
            ((q : ℝ) - 1 - (q : ℝ) * ((dn n : ℝ) / n))))
        atTop (nhds ((q : ℝ) * δ / Δ)) :=
    (tendsto_const_nhds.mul hdn_tendsto).div hDen_tendsto hΔ_pos.ne'
  have hP_lim_pos : 0 < (q : ℝ) * δ / Δ := div_pos (mul_pos hq_pos hδ0) hΔ_pos
  have hlogP_tendsto :
      Tendsto (fun n : ℕ ↦
        Real.logb q (((q : ℝ) * ((dn n : ℝ) / n)) /
          (((q : ℝ) - 2) * ((an n : ℝ) / n) +
            2 * c_m * Real.sqrt (((q : ℝ) - 1) * ((an n : ℝ) / n) * (1 - (rn n : ℝ) / n)) -
            ((q : ℝ) - 1 - (q : ℝ) * ((dn n : ℝ) / n)))) / (n : ℝ))
        atTop (nhds 0) := by
    have hlog := (Real.continuousAt_logb (b := (q : ℝ)) hP_lim_pos.ne').tendsto.comp hP_tendsto
    simpa using hlog.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hV_tendsto :
      Tendsto (fun n : ℕ ↦ Real.logb q (hammingBallVolume q n (rn n)) / (n : ℝ))
        atTop (nhds (Real.qaryEntropyBase q u)) := by
    simpa [rn, one_div] using tendsto_logb_hammingBallVolume_div hq ⟨hu0.le, by
      rw [one_div]; exact hu_lt.le⟩
  have hRHS_tendsto :
      Tendsto (fun n : ℕ ↦
        Real.logb q (((q : ℝ) * ((dn n : ℝ) / n)) /
          (((q : ℝ) - 2) * ((an n : ℝ) / n) +
            2 * c_m * Real.sqrt (((q : ℝ) - 1) * ((an n : ℝ) / n) * (1 - (rn n : ℝ) / n)) -
            ((q : ℝ) - 1 - (q : ℝ) * ((dn n : ℝ) / n)))) / (n : ℝ) +
          Real.logb q (hammingBallVolume q n (rn n)) / (n : ℝ))
        atTop (nhds (Real.qaryEntropyBase q u)) := by
    simpa [zero_add] using hlogP_tendsto.add hV_tendsto
  have hDen_ev : ∀ᶠ n : ℕ in atTop,
      0 < ((q : ℝ) - 2) * ((an n : ℝ) / n) +
        2 * c_m * Real.sqrt (((q : ℝ) - 1) * ((an n : ℝ) / n) * (1 - (rn n : ℝ) / n)) -
        ((q : ℝ) - 1 - (q : ℝ) * ((dn n : ℝ) / n)) :=
    hDen_tendsto.eventually (lt_mem_nhds hΔ_pos)
  have hdn_ev : ∀ᶠ n : ℕ in atTop, 0 < (dn n : ℝ) / n :=
    hdn_tendsto.eventually (lt_mem_nhds hδ0)
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      Real.logb q (maxHammingCodeCard q n (dn n)) / (n : ℝ) ≤
        Real.logb q (((q : ℝ) * ((dn n : ℝ) / n)) /
          (((q : ℝ) - 2) * ((an n : ℝ) / n) +
            2 * c_m * Real.sqrt (((q : ℝ) - 1) * ((an n : ℝ) / n) * (1 - (rn n : ℝ) / n)) -
            ((q : ℝ) - 1 - (q : ℝ) * ((dn n : ℝ) / n)))) / (n : ℝ) +
          Real.logb q (hammingBallVolume q n (rn n)) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hrn_ge_ev, hDen_ev, hdn_ev] with
      n hn hrn_ge hD_pos hd_pos
    have hn0 : (0 : ℝ) < n := by positivity
    have han1 : 1 ≤ an n := by dsimp [an]; omega
    have har : an n ≤ rn n := Nat.sub_le _ _
    have hrn_le : rn n ≤ n := by
      have h1 : (rn n : ℝ) ≤ u * (n : ℝ) := Nat.floor_le (mul_nonneg hu0.le hn0.le)
      have h2 : u * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hu1.le hn0.le
      have h3 : (rn n : ℝ) ≤ (n : ℝ) := h1.trans (by linarith)
      exact Nat.cast_le.mp h3
    have hsub_eq : rn n - an n + 2 = m + 3 := by dsimp [an]; omega
    have hsqrt_scale :
        Real.sqrt (((q : ℝ) - 1) * (an n : ℝ) * ((n : ℝ) - (rn n : ℝ))) =
          (n : ℝ) * Real.sqrt (((q : ℝ) - 1) * ((an n : ℝ) / n) * (1 - (rn n : ℝ) / n)) := by
      have hrad :
          ((q : ℝ) - 1) * (an n : ℝ) * ((n : ℝ) - (rn n : ℝ)) =
            (n : ℝ) ^ 2 * (((q : ℝ) - 1) * ((an n : ℝ) / n) * (1 - (rn n : ℝ) / n)) := by
        field_simp [hn0.ne']
      rw [hrad, Real.sqrt_mul (sq_nonneg (n : ℝ)), Real.sqrt_sq hn0.le]
    have hDen_scale :
        ((q : ℝ) - 2) * (an n : ℝ) +
            2 * Real.cos (Real.pi / ((rn n - an n + 2 : ℕ) : ℝ)) *
              Real.sqrt (((q : ℝ) - 1) * (an n : ℝ) * ((n : ℝ) - (rn n : ℝ))) -
            (((q : ℝ) - 1) * (n : ℝ) - (q : ℝ) * (dn n : ℝ)) =
          (n : ℝ) *
            (((q : ℝ) - 2) * ((an n : ℝ) / n) +
              2 * c_m * Real.sqrt (((q : ℝ) - 1) * ((an n : ℝ) / n) * (1 - (rn n : ℝ) / n)) -
              ((q : ℝ) - 1 - (q : ℝ) * ((dn n : ℝ) / n))) := by
      rw [hsub_eq, hsqrt_scale]; dsimp [c_m]; field_simp [hn0.ne']
    have hΛ :
        ((q : ℝ) - 1) * (n : ℝ) - (q : ℝ) * (dn n : ℝ) <
          ((q : ℝ) - 2) * (an n : ℝ) +
            2 * Real.cos (Real.pi / ((rn n - an n + 2 : ℕ) : ℝ)) *
              Real.sqrt (((q : ℝ) - 1) * (an n : ℝ) * ((n : ℝ) - (rn n : ℝ))) :=
      sub_pos.mp (by rw [hDen_scale]; exact mul_pos hn0 hD_pos)
    have hmrrw := maxHammingCodeCard_mrrw_le hq han1 har hrn_le hΛ
    have hP_eq :
        ((q : ℝ) * (dn n : ℝ)) /
            (((q : ℝ) - 2) * (an n : ℝ) +
              2 * Real.cos (Real.pi / ((rn n - an n + 2 : ℕ) : ℝ)) *
                Real.sqrt (((q : ℝ) - 1) * (an n : ℝ) * ((n : ℝ) - (rn n : ℝ))) -
              (((q : ℝ) - 1) * (n : ℝ) - (q : ℝ) * (dn n : ℝ))) =
          ((q : ℝ) * ((dn n : ℝ) / n)) /
            (((q : ℝ) - 2) * ((an n : ℝ) / n) +
              2 * c_m * Real.sqrt (((q : ℝ) - 1) * ((an n : ℝ) / n) * (1 - (rn n : ℝ) / n)) -
              ((q : ℝ) - 1 - (q : ℝ) * ((dn n : ℝ) / n))) := by
      rw [hDen_scale, show (q : ℝ) * (dn n : ℝ) = (n : ℝ) * ((q : ℝ) * ((dn n : ℝ) / n)) by
        field_simp [hn0.ne']]
      exact mul_div_mul_left _ _ hn0.ne'
    rw [hP_eq] at hmrrw
    have hP_pos :
        0 < ((q : ℝ) * ((dn n : ℝ) / n)) /
          (((q : ℝ) - 2) * ((an n : ℝ) / n) +
            2 * c_m * Real.sqrt (((q : ℝ) - 1) * ((an n : ℝ) / n) * (1 - (rn n : ℝ) / n)) -
            ((q : ℝ) - 1 - (q : ℝ) * ((dn n : ℝ) / n))) :=
      div_pos (mul_pos hq_pos hd_pos) hD_pos
    have hV_pos : (0 : ℝ) < hammingBallVolume q n (rn n) :=
      Nat.cast_pos.mpr (hammingBallVolume_pos q n (rn n))
    have hA_pos : (0 : ℝ) < maxHammingCodeCard q n (dn n) :=
      Nat.cast_pos.mpr (maxHammingCodeCard_pos (by omega) n (dn n))
    have hlog := Real.logb_le_logb_of_le hq1 hA_pos hmrrw
    rw [Real.logb_mul hP_pos.ne' hV_pos.ne'] at hlog
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog hn0.le
  rw [asymptoticHammingRate_def]
  calc liminf (fun n : ℕ ↦ Real.logb q (maxHammingCodeCard q n (dn n)) / (n : ℝ)) atTop
      ≤ liminf (fun n : ℕ ↦
          Real.logb q (((q : ℝ) * ((dn n : ℝ) / n)) /
            (((q : ℝ) - 2) * ((an n : ℝ) / n) +
              2 * c_m * Real.sqrt (((q : ℝ) - 1) * ((an n : ℝ) / n) * (1 - (rn n : ℝ) / n)) -
              ((q : ℝ) - 1 - (q : ℝ) * ((dn n : ℝ) / n)))) / (n : ℝ) +
            Real.logb q (hammingBallVolume q n (rn n)) / (n : ℝ)) atTop :=
        liminf_le_liminf hle_ev (isBoundedUnder_ge_hammingRateSeq hq δ)
          hRHS_tendsto.isCoboundedUnder_ge
    _ = Real.qaryEntropyBase q u := hRHS_tendsto.liminf_eq

/-- **First McEliece--Rodemich--Rumsey--Welch (MRRW) Linear Programming Bound**
(McEliece, Rodemich, Rumsey, and Welch 1977 for $q = 2$; Aaltonen 1990 for general $q \ge 2$):
for every alphabet size $q \ge 2$ and normalized minimum Hamming distance
$0 \le \delta < 1 - q^{-1}$, the asymptotic Hamming coding rate satisfies
$R_q^{\mathrm{H}}(\delta) \le
H_q\bigl(\frac{1}{q}(q - 1 - (q - 2)\delta - 2\sqrt{\delta(1 - \delta)(q - 1)})\bigr)$. -/
theorem asymptoticHammingRate_le_mrrw {q : ℕ} {δ : ℝ} (hq : 2 ≤ q) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1 - (q : ℝ)⁻¹) :
    asymptoticHammingRate q δ ≤ mrrwRateBound q δ := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · rw [asymptoticHammingRate_zero_eq_mrrwRateBound hq]
  · set u₀ : ℝ := mrrwWeight q δ
    set θ : ℝ := 1 - (q : ℝ)⁻¹
    have hu₀_lt : u₀ < θ := mrrwWeight_lt_one_sub_inv_of_pos hq hδ_pos hδ1.le
    have hgap_pos : 0 < θ - u₀ := sub_pos.mpr hu₀_lt
    let useq : ℕ → ℝ := fun k ↦ u₀ + (θ - u₀) / ((k : ℝ) + 2)
    have huseq_tendsto : Tendsto useq atTop (nhds u₀) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (θ - u₀) / ((k : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [useq] using (tendsto_const_nhds (x := u₀)).add hdiv
    have hH_tendsto : Tendsto (fun k : ℕ ↦ Real.qaryEntropyBase q (useq k))
        atTop (nhds (mrrwRateBound q δ)) :=
      ((Real.qaryEntropyBase_continuous q).continuousAt.tendsto).comp huseq_tendsto
    refine ge_of_tendsto hH_tendsto (Eventually.of_forall fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hfrac_pos : 0 < (θ - u₀) / ((k : ℝ) + 2) := div_pos hgap_pos hk_pos
    have hfrac_lt : (θ - u₀) / ((k : ℝ) + 2) < θ - u₀ := div_lt_self hgap_pos (by linarith)
    exact asymptoticHammingRate_le_qaryEntropyBase_of_gt_mrrwWeight hq hδ_pos hδ1
      (by dsimp [useq]; linarith) (by dsimp [useq]; linarith)

/-- Closed-interval form of the first $q$-ary MRRW bound on $[0, 1 - q^{-1}]$. -/
theorem asymptoticHammingRate_le_mrrw_of_le {q : ℕ} {δ : ℝ} (hq : 2 ≤ q) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 - (q : ℝ)⁻¹) :
    asymptoticHammingRate q δ ≤ mrrwRateBound q δ := by
  rcases eq_or_lt_of_le hδ1 with rfl | hlt
  · rw [asymptoticHammingRate_one_sub_inv_eq_mrrwRateBound hq]
  · exact asymptoticHammingRate_le_mrrw hq hδ0 hlt

end FirstMRRWBound

end InformationTheory
