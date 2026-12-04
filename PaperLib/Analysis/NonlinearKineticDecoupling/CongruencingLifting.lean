module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BilinearInterpolation

import Mathlib.Algebra.Polynomial.Div

/-!
# Congruence Lifting via Lower-Degree `p`-Adic Decoupling

This module proves the congruence-lifting inequalities for the bilinear `p`-adic decoupling
constants `B_r(p, k, N; a, b)`:

1. **`padicBilinearConst_lower_decoupling`**: for prime `p > k`, `1 ≤ r < k`, and scales
   satisfying `r * a' ≤ (r + 1) * a` and `r * a' ≤ (k - r + 1) * b`,
   `B_r(a, b; N) ≤ D_r(p, a' - a)^(r(r+1)/(k(k+1))) * B_r(a', b; N)`.
2. **`padicBilinearConst_one_lift`**: at `r = 1`, iterating the lifting step using
   `D_1(p, M) ≤ 1` yields the lossless lift `B_1(a, b; N) ≤ B_1(a', b; N)` for `a' ≤ k * b`.
3. **`padicBilinearConst_iterated_lift`**: under a lower-degree decoupling bound
   `D_r(p, M) ≤ C * p^(ε * M)`, iterating `2 * r * d` lifting steps lifts `a` to any
   `a' ≤ 2^d * a` satisfying `r * a' ≤ (k - r + 1) * b` with factor
   `C^(2 * r * d) * p^(ε * (a' - a))`.

## Main declarations

- `MeasureTheory.padicBilinearConst_lower_decoupling`: single-step lower-degree decoupling
  congruence lift for `B_r(p, k, N; a, b)`.
- `MeasureTheory.padicBilinearConst_one_lift`: lossless iterated congruence lift at `r = 1`.
- `MeasureTheory.padicBilinearConst_iterated_lift`: dyadic iterated congruence lift for
  `1 ≤ r < k` under a lower-degree decoupling bound.
-/

public section

namespace MeasureTheory

/-! ### Section 1: Polynomial Lifting over `ZMod (p ^ (k * N))` -/

private lemma hockey_stick_choose (n : ℕ) :
    ∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), (n + i).choose i = (n + j + 1).choose j
  | 0 => by simp
  | j + 1 => by
    calc ∑ i ∈ Finset.range (j + 2), (n + i).choose i
        = (n + j + 1).choose j + (n + j + 1).choose (j + 1) := by
          rw [Finset.sum_range_succ, hockey_stick_choose n j,
            show n + (j + 1) = n + j + 1 by omega]
      _ = (n + (j + 1) + 1).choose (j + 1) := by
          rw [show n + (j + 1) + 1 = (n + j + 1) + 1 by omega]
          exact (Nat.choose_succ_succ (n + j + 1) j).symm

private lemma isUnit_zmod_prime_pow_of_not_dvd {p M : ℕ} (hp : p.Prime) {a : ℕ}
    (hndvd : ¬ p ∣ a) : IsUnit (a : ZMod (p ^ M)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right M

private lemma isUnit_sub_zmod_prime_pow {p M a b : ℕ} [NeZero p] (hp : p.Prime) (hM : 1 ≤ M)
    (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b)) (hsep : ξ.val % p ≠ η.val % p) :
    IsUnit ((ξ.val : ZMod (p ^ M)) - (η.val : ZMod (p ^ M))) := by
  set δ : ZMod (p ^ M) := (ξ.val : ZMod (p ^ M)) - (η.val : ZMod (p ^ M))
  rw [← ZMod.natCast_zmod_val δ]
  refine isUnit_zmod_prime_pow_of_not_dvd hp fun hdvd ↦ hsep ?_
  let π : ZMod (p ^ M) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have hπ0 : π δ = 0 := by
    rw [← ZMod.natCast_zmod_val δ, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hπsub : π δ = (ξ.val : ZMod p) - (η.val : ZMod p) := by
    simp only [δ, map_sub, map_natCast]
  have heq : (ξ.val : ZMod p) = (η.val : ZMod p) := sub_eq_zero.mp (hπsub.symm.trans hπ0)
  have hval := congrArg ZMod.val heq
  simpa only [ZMod.val_natCast] using hval

private lemma prime_le_of_dvd_factorial {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, p ∣ k.factorial → p ≤ k
  | 0, h => absurd (Nat.le_of_dvd Nat.zero_lt_one h) (by have := hp.two_le; omega)
  | k + 1, h => by
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos k) h1
    · exact (prime_le_of_dvd_factorial hp k h2).trans (Nat.le_succ k)

private lemma isUnit_choose_zmod_prime_pow {p M k r : ℕ} (hp : p.Prime) (hkp : k < p)
    (hrk : r ≤ k) : IsUnit ((Nat.choose k r : ℕ) : ZMod (p ^ M)) := by
  refine isUnit_zmod_prime_pow_of_not_dvd hp fun hdvd ↦ ?_
  have hfac : p ∣ k.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hrk]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hle : p ≤ k := prime_le_of_dvd_factorial hp k hfac
  omega

private noncomputable def invTruncPoly {R : Type*} [CommRing R] (r : ℕ) (δinv : R) :
    Polynomial R :=
  ∑ j ∈ Finset.range (r + 1), Polynomial.C ((-1 : R) ^ j * δinv ^ (j + 1)) * Polynomial.X ^ j

private lemma invTruncPoly_coeff {R : Type*} [CommRing R] (r : ℕ) (δinv : R) (j : ℕ) :
    (invTruncPoly r δinv).coeff j = if j ≤ r then (-1 : R) ^ j * δinv ^ (j + 1) else 0 := by
  dsimp only [invTruncPoly]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma mul_invTruncPoly {R : Type*} [CommRing R] (r : ℕ) {δ δinv : R}
    (hδ : δ * δinv = 1) :
    (Polynomial.C δ + Polynomial.X) * invTruncPoly r δinv =
      1 + Polynomial.C ((-1 : R) ^ r * δinv ^ (r + 1)) * Polynomial.X ^ (r + 1) := by
  ext j
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_one, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  cases j with
  | zero =>
    have hne : 0 ≠ r + 1 := (Nat.succ_ne_zero r).symm
    simp only [Polynomial.coeff_X_mul_zero, add_zero, invTruncPoly_coeff, Nat.zero_le, ↓reduceIte,
      pow_zero, zero_add, pow_one, one_mul, hne, hδ]
  | succ m =>
    rw [Polynomial.coeff_X_mul, invTruncPoly_coeff, invTruncPoly_coeff]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    by_cases hm : m + 1 ≤ r
    · have hm' : m ≤ r := by omega
      have hne : m + 1 ≠ r + 1 := by omega
      simp only [hm, hm', hne, ↓reduceIte]
      calc δ * ((-1 : R) ^ (m + 1) * δinv ^ (m + 1 + 1)) + (-1 : R) ^ m * δinv ^ (m + 1)
          = (δ * δinv) * (-1 : R) ^ (m + 1) * δinv ^ (m + 1) +
              (-1 : R) ^ m * δinv ^ (m + 1) := by rw [pow_succ]; ring
        _ = 0 := by rw [hδ, pow_succ]; ring
    · by_cases hmr : m = r
      · subst hmr
        simp only [hm, le_rfl, ↓reduceIte, mul_zero, zero_add]
      · have hm' : ¬ m ≤ r := by omega
        have hne : m + 1 ≠ r + 1 := by omega
        simp only [hm, hm', hne, ↓reduceIte, mul_zero, add_zero]

private lemma pow_mul_invTruncPoly_pow_coeff {R : Type*} [CommRing R] (r m : ℕ) {δ δinv : R}
    (hδ : δ * δinv = 1) {j : ℕ} (hj : j ≤ r) :
    ((Polynomial.C δ + Polynomial.X) ^ m * invTruncPoly r δinv ^ m).coeff j =
      if j = 0 then 1 else 0 := by
  rw [← mul_pow, mul_invTruncPoly r hδ, add_comm 1, add_pow, ← Polynomial.lcoeff_apply,
    map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single 0]
  · simp [Polynomial.coeff_one]
  · intro i _ hi0
    have hgt : j < (r + 1) * i := by
      have : 1 ≤ i := Nat.pos_of_ne_zero hi0
      nlinarith
    rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
    simp only [hgt.ne, ↓reduceIte, zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h

private lemma invTruncPoly_pow_coeff {R : Type*} [CommRing R] (r : ℕ) (δinv : R) :
    ∀ m : ℕ, 1 ≤ m → ∀ j ≤ r,
      (invTruncPoly r δinv ^ m).coeff j =
        (-1 : R) ^ j * ((Nat.choose (m + j - 1) j : ℕ) : R) * δinv ^ (m + j)
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, j, hj => by
    rw [pow_one, invTruncPoly_coeff]
    simp only [hj, ↓reduceIte]
    rw [show 1 + j - 1 = j by omega, Nat.choose_self, Nat.cast_one, mul_one, add_comm 1 j]
  | m + 2, _, j, hj => by
    rw [pow_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (invTruncPoly r δinv ^ (m + 1)).coeff a * (invTruncPoly r δinv).coeff b) j]
    have hterm : ∀ i ∈ Finset.range (j + 1),
        (invTruncPoly r δinv ^ (m + 1)).coeff i * (invTruncPoly r δinv).coeff (j - i) =
          (-1 : R) ^ j * δinv ^ (m + 2 + j) * ((Nat.choose (m + i) i : ℕ) : R) := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hir : i ≤ r := hij.trans hj
      have hjir : j - i ≤ r := (Nat.sub_le j i).trans hj
      rw [invTruncPoly_pow_coeff r δinv (m + 1) (by omega) i hir, invTruncPoly_coeff]
      simp only [hjir, ↓reduceIte, show m + 1 + i - 1 = m + i by omega]
      have hsign : (-1 : R) ^ i * (-1 : R) ^ (j - i) = (-1 : R) ^ j := by
        rw [← pow_add, Nat.add_sub_of_le hij]
      have hpow : δinv ^ (m + 1 + i) * δinv ^ (j - i + 1) = δinv ^ (m + 2 + j) := by
        rw [← pow_add]; congr 1; omega
      calc (-1 : R) ^ i * ((Nat.choose (m + i) i : ℕ) : R) * δinv ^ (m + 1 + i) *
            ((-1 : R) ^ (j - i) * δinv ^ (j - i + 1))
          = ((-1 : R) ^ i * (-1 : R) ^ (j - i)) *
              (δinv ^ (m + 1 + i) * δinv ^ (j - i + 1)) *
              ((Nat.choose (m + i) i : ℕ) : R) := by ring
        _ = (-1 : R) ^ j * δinv ^ (m + 2 + j) * ((Nat.choose (m + i) i : ℕ) : R) := by
          rw [hsign, hpow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum, hockey_stick_choose m j]
    rw [show m + 2 + j - 1 = m + j + 1 by omega]
    ring

private lemma exists_lift_poly (p k r N a a' b : ℕ) [NeZero p]
    (hp : p.Prime) (hkp : k < p) (hr1 : 1 ≤ r) (hrk : r < k)
    (ha1 : 1 ≤ a) (haa' : a ≤ a') (ha'N : a' ≤ N)
    (hstep : r * a' ≤ (r + 1) * a) (hcond : r * a' ≤ (k - r + 1) * b)
    (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b)) (hsep : ξ.val % p ≠ η.val % p)
    (w : Fin r → ZMod (p ^ (r * (a' - a)))) :
    ∃ (shift : Fin k → ZMod (p ^ (k * N))) (cξ cη : ZMod (p ^ (k * N))),
      (∀ n : ZMod (p ^ (k * N)), n.val % p ^ b = η.val % p ^ b →
        ∑ j : Fin k, shift j * n ^ (j.val + 1) = cη) ∧
      (∀ n : ZMod (p ^ (k * N)), n.val % p ^ a = ξ.val % p ^ a →
        zmodChar (p ^ (k * N)) (∑ j : Fin k, shift j * n ^ (j.val + 1)) =
          zmodChar (p ^ (k * N)) cξ *
          zmodChar (p ^ (r * (a' - a)))
            (∑ t : Fin r, w t *
              ((n.val / p ^ a : ℕ) : ZMod (p ^ (r * (a' - a)))) ^ (t.val + 1))) := by
  let R := ZMod (p ^ (k * N))
  set m : ℕ := k - r + 1
  have hm1 : 1 ≤ m := by omega
  have hkm : m + (r - 1) = k := by omega
  have hkN_ge : r * a' ≤ k * N := Nat.mul_le_mul hrk.le ha'N
  have hkN_pos : 1 ≤ k * N := by nlinarith
  let ξ₀ : R := (ξ.val : R)
  let η₀ : R := (η.val : R)
  let δ : R := ξ₀ - η₀
  have hδ_unit : IsUnit δ := isUnit_sub_zmod_prime_pow hp hkN_pos ξ η hsep
  obtain ⟨δinv, hδ⟩ := hδ_unit.exists_right_inv
  let S : Polynomial R := invTruncPoly r δinv ^ m
  have hSr_eq : S.coeff r = (-1 : R) ^ r * ((Nat.choose k r : ℕ) : R) * δinv ^ (k + 1) := by
    have h := invTruncPoly_pow_coeff r δinv m hm1 r le_rfl
    have h1 : m + r - 1 = k := by omega
    have h2 : m + r = k + 1 := by omega
    dsimp only [S]
    rw [h1, h2] at h
    exact h
  have hSr_unit : IsUnit (S.coeff r) := by
    rw [hSr_eq]
    have hu1 : IsUnit ((-1 : R) ^ r) := isUnit_one.neg.pow r
    have hu2 : IsUnit ((Nat.choose k r : ℕ) : R) :=
      isUnit_choose_zmod_prime_pow hp hkp hrk.le
    have hu3 : IsUnit (δinv ^ (k + 1)) :=
      (isUnit_iff_exists_inv.mpr ⟨δ, by rw [mul_comm, hδ]⟩).pow (k + 1)
    exact (hu1.mul hu2).mul hu3
  obtain ⟨u_inv, hu_inv⟩ := hSr_unit.exists_left_inv
  let D₀ : Polynomial R :=
    ∑ t : Fin r,
      Polynomial.C (((p ^ ((r - (t.val + 1)) * a) : ℕ) : R) * ((w t).val : R)) *
        Polynomial.X ^ (t.val + 1)
  let d₀ : R := -(u_inv * (S * D₀).coeff r)
  let D : Polynomial R := Polynomial.C d₀ + D₀
  have hSD_r : (S * D).coeff r = 0 := by
    rw [show S * D = S * Polynomial.C d₀ + S * D₀ from mul_add _ _ _,
      Polynomial.coeff_add, Polynomial.coeff_mul_C]
    calc S.coeff r * d₀ + (S * D₀).coeff r
        = -(u_inv * S.coeff r) * (S * D₀).coeff r + (S * D₀).coeff r := by
          dsimp only [d₀]; ring
      _ = 0 := by rw [hu_inv]; ring
  let T : Polynomial R :=
    ∑ j ∈ Finset.range r, Polynomial.C ((S * D).coeff j) * Polynomial.X ^ j
  have hT_coeff : ∀ j : ℕ, T.coeff j = if j < r then (S * D).coeff j else 0 := by
    intro j
    dsimp only [T]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  have hT_eq : ∀ j ≤ r, T.coeff j = (S * D).coeff j := by
    intro j hj
    rw [hT_coeff]
    by_cases hlt : j < r
    · simp only [hlt, ↓reduceIte]
    · have hjeq : j = r := by omega
      subst hjeq
      simp only [lt_irrefl, ↓reduceIte, hSD_r]
  have hdiv : Polynomial.X ^ (r + 1) ∣ (Polynomial.C δ + Polynomial.X) ^ m * T - D := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp hj
    rw [Polynomial.coeff_sub, sub_eq_zero]
    have h1 : ((Polynomial.C δ + Polynomial.X) ^ m * T).coeff j =
        ((Polynomial.C δ + Polynomial.X) ^ m * (S * D)).coeff j := by
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx2 : x.2 ≤ r := by
        have := Finset.mem_antidiagonal.mp hx
        omega
      rw [hT_eq x.2 hx2]
    rw [h1, ← mul_assoc, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (0, j)]
    · rw [pow_mul_invTruncPoly_pow_coeff r m hδ (Nat.zero_le r)]
      simp
    · intro x hx hx0
      have hsum := Finset.mem_antidiagonal.mp hx
      have hx1_ne : x.1 ≠ 0 := by
        intro h0
        apply hx0
        exact Prod.ext h0 (by omega)
      have hx1_le : x.1 ≤ r := by omega
      rw [pow_mul_invTruncPoly_pow_coeff r m hδ hx1_le]
      simp [hx1_ne]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add j)) h
  obtain ⟨H, hH⟩ := hdiv
  have hpoly_id : (Polynomial.C δ + Polynomial.X) ^ m * T = D + Polynomial.X ^ (r + 1) * H :=
    eq_add_of_sub_eq' hH
  let P : Polynomial R :=
    (Polynomial.X - Polynomial.C η₀) ^ m * T.comp (Polynomial.X - Polynomial.C ξ₀)
  have hP_deg : P.natDegree ≤ k := by
    have hT_deg : T.natDegree ≤ r - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hT_coeff]
      have : ¬ j < r := by omega
      simp only [this, ↓reduceIte]
    have hlin_deg : ∀ c : R, (Polynomial.X - Polynomial.C c).natDegree ≤ 1 := by
      intro c
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le Polynomial.natDegree_X_le (by simp))
    have hcomp_deg : (T.comp (Polynomial.X - Polynomial.C ξ₀)).natDegree ≤ r - 1 := by
      calc (T.comp (Polynomial.X - Polynomial.C ξ₀)).natDegree
          ≤ T.natDegree * (Polynomial.X - Polynomial.C ξ₀).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ (r - 1) * 1 := Nat.mul_le_mul hT_deg (hlin_deg ξ₀)
        _ = r - 1 := mul_one _
    have hpow_deg : ((Polynomial.X - Polynomial.C η₀) ^ m).natDegree ≤ m := by
      calc ((Polynomial.X - Polynomial.C η₀) ^ m).natDegree
          ≤ m * (Polynomial.X - Polynomial.C η₀).natDegree := Polynomial.natDegree_pow_le
        _ ≤ m * 1 := Nat.mul_le_mul_left m (hlin_deg η₀)
        _ = m := mul_one m
    calc P.natDegree
        ≤ ((Polynomial.X - Polynomial.C η₀) ^ m).natDegree +
            (T.comp (Polynomial.X - Polynomial.C ξ₀)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ m + (r - 1) := Nat.add_le_add hpow_deg hcomp_deg
      _ = k := hkm
  have hP_eval : ∀ n : R,
      P.eval n = P.coeff 0 + ∑ j : Fin k, P.coeff (j.val + 1) * n ^ (j.val + 1) := by
    intro n
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg), Finset.sum_range_succ',
      pow_zero, mul_one, add_comm]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun j ↦ P.coeff (j + 1) * n ^ (j + 1)) k).symm
  let scale : R := ((p ^ (k * N - r * a') : ℕ) : R)
  refine ⟨fun j ↦ scale * P.coeff (j.val + 1), scale * (d₀ - P.coeff 0), -(scale * P.coeff 0),
    ?_, ?_⟩
  · intro n hn
    have hsum : ∑ j : Fin k, scale * P.coeff (j.val + 1) * n ^ (j.val + 1) =
        scale * P.eval n - scale * P.coeff 0 := by
      have h1 : ∑ j : Fin k, scale * P.coeff (j.val + 1) * n ^ (j.val + 1) =
          scale * ∑ j : Fin k, P.coeff (j.val + 1) * n ^ (j.val + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hP_eval n]; ring
    rw [hsum]
    have hdiff_η : n - η₀ = ((p ^ b : ℕ) : R) *
        (((n.val / p ^ b : ℕ) : R) - ((η.val / p ^ b : ℕ) : R)) := by
      have h1 : (n : R) = ((p ^ b : ℕ) : R) * ((n.val / p ^ b : ℕ) : R) +
          ((n.val % p ^ b : ℕ) : R) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val n, ← Nat.div_add_mod n.val (p ^ b)]
        push_cast; rfl
      have h2 : η₀ = ((p ^ b : ℕ) : R) * ((η.val / p ^ b : ℕ) : R) +
          ((η.val % p ^ b : ℕ) : R) := by
        dsimp only [η₀]
        conv_lhs => rw [← Nat.div_add_mod η.val (p ^ b)]
        push_cast; rfl
      conv_lhs => rw [h1, h2, hn]
      ring
    have hzero : scale * (n - η₀) ^ m = 0 := by
      rw [hdiff_η, mul_pow, ← mul_assoc]
      have hfac : scale * ((p ^ b : ℕ) : R) ^ m = 0 := by
        have hpow : scale * ((p ^ b : ℕ) : R) ^ m =
            ((p ^ (k * N - r * a' + b * m) : ℕ) : R) := by
          dsimp only [scale]; push_cast; rw [← pow_mul, ← pow_add]
        rw [hpow, ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow p (by rw [mul_comm b m]; omega)
      rw [hfac, zero_mul]
    have hPeval : P.eval n = (n - η₀) ^ m * T.eval (n - ξ₀) := by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp]
    rw [hPeval, ← mul_assoc, hzero, zero_mul, zero_sub]
  · intro n hn
    have hsum : ∑ j : Fin k, scale * P.coeff (j.val + 1) * n ^ (j.val + 1) =
        scale * P.eval n - scale * P.coeff 0 := by
      have h1 : ∑ j : Fin k, scale * P.coeff (j.val + 1) * n ^ (j.val + 1) =
          scale * ∑ j : Fin k, P.coeff (j.val + 1) * n ^ (j.val + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hP_eval n]; ring
    have hdiff_ξ : n - ξ₀ = ((p ^ a : ℕ) : R) * ((n.val / p ^ a : ℕ) : R) := by
      have hξmod : ξ.val % p ^ a = ξ.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ)
      have hnat : n.val = ξ.val + p ^ a * (n.val / p ^ a) := by
        rw [← hξmod, ← hn, add_comm]; exact (Nat.div_add_mod n.val (p ^ a)).symm
      have hcast : (n : R) = ξ₀ + ((p ^ a : ℕ) : R) * ((n.val / p ^ a : ℕ) : R) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val n, hnat]
        push_cast; rfl
      exact sub_eq_of_eq_add' hcast
    have hPeval : P.eval n = D.eval (n - ξ₀) + (n - ξ₀) ^ (r + 1) * H.eval (n - ξ₀) := by
      have h1 : P.eval n = ((Polynomial.C δ + Polynomial.X) ^ m * T).eval (n - ξ₀) := by
        simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp, δ]
        congr 2; ring
      rw [h1, hpoly_id]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hrem : scale * ((n - ξ₀) ^ (r + 1) * H.eval (n - ξ₀)) = 0 := by
      rw [hdiff_ξ, mul_pow, ← mul_assoc, ← mul_assoc]
      have hfac : scale * ((p ^ a : ℕ) : R) ^ (r + 1) = 0 := by
        have hpow : scale * ((p ^ a : ℕ) : R) ^ (r + 1) =
            ((p ^ (k * N - r * a' + a * (r + 1)) : ℕ) : R) := by
          dsimp only [scale]; push_cast; rw [← pow_mul, ← pow_add]
        rw [hpow, ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow p (by rw [mul_comm a (r + 1)]; omega)
      rw [hfac, zero_mul, zero_mul]
    set S_nat : ℕ := ∑ t : Fin r, (w t).val * (n.val / p ^ a) ^ (t.val + 1)
    have hDeval : scale * D.eval (n - ξ₀) =
        scale * d₀ + ((p ^ (k * N - r * (a' - a)) * S_nat : ℕ) : R) := by
      have hD0 : D.eval (n - ξ₀) = d₀ + D₀.eval (n - ξ₀) := by
        simp only [D, Polynomial.eval_add, Polynomial.eval_C]
      rw [hD0, mul_add]
      congr 1
      have hD0_eval : D₀.eval (n - ξ₀) =
          ∑ t : Fin r, ((p ^ ((r - (t.val + 1)) * a) : ℕ) : R) * ((w t).val : R) *
            (n - ξ₀) ^ (t.val + 1) := by
        dsimp only [D₀]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      rw [hD0_eval, Finset.mul_sum]
      simp only [S_nat, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hdiff_ξ, mul_pow, Nat.cast_pow, ← pow_mul]
      have hexp : k * N - r * a' + (r - (t.val + 1)) * a + a * (t.val + 1) =
          k * N - r * (a' - a) := by
        have ht : t.val + 1 ≤ r := t.isLt
        have h1 : (r - (t.val + 1)) * a + a * (t.val + 1) = r * a := by
          calc (r - (t.val + 1)) * a + a * (t.val + 1)
              = (r - (t.val + 1) + (t.val + 1)) * a := by ring
            _ = r * a := by rw [Nat.sub_add_cancel ht]
        have h2 : r * a ≤ r * a' := Nat.mul_le_mul_left r haa'
        have h3 : r * (a' - a) = r * a' - r * a := Nat.mul_sub r a' a
        omega
      dsimp only [scale]
      push_cast
      calc (p : R) ^ (k * N - r * a') *
            ((p : R) ^ ((r - (t.val + 1)) * a) * ((w t).val : R) *
              ((p : R) ^ (a * (t.val + 1)) * ((n.val / p ^ a : ℕ) : R) ^ (t.val + 1)))
          = (p : R) ^ (k * N - r * a' + (r - (t.val + 1)) * a + a * (t.val + 1)) *
              (((w t).val : R) * ((n.val / p ^ a : ℕ) : R) ^ (t.val + 1)) := by
            rw [pow_add, pow_add]; ring
        _ = (p : R) ^ (k * N - r * (a' - a)) *
              (((w t).val : R) * ((n.val / p ^ a : ℕ) : R) ^ (t.val + 1)) := by rw [hexp]
    have htotal : ∑ j : Fin k, scale * P.coeff (j.val + 1) * n ^ (j.val + 1) =
        scale * (d₀ - P.coeff 0) + ((p ^ (k * N - r * (a' - a)) * S_nat : ℕ) : R) := by
      rw [hsum, hPeval, mul_add, hrem, add_zero, hDeval]; ring
    rw [htotal, zmodChar_add]
    congr 1
    have hmul_eq : p ^ (k * N - r * (a' - a)) * p ^ (r * (a' - a)) = p ^ (k * N) := by
      have hle : r * (a' - a) ≤ k * N := (Nat.mul_le_mul_left r (Nat.sub_le a' a)).trans hkN_ge
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hscale := zmodChar_mul_scale
      (Q₁ := p ^ (k * N - r * (a' - a))) (Q₂ := p ^ (r * (a' - a))) S_nat
    have hLHS :
        zmodChar (p ^ (k * N)) ((p ^ (k * N - r * (a' - a)) * S_nat : ℕ) : R) =
        zmodChar (p ^ (k * N - r * (a' - a)) * p ^ (r * (a' - a)))
          ((p ^ (k * N - r * (a' - a)) * S_nat : ℕ) :
            ZMod (p ^ (k * N - r * (a' - a)) * p ^ (r * (a' - a)))) := by
      rw [zmodChar_natCast, zmodChar_natCast, hmul_eq]
    rw [hLHS, hscale]
    congr 1
    simp only [S_nat, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]

/-! ### Section 2: Lower-Degree Decoupling Lifting -/

/-- Pushforward of `f` twisted by frequency `c` along the residue class `ξ mod p^a` into
`ZMod (p ^ (r * (a' - a)))`. -/
private noncomputable def liftPush (p k r N a a' : ℕ) [NeZero p] (ξ : ZMod (p ^ a))
    (f : ZMod (p ^ (k * N)) → ℂ) (c : Fin k → ZMod (p ^ (k * N)))
    (m : ZMod (p ^ (r * (a' - a)))) : ℂ :=
  ∑ n ∈ Finset.univ.filter (fun n : ZMod (p ^ (k * N)) ↦
      n.val % p ^ a = ξ.val % p ^ a ∧
      ((n.val / p ^ a : ℕ) : ZMod (p ^ (r * (a' - a)))) = m),
    f n * zmodChar (p ^ (k * N)) (∑ j : Fin k, c j * n ^ (j.val + 1))

private lemma mod_pow_iff_div_mod' (p h a x y : ℕ) (hp : 0 < p) (hha : h ≤ a) :
    x % p ^ a = y % p ^ a ↔
      x % p ^ h = y % p ^ h ∧ (x / p ^ h) % p ^ (a - h) = (y / p ^ h) % p ^ (a - h) := by
  have hpow : p ^ a = p ^ h * p ^ (a - h) := by rw [← pow_add, Nat.add_sub_cancel' hha]
  have hph : 0 < p ^ h := pow_pos hp h
  have hdecomp : ∀ z : ℕ, z % p ^ a = z % p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h)) := by
    intro z
    have hlt : z % p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h)) < p ^ a := by
      have h1 : z % p ^ h < p ^ h := Nat.mod_lt z hph
      have h2 : (z / p ^ h) % p ^ (a - h) < p ^ (a - h) := Nat.mod_lt _ (pow_pos hp (a - h))
      calc z % p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h))
          < p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h)) := Nat.add_lt_add_right h1 _
        _ = p ^ h * ((z / p ^ h) % p ^ (a - h) + 1) := by ring
        _ ≤ p ^ h * p ^ (a - h) := Nat.mul_le_mul_left _ h2
        _ = p ^ a := hpow.symm
    have hEq : z = p ^ a * ((z / p ^ h) / p ^ (a - h)) +
        (z % p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h))) := by
      have hz1 := Nat.div_add_mod z (p ^ h)
      have hz2 := Nat.div_add_mod (z / p ^ h) (p ^ (a - h))
      calc z = p ^ h * (z / p ^ h) + z % p ^ h := hz1.symm
        _ = p ^ h * (p ^ (a - h) * ((z / p ^ h) / p ^ (a - h)) +
              (z / p ^ h) % p ^ (a - h)) + z % p ^ h := by rw [hz2]
        _ = (p ^ h * p ^ (a - h)) * ((z / p ^ h) / p ^ (a - h)) +
              (z % p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h))) := by ring
        _ = p ^ a * ((z / p ^ h) / p ^ (a - h)) +
              (z % p ^ h + p ^ h * ((z / p ^ h) % p ^ (a - h))) := by rw [hpow]
    conv_lhs => rw [hEq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  constructor
  · intro heq
    have h1 : x % p ^ h = y % p ^ h := by
      have := congrArg (· % p ^ h) heq
      simpa only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hha)] using this
    rw [hdecomp x, hdecomp y, h1] at heq
    exact ⟨h1, Nat.eq_of_mul_eq_mul_left hph (Nat.add_left_cancel heq)⟩
  · rintro ⟨h1, h2⟩
    rw [hdecomp x, hdecomp y, h1, h2]

private lemma norm_padicExt_liftPush_full (p k r N a a' : ℕ) [NeZero p]
    (ξ : ZMod (p ^ a)) (f : ZMod (p ^ (k * N)) → ℂ)
    (c shift : Fin k → ZMod (p ^ (k * N))) (cξ : ZMod (p ^ (k * N)))
    (w : Fin r → ZMod (p ^ (r * (a' - a))))
    (hphase : ∀ n : ZMod (p ^ (k * N)), n.val % p ^ a = ξ.val % p ^ a →
      zmodChar (p ^ (k * N)) (∑ j : Fin k, shift j * n ^ (j.val + 1)) =
        zmodChar (p ^ (k * N)) cξ *
        zmodChar (p ^ (r * (a' - a)))
          (∑ t : Fin r, w t *
            ((n.val / p ^ a : ℕ) : ZMod (p ^ (r * (a' - a)))) ^ (t.val + 1))) :
    ‖padicExt p k N (padicRestrict p k N a ξ f) (c + shift)‖ =
      ‖padicExt p r (a' - a) (liftPush p k r N a a' ξ f c) w‖ := by
  have hsum : padicExt p k N (padicRestrict p k N a ξ f) (c + shift) =
      zmodChar (p ^ (k * N)) cξ *
        padicExt p r (a' - a) (liftPush p k r N a a' ξ f c) w := by
    rw [padicExt_apply, padicExt_apply, Finset.mul_sum]
    simp_rw [padicRestrict_apply, liftPush, ite_mul, zero_mul, Finset.sum_mul, Finset.mul_sum]
    have hswap :
        ∑ m : ZMod (p ^ (r * (a' - a))),
          ∑ n ∈ Finset.univ.filter (fun n : ZMod (p ^ (k * N)) ↦
              n.val % p ^ a = ξ.val % p ^ a ∧
              ((n.val / p ^ a : ℕ) : ZMod (p ^ (r * (a' - a)))) = m),
            zmodChar (p ^ (k * N)) cξ *
              (f n * zmodChar (p ^ (k * N)) (∑ j : Fin k, c j * n ^ (j.val + 1)) *
                zmodChar (p ^ (r * (a' - a))) (∑ t : Fin r, w t * m ^ (t.val + 1))) =
        ∑ n : ZMod (p ^ (k * N)),
          ∑ m : ZMod (p ^ (r * (a' - a))),
            if n.val % p ^ a = ξ.val % p ^ a ∧
                ((n.val / p ^ a : ℕ) : ZMod (p ^ (r * (a' - a)))) = m then
              zmodChar (p ^ (k * N)) cξ *
                (f n * zmodChar (p ^ (k * N)) (∑ j : Fin k, c j * n ^ (j.val + 1)) *
                  zmodChar (p ^ (r * (a' - a))) (∑ t : Fin r, w t * m ^ (t.val + 1)))
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_filter _ _
    rw [hswap]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    let m₀ : ZMod (p ^ (r * (a' - a))) := ((n.val / p ^ a : ℕ) : ZMod (p ^ (r * (a' - a))))
    rw [Finset.sum_eq_single m₀]
    · by_cases hna : n.val % p ^ a = ξ.val % p ^ a
      · simp only [hna, m₀, and_true, ↓reduceIte]
        have hadd : (∑ j : Fin k, (c + shift) j * n ^ (j.val + 1)) =
            (∑ j : Fin k, c j * n ^ (j.val + 1)) +
            (∑ j : Fin k, shift j * n ^ (j.val + 1)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul]
        rw [hadd, zmodChar_add, hphase n hna]
        ring
      · simp only [hna, false_and, ↓reduceIte]
    · intro m _ hne
      rw [ite_eq_right_iff]
      rintro ⟨_, hm⟩
      exact absurd hm.symm hne
    · intro h; exact absurd (Finset.mem_univ m₀) h
  rw [hsum, norm_mul, norm_zmodChar, one_mul]

private lemma norm_padicExt_liftPush_sub (p k r N a a' : ℕ) [NeZero p]
    (hr1 : 1 ≤ r) (haa' : a ≤ a')
    (ξ : ZMod (p ^ a)) (v : ZMod (p ^ (a' - a)))
    (f : ZMod (p ^ (k * N)) → ℂ)
    (c shift : Fin k → ZMod (p ^ (k * N))) (cξ : ZMod (p ^ (k * N)))
    (w : Fin r → ZMod (p ^ (r * (a' - a))))
    (hphase : ∀ n : ZMod (p ^ (k * N)), n.val % p ^ a = ξ.val % p ^ a →
      zmodChar (p ^ (k * N)) (∑ j : Fin k, shift j * n ^ (j.val + 1)) =
        zmodChar (p ^ (k * N)) cξ *
        zmodChar (p ^ (r * (a' - a)))
          (∑ t : Fin r, w t *
            ((n.val / p ^ a : ℕ) : ZMod (p ^ (r * (a' - a)))) ^ (t.val + 1))) :
    ‖padicExt p k N
        (padicRestrict p k N a' ((ξ.val + p ^ a * v.val : ℕ) : ZMod (p ^ a')) f)
        (c + shift)‖ =
      ‖padicExt p r (a' - a)
        (padicRestrict p r (a' - a) (a' - a) v (liftPush p k r N a a' ξ f c)) w‖ := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpow : p ^ a * p ^ (a' - a) = p ^ a' := by rw [← pow_add, Nat.add_sub_cancel' haa']
  let ξ' : ZMod (p ^ a') := ((ξ.val + p ^ a * v.val : ℕ) : ZMod (p ^ a'))
  have hlt : ξ.val + p ^ a * v.val < p ^ a' := by
    calc ξ.val + p ^ a * v.val
        < p ^ a + p ^ a * v.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
      _ = p ^ a * (v.val + 1) := by ring
      _ ≤ p ^ a * p ^ (a' - a) := Nat.mul_le_mul_left _ (ZMod.val_lt v)
      _ = p ^ a' := hpow
  have hξ'_val : ξ'.val = ξ.val + p ^ a * v.val := by
    simp only [ξ', ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hdiv_r : p ^ (a' - a) ∣ p ^ (r * (a' - a)) :=
    pow_dvd_pow p (Nat.le_mul_of_pos_left _ hr1)
  have hsum : padicExt p k N (padicRestrict p k N a' ξ' f) (c + shift) =
      zmodChar (p ^ (k * N)) cξ *
        padicExt p r (a' - a)
          (padicRestrict p r (a' - a) (a' - a) v (liftPush p k r N a a' ξ f c)) w := by
    rw [padicExt_apply, padicExt_apply, Finset.mul_sum]
    simp_rw [padicRestrict_apply, liftPush, ite_mul, zero_mul, Finset.sum_mul]
    have hswap :
        ∑ m : ZMod (p ^ (r * (a' - a))),
          zmodChar (p ^ (k * N)) cξ *
          (if m.val % p ^ (a' - a) = v.val % p ^ (a' - a) then
            ∑ n ∈ Finset.univ.filter (fun n : ZMod (p ^ (k * N)) ↦
                n.val % p ^ a = ξ.val % p ^ a ∧
                ((n.val / p ^ a : ℕ) : ZMod (p ^ (r * (a' - a)))) = m),
              f n * zmodChar (p ^ (k * N)) (∑ j : Fin k, c j * n ^ (j.val + 1)) *
                zmodChar (p ^ (r * (a' - a))) (∑ t : Fin r, w t * m ^ (t.val + 1))
          else 0) =
        ∑ n : ZMod (p ^ (k * N)),
          ∑ m : ZMod (p ^ (r * (a' - a))),
            if n.val % p ^ a = ξ.val % p ^ a ∧
                ((n.val / p ^ a : ℕ) : ZMod (p ^ (r * (a' - a)))) = m ∧
                m.val % p ^ (a' - a) = v.val % p ^ (a' - a) then
              zmodChar (p ^ (k * N)) cξ *
                (f n * zmodChar (p ^ (k * N)) (∑ j : Fin k, c j * n ^ (j.val + 1)) *
                  zmodChar (p ^ (r * (a' - a))) (∑ t : Fin r, w t * m ^ (t.val + 1)))
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_filter]
      by_cases hm : m.val % p ^ (a' - a) = v.val % p ^ (a' - a)
      · simp only [hm, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hn : n.val % p ^ a = ξ.val % p ^ a ∧
            ((n.val / p ^ a : ℕ) : ZMod (p ^ (r * (a' - a)))) = m
        · simp only [hn, and_self, ↓reduceIte]
        · simp only [hn, ↓reduceIte, mul_zero]
          symm
          rw [ite_eq_right_iff]
          exact fun h ↦ absurd ⟨h.1, h.2.1⟩ hn
      · simp only [hm, ↓reduceIte, mul_zero, and_false, Finset.sum_const_zero]
    rw [hswap]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    let m₀ : ZMod (p ^ (r * (a' - a))) := ((n.val / p ^ a : ℕ) : ZMod (p ^ (r * (a' - a))))
    have hcond : n.val % p ^ a' = ξ'.val % p ^ a' ↔
        n.val % p ^ a = ξ.val % p ^ a ∧ m₀.val % p ^ (a' - a) = v.val % p ^ (a' - a) := by
      rw [mod_pow_iff_div_mod' p a a' n.val ξ'.val hp haa', hξ'_val,
        Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (pow_pos hp a),
        Nat.div_eq_of_lt (ZMod.val_lt ξ), zero_add]
      have hm₀ : m₀.val % p ^ (a' - a) = (n.val / p ^ a) % p ^ (a' - a) := by
        simp only [m₀, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdiv_r]
      rw [hm₀]
    rw [Finset.sum_eq_single m₀]
    · by_cases hna' : n.val % p ^ a' = ξ'.val % p ^ a'
      · have hpair := hcond.mp hna'
        simp only [hna', hpair.1, hpair.2, m₀, and_true, ↓reduceIte]
        have hadd : (∑ j : Fin k, (c + shift) j * n ^ (j.val + 1)) =
            (∑ j : Fin k, c j * n ^ (j.val + 1)) +
            (∑ j : Fin k, shift j * n ^ (j.val + 1)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul]
        rw [hadd, zmodChar_add, hphase n hpair.1]
        ring
      · have hnot : ¬(n.val % p ^ a = ξ.val % p ^ a ∧
            m₀.val % p ^ (a' - a) = v.val % p ^ (a' - a)) := fun hp' ↦ hna' (hcond.mpr hp')
        simp only [hna', ↓reduceIte]
        symm
        rw [ite_eq_right_iff]
        rintro ⟨h1, _, h3⟩
        exact absurd ⟨h1, h3⟩ hnot
    · intro m _ hne
      rw [ite_eq_right_iff]
      rintro ⟨_, hm, _⟩
      exact absurd hm.symm hne
    · intro h; exact absurd (Finset.mem_univ m₀) h
  rw [hsum, norm_mul, norm_zmodChar, one_mul]

/-- Lower-degree decoupling congruence lifting: for prime `p > k`, `1 ≤ r < k`, and scales
`1 ≤ a ≤ a' ≤ N`, `b ≤ N` satisfying `r * a' ≤ (r + 1) * a` and `r * a' ≤ (k - r + 1) * b`,
`B_r(a, b; N) ≤ D_r(p, a' - a)^(r(r+1)/(k(k+1))) * B_r(a', b; N)`. -/
theorem padicBilinearConst_lower_decoupling (p k r N a a' b : ℕ) [NeZero p]
    (hp : p.Prime) (hkp : k < p) (hr1 : 1 ≤ r) (hrk : r < k)
    (ha1 : 1 ≤ a) (haa' : a ≤ a') (ha'N : a' ≤ N) (hbN : b ≤ N)
    (hstep : r * a' ≤ (r + 1) * a) (hcond : r * a' ≤ (k - r + 1) * b) :
    padicBilinearConst p k r N a b ≤
      padicDecouplingConst p r (a' - a) ^
          (((r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) *
        padicBilinearConst p k r N a' b := by
  set q : ℕ := k * (k + 1)
  set er : ℕ := r * (r + 1)
  have hk : 1 ≤ k := by omega
  have hqpos : 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have her_pos : 0 < er := Nat.mul_pos hr1 (Nat.succ_pos r)
  have her_even : 2 ∣ er := Nat.even_mul_succ_self r |>.two_dvd
  have her2_ge1 : (1 : ℝ) ≤ ((er / 2 : ℕ) : ℝ) := by
    have : 1 ≤ er / 2 := by obtain ⟨m, hm⟩ := her_even; omega
    exact_mod_cast this
  have her2_eq : ((er / 2 : ℕ) : ℝ) = (er : ℝ) / 2 := by
    have h1 : 2 * (er / 2) = er := Nat.mul_div_cancel' her_even
    have hR : (2 : ℝ) * ((er / 2 : ℕ) : ℝ) = (er : ℝ) := by exact_mod_cast h1
    linarith
  have hp_pos : 0 < p := hp.pos
  apply padicBilinearConst_le_of_forall p k r N a b
    (mul_nonneg (Real.rpow_nonneg (padicDecouplingConst_nonneg _ _ _) _)
      (padicBilinearConst_nonneg _ _ _ _ _ _))
  intro f ξ η hsep
  choose shift cξ cη hη_shift hξ_shift using fun w : Fin r → ZMod (p ^ (r * (a' - a))) ↦
    exists_lift_poly p k r N a a' b hp hkp hr1 hrk ha1 haa' ha'N hstep hcond ξ η hsep w
  have hη_norm : ∀ (c : Fin k → ZMod (p ^ (k * N))) (w : Fin r → ZMod (p ^ (r * (a' - a)))),
      ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖ =
        ‖padicExt p k N (padicRestrict p k N b η f) c‖ := by
    intro c w
    have hsum : padicExt p k N (padicRestrict p k N b η f) (c + shift w) =
        zmodChar (p ^ (k * N)) (cη w) * padicExt p k N (padicRestrict p k N b η f) c := by
      rw [padicExt_apply, padicExt_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [padicRestrict_apply]
      by_cases hnb : n.val % p ^ b = η.val % p ^ b
      · simp only [hnb, ↓reduceIte]
        have hadd : (∑ j : Fin k, (c + shift w) j * n ^ (j.val + 1)) =
            (∑ j : Fin k, c j * n ^ (j.val + 1)) +
            (∑ j : Fin k, shift w j * n ^ (j.val + 1)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul]
        rw [hadd, zmodChar_add, hη_shift w n hnb]
        ring
      · simp only [hnb, ↓reduceIte, zero_mul, mul_zero]
    rw [hsum, norm_mul, norm_zmodChar, one_mul]
  let ξv : ZMod (p ^ (a' - a)) → ZMod (p ^ a') :=
    fun v ↦ ((ξ.val + p ^ a * v.val : ℕ) : ZMod (p ^ a'))
  have hξv_sep : ∀ v : ZMod (p ^ (a' - a)), (ξv v).val % p ≠ η.val % p := by
    intro v
    have hpow : p ^ a * p ^ (a' - a) = p ^ a' := by rw [← pow_add, Nat.add_sub_cancel' haa']
    have hlt : ξ.val + p ^ a * v.val < p ^ a' := by
      calc ξ.val + p ^ a * v.val
          < p ^ a + p ^ a * v.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
        _ = p ^ a * (v.val + 1) := by ring
        _ ≤ p ^ a * p ^ (a' - a) := Nat.mul_le_mul_left _ (ZMod.val_lt v)
        _ = p ^ a' := hpow
    have hdiv : p ∣ p ^ a := dvd_pow_self p (by omega)
    have hmod : (ξv v).val % p = ξ.val % p := by
      simp only [ξv, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have h1 := congrArg (· % p) (Nat.add_mul_mod_self_left ξ.val (p ^ a) v.val)
      simpa only [Nat.mod_mod_of_dvd _ hdiv] using h1
    rw [hmod]; exact hsep
  let B : (Fin k → ZMod (p ^ (k * N))) → ℝ :=
    fun c ↦ ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er)
  have hB0 : ∀ c, 0 ≤ B c := fun _ ↦ pow_nonneg (norm_nonneg _) _
  let A : ZMod (p ^ (a' - a)) → (Fin k → ZMod (p ^ (k * N))) → ℝ := fun v c ↦
    B c ^ ((1 : ℝ) / ((er / 2 : ℕ) : ℝ)) *
      avgLpNorm (er : ℝ)
        (padicExt p r (a' - a)
          (padicRestrict p r (a' - a) (a' - a) v (liftPush p k r N a a' ξ f c))) ^ 2
  have hA0 : ∀ v c, 0 ≤ A v c := fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg (hB0 _) _) (sq_nonneg _)
  have hpoint : ∀ c : Fin k → ZMod (p ^ (k * N)),
      ((∑ w : Fin r → ZMod (p ^ (r * (a' - a))),
          ‖padicExt p k N (padicRestrict p k N a ξ f) (c + shift w)‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖ ^ (q - er)) /
        (Fintype.card (Fin r → ZMod (p ^ (r * (a' - a)))) : ℝ)) ≤
      padicDecouplingConst p r (a' - a) ^ er *
        (∑ v : ZMod (p ^ (a' - a)), A v c) ^ ((er / 2 : ℕ) : ℝ) := by
    intro c
    have hrew :
        (∑ w : Fin r → ZMod (p ^ (r * (a' - a))),
            ‖padicExt p k N (padicRestrict p k N a ξ f) (c + shift w)‖ ^ er *
            ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖ ^ (q - er)) /
          (Fintype.card (Fin r → ZMod (p ^ (r * (a' - a)))) : ℝ) =
        B c * avgLpNorm (er : ℝ) (padicExt p r (a' - a) (liftPush p k r N a a' ξ f c)) ^ er := by
      rw [avgLpNorm_pow_nat her_pos, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hη_norm c w,
        norm_padicExt_liftPush_full p k r N a a' ξ f c (shift w) (cξ w) w (hξ_shift w)]
      dsimp only [B]; ring
    rw [hrew]
    have hdec := pow_le_pow_left₀ (avgLpNorm_nonneg _ _)
      (avgLpNorm_padicExt_le p r (a' - a) hr1 (liftPush p k r N a a' ξ f c)) er
    rw [mul_pow] at hdec
    have hL2_pow : padicFullL2Norm p r (a' - a) (liftPush p k r N a a' ξ f c) ^ er =
        (∑ v : ZMod (p ^ (a' - a)),
          avgLpNorm (er : ℝ) (padicExt p r (a' - a)
            (padicRestrict p r (a' - a) (a' - a) v (liftPush p k r N a a' ξ f c))) ^ 2) ^
          ((er / 2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, ← padicFullL2Norm_sq, ← pow_mul, Nat.mul_div_cancel' her_even]
    have hmerge : B c * (∑ v : ZMod (p ^ (a' - a)),
          avgLpNorm (er : ℝ) (padicExt p r (a' - a)
            (padicRestrict p r (a' - a) (a' - a) v (liftPush p k r N a a' ξ f c))) ^ 2) ^
          ((er / 2 : ℕ) : ℝ) =
        (∑ v : ZMod (p ^ (a' - a)), A v c) ^ ((er / 2 : ℕ) : ℝ) := by
      have her2_ne : ((er / 2 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by obtain ⟨m, hm⟩ := her_even; omega)
      have hB_pow :
          (B c ^ ((1 : ℝ) / ((er / 2 : ℕ) : ℝ))) ^ ((er / 2 : ℕ) : ℝ) = B c := by
        rw [← Real.rpow_mul (hB0 c), one_div_mul_cancel her2_ne, Real.rpow_one]
      rw [← Finset.mul_sum,
        Real.mul_rpow (Real.rpow_nonneg (hB0 c) _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        hB_pow]
    calc B c * avgLpNorm (er : ℝ) (padicExt p r (a' - a) (liftPush p k r N a a' ξ f c)) ^ er
        ≤ B c * (padicDecouplingConst p r (a' - a) ^ er *
            padicFullL2Norm p r (a' - a) (liftPush p k r N a a' ξ f c) ^ er) :=
          mul_le_mul_of_nonneg_left hdec (hB0 c)
      _ = padicDecouplingConst p r (a' - a) ^ er *
            (B c * padicFullL2Norm p r (a' - a) (liftPush p k r N a a' ξ f c) ^ er) := by ring
      _ = padicDecouplingConst p r (a' - a) ^ er *
            (∑ v : ZMod (p ^ (a' - a)), A v c) ^ ((er / 2 : ℕ) : ℝ) := by rw [hL2_pow, hmerge]
  have hLHS_eq :
      (∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er)) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) =
      (∑ c : Fin k → ZMod (p ^ (k * N)),
          ((∑ w : Fin r → ZMod (p ^ (r * (a' - a))),
            ‖padicExt p k N (padicRestrict p k N a ξ f) (c + shift w)‖ ^ er *
            ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖ ^ (q - er)) /
          (Fintype.card (Fin r → ZMod (p ^ (r * (a' - a)))) : ℝ))) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) := by
    have htrans : ∀ w : Fin r → ZMod (p ^ (r * (a' - a))),
        (∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er)) =
        ∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) (c + shift w)‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖ ^ (q - er) := fun w ↦
      (Fintype.sum_equiv (Equiv.addRight (shift w)) _ _ (fun _ ↦ rfl)).symm
    have hcard_w : (Fintype.card (Fin r → ZMod (p ^ (r * (a' - a)))) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hconst :
        (∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er)) /
          (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) =
        (∑ w : Fin r → ZMod (p ^ (r * (a' - a))),
          ((∑ c : Fin k → ZMod (p ^ (k * N)),
            ‖padicExt p k N (padicRestrict p k N a ξ f) (c + shift w)‖ ^ er *
            ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖ ^ (q - er)) /
          (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ))) /
          (Fintype.card (Fin r → ZMod (p ^ (r * (a' - a)))) : ℝ) := by
      simp_rw [← htrans]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_w]
    rw [hconst, ← Finset.sum_div, Finset.sum_comm, div_div,
      mul_comm (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ), ← div_div, Finset.sum_div]
  have hAv_bound : ∀ v : ZMod (p ^ (a' - a)),
      ((∑ c : Fin k → ZMod (p ^ (k * N)), A v c ^ ((er / 2 : ℕ) : ℝ)) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ≤
      padicBilinearConst p k r N a' b ^ q *
        padicClassL2Norm p k N a' (ξv v) f ^ er *
        padicClassL2Norm p k N b η f ^ (q - er) := by
    intro v
    have hAv_eq : ∀ c, A v c ^ ((er / 2 : ℕ) : ℝ) =
        (∑ w : Fin r → ZMod (p ^ (r * (a' - a))),
          ‖padicExt p k N (padicRestrict p k N a' (ξv v) f) (c + shift w)‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖ ^ (q - er)) /
        (Fintype.card (Fin r → ZMod (p ^ (r * (a' - a)))) : ℝ) := by
      intro c
      have her2_ne : ((er / 2 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by obtain ⟨m, hm⟩ := her_even; omega)
      dsimp only [A]
      rw [Real.mul_rpow (Real.rpow_nonneg (hB0 c) _) (sq_nonneg _),
        ← Real.rpow_mul (hB0 c), one_div_mul_cancel her2_ne, Real.rpow_one,
        Real.rpow_natCast, ← pow_mul, Nat.mul_div_cancel' her_even,
        avgLpNorm_pow_nat her_pos, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hη_norm c w,
        norm_padicExt_liftPush_sub p k r N a a' hr1 haa' ξ v f c (shift w) (cξ w) w (hξ_shift w)]
      dsimp only [B]; ring
    have havg_eq :
        (∑ c : Fin k → ZMod (p ^ (k * N)), A v c ^ ((er / 2 : ℕ) : ℝ)) /
          (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) =
        (∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a' (ξv v) f) c‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er)) /
          (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) := by
      simp_rw [hAv_eq, ← Finset.sum_div]
      rw [div_div, mul_comm (Fintype.card (Fin r → ZMod (p ^ (r * (a' - a)))) : ℝ),
        Finset.sum_comm, ← div_div, Finset.sum_div]
      have htrans : ∀ w : Fin r → ZMod (p ^ (r * (a' - a))),
          (∑ c : Fin k → ZMod (p ^ (k * N)),
            ‖padicExt p k N (padicRestrict p k N a' (ξv v) f) (c + shift w)‖ ^ er *
            ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖ ^ (q - er)) /
            (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) =
          (∑ c : Fin k → ZMod (p ^ (k * N)),
            ‖padicExt p k N (padicRestrict p k N a' (ξv v) f) c‖ ^ er *
            ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er)) /
            (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) := by
        intro w
        congr 1
        exact Fintype.sum_equiv (Equiv.addRight (shift w)) _ _ (fun _ ↦ rfl)
      simp_rw [htrans]
      have hcard_w : (Fintype.card (Fin r → ZMod (p ^ (r * (a' - a)))) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_w]
    rw [havg_eq]
    have hbil := padicBilinear_le_padicBilinearConst p k r N a' b hr1 hrk ha'N hbN f (ξv v) η
      (hξv_sep v)
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
        (Nat.cast_nonneg _)) _) hbil (Nat.cast_nonneg q)
    rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
      (Nat.cast_nonneg _)),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one,
      Real.mul_rpow (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _)
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
      Real.mul_rpow (padicBilinearConst_nonneg _ _ _ _ _ _)
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
      ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
      ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at hpow
    exact hpow
  have hsum_L2 : ∑ v : ZMod (p ^ (a' - a)), padicClassL2Norm p k N a' (ξv v) f ^ 2 =
      padicClassL2Norm p k N a ξ f ^ 2 := by
    rw [← padicClassL2Norm_partition p k N a a' haa' ξ f]
    have hpow : p ^ a * p ^ (a' - a) = p ^ a' := by rw [← pow_add, Nat.add_sub_cancel' haa']
    refine Finset.sum_bij (fun (v : ZMod (p ^ (a' - a))) _ ↦ ξv v) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro v _
      have hlt : ξ.val + p ^ a * v.val < p ^ a' := by
        calc ξ.val + p ^ a * v.val
            < p ^ a + p ^ a * v.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
          _ = p ^ a * (v.val + 1) := by ring
          _ ≤ p ^ a * p ^ (a' - a) := Nat.mul_le_mul_left _ (ZMod.val_lt v)
          _ = p ^ a' := hpow
      simp only [ξv, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast,
        Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_left]
    · intro v₁ _ v₂ _ heq
      have hlt1 : ξ.val + p ^ a * v₁.val < p ^ a' := by
        calc ξ.val + p ^ a * v₁.val
            < p ^ a + p ^ a * v₁.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
          _ = p ^ a * (v₁.val + 1) := by ring
          _ ≤ p ^ a * p ^ (a' - a) := Nat.mul_le_mul_left _ (ZMod.val_lt v₁)
          _ = p ^ a' := hpow
      have hlt2 : ξ.val + p ^ a * v₂.val < p ^ a' := by
        calc ξ.val + p ^ a * v₂.val
            < p ^ a + p ^ a * v₂.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
          _ = p ^ a * (v₂.val + 1) := by ring
          _ ≤ p ^ a * p ^ (a' - a) := Nat.mul_le_mul_left _ (ZMod.val_lt v₂)
          _ = p ^ a' := hpow
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      exact ZMod.val_injective (p ^ (a' - a))
        (Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos a) (Nat.add_left_cancel hv))
    · intro ξ' hξ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ'
      have hdiv_lt : ξ'.val / p ^ a < p ^ (a' - a) := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp_pos a), mul_comm, hpow]
        exact ZMod.val_lt ξ'
      refine ⟨((ξ'.val / p ^ a : ℕ) : ZMod (p ^ (a' - a))), Finset.mem_univ _, ?_⟩
      apply ZMod.val_injective (p ^ a')
      simp only [ξv, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      have hξmod : ξ.val % p ^ a = ξ.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ)
      have hrecon : ξ.val + p ^ a * (ξ'.val / p ^ a) = ξ'.val := by
        rw [← hξmod, ← hξ', add_comm]; exact Nat.div_add_mod ξ'.val (p ^ a)
      rw [hrecon, Nat.mod_eq_of_lt (ZMod.val_lt ξ')]
  have hmink := avg_minkowski_le (Finset.univ : Finset (ZMod (p ^ (a' - a)))) her2_ge1 A
    (fun v _ c ↦ hA0 v c)
  have hmink_bound :
      ((∑ c : Fin k → ZMod (p ^ (k * N)),
          (∑ v : ZMod (p ^ (a' - a)), A v c) ^ ((er / 2 : ℕ) : ℝ)) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
          ((1 : ℝ) / ((er / 2 : ℕ) : ℝ)) ≤
      (padicBilinearConst p k r N a' b ^ q * padicClassL2Norm p k N b η f ^ (q - er)) ^
          ((1 : ℝ) / ((er / 2 : ℕ) : ℝ)) *
        padicClassL2Norm p k N a ξ f ^ 2 := by
    have her2_pos : (0 : ℝ) < ((er / 2 : ℕ) : ℝ) := by linarith
    refine hmink.trans ?_
    calc ∑ v : ZMod (p ^ (a' - a)),
            ((∑ c, A v c ^ ((er / 2 : ℕ) : ℝ)) /
              (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
                ((1 : ℝ) / ((er / 2 : ℕ) : ℝ))
        ≤ ∑ v : ZMod (p ^ (a' - a)),
            (padicBilinearConst p k r N a' b ^ q *
              padicClassL2Norm p k N a' (ξv v) f ^ er *
              padicClassL2Norm p k N b η f ^ (q - er)) ^
                ((1 : ℝ) / ((er / 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun v _ ↦ Real.rpow_le_rpow
            (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hA0 v _) _)
              (Nat.cast_nonneg _)) (hAv_bound v) (by positivity)
      _ = ∑ v : ZMod (p ^ (a' - a)),
            (padicBilinearConst p k r N a' b ^ q * padicClassL2Norm p k N b η f ^ (q - er)) ^
                ((1 : ℝ) / ((er / 2 : ℕ) : ℝ)) *
              padicClassL2Norm p k N a' (ξv v) f ^ 2 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hrew : padicBilinearConst p k r N a' b ^ q *
              padicClassL2Norm p k N a' (ξv v) f ^ er *
              padicClassL2Norm p k N b η f ^ (q - er) =
              (padicBilinearConst p k r N a' b ^ q * padicClassL2Norm p k N b η f ^ (q - er)) *
              (padicClassL2Norm p k N a' (ξv v) f ^ 2) ^ (er / 2) := by
            rw [← pow_mul, Nat.mul_div_cancel' her_even]; ring
          rw [hrew, Real.mul_rpow (mul_nonneg (pow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
              (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)) (pow_nonneg (sq_nonneg _) _),
            ← Real.rpow_natCast _ (er / 2), ← Real.rpow_mul (sq_nonneg _),
            mul_one_div_cancel her2_pos.ne', Real.rpow_one]
      _ = (padicBilinearConst p k r N a' b ^ q * padicClassL2Norm p k N b η f ^ (q - er)) ^
              ((1 : ℝ) / ((er / 2 : ℕ) : ℝ)) *
            padicClassL2Norm p k N a ξ f ^ 2 := by
          rw [← Finset.mul_sum, hsum_L2]
  have her2_pos : (0 : ℝ) < ((er / 2 : ℕ) : ℝ) := by linarith
  have hsum_er2 :
      (∑ c : Fin k → ZMod (p ^ (k * N)),
          (∑ v : ZMod (p ^ (a' - a)), A v c) ^ ((er / 2 : ℕ) : ℝ)) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) ≤
      padicBilinearConst p k r N a' b ^ q *
        padicClassL2Norm p k N a ξ f ^ er *
        padicClassL2Norm p k N b η f ^ (q - er) := by
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hA0 _ _) _) (Nat.cast_nonneg _)) _)
      hmink_bound her2_pos.le
    rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hA0 _ _) _) (Nat.cast_nonneg _)),
      one_div_mul_cancel her2_pos.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg (mul_nonneg
        (pow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
        (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)) _) (sq_nonneg _),
      ← Real.rpow_mul (mul_nonneg (pow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
        (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)),
      one_div_mul_cancel her2_pos.ne', Real.rpow_one,
      Real.rpow_natCast, ← pow_mul, Nat.mul_div_cancel' her_even] at hpow
    linarith
  have hfull_q :
      (∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er)) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) ≤
      padicDecouplingConst p r (a' - a) ^ er *
        padicBilinearConst p k r N a' b ^ q *
        padicClassL2Norm p k N a ξ f ^ er *
        padicClassL2Norm p k N b η f ^ (q - er) := by
    rw [hLHS_eq]
    calc _ ≤ (∑ c : Fin k → ZMod (p ^ (k * N)),
              padicDecouplingConst p r (a' - a) ^ er *
                (∑ v : ZMod (p ^ (a' - a)), A v c) ^ ((er / 2 : ℕ) : ℝ)) /
            (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ ↦ hpoint c) (Nat.cast_nonneg _)
      _ = padicDecouplingConst p r (a' - a) ^ er *
            ((∑ c : Fin k → ZMod (p ^ (k * N)),
              (∑ v : ZMod (p ^ (a' - a)), A v c) ^ ((er / 2 : ℕ) : ℝ)) /
            (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) := by
          rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ padicDecouplingConst p r (a' - a) ^ er *
            (padicBilinearConst p k r N a' b ^ q *
              padicClassL2Norm p k N a ξ f ^ er *
              padicClassL2Norm p k N b η f ^ (q - er)) :=
          mul_le_mul_of_nonneg_left hsum_er2 (pow_nonneg (padicDecouplingConst_nonneg _ _ _) _)
      _ = _ := by ring
  have hroot := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
      (Nat.cast_nonneg _))
    hfull_q (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  have hD0 := padicDecouplingConst_nonneg p r (a' - a)
  have hB'0 := padicBilinearConst_nonneg p k r N a' b
  have hLξ0 := padicClassL2Norm_nonneg p k N a ξ f
  have hLη0 := padicClassL2Norm_nonneg p k N b η f
  rw [Real.mul_rpow (mul_nonneg (mul_nonneg (pow_nonneg hD0 _) (pow_nonneg hB'0 _))
      (pow_nonneg hLξ0 _)) (pow_nonneg hLη0 _),
    Real.mul_rpow (mul_nonneg (pow_nonneg hD0 _) (pow_nonneg hB'0 _)) (pow_nonneg hLξ0 _),
    Real.mul_rpow (pow_nonneg hD0 _) (pow_nonneg hB'0 _),
    ← Real.rpow_natCast _ er, ← Real.rpow_natCast _ q,
    ← Real.rpow_natCast _ er, ← Real.rpow_natCast _ (q - er),
    ← Real.rpow_mul hD0, ← Real.rpow_mul hB'0, ← Real.rpow_mul hLξ0, ← Real.rpow_mul hLη0,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one,
    mul_one_div, mul_one_div] at hroot
  exact hroot

/-! ### Section 3: Iterated Congruence Lifting -/

/-- Lossless congruence lifting at `r = 1`: for prime `p > k ≥ 2` and scales
`1 ≤ a ≤ a' ≤ min N (k * b)` with `b ≤ N`, `B_1(a, b; N) ≤ B_1(a', b; N)`. -/
theorem padicBilinearConst_one_lift (p k N a a' b : ℕ) [NeZero p]
    (hp : p.Prime) (hkp : k < p) (hk2 : 2 ≤ k)
    (ha1 : 1 ≤ a) (haa' : a ≤ a') (ha'N : a' ≤ N) (hbN : b ≤ N) (hcond : a' ≤ k * b) :
    padicBilinearConst p k 1 N a b ≤ padicBilinearConst p k 1 N a' b := by
  have haux : ∀ d a : ℕ, a' - a = d → 1 ≤ a → a ≤ a' →
      padicBilinearConst p k 1 N a b ≤ padicBilinearConst p k 1 N a' b := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a hd ha1 haa'
      by_cases heq : a = a'
      · subst heq; exact le_rfl
      · set a₁ : ℕ := min a' (2 * a)
        have haa1 : a < a₁ := by omega
        have ha1a' : a₁ ≤ a' := min_le_left _ _
        have hstep := padicBilinearConst_lower_decoupling p k 1 N a a₁ b hp hkp le_rfl
          (by omega) ha1 haa1.le (ha1a'.trans ha'N) hbN (by omega)
          (by rw [show k - 1 + 1 = k by omega, one_mul]; exact ha1a'.trans hcond)
        have hD1 : padicDecouplingConst p 1 (a₁ - a) ^
            (((1 * (1 + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) ≤ 1 := by
          calc padicDecouplingConst p 1 (a₁ - a) ^
                (((1 * (1 + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ))
              ≤ (1 : ℝ) ^ (((1 * (1 + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) :=
                Real.rpow_le_rpow (padicDecouplingConst_nonneg _ _ _)
                  (padicDecouplingConst_deg_one p (a₁ - a)) (by positivity)
            _ = 1 := Real.one_rpow _
        have h1 : padicBilinearConst p k 1 N a b ≤ padicBilinearConst p k 1 N a₁ b :=
          hstep.trans (by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hD1
              (padicBilinearConst_nonneg _ _ _ _ _ _))
        exact h1.trans (ih (a' - a₁) (by omega) a₁ rfl (by omega) ha1a')
  exact haux (a' - a) a rfl ha1 haa'

private lemma liftStep_iterate_ge (r : ℕ) (hr1 : 1 ≤ r) :
    ∀ t x : ℕ, x + t * (x / r) ≤ (fun y ↦ y + y / r)^[t] x
  | 0, x => by simp
  | t + 1, x => by
    rw [Function.iterate_succ_apply']
    have hih := liftStep_iterate_ge r hr1 t x
    have hge : x ≤ (fun y ↦ y + y / r)^[t] x := le_trans (Nat.le_add_right _ _) hih
    have hdiv : x / r ≤ ((fun y ↦ y + y / r)^[t] x) / r := Nat.div_le_div_right hge
    calc x + (t + 1) * (x / r) = (x + t * (x / r)) + x / r := by ring
      _ ≤ (fun y ↦ y + y / r)^[t] x + ((fun y ↦ y + y / r)^[t] x) / r :=
          Nat.add_le_add hih hdiv

private lemma liftStep_double (r x : ℕ) (hr1 : 1 ≤ r) (hrx : r ≤ x) :
    2 * x ≤ (fun y ↦ y + y / r)^[2 * r] x := by
  have h1 := liftStep_iterate_ge r hr1 (2 * r) x
  have hdiv1 : 1 ≤ x / r := (Nat.le_div_iff_mul_le hr1).mpr (by simpa using hrx)
  have hmod : x % r < r := Nat.mod_lt x hr1
  have hdm := Nat.div_add_mod x r
  have h2 : x ≤ 2 * r * (x / r) := by nlinarith
  omega

private lemma liftStep_pow_two (r : ℕ) (hr1 : 1 ≤ r) :
    ∀ d x : ℕ, r ≤ x → 2 ^ d * x ≤ (fun y ↦ y + y / r)^[2 * r * d] x
  | 0, x, _ => by simp
  | d + 1, x, hrx => by
    rw [show 2 * r * (d + 1) = 2 * r + 2 * r * d by ring, Function.iterate_add_apply]
    have hih := liftStep_pow_two r hr1 d x hrx
    have hge : r ≤ (fun y ↦ y + y / r)^[2 * r * d] x := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      nlinarith
    have hdbl := liftStep_double r _ hr1 hge
    calc 2 ^ (d + 1) * x = 2 * (2 ^ d * x) := by rw [pow_succ]; ring
      _ ≤ 2 * (fun y ↦ y + y / r)^[2 * r * d] x := Nat.mul_le_mul_left 2 hih
      _ ≤ _ := hdbl

/-- Iterated lower-degree congruence lifting: for prime `p > k`, `1 ≤ r < k`, `C ≥ 1`, `ε ≥ 0`,
and `D_r(p, M) ≤ C * p^(ε * M)` for all `M`, `2 * r * d` steps lift `a` (`r ≤ a ≤ a' ≤ N`,
`b ≤ N`) to any `a' ≤ 2^d * a` satisfying `r * a' ≤ (k - r + 1) * b` with factor
`C^(2 * r * d) * p^(ε * (a' - a))`. -/
theorem padicBilinearConst_iterated_lift (p k r N a a' b d : ℕ) [NeZero p]
    (hp : p.Prime) (hkp : k < p) (hr1 : 1 ≤ r) (hrk : r < k)
    (ha_r : r ≤ a) (haa' : a ≤ a') (ha'N : a' ≤ N) (hbN : b ≤ N)
    (hcond : r * a' ≤ (k - r + 1) * b) (hratio : a' ≤ 2 ^ d * a)
    {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 ≤ ε)
    (hDr : ∀ M : ℕ, padicDecouplingConst p r M ≤ C * (p : ℝ) ^ (ε * (M : ℝ))) :
    padicBilinearConst p k r N a b ≤
      C ^ (2 * r * d) * (p : ℝ) ^ (ε * ((a' - a : ℕ) : ℝ)) *
        padicBilinearConst p k r N a' b := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hθ_le : (((r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (Nat.succ_pos k)))]
    exact_mod_cast Nat.mul_le_mul hrk.le (Nat.add_le_add_right hrk.le 1)
  have hsteps : ∀ s : ℕ, ∀ x : ℕ, 1 ≤ x → x ≤ a' →
      padicBilinearConst p k r N x b ≤
        C ^ s * (p : ℝ) ^ (ε * ((min a' ((fun y ↦ y + y / r)^[s] x) - x : ℕ) : ℝ)) *
          padicBilinearConst p k r N (min a' ((fun y ↦ y + y / r)^[s] x)) b := by
    intro s
    induction s with
    | zero =>
      intro x _ hxa'
      simp [min_eq_right hxa']
    | succ s ih =>
      intro x hx1 hxa'
      set x₁ : ℕ := min a' (x + x / r)
      have hxx₁ : x ≤ x₁ := le_min hxa' (Nat.le_add_right _ _)
      have hx₁a' : x₁ ≤ a' := min_le_left _ _
      have hstep_cond : r * x₁ ≤ (r + 1) * x := by
        have h1 : x₁ ≤ x + x / r := min_le_right _ _
        have h2 : r * (x / r) ≤ x := Nat.mul_div_le x r
        calc r * x₁ ≤ r * (x + x / r) := Nat.mul_le_mul_left r h1
          _ = r * x + r * (x / r) := by ring
          _ ≤ r * x + x := Nat.add_le_add_left h2 _
          _ = (r + 1) * x := by ring
      have hstep := padicBilinearConst_lower_decoupling p k r N x x₁ b hp hkp hr1 hrk hx1
        hxx₁ (hx₁a'.trans ha'N) hbN hstep_cond
        ((Nat.mul_le_mul_left r hx₁a').trans hcond)
      have hDpow : padicDecouplingConst p r (x₁ - x) ^
          (((r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) ≤
          C * (p : ℝ) ^ (ε * ((x₁ - x : ℕ) : ℝ)) := by
        have hbase_ge1 : (1 : ℝ) ≤ C * (p : ℝ) ^ (ε * ((x₁ - x : ℕ) : ℝ)) :=
          one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hp1 (by positivity))
        calc padicDecouplingConst p r (x₁ - x) ^
              (((r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ))
            ≤ (C * (p : ℝ) ^ (ε * ((x₁ - x : ℕ) : ℝ))) ^
                (((r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) :=
              Real.rpow_le_rpow (padicDecouplingConst_nonneg _ _ _) (hDr (x₁ - x)) (by positivity)
          _ ≤ (C * (p : ℝ) ^ (ε * ((x₁ - x : ℕ) : ℝ))) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hbase_ge1 hθ_le
          _ = C * (p : ℝ) ^ (ε * ((x₁ - x : ℕ) : ℝ)) := Real.rpow_one _
      have h1 : padicBilinearConst p k r N x b ≤
          C * (p : ℝ) ^ (ε * ((x₁ - x : ℕ) : ℝ)) * padicBilinearConst p k r N x₁ b :=
        hstep.trans (mul_le_mul_of_nonneg_right hDpow (padicBilinearConst_nonneg _ _ _ _ _ _))
      have hmono : ∀ t u v : ℕ, u ≤ v →
          (fun y ↦ y + y / r)^[t] u ≤ (fun y ↦ y + y / r)^[t] v := by
        intro t
        induction t with
        | zero => intro _ _ huv; exact huv
        | succ t iht =>
          intro u v huv
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact Nat.add_le_add (iht u v huv) (Nat.div_le_div_right (iht u v huv))
      have hmin_eq : min a' ((fun y ↦ y + y / r)^[s] x₁) =
          min a' ((fun y ↦ y + y / r)^[s + 1] x) := by
        rw [Function.iterate_succ_apply]
        by_cases hcap : a' ≤ x + x / r
        · have hx₁_eq : x₁ = a' := min_eq_left hcap
          have hge1 : a' ≤ (fun y ↦ y + y / r)^[s] x₁ := by
            rw [hx₁_eq]; exact le_trans (Nat.le_add_right _ _) (liftStep_iterate_ge r hr1 s a')
          have hge2 : a' ≤ (fun y ↦ y + y / r)^[s] (x + x / r) :=
            hge1.trans (hmono s _ _ (by rw [hx₁_eq]; exact hcap))
          rw [min_eq_left hge1, min_eq_left hge2]
        · have hx₁_eq : x₁ = x + x / r := min_eq_right (by omega)
          rw [hx₁_eq]
      have hih := ih x₁ (by omega) hx₁a'
      rw [hmin_eq] at hih
      set x₂ : ℕ := min a' ((fun y ↦ y + y / r)^[s + 1] x)
      have hx₁x₂ : x₁ ≤ x₂ := by
        rw [← hmin_eq]
        exact le_min hx₁a' (le_trans (Nat.le_add_right _ _) (liftStep_iterate_ge r hr1 s x₁))
      have hsub : (x₁ - x) + (x₂ - x₁) = x₂ - x := by omega
      have hmul := h1.trans (mul_le_mul_of_nonneg_left hih
        (mul_nonneg (by linarith) (Real.rpow_nonneg hp0.le _)))
      refine hmul.trans_eq ?_
      have hpow_add : (p : ℝ) ^ (ε * ((x₁ - x : ℕ) : ℝ)) *
          (p : ℝ) ^ (ε * ((x₂ - x₁ : ℕ) : ℝ)) =
          (p : ℝ) ^ (ε * ((x₂ - x : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hp0, ← mul_add, ← Nat.cast_add, hsub]
      calc C * (p : ℝ) ^ (ε * ((x₁ - x : ℕ) : ℝ)) *
            (C ^ s * (p : ℝ) ^ (ε * ((x₂ - x₁ : ℕ) : ℝ)) *
              padicBilinearConst p k r N x₂ b)
          = (C * C ^ s) * ((p : ℝ) ^ (ε * ((x₁ - x : ℕ) : ℝ)) *
              (p : ℝ) ^ (ε * ((x₂ - x₁ : ℕ) : ℝ))) *
              padicBilinearConst p k r N x₂ b := by ring
        _ = C ^ (s + 1) * (p : ℝ) ^ (ε * ((x₂ - x : ℕ) : ℝ)) *
              padicBilinearConst p k r N x₂ b := by rw [pow_succ', hpow_add]
  have hres := hsteps (2 * r * d) a (by omega) haa'
  have hreached : min a' ((fun y ↦ y + y / r)^[2 * r * d] a) = a' :=
    min_eq_left (hratio.trans (liftStep_pow_two r hr1 d a ha_r))
  rwa [hreached] at hres

end MeasureTheory
