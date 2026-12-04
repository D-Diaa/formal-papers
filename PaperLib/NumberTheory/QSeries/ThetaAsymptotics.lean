module

public import PaperLib.Analysis.QCalculus.Summation
public import PaperLib.NumberTheory.QSeries.RamanujanTheta

/-!
# Jacobi's Cube Identity and Analytic Theta Product Identities

This module develops two pillars connecting formal $q$-series with analytic theta functions:

1. **Formal Jacobi's cube identity and $\{l, s\}$-colored specializations** (`PowerSeries`):
   Jacobi's triangular-number series `PowerSeries.jacobiCubeSeries`, the algebraic identity
   `(pentagonalSeries R) ^ 3 = jacobiCubeSeries R` over any commutative ring `R`, the formal
   Jacobi triple product specialization for quadratic exponents $s g^2 + l g(g + 1)$, and the
   product formula `PowerSeries.ramanujanPsi_eq_tprod_neg_mul_expand_two`.
2. **Analytic `TauCeti.qPochhammerInf` theta identities on $\lVert q \rVert < 1$** (`QSeries`):
   infinite-product bridges for `TauCeti.qPochhammerInf`, Gauss's triangular series, Jacobi's square
   and cube identities, bilateral $\{l, s\}$-quadratic theta series, modular product splittings
   modulo $2$ and $6$ over any complete normed field `𝕜`, and concrete real non-vacuity witnesses.

## Main declarations

* `PowerSeries.jacobiCubeSeries`, `PowerSeries.jacobiCubeSeries_def`,
  `PowerSeries.coeff_jacobiCubeSeries`, `PowerSeries.coeff_jacobiCubeSeries_tri`,
  `PowerSeries.constantCoeff_jacobiCubeSeries`, `PowerSeries.coeff_jacobiCubeSeries_eq_zero`,
  `PowerSeries.hasSum_jacobiCubeSeries`, `PowerSeries.jacobiCubeSeries_eq_tsum`,
  `PowerSeries.isUnit_jacobiCubeSeries`, `PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries`,
  `PowerSeries.tsum_pow_quadratic_eq_tprod`, `PowerSeries.ramanujanPsi_eq_tprod_neg_mul_expand_two`,
  `PowerSeries.jacobiCubeSeries_low_coeffs`.
* `QSeries.qPochhammerInf_eq_tprod`, `QSeries.qPochhammerInf_self_eq_tprod`,
  `QSeries.tsum_pow_tri_eq_qPochhammerInf`, `QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf`,
  `QSeries.one_add_two_mul_tsum_pow_succ_sq_eq_qPochhammerInf`,
  `QSeries.tsum_neg_one_pow_mul_odd_pow_tri_eq_qPochhammerInf_cube`,
  `QSeries.tsum_pow_quadratic_eq_qPochhammerInf`, `QSeries.qPochhammerInf_sq_eq_mul_neg`,
  `QSeries.qPochhammerInf_neg_odd_eq_div`, `QSeries.qPochhammerInf_odd_mul_even`,
  `QSeries.qPochhammerInf_neg_mod6`, `QSeries.qPochhammerInf_half_pos`,
  `QSeries.qPochhammerInf_half_ne_zero`.
-/

@[expose] public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri m

private lemma sqrt_eight_mul_tri_add_one (k : ℕ) :
    (Nat.sqrt (8 * (k * (k + 1) / 2) + 1) - 1) / 2 = k := by
  have he : 8 * (k * (k + 1) / 2) + 1 = (2 * k + 1) * (2 * k + 1) := by
    have := two_mul_tri k; linarith
  rw [he, Nat.sqrt_eq]; omega

private lemma tri_injective : Function.Injective fun k : ℕ ↦ k * (k + 1) / 2 :=
  (strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := two_mul_tri k; have h2 := two_mul_tri (k + 1); nlinarith).injective

private lemma hasSum_of_injective_coeff {R ι : Type*} [Semiring R] [TopologicalSpace R]
    {f : R⟦X⟧} {e : ι → ℕ} (he : Function.Injective e)
    (h0 : ∀ n, n ∉ Set.range e → coeff n f = 0) :
    HasSum (fun k ↦ C (coeff (e k) f) * (X : R⟦X⟧) ^ e k) f := by
  change HasSum ((fun n ↦ C (coeff n f) * (X : R⟦X⟧) ^ n) ∘ e) f
  rw [he.hasSum_iff fun n hn ↦ by simp [h0 n hn]]
  simpa [monomial_eq_C_mul_X_pow] using f.hasSum_of_monomials_self

/-! ### Part 1: Formal Jacobi's Cube Identity and General JTP Specializations -/

section JacobiCube
variable (R : Type*) [CommRing R]

/-- Jacobi's cube series $\sum_{k = 0}^{\infty} (-1)^k (2k + 1) X^{k(k+1)/2}$ in `R⟦X⟧`. -/
noncomputable def jacobiCubeSeries : R⟦X⟧ :=
  mk fun n ↦ let k := (Nat.sqrt (8 * n + 1) - 1) / 2
    if k * (k + 1) / 2 = n then (-1 : R) ^ k * (2 * k + 1 : R) else 0

/-- Defining coefficient formula for `PowerSeries.jacobiCubeSeries`. -/
lemma jacobiCubeSeries_def :
    jacobiCubeSeries R = mk fun n ↦ let k := (Nat.sqrt (8 * n + 1) - 1) / 2
      if k * (k + 1) / 2 = n then (-1 : R) ^ k * (2 * k + 1 : R) else 0 := rfl

/-- Coefficient extraction for `PowerSeries.jacobiCubeSeries`. -/
lemma coeff_jacobiCubeSeries (n : ℕ) :
    coeff n (jacobiCubeSeries R) = let k := (Nat.sqrt (8 * n + 1) - 1) / 2
      if k * (k + 1) / 2 = n then (-1 : R) ^ k * (2 * k + 1 : R) else 0 := coeff_mk n _

/-- Coefficient of `jacobiCubeSeries R` at a triangular number `k * (k + 1) / 2`. -/
@[simp, grind =] lemma coeff_jacobiCubeSeries_tri (k : ℕ) :
    coeff (k * (k + 1) / 2) (jacobiCubeSeries R) = (-1 : R) ^ k * (2 * k + 1 : R) := by
  rw [coeff_jacobiCubeSeries]; dsimp only; rw [sqrt_eight_mul_tri_add_one]; simp

/-- Constant coefficient of `jacobiCubeSeries R`. -/
@[simp, grind =] lemma constantCoeff_jacobiCubeSeries :
    constantCoeff (jacobiCubeSeries R) = 1 := by
  simpa using coeff_jacobiCubeSeries_tri R 0

/-- Vanishing of non-triangular coefficients of `jacobiCubeSeries R`. -/
lemma coeff_jacobiCubeSeries_eq_zero {n : ℕ} (hn : ∀ k : ℕ, k * (k + 1) / 2 ≠ n) :
    coeff n (jacobiCubeSeries R) = 0 := by
  rw [coeff_jacobiCubeSeries]; dsimp only; simp only [hn, ↓reduceIte]

/-- Series expansion of `jacobiCubeSeries R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_jacobiCubeSeries [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ ((-1 : R) ^ k * (2 * k + 1 : R)) • (X : R⟦X⟧) ^ (k * (k + 1) / 2))
      (jacobiCubeSeries R) := by
  simpa [smul_eq_C_mul] using hasSum_of_injective_coeff (f := jacobiCubeSeries R) tri_injective
    fun n hn ↦ coeff_jacobiCubeSeries_eq_zero R fun k hk ↦ hn ⟨k, hk⟩

/-- `tsum` representation of `jacobiCubeSeries R` in `PowerSeries.WithPiTopology`. -/
theorem jacobiCubeSeries_eq_tsum [TopologicalSpace R] [T2Space R] :
    jacobiCubeSeries R =
      ∑' k : ℕ, ((-1 : R) ^ k * (2 * k + 1 : R)) • (X : R⟦X⟧) ^ (k * (k + 1) / 2) :=
  (hasSum_jacobiCubeSeries R).tsum_eq.symm

/-- `jacobiCubeSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_jacobiCubeSeries : IsUnit (jacobiCubeSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_jacobiCubeSeries]; exact isUnit_one

end JacobiCube

section JacobiCubeProof

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n
  rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma map_jacobiCubeSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (jacobiCubeSeries R) = jacobiCubeSeries S := by
  ext n
  rw [coeff_map, coeff_jacobiCubeSeries, coeff_jacobiCubeSeries]
  dsimp only
  split_ifs <;> simp [map_ofNat]

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : X ^ (n + 1) ∣ f - g) : coeff n f = coeff n g := by
  have h0 : coeff n (f - g) = 0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at h0; exact h0

private lemma dvd_unit_mul_qPochhammer_mul_qBinom_sub_one' {R : Type*} [CommRing R] (q : R)
    {M N j : ℕ} (hMN : M ≤ N) (hMj : M ≤ j) (hMj' : M ≤ 2 * N - j) (hj : j ≤ 2 * N) :
    q ^ (M + 1) ∣ (qPochhammer q q j * qPochhammer q q (2 * N - j)) *
      (qPochhammer q q N * qBinom q (2 * N) j - 1) := by
  have dvd_sub_one : ∀ (a : R) (d : ℕ), a ∣ qPochhammer a q d - 1 := fun a d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [qPochhammer_succ_right, show qPochhammer a q d * (1 - a * q ^ d) - 1 =
        (qPochhammer a q d - 1) - a * (qPochhammer a q d * q ^ d) by ring]
      exact dvd_sub ih (dvd_mul_right a _)
  have dvd_self : ∀ {m : ℕ}, M ≤ m → q ^ (M + 1) ∣ qPochhammer q q m - qPochhammer q q M :=
    fun {m} hMm ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMm
      rw [qPochhammer_add, ← mul_sub_one, ← pow_succ']
      exact dvd_mul_of_dvd_right (dvd_sub_one (q ^ (M + 1)) d) _
  have hmul : (qPochhammer q q j * qPochhammer q q (2 * N - j)) *
        (qPochhammer q q N * qBinom q (2 * N) j - 1) =
      qPochhammer q q N * qPochhammer q q (2 * N) -
        qPochhammer q q j * qPochhammer q q (2 * N - j) := by
    rw [mul_sub, mul_one]; congr 1; rw [← qBinom_mul_qPochhammer_mul_qPochhammer q hj]; ring
  rw [hmul]; set P := qPochhammer q q M
  rw [show qPochhammer q q N * qPochhammer q q (2 * N) -
      qPochhammer q q j * qPochhammer q q (2 * N - j) =
      (qPochhammer q q N - P) * qPochhammer q q (2 * N) + P * (qPochhammer q q (2 * N) - P) -
      (qPochhammer q q j - P) * qPochhammer q q (2 * N - j) -
      P * (qPochhammer q q (2 * N - j) - P) by ring]
  exact dvd_sub (dvd_sub (dvd_add
    (dvd_mul_of_dvd_left (dvd_self hMN) _)
    (dvd_mul_of_dvd_right (dvd_self (by omega : M ≤ 2 * N)) _))
    (dvd_mul_of_dvd_left (dvd_self hMj) _))
    (dvd_mul_of_dvd_right (dvd_self hMj') _)

private lemma X_pow_tri_dvd_jacobiTerm_poly (z : Polynomial ℤ) (k : ℤ) :
    let m : ℕ := match k with
      | Int.ofNat n => n * (n - 1) / 2
      | Int.negSucc n => (n + 1) * (n + 2) / 2
    (X : (Polynomial ℤ)⟦X⟧) ^ m ∣ jacobiTerm (-C z) (-X) k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, jacobiTerm_natCast, neg_pow (X : (Polynomial ℤ)⟦X⟧)]
    exact ⟨(-C z) ^ (n * (n + 1) / 2) * (-1 : (Polynomial ℤ)⟦X⟧) ^ (n * (n - 1) / 2), by ring⟩
  | negSucc n =>
    rw [jacobiTerm_negSucc, neg_pow (X : (Polynomial ℤ)⟦X⟧)]
    exact ⟨(-C z) ^ (n * (n + 1) / 2) * (-1 : (Polynomial ℤ)⟦X⟧) ^ ((n + 1) * (n + 2) / 2),
      by ring⟩

private lemma X_pow_succ_dvd_jacobiTerm_of_notMem {n : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-(n : ℤ)) (n + 1)) (z : Polynomial ℤ) :
    (X : (Polynomial ℤ)⟦X⟧) ^ (n + 1) ∣ jacobiTerm (-C z) (-X) k := by
  have htri : ∀ r : ℕ, n + 1 ≤ r → n + 1 ≤ r * (r + 1) / 2 := fun r hr ↦ by
    have := two_mul_tri r
    rcases n with _ | n' <;> nlinarith
  cases k with
  | ofNat m =>
    have hm : n + 2 ≤ m := by
      rw [Int.ofNat_eq_natCast, Finset.mem_Icc] at hk; omega
    have hle : n + 1 ≤ m * (m - 1) / 2 := by
      have h1 := htri (m - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), Nat.mul_comm] at h1; exact h1
    exact (pow_dvd_pow (X : (Polynomial ℤ)⟦X⟧) hle).trans (X_pow_tri_dvd_jacobiTerm_poly z m)
  | negSucc r =>
    have hr : n ≤ r := by rw [Finset.mem_Icc] at hk; omega
    have hle : n + 1 ≤ (r + 1) * (r + 2) / 2 := htri (r + 1) (by omega)
    exact (pow_dvd_pow (X : (Polynomial ℤ)⟦X⟧) hle).trans
      (X_pow_tri_dvd_jacobiTerm_poly z (Int.negSucc r))

private lemma jacobiTerm_pair_sum (z : Polynomial ℤ) (m : ℕ) (hm : 1 ≤ m) :
    jacobiTerm (-C z) (-X) (m : ℤ) + jacobiTerm (-C z) (-X) (1 - (m : ℤ)) =
      C (1 - z) * ((-X : (Polynomial ℤ)⟦X⟧) ^ (m * (m - 1) / 2) *
        (-C z) ^ ((m - 2) * (m - 1) / 2) *
        C (∑ j ∈ Finset.range (2 * m - 1), z ^ j)) := by
  have hgeom : (1 - z) * (∑ j ∈ Finset.range (2 * m - 1), z ^ j) = 1 - z ^ (2 * m - 1) := by
    rw [mul_comm, ← geom_sum_mul_neg]
  have hC : C (1 - z) * C (∑ j ∈ Finset.range (2 * m - 1), z ^ j) =
      1 - (C z) ^ (2 * m - 1) := by
    rw [← map_mul, hgeom, map_sub, map_one, map_pow]
  rcases m with _ | _ | m'
  · omega
  · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, jacobiTerm_natCast]; simp; ring
  · set m := m' + 2
    have h1m : (1 - (m : ℤ)) = Int.negSucc m' := by omega
    rw [h1m, jacobiTerm_natCast, jacobiTerm_negSucc]
    have hX : (m' + 1) * (m' + 2) / 2 = m * (m - 1) / 2 := by
      dsimp only [m]; rw [show m' + 2 - 1 = m' + 1 by omega, Nat.mul_comm]
    have hZ : m * (m + 1) / 2 = m' * (m' + 1) / 2 + (2 * m - 1) := by
      have h1 := two_mul_tri m'
      have h2 := two_mul_tri (m' + 2)
      dsimp only [m] at h2 ⊢
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      rw [Nat.mul_add 2 _ (2 * (m' + 2) - 1), h1, h2]
      have hsub : 2 * (m' + 2) - 1 = 2 * m' + 3 := by omega
      rw [hsub]; ring
    have hm2 : (m - 2) * (m - 1) / 2 = m' * (m' + 1) / 2 := by
      dsimp only [m]; rw [show m' + 2 - 2 = m' by omega, show m' + 2 - 1 = m' + 1 by omega]
    have hneg_pow : (-C z : (Polynomial ℤ)⟦X⟧) ^ (2 * m - 1) = -(C z) ^ (2 * m - 1) := by
      rw [neg_pow, (show Odd (2 * m - 1) from ⟨m - 1, by omega⟩).neg_one_pow, neg_one_mul]
    rw [hX, hZ, hm2, pow_add, hneg_pow]
    calc (-C z) ^ (m' * (m' + 1) / 2) * (-(C z) ^ (2 * m - 1)) * (-X) ^ (m * (m - 1) / 2) +
          (-C z) ^ (m' * (m' + 1) / 2) * (-X) ^ (m * (m - 1) / 2)
        = (-X) ^ (m * (m - 1) / 2) * (-C z) ^ (m' * (m' + 1) / 2) *
            (1 - (C z) ^ (2 * m - 1)) := by ring
      _ = _ := by rw [← hC]; ring

private lemma X_pow_succ_dvd_pentagonalSeries_sub_qPochhammer (n m : ℕ) (hnm : n ≤ m) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣ pentagonalSeries ℤ - qPochhammer X X m := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  rw [X_pow_dvd_iff]; intro k hk
  rw [map_sub, sub_eq_zero, ← WithPiTopology.tprod_one_sub_X_pow ℤ,
    (hasProd_one_sub_pow_succ (R := ℤ) (constantCoeff_X (R := ℤ))).tprod_eq, coeff_mk,
    qPochhammer_def]
  have hprod_rew : (∏ k ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) * X ^ k)) =
      ∏ i ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (i + 1)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [← pow_succ']
  rw [hprod_rew]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (by omega : k ≤ m)) fun i hi ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))

private lemma sum_Icc_jacobiTerm_eq_C_mul (z : Polynomial ℤ) (n : ℕ) :
    (∑ k ∈ Finset.Icc (-(n : ℤ)) (n + 1), jacobiTerm (-C z) (-X) k) =
      C (1 - z) * ∑ m ∈ Finset.Icc (1 : ℕ) (n + 1),
        (-X : (Polynomial ℤ)⟦X⟧) ^ (m * (m - 1) / 2) * (-C z) ^ ((m - 2) * (m - 1) / 2) *
          C (∑ j ∈ Finset.range (2 * m - 1), z ^ j) := by
  have hbij : (∑ k ∈ Finset.Icc (-(n : ℤ)) (n + 1), jacobiTerm (-C z) (-X) k) =
      ∑ m ∈ Finset.Icc (1 : ℕ) (n + 1),
        (jacobiTerm (-C z) (-X) (m : ℤ) + jacobiTerm (-C z) (-X) (1 - (m : ℤ))) := by
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) (n + 1)) (Finset.Icc (-(n : ℤ)) 0) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.Icc (-(n : ℤ)) (n + 1) =
        Finset.Icc (1 : ℤ) (n + 1) ∪ Finset.Icc (-(n : ℤ)) 0 := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_nbij' Int.toNat (fun m : ℕ ↦ (m : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro a ha; rw [Finset.mem_Icc] at ha; omega
      · intro m _; exact Int.toNat_natCast m
      · intro a ha; rw [Finset.mem_Icc] at ha; congr 1; omega
    · refine Finset.sum_nbij' (fun x : ℤ ↦ (1 - x).toNat) (fun m : ℕ ↦ 1 - (m : ℤ))
          ?_ ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro a ha; rw [Finset.mem_Icc] at ha; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; omega
      · intro a ha; rw [Finset.mem_Icc] at ha; congr 1; omega
  rw [hbij, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm ↦ jacobiTerm_pair_sum z m (Finset.mem_Icc.mp hm).1

private lemma coeff_jacobi_F_eq_G (n : ℕ) :
    coeff n ((1 - X) *
      qPochhammer (C (Polynomial.X : Polynomial ℤ) * X)
        (C (Polynomial.X : Polynomial ℤ) * X) (2 * n + 3) *
      ∏ i ∈ Finset.Ico 1 (2 * n + 3),
        (1 - C (Polynomial.X : Polynomial ℤ) * (C (Polynomial.X : Polynomial ℤ) * X) ^ i) *
          (1 - X * (C (Polynomial.X : Polynomial ℤ) * X) ^ i)) =
      coeff n (∑ m ∈ Finset.Icc (1 : ℕ) (n + 1),
        (-X : (Polynomial ℤ)⟦X⟧) ^ (m * (m - 1) / 2) *
          (-C (Polynomial.X : Polynomial ℤ)) ^ ((m - 2) * (m - 1) / 2) *
          C (∑ j ∈ Finset.range (2 * m - 1), (Polynomial.X : Polynomial ℤ) ^ j)) := by
  set z : Polynomial ℤ := Polynomial.X
  set q : (Polynomial ℤ)⟦X⟧ := C z * X
  set N : ℕ := 2 * n + 3
  set F : (Polynomial ℤ)⟦X⟧ := (1 - X) * qPochhammer q q N *
    ∏ i ∈ Finset.Ico 1 N, (1 - C z * q ^ i) * (1 - X * q ^ i)
  set G : (Polynomial ℤ)⟦X⟧ := ∑ m ∈ Finset.Icc (1 : ℕ) (n + 1),
    (-X : (Polynomial ℤ)⟦X⟧) ^ (m * (m - 1) / 2) * (-C z) ^ ((m - 2) * (m - 1) / 2) *
      C (∑ j ∈ Finset.range (2 * m - 1), z ^ j)
  have hq0 : constantCoeff q = 0 := by simp [q]
  have hprod_eq :
      qPochhammer q q N * (∏ i ∈ Finset.range N, (1 - C z * q ^ i) * (1 - X * q ^ i)) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (qPochhammer q q N * qBinom q (2 * N) (N + k).toNat) * jacobiTerm (-C z) (-X) k := by
    have h := prod_one_add_mul_one_add_eq_sum_Icc (-C z) (-X) N
    rw [show (-C z : (Polynomial ℤ)⟦X⟧) * (-X) = q by simp [q]] at h
    simp only [neg_mul, ← sub_eq_add_neg] at h
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdvd1 : (X : (Polynomial ℤ)⟦X⟧) ^ (n + 1) ∣
      qPochhammer q q N * (∏ i ∈ Finset.range N, (1 - C z * q ^ i) * (1 - X * q ^ i)) -
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N, jacobiTerm (-C z) (-X) k := by
    rw [hprod_eq, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ ↦ ?_; rw [← sub_one_mul]
    by_cases hkn : k ∈ Finset.Icc (-(n : ℤ)) (n + 1)
    · set j : ℕ := (N + k).toNat
      have hk' := Finset.mem_Icc.mp hkn
      have hj_le : j ≤ 2 * N := by omega
      have hnj : n ≤ j := by omega
      have hnj' : n ≤ 2 * N - j := by omega
      have hdvd_X := (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq0) (n + 1)).trans
        (dvd_unit_mul_qPochhammer_mul_qBinom_sub_one' q (by omega : n ≤ N) hnj hnj' hj_le)
      have hcc : ∀ m : ℕ, constantCoeff (qPochhammer q q m) = 1 := fun m ↦ by
        rw [qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp [hq0]
      obtain ⟨u, hu⟩ : IsUnit (qPochhammer q q j * qPochhammer q q (2 * N - j)) := by
        rw [isUnit_iff_constantCoeff, map_mul, hcc, hcc, mul_one]; exact isUnit_one
      rw [← hu] at hdvd_X
      have hdvd_diff : X ^ (n + 1) ∣ qPochhammer q q N * qBinom q (2 * N) j - 1 := by
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using
          dvd_mul_of_dvd_right hdvd_X (u⁻¹ : ((Polynomial ℤ)⟦X⟧)ˣ).val
      exact dvd_mul_of_dvd_left hdvd_diff _
    · exact dvd_mul_of_dvd_right (X_pow_succ_dvd_jacobiTerm_of_notMem hkn z) _
  have hdvd2 : (X : (Polynomial ℤ)⟦X⟧) ^ (n + 1) ∣
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N, jacobiTerm (-C z) (-X) k) -
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (n + 1), jacobiTerm (-C z) (-X) k := by
    have hsub : Finset.Icc (-(n : ℤ)) (n + 1) ⊆ Finset.Icc (-(N : ℤ)) N :=
      Finset.Icc_subset_Icc (by dsimp only [N]; omega) (by dsimp only [N]; omega)
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    exact Finset.dvd_sum fun k hk ↦
      X_pow_succ_dvd_jacobiTerm_of_notMem (Finset.mem_sdiff.mp hk).2 z
  have hdvd := dvd_add hdvd1 hdvd2
  rw [sub_add_sub_cancel] at hdvd
  have hLHS : qPochhammer q q N * (∏ i ∈ Finset.range N, (1 - C z * q ^ i) * (1 - X * q ^ i)) =
      C (1 - z) * F := by
    rw [← Finset.mul_prod_erase (Finset.range N) _ (Finset.mem_range.mpr (by omega : 0 < N)),
      pow_zero, mul_one, mul_one, Finset.erase_eq,
      show Finset.range N \ {0} = Finset.Ico 1 N by ext x; simp; omega, map_sub, map_one]
    dsimp only [F]; ring
  have hRHS : (∑ k ∈ Finset.Icc (-(n : ℤ)) (n + 1), jacobiTerm (-C z) (-X) k) = C (1 - z) * G :=
    sum_Icc_jacobiTerm_eq_C_mul z n
  have hcoeff := coeff_eq_of_X_pow_dvd_sub hdvd
  rw [hLHS, hRHS, coeff_C_mul, coeff_C_mul] at hcoeff
  have h1z : (1 - z : Polynomial ℤ) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval 0) h0; simp [z] at this
  exact mul_left_cancel₀ h1z hcoeff

private lemma coeff_eval_jacobi_G_eq_jacobiCubeSeries (n : ℕ) :
    coeff n (map (Polynomial.evalRingHom 1)
      (∑ m ∈ Finset.Icc (1 : ℕ) (n + 1),
        (-X : (Polynomial ℤ)⟦X⟧) ^ (m * (m - 1) / 2) *
          (-C (Polynomial.X : Polynomial ℤ)) ^ ((m - 2) * (m - 1) / 2) *
          C (∑ j ∈ Finset.range (2 * m - 1), (Polynomial.X : Polynomial ℤ) ^ j))) =
      coeff n (jacobiCubeSeries ℤ) := by
  set z : Polynomial ℤ := Polynomial.X
  let ev : Polynomial ℤ →+* ℤ := Polynomial.evalRingHom 1
  set G : (Polynomial ℤ)⟦X⟧ := ∑ m ∈ Finset.Icc (1 : ℕ) (n + 1),
    (-X : (Polynomial ℤ)⟦X⟧) ^ (m * (m - 1) / 2) * (-C z) ^ ((m - 2) * (m - 1) / 2) *
      C (∑ j ∈ Finset.range (2 * m - 1), z ^ j)
  change coeff n (map ev G) = coeff n (jacobiCubeSeries ℤ)
  have hevG : map ev G = ∑ k ∈ Finset.range (n + 1),
      C ((-1 : ℤ) ^ k * (2 * k + 1 : ℤ)) * (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) := by
    dsimp only [G]
    rw [map_sum]
    refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; omega
    · intro k _; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm
      set k := m - 1
      have hm1 : m = k + 1 := by omega
      have hev_z : ev z = 1 := by simp [ev, z]
      have hsign : (-1 : ℤ) ^ (m * (m - 1) / 2) * (-1 : ℤ) ^ ((m - 2) * (m - 1) / 2) =
          (-1 : ℤ) ^ k := by
        rw [← pow_add]
        have hexp : m * (m - 1) / 2 + (m - 2) * (m - 1) / 2 = k * k := by
          rcases k with _ | k'
          · simp [hm1]
          · have h1 := two_mul_tri (k' + 1)
            have h2 := two_mul_tri k'
            rw [hm1, show k' + 1 + 1 - 1 = k' + 1 by omega,
              show k' + 1 + 1 - 2 = k' by omega, Nat.mul_comm (k' + 2) (k' + 1)]
            refine Nat.eq_of_mul_eq_mul_left two_pos ?_
            rw [Nat.mul_add 2, h1, h2]; ring
        rw [hexp]
        obtain ⟨r, hk2 | hk2⟩ := Nat.even_or_odd' k
        · rw [hk2, Even.neg_one_pow ⟨2 * r * r, by ring⟩, Even.neg_one_pow ⟨r, by ring⟩]
        · rw [hk2, Odd.neg_one_pow ⟨2 * r * r + 2 * r, by ring⟩,
            Odd.neg_one_pow ⟨r, by ring⟩]
      have htri : m * (m - 1) / 2 = k * (k + 1) / 2 := by rw [hm1, Nat.add_sub_cancel, Nat.mul_comm]
      have hsum : ev (∑ j ∈ Finset.range (2 * m - 1), z ^ j) = (2 * k + 1 : ℤ) := by
        simp [ev, z, hm1]; omega
      rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_X, map_neg, map_C, map_C, hsum,
        hev_z, map_one, neg_pow (X : ℤ⟦X⟧), htri]
      have hLHS_mul : (-1 : ℤ⟦X⟧) ^ (k * (k + 1) / 2) * X ^ (k * (k + 1) / 2) *
          (-1 : ℤ⟦X⟧) ^ ((m - 2) * (m - 1) / 2) * C (2 * (k : ℤ) + 1) =
          C ((-1 : ℤ) ^ (m * (m - 1) / 2) * (-1 : ℤ) ^ ((m - 2) * (m - 1) / 2) *
            (2 * (k : ℤ) + 1)) * (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) := by
        rw [htri]; simp only [map_mul, map_pow, map_neg, map_one]; ring
      rw [hLHS_mul, hsign]
  rw [hevG, map_sum, coeff_jacobiCubeSeries]; dsimp only
  have hc_term : ∀ (a : ℤ) (m : ℕ),
      coeff n (C a * (X : ℤ⟦X⟧) ^ m) = if m = n then a else 0 := fun a m ↦ by
    rw [coeff_C_mul_X_pow]; simp [eq_comm]
  by_cases htri : ∃ k : ℕ, k * (k + 1) / 2 = n
  · obtain ⟨k, hk⟩ := htri
    have hkn : k ≤ n := by have := two_mul_tri k; rcases k with _ | _ <;> nlinarith
    have hk_eq : (Nat.sqrt (8 * n + 1) - 1) / 2 = k := by
      rw [← hk, sqrt_eight_mul_tri_add_one]
    rw [hk_eq]
    simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp only [hc_term, hk, ↓reduceIte]
    · intro j _ hjk
      have hne : j * (j + 1) / 2 ≠ n := fun h ↦ hjk (tri_injective (h.trans hk.symm))
      simp only [hc_term, hne, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · push Not at htri
    have hnone : ∀ k : ℕ, k * (k + 1) / 2 ≠ n := htri
    simp only [hnone _, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [hc_term, hnone k, ↓reduceIte]

private lemma pentagonalSeries_cube_eq_jacobiCubeSeries_int :
    pentagonalSeries ℤ ^ 3 = jacobiCubeSeries ℤ := by
  ext n
  set z : Polynomial ℤ := Polynomial.X
  set q : (Polynomial ℤ)⟦X⟧ := C z * X
  set N : ℕ := 2 * n + 3
  set F : (Polynomial ℤ)⟦X⟧ := (1 - X) * qPochhammer q q N *
    ∏ i ∈ Finset.Ico 1 N, (1 - C z * q ^ i) * (1 - X * q ^ i)
  set G : (Polynomial ℤ)⟦X⟧ := ∑ m ∈ Finset.Icc (1 : ℕ) (n + 1),
    (-X : (Polynomial ℤ)⟦X⟧) ^ (m * (m - 1) / 2) * (-C z) ^ ((m - 2) * (m - 1) / 2) *
      C (∑ j ∈ Finset.range (2 * m - 1), z ^ j)
  have hcancel : coeff n F = coeff n G := coeff_jacobi_F_eq_G n
  let ev : Polynomial ℤ →+* ℤ := Polynomial.evalRingHom 1
  have hev := congrArg ev hcancel
  rw [← coeff_map, ← coeff_map] at hev
  have hevq : map ev q = (X : ℤ⟦X⟧) := by
    rw [show q = C z * X ^ 1 by simp [q], map_mul, map_pow, map_C, map_X,
      show ev z = 1 by simp [ev, z], map_one, one_mul, pow_one]
  have hevF : map ev F = qPochhammer (X : ℤ⟦X⟧) X N ^ 2 * qPochhammer X X (N - 1) := by
    dsimp only [F]
    rw [map_mul, map_mul, map_sub, map_one, map_X, map_qPochhammer, hevq, map_prod]
    simp_rw [map_mul]
    rw [Finset.prod_mul_distrib]
    have hp1 : (∏ i ∈ Finset.Ico 1 N, map ev (1 - C z * q ^ i)) =
        qPochhammer (X : ℤ⟦X⟧) X (N - 1) := by
      rw [qPochhammer_def]
      refine Finset.prod_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro i hi; simp only [Finset.mem_Ico] at hi; omega
      · intro k _; omega
      · intro i hi; simp only [Finset.mem_Ico] at hi
        rw [map_sub, map_one, map_mul, map_C, map_pow, hevq,
          show ev z = 1 by simp [ev, z], map_one, one_mul]
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
    have hp2 : (1 - (X : ℤ⟦X⟧)) * (∏ i ∈ Finset.Ico 1 N, map ev (1 - X * q ^ i)) =
        qPochhammer (X : ℤ⟦X⟧) X N := by
      rw [qPochhammer_def,
        ← Finset.mul_prod_erase (Finset.range N) _ (Finset.mem_range.mpr (by omega : 0 < N)),
        pow_zero, mul_one, Finset.erase_eq,
        show Finset.range N \ {0} = Finset.Ico 1 N by ext x; simp; omega]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ by
        rw [map_sub, map_one, map_mul, map_X, map_pow, hevq]
    calc (1 - (X : ℤ⟦X⟧)) * qPochhammer X X N *
          ((∏ i ∈ Finset.Ico 1 N, map ev (1 - C z * q ^ i)) *
            ∏ i ∈ Finset.Ico 1 N, map ev (1 - X * q ^ i))
        = qPochhammer (X : ℤ⟦X⟧) X N *
            ((1 - X) * ∏ i ∈ Finset.Ico 1 N, map ev (1 - X * q ^ i)) *
            ∏ i ∈ Finset.Ico 1 N, map ev (1 - C z * q ^ i) := by ring
      _ = qPochhammer (X : ℤ⟦X⟧) X N ^ 2 * qPochhammer X X (N - 1) := by
          rw [hp1, hp2, sq]
  have hdvdP : (X : ℤ⟦X⟧) ^ (n + 1) ∣
      pentagonalSeries ℤ ^ 3 - qPochhammer X X N ^ 2 * qPochhammer X X (N - 1) := by
    have h1 := X_pow_succ_dvd_pentagonalSeries_sub_qPochhammer n N (by omega)
    have h2 := X_pow_succ_dvd_pentagonalSeries_sub_qPochhammer n (N - 1) (by omega)
    set P := pentagonalSeries ℤ; set A := qPochhammer (X : ℤ⟦X⟧) X N
    set B := qPochhammer (X : ℤ⟦X⟧) X (N - 1)
    rw [show P ^ 3 - A ^ 2 * B =
      (P - A) * (P ^ 2 + P * A + A ^ 2) + A ^ 2 * (P - B) - A ^ 2 * (P - A) by ring]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _))
      (dvd_mul_of_dvd_right h1 _)
  have hLHS_coeff : coeff n (pentagonalSeries ℤ ^ 3) = coeff n (map ev F) := by
    rw [hevF]; exact coeff_eq_of_X_pow_dvd_sub hdvdP
  have hRHS_coeff : coeff n (map ev G) = coeff n (jacobiCubeSeries ℤ) :=
    coeff_eval_jacobi_G_eq_jacobiCubeSeries n
  rw [hLHS_coeff, hev, hRHS_coeff]

/-- **Jacobi's cube identity**: over any commutative ring `R`,
$(\sum_{k \in \mathbb{Z}} (-1)^k X^{k(3k-1)/2})^3 =
\sum_{k=0}^{\infty} (-1)^k (2k + 1) X^{k(k+1)/2}$. -/
theorem pentagonalSeries_cube_eq_jacobiCubeSeries (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 3 = jacobiCubeSeries R := by
  have h := congrArg (map (Int.castRingHom R)) pentagonalSeries_cube_eq_jacobiCubeSeries_int
  rwa [map_pow, map_pentagonalSeries, map_jacobiCubeSeries] at h

end JacobiCubeProof

section GeneralJTPAndWitnesses

private lemma jacobiTerm_X_quadratic {R : Type*} [CommRing R] (l s : ℕ) (g : ℤ) :
    jacobiTerm ((X : R⟦X⟧) ^ (s + 2 * l)) ((X : R⟦X⟧) ^ s) g =
      (X : R⟦X⟧) ^ (Int.toNat (s * g ^ 2 + l * g * (g + 1))) := by
  cases g with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 1
    have h1 := two_mul_tri n
    have h2 := two_mul_tri_pred n
    have hnat : (s : ℤ) * (n : ℤ) ^ 2 + (l : ℤ) * n * (n + 1) =
        ((s * (n * n) + l * (n * (n + 1)) : ℕ) : ℤ) := by push_cast; ring
    rw [hnat, Int.toNat_natCast]
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [Nat.mul_add, mul_left_comm 2 (s + 2 * l), mul_left_comm 2 s, h1, h2]
    rcases n with _ | n' <;> simp
    ring
  | negSucc n =>
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    congr 1
    have h1 := two_mul_tri n
    have h2 := two_mul_tri (n + 1)
    have hnat : (s : ℤ) * (Int.negSucc n) ^ 2 + (l : ℤ) * Int.negSucc n * (Int.negSucc n + 1) =
        ((s * ((n + 1) * (n + 1)) + l * (n * (n + 1)) : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [hnat, Int.toNat_natCast]
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [Nat.mul_add, mul_left_comm 2 (s + 2 * l), mul_left_comm 2 s, h1, h2]
    ring

/-- Formal Jacobi triple product specialization for `{l, s}`-colored partitions (`0 < l`, `0 < s`):
$\sum_{g \in \mathbb{Z}} X^{s g^2 + l g (g + 1)} = (-X^{s + 2 l}; X^{2(s + l)})_\infty
(-X^s; X^{2(s + l)})_\infty (X^{2(s + l)}; X^{2(s + l)})_\infty$. -/
theorem tsum_pow_quadratic_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {l s : ℕ} (hl : 0 < l) (hs : 0 < s) :
    (∑' g : ℤ, (X : R⟦X⟧) ^ (Int.toNat (s * g ^ 2 + l * g * (g + 1)))) =
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (s + 2 * l + 2 * (s + l) * n))) *
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (s + 2 * (s + l) * n))) *
      expand (2 * (s + l)) (by omega) (pentagonalSeries R) := by
  have ha : constantCoeff ((X : R⟦X⟧) ^ (s + 2 * l)) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow (by omega)]
  have hb : constantCoeff ((X : R⟦X⟧) ^ s) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow (by omega)]
  have h := jacobi_triple_product ha hb
  have hexp_prod : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ (2 * (s + l))) ^ (n + 1))) =
      expand (2 * (s + l)) (by omega) (pentagonalSeries R) := by
    rw [expand_pentagonalSeries_eq_tprod]
    exact tprod_congr fun n ↦ by rw [← pow_mul]
  rw [show (X : R⟦X⟧) ^ (s + 2 * l) * X ^ s = X ^ (2 * (s + l)) by
      rw [← pow_add]; congr 1; omega,
    hexp_prod] at h
  have hL : (∑' k : ℤ, jacobiTerm ((X : R⟦X⟧) ^ (s + 2 * l)) ((X : R⟦X⟧) ^ s) k) =
      ∑' g : ℤ, (X : R⟦X⟧) ^ (Int.toNat (s * g ^ 2 + l * g * (g + 1))) :=
    tsum_congr fun g ↦ jacobiTerm_X_quadratic l s g
  have h1 :
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (s + 2 * l) * ((X : R⟦X⟧) ^ (2 * (s + l))) ^ n)) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (s + 2 * l + 2 * (s + l) * n)) :=
    tprod_congr fun n ↦ by rw [← pow_mul, ← pow_add]
  have h2 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ s * ((X : R⟦X⟧) ^ (2 * (s + l))) ^ n)) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (s + 2 * (s + l) * n)) :=
    tprod_congr fun n ↦ by rw [← pow_mul, ← pow_add]
  rw [hL, h1, h2] at h; rw [← h]; ring

/-- Product formula $\psi(X) = (-X; X)_\infty (X^2; X^2)_\infty$ for Ramanujan's theta series
`PowerSeries.ramanujanPsi R` in `R⟦X⟧`. -/
theorem ramanujanPsi_eq_tprod_neg_mul_expand_two (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    ramanujanPsi R =
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  have h1 := pentagonalSeries_mul_ramanujanPsi (R := R)
  have h2 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * pentagonalSeries R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
    simpa [pow_succ'] using tprod_one_add_succ_mul_pentagonalSeries (R := R)
  have hmul : pentagonalSeries R * ramanujanPsi R =
      pentagonalSeries R * ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by
    rw [h1, ← mul_assoc, mul_comm (pentagonalSeries R) (∏' n : ℕ, _), h2, sq]
  exact (isUnit_pentagonalSeries R).mul_left_cancel hmul

/-- Non-vacuity witness: the first four coefficients of `PowerSeries.jacobiCubeSeries R` are
`1, -3, 0, 5`. -/
theorem jacobiCubeSeries_low_coeffs (R : Type*) [CommRing R] :
    coeff 0 (jacobiCubeSeries R) = 1 ∧ coeff 1 (jacobiCubeSeries R) = -3 ∧
      coeff 2 (jacobiCubeSeries R) = 0 ∧ coeff 3 (jacobiCubeSeries R) = 5 := by
  refine ⟨by simp,
    by have h := coeff_jacobiCubeSeries_tri R 1; norm_num at h; exact h,
    coeff_jacobiCubeSeries_eq_zero R fun k hk ↦ ?_,
    by have h := coeff_jacobiCubeSeries_tri R 2; norm_num at h; exact h⟩
  have h1 := two_mul_tri k
  rw [hk] at h1
  rcases k with _ | _ | _ | k' <;> simp_all
  nlinarith

end GeneralJTPAndWitnesses

end PowerSeries

namespace QSeries

/-! ### Part 2: Analytic `TauCeti.qPochhammerInf` Bridge and Theta Identities on `‖q‖ < 1` -/

section AnalyticBridge
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Infinite-product characterization $(a; q)_\infty = \prod_{n=0}^{\infty} (1 - a q^n)$ for
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem qPochhammerInf_eq_tprod (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q = ∏' n : ℕ, (1 - a * q ^ n) := by
  rw [TauCeti.qPochhammerInf_def,
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - a * q ^ n)
      (by simpa [pow_succ', mul_comm a] using TauCeti.multipliable_one_sub_pow_mul hq a)]
  simp [pow_succ', mul_comm a]

/-- Infinite-product characterization $(q; q)_\infty = \prod_{n=0}^{\infty} (1 - q^{n + 1})$ for
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem qPochhammerInf_self_eq_tprod {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [qPochhammerInf_eq_tprod q hq]
  exact tprod_congr fun n ↦ by rw [← pow_succ']

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_of_pos {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

/-- **Gauss's triangular-number theta identity**: for $\lVert q \rVert < 1$ in a complete normed
field `𝕜`, $\sum_{n=0}^{\infty} q^{n(n+1)/2} = (-q; q)_\infty (q^2; q^2)_\infty$. -/
theorem tsum_pow_tri_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n * (n + 1) / 2)) =
      TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rcases n with _ | n'
      · exact absurd rfl hn
      · exact zero_pow (Nat.div_pos (by nlinarith) two_pos).ne'
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_pos
    have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
    have hq3_ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
    have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq4 hq3_ne
    have h43 : -(q ^ 4) / (q ^ 3) = -q := by field_simp [hq0]
    rw [h43] at hjtp
    let e : ℤ → ℕ := fun k ↦ match k with
      | Int.ofNat m => 2 * m
      | Int.negSucc m => 2 * m + 1
    have he_inj : Function.Injective e := fun a b h ↦ by
      cases a <;> cases b <;> dsimp only [e] at h <;> [congr 1; skip; skip; congr 1] <;> omega
    have he_surj : Function.Surjective e := fun n ↦ by
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
      · exact ⟨Int.ofNat m, rfl⟩
      · exact ⟨Int.negSucc m, rfl⟩
    let equiv : ℤ ≃ ℕ := Equiv.ofBijective e ⟨he_inj, he_surj⟩
    have hexp : ∀ k : ℤ,
        (q ^ 4) ^ (k * (k - 1) / 2) * (q ^ 3) ^ k = q ^ (e k * (e k + 1) / 2) := fun k ↦ by
      cases k with
      | ofNat m =>
        have hm := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (2 * m)))
        have hp : ((m : ℤ) * ((m : ℤ) - 1) / 2) = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
          cases m with
          | zero => simp
          | succ m' =>
            rw [Nat.cast_succ, show (m' + 1 : ℤ) - 1 = (m' : ℤ) by ring,
              show m' + 1 - 1 = m' by omega]
            norm_cast
        have hm' := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self m))
        rw [Int.ofNat_eq_natCast, hp, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul,
          ← pow_add]
        congr 1
        refine Nat.eq_of_mul_eq_mul_left two_pos ?_
        dsimp only [e]
        rw [Nat.mul_add, mul_left_comm 2 4, hm', hm]
        rcases m with _ | m'
        · simp
        · simp; ring
      | negSucc m =>
        dsimp only [e]
        have ht1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (2 * m + 1)))
        have ht2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
        have hp : (Int.negSucc m * (Int.negSucc m - 1) / 2) =
            (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
          rw [Int.negSucc_eq]
          have h1 : (-(m + 1 : ℤ)) * (-(m + 1 : ℤ) - 1) = ((m + 1) * (m + 2) : ℕ) := by
            push_cast; ring
          rw [h1]; norm_cast
        rw [hp, zpow_natCast, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← pow_mul,
          ← pow_mul]
        have hsum : (2 * m + 1) * (2 * m + 1 + 1) / 2 + 3 * (m + 1) =
            4 * ((m + 1) * (m + 2) / 2) := by
          refine Nat.eq_of_mul_eq_mul_left two_pos ?_
          rw [Nat.mul_add, ht1, mul_left_comm 2 4, ht2]; ring
        rw [← hsum, pow_add]
        have hne : q ^ (3 * (m + 1)) ≠ 0 := pow_ne_zero _ hq0
        rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    have hsum_eq : (∑' n : ℕ, q ^ (n * (n + 1) / 2)) =
        ∑' k : ℤ, (q ^ 4) ^ (k * (k - 1) / 2) * (q ^ 3) ^ k := by
      rw [← equiv.tsum_eq]
      exact tsum_congr fun k ↦ (hexp k).symm
    rw [hsum_eq, hjtp]
    have hev_odd : TauCeti.qPochhammerInf (-q) (q ^ 2) =
        TauCeti.qPochhammerInf (-q) (q ^ 4) * TauCeti.qPochhammerInf (-q ^ 3) (q ^ 4) := by
      simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring, show -q * q ^ 2 = -q ^ 3 by ring] using
        QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq2
    have hsq4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
      have h := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
      rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
    have hev2 : TauCeti.qPochhammerInf (-q) q =
        TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
      simpa [show -q * q = -q ^ 2 by ring] using QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
    calc TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * TauCeti.qPochhammerInf (-q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (-q) (q ^ 4)
        = TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
            (TauCeti.qPochhammerInf (-q) (q ^ 4) * TauCeti.qPochhammerInf (-q ^ 3) (q ^ 4)) := by
          ring
      _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (-q) (q ^ 2) := by rw [hev_odd, hsq4]
      _ = (TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)) *
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by ring
      _ = TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by rw [hev2]

/-- **Jacobi's square theta identity (bilateral form)**: for $\lVert q \rVert < 1$ in a complete
normed field `𝕜`, $\sum_{g \in \mathbb{Z}} q^{|g|^2} = (-q; q^2)_\infty^2 (q^2; q^2)_\infty$. -/
theorem tsum_pow_natAbs_sq_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' g : ℤ, q ^ g.natAbs ^ 2) =
      TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro g hg
      exact zero_pow (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hg))
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_pos
    have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq2 hq0
    rw [show -(q ^ 2) / q = -q by field_simp [hq0]] at hjtp
    have hL : (∑' g : ℤ, q ^ g.natAbs ^ 2) =
        ∑' g : ℤ, (q ^ 2) ^ (g * (g - 1) / 2) * q ^ g := by
      refine tsum_congr fun g ↦ ?_
      have hexp : 2 * (g * (g - 1) / 2) + g = ((g.natAbs ^ 2 : ℕ) : ℤ) := by
        obtain ⟨m, hm⟩ := (Int.even_mul_pred_self g).two_dvd
        have hg2 : ((g.natAbs ^ 2 : ℕ) : ℤ) = g ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
        rw [show g * (g - 1) / 2 = m by omega, hg2]; linarith
      rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_ofNat, hexp, zpow_natCast]
    rw [hL, hjtp]; ring

/-- **Jacobi's square theta identity (one-sided form)**: for $\lVert q \rVert < 1$ in a complete
normed field `𝕜`, $1 + 2 \sum_{n=0}^{\infty} q^{(n+1)^2} = (-q; q^2)_\infty^2 (q^2; q^2)_\infty$. -/
theorem one_add_two_mul_tsum_pow_succ_sq_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    1 + 2 * (∑' n : ℕ, q ^ ((n + 1) ^ 2)) =
      TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hsum : Summable fun n : ℕ ↦ q ^ ((n + 1) ^ 2) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) fun n ↦ ?_
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  have hnat : Summable fun n : ℕ ↦ q ^ n ^ 2 := (summable_nat_add_iff 1).mp hsum
  have hz : Summable fun g : ℤ ↦ q ^ g.natAbs ^ 2 := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa [Int.natAbs_natCast] using hnat, by simpa [Int.natAbs_neg] using hnat⟩
  have hsplit : (∑' g : ℤ, q ^ g.natAbs ^ 2) = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun g ↦ by simp [Int.natAbs_neg]) hz,
      tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ q ^ (n : ℤ).natAbs ^ 2)]
    simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero,
      Int.natAbs_natCast, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← hsplit, tsum_pow_natAbs_sq_eq_qPochhammerInf hq]

/-- **Jacobi's cube identity (analytic)**: for $\lVert q \rVert < 1$ in a complete normed field
`𝕜`, $\sum_{n=0}^{\infty} (-1)^n (2n+1) q^{n(n+1)/2} = (q; q)_\infty^3$. -/
theorem tsum_neg_one_pow_mul_odd_pow_tri_eq_qPochhammerInf_cube {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * (2 * n + 1 : 𝕜) * q ^ (n * (n + 1) / 2)) =
      TauCeti.qPochhammerInf q q ^ 3 := by
  let P : PowerSeries ℤ := PowerSeries.pentagonalSeries ℤ
  let a : ℕ → 𝕜 := fun n ↦ ((PowerSeries.coeff n P : ℤ) : 𝕜) * q ^ n
  have ha_norm : Summable fun n : ℕ ↦ ‖a n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
    dsimp only [a]
    rw [norm_mul, norm_pow]
    have hc : ‖((PowerSeries.coeff n P : ℤ) : 𝕜)‖ ≤ 1 := by
      by_cases hn : n ∈ Set.range pentagonal
      · obtain ⟨k, rfl⟩ := hn
        rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow,
          Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
      · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn, Int.cast_zero, norm_zero]
        exact zero_le_one
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) n) hc
  have hP_sum : (∑' n : ℕ, a n) = TauCeti.qPochhammerInf q q := by
    have hinj : Function.Injective pentagonal := pentagonal_injective
    have h0 : ∀ n : ℕ, n ∉ Set.range pentagonal → a n = 0 := fun n hn ↦ by
      dsimp only [a]
      rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn, Int.cast_zero, zero_mul]
    have hrew := ((hinj.hasSum_iff h0).mpr ha_norm.of_norm.hasSum).tsum_eq
    rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq, ← hrew]
    refine tsum_congr fun k ↦ ?_
    dsimp only [Function.comp_def, a]
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    have hexp : (k * (3 * k - 1) / 2 : ℤ) = (pentagonal k : ℤ) := (natCast_pentagonal k).symm
    have hsign : (-1 : 𝕜) ^ k = (-1 : 𝕜) ^ k.natAbs := by
      cases k with
      | ofNat n => simp
      | negSucc n =>
        have hna : (Int.negSucc n).natAbs = n + 1 := rfl
        rw [hna, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, inv_neg,
          inv_one]
    rw [hsign, hexp, zpow_natCast]
  let b : ℕ → 𝕜 := fun n ↦ ((PowerSeries.coeff n (P ^ 2) : ℤ) : 𝕜) * q ^ n
  have hb_eq : ∀ n : ℕ, b n = ∑ kl ∈ Finset.antidiagonal n, a kl.1 * a kl.2 := fun n ↦ by
    dsimp only [a, b]
    rw [sq, PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl
    rw [Int.cast_mul, ← hkl, pow_add]; ring
  have hb_norm : Summable fun n : ℕ ↦ ‖b n‖ :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm ha_norm ha_norm).congr fun n ↦ by
      rw [hb_eq]
  have hP2_sum : (∑' n : ℕ, a n) * (∑' n : ℕ, a n) = ∑' n : ℕ, b n := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm ha_norm]
    exact tsum_congr fun n ↦ (hb_eq n).symm
  let c : ℕ → 𝕜 := fun n ↦ ((PowerSeries.coeff n (P ^ 3) : ℤ) : 𝕜) * q ^ n
  have hc_eq : ∀ n : ℕ, c n = ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := fun n ↦ by
    dsimp only [a, b, c]
    rw [show P ^ 3 = P * P ^ 2 by ring, PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl
    rw [Int.cast_mul, ← hkl, pow_add]; ring
  have hc_norm : Summable fun n : ℕ ↦ ‖c n‖ :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm ha_norm hb_norm).congr fun n ↦ by
      rw [hc_eq]
  have hP3_sum : TauCeti.qPochhammerInf q q ^ 3 = ∑' n : ℕ, c n := by
    rw [show TauCeti.qPochhammerInf q q ^ 3 =
        TauCeti.qPochhammerInf q q * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q q)
      by ring, ← hP_sum, hP2_sum,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hb_norm]
    exact tsum_congr fun n ↦ (hc_eq n).symm
  have hJ_sum : (∑' n : ℕ, c n) =
      ∑' k : ℕ, (-1 : 𝕜) ^ k * (2 * k + 1 : 𝕜) * q ^ (k * (k + 1) / 2) := by
    have hinj : Function.Injective (fun k : ℕ ↦ k * (k + 1) / 2) := by
      refine (strictMono_nat_of_lt_succ fun k ↦ ?_).injective
      have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
      nlinarith
    have h0 : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ k * (k + 1) / 2) → c n = 0 := fun n hn ↦ by
      dsimp only [c, P]
      rw [PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries ℤ,
        PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ fun k hk ↦ hn ⟨k, hk⟩, Int.cast_zero,
        zero_mul]
    have hrew := ((hinj.hasSum_iff h0).mpr hc_norm.of_norm.hasSum).tsum_eq
    rw [← hrew]
    refine tsum_congr fun k ↦ ?_
    dsimp only [Function.comp_def, c, P]
    rw [PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries ℤ,
      PowerSeries.coeff_jacobiCubeSeries_tri]
    push_cast; rfl
  rw [hP3_sum, hJ_sum]

/-- **Bilateral $\{l, s\}$-quadratic theta identity**: for `0 < l`, `0 < s`, and
$\lVert q \rVert < 1$ in a complete normed field `𝕜`,
$\sum_{g \in \mathbb{Z}} q^{s g^2 + l g (g + 1)} =
(-q^{s + 2 l}; q^{2(s + l)})_\infty (-q^s; q^{2(s + l)})_\infty
(q^{2(s + l)}; q^{2(s + l)})_\infty$. -/
theorem tsum_pow_quadratic_eq_qPochhammerInf {l s : ℕ} (hl : 0 < l) (hs : 0 < s)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' g : ℤ, q ^ (Int.toNat (s * g ^ 2 + l * g * (g + 1)))) =
      TauCeti.qPochhammerInf (-q ^ (s + 2 * l)) (q ^ (2 * (s + l))) *
      TauCeti.qPochhammerInf (-q ^ s) (q ^ (2 * (s + l))) *
      TauCeti.qPochhammerInf (q ^ (2 * (s + l))) (q ^ (2 * (s + l))) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single (0 : ℤ)]
    · simp [hs.ne', show 2 * (s + l) ≠ 0 by omega]
    · intro g hg
      have hexp : 0 < Int.toNat ((s : ℤ) * g ^ 2 + l * g * (g + 1)) := by
        have hpos : (0 : ℤ) < s * g ^ 2 + l * g * (g + 1) := by
          have hg2 : 1 ≤ g ^ 2 := by rcases lt_or_gt_of_ne hg with h | h <;> nlinarith
          have hg1 : 0 ≤ g * (g + 1) := by rcases le_or_gt 0 g with h | h <;> nlinarith
          have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
          have hl0 : (0 : ℤ) ≤ l := by exact_mod_cast hl.le
          nlinarith
        omega
      exact zero_pow hexp.ne'
  · have hQ : ‖q ^ (2 * (s + l))‖ < 1 := norm_pow_lt_one_of_pos hq (by omega)
    have hz : q ^ (s + 2 * l) ≠ 0 := pow_ne_zero _ hq0
    have hjtp := QCalculus.tsum_jacobi_triple_product_pos hQ hz
    have hdiv : -(q ^ (2 * (s + l))) / (q ^ (s + 2 * l)) = -q ^ s := by
      rw [show 2 * (s + l) = (s + 2 * l) + s by omega, pow_add]
      field_simp [hz]
    rw [hdiv] at hjtp
    have hL : (∑' g : ℤ, q ^ (Int.toNat (s * g ^ 2 + l * g * (g + 1)))) =
        ∑' g : ℤ, (q ^ (2 * (s + l))) ^ (g * (g - 1) / 2) * (q ^ (s + 2 * l)) ^ g := by
      refine tsum_congr fun g ↦ ?_
      have hexp : ((2 * (s + l) : ℕ) : ℤ) * (g * (g - 1) / 2) + ((s + 2 * l : ℕ) : ℤ) * g =
          ((Int.toNat (s * g ^ 2 + l * g * (g + 1)) : ℕ) : ℤ) := by
        obtain ⟨m, hm⟩ := (Int.even_mul_pred_self g).two_dvd
        rw [show g * (g - 1) / 2 = m by omega]
        have hnn : 0 ≤ (s : ℤ) * g ^ 2 + l * g * (g + 1) := by
          have hg1 : 0 ≤ g * (g + 1) := by rcases le_or_gt 0 g with h | h <;> nlinarith
          nlinarith
        rw [Int.toNat_of_nonneg hnn]
        push_cast
        linear_combination -(s + l : ℤ) * hm
      rw [← zpow_natCast q (2 * (s + l)), ← zpow_natCast q (s + 2 * l), ← zpow_mul,
        ← zpow_mul, ← zpow_add₀ hq0, hexp, zpow_natCast]
    rw [hL, hjtp]; ring

/-- Infinite $q$-Pochhammer identity $(q^2; q^2)_\infty = (q; q)_\infty (-q; q)_\infty$ for
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem qPochhammerInf_sq_eq_mul_neg {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q :=
  QCalculus.qPochhammerInf_sq_eq_mul_neg q hq

/-- Infinite $q$-Pochhammer identity $(-q; q^2)_\infty = (-q; q)_\infty / (-q^2; q^2)_\infty$ for
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem qPochhammerInf_neg_odd_eq_div {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_pos
  have hne : TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [norm_neg])
  have hev := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [show -q * q = -q ^ 2 by ring] at hev
  exact eq_div_of_mul_eq hne hev.symm

/-- Infinite $q$-Pochhammer parity splitting $(q; q^2)_\infty (q^2; q^2)_\infty = (q; q)_\infty$
for $\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem qPochhammerInf_odd_mul_even {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf q q := by
  have hev := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [← sq] at hev
  exact hev.symm

/-- Infinite $q$-Pochhammer mod-$6$ splitting
$(-q^5; q^6)_\infty (-q; q^6)_\infty (-q^3; q^6)_\infty = (-q; q^2)_\infty$ for
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem qPochhammerInf_neg_mod6 {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q ^ 5) (q ^ 6) * TauCeti.qPochhammerInf (-q) (q ^ 6) *
        TauCeti.qPochhammerInf (-q ^ 3) (q ^ 6) =
      TauCeti.qPochhammerInf (-q) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_pos
  have hcube := QCalculus.qPochhammerInf_eq_mul_cube (-q) hq2
  rw [show (q ^ 2) ^ 3 = q ^ 6 by ring, show -q * q ^ 2 = -q ^ 3 by ring,
    show -q * (q ^ 2) ^ 2 = -q ^ 5 by ring] at hcube
  rw [hcube]; ring

end AnalyticBridge

section RealWitnesses

/-- Non-vacuity witness: $(1/2; 1/2)_\infty \ne 0$ over $\mathbb{R}$. -/
theorem qPochhammerInf_half_ne_zero : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)

/-- Non-vacuity witness: $(1/2; 1/2)_\infty > 0$ over $\mathbb{R}$. -/
theorem qPochhammerInf_half_pos : 0 < TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) := by
  have hle : 0 ≤ TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer (by norm_num) (1 / 2 : ℝ))
      (Filter.Eventually.of_forall fun m ↦
        (TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) m).le)
  exact lt_of_le_of_ne hle qPochhammerInf_half_ne_zero.symm

end RealWitnesses

end QSeries
