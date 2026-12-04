module

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Huffing Operator and Three-Dissection of Jacobi's Cube Series

Characteristic-free formal power-series identities over arbitrary commutative rings `R` for
the huffing operator `PowerSeries.huffing` and the exact $3$-dissection of Jacobi's cube series
$E(X)^3 = P(X^3) - 3 X E(X^9)^3$, where
$P(X) = \sum_{k=-\infty}^{\infty} (-1)^k (6 k + 1) X^{k(3k+1)/2}$.

## Main declarations

* `PowerSeries.huffing`, `PowerSeries.huffing_def`, `PowerSeries.coeff_huffing`,
  `PowerSeries.huffing_expand_mul`, `PowerSeries.huffing_X_pow_mul_expand`,
  `PowerSeries.WithPiTopology.continuous_huffing`, `PowerSeries.hasSum_huffing`,
  `PowerSeries.huffing_tsum`: the $m$-huffing operator $H_m(f) = E_m(D_{m,0}(f))$.
* `PowerSeries.jacobiCubeModThreeZero`, `PowerSeries.jacobiCubeModThreeZero_def`,
  `PowerSeries.coeff_jacobiCubeModThreeZero_pentagonal_neg`,
  `PowerSeries.jacobiCubeModThreeZero_low_coeffs`: the $0$-residue component $P(X)$ of $E(X)^3$.
* `PowerSeries.pentagonalSeries_cube_three_dissect`,
  `PowerSeries.dissect_three_zero_pentagonalSeries_cube`,
  `PowerSeries.dissect_three_one_pentagonalSeries_cube`,
  `PowerSeries.dissect_three_two_pentagonalSeries_cube`,
  `PowerSeries.huffing_three_pentagonalSeries_cube`: exact $3$-dissection of $E(X)^3$.
-/

public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: The Huffing Operator -/

section Huffing

/-- The $m$-huffing operator $H_m\bigl(\sum_{n=0}^{\infty} a_n X^n\bigr) =
\sum_{n=0}^{\infty} a_{m n} X^{m n}$ on `R⟦X⟧`, normalized to `0` when `m = 0`. -/
noncomputable def huffing {R : Type*} [CommRing R] (m : ℕ) (f : R⟦X⟧) : R⟦X⟧ :=
  if hm : m = 0 then 0 else expand m hm (dissect m 0 f)

/-- Unfolding definition for `PowerSeries.huffing`. -/
lemma huffing_def {R : Type*} [CommRing R] (m : ℕ) (f : R⟦X⟧) :
    huffing m f = if hm : m = 0 then 0 else expand m hm (dissect m 0 f) := (rfl)

section HuffingAPI
variable {R S : Type*} [CommRing R] [CommRing S]

/-- For nonzero `m`, `huffing m f` equals `expand m hm (dissect m 0 f)`. -/
lemma huffing_eq_expand_dissect {m : ℕ} (hm : m ≠ 0) (f : R⟦X⟧) :
    huffing m f = expand m hm (dissect m 0 f) := by
  simp [huffing_def, hm]

@[simp, grind =] lemma huffing_zero_left (f : R⟦X⟧) : huffing 0 f = 0 := by
  simp [huffing_def]

@[simp, grind =] lemma coeff_huffing {m : ℕ} (hm : m ≠ 0) (n : ℕ) (f : R⟦X⟧) :
    coeff n (huffing m f) = if m ∣ n then coeff n f else 0 := by
  rw [huffing_eq_expand_dissect hm]
  by_cases hd : m ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [ite_eq_left ⟨k, rfl⟩, coeff_expand_mul, coeff_dissect, add_zero]
  · rw [ite_eq_right hd, coeff_expand_of_not_dvd m hm _ hd]

@[grind =] lemma coeff_huffing_mul {m : ℕ} (hm : m ≠ 0) (n : ℕ) (f : R⟦X⟧) :
    coeff (m * n) (huffing m f) = coeff (m * n) f := by
  simp [coeff_huffing hm]

/-- Coefficients of `huffing m f` at indices not divisible by `m` vanish. -/
lemma coeff_huffing_of_not_dvd {m n : ℕ} (hm : m ≠ 0) (hd : ¬ m ∣ n) (f : R⟦X⟧) :
    coeff n (huffing m f) = 0 := by
  simp [coeff_huffing hm, hd]

@[simp, grind =] lemma huffing_zero (m : ℕ) : huffing m (0 : R⟦X⟧) = 0 := by
  by_cases hm : m = 0 <;> simp [hm, huffing_def]

@[simp, grind =] lemma huffing_add (m : ℕ) (f g : R⟦X⟧) :
    huffing m (f + g) = huffing m f + huffing m g := by
  by_cases hm : m = 0
  · simp [hm]
  · simp [huffing_eq_expand_dissect hm]

@[simp, grind =] lemma huffing_neg (m : ℕ) (f : R⟦X⟧) : huffing m (-f) = -huffing m f := by
  by_cases hm : m = 0
  · simp [hm]
  · simp [huffing_eq_expand_dissect hm]

@[simp, grind =] lemma huffing_sub (m : ℕ) (f g : R⟦X⟧) :
    huffing m (f - g) = huffing m f - huffing m g := by
  by_cases hm : m = 0
  · simp [hm]
  · simp [huffing_eq_expand_dissect hm]

@[simp, grind =] lemma huffing_smul (m : ℕ) (c : R) (f : R⟦X⟧) :
    huffing m (c • f) = c • huffing m f := by
  by_cases hm : m = 0
  · simp [hm]
  · ext n
    by_cases hd : m ∣ n
    · simp [coeff_huffing hm, hd]
    · simp [coeff_huffing hm, hd]

/-- Natural-number scalar multiplication commutes with `PowerSeries.huffing`. -/
lemma huffing_nsmul (m k : ℕ) (f : R⟦X⟧) : huffing m (k • f) = k • huffing m f := by
  by_cases hm : m = 0
  · simp [hm]
  · ext n
    by_cases hd : m ∣ n
    · simp [coeff_huffing hm, hd]
    · simp [coeff_huffing hm, hd]

/-- Integer scalar multiplication commutes with `PowerSeries.huffing`. -/
lemma huffing_zsmul (m : ℕ) (k : ℤ) (f : R⟦X⟧) : huffing m (k • f) = k • huffing m f := by
  by_cases hm : m = 0
  · simp [hm]
  · ext n
    by_cases hd : m ∣ n
    · simp [coeff_huffing hm, hd]
    · simp [coeff_huffing hm, hd]

@[simp, grind =] lemma huffing_C_mul (m : ℕ) (c : R) (f : R⟦X⟧) :
    huffing m (C c * f) = C c * huffing m f := by
  simpa [smul_eq_C_mul] using huffing_smul m c f

@[simp, grind =] lemma huffing_mul_C (m : ℕ) (f : R⟦X⟧) (c : R) :
    huffing m (f * C c) = huffing m f * C c := by
  rw [mul_comm, huffing_C_mul, mul_comm]

@[simp, grind =] lemma huffing_one {m : ℕ} (hm : m ≠ 0) : huffing m (1 : R⟦X⟧) = 1 := by
  rw [huffing_eq_expand_dissect hm, dissect_one_zero hm, map_one]

/-- Coefficientwise ring homomorphisms commute with `PowerSeries.huffing`. -/
lemma huffing_map (φ : R →+* S) (m : ℕ) (f : R⟦X⟧) :
    huffing m (map φ f) = map φ (huffing m f) := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [huffing_eq_expand_dissect hm, huffing_eq_expand_dissect hm, dissect_map, map_expand]

/-- Finite sums commute with `PowerSeries.huffing`. -/
lemma huffing_sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → R⟦X⟧) :
    huffing m (∑ i ∈ s, f i) = ∑ i ∈ s, huffing m (f i) := by
  by_cases hm : m = 0
  · simp [hm]
  · ext n
    by_cases hd : m ∣ n
    · simp [coeff_huffing hm, hd]
    · simp [coeff_huffing hm, hd]

@[simp, grind =] lemma huffing_expand_zero {m : ℕ} (hm : m ≠ 0) (f : R⟦X⟧) :
    huffing m (expand m hm f) = expand m hm f := by
  rw [huffing_eq_expand_dissect hm, dissect_expand_zero]

/-- An `expand m hm f` factor pulls out on the left of `PowerSeries.huffing m`. -/
theorem huffing_expand_mul {m : ℕ} (hm : m ≠ 0) (f g : R⟦X⟧) :
    huffing m (expand m hm f * g) = expand m hm f * huffing m g := by
  rw [huffing_eq_expand_dissect hm, huffing_eq_expand_dissect hm,
    dissect_expand_mul hm (Nat.pos_of_ne_zero hm), map_mul]

/-- An `expand m hm g` factor pulls out on the right of `PowerSeries.huffing m`. -/
theorem huffing_mul_expand {m : ℕ} (hm : m ≠ 0) (f g : R⟦X⟧) :
    huffing m (f * expand m hm g) = huffing m f * expand m hm g := by
  rw [mul_comm, huffing_expand_mul hm, mul_comm]

/-- For `s < m`, `huffing m (X ^ s * expand m hm g)` vanishes unless `s = 0`. -/
theorem huffing_X_pow_mul_expand {m s : ℕ} (hm : m ≠ 0) (hs : s < m) (g : R⟦X⟧) :
    huffing m (X ^ s * expand m hm g) = if s = 0 then expand m hm g else 0 := by
  split_ifs with hs0
  · subst hs0; simp
  · ext n; rw [map_zero]
    by_cases hmn : m ∣ n
    · obtain ⟨k, rfl⟩ := hmn
      rw [coeff_huffing_mul hm]
      by_cases hk : m * k < s
      · rw [coeff_X_pow_mul']
        split_ifs with hle
        · omega
        · rfl
      · rw [coeff_X_pow_mul']
        split_ifs with hle
        · refine coeff_expand_of_not_dvd m hm g fun ⟨t, ht⟩ ↦ hs0 ?_
          have ht' : m * k = m * t + s := by omega
          have hmod := congrArg (· % m) ht'
          simp only [Nat.mul_mod_right, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hs] at hmod
          exact hmod.symm
        · rfl
    · exact coeff_huffing_of_not_dvd hm hmn _

/-- Continuity of `PowerSeries.huffing m` in `PowerSeries.WithPiTopology`. -/
theorem WithPiTopology.continuous_huffing [TopologicalSpace R] (m : ℕ) :
    Continuous (huffing m : R⟦X⟧ → R⟦X⟧) := by
  by_cases hm : m = 0
  · subst hm
    have h0 : (huffing 0 : R⟦X⟧ → R⟦X⟧) = fun _ ↦ 0 := funext huffing_zero_left
    rw [h0]
    exact continuous_const
  · have hfn : (huffing m : R⟦X⟧ → R⟦X⟧) = fun f ↦ expand m hm (dissect m 0 f) :=
      funext fun f ↦ huffing_eq_expand_dissect hm f
    rw [hfn]
    exact (WithPiTopology.continuous_expand m hm).comp (WithPiTopology.continuous_dissect m 0)

/-- `PowerSeries.huffing m` commutes with `HasSum`. -/
theorem hasSum_huffing {ι : Type*} [TopologicalSpace R] {f : ι → R⟦X⟧} {g : R⟦X⟧}
    (hf : HasSum f g) (m : ℕ) : HasSum (fun i ↦ huffing m (f i)) (huffing m g) := by
  by_cases hm : m = 0
  · subst hm
    simp only [huffing_zero_left]
    exact hasSum_zero
  · simp_rw [huffing_eq_expand_dissect hm]
    exact hasSum_expand (hasSum_dissect hf m 0) m hm

/-- `PowerSeries.huffing m` commutes with `tsum`. -/
theorem huffing_tsum {ι : Type*} [TopologicalSpace R] [T2Space R] {f : ι → R⟦X⟧}
    (hf : Summable f) (m : ℕ) : huffing m (∑' i, f i) = ∑' i, huffing m (f i) :=
  (hasSum_huffing hf.hasSum m).tsum_eq.symm

end HuffingAPI

end Huffing

/-! ### Part 2: The Series $P(X)$ and $3$-Dissection of $E(X)^3$ -/

section CubeThreeDissection

private lemma natAbs_le_pentagonal_neg (k : ℤ) : k.natAbs ≤ pentagonal (-k) := by
  have h2 := two_mul_natCast_pentagonal_neg k
  cases k with
  | ofNat n =>
    rcases n with _ | m
    · simp
    · have hle : (2 : ℤ) * (m + 1 : ℤ) ≤ 2 * (pentagonal (-Int.ofNat (m + 1)) : ℤ) := by
        rw [h2]
        have : Int.ofNat (m + 1) = (m : ℤ) + 1 := rfl
        nlinarith
      have : Int.natAbs (Int.ofNat (m + 1)) = m + 1 := rfl
      omega
  | negSucc n =>
    have hle : (2 : ℤ) * (n + 1 : ℤ) ≤ 2 * (pentagonal (-Int.negSucc n) : ℤ) := by
      rw [h2]
      have : Int.negSucc n = -((n : ℤ) + 1) := rfl
      nlinarith
    have : Int.natAbs (Int.negSucc n) = n + 1 := rfl
    omega

private lemma mem_Icc_of_pentagonal_neg_eq {k : ℤ} {n : ℕ} (hk : pentagonal (-k) = n) :
    k ∈ Finset.Icc (-(n : ℤ)) n := by
  have h := natAbs_le_pentagonal_neg k
  rw [hk] at h
  rw [Finset.mem_Icc]
  omega

/-- The formal series $P(X) = \sum_{n=-\infty}^{\infty} (-1)^n (6n + 1) X^{n(3n+1)/2}$ in
`R⟦X⟧`, appearing as the $0$-residue $3$-dissection component of $E(X)^3$. -/
noncomputable def jacobiCubeModThreeZero (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun n ↦
    ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ pentagonal (-k) = n),
      (k.negOnePow : R) * (6 * k + 1 : R)

/-- Unfolding definition for `PowerSeries.jacobiCubeModThreeZero`. -/
lemma jacobiCubeModThreeZero_def (R : Type*) [CommRing R] :
    jacobiCubeModThreeZero R =
      mk fun n ↦
        ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ pentagonal (-k) = n),
          (k.negOnePow : R) * (6 * k + 1 : R) := (rfl)

section ModThreeZeroAPI
variable (R : Type*) [CommRing R]

/-- Coefficient formula for `PowerSeries.jacobiCubeModThreeZero`. -/
lemma coeff_jacobiCubeModThreeZero (n : ℕ) :
    coeff n (jacobiCubeModThreeZero R) =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ pentagonal (-k) = n),
        (k.negOnePow : R) * (6 * k + 1 : R) := by
  rw [jacobiCubeModThreeZero_def, coeff_mk]

/-- Coefficient of `jacobiCubeModThreeZero R` at `pentagonal (-k) = k(3k+1)/2`. -/
@[simp, grind =] lemma coeff_jacobiCubeModThreeZero_pentagonal_neg (k : ℤ) :
    coeff (pentagonal (-k)) (jacobiCubeModThreeZero R) = (k.negOnePow : R) * (6 * k + 1 : R) := by
  rw [coeff_jacobiCubeModThreeZero]
  refine Finset.sum_eq_single k ?_ ?_
  · intro j hj hjk
    rw [Finset.mem_filter] at hj
    exfalso
    exact hjk (neg_inj.mp (pentagonal_injective hj.2))
  · intro hk
    exfalso
    exact hk (Finset.mem_filter.mpr ⟨mem_Icc_of_pentagonal_neg_eq rfl, rfl⟩)

/-- Vanishing of coefficients of `jacobiCubeModThreeZero R` off `{pentagonal (-k) | k : ℤ}`. -/
lemma coeff_jacobiCubeModThreeZero_eq_zero {n : ℕ} (hn : ∀ k : ℤ, pentagonal (-k) ≠ n) :
    coeff n (jacobiCubeModThreeZero R) = 0 := by
  rw [coeff_jacobiCubeModThreeZero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  exact absurd hk.2 (hn k)

/-- Constant coefficient of `jacobiCubeModThreeZero R`. -/
@[simp, grind =] lemma constantCoeff_jacobiCubeModThreeZero :
    constantCoeff (jacobiCubeModThreeZero R) = 1 := by
  have h0 := coeff_jacobiCubeModThreeZero_pentagonal_neg R 0
  have hp0 : pentagonal (-0 : ℤ) = 0 := by rw [pentagonal_neg]; decide
  rw [hp0] at h0
  simpa using h0

/-- `jacobiCubeModThreeZero R` is a unit in `R⟦X⟧`. -/
theorem isUnit_jacobiCubeModThreeZero : IsUnit (jacobiCubeModThreeZero R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_jacobiCubeModThreeZero]
  exact isUnit_one

/-- Coefficient-ring homomorphisms preserve `PowerSeries.jacobiCubeModThreeZero`. -/
@[simp, grind =] lemma map_jacobiCubeModThreeZero {S : Type*} [CommRing S] (φ : R →+* S) :
    map φ (jacobiCubeModThreeZero R) = jacobiCubeModThreeZero S := by
  ext n
  rw [coeff_map, coeff_jacobiCubeModThreeZero, coeff_jacobiCubeModThreeZero, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hR : (k.negOnePow : R) * (6 * k + 1 : R) = (((k.negOnePow : ℤ) * (6 * k + 1) : ℤ) : R) := by
    push_cast; rfl
  have hS : (k.negOnePow : S) * (6 * k + 1 : S) = (((k.negOnePow : ℤ) * (6 * k + 1) : ℤ) : S) := by
    push_cast; rfl
  rw [hR, hS, map_intCast]

/-- First six coefficients (`X^0` through `X^5`) of `jacobiCubeModThreeZero R`. -/
theorem jacobiCubeModThreeZero_low_coeffs :
    coeff 0 (jacobiCubeModThreeZero R) = 1 ∧ coeff 1 (jacobiCubeModThreeZero R) = 5 ∧
      coeff 2 (jacobiCubeModThreeZero R) = -7 ∧ coeff 3 (jacobiCubeModThreeZero R) = 0 ∧
      coeff 4 (jacobiCubeModThreeZero R) = 0 ∧ coeff 5 (jacobiCubeModThreeZero R) = -11 := by
  have h1 := coeff_jacobiCubeModThreeZero_pentagonal_neg R (-1)
  have h2 := coeff_jacobiCubeModThreeZero_pentagonal_neg R 1
  have h5 := coeff_jacobiCubeModThreeZero_pentagonal_neg R (-2)
  have hp1 : pentagonal (-(-1 : ℤ)) = 1 := by rw [pentagonal_neg]; decide
  have hp2 : pentagonal (-(1 : ℤ)) = 2 := by rw [pentagonal_neg]; decide
  have hp5 : pentagonal (-(-2 : ℤ)) = 5 := by rw [pentagonal_neg]; decide
  rw [hp1] at h1; rw [hp2] at h2; rw [hp5] at h5
  have hc1 : ((-1 : ℤ).negOnePow : R) * (6 * (-1 : ℤ) + 1 : R) = 5 := by
    rw [show ((-1 : ℤ).negOnePow : R) = -1 by simp]; norm_num
  have hc2 : ((1 : ℤ).negOnePow : R) * (6 * (1 : ℤ) + 1 : R) = -7 := by
    rw [show ((1 : ℤ).negOnePow : R) = -1 by simp]; norm_num
  have hc5 : ((-2 : ℤ).negOnePow : R) * (6 * (-2 : ℤ) + 1 : R) = -11 := by
    rw [show ((-2 : ℤ).negOnePow : R) = 1 by simp]; norm_num
  have hnot3 : ∀ k : ℤ, pentagonal (-k) ≠ 3 := fun k hk ↦ by
    have h2m := two_mul_natCast_pentagonal_neg k
    rw [hk] at h2m
    have hle : -3 ≤ k ∧ k ≤ 3 := by
      have := natAbs_le_pentagonal_neg k
      rw [hk] at this
      omega
    rcases hle with ⟨hl, hr⟩
    interval_cases k <;> norm_num at h2m
  have hnot4 : ∀ k : ℤ, pentagonal (-k) ≠ 4 := fun k hk ↦ by
    have h2m := two_mul_natCast_pentagonal_neg k
    rw [hk] at h2m
    have hle : -4 ≤ k ∧ k ≤ 4 := by
      have := natAbs_le_pentagonal_neg k
      rw [hk] at this
      omega
    rcases hle with ⟨hl, hr⟩
    interval_cases k <;> norm_num at h2m
  refine ⟨by simp, h1.trans hc1, h2.trans hc2,
    coeff_jacobiCubeModThreeZero_eq_zero R hnot3,
    coeff_jacobiCubeModThreeZero_eq_zero R hnot4, h5.trans hc5⟩

end ModThreeZeroAPI

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_pent_neg (m : ℕ) : 2 * (m * (3 * m + 1) / 2) = m * (3 * m + 1) := by
  refine Nat.mul_div_cancel' (even_iff_two_dvd.mp ?_)
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r * (3 * (r + r) + 1), by ring⟩
  · exact ⟨(2 * r + 1) * (3 * r + 2), by ring⟩

private lemma two_mul_pent_pos (m : ℕ) :
    2 * ((m + 1) * (3 * m + 2) / 2) = (m + 1) * (3 * m + 2) := by
  refine Nat.mul_div_cancel' (even_iff_two_dvd.mp ?_)
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨(2 * r + 1) * (3 * r + 1), by ring⟩
  · exact ⟨(r + 1) * (3 * (2 * r + 1) + 2), by ring⟩

private lemma pentagonal_neg_nonneg (m : ℕ) :
    pentagonal (-(m : ℤ)) = m * (3 * m + 1) / 2 := by
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  rw [two_mul_pent_neg]
  zify
  exact two_mul_natCast_pentagonal_neg (m : ℤ)

private lemma pentagonal_pos_eq (m : ℕ) :
    pentagonal ((m + 1 : ℕ) : ℤ) = (m + 1) * (3 * m + 2) / 2 := by
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  rw [two_mul_pent_pos]
  zify
  have h := two_mul_natCast_pentagonal ((m + 1 : ℕ) : ℤ)
  push_cast at h ⊢
  linarith

private lemma tri_three_mul (m : ℕ) : (3 * m) * (3 * m + 1) / 2 = 3 * pentagonal (-(m : ℤ)) := by
  rw [pentagonal_neg_nonneg]
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  rw [two_mul_tri, mul_left_comm 2 3, two_mul_pent_neg]; ring

private lemma tri_three_mul_add_one (m : ℕ) :
    (3 * m + 1) * (3 * m + 2) / 2 = 9 * (m * (m + 1) / 2) + 1 := by
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  rw [two_mul_tri, Nat.mul_add 2 _ 1, mul_left_comm 2 9, two_mul_tri]; ring

private lemma tri_three_mul_add_two (m : ℕ) :
    (3 * m + 2) * (3 * m + 3) / 2 = 3 * pentagonal ((m + 1 : ℕ) : ℤ) := by
  rw [pentagonal_pos_eq]
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  rw [two_mul_tri, mul_left_comm 2 3, two_mul_pent_pos]; ring

/-- **Jacobi's cube $3$-dissection**: over any commutative ring `R`,
$E(X)^3 = P(X^3) - 3 X E(X^9)^3$ in `R⟦X⟧`. -/
theorem pentagonalSeries_cube_three_dissect (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 3 =
      expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero R) -
        3 • (X * expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3) := by
  rw [pentagonalSeries_cube_eq_jacobiCubeSeries R, ← map_pow (expand 9 (NeZero.ne 9)),
    pentagonalSeries_cube_eq_jacobiCubeSeries R]
  ext n
  have hrhs_case_tri : ∀ k : ℕ, coeff (k * (k + 1) / 2)
      (expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero R) -
        3 • (X * expand 9 (NeZero.ne 9) (jacobiCubeSeries R))) =
      (-1 : R) ^ k * (2 * k + 1 : R) := by
    intro k
    rw [map_sub, map_nsmul]
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with hk | hk | hk
    · have hk3 : k = 3 * (k / 3) := by omega
      set m := k / 3
      rw [hk3, tri_three_mul m, coeff_expand_mul, coeff_jacobiCubeModThreeZero_pentagonal_neg]
      have hX : coeff (3 * pentagonal (-(m : ℤ)))
          (X * expand 9 (NeZero.ne 9) (jacobiCubeSeries R)) = 0 := by
        cases hpent : pentagonal (-(m : ℤ)) with
        | zero => simp
        | succ t =>
          rw [show 3 * (t + 1) = (3 * t + 2) + 1 by omega, coeff_succ_X_mul]
          exact coeff_expand_of_not_dvd 9 (NeZero.ne 9) _ (fun ⟨r, hr⟩ ↦ by omega)
      rw [hX, smul_zero, sub_zero, Int.coe_negOnePow, Int.natAbs_natCast]
      push_cast; rw [pow_mul]; norm_num; ring
    · have hk3 : k = 3 * (k / 3) + 1 := by omega
      set m := k / 3
      rw [hk3, tri_three_mul_add_one m,
        coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (fun ⟨r, hr⟩ ↦ by omega),
        coeff_succ_X_mul, coeff_expand_mul, coeff_jacobiCubeSeries_tri, zero_sub]
      rw [show (3 * m + 1 : ℕ) = 3 * m + 1 from rfl, pow_add, pow_mul]
      norm_num
      ring
    · have hk3 : k = 3 * (k / 3) + 2 := by omega
      set m := k / 3
      rw [hk3, tri_three_mul_add_two m, coeff_expand_mul]
      have hpent : coeff (pentagonal ((m + 1 : ℕ) : ℤ)) (jacobiCubeModThreeZero R) =
          coeff (pentagonal (-(-(m + 1 : ℕ) : ℤ))) (jacobiCubeModThreeZero R) := by rw [neg_neg]
      rw [hpent, coeff_jacobiCubeModThreeZero_pentagonal_neg]
      have hX : coeff (3 * pentagonal ((m + 1 : ℕ) : ℤ))
          (X * expand 9 (NeZero.ne 9) (jacobiCubeSeries R)) = 0 := by
        have hpos : 0 < 3 * pentagonal ((m + 1 : ℕ) : ℤ) := by
          rw [pentagonal_pos_eq]
          have : 2 ≤ (m + 1) * (3 * m + 2) := by nlinarith
          have : 1 ≤ (m + 1) * (3 * m + 2) / 2 := Nat.le_div_iff_mul_le (by decide) |>.mpr this
          omega
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [ht, coeff_succ_X_mul]
        exact coeff_expand_of_not_dvd 9 (NeZero.ne 9) _ (fun ⟨r, hr⟩ ↦ by omega)
      rw [hX, smul_zero, sub_zero, Int.coe_negOnePow, Int.natAbs_neg, Int.natAbs_natCast]
      push_cast
      rw [pow_add (-1 : R) m 1, pow_add (-1 : R) (3 * m) 2, pow_mul (-1 : R) 3 m]
      norm_num; ring
  by_cases hn : ∃ k : ℕ, k * (k + 1) / 2 = n
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_jacobiCubeSeries_tri]
    exact (hrhs_case_tri k).symm
  · push Not at hn
    rw [coeff_jacobiCubeSeries_eq_zero R hn, map_sub, map_nsmul]
    have h1 : coeff n (expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero R)) = 0 := by
      by_cases hd : 3 ∣ n
      · obtain ⟨t, rfl⟩ := hd
        rw [coeff_expand_mul]
        refine coeff_jacobiCubeModThreeZero_eq_zero R fun r hr ↦ ?_
        cases r with
        | ofNat m =>
          apply hn (3 * m)
          have hpent : pentagonal (-(m : ℤ)) = t := hr
          rw [tri_three_mul m, hpent]
        | negSucc m =>
          apply hn (3 * m + 2)
          rw [tri_three_mul_add_two m]
          have hpent : pentagonal ((m + 1 : ℕ) : ℤ) = t := by
            simpa [Int.negSucc_eq, add_comm 1] using hr
          rw [hpent]
      · exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hd
    have h2 : coeff n (X * expand 9 (NeZero.ne 9) (jacobiCubeSeries R)) = 0 := by
      rcases n with _ | m
      · simp
      · rw [coeff_succ_X_mul]
        by_cases hd : 9 ∣ m
        · obtain ⟨s, rfl⟩ := hd
          rw [coeff_expand_mul]
          refine coeff_jacobiCubeSeries_eq_zero R fun r hr ↦ hn (3 * r + 1) ?_
          rw [tri_three_mul_add_one r, hr]
        · exact coeff_expand_of_not_dvd 9 (NeZero.ne 9) _ hd
    rw [h1, h2, smul_zero, sub_zero]

private lemma three_smul_X_expand_nine_eq (R : Type*) [CommRing R] :
    (3 • (X * expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3) : R⟦X⟧) =
      X * expand 3 (NeZero.ne 3) (3 • (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3)) := by
  rw [nsmul_eq_mul, Nat.cast_ofNat, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, map_pow, ← expand_mul]
  ring

/-- Residue-`0` $3$-dissection component of $E(X)^3$: $D_{3,0}(E(X)^3) = P(X)$. -/
theorem dissect_three_zero_pentagonalSeries_cube (R : Type*) [CommRing R] :
    dissect 3 0 (pentagonalSeries R ^ 3) = jacobiCubeModThreeZero R := by
  rw [pentagonalSeries_cube_three_dissect R, dissect_sub, dissect_expand_zero,
    three_smul_X_expand_nine_eq]
  ext n
  rw [map_sub, coeff_dissect, show 3 * n + 0 = 3 * n by omega]
  cases n with
  | zero => simp
  | succ k =>
    rw [show 3 * (k + 1) = (3 * k + 2) + 1 by omega, coeff_succ_X_mul,
      coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (fun ⟨r, hr⟩ ↦ by omega), sub_zero]

/-- Residue-`1` $3$-dissection component of $E(X)^3$: $D_{3,1}(E(X)^3) = -3 E(X^3)^3$. -/
theorem dissect_three_one_pentagonalSeries_cube (R : Type*) [CommRing R] :
    dissect 3 1 (pentagonalSeries R ^ 3) =
      -(3 • (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3)) := by
  rw [pentagonalSeries_cube_three_dissect R, dissect_sub,
    dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide), zero_sub,
    three_smul_X_expand_nine_eq]
  nth_rw 1 [← pow_one (X : R⟦X⟧)]
  rw [dissect_X_pow_mul, dissect_expand_zero]

/-- Residue-`2` $3$-dissection component of $E(X)^3$: $D_{3,2}(E(X)^3) = 0$. -/
theorem dissect_three_two_pentagonalSeries_cube (R : Type*) [CommRing R] :
    dissect 3 2 (pentagonalSeries R ^ 3) = 0 := by
  rw [pentagonalSeries_cube_three_dissect R, dissect_sub,
    dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide), zero_sub,
    three_smul_X_expand_nine_eq]
  ext n
  rw [map_neg, coeff_dissect, map_zero, neg_eq_zero,
    show 3 * n + 2 = (3 * n + 1) + 1 by omega, coeff_succ_X_mul]
  exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (fun ⟨k, hk⟩ ↦ by omega)

/-- Huffing $H_3(E(X)^3) = P(X^3)$. -/
theorem huffing_three_pentagonalSeries_cube (R : Type*) [CommRing R] :
    huffing 3 (pentagonalSeries R ^ 3) = expand 3 (NeZero.ne 3) (jacobiCubeModThreeZero R) := by
  rw [huffing_eq_expand_dissect (NeZero.ne 3), dissect_three_zero_pentagonalSeries_cube]

end CubeThreeDissection

end PowerSeries
