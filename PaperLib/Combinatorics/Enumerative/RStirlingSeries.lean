module

public import PaperLib.Combinatorics.Enumerative.RBell
public import PaperLib.Combinatorics.Enumerative.RStirlingFirst

/-!
# Shifted $r$-Stirling Polynomial Expansions, Generating Series, and Transforms

Complementing `PaperLib.Combinatorics.Enumerative.RStirlingFirst` and
`PaperLib.Combinatorics.Enumerative.RBell`, this module develops the shifted-index
($\genfrac{[}{]}{0pt}{}{n + r}{k + r}_r$ and $\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r$)
generating-function and transform theory for Broder's $r$-Stirling numbers over arbitrary
semirings, rings, and commutative $\mathbb{Q}$-algebras:

- **Shifted Pochhammer expansions and row sums**: rising and falling Pochhammer polynomial
  expansions `Polynomial.ascPochhammer_comp_X_add_eq_sum_rStirlingFirst`,
  `Polynomial.ascPochhammer_eval_add_eq_sum_rStirlingFirst`,
  `Polynomial.descPochhammer_comp_X_sub_eq_sum_signedRStirlingFirst`, and the shifted row sum
  `Nat.sum_rStirlingFirst_add_eq_ascFactorial`.
- **Alternating orthogonality and shifted inversion**: alternating interval orthogonality
  identities `Nat.sum_Icc_rStirlingFirst_add_mul_rStirlingSecond_neg_one_pow` and
  `Nat.sum_Icc_rStirlingSecond_add_mul_rStirlingFirst_neg_one_pow`, together with the
  unbounded shifted $r$-Stirling linear inversion theorem `Nat.rStirling_add_inversion_iff`.
- **Exponential generating series of the first kind**: `PowerSeries.rStirlingFirstPow`, its
  coefficient, constant-term, ring-homomorphism, and $r = 0$ specialization APIs, the
  differential-equation factorization `PowerSeries.one_sub_X_pow_mul_rStirlingFirstPow`, and the
  closed form `PowerSeries.rStirlingFirstPow_eq`.
- **$r$-Stirling transform and exponential generating series from index $0$**:
  `Nat.rStirlingTransform`, `PowerSeries.expGenSeriesFromZero`, its bridge to
  `PowerSeries.expGenSeries`, the unconditional transform identity
  `PowerSeries.expGenSeriesFromZero_rStirlingTransform`, the zero-initial-term specialization
  `PowerSeries.expGenSeries_rStirlingTransform`, and
  `PowerSeries.exists_rStirlingFirstSeries_witness`.

## Main declarations

- `Polynomial.ascPochhammer_comp_X_add_eq_sum_rStirlingFirst`,
  `Polynomial.ascPochhammer_eval_add_eq_sum_rStirlingFirst`,
  `Nat.sum_rStirlingFirst_add_eq_ascFactorial`,
  `Polynomial.descPochhammer_comp_X_sub_eq_sum_signedRStirlingFirst`.
- `Nat.sum_Icc_rStirlingFirst_add_mul_rStirlingSecond_neg_one_pow`,
  `Nat.sum_Icc_rStirlingSecond_add_mul_rStirlingFirst_neg_one_pow`,
  `Nat.rStirling_add_inversion_iff`.
- `PowerSeries.rStirlingFirstPow`, `PowerSeries.rStirlingFirstPow_def`,
  `PowerSeries.coeff_rStirlingFirstPow`, `PowerSeries.constantCoeff_rStirlingFirstPow`,
  `PowerSeries.map_rStirlingFirstPow`, `PowerSeries.rStirlingFirstPow_zero_left`,
  `PowerSeries.one_sub_X_pow_mul_rStirlingFirstPow`, `PowerSeries.rStirlingFirstPow_eq`.
- `Nat.rStirlingTransform`, `Nat.rStirlingTransform_def`, `Nat.rStirlingTransform_zero`,
  `PowerSeries.expGenSeriesFromZero`, `PowerSeries.expGenSeriesFromZero_def`,
  `PowerSeries.coeff_expGenSeriesFromZero`, `PowerSeries.constantCoeff_expGenSeriesFromZero`,
  `PowerSeries.map_expGenSeriesFromZero`, `PowerSeries.expGenSeriesFromZero_eq_C_add_expGenSeries`,
  `PowerSeries.expGenSeriesFromZero_rStirlingTransform`,
  `PowerSeries.expGenSeries_rStirlingTransform`, `PowerSeries.exists_rStirlingFirstSeries_witness`.
-/

public section

open Finset

/-! ### Shifted Pochhammer polynomial expansions and row sum -/

namespace Polynomial

private lemma ascPochhammer_nat_comp_X_add_eq_prod (n r : ℕ) :
    (ascPochhammer ℕ n).comp (X + C r) = ∏ j ∈ Finset.range n, (X + C (r + j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp,
      ← C_eq_natCast, Nat.cast_id, ih, Finset.prod_range_succ, add_assoc, ← map_add,
      add_comm r n]

/-- Monomial expansion of the shifted rising Pochhammer polynomial in $S[X]$ over any semiring
$S$:
$(X + r)^{\overline{n}} = \sum_{k=0}^{n} \genfrac{[}{]}{0pt}{}{n + r}{k + r}_r X^k$. -/
theorem ascPochhammer_comp_X_add_eq_sum_rStirlingFirst (S : Type*) [Semiring S] (n r : ℕ) :
    (ascPochhammer S n).comp (X + C (r : S)) =
      ∑ k ∈ Finset.range (n + 1),
        C (PaperLib.Nat.rStirlingFirst r (n + r) (k + r) : S) * X ^ k := by
  have hnat : (ascPochhammer ℕ n).comp (X + C r) =
      ∑ k ∈ Finset.range (n + 1),
        C (PaperLib.Nat.rStirlingFirst r (n + r) (k + r)) * (X : ℕ[X]) ^ k := by
    rw [ascPochhammer_nat_comp_X_add_eq_prod]
    have hs := (PaperLib.Nat.sum_rStirlingFirst_add_mul_X_pow (R := ℕ) (Nat.le_add_left r n)).symm
    simp only [Nat.add_sub_cancel, Nat.cast_id] at hs
    refine hs.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [add_comm r k]
  have h := congrArg (Polynomial.map (Nat.castRingHom S)) hnat
  simpa [Polynomial.map_comp, ascPochhammer_map, Polynomial.map_sum] using h

/-- Pointwise evaluation of the shifted rising Pochhammer polynomial over any semiring $S$:
$(x + r)^{\overline{n}} = \sum_{k=0}^{n} \genfrac{[}{]}{0pt}{}{n + r}{k + r}_r x^k$. -/
theorem ascPochhammer_eval_add_eq_sum_rStirlingFirst {S : Type*} [Semiring S] (n r : ℕ)
    (x : S) :
    (ascPochhammer S n).eval (x + (r : S)) =
      ∑ k ∈ Finset.range (n + 1), (PaperLib.Nat.rStirlingFirst r (n + r) (k + r) : S) * x ^ k := by
  have hev := ascPochhammer_eval_comp (R := ℕ) (S := S) n (X + C r) x
  rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    eval₂_add, eval₂_X, eval₂_C] at hev
  simp only [eq_natCast] at hev
  rw [← hev, ascPochhammer_comp_X_add_eq_sum_rStirlingFirst, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [C_mul_X_pow_eq_monomial, eval_monomial]

end Polynomial

namespace Nat

/-- Row-sum identity for shifted unsigned $r$-Stirling numbers of the first kind:
$\sum_{k=0}^{n} \genfrac{[}{]}{0pt}{}{n + r}{k + r}_r = (r + 1)^{\overline{n}}$. -/
theorem sum_rStirlingFirst_add_eq_ascFactorial (n r : ℕ) :
    ∑ k ∈ Finset.range (n + 1), PaperLib.Nat.rStirlingFirst r (n + r) (k + r) =
      (r + 1).ascFactorial n := by
  have heval : (ascPochhammer ℕ n).eval (1 + r) = (r + 1).ascFactorial n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.ascFactorial_succ, Nat.cast_id]
      ring
  have h := Polynomial.ascPochhammer_eval_add_eq_sum_rStirlingFirst n r (1 : ℕ)
  simpa [heval] using h.symm

end Nat

namespace Polynomial

private lemma descPochhammer_int_comp_X_sub_eq_prod (n r : ℕ) :
    (descPochhammer ℤ n).comp (X - C (r : ℤ)) =
      ∏ j ∈ Finset.range n, (X - C ((r + j : ℕ) : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, mul_comp, sub_comp, X_comp, natCast_comp, ih,
      Finset.prod_range_succ, ← C_eq_natCast, Nat.cast_add, map_add]
    ring

private lemma descPochhammer_int_comp_X_sub_eq_sum (n r : ℕ) :
    (descPochhammer ℤ n).comp (X - C (r : ℤ)) =
      ∑ k ∈ Finset.range (n + 1),
        PaperLib.Nat.signedRStirlingFirst r (n + r) (k + r) • (X : ℤ[X]) ^ k := by
  have hs := PaperLib.Nat.sum_signedRStirlingFirst_mul_X_pow (R := ℤ) (Nat.le_add_left r n)
  rw [Nat.add_sub_cancel, ← descPochhammer_int_comp_X_sub_eq_prod,
    show n + r + 1 = r + (n + 1) by omega, Finset.sum_range_add] at hs
  simp only [Int.cast_id] at hs
  have hlow :
      ∑ k ∈ Finset.range r,
        C (PaperLib.Nat.signedRStirlingFirst r (n + r) k) * (X : ℤ[X]) ^ k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [PaperLib.Nat.signedRStirlingFirst_eq_zero_of_lt_right (Finset.mem_range.1 hk),
        map_zero, zero_mul]
  rw [hlow, zero_add] at hs
  have hshift :
      ∑ k ∈ Finset.range (n + 1),
          C (PaperLib.Nat.signedRStirlingFirst r (n + r) (r + k)) * (X : ℤ[X]) ^ (r + k) =
        (X : ℤ[X]) ^ r *
          ∑ k ∈ Finset.range (n + 1),
            PaperLib.Nat.signedRStirlingFirst r (n + r) (k + r) • (X : ℤ[X]) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add, mul_left_comm, zsmul_eq_mul, eq_intCast, add_comm r k]
  rw [hshift] at hs
  exact mul_left_cancel₀ (pow_ne_zero r X_ne_zero) hs.symm

/-- Monomial expansion of the shifted falling Pochhammer polynomial in $R[X]$ over any ring $R$:
$(X - r)^{\underline{n}} = \sum_{k=0}^{n} s_r(n + r, k + r) X^k$. -/
theorem descPochhammer_comp_X_sub_eq_sum_signedRStirlingFirst (R : Type*) [Ring R] (n r : ℕ) :
    (descPochhammer R n).comp (X - C (r : R)) =
      ∑ k ∈ Finset.range (n + 1),
        PaperLib.Nat.signedRStirlingFirst r (n + r) (k + r) • (X : R[X]) ^ k := by
  have h := congrArg (Polynomial.mapRingHom (Int.castRingHom R))
    (descPochhammer_int_comp_X_sub_eq_sum n r)
  simpa [Polynomial.coe_mapRingHom, map_comp, descPochhammer_map, map_sum, map_zsmul] using h

end Polynomial

/-! ### Shifted interval orthogonality and unbounded linear inversion -/

namespace Nat

/-- First shifted interval $r$-Stirling orthogonality identity:
$\sum_{k=m}^{n} \genfrac{[}{]}{0pt}{}{n + r}{k + r}_r \genfrac{\{}{\}}{0pt}{}{k + r}{m + r}_r
(-1)^k = (-1)^n \delta_{m, n}$. -/
theorem sum_Icc_rStirlingFirst_add_mul_rStirlingSecond_neg_one_pow (n m r : ℕ) :
    ∑ k ∈ Finset.Icc m n,
        (PaperLib.Nat.rStirlingFirst r (n + r) (k + r) : ℤ) *
          (Nat.rStirlingSecond r (k + r) (m + r) : ℤ) * (-1 : ℤ) ^ k =
      if m = n then (-1 : ℤ) ^ n else 0 := by
  by_cases hmn : m ≤ n
  · have horth :=
      PaperLib.Nat.sum_Icc_signedRStirlingFirst_mul_rStirlingSecond (r := r) (n := n + r)
        (m := m + r) (Nat.le_add_left r n)
    have hmul := congrArg (fun z : ℤ ↦ (-1 : ℤ) ^ n * z) horth
    have hsplit : Finset.Icc r (n + r) = Finset.Ico r (m + r) ∪ Finset.Icc (m + r) (n + r) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico r (m + r)) (Finset.Icc (m + r) (n + r)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hj1 hj2
      omega
    have hzero : ∑ j ∈ Finset.Ico r (m + r),
        PaperLib.Nat.signedRStirlingFirst r (n + r) j * (Nat.rStirlingSecond r j (m + r) : ℤ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.rStirlingSecond_eq_zero_of_lt (Finset.mem_Ico.1 hj).2, Nat.cast_zero, mul_zero]
    rw [hsplit, Finset.sum_union hdisj, hzero, zero_add, Finset.mul_sum] at hmul
    have hbij :
        ∑ k ∈ Finset.Icc m n, (PaperLib.Nat.rStirlingFirst r (n + r) (k + r) : ℤ) *
            (Nat.rStirlingSecond r (k + r) (m + r) : ℤ) * (-1 : ℤ) ^ k =
          ∑ j ∈ Finset.Icc (m + r) (n + r),
            (-1 : ℤ) ^ n * (PaperLib.Nat.signedRStirlingFirst r (n + r) j *
              (Nat.rStirlingSecond r j (m + r) : ℤ)) := by
      refine Finset.sum_nbij' (· + r) (· - r)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun k _ ↦ Nat.add_sub_cancel k r)
        (fun j hj ↦ Nat.sub_add_cancel (by simp only [Finset.mem_Icc] at hj; omega))
        fun k hk ↦ ?_
      have hkn : k ≤ n := (Finset.mem_Icc.1 hk).2
      rw [PaperLib.Nat.signedRStirlingFirst_def, Nat.add_sub_add_right]
      have hpow : (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ k := by
        rw [← pow_add, show n + (n - k) = 2 * (n - k) + k by omega, pow_add, pow_mul]
        norm_num
      calc
        (PaperLib.Nat.rStirlingFirst r (n + r) (k + r) : ℤ) *
            (Nat.rStirlingSecond r (k + r) (m + r) : ℤ) * (-1 : ℤ) ^ k
            = (PaperLib.Nat.rStirlingFirst r (n + r) (k + r) : ℤ) *
                (Nat.rStirlingSecond r (k + r) (m + r) : ℤ) *
                ((-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - k)) := by rw [hpow]
        _ = (-1 : ℤ) ^ n *
              ((-1 : ℤ) ^ (n - k) * (PaperLib.Nat.rStirlingFirst r (n + r) (k + r) : ℤ) *
                (Nat.rStirlingSecond r (k + r) (m + r) : ℤ)) := by ring
    rw [hbij, hmul]
    by_cases h : m = n
    · subst h; simp
    · simp [h]
  · have hnm : n < m := Nat.lt_of_not_ge hmn
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, ite_eq_right hnm.ne']

/-- Second shifted interval $r$-Stirling orthogonality identity:
$\sum_{k=m}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r \genfrac{[}{]}{0pt}{}{k + r}{m + r}_r
(-1)^k = (-1)^n \delta_{m, n}$. -/
theorem sum_Icc_rStirlingSecond_add_mul_rStirlingFirst_neg_one_pow (n m r : ℕ) :
    ∑ k ∈ Finset.Icc m n,
        (Nat.rStirlingSecond r (n + r) (k + r) : ℤ) *
          (PaperLib.Nat.rStirlingFirst r (k + r) (m + r) : ℤ) * (-1 : ℤ) ^ k =
      if m = n then (-1 : ℤ) ^ n else 0 := by
  by_cases hmn : m ≤ n
  · have horth :=
      PaperLib.Nat.sum_Icc_rStirlingSecond_mul_signedRStirlingFirst (r := r) (m := n + r)
        (n := m + r) (Nat.le_add_left r n)
    have hmul := congrArg (fun z : ℤ ↦ (-1 : ℤ) ^ m * z) horth
    have hsplit : Finset.Icc r (n + r) = Finset.Ico r (m + r) ∪ Finset.Icc (m + r) (n + r) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico r (m + r)) (Finset.Icc (m + r) (n + r)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hj1 hj2
      omega
    have hzero : ∑ j ∈ Finset.Ico r (m + r),
        (Nat.rStirlingSecond r (n + r) j : ℤ) * PaperLib.Nat.signedRStirlingFirst r j (m + r) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [PaperLib.Nat.signedRStirlingFirst_eq_zero_of_lt (Finset.mem_Ico.1 hj).2, mul_zero]
    rw [hsplit, Finset.sum_union hdisj, hzero, zero_add, Finset.mul_sum] at hmul
    have hbij :
        ∑ k ∈ Finset.Icc m n, (Nat.rStirlingSecond r (n + r) (k + r) : ℤ) *
            (PaperLib.Nat.rStirlingFirst r (k + r) (m + r) : ℤ) * (-1 : ℤ) ^ k =
          ∑ j ∈ Finset.Icc (m + r) (n + r),
            (-1 : ℤ) ^ m * ((Nat.rStirlingSecond r (n + r) j : ℤ) *
              PaperLib.Nat.signedRStirlingFirst r j (m + r)) := by
      refine Finset.sum_nbij' (· + r) (· - r)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun k _ ↦ Nat.add_sub_cancel k r)
        (fun j hj ↦ Nat.sub_add_cancel (by simp only [Finset.mem_Icc] at hj; omega))
        fun k hk ↦ ?_
      have hmk : m ≤ k := (Finset.mem_Icc.1 hk).1
      rw [PaperLib.Nat.signedRStirlingFirst_def, Nat.add_sub_add_right]
      have hpow : (-1 : ℤ) ^ m * (-1 : ℤ) ^ (k - m) = (-1 : ℤ) ^ k := by
        rw [← pow_add, Nat.add_sub_cancel' hmk]
      calc
        (Nat.rStirlingSecond r (n + r) (k + r) : ℤ) *
            (PaperLib.Nat.rStirlingFirst r (k + r) (m + r) : ℤ) * (-1 : ℤ) ^ k
            = (Nat.rStirlingSecond r (n + r) (k + r) : ℤ) *
                (PaperLib.Nat.rStirlingFirst r (k + r) (m + r) : ℤ) *
                ((-1 : ℤ) ^ m * (-1 : ℤ) ^ (k - m)) := by rw [hpow]
        _ = (-1 : ℤ) ^ m * ((Nat.rStirlingSecond r (n + r) (k + r) : ℤ) *
              ((-1 : ℤ) ^ (k - m) * (PaperLib.Nat.rStirlingFirst r (k + r) (m + r) : ℤ))) := by ring
    rw [hbij, hmul]
    by_cases h : m = n
    · subst h; simp
    · simp [h, Ne.symm h]
  · have hnm : n < m := Nat.lt_of_not_ge hmn
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, ite_eq_right hnm.ne']

private lemma sum_range_add_eq_sum_Icc {M : Type*} [AddCommMonoid M] (r n : ℕ)
    (w : ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), w (k + r) = ∑ j ∈ Finset.Icc r (n + r), w j := by
  refine Finset.sum_nbij' (· + r) (· - r)
    (fun k hk ↦ Finset.mem_Icc.2 ⟨Nat.le_add_left r k,
      Nat.add_le_add_right (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) r⟩)
    (fun j hj ↦ Finset.mem_range.2 (by simp only [Finset.mem_Icc] at hj; omega))
    (fun k _ ↦ Nat.add_sub_cancel k r)
    (fun j hj ↦ Nat.sub_add_cancel (Finset.mem_Icc.1 hj).1)
    (fun _ _ ↦ rfl)

/-- Unbounded shifted $r$-Stirling linear inversion over any additive commutative group $M$:
$g(n) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r \cdot f(k)$ for all $n$ if and only
if $f(n) = \sum_{k=0}^{n} s_r(n + r, k + r) \cdot g(k)$ for all $n$. -/
theorem rStirling_add_inversion_iff {M : Type*} [AddCommGroup M] (r : ℕ) (f g : ℕ → M) :
    (∀ n, g n = ∑ k ∈ Finset.range (n + 1), Nat.rStirlingSecond r (n + r) (k + r) • f k) ↔
      (∀ n, f n =
        ∑ k ∈ Finset.range (n + 1), PaperLib.Nat.signedRStirlingFirst r (n + r) (k + r) • g k) := by
  constructor
  · intro hg n₀
    have hinv := (PaperLib.Nat.rStirling_inversion_iff r (n₀ + r)
      (fun k ↦ f (k - r)) (fun n ↦ g (n - r))).1
      fun m hm ↦ by
        obtain ⟨hrm, _⟩ := Finset.mem_Icc.1 hm
        have hm' : m - r + r = m := Nat.sub_add_cancel hrm
        have hsub := sum_range_add_eq_sum_Icc r (m - r)
          (fun j ↦ Nat.rStirlingSecond r m j • f (j - r))
        rw [hm'] at hsub
        simp only [Nat.add_sub_cancel] at hsub
        rw [hg (m - r), hm', hsub]
    have hmem : n₀ + r ∈ Finset.Icc r (n₀ + r) := Finset.mem_Icc.2 ⟨Nat.le_add_left r n₀, le_rfl⟩
    have hres := hinv (n₀ + r) hmem
    rw [Nat.add_sub_cancel n₀ r, ← sum_range_add_eq_sum_Icc r n₀
      (fun j ↦ PaperLib.Nat.signedRStirlingFirst r (n₀ + r) j • g (j - r))] at hres
    simpa [Nat.add_sub_cancel] using hres
  · intro hf n₀
    have hinv := (PaperLib.Nat.rStirling_inversion_iff r (n₀ + r)
      (fun k ↦ f (k - r)) (fun n ↦ g (n - r))).2
      fun m hm ↦ by
        obtain ⟨hrm, _⟩ := Finset.mem_Icc.1 hm
        have hm' : m - r + r = m := Nat.sub_add_cancel hrm
        have hsub := sum_range_add_eq_sum_Icc r (m - r)
          (fun j ↦ PaperLib.Nat.signedRStirlingFirst r m j • g (j - r))
        rw [hm'] at hsub
        simp only [Nat.add_sub_cancel] at hsub
        rw [hf (m - r), hm', hsub]
    have hmem : n₀ + r ∈ Finset.Icc r (n₀ + r) := Finset.mem_Icc.2 ⟨Nat.le_add_left r n₀, le_rfl⟩
    have hres := hinv (n₀ + r) hmem
    rw [Nat.add_sub_cancel n₀ r, ← sum_range_add_eq_sum_Icc r n₀
      (fun j ↦ Nat.rStirlingSecond r (n₀ + r) j • f (j - r))] at hres
    simpa [Nat.add_sub_cancel] using hres

end Nat

/-! ### Formal exponential generating series for $r$-Stirling numbers of the first kind -/

namespace PowerSeries

section RStirlingFirstSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $(r, k)$-th formal exponential generating series
$\sum_{n=0}^{\infty} \genfrac{[}{]}{0pt}{}{n + r}{k + r}_r \frac{X^n}{n!} \in
R\llbracket X \rrbracket$ of Broder's unsigned $r$-Stirling numbers of the first kind over a
commutative $\mathbb{Q}$-algebra $R$. -/
def rStirlingFirstPow (r k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R ((PaperLib.Nat.rStirlingFirst r (n + r) (k + r) : ℚ) / (n.factorial : ℚ))

variable {R}

/-- Definitional unfolding of `PowerSeries.rStirlingFirstPow`. -/
theorem rStirlingFirstPow_def (r k : ℕ) :
    rStirlingFirstPow R r k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R
          ((PaperLib.Nat.rStirlingFirst r (n + r) (k + r) : ℚ) / (n.factorial : ℚ)) := by
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.rStirlingFirstPow R r k`. -/
@[simp, grind =]
theorem coeff_rStirlingFirstPow (r k n : ℕ) :
    coeff n (rStirlingFirstPow R r k) =
      algebraMap ℚ R ((PaperLib.Nat.rStirlingFirst r (n + r) (k + r) : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.rStirlingFirstPow R r k`. -/
@[simp]
theorem constantCoeff_rStirlingFirstPow (r k : ℕ) :
    constantCoeff (rStirlingFirstPow R r k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rStirlingFirstPow, zero_add,
    PaperLib.Nat.rStirlingFirst_self_left]
  cases k <;> simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.rStirlingFirstPow`. -/
@[simp]
theorem map_rStirlingFirstPow {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (r k : ℕ) :
    map f (rStirlingFirstPow R r k) = rStirlingFirstPow S r k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Specialization of `PowerSeries.rStirlingFirstPow` at $r = 0$ via rescaling
`PowerSeries.stirlingFirstPow`. -/
theorem rStirlingFirstPow_zero_left (k : ℕ) :
    rStirlingFirstPow R 0 k = (-1 : R) ^ k • rescale (-1 : R) (stirlingFirstPow R k) := by
  ext n
  simp only [coeff_rStirlingFirstPow, add_zero, PaperLib.Nat.rStirlingFirst_zero_left, coeff_smul,
    coeff_rescale, coeff_stirlingFirstPow, Nat.signedStirlingFirst_def, smul_eq_mul]
  by_cases hnk : n < k
  · simp [Nat.stirlingFirst_eq_zero_of_lt hnk]
  · have hkn : k ≤ n := not_lt.mp hnk
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      mul_div_assoc, map_mul, map_pow, map_neg, map_one]
    have hpow : (-1 : R) ^ k * (-1 : R) ^ n * (-1 : R) ^ (n - k) = 1 := by
      rw [← pow_add, ← pow_add, show k + n + (n - k) = 2 * n by omega, pow_mul]
      norm_num
    calc
      algebraMap ℚ R ((Nat.stirlingFirst n k : ℚ) / (n.factorial : ℚ))
          = ((-1 : R) ^ k * (-1 : R) ^ n * (-1 : R) ^ (n - k)) *
              algebraMap ℚ R ((Nat.stirlingFirst n k : ℚ) / (n.factorial : ℚ)) := by
        rw [hpow, one_mul]
      _ = _ := by ring

private lemma rStirlingFirst_succ_add_self (r n : ℕ) :
    PaperLib.Nat.rStirlingFirst r (n + 1 + r) r =
      (n + r) * PaperLib.Nat.rStirlingFirst r (n + r) r := by
  cases r with
  | zero => cases n <;> simp
  | succ r' =>
    rw [show n + 1 + (r' + 1) = (n + (r' + 1)) + 1 by omega,
      PaperLib.Nat.rStirlingFirst_succ_succ_of_le (Nat.le_add_left (r' + 1) n),
      PaperLib.Nat.rStirlingFirst_eq_zero_of_lt_right (Nat.lt_succ_self r'), add_zero]

private lemma rStirlingFirst_succ_add_succ (r n k : ℕ) :
    PaperLib.Nat.rStirlingFirst r (n + 1 + r) (k + 1 + r) =
      (n + r) * PaperLib.Nat.rStirlingFirst r (n + r) (k + 1 + r) +
        PaperLib.Nat.rStirlingFirst r (n + r) (k + r) := by
  rw [show n + 1 + r = (n + r) + 1 by omega, show k + 1 + r = (k + r) + 1 by omega]
  exact PaperLib.Nat.rStirlingFirst_succ_succ_of_le (Nat.le_add_left r n)

private lemma one_sub_X_mul_derivative_rStirlingFirstPow_zero (r : ℕ) :
    (1 - X) * d⁄dX (rStirlingFirstPow R r 0) = (r : R) • rStirlingFirstPow R r 0 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_derivative, coeff_rStirlingFirstPow, zero_add,
    rStirlingFirst_succ_add_self]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, sub_zero, coeff_smul, coeff_rStirlingFirstPow, smul_eq_mul]
    simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_rStirlingFirstPow, coeff_smul,
      coeff_rStirlingFirstPow, zero_add, smul_eq_mul]
    have hq (m : ℕ) : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
    have hr : (r : R) = algebraMap ℚ R (r : ℚ) := by simp
    rw [hq (n + 1), hq n, hr, ← map_mul, ← map_mul, ← map_mul, ← map_sub]
    congr 1
    rw [show n + 1 + 1 = (n + 1) + 1 by omega, Nat.factorial_succ (n + 1)]
    push_cast
    have hn : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring

private lemma one_sub_X_mul_derivative_rStirlingFirstPow_succ (r k : ℕ) :
    (1 - X) * d⁄dX (rStirlingFirstPow R r (k + 1)) =
      (r : R) • rStirlingFirstPow R r (k + 1) + rStirlingFirstPow R r k := by
  ext n
  rw [sub_mul, one_mul, map_sub, map_add, coeff_derivative, coeff_rStirlingFirstPow,
    rStirlingFirst_succ_add_succ]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, sub_zero, coeff_smul, coeff_rStirlingFirstPow, coeff_rStirlingFirstPow,
      smul_eq_mul]
    cases k <;> simp [PaperLib.Nat.rStirlingFirst_self_left]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_rStirlingFirstPow, coeff_smul,
      coeff_rStirlingFirstPow, coeff_rStirlingFirstPow, smul_eq_mul]
    have hq (m : ℕ) : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
    have hr : (r : R) = algebraMap ℚ R (r : ℚ) := by simp
    rw [hq (n + 1), hq n, hr, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_add]
    congr 1
    rw [show n + 1 + 1 = (n + 1) + 1 by omega, Nat.factorial_succ (n + 1)]
    push_cast
    have hn : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring

omit [Algebra ℚ R] in
private lemma one_sub_X_mul_derivative_pow_mul (r : ℕ) (g : R⟦X⟧) :
    (1 - X) * d⁄dX ((1 - X) ^ r * g) =
      (1 - X) ^ r * ((1 - X) * d⁄dX g - (r : R) • g) := by
  cases r with
  | zero => simp
  | succ r =>
    have hd : d⁄dX ((1 - X : R⟦X⟧) ^ (r + 1)) = -((r + 1 : ℕ) : R⟦X⟧) * (1 - X) ^ r := by
      rw [derivative_pow, Nat.add_sub_cancel, map_sub, derivative_one, derivative_X, zero_sub]
      ring
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd, mul_add]
    have hcast : ((r + 1 : ℕ) : R⟦X⟧) = C ((r : R) + 1) := by
      rw [← map_natCast (C (R := R)), Nat.cast_succ, map_add, map_one]
    rw [hcast, smul_eq_C_mul, Nat.cast_add, Nat.cast_one]
    calc
      (1 - X) * ((1 - X) ^ (r + 1) * d⁄dX g) +
          (1 - X) * (g * (-C ((r : R) + 1) * (1 - X) ^ r))
          = (1 - X) ^ (r + 1) * ((1 - X) * d⁄dX g) -
              ((1 - X) ^ r * (1 - X)) * (C ((r : R) + 1) * g) := by ring
      _ = (1 - X) ^ (r + 1) * ((1 - X) * d⁄dX g - C ((r : R) + 1) * g) := by
          rw [← pow_succ, mul_sub]

omit [Algebra ℚ R] in
private lemma eq_zero_of_one_sub_X_mul_eq_zero {f : R⟦X⟧} (h : (1 - X) * f = 0) : f = 0 := by
  have hinv : (invOneSubPow R 1 : R⟦X⟧) * (1 - X) = 1 := by
    rw [← pow_one (1 - X : R⟦X⟧), ← invOneSubPow_inv_eq_one_sub_pow]
    exact (invOneSubPow R 1).val_inv
  have h1 := congrArg (fun g ↦ (invOneSubPow R 1 : R⟦X⟧) * g) h
  rw [← mul_assoc, hinv, one_mul, mul_zero] at h1
  exact h1

/-- Factorization $(1 - X)^r S_{1, r}(k) = S_{1, 0}(k)$ for `PowerSeries.rStirlingFirstPow`. -/
theorem one_sub_X_pow_mul_rStirlingFirstPow (r k : ℕ) :
    (1 - X) ^ r * rStirlingFirstPow R r k = rStirlingFirstPow R 0 k := by
  have : HasUniqueDiv R := .of_module_rat R
  induction k with
  | zero =>
    refine derivative.ext ?_ ?_
    · rw [derivative_rStirlingFirstPow_zero_left]
      refine eq_zero_of_one_sub_X_mul_eq_zero ?_
      rw [one_sub_X_mul_derivative_pow_mul, one_sub_X_mul_derivative_rStirlingFirstPow_zero,
        sub_self, mul_zero]
    · simp
  | succ k ih =>
    refine derivative.ext ?_ ?_
    · rw [← sub_eq_zero]
      refine eq_zero_of_one_sub_X_mul_eq_zero ?_
      rw [mul_sub, one_sub_X_mul_derivative_pow_mul,
        one_sub_X_mul_derivative_rStirlingFirstPow_succ, add_sub_cancel_left, ih,
        one_sub_X_mul_derivative_rStirlingFirstPow_succ, Nat.cast_zero, zero_smul, zero_add,
        sub_self]
    · simp
where
  derivative_rStirlingFirstPow_zero_left : d⁄dX (rStirlingFirstPow R 0 0) = 0 := by
    rw [rStirlingFirstPow_zero_left, stirlingFirstPow_zero, map_one, pow_zero, one_smul,
      derivative_one]

/-- Closed form
$S_{1, r}(k) = \frac{1}{k!} (1 - X)^{-r} \bigl(-\log(1 - X)\bigr)^k$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem rStirlingFirstPow_eq (r k : ℕ) :
    rStirlingFirstPow R r k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        ((invOneSubPow R r : R⟦X⟧) * (-rescale (-1 : R) (log R)) ^ k) := by
  have hinv : (invOneSubPow R r : R⟦X⟧) * (1 - X) ^ r = 1 := by
    rw [← invOneSubPow_inv_eq_one_sub_pow]
    exact (invOneSubPow R r).val_inv
  have h1 : rStirlingFirstPow R r k = (invOneSubPow R r : R⟦X⟧) * rStirlingFirstPow R 0 k := by
    calc
      rStirlingFirstPow R r k
          = ((invOneSubPow R r : R⟦X⟧) * (1 - X) ^ r) * rStirlingFirstPow R r k := by
        rw [hinv, one_mul]
      _ = (invOneSubPow R r : R⟦X⟧) * ((1 - X) ^ r * rStirlingFirstPow R r k) := by rw [mul_assoc]
      _ = (invOneSubPow R r : R⟦X⟧) * rStirlingFirstPow R 0 k := by
        rw [one_sub_X_pow_mul_rStirlingFirstPow]
  have hresC : ∀ c : R, rescale (-1 : R) (C c) = C c := fun c ↦ by
    ext m; cases m <;> simp
  have hpow : (-1 : R⟦X⟧) ^ k * (-1 : R⟦X⟧) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [h1, rStirlingFirstPow_zero_left, stirlingFirstPow_eq_inv_factorial_smul_log_pow,
    smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, map_mul, hresC, map_pow, neg_pow]
  simp only [map_pow, map_neg, map_one]
  calc
    (invOneSubPow R r : R⟦X⟧) * ((-1 : R⟦X⟧) ^ k *
        (C (algebraMap ℚ R (1 / (k.factorial : ℚ))) * (rescale (-1 : R) (log R)) ^ k))
        = ((-1 : R⟦X⟧) ^ k * (-1 : R⟦X⟧) ^ k * (-1 : R⟦X⟧) ^ k) *
              C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
              ((invOneSubPow R r : R⟦X⟧) * (rescale (-1 : R) (log R)) ^ k) := by
          rw [hpow, one_mul]; ring
    _ = ((-1 : R⟦X⟧) ^ k * (-1 : R⟦X⟧) ^ k) *
            (C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
              ((invOneSubPow R r : R⟦X⟧) *
                ((-1 : R⟦X⟧) ^ k * (rescale (-1 : R) (log R)) ^ k))) := by ring
    _ = C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
          ((invOneSubPow R r : R⟦X⟧) * ((-1 : R⟦X⟧) ^ k * (rescale (-1 : R) (log R)) ^ k)) := by
      rw [hpow, one_mul]

end RStirlingFirstSeries

end PowerSeries

/-! ### The $r$-Stirling transform and exponential generating series from index $0$ -/

namespace Nat

/-- The shifted $r$-Stirling transform of a sequence `a : ℕ → M` over an additive commutative
monoid: $b_n = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r \cdot a_k$. -/
def rStirlingTransform {M : Type*} [AddCommMonoid M] (r : ℕ) (a : ℕ → M) (n : ℕ) : M :=
  ∑ k ∈ Finset.range (n + 1), Nat.rStirlingSecond r (n + r) (k + r) • a k

/-- Definitional unfolding of `Nat.rStirlingTransform`. -/
theorem rStirlingTransform_def {M : Type*} [AddCommMonoid M] (r : ℕ) (a : ℕ → M) (n : ℕ) :
    rStirlingTransform r a n =
      ∑ k ∈ Finset.range (n + 1), Nat.rStirlingSecond r (n + r) (k + r) • a k := by
  rfl

/-- At $n = 0$, the $r$-Stirling transform evaluates to `a 0`. -/
@[simp, grind =]
theorem rStirlingTransform_zero {M : Type*} [AddCommMonoid M] (r : ℕ) (a : ℕ → M) :
    rStirlingTransform r a 0 = a 0 := by
  simp [rStirlingTransform_def]

end Nat

namespace PowerSeries

section Transform

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series starting at degree $0$,
$\sum_{n=0}^{\infty} \frac{a_n}{n!} X^n \in R\llbracket X \rrbracket$, of a sequence `a : ℕ → R`
over a commutative $\mathbb{Q}$-algebra $R$. -/
def expGenSeriesFromZero (a : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * a n

/-- Definitional unfolding of `PowerSeries.expGenSeriesFromZero`. -/
theorem expGenSeriesFromZero_def (a : ℕ → R) :
    expGenSeriesFromZero a =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * a n := by
  rfl

/-- Coefficient extraction $[X^n]\,\mathrm{expGenSeriesFromZero}(a) = \frac{a_n}{n!}$. -/
@[simp, grind =]
theorem coeff_expGenSeriesFromZero (a : ℕ → R) (n : ℕ) :
    coeff n (expGenSeriesFromZero a) = algebraMap ℚ R (1 / (n.factorial : ℚ)) * a n :=
  coeff_mk _ _

/-- Constant term $[X^0]\,\mathrm{expGenSeriesFromZero}(a) = a_0$. -/
@[simp]
theorem constantCoeff_expGenSeriesFromZero (a : ℕ → R) :
    constantCoeff (expGenSeriesFromZero a) = a 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expGenSeriesFromZero]
  simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.expGenSeriesFromZero`. -/
@[simp]
theorem map_expGenSeriesFromZero {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (a : ℕ → R) :
    PowerSeries.map f (expGenSeriesFromZero a) = expGenSeriesFromZero (fun m ↦ f (a m)) := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Decomposition $\mathrm{expGenSeriesFromZero}(a) = a_0 + \mathrm{expGenSeries}(a)$. -/
theorem expGenSeriesFromZero_eq_C_add_expGenSeries (a : ℕ → R) :
    expGenSeriesFromZero a = PowerSeries.C (a 0) + PowerSeries.expGenSeries a := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [one_div]

private lemma coeff_subst_exp_sub_one (f : R⟦X⟧) (n : ℕ) :
    coeff n (f.subst (exp R - 1)) =
      ∑ k ∈ Finset.range (n + 1), coeff k f * coeff n ((exp R - 1) ^ k) := by
  rw [coeff_subst' HasSubst.exp_sub_one]
  have hdvd : X ∣ (exp R - 1) := X_dvd_iff.2 (by simp)
  have hsupp : (Function.support fun k : ℕ ↦ coeff k f • coeff n ((exp R - 1) ^ k)) ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnk
    have hkn : n < k := not_lt.mp hnk
    have hk_dvd : X ^ k ∣ (exp R - 1) ^ k := pow_dvd_pow_of_dvd hdvd k
    have hcoeff0 : coeff n ((exp R - 1) ^ k) = 0 := X_pow_dvd_iff.1 hk_dvd n hkn
    exact hk (by simp [hcoeff0])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma rStirlingSecondPow_eq_rescale_exp_mul_pow (r k : ℕ) :
    rStirlingSecondPow R r k =
      rescale (r : R) (exp R) * (algebraMap ℚ R (1 / (k.factorial : ℚ)) • (exp R - 1) ^ k) := by
  rw [rStirlingSecondPow_eq_stirlingSecondPow_mul_rescale_exp,
    stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow, mul_comm, Algebra.mul_smul_comm]

/-- Unconditional exponential-generating-series theorem for the $r$-Stirling transform: for any
sequence `a : ℕ → R` with exponential generating series
$A(X) = \sum_{n=0}^{\infty} \frac{a_n}{n!} X^n$, the $r$-Stirling transform
$b_n = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r a_k$ satisfies
$\sum_{n=0}^{\infty} \frac{b_n}{n!} X^n = e^{r X} A(e^X - 1)$. -/
theorem expGenSeriesFromZero_rStirlingTransform (r : ℕ) (a : ℕ → R) :
    expGenSeriesFromZero (fun n ↦ Nat.rStirlingTransform r a n) =
      rescale (r : R) (exp R) * (expGenSeriesFromZero a).subst (exp R - 1) := by
  ext n
  rw [coeff_expGenSeriesFromZero, Nat.rStirlingTransform_def]
  simp only [nsmul_eq_mul, Finset.mul_sum]
  calc
    ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ((Nat.rStirlingSecond r (n + r) (k + r) : R) * a k)
        = ∑ k ∈ Finset.range (n + 1), coeff n (rStirlingSecondPow R r k) * a k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_rStirlingSecondPow, one_div, div_eq_inv_mul, map_mul, map_natCast]
      ring
    _ = ∑ k ∈ Finset.range (n + 1),
          coeff n (rescale (r : R) (exp R) *
            (C (algebraMap ℚ R (1 / (k.factorial : ℚ))) * (exp R - 1) ^ k)) * a k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [rStirlingSecondPow_eq_rescale_exp_mul_pow, smul_eq_C_mul]
    _ = ∑ k ∈ Finset.range (n + 1),
          coeff n (rescale (r : R) (exp R) *
            ((algebraMap ℚ R (1 / (k.factorial : ℚ)) * a k) • (exp R - 1) ^ k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_C_mul, PowerSeries.C.map_mul]
      have hcomm :
          rescale (r : R) (exp R) *
              (C (algebraMap ℚ R (1 / (k.factorial : ℚ))) * C (a k) * (exp R - 1) ^ k) =
            C (a k) * (rescale (r : R) (exp R) *
              (C (algebraMap ℚ R (1 / (k.factorial : ℚ))) * (exp R - 1) ^ k)) := by
        ring
      rw [hcomm, coeff_C_mul, mul_comm (a k)]
    _ = coeff n (rescale (r : R) (exp R) *
          ∑ k ∈ Finset.range (n + 1),
            (coeff k (expGenSeriesFromZero a)) • (exp R - 1) ^ k) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_expGenSeriesFromZero]
    _ = coeff n (rescale (r : R) (exp R) * (expGenSeriesFromZero a).subst (exp R - 1)) := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hab2 : ab.2 ≤ n := (Finset.mem_antidiagonal.1 hab).symm ▸ Nat.le_add_left ab.2 ab.1
      congr 1
      rw [coeff_subst_exp_sub_one, map_sum]
      simp_rw [coeff_smul, smul_eq_mul]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkn ↦ ?_
      have hgt : ab.2 < k := by simp only [Finset.mem_range, not_lt] at hkn; omega
      have hdvd : X ^ k ∣ (exp R - 1) ^ k := pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simp)) k
      simp [X_pow_dvd_iff.1 hdvd ab.2 hgt]

/-- Specialization of `PowerSeries.expGenSeriesFromZero_rStirlingTransform` to `expGenSeries`
when the initial term vanishes (`ha0 : a 0 = 0`). -/
theorem expGenSeries_rStirlingTransform (r : ℕ) (a : ℕ → R) (ha0 : a 0 = 0) :
    expGenSeries (fun n ↦ Nat.rStirlingTransform r a n) =
      rescale (r : R) (exp R) * (expGenSeries a).subst (exp R - 1) := by
  have ha : expGenSeriesFromZero a = expGenSeries a := by
    rw [expGenSeriesFromZero_eq_C_add_expGenSeries, ha0, map_zero, zero_add]
  have hb : expGenSeriesFromZero (fun n ↦ Nat.rStirlingTransform r a n) =
      expGenSeries (fun n ↦ Nat.rStirlingTransform r a n) := by
    rw [expGenSeriesFromZero_eq_C_add_expGenSeries, Nat.rStirlingTransform_zero, ha0, map_zero,
      zero_add]
  rw [← hb, ← ha]
  exact expGenSeriesFromZero_rStirlingTransform r a

/-- Non-vacuity and separation witness on `ℚ⟦X⟧`: verifies nontriviality, distinctness of
`rStirlingFirstPow ℚ 1 1` and `rStirlingSecondPow ℚ 1 1` at degree $3$, agreement at degree $2$,
a concrete $1$-Stirling transform value, and nontrivial degree-$0$ and degree-$2$ evaluations of
`expGenSeriesFromZero`. -/
theorem exists_rStirlingFirstSeries_witness :
    Nontrivial ℚ⟦X⟧ ∧
      rStirlingFirstPow ℚ 1 1 ≠ rStirlingSecondPow ℚ 1 1 ∧
      coeff 2 (rStirlingFirstPow ℚ 1 1) = 3 / 2 ∧
      coeff 2 (rStirlingSecondPow ℚ 1 1) = 3 / 2 ∧
      coeff 3 (rStirlingFirstPow ℚ 1 1) = 11 / 6 ∧
      coeff 3 (rStirlingSecondPow ℚ 1 1) = 7 / 6 ∧
      Nat.rStirlingTransform 1 (fun k ↦ (k + 1 : ℤ)) 2 = 10 ∧
      coeff 0 (expGenSeriesFromZero (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ))) = 1 ∧
      expGenSeriesFromZero (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ)) ≠
        expGenSeries (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ)) ∧
      coeff 2 (expGenSeriesFromZero (fun n ↦
        Nat.rStirlingTransform 1 (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ)) n)) = 5 := by
  have hf2 : coeff 2 (rStirlingFirstPow ℚ 1 1) = 3 / 2 := by
    have hv : PaperLib.Nat.rStirlingFirst 1 3 2 = 3 := by decide
    simp [hv]
  have hs2 : coeff 2 (rStirlingSecondPow ℚ 1 1) = 3 / 2 := by
    have hv : Nat.rStirlingSecond 1 3 2 = 3 := by decide
    simp [hv]
  have hf3 : coeff 3 (rStirlingFirstPow ℚ 1 1) = 11 / 6 := by
    have hv : PaperLib.Nat.rStirlingFirst 1 4 2 = 11 := by decide
    simp [hv]; norm_num
  have hs3 : coeff 3 (rStirlingSecondPow ℚ 1 1) = 7 / 6 := by
    have hv : Nat.rStirlingSecond 1 4 2 = 7 := by decide
    simp [hv]; norm_num
  have htr : Nat.rStirlingTransform 1 (fun k ↦ (k + 1 : ℤ)) 2 = 10 := by
    have hv0 : Nat.rStirlingSecond 1 3 1 = 1 := by decide
    have hv1 : Nat.rStirlingSecond 1 3 2 = 3 := by decide
    have hv2 : Nat.rStirlingSecond 1 3 3 = 1 := by decide
    simp [Nat.rStirlingTransform_def, Finset.sum_range_succ, hv0, hv1, hv2]
  have htrQ : Nat.rStirlingTransform 1 (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ)) 2 = 10 := by
    have hv0 : Nat.rStirlingSecond 1 3 1 = 1 := by decide
    have hv1 : Nat.rStirlingSecond 1 3 2 = 3 := by decide
    have hv2 : Nat.rStirlingSecond 1 3 3 = 1 := by decide
    simp [Nat.rStirlingTransform_def, Finset.sum_range_succ, hv0, hv1, hv2]
    norm_num
  refine ⟨inferInstance, fun h ↦ ?_, hf2, hs2, hf3, hs3, htr, ?_, fun h ↦ ?_, ?_⟩
  · have h3 := congrArg (coeff 3) h
    rw [hf3, hs3] at h3
    norm_num at h3
  · simp
  · have h0 := congrArg (coeff 0) h
    simp at h0
  · rw [coeff_expGenSeriesFromZero, htrQ]
    norm_num

end Transform

end PowerSeries
