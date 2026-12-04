module

public import PaperLib.NumberTheory.Equidistribution.Box.Basic
public import PaperLib.NumberTheory.Equidistribution.Polynomial

import Mathlib.Algebra.Order.Chebyshev

/-!
# Box Exponential Sum Bounds, Van der Corput Differencing, and Obstructions

This module establishes the linear exponential-sum bound over symmetric boxes, the multivariate box
van der Corput correlation inequality, and the finite-range fractional-part obstruction for box
equidistribution and box well-distribution modulo one.

## Main declarations

- `Real.norm_boxAvg_stdExp_linear_le`: product-box bound for linear exponential averages with an
  irrational slope.
- `Real.sq_norm_boxAvg_shift_le_vanDerCorput`: quantitative box van der Corput correlation
  inequality along any coordinate direction $i_0 : \mathrm{Fin}\, j$.
- `Real.not_isEquidistributedModOneBox_of_finite_range_fract`,
  `Real.not_isWellDistributedModOneBox_of_finite_range_fract`: obstructions for maps whose
  fractional parts lie in a finite subset of $\mathbb{R}$.
-/

@[expose] public section

namespace Real

private lemma boxAvg_piFinset_prod (j N : ℕ) (f : Fin j → ℤ → ℂ) :
    boxAvg j N (fun n ↦ ∏ i : Fin j, f i (n i)) =
      ∏ i : Fin j, (((2 * N + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
        ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f i r := by
  rw [boxAvg_def, Complex.real_smul, symmBox_def, Finset.sum_prod_piFinset]; push_cast
  rw [← inv_pow]
  conv_lhs => lhs; rw [← Fintype.card_fin j, ← Finset.card_univ, ← Finset.prod_const]
  rw [← Finset.prod_mul_distrib]

private lemma norm_avg_Icc_stdExp_le {θ : ℝ} (hθ : Irrational θ) (N : ℕ) :
    ‖(((2 * N + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
        ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), CircleMethod.stdExp (θ * (r : ℝ))‖ ≤
      (2 * ((2 * N + 1 : ℕ) : ℝ) * distInt θ)⁻¹ := by
  have hsum : (∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), CircleMethod.stdExp (θ * (r : ℝ))) =
      ∑ k ∈ Finset.Icc 1 (2 * N + 1),
        CircleMethod.stdExp ((1 : ℕ) * (((k + 0 : ℕ) : ℝ) * θ + (-(((N : ℝ) + 1) * θ)))) :=
    Finset.sum_bij (fun r _ ↦ (r + (N : ℤ) + 1).toNat)
      (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact ⟨(k : ℤ) - N - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        have hto : (((r + (N : ℤ) + 1).toNat : ℕ) : ℝ) = (r : ℝ) + (N : ℝ) + 1 := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ r + (N : ℤ) + 1)
        congr 1; simp only [Nat.cast_one, one_mul, Nat.add_zero, hto]; ring)
  rw [hsum, show (((2 * N + 1 : ℕ) : ℝ)⁻¹ : ℂ) = (((2 * N + 1 : ℕ) : ℂ)⁻¹) by push_cast; rfl]
  simpa only [Nat.cast_one, one_mul] using
    norm_stdExp_avg_nat_mul_add_le hθ (-(((N : ℝ) + 1) * θ)) (h := 1) le_rfl (2 * N + 1) 0

private lemma norm_avg_Icc_stdExp_le_one (θ : ℝ) (N : ℕ) :
    ‖(((2 * N + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
        ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), CircleMethod.stdExp (θ * (r : ℝ))‖ ≤ 1 := by
  have hpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    inv_mul_le_iff₀ hpos]
  have hcard : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) = ((2 * N + 1 : ℕ) : ℝ) := by
    rw [Int.card_Icc]; exact_mod_cast (by omega : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦
    (CircleMethod.norm_stdExp _).le).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, mul_one]

/-- Product-box exponential-sum bound for linear forms $c_0 + \sum_i c_i n_i$ when some
slope $c_{i_0}$ is irrational. -/
theorem norm_boxAvg_stdExp_linear_le {j : ℕ} (c : Fin j → ℝ) {i₀ : Fin j}
    (hi₀ : Irrational (c i₀)) (c₀ : ℝ) (N : ℕ) :
    ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (c₀ + ∑ i : Fin j, c i * (n i : ℝ)))‖ ≤
      (2 * ((2 * N + 1 : ℕ) : ℝ) * distInt (c i₀))⁻¹ := by
  have hprod (n : Fin j → ℤ) (s : Finset (Fin j)) :
      CircleMethod.stdExp (∑ i ∈ s, c i * (n i : ℝ)) =
        ∏ i ∈ s, CircleMethod.stdExp (c i * (n i : ℝ)) := by
    induction s using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, CircleMethod.stdExp_add, ih]
  rw [show (fun n : Fin j → ℤ ↦ CircleMethod.stdExp (c₀ + ∑ i : Fin j, c i * (n i : ℝ))) =
      fun n ↦ CircleMethod.stdExp c₀ * ∏ i : Fin j, CircleMethod.stdExp (c i * (n i : ℝ)) by
    ext n; rw [CircleMethod.stdExp_add, hprod n Finset.univ],
    boxAvg_mul_left, norm_mul, CircleMethod.norm_stdExp, one_mul,
    boxAvg_piFinset_prod j N (fun i r ↦ CircleMethod.stdExp (c i * (r : ℝ))),
    norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hbd_le : (∏ i ∈ Finset.univ.erase i₀, ‖(((2 * N + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
      ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), CircleMethod.stdExp (c i * (r : ℝ))‖) ≤ 1 :=
    (Finset.prod_induction _ (fun x ↦ 0 ≤ x ∧ x ≤ 1)
      (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq
        (mul_one 1)⟩) ⟨zero_le_one, le_rfl⟩
      fun a _ ↦ ⟨norm_nonneg _, norm_avg_Icc_stdExp_le_one (c a) N⟩).2
  exact (mul_le_mul (norm_avg_Icc_stdExp_le hi₀ N) hbd_le
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (inv_nonneg.mpr (mul_nonneg (by positivity) (distInt_nonneg (c i₀))))).trans_eq (mul_one _)

private lemma sum_symmBox_Icc_update {j N : ℕ} (i₀ : Fin j) (F : (Fin j → ℤ) → ℂ) :
    (∑ n ∈ symmBox j N, ∑ k ∈ Finset.Icc 1 (2 * N + 1),
        F (Function.update n i₀ ((k : ℤ) - (N : ℤ) - 1))) =
      ((2 * N + 1 : ℕ) : ℂ) * ∑ m ∈ symmBox j N, F m := by
  let swap : (Fin j → ℤ) × ℕ → (Fin j → ℤ) × ℕ :=
    fun p ↦ (Function.update p.1 i₀ ((p.2 : ℤ) - (N : ℤ) - 1), (p.1 i₀ + (N : ℤ) + 1).toNat)
  have hmem : ∀ p ∈ symmBox j N ×ˢ Finset.Icc 1 (2 * N + 1),
      swap p ∈ symmBox j N ×ˢ Finset.Icc 1 (2 * N + 1) := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hn, hk⟩
    rw [mem_symmBox_iff] at hn; rw [Finset.mem_Icc] at hk
    refine Finset.mem_product.mpr ⟨mem_symmBox_iff.mpr fun i ↦ ?_, Finset.mem_Icc.mpr ?_⟩
    · by_cases hi : i = i₀
      · subst hi; simp only [swap, Function.update_self]; omega
      · simp only [swap, Function.update_of_ne hi]; exact hn i
    · have := hn i₀; dsimp only [swap]; omega
  have hinv : ∀ p ∈ symmBox j N ×ˢ Finset.Icc 1 (2 * N + 1), swap (swap p) = p := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hn, hk⟩
    rw [mem_symmBox_iff] at hn; rw [Finset.mem_Icc] at hk
    have hni := hn i₀; have h1 : ((p.1 i₀ + (N : ℤ) + 1).toNat : ℤ) = p.1 i₀ + N + 1 :=
      Int.toNat_of_nonneg (by omega)
    ext1
    · dsimp only [swap]; rw [h1, show p.1 i₀ + N + 1 - N - 1 = p.1 i₀ by ring,
        Function.update_idem, Function.update_eq_self]
    · dsimp only [swap]; simp only [Function.update_self]; omega
  rw [← Finset.sum_product']
  have hbij : ∑ p ∈ symmBox j N ×ˢ Finset.Icc 1 (2 * N + 1),
        F (Function.update p.1 i₀ ((p.2 : ℤ) - N - 1)) =
      ∑ q ∈ symmBox j N ×ˢ Finset.Icc 1 (2 * N + 1), F q.1 :=
    Finset.sum_bij' (fun p _ ↦ swap p) (fun q _ ↦ swap q) hmem hmem hinv hinv fun _ _ ↦ rfl
  rw [hbij, Finset.sum_product]; dsimp only
  simp_rw [Finset.sum_const, Nat.card_Icc, show 2 * N + 1 + 1 - 1 = 2 * N + 1 by omega,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]

/-- Multivariate box van der Corput correlation inequality along coordinate $i_0$. -/
theorem sq_norm_boxAvg_shift_le_vanDerCorput {j : ℕ} (i₀ : Fin j) {φ : (Fin j → ℤ) → ℂ}
    (hφ : ∀ n, ‖φ n‖ ≤ 1) {N H : ℕ} (hH : 1 ≤ H) :
    ‖boxAvg j N φ‖ ^ 2 ≤
      (((2 * N + 1 : ℝ) + (H : ℝ)) / (2 * N + 1 : ℝ)) *
        (1 / (H : ℝ) + 2 * (H : ℝ) / (2 * N + 1 : ℝ) +
          (2 / (H : ℝ)) * ∑ d ∈ Finset.Icc 1 (H - 1),
            (1 - (d : ℝ) / (H : ℝ)) *
              ‖boxAvg j N (fun m ↦ φ (m + Pi.single i₀ (d : ℤ)) * star (φ m))‖) := by
  let M : ℕ := 2 * N + 1; have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  let z : (Fin j → ℤ) → ℕ → ℂ := fun n k ↦ φ (Function.update n i₀ ((k : ℤ) - (N : ℤ) - 1))
  let A : (Fin j → ℤ) → ℂ := fun n ↦ ((M : ℂ)⁻¹) * ∑ k ∈ Finset.Icc 1 M, z n k
  have hz1 : ∀ n k, ‖z n k‖ ≤ 1 := fun _ _ ↦ hφ _
  have hA_eq : boxAvg j N A = boxAvg j N φ := by
    rw [boxAvg_def, boxAvg_def]; congr 1; dsimp only [A]
    rw [← Finset.mul_sum, sum_symmBox_Icc_update i₀ φ, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have hcs : ‖boxAvg j N φ‖ ^ 2 ≤ boxAvg j N (fun n ↦ ‖A n‖ ^ 2) := by
    rw [← hA_eq]
    have htri : ‖boxAvg j N A‖ ≤ boxAvg j N (fun n ↦ ‖A n‖) := by
      rw [boxAvg_def, boxAvg_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        smul_eq_mul]
      gcongr; exact norm_sum_le _ _
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    rw [boxAvg_def, boxAvg_def, smul_eq_mul, smul_eq_mul, mul_pow]
    have hcs' := sq_sum_le_card_mul_sum_sq (s := symmBox j N) (f := fun n ↦ ‖A n‖)
    rw [card_symmBox] at hcs'
    have hpos_pow : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) ^ j := by positivity
    calc _ ≤ (((((2 * N + 1 : ℕ) : ℝ) ^ j)⁻¹) ^ 2) *
            ((((2 * N + 1 : ℕ) ^ j : ℕ) : ℝ) * ∑ n ∈ symmBox j N, ‖A n‖ ^ 2) := by gcongr
      _ = (((2 * N + 1 : ℕ) : ℝ) ^ j)⁻¹ * ∑ n ∈ symmBox j N, ‖A n‖ ^ 2 := by
          push_cast; field_simp
  have havg_le := hcs.trans (boxAvg_mono fun n _ ↦ by
    simpa only [Nat.add_zero] using sq_norm_avg_shift_le_re_sum (hz1 n) hM1 hH 0)
  have hre_avg (g : (Fin j → ℤ) → ℂ) : boxAvg j N (fun n ↦ (g n).re) = (boxAvg j N g).re := by
    simp only [boxAvg_def, Complex.real_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  have hd_le : ∀ d ∈ Finset.Icc 1 (min (H - 1) (M - 1)),
      boxAvg j N (fun n ↦ (∑ k ∈ Finset.Icc 1 (M - d), z n (k + d) * star (z n k)).re) ≤
        (d : ℝ) + (M : ℝ) * ‖boxAvg j N (fun m ↦ φ (m + Pi.single i₀ (d : ℤ)) * star (φ m))‖ := by
    intro d hd; rw [Finset.mem_Icc] at hd; rw [hre_avg]
    let w : (Fin j → ℤ) → ℕ → ℂ := fun n k ↦ z n (k + d) * star (z n k)
    have hdiff_avg : ‖boxAvg j N (fun n ↦ ∑ k ∈ Finset.Icc 1 (M - d), w n k) -
        boxAvg j N (fun n ↦ ∑ k ∈ Finset.Icc 1 M, w n k)‖ ≤ (d : ℝ) := by
      rw [← boxAvg_sub]; refine norm_boxAvg_le fun n _ ↦ ?_
      have hsub : Finset.Icc 1 (M - d) ⊆ Finset.Icc 1 M :=
        Finset.Icc_subset_Icc_right (Nat.sub_le _ _)
      rw [(Finset.sum_sdiff hsub).symm.trans (add_comm _ _), sub_add_cancel_left, norm_neg]
      have hcard : ((Finset.Icc 1 M \ Finset.Icc 1 (M - d)).card : ℝ) ≤ (d : ℝ) := by
        rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Icc]
        exact_mod_cast (by omega : (M + 1 - 1) - (M - d + 1 - 1) ≤ d)
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ by
        dsimp only [w]; rw [norm_mul, norm_star]
        exact (mul_le_mul (hz1 _ _) (hz1 _ _) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul 1)).trans (by simpa using hcard))
    have hfull_eq : boxAvg j N (fun n ↦ ∑ k ∈ Finset.Icc 1 M, w n k) =
        (M : ℂ) * boxAvg j N (fun m ↦ φ (m + Pi.single i₀ (d : ℤ)) * star (φ m)) := by
      simp only [boxAvg_def, Complex.real_smul]
      simp_rw [show ∀ n k, w n k =
          φ (Function.update n i₀ ((k : ℤ) - (N : ℤ) - 1) + Pi.single i₀ (d : ℤ)) *
            star (φ (Function.update n i₀ ((k : ℤ) - (N : ℤ) - 1))) from fun n k ↦ by
        dsimp only [w, z]; congr 2; ext i; by_cases hi : i = i₀ <;> simp [hi]; omega]
      have hsum := sum_symmBox_Icc_update (N := N) i₀
        (fun m ↦ φ (m + Pi.single i₀ (d : ℤ)) * star (φ m))
      change _ * ∑ n ∈ symmBox j N, ∑ k ∈ Finset.Icc 1 (2 * N + 1), _ = _
      rw [hsum]; ring
    have hre1 := Complex.re_le_norm (boxAvg j N (fun n ↦ ∑ k ∈ Finset.Icc 1 (M - d), w n k) -
      boxAvg j N (fun n ↦ ∑ k ∈ Finset.Icc 1 M, w n k))
    rw [Complex.sub_re] at hre1
    have hre2 : (boxAvg j N (fun n ↦ ∑ k ∈ Finset.Icc 1 M, w n k)).re ≤
        (M : ℝ) * ‖boxAvg j N (fun m ↦ φ (m + Pi.single i₀ (d : ℤ)) * star (φ m))‖ := by
      rw [hfull_eq]; calc _ ≤ ‖(M : ℂ) * boxAvg j N _‖ := Complex.re_le_norm _
        _ = (M : ℝ) * ‖boxAvg j N _‖ := by rw [norm_mul, Complex.norm_natCast]
    linarith
  have hRHS_expand :
      boxAvg j N (fun n ↦ ((M + H - 1 : ℝ) / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) *
        ((H : ℝ) * (M : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (min (H - 1) (M - 1)),
          ((H - d : ℕ) : ℝ) * (∑ k ∈ Finset.Icc 1 (M - d), z n (k + d) * star (z n k)).re)) =
      ((M + H - 1 : ℝ) / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) *
        ((H : ℝ) * (M : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (min (H - 1) (M - 1)),
          ((H - d : ℕ) : ℝ) * boxAvg j N
            (fun n ↦ (∑ k ∈ Finset.Icc 1 (M - d), z n (k + d) * star (z n k)).re)) := by
    rw [boxAvg_mul_left]; congr 1; rw [boxAvg_add, boxAvg_const]; congr 1; rw [boxAvg_mul_left]
    congr 1; rw [boxAvg_def, smul_eq_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [boxAvg_def, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_d_le : (∑ d ∈ Finset.Icc 1 (min (H - 1) (M - 1)),
      ((H - d : ℕ) : ℝ) * boxAvg j N
        (fun n ↦ (∑ k ∈ Finset.Icc 1 (M - d), z n (k + d) * star (z n k)).re)) ≤
      (H : ℝ) ^ 3 + (M : ℝ) * ∑ d ∈ Finset.Icc 1 (H - 1),
        ((H - d : ℕ) : ℝ) * ‖boxAvg j N (fun m ↦ φ (m + Pi.single i₀ (d : ℤ)) * star (φ m))‖ := by
    have hsub : Finset.Icc 1 (min (H - 1) (M - 1)) ⊆ Finset.Icc 1 (H - 1) :=
      Finset.Icc_subset_Icc_right (min_le_left _ _)
    calc _ ≤ ∑ d ∈ Finset.Icc 1 (min (H - 1) (M - 1)), (((H - d : ℕ) : ℝ) * (d : ℝ) +
          ((H - d : ℕ) : ℝ) * (M : ℝ) *
            ‖boxAvg j N (fun m ↦ φ (m + Pi.single i₀ (d : ℤ)) * star (φ m))‖) :=
          Finset.sum_le_sum fun d hd ↦ by
            linarith [mul_le_mul_of_nonneg_left (hd_le d hd) (Nat.cast_nonneg (H - d))]
      _ = (∑ d ∈ Finset.Icc 1 (min (H - 1) (M - 1)), ((H - d : ℕ) : ℝ) * (d : ℝ)) +
          (M : ℝ) * ∑ d ∈ Finset.Icc 1 (min (H - 1) (M - 1)), ((H - d : ℕ) : ℝ) *
            ‖boxAvg j N (fun m ↦ φ (m + Pi.single i₀ (d : ℤ)) * star (φ m))‖ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (H : ℝ) ^ 3 + (M : ℝ) * ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) *
            ‖boxAvg j N (fun m ↦ φ (m + Pi.single i₀ (d : ℤ)) * star (φ m))‖ := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            hsub fun _ _ _ ↦ by positivity) hMpos.le)
          calc _ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * (d : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
            _ ≤ ∑ _ ∈ Finset.Icc 1 (H - 1), (H : ℝ) * (H : ℝ) := Finset.sum_le_sum fun d hd ↦ by
                rw [Finset.mem_Icc] at hd
                exact mul_le_mul (by exact_mod_cast Nat.sub_le H d)
                  (by exact_mod_cast (show d ≤ H by omega)) (by positivity) (by positivity)
            _ ≤ (H : ℝ) ^ 3 := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                have : ((H - 1 + 1 - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by
                  exact_mod_cast (by omega : H - 1 + 1 - 1 ≤ H)
                calc _ ≤ (H : ℝ) * ((H : ℝ) * (H : ℝ)) := by gcongr
                  _ = (H : ℝ) ^ 3 := by ring
  rw [hRHS_expand] at havg_le
  have hMH_nn : (0 : ℝ) ≤ (M : ℝ) + (H : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    linarith
  have hbound : ‖boxAvg j N φ‖ ^ 2 ≤ ((M + H : ℝ) / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) *
      ((H : ℝ) * (M : ℝ) + 2 * ((H : ℝ) ^ 3 + (M : ℝ) * ∑ d ∈ Finset.Icc 1 (H - 1),
        ((H - d : ℕ) : ℝ) * ‖boxAvg j N (fun m ↦ φ (m + Pi.single i₀ (d : ℤ)) * star (φ m))‖)) :=
    havg_le.trans ((mul_le_mul_of_nonneg_left (by gcongr) (div_nonneg hMH_nn (by positivity))).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity))
        (add_nonneg (by positivity) (mul_nonneg zero_le_two (add_nonneg (by positivity)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)))))))
  have hsum_cast : (∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) *
        ‖boxAvg j N (fun m ↦ φ (m + Pi.single i₀ (d : ℤ)) * star (φ m))‖) =
      (H : ℝ) * ∑ d ∈ Finset.Icc 1 (H - 1), (1 - (d : ℝ) / (H : ℝ)) *
        ‖boxAvg j N (fun m ↦ φ (m + Pi.single i₀ (d : ℤ)) * star (φ m))‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd; rw [Nat.cast_sub (by omega : d ≤ H)]; field_simp [hHpos.ne']
  refine hbound.trans_eq ?_
  rw [hsum_cast, show (M : ℝ) = 2 * (N : ℝ) + 1 by dsimp only [M]; push_cast; ring]
  field_simp [hHpos.ne']; ring

private lemma periodic_add_int {g : ℝ → ℝ} (hg : Function.Periodic g 1) (x : ℝ) (k : ℤ) :
    g (x + k) = g x := by
  have hnat (y : ℝ) (m : ℕ) : g (y + m) = g y := by
    induction m with
    | zero => simp
    | succ m ih =>
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using (hg (y + m)).trans ih
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk; simpa using hnat x m
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk.le)
    have hkx : x + (k : ℝ) = x - (m : ℝ) := by
      have : k = -(m : ℤ) := by omega
      simp [this, sub_eq_add_neg]
    rw [hkx]; simpa only [sub_add_cancel] using (hnat (x - m) m).symm

private lemma distInt_eq_abs_of_abs_le_half {y : ℝ} (hy : |y| ≤ 1 / 2) : distInt y = |y| := by
  refine le_antisymm (distInt_le_abs y) ?_
  obtain ⟨m, hm⟩ := exists_int_distInt_eq y; rw [hm]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have h1m : 1 ≤ m.natAbs := by omega
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h1m
    calc |y| ≤ 1 / 2 := hy
      _ ≤ 1 - |y| := by linarith
      _ ≤ |(m : ℝ)| - |y| := by linarith
      _ ≤ |y - (m : ℝ)| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (m : ℝ) y

/-- Obstruction for box equidistribution: any function whose fractional parts stay inside a finite
subset of $\mathbb{R}$ fails to be box equidistributed modulo $1$. -/
theorem not_isEquidistributedModOneBox_of_finite_range_fract {j : ℕ} {s : (Fin j → ℤ) → ℝ}
    (S : Finset ℝ) (hS : ∀ n : Fin j → ℤ, Int.fract (s n) ∈ S) :
    ¬ IsEquidistributedModOneBox s := by
  intro hs
  let δ : ℝ := 1 / (4 * ((S.card : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (0 : ℝ) ≤ S.card by positivity]
  let bump : ℝ → ℝ → ℝ := fun a x ↦ max 0 (1 - distInt (x - a) / δ)
  let G : ℝ → ℝ := fun x ↦ min 1 (∑ a ∈ S, bump a x)
  have hbump_cont (a : ℝ) : Continuous (bump a) := by unfold bump; fun_prop
  have hbump_per (a : ℝ) : Function.Periodic (bump a) 1 := fun x ↦ by
    simp only [bump, show x + 1 - a = x - a + 1 by ring, distInt_add_one]
  have hbump_nn (a x : ℝ) : 0 ≤ bump a x := le_max_left 0 _
  have hbump_le_one (a x : ℝ) : bump a x ≤ 1 := max_le zero_le_one (by
    have := div_nonneg (distInt_nonneg (x - a)) hδ.le; linarith)
  have hsum_cont : Continuous (fun x ↦ ∑ a ∈ S, bump a x) := by fun_prop
  have hG_cont : Continuous G := continuous_const.min hsum_cont
  have hG_per : Function.Periodic G 1 := fun x ↦ by
    simp only [G]; congr 1; exact Finset.sum_congr rfl fun a _ ↦ hbump_per a x
  have hbump_int (a : ℝ) : ∫ u in (0 : ℝ)..1, bump a u ≤ 2 * δ := by
    have heq := ((hbump_per a).intervalIntegral_add_eq 0 (a - 1 / 2)).symm
    simp only [zero_add] at heq
    rw [← heq, show a - 1 / 2 + 1 = a + 1 / 2 by ring]
    have hc := hbump_cont a
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (a - 1 / 2) (a + δ)) (hc.intervalIntegrable (a + δ) (a + 1 / 2)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (a - 1 / 2) (a - δ)) (hc.intervalIntegrable (a - δ) (a + δ))]
    have hL : ∫ u in (a - 1 / 2)..(a - δ), bump a u = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_).trans (by simp)
      rw [Set.uIcc_of_le (by linarith : a - 1 / 2 ≤ a - δ)] at hu
      have hdist : distInt (u - a) = |u - a| := distInt_eq_abs_of_abs_le_half
        (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hge : δ ≤ distInt (u - a) := by
        rw [hdist, abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]
      exact max_eq_left (by rw [sub_nonpos, le_div_iff₀ hδ]; linarith)
    have hR : ∫ u in (a + δ)..(a + 1 / 2), bump a u = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_).trans (by simp)
      rw [Set.uIcc_of_le (by linarith : a + δ ≤ a + 1 / 2)] at hu
      have hdist : distInt (u - a) = |u - a| := distInt_eq_abs_of_abs_le_half
        (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hge : δ ≤ distInt (u - a) := by
        rw [hdist, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1]
      exact max_eq_left (by rw [sub_nonpos, le_div_iff₀ hδ]; linarith)
    have hM : ∫ u in (a - δ)..(a + δ), bump a u ≤ 2 * δ := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (f := bump a)
        (a := a - δ) (b := a + δ) fun u _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hbump_nn a u)]; exact hbump_le_one a u
      rw [Real.norm_eq_abs, show a + δ - (a - δ) = 2 * δ by ring,
        abs_of_pos (mul_pos two_pos hδ), one_mul] at hn
      linarith [le_abs_self (∫ u in (a - δ)..(a + δ), bump a u)]
    linarith
  have hG_int : ∫ u in (0 : ℝ)..1, G u ≤ 1 / 2 := by
    have hle : ∫ u in (0 : ℝ)..1, G u ≤ ∫ u in (0 : ℝ)..1, (∑ a ∈ S, bump a u) :=
      intervalIntegral.integral_mono zero_le_one (hG_cont.intervalIntegrable 0 1)
        (hsum_cont.intervalIntegrable 0 1) fun u ↦ min_le_right 1 _
    have hsum_int : ∀ T : Finset ℝ, ∫ u in (0 : ℝ)..1, (∑ a ∈ T, bump a u) =
        ∑ a ∈ T, ∫ u in (0 : ℝ)..1, bump a u := fun T ↦ by
      classical
      induction T using Finset.induction with
      | empty => simp
      | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add ((hbump_cont a).intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun x ↦ ∑ b ∈ t, bump b x).intervalIntegrable 0 1), ih]
    rw [hsum_int S] at hle
    have hsum : ∑ a ∈ S, ∫ u in (0 : ℝ)..1, bump a u ≤ (S.card : ℝ) * (2 * δ) := by
      calc _ ≤ ∑ _ ∈ S, (2 * δ) := Finset.sum_le_sum fun a _ ↦ hbump_int a
        _ = (S.card : ℝ) * (2 * δ) := by simp [nsmul_eq_mul]
    have hbd : (S.card : ℝ) * (2 * δ) ≤ 1 / 2 := by
      have hpos1 : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
      calc (S.card : ℝ) * (2 * δ)
          = ((S.card : ℝ) / ((S.card : ℝ) + 1)) * (1 / 2) := by
            dsimp only [δ]; field_simp [hpos1.ne']; ring
        _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right ((div_le_one hpos1).mpr (by linarith))
            (by positivity)
        _ = 1 / 2 := one_mul _
    linarith
  have hG_eval : ∀ n : Fin j → ℤ, G (s n) = 1 := fun n ↦ by
    have hper := periodic_add_int hG_per (Int.fract (s n)) ⌊s n⌋
    have heq : Int.fract (s n) + (⌊s n⌋ : ℝ) = s n := Int.fract_add_floor (s n)
    rw [← heq, hper]
    refine min_eq_left ?_
    have h1 : bump (Int.fract (s n)) (Int.fract (s n)) = 1 := by simp [bump, distInt_zero]
    rw [← h1]; exact Finset.single_le_sum (fun a _ ↦ hbump_nn a _) (hS n)
  have hlim := tendsto_boxAvg_periodic_of_isEquidistributedModOneBox hs hG_cont hG_per
  have havg_eq : (fun N : ℕ ↦ boxAvg j N (G ∘ s)) = fun _ ↦ (1 : ℝ) := by
    ext N; change boxAvg j N (fun n ↦ G (s n)) = 1
    simp_rw [hG_eval]; exact boxAvg_const j N 1
  rw [havg_eq] at hlim
  have h1 : (1 : ℝ) = ∫ u in (0 : ℝ)..1, G u := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

/-- Finite-range fractional-part obstruction for `Real.IsWellDistributedModOneBox`. -/
theorem not_isWellDistributedModOneBox_of_finite_range_fract {j : ℕ} {s : (Fin j → ℤ) → ℝ}
    (S : Finset ℝ) (hS : ∀ n : Fin j → ℤ, Int.fract (s n) ∈ S) :
    ¬ IsWellDistributedModOneBox s :=
  fun hs ↦ not_isEquidistributedModOneBox_of_finite_range_fract S hS hs.isEquidistributedModOneBox

end Real
