module

public import PaperLib.Analysis.OrthogonalPolynomials.Chebyshev.HausdorffYoung

import PaperLib.Analysis.OrthogonalPolynomials.Chebyshev.Nikolskii
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Bivariate Chebyshev Hardy–Littlewood–Sobolev and Mixed `(q', 2)` Embeddings

This module lifts the univariate Chebyshev Hausdorff–Young and Hardy–Littlewood–Sobolev inequalities
from `PaperLib.Analysis.OrthogonalPolynomials.Chebyshev.HausdorffYoung` to bivariate expansions in
the product Hilbert basis `PaperLib.MeasureTheory.bivarChebyshevBasis` on
`L²(measureT × measureT)`:

1. **Bivariate Chebyshev Hardy–Littlewood–Sobolev inequality (`2 ≤ q < ∞`)**:
   `PaperLib.MeasureTheory.exists_eLpNorm_bivarChebyshev_hls` and its real-valued `MemLp`
   specialization `PaperLib.MeasureTheory.exists_memLp_and_toReal_eLpNorm_bivarChebyshev_hls`.
2. **Anisotropic mixed `(q', 2)` Chebyshev Sobolev embedding (`2 ≤ q < ∞`)**:
   `PaperLib.MeasureTheory.exists_eLpNorm_bivarChebyshev_mixed_hls`, pairing 1D Hausdorff–Young in
   one coordinate with 1D Hardy–Littlewood–Sobolev in the other via Minkowski's integral inequality.
3. **Sharpness and counterexample witnesses**:
   `PaperLib.MeasureTheory.not_exists_bivarChebyshev_hls_unclamped` (failure of the unclamped weight
   `(k * l)` on axis modes) and
   `PaperLib.MeasureTheory.exists_memLp_four_tsum_bivarChebyshev_hls_eq_top` (failure of the
   converse inequality at `q = 4` on lacunary Chebyshev series).

## Main results

* `PaperLib.MeasureTheory.memLp_two_of_memLp_measureT_prod`
* `PaperLib.MeasureTheory.exists_eLpNorm_bivarChebyshev_hls`
* `PaperLib.MeasureTheory.exists_memLp_and_toReal_eLpNorm_bivarChebyshev_hls`
* `PaperLib.MeasureTheory.exists_eLpNorm_bivarChebyshev_mixed_hls`
* `PaperLib.MeasureTheory.not_exists_bivarChebyshev_hls_unclamped`
* `PaperLib.MeasureTheory.exists_memLp_four_tsum_bivarChebyshev_hls_eq_top`

## References

* Elliott H. Lieb and Michael Loss, *Analysis*, Graduate Studies in Mathematics 14, AMS, 2001,
  DOI `10.1090/gsm/014`.
* Loukas Grafakos, *Classical Fourier Analysis*, Springer, 2014,
  DOI `10.1007/978-1-4939-1194-3`.
* Wenjie Liu, Li-Lian Wang, and Huiyuan Li, *Optimal error estimates for Chebyshev approximations
  of functions with limited regularity in fractional Sobolev-type spaces*, Math. Comp. 88 (2019),
  no. 320, 2857–2895, DOI `10.1090/mcom/3456`.
-/

public section

open Filter _root_.MeasureTheory Polynomial.Chebyshev Set TauCeti
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-- Because `measureT.prod measureT` is a finite measure, any function in `L^q` for `2 ≤ q` also
lies in `L²`. -/
theorem memLp_two_of_memLp_measureT_prod {q : ℝ} (hq : 2 ≤ q) {g : ℝ × ℝ → ℝ}
    (hg : MemLp g (ENNReal.ofReal q) (measureT.prod measureT)) :
    MemLp g 2 (measureT.prod measureT) :=
  hg.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hq)

private lemma eLpNorm_sum_enorm_rpow_le {M : ℕ} {u : ℕ → ℝ → ℝ}
    (hu_cont : ∀ j, Continuous (u j)) (hu_nn : ∀ j t, 0 ≤ u j t)
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hqr : 1 ≤ q * r) :
    eLpNorm (fun t ↦ (∑ j ∈ Finset.range M, ‖u j t‖ₑ) ^ r) (ENNReal.ofReal q) measureT ≤
      (∑ j ∈ Finset.range M, eLpNorm (u j) (ENNReal.ofReal (q * r)) measureT) ^ r := by
  set S_u : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range M, u j t
  have hS_cont : Continuous S_u := continuous_finsetSum _ fun j _ ↦ hu_cont j
  have hS_meas : AEStronglyMeasurable S_u measureT := hS_cont.aestronglyMeasurable
  have hS_eq : (fun t ↦ (∑ j ∈ Finset.range M, ‖u j t‖ₑ) ^ r) =
      fun t ↦ ‖‖S_u t‖ ^ r‖ₑ := by
    ext t
    have hS_nn : 0 ≤ S_u t := Finset.sum_nonneg fun j _ ↦ hu_nn j t
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
      Real.norm_eq_abs, abs_of_nonneg hS_nn,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hu_nn j t]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hu_nn j t)]
  have hS_eq2 : (fun t ↦ ∑ j ∈ Finset.range M, ‖u j t‖ₑ) = fun t ↦ ‖S_u t‖ₑ := by
    ext t
    have hS_nn : 0 ≤ S_u t := Finset.sum_nonneg fun j _ ↦ hu_nn j t
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hS_nn,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hu_nn j t]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hu_nn j t)]
  have hrpow : eLpNorm (fun t ↦ (∑ j ∈ Finset.range M, ‖u j t‖ₑ) ^ r)
      (ENNReal.ofReal q) measureT =
      (eLpNorm (fun t ↦ ∑ j ∈ Finset.range M, ‖u j t‖ₑ)
        (ENNReal.ofReal (q * r)) measureT) ^ r := by
    rw [hS_eq, hS_eq2, eLpNorm_eNorm _ hS_meas,
      eLpNorm_eNorm _ (hS_cont.norm.rpow_const (fun _ ↦ Or.inr hr.le)).aestronglyMeasurable,
      eLpNorm_norm_rpow S_u hS_meas hr, ENNReal.ofReal_mul hq.le]
  rw [hrpow]
  refine ENNReal.rpow_le_rpow ?_ hr.le
  have hu_eq : (fun t ↦ ∑ j ∈ Finset.range M, ‖u j t‖ₑ) =
      ∑ j ∈ Finset.range M, fun t ↦ ‖u j t‖ₑ := by ext t; simp
  rw [hu_eq]
  refine (eLpNorm_sum_le (by simpa using ENNReal.ofReal_le_ofReal hqr)).trans_eq ?_
  exact Finset.sum_congr rfl fun j _ ↦ eLpNorm_eNorm _ (hu_cont j).aestronglyMeasurable

private lemma eLpNorm_bivar_le_of_rect_bound {q : ℝ} (g : Lp ℝ 2 (measureT.prod measureT))
    (rhs : ℕ → ℝ≥0∞) (rhs_lim : ℝ≥0∞) (hrhs : ∀ M, rhs M ≤ rhs_lim)
    (hfin : ∀ M : ℕ,
      eLpNorm (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
          bivarChebyshevCoeff g (k, l) * (normalizedChebyshevT k p.1 * normalizedChebyshevT l p.2))
          (ENNReal.ofReal q) (measureT.prod measureT) ≤ rhs M) :
    eLpNorm g (ENNReal.ofReal q) (measureT.prod measureT) ≤ rhs_lim := by
  set S : ℕ → Lp ℝ 2 (measureT.prod measureT) := fun M ↦
    ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
      bivarChebyshevCoeff g (k, l) • bivarChebyshevBasis (k, l)
  have htend_Lp : Tendsto S atTop (𝓝 g) := by
    have hrect : Tendsto (fun M : ℕ ↦ Finset.range M ×ˢ Finset.range M) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      set M₀ : ℕ := s.sup (fun kl : ℕ × ℕ ↦ max kl.1 kl.2 + 1)
      refine ⟨M₀, fun M hM kl hkl ↦ Finset.mem_product.2 ⟨?_, ?_⟩⟩
      · exact Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_of_lt_of_le
          (Nat.lt_succ_of_le (le_max_left _ _))
          (Finset.le_sup (f := fun kl : ℕ × ℕ ↦ max kl.1 kl.2 + 1) hkl)) hM)
      · exact Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_of_lt_of_le
          (Nat.lt_succ_of_le (le_max_right _ _))
          (Finset.le_sup (f := fun kl : ℕ × ℕ ↦ max kl.1 kl.2 + 1) hkl)) hM)
    exact ((hasSum_bivarChebyshevBasis g).comp hrect).congr fun M ↦ by simp [S, Finset.sum_product]
  refine eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun M ↦ ?_)
    (tendstoInMeasure_of_tendsto_Lp htend_Lp) (fun M ↦ Lp.aestronglyMeasurable (S M))
  have hcoe : ⇑(S M) =ᵐ[measureT.prod measureT]
      fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
        bivarChebyshevCoeff g (k, l) *
          (normalizedChebyshevT k p.1 * normalizedChebyshevT l p.2) := by
    rw [show S M = ∑ kl ∈ Finset.range M ×ˢ Finset.range M,
        bivarChebyshevCoeff g kl • bivarChebyshevBasis kl by simp [S, Finset.sum_product]]
    have hsum := Lp.coeFn_finsetSum (Finset.range M ×ˢ Finset.range M)
      (fun kl ↦ bivarChebyshevCoeff g kl • bivarChebyshevBasis kl)
    have hterm : ∀ kl : ℕ × ℕ,
        ⇑(bivarChebyshevCoeff g kl • bivarChebyshevBasis kl) =ᵐ[measureT.prod measureT]
          fun p : ℝ × ℝ ↦ bivarChebyshevCoeff g kl *
            (normalizedChebyshevT kl.1 p.1 * normalizedChebyshevT kl.2 p.2) := fun kl ↦ by
      filter_upwards [Lp.coeFn_smul (bivarChebyshevCoeff g kl) (bivarChebyshevBasis kl),
        coeFn_bivarChebyshevBasis kl] with p hsm hb
      rw [hsm, Pi.smul_apply, smul_eq_mul, hb]
    have hall : ∀ᵐ p ∂(measureT.prod measureT), ∀ kl ∈ Finset.range M ×ˢ Finset.range M,
        (bivarChebyshevCoeff g kl • bivarChebyshevBasis kl) p =
          bivarChebyshevCoeff g kl *
            (normalizedChebyshevT kl.1 p.1 * normalizedChebyshevT kl.2 p.2) :=
      (eventually_all_finset (Finset.range M ×ˢ Finset.range M)).2 fun kl _ ↦ hterm kl
    filter_upwards [hsum, hall] with p hp hk
    rw [hp, Finset.sum_apply, ← Finset.sum_product']
    exact Finset.sum_congr rfl hk
  rw [eLpNorm_congr_ae hcoe]
  exact (hfin M).trans (hrhs M)

private lemma eLpNorm_rect_sum_bivarChebyshev_hls {q : ℝ} (hq : 2 ≤ q)
    (C₁ : ℝ) (hC₁ : ∀ (M : ℕ) (a : ℕ → ℝ),
      eLpNorm (fun t ↦ ∑ k ∈ Finset.range M, a k * normalizedChebyshevT k t)
          (ENNReal.ofReal q) measureT ≤
        ENNReal.ofReal C₁ *
          (∑ k ∈ Finset.range M,
            ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |a k| ^ 2)) ^ (1 / 2 : ℝ))
    (hC₁_nonneg : 0 ≤ C₁) (M : ℕ) (b : ℕ × ℕ → ℝ) :
    eLpNorm (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
        b (k, l) * (normalizedChebyshevT k p.1 * normalizedChebyshevT l p.2))
        (ENNReal.ofReal q) (measureT.prod measureT) ≤
      ENNReal.ofReal (C₁ * C₁) *
        (∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
          ENNReal.ofReal (((max 1 k * max 1 l : ℕ) : ℝ) ^ (1 - 2 / q) *
            |b (k, l)| ^ 2)) ^ (1 / 2 : ℝ) := by
  have hq_pos : 0 < q := by linarith
  set F : ℝ × ℝ → ℝ := fun p ↦ ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
    b (k, l) * (normalizedChebyshevT k p.1 * normalizedChebyshevT l p.2)
  have hF_meas : AEStronglyMeasurable F (measureT.prod measureT) :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range M) fun k _ ↦
      Finset.aestronglyMeasurable_fun_sum (Finset.range M) fun l _ ↦
        ((continuous_normalizedChebyshevT k).comp continuous_fst |>.mul
          ((continuous_normalizedChebyshevT l).comp continuous_snd) |>.const_mul
          (b (k, l))).aestronglyMeasurable
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF_meas]
  set u : ℕ → ℝ → ℝ := fun l t ↦
    ((max 1 l : ℕ) : ℝ) ^ (1 - 2 / q) *
      (∑ k ∈ Finset.range M, b (k, l) * normalizedChebyshevT k t) ^ 2
  have hu_cont : ∀ l, Continuous (u l) := fun l ↦
    continuous_const.mul ((continuous_finsetSum _ fun k _ ↦
      (continuous_normalizedChebyshevT k).const_mul (b (k, l))).pow 2)
  have hu_nn : ∀ l t, 0 ≤ u l t := fun l t ↦ by positivity
  have hinner : ∀ t : ℝ,
      eLpNorm (fun τ ↦ F (t, τ)) (ENNReal.ofReal q) measureT ≤
        ENNReal.ofReal C₁ * (∑ l ∈ Finset.range M, ‖u l t‖ₑ) ^ (1 / 2 : ℝ) := fun t ↦ by
    have hF_eq : (fun τ ↦ F (t, τ)) = fun τ ↦ ∑ l ∈ Finset.range M,
        (∑ k ∈ Finset.range M, b (k, l) * normalizedChebyshevT k t) * normalizedChebyshevT l τ := by
      ext τ; dsimp only [F]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hF_eq]
    refine (hC₁ M fun l ↦ ∑ k ∈ Finset.range M, b (k, l) * normalizedChebyshevT k t).trans_eq ?_
    congr 2
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hu_nn l t)]
    simp [u, sq_abs]
  have houter :
      eLpNorm (fun t ↦ eLpNorm (fun τ ↦ F (t, τ)) (ENNReal.ofReal q) measureT)
          (ENNReal.ofReal q) measureT ≤
        ENNReal.ofReal C₁ *
          (∑ l ∈ Finset.range M, eLpNorm (u l) (ENNReal.ofReal (q * (1 / 2))) measureT) ^
            (1 / 2 : ℝ) := by
    have hsum_meas : AEStronglyMeasurable
        (fun t ↦ (∑ l ∈ Finset.range M, ‖u l t‖ₑ) ^ (1 / 2 : ℝ)) measureT := by
      have hm : Measurable (fun t ↦ ∑ l ∈ Finset.range M, ‖u l t‖ₑ) :=
        Finset.measurable_sum (Finset.range M) fun l _ ↦ (hu_cont l).measurable.eNorm
      exact (hm.pow_const _).aestronglyMeasurable
    calc
      eLpNorm (fun t ↦ eLpNorm (fun τ ↦ F (t, τ)) (ENNReal.ofReal q) measureT)
          (ENNReal.ofReal q) measureT ≤
          eLpNorm (fun t ↦ ENNReal.ofReal C₁ * (∑ l ∈ Finset.range M, ‖u l t‖ₑ) ^ (1 / 2 : ℝ))
            (ENNReal.ofReal q) measureT :=
        eLpNorm_mono_eNorm_ae hF_meas.eLpNorm_prod_right
          (Eventually.of_forall fun t ↦ by simpa [eNorm_eq_self] using hinner t)
      _ = ENNReal.ofReal C₁ *
            eLpNorm (fun t ↦ (∑ l ∈ Finset.range M, ‖u l t‖ₑ) ^ (1 / 2 : ℝ))
              (ENNReal.ofReal q) measureT := eLpNorm_const_mul_ennreal hsum_meas
      _ ≤ _ := by
        gcongr
        exact eLpNorm_sum_enorm_rpow_le hu_cont hu_nn hq_pos (by norm_num) (by linarith)
  have hu_bound : ∀ l ∈ Finset.range M,
      eLpNorm (u l) (ENNReal.ofReal (q * (1 / 2))) measureT ≤
        ENNReal.ofReal (C₁ ^ 2) *
          ∑ k ∈ Finset.range M,
            ENNReal.ofReal (((max 1 k * max 1 l : ℕ) : ℝ) ^ (1 - 2 / q) * |b (k, l)| ^ 2) := by
    intro l _
    set g_l : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range M, b (k, l) * normalizedChebyshevT k t
    have hg_meas : AEStronglyMeasurable g_l measureT :=
      (continuous_finsetSum _ fun k _ ↦
        (continuous_normalizedChebyshevT k).const_mul (b (k, l))).aestronglyMeasurable
    have hu_eq : eLpNorm (u l) (ENNReal.ofReal (q * (1 / 2))) measureT =
        ENNReal.ofReal (((max 1 l : ℕ) : ℝ) ^ (1 - 2 / q)) *
          (eLpNorm g_l (ENNReal.ofReal q) measureT) ^ (2 : ℝ) := by
      have hu_fn : u l = ((max 1 l : ℕ) : ℝ) ^ (1 - 2 / q) • fun t ↦ ‖g_l t‖ ^ (2 : ℝ) := by
        ext t; simp [u, g_l, Real.norm_eq_abs, sq_abs]
      rw [hu_fn, eLpNorm_const_smul (((max 1 l : ℕ) : ℝ) ^ (1 - 2 / q))
          (fun t ↦ ‖g_l t‖ ^ (2 : ℝ)),
        eLpNorm_norm_rpow g_l hg_meas (by norm_num : (0 : ℝ) < 2),
        ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        ← ENNReal.ofReal_mul (by linarith)]
      rw [show q * (1 / 2) * 2 = q by ring]
    rw [hu_eq]
    calc
      ENNReal.ofReal (((max 1 l : ℕ) : ℝ) ^ (1 - 2 / q)) *
          (eLpNorm g_l (ENNReal.ofReal q) measureT) ^ (2 : ℝ) ≤
          ENNReal.ofReal (((max 1 l : ℕ) : ℝ) ^ (1 - 2 / q)) *
            (ENNReal.ofReal C₁ *
              (∑ k ∈ Finset.range M,
                ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |b (k, l)| ^ 2)) ^
                  (1 / 2 : ℝ)) ^ (2 : ℝ) := by gcongr; exact hC₁ M fun k ↦ b (k, l)
      _ = ENNReal.ofReal (C₁ ^ 2) *
            ∑ k ∈ Finset.range M,
              ENNReal.ofReal (((max 1 k * max 1 l : ℕ) : ℝ) ^ (1 - 2 / q) * |b (k, l)| ^ 2) := by
        have hC₁_rpow : (ENNReal.ofReal C₁) ^ (2 : ℝ) = ENNReal.ofReal (C₁ ^ 2) := by
          rw [ENNReal.rpow_two, ENNReal.ofReal_pow hC₁_nonneg]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
          hC₁_rpow, mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        congr 1
        ring
  calc
    eLpNorm (fun t ↦ eLpNorm (fun τ ↦ F (t, τ)) (ENNReal.ofReal q) measureT)
        (ENNReal.ofReal q) measureT ≤
        ENNReal.ofReal C₁ *
          (∑ l ∈ Finset.range M, eLpNorm (u l) (ENNReal.ofReal (q * (1 / 2))) measureT) ^
            (1 / 2 : ℝ) := houter
    _ ≤ ENNReal.ofReal C₁ *
          (∑ l ∈ Finset.range M, ENNReal.ofReal (C₁ ^ 2) *
            ∑ k ∈ Finset.range M,
              ENNReal.ofReal (((max 1 k * max 1 l : ℕ) : ℝ) ^ (1 - 2 / q) * |b (k, l)| ^ 2)) ^
            (1 / 2 : ℝ) := by gcongr with l hl; exact hu_bound l hl
    _ = ENNReal.ofReal (C₁ * C₁) *
          (∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
            ENNReal.ofReal (((max 1 k * max 1 l : ℕ) : ℝ) ^ (1 - 2 / q) * |b (k, l)| ^ 2)) ^
            (1 / 2 : ℝ) := by
      have hC₁_sqrt : (ENNReal.ofReal (C₁ ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal C₁ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg C₁) (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← Real.sqrt_eq_rpow, Real.sqrt_sq hC₁_nonneg]
      rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        hC₁_sqrt, ← mul_assoc, ← ENNReal.ofReal_mul hC₁_nonneg, Finset.sum_comm]

/-- **Bivariate Chebyshev Hardy–Littlewood–Sobolev inequality (`2 ≤ q < ∞`)**: there exists
`C > 0` depending only on `q` such that every `g ∈ L²(measureT × measureT)` satisfies
`‖g‖_{L^q} ≤ C (∑' (k, l), (max 1 k * max 1 l)^{1 - 2/q} |⟨T_{k,l}, g⟩|^2)^{1/2}`. -/
theorem exists_eLpNorm_bivarChebyshev_hls {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Lp ℝ 2 (measureT.prod measureT),
      eLpNorm g (ENNReal.ofReal q) (measureT.prod measureT) ≤
        ENNReal.ofReal C *
          (∑' kl : ℕ × ℕ,
            ENNReal.ofReal (((max 1 kl.1 * max 1 kl.2 : ℕ) : ℝ) ^ (1 - 2 / q) *
              |bivarChebyshevCoeff g kl| ^ 2)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_eLpNorm_sum_normalizedChebyshevT_hls hq
  refine ⟨C₁ * C₁, mul_pos hC₁_pos hC₁_pos, fun g ↦
    eLpNorm_bivar_le_of_rect_bound g _ _ (fun M ↦ ?_)
      (fun M ↦ eLpNorm_rect_sum_bivarChebyshev_hls hq C₁ hC₁ hC₁_pos.le M _)⟩
  gcongr
  rw [← Finset.sum_product']
  exact sum_le_tsum (Finset.range M ×ˢ Finset.range M)

/-- Real-valued `MemLp` corollary of `PaperLib.MeasureTheory.exists_eLpNorm_bivarChebyshev_hls` for
summable weighted coefficient sequences. -/
theorem exists_memLp_and_toReal_eLpNorm_bivarChebyshev_hls {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Lp ℝ 2 (measureT.prod measureT),
      Summable (fun kl : ℕ × ℕ ↦
        ((max 1 kl.1 * max 1 kl.2 : ℕ) : ℝ) ^ (1 - 2 / q) *
          |bivarChebyshevCoeff g kl| ^ 2) →
      MemLp g (ENNReal.ofReal q) (measureT.prod measureT) ∧
        (eLpNorm g (ENNReal.ofReal q) (measureT.prod measureT)).toReal ≤
          C * Real.sqrt (∑' kl : ℕ × ℕ,
            ((max 1 kl.1 * max 1 kl.2 : ℕ) : ℝ) ^ (1 - 2 / q) *
              |bivarChebyshevCoeff g kl| ^ 2) := by
  obtain ⟨C, hCpos, hC⟩ := exists_eLpNorm_bivarChebyshev_hls hq
  refine ⟨C, hCpos, fun g hsum ↦ ?_⟩
  set S : ℝ := ∑' kl : ℕ × ℕ,
    ((max 1 kl.1 * max 1 kl.2 : ℕ) : ℝ) ^ (1 - 2 / q) * |bivarChebyshevCoeff g kl| ^ 2
  have hS_nn : 0 ≤ S := tsum_nonneg fun kl ↦ by positivity
  have htsum_eq :
      (∑' kl : ℕ × ℕ,
        ENNReal.ofReal (((max 1 kl.1 * max 1 kl.2 : ℕ) : ℝ) ^ (1 - 2 / q) *
          |bivarChebyshevCoeff g kl| ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt S) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun kl ↦ by positivity) hsum, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg hS_nn (by norm_num)]
  have hbound : eLpNorm g (ENNReal.ofReal q) (measureT.prod measureT) ≤
      ENNReal.ofReal (C * Real.sqrt S) := by
    refine (hC g).trans_eq ?_
    rw [htsum_eq, ← ENNReal.ofReal_mul hCpos.le]
  refine ⟨?_, ?_⟩
  · rw [memLp_iff]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hCpos.le (Real.sqrt_nonneg S)))

private lemma eLpNorm_rect_sum_bivarChebyshev_mixed_hls {q : ℝ} (hq : 2 ≤ q)
    (C₁ : ℝ) (hC₁ : ∀ (M : ℕ) (a : ℕ → ℝ),
      eLpNorm (fun t ↦ ∑ k ∈ Finset.range M, a k * normalizedChebyshevT k t)
          (ENNReal.ofReal q) measureT ≤
        ENNReal.ofReal C₁ *
          (∑ k ∈ Finset.range M,
            ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |a k| ^ 2)) ^ (1 / 2 : ℝ))
    (hC₁_nonneg : 0 ≤ C₁) (M : ℕ) (b : ℕ × ℕ → ℝ) :
    eLpNorm (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
        b (k, l) * (normalizedChebyshevT k p.1 * normalizedChebyshevT l p.2))
        (ENNReal.ofReal q) (measureT.prod measureT) ≤
      ENNReal.ofReal ((Real.sqrt (2 / Real.pi)) ^ (1 - 2 / q) * C₁) *
        (∑ j ∈ Finset.range M,
          (∑ k ∈ Finset.range M,
            ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |b (k, j)| ^ 2)) ^
              (q / (2 * (q - 1)))) ^ ((q - 1) / q) := by
  have hq_pos : 0 < q := by linarith
  have hq_sub : 0 < q - 1 := by linarith
  set C_hy : ℝ := (Real.sqrt (2 / Real.pi)) ^ (1 - 2 / q)
  have hC_hy_nn : 0 ≤ C_hy := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  set F : ℝ × ℝ → ℝ := fun p ↦ ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
    b (k, l) * (normalizedChebyshevT k p.1 * normalizedChebyshevT l p.2)
  have hF_meas : AEStronglyMeasurable F (measureT.prod measureT) :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range M) fun k _ ↦
      Finset.aestronglyMeasurable_fun_sum (Finset.range M) fun l _ ↦
        ((continuous_normalizedChebyshevT k).comp continuous_fst |>.mul
          ((continuous_normalizedChebyshevT l).comp continuous_snd) |>.const_mul
          (b (k, l))).aestronglyMeasurable
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF_meas]
  set u : ℕ → ℝ → ℝ := fun j t ↦
    |∑ k ∈ Finset.range M, b (k, j) * normalizedChebyshevT k t| ^ (q / (q - 1))
  have hu_cont : ∀ j, Continuous (u j) := fun j ↦
    ((continuous_finsetSum _ fun k _ ↦
      (continuous_normalizedChebyshevT k).const_mul (b (k, j))).abs).rpow_const (fun _ ↦
      Or.inr (div_pos hq_pos hq_sub).le)
  have hu_nn : ∀ j t, 0 ≤ u j t := fun j t ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hinner : ∀ t : ℝ,
      eLpNorm (fun τ ↦ F (t, τ)) (ENNReal.ofReal q) measureT ≤
        ENNReal.ofReal C_hy * (∑ j ∈ Finset.range M, ‖u j t‖ₑ) ^ ((q - 1) / q) := fun t ↦ by
    have hF_eq : (fun τ ↦ F (t, τ)) = fun τ ↦ ∑ j ∈ Finset.range M,
        (∑ k ∈ Finset.range M, b (k, j) * normalizedChebyshevT k t) * normalizedChebyshevT j τ := by
      ext τ; dsimp only [F]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hF_eq]
    refine (eLpNorm_sum_normalizedChebyshevT_le hq (Finset.range M)
      fun j ↦ ∑ k ∈ Finset.range M, b (k, j) * normalizedChebyshevT k t).trans_eq ?_
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hu_nn j t)]
  have houter :
      eLpNorm (fun t ↦ eLpNorm (fun τ ↦ F (t, τ)) (ENNReal.ofReal q) measureT)
          (ENNReal.ofReal q) measureT ≤
        ENNReal.ofReal C_hy *
          (∑ j ∈ Finset.range M, eLpNorm (u j) (ENNReal.ofReal (q * ((q - 1) / q))) measureT) ^
            ((q - 1) / q) := by
    have hsum_meas : AEStronglyMeasurable
        (fun t ↦ (∑ j ∈ Finset.range M, ‖u j t‖ₑ) ^ ((q - 1) / q)) measureT := by
      have hm : Measurable (fun t ↦ ∑ j ∈ Finset.range M, ‖u j t‖ₑ) :=
        Finset.measurable_sum (Finset.range M) fun j _ ↦ (hu_cont j).measurable.eNorm
      exact (hm.pow_const _).aestronglyMeasurable
    calc
      eLpNorm (fun t ↦ eLpNorm (fun τ ↦ F (t, τ)) (ENNReal.ofReal q) measureT)
          (ENNReal.ofReal q) measureT ≤
          eLpNorm (fun t ↦ ENNReal.ofReal C_hy *
            (∑ j ∈ Finset.range M, ‖u j t‖ₑ) ^ ((q - 1) / q))
            (ENNReal.ofReal q) measureT :=
        eLpNorm_mono_eNorm_ae hF_meas.eLpNorm_prod_right
          (Eventually.of_forall fun t ↦ by simpa [eNorm_eq_self] using hinner t)
      _ = ENNReal.ofReal C_hy *
            eLpNorm (fun t ↦ (∑ j ∈ Finset.range M, ‖u j t‖ₑ) ^ ((q - 1) / q))
              (ENNReal.ofReal q) measureT := eLpNorm_const_mul_ennreal hsum_meas
      _ ≤ _ := by
        gcongr
        refine eLpNorm_sum_enorm_rpow_le hu_cont hu_nn hq_pos (div_pos hq_sub hq_pos) ?_
        rw [mul_div_cancel₀ _ hq_pos.ne']; linarith
  have hu_bound : ∀ j ∈ Finset.range M,
      eLpNorm (u j) (ENNReal.ofReal (q * ((q - 1) / q))) measureT ≤
        ENNReal.ofReal (C₁ ^ (q / (q - 1))) *
          (∑ k ∈ Finset.range M,
            ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |b (k, j)| ^ 2)) ^
              (q / (2 * (q - 1))) := by
    intro j _
    set g_j : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range M, b (k, j) * normalizedChebyshevT k t
    have hg_meas : AEStronglyMeasurable g_j measureT :=
      (continuous_finsetSum _ fun k _ ↦
        (continuous_normalizedChebyshevT k).const_mul (b (k, j))).aestronglyMeasurable
    have hu_eq : eLpNorm (u j) (ENNReal.ofReal (q * ((q - 1) / q))) measureT =
        (eLpNorm g_j (ENNReal.ofReal q) measureT) ^ (q / (q - 1)) := by
      have hu_fn : u j = fun t ↦ ‖g_j t‖ ^ (q / (q - 1)) := by
        ext t; simp [u, g_j, Real.norm_eq_abs]
      rw [hu_fn, eLpNorm_norm_rpow g_j hg_meas (div_pos hq_pos hq_sub),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp [hq_pos.ne', hq_sub.ne']
    rw [hu_eq]
    calc
      (eLpNorm g_j (ENNReal.ofReal q) measureT) ^ (q / (q - 1)) ≤
          (ENNReal.ofReal C₁ *
            (∑ k ∈ Finset.range M,
              ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |b (k, j)| ^ 2)) ^
                (1 / 2 : ℝ)) ^ (q / (q - 1)) :=
        ENNReal.rpow_le_rpow (hC₁ M fun k ↦ b (k, j)) (div_pos hq_pos hq_sub).le
      _ = ENNReal.ofReal (C₁ ^ (q / (q - 1))) *
            (∑ k ∈ Finset.range M,
              ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |b (k, j)| ^ 2)) ^
                (q / (2 * (q - 1))) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos hq_pos hq_sub).le, ← ENNReal.rpow_mul,
          ← ENNReal.ofReal_rpow_of_nonneg hC₁_nonneg (div_pos hq_pos hq_sub).le]
        congr 2
        field_simp [hq_sub.ne']
  calc
    eLpNorm (fun t ↦ eLpNorm (fun τ ↦ F (t, τ)) (ENNReal.ofReal q) measureT)
        (ENNReal.ofReal q) measureT ≤
        ENNReal.ofReal C_hy *
          (∑ j ∈ Finset.range M, eLpNorm (u j) (ENNReal.ofReal (q * ((q - 1) / q))) measureT) ^
            ((q - 1) / q) := houter
    _ ≤ ENNReal.ofReal C_hy *
          (∑ j ∈ Finset.range M, ENNReal.ofReal (C₁ ^ (q / (q - 1))) *
            (∑ k ∈ Finset.range M,
              ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |b (k, j)| ^ 2)) ^
                (q / (2 * (q - 1)))) ^ ((q - 1) / q) := by gcongr with j hj; exact hu_bound j hj
    _ = ENNReal.ofReal (C_hy * C₁) *
          (∑ j ∈ Finset.range M,
            (∑ k ∈ Finset.range M,
              ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) * |b (k, j)| ^ 2)) ^
                (q / (2 * (q - 1)))) ^ ((q - 1) / q) := by
      have hC₁_pow :
          (ENNReal.ofReal (C₁ ^ (q / (q - 1)))) ^ ((q - 1) / q) = ENNReal.ofReal C₁ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC₁_nonneg _)
            (div_nonneg hq_sub.le hq_pos.le),
          ← Real.rpow_mul hC₁_nonneg,
          show q / (q - 1) * ((q - 1) / q) = 1 by field_simp [hq_pos.ne', hq_sub.ne'],
          Real.rpow_one]
      rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hC₁_pow,
        ← mul_assoc, ← ENNReal.ofReal_mul hC_hy_nn]

/-- **Anisotropic mixed `(q', 2)` Chebyshev Sobolev embedding (`2 ≤ q < ∞`)**: there exists
`C > 0` depending only on `q` such that every `g ∈ L²(measureT × measureT)` satisfies
`‖g‖_{L^q} ≤ C (∑'_j (∑'_k (max 1 k)^{1 - 2/q} |⟨T_{k,j}, g⟩|^2)^{q/(2(q-1))})^{(q-1)/q}`. -/
theorem exists_eLpNorm_bivarChebyshev_mixed_hls {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Lp ℝ 2 (measureT.prod measureT),
      eLpNorm g (ENNReal.ofReal q) (measureT.prod measureT) ≤
        ENNReal.ofReal C *
          (∑' j : ℕ,
            (∑' k : ℕ,
              ENNReal.ofReal (((max 1 k : ℕ) : ℝ) ^ (1 - 2 / q) *
                |bivarChebyshevCoeff g (k, j)| ^ 2)) ^ (q / (2 * (q - 1)))) ^ ((q - 1) / q) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_eLpNorm_sum_normalizedChebyshevT_hls hq
  have _hq_pos : 0 < q := by linarith
  have hq_sub : 0 < q - 1 := by linarith
  set C_hy : ℝ := (Real.sqrt (2 / Real.pi)) ^ (1 - 2 / q)
  have hC_hy_pos : 0 < C_hy :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.2 (div_pos zero_lt_two Real.pi_pos)) _
  refine ⟨C_hy * C₁, mul_pos hC_hy_pos hC₁_pos, fun g ↦
    eLpNorm_bivar_le_of_rect_bound g _ _ (fun M ↦ ?_)
      (fun M ↦ eLpNorm_rect_sum_bivarChebyshev_mixed_hls hq C₁ hC₁ hC₁_pos.le M _)⟩
  gcongr
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (sum_le_tsum (Finset.range M))
  exact ENNReal.rpow_le_rpow (sum_le_tsum (Finset.range M)) (by positivity)

/-- **Unclamped weight failure witness**: at `q = 4`, the unclamped weight `(k * l) ^ (1 - 2 / 4)`
vanishes on the nonzero axis mode `bivarChebyshevBasis (1, 0)`, whereas its `L⁴` norm is strictly
positive, so no bivariate HLS inequality holds without clamping `max 1 k * max 1 l`. -/
theorem not_exists_bivarChebyshev_hls_unclamped :
    ¬ ∃ C : ℝ, ∀ g : Lp ℝ 2 (measureT.prod measureT),
      eLpNorm g 4 (measureT.prod measureT) ≤
        ENNReal.ofReal C *
          (∑' kl : ℕ × ℕ,
            ENNReal.ofReal (((kl.1 * kl.2 : ℕ) : ℝ) ^ (1 - 2 / (4 : ℝ)) *
              |bivarChebyshevCoeff g kl| ^ 2)) ^ (1 / 2 : ℝ) := by
  rintro ⟨C, hC⟩
  have h10 := hC (bivarChebyshevBasis (1, 0))
  have htsum : (∑' kl : ℕ × ℕ,
      ENNReal.ofReal (((kl.1 * kl.2 : ℕ) : ℝ) ^ (1 - 2 / (4 : ℝ)) *
        |bivarChebyshevCoeff (bivarChebyshevBasis (1, 0)) kl| ^ 2)) = 0 := by
    refine tsum_eq_zero_iff.2 fun kl ↦ ?_
    by_cases h : kl = (1, 0)
    · subst h; simp [show (1 - 2 / (4 : ℝ) : ℝ) ≠ 0 by norm_num]
    · have hc : bivarChebyshevCoeff (bivarChebyshevBasis (1, 0)) kl = 0 := by
        rw [bivarChebyshevCoeff_basis, ite_eq_right_iff]
        intro h10; exact (h h10.symm).elim
      rw [hc]
      simp
  rw [htsum, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, nonpos_iff_eq_zero] at h10
  have hae : (bivarChebyshevBasis (1, 0) : ℝ × ℝ → ℝ) =ᵐ[measureT.prod measureT] 0 :=
    (eLpNorm_eq_zero_iff (by norm_num)).1 h10
  have hzero : bivarChebyshevBasis (1, 0) = 0 :=
    Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 (measureT.prod measureT)).symm)
  have hnorm : ‖bivarChebyshevBasis (1, 0)‖ = 1 :=
    bivarChebyshevBasis.orthonormal.norm_eq_one (1, 0)
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- **Converse-inequality failure witness**: at `q = 4`, the lacunary Chebyshev series
`g = ∑' m, (1 / 2) ^ (m + 1) • bivarChebyshevBasis (16 ^ (m + 1), 0)` is bounded (hence lies in
`L⁴(measureT × measureT)`), while its weighted HLS coefficient sum diverges to `⊤`. -/
theorem exists_memLp_four_tsum_bivarChebyshev_hls_eq_top :
    ∃ g : Lp ℝ 2 (measureT.prod measureT),
      MemLp g 4 (measureT.prod measureT) ∧
      (∑' kl : ℕ × ℕ,
        ENNReal.ofReal (((max 1 kl.1 * max 1 kl.2 : ℕ) : ℝ) ^ (1 - 2 / (4 : ℝ)) *
          |bivarChebyshevCoeff g kl| ^ 2)) = ⊤ := by
  set f : ℕ → Lp ℝ 2 (measureT.prod measureT) := fun m ↦
    ((1 / 2 : ℝ) ^ (m + 1)) • bivarChebyshevBasis (16 ^ (m + 1), 0)
  have hnorm_f : ∀ m : ℕ, ‖f m‖ = (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    rw [norm_smul, bivarChebyshevBasis.orthonormal.norm_eq_one, mul_one, Real.norm_of_nonneg]
    positivity
  have hsum_norm : Summable fun m : ℕ ↦ ‖f m‖ := by
    simp_rw [hnorm_f]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      Nat.succ_injective
  set g : Lp ℝ 2 (measureT.prod measureT) := ∑' m : ℕ, f m
  have hg_has : HasSum f g := hsum_norm.of_norm.hasSum
  have hg_memLp4 : MemLp g 4 (measureT.prod measureT) := by
    set S : ℕ → Lp ℝ 2 (measureT.prod measureT) := fun N ↦ ∑ m ∈ Finset.range N, f m
    set B : ℝ := Real.sqrt (2 / Real.pi) * (1 / Real.sqrt Real.pi)
    have heLp_le : eLpNorm g 4 (measureT.prod measureT) ≤
        ENNReal.ofReal B * (measureT.prod measureT Set.univ) ^ (1 / 4 : ℝ) := by
      refine eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun N ↦ ?_)
        (tendstoInMeasure_of_tendsto_Lp hg_has.tendsto_sum_nat)
        (fun N ↦ Lp.aestronglyMeasurable (S N))
      have hcoe : ⇑(S N) =ᵐ[measureT.prod measureT] fun p : ℝ × ℝ ↦
          ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) *
            (normalizedChebyshevT (16 ^ (m + 1)) p.1 * normalizedChebyshevT 0 p.2) := by
        have hsum := Lp.coeFn_finsetSum (Finset.range N) f
        have hterm : ∀ m : ℕ, ⇑(f m) =ᵐ[measureT.prod measureT] fun p : ℝ × ℝ ↦
            (1 / 2 : ℝ) ^ (m + 1) *
              (normalizedChebyshevT (16 ^ (m + 1)) p.1 * normalizedChebyshevT 0 p.2) := fun m ↦ by
          filter_upwards [Lp.coeFn_smul ((1 / 2 : ℝ) ^ (m + 1))
              (bivarChebyshevBasis (16 ^ (m + 1), 0)),
            coeFn_bivarChebyshevBasis (16 ^ (m + 1), 0)] with p h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
        have hall : ∀ᵐ p ∂(measureT.prod measureT), ∀ m ∈ Finset.range N,
            (f m) p = (1 / 2 : ℝ) ^ (m + 1) *
              (normalizedChebyshevT (16 ^ (m + 1)) p.1 * normalizedChebyshevT 0 p.2) :=
          (eventually_all_finset (Finset.range N)).2 fun m _ ↦ hterm m
        filter_upwards [hsum, hall] with p hp hm
        rw [hp, Finset.sum_apply]
        exact Finset.sum_congr rfl hm
      rw [eLpNorm_congr_ae hcoe]
      have haesm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ∑ m ∈ Finset.range N,
          (1 / 2 : ℝ) ^ (m + 1) *
            (normalizedChebyshevT (16 ^ (m + 1)) p.1 * normalizedChebyshevT 0 p.2))
          (measureT.prod measureT) :=
        Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun m _ ↦
          ((continuous_normalizedChebyshevT (16 ^ (m + 1))).comp continuous_fst |>.mul
            ((continuous_normalizedChebyshevT 0).comp continuous_snd) |>.const_mul
            ((1 / 2 : ℝ) ^ (m + 1))).aestronglyMeasurable
      have hae_B : ∀ᵐ p ∂(measureT.prod measureT),
          ‖∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) *
            (normalizedChebyshevT (16 ^ (m + 1)) p.1 * normalizedChebyshevT 0 p.2)‖ ≤ B := by
        filter_upwards
          [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually ae_mem_Icc_measureT,
          Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually ae_mem_Icc_measureT]
          with p hp1 _
        have hT0 : |normalizedChebyshevT 0 p.2| = 1 / Real.sqrt Real.pi := by
          simp [normalizedChebyshevT_def, chebyshevTNormSq_zero,
            abs_of_pos (Real.sqrt_pos.2 Real.pi_pos)]
        calc
          ‖∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) *
              (normalizedChebyshevT (16 ^ (m + 1)) p.1 * normalizedChebyshevT 0 p.2)‖ ≤
              ∑ m ∈ Finset.range N, |(1 / 2 : ℝ) ^ (m + 1) *
                (normalizedChebyshevT (16 ^ (m + 1)) p.1 * normalizedChebyshevT 0 p.2)| :=
            norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) * B := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_pos (by positivity), hT0]
            have hTm :=
              PaperLib.Polynomial.Chebyshev.abs_normalizedChebyshevT_le_sqrt_two_div_pi
                (16 ^ (m + 1)) hp1
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hTm (by positivity)) (by positivity)
          _ = (∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1)) * B := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * B := by
            gcongr
            have hgeo : ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) =
                (1 / 2 : ℝ) * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
            rw [hgeo, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
            have : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ N := by
              ring
            linarith
          _ = B := one_mul B
      refine (eLpNorm_le_of_ae_bound haesm hae_B).trans_eq ?_
      rw [mul_comm, show (4 : ℝ≥0∞).toReal⁻¹ = (1 / 4 : ℝ) by norm_num]
    rw [memLp_iff]
    exact heLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ Set.univ)))
  have hcoeff : ∀ m : ℕ, bivarChebyshevCoeff g (16 ^ (m + 1), 0) = (1 / 2 : ℝ) ^ (m + 1) := by
    intro m
    have hinner_eq : ∀ x : Lp ℝ 2 (measureT.prod measureT),
        bivarChebyshevCoeff x (16 ^ (m + 1), 0) =
          inner ℝ (bivarChebyshevBasis (16 ^ (m + 1), 0)) x := fun x ↦ by
      rw [bivarChebyshevCoeff_def, bivarChebyshevBasis.repr_apply_apply]
    have hcont : Continuous (fun x : Lp ℝ 2 (measureT.prod measureT) ↦
        bivarChebyshevCoeff x (16 ^ (m + 1), 0)) := by
      simp_rw [hinner_eq]
      exact continuous_inner.comp (continuous_const.prodMk continuous_id)
    have hlim : Tendsto (fun N ↦ ∑ j ∈ Finset.range N,
        bivarChebyshevCoeff (f j) (16 ^ (m + 1), 0)) atTop
        (𝓝 (bivarChebyshevCoeff g (16 ^ (m + 1), 0))) := by
      have ht := (hcont.tendsto g).comp hg_has.tendsto_sum_nat
      refine ht.congr fun N ↦ ?_
      simp_rw [Function.comp_apply, hinner_eq, inner_sum]
    have hconst : ∀ N > m,
        ∑ j ∈ Finset.range N, bivarChebyshevCoeff (f j) (16 ^ (m + 1), 0) =
          (1 / 2 : ℝ) ^ (m + 1) := by
      intro N hN
      have hterm : ∀ j : ℕ, bivarChebyshevCoeff (f j) (16 ^ (m + 1), 0) =
          if j = m then (1 / 2 : ℝ) ^ (m + 1) else 0 := fun j ↦ by
        simp only [f, bivarChebyshevCoeff_smul, bivarChebyshevCoeff_basis, Prod.mk.injEq, and_true]
        by_cases hjm : j = m
        · subst hjm; simp
        · have hne : 16 ^ (j + 1) ≠ 16 ^ (m + 1) := fun h ↦
            hjm (by have := Nat.pow_right_injective (by norm_num : 1 < 16) h; omega)
          simp [hne, hjm]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hN)]
    exact tendsto_nhds_unique hlim (tendsto_atTop_of_eventually_const (i₀ := m + 1) hconst)
  have hinj : Function.Injective (fun m : ℕ ↦ (16 ^ (m + 1), 0)) := fun m₁ m₂ h ↦ by
    have := Nat.pow_right_injective (by norm_num : 1 < 16) (congrArg Prod.fst h)
    omega
  have hge : (∑' _ : ℕ, (1 : ℝ≥0∞)) ≤
      ∑' kl : ℕ × ℕ,
        ENNReal.ofReal (((max 1 kl.1 * max 1 kl.2 : ℕ) : ℝ) ^ (1 - 2 / (4 : ℝ)) *
          |bivarChebyshevCoeff g kl| ^ 2) := by
    have hval : ∀ m : ℕ,
        ENNReal.ofReal (((max 1 (16 ^ (m + 1)) * max 1 0 : ℕ) : ℝ) ^ (1 - 2 / (4 : ℝ)) *
          |bivarChebyshevCoeff g (16 ^ (m + 1), 0)| ^ 2) = 1 := fun m ↦ by
      rw [hcoeff m, max_eq_left zero_le_one,
        max_eq_right (Nat.one_le_pow _ _ (by norm_num : 0 < 16)), mul_one,
        abs_of_pos (by positivity)]
      have h16 : (((16 ^ (m + 1) : ℕ) : ℝ)) ^ (1 - 2 / (4 : ℝ)) *
          ((1 / 2 : ℝ) ^ (m + 1)) ^ 2 = 1 := by
        calc
          (((16 ^ (m + 1) : ℕ) : ℝ)) ^ (1 - 2 / (4 : ℝ)) * ((1 / 2 : ℝ) ^ (m + 1)) ^ 2 =
              Real.sqrt (((4 : ℝ) ^ (m + 1)) ^ 2) * ((1 / 2 : ℝ) ^ 2) ^ (m + 1) := by
            rw [show (1 - 2 / (4 : ℝ) : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow, Nat.cast_pow,
              show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (m + 1),
              pow_mul]
            congr 1
            rw [← pow_mul, mul_comm (m + 1) 2, pow_mul]
          _ = (4 : ℝ) ^ (m + 1) * (1 / 4 : ℝ) ^ (m + 1) := by
            rw [Real.sqrt_sq (by positivity)]; norm_num
          _ = (4 * (1 / 4 : ℝ)) ^ (m + 1) := (mul_pow _ _ _).symm
          _ = 1 := by norm_num
      rw [h16, ENNReal.ofReal_one]
    have hcomp := tsum_comp_le_tsum_of_injective hinj
      (fun kl : ℕ × ℕ ↦
        ENNReal.ofReal (((max 1 kl.1 * max 1 kl.2 : ℕ) : ℝ) ^ (1 - 2 / (4 : ℝ)) *
          |bivarChebyshevCoeff g kl| ^ 2))
    exact (tsum_congr fun m ↦ (hval m).symm).trans_le hcomp
  have htop : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  exact ⟨g, hg_memLp4, top_unique (htop ▸ hge)⟩

end PaperLib.MeasureTheory
