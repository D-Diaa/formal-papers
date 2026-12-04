module

public import PaperLib.Analysis.HarmonicAnalysis.WaveletSeries.DyadicPackingBase
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Data.Nat.Log

/-!
# Dyadic Packing $L^2$ Estimate and Quasi-Orthogonality

Sharp quasi-orthogonality for $L^2$ functions with geometric decay on nested measurable sets and
the logarithmic $L^2$ packing estimate for weighted sums of dyadic interval indicators, building on
and publicly re-exporting `PaperLib.Analysis.HarmonicAnalysis.WaveletSeries.DyadicPackingBase`.

## Main results

* `PaperLib.MeasureTheory.norm_sum_sq_le_three_add_two_sqrt_two_sum_norm_sq`,
  `PaperLib.MeasureTheory.norm_sum_sq_le_six_sum_norm_sq`,
  `PaperLib.MeasureTheory.exists_not_norm_sum_sq_le_three`: sharp quasi-orthogonality estimate
  with constant $3 + 2\sqrt{2} < 6$ and $N = 6$ counterexample to constant $3$.
* `PaperLib.MeasureTheory.norm_sum_indicator_dyadic_le`,
  `PaperLib.MeasureTheory.sqrt_integral_sq_sum_indicator_dyadic_le`,
  `PaperLib.MeasureTheory.eLpNorm_sum_indicator_dyadic_le`: logarithmic $L^2$ dyadic packing
  estimates.

## Implementation notes

The quasi-orthogonality bound for families supported on nested measurable sets with geometric
$L^2$-decay (`PaperLib.MeasureTheory.norm_sum_sq_le_six_sum_norm_sq`) holds with sharp constant
$3 + 2\sqrt{2} < 6$ rather than $3$, as witnessed by
`PaperLib.MeasureTheory.exists_not_norm_sum_sq_le_three`.

## References

* B. Kashin and A. Saakyan, *Orthogonal Series*, American Mathematical Society, 2005,
  DOI `10.1090/mmono/075`.
* José García-Cuerva and José Luis Rubio de Francia, *Weighted Norm Inequalities and Related
  Topics*, Elsevier, 1985, DOI `10.1016/s0304-0208(08)x7154-3`.
* P. Wojtaszczyk, *A Mathematical Introduction to Wavelets*, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511623790`.
* F. Nazarov, S. Treil, and A. Volberg, *The Bellman functions and two-weight inequalities for
  Haar multipliers*, J. Amer. Math. Soc. 12 (1999), no. 4, 909–928,
  DOI `10.1090/s0894-0347-99-00310-0`.
* Raphaël Salem, *A new proof of a theorem of Menchoff*, Duke Math. J. 8 (1941), no. 2,
  269–272, DOI `10.1215/s0012-7094-41-00820-7`.
-/

public section

open Set
open scoped BigOperators ENNReal

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### 6. Quasi-Orthogonality for Decaying Nested Supports -/

private lemma integrable_sq_of_memLp {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    Integrable (fun x ↦ g x ^ 2) volume := by
  have h := hg.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] using h

private lemma integrable_mul_of_memLp {g h : ℝ → ℝ}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    Integrable (fun x ↦ g x * h x) volume := by
  refine (((integrable_sq_of_memLp hg).add (integrable_sq_of_memLp hh)).div_const 2).mono'
    (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|g x| - |h x|), sq_abs (g x), sq_abs (h x)]

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, Integrable (F i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [h1]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, Integrable (F i) volume) :
    ∫ x, ∑ i ∈ s, F i x = ∑ i ∈ s, ∫ x, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hF a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma abs_setIntegral_mul_le_sqrt {g h : ℝ → ℝ}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) (s : Set ℝ) :
    |∫ x in s, g x * h x| ≤ Real.sqrt (∫ x in s, g x ^ 2) * Real.sqrt (∫ x in s, h x ^ 2) := by
  have hg2 := (integrable_sq_of_memLp hg).integrableOn (s := s)
  have hh2 := (integrable_sq_of_memLp hh).integrableOn (s := s)
  have hgh := (integrable_mul_of_memLp hg hh).integrableOn (s := s)
  set G := ∫ x in s, g x ^ 2
  set H := ∫ x in s, h x ^ 2
  set I := ∫ x in s, g x * h x
  have hG0 : 0 ≤ G := setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hH0 : 0 ≤ H := setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * G - 2 * t * I + H := fun t ↦ by
    have hnonneg : 0 ≤ ∫ x in s, (t * g x - h x) ^ 2 :=
      setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    have h1 : (fun x ↦ (t * g x - h x) ^ 2) =
        fun x ↦ (t ^ 2 * g x ^ 2 - 2 * t * (g x * h x)) + h x ^ 2 := by
      ext x; ring
    have h2 : ∫ x in s, (t ^ 2 * g x ^ 2 - 2 * t * (g x * h x)) + h x ^ 2 =
        (∫ x in s, t ^ 2 * g x ^ 2 - 2 * t * (g x * h x)) + ∫ x in s, h x ^ 2 :=
      integral_add ((hg2.const_mul _).sub (hgh.const_mul _)) hh2
    have h3 : ∫ x in s, t ^ 2 * g x ^ 2 - 2 * t * (g x * h x) = t ^ 2 * G - 2 * t * I := by
      rw [integral_sub (hg2.const_mul _) (hgh.const_mul _), integral_const_mul,
        integral_const_mul]
    rw [h1, h2, h3] at hnonneg
    exact hnonneg
  have hsq : I ^ 2 ≤ G * H := by
    rcases eq_or_lt_of_le hG0 with hGeq | hGpos
    · have hI0 : I = 0 := by
        by_contra hIne
        have hbad := hquad ((H + 1) / (2 * I))
        rw [← hGeq, mul_zero, zero_sub, show 2 * ((H + 1) / (2 * I)) * I = H + 1 by
          field_simp] at hbad
        linarith
      rw [hI0, zero_pow two_ne_zero]; exact mul_nonneg hG0 hH0
    · have h := hquad (I / G)
      have hmul : 0 ≤ G * ((I / G) ^ 2 * G - 2 * (I / G) * I + H) :=
        mul_nonneg hGpos.le h
      have hid : G * ((I / G) ^ 2 * G - 2 * (I / G) * I + H) = G * H - I ^ 2 := by
        field_simp; ring
      linarith
  rw [← Real.sqrt_sq (abs_nonneg I), sq_abs, ← Real.sqrt_mul hG0]
  exact Real.sqrt_le_sqrt hsq

private lemma geom_sum_sqrt_half_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (Real.sqrt (1 / 2)) ^ d ≤ Real.sqrt 2 + 1 := by
  set r : ℝ := Real.sqrt (1 / 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_lt : r < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  have htel : (1 - r) * ∑ d ∈ Finset.Icc 1 N, r ^ d = r - r ^ (N + 1) := by
    have hsum : ∑ d ∈ Finset.Icc 1 N, (r ^ d - r ^ (d + 1)) = r - r ^ (N + 1) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]; ring
    rw [Finset.mul_sum, ← hsum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  have hle_r : (∑ d ∈ Finset.Icc 1 N, r ^ d) * (1 - r) ≤ r := by
    rw [mul_comm, htel]; linarith [pow_nonneg hr_pos.le (N + 1)]
  have hid : (Real.sqrt 2 + 1) * (1 - r) = r := by
    have hr2 : Real.sqrt 2 * r = 1 := by
      rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one]
    have h2r : 2 * r = Real.sqrt 2 := by
      calc 2 * r = (Real.sqrt 2 * Real.sqrt 2) * r := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = Real.sqrt 2 * (Real.sqrt 2 * r) := by ring
        _ = Real.sqrt 2 := by rw [hr2, mul_one]
    linarith [mul_sub (Real.sqrt 2 + 1) 1 r]
  exact le_of_mul_le_mul_right (hle_r.trans_eq hid.symm) h1r

/-- Sharp quasi-orthogonality inequality with constant $3 + 2\sqrt{2}$ for functions supported on
nested sets with geometric $L^2$-decay. -/
theorem norm_sum_sq_le_three_add_two_sqrt_two_sum_norm_sq {N : ℕ}
    (E : Fin N → Set ℝ) (f : Fin N → ℝ → ℝ)
    (hf_mem : ∀ k : Fin N, MemLp (f k) 2 volume)
    (hf_supp : ∀ k : Fin N, ∀ x ∉ E k, f k x = 0)
    (hf_decay : ∀ (k : Fin N) (m : ℕ) (hm : m + 1 < N), k.1 ≤ m →
      ∫ x in E ⟨m + 1, hm⟩, (f k x) ^ 2 ≤
        (1 / 2 : ℝ) * ∫ x in E ⟨m, Nat.lt_of_succ_lt hm⟩, (f k x) ^ 2) :
    ∫ x, (∑ k : Fin N, f k x) ^ 2 ≤ (3 + 2 * Real.sqrt 2) * ∑ k : Fin N, ∫ x, (f k x) ^ 2 := by
  let r : ℝ := Real.sqrt (1 / 2)
  let a : Fin N → ℝ := fun k ↦ Real.sqrt (∫ x, (f k x) ^ 2)
  have hnorm_eq : ∀ k : Fin N, ∫ x in E k, (f k x) ^ 2 = ∫ x, (f k x) ^ 2 := fun k ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hf_supp k x hx]; ring
  have hdecay_iter : ∀ (k m : Fin N), k ≤ m →
      ∫ x in E m, (f k x) ^ 2 ≤ (1 / 2 : ℝ) ^ (m.1 - k.1) * ∫ x, (f k x) ^ 2 := by
    intro k m hkm
    have hstep : ∀ d : ℕ, ∀ (hd : k.1 + d < N),
        ∫ x in E ⟨k.1 + d, hd⟩, (f k x) ^ 2 ≤ (1 / 2 : ℝ) ^ d * ∫ x, (f k x) ^ 2 := by
      intro d hd
      induction d with
      | zero => simp only [Nat.add_zero, pow_zero, one_mul, Fin.eta]; exact (hnorm_eq k).le
      | succ d ih =>
        have hdk := hf_decay k (k.1 + d) hd (Nat.le_add_right _ _)
        have ih' := ih (Nat.lt_of_succ_lt hd)
        calc ∫ x in E ⟨k.1 + (d + 1), hd⟩, (f k x) ^ 2
            ≤ (1 / 2 : ℝ) * ∫ x in E ⟨k.1 + d, Nat.lt_of_succ_lt hd⟩, (f k x) ^ 2 := hdk
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ d * ∫ x, (f k x) ^ 2) :=
              mul_le_mul_of_nonneg_left ih' (by norm_num)
          _ = (1 / 2 : ℝ) ^ (d + 1) * ∫ x, (f k x) ^ 2 := by rw [pow_succ']; ring
    have hkm' : k.1 ≤ m.1 := hkm
    convert hstep (m.1 - k.1) (by omega)
    exact (Nat.add_sub_of_le hkm').symm
  have hcross_le : ∀ k m : Fin N,
      ∫ x, f k x * f m x ≤ r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) * (a k * a m) := by
    have hle_case : ∀ k m : Fin N, k ≤ m →
        ∫ x, f k x * f m x ≤ r ^ (m.1 - k.1) * (a k * a m) := by
      intro k m hkm
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hf_supp m x hx, mul_zero]]
      refine (le_abs_self _).trans
        ((abs_setIntegral_mul_le_sqrt (hf_mem k) (hf_mem m) (E m)).trans ?_)
      have hk_sq : Real.sqrt (∫ x in E m, (f k x) ^ 2) ≤ r ^ (m.1 - k.1) * a k := by
        have h1 := Real.sqrt_le_sqrt (hdecay_iter k m hkm)
        have hsqrt_pow : Real.sqrt ((1 / 2 : ℝ) ^ (m.1 - k.1)) = r ^ (m.1 - k.1) := by
          rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _), ← pow_mul, mul_comm _ 2,
            pow_mul, Real.sq_sqrt (by norm_num)]
        rwa [Real.sqrt_mul (pow_nonneg (by norm_num) _), hsqrt_pow] at h1
      rw [hnorm_eq m]
      exact (mul_le_mul_of_nonneg_right hk_sq (Real.sqrt_nonneg _)).trans_eq (by ring)
    intro k m
    rcases le_total k m with hkm | hmk
    · rw [show Int.natAbs ((m : ℤ) - (k : ℤ)) = m.1 - k.1 by omega]
      exact hle_case k m hkm
    · rw [show Int.natAbs ((m : ℤ) - (k : ℤ)) = k.1 - m.1 by omega,
        show (fun x ↦ f k x * f m x) = fun x ↦ f m x * f k x by ext x; ring,
        mul_comm (a k) (a m)]
      exact hle_case m k hmk
  have hexp : ∫ x, (∑ k : Fin N, f k x) ^ 2 =
      ∑ k : Fin N, ∑ m : Fin N, ∫ x, f k x * f m x := by
    have hfun : (fun x ↦ (∑ k : Fin N, f k x) ^ 2) =
        fun x ↦ ∑ k : Fin N, ∑ m : Fin N, f k x * f m x := by
      ext x; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    rw [hfun, integral_finset_sum_real _ _ fun k _ ↦
      integrable_finset_sum_real _ _ fun m _ ↦ integrable_mul_of_memLp (hf_mem k) (hf_mem m)]
    exact Finset.sum_congr rfl fun k _ ↦
      integral_finset_sum_real _ _ fun m _ ↦ integrable_mul_of_memLp (hf_mem k) (hf_mem m)
  have hrow_sum : ∀ k : Fin N,
      ∑ m : Fin N, r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) ≤ 3 + 2 * Real.sqrt 2 := by
    intro k
    have h1 : ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k),
        r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) ≤ ∑ d ∈ Finset.Icc 1 N, r ^ d := by
      have himg : ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), r ^ (k.1 - m.1) =
          ∑ d ∈ (Finset.univ.filter (fun m : Fin N ↦ m < k)).image (fun m ↦ k.1 - m.1), r ^ d := by
        symm
        refine Finset.sum_image fun m₁ hm₁ m₂ hm₂ heq ↦ ?_
        rw [Finset.coe_filter] at hm₁ hm₂
        have hlt1 : m₁.1 < k.1 := hm₁.2
        have hlt2 : m₂.1 < k.1 := hm₂.2
        exact Fin.ext (by omega)
      have hcongr : ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k),
          r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), r ^ (k.1 - m.1) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hlt : m.1 < k.1 := (Finset.mem_filter.mp hm).2
        rw [show Int.natAbs ((m : ℤ) - (k : ℤ)) = k.1 - m.1 by omega]
      rw [hcongr, himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro d hd
      rw [Finset.mem_image] at hd
      obtain ⟨m, hm, rfl⟩ := hd
      have hlt : m.1 < k.1 := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_Icc]; omega
    have h2 : ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ k < m),
        r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) ≤ ∑ d ∈ Finset.Icc 1 N, r ^ d := by
      have himg : ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ k < m), r ^ (m.1 - k.1) =
          ∑ d ∈ (Finset.univ.filter (fun m : Fin N ↦ k < m)).image (fun m ↦ m.1 - k.1), r ^ d := by
        symm
        refine Finset.sum_image fun m₁ hm₁ m₂ hm₂ heq ↦ ?_
        rw [Finset.coe_filter] at hm₁ hm₂
        have hlt1 : k.1 < m₁.1 := hm₁.2
        have hlt2 : k.1 < m₂.1 := hm₂.2
        exact Fin.ext (by omega)
      have hcongr : ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ k < m),
          r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ k < m), r ^ (m.1 - k.1) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hlt : k.1 < m.1 := (Finset.mem_filter.mp hm).2
        rw [show Int.natAbs ((m : ℤ) - (k : ℤ)) = m.1 - k.1 by omega]
      rw [hcongr, himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro d hd
      rw [Finset.mem_image] at hd
      obtain ⟨m, hm, rfl⟩ := hd
      have hlt : k.1 < m.1 := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_Icc]; omega
    have hpart : ∑ m : Fin N, r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) =
        1 + ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k),
          r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) +
        ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ k < m),
          r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hself : r ^ (Int.natAbs ((k : ℤ) - (k : ℤ))) = 1 := by simp
      rw [hself]
      have heq_f : Finset.univ.erase k =
          Finset.univ.filter (fun m : Fin N ↦ m < k) ∪
            Finset.univ.filter (fun m : Fin N ↦ k < m) := by
        ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_lt_or_gt
      have hdisj_f : Disjoint (Finset.univ.filter (fun m : Fin N ↦ m < k))
          (Finset.univ.filter (fun m : Fin N ↦ k < m)) := by
        rw [Finset.disjoint_left]; intro m hm1 hm2
        simp only [Finset.mem_filter] at hm1 hm2; exact (hm1.2.trans hm2.2).false
      rw [heq_f, Finset.sum_union hdisj_f]; ring
    linarith [geom_sum_sqrt_half_le N]
  have ha_sq : ∀ k : Fin N, a k ^ 2 = ∫ x, (f k x) ^ 2 := fun k ↦
    Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)
  calc ∫ x, (∑ k : Fin N, f k x) ^ 2
      = ∑ k : Fin N, ∑ m : Fin N, ∫ x, f k x * f m x := hexp
    _ ≤ ∑ k : Fin N, ∑ m : Fin N, r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) * (a k * a m) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ hcross_le k m
    _ ≤ ∑ k : Fin N, ∑ m : Fin N,
          r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) * ((a k ^ 2 + a m ^ 2) / 2) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [sq_nonneg (a k - a m)]
    _ = ∑ k : Fin N, a k ^ 2 * ∑ m : Fin N, r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) := by
        simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
        have hsym : ∑ k : Fin N, ∑ m : Fin N, r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) * a m ^ 2 =
            ∑ k : Fin N, ∑ m : Fin N, r ^ (Int.natAbs ((m : ℤ) - (k : ℤ))) * a k ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show Int.natAbs ((k : ℤ) - (m : ℤ)) = Int.natAbs ((m : ℤ) - (k : ℤ)) by omega]
        rw [hsym, ← two_mul, mul_div_cancel_left₀ _ (by norm_num)]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, mul_comm]
    _ ≤ ∑ k : Fin N, a k ^ 2 * (3 + 2 * Real.sqrt 2) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hrow_sum k) (sq_nonneg _)
    _ = (3 + 2 * Real.sqrt 2) * ∑ k : Fin N, ∫ x, (f k x) ^ 2 := by
        rw [← Finset.sum_mul, mul_comm]
        exact congrArg ((3 + 2 * Real.sqrt 2) * ·)
          (Finset.sum_congr rfl fun k _ ↦ ha_sq k)

/-- **Repaired quasi-orthogonality with constant `6`**: Under nested supports with factor-`1/2`
$L^2$-decay, `∫ (∑ f k)^2 ≤ 6 * ∑ ∫ (f k)^2`. -/
theorem norm_sum_sq_le_six_sum_norm_sq {N : ℕ}
    (E : Fin N → Set ℝ) (f : Fin N → ℝ → ℝ)
    (hf_mem : ∀ k : Fin N, MemLp (f k) 2 volume)
    (hf_supp : ∀ k : Fin N, ∀ x ∉ E k, f k x = 0)
    (hf_decay : ∀ (k : Fin N) (m : ℕ) (hm : m + 1 < N), k.1 ≤ m →
      ∫ x in E ⟨m + 1, hm⟩, (f k x) ^ 2 ≤
        (1 / 2 : ℝ) * ∫ x in E ⟨m, Nat.lt_of_succ_lt hm⟩, (f k x) ^ 2) :
    ∫ x, (∑ k : Fin N, f k x) ^ 2 ≤ 6 * ∑ k : Fin N, ∫ x, (f k x) ^ 2 := by
  have h3 : 3 + 2 * Real.sqrt 2 ≤ 6 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [(abs_le_of_sq_le_sq' hsq (by norm_num)).2]
  have hsum0 : 0 ≤ ∑ k : Fin N, ∫ x, (f k x) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  exact (norm_sum_sq_le_three_add_two_sqrt_two_sum_norm_sq E f hf_mem hf_supp
    hf_decay).trans (mul_le_mul_of_nonneg_right h3 hsum0)

/-- Sharpness counterexample for `N = 6`: constant `3` fails in `L3`. -/
theorem exists_not_norm_sum_sq_le_three :
    ∃ (N : ℕ) (E : Fin N → Set ℝ) (f : Fin N → ℝ → ℝ),
      (∀ ⦃k m : Fin N⦄, k ≤ m → E m ⊆ E k) ∧
      (∀ k : Fin N, MeasurableSet (E k)) ∧
      (∀ k : Fin N, MemLp (f k) 2 volume) ∧
      (∀ k : Fin N, ∀ x ∉ E k, f k x = 0) ∧
      (∀ (k : Fin N) (m : ℕ) (hm : m + 1 < N), k.1 ≤ m →
        ∫ x in E ⟨m + 1, hm⟩, (f k x) ^ 2 ≤
          (1 / 2 : ℝ) * ∫ x in E ⟨m, Nat.lt_of_succ_lt hm⟩, (f k x) ^ 2) ∧
      ¬ (∫ x, (∑ k : Fin N, f k x) ^ 2 ≤ 3 * ∑ k : Fin N, ∫ x, (f k x) ^ 2) := by
  let E : Fin 6 → Set ℝ := fun k ↦ Set.Ico 0 ((2 : ℝ) ^ (-(k.1 : ℤ)))
  let f : Fin 6 → ℝ → ℝ := fun k x ↦ (E k).indicator (fun _ ↦ (Real.sqrt 2) ^ k.1) x
  have hE_anti : ∀ ⦃k m : Fin 6⦄, k ≤ m → E m ⊆ E k := fun k m hkm x hx ↦
    ⟨hx.1, hx.2.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
  have hE_meas : ∀ k : Fin 6, MeasurableSet (E k) := fun k ↦ measurableSet_Ico
  have hE_vol : ∀ k : Fin 6, volume (E k) = ENNReal.ofReal ((2 : ℝ) ^ (-(k.1 : ℤ))) := fun k ↦ by
    rw [Real.volume_Ico, sub_zero]
  have hf_mem : ∀ k : Fin 6, MemLp (f k) 2 volume := fun k ↦ by
    refine memLp_indicator_const 2 (hE_meas k).nullMeasurableSet ((Real.sqrt 2) ^ k.1) ?_
    right; rw [hE_vol]; exact ENNReal.ofReal_ne_top
  have hf_supp : ∀ k : Fin 6, ∀ x ∉ E k, f k x = 0 := fun k x hx ↦
    Set.indicator_of_notMem hx _
  have hset_int : ∀ (k m : Fin 6), k ≤ m →
      ∫ x in E m, (f k x) ^ 2 = (2 : ℝ) ^ k.1 * (2 : ℝ) ^ (-(m.1 : ℤ)) := by
    intro k m hkm
    have hcongr : Set.EqOn (fun x ↦ (f k x) ^ 2) (fun _ ↦ (2 : ℝ) ^ k.1) (E m) := by
      intro x hx; dsimp only [f]
      rw [Set.indicator_of_mem (hE_anti hkm hx), ← pow_mul, mul_comm k.1 2, pow_mul,
        Real.sq_sqrt (by norm_num)]
    rw [setIntegral_congr_fun (hE_meas m) hcongr, setIntegral_const, smul_eq_mul,
      measureReal_def, hE_vol, ENNReal.toReal_ofReal (zpow_nonneg zero_le_two _), mul_comm]
  have hf_decay : ∀ (k : Fin 6) (m : ℕ) (hm : m + 1 < 6), k.1 ≤ m →
      ∫ x in E ⟨m + 1, hm⟩, (f k x) ^ 2 ≤
        (1 / 2 : ℝ) * ∫ x in E ⟨m, Nat.lt_of_succ_lt hm⟩, (f k x) ^ 2 := by
    intro k m hm hkm
    rw [hset_int k ⟨m + 1, hm⟩ (Fin.mk_le_mk.mpr (by omega)),
      hset_int k ⟨m, Nat.lt_of_succ_lt hm⟩ (Fin.mk_le_mk.mpr hkm)]
    have hz : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one, show -((m : ℤ) + 1) = -(m : ℤ) - 1 by ring,
        zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    rw [hz]; ring_nf; exact le_rfl
  refine ⟨6, E, f, hE_anti, hE_meas, hf_mem, hf_supp, hf_decay, ?_⟩
  have hnorm_one : ∀ k : Fin 6, ∫ x, (f k x) ^ 2 = 1 := fun k ↦ by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hf_supp k x hx]; ring,
      hset_int k k le_rfl, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  have hsum_rhs : 3 * ∑ k : Fin 6, ∫ x, (f k x) ^ 2 = 18 := by
    simp_rw [hnorm_one]; norm_num
  have hcross : ∀ k m : Fin 6, k ≤ m →
      ∫ x, f k x * f m x = (Real.sqrt 2) ^ (k.1 + m.1) * (2 : ℝ) ^ (-(m.1 : ℤ)) := by
    intro k m hkm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hf_supp m x hx, mul_zero]]
    have hcongr : Set.EqOn (fun x ↦ f k x * f m x)
        (fun _ ↦ (Real.sqrt 2) ^ (k.1 + m.1)) (E m) := by
      intro x hx; dsimp only [f]
      rw [Set.indicator_of_mem (hE_anti hkm hx), Set.indicator_of_mem hx, pow_add]
    rw [setIntegral_congr_fun (hE_meas m) hcongr, setIntegral_const, smul_eq_mul,
      measureReal_def, hE_vol, ENNReal.toReal_ofReal (zpow_nonneg zero_le_two _), mul_comm]
  have hcross_symm : ∀ k m : Fin 6,
      ∫ x, f k x * f m x =
        if k ≤ m then (Real.sqrt 2) ^ (k.1 + m.1) * (2 : ℝ) ^ (-(m.1 : ℤ))
        else (Real.sqrt 2) ^ (m.1 + k.1) * (2 : ℝ) ^ (-(k.1 : ℤ)) := by
    intro k m
    split_ifs with hkm
    · exact hcross k m hkm
    · rw [show (fun x ↦ f k x * f m x) = fun x ↦ f m x * f k x by ext x; ring]
      exact hcross m k (le_of_not_ge hkm)
  have hexp : ∫ x, (∑ k : Fin 6, f k x) ^ 2 =
      ∑ k : Fin 6, ∑ m : Fin 6, ∫ x, f k x * f m x := by
    have hfun : (fun x ↦ (∑ k : Fin 6, f k x) ^ 2) =
        fun x ↦ ∑ k : Fin 6, ∑ m : Fin 6, f k x * f m x := by
      ext x; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    rw [hfun, integral_finset_sum_real _ _ fun k _ ↦
      integrable_finset_sum_real _ _ fun m _ ↦ integrable_mul_of_memLp (hf_mem k) (hf_mem m)]
    exact Finset.sum_congr rfl fun k _ ↦
      integral_finset_sum_real _ _ fun m _ ↦ integrable_mul_of_memLp (hf_mem k) (hf_mem m)
  rw [hexp, hsum_rhs]
  simp_rw [hcross_symm]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt_sqrt : (1.1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.1)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hval : ∑ k : Fin 6, ∑ m : Fin 6,
      (if k ≤ m then (Real.sqrt 2) ^ (k.1 + m.1) * (2 : ℝ) ^ (-(m.1 : ℤ))
      else (Real.sqrt 2) ^ (m.1 + k.1) * (2 : ℝ) ^ (-(k.1 : ℤ))) =
      11 + (27 / 4) * Real.sqrt 2 := by
    have heven (j : ℕ) : (Real.sqrt 2) ^ (2 * j) = 2 ^ j := by rw [pow_mul, hsq2]
    have hodd (j : ℕ) : (Real.sqrt 2) ^ (2 * j + 1) = 2 ^ j * Real.sqrt 2 := by
      rw [pow_succ, heven]
    have hp2 : (Real.sqrt 2) ^ 2 = 2 := hsq2
    have hp3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by simpa using hodd 1
    have hp4 : (Real.sqrt 2) ^ 4 = 4 := by rw [heven 2]; norm_num
    have hp5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [hodd 2]; norm_num
    have hp6 : (Real.sqrt 2) ^ 6 = 8 := by rw [heven 3]; norm_num
    have hp7 : (Real.sqrt 2) ^ 7 = 8 * Real.sqrt 2 := by rw [hodd 3]; norm_num
    have hp8 : (Real.sqrt 2) ^ 8 = 16 := by rw [heven 4]; norm_num
    have hp9 : (Real.sqrt 2) ^ 9 = 16 * Real.sqrt 2 := by rw [hodd 4]; norm_num
    have hp10 : (Real.sqrt 2) ^ 10 = 32 := by rw [heven 5]; norm_num
    simp only [Fin.sum_univ_six, Fin.isValue]
    norm_num [hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10]
    ring
  rw [hval]
  linarith

/-! ### 7. Logarithmic $L^2$ Dyadic Packing Estimate -/

private lemma memLp_finset_sum_real {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, MemLp (F i) 2 volume) :
    MemLp (fun x ↦ ∑ i ∈ s, F i x) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [h1]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma indicator_const_eq_mul_indicator_one (s : Set ℝ) (a x : ℝ) :
    s.indicator (fun _ ↦ a) x = a * s.indicator (1 : ℝ → ℝ) x := by
  by_cases hx : x ∈ s <;> simp [hx]

private lemma integrable_mul_indicator_oneBasedDyadicIco (p : ℤ × ℤ) (a : ℝ) :
    Integrable (fun x ↦ a * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x) volume := by
  have hind : Integrable ((oneBasedDyadicIco p.1 p.2).indicator (fun _ ↦ a)) volume := by
    rw [integrable_indicator_iff (measurableSet_oneBasedDyadicIco p.1 p.2)]
    exact integrableOn_const (by rw [volume_oneBasedDyadicIco]; exact ENNReal.ofReal_ne_top)
  convert hind using 1
  ext x; exact (indicator_const_eq_mul_indicator_one _ _ x).symm

private lemma norm_sum_indicator_dyadic_le_of_le_two_pow {n : ℕ} (hn : 2 ≤ n)
    (U : Finset (ℤ × ℤ)) (hcard : U.card ≤ 2 ^ n) (c : (ℤ × ℤ) → ℝ) :
    ∫ x, (∑ p ∈ U, c p * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x) ^ 2 ≤
      24 * (n : ℝ) * ∑ p ∈ U, (c p) ^ 2 * volume.real (oneBasedDyadicIco p.1 p.2) := by
  classical
  obtain ⟨L, U_, _, _, hU_disj, hU_union, hU_ref, hU_bd, hU_sat, _, _⟩ :=
    exists_dyadic_layered_decomp (by omega : 1 ≤ n) U hcard
  let f : Fin L → ℝ → ℝ :=
    fun k x ↦ ∑ p ∈ U_ k, c p * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x
  let E : Fin L → Set ℝ := fun k ↦ {x : ℝ | dyadicSum (U_ k) x ≠ 0}
  have hsum_f : ∀ x,
      (∑ p ∈ U, c p * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x) =
        ∑ k : Fin L, f k x := by
    intro x
    rw [← hU_union, Finset.sum_biUnion fun i _ j _ hij ↦ hU_disj i j hij]
  have hE_meas : ∀ k : Fin L, MeasurableSet (E k) := fun k ↦
    (measurable_dyadicSum (U_ k)) (measurableSet_singleton 0).compl
  have hE_anti : ∀ ⦃k m : Fin L⦄, k ≤ m → E m ⊆ E k := by
    intro k m hkm x hx
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact hx
    · change dyadicSum (U_ m) x ≠ 0 at hx
      rw [dyadicSum_def, Finset.card_ne_zero, Finset.filter_nonempty_iff] at hx
      obtain ⟨p, hp, hxp⟩ := hx
      change dyadicSum (U_ k) x ≠ 0
      rw [hU_sat k m hlt p hp x hxp]
      omega
  have hterm_mem : ∀ p : ℤ × ℤ,
      MemLp (fun x ↦ c p * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x) 2 volume := by
    intro p
    have hind : MemLp ((oneBasedDyadicIco p.1 p.2).indicator (fun _ ↦ c p)) 2 volume := by
      refine memLp_indicator_const 2 (measurableSet_oneBasedDyadicIco p.1 p.2).nullMeasurableSet
        (c p) (Or.inr ?_)
      rw [volume_oneBasedDyadicIco]; exact ENNReal.ofReal_ne_top
    convert hind using 1
    ext x; exact (indicator_const_eq_mul_indicator_one _ _ x).symm
  have hf_mem : ∀ k : Fin L, MemLp (f k) 2 volume := fun k ↦
    memLp_finset_sum_real (U_ k) _ fun p _ ↦ hterm_mem p
  have hf_supp : ∀ k : Fin L, ∀ x ∉ E k, f k x = 0 := by
    intro k x hx
    change ¬ dyadicSum (U_ k) x ≠ 0 at hx
    push Not at hx
    rw [dyadicSum_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hx
    exact Finset.sum_eq_zero fun p hp ↦ by
      rw [Set.indicator_of_notMem (hx hp), mul_zero]
  have hf_L2_le : ∀ k : Fin L, ∫ x, (f k x) ^ 2 ≤
      2 * (n : ℝ) * ∑ p ∈ U_ k, (c p) ^ 2 * volume.real (oneBasedDyadicIco p.1 p.2) := by
    intro k
    have hpt : ∀ x : ℝ, (f k x) ^ 2 ≤ (2 * (n : ℝ)) *
        ∑ p ∈ U_ k, (c p) ^ 2 * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x := by
      intro x
      let S := (U_ k).filter (fun p ↦ x ∈ oneBasedDyadicIco p.1 p.2)
      have hfx : f k x = ∑ p ∈ S, c p := by
        dsimp only [f, S]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hx : x ∈ oneBasedDyadicIco p.1 p.2 <;> simp [hx]
      have hrhs : ∑ p ∈ U_ k, (c p) ^ 2 * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x =
          ∑ p ∈ S, (c p) ^ 2 := by
        dsimp only [S]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hx : x ∈ oneBasedDyadicIco p.1 p.2 <;> simp [hx]
      rw [hfx, hrhs]
      have hcs : (∑ p ∈ S, 1 * c p) ^ 2 ≤ (∑ _p ∈ S, (1 : ℝ) ^ 2) * ∑ p ∈ S, (c p) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) c
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hScard : (S.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hU_bd k x
      exact hcs.trans (mul_le_mul_of_nonneg_right hScard
        (Finset.sum_nonneg fun p _ ↦ sq_nonneg _))
    have hint_rhs : Integrable (fun x ↦ (2 * (n : ℝ)) *
        ∑ p ∈ U_ k, (c p) ^ 2 * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x) volume :=
      Integrable.const_mul (integrable_finset_sum_real _ _ fun p _ ↦
        integrable_mul_indicator_oneBasedDyadicIco p ((c p) ^ 2)) _
    have hint_lhs : Integrable (fun x ↦ (f k x) ^ 2) volume := integrable_sq_of_memLp (hf_mem k)
    calc ∫ x, (f k x) ^ 2
        ≤ ∫ x, (2 * (n : ℝ)) * ∑ p ∈ U_ k,
            (c p) ^ 2 * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x :=
          integral_mono hint_lhs hint_rhs hpt
      _ = 2 * (n : ℝ) * ∑ p ∈ U_ k, ∫ x,
            (c p) ^ 2 * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x := by
          rw [integral_const_mul, integral_finset_sum_real _ _ fun p _ ↦
            integrable_mul_indicator_oneBasedDyadicIco p ((c p) ^ 2)]
      _ = 2 * (n : ℝ) * ∑ p ∈ U_ k, (c p) ^ 2 * volume.real (oneBasedDyadicIco p.1 p.2) := by
          congr 1
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have heq : (fun x ↦ (c p) ^ 2 * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x) =
              (oneBasedDyadicIco p.1 p.2).indicator (fun _ ↦ (c p) ^ 2) := by
            ext x; exact (indicator_const_eq_mul_indicator_one _ _ x).symm
          rw [heq, integral_indicator (measurableSet_oneBasedDyadicIco p.1 p.2),
            setIntegral_const, smul_eq_mul, mul_comm]
  have hf_decay2 : ∀ (k : Fin L) (m : ℕ) (hm : m + 2 < L), k.1 ≤ m →
      ∫ x in E ⟨m + 2, hm⟩, (f k x) ^ 2 ≤
        (1 / 2 : ℝ) * ∫ x in E ⟨m + 1, by omega⟩, (f k x) ^ 2 := by
    intro k m hm hkm
    let km : Fin L := ⟨m, by omega⟩
    let km1 : Fin L := ⟨m + 1, by omega⟩
    let km2 : Fin L := ⟨m + 2, hm⟩
    let D := dminFinset (U_ km)
    have hD_disj : (D : Set (ℤ × ℤ)).PairwiseDisjoint (fun J ↦ oneBasedDyadicIco J.1 J.2) :=
      pairwiseDisjoint_dminFinset (U_ km)
    have hE1_cov : E km1 ⊆ ⋃ J ∈ D, oneBasedDyadicIco J.1 J.2 := by
      intro x hx
      change dyadicSum (U_ km1) x ≠ 0 at hx
      rw [dyadicSum_def, Finset.card_ne_zero, Finset.filter_nonempty_iff] at hx
      obtain ⟨p, hp, hxp⟩ := hx
      obtain ⟨J, hJD, hpJ⟩ := hU_ref km km1 (by simp [km, km1]) p hp
      exact Set.mem_biUnion hJD (hpJ hxp)
    have hE2_sub : E km2 ⊆ E km1 := hE_anti (by simp [km1, km2])
    have hconst_J : ∀ J ∈ D, ∃ a_J : ℝ, ∀ x ∈ oneBasedDyadicIco J.1 J.2, f k x = a_J := by
      intro J hJD
      have hJ_or : ∀ p ∈ U_ k, oneBasedDyadicIco J.1 J.2 ⊆ oneBasedDyadicIco p.1 p.2 ∨
          Disjoint (oneBasedDyadicIco J.1 J.2) (oneBasedDyadicIco p.1 p.2) := by
        intro p hp
        rcases eq_or_lt_of_le hkm with hkeq | hklt
        · have hk_eq : k = km := Fin.ext hkeq
          rw [hk_eq] at hp
          rcases oneBasedDyadicIco_nested_or_disjoint J p with h1 | h2 | hdisj
          · exact Or.inl h1
          · exact Or.inl ((mem_dminFinset.mp hJD).2 p hp h2 ▸ Subset.rfl)
          · exact Or.inr hdisj
        · have hklt' : k < km := hklt
          obtain ⟨J', hJ'D, hJJ'⟩ := hU_ref k km hklt' J (dminFinset_subset (U_ km) hJD)
          rcases oneBasedDyadicIco_nested_or_disjoint J' p with h1 | h2 | hdisj
          · exact Or.inl (hJJ'.trans h1)
          · exact Or.inl (hJJ'.trans ((mem_dminFinset.mp hJ'D).2 p hp h2 ▸ Subset.rfl))
          · exact Or.inr (hdisj.mono_left hJJ')
      refine ⟨∑ p ∈ (U_ k).filter (fun p ↦ oneBasedDyadicIco J.1 J.2 ⊆ oneBasedDyadicIco p.1 p.2),
        c p, fun x hxJ ↦ ?_⟩
      dsimp only [f]
      rw [← Finset.sum_filter_add_sum_filter_not (U_ k)
        (fun p ↦ oneBasedDyadicIco J.1 J.2 ⊆ oneBasedDyadicIco p.1 p.2)]
      have hzero : ∑ p ∈ (U_ k).filter
          (fun p ↦ ¬ oneBasedDyadicIco J.1 J.2 ⊆ oneBasedDyadicIco p.1 p.2),
          c p * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_filter] at hp
        rcases hJ_or p hp.1 with hsub | hdisj
        · exact (hp.2 hsub).elim
        · rw [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hxJ), mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Set.indicator_of_mem ((Finset.mem_filter.mp hp).2 hxJ), Pi.one_apply, mul_one]
    have hE_decay_J : ∀ J ∈ D,
        volume.real (E km2 ∩ oneBasedDyadicIco J.1 J.2) ≤
          (1 / 2 : ℝ) * volume.real (E km1 ∩ oneBasedDyadicIco J.1 J.2) := by
      intro J hJD
      let V_J := (U_ km1).filter (fun p ↦ oneBasedDyadicIco p.1 p.2 ⊆ oneBasedDyadicIco J.1 J.2)
      have hVJ_sub : V_J ⊆ U := (Finset.filter_subset _ _).trans
        (hU_union ▸ Finset.subset_biUnion_of_mem U_ (Finset.mem_univ km1))
      have hVJ_card : V_J.card ≤ 2 ^ n := (Finset.card_le_card hVJ_sub).trans hcard
      have hVJ_bd : ∀ x, dyadicSum V_J x ≤ 2 * n := fun x ↦
        (dyadicSum_mono (Finset.filter_subset _ _) x).trans (hU_bd km1 x)
      have hvol_VJ := volume_real_dyadicSum_eq_le (by omega : 1 ≤ n) V_J hVJ_card hVJ_bd
      have hpow_half : (2 : ℝ) ^ (1 - (n : ℤ)) ≤ 1 / 2 := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hassign : ∀ x ∈ oneBasedDyadicIco J.1 J.2, dyadicSum V_J x = dyadicSum (U_ km1) x := by
        intro x hxJ
        simp only [dyadicSum_def]
        congr 1
        ext p
        simp only [V_J, Finset.mem_filter]
        refine ⟨fun ⟨⟨hp, _⟩, hxp⟩ ↦ ⟨hp, hxp⟩, fun ⟨hp, hxp⟩ ↦ ⟨⟨hp, ?_⟩, hxp⟩⟩
        obtain ⟨J', hJ'D, hpJ'⟩ := hU_ref km km1 (by simp [km, km1]) p hp
        have hJJ' : J' = J := by
          by_contra hne
          exact Set.disjoint_left.mp (hD_disj hJ'D hJD hne) (hpJ' hxp) hxJ
        exact hJJ' ▸ hpJ'
      have hE2_sub_VJ : E km2 ∩ oneBasedDyadicIco J.1 J.2 ⊆ {x : ℝ | dyadicSum V_J x = 2 * n} := by
        intro x ⟨hxE2, hxJ⟩
        change dyadicSum V_J x = 2 * n
        rw [hassign x hxJ]
        change dyadicSum (U_ km2) x ≠ 0 at hxE2
        rw [dyadicSum_def, Finset.card_ne_zero, Finset.filter_nonempty_iff] at hxE2
        obtain ⟨p, hp, hxp⟩ := hxE2
        exact hU_sat km1 km2 (by simp [km1, km2]) p hp x hxp
      have hVJ_sub_E1 : {x : ℝ | dyadicSum V_J x ≠ 0} ⊆ E km1 ∩ oneBasedDyadicIco J.1 J.2 := by
        intro x hx
        change dyadicSum V_J x ≠ 0 at hx
        rw [dyadicSum_def, Finset.card_ne_zero, Finset.filter_nonempty_iff] at hx
        obtain ⟨p, hpVJ, hxp⟩ := hx
        rw [Finset.mem_filter] at hpVJ
        refine ⟨?_, hpVJ.2 hxp⟩
        change dyadicSum (U_ km1) x ≠ 0
        rw [dyadicSum_def, Finset.card_ne_zero, Finset.filter_nonempty_iff]
        exact ⟨p, hpVJ.1, hxp⟩
      have hE1_ne_top : volume (E km1 ∩ oneBasedDyadicIco J.1 J.2) ≠ ⊤ := by
        refine (measure_mono Set.inter_subset_right |>.trans_lt ?_).ne
        rw [volume_oneBasedDyadicIco]; exact ENNReal.ofReal_lt_top
      have hVJ_ne_top : volume {x : ℝ | dyadicSum V_J x ≠ 0} ≠ ⊤ :=
        (measure_mono hVJ_sub_E1 |>.trans_lt hE1_ne_top.lt_top).ne
      calc volume.real (E km2 ∩ oneBasedDyadicIco J.1 J.2)
          ≤ volume.real {x : ℝ | dyadicSum V_J x = 2 * n} :=
            measureReal_mono hE2_sub_VJ (by
              refine (measure_mono (fun x hx ↦ by
                change dyadicSum V_J x = 2 * n at hx
                change dyadicSum V_J x ≠ 0; omega) |>.trans_lt hVJ_ne_top.lt_top).ne)
        _ ≤ (2 : ℝ) ^ (1 - (n : ℤ)) * volume.real {x : ℝ | dyadicSum V_J x ≠ 0} := hvol_VJ
        _ ≤ (1 / 2 : ℝ) * volume.real {x : ℝ | dyadicSum V_J x ≠ 0} :=
            mul_le_mul_of_nonneg_right hpow_half measureReal_nonneg
        _ ≤ (1 / 2 : ℝ) * volume.real (E km1 ∩ oneBasedDyadicIco J.1 J.2) :=
            mul_le_mul_of_nonneg_left (measureReal_mono hVJ_sub_E1 hE1_ne_top) (by norm_num)
    choose a_J ha_J using hconst_J
    have hS_eq : ∀ (S : Set ℝ) (hSm : MeasurableSet S) (hS_sub : S ⊆ E km1),
        ∫ x in S, (f k x) ^ 2 =
          ∑ J ∈ D.attach, (a_J J.1 J.2) ^ 2 * volume.real (S ∩ oneBasedDyadicIco J.1.1 J.1.2) := by
      intro S hSm hS_sub
      have hS_cov : S = ⋃ J ∈ D, (S ∩ oneBasedDyadicIco J.1 J.2) := by
        ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
        exact ⟨fun hx ↦ let ⟨J, hJD, hxJ⟩ := Set.mem_iUnion₂.mp (hE1_cov (hS_sub hx));
          ⟨J, hJD, hx, hxJ⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      have hdisj_S : (D : Set (ℤ × ℤ)).PairwiseDisjoint (fun J ↦ S ∩ oneBasedDyadicIco J.1 J.2) :=
        fun J₁ hJ₁ J₂ hJ₂ hne ↦ (hD_disj hJ₁ hJ₂ hne).mono Set.inter_subset_right
          Set.inter_subset_right
      have hint_sq : IntegrableOn (fun x ↦ (f k x) ^ 2) S volume :=
        (integrable_sq_of_memLp (hf_mem k)).integrableOn
      calc ∫ x in S, (f k x) ^ 2
          = ∫ x in (⋃ J ∈ D, S ∩ oneBasedDyadicIco J.1 J.2), (f k x) ^ 2 := by rw [← hS_cov]
        _ = ∑ J ∈ D, ∫ x in S ∩ oneBasedDyadicIco J.1 J.2, (f k x) ^ 2 :=
            integral_biUnion_finset D
              (fun J _ ↦ hSm.inter (measurableSet_oneBasedDyadicIco J.1 J.2))
              hdisj_S (fun J hJD ↦ hint_sq.mono_set (by
                intro x hx; rw [hS_cov]; exact Set.mem_biUnion hJD hx))
        _ = ∑ J ∈ D.attach, ∫ x in S ∩ oneBasedDyadicIco J.1.1 J.1.2, (f k x) ^ 2 :=
            (Finset.sum_attach D fun J ↦ ∫ x in S ∩ oneBasedDyadicIco J.1 J.2, (f k x) ^ 2).symm
        _ = ∑ J ∈ D.attach,
              (a_J J.1 J.2) ^ 2 * volume.real (S ∩ oneBasedDyadicIco J.1.1 J.1.2) := by
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            have hcongr : Set.EqOn (fun x ↦ (f k x) ^ 2) (fun _ ↦ (a_J J.1 J.2) ^ 2)
                (S ∩ oneBasedDyadicIco J.1.1 J.1.2) :=
              fun x hx ↦ by dsimp only; rw [ha_J J.1 J.2 x hx.2]
            rw [setIntegral_congr_fun (hSm.inter (measurableSet_oneBasedDyadicIco _ _)) hcongr,
              setIntegral_const, smul_eq_mul, mul_comm]
    rw [hS_eq (E km2) (hE_meas km2) hE2_sub, hS_eq (E km1) (hE_meas km1) Subset.rfl,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hE_decay_J J.1 J.2) (sq_nonneg _)
  let L_e := (L + 1) / 2
  let L_o := L / 2
  let E_e : Fin L_e → Set ℝ := fun j ↦ E ⟨2 * j.1, by omega⟩
  let f_e : Fin L_e → ℝ → ℝ := fun j ↦ f ⟨2 * j.1, by omega⟩
  let E_o : Fin L_o → Set ℝ := fun j ↦ E ⟨2 * j.1 + 1, by omega⟩
  let f_o : Fin L_o → ℝ → ℝ := fun j ↦ f ⟨2 * j.1 + 1, by omega⟩
  have hL3_e := norm_sum_sq_le_six_sum_norm_sq E_e f_e
    (fun k ↦ hf_mem _) (fun k ↦ hf_supp _)
    (fun k m hm hkm ↦ by
      dsimp only [L_e] at hm
      have hdec := hf_decay2 ⟨2 * k.1, by omega⟩ (2 * m) (by omega) (by dsimp; omega)
      have hmono : ∫ x in E ⟨2 * m + 1, by omega⟩, (f ⟨2 * k.1, by omega⟩ x) ^ 2 ≤
          ∫ x in E ⟨2 * m, by omega⟩, (f ⟨2 * k.1, by omega⟩ x) ^ 2 :=
        integral_mono_measure
          (Measure.restrict_mono (hE_anti (Fin.mk_le_mk.mpr (by omega))) le_rfl)
          (ae_of_all _ fun _ ↦ sq_nonneg _)
          ((integrable_sq_of_memLp (hf_mem _)).integrableOn)
      have hle : ∫ x in E ⟨2 * m + 2, by omega⟩, (f ⟨2 * k.1, by omega⟩ x) ^ 2 ≤
          (1 / 2 : ℝ) * ∫ x in E ⟨2 * m, by omega⟩, (f ⟨2 * k.1, by omega⟩ x) ^ 2 :=
        hdec.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))
      have heq1 : (⟨2 * (m + 1), by omega⟩ : Fin L) = ⟨2 * m + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa only [E_e, f_e, heq1] using hle)
  have hL3_o := norm_sum_sq_le_six_sum_norm_sq E_o f_o
    (fun k ↦ hf_mem _) (fun k ↦ hf_supp _)
    (fun k m hm hkm ↦ by
      dsimp only [L_o] at hm
      have hdec := hf_decay2 ⟨2 * k.1 + 1, by omega⟩ (2 * m + 1) (by omega) (by dsimp; omega)
      have hmono : ∫ x in E ⟨2 * m + 2, by omega⟩, (f ⟨2 * k.1 + 1, by omega⟩ x) ^ 2 ≤
          ∫ x in E ⟨2 * m + 1, by omega⟩, (f ⟨2 * k.1 + 1, by omega⟩ x) ^ 2 :=
        integral_mono_measure
          (Measure.restrict_mono (hE_anti (Fin.mk_le_mk.mpr (by omega))) le_rfl)
          (ae_of_all _ fun _ ↦ sq_nonneg _)
          ((integrable_sq_of_memLp (hf_mem _)).integrableOn)
      have heq1 : (⟨2 * (m + 1) + 1, by omega⟩ : Fin L) = ⟨2 * m + 3, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hle : ∫ x in E ⟨2 * m + 3, by omega⟩, (f ⟨2 * k.1 + 1, by omega⟩ x) ^ 2 ≤
          (1 / 2 : ℝ) * ∫ x in E ⟨2 * m + 1, by omega⟩, (f ⟨2 * k.1 + 1, by omega⟩ x) ^ 2 :=
        hdec.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))
      simpa only [E_o, f_o, heq1] using hle)
  have hsplit_gen : ∀ (g : Fin L → ℝ),
      ∑ k : Fin L, g k =
        (∑ j : Fin L_e, g ⟨2 * j.1, by omega⟩) + ∑ j : Fin L_o, g ⟨2 * j.1 + 1, by omega⟩ := by
    intro g
    let e : Fin L_e ⊕ Fin L_o ≃ Fin L :=
      { toFun := Sum.elim (fun j ↦ ⟨2 * j.1, by omega⟩) (fun j ↦ ⟨2 * j.1 + 1, by omega⟩)
        invFun := fun k ↦ if h : k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩
          else Sum.inr ⟨k.1 / 2, by omega⟩
        left_inv := by
          rintro (j | j)
          · simp only [Sum.elim_inl, Nat.mul_mod_right, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          · have hmod : ¬ ((2 * j.1 + 1) % 2 = 0) := by omega
            simp only [Sum.elim_inr, hmod, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := by
          intro k
          by_cases h : k.1 % 2 = 0
          · simp only [h, ↓reduceDIte, Sum.elim_inl]; exact Fin.ext (by dsimp; omega)
          · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
    rw [← Fintype.sum_equiv e
      (Sum.elim (fun j ↦ g ⟨2 * j.1, by omega⟩) (fun j ↦ g ⟨2 * j.1 + 1, by omega⟩)) g
      (by rintro (j | j) <;> rfl)]
    exact Fintype.sum_sum_type _
  have hsum_split : ∀ x, (∑ k : Fin L, f k x) =
      (∑ j : Fin L_e, f_e j x) + ∑ j : Fin L_o, f_o j x := fun x ↦ hsplit_gen (fun k ↦ f k x)
  have he_mem : MemLp (fun x ↦ ∑ j : Fin L_e, f_e j x) 2 volume :=
    memLp_finset_sum_real Finset.univ f_e fun j _ ↦ hf_mem _
  have ho_mem : MemLp (fun x ↦ ∑ j : Fin L_o, f_o j x) 2 volume :=
    memLp_finset_sum_real Finset.univ f_o fun j _ ↦ hf_mem _
  have hpt_sq : ∀ x, (∑ k : Fin L, f k x) ^ 2 ≤
      2 * (∑ j : Fin L_e, f_e j x) ^ 2 + 2 * (∑ j : Fin L_o, f_o j x) ^ 2 := fun x ↦ by
    rw [hsum_split x]
    nlinarith [sq_nonneg ((∑ j : Fin L_e, f_e j x) - (∑ j : Fin L_o, f_o j x))]
  have hint_lhs : Integrable (fun x ↦ (∑ k : Fin L, f k x) ^ 2) volume :=
    integrable_sq_of_memLp (memLp_finset_sum_real Finset.univ f fun k _ ↦ hf_mem k)
  have hint_rhs : Integrable (fun x ↦
      2 * (∑ j : Fin L_e, f_e j x) ^ 2 + 2 * (∑ j : Fin L_o, f_o j x) ^ 2) volume :=
    ((integrable_sq_of_memLp he_mem).const_mul 2).add ((integrable_sq_of_memLp ho_mem).const_mul 2)
  have hadd_int : ∫ x, (2 * (∑ j : Fin L_e, f_e j x) ^ 2 + 2 * (∑ j : Fin L_o, f_o j x) ^ 2) =
      2 * (∫ x, (∑ j : Fin L_e, f_e j x) ^ 2) + 2 * (∫ x, (∑ j : Fin L_o, f_o j x) ^ 2) := by
    rw [integral_add ((integrable_sq_of_memLp he_mem).const_mul 2)
      ((integrable_sq_of_memLp ho_mem).const_mul 2), integral_const_mul, integral_const_mul]
  calc ∫ x, (∑ p ∈ U, c p * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x) ^ 2
      = ∫ x, (∑ k : Fin L, f k x) ^ 2 := by simp_rw [hsum_f]
    _ ≤ ∫ x, (2 * (∑ j : Fin L_e, f_e j x) ^ 2 + 2 * (∑ j : Fin L_o, f_o j x) ^ 2) :=
        integral_mono hint_lhs hint_rhs hpt_sq
    _ = 2 * (∫ x, (∑ j : Fin L_e, f_e j x) ^ 2) + 2 * (∫ x, (∑ j : Fin L_o, f_o j x) ^ 2) :=
        hadd_int
    _ ≤ 2 * (6 * ∑ j : Fin L_e, ∫ x, (f_e j x) ^ 2) +
          2 * (6 * ∑ j : Fin L_o, ∫ x, (f_o j x) ^ 2) := by linarith
    _ = 12 * ∑ k : Fin L, ∫ x, (f k x) ^ 2 := by
        have h1 := hsplit_gen (fun k ↦ ∫ x, (f k x) ^ 2)
        dsimp only [f_e, f_o] at *
        linarith
    _ ≤ 12 * ∑ k : Fin L, (2 * (n : ℝ) * ∑ p ∈ U_ k,
          (c p) ^ 2 * volume.real (oneBasedDyadicIco p.1 p.2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hf_L2_le k) (by norm_num)
    _ = 24 * (n : ℝ) * ∑ p ∈ U, (c p) ^ 2 * volume.real (oneBasedDyadicIco p.1 p.2) := by
        rw [← Finset.mul_sum, ← mul_assoc, show (12 : ℝ) * (2 * n) = 24 * n by ring,
          ← hU_union, Finset.sum_biUnion fun i _ j _ hij ↦ hU_disj i j hij]

/-- **Logarithmic $L^2$ dyadic packing estimate**: For any finite family `U` of 1-based dyadic
intervals with `2 ≤ U.card` and real coefficients `c`,
`∫ (∑ p ∈ U, c p * 1_{I_p})^2 ≤ (48 / log 2) * log |U| * ∑ p ∈ U, c_p^2 |I_p|`. -/
theorem norm_sum_indicator_dyadic_le (U : Finset (ℤ × ℤ)) (hU : 2 ≤ U.card)
    (c : (ℤ × ℤ) → ℝ) :
    ∫ x, (∑ p ∈ U, c p * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x) ^ 2 ≤
      (48 / Real.log 2) * Real.log (U.card : ℝ) *
        ∑ p ∈ U, (c p) ^ 2 * volume.real (oneBasedDyadicIco p.1 p.2) := by
  let n := max 2 (Nat.clog 2 U.card)
  have hn_ge2 : 2 ≤ n := le_max_left 2 _
  have hcard : U.card ≤ 2 ^ n :=
    (Nat.le_pow_clog (by norm_num) U.card).trans (Nat.pow_le_pow_right (by norm_num)
      (le_max_right 2 _))
  have hbound := norm_sum_indicator_dyadic_le_of_le_two_pow hn_ge2 U hcard c
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_log : 24 * (n : ℝ) ≤ (48 / Real.log 2) * Real.log (U.card : ℝ) := by
    rw [show (48 / Real.log 2) * Real.log (U.card : ℝ) =
      24 * ((2 / Real.log 2) * Real.log (U.card : ℝ)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    by_cases h4 : U.card < 4
    · have hclog_le : Nat.clog 2 U.card ≤ 2 := by
        rw [Nat.clog_le_iff_le_pow (by norm_num)]; omega
      have hn2 : n = 2 := by simp only [n]; omega
      rw [hn2, Nat.cast_ofNat]
      have hlog_le : Real.log 2 ≤ Real.log (U.card : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hU)
      linarith
    · push Not at h4
      have hclog_ge2 : 2 ≤ Nat.clog 2 U.card := by
        by_contra hlt
        push Not at hlt
        have := (Nat.le_pow_clog (by norm_num) U.card).trans
          (Nat.pow_le_pow_right (by norm_num) (by omega : Nat.clog 2 U.card ≤ 1))
        omega
      have hn_eq : n = Nat.clog 2 U.card := max_eq_right hclog_ge2
      have hpow_lt : (2 ^ (n - 1) : ℝ) < U.card := by
        have hlt_nat : 2 ^ (n - 1) < U.card := by
          by_contra hle
          push Not at hle
          have hclog_le := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
          omega
        exact_mod_cast hlt_nat
      have hlog_lt : ((n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (U.card : ℝ) := by
        rw [← Real.log_pow, Real.log_lt_log_iff (pow_pos (by norm_num) _) (by positivity)]
        exact hpow_lt
      have hlog4 : 2 * Real.log 2 ≤ Real.log (U.card : ℝ) := by
        rw [show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 2) by rw [Real.log_pow]; ring,
          Real.log_le_log_iff (by norm_num) (by positivity)]
        norm_num; exact_mod_cast h4
      have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [hcast]
      nlinarith
  have hrhs0 : 0 ≤ ∑ p ∈ U, (c p) ^ 2 * volume.real (oneBasedDyadicIco p.1 p.2) :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg
  exact hbound.trans (mul_le_mul_of_nonneg_right hn_log hrhs0)

/-- Square-root $L^2$-norm form of `norm_sum_indicator_dyadic_le`. -/
theorem sqrt_integral_sq_sum_indicator_dyadic_le (U : Finset (ℤ × ℤ)) (hU : 2 ≤ U.card)
    (c : (ℤ × ℤ) → ℝ) :
    Real.sqrt (∫ x, (∑ p ∈ U, c p * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x) ^ 2) ≤
      Real.sqrt ((48 / Real.log 2) * Real.log (U.card : ℝ) *
        ∑ p ∈ U, (c p) ^ 2 * volume.real (oneBasedDyadicIco p.1 p.2)) :=
  Real.sqrt_le_sqrt (norm_sum_indicator_dyadic_le U hU c)

/-- `eLpNorm` ($L^2$) version of `norm_sum_indicator_dyadic_le`. -/
theorem eLpNorm_sum_indicator_dyadic_le (U : Finset (ℤ × ℤ)) (hU : 2 ≤ U.card)
    (c : (ℤ × ℤ) → ℝ) :
    eLpNorm (fun x ↦ ∑ p ∈ U, c p * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x) 2 volume ≤
      ENNReal.ofReal (Real.sqrt ((48 / Real.log 2) * Real.log (U.card : ℝ) *
        ∑ p ∈ U, (c p) ^ 2 * volume.real (oneBasedDyadicIco p.1 p.2))) := by
  let g : ℝ → ℝ := fun x ↦ ∑ p ∈ U, c p * (oneBasedDyadicIco p.1 p.2).indicator (1 : ℝ → ℝ) x
  have hg_mem : MemLp g 2 volume := by
    refine memLp_finset_sum_real U _ fun p _ ↦ ?_
    have hind : MemLp ((oneBasedDyadicIco p.1 p.2).indicator (fun _ ↦ c p)) 2 volume := by
      refine memLp_indicator_const 2 (measurableSet_oneBasedDyadicIco p.1 p.2).nullMeasurableSet
        (c p) (Or.inr ?_)
      rw [volume_oneBasedDyadicIco]; exact ENNReal.ofReal_ne_top
    convert hind using 1
    ext x; exact (indicator_const_eq_mul_indicator_one _ _ x).symm
  have hg_eq : eLpNorm g 2 volume =
      ENNReal.ofReal (Real.sqrt (∫ x, (g x) ^ 2)) := by
    have h2 : (eLpNorm g 2 volume) ^ (2 : ℝ) = ENNReal.ofReal (∫ x, (g x) ^ 2) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg_mem.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [ENNReal.rpow_inv_rpow (by norm_num)]
      have hint : Integrable (fun x ↦ (g x) ^ 2) volume := integrable_sq_of_memLp hg_mem
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        Real.rpow_two, sq_abs]
    have hsq : (eLpNorm g 2 volume) ^ (2 : ℝ) =
        (ENNReal.ofReal (Real.sqrt (∫ x, (g x) ^ 2))) ^ (2 : ℝ) := by
      rw [h2, ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    have h1 := congrArg (fun z : ℝ≥0∞ ↦ z ^ ((2 : ℝ)⁻¹)) hsq
    rwa [ENNReal.rpow_rpow_inv (by norm_num), ENNReal.rpow_rpow_inv (by norm_num)] at h1
  rw [hg_eq]
  exact ENNReal.ofReal_le_ofReal (sqrt_integral_sq_sum_indicator_dyadic_le U hU c)

end PaperLib.MeasureTheory
