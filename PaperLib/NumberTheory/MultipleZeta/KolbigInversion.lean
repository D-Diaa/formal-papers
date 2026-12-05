module

public import PaperLib.NumberTheory.MultipleZeta.NielsenIntegral

import PaperLib.NumberTheory.MultipleZeta.NielsenGenerating
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Kölbig's Inversion Formula for Nielsen Polylogarithms

This module proves Kölbig's binomial inversion theorem expressing the non-alternating Nielsen
polylogarithm value $\mathrm{Re}\, S_{j, k}(1) = \zeta(j + 1, \{1\}^{k - 1})$ as a binomial
linear combination of alternating Nielsen polylogarithm values
$\sigma_{\nu, j + k - \nu} = (-1)^{j + k - \nu}\, \mathrm{Re}\, S_{\nu, j + k - \nu}(-1)$
for all $j, k \ge 1$, together with the weight-$3$ specialization
$2\,\mathrm{Re}\, S_{1, 2}(-1) - \mathrm{Re}\, S_{2, 1}(-1) = \zeta(3)$.

## Main declarations

- `MultipleZeta.kolbig_inversion`: Kölbig's binomial inversion theorem for all $j, k \ge 1$
- `MultipleZeta.kolbig_inversion_two_one`: weight-$3$ evaluation
  $2\,\mathrm{Re}\, S_{1, 2}(-1) - \mathrm{Re}\, S_{2, 1}(-1) = \zeta(3)$
-/

public section

namespace MultipleZeta

open Filter MeasureTheory Set
open scoped ENNReal Topology

section Helpers

private lemma multipleZeta_nonneg (s : List ℕ) : 0 ≤ multipleZeta s := by
  rw [multipleZeta_def]
  exact tsum_nonneg fun n ↦ Finset.prod_nonneg fun i _ ↦ by positivity

private lemma real_hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) x
    ((NormedSpace.expSeries_radius_eq_top ℝ ℝ).symm ▸
      Metric.mem_eball.mpr (edist_lt_top _ _))).congr_fun fun n ↦ ?_
  rw [smul_eq_mul, inv_mul_eq_div]

private lemma integrableOn_rpow_Ioo {r : ℝ} (hr : -1 < r) {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ ↦ t ^ r) (Ioo a b) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (intervalIntegral.intervalIntegrable_rpow' hr)

private lemma summable_of_integral_tsum_nonneg {F : ℕ × ℕ → ℝ → ℝ} {c : ℕ × ℕ → ℝ}
    {maj : ℝ → ℝ}
    (hF_int : ∀ p, IntegrableOn (F p) (Ioo (0 : ℝ) 1))
    (hF_nn : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ F p t)
    (hc_nn : ∀ p, 0 ≤ c p)
    (hF_eq : ∀ p, (∫ t in Ioo (0 : ℝ) 1, F p t) = c p)
    (hF_sum : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun p ↦ F p t) (maj t))
    (hmaj_int : IntegrableOn maj (Ioo (0 : ℝ) 1))
    (hmaj_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ maj t) :
    Summable c := by
  have htsum_lin :
      (∑' p : ℕ × ℕ, ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (F p t)) =
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (maj t) := by
    rw [← lintegral_tsum fun p ↦ (hF_int p).1.aemeasurable.ennreal_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hs := hF_sum t ht
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun p ↦ hF_nn p t ht) hs.summable]
  have hmaj_lt : (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (maj t)) < ⊤ := by
    have hae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ENNReal.ofReal (maj t) = ‖maj t‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hmaj_nn t ht)]
    rw [lintegral_congr_ae hae]
    exact hmaj_int.2
  have hfin : (∑' p : ℕ × ℕ, ENNReal.ofReal (c p)) < ⊤ := by
    have heq : (fun p : ℕ × ℕ ↦ ENNReal.ofReal (c p)) =
        fun p : ℕ × ℕ ↦ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (F p t) := by
      ext p
      rw [← hF_eq p, ofReal_integral_eq_lintegral_ofReal (hF_int p)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hF_nn p t ht)]
    rw [heq, htsum_lin]
    exact hmaj_lt
  have hcoe : Summable (fun p : ℕ × ℕ ↦ (c p).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hfin.ne
  exact (NNReal.summable_coe.mpr hcoe).congr fun p ↦ Real.coe_toNNReal _ (hc_nn p)

private lemma summable_multipleZeta_cons_replicate_one_real_nonneg {r₁ r₂ : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1) :
    Summable fun p : ℕ × ℕ ↦
      multipleZeta ((p.1 + 2) :: List.replicate p.2 1) * r₁ ^ (p.1 + 1) * r₂ ^ (p.2 + 1) := by
  have hs := summable_norm_multipleZeta_cons_replicate_one_mul_pow
    (x := (r₁ : ℂ)) (y := (r₂ : ℂ))
    (by simpa [Complex.norm_real, Real.norm_of_nonneg hr₁0] using hr₁1)
    (by simpa [Complex.norm_real, Real.norm_of_nonneg hr₂0] using hr₂1)
  refine hs.congr fun p ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (multipleZeta_nonneg _),
    norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hr₁0, Real.norm_of_nonneg hr₂0]

end Helpers

section CoeffExtraction
private lemma fin2_finsupp_eq (e : Fin 2 →₀ ℕ) :
    e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
  ext i; fin_cases i <;> simp

private lemma fin2_degree (e : Fin 2 →₀ ℕ) : e.degree = e 0 + e 1 := by
  nth_rw 1 [fin2_finsupp_eq e]; simp

private lemma eval_scale_monomial (z u v r : ℝ) (e : Fin 2 →₀ ℕ) :
    MvPolynomial.eval ![z * u, z * v] (MvPolynomial.monomial e r) =
      z ^ e.degree * (r * u ^ e 0 * v ^ e 1) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two, fin2_degree]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, pow_add]; ring

private lemma tendsto_range_sum_nhds {M : ℕ} {f : ℕ → ℕ → ℝ} {l : ℕ → ℝ}
    (hf : ∀ k ∈ Finset.range M, Tendsto (f k) atTop (𝓝 (l k))) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range M, f k n) atTop (𝓝 (∑ k ∈ Finset.range M, l k)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦
      hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))).add
      (hf M (Finset.mem_range.mpr (Nat.lt_succ_self M)))

private lemma eq_zero_of_abs_sum_le_pow_succ {c : ℕ → ℝ} {N : ℕ} {δ C : ℝ} (hδ : 0 < δ)
    (hbound : ∀ z ∈ Ioo (0 : ℝ) δ,
      |∑ d ∈ Finset.range (N + 1), c d * z ^ d| ≤ C * z ^ (N + 1)) :
    ∀ d ≤ N, c d = 0 := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    let zseq : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
    have hz_mem : ∀ n : ℕ, zseq n ∈ Ioo (0 : ℝ) δ := fun n ↦ by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hz_lim : Tendsto zseq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
    have hlhs_lim : Tendsto (fun n ↦ |(∑ k ∈ Finset.range (N + 1), c k * zseq n ^ k) /
        zseq n ^ d|) atTop (𝓝 |c d|) := by
      have hrew : ∀ n : ℕ, (∑ k ∈ Finset.range (N + 1), c k * zseq n ^ k) / zseq n ^ d =
          ∑ k ∈ Finset.range (N + 1),
            if k < d then 0 else c k * zseq n ^ (k - d) := fun n ↦ by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hkd : k < d
        · rw [ite_eq_left hkd, ih k hkd hkN, zero_mul, zero_div]
        · rw [ite_eq_right hkd]
          have hdk : d ≤ k := le_of_not_gt hkd
          have hpow : zseq n ^ k / zseq n ^ d = zseq n ^ (k - d) := by
            nth_rw 1 [show k = (k - d) + d by omega]
            rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero d (hz_mem n).1.ne')]
          rw [mul_div_assoc, hpow]
      simp_rw [hrew]
      have hsum_eq : (∑ k ∈ Finset.range (N + 1), if k = d then c d else 0) = c d := by
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))]
      rw [← hsum_eq]
      refine Tendsto.abs (tendsto_range_sum_nhds fun k _ ↦ ?_)
      by_cases hkd : k < d
      · simp [hkd, hkd.ne]
      · by_cases hkeq : k = d
        · subst hkeq; simp
        · simp only [hkd, ↓reduceIte, hkeq]
          simpa [zero_pow (by omega : k - d ≠ 0)] using
            (tendsto_const_nhds (x := c k)).mul (hz_lim.pow (k - d))
    have hrhs_lim : Tendsto (fun n ↦ C * zseq n ^ (N + 1 - d)) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : N + 1 - d ≠ 0)] using
        (tendsto_const_nhds (x := C)).mul (hz_lim.pow (N + 1 - d))
    have hle_seq : ∀ n : ℕ,
        |(∑ k ∈ Finset.range (N + 1), c k * zseq n ^ k) / zseq n ^ d| ≤
          C * zseq n ^ (N + 1 - d) := fun n ↦ by
      have hpos : 0 < zseq n ^ d := pow_pos (hz_mem n).1 d
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |∑ k ∈ Finset.range (N + 1), c k * zseq n ^ k|
          ≤ C * zseq n ^ (N + 1) := hbound (zseq n) (hz_mem n)
        _ = (C * zseq n ^ (N + 1 - d)) * zseq n ^ d := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
      (Eventually.of_forall hle_seq))

private lemma coeff_eq_zero_of_eval_scale_bound {R : MvPolynomial (Fin 2) ℝ} {N : ℕ}
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hbound : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b,
      ∃ C : ℝ, ∀ z ∈ Ioo (0 : ℝ) δ, |MvPolynomial.eval ![z * u, z * v] R| ≤ C * z ^ (N + 1))
    {e₀ : Fin 2 →₀ ℕ} (he₀ : e₀.degree ≤ N) :
    R.coeff e₀ = 0 := by
  let homComp : ℕ → MvPolynomial (Fin 2) ℝ := fun d ↦
    ∑ e ∈ R.support with e.degree = d, MvPolynomial.monomial e (R.coeff e)
  let tailPoly : MvPolynomial (Fin 2) ℝ :=
    ∑ e ∈ R.support with N < e.degree, MvPolynomial.monomial e (R.coeff e)
  have hfib : (∑ e ∈ R.support with e.degree ≤ N, MvPolynomial.monomial e (R.coeff e)) =
      ∑ k ∈ Finset.range (N + 1), homComp k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Fin 2 →₀ ℕ ↦ e.degree)
      (s := R.support.filter fun e ↦ e.degree ≤ N) (t := Finset.range (N + 1))
      (f := fun e ↦ MvPolynomial.monomial e (R.coeff e))
      (fun _ he ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp he).2))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [homComp]
    rw [Finset.filter_filter]
    refine Finset.sum_congr (Finset.ext fun e ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega, h2⟩⟩
  have hR_eq : R = (∑ k ∈ Finset.range (N + 1), homComp k) + tailPoly := by
    nth_rw 1 [MvPolynomial.as_sum R]
    rw [← Finset.sum_filter_add_sum_filter_not R.support (fun e ↦ e.degree ≤ N), hfib]
    congr 1
    exact Finset.sum_congr (by ext e; simp [Finset.mem_filter, not_le]) fun _ _ ↦ rfl
  have hhom : ∀ d ≤ N, homComp d = 0 := fun d hd ↦ by
    refine MvPolynomial.funext_set (fun _ ↦ Ioo a b) (fun _ ↦ Set.Ioo_infinite hab) ?_
    intro x hx
    rw [map_zero]
    obtain ⟨C₀, hC₀⟩ := hbound (x 0) (hx 0 trivial) (x 1) (hx 1 trivial)
    let C₁ : ℝ := ∑ e ∈ R.support with N < e.degree, |R.coeff e * x 0 ^ e 0 * x 1 ^ e 1|
    let c : ℕ → ℝ := fun k ↦ MvPolynomial.eval x (homComp k)
    change c d = 0
    refine eq_zero_of_abs_sum_le_pow_succ (C := C₀ + C₁) (lt_min hδ zero_lt_one)
      (fun z hz ↦ ?_) d hd
    have hzδ : z ∈ Ioo (0 : ℝ) δ := ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
    have hz1 : z < 1 := hz.2.trans_le (min_le_right _ _)
    have heval_hom : ∀ k : ℕ, MvPolynomial.eval ![z * x 0, z * x 1] (homComp k) = c k * z ^ k :=
      fun k ↦ by
        dsimp only [homComp, c]; rw [map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [eval_scale_monomial, (Finset.mem_filter.mp he).2, MvPolynomial.eval_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        ring
    have htail_le : |MvPolynomial.eval ![z * x 0, z * x 1] tailPoly| ≤ C₁ * z ^ (N + 1) := by
      dsimp only [tailPoly, C₁]; rw [map_sum, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he ↦ ?_)
      rw [eval_scale_monomial, abs_mul, abs_of_pos (pow_pos hz.1 _), mul_comm (z ^ e.degree)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hz.1.le hz1.le (Finset.mem_filter.mp he).2) (abs_nonneg _)
    have heq_R : (∑ k ∈ Finset.range (N + 1), c k * z ^ k) =
        MvPolynomial.eval ![z * x 0, z * x 1] R -
          MvPolynomial.eval ![z * x 0, z * x 1] tailPoly := by
      conv_rhs => rw [hR_eq, map_add, map_sum]
      simp_rw [heval_hom]; ring
    rw [heq_R]
    exact (abs_sub _ _).trans ((add_le_add (hC₀ z hzδ) htail_le).trans_eq (by ring))
  by_cases he_supp : e₀ ∈ R.support
  · have hzero := congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff e₀) (hhom e₀.degree he₀)
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, homComp,
      MvPolynomial.coeff_sum] at hzero
    have hsingle : (∑ e ∈ R.support with e.degree = e₀.degree,
        (MvPolynomial.monomial e (R.coeff e)).coeff e₀) = R.coeff e₀ := by
      rw [Finset.sum_eq_single e₀]
      · simp
      · intro e _ hne; simp [MvPolynomial.coeff_monomial, hne]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨he_supp, rfl⟩)).elim
    rwa [hsingle] at hzero
  · exact MvPolynomial.notMem_support_iff.mp he_supp

private lemma abs_sum_sub_tsum_le_of_compl_le {α : Type*} (s : Finset α)
    {f maj : α → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hf : Summable f) (hmaj : Summable maj) (hmaj_nn : ∀ p, 0 ≤ maj p)
    (hle : ∀ p, p ∉ s → ‖f p‖ ≤ z * maj p) :
    |∑ p ∈ s, f p - ∑' p, f p| ≤ (∑' p, maj p) * z := by
  rw [← hf.sum_add_tsum_compl (s := s),
    show ∑ p ∈ s, f p - (∑ p ∈ s, f p + ∑' p : ↑(s : Set α)ᶜ, f p) =
      -(∑' p : ↑(s : Set α)ᶜ, f p) by ring, abs_neg]
  have hf_c : Summable fun p : ↑(s : Set α)ᶜ ↦ f p := hf.subtype (· ∈ (s : Set α)ᶜ)
  have hmaj_c : Summable fun p : ↑(s : Set α)ᶜ ↦ maj p := hmaj.subtype (· ∈ (s : Set α)ᶜ)
  have h1 : |∑' p : ↑(s : Set α)ᶜ, f p| ≤ ∑' p : ↑(s : Set α)ᶜ, ‖f p‖ :=
    norm_tsum_le_tsum_norm hf_c.norm
  have h2 : (∑' p : ↑(s : Set α)ᶜ, ‖f p‖) ≤ z * ∑' p : ↑(s : Set α)ᶜ, maj p := by
    rw [← tsum_mul_left]
    exact hf_c.norm.tsum_le_tsum (fun p ↦ hle p.1 p.2) (hmaj_c.mul_left z)
  have h3 : (∑' p : ↑(s : Set α)ᶜ, maj p) ≤ ∑' p, maj p := by
    have hcomp := hmaj.sum_add_tsum_compl (s := s)
    have hsnn : 0 ≤ ∑ p ∈ s, maj p := Finset.sum_nonneg fun p _ ↦ hmaj_nn p
    linarith
  exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left h3 hz).trans_eq (mul_comm _ _)))
end CoeffExtraction

section KolbigInversion
private noncomputable def kolbigSigma (m p : ℕ) : ℝ :=
  (-1 : ℝ) ^ p * (nielsenPolylog m p (-1 : ℂ)).re

private lemma kolbigSigma_eq_integral (m p : ℕ) :
    kolbigSigma (m + 1) (p + 1) =
      ∫ t in Ioo (0 : ℝ) 1,
        ((-Real.log t) ^ m / (m.factorial : ℝ)) *
          (Real.log (1 + t) ^ (p + 1) / ((p + 1).factorial : ℝ)) / t := by
  dsimp only [kolbigSigma]
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
    nielsenPolylog_eq_integral_ofReal (by omega : 1 ≤ m + 1) (by omega : 1 ≤ p + 1)
      (x := -1) (by norm_num), Nat.add_sub_cancel]
  have hcongr : EqOn (fun t : ℝ ↦ Real.log t ^ m * Real.log (1 - (-1 : ℝ) * t) ^ (p + 1) / t)
      (fun t : ℝ ↦ (-1 : ℝ) ^ m *
        ((-Real.log t) ^ m * Real.log (1 + t) ^ (p + 1) / t)) (Ioo (0 : ℝ) 1) := fun t _ ↦ by
    dsimp only
    simp only [neg_mul, one_mul, sub_neg_eq_add]
    rw [show Real.log t = (-1 : ℝ) * (-Real.log t) by ring, mul_pow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, MeasureTheory.integral_const_mul]
  have hsgn : (-1 : ℝ) ^ (p + 1) *
      ((-1 : ℝ) ^ (m + 1 + (p + 1) - 1) * (-1 : ℝ) ^ m) = 1 := by
    rw [← pow_add, ← pow_add, show p + 1 + (m + 1 + (p + 1) - 1 + m) = 2 * (m + p + 1) by omega,
      pow_mul]
    norm_num
  have hfac : ((m.factorial * (p + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  calc (-1 : ℝ) ^ (p + 1) * ((-1 : ℝ) ^ (m + 1 + (p + 1) - 1) /
        ((m.factorial * (p + 1).factorial : ℕ) : ℝ) *
        ((-1 : ℝ) ^ m * ∫ t in Ioo (0 : ℝ) 1,
          (-Real.log t) ^ m * Real.log (1 + t) ^ (p + 1) / t))
      = ((-1 : ℝ) ^ (p + 1) * ((-1 : ℝ) ^ (m + 1 + (p + 1) - 1) * (-1 : ℝ) ^ m)) *
          (∫ t in Ioo (0 : ℝ) 1, (-Real.log t) ^ m * Real.log (1 + t) ^ (p + 1) / t) /
          ((m.factorial * (p + 1).factorial : ℕ) : ℝ) := by ring
    _ = (∫ t in Ioo (0 : ℝ) 1, (-Real.log t) ^ m * Real.log (1 + t) ^ (p + 1) / t) /
          ((m.factorial * (p + 1).factorial : ℕ) : ℝ) := by rw [hsgn, one_mul]
    _ = ∫ t in Ioo (0 : ℝ) 1, ((-Real.log t) ^ m / (m.factorial : ℝ)) *
          (Real.log (1 + t) ^ (p + 1) / ((p + 1).factorial : ℝ)) / t := by
        rw [← MeasureTheory.integral_div]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        push_cast; ring

private lemma kolbigSigma_nonneg (m p : ℕ) : 0 ≤ kolbigSigma (m + 1) (p + 1) := by
  rw [kolbigSigma_eq_integral]
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
  have h1 : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
  have h2 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith [ht.1])
  exact div_nonneg (mul_nonneg (div_nonneg (pow_nonneg h1 _) (by positivity))
    (div_nonneg (pow_nonneg h2 _) (by positivity))) ht.1.le

private noncomputable def kolbigIntegrandTerm (x y : ℝ) (p : ℕ × ℕ) (t : ℝ) : ℝ :=
  ((-Real.log t) ^ p.1 / (p.1.factorial : ℝ) * x ^ (p.1 + 1)) *
    (Real.log (1 + t) ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ) * y ^ (p.2 + 1)) / t

private lemma integrableOn_kolbigIntegrandTerm (x y : ℝ) (p : ℕ × ℕ) :
    IntegrableOn (kolbigIntegrandTerm x y p) (Ioo (0 : ℝ) 1) := by
  have hint := Complex.reCLM.integrable_comp
    (integrableOn_nielsenPolylog_integrand (m := p.1 + 1) (p := p.2 + 1)
      (by omega) (by omega) (z := -1) (by norm_num))
  have hre : IntegrableOn (fun t : ℝ ↦
      ((-1 : ℝ) ^ (p.1 + (p.2 + 1)) *
        (Real.log t ^ p.1 * Real.log (1 + t) ^ (p.2 + 1) / t))) (Ioo (0 : ℝ) 1) := by
    refine IntegrableOn.congr_fun hint (fun t ht ↦ ?_) measurableSet_Ioo
    have hlog : Complex.log (1 - (t : ℂ) * (-1)) = (Real.log (1 + t) : ℂ) := by
      rw [show (1 : ℂ) - (t : ℂ) * (-1) = ((1 + t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (by linarith [ht.1])]
    rw [Complex.reCLM_apply, Nat.add_sub_cancel, hlog]
    have hc : (((-Real.log t : ℝ) : ℂ) ^ p.1 * (-((Real.log (1 + t) : ℝ) : ℂ)) ^ (p.2 + 1) /
        (t : ℂ)) = ((((-1 : ℝ) ^ (p.1 + (p.2 + 1)) *
          (Real.log t ^ p.1 * Real.log (1 + t) ^ (p.2 + 1) / t) : ℝ) : ℂ)) := by
      push_cast
      rw [show (-Real.log t : ℂ) = (-1 : ℂ) * (Real.log t : ℂ) by ring,
        show (-((Real.log (1 + t) : ℝ) : ℂ)) = (-1 : ℂ) * (Real.log (1 + t) : ℂ) by ring,
        mul_pow, mul_pow, pow_add]
      ring
    rw [hc, Complex.ofReal_re]
  refine IntegrableOn.congr_fun (hre.const_mul
    (x ^ (p.1 + 1) * (-y) ^ (p.2 + 1) /
      ((p.1.factorial : ℝ) * ((p.2 + 1).factorial : ℝ)))) (fun t _ ↦ ?_) measurableSet_Ioo
  dsimp only [kolbigIntegrandTerm]
  have hs : (-1 : ℝ) ^ (p.1 + (p.2 + 1)) * (-1 : ℝ) ^ (p.2 + 1) = (-1 : ℝ) ^ p.1 := by
    rw [← pow_add, show p.1 + (p.2 + 1) + (p.2 + 1) = p.1 + 2 * (p.2 + 1) by omega,
      pow_add, pow_mul]
    norm_num
  rw [show (-Real.log t) = (-1 : ℝ) * Real.log t by ring, mul_pow,
    show (-y) = (-1 : ℝ) * y by ring, mul_pow]
  calc (x ^ (p.1 + 1) * ((-1 : ℝ) ^ (p.2 + 1) * y ^ (p.2 + 1)) /
        ((p.1.factorial : ℝ) * ((p.2 + 1).factorial : ℝ))) *
        ((-1 : ℝ) ^ (p.1 + (p.2 + 1)) * (Real.log t ^ p.1 * Real.log (1 + t) ^ (p.2 + 1) / t))
      = ((-1 : ℝ) ^ (p.1 + (p.2 + 1)) * (-1 : ℝ) ^ (p.2 + 1)) *
          (x ^ (p.1 + 1) * y ^ (p.2 + 1) / ((p.1.factorial : ℝ) * ((p.2 + 1).factorial : ℝ)) *
            (Real.log t ^ p.1 * Real.log (1 + t) ^ (p.2 + 1) / t)) := by ring
    _ = (-1 : ℝ) ^ p.1 *
          (x ^ (p.1 + 1) * y ^ (p.2 + 1) / ((p.1.factorial : ℝ) * ((p.2 + 1).factorial : ℝ)) *
            (Real.log t ^ p.1 * Real.log (1 + t) ^ (p.2 + 1) / t)) := by rw [hs]
    _ = (-1 : ℝ) ^ p.1 * Real.log t ^ p.1 / (p.1.factorial : ℝ) * x ^ (p.1 + 1) *
          (Real.log (1 + t) ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ) * y ^ (p.2 + 1)) / t := by
        ring

private lemma integral_kolbigIntegrandTerm (x y : ℝ) (p : ℕ × ℕ) :
    (∫ t in Ioo (0 : ℝ) 1, kolbigIntegrandTerm x y p t) =
      kolbigSigma (p.1 + 1) (p.2 + 1) * x ^ (p.1 + 1) * y ^ (p.2 + 1) := by
  have hcongr : EqOn (kolbigIntegrandTerm x y p)
      (fun t : ℝ ↦ (x ^ (p.1 + 1) * y ^ (p.2 + 1)) *
        (((-Real.log t) ^ p.1 / (p.1.factorial : ℝ)) *
          (Real.log (1 + t) ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ)) / t))
      (Ioo (0 : ℝ) 1) := fun t _ ↦ by dsimp only [kolbigIntegrandTerm]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, MeasureTheory.integral_const_mul,
    ← kolbigSigma_eq_integral p.1 p.2]
  ring

private lemma hasSum_kolbigIntegrandTerm (x y : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun p : ℕ × ℕ ↦ kolbigIntegrandTerm x y p t)
      (x * t ^ (-x - 1) * ((1 + t) ^ y - 1)) := by
  have h1' : HasSum (fun m : ℕ ↦ (x / t) * ((-Real.log t) ^ m / (m.factorial : ℝ) * x ^ m))
      (x * t ^ (-x - 1)) := by
    have hm := (real_hasSum_pow_div_factorial (-Real.log t * x)).mul_left (x / t)
    convert hm using 1
    · ext m; rw [mul_pow]; ring
    · rw [show -Real.log t * x = Real.log t * (-x) by ring, ← Real.rpow_def_of_pos ht.1,
        show -x - 1 = (-x) + (-1 : ℝ) by ring, Real.rpow_add ht.1, Real.rpow_neg_one]
      ring
  have h2_full := real_hasSum_pow_div_factorial (Real.log (1 + t) * y)
  rw [← Real.rpow_def_of_pos (by linarith [ht.1] : 0 < 1 + t)] at h2_full
  have h2 : HasSum (fun n : ℕ ↦ Real.log (1 + t) ^ (n + 1) / ((n + 1).factorial : ℝ) *
      y ^ (n + 1)) ((1 + t) ^ y - 1) := by
    have hs := (hasSum_nat_add_iff' 1).mpr h2_full
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [add_comm n 1, mul_pow]; ring
  have h1_norm : Summable (fun m : ℕ ↦
      ‖(x / t) * ((-Real.log t) ^ m / (m.factorial : ℝ) * x ^ m)‖) := by
    refine ((real_hasSum_pow_div_factorial (|-Real.log t * x|)).summable.mul_left
      |x / t|).congr fun m ↦ ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]; ring
  have h2_norm : Summable (fun n : ℕ ↦
      ‖Real.log (1 + t) ^ (n + 1) / ((n + 1).factorial : ℝ) * y ^ (n + 1)‖) := by
    have hs := (summable_nat_add_iff 1).mpr
      (real_hasSum_pow_div_factorial (|Real.log (1 + t) * y|)).summable
    refine hs.congr fun n ↦ ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, add_comm n 1]; ring
  refine (h1'.mul h2 (summable_mul_of_summable_norm h1_norm h2_norm)).congr_fun fun p ↦ ?_
  dsimp only [kolbigIntegrandTerm]; rw [pow_succ x p.1]; ring

private lemma summable_kolbigSigma_real_nonneg {r₁ r₂ : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 ≤ r₂) :
    Summable fun p : ℕ × ℕ ↦
      kolbigSigma (p.1 + 1) (p.2 + 1) * r₁ ^ (p.1 + 1) * r₂ ^ (p.2 + 1) := by
  have hmaj_int : IntegrableOn (fun t : ℝ ↦ r₁ * t ^ (-r₁ - 1) * ((1 + t) ^ r₂ - 1))
      (Ioo (0 : ℝ) 1) := by
    have hpow : IntegrableOn (fun t : ℝ ↦ r₁ * r₂ * Real.exp r₂ * t ^ (-r₁)) (Ioo (0 : ℝ) 1) :=
      (integrableOn_rpow_Ioo (by linarith : -1 < -r₁) zero_le_one).const_mul _
    have hcont : ContinuousOn (fun t : ℝ ↦ r₁ * t ^ (-r₁ - 1) * ((1 + t) ^ r₂ - 1))
        (Ioo (0 : ℝ) 1) :=
      (continuousOn_const.mul (continuousOn_id.rpow_const
        fun _ ht ↦ Or.inl (by dsimp; linarith [ht.1]))).mul
        (((continuousOn_const.add continuousOn_id).rpow_const
          fun _ ht ↦ Or.inl (by dsimp; linarith [ht.1])).sub continuousOn_const)
    refine hpow.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 1 ≤ 1 + t := by linarith [ht.1]
    have hlog_le : 0 ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t :=
      ⟨Real.log_nonneg h1t, (Real.log_le_sub_one_of_pos (by linarith [ht.1])).trans_eq (by ring)⟩
    have hge1 : 1 ≤ (1 + t) ^ r₂ := Real.one_le_rpow h1t hr₂0
    let w : ℝ := Real.log (1 + t) * r₂
    have hw_nn : 0 ≤ w := mul_nonneg hlog_le.1 hr₂0
    have hw_le : w ≤ r₂ * t := by
      dsimp only [w]; nlinarith [hlog_le.2]
    have hw_r2 : w ≤ r₂ := hw_le.trans (mul_le_of_le_one_right hr₂0 ht.2.le)
    have hexp_le : Real.exp w - 1 ≤ Real.exp r₂ * (r₂ * t) := by
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-w)) (Real.exp_pos w).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_add, mul_one] at h1
      have hsub : Real.exp w - 1 ≤ Real.exp w * w := by linarith
      exact hsub.trans (mul_le_mul (Real.exp_le_exp.mpr hw_r2) hw_le hw_nn (Real.exp_pos _).le)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hr₁0 (Real.rpow_nonneg ht.1.le _))
      (sub_nonneg.mpr hge1))]
    calc r₁ * t ^ (-r₁ - 1) * ((1 + t) ^ r₂ - 1)
        = r₁ * t ^ (-r₁ - 1) * (Real.exp w - 1) := by
          rw [← Real.rpow_def_of_pos (by linarith [ht.1])]
      _ ≤ r₁ * t ^ (-r₁ - 1) * (Real.exp r₂ * (r₂ * t)) := by
          gcongr
          exact mul_nonneg hr₁0 (Real.rpow_nonneg ht.1.le _)
      _ = r₁ * r₂ * Real.exp r₂ * (t ^ (-r₁ - 1) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = r₁ * r₂ * Real.exp r₂ * t ^ (-r₁) := by rw [← Real.rpow_add ht.1]; ring_nf
  refine summable_of_integral_tsum_nonneg (integrableOn_kolbigIntegrandTerm r₁ r₂)
    (fun p t ht ↦ ?_) (fun p ↦ mul_nonneg (mul_nonneg (kolbigSigma_nonneg p.1 p.2)
      (pow_nonneg hr₁0 _)) (pow_nonneg hr₂0 _))
    (integral_kolbigIntegrandTerm r₁ r₂) (fun _ ht ↦ hasSum_kolbigIntegrandTerm r₁ r₂ ht)
    hmaj_int (fun t ht ↦ mul_nonneg (mul_nonneg hr₁0 (Real.rpow_nonneg ht.1.le _))
      (sub_nonneg.mpr (Real.one_le_rpow (by linarith [ht.1]) hr₂0)))
  have h1 : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
  have h2 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith [ht.1])
  dsimp only [kolbigIntegrandTerm]
  exact div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg h1 _) (by positivity))
    (pow_nonneg hr₁0 _)) (mul_nonneg (div_nonneg (pow_nonneg h2 _) (by positivity))
    (pow_nonneg hr₂0 _))) ht.1.le

private lemma kolbig_real_integral_eq {x : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) 0) (y : ℝ) :
    (∑' p : ℕ × ℕ, kolbigSigma (p.1 + 1) (p.2 + 1) * x ^ (p.1 + 1) * y ^ (p.2 + 1)) =
      x * ∫ t in Ioo (0 : ℝ) 1, t ^ (-x - 1) * ((1 + t) ^ y - 1) := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsum_norm : Summable (fun p : ℕ × ℕ ↦
      ∫ t in Ioo (0 : ℝ) 1, ‖kolbigIntegrandTerm x y p t‖) := by
    refine (summable_kolbigSigma_real_nonneg (abs_nonneg x) hx_abs (abs_nonneg y)).congr
      fun p ↦ ?_
    rw [← integral_kolbigIntegrandTerm |x| |y| p]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [kolbigIntegrandTerm]
    have h1 : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
    have h2 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith [ht.1])
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (div_nonneg (pow_nonneg h1 _) (by positivity)),
      abs_of_nonneg (div_nonneg (pow_nonneg h2 _) (by positivity)), abs_of_pos ht.1]
  have hcomm := integral_tsum_of_summable_integral_norm
    (fun p ↦ integrableOn_kolbigIntegrandTerm x y p) hsum_norm
  simp_rw [← integral_kolbigIntegrandTerm x y]
  rw [hcomm, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [(hasSum_kolbigIntegrandTerm x y ht).tsum_eq]; ring

private lemma kolbig_beta_identity {x y : ℝ}
    (hx : x ∈ Ioo (-1 / 3 : ℝ) 0) (hy : y ∈ Ioo (-1 / 3 : ℝ) 0) :
    (∑' p : ℕ × ℕ, kolbigSigma (p.1 + 1) (p.2 + 1) * x ^ (p.1 + 1) * y * (x + y) ^ p.2) +
      (∑' p : ℕ × ℕ, kolbigSigma (p.1 + 1) (p.2 + 1) * y ^ (p.1 + 1) * x * (x + y) ^ p.2) =
      ∑' p : ℕ × ℕ,
        multipleZeta ((p.1 + 2) :: List.replicate p.2 1) * x ^ (p.1 + 1) * y ^ (p.2 + 1) := by
  have hx_pos : 0 < -x := by linarith [hx.2]
  have hy_pos : 0 < -y := by linarith [hy.2]
  have hxy_neg : x + y ≤ 0 := by linarith [hx.2, hy.2]
  have hxy_ne : x + y ≠ 0 := by linarith [hx.2, hy.2]
  have hint_prod : ∀ u : ℝ, u < 0 →
      IntegrableOn (fun t : ℝ ↦ t ^ (-u - 1) * (1 + t) ^ (x + y)) (Ioo (0 : ℝ) 1) := by
    intro u hu
    have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (-u - 1)) (Ioo (0 : ℝ) 1) :=
      integrableOn_rpow_Ioo (by linarith) zero_le_one
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-u - 1) * (1 + t) ^ (x + y)) (Ioo (0 : ℝ) 1) :=
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (by dsimp; linarith [ht.1])).mul
        ((continuousOn_const.add continuousOn_id).rpow_const
          fun _ ht ↦ Or.inl (by dsimp; linarith [ht.1]))
    refine hpow.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t_le : (1 + t) ^ (x + y) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) hxy_neg
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_nonneg (by linarith [ht.1]) _))]
    calc t ^ (-u - 1) * (1 + t) ^ (x + y) ≤ t ^ (-u - 1) * 1 := by
          gcongr
          exact Real.rpow_nonneg ht.1.le _
      _ = t ^ (-u - 1) := mul_one _
  have hint_c : IntegrableOn (fun s : ℝ ↦
      (s : ℂ) ^ ((-y : ℂ) - 1) * (1 - (s : ℂ)) ^ ((-x : ℂ) - 1)) (Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent (by simpa using hy_pos) (by simpa using hx_pos))
  have hcongr_beta : EqOn (fun s : ℝ ↦
      Complex.reCLM ((s : ℂ) ^ ((-y : ℂ) - 1) * (1 - (s : ℂ)) ^ ((-x : ℂ) - 1)))
      (fun s : ℝ ↦ s ^ (-y - 1) * (1 - s) ^ (-x - 1)) (Ioo (0 : ℝ) 1) := fun s hs ↦ by
    have h1 : (((s ^ (-y - 1) : ℝ) : ℂ)) = (s : ℂ) ^ ((-y : ℂ) - 1) := by
      rw [Complex.ofReal_cpow hs.1.le]; push_cast; rfl
    have h2 : ((((1 - s) ^ (-x - 1) : ℝ) : ℂ)) = (1 - (s : ℂ)) ^ ((-x : ℂ) - 1) := by
      rw [Complex.ofReal_cpow (by linarith [hs.2])]; push_cast; rfl
    dsimp only
    rw [Complex.reCLM_apply, ← h1, ← h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_beta : IntegrableOn (fun s : ℝ ↦ s ^ (-y - 1) * (1 - s) ^ (-x - 1)) (Ioo (0 : ℝ) 1) :=
    IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hint_c) hcongr_beta measurableSet_Ioo
  have hbeta_val : (∫ s in Ioo (0 : ℝ) 1, s ^ (-y - 1) * (1 - s) ^ (-x - 1)) =
      Real.Gamma (-y) * Real.Gamma (-x) / Real.Gamma (-(x + y)) := by
    have hb := Complex.betaIntegral_eq_Gamma_mul_div (-y : ℂ) (-x : ℂ)
      (by simpa using hy_pos) (by simpa using hx_pos)
    have hre_lhs : (Complex.betaIntegral (-y : ℂ) (-x : ℂ)).re =
        ∫ s in Ioo (0 : ℝ) 1, s ^ (-y - 1) * (1 - s) ^ (-x - 1) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
      exact setIntegral_congr_fun measurableSet_Ioo hcongr_beta
    have hre_rhs : (Complex.Gamma (-y : ℂ) * Complex.Gamma (-x : ℂ) /
        Complex.Gamma ((-y : ℂ) + (-x : ℂ))).re =
        Real.Gamma (-y) * Real.Gamma (-x) / Real.Gamma (-(x + y)) := by
      rw [show (-y : ℂ) = ((-y : ℝ) : ℂ) by push_cast; rfl,
        show (-x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; rfl,
        show ((-y : ℝ) : ℂ) + ((-x : ℝ) : ℂ) = ((-(x + y) : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
      norm_cast
    rw [← hre_lhs, ← hre_rhs, hb]
  have hsub1 : (∫ t in Ioo (0 : ℝ) 1, t ^ (-x - 1) * (1 + t) ^ (x + y)) =
      ∫ s in Ioo (1 / 2 : ℝ) 1, s ^ (-y - 1) * (1 - s) ^ (-x - 1) := by
    have himg : (fun s : ℝ ↦ s⁻¹ - 1) '' Ioo (1 / 2 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext t; simp only [mem_image, mem_Ioo]; constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨sub_pos.mpr ((one_lt_inv₀ (by linarith [hs.1])).mpr hs.2),
          by
            rw [sub_lt_iff_lt_add, inv_lt_comm₀ (by linarith [hs.1]) (by norm_num)]
            linarith [hs.1]⟩
      · rintro ⟨h0, h1⟩
        refine ⟨(t + 1)⁻¹, ⟨?_, inv_lt_one_of_one_lt₀ (by linarith)⟩, by rw [inv_inv]; ring⟩
        rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
    have hinj : InjOn (fun s : ℝ ↦ s⁻¹ - 1) (Ioo (1 / 2 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ h ↦ by
      have hs1 : s₁⁻¹ = s₂⁻¹ := by linarith
      exact inv_injective hs1
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun s hs ↦ ((hasDerivAt_inv (by linarith [hs.1] : s ≠ 0)).sub_const 1).hasDerivWithinAt)
      hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 < s := by linarith [hs.1]
    have h1s0 : 0 < 1 - s := by linarith [hs.2]
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs0)),
      show (s ^ 2)⁻¹ = s ^ (-2 : ℝ) by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_neg hs0.le]; norm_num,
      show s⁻¹ - 1 = (1 - s) / s by field_simp [hs0.ne'],
      show 1 + (1 - s) / s = s⁻¹ by field_simp [hs0.ne']; ring,
      Real.div_rpow h1s0.le hs0.le, Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le]
    calc s ^ (-2 : ℝ) * ((1 - s) ^ (-x - 1) / s ^ (-x - 1) * s ^ (-(x + y)))
        = (s ^ (-2 : ℝ) * s ^ (-(-x - 1)) * s ^ (-(x + y))) * (1 - s) ^ (-x - 1) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le]; ring
      _ = s ^ (-y - 1) * (1 - s) ^ (-x - 1) := by
          rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; congr 2; ring
  have hsub2 : (∫ t in Ioo (0 : ℝ) 1, t ^ (-y - 1) * (1 + t) ^ (x + y)) =
      ∫ s in Ioo (0 : ℝ) (1 / 2), s ^ (-y - 1) * (1 - s) ^ (-x - 1) := by
    have himg : (fun s : ℝ ↦ (1 - s)⁻¹ - 1) '' Ioo (0 : ℝ) (1 / 2) = Ioo (0 : ℝ) 1 := by
      ext t; simp only [mem_image, mem_Ioo]; constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨sub_pos.mpr ((one_lt_inv₀ (by linarith [hs.2])).mpr (by linarith [hs.1])),
          by
            rw [sub_lt_iff_lt_add, inv_lt_comm₀ (by linarith [hs.2]) (by norm_num)]
            linarith [hs.2]⟩
      · rintro ⟨h0, h1⟩
        refine ⟨1 - (t + 1)⁻¹, ⟨?_, ?_⟩, by rw [sub_sub_cancel, inv_inv]; ring⟩
        · rw [sub_pos]; exact inv_lt_one_of_one_lt₀ (by linarith)
        · rw [sub_lt_comm, lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
    have hderiv : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
        HasDerivWithinAt (fun s : ℝ ↦ (1 - s)⁻¹ - 1) (((1 - s) ^ 2)⁻¹) (Ioo 0 (1 / 2)) s :=
      fun s hs ↦ by
        have h1s : 1 - s ≠ 0 := by linarith [hs.2]
        have hd := ((hasDerivAt_id s).const_sub 1).inv h1s |>.sub_const 1
        simpa [neg_neg] using hd.hasDerivWithinAt
    have hinj : InjOn (fun s : ℝ ↦ (1 - s)⁻¹ - 1) (Ioo (0 : ℝ) (1 / 2)) :=
      fun s₁ hs₁ s₂ hs₂ h ↦ by
      have hs1 : (1 - s₁)⁻¹ = (1 - s₂)⁻¹ := by linarith
      linarith [inv_injective hs1]
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have h1s0 : 0 < 1 - s := by linarith [hs.2]
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos h1s0)),
      show ((1 - s) ^ 2)⁻¹ = (1 - s) ^ (-2 : ℝ) by
        rw [← Real.rpow_natCast (1 - s) 2, ← Real.rpow_neg h1s0.le]; norm_num,
      show (1 - s)⁻¹ - 1 = s / (1 - s) by field_simp [h1s0.ne']; ring,
      show 1 + s / (1 - s) = (1 - s)⁻¹ by field_simp [h1s0.ne']; ring,
      Real.div_rpow hs.1.le h1s0.le, Real.inv_rpow h1s0.le, ← Real.rpow_neg h1s0.le]
    calc (1 - s) ^ (-2 : ℝ) * (s ^ (-y - 1) / (1 - s) ^ (-y - 1) * (1 - s) ^ (-(x + y)))
        = s ^ (-y - 1) * ((1 - s) ^ (-2 : ℝ) * (1 - s) ^ (-(-y - 1)) * (1 - s) ^ (-(x + y))) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg h1s0.le]; ring
      _ = s ^ (-y - 1) * (1 - s) ^ (-x - 1) := by
          rw [← Real.rpow_add h1s0, ← Real.rpow_add h1s0]; congr 2; ring
  have hsplit_beta :
      (∫ s in Ioo (0 : ℝ) (1 / 2), s ^ (-y - 1) * (1 - s) ^ (-x - 1)) +
        (∫ s in Ioo (1 / 2 : ℝ) 1, s ^ (-y - 1) * (1 - s) ^ (-x - 1)) =
      Real.Gamma (-y) * Real.Gamma (-x) / Real.Gamma (-(x + y)) := by
    rw [← MeasureTheory.integral_Ico_eq_integral_Ioo (x := (1 / 2 : ℝ)) (y := 1),
      ← MeasureTheory.setIntegral_union
        (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h1.2.not_ge h2.1) measurableSet_Ico
        (hint_beta.mono_set (Set.Ioo_subset_Ioo_right (by norm_num)))
        (hint_beta.mono_set (Set.Ico_subset_Ioo (by norm_num) le_rfl)),
      Ioo_union_Ico_eq_Ioo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
      hbeta_val]
  have hint_pow : ∀ u : ℝ, u < 0 → (∫ t in Ioo (0 : ℝ) 1, t ^ (-u - 1)) = -1 / u := fun u hu ↦ by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      _root_.integral_rpow (Or.inl (by linarith)), show -u - 1 + 1 = -u by ring, Real.one_rpow,
      Real.zero_rpow (by linarith)]
    field_simp [hu.ne]; ring
  have hK1 :=
    kolbig_real_integral_eq (⟨by linarith [hx.1], hx.2⟩ : x ∈ Ioo (-1 / 2 : ℝ) 0) (x + y)
  have hK2 :=
    kolbig_real_integral_eq (⟨by linarith [hy.1], hy.2⟩ : y ∈ Ioo (-1 / 2 : ℝ) 0) (x + y)
  have hK1' : (∫ t in Ioo (0 : ℝ) 1, t ^ (-x - 1) * ((1 + t) ^ (x + y) - 1)) =
      (∫ t in Ioo (0 : ℝ) 1, t ^ (-x - 1) * (1 + t) ^ (x + y)) - (-1 / x) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun t _ ↦ by dsimp only; ring : EqOn _
        (fun t : ℝ ↦ t ^ (-x - 1) * (1 + t) ^ (x + y) - t ^ (-x - 1)) (Ioo 0 1)),
      integral_sub (hint_prod x hx.2) (integrableOn_rpow_Ioo (by linarith [hx.2]) zero_le_one),
      hint_pow x hx.2]
  have hK2' : (∫ t in Ioo (0 : ℝ) 1, t ^ (-y - 1) * ((1 + t) ^ (x + y) - 1)) =
      (∫ t in Ioo (0 : ℝ) 1, t ^ (-y - 1) * (1 + t) ^ (x + y)) - (-1 / y) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun t _ ↦ by dsimp only; ring : EqOn _
        (fun t : ℝ ↦ t ^ (-y - 1) * (1 + t) ^ (x + y) - t ^ (-y - 1)) (Ioo 0 1)),
      integral_sub (hint_prod y hy.2) (integrableOn_rpow_Ioo (by linarith [hy.2]) zero_le_one),
      hint_pow y hy.2]
  have hGx : x * Real.Gamma (-x) = -Real.Gamma (1 - x) := by
    have h := Real.Gamma_add_one hx_pos.ne'; rw [show (-x) + 1 = 1 - x by ring] at h; linarith
  have hGy : y * Real.Gamma (-y) = -Real.Gamma (1 - y) := by
    have h := Real.Gamma_add_one hy_pos.ne'; rw [show (-y) + 1 = 1 - y by ring] at h; linarith
  have hGxy : (-(x + y)) * Real.Gamma (-(x + y)) = Real.Gamma (1 - (x + y)) := by
    have h := Real.Gamma_add_one (neg_ne_zero.mpr hxy_ne)
    rw [show -(x + y) + 1 = 1 - (x + y) by ring] at h; exact h.symm
  have hsum_K : y * (∑' p : ℕ × ℕ,
        kolbigSigma (p.1 + 1) (p.2 + 1) * x ^ (p.1 + 1) * (x + y) ^ (p.2 + 1)) +
      x * (∑' p : ℕ × ℕ,
        kolbigSigma (p.1 + 1) (p.2 + 1) * y ^ (p.1 + 1) * (x + y) ^ (p.2 + 1)) =
      (x + y) * (1 - Real.Gamma (1 - x) * Real.Gamma (1 - y) / Real.Gamma (1 - (x + y))) := by
    rw [hK1, hK2, hK1', hK2', hsub1, hsub2]
    have hcomb : y * (x * ((∫ s in Ioo (1 / 2 : ℝ) 1,
          s ^ (-y - 1) * (1 - s) ^ (-x - 1)) - -1 / x)) +
        x * (y * ((∫ s in Ioo (0 : ℝ) (1 / 2), s ^ (-y - 1) * (1 - s) ^ (-x - 1)) - -1 / y)) =
        x * y * ((∫ s in Ioo (0 : ℝ) (1 / 2), s ^ (-y - 1) * (1 - s) ^ (-x - 1)) +
          (∫ s in Ioo (1 / 2 : ℝ) 1, s ^ (-y - 1) * (1 - s) ^ (-x - 1))) + (x + y) := by
      field_simp [hx.2.ne, hy.2.ne]; ring
    rw [hcomb, hsplit_beta]
    have hGratio : x * y * (Real.Gamma (-y) * Real.Gamma (-x) / Real.Gamma (-(x + y))) =
        -(x + y) * (Real.Gamma (1 - x) * Real.Gamma (1 - y) / Real.Gamma (1 - (x + y))) := by
      have hGxy_ne : Real.Gamma (-(x + y)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [hx.2, hy.2])).ne'
      have hG1xy_ne : Real.Gamma (1 - (x + y)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [hx.2, hy.2])).ne'
      rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hGxy_ne hG1xy_ne]
      calc x * y * (Real.Gamma (-y) * Real.Gamma (-x)) * Real.Gamma (1 - (x + y))
          = (x * Real.Gamma (-x)) * (y * Real.Gamma (-y)) *
              (-(x + y) * Real.Gamma (-(x + y))) := by
            rw [hGxy]; ring
        _ = (-(x + y)) * (Real.Gamma (1 - x) * Real.Gamma (1 - y)) * Real.Gamma (-(x + y)) := by
            rw [hGx, hGy]; ring
    rw [hGratio]; ring
  have hbbb_gamma := (hasSum_multipleZeta_cons_replicate_one_gamma_real (x := x) (y := y)
    (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (abs_lt.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)).tsum_eq
  rw [← hbbb_gamma] at hsum_K
  have hfact1 : (x + y) * (∑' p : ℕ × ℕ,
      kolbigSigma (p.1 + 1) (p.2 + 1) * x ^ (p.1 + 1) * y * (x + y) ^ p.2) =
      y * (∑' p : ℕ × ℕ,
        kolbigSigma (p.1 + 1) (p.2 + 1) * x ^ (p.1 + 1) * (x + y) ^ (p.2 + 1)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_; rw [pow_succ]; ring
  have hfact2 : (x + y) * (∑' p : ℕ × ℕ,
      kolbigSigma (p.1 + 1) (p.2 + 1) * y ^ (p.1 + 1) * x * (x + y) ^ p.2) =
      x * (∑' p : ℕ × ℕ,
        kolbigSigma (p.1 + 1) (p.2 + 1) * y ^ (p.1 + 1) * (x + y) ^ (p.2 + 1)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_; rw [pow_succ]; ring
  rw [← hfact1, ← hfact2, ← mul_add] at hsum_K
  exact mul_left_cancel₀ hxy_ne hsum_K

/-- Kölbig's inversion formula: for all integers $j \ge 1$ and $k \ge 1$,
$$\sum_{\nu=1}^{j} \binom{j + k - \nu - 1}{k - 1} (-1)^{j + k - \nu}\,
    \mathrm{Re}\, S_{\nu, j + k - \nu}(-1)
  + \sum_{\nu=1}^{k} \binom{j + k - \nu - 1}{j - 1} (-1)^{j + k - \nu}\,
    \mathrm{Re}\, S_{\nu, j + k - \nu}(-1)
  = \mathrm{Re}\, S_{j, k}(1).$$ -/
theorem kolbig_inversion {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (∑ ν ∈ Finset.Icc 1 j,
        ((j + k - ν - 1).choose (k - 1) : ℝ) *
          ((-1 : ℝ) ^ (j + k - ν) * (nielsenPolylog ν (j + k - ν) (-1)).re)) +
      (∑ ν ∈ Finset.Icc 1 k,
        ((j + k - ν - 1).choose (j - 1) : ℝ) *
          ((-1 : ℝ) ^ (j + k - ν) * (nielsenPolylog ν (j + k - ν) (-1)).re)) =
      (nielsenPolylog j k 1).re := by
  set N : ℕ := j + k
  set P₁ : MvPolynomial (Fin 2) ℝ :=
    ∑ p ∈ Finset.range N ×ˢ Finset.range N,
      if p.1 + p.2 + 2 ≤ N then
        MvPolynomial.C (kolbigSigma (p.1 + 1) (p.2 + 1)) *
          MvPolynomial.X (0 : Fin 2) ^ (p.1 + 1) * MvPolynomial.X (1 : Fin 2) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ p.2
      else 0
  set P₂ : MvPolynomial (Fin 2) ℝ :=
    ∑ p ∈ Finset.range N ×ˢ Finset.range N,
      if p.1 + p.2 + 2 ≤ N then
        MvPolynomial.C (kolbigSigma (p.1 + 1) (p.2 + 1)) *
          MvPolynomial.X (1 : Fin 2) ^ (p.1 + 1) * MvPolynomial.X (0 : Fin 2) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ p.2
      else 0
  set P₃ : MvPolynomial (Fin 2) ℝ :=
    ∑ p ∈ Finset.range N ×ˢ Finset.range N,
      if p.1 + p.2 + 2 ≤ N then
        MvPolynomial.C (multipleZeta ((p.1 + 2) :: List.replicate p.2 1)) *
          MvPolynomial.X (0 : Fin 2) ^ (p.1 + 1) * MvPolynomial.X (1 : Fin 2) ^ (p.2 + 1)
      else 0
  have hbound : ∀ u ∈ Ioo (-1 / 3 : ℝ) 0, ∀ v ∈ Ioo (-1 / 3 : ℝ) 0,
      ∃ C : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1,
        |MvPolynomial.eval ![z * u, z * v] (P₁ + P₂ - P₃)| ≤ C * z ^ (N + 1) := by
    intro u hu v hv
    have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv_abs : |v| < 1 := abs_lt.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hM1_sum : Summable fun p : ℕ × ℕ ↦
        kolbigSigma (p.1 + 1) (p.2 + 1) * |u| ^ (p.1 + 1) * |v| * |u + v| ^ p.2 := by
      have hs := (summable_kolbigSigma_real_nonneg (abs_nonneg u) hu_abs (abs_nonneg (u + v)))
      have heq : (fun p : ℕ × ℕ ↦
          kolbigSigma (p.1 + 1) (p.2 + 1) * |u| ^ (p.1 + 1) * |v| * |u + v| ^ p.2) =
          fun p : ℕ × ℕ ↦
            (|v| / |u + v|) *
              (kolbigSigma (p.1 + 1) (p.2 + 1) * |u| ^ (p.1 + 1) * |u + v| ^ (p.2 + 1)) := by
        ext p; have huv_ne : |u + v| ≠ 0 := abs_ne_zero.mpr (by linarith [hu.2, hv.2])
        rw [pow_succ |u + v| p.2]; field_simp [huv_ne]
      rw [heq]; exact hs.mul_left _
    have hM2_sum : Summable fun p : ℕ × ℕ ↦
        kolbigSigma (p.1 + 1) (p.2 + 1) * |v| ^ (p.1 + 1) * |u| * |u + v| ^ p.2 := by
      have hs := (summable_kolbigSigma_real_nonneg (abs_nonneg v) hv_abs (abs_nonneg (u + v)))
      have heq : (fun p : ℕ × ℕ ↦
          kolbigSigma (p.1 + 1) (p.2 + 1) * |v| ^ (p.1 + 1) * |u| * |u + v| ^ p.2) =
          fun p : ℕ × ℕ ↦
            (|u| / |u + v|) *
              (kolbigSigma (p.1 + 1) (p.2 + 1) * |v| ^ (p.1 + 1) * |u + v| ^ (p.2 + 1)) := by
        ext p; have huv_ne : |u + v| ≠ 0 := abs_ne_zero.mpr (by linarith [hu.2, hv.2])
        rw [pow_succ |u + v| p.2]; field_simp [huv_ne]
      rw [heq]; exact hs.mul_left _
    have hM3_sum : Summable fun p : ℕ × ℕ ↦
        multipleZeta ((p.1 + 2) :: List.replicate p.2 1) * |u| ^ (p.1 + 1) * |v| ^ (p.2 + 1) :=
      summable_multipleZeta_cons_replicate_one_real_nonneg
        (abs_nonneg u) hu_abs (abs_nonneg v) hv_abs
    refine ⟨(∑' p : ℕ × ℕ,
          kolbigSigma (p.1 + 1) (p.2 + 1) * |u| ^ (p.1 + 1) * |v| * |u + v| ^ p.2) +
        (∑' p : ℕ × ℕ,
          kolbigSigma (p.1 + 1) (p.2 + 1) * |v| ^ (p.1 + 1) * |u| * |u + v| ^ p.2) +
        (∑' p : ℕ × ℕ, multipleZeta ((p.1 + 2) :: List.replicate p.2 1) * |u| ^ (p.1 + 1) *
          |v| ^ (p.2 + 1)), fun z hz ↦ ?_⟩
    have hzu_mem : z * u ∈ Ioo (-1 / 3 : ℝ) 0 :=
      ⟨by nlinarith [hu.1, hz.1, hz.2], mul_neg_of_pos_of_neg hz.1 hu.2⟩
    have hzv_mem : z * v ∈ Ioo (-1 / 3 : ℝ) 0 :=
      ⟨by nlinarith [hv.1, hz.1, hz.2], mul_neg_of_pos_of_neg hz.1 hv.2⟩
    let s : Finset (ℕ × ℕ) :=
      (Finset.range N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦ p.1 + p.2 + 2 ≤ N
    let f₁ : ℕ × ℕ → ℝ := fun p ↦
      kolbigSigma (p.1 + 1) (p.2 + 1) * (z * u) ^ (p.1 + 1) * (z * v) * (z * u + z * v) ^ p.2
    let f₂ : ℕ × ℕ → ℝ := fun p ↦
      kolbigSigma (p.1 + 1) (p.2 + 1) * (z * v) ^ (p.1 + 1) * (z * u) * (z * u + z * v) ^ p.2
    let f₃ : ℕ × ℕ → ℝ := fun p ↦
      multipleZeta ((p.1 + 2) :: List.replicate p.2 1) * (z * u) ^ (p.1 + 1) * (z * v) ^ (p.2 + 1)
    have hf1_sum : Summable f₁ := by
      refine Summable.of_norm (hM1_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
      dsimp only [f₁]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (kolbigSigma_nonneg _ _), abs_pow, abs_pow,
        ← mul_add, abs_mul, abs_mul, abs_mul, abs_of_pos hz.1, mul_pow, mul_pow]
      have hzpow : z ^ (p.1 + 1) * z * z ^ p.2 ≤ 1 := by
        rw [← pow_succ, ← pow_add]; exact pow_le_one₀ hz.1.le hz.2.le
      calc kolbigSigma (p.1 + 1) (p.2 + 1) * (z ^ (p.1 + 1) * |u| ^ (p.1 + 1)) * (z * |v|) *
            (z ^ p.2 * |u + v| ^ p.2)
          = (z ^ (p.1 + 1) * z * z ^ p.2) *
              (kolbigSigma (p.1 + 1) (p.2 + 1) * |u| ^ (p.1 + 1) * |v| * |u + v| ^ p.2) := by
            ring
        _ ≤ 1 * (kolbigSigma (p.1 + 1) (p.2 + 1) * |u| ^ (p.1 + 1) * |v| * |u + v| ^ p.2) := by
            gcongr; exact mul_nonneg (mul_nonneg (mul_nonneg (kolbigSigma_nonneg _ _)
              (pow_nonneg (abs_nonneg u) _)) (abs_nonneg v)) (pow_nonneg (abs_nonneg _) _)
        _ = _ := one_mul _
    have hf2_sum : Summable f₂ := by
      refine Summable.of_norm (hM2_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
      dsimp only [f₂]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (kolbigSigma_nonneg _ _), abs_pow, abs_pow,
        ← mul_add, abs_mul, abs_mul, abs_mul, abs_of_pos hz.1, mul_pow, mul_pow]
      have hzpow : z ^ (p.1 + 1) * z * z ^ p.2 ≤ 1 := by
        rw [← pow_succ, ← pow_add]; exact pow_le_one₀ hz.1.le hz.2.le
      calc kolbigSigma (p.1 + 1) (p.2 + 1) * (z ^ (p.1 + 1) * |v| ^ (p.1 + 1)) * (z * |u|) *
            (z ^ p.2 * |u + v| ^ p.2)
          = (z ^ (p.1 + 1) * z * z ^ p.2) *
              (kolbigSigma (p.1 + 1) (p.2 + 1) * |v| ^ (p.1 + 1) * |u| * |u + v| ^ p.2) := by ring
        _ ≤ _ := by
          simpa using mul_le_mul_of_nonneg_right hzpow (mul_nonneg (mul_nonneg
            (mul_nonneg (kolbigSigma_nonneg _ _) (pow_nonneg (abs_nonneg v) _)) (abs_nonneg u))
            (pow_nonneg (abs_nonneg _) _))
    have hf3_sum : Summable f₃ := by
      refine Summable.of_norm ((summable_multipleZeta_cons_replicate_one_real_nonneg
        (abs_nonneg (z * u))
        (by rw [abs_mul, abs_of_pos hz.1]; nlinarith [abs_nonneg u, hz.1, hz.2, hu_abs])
        (abs_nonneg (z * v))
        (by rw [abs_mul, abs_of_pos hz.1]; nlinarith [abs_nonneg v, hz.1, hz.2, hv_abs])).congr
        fun p ↦ ?_)
      dsimp only [f₃]
      conv_rhs =>
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (multipleZeta_nonneg _),
          abs_pow, abs_pow]
    have he1 : MvPolynomial.eval ![z * u, z * v] P₁ = ∑ p ∈ s, f₁ p := by
      dsimp only [P₁, s, f₁]; rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs
      · simp only [map_mul, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      · simp
    have he2 : MvPolynomial.eval ![z * u, z * v] P₂ = ∑ p ∈ s, f₂ p := by
      dsimp only [P₂, s, f₂]; rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs
      · simp only [map_mul, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      · simp
    have he3 : MvPolynomial.eval ![z * u, z * v] P₃ = ∑ p ∈ s, f₃ p := by
      dsimp only [P₃, s, f₃]; rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs
      · simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      · simp
    have herr1 : |MvPolynomial.eval ![z * u, z * v] P₁ - ∑' p : ℕ × ℕ, f₁ p| ≤
        (∑' p : ℕ × ℕ, kolbigSigma (p.1 + 1) (p.2 + 1) * |u| ^ (p.1 + 1) * |v| * |u + v| ^ p.2) *
          z ^ (N + 1) := by
      rw [he1]
      refine abs_sum_sub_tsum_le_of_compl_le s (pow_nonneg hz.1.le _) hf1_sum hM1_sum
        (fun p ↦ mul_nonneg (mul_nonneg (mul_nonneg (kolbigSigma_nonneg _ _)
          (pow_nonneg (abs_nonneg u) _)) (abs_nonneg v)) (pow_nonneg (abs_nonneg _) _))
        fun p hp ↦ ?_
      have hp_not : ¬(p.1 < N ∧ p.2 < N ∧ p.1 + p.2 + 2 ≤ N) := by
        simpa [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range] using hp
      have hdeg : N + 1 ≤ p.1 + p.2 + 2 := by omega
      dsimp only [f₁]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (kolbigSigma_nonneg _ _),
        abs_pow, abs_pow, ← mul_add, abs_mul, abs_mul, abs_mul, abs_of_pos hz.1, mul_pow, mul_pow]
      have hzpow : z ^ (p.1 + 1) * z * z ^ p.2 ≤ z ^ (N + 1) := by
        rw [← pow_succ, ← pow_add, show p.1 + 1 + 1 + p.2 = p.1 + p.2 + 2 by omega]
        exact pow_le_pow_of_le_one hz.1.le hz.2.le hdeg
      calc kolbigSigma (p.1 + 1) (p.2 + 1) * (z ^ (p.1 + 1) * |u| ^ (p.1 + 1)) * (z * |v|) *
            (z ^ p.2 * |u + v| ^ p.2)
          = (z ^ (p.1 + 1) * z * z ^ p.2) *
              (kolbigSigma (p.1 + 1) (p.2 + 1) * |u| ^ (p.1 + 1) * |v| * |u + v| ^ p.2) := by ring
        _ ≤ z ^ (N + 1) * _ := mul_le_mul_of_nonneg_right hzpow (mul_nonneg (mul_nonneg
            (mul_nonneg (kolbigSigma_nonneg _ _) (pow_nonneg (abs_nonneg u) _)) (abs_nonneg v))
            (pow_nonneg (abs_nonneg _) _))
    have herr2 : |MvPolynomial.eval ![z * u, z * v] P₂ - ∑' p : ℕ × ℕ, f₂ p| ≤
        (∑' p : ℕ × ℕ, kolbigSigma (p.1 + 1) (p.2 + 1) * |v| ^ (p.1 + 1) * |u| * |u + v| ^ p.2) *
          z ^ (N + 1) := by
      rw [he2]
      refine abs_sum_sub_tsum_le_of_compl_le s (pow_nonneg hz.1.le _) hf2_sum hM2_sum
        (fun p ↦ mul_nonneg (mul_nonneg (mul_nonneg (kolbigSigma_nonneg _ _)
          (pow_nonneg (abs_nonneg v) _)) (abs_nonneg u)) (pow_nonneg (abs_nonneg _) _))
        fun p hp ↦ ?_
      have hp_not : ¬(p.1 < N ∧ p.2 < N ∧ p.1 + p.2 + 2 ≤ N) := by
        simpa [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range] using hp
      have hdeg : N + 1 ≤ p.1 + p.2 + 2 := by omega
      dsimp only [f₂]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (kolbigSigma_nonneg _ _),
        abs_pow, abs_pow, ← mul_add, abs_mul, abs_mul, abs_mul, abs_of_pos hz.1, mul_pow, mul_pow]
      have hzpow : z ^ (p.1 + 1) * z * z ^ p.2 ≤ z ^ (N + 1) := by
        rw [← pow_succ, ← pow_add, show p.1 + 1 + 1 + p.2 = p.1 + p.2 + 2 by omega]
        exact pow_le_pow_of_le_one hz.1.le hz.2.le hdeg
      calc kolbigSigma (p.1 + 1) (p.2 + 1) * (z ^ (p.1 + 1) * |v| ^ (p.1 + 1)) * (z * |u|) *
            (z ^ p.2 * |u + v| ^ p.2)
          = (z ^ (p.1 + 1) * z * z ^ p.2) *
              (kolbigSigma (p.1 + 1) (p.2 + 1) * |v| ^ (p.1 + 1) * |u| * |u + v| ^ p.2) := by ring
        _ ≤ z ^ (N + 1) * _ := mul_le_mul_of_nonneg_right hzpow (mul_nonneg (mul_nonneg
            (mul_nonneg (kolbigSigma_nonneg _ _) (pow_nonneg (abs_nonneg v) _)) (abs_nonneg u))
            (pow_nonneg (abs_nonneg _) _))
    have herr3 : |MvPolynomial.eval ![z * u, z * v] P₃ - ∑' p : ℕ × ℕ, f₃ p| ≤
        (∑' p : ℕ × ℕ, multipleZeta ((p.1 + 2) :: List.replicate p.2 1) * |u| ^ (p.1 + 1) *
          |v| ^ (p.2 + 1)) * z ^ (N + 1) := by
      rw [he3]
      refine abs_sum_sub_tsum_le_of_compl_le s (pow_nonneg hz.1.le _) hf3_sum hM3_sum
        (fun p ↦ mul_nonneg (mul_nonneg (multipleZeta_nonneg _) (pow_nonneg (abs_nonneg u) _))
          (pow_nonneg (abs_nonneg v) _)) fun p hp ↦ ?_
      have hp_not : ¬(p.1 < N ∧ p.2 < N ∧ p.1 + p.2 + 2 ≤ N) := by
        simpa [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range] using hp
      have hdeg : N + 1 ≤ p.1 + p.2 + 2 := by omega
      dsimp only [f₃]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (multipleZeta_nonneg _),
        abs_pow, abs_pow, abs_mul, abs_mul, abs_of_pos hz.1, mul_pow, mul_pow]
      have hzpow : z ^ (p.1 + 1) * z ^ (p.2 + 1) ≤ z ^ (N + 1) := by
        rw [← pow_add, show p.1 + 1 + (p.2 + 1) = p.1 + p.2 + 2 by omega]
        exact pow_le_pow_of_le_one hz.1.le hz.2.le hdeg
      calc multipleZeta ((p.1 + 2) :: List.replicate p.2 1) *
            (z ^ (p.1 + 1) * |u| ^ (p.1 + 1)) * (z ^ (p.2 + 1) * |v| ^ (p.2 + 1))
          = (z ^ (p.1 + 1) * z ^ (p.2 + 1)) *
              (multipleZeta ((p.1 + 2) :: List.replicate p.2 1) *
                |u| ^ (p.1 + 1) * |v| ^ (p.2 + 1)) := by ring
        _ ≤ z ^ (N + 1) * _ := mul_le_mul_of_nonneg_right hzpow (mul_nonneg (mul_nonneg
            (multipleZeta_nonneg _) (pow_nonneg (abs_nonneg u) _)) (pow_nonneg (abs_nonneg v) _))
    have hbeta : (∑' p : ℕ × ℕ, f₁ p) + (∑' p : ℕ × ℕ, f₂ p) = ∑' p : ℕ × ℕ, f₃ p :=
      kolbig_beta_identity hzu_mem hzv_mem
    have hev_eq : MvPolynomial.eval ![z * u, z * v] (P₁ + P₂ - P₃) =
        (MvPolynomial.eval ![z * u, z * v] P₁ - ∑' p : ℕ × ℕ, f₁ p) +
          (MvPolynomial.eval ![z * u, z * v] P₂ - ∑' p : ℕ × ℕ, f₂ p) -
          (MvPolynomial.eval ![z * u, z * v] P₃ - ∑' p : ℕ × ℕ, f₃ p) := by
      rw [map_sub, map_add]; linarith
    rw [hev_eq]
    exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add herr1 herr2)) herr3).trans_eq (by ring))
  let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 k
  have he₀ : e₀.degree ≤ N := by rw [fin2_degree]; simp [e₀, N]
  have he₀0 : e₀ 0 = j := by simp [e₀]
  have he₀1 : e₀ 1 = k := by simp [e₀]
  have hzero := coeff_eq_zero_of_eval_scale_bound (by norm_num : (-1 / 3 : ℝ) < 0) zero_lt_one
    hbound he₀
  rw [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hzero
  have hP1 : P₁.coeff e₀ = ∑ ν ∈ Finset.Icc 1 j,
      ((j + k - ν - 1).choose (k - 1) : ℝ) * kolbigSigma ν (j + k - ν) := by
    dsimp only [P₁]; rw [MvPolynomial.coeff_sum]
    have hterm : ∀ p ∈ Finset.range N ×ˢ Finset.range N,
        (if p.1 + p.2 + 2 ≤ N then
          MvPolynomial.C (kolbigSigma (p.1 + 1) (p.2 + 1)) *
            MvPolynomial.X (0 : Fin 2) ^ (p.1 + 1) * MvPolynomial.X (1 : Fin 2) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ p.2
        else 0).coeff e₀ =
        if p.1 + 1 ≤ j ∧ p.2 = j + k - (p.1 + 1) - 1 then
          ((j + k - (p.1 + 1) - 1).choose (k - 1) : ℝ) * kolbigSigma (p.1 + 1) (j + k - (p.1 + 1))
        else 0 := fun p _ ↦ by
      split_ifs with hp hmatch hmatch
      · rw [mul_assoc (MvPolynomial.C _), mul_assoc (MvPolynomial.C _),
          MvPolynomial.X_pow_eq_monomial]
        nth_rw 1 [MvPolynomial.X]
        rw [MvPolynomial.monomial_mul_monomial, one_mul, ← mul_assoc (MvPolynomial.C _),
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial_mul']
        have hle : Finsupp.single (0 : Fin 2) (p.1 + 1) + Finsupp.single 1 1 ≤ e₀ := fun i ↦ by
          fin_cases i <;> simp [e₀, hmatch.1, hk]
        have hs0 :
            ((e₀ - (Finsupp.single 0 (p.1 + 1) + Finsupp.single 1 1) : Fin 2 →₀ ℕ)) 0 =
              j - (p.1 + 1) := by
          simp [e₀]
        have heq_p2 :
            ((e₀ - (Finsupp.single 0 (p.1 + 1) + Finsupp.single 1 1) : Fin 2 →₀ ℕ)) 0 +
              ((e₀ - (Finsupp.single 0 (p.1 + 1) + Finsupp.single 1 1) : Fin 2 →₀ ℕ)) 1 =
              p.2 := by
          simp [e₀]; omega
        rw [ite_eq_left hle, MvPolynomial.coeff_add_pow]
        simp only [Finset.mem_antidiagonal, heq_p2, ↓reduceIte]
        rw [hs0, show p.2 + 1 = j + k - (p.1 + 1) by omega, hmatch.2,
          Nat.choose_symm_of_eq_add
            (by omega : j + k - (p.1 + 1) - 1 = j - (p.1 + 1) + (k - 1))]
        ring
      · rw [mul_assoc (MvPolynomial.C _), mul_assoc (MvPolynomial.C _),
          MvPolynomial.X_pow_eq_monomial]
        nth_rw 1 [MvPolynomial.X]
        rw [MvPolynomial.monomial_mul_monomial, one_mul, ← mul_assoc (MvPolynomial.C _),
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial_mul']
        by_cases hle : Finsupp.single (0 : Fin 2) (p.1 + 1) + Finsupp.single 1 1 ≤ e₀
        · have hp1 : p.1 + 1 ≤ j := by simpa [e₀] using hle 0
          have hne_p2 :
              ((e₀ - (Finsupp.single 0 (p.1 + 1) + Finsupp.single 1 1) : Fin 2 →₀ ℕ)) 0 +
                ((e₀ - (Finsupp.single 0 (p.1 + 1) + Finsupp.single 1 1) : Fin 2 →₀ ℕ)) 1 ≠
                p.2 := by
            simp [e₀]; omega
          rw [ite_eq_left hle, MvPolynomial.coeff_add_pow]
          simp only [Finset.mem_antidiagonal, hne_p2, ↓reduceIte, Nat.cast_zero, mul_zero]
        · rw [ite_eq_right hle]
      · exfalso; apply hp; omega
      · simp
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_product_right, Finset.sum_comm]
    have hsum_in : ∀ a ∈ Finset.range N,
        (∑ b ∈ Finset.range N,
          if a + 1 ≤ j ∧ b = j + k - (a + 1) - 1 then
            ((j + k - (a + 1) - 1).choose (k - 1) : ℝ) * kolbigSigma (a + 1) (j + k - (a + 1))
          else 0) =
        if a + 1 ≤ j then
          ((j + k - (a + 1) - 1).choose (k - 1) : ℝ) * kolbigSigma (a + 1) (j + k - (a + 1))
        else 0 := fun a _ ↦ by
      by_cases ha : a + 1 ≤ j
      · rw [ite_eq_left ha, Finset.sum_eq_single (j + k - (a + 1) - 1)]
        · rw [ite_eq_left ⟨ha, rfl⟩]
        · intro b _ hb; rw [ite_eq_right (fun h ↦ hb h.2)]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
      · rw [ite_eq_right ha]; exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (fun h ↦ ha h.1)
    rw [Finset.sum_congr rfl hsum_in, ← Finset.sum_filter,
      Finset.sum_nbij (fun a ↦ a + 1)]
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
      exact Finset.mem_Icc.mpr ⟨by omega, ha.2⟩
    · intro a _ b _ h; dsimp only at h; omega
    · intro ν hν; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hν
      dsimp only [N]
      exact ⟨ν - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
        by dsimp only; omega⟩
    · intro _ _; rfl
  have hP2 : P₂.coeff e₀ = ∑ ν ∈ Finset.Icc 1 k,
      ((j + k - ν - 1).choose (j - 1) : ℝ) * kolbigSigma ν (j + k - ν) := by
    dsimp only [P₂]; rw [MvPolynomial.coeff_sum]
    have hterm : ∀ p ∈ Finset.range N ×ˢ Finset.range N,
        (if p.1 + p.2 + 2 ≤ N then
          MvPolynomial.C (kolbigSigma (p.1 + 1) (p.2 + 1)) *
            MvPolynomial.X (1 : Fin 2) ^ (p.1 + 1) * MvPolynomial.X (0 : Fin 2) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ p.2
        else 0).coeff e₀ =
        if p.1 + 1 ≤ k ∧ p.2 = j + k - (p.1 + 1) - 1 then
          ((j + k - (p.1 + 1) - 1).choose (j - 1) : ℝ) * kolbigSigma (p.1 + 1) (j + k - (p.1 + 1))
        else 0 := fun p _ ↦ by
      split_ifs with hp hmatch hmatch
      · rw [mul_assoc (MvPolynomial.C _), mul_assoc (MvPolynomial.C _),
          MvPolynomial.X_pow_eq_monomial]
        nth_rw 1 [MvPolynomial.X]
        rw [MvPolynomial.monomial_mul_monomial, one_mul, ← mul_assoc (MvPolynomial.C _),
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial_mul']
        have hle : Finsupp.single (1 : Fin 2) (p.1 + 1) + Finsupp.single 0 1 ≤ e₀ := fun i ↦ by
          fin_cases i <;> simp [e₀, hmatch.1, hj]
        have hs0 :
            ((e₀ - (Finsupp.single 1 (p.1 + 1) + Finsupp.single 0 1) : Fin 2 →₀ ℕ)) 0 =
              j - 1 := by
          simp [e₀]
        have heq_p2 :
            ((e₀ - (Finsupp.single 1 (p.1 + 1) + Finsupp.single 0 1) : Fin 2 →₀ ℕ)) 0 +
              ((e₀ - (Finsupp.single 1 (p.1 + 1) + Finsupp.single 0 1) : Fin 2 →₀ ℕ)) 1 =
              p.2 := by
          simp [e₀]; omega
        rw [ite_eq_left hle, MvPolynomial.coeff_add_pow]
        simp only [Finset.mem_antidiagonal, heq_p2, ↓reduceIte]
        rw [hs0, show p.2 + 1 = j + k - (p.1 + 1) by omega, hmatch.2]
        ring
      · rw [mul_assoc (MvPolynomial.C _), mul_assoc (MvPolynomial.C _),
          MvPolynomial.X_pow_eq_monomial]
        nth_rw 1 [MvPolynomial.X]
        rw [MvPolynomial.monomial_mul_monomial, one_mul, ← mul_assoc (MvPolynomial.C _),
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial_mul']
        by_cases hle : Finsupp.single (1 : Fin 2) (p.1 + 1) + Finsupp.single 0 1 ≤ e₀
        · have hp1 : p.1 + 1 ≤ k := by simpa [e₀] using hle 1
          have hne_p2 :
              ((e₀ - (Finsupp.single 1 (p.1 + 1) + Finsupp.single 0 1) : Fin 2 →₀ ℕ)) 0 +
                ((e₀ - (Finsupp.single 1 (p.1 + 1) + Finsupp.single 0 1) : Fin 2 →₀ ℕ)) 1 ≠
                p.2 := by
            simp [e₀]; omega
          rw [ite_eq_left hle, MvPolynomial.coeff_add_pow]
          simp only [Finset.mem_antidiagonal, hne_p2, ↓reduceIte, Nat.cast_zero, mul_zero]
        · rw [ite_eq_right hle]
      · exfalso; apply hp; omega
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_product_right, Finset.sum_comm]
    have hsum_in : ∀ a ∈ Finset.range N,
        (∑ b ∈ Finset.range N,
          if a + 1 ≤ k ∧ b = j + k - (a + 1) - 1 then
            ((j + k - (a + 1) - 1).choose (j - 1) : ℝ) * kolbigSigma (a + 1) (j + k - (a + 1))
          else 0) =
        if a + 1 ≤ k then
          ((j + k - (a + 1) - 1).choose (j - 1) : ℝ) * kolbigSigma (a + 1) (j + k - (a + 1))
        else 0 := fun a _ ↦ by
      by_cases ha : a + 1 ≤ k
      · rw [ite_eq_left ha, Finset.sum_eq_single (j + k - (a + 1) - 1)]
        · rw [ite_eq_left ⟨ha, rfl⟩]
        · intro b _ hb; rw [ite_eq_right (fun h ↦ hb h.2)]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
      · rw [ite_eq_right ha]; exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (fun h ↦ ha h.1)
    rw [Finset.sum_congr rfl hsum_in, ← Finset.sum_filter,
      Finset.sum_nbij (fun a ↦ a + 1)]
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
      exact Finset.mem_Icc.mpr ⟨by omega, ha.2⟩
    · intro a _ b _ h; dsimp only at h; omega
    · intro ν hν; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hν
      dsimp only [N]
      exact ⟨ν - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
        by dsimp only; omega⟩
    · intro _ _; rfl
  have hP3 : P₃.coeff e₀ = (nielsenPolylog j k 1).re := by
    dsimp only [P₃]; rw [MvPolynomial.coeff_sum]
    have hsingle : ∀ p ∈ Finset.range N ×ˢ Finset.range N,
        (if p.1 + p.2 + 2 ≤ N then
          MvPolynomial.C (multipleZeta ((p.1 + 2) :: List.replicate p.2 1)) *
            MvPolynomial.X (0 : Fin 2) ^ (p.1 + 1) * MvPolynomial.X (1 : Fin 2) ^ (p.2 + 1)
        else 0).coeff e₀ =
        if p = (j - 1, k - 1) then multipleZeta ((j + 1) :: List.replicate (k - 1) 1) else 0 :=
      fun p _ ↦ by
        by_cases hp : p = (j - 1, k - 1)
        · subst hp
          rw [ite_eq_left (by omega : j - 1 + (k - 1) + 2 ≤ N), ite_eq_left rfl,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, mul_assoc,
            MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one,
            Nat.sub_add_cancel hj, Nat.sub_add_cancel hk, show j - 1 + 2 = j + 1 by omega]
          simp [e₀]
        · rw [ite_eq_right hp]
          split_ifs
          · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, mul_assoc,
              MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.coeff_monomial, ite_eq_right]
            intro h_eq; apply hp
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h_eq
            have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h_eq
            simp [e₀] at h0 h1; ext <;> simp <;> omega
          · simp
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩),
      nielsenPolylog_one_eq_multipleZeta hk, Complex.ofReal_re]
  rw [hP1, hP2, hP3] at hzero
  exact sub_eq_zero.mp hzero

/-- Weight-$3$ Kölbig specialization:
$2\,\mathrm{Re}\, S_{1, 2}(-1) - \mathrm{Re}\, S_{2, 1}(-1) = \zeta(3)$. -/
theorem kolbig_inversion_two_one :
    2 * (nielsenPolylog 1 2 (-1)).re - (nielsenPolylog 2 1 (-1)).re = multipleZeta [3] := by
  have h := kolbig_inversion (j := 2) (k := 1) (by omega) le_rfl
  rw [show Finset.Icc 1 2 = {1, 2} by decide, show Finset.Icc 1 1 = {1} by decide,
    Finset.sum_pair (by decide), Finset.sum_singleton,
    nielsenPolylog_one_eq_multipleZeta le_rfl, Nat.sub_self, List.replicate_zero,
    Complex.ofReal_re] at h
  norm_num only [Nat.choose] at h
  linarith
end KolbigInversion

end MultipleZeta
