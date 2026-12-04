module

public import PaperLib.Analysis.MvPolynomial.CircleZonal
public import PaperLib.Analysis.MvPolynomial.FunkHeckeGeneral
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Funk–Hecke Plane-Wave Identity and Bessel–Gegenbauer Integral

Establishes the Funk–Hecke plane-wave / Bessel–Gegenbauer integral identities for spherical
harmonics on the unit sphere $\mathbb{S}^{n-1} \subset \mathbb{R}^n$ equipped with the polar
surface measure `volume.toSphere` (Natterer 1986, Ch. VII, eq. (3.19); Seeley 1966), under
standard Lean axioms:

1. **Bessel–Gegenbauer complex exponential integral**
   (`MvPolynomial.funkHeckeEigenvalueGeneral_cexp_inner`): for $n \ge 3$, $l \in \mathbb{N}$, and
   $\lambda > 0$,
   $$(4\pi)^{(n-2)/2} \frac{l!\,\Gamma((n-2)/2)}{\Gamma(l + n - 2)}
     \int_{-1}^1 e^{i\lambda t}\,C_l^{(n-2)/2}(t)\,(1 - t^2)^{(n-3)/2}\,dt
     = (2\pi)^{n/2}\,i^l\,\lambda^{(2-n)/2}\,J_{l + (n-2)/2}(\lambda),$$
   proved by substituting Rodrigues' formula for $C_l^{(n-2)/2}$, integrating by parts $l$ times
   on $[-1, 1]$, discarding the odd sine part, evaluating the even cosine integral via Poisson's
   integral representation of $J_{l + (n-2)/2}(\lambda)$, and simplifying the Gamma prefactors via
   Legendre's duplication formula.
2. **Higher-dimensional plane-wave Funk–Hecke theorem**
   (`MvPolynomial.integral_toSphere_cexp_inner_mul_harmonic`): for $n \ge 3$, $l \in \mathbb{N}$,
   $\lambda > 0$, $\theta \in \mathbb{S}^{n-1}$, and $Y \in \mathcal{Y}_l(\mathbb{S}^{n-1})$,
   $$\int_{\mathbb{S}^{n-1}} e^{i\lambda \langle \theta, \omega \rangle}\,Y(\omega)\,
     d\sigma(\omega)
     = (2\pi)^{n/2}\,i^l\,\lambda^{(2-n)/2}\,J_{l + (n-2)/2}(\lambda)\,Y(\theta).$$
3. **Planar circle plane-wave Funk–Hecke theorem**
   (`MvPolynomial.integral_toSphere_cexp_inner_mul_harmonic_fin_two`): for $n = 2$,
   $l \in \mathbb{N}$, $\lambda > 0$, $\theta \in \mathbb{S}^1$, and
   $Y \in \mathcal{Y}_l(\mathbb{S}^1)$,
   $$\int_{\mathbb{S}^1} e^{i\lambda \langle \theta, \omega \rangle}\,Y(\omega)\,d\sigma(\omega)
     = 2\pi\,i^l\,J_l(\lambda)\,Y(\theta).$$
4. **Unified plane-wave Funk–Hecke theorem**
   (`MvPolynomial.integral_toSphere_cexp_inner_mul_harmonic_of_two_le`): combines `n = 2` and
   `3 ≤ n` into a single statement for all `2 ≤ n`.
5. **Degree-zero and three-dimensional specializations**
   (`MvPolynomial.integral_toSphere_cexp_inner_mul_harmonic_zero`,
   `MvPolynomial.integral_toSphere_cexp_inner_mul_harmonic_fin_three_zero`).

## Main declarations

* `MvPolynomial.funkHeckeEigenvalueGeneral_cexp_inner`
* `MvPolynomial.integral_toSphere_cexp_inner_mul_harmonic`
* `MvPolynomial.integral_toSphere_cexp_inner_mul_harmonic_fin_two`
* `MvPolynomial.integral_toSphere_cexp_inner_mul_harmonic_of_two_le`
* `MvPolynomial.integral_toSphere_cexp_inner_mul_harmonic_zero`
* `MvPolynomial.integral_toSphere_cexp_inner_mul_harmonic_fin_three_zero`
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped Polynomial RealInnerProductSpace

namespace MvPolynomial

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ (f t : ℂ)) volume a b :=
  ⟨hf.1.ofReal, hf.2.ofReal⟩

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

/-! ### Section 1: Complex exponential Rodrigues IBP and Bessel–Gegenbauer integral -/

section BesselGegenbauerIntegral

private lemma iteratedDeriv_one_sub_sq_eq_poly_mul {m : ℕ} {s : ℝ} :
    ∃ Q : ℝ[X], ∀ t ∈ Ioo (-1 : ℝ) 1,
      iteratedDeriv m (fun u : ℝ ↦ (1 - u ^ 2) ^ ((m : ℝ) + s)) t =
        Q.eval t * (1 - t ^ 2) ^ s := by
  induction m generalizing s with
  | zero => exact ⟨1, fun t _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨Q, hQ⟩ := ih (s := s + 1)
    refine ⟨Polynomial.C (-2 * (s + 1)) * Polynomial.X * Q +
      (1 - Polynomial.X ^ 2) * Q.derivative, fun t ht ↦ ?_⟩
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hev : iteratedDeriv m (fun u : ℝ ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + s)) =ᶠ[nhds t]
        fun u : ℝ ↦ Q.eval u * (1 - u ^ 2) ^ (s + 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      simpa only [show ((m + 1 : ℕ) : ℝ) + s = (m : ℝ) + (s + 1) by push_cast; ring] using hQ u hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hbase : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hrpow : HasDerivAt (fun u : ℝ ↦ (1 - u ^ 2) ^ (s + 1))
        ((s + 1) * (1 - t ^ 2) ^ s * (-2 * t)) t :=
      (hbase.rpow_const (p := s + 1) (Or.inl h1t.ne')).congr_deriv
        (by rw [add_sub_cancel_right]; ring)
    have hmul : HasDerivAt (fun u : ℝ ↦ Q.eval u * (1 - u ^ 2) ^ (s + 1))
        (Q.derivative.eval t * (1 - t ^ 2) ^ (s + 1) +
          Q.eval t * ((s + 1) * (1 - t ^ 2) ^ s * (-2 * t))) t := (Q.hasDerivAt t).mul hrpow
    rw [hmul.deriv, show (1 - t ^ 2) ^ (s + 1) = (1 - t ^ 2) * (1 - t ^ 2) ^ s by
      rw [Real.rpow_add_one h1t.ne']; ring]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring

private lemma intervalIntegrable_one_sub_sq_rpow_of_gt_neg_one {s : ℝ} (hs : -1 < s) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ s) volume (-1) 1 := by
  have h := Real.intervalIntegrable_poissonBesselJ (ν := s + 1 / 2) (by linarith) 0
  refine h.congr fun t _ ↦ ?_
  simp

private lemma intervalIntegrable_cexp_mul_iteratedDeriv_one_sub_sq (c : ℂ) {s : ℝ} (hs : -1 < s)
    (m : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) *
        ((iteratedDeriv m (fun u : ℝ ↦ (1 - u ^ 2) ^ ((m : ℝ) + s)) t : ℝ) : ℂ))
      volume (-1) 1 := by
  obtain ⟨Q, hQ⟩ := iteratedDeriv_one_sub_sq_eq_poly_mul (m := m) (s := s)
  have hcont : ContinuousOn (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) * ((Q.eval t : ℝ) : ℂ))
      (uIcc (-1 : ℝ) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) * ((Q.eval t : ℝ) : ℂ))
      |>.continuousOn
  have hint_w : IntervalIntegrable
      (fun t : ℝ ↦ (Complex.exp (c * (t : ℂ)) * ((Q.eval t : ℝ) : ℂ)) *
        (((1 - t ^ 2) ^ s : ℝ) : ℂ)) volume (-1) 1 :=
    have hw := intervalIntegrable_one_sub_sq_rpow_of_gt_neg_one hs
    IntervalIntegrable.continuousOn_mul ⟨hw.1.ofReal, hw.2.ofReal⟩ hcont
  refine hint_w.congr_ae ?_
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ t ∂volume, t ≠ (1 : ℝ) by rw [ae_iff]; simp),
    ae_restrict_mem measurableSet_uIoc] with t ht1 ht
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  simp only [hQ t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩, Complex.ofReal_mul, mul_assoc]

private lemma integral_cexp_ibp_one_sub_sq_step (c : ℂ) {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (c * (t : ℂ)) *
        ((iteratedDeriv (m + 1)
          (fun u : ℝ ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + s - 1)) t : ℝ) : ℂ) =
      -c * ∫ t in (-1 : ℝ)..1, Complex.exp (c * (t : ℂ)) *
        ((iteratedDeriv m
          (fun u : ℝ ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + s - 1)) t : ℝ) : ℂ) := by
  obtain ⟨Q, hQ⟩ := iteratedDeriv_one_sub_sq_eq_poly_mul (m := m) (s := s)
  let g : ℝ → ℝ := fun u ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + s - 1)
  let F : ℝ → ℂ := fun t ↦ Complex.exp (c * (t : ℂ)) * ((Q.eval t * (1 - t ^ 2) ^ s : ℝ) : ℂ)
  have hcont : ContinuousOn F (Icc (-1 : ℝ) 1) := by
    have hr : ContinuousOn (fun t : ℝ ↦ Q.eval t * (1 - t ^ 2) ^ s) (Icc (-1 : ℝ) 1) :=
      (Q.continuous.mul ((continuous_const.sub (continuous_pow 2)).rpow_const
        fun _ ↦ Or.inr hs.le)).continuousOn
    exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (c * (t : ℂ))).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn hr)
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt F (c * Complex.exp (c * (t : ℂ)) * ((iteratedDeriv m g t : ℝ) : ℂ) +
        Complex.exp (c * (t : ℂ)) * ((iteratedDeriv (m + 1) g t : ℝ) : ℂ)) t := by
    intro t ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hQeq : (fun u : ℝ ↦ Q.eval u * (1 - u ^ 2) ^ s) =ᶠ[nhds t] iteratedDeriv m g := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      dsimp only [g]
      simpa only [show ((m + 1 : ℕ) : ℝ) + s - 1 = (m : ℝ) + s by push_cast; ring] using
        (hQ u hu).symm
    have hbase : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hd_iter : HasDerivAt (fun u : ℝ ↦ Q.eval u * (1 - u ^ 2) ^ s)
        (iteratedDeriv (m + 1) g t) t := by
      rw [iteratedDeriv_succ, ← hQeq.deriv_eq]
      exact ((Q.hasDerivAt t).differentiableAt.mul
        (hbase.rpow_const (Or.inl h1t.ne')).differentiableAt).hasDerivAt
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)))
        (c * Complex.exp (c * (t : ℂ))) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      simpa [mul_comm] using hlin.cexp
    refine (hd_exp.mul hd_iter.ofReal_comp).congr_deriv ?_
    rw [hQeq.eq_of_nhds]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ c * Complex.exp (c * (t : ℂ)) *
      ((iteratedDeriv m g t : ℝ) : ℂ)) volume (-1) 1 := by
    have h := (intervalIntegrable_cexp_mul_iteratedDeriv_one_sub_sq c (s := s) (by linarith) m)
      |>.const_mul c
    refine h.congr fun t _ ↦ ?_
    dsimp only [g]
    rw [show (m : ℝ) + s = ((m + 1 : ℕ) : ℝ) + s - 1 by push_cast; ring]; ring
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) *
      ((iteratedDeriv (m + 1) g t : ℝ) : ℂ)) volume (-1) 1 := by
    simpa only [g, add_sub_assoc] using
      intervalIntegrable_cexp_mul_iteratedDeriv_one_sub_sq c (s := s - 1) (by linarith) (m + 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hcont hderiv (hint1.add hint2)
  rw [show F 1 = 0 by simp [F, Real.zero_rpow hs.ne'],
    show F (-1) = 0 by simp [F, Real.zero_rpow hs.ne'], sub_self,
    intervalIntegral.integral_add hint1 hint2] at hftc
  have hpull : ∫ t in (-1 : ℝ)..1,
        c * Complex.exp (c * (t : ℂ)) * ((iteratedDeriv m g t : ℝ) : ℂ) =
      c * ∫ t in (-1 : ℝ)..1, Complex.exp (c * (t : ℂ)) * ((iteratedDeriv m g t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hpull] at hftc
  linear_combination hftc

private lemma integral_cexp_mul_iteratedDeriv_one_sub_sq (c : ℂ) {s : ℝ} (hs : 0 < s) (l : ℕ) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (c * (t : ℂ)) *
        ((iteratedDeriv l (fun u : ℝ ↦ (1 - u ^ 2) ^ ((l : ℝ) + s - 1)) t : ℝ) : ℂ) =
      (-1 : ℂ) ^ l * c ^ l *
        ∫ t in (-1 : ℝ)..1, Complex.exp (c * (t : ℂ)) *
          (((1 - t ^ 2) ^ ((l : ℝ) + s - 1) : ℝ) : ℂ) := by
  induction l generalizing s with
  | zero => simp
  | succ l ih =>
    rw [integral_cexp_ibp_one_sub_sq_step c hs l]
    have hshift : ∫ t in (-1 : ℝ)..1, Complex.exp (c * (t : ℂ)) *
          ((iteratedDeriv l
            (fun u : ℝ ↦ (1 - u ^ 2) ^ (((l + 1 : ℕ) : ℝ) + s - 1)) t : ℝ) : ℂ) =
        (-1 : ℂ) ^ l * c ^ l *
          ∫ t in (-1 : ℝ)..1, Complex.exp (c * (t : ℂ)) *
            (((1 - t ^ 2) ^ (((l + 1 : ℕ) : ℝ) + s - 1) : ℝ) : ℂ) := by
      simpa only [show (l : ℝ) + (s + 1) - 1 = ((l + 1 : ℕ) : ℝ) + s - 1 by push_cast; ring]
        using ih (s := s + 1) (by linarith)
    rw [hshift, pow_succ, pow_succ]; ring

private lemma integral_odd_neg_one_to_one {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-1) 1) (hodd : ∀ t : ℝ, f (-t) = -f t) :
    ∫ t in (-1 : ℝ)..1, f t = 0 := by
  have h1 : IntervalIntegrable f volume (-1) 0 := hf_int.mono_set (by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc le_rfl (by norm_num))
  have h2 : IntervalIntegrable f volume 0 1 := hf_int.mono_set (by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hneg : ∫ t in (-1 : ℝ)..0, f t = -∫ t in (0 : ℝ)..1, f t := by
    conv_lhs => rw [← neg_zero (G := ℝ), ← intervalIntegral.integral_comp_neg]
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ hodd t
  linarith

private lemma integral_cexp_mul_one_sub_sq_rpow (lam : ℝ) {a : ℝ} (ha : -1 < a) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) *
        (((1 - t ^ 2) ^ a : ℝ) : ℂ) =
      ((∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ a * Real.cos (lam * t) : ℝ) : ℂ) := by
  have hw := intervalIntegrable_one_sub_sq_rpow_of_gt_neg_one ha
  have hcos_cont : ContinuousOn (fun t : ℝ ↦ Real.cos (lam * t)) (uIcc (-1 : ℝ) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (lam * t)).continuousOn
  have hsin_cont : ContinuousOn (fun t : ℝ ↦ Real.sin (lam * t)) (uIcc (-1 : ℝ) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (lam * t)).continuousOn
  have hcos_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ a * Real.cos (lam * t))
      volume (-1) 1 := hw.mul_continuousOn hcos_cont
  have hsin_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ a * Real.sin (lam * t))
      volume (-1) 1 := hw.mul_continuousOn hsin_cont
  have hsplit : (fun t : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) *
        (((1 - t ^ 2) ^ a : ℝ) : ℂ)) =
      fun t : ℝ ↦ (((1 - t ^ 2) ^ a * Real.cos (lam * t) : ℝ) : ℂ) +
        Complex.I * (((1 - t ^ 2) ^ a * Real.sin (lam * t) : ℝ) : ℂ) := by
    ext t
    have harg : Complex.I * (lam : ℂ) * (t : ℂ) = ((lam * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Complex.ofReal_mul]; ring
  have hodd : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ a * Real.sin (lam * t) = 0 :=
    integral_odd_neg_one_to_one hsin_int fun t ↦ by
      rw [neg_sq, show lam * -t = -(lam * t) by ring, Real.sin_neg]; ring
  rw [hsplit,
    intervalIntegral.integral_add (intervalIntegrable_ofReal hcos_int)
      ((intervalIntegrable_ofReal hsin_int).const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hodd, Complex.ofReal_zero, mul_zero, add_zero]

/-- **Bessel–Gegenbauer plane-wave integral identity** (Natterer 1986, Ch. VII, eq. (3.19);
Seeley 1966): for `3 ≤ n`, `l : ℕ`, and `0 < lam`,
$$(4\pi)^{(n-2)/2} \frac{l!\,\Gamma((n-2)/2)}{\Gamma(l + n - 2)}
  \int_{-1}^1 e^{i\lambda t}\,C_l^{(n-2)/2}(t)\,(1 - t^2)^{(n-3)/2}\,dt
  = (2\pi)^{n/2}\,i^l\,\lambda^{(2-n)/2}\,J_{l + (n-2)/2}(\lambda).$$ -/
theorem funkHeckeEigenvalueGeneral_cexp_inner {n : ℕ} (hn : 3 ≤ n) (l : ℕ) {lam : ℝ}
    (hlam : 0 < lam) :
    (((4 * Real.pi : ℝ) ^ (((n : ℝ) - 2) / 2) *
        ((Nat.factorial l : ℝ) * Real.Gamma (((n : ℝ) - 2) / 2) /
          Real.Gamma ((l : ℝ) + (n : ℝ) - 2)) : ℝ) : ℂ) *
      ∫ t in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) *
          (((Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval t : ℝ) : ℂ) *
          (((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) ^ ((n : ℂ) / 2) * Complex.I ^ l * (lam : ℂ) ^ ((2 - (n : ℂ)) / 2) *
        (Real.besselJ ((l : ℝ) + ((n : ℝ) - 2) / 2) lam : ℂ) := by
  have hn_cast : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set μ : ℝ := ((n : ℝ) - 2) / 2 with hμ_def
  have hμ : 0 < μ := by rw [hμ_def]; linarith
  have hμ_half : μ - 1 / 2 = ((n : ℝ) - 3) / 2 := by rw [hμ_def]; ring
  let C_rod : ℝ := ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (Nat.factorial l : ℝ))) *
    (Real.Gamma (μ + 1 / 2) * Real.Gamma ((l : ℝ) + 2 * μ) /
      (Real.Gamma (2 * μ) * Real.Gamma (μ + (l : ℝ) + 1 / 2)))
  have hrod_int : ∫ t in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) *
          (((Polynomial.gegenbauerPoly ℝ μ l).eval t : ℝ) : ℂ) *
          (((1 - t ^ 2) ^ (μ - 1 / 2) : ℝ) : ℂ) =
      (C_rod : ℂ) * ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) *
        ((iteratedDeriv l (fun u : ℝ ↦ (1 - u ^ 2) ^ ((l : ℝ) + μ - 1 / 2)) t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ (1 : ℝ) by rw [ae_iff]; simp] with t ht1 ht
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hrod := Polynomial.one_sub_sq_rpow_mul_gegenbauerPoly_eq_iteratedDeriv hμ l
      ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have hrodC : (((1 - t ^ 2) ^ (μ - 1 / 2) : ℝ) : ℂ) *
          (((Polynomial.gegenbauerPoly ℝ μ l).eval t : ℝ) : ℂ) =
        (C_rod : ℂ) *
          ((iteratedDeriv l (fun u : ℝ ↦ (1 - u ^ 2) ^ ((l : ℝ) + μ - 1 / 2)) t : ℝ) : ℂ) := by
      have hc := congrArg Complex.ofReal hrod
      dsimp only [C_rod]
      simpa only [Complex.ofReal_mul] using hc
    calc Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) *
          (((Polynomial.gegenbauerPoly ℝ μ l).eval t : ℝ) : ℂ) *
          (((1 - t ^ 2) ^ (μ - 1 / 2) : ℝ) : ℂ)
        = Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) *
            ((((1 - t ^ 2) ^ (μ - 1 / 2) : ℝ) : ℂ) *
              (((Polynomial.gegenbauerPoly ℝ μ l).eval t : ℝ) : ℂ)) := by ring
      _ = (C_rod : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) *
            ((iteratedDeriv l (fun u : ℝ ↦ (1 - u ^ 2) ^ ((l : ℝ) + μ - 1 / 2)) t : ℝ) : ℂ)) := by
          rw [hrodC]; ring
  have hibp := integral_cexp_mul_iteratedDeriv_one_sub_sq
    (Complex.I * (lam : ℂ)) (s := μ + 1 / 2) (by linarith) l
  rw [show (l : ℝ) + (μ + 1 / 2) - 1 = (l : ℝ) + μ - 1 / 2 by ring] at hibp
  have hpois := Real.besselJ_eq_poisson_integral (ν := (l : ℝ) + μ)
    (by linarith [Nat.cast_nonneg (α := ℝ) l]) hlam
  have hcos_val : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((l : ℝ) + μ - 1 / 2) * Real.cos (lam * t) =
      (Real.sqrt Real.pi * Real.Gamma ((l : ℝ) + μ + 1 / 2) / (lam / 2) ^ ((l : ℝ) + μ)) *
        Real.besselJ ((l : ℝ) + μ) lam := by
    have hG : Real.Gamma ((l : ℝ) + μ + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l])).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpow : (lam / 2) ^ ((l : ℝ) + μ) ≠ 0 :=
      (Real.rpow_pos_of_pos (half_pos hlam) _).ne'
    rw [hpois]
    field_simp [hG, hpi, hpow]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring_nf
  have hcexp_val := integral_cexp_mul_one_sub_sq_rpow lam (a := (l : ℝ) + μ - 1 / 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) l])
  rw [← hμ_half, hrod_int, hibp, hcexp_val, hcos_val]
  have hdup := Real.Gamma_mul_Gamma_add_half μ
  have h4pi : (4 * Real.pi) ^ μ = (2 : ℝ) ^ (2 * μ) * Real.pi ^ μ := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
  have hlam_pow : (lam / 2) ^ ((l : ℝ) + μ) =
      lam ^ l * lam ^ μ / ((2 : ℝ) ^ l * (2 : ℝ) ^ μ) := by
    rw [Real.div_rpow hlam.le two_pos.le, Real.rpow_add hlam, Real.rpow_add two_pos,
      Real.rpow_natCast, Real.rpow_natCast]
  have hpi_pow2 : Real.pi ^ μ * Real.sqrt Real.pi * Real.sqrt Real.pi =
      Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
    congr 1; rw [hμ_def]; ring
  have h2_pow : (2 : ℝ) ^ (2 * μ) * (2 : ℝ) ^ (1 - 2 * μ) * (2 : ℝ) ^ μ =
      (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; rw [hμ_def]; ring
  have hlam_neg : lam ^ (-μ) = lam ^ ((2 - (n : ℝ)) / 2) := by
    congr 1; rw [hμ_def]; ring
  have hreal_pref : ((4 * Real.pi) ^ μ *
        ((Nat.factorial l : ℝ) * Real.Gamma μ / Real.Gamma ((l : ℝ) + (n : ℝ) - 2))) *
      ((-1 : ℝ) ^ l * C_rod) *
      (Real.sqrt Real.pi * Real.Gamma ((l : ℝ) + μ + 1 / 2) / (lam / 2) ^ ((l : ℝ) + μ)) *
      lam ^ l =
      (2 * Real.pi) ^ ((n : ℝ) / 2) * lam ^ ((2 - (n : ℝ)) / 2) := by
    dsimp only [C_rod]
    have hG1 : Real.Gamma (μ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (2 * μ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG3 : Real.Gamma ((l : ℝ) + 2 * μ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l])).ne'
    have hG4 : Real.Gamma ((l : ℝ) + μ + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l])).ne'
    have hfac : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have h2l : (2 : ℝ) ^ l ≠ 0 := pow_ne_zero l two_ne_zero
    have h2μ_ne : (2 : ℝ) ^ μ ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hlaml : lam ^ l ≠ 0 := pow_ne_zero l hlam.ne'
    have hlamμ : lam ^ μ ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    have hneg1 : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [show (l : ℝ) + (n : ℝ) - 2 = (l : ℝ) + 2 * μ by rw [hμ_def]; ring,
      show μ + (l : ℝ) + 1 / 2 = (l : ℝ) + μ + 1 / 2 by ring,
      h4pi, hlam_pow]
    field_simp [hG1, hG2, hG3, hG4, hfac, h2l, h2μ_ne, hlaml, hlamμ]
    have hneg1_sq : ((-1 : ℝ) ^ l) ^ 2 = 1 := by rw [sq, hneg1]
    have hdup' : Real.Gamma μ * Real.Gamma ((2 * μ + 1) / 2) =
        Real.Gamma (2 * μ) * (2 : ℝ) ^ (1 - 2 * μ) * Real.sqrt Real.pi := by
      simpa only [show (2 * μ + 1) / 2 = μ + 1 / 2 by ring] using hdup
    calc (2 : ℝ) ^ (2 * μ) * Real.pi ^ μ * Real.Gamma μ * ((-1 : ℝ) ^ l) ^ 2 *
          Real.Gamma ((2 * μ + 1) / 2) * Real.sqrt Real.pi * (2 : ℝ) ^ μ
        = ((2 : ℝ) ^ (2 * μ) * (2 : ℝ) ^ μ) * Real.pi ^ μ *
            (Real.Gamma μ * Real.Gamma ((2 * μ + 1) / 2)) *
            Real.sqrt Real.pi * ((-1 : ℝ) ^ l) ^ 2 := by ring
      _ = ((2 : ℝ) ^ (2 * μ) * (2 : ℝ) ^ μ) * Real.pi ^ μ *
            (Real.Gamma (2 * μ) * (2 : ℝ) ^ (1 - 2 * μ) * Real.sqrt Real.pi) *
            Real.sqrt Real.pi * 1 := by rw [hdup', hneg1_sq]
      _ = Real.Gamma (2 * μ) *
            ((2 : ℝ) ^ (2 * μ) * (2 : ℝ) ^ (1 - 2 * μ) * (2 : ℝ) ^ μ) *
            (Real.pi ^ μ * Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
      _ = Real.Gamma (2 * μ) * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) := by
            rw [h2_pow, hpi_pow2]
      _ = Real.Gamma (2 * μ) * (2 * Real.pi) ^ ((n : ℝ) / 2) *
            (lam ^ μ * lam ^ (-μ)) := by
            rw [Real.mul_rpow two_pos.le Real.pi_pos.le, ← Real.rpow_add hlam,
              add_neg_cancel, Real.rpow_zero]; ring
      _ = Real.Gamma (2 * μ) * lam ^ μ * (2 * Real.pi) ^ ((n : ℝ) / 2) *
            lam ^ ((2 - (n : ℝ)) / 2) := by rw [hlam_neg]; ring
  have hreal_pref_C : (((4 * Real.pi) ^ μ *
        ((Nat.factorial l : ℝ) * Real.Gamma μ / Real.Gamma ((l : ℝ) + (n : ℝ) - 2)) : ℝ) : ℂ) *
      ((-1 : ℂ) ^ l * (C_rod : ℂ)) *
      (((Real.sqrt Real.pi * Real.Gamma ((l : ℝ) + μ + 1 / 2) /
        (lam / 2) ^ ((l : ℝ) + μ) : ℝ)) : ℂ) *
      (lam : ℂ) ^ l =
      (2 * Real.pi : ℂ) ^ ((n : ℂ) / 2) * (lam : ℂ) ^ ((2 - (n : ℂ)) / 2) := by
    have hcast : (((((4 * Real.pi) ^ μ *
          ((Nat.factorial l : ℝ) * Real.Gamma μ / Real.Gamma ((l : ℝ) + (n : ℝ) - 2))) *
        ((-1 : ℝ) ^ l * C_rod) *
        (Real.sqrt Real.pi * Real.Gamma ((l : ℝ) + μ + 1 / 2) / (lam / 2) ^ ((l : ℝ) + μ)) *
        lam ^ l : ℝ)) : ℂ) =
        (((2 * Real.pi) ^ ((n : ℝ) / 2) * lam ^ ((2 - (n : ℝ)) / 2) : ℝ) : ℂ) :=
      congrArg Complex.ofReal hreal_pref
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Complex.ofReal_cpow hlam.le] at hcast
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_natCast] using hcast
  rw [mul_pow]
  calc (((4 * Real.pi) ^ μ *
          ((Nat.factorial l : ℝ) * Real.Gamma μ / Real.Gamma ((l : ℝ) + (n : ℝ) - 2)) : ℝ) : ℂ) *
        ((C_rod : ℂ) * ((-1 : ℂ) ^ l * (Complex.I ^ l * (lam : ℂ) ^ l) *
          (((Real.sqrt Real.pi * Real.Gamma ((l : ℝ) + μ + 1 / 2) /
            (lam / 2) ^ ((l : ℝ) + μ) * Real.besselJ ((l : ℝ) + μ) lam : ℝ)) : ℂ)))
      = ((((4 * Real.pi) ^ μ *
            ((Nat.factorial l : ℝ) * Real.Gamma μ /
              Real.Gamma ((l : ℝ) + (n : ℝ) - 2)) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ l * (C_rod : ℂ)) *
          (((Real.sqrt Real.pi * Real.Gamma ((l : ℝ) + μ + 1 / 2) /
            (lam / 2) ^ ((l : ℝ) + μ) : ℝ)) : ℂ) *
          (lam : ℂ) ^ l) * Complex.I ^ l * (Real.besselJ ((l : ℝ) + μ) lam : ℂ) := by
          simp only [Complex.ofReal_mul]; ring
    _ = (2 * Real.pi : ℂ) ^ ((n : ℂ) / 2) * Complex.I ^ l * (lam : ℂ) ^ ((2 - (n : ℂ)) / 2) *
          (Real.besselJ ((l : ℝ) + ((n : ℝ) - 2) / 2) lam : ℂ) := by
          rw [hreal_pref_C]; ring

end BesselGegenbauerIntegral

/-! ### Section 2: Higher-dimensional plane-wave Funk–Hecke theorem (`3 ≤ n`) -/

section HigherDimPlaneWave

private lemma integrable_toSphere_of_continuous {σ : Type*} [Fintype σ]
    (f : Metric.sphere (0 : EuclideanSpace ℝ σ) 1 → ℝ) (hf : Continuous f) :
    Integrable f (volume : Measure (EuclideanSpace ℝ σ)).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- **Plane-wave Funk–Hecke theorem in dimension `3 ≤ n`**: for every `l : ℕ`, `0 < lam`,
pole `θ ∈ S^{n-1}`, and spherical harmonic `Y ∈ sphericalHarmonicSubmodule (Fin n) l`,
$$\int_{\mathbb{S}^{n-1}} e^{i\lambda \langle \theta, \omega \rangle}\,Y(\omega)\,d\sigma(\omega)
  = (2\pi)^{n/2}\,i^l\,\lambda^{(2-n)/2}\,J_{l + (n-2)/2}(\lambda)\,Y(\theta).$$ -/
theorem integral_toSphere_cexp_inner_mul_harmonic {n : ℕ} (hn : 3 ≤ n) (l : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (Y : sphericalHarmonicSubmodule (Fin n) l) :
    ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Complex.exp (Complex.I * (lam : ℂ) *
          (⟪(θ : EuclideanSpace ℝ (Fin n)), (ω : EuclideanSpace ℝ (Fin n))⟫ : ℂ)) *
          ((Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) ω : ℂ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (2 * Real.pi : ℂ) ^ ((n : ℂ) / 2) * Complex.I ^ l * (lam : ℂ) ^ ((2 - (n : ℂ)) / 2) *
        (Real.besselJ ((l : ℝ) + ((n : ℝ) - 2) / 2) lam : ℂ) *
        ((Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) θ : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := Metric.sphere (0 : E) 1
  let σ := (volume : Measure E).toSphere
  let f₁ : S → ℝ := fun ω ↦ Real.cos (lam * ⟪(θ : E), (ω : E)⟫) * (Y : C(S, ℝ)) ω
  let f₂ : S → ℝ := fun ω ↦ Real.sin (lam * ⟪(θ : E), (ω : E)⟫) * (Y : C(S, ℝ)) ω
  have hf₁ : Integrable f₁ σ := integrable_toSphere_of_continuous f₁ (by fun_prop)
  have hf₂ : Integrable f₂ σ := integrable_toSphere_of_continuous f₂ (by fun_prop)
  have hsplit : (fun ω : S ↦ Complex.exp (Complex.I * (lam : ℂ) *
        (⟪(θ : E), (ω : E)⟫ : ℂ)) * ((Y : C(S, ℝ)) ω : ℂ)) =
      fun ω : S ↦ (f₁ ω : ℂ) + Complex.I * (f₂ ω : ℂ) := by
    ext ω
    have harg : Complex.I * (lam : ℂ) * (⟪(θ : E), (ω : E)⟫ : ℂ) =
        ((lam * ⟪(θ : E), (ω : E)⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    dsimp only [f₁, f₂]; simp only [Complex.ofReal_mul]; ring
  have hre_int : ∫ ω : S, f₁ ω ∂σ =
      funkHeckeEigenvalueGeneral m l (fun t ↦ Real.cos (lam * t)) * (Y : C(S, ℝ)) θ :=
    integral_toSphere_funkHecke_of_continuousOn hm θ
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn) Y
  have him_int : ∫ ω : S, f₂ ω ∂σ =
      funkHeckeEigenvalueGeneral m l (fun t ↦ Real.sin (lam * t)) * (Y : C(S, ℝ)) θ :=
    integral_toSphere_funkHecke_of_continuousOn hm θ
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn) Y
  have hm_cast : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hw_int : IntervalIntegrable
      (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ (((m : ℝ) - 1) / 2) l).eval t *
        (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2)) volume (-1) 1 := by
    have hC : ContinuousOn
        (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ (((m : ℝ) - 1) / 2) l).eval t)
        (uIcc (-1 : ℝ) 1) :=
      (Polynomial.gegenbauerPoly ℝ (((m : ℝ) - 1) / 2) l).continuous.continuousOn
    exact (intervalIntegrable_one_sub_sq_rpow_of_gt_neg_one (s := ((m : ℝ) - 2) / 2)
      (by linarith)).continuousOn_mul hC
  have hcos_cont : ContinuousOn (fun t : ℝ ↦ Real.cos (lam * t)) (uIcc (-1 : ℝ) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (lam * t)).continuousOn
  have hsin_cont : ContinuousOn (fun t : ℝ ↦ Real.sin (lam * t)) (uIcc (-1 : ℝ) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (lam * t)).continuousOn
  have hcos_w : IntervalIntegrable (fun t : ℝ ↦ Real.cos (lam * t) *
      (Polynomial.gegenbauerPoly ℝ (((m : ℝ) - 1) / 2) l).eval t *
      (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2)) volume (-1) 1 := by
    simpa only [mul_assoc] using hw_int.continuousOn_mul hcos_cont
  have hsin_w : IntervalIntegrable (fun t : ℝ ↦ Real.sin (lam * t) *
      (Polynomial.gegenbauerPoly ℝ (((m : ℝ) - 1) / 2) l).eval t *
      (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2)) volume (-1) 1 := by
    simpa only [mul_assoc] using hw_int.continuousOn_mul hsin_cont
  have heig : ((funkHeckeEigenvalueGeneral m l (fun t ↦ Real.cos (lam * t)) : ℝ) : ℂ) +
      Complex.I * ((funkHeckeEigenvalueGeneral m l (fun t ↦ Real.sin (lam * t)) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) ^ (((m + 1 : ℕ) : ℂ) / 2) * Complex.I ^ l *
        (lam : ℂ) ^ ((2 - ((m + 1 : ℕ) : ℂ)) / 2) *
        (Real.besselJ ((l : ℝ) + (((m + 1 : ℕ) : ℝ) - 2) / 2) lam : ℂ) := by
    rw [funkHeckeEigenvalueGeneral_def, funkHeckeEigenvalueGeneral_def]
    simp only [Complex.ofReal_mul]
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal]
    let P : ℂ := ((4 * Real.pi) ^ (((m : ℝ) - 1) / 2) : ℝ) *
      (((Nat.factorial l : ℝ) * Real.Gamma (((m : ℝ) - 1) / 2) /
        Real.Gamma ((l : ℝ) + (m : ℝ) - 1) : ℝ) : ℂ)
    have hcomb : P * (∫ t in (-1 : ℝ)..1,
          ((Real.cos (lam * t) *
            (Polynomial.gegenbauerPoly ℝ (((m : ℝ) - 1) / 2) l).eval t *
            (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ)) +
        Complex.I * (P * (∫ t in (-1 : ℝ)..1,
          ((Real.sin (lam * t) *
            (Polynomial.gegenbauerPoly ℝ (((m : ℝ) - 1) / 2) l).eval t *
            (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ))) =
        P * ∫ t in (-1 : ℝ)..1,
          Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) *
            (((Polynomial.gegenbauerPoly ℝ (((m : ℝ) - 1) / 2) l).eval t : ℝ) : ℂ) *
            (((1 - t ^ 2) ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) := by
      rw [mul_left_comm Complex.I P, ← mul_add,
        ← intervalIntegral.integral_const_mul Complex.I,
        ← intervalIntegral.integral_add (intervalIntegrable_ofReal hcos_w)
          ((intervalIntegrable_ofReal hsin_w).const_mul Complex.I)]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : Complex.I * (lam : ℂ) * (t : ℂ) = ((lam * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I]
      simp only [Complex.ofReal_mul]; ring
    have hident := funkHeckeEigenvalueGeneral_cexp_inner hn l hlam
    have h1 : (((m + 1 : ℕ) : ℝ) - 2) / 2 = ((m : ℝ) - 1) / 2 := by push_cast; ring
    have h2 : (((m + 1 : ℕ) : ℝ) - 3) / 2 = ((m : ℝ) - 2) / 2 := by push_cast; ring
    have h3 : (l : ℝ) + ((m + 1 : ℕ) : ℝ) - 2 = (l : ℝ) + (m : ℝ) - 1 := by push_cast; ring
    rw [h1, h2, h3] at hident
    rw [h1, ← hident]
    simpa only [P, Complex.ofReal_mul] using hcomb
  have hint_eq : ∫ ω : S, Complex.exp (Complex.I * (lam : ℂ) *
        (⟪(θ : E), (ω : E)⟫ : ℂ)) * ((Y : C(S, ℝ)) ω : ℂ) ∂σ =
      ∫ ω : S, ((f₁ ω : ℂ) + Complex.I * (f₂ ω : ℂ)) ∂σ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ congrFun hsplit ω)
  have hint_add : ∫ ω : S, ((f₁ ω : ℂ) + Complex.I * (f₂ ω : ℂ)) ∂σ =
      (∫ ω : S, (f₁ ω : ℂ) ∂σ) + Complex.I * ∫ ω : S, (f₂ ω : ℂ) ∂σ := by
    have h1 : Integrable (fun ω : S ↦ (f₁ ω : ℂ)) σ := hf₁.ofReal
    have h2 : Integrable (fun ω : S ↦ Complex.I * (f₂ ω : ℂ)) σ := hf₂.ofReal.const_mul Complex.I
    exact (integral_add h1 h2).trans (by rw [integral_const_mul])
  change ∫ ω : S, Complex.exp (Complex.I * (lam : ℂ) *
      (⟪(θ : E), (ω : E)⟫ : ℂ)) * ((Y : C(S, ℝ)) ω : ℂ) ∂σ = _
  rw [hint_eq, hint_add, integral_complex_ofReal, integral_complex_ofReal, hre_int, him_int]
  simp only [Complex.ofReal_mul]
  calc (((funkHeckeEigenvalueGeneral m l (fun t ↦ Real.cos (lam * t)) : ℝ) : ℂ) *
          ((Y : C(S, ℝ)) θ : ℂ)) +
        Complex.I * (((funkHeckeEigenvalueGeneral m l (fun t ↦ Real.sin (lam * t)) : ℝ) : ℂ) *
          ((Y : C(S, ℝ)) θ : ℂ))
      = (((funkHeckeEigenvalueGeneral m l (fun t ↦ Real.cos (lam * t)) : ℝ) : ℂ) +
          Complex.I * ((funkHeckeEigenvalueGeneral m l (fun t ↦ Real.sin (lam * t)) : ℝ) : ℂ)) *
          ((Y : C(S, ℝ)) θ : ℂ) := by ring
    _ = _ := by rw [heig]

end HigherDimPlaneWave

/-! ### Section 3: Planar circle plane-wave Funk–Hecke theorem (`n = 2`) -/

section PlanarCirclePlaneWave

private lemma cexp_nat_mul_pi_div_two_mul_I (l : ℕ) :
    Complex.I ^ l =
      (Real.cos ((l : ℝ) * (Real.pi / 2)) : ℂ) +
        Complex.I * (Real.sin ((l : ℝ) * (Real.pi / 2)) : ℂ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ih, show ((l + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        (l : ℝ) * (Real.pi / 2) + Real.pi / 2 by push_cast; ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Complex.ofReal_neg]
    linear_combination (Real.sin ((l : ℝ) * (Real.pi / 2)) : ℂ) * Complex.I_sq

private lemma integral_even_symmetric {a : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (heven : ∀ x : ℝ, f (-x) = f x) :
    ∫ x in (-a)..a, f x = 2 * ∫ x in (0 : ℝ)..a, f x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-a) 0) (hf.intervalIntegrable 0 a)]
  have hneg : ∫ x in (-a)..0, f x = ∫ x in (0 : ℝ)..a, f x := by
    conv_lhs => rw [← neg_zero (G := ℝ), ← intervalIntegral.integral_comp_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ heven x
  rw [hneg, two_mul]

private lemma integral_odd_symmetric {a : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hodd : ∀ x : ℝ, f (-x) = -f x) :
    ∫ x in (-a)..a, f x = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-a) 0) (hf.intervalIntegrable 0 a)]
  have hneg : ∫ x in (-a)..0, f x = -∫ x in (0 : ℝ)..a, f x := by
    conv_lhs => rw [← neg_zero (G := ℝ), ← intervalIntegral.integral_comp_neg]
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ hodd x
  linarith

private lemma integral_cos_sub_nat_mul_eq_half_pi (l : ℕ) (lam : ℝ) :
    ∫ ψ in (0 : ℝ)..Real.pi, Real.cos (lam * Real.sin ψ - (l : ℝ) * ψ) =
      (1 + (-1 : ℝ) ^ l) *
        (∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.cos (lam * Real.sin ψ) * Real.cos ((l : ℝ) * ψ)) +
      (1 - (-1 : ℝ) ^ l) *
        (∫ ψ in (0 : ℝ)..(Real.pi / 2),
          Real.sin (lam * Real.sin ψ) * Real.sin ((l : ℝ) * ψ)) := by
  let f : ℝ → ℝ := fun ψ ↦ Real.cos (lam * Real.sin ψ - (l : ℝ) * ψ)
  have hf_cont : Continuous f := by fun_prop
  have hf_sub_cont : Continuous (fun u : ℝ ↦ f (Real.pi - u)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 (Real.pi / 2))
      (hf_cont.intervalIntegrable (Real.pi / 2) Real.pi)]
  have hshift : ∫ ψ in (Real.pi / 2)..Real.pi, f ψ =
      ∫ u in (0 : ℝ)..(Real.pi / 2), f (Real.pi - u) := by
    have h := intervalIntegral.integral_comp_sub_left f Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    exact h.symm
  rw [hshift, ← intervalIntegral.integral_add
      (hf_cont.intervalIntegrable 0 (Real.pi / 2))
      (hf_sub_cont.intervalIntegrable 0 (Real.pi / 2))]
  have hpoint (u : ℝ) : f u + f (Real.pi - u) =
      (1 + (-1 : ℝ) ^ l) * (Real.cos (lam * Real.sin u) * Real.cos ((l : ℝ) * u)) +
      (1 - (-1 : ℝ) ^ l) * (Real.sin (lam * Real.sin u) * Real.sin ((l : ℝ) * u)) := by
    dsimp only [f]
    rw [Real.sin_pi_sub,
      show lam * Real.sin u - (l : ℝ) * (Real.pi - u) =
        lam * Real.sin u - ((l : ℝ) * Real.pi - (l : ℝ) * u) by ring,
      Real.cos_sub, Real.cos_sub,
      Real.cos_sub ((l : ℝ) * Real.pi), Real.sin_sub ((l : ℝ) * Real.pi),
      Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    ring
  simp_rw [hpoint]
  have hi1 : IntervalIntegrable
      (fun u : ℝ ↦ Real.cos (lam * Real.sin u) * Real.cos ((l : ℝ) * u))
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun u : ℝ ↦ Real.sin (lam * Real.sin u) * Real.sin ((l : ℝ) * u))
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma integral_cexp_cos_mul_cos_nat (l : ℕ) (lam : ℝ) :
    ∫ φ in (0 : ℝ)..Real.pi,
        Complex.exp (Complex.I * (lam : ℂ) * (Real.cos φ : ℂ)) * (Real.cos ((l : ℝ) * φ) : ℂ) =
      (Real.pi : ℂ) * Complex.I ^ l * (Real.besselJ (l : ℝ) lam : ℂ) := by
  let g : ℝ → ℂ := fun φ ↦
    Complex.exp (Complex.I * (lam : ℂ) * (Real.cos φ : ℂ)) * (Real.cos ((l : ℝ) * φ) : ℂ)
  have hsub : ∫ φ in (0 : ℝ)..Real.pi, g φ =
      ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), g (Real.pi / 2 - ψ) := by
    have h := intervalIntegral.integral_comp_sub_left g (Real.pi / 2)
      (a := -(Real.pi / 2)) (b := Real.pi / 2)
    rw [sub_neg_eq_add, add_halves, sub_self] at h
    exact h.symm
  let c0 : ℝ := Real.cos ((l : ℝ) * (Real.pi / 2))
  let s0 : ℝ := Real.sin ((l : ℝ) * (Real.pi / 2))
  let fcc : ℝ → ℝ := fun ψ ↦ Real.cos (lam * Real.sin ψ) * Real.cos ((l : ℝ) * ψ)
  let fss : ℝ → ℝ := fun ψ ↦ Real.sin (lam * Real.sin ψ) * Real.sin ((l : ℝ) * ψ)
  let fcs : ℝ → ℝ := fun ψ ↦ Real.cos (lam * Real.sin ψ) * Real.sin ((l : ℝ) * ψ)
  let fsc : ℝ → ℝ := fun ψ ↦ Real.sin (lam * Real.sin ψ) * Real.cos ((l : ℝ) * ψ)
  have hcc_cont : Continuous fcc := by fun_prop
  have hss_cont : Continuous fss := by fun_prop
  have hcs_cont : Continuous fcs := by fun_prop
  have hsc_cont : Continuous fsc := by fun_prop
  have hexpand (ψ : ℝ) : g (Real.pi / 2 - ψ) =
      ((c0 * fcc ψ + s0 * fcs ψ : ℝ) : ℂ) +
        Complex.I * ((c0 * fsc ψ + s0 * fss ψ : ℝ) : ℂ) := by
    dsimp only [g, c0, s0, fcc, fss, fcs, fsc]
    rw [Real.cos_pi_div_two_sub,
      show (l : ℝ) * (Real.pi / 2 - ψ) = (l : ℝ) * (Real.pi / 2) - (l : ℝ) * ψ by ring,
      Real.cos_sub]
    have harg : Complex.I * (lam : ℂ) * (Real.sin ψ : ℂ) =
        ((lam * Real.sin ψ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Complex.ofReal_mul, Complex.ofReal_add]; ring
  have hcc_int : ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), fcc ψ =
      2 * ∫ ψ in (0 : ℝ)..(Real.pi / 2), fcc ψ :=
    integral_even_symmetric hcc_cont fun ψ ↦ by
      dsimp only [fcc]; rw [Real.sin_neg, mul_neg, Real.cos_neg, mul_neg, Real.cos_neg]
  have hss_int : ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), fss ψ =
      2 * ∫ ψ in (0 : ℝ)..(Real.pi / 2), fss ψ :=
    integral_even_symmetric hss_cont fun ψ ↦ by
      dsimp only [fss]; rw [Real.sin_neg, mul_neg, Real.sin_neg, mul_neg, Real.sin_neg]; ring
  have hcs_int : ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), fcs ψ = 0 :=
    integral_odd_symmetric hcs_cont fun ψ ↦ by
      dsimp only [fcs]; rw [Real.sin_neg, mul_neg, Real.cos_neg, mul_neg, Real.sin_neg]; ring
  have hsc_int : ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), fsc ψ = 0 :=
    integral_odd_symmetric hsc_cont fun ψ ↦ by
      dsimp only [fsc]; rw [Real.sin_neg, mul_neg, Real.sin_neg, mul_neg, Real.cos_neg]; ring
  have hre_int : IntervalIntegrable (fun ψ : ℝ ↦ c0 * fcc ψ + s0 * fcs ψ)
      volume (-(Real.pi / 2)) (Real.pi / 2) :=
    ((hcc_cont.const_mul c0).add (hcs_cont.const_mul s0)).intervalIntegrable _ _
  have him_int : IntervalIntegrable (fun ψ : ℝ ↦ c0 * fsc ψ + s0 * fss ψ)
      volume (-(Real.pi / 2)) (Real.pi / 2) :=
    ((hsc_cont.const_mul c0).add (hss_cont.const_mul s0)).intervalIntegrable _ _
  have hsymm_val : ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), g (Real.pi / 2 - ψ) =
      (c0 : ℂ) * ((2 * ∫ ψ in (0 : ℝ)..(Real.pi / 2), fcc ψ : ℝ) : ℂ) +
        Complex.I * ((s0 : ℂ) * ((2 * ∫ ψ in (0 : ℝ)..(Real.pi / 2), fss ψ : ℝ) : ℂ)) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_add (intervalIntegrable_ofReal hre_int)
        ((intervalIntegrable_ofReal him_int).const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal,
      intervalIntegral.integral_add
        ((hcc_cont.const_mul c0).intervalIntegrable _ _)
        ((hcs_cont.const_mul s0).intervalIntegrable _ _),
      intervalIntegral.integral_add
        ((hsc_cont.const_mul c0).intervalIntegrable _ _)
        ((hss_cont.const_mul s0).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcc_int, hss_int, hcs_int, hsc_int]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero]; ring
  have hbes := Real.besselJ_int_eq_integral (l : ℤ) lam
  have hbes_pi : Real.pi * Real.besselJ (l : ℝ) lam =
      ∫ ψ in (0 : ℝ)..Real.pi, Real.cos (lam * Real.sin ψ - (l : ℝ) * ψ) := by
    have h1 : Real.pi * Real.besselJ (l : ℤ) lam =
        ∫ ψ in (0 : ℝ)..Real.pi, Real.cos (lam * Real.sin ψ - ((l : ℤ) : ℝ) * ψ) := by
      rw [hbes, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
    simpa only [Int.cast_natCast] using h1
  have hcos_sub := integral_cos_sub_nat_mul_eq_half_pi l lam
  change ∫ φ in (0 : ℝ)..Real.pi, g φ = _
  rw [hsub, hsymm_val, cexp_nat_mul_pi_div_two_mul_I l]
  change (c0 : ℂ) * ((2 * ∫ ψ in (0 : ℝ)..(Real.pi / 2), fcc ψ : ℝ) : ℂ) +
      Complex.I * ((s0 : ℂ) * ((2 * ∫ ψ in (0 : ℝ)..(Real.pi / 2), fss ψ : ℝ) : ℂ)) =
    (Real.pi : ℂ) * ((c0 : ℂ) + Complex.I * (s0 : ℂ)) * (Real.besselJ (l : ℝ) lam : ℂ)
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hneg1 : (-1 : ℝ) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hs0 : s0 = 0 := by
      dsimp only [s0]
      rw [show ((k + k : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi k
    rw [hneg1] at hcos_sub
    have hbes2 : Real.pi * Real.besselJ ((k + k : ℕ) : ℝ) lam =
        2 * ∫ ψ in (0 : ℝ)..(Real.pi / 2), fcc ψ := by
      rw [hbes_pi, hcos_sub]; dsimp only [fcc]; ring
    rw [hs0, Complex.ofReal_zero, zero_mul, mul_zero, add_zero, add_zero,
      ← Complex.ofReal_mul, ← hbes2]
    simp only [Complex.ofReal_mul]; ring
  · have hneg1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow]; norm_num
    have hc0 : c0 = 0 := by
      dsimp only [c0]
      rw [show ((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 2) =
          (k : ℝ) * Real.pi + Real.pi / 2 by push_cast; ring,
        Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
    rw [hneg1] at hcos_sub
    have hbes2 : Real.pi * Real.besselJ ((2 * k + 1 : ℕ) : ℝ) lam =
        2 * ∫ ψ in (0 : ℝ)..(Real.pi / 2), fss ψ := by
      rw [hbes_pi, hcos_sub]; dsimp only [fss]; ring
    rw [hc0]
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
    rw [← Complex.ofReal_mul, ← hbes2]
    simp only [Complex.ofReal_mul]; ring

/-- **Planar circle plane-wave Funk–Hecke theorem (`n = 2`)**: for every `l : ℕ`, `0 < lam`,
pole `θ ∈ S¹`, and circular harmonic `Y ∈ sphericalHarmonicSubmodule (Fin 2) l`,
$$\int_{\mathbb{S}^1} e^{i\lambda \langle \theta, \omega \rangle}\,Y(\omega)\,d\sigma(\omega)
  = 2\pi\,i^l\,J_l(\lambda)\,Y(\theta).$$ -/
theorem integral_toSphere_cexp_inner_mul_harmonic_fin_two (l : ℕ) {lam : ℝ} (_hlam : 0 < lam)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (Y : sphericalHarmonicSubmodule (Fin 2) l) :
    ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Complex.exp (Complex.I * (lam : ℂ) *
          (⟪(θ : EuclideanSpace ℝ (Fin 2)), (ω : EuclideanSpace ℝ (Fin 2))⟫ : ℂ)) *
          ((Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)) ω : ℂ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
      (2 * Real.pi : ℂ) * Complex.I ^ l * (Real.besselJ (l : ℝ) lam : ℂ) *
        ((Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)) θ : ℂ) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let S := Metric.sphere (0 : E) 1
  let σ := (volume : Measure E).toSphere
  let f₁ : S → ℝ := fun ω ↦ Real.cos (lam * ⟪(θ : E), (ω : E)⟫) * (Y : C(S, ℝ)) ω
  let f₂ : S → ℝ := fun ω ↦ Real.sin (lam * ⟪(θ : E), (ω : E)⟫) * (Y : C(S, ℝ)) ω
  have hf₁ : Integrable f₁ σ := integrable_toSphere_of_continuous f₁ (by fun_prop)
  have hf₂ : Integrable f₂ σ := integrable_toSphere_of_continuous f₂ (by fun_prop)
  have hsplit : (fun ω : S ↦ Complex.exp (Complex.I * (lam : ℂ) *
        (⟪(θ : E), (ω : E)⟫ : ℂ)) * ((Y : C(S, ℝ)) ω : ℂ)) =
      fun ω : S ↦ (f₁ ω : ℂ) + Complex.I * (f₂ ω : ℂ) := by
    ext ω
    have harg : Complex.I * (lam : ℂ) * (⟪(θ : E), (ω : E)⟫ : ℂ) =
        ((lam * ⟪(θ : E), (ω : E)⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    dsimp only [f₁, f₂]; simp only [Complex.ofReal_mul]; ring
  have hre_int := integral_toSphere_funkHecke_fin_two (j := l) θ
    (g := fun t ↦ Real.cos (lam * t)) (by fun_prop) Y
  have him_int := integral_toSphere_funkHecke_fin_two (j := l) θ
    (g := fun t ↦ Real.sin (lam * t)) (by fun_prop) Y
  have hT_cos (φ : ℝ) :
      (Polynomial.Chebyshev.T ℝ l).eval (Real.cos φ) = Real.cos ((l : ℝ) * φ) := by
    rw [Polynomial.Chebyshev.T_real_cos]; simp
  have hcos_int : IntervalIntegrable
      (fun φ : ℝ ↦ Real.cos (lam * Real.cos φ) * Real.cos ((l : ℝ) * φ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hsin_int : IntervalIntegrable
      (fun φ : ℝ ↦ Real.sin (lam * Real.cos φ) * Real.cos ((l : ℝ) * φ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hcomb : ((2 * ∫ φ in (0 : ℝ)..Real.pi,
        Real.cos (lam * Real.cos φ) * Real.cos ((l : ℝ) * φ) : ℝ) : ℂ) +
      Complex.I * ((2 * ∫ φ in (0 : ℝ)..Real.pi,
        Real.sin (lam * Real.cos φ) * Real.cos ((l : ℝ) * φ) : ℝ) : ℂ) =
      (2 : ℂ) * ∫ φ in (0 : ℝ)..Real.pi,
        Complex.exp (Complex.I * (lam : ℂ) * (Real.cos φ : ℂ)) *
          (Real.cos ((l : ℝ) * φ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
      mul_left_comm Complex.I (2 : ℂ), ← mul_add,
      ← intervalIntegral.integral_const_mul Complex.I,
      ← intervalIntegral.integral_add (intervalIntegrable_ofReal hcos_int)
        ((intervalIntegrable_ofReal hsin_int).const_mul Complex.I)]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have harg : Complex.I * (lam : ℂ) * (Real.cos φ : ℂ) =
        ((lam * Real.cos φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Complex.ofReal_mul]; ring
  have hint_eq : ∫ ω : S, Complex.exp (Complex.I * (lam : ℂ) *
        (⟪(θ : E), (ω : E)⟫ : ℂ)) * ((Y : C(S, ℝ)) ω : ℂ) ∂σ =
      ∫ ω : S, ((f₁ ω : ℂ) + Complex.I * (f₂ ω : ℂ)) ∂σ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ congrFun hsplit ω)
  have hint_add : ∫ ω : S, ((f₁ ω : ℂ) + Complex.I * (f₂ ω : ℂ)) ∂σ =
      (∫ ω : S, (f₁ ω : ℂ) ∂σ) + Complex.I * ∫ ω : S, (f₂ ω : ℂ) ∂σ := by
    have h1 : Integrable (fun ω : S ↦ (f₁ ω : ℂ)) σ := hf₁.ofReal
    have h2 : Integrable (fun ω : S ↦ Complex.I * (f₂ ω : ℂ)) σ := hf₂.ofReal.const_mul Complex.I
    exact (integral_add h1 h2).trans (by rw [integral_const_mul])
  change ∫ ω : S, Complex.exp (Complex.I * (lam : ℂ) *
      (⟪(θ : E), (ω : E)⟫ : ℂ)) * ((Y : C(S, ℝ)) ω : ℂ) ∂σ = _
  rw [hint_eq, hint_add, integral_complex_ofReal, integral_complex_ofReal, hre_int, him_int]
  simp_rw [hT_cos]
  rw [Complex.ofReal_mul (2 * ∫ φ in (0 : ℝ)..Real.pi,
        Real.cos (lam * Real.cos φ) * Real.cos ((l : ℝ) * φ)),
    Complex.ofReal_mul (2 * ∫ φ in (0 : ℝ)..Real.pi,
        Real.sin (lam * Real.cos φ) * Real.cos ((l : ℝ) * φ))]
  calc (((2 * ∫ φ in (0 : ℝ)..Real.pi,
            Real.cos (lam * Real.cos φ) * Real.cos ((l : ℝ) * φ) : ℝ) : ℂ) *
          ((Y : C(S, ℝ)) θ : ℂ)) +
        Complex.I * (((2 * ∫ φ in (0 : ℝ)..Real.pi,
            Real.sin (lam * Real.cos φ) * Real.cos ((l : ℝ) * φ) : ℝ) : ℂ) *
          ((Y : C(S, ℝ)) θ : ℂ))
      = (((2 * ∫ φ in (0 : ℝ)..Real.pi,
            Real.cos (lam * Real.cos φ) * Real.cos ((l : ℝ) * φ) : ℝ) : ℂ) +
          Complex.I * ((2 * ∫ φ in (0 : ℝ)..Real.pi,
            Real.sin (lam * Real.cos φ) * Real.cos ((l : ℝ) * φ) : ℝ) : ℂ)) *
          ((Y : C(S, ℝ)) θ : ℂ) := by ring
    _ = ((2 : ℂ) * ((Real.pi : ℂ) * Complex.I ^ l * (Real.besselJ (l : ℝ) lam : ℂ))) *
          ((Y : C(S, ℝ)) θ : ℂ) := by
          rw [hcomb, integral_cexp_cos_mul_cos_nat l lam]
    _ = _ := by ring

end PlanarCirclePlaneWave

/-! ### Section 4: Unified `2 ≤ n` formula and degree-zero specializations -/

section Specializations

/-- **Unified plane-wave Funk–Hecke theorem (`2 ≤ n`)**: for every `2 ≤ n`, `l : ℕ`, `0 < lam`,
pole `θ ∈ S^{n-1}`, and spherical harmonic `Y ∈ sphericalHarmonicSubmodule (Fin n) l`,
$$\int_{\mathbb{S}^{n-1}} e^{i\lambda \langle \theta, \omega \rangle}\,Y(\omega)\,
  d\sigma(\omega)
  = (2\pi)^{n/2}\,i^l\,\lambda^{(2-n)/2}\,J_{l + (n-2)/2}(\lambda)\,Y(\theta).$$ -/
theorem integral_toSphere_cexp_inner_mul_harmonic_of_two_le {n : ℕ} (hn : 2 ≤ n) (l : ℕ)
    {lam : ℝ} (hlam : 0 < lam)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (Y : sphericalHarmonicSubmodule (Fin n) l) :
    ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Complex.exp (Complex.I * (lam : ℂ) *
          (⟪(θ : EuclideanSpace ℝ (Fin n)), (ω : EuclideanSpace ℝ (Fin n))⟫ : ℂ)) *
          ((Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) ω : ℂ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (2 * Real.pi : ℂ) ^ ((n : ℂ) / 2) * Complex.I ^ l * (lam : ℂ) ^ ((2 - (n : ℂ)) / 2) *
        (Real.besselJ ((l : ℝ) + ((n : ℝ) - 2) / 2) lam : ℂ) *
        ((Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) θ : ℂ) := by
  rcases hn.eq_or_lt with rfl | hn3
  · rw [integral_toSphere_cexp_inner_mul_harmonic_fin_two l hlam θ Y]
    have h1 : ((2 : ℕ) : ℂ) / 2 = 1 := by norm_num
    have h2 : (2 - ((2 : ℕ) : ℂ)) / 2 = 0 := by norm_num
    have h3 : (((2 : ℕ) : ℝ) - 2) / 2 = 0 := by norm_num
    rw [h1, h2, h3, Complex.cpow_one, Complex.cpow_zero, mul_one, add_zero]
  · exact integral_toSphere_cexp_inner_mul_harmonic hn3 l hlam θ Y

/-- **Degree-zero plane-wave spherical harmonic identity (`3 ≤ n`)**:
$$\int_{\mathbb{S}^{n-1}} e^{i\lambda \langle \theta, \omega \rangle}\,Y(\omega)\,d\sigma(\omega)
  = (2\pi)^{n/2}\,\lambda^{(2-n)/2}\,J_{(n-2)/2}(\lambda)\,Y(\theta).$$ -/
theorem integral_toSphere_cexp_inner_mul_harmonic_zero {n : ℕ} (hn : 3 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (Y : sphericalHarmonicSubmodule (Fin n) 0) :
    ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Complex.exp (Complex.I * (lam : ℂ) *
          (⟪(θ : EuclideanSpace ℝ (Fin n)), (ω : EuclideanSpace ℝ (Fin n))⟫ : ℂ)) *
          ((Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) ω : ℂ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (2 * Real.pi : ℂ) ^ ((n : ℂ) / 2) * (lam : ℂ) ^ ((2 - (n : ℂ)) / 2) *
        (Real.besselJ (((n : ℝ) - 2) / 2) lam : ℂ) *
        ((Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) θ : ℂ) := by
  have h := integral_toSphere_cexp_inner_mul_harmonic hn 0 hlam θ Y
  simpa only [pow_zero, mul_one, Nat.cast_zero, zero_add] using h

/-- **Three-dimensional degree-zero plane-wave spherical average (`n = 3`, `l = 0`)**:
$$\int_{\mathbb{S}^2} e^{i\lambda \langle \theta, \omega \rangle}\,Y(\omega)\,d\sigma(\omega)
  = 4\pi\,\frac{\sin\lambda}{\lambda}\,Y(\theta).$$ -/
theorem integral_toSphere_cexp_inner_mul_harmonic_fin_three_zero {lam : ℝ} (hlam : 0 < lam)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Y : sphericalHarmonicSubmodule (Fin 3) 0) :
    ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Complex.exp (Complex.I * (lam : ℂ) *
          (⟪(θ : EuclideanSpace ℝ (Fin 3)), (ω : EuclideanSpace ℝ (Fin 3))⟫ : ℂ)) *
          ((Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) ω : ℂ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      (4 * Real.pi * Real.sin lam / lam : ℂ) *
        ((Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) θ : ℂ) := by
  have h := integral_toSphere_cexp_inner_mul_harmonic_zero (by norm_num : 3 ≤ 3) hlam θ Y
  rw [h]
  congr 1
  have hord : (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 := by norm_num
  rw [hord, Real.besselJ_one_half hlam]
  have hpow1 : (2 * Real.pi : ℂ) ^ (((3 : ℕ) : ℂ) / 2) =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    push_cast; rfl
  have hpow2 : (lam : ℂ) ^ ((2 - ((3 : ℕ) : ℂ)) / 2) =
      ((lam ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hlam.le]
    congr 1; push_cast; ring
  rw [hpow1, hpow2]
  have hreal : (2 * Real.pi) ^ ((3 : ℝ) / 2) * lam ^ (-(1 / 2 : ℝ)) *
      (Real.sqrt (2 / (Real.pi * lam)) * Real.sin lam) =
      4 * Real.pi * Real.sin lam / lam := by
    have h2pi3 : (2 * Real.pi) ^ ((3 : ℝ) / 2) = 2 * Real.pi * Real.sqrt (2 * Real.pi) := by
      conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add (by positivity),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hlam_inv : lam ^ (-(1 / 2 : ℝ)) = (Real.sqrt lam)⁻¹ := by
      rw [Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow]
    have hsqrt_prod : Real.sqrt (2 * Real.pi) * Real.sqrt (2 / (Real.pi * lam)) =
        2 / Real.sqrt lam := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        show 2 * Real.pi * (2 / (Real.pi * lam)) = 4 / lam by
          field_simp [Real.pi_ne_zero, hlam.ne']; norm_num,
        Real.sqrt_div (by norm_num),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [h2pi3, hlam_inv]
    calc 2 * Real.pi * Real.sqrt (2 * Real.pi) * (Real.sqrt lam)⁻¹ *
          (Real.sqrt (2 / (Real.pi * lam)) * Real.sin lam)
        = 2 * Real.pi * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 / (Real.pi * lam))) *
            (Real.sqrt lam)⁻¹ * Real.sin lam := by ring
      _ = 2 * Real.pi * (2 / Real.sqrt lam) * (Real.sqrt lam)⁻¹ * Real.sin lam := by
            rw [hsqrt_prod]
      _ = 4 * Real.pi * Real.sin lam / (Real.sqrt lam * Real.sqrt lam) := by ring
      _ = 4 * Real.pi * Real.sin lam / lam := by rw [Real.mul_self_sqrt hlam.le]
  exact_mod_cast hreal

end Specializations

end MvPolynomial

end
