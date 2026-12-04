module

public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Laplace Integrals, Explicit Sum Formula, Rodrigues Formula, and Spherical Poisson Kernel

Develops the classical analytic identities for the normalized hyperspherical Legendre (Gegenbauer)
polynomials `Polynomial.sphericalGegenbauerPoly ℝ n l` on $\mathbb{S}^{n-1} \subset \mathbb{R}^n$
and the spherical Poisson kernel `PaperLib.MvPolynomial.sphericalPoissonKernel`:

1. **Laplace / Morimoto integral representation**: `PaperLib.Polynomial.gegenbauerLaplaceIntegral`
   for `0 < α` and `t ∈ [-1, 1]`, proved via the three-term recurrence and the Fundamental Theorem
   of Calculus, specialized to `PaperLib.Polynomial.sphericalGegenbauerPoly_eq_laplaceIntegral`
   (`3 ≤ n`).
2. **Explicit hyperspherical Legendre sum and Chebyshev specialization**:
   `PaperLib.Polynomial.sphericalGegenbauerSum`, the trigonometric Chebyshev formulas
   `PaperLib.Polynomial.sphericalGegenbauerPoly_two_eval_cos` and
   `PaperLib.Polynomial.sphericalGegenbauerPoly_two_eval_arccos` (`n = 2`), and the polynomial
   identity `PaperLib.Polynomial.sphericalGegenbauerPoly_eq_sphericalGegenbauerSum` for all
   `2 ≤ n` and `t : ℝ`.
3. **Rodrigues differentiation representation**: `PaperLib.Polynomial.rodriguesConst`,
   `PaperLib.Polynomial.sphericalGegenbauerPoly_eq_rodrigues` on `(-1, 1)` for `2 ≤ n`, and the
   global `n = 3` Legendre Rodrigues formula
   `PaperLib.Polynomial.sphericalGegenbauerPoly_three_eq_rodrigues`.
4. **Spherical Poisson kernel**: `PaperLib.Polynomial.hasSum_sphericalGegenbauerPoly_poisson`,
   `PaperLib.MvPolynomial.sphericalPoissonKernel`,
   `PaperLib.MvPolynomial.hasSum_sphericalPoissonKernel`,
   `PaperLib.MvPolynomial.integral_sphericalPoissonKernel_weight`,
   `PaperLib.MvPolynomial.tendsto_sphericalPoissonKernel_zero`, and sharpness at `t = 1`
   (`PaperLib.MvPolynomial.not_tendsto_sphericalPoissonKernel_at_one`).

## Main declarations

* `PaperLib.Polynomial.gegenbauerLaplaceIntegral`,
  `PaperLib.Polynomial.gegenbauerLaplaceIntegral_def`,
  `PaperLib.Polynomial.gegenbauerLaplaceIntegral_eq_gegenbauerPoly`,
  `PaperLib.Polynomial.sphericalGegenbauerPoly_eq_laplaceIntegral`.
* `PaperLib.Polynomial.sphericalGegenbauerSum`, `PaperLib.Polynomial.sphericalGegenbauerSum_def`,
  `PaperLib.Polynomial.sphericalGegenbauerSum_eval_one`,
  `PaperLib.Polynomial.sphericalGegenbauerPoly_two_eval_cos`,
  `PaperLib.Polynomial.sphericalGegenbauerPoly_two_eval_arccos`,
  `PaperLib.Polynomial.sphericalGegenbauerPoly_eq_sphericalGegenbauerSum`.
* `PaperLib.Polynomial.rodriguesConst`, `PaperLib.Polynomial.rodriguesConst_def`,
  `PaperLib.Polynomial.rodriguesConst_two`, `PaperLib.Polynomial.rodriguesConst_three`,
  `PaperLib.Polynomial.sphericalGegenbauerPoly_eq_rodrigues`,
  `PaperLib.Polynomial.sphericalGegenbauerPoly_three_eq_rodrigues`.
* `PaperLib.Polynomial.hasSum_sphericalGegenbauerPoly_poisson`,
  `PaperLib.MvPolynomial.sphericalPoissonKernel`,
  `PaperLib.MvPolynomial.sphericalPoissonKernel_def`,
  `PaperLib.MvPolynomial.sphericalPoissonKernel_zero_left`,
  `PaperLib.MvPolynomial.hasSum_sphericalPoissonKernel`,
  `PaperLib.MvPolynomial.integral_sphericalPoissonKernel_weight`,
  `PaperLib.MvPolynomial.tendsto_sphericalPoissonKernel_zero`,
  `PaperLib.MvPolynomial.not_tendsto_sphericalPoissonKernel_at_one`.

## References

* Yuan Xu, *An integral formula for generalized Gegenbauer polynomials and Jacobi polynomials*,
  Advances in Applied Mathematics 29 (2002), `doi:10.1016/s0196-8858(02)00017-9`.
* J. R. Driscoll and D. M. Healy, *Computing Fourier Transforms and Convolutions on the 2-Sphere*,
  Advances in Applied Mathematics 15 (1994), `doi:10.1006/aama.1994.1008`.
* Gábor Szegő, *Orthogonal Polynomials*, Colloquium Publications, vol. 23, American Mathematical
  Society, 1939, `doi:10.1090/coll/023`.
* Helmut Groemer, *Geometric Applications of Fourier Series and Spherical Harmonics*, Cambridge
  University Press, 1996, `doi:10.1017/cbo9780511530005`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Topology

namespace PaperLib.Polynomial

open _root_.Polynomial

section Helpers

private lemma intervalIntegrable_one_sub_sq_rpow {α : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ 2) ^ (α - 1)) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).2
    (TauCeti.integrableOn_Ioo_one_sub_sq_rpow hα)

private lemma intervalIntegrable_ofReal_one_sub_sq_rpow {α : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fun s : ℝ ↦ (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) volume (-1) 1 :=
  intervalIntegrable_iff.2 <|
    Complex.ofRealCLM.integrable_comp (intervalIntegrable_one_sub_sq_rpow hα).def'

private lemma integral_one_sub_sq_rpow_eq {α : ℝ} (hα : 0 < α) :
    ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (α - 1) =
      Real.sqrt Real.pi * Real.Gamma α / Real.Gamma (α + 1 / 2) := by
  have h := TauCeti.integral_Ioo_one_sub_sq_rpow hα
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ProbabilityTheory.beta, Real.Gamma_one_half_eq, add_comm (1 / 2 : ℝ) α] at h
  exact h

private lemma integral_pow_mul_one_sub_sq_rpow_odd (α : ℝ) (k : ℕ) :
    ∫ s in (-1 : ℝ)..1, s ^ (2 * k + 1) * (1 - s ^ 2) ^ (α - 1) = 0 := by
  let f : ℝ → ℝ := fun s ↦ s ^ (2 * k + 1) * (1 - s ^ 2) ^ (α - 1)
  have hsym := intervalIntegral.integral_comp_neg f (a := (-1 : ℝ)) (b := 1)
  rw [show -(-1 : ℝ) = 1 by norm_num] at hsym
  have hodd : ∫ s in (-1 : ℝ)..1, f (-s) = -(∫ s in (-1 : ℝ)..1, f s) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [f]
    rw [neg_sq, pow_succ, pow_mul, neg_sq, ← pow_mul]
    ring
  change ∫ s in (-1 : ℝ)..1, f s = 0
  linarith

private lemma integral_pow_mul_one_sub_sq_rpow_even {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∫ s in (-1 : ℝ)..1, s ^ (2 * k) * (1 - s ^ 2) ^ (α - 1) =
      Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma α / Real.Gamma ((k : ℝ) + α + 1 / 2) := by
  let g : ℝ → ℝ := fun s ↦ s ^ (2 * k) * (1 - s ^ 2) ^ (α - 1)
  have hfull : IntervalIntegrable g volume (-1) 1 := by
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (2 * k)) (Set.uIcc (-1 : ℝ) 1) :=
      (continuous_pow (2 * k)).continuousOn
    simpa only [g, mul_comm] using (intervalIntegrable_one_sub_sq_rpow hα).mul_continuousOn hcont
  have hsub1 : Set.uIcc (-1 : ℝ) 0 ⊆ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc_right zero_le_one
  have hsub2 : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc_left (by norm_num)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hfull.mono_set hsub1) (hfull.mono_set hsub2)
  have hneg := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := 1)
  rw [neg_zero] at hneg
  have heven : ∫ s in (0 : ℝ)..1, g (-s) = ∫ s in (0 : ℝ)..1, g s :=
    intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [g]
      rw [neg_sq, pow_mul, neg_sq, ← pow_mul]
  have hsplit : ∫ s in (-1 : ℝ)..1, g s = 2 * ∫ s in (0 : ℝ)..1, g s := by linarith
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s)
    (g := fun u ↦ u ^ ((k : ℝ) + 1 / 2 - 1) * (1 - u) ^ (α - 1))
    (continuous_pow 2).continuousOn
    (fun s _ ↦ (hasDerivAt_pow 2 s).congr_deriv (by ring))
    (fun s hs ↦ by rw [min_eq_left zero_le_one] at hs; linarith [hs.1])
  rw [zero_pow two_ne_zero, one_pow,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity : 0 < (k : ℝ) + 1 / 2) hα,
    ProbabilityTheory.beta] at hsub
  dsimp only [Function.comp_apply] at hsub
  have hcongr : ∫ s in (0 : ℝ)..1, ((s ^ 2) ^ ((k : ℝ) + 1 / 2 - 1) * (1 - s ^ 2) ^ (α - 1)) *
        (2 * s) = 2 * ∫ s in (0 : ℝ)..1, g s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ s ∂volume, s ≠ (0 : ℝ) by rw [ae_iff]; simp] with s _hs0 hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_pow : (s ^ 2) ^ ((k : ℝ) + 1 / 2 - 1) * s = s ^ (2 * k) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.1.le]
      conv_lhs => rhs; rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs.1, show ((2 : ℕ) : ℝ) * ((k : ℝ) + 1 / 2 - 1) + 1 =
        ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    dsimp only [g]
    calc ((s ^ 2) ^ ((k : ℝ) + 1 / 2 - 1) * (1 - s ^ 2) ^ (α - 1)) * (2 * s)
        = 2 * (((s ^ 2) ^ ((k : ℝ) + 1 / 2 - 1) * s) * (1 - s ^ 2) ^ (α - 1)) := by ring
      _ = 2 * (s ^ (2 * k) * (1 - s ^ 2) ^ (α - 1)) := by rw [hs_pow]
  change ∫ s in (-1 : ℝ)..1, g s = _
  rw [hsplit, ← hcongr, hsub, show (k : ℝ) + 1 / 2 + α = (k : ℝ) + α + 1 / 2 by ring]

private lemma choose_add_sub_one_pos {s : ℝ} (hs : 0 < s) (l : ℕ) :
    0 < Ring.choose ((l : ℝ) + s - 1) l := by
  have h1 : (l ! : ℝ) * Ring.choose ((l : ℝ) + s - 1) l = (ascPochhammer ℝ l).eval s := by
    have h : (l ! : ℝ) * Ring.multichoose s l = (ascPochhammer ℕ l).smeval s := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer s l
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] at h
  have h2 := Real.Gamma_add_nat_div_Gamma_eq s
    (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) (n := l)
  rw [add_comm s (l : ℝ), ← h1] at h2
  have hlpos : (0 : ℝ) < l ! := Nat.cast_pos.mpr l.factorial_pos
  have hG1 : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  have hchoose : Ring.choose ((l : ℝ) + s - 1) l =
      Real.Gamma ((l : ℝ) + s) / ((l ! : ℝ) * Real.Gamma s) := by
    field_simp [hlpos.ne', hG1.ne'] at h2 ⊢
    linarith
  rw [hchoose]
  positivity

private lemma succ_mul_choose_real (a : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose a (k + 1) = a * Ring.choose (a - 1) k := by
  simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] using
    Ring.choose_smul_choose a (show 1 ≤ k + 1 by omega)

end Helpers

/-! ### Section 1: Laplace / Morimoto integral representation -/

section LaplaceIntegral

/-- Complex Laplace / Morimoto integral representation kernel for Gegenbauer polynomials:
`(Γ(α + 1/2) / (√π Γ(α))) * ∫ s in -1..1, (t + i √(1 - t^2) s)^l (1 - s^2)^(α - 1)`. -/
def gegenbauerLaplaceIntegral (α : ℝ) (l : ℕ) (t : ℝ) : ℂ :=
  ((Real.Gamma (α + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma α) : ℝ) : ℂ) *
    ∫ s in (-1 : ℝ)..1,
      (((t : ℂ) + Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ) * (s : ℂ)) ^ l *
        (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ))

/-- Definitional unfolding of `PaperLib.Polynomial.gegenbauerLaplaceIntegral`. -/
theorem gegenbauerLaplaceIntegral_def (α : ℝ) (l : ℕ) (t : ℝ) :
    gegenbauerLaplaceIntegral α l t =
      ((Real.Gamma (α + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma α) : ℝ) : ℂ) *
        ∫ s in (-1 : ℝ)..1,
          (((t : ℂ) + Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ) * (s : ℂ)) ^ l *
            (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) := by rfl

private lemma gegenbauerLaplaceIntegral_recurrence {α : ℝ} (hα : 0 < α) (l : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    2 * ((l : ℂ) + 1 + (α : ℂ)) * (t : ℂ) * gegenbauerLaplaceIntegral α (l + 1) t =
      ((l : ℂ) + 1 + 2 * (α : ℂ)) * gegenbauerLaplaceIntegral α (l + 2) t +
        ((l : ℂ) + 1) * gegenbauerLaplaceIntegral α l t := by
  let r : ℝ := Real.sqrt (1 - t ^ 2)
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hr2 : r ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  let u : ℝ → ℂ := fun s ↦ (t : ℂ) + Complex.I * (r : ℂ) * (s : ℂ)
  let c : ℂ := ((Real.Gamma (α + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma α) : ℝ) : ℂ)
  let F : ℝ → ℂ := fun s ↦ u s ^ (l + 1) * (((1 - s ^ 2) ^ α : ℝ) : ℂ)
  let G' : ℝ → ℂ := fun s ↦
    (((l : ℂ) + 1) * u s ^ l * (Complex.I * (r : ℂ)) * ((1 - s ^ 2 : ℝ) : ℂ) +
      u s ^ (l + 1) * (-2 * (α : ℂ) * (s : ℂ))) * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)
  have hu_cont : Continuous u := by fun_prop
  have hF_cont : ContinuousOn F (Set.Icc (-1 : ℝ) 1) := by
    have hrpow : Continuous fun s : ℝ ↦ (1 - s ^ 2) ^ α :=
      Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα.le
    exact (hu_cont.pow (l + 1)).mul (Complex.continuous_ofReal.comp hrpow) |>.continuousOn
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (Complex.I * (r : ℂ)) s := fun s ↦ by
    have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    exact ((hasDerivAt_const s (t : ℂ)).add
      (hid.const_mul (Complex.I * (r : ℂ)))).congr_deriv (by simp)
  have hpow_deriv : ∀ (k : ℕ) (s : ℝ),
      HasDerivAt (fun x : ℝ ↦ u x ^ k) ((k : ℂ) * u s ^ (k - 1) * (Complex.I * (r : ℂ))) s := by
    intro k s
    induction k with
    | zero => simpa using hasDerivAt_const s (1 : ℂ)
    | succ k ih =>
      have hm := (hu_deriv s).fun_mul ih
      have heq : (fun x : ℝ ↦ u x ^ (k + 1)) = fun x : ℝ ↦ u x * u x ^ k := by
        ext x; exact pow_succ' (u x) k
      rw [heq]
      refine hm.congr_deriv ?_
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
  have hF_deriv : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (G' s) s := fun s hs ↦ by
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hpow_u : HasDerivAt (fun x : ℝ ↦ u x ^ (l + 1))
        (((l : ℂ) + 1) * u s ^ l * (Complex.I * (r : ℂ))) s := by
      simpa [Nat.cast_add, Nat.cast_one] using hpow_deriv (l + 1) s
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * s) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)).congr_deriv (by ring)
    have hrpow_r : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ α)
        (α * (1 - s ^ 2) ^ (α - 1) * (-2 * s)) s :=
      (hbase.rpow_const (Or.inl h1s.ne')).congr_deriv (by ring)
    have hrpow_c : HasDerivAt (fun x : ℝ ↦ (((1 - x ^ 2) ^ α : ℝ) : ℂ))
        (((-2 * α * s : ℝ) : ℂ) * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) s := by
      refine hrpow_r.ofReal_comp.congr_deriv ?_
      push_cast
      ring
    have hmul := hpow_u.mul hrpow_c
    refine hmul.congr_deriv ?_
    have hrp : (1 - s ^ 2) ^ α = (1 - s ^ 2) * (1 - s ^ 2) ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add h1s, Real.rpow_one]
    dsimp only [G']
    rw [hrp]
    push_cast
    ring
  have hG'_int : IntervalIntegrable G' volume (-1) 1 := by
    have hcont : ContinuousOn (fun s : ℝ ↦
        ((l : ℂ) + 1) * u s ^ l * (Complex.I * (r : ℂ)) * ((1 - s ^ 2 : ℝ) : ℂ) +
          u s ^ (l + 1) * (-2 * (α : ℂ) * (s : ℂ))) (Set.uIcc (-1 : ℝ) 1) := by
      refine Continuous.continuousOn ?_
      fun_prop
    simpa only [G', mul_comm] using
      (intervalIntegrable_ofReal_one_sub_sq_rpow hα).mul_continuousOn hcont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hF_cont hF_deriv hG'_int
  have hF1 : F 1 = 0 := by simp [F, Real.zero_rpow hα.ne']
  have hFm1 : F (-1) = 0 := by simp [F, Real.zero_rpow hα.ne']
  rw [hF1, hFm1, sub_zero] at hftc
  have hmul0 : c * (Complex.I * (r : ℂ)) * ∫ s in (-1 : ℝ)..1, G' s = 0 := by rw [hftc, mul_zero]
  have hG'_rew : (fun s : ℝ ↦ (Complex.I * (r : ℂ)) * G' s) = fun s : ℝ ↦
      -((l : ℂ) + 1 + 2 * (α : ℂ)) * (u s ^ (l + 2) * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) +
      (2 * ((l : ℂ) + 1 + (α : ℂ)) * (t : ℂ)) *
        (u s ^ (l + 1) * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) +
      (-((l : ℂ) + 1)) * (u s ^ l * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) := by
    ext s
    have hr2c : (r : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by exact_mod_cast hr2
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hquad : (u s) ^ 2 - 2 * (t : ℂ) * u s + 1 =
        (1 - (t : ℂ) ^ 2) * (1 - (s : ℂ) ^ 2) := by
      dsimp only [u]
      linear_combination -(s : ℂ) ^ 2 * hr2c + (s : ℂ) ^ 2 * (r : ℂ) ^ 2 * hI2
    dsimp only [G']
    have hus : Complex.I * (r : ℂ) * (s : ℂ) = u s - (t : ℂ) := by dsimp only [u]; ring
    have hbr : (Complex.I * (r : ℂ)) *
        (((l : ℂ) + 1) * u s ^ l * (Complex.I * (r : ℂ)) * ((1 - s ^ 2 : ℝ) : ℂ) +
          u s ^ (l + 1) * (-2 * (α : ℂ) * (s : ℂ))) =
        -((l : ℂ) + 1 + 2 * (α : ℂ)) * u s ^ (l + 2) +
          2 * ((l : ℂ) + 1 + (α : ℂ)) * (t : ℂ) * u s ^ (l + 1) -
          ((l : ℂ) + 1) * u s ^ l := by
      calc (Complex.I * (r : ℂ)) *
            (((l : ℂ) + 1) * u s ^ l * (Complex.I * (r : ℂ)) * ((1 - s ^ 2 : ℝ) : ℂ) +
              u s ^ (l + 1) * (-2 * (α : ℂ) * (s : ℂ)))
          = ((l : ℂ) + 1) * u s ^ l * (Complex.I ^ 2 * (r : ℂ) ^ 2 * (1 - (s : ℂ) ^ 2)) -
              2 * (α : ℂ) * u s ^ (l + 1) * (Complex.I * (r : ℂ) * (s : ℂ)) := by
            push_cast; ring
        _ = ((l : ℂ) + 1) * u s ^ l * (-((1 - (t : ℂ) ^ 2) * (1 - (s : ℂ) ^ 2))) -
              2 * (α : ℂ) * u s ^ (l + 1) * (u s - (t : ℂ)) := by rw [hI2, hr2c, hus]; ring
        _ = ((l : ℂ) + 1) * u s ^ l * (-((u s) ^ 2 - 2 * (t : ℂ) * u s + 1)) -
              2 * (α : ℂ) * u s ^ (l + 1) * (u s - (t : ℂ)) := by rw [hquad]
        _ = _ := by rw [pow_succ, pow_succ (u s) l]; ring
    calc (Complex.I * (r : ℂ)) *
          ((((l : ℂ) + 1) * u s ^ l * (Complex.I * (r : ℂ)) * ((1 - s ^ 2 : ℝ) : ℂ) +
              u s ^ (l + 1) * (-2 * (α : ℂ) * (s : ℂ))) *
            (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ))
        = ((Complex.I * (r : ℂ)) *
            (((l : ℂ) + 1) * u s ^ l * (Complex.I * (r : ℂ)) * ((1 - s ^ 2 : ℝ) : ℂ) +
              u s ^ (l + 1) * (-2 * (α : ℂ) * (s : ℂ)))) *
            (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ) := by ring
      _ = (-((l : ℂ) + 1 + 2 * (α : ℂ)) * u s ^ (l + 2) +
              2 * ((l : ℂ) + 1 + (α : ℂ)) * (t : ℂ) * u s ^ (l + 1) -
              ((l : ℂ) + 1) * u s ^ l) *
            (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ) := by rw [hbr]
      _ = _ := by ring
  have hint_uk (k : ℕ) : IntervalIntegrable
      (fun s : ℝ ↦ u s ^ k * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) volume (-1) 1 := by
    have hcont : ContinuousOn (fun s : ℝ ↦ u s ^ k) (Set.uIcc (-1 : ℝ) 1) :=
      (hu_cont.fun_pow k).continuousOn
    simpa only [mul_comm] using
      (intervalIntegrable_ofReal_one_sub_sq_rpow hα).mul_continuousOn hcont
  rw [mul_assoc, ← intervalIntegral.integral_const_mul, hG'_rew,
    intervalIntegral.integral_add
      ((hint_uk (l + 2)).const_mul _ |>.add ((hint_uk (l + 1)).const_mul _))
      ((hint_uk l).const_mul _),
    intervalIntegral.integral_add ((hint_uk (l + 2)).const_mul _) ((hint_uk (l + 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmul0
  have hcomb :
      -((l : ℂ) + 1 + 2 * (α : ℂ)) * gegenbauerLaplaceIntegral α (l + 2) t +
        2 * ((l : ℂ) + 1 + (α : ℂ)) * (t : ℂ) * gegenbauerLaplaceIntegral α (l + 1) t -
        ((l : ℂ) + 1) * gegenbauerLaplaceIntegral α l t = 0 := by
    simp only [gegenbauerLaplaceIntegral_def]
    change -((l : ℂ) + 1 + 2 * (α : ℂ)) * (c * ∫ s in (-1 : ℝ)..1,
          u s ^ (l + 2) * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) +
        2 * ((l : ℂ) + 1 + (α : ℂ)) * (t : ℂ) * (c * ∫ s in (-1 : ℝ)..1,
          u s ^ (l + 1) * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) -
        ((l : ℂ) + 1) * (c * ∫ s in (-1 : ℝ)..1,
          u s ^ l * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) = 0
    linear_combination hmul0
  linear_combination hcomb

/-- **Laplace / Morimoto integral representation** for classical Gegenbauer polynomials:
for `0 < α`, `l : ℕ`, and `t ∈ [-1, 1]`,
`gegenbauerLaplaceIntegral α l t = (Ring.choose (l + 2α - 1) l)⁻¹ * C_l^α(t)`. -/
theorem gegenbauerLaplaceIntegral_eq_gegenbauerPoly {α : ℝ} (hα : 0 < α) (l : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    gegenbauerLaplaceIntegral α l t =
      (((Ring.choose ((l : ℝ) + 2 * α - 1) l : ℝ)⁻¹ *
        (gegenbauerPoly ℝ α l).eval t : ℝ) : ℂ) := by
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGhalf : Real.Gamma (α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hconst_int :
      ((Real.Gamma (α + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma α) : ℝ) : ℂ) *
        ∫ s in (-1 : ℝ)..1, (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ) = 1 := by
    rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_mul,
      integral_one_sub_sq_rpow_eq hα]
    norm_cast
    field_simp [hGα, hGhalf, hsq]
  have hcho_pos (k : ℕ) : 0 < Ring.choose ((k : ℝ) + 2 * α - 1) k :=
    choose_add_sub_one_pos (by linarith) k
  rcases eq_or_lt_of_le ht.1 with rfl | ht_lo
  · rw [gegenbauerLaplaceIntegral_def]
    have hsqrt0 : Real.sqrt (1 - (-1 : ℝ) ^ 2) = 0 := by norm_num
    have hint_eq : (fun s : ℝ ↦
        (((-1 : ℝ) : ℂ) + Complex.I * (Real.sqrt (1 - (-1 : ℝ) ^ 2) : ℂ) * (s : ℂ)) ^ l *
          (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) =
        fun s : ℝ ↦ (-1 : ℂ) ^ l * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ) := by
      ext s
      rw [hsqrt0]
      simp
    rw [hint_eq, intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm _ ((-1 : ℂ) ^ l),
      mul_assoc, hconst_int, mul_one, gegenbauerPoly_eval_neg, ← eval_one_gegenbauerPoly ℝ α l,
      ← mul_assoc, mul_comm _ ((-1 : ℝ) ^ l), mul_assoc,
      inv_mul_cancel₀ (eval_one_gegenbauerPoly_pos hα l).ne', mul_one]
    push_cast
    rfl
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_hi
    · rw [gegenbauerLaplaceIntegral_def]
      simp only [one_pow, sub_self, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, zero_mul,
        add_zero, Complex.ofReal_one, one_mul]
      rw [hconst_int, ← eval_one_gegenbauerPoly ℝ α l,
        inv_mul_cancel₀ (eval_one_gegenbauerPoly_pos hα l).ne']
      rfl
    · have htIoo : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht_lo, ht_hi⟩
      induction l using Nat.strongRecOn with | ind l ih =>
      match l with
      | 0 =>
        rw [gegenbauerLaplaceIntegral_def]
        simpa [gegenbauerPoly_zero] using hconst_int
      | 1 =>
        rw [gegenbauerLaplaceIntegral_def]
        have hlin : ∫ s in (-1 : ℝ)..1,
            ((t : ℂ) + Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ) * (s : ℂ)) ^ 1 *
              (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ) =
            (t : ℂ) * (∫ s in (-1 : ℝ)..1, (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) +
              (Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ)) *
                (∫ s in (-1 : ℝ)..1, (s : ℂ) * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) := by
          have hi1 : IntervalIntegrable (fun s : ℝ ↦
              (t : ℂ) * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) volume (-1) 1 :=
            (intervalIntegrable_ofReal_one_sub_sq_rpow hα).const_mul _
          have hi2 : IntervalIntegrable (fun s : ℝ ↦
              (Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ)) *
                ((s : ℂ) * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ))) volume (-1) 1 :=
            ((intervalIntegrable_ofReal_one_sub_sq_rpow hα).mul_continuousOn
              Complex.continuous_ofReal.continuousOn).congr
              (fun s _ ↦ by ring) |>.const_mul _
          have h_integrand : (fun s : ℝ ↦
              ((t : ℂ) + Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ) * (s : ℂ)) ^ 1 *
                (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) =
              fun s : ℝ ↦ (t : ℂ) * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ) +
                (Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ)) *
                  ((s : ℂ) * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) := by
            ext s; rw [pow_one]; ring
          rw [h_integrand, intervalIntegral.integral_add hi1 hi2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hodd_c : ∫ s in (-1 : ℝ)..1, (s : ℂ) * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ) = 0 := by
          have h0 : (fun s : ℝ ↦ (s : ℂ) * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) =
              fun s : ℝ ↦ ((s ^ (2 * 0 + 1) * (1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ) := by
            ext s; simp
          rw [h0, intervalIntegral.integral_ofReal, integral_pow_mul_one_sub_sq_rpow_odd α 0,
            Complex.ofReal_zero]
        rw [hlin, hodd_c, mul_zero, add_zero, ← mul_assoc, mul_comm _ (t : ℂ), mul_assoc,
          hconst_int, mul_one]
        simp only [Nat.cast_one, show (1 : ℝ) + 2 * α - 1 = 2 * α by ring, Ring.choose_one_right,
          gegenbauerPoly_one, eval_mul, eval_C, eval_X]
        rw [← mul_assoc, inv_mul_cancel₀ (by linarith : 2 * α ≠ 0), one_mul]
      | k + 2 =>
        have hrec_int := gegenbauerLaplaceIntegral_recurrence hα k htIoo
        rw [ih (k + 1) (by omega), ih k (by omega)] at hrec_int
        have hrec_poly := eval_gegenbauerPoly_recurrence ℝ α k t
        set c0 : ℝ := Ring.choose ((k : ℝ) + 2 * α - 1) k
        set c1 : ℝ := Ring.choose (((k + 1 : ℕ) : ℝ) + 2 * α - 1) (k + 1)
        set c2 : ℝ := Ring.choose (((k + 2 : ℕ) : ℝ) + 2 * α - 1) (k + 2)
        have hc0 : c0 ≠ 0 := (hcho_pos k).ne'
        have hc1 : c1 ≠ 0 := (hcho_pos (k + 1)).ne'
        have hc2 : c2 ≠ 0 := (hcho_pos (k + 2)).ne'
        have hch1 : ((k : ℝ) + 1) * c1 = ((k : ℝ) + 2 * α) * c0 := by
          have h := succ_mul_choose_real (((k + 1 : ℕ) : ℝ) + 2 * α - 1) k
          rw [show ((k + 1 : ℕ) : ℝ) + 2 * α - 1 - 1 = (k : ℝ) + 2 * α - 1 by push_cast; ring,
            show ((k + 1 : ℕ) : ℝ) + 2 * α - 1 = (k : ℝ) + 2 * α by push_cast; ring] at h
          dsimp only [c0, c1]
          rw [show ((k + 1 : ℕ) : ℝ) + 2 * α - 1 = (k : ℝ) + 2 * α by push_cast; ring]
          exact h
        have hch2 : ((k : ℝ) + 2) * c2 = ((k : ℝ) + 1 + 2 * α) * c1 := by
          have h := succ_mul_choose_real (((k + 2 : ℕ) : ℝ) + 2 * α - 1) (k + 1)
          rw [show ((k + 2 : ℕ) : ℝ) + 2 * α - 1 - 1 = ((k + 1 : ℕ) : ℝ) + 2 * α - 1 by
              push_cast; ring,
            show ((k + 2 : ℕ) : ℝ) + 2 * α - 1 = (k : ℝ) + 1 + 2 * α by push_cast; ring,
            show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring] at h
          dsimp only [c1, c2]
          rw [show ((k + 2 : ℕ) : ℝ) + 2 * α - 1 = (k : ℝ) + 1 + 2 * α by push_cast; ring]
          exact h
        have hrec_div :
            2 * ((k : ℝ) + 1 + α) * t * (c1⁻¹ * (gegenbauerPoly ℝ α (k + 1)).eval t) =
              ((k : ℝ) + 1 + 2 * α) * (c2⁻¹ * (gegenbauerPoly ℝ α (k + 2)).eval t) +
                ((k : ℝ) + 1) * (c0⁻¹ * (gegenbauerPoly ℝ α k).eval t) := by
          field_simp [hc0, hc1, hc2]
          linear_combination c0 * c2 * hrec_poly +
            (gegenbauerPoly ℝ α (k + 2)).eval t * c0 * hch2 -
            (gegenbauerPoly ℝ α k).eval t * c2 * hch1
        have hrec_c := congrArg (fun x : ℝ ↦ (x : ℂ)) hrec_div
        push_cast at hrec_int hrec_c ⊢
        have hden_c : ((k : ℂ) + 1 + 2 * (α : ℂ)) ≠ 0 := by
          have hpos : 0 < (k : ℝ) + 1 + 2 * α := by positivity
          exact_mod_cast hpos.ne'
        apply mul_left_cancel₀ hden_c
        linear_combination -hrec_int + hrec_c

/-- **Laplace / Morimoto integral representation** of the normalized spherical Gegenbauer
polynomials `sphericalGegenbauerPoly ℝ n l` for `3 ≤ n` and `t ∈ [-1, 1]`. -/
theorem sphericalGegenbauerPoly_eq_laplaceIntegral {n : ℕ} (hn : 3 ≤ n) (l : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (((sphericalGegenbauerPoly ℝ n l).eval t : ℝ) : ℂ) =
      ((MvPolynomial.sphereSurfaceArea (n - 2) /
          MvPolynomial.sphereSurfaceArea (n - 1) : ℝ) : ℂ) *
        ∫ s in (-1 : ℝ)..1,
          (((t : ℂ) + Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ) * (s : ℂ)) ^ l *
            (((1 - s ^ 2) ^ (((n : ℝ) - 4) / 2) : ℝ) : ℂ)) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set α : ℝ := ((n : ℝ) - 2) / 2
  have hα : 0 < α := by dsimp only [α]; linarith
  have harea : MvPolynomial.sphereSurfaceArea (n - 2) / MvPolynomial.sphereSurfaceArea (n - 1) =
      Real.Gamma (α + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma α) := by
    rw [MvPolynomial.sphereSurfaceArea_def, MvPolynomial.sphereSurfaceArea_def,
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    rw [show ((n : ℝ) - 2) / 2 = α by rfl,
      show ((n : ℝ) - 1) / 2 = α + 1 / 2 by dsimp only [α]; ring,
      show Real.pi ^ (α + 1 / 2) = Real.pi ^ α * Real.sqrt Real.pi by
        rw [Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]]
    have hG1 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hG2 : Real.Gamma (α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi : Real.pi ^ α ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hG1, hG2, hpi, hsq]
  have hreal : (sphericalGegenbauerPoly ℝ n l).eval t =
      (Ring.choose ((l : ℝ) + 2 * α - 1) l)⁻¹ * (gegenbauerPoly ℝ α l).eval t := by
    rw [sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hn l, eval_mul, eval_C,
      eval_one_gegenbauerPoly]
  have hlap := gegenbauerLaplaceIntegral_eq_gegenbauerPoly hα l ht
  rw [gegenbauerLaplaceIntegral_def, ← harea,
    show α - 1 = ((n : ℝ) - 4) / 2 by dsimp only [α]; ring] at hlap
  rw [hreal, ← hlap]

end LaplaceIntegral

/-! ### Section 2: Explicit hyperspherical Legendre sum and Chebyshev specialization -/

section ExplicitSumAndChebyshev

/-- Explicit polynomial sum formula for the normalized hyperspherical Legendre polynomial
`P_l^{(n)}(t)`:
`l! * Γ((n - 1) / 2) * ∑ j ≤ l / 2, (-1)^j * (1 - t^2)^j * t^(l - 2j) /
  (4^j * j! * (l - 2j)! * Γ(j + (n - 1) / 2))`. -/
def sphericalGegenbauerSum (n l : ℕ) (t : ℝ) : ℝ :=
  (Nat.factorial l : ℝ) * Real.Gamma (((n : ℝ) - 1) / 2) *
    ∑ j ∈ Finset.range (l / 2 + 1),
      (-1 : ℝ) ^ j * ((1 - t ^ 2) ^ j * t ^ (l - 2 * j)) /
        ((4 : ℝ) ^ j * (Nat.factorial j : ℝ) * (Nat.factorial (l - 2 * j) : ℝ) *
          Real.Gamma ((j : ℝ) + ((n : ℝ) - 1) / 2))

/-- Definitional unfolding of `PaperLib.Polynomial.sphericalGegenbauerSum`. -/
theorem sphericalGegenbauerSum_def (n l : ℕ) (t : ℝ) :
    sphericalGegenbauerSum n l t =
      (Nat.factorial l : ℝ) * Real.Gamma (((n : ℝ) - 1) / 2) *
        ∑ j ∈ Finset.range (l / 2 + 1),
          (-1 : ℝ) ^ j * ((1 - t ^ 2) ^ j * t ^ (l - 2 * j)) /
            ((4 : ℝ) ^ j * (Nat.factorial j : ℝ) * (Nat.factorial (l - 2 * j) : ℝ) *
              Real.Gamma ((j : ℝ) + ((n : ℝ) - 1) / 2)) := by rfl

private def sphericalGegenbauerSumPoly (n l : ℕ) : ℝ[X] :=
  C ((Nat.factorial l : ℝ) * Real.Gamma (((n : ℝ) - 1) / 2)) *
    ∑ j ∈ Finset.range (l / 2 + 1),
      C ((-1 : ℝ) ^ j / ((4 : ℝ) ^ j * (Nat.factorial j : ℝ) *
          (Nat.factorial (l - 2 * j) : ℝ) * Real.Gamma ((j : ℝ) + ((n : ℝ) - 1) / 2))) *
        (1 - X ^ 2) ^ j * X ^ (l - 2 * j)

private lemma eval_sphericalGegenbauerSumPoly (n l : ℕ) (t : ℝ) :
    (sphericalGegenbauerSumPoly n l).eval t = sphericalGegenbauerSum n l t := by
  rw [sphericalGegenbauerSumPoly, sphericalGegenbauerSum_def, eval_mul, eval_C, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
  ring

/-- Endpoint normalization `sphericalGegenbauerSum n l 1 = 1` for all `2 ≤ n` and `l : ℕ`. -/
@[simp]
theorem sphericalGegenbauerSum_eval_one {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    sphericalGegenbauerSum n l 1 = 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hG : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hlf : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [sphericalGegenbauerSum_def, Finset.sum_range_succ']
  have hrest : ∑ j ∈ Finset.range (l / 2),
      (-1 : ℝ) ^ (j + 1) * ((1 - (1 : ℝ) ^ 2) ^ (j + 1) * (1 : ℝ) ^ (l - 2 * (j + 1))) /
        ((4 : ℝ) ^ (j + 1) * (Nat.factorial (j + 1) : ℝ) *
          (Nat.factorial (l - 2 * (j + 1)) : ℝ) *
          Real.Gamma (((j + 1 : ℕ) : ℝ) + ((n : ℝ) - 1) / 2)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [zero_pow (Nat.succ_ne_zero j)]
  rw [hrest, zero_add]
  simp only [pow_zero, one_pow, sub_self, mul_one, Nat.mul_zero, Nat.sub_zero,
    Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add]
  field_simp [hlf, hG]

/-- Two-dimensional trigonometric formula:
`(sphericalGegenbauerPoly ℝ 2 l).eval (Real.cos θ) = Real.cos (l * θ)`. -/
theorem sphericalGegenbauerPoly_two_eval_cos (l : ℕ) (θ : ℝ) :
    (sphericalGegenbauerPoly ℝ 2 l).eval (Real.cos θ) = Real.cos ((l : ℝ) * θ) := by
  rw [sphericalGegenbauerPoly_two_dim_eq_chebyshevT]
  simp [Chebyshev.T_real_cos]

/-- Two-dimensional inverse-cosine formula on `[-1, 1]`:
`(sphericalGegenbauerPoly ℝ 2 l).eval t = Real.cos (l * Real.arccos t)`. -/
theorem sphericalGegenbauerPoly_two_eval_arccos (l : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (sphericalGegenbauerPoly ℝ 2 l).eval t = Real.cos ((l : ℝ) * Real.arccos t) := by
  simpa [Real.cos_arccos ht.1 ht.2] using sphericalGegenbauerPoly_two_eval_cos l (Real.arccos t)

private lemma complex_choose_even_sum_re (l : ℕ) (t r : ℝ) (hr : r ^ 2 = 1 - t ^ 2) :
    (((t : ℂ) + (r : ℂ) * Complex.I) ^ l).re =
      ∑ j ∈ Finset.range (l / 2 + 1),
        (l.choose (2 * j) : ℝ) * (-1 : ℝ) ^ j * (1 - t ^ 2) ^ j * t ^ (l - 2 * j) := by
  have hexp : ((t : ℂ) + (r : ℂ) * Complex.I) ^ l =
      ∑ k ∈ Finset.range (l + 1),
        (l.choose k : ℂ) * (t : ℂ) ^ (l - k) * ((r : ℂ) ^ k * Complex.I ^ k) := by
    rw [add_comm (t : ℂ), add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hexp, Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.range (l + 1)) Even]
  have hodd : ∑ k ∈ (Finset.range (l + 1)).filter (fun k ↦ ¬Even k),
      ((l.choose k : ℂ) * (t : ℂ) ^ (l - k) * ((r : ℂ) ^ k * Complex.I ^ k)).re = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_odd : Odd k := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2
    have hre_real : (l.choose k : ℂ) * (t : ℂ) ^ (l - k) * (r : ℂ) ^ k =
        (((l.choose k : ℝ) * t ^ (l - k) * r ^ k : ℝ) : ℂ) := by
      push_cast; ring
    have hmod : k % 4 = 1 ∨ k % 4 = 3 := by rcases hk_odd with ⟨m, rfl⟩; omega
    rw [← mul_assoc, hre_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.I_pow_eq_pow_mod]
    rcases hmod with h1 | h3
    · simp [h1]
    · simp [h3]
  rw [hodd, add_zero]
  refine Finset.sum_bij (fun k _ ↦ k / 2)
    (fun k hk ↦ Finset.mem_range.mpr
      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      rcases h1 with ⟨m₁, rfl⟩; rcases h2 with ⟨m₂, rfl⟩; omega)
    (fun j hj ↦ ⟨2 * j, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), ⟨j, by omega⟩⟩,
      by omega⟩)
    (fun k hk ↦ ?_)
  rcases (Finset.mem_filter.mp hk).2 with ⟨j, rfl⟩
  rw [show (j + j) / 2 = j by omega, show j + j = 2 * j by omega]
  have hI2j : Complex.I ^ (2 * j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
    rw [pow_mul, Complex.I_sq]; push_cast; rfl
  have hr2j : (r : ℂ) ^ (2 * j) = (((1 - t ^ 2 : ℝ) ^ j : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, pow_mul, hr]
  have hreal : (l.choose (2 * j) : ℂ) * (t : ℂ) ^ (l - 2 * j) * ((r : ℂ) ^ (2 * j) *
      Complex.I ^ (2 * j)) =
      (((l.choose (2 * j) : ℝ) * (-1 : ℝ) ^ j * (1 - t ^ 2) ^ j * t ^ (l - 2 * j) : ℝ) : ℂ) := by
    rw [hI2j, hr2j]
    push_cast
    ring
  rw [hreal, Complex.ofReal_re]

private lemma sphericalGegenbauerPoly_two_eq_sum_Icc (l : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (sphericalGegenbauerPoly ℝ 2 l).eval t = sphericalGegenbauerSum 2 l t := by
  let θ : ℝ := Real.arccos t
  have hcos : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg t) (Real.arccos_le_pi t)
  have hsin_sq : Real.sin θ ^ 2 = 1 - t ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [hcos] at hsc
    linarith
  have hsin : Real.sin θ = Real.sqrt (1 - t ^ 2) := by
    rw [← Real.sqrt_sq hsin_nonneg, hsin_sq]
  have hbase : (t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℂ) * Complex.I =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [hcos, hsin]
  have hdeMoivre : ((t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℂ) * Complex.I) ^ l =
      ((Real.cos ((l : ℝ) * θ) : ℝ) : ℂ) + ((Real.sin ((l : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
    rw [hbase]
    have h1 : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I = Complex.exp (θ * Complex.I) := by
      rw [Complex.exp_mul_I]; push_cast; rfl
    rw [h1, ← Complex.exp_nat_mul, show (l : ℂ) * ((θ : ℂ) * Complex.I) =
      (((l : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre_lhs : (((t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℂ) * Complex.I) ^ l).re =
      Real.cos ((l : ℝ) * θ) := by
    rw [hdeMoivre, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [sphericalGegenbauerPoly_two_eval_arccos l ht, ← hre_lhs,
    complex_choose_even_sum_re l t (Real.sqrt (1 - t ^ 2))
      (Real.sq_sqrt (by nlinarith [ht.1, ht.2])),
    sphericalGegenbauerSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h2jl : 2 * j ≤ l := by have := Finset.mem_range.mp hj; omega
  have hGhalf : Real.Gamma (((2 : ℕ) - 1 : ℝ) / 2) = Real.sqrt Real.pi := by
    rw [show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  have hGj : Real.Gamma ((j : ℝ) + (((2 : ℕ) : ℝ) - 1) / 2) =
      ((2 * j)! : ℝ) * Real.sqrt Real.pi / ((4 : ℝ) ^ j * (j ! : ℝ)) := by
    rw [show (j : ℝ) + (((2 : ℕ) : ℝ) - 1) / 2 = (j : ℝ) + 1 / 2 by norm_num]
    exact Real.Gamma_nat_add_half_eq_factorial j
  rw [hGhalf, hGj, Nat.cast_choose ℝ h2jl]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have h2jf : ((2 * j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * j).factorial_ne_zero
  have hljf : ((l - 2 * j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (l - 2 * j).factorial_ne_zero
  field_simp [hsq, h4j, hjf, h2jf, hljf]

private lemma sphericalGegenbauerPoly_ge_three_eq_sum_Icc {n : ℕ} (hn : 3 ≤ n) (l : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (sphericalGegenbauerPoly ℝ n l).eval t = sphericalGegenbauerSum n l t := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set α : ℝ := ((n : ℝ) - 2) / 2
  have hα : 0 < α := by dsimp only [α]; linarith
  have hlap := sphericalGegenbauerPoly_eq_laplaceIntegral hn l ht
  have harea : MvPolynomial.sphereSurfaceArea (n - 2) / MvPolynomial.sphereSurfaceArea (n - 1) =
      Real.Gamma (α + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma α) := by
    rw [MvPolynomial.sphereSurfaceArea_def, MvPolynomial.sphereSurfaceArea_def,
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    rw [show ((n : ℝ) - 2) / 2 = α by rfl,
      show ((n : ℝ) - 1) / 2 = α + 1 / 2 by dsimp only [α]; ring,
      show Real.pi ^ (α + 1 / 2) = Real.pi ^ α * Real.sqrt Real.pi by
        rw [Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]]
    have hG1 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hG2 : Real.Gamma (α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi : Real.pi ^ α ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hG1, hG2, hpi, hsq]
  rw [harea, show ((n : ℝ) - 4) / 2 = α - 1 by dsimp only [α]; ring] at hlap
  let r : ℝ := Real.sqrt (1 - t ^ 2)
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hr2 : r ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t
  have hexp : ∀ s : ℝ,
      (((t : ℂ) + Complex.I * (r : ℂ) * (s : ℂ)) ^ l * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) =
        ∑ k ∈ Finset.range (l + 1),
          ((l.choose k : ℂ) * (t : ℂ) ^ (l - k) * (Complex.I * (r : ℂ)) ^ k) *
            ((s : ℂ) ^ k * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) := fun s ↦ by
    rw [add_comm (t : ℂ), add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, mul_pow]
    ring
  have hint_k (k : ℕ) : IntervalIntegrable (fun s : ℝ ↦
      ((l.choose k : ℂ) * (t : ℂ) ^ (l - k) * (Complex.I * (r : ℂ)) ^ k) *
        ((s : ℂ) ^ k * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ))) volume (-1) 1 := by
    have hcont : ContinuousOn (fun s : ℝ ↦ (s : ℂ) ^ k) (Set.uIcc (-1 : ℝ) 1) :=
      (Complex.continuous_ofReal.pow k).continuousOn
    have hbase : IntervalIntegrable
        (fun s : ℝ ↦ (s : ℂ) ^ k * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) volume (-1) 1 := by
      simpa only [mul_comm] using
        (intervalIntegrable_ofReal_one_sub_sq_rpow hα).mul_continuousOn hcont
    exact hbase.const_mul _
  have hfun_exp : (fun s : ℝ ↦
      ((t : ℂ) + Complex.I * (r : ℂ) * (s : ℂ)) ^ l *
        (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) =
      fun s : ℝ ↦ ∑ k ∈ Finset.range (l + 1),
        ((l.choose k : ℂ) * (t : ℂ) ^ (l - k) * (Complex.I * (r : ℂ)) ^ k) *
          ((s : ℂ) ^ k * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) := by
    ext s
    exact hexp s
  rw [hfun_exp, intervalIntegral.integral_finsetSum (fun k _ ↦ hint_k k)] at hlap
  have hterm (k : ℕ) :
      ∫ s in (-1 : ℝ)..1,
        ((l.choose k : ℂ) * (t : ℂ) ^ (l - k) * (Complex.I * (r : ℂ)) ^ k) *
          ((s : ℂ) ^ k * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) =
      ((l.choose k : ℂ) * (t : ℂ) ^ (l - k) * (Complex.I * (r : ℂ)) ^ k) *
        ((∫ s in (-1 : ℝ)..1, s ^ k * (1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ) := by
    have hrew : (fun s : ℝ ↦ (s : ℂ) ^ k * (((1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) =
        fun s : ℝ ↦ ((s ^ k * (1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ) := by
      ext s; push_cast; rfl
    rw [intervalIntegral.integral_const_mul, hrew, intervalIntegral.integral_ofReal]
  simp_rw [hterm] at hlap
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (l + 1)) Even] at hlap
  have hodd : ∑ k ∈ (Finset.range (l + 1)).filter (fun k ↦ ¬Even k),
      ((l.choose k : ℂ) * (t : ℂ) ^ (l - k) * (Complex.I * (r : ℂ)) ^ k) *
        ((∫ s in (-1 : ℝ)..1, s ^ k * (1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rcases Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2 with ⟨m, rfl⟩
      rw [integral_pow_mul_one_sub_sq_rpow_odd α m, Complex.ofReal_zero, mul_zero]
  rw [hodd, add_zero, Finset.mul_sum] at hlap
  have hsum_eq :
      ∑ k ∈ (Finset.range (l + 1)).filter Even,
        ((Real.Gamma (α + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma α) : ℝ) : ℂ) *
          (((l.choose k : ℂ) * (t : ℂ) ^ (l - k) * (Complex.I * (r : ℂ)) ^ k) *
            ((∫ s in (-1 : ℝ)..1, s ^ k * (1 - s ^ 2) ^ (α - 1) : ℝ) : ℂ)) =
        ((sphericalGegenbauerSum n l t : ℝ) : ℂ) := by
    rw [sphericalGegenbauerSum_def, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_bij (fun k _ ↦ k / 2)
      (fun k hk ↦ Finset.mem_range.mpr
        (by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        rcases (Finset.mem_filter.mp hk₁).2 with ⟨m₁, rfl⟩
        rcases (Finset.mem_filter.mp hk₂).2 with ⟨m₂, rfl⟩
        omega)
      (fun j hj ↦ ⟨2 * j, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), ⟨j, by omega⟩⟩,
        by omega⟩)
      (fun k hk ↦ ?_)
    rcases (Finset.mem_filter.mp hk).2 with ⟨j, rfl⟩
    have h2j_le : 2 * j ≤ l := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega
    rw [show (j + j) / 2 = j by omega, show j + j = 2 * j by omega,
      integral_pow_mul_one_sub_sq_rpow_even hα j]
    have hr2c : (r : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by exact_mod_cast hr2
    have hI2j : (Complex.I * (r : ℂ)) ^ (2 * j) = (((-1 : ℝ) ^ j * (1 - t ^ 2) ^ j : ℝ) : ℂ) := by
      rw [mul_pow, pow_mul Complex.I 2, Complex.I_sq, pow_mul (r : ℂ) 2, hr2c]
      push_cast
      rfl
    have hch_cast : (l.choose (2 * j) : ℂ) = (((l.choose (2 * j) : ℝ)) : ℂ) := by push_cast; rfl
    have ht_cast : (t : ℂ) ^ (l - 2 * j) = (((t ^ (l - 2 * j) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hI2j, hch_cast, ht_cast]
    simp only [← Complex.ofReal_mul]
    congr 1
    rw [Nat.cast_choose ℝ h2j_le, Real.Gamma_nat_add_half_eq_factorial j,
      show α + 1 / 2 = ((n : ℝ) - 1) / 2 by dsimp only [α]; ring,
      show (j : ℝ) + α + 1 / 2 = (j : ℝ) + ((n : ℝ) - 1) / 2 by dsimp only [α]; ring]
    have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hGj : Real.Gamma ((j : ℝ) + ((n : ℝ) - 1) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
    have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have h2jf : ((2 * j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * j).factorial_ne_zero
    have hljf : ((l - 2 * j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (l - 2 * j).factorial_ne_zero
    field_simp [hGα, hGj, hsq, h4j, hjf, h2jf, hljf]
  exact Complex.ofReal_injective (hlap.trans hsum_eq)

/-- **Explicit hyperspherical Legendre sum formula**: for every `2 ≤ n`, `l : ℕ`, and `t : ℝ`,
`(sphericalGegenbauerPoly ℝ n l).eval t = sphericalGegenbauerSum n l t`. -/
theorem sphericalGegenbauerPoly_eq_sphericalGegenbauerSum {n : ℕ} (hn : 2 ≤ n) (l : ℕ) (t : ℝ) :
    (sphericalGegenbauerPoly ℝ n l).eval t = sphericalGegenbauerSum n l t := by
  have hagree : Set.Icc (-1 : ℝ) 1 ⊆
      {x : ℝ | (sphericalGegenbauerPoly ℝ n l).eval x =
        (sphericalGegenbauerSumPoly n l).eval x} := fun x hx ↦ by
    change (sphericalGegenbauerPoly ℝ n l).eval x = (sphericalGegenbauerSumPoly n l).eval x
    rw [eval_sphericalGegenbauerSumPoly]
    rcases eq_or_lt_of_le hn with rfl | hn3
    · exact sphericalGegenbauerPoly_two_eq_sum_Icc l hx
    · exact sphericalGegenbauerPoly_ge_three_eq_sum_Icc hn3 l hx
  have hpoly : sphericalGegenbauerPoly ℝ n l = sphericalGegenbauerSumPoly n l :=
    eq_of_infinite_eval_eq _ _
      ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono hagree)
  rw [hpoly, eval_sphericalGegenbauerSumPoly]

end ExplicitSumAndChebyshev

/-! ### Section 3: Rodrigues representation (`2 ≤ n`) -/

section Rodrigues

/-- Normalization constant in Rodrigues' differentiation formula for `P_l^{(n)}`:
`rodriguesConst n l = Γ((n - 1) / 2) / (2 ^ l * Γ(l + (n - 1) / 2))`. -/
def rodriguesConst (n l : ℕ) : ℝ :=
  Real.Gamma (((n : ℝ) - 1) / 2) / (2 ^ l * Real.Gamma ((l : ℝ) + ((n : ℝ) - 1) / 2))

/-- Definitional unfolding of `PaperLib.Polynomial.rodriguesConst`. -/
theorem rodriguesConst_def (n l : ℕ) :
    rodriguesConst n l =
      Real.Gamma (((n : ℝ) - 1) / 2) / (2 ^ l * Real.Gamma ((l : ℝ) + ((n : ℝ) - 1) / 2)) := by rfl

/-- Exact Rodrigues constant in dimension `n = 2`: `2^l * l! / (2l)!`. -/
@[simp]
theorem rodriguesConst_two (l : ℕ) :
    rodriguesConst 2 l = (2 : ℝ) ^ l * (Nat.factorial l : ℝ) / (Nat.factorial (2 * l) : ℝ) := by
  rw [rodriguesConst_def]
  have h1 : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  rw [h1, Real.Gamma_one_half_eq, Real.Gamma_nat_add_half_eq_factorial l]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
  have h4l : (4 : ℝ) ^ l = (2 : ℝ) ^ l * (2 : ℝ) ^ l := by rw [← mul_pow]; norm_num
  have hlf : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
  have h2lf : ((2 * l)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * l).factorial_ne_zero
  rw [h4l]
  field_simp [hsq, h2l, hlf, h2lf]

/-- Exact Rodrigues constant in dimension `n = 3`: `(2^l * l!)⁻¹`. -/
@[simp]
theorem rodriguesConst_three (l : ℕ) :
    rodriguesConst 3 l = ((2 : ℝ) ^ l * (Nat.factorial l : ℝ))⁻¹ := by
  rw [rodriguesConst_def]
  have h1 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [h1, Real.Gamma_one, Real.Gamma_nat_eq_factorial, one_div]

/-- **Rodrigues differentiation formula** on `(-1, 1)` for normalized hyperspherical Legendre
polynomials in every dimension `2 ≤ n`. -/
theorem sphericalGegenbauerPoly_eq_rodrigues {n : ℕ} (hn : 2 ≤ n) (l : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (sphericalGegenbauerPoly ℝ n l).eval t =
      (-1 : ℝ) ^ l * rodriguesConst n l * (1 - t ^ 2) ^ ((3 - (n : ℝ)) / 2) *
        iteratedDeriv l (fun u : ℝ ↦ (1 - u ^ 2) ^ ((l : ℝ) + ((n : ℝ) - 3) / 2)) t := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hrod := Chebyshev.chebyshev_T_rodrigues l ht
    rw [← sphericalGegenbauerPoly_two_dim_eq_chebyshevT ℝ l] at hrod
    have hsqrt : Real.sqrt (1 - t ^ 2) = (1 - t ^ 2) ^ ((3 - (2 : ℝ)) / 2) := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      norm_num
    have hexp : (fun u : ℝ ↦ (1 - u ^ 2) ^ ((l : ℝ) - 1 / 2)) =
        fun u : ℝ ↦ (1 - u ^ 2) ^ ((l : ℝ) + ((2 : ℝ) - 3) / 2) := by
      ext u; congr 1; ring
    have hne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
    have hmul := congrArg (· * Real.sqrt (1 - t ^ 2)) hrod
    rw [div_mul_cancel₀ _ hne, hsqrt, hexp] at hmul
    rw [hmul, rodriguesConst_two]
    push_cast
    ring
  · have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    set lam : ℝ := ((n : ℝ) - 2) / 2
    have hlam : 0 < lam := by dsimp only [lam]; linarith
    have hrod := gegenbauerPoly_eq_rodrigues hlam l ht
    have hval1 := eval_one_gegenbauerPoly_eq_gamma hlam l
    rw [sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hn3 l, eval_mul, eval_C, hval1, hrod]
    have hG2lam : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGlam_half : Real.Gamma (lam + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGln2lam : Real.Gamma ((l : ℝ) + 2 * lam) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l])).ne'
    have hGlnhalf : Real.Gamma (lam + (l : ℝ) + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l])).ne'
    have hlf : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
    rw [rodriguesConst_def,
      show ((n : ℝ) - 1) / 2 = lam + 1 / 2 by dsimp only [lam]; ring,
      show (l : ℝ) + (lam + 1 / 2) = lam + (l : ℝ) + 1 / 2 by ring,
      show (3 - (n : ℝ)) / 2 = -(lam - 1 / 2) by dsimp only [lam]; ring,
      show (l : ℝ) + ((n : ℝ) - 3) / 2 = (l : ℝ) + lam - 1 / 2 by dsimp only [lam]; ring]
    field_simp [hG2lam, hGlam_half, hGln2lam, hGlnhalf, hlf, h2l]

private lemma iteratedDeriv_polynomial_eval (k : ℕ) (p : ℝ[X]) :
    ∀ t : ℝ, iteratedDeriv k (fun u : ℝ ↦ p.eval u) t = (derivative^[k] p).eval t := by
  induction k with
  | zero => intro t; simp
  | succ k ih =>
    intro t
    rw [iteratedDeriv_succ,
      show iteratedDeriv k (fun u : ℝ ↦ p.eval u) =
        fun u ↦ (derivative^[k] p).eval u by ext u; exact ih u,
      _root_.Polynomial.deriv, Function.iterate_succ_apply']

/-- **Classical three-dimensional Legendre Rodrigues formula** on all of `ℝ`:
`P_l^{(3)}(t) = (2^l * l!)⁻¹ * d^l/dt^l [(t^2 - 1)^l]`. -/
theorem sphericalGegenbauerPoly_three_eq_rodrigues (l : ℕ) (t : ℝ) :
    (sphericalGegenbauerPoly ℝ 3 l).eval t =
      (2 ^ l * (Nat.factorial l : ℝ))⁻¹ * iteratedDeriv l (fun u : ℝ ↦ (u ^ 2 - 1) ^ l) t := by
  let Q : ℝ[X] := C ((2 ^ l * (Nat.factorial l : ℝ))⁻¹) *
    (derivative^[l] ((X ^ 2 - 1 : ℝ[X]) ^ l))
  have hQ_eval (x : ℝ) : Q.eval x =
      (2 ^ l * (Nat.factorial l : ℝ))⁻¹ * iteratedDeriv l (fun u : ℝ ↦ (u ^ 2 - 1) ^ l) x := by
    dsimp only [Q]
    rw [eval_mul, eval_C, ← iteratedDeriv_polynomial_eval l ((X ^ 2 - 1 : ℝ[X]) ^ l) x]
    congr 2
    ext u
    simp
  have hagree : Set.Ioo (-1 : ℝ) 1 ⊆
      {x : ℝ | (sphericalGegenbauerPoly ℝ 3 l).eval x = Q.eval x} := fun x hx ↦ by
    change (sphericalGegenbauerPoly ℝ 3 l).eval x = Q.eval x
    rw [sphericalGegenbauerPoly_eq_rodrigues (by omega) l hx, rodriguesConst_three, hQ_eval]
    have hpow0 : (1 - x ^ 2) ^ ((3 - ((3 : ℕ) : ℝ)) / 2) = 1 := by
      rw [show (3 - ((3 : ℕ) : ℝ)) / 2 = 0 by norm_num, Real.rpow_zero]
    have hfun : (fun u : ℝ ↦ (1 - u ^ 2) ^ ((l : ℝ) + (((3 : ℕ) : ℝ) - 3) / 2)) =
        fun u : ℝ ↦ (-1 : ℝ) ^ l * (u ^ 2 - 1) ^ l := by
      ext u
      rw [show (l : ℝ) + (((3 : ℕ) : ℝ) - 3) / 2 = (l : ℝ) by norm_num, Real.rpow_natCast,
        show 1 - u ^ 2 = (-1 : ℝ) * (u ^ 2 - 1) by ring, mul_pow]
    rw [hpow0, mul_one, hfun, iteratedDeriv_const_mul_field]
    have hneg : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination ((2 ^ l * (Nat.factorial l : ℝ))⁻¹ *
      iteratedDeriv l (fun u : ℝ ↦ (u ^ 2 - 1) ^ l) x) * hneg
  have hpoly : sphericalGegenbauerPoly ℝ 3 l = Q :=
    eq_of_infinite_eval_eq _ _
      ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono hagree)
  rw [hpoly, hQ_eval]

end Rodrigues

/-! ### Section 4: Poisson / Gegenbauer filtration kernel (`3 ≤ n`) -/

section PoissonKernel

private lemma ascPochhammer_succ_mul_add {K : Type*} [Field K]
    (α : K) (m : ℕ) :
    α * (ascPochhammer K m).eval (α + 1) = (ascPochhammer K (m + 1)).eval α := by
  have hmul := ascPochhammer_mul K 1 m
  rw [ascPochhammer_one] at hmul
  have hev := congrArg (eval α) hmul
  simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one, Nat.cast_one,
    Nat.add_comm 1 m] at hev
  exact hev

private lemma gegenbauerPoly_add_param_eq_diff {K : Type*} [Field K] [CharZero K]
    (α : K) (l : ℕ) :
    C ((l : K) + α) * gegenbauerPoly K α l =
      C α * (gegenbauerPoly K (α + 1) l -
        if l < 2 then 0 else gegenbauerPoly K (α + 1) (l - 2)) := by
  rcases l with _ | _ | m
  · simp
  · simp; ring
  · simp only [show ¬(m + 2 < 2) by omega, ↓reduceIte,
      show m + 1 + 1 - 2 = m by omega, show m + 1 + 1 = m + 2 by omega]
    rw [gegenbauerPoly_eq_sum_monomial α (m + 2),
      gegenbauerPoly_eq_sum_monomial (α + 1) (m + 2),
      gegenbauerPoly_eq_sum_monomial (α + 1) m,
      show (m + 2) / 2 + 1 = (m / 2 + 1) + 1 by omega,
      Finset.sum_range_succ' (fun j ↦ C ((-1 : K) ^ j *
        (ascPochhammer K (m + 2 - j)).eval α /
        ((j ! : K) * ((m + 2 - 2 * j)! : K))) * (C 2 * X) ^ (m + 2 - 2 * j)),
      Finset.sum_range_succ' (fun j ↦ C ((-1 : K) ^ j *
        (ascPochhammer K (m + 2 - j)).eval (α + 1) /
        ((j ! : K) * ((m + 2 - 2 * j)! : K))) * (C 2 * X) ^ (m + 2 - 2 * j))]
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.mul_zero]
    rw [mul_add, mul_sub, mul_add, mul_sum, mul_sum, mul_sum]
    have hlead :
        C (((m + 2 : ℕ) : K) + α) *
          (C ((ascPochhammer K (m + 2)).eval α / ((m + 2)! : K)) *
            (C 2 * X) ^ (m + 2)) =
        C α *
          (C ((ascPochhammer K (m + 2)).eval (α + 1) / ((m + 2)! : K)) *
            (C 2 * X) ^ (m + 2)) := by
      have hpoch := ascPochhammer_succ_mul_add α (m + 1)
      have hsuc := ascPochhammer_succ_eval (m + 1) α
      rw [show m + 1 + 1 = m + 2 by omega] at hpoch hsuc
      rw [← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
      congr 2
      have hfac : (((m + 2)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp [hfac]
      have h2 : α * (ascPochhammer K (m + 2)).eval (α + 1) =
          (ascPochhammer K (m + 2)).eval α * (α + ((m + 2 : ℕ) : K)) := by
        have hstep := ascPochhammer_succ_eval (m + 1) (α + 1)
        rw [show m + 1 + 1 = m + 2 by omega] at hstep
        rw [hstep, show α + 1 + ((m + 1 : ℕ) : K) = α + ((m + 2 : ℕ) : K) by push_cast; ring,
          ← mul_assoc, hpoch]
      push_cast at h2
      linear_combination -h2
    rw [show ∀ a b c : K[X], (a + b) - c = a - c + b from fun _ _ _ ↦ by ring,
      hlead]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : 2 * j ≤ m := by have := Finset.mem_range.mp hj; omega
    rw [show m + 2 - 2 * (j + 1) = m - 2 * j by omega,
      show m + 2 - (j + 1) = m - j + 1 by omega,
      ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
    congr 2
    have hpoch := ascPochhammer_succ_mul_add α (m - j)
    have hsuc := ascPochhammer_succ_eval (m - j) (α + 1)
    have hfacj : ((j ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hfacj1 : (((j + 1)! : ℕ) : K) = ((j : K) + 1) * (j ! : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hfacm : (((m - 2 * j)! : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj1ne : ((j : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [hfacj1, pow_succ]
    field_simp [hfacj, hfacm, hj1ne]
    rw [hsuc, ← hpoch, Nat.cast_sub (by omega : j ≤ m)]
    push_cast
    ring

/-- **Poisson / Gegenbauer filtration generating series**: for `3 ≤ n`, `|r| < 1`, and
`t ∈ [-1, 1]`,
`∑' l, dim H_l(ℝ^n) * r^l * P_l^{(n)}(t) = (1 - r^2) / (1 + r^2 - 2 r t)^(n / 2)`. -/
theorem hasSum_sphericalGegenbauerPoly_poisson {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : |r| < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum
      (fun l : ℕ ↦
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ l) : ℝ) * r ^ l *
          (sphericalGegenbauerPoly ℝ n l).eval t)
      ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * t) ^ ((n : ℝ) / 2)) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have hlam1 : 0 < lam + 1 := by linarith
  have hS1 := hasSum_gegenbauerPoly_mul_pow hlam1 ht hr
  have hS2 : HasSum
      (fun l : ℕ ↦ if l < 2 then 0 else (gegenbauerPoly ℝ (lam + 1) (l - 2)).eval t * r ^ l)
      (r ^ 2 * (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1))) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.zero_lt_succ,
      ↓reduceIte, Nat.one_lt_ofNat, add_zero, sub_zero, show ∀ m : ℕ, ¬(m + 2 < 2) from
        fun m ↦ by omega, Nat.add_sub_cancel]
    exact (hS1.mul_left (r ^ 2)).congr_fun fun m ↦ by rw [pow_add]; ring
  have hsub := hS1.sub hS2
  have hterm : ∀ l : ℕ,
      (gegenbauerPoly ℝ (lam + 1) l).eval t * r ^ l -
        (if l < 2 then 0 else (gegenbauerPoly ℝ (lam + 1) (l - 2)).eval t * r ^ l) =
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ l) : ℝ) * r ^ l *
        (sphericalGegenbauerPoly ℝ n l).eval t := fun l ↦ by
    rw [MvPolynomial.finrank_harmonicSubmodule_fin hn l,
      sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hn l, eval_mul, eval_C]
    have hpos1 := (eval_one_gegenbauerPoly_pos hlam l).ne'
    have hsh := congrArg (eval t) (gegenbauerPoly_add_param_eq_diff lam l)
    simp only [eval_mul, eval_C, eval_sub] at hsh
    have hl2 : (2 * (l : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2) = ((l : ℝ) + lam) / lam := by
      dsimp only [lam]; field_simp [hlam.ne']; ring
    rw [show ((n : ℝ) - 2) / 2 = lam by rfl, hl2]
    have hmain : ((l : ℝ) + lam) / lam * (gegenbauerPoly ℝ lam l).eval t =
        (gegenbauerPoly ℝ (lam + 1) l).eval t -
          if l < 2 then 0 else (gegenbauerPoly ℝ (lam + 1) (l - 2)).eval t := by
      by_cases hl : l < 2
      · simp only [hl, ↓reduceIte, eval_zero, sub_zero] at hsh ⊢
        field_simp [hlam.ne']; linear_combination hsh
      · simp only [hl, ↓reduceIte] at hsh ⊢
        field_simp [hlam.ne']; linear_combination hsh
    by_cases hl : l < 2
    · simp only [hl, ↓reduceIte, sub_zero] at hmain ⊢
      calc (gegenbauerPoly ℝ (lam + 1) l).eval t * r ^ l
          = ((l : ℝ) + lam) / lam * (gegenbauerPoly ℝ lam l).eval t * r ^ l := by rw [hmain]
        _ = _ := by field_simp [hpos1]
    · simp only [hl, ↓reduceIte] at hmain ⊢
      calc (gegenbauerPoly ℝ (lam + 1) l).eval t * r ^ l -
            (gegenbauerPoly ℝ (lam + 1) (l - 2)).eval t * r ^ l
          = ((gegenbauerPoly ℝ (lam + 1) l).eval t -
              (gegenbauerPoly ℝ (lam + 1) (l - 2)).eval t) * r ^ l := by ring
        _ = ((l : ℝ) + lam) / lam * (gegenbauerPoly ℝ lam l).eval t * r ^ l := by rw [hmain]
        _ = _ := by field_simp [hpos1]
  have hQ_pos : 0 < 1 + r ^ 2 - 2 * r * t := by
    have hrt : r * t ≤ |r| := (le_abs_self _).trans <| by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg r)).trans_eq (mul_one _)
    have hsq : (1 - |r|) ^ 2 = 1 - 2 * |r| + r ^ 2 := by rw [sub_sq, sq_abs]; ring
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]
  have hrhs : (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1)) -
      r ^ 2 * (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1)) =
      (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * t) ^ ((n : ℝ) / 2) := by
    rw [show 1 - 2 * t * r + r ^ 2 = 1 + r ^ 2 - 2 * r * t by ring,
      show lam + 1 = (n : ℝ) / 2 by dsimp only [lam]; ring,
      Real.rpow_neg hQ_pos.le, div_eq_mul_inv]
    ring
  exact hrhs ▸ hsub.congr_fun fun l ↦ (hterm l).symm

end PoissonKernel

end PaperLib.Polynomial

namespace PaperLib.MvPolynomial

open _root_.Polynomial
open _root_.MvPolynomial (sphereSurfaceArea sphereSurfaceArea_def sphereSurfaceArea_pos
  sphereSurfaceArea_two harmonicSubmodule finrank_harmonicSubmodule_fin)
open PaperLib.Polynomial

section PoissonKernel

/-- Normalized spherical Poisson kernel on `[-1, 1]` in dimension `n`:
`sphericalPoissonKernel n r t = (ω_{n-2} / ω_{n-1}) * (1 - r^2) / (1 + r^2 - 2 r t)^(n / 2)`. -/
def sphericalPoissonKernel (n : ℕ) (r t : ℝ) : ℝ :=
  (sphereSurfaceArea (n - 1) / sphereSurfaceArea n) *
    ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * t) ^ ((n : ℝ) / 2))

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphericalPoissonKernel`. -/
theorem sphericalPoissonKernel_def (n : ℕ) (r t : ℝ) :
    sphericalPoissonKernel n r t =
      (sphereSurfaceArea (n - 1) / sphereSurfaceArea n) *
        ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * t) ^ ((n : ℝ) / 2)) := by rfl

/-- Evaluation of `sphericalPoissonKernel` at radius `r = 0`. -/
@[simp]
theorem sphericalPoissonKernel_zero_left (n : ℕ) (t : ℝ) :
    sphericalPoissonKernel n 0 t = sphereSurfaceArea (n - 1) / sphereSurfaceArea n := by
  simp [sphericalPoissonKernel_def]

/-- Series expansion of `sphericalPoissonKernel n r t` in normalized spherical Gegenbauer
polynomials for `3 ≤ n`, `|r| < 1`, and `t ∈ [-1, 1]`. -/
theorem hasSum_sphericalPoissonKernel {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : |r| < 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum
      (fun l : ℕ ↦
        (sphereSurfaceArea (n - 1) / sphereSurfaceArea n) *
          ((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) : ℝ) * r ^ l *
            (sphericalGegenbauerPoly ℝ n l).eval t))
      (sphericalPoissonKernel n r t) := by
  rw [sphericalPoissonKernel_def]
  exact (hasSum_sphericalGegenbauerPoly_poisson hn hr ht).mul_left _

/-- Total weighted mass of the spherical Poisson kernel on `[-1, 1]` equals `1` for every
`3 ≤ n` and `|r| < 1`. -/
theorem integral_sphericalPoissonKernel_weight {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : |r| < 1) :
    ∫ t in (-1 : ℝ)..1, sphericalPoissonKernel n r t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) = 1 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  set μ : ℝ := ((n : ℝ) - 1) / 2
  have hμ : 0 < μ := by dsimp only [μ]; linarith
  have hw_exp : (((n : ℝ) - 3) / 2) = μ - 1 := by dsimp only [μ]; ring
  have hw_exp2 : (((n : ℝ) - 3) / 2) = lam - 1 / 2 := by dsimp only [lam]; ring
  let w : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)
  let F : ℕ → ℝ → ℝ := fun l t ↦
    ((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) : ℝ) * r ^ l *
      (sphericalGegenbauerPoly ℝ n l).eval t) * w t
  have hc_sum : Summable fun l : ℕ ↦
      (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) : ℝ) * |r| ^ l := by
    have hrabs : |(|r|)| < 1 := by simpa [abs_abs] using hr
    have hs := (hasSum_sphericalGegenbauerPoly_poisson hn hrabs
      (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)).summable
    simpa only [eval_one_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ n), mul_one] using hs
  have hw_int : IntegrableOn w (Set.Ioc (-1 : ℝ) 1) volume := by
    have hioo : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume := by
      simpa only [w, hw_exp] using TauCeti.integrableOn_Ioo_one_sub_sq_rpow hμ
    exact hioo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hw_norm : IntegrableOn (fun t ↦ ‖w t‖) (Set.Ioc (-1 : ℝ) 1) volume := hw_int.norm
  have hF_int : ∀ l : ℕ, IntervalIntegrable (F l) volume (-1) 1 := fun l ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦
        (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) : ℝ) * r ^ l *
          (sphericalGegenbauerPoly ℝ n l).eval t) (Set.uIcc (-1 : ℝ) 1) :=
      (continuous_const.mul (sphericalGegenbauerPoly ℝ n l).continuous).continuousOn
    have hw_ii : IntervalIntegrable w volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).2 hw_int
    simpa only [F, mul_comm] using hw_ii.mul_continuousOn hcont
  have hpoint : ∫ t in (-1 : ℝ)..1,
        sphericalPoissonKernel n r t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) =
      (sphereSurfaceArea (n - 1) / sphereSurfaceArea n) *
        ∫ t in (-1 : ℝ)..1, ∑' l : ℕ, F l t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hgen := ((hasSum_sphericalGegenbauerPoly_poisson hn hr ht).mul_right
      (w t)).tsum_eq
    rw [sphericalPoissonKernel_def, hgen]
    dsimp only [F, w]
    ring
  have hIoc : ∀ l : ℕ, IntegrableOn (F l) (Set.Ioc (-1 : ℝ) 1) volume := fun l ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp (hF_int l)
  have hF_norm_sum : Summable fun l : ℕ ↦ ∫ t in Set.Ioc (-1 : ℝ) 1, ‖F l t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun l ↦ ?_) (hc_sum.mul_right (∫ t in Set.Ioc (-1 : ℝ) 1, ‖w t‖))
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hIoc l).norm (hw_norm.const_mul _) measurableSet_Ioc
      fun t ht ↦ ?_
    have h1 : |(sphericalGegenbauerPoly ℝ n l).eval t| ≤ 1 := by
      rw [sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hn l, eval_mul,
        eval_C, abs_mul, abs_inv,
        abs_of_pos (eval_one_gegenbauerPoly_pos hlam l)]
      have hb := abs_gegenbauerPoly_eval_le_eval_one hlam l (Set.Ioc_subset_Icc_self ht)
      rw [← div_eq_inv_mul, div_le_one (eval_one_gegenbauerPoly_pos hlam l)]
      exact hb
    simp only [F, norm_mul, norm_pow, Real.norm_eq_abs, Nat.abs_cast]
    have hmul : (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) : ℝ) * |r| ^ l *
        |(sphericalGegenbauerPoly ℝ n l).eval t| ≤
        (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) : ℝ) * |r| ^ l * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [mul_one] at hmul
    exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
  have hswap : ∫ t in (-1 : ℝ)..1, ∑' l : ℕ, F l t = ∑' l : ℕ, ∫ t in (-1 : ℝ)..1, F l t := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hIoc hF_norm_sum).symm
  have hterm (l : ℕ) : ∫ t in (-1 : ℝ)..1, F l t =
      if l = 0 then Real.sqrt Real.pi * Real.Gamma μ / Real.Gamma (μ + 1 / 2) else 0 := by
    rw [show (fun t : ℝ ↦ F l t) = fun t : ℝ ↦
        ((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) : ℝ) * r ^ l) *
          ((sphericalGegenbauerPoly ℝ n l).eval t * w t) by
        ext t; dsimp only [F]; ring,
      intervalIntegral.integral_const_mul]
    dsimp only [w]
    rcases l with _ | m
    · have hdim0 : (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ 0) : ℝ) = 1 := by
        rw [finrank_harmonicSubmodule_fin hn 0]
        have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
        simp [div_self hn2]
      simp only [↓reduceIte, pow_zero, sphericalGegenbauerPoly_zero,
        eval_one, mul_one, hdim0, one_mul]
      rw [hw_exp]
      have h := TauCeti.integral_Ioo_one_sub_sq_rpow hμ
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ProbabilityTheory.beta, Real.Gamma_one_half_eq, add_comm (1 / 2 : ℝ) μ] at h
      exact h
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      have horth : ∫ t in (-1 : ℝ)..1,
          (sphericalGegenbauerPoly ℝ n (m + 1)).eval t *
            (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) = 0 := by
        rw [sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hn (m + 1),
          show (fun t : ℝ ↦
              (C ((gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) (m + 1)).eval 1)⁻¹ *
                gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) (m + 1)).eval t *
                (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) =
            fun t : ℝ ↦ ((gegenbauerPoly ℝ lam (m + 1)).eval 1)⁻¹ *
              ((1 - t ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam 0).eval t *
                (gegenbauerPoly ℝ lam (m + 1)).eval t) from funext fun t ↦ by
            simp only [eval_mul, eval_C, gegenbauerPoly_zero,
              eval_one, mul_one]
            rw [hw_exp2]
            ring,
          intervalIntegral.integral_const_mul,
          integral_gegenbauerPoly_mul_eq_zero hlam (by omega : 0 ≠ m + 1), mul_zero]
      rw [horth, mul_zero]
  rw [hpoint, hswap]
  simp_rw [hterm]
  rw [tsum_ite_eq, sphereSurfaceArea_def, sphereSurfaceArea_def,
    Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  rw [show ((n : ℝ) - 1) / 2 = μ by rfl, show (n : ℝ) / 2 = μ + 1 / 2 by dsimp only [μ]; ring,
    show Real.pi ^ (μ + 1 / 2) = Real.pi ^ μ * Real.sqrt Real.pi by
      rw [Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]]
  have hG1 : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hG2 : Real.Gamma (μ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi : Real.pi ^ μ ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hG1, hG2, hpi, hsq]

/-- **Approximate-identity off-diagonal vanishing**: for `3 ≤ n` and `t ∈ [-1, 1)`,
`sphericalPoissonKernel n r t → 0` as `r → 1⁻`. -/
theorem tendsto_sphericalPoissonKernel_zero {n : ℕ} (hn : 3 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ico (-1 : ℝ) 1) :
    Filter.Tendsto (fun r : ℝ ↦ sphericalPoissonKernel n r t) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  set c : ℝ := sphereSurfaceArea (n - 1) / sphereSurfaceArea n
  have hc_nn : 0 ≤ c :=
    div_nonneg (sphereSurfaceArea_pos (by omega)).le (sphereSurfaceArea_pos (by omega)).le
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  set d : ℝ := (1 - t) ^ ((n : ℝ) / 2)
  have hd_pos : 0 < d := Real.rpow_pos_of_pos h1t _
  have hupper : Filter.Tendsto (fun r : ℝ ↦ c * ((1 - r ^ 2) / d)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcont : Continuous fun r : ℝ ↦ c * ((1 - r ^ 2) / d) := by fun_prop
    have h1 : c * ((1 - (1 : ℝ) ^ 2) / d) = 0 := by norm_num
    exact (h1 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine hmem.mono fun r hr ↦ ?_
    have hden_pos : 0 < 1 + r ^ 2 - 2 * r * t := by
      have hid : 1 + r ^ 2 - 2 * r * t = (1 - r) ^ 2 + 2 * r * (1 - t) := by ring
      nlinarith [sq_nonneg (1 - r), hr.1, h1t, hid]
    rw [sphericalPoissonKernel_def]
    exact mul_nonneg hc_nn (div_nonneg (by nlinarith [hr.1, hr.2])
      (Real.rpow_nonneg hden_pos.le _))
  · refine hmem.mono fun r hr ↦ ?_
    have hden_ge : 1 - t ≤ 1 + r ^ 2 - 2 * r * t := by
      have hid : 1 + r ^ 2 - 2 * r * t - (1 - t) = (1 - r) ^ 2 + (2 * r - 1) * (1 - t) := by ring
      nlinarith [sq_nonneg (1 - r), hr.1, h1t, hid]
    have hrpow_le : d ≤ (1 + r ^ 2 - 2 * r * t) ^ ((n : ℝ) / 2) :=
      Real.rpow_le_rpow h1t.le hden_ge (by positivity)
    rw [sphericalPoissonKernel_def]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by nlinarith [hr.1, hr.2]) hd_pos hrpow_le) hc_nn

/-- **Sharpness at the pole `t = 1`**: for `3 ≤ n`, `sphericalPoissonKernel n r 1` does not tend
to `0` as `r → 1⁻`. -/
theorem not_tendsto_sphericalPoissonKernel_at_one {n : ℕ} (hn : 3 ≤ n) :
    ¬ Filter.Tendsto (fun r : ℝ ↦ sphericalPoissonKernel n r 1) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  intro hlim
  set c : ℝ := sphereSurfaceArea (n - 1) / sphereSurfaceArea n
  have hc_pos : 0 < c :=
    div_pos (sphereSurfaceArea_pos (by omega)) (sphereSurfaceArea_pos (by omega))
  have hev1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), sphericalPoissonKernel n r 1 < c :=
    hlim (Iio_mem_nhds hc_pos)
  have hev2 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  obtain ⟨r, hlt, hr0, hr1⟩ := (hev1.and hev2).exists
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hden_eq : (1 + r ^ 2 - 2 * r * 1) ^ ((n : ℝ) / 2) = (1 - r) ^ n := by
    rw [show 1 + r ^ 2 - 2 * r * 1 = (1 - r) ^ 2 by ring, ← Real.rpow_natCast (1 - r) 2,
      ← Real.rpow_mul h1r.le, show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hker : c < sphericalPoissonKernel n r 1 := by
    rw [sphericalPoissonKernel_def, hden_eq, show 1 - r ^ 2 = (1 - r) * (1 + r) by ring,
      show (1 - r) ^ n = (1 - r) * (1 - r) ^ (n - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ'] ]
    rw [mul_div_mul_left _ _ h1r.ne']
    have hpow_le : (1 - r) ^ (n - 1) ≤ 1 := pow_le_one₀ h1r.le (by linarith)
    have hpow_pos : 0 < (1 - r) ^ (n - 1) := pow_pos h1r _
    have hfrac : 1 < (1 + r) / (1 - r) ^ (n - 1) :=
      (one_lt_div hpow_pos).mpr (by linarith)
    exact lt_mul_of_one_lt_right hc_pos hfrac
  linarith

end PoissonKernel

end PaperLib.MvPolynomial

/-! ### Section 5: Concrete base-case witnesses (`n = 2`, `n = 3`, `l = 2`) -/

section ConcreteWitnesses

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Concrete `n = 2, l = 2` witness for `sphericalGegenbauerSum`:
`sphericalGegenbauerSum 2 2 t = 2 t^2 - 1`. -/
theorem sphericalGegenbauerSum_two_two (t : ℝ) :
    sphericalGegenbauerSum 2 2 t = 2 * t ^ 2 - 1 := by
  rw [← sphericalGegenbauerPoly_eq_sphericalGegenbauerSum (by omega) 2 t,
    sphericalGegenbauerPoly_two_two]
  simp

/-- Concrete `n = 3, l = 2` witness for `sphericalGegenbauerSum`:
`sphericalGegenbauerSum 3 2 t = (3/2) t^2 - 1/2`. -/
theorem sphericalGegenbauerSum_three_two (t : ℝ) :
    sphericalGegenbauerSum 3 2 t = (3 / 2 : ℝ) * t ^ 2 - 1 / 2 := by
  rw [← sphericalGegenbauerPoly_eq_sphericalGegenbauerSum (by omega) 2 t,
    sphericalGegenbauerPoly_three_two]
  simp

/-- Concrete `n = 2, l = 2, θ = π / 4` witness for `sphericalGegenbauerPoly_two_eval_cos`:
`(sphericalGegenbauerPoly ℝ 2 2).eval (Real.cos (π / 4)) = 0`. -/
theorem sphericalGegenbauerPoly_two_eval_cos_pi_div_four :
    (sphericalGegenbauerPoly ℝ 2 2).eval (Real.cos (Real.pi / 4)) = 0 := by
  rw [sphericalGegenbauerPoly_two_eval_cos]
  norm_num [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]

/-- Concrete `α = 1/2, l = 2, t = 0` witness for `gegenbauerLaplaceIntegral`:
`gegenbauerLaplaceIntegral (1/2) 2 0 = -1/2`. -/
theorem gegenbauerLaplaceIntegral_half_two_zero :
    gegenbauerLaplaceIntegral (1 / 2) 2 0 = (-1 / 2 : ℂ) := by
  rw [gegenbauerLaplaceIntegral_eq_gegenbauerPoly (by norm_num) 2
    (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1), gegenbauerPoly_half_two,
    show ((2 : ℕ) : ℝ) + 2 * (1 / 2 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num,
    Ring.choose_natCast, Nat.choose_self]
  norm_num

/-- Concrete `n = 3, l = 2, t = 0` witness for `sphericalGegenbauerPoly_three_eq_rodrigues`,
evaluating both sides to `-1/2`. -/
theorem sphericalGegenbauerPoly_three_two_eq_rodrigues_zero :
    (sphericalGegenbauerPoly ℝ 3 2).eval 0 = -(1 / 2 : ℝ) ∧
      (2 ^ 2 * (Nat.factorial 2 : ℝ))⁻¹ * iteratedDeriv 2 (fun u : ℝ ↦ (u ^ 2 - 1) ^ 2) 0 =
        -(1 / 2 : ℝ) := by
  have hrod := sphericalGegenbauerPoly_three_eq_rodrigues 2 0
  have hlhs : (sphericalGegenbauerPoly ℝ 3 2).eval 0 = -(1 / 2 : ℝ) := by
    rw [sphericalGegenbauerPoly_three_two]; norm_num
  exact ⟨hlhs, hrod.symm.trans hlhs⟩

end PaperLib.Polynomial

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial (sphereSurfaceArea sphereSurfaceArea_def sphereSurfaceArea_two)

/-- Concrete `n = 3, r = 1/2, t = 1` witness for `sphericalPoissonKernel`:
`sphericalPoissonKernel 3 (1/2) 1 = 3`. -/
theorem sphericalPoissonKernel_three_half_one :
    sphericalPoissonKernel 3 (1 / 2) 1 = 3 := by
  have h3 : sphereSurfaceArea 3 = 4 * Real.pi := by
    rw [sphereSurfaceArea_def, show ((3 : ℕ) : ℝ) / 2 = (1 : ℕ) + 1 / 2 by norm_num,
      Real.Gamma_nat_add_half_eq_factorial 1]
    simp only [Nat.cast_one, Nat.mul_one, Nat.factorial_two, Nat.cast_ofNat, pow_one,
      Nat.factorial_one]
    rw [show (1 : ℝ) + 1 / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [sphericalPoissonKernel_def, show (3 - 1 : ℕ) = 2 by rfl, sphereSurfaceArea_two, h3]
  have hpow : (1 + (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2) * 1) ^ (((3 : ℕ) : ℝ) / 2) = 1 / 8 := by
    rw [show 1 + (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2) * 1 = (1 / 2 : ℝ) ^ 2 by norm_num,
      ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hpow]
  field_simp [Real.pi_pos.ne']
  norm_num

end PaperLib.MvPolynomial

end ConcreteWitnesses

end
