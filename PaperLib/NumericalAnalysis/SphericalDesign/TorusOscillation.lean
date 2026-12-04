module

public import PaperLib.NumericalAnalysis.SphericalDesign.AreaRegularPartition
public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import PaperLib.NumericalAnalysis.SphericalDesign.ValleePoussin

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shifted de la Vallée Poussin Oscillation and Iterated Torus Product Kernels

Univariate and multi-angle shifted local oscillation estimates for the delayed de la Vallée Poussin
kernel $V_m = 2 K_{2m} - K_m$ and iterated torus averages under standard Lean axioms, following
Ch. de la Vallée Poussin (1919) and F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis
on Spheres and Balls*, Springer (2013).

## Main definitions

* `PaperLib.Quadrature.deLaValleePoussinOsc`: shifted local oscillation functional
  $\Phi_{m,\eta}(\varphi) = \sup_{\theta \in [-\eta, \eta]} |V_m(\theta - \varphi) -
  V_m(-\varphi)|$.
* `PaperLib.Quadrature.torusAvg`: iterated normalized torus average over `[0, 2π]^s`.
* `PaperLib.Quadrature.prodDvpOsc`: majorant for the `s`-fold product de la Vallée Poussin
  shifted oscillation.

## Main results

* `PaperLib.Quadrature.deLaValleePoussinOsc_nonneg`,
  `PaperLib.Quadrature.le_deLaValleePoussinOsc`,
  `PaperLib.Quadrature.continuous_deLaValleePoussinOsc`,
  `PaperLib.Quadrature.integral_deLaValleePoussinOsc_le`: regularity and $L^1$ bound
  $\frac{1}{2\pi} \int_0^{2\pi} \Phi_{m,\eta}(\varphi)\,d\varphi \le 220 m \eta$.
* `PaperLib.Quadrature.continuous_torusAvg_uncurry`,
  `PaperLib.Quadrature.torusAvg_sub`, `PaperLib.Quadrature.torusAvg_const_mul`,
  `PaperLib.Quadrature.torusAvg_mono`, `PaperLib.Quadrature.abs_torusAvg_le`,
  `PaperLib.Quadrature.torusAvg_reproducing`, `PaperLib.Quadrature.integral_torusAvg_comm`:
  continuity, linearity, torus product reproducing identity, and spherical Fubini interchange.
* `PaperLib.Quadrature.continuous_prodDvpOsc`, `PaperLib.Quadrature.abs_prod_dvp_sub_le`,
  `PaperLib.Quadrature.torusAvg_prodDvpOsc_le`: pointwise telescoping bound and multi-angle
  oscillation average estimate $I_s(\Omega_{s,m,\eta}) \le s \cdot 3^{s-1} \cdot 220 m \eta$.

## References

* Ch. de la Vallée Poussin, *Leçons sur l'approximation des fonctions d'une variable réelle*,
  Gauthier-Villars (1919).
* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*,
  Springer Monographs in Mathematics, Springer (2013), doi:10.1007/978-1-4614-6660-4.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, Cambridge University Press (2004),
  doi:10.1017/cbo9781139165372.
* A. Zygmund, *Trigonometric Series*, Cambridge University Press (2003, orig. 1959),
  doi:10.1017/cbo9781316036587.
* H. N. Mhaskar, F. J. Narcowich, and J. D. Ward, *Spherical Marcinkiewicz-Zygmund inequalities
  and positive quadrature*, Math. Comp. **70** (2000), 1113–1130,
  doi:10.1090/s0025-5718-00-01240-0.

## Tags

de la Vallée Poussin kernel, torus integral, local oscillation, trigonometric reproduction
-/

public section

noncomputable section

open MeasureTheory Quadrature

namespace PaperLib.Quadrature

/-! ### 1. Compact Interval Supremum and Integral Helpers -/

private lemma le_sSup_abs_Icc {g : ℝ → ℝ} (hg : Continuous g) {η θ : ℝ}
    (hθ : θ ∈ Set.Icc (-η) η) :
    |g θ| ≤ sSup ((fun t ↦ |g t|) '' Set.Icc (-η) η) :=
  le_csSup (isCompact_Icc.image hg.abs).bddAbove ⟨θ, hθ, rfl⟩

private lemma sSup_abs_Icc_le {g : ℝ → ℝ} {η B : ℝ} (hB : 0 ≤ B)
    (h : ∀ θ ∈ Set.Icc (-η) η, |g θ| ≤ B) :
    sSup ((fun t ↦ |g t|) '' Set.Icc (-η) η) ≤ B := by
  by_cases hη : 0 ≤ η
  · refine csSup_le ⟨|g 0|, ⟨0, ⟨by linarith, hη⟩, rfl⟩⟩ ?_
    rintro _ ⟨θ, hθ, rfl⟩; exact h θ hθ
  · rw [Set.Icc_eq_empty (by linarith), Set.image_empty, Real.sSup_empty]; exact hB

private lemma continuous_sSup_abs_Icc {g : ℝ → ℝ → ℝ} (hg : ∀ φ, Continuous (fun θ ↦ g θ φ))
    {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η)
    (hlip : ∀ θ a b, |g θ a - g θ b| ≤ L * |a - b|) :
    Continuous (fun φ ↦ sSup ((fun θ ↦ |g θ φ|) '' Set.Icc (-η) η)) := by
  refine continuous_iff_continuousAt.mpr fun φ₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (2 * L), div_pos hε (by positivity), fun {φ} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hnn : ∀ x, 0 ≤ sSup ((fun θ ↦ |g θ x|) '' Set.Icc (-η) η) := fun x ↦
    (abs_nonneg _).trans (le_sSup_abs_Icc (hg x) ⟨by linarith, hη⟩)
  have hstep : ∀ a b, sSup ((fun θ ↦ |g θ a|) '' Set.Icc (-η) η) ≤
      sSup ((fun θ ↦ |g θ b|) '' Set.Icc (-η) η) + L * |a - b| := fun a b ↦
    sSup_abs_Icc_le (add_nonneg (hnn b) (by positivity)) fun θ hθ ↦ by
      have h1 := hlip θ a b
      have h2 := le_sSup_abs_Icc (hg b) hθ
      have ht := abs_sub_le (g θ a) (g θ b) 0
      simp only [sub_zero] at ht; linarith
  have hab1 := hstep φ φ₀
  have hab2 := hstep φ₀ φ
  rw [abs_sub_comm φ₀ φ] at hab2
  have hlt : L * |φ - φ₀| < ε := calc
    L * |φ - φ₀| < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left hdist hL
    _ = ε / 2 := by field_simp [hL.ne']
    _ < ε := by linarith
  rw [abs_lt]; constructor <;> linarith

private lemma integral_two_pi_eq_two_mul_pi {f : ℝ → ℝ} (hf : Continuous f)
    (hsym : ∀ φ, f (2 * Real.pi - φ) = f φ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ) = 2 * ∫ φ in (0 : ℝ)..Real.pi, f φ := by
  have hsp := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := Real.pi)
    (c := 2 * Real.pi) (hf.intervalIntegrable (μ := volume) _ _)
    (hf.intervalIntegrable (μ := volume) _ _)
  have href := intervalIntegral.integral_comp_sub_left (a := Real.pi) (b := 2 * Real.pi) f
    (2 * Real.pi)
  simp_rw [hsym] at href
  rw [sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at href
  linarith

private lemma intervalIntegral_le_const {f : ℝ → ℝ} (hf : Continuous f) {a b C : ℝ}
    (hab : a ≤ b) (hC : ∀ x ∈ Set.Icc a b, f x ≤ C) :
    (∫ x in a..b, f x) ≤ (b - a) * C := by
  have hle := intervalIntegral.integral_mono_on hab (hf.intervalIntegrable (μ := volume) _ _)
    (intervalIntegrable_const (μ := volume)) hC
  simpa [smul_eq_mul] using hle

private lemma intervalIntegral_le_of_le_on {f g : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b))
    (hfg : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  have hgu : ContinuousOn g (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  exact intervalIntegral.integral_mono_on hab (hf.intervalIntegrable (μ := volume) _ _)
    (hgu.intervalIntegrable (μ := volume)) hfg

private lemma sin_sub_div_two_le {t φ θ : ℝ} (htφ : t ≤ φ) (hφpi : φ ≤ Real.pi)
    (hθ : θ ∈ Set.Icc (-t) t) :
    Real.sin ((φ - t) / 2) ≤ Real.sin ((φ - θ) / 2) := by
  by_cases hw : (φ - θ) / 2 ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hw
      (by linarith [hθ.2])
  · push Not at hw
    rw [← Real.sin_pi_sub ((φ - θ) / 2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith [hθ.1])

/-! ### 2. Univariate Shifted Local Oscillation -/

/-- Shifted local oscillation functional
$\Phi_{m,\eta}(\varphi) = \sup_{\theta \in [-\eta, \eta]} |V_m(\theta - \varphi) - V_m(-\varphi)|$
of the delayed de la Vallée Poussin kernel. -/
def deLaValleePoussinOsc (m : ℕ) (η φ : ℝ) : ℝ :=
  sSup ((fun θ ↦ |deLaValleePoussinKernel m (θ - φ) - deLaValleePoussinKernel m (-φ)|) ''
    Set.Icc (-η) η)

/-- Defining equation for `PaperLib.Quadrature.deLaValleePoussinOsc`. -/
theorem deLaValleePoussinOsc_def (m : ℕ) (η φ : ℝ) :
    deLaValleePoussinOsc m η φ =
      sSup ((fun θ ↦ |deLaValleePoussinKernel m (θ - φ) - deLaValleePoussinKernel m (-φ)|) ''
        Set.Icc (-η) η) := by
  rfl

/-- Pointwise dominance $|V_m(\theta - \varphi) - V_m(-\varphi)| \le \Phi_{m,\eta}(\varphi)$ for
$\theta \in [-\eta, \eta]$. -/
theorem le_deLaValleePoussinOsc {m : ℕ} {η φ θ : ℝ} (hθ : θ ∈ Set.Icc (-η) η) :
    |deLaValleePoussinKernel m (θ - φ) - deLaValleePoussinKernel m (-φ)| ≤
      deLaValleePoussinOsc m η φ :=
  le_sSup_abs_Icc (((continuous_deLaValleePoussinKernel m).comp
    (continuous_id.sub continuous_const)).sub continuous_const) hθ

/-- Nonnegativity $\Phi_{m,\eta}(\varphi) \ge 0$ for $\eta \ge 0$. -/
theorem deLaValleePoussinOsc_nonneg {m : ℕ} {η : ℝ} (hη : 0 ≤ η) (φ : ℝ) :
    0 ≤ deLaValleePoussinOsc m η φ := by
  simpa using le_deLaValleePoussinOsc (m := m) (φ := φ) (θ := 0) ⟨by linarith, hη⟩

private lemma hasDerivAt_fejerKernel_and_bounds {N : ℕ} (hN : 1 ≤ N) (ψ : ℝ) :
    ∃ dK : ℝ, HasDerivAt (trigFejerKernel N) dK ψ ∧ |dK| ≤ 2 * (N : ℝ) ^ 2 ∧
      (Real.sin (ψ / 2) ≠ 0 →
        |dK| ≤ (Real.sin (ψ / 2) ^ 2)⁻¹ + ((N : ℝ) * |Real.sin (ψ / 2)| ^ 3)⁻¹) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let dK : ℝ := 2 * (N : ℝ)⁻¹ *
    ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) * (-(Real.sin ((k : ℝ) * ψ) * (k : ℝ)))
  have hdK : HasDerivAt (trigFejerKernel N) dK ψ := by
    rw [funext (trigFejerKernel_eq_sum_cos hN)]
    have hsum := HasDerivAt.fun_sum (u := Finset.Ico 1 N) fun k _ ↦ by
      simpa only [id_eq, mul_one, neg_mul] using
        (((hasDerivAt_id ψ).const_mul (k : ℝ)).cos).const_mul ((N : ℝ) - (k : ℝ))
    simpa [dK] using (hsum.const_mul (2 * (N : ℝ)⁻¹)).const_add 1
  refine ⟨dK, hdK, ?_, fun hsin0 ↦ ?_⟩
  · dsimp only [dK]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum_le : |∑ k ∈ Finset.Ico 1 N,
        ((N : ℝ) - (k : ℝ)) * (-(Real.sin ((k : ℝ) * ψ) * (k : ℝ)))| ≤
        ∑ _k ∈ Finset.Ico 1 N, (N : ℝ) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk_lt : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (Finset.mem_Ico.mp hk).2
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hk_nn]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) hk_nn) (by linarith)).trans
        (by nlinarith)
    calc 2 * (N : ℝ)⁻¹ * |∑ k ∈ Finset.Ico 1 N,
          ((N : ℝ) - (k : ℝ)) * (-(Real.sin ((k : ℝ) * ψ) * (k : ℝ)))|
        ≤ 2 * (N : ℝ)⁻¹ * (((N - 1 : ℕ) : ℝ) * (N : ℝ) ^ 2) := by
          simpa [Nat.card_Ico] using mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ 2 * (N : ℝ)⁻¹ * ((N : ℝ) * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (sq_nonneg _))
            (by positivity)
      _ = 2 * (N : ℝ) ^ 2 := by field_simp [hN_pos.ne']
  · have hs_half : HasDerivAt (fun t ↦ Real.sin (t / 2)) (Real.cos (ψ / 2) * (1 / 2)) ψ := by
      simpa using ((hasDerivAt_id ψ).div_const (2 : ℝ)).sin
    have hlhs : HasDerivAt (fun t ↦ (N : ℝ) * trigFejerKernel N t * Real.sin (t / 2) ^ 2)
        ((N : ℝ) * dK * Real.sin (ψ / 2) ^ 2 +
          (N : ℝ) * trigFejerKernel N ψ * (Real.sin (ψ / 2) * Real.cos (ψ / 2))) ψ :=
      (hdK.const_mul (N : ℝ)).fun_mul (by simpa [sq] using
        (hs_half.fun_mul hs_half).congr_deriv (by ring))
    have hsN : HasDerivAt (fun t ↦ Real.sin ((N : ℝ) * t / 2))
        (Real.cos ((N : ℝ) * ψ / 2) * ((N : ℝ) / 2)) ψ :=
      (by simpa [mul_div_assoc] using
        ((hasDerivAt_id ψ).const_mul (N : ℝ)).div_const (2 : ℝ) :
        HasDerivAt (fun t ↦ (N : ℝ) * t / 2) _ ψ).sin
    have hrhs : HasDerivAt (fun t ↦ Real.sin ((N : ℝ) * t / 2) ^ 2)
        ((N : ℝ) * Real.sin ((N : ℝ) * ψ / 2) * Real.cos ((N : ℝ) * ψ / 2)) ψ := by
      simpa [sq] using (hsN.fun_mul hsN).congr_deriv (by ring)
    rw [funext (trigFejerKernel_mul_sin_sq hN)] at hlhs
    have hderiv_eq := hlhs.unique hrhs
    have hK_val : (N : ℝ) * trigFejerKernel N ψ =
        Real.sin ((N : ℝ) * ψ / 2) ^ 2 / Real.sin (ψ / 2) ^ 2 :=
      (eq_div_iff (pow_ne_zero 2 hsin0)).mpr (trigFejerKernel_mul_sin_sq hN ψ)
    have hdK_eq : dK =
        Real.sin ((N : ℝ) * ψ / 2) * Real.cos ((N : ℝ) * ψ / 2) / Real.sin (ψ / 2) ^ 2 -
          Real.sin ((N : ℝ) * ψ / 2) ^ 2 * Real.cos (ψ / 2) /
            ((N : ℝ) * Real.sin (ψ / 2) ^ 3) := by
      rw [hK_val] at hderiv_eq
      field_simp [hN_pos.ne', hsin0, pow_ne_zero 2 hsin0, pow_ne_zero 3 hsin0] at hderiv_eq ⊢
      linarith
    rw [hdK_eq]
    have ht1 : |Real.sin ((N : ℝ) * ψ / 2) * Real.cos ((N : ℝ) * ψ / 2) /
        Real.sin (ψ / 2) ^ 2| ≤ (Real.sin (ψ / 2) ^ 2)⁻¹ := by
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_ne_zero hsin0), ← one_div]
      exact div_le_div_of_nonneg_right
        (by nlinarith [Real.abs_sin_le_one ((N : ℝ) * ψ / 2),
          Real.abs_cos_le_one ((N : ℝ) * ψ / 2), abs_nonneg (Real.sin ((N : ℝ) * ψ / 2))])
        (sq_nonneg _)
    have ht2 : |Real.sin ((N : ℝ) * ψ / 2) ^ 2 * Real.cos (ψ / 2) /
        ((N : ℝ) * Real.sin (ψ / 2) ^ 3)| ≤ ((N : ℝ) * |Real.sin (ψ / 2)| ^ 3)⁻¹ := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hN_pos, abs_pow, abs_pow, ← one_div]
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg hN_pos.le (pow_nonneg (abs_nonneg _) 3))
      have hs1 : |Real.sin ((N : ℝ) * ψ / 2)| ^ 2 ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      nlinarith [Real.abs_cos_le_one (ψ / 2), abs_nonneg (Real.cos (ψ / 2))]
    exact (abs_sub _ _).trans (add_le_add ht1 ht2)

private lemma hasDerivAt_dvp_and_bounds {m : ℕ} (hm : 1 ≤ m) (ψ : ℝ) :
    ∃ dV : ℝ, HasDerivAt (deLaValleePoussinKernel m) dV ψ ∧ |dV| ≤ 18 * (m : ℝ) ^ 2 ∧
      (Real.sin (ψ / 2) ≠ 0 →
        |dV| ≤ 3 * (Real.sin (ψ / 2) ^ 2)⁻¹ +
          2 * (((m : ℝ) * |Real.sin (ψ / 2)| ^ 3)⁻¹)) := by
  obtain ⟨dK2, hdK2, hglob2, htail2⟩ :=
    hasDerivAt_fejerKernel_and_bounds (N := 2 * m) (by omega) ψ
  obtain ⟨dK1, hdK1, hglob1, htail1⟩ := hasDerivAt_fejerKernel_and_bounds hm ψ
  have hdV : HasDerivAt (deLaValleePoussinKernel m) (2 * dK2 - dK1) ψ := by
    rw [funext (deLaValleePoussinKernel_def m)]; exact (hdK2.const_mul 2).sub hdK1
  refine ⟨2 * dK2 - dK1, hdV, ?_, fun hsin0 ↦ ?_⟩
  · have h2 : |dK2| ≤ 8 * (m : ℝ) ^ 2 := hglob2.trans_eq (by push_cast; ring)
    have habs : |2 * dK2 - dK1| ≤ 2 * |dK2| + |dK1| := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos two_pos]
    linarith
  · have ht2 := htail2 hsin0
    have ht1 := htail1 hsin0
    rw [show (((2 * m : ℕ) : ℝ) * |Real.sin (ψ / 2)| ^ 3)⁻¹ =
      (1 / 2 : ℝ) * ((m : ℝ) * |Real.sin (ψ / 2)| ^ 3)⁻¹ by push_cast; field_simp] at ht2
    have habs : |2 * dK2 - dK1| ≤ 2 * |dK2| + |dK1| := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos two_pos]
    linarith

private lemma dvp_lipschitz_bound {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    |deLaValleePoussinKernel m x - deLaValleePoussinKernel m y| ≤ 18 * (m : ℝ) ^ 2 * |x - y| := by
  have hdiff : Differentiable ℝ (deLaValleePoussinKernel m) := fun t ↦
    (Classical.choose_spec (hasDerivAt_dvp_and_bounds hm t)).1.differentiableAt
  have hbound : ∀ t : ℝ, ‖deriv (deLaValleePoussinKernel m) t‖ ≤ 18 * (m : ℝ) ^ 2 := fun t ↦ by
    obtain ⟨dV, hdV, hle, _⟩ := hasDerivAt_dvp_and_bounds hm t
    rw [hdV.deriv, Real.norm_eq_abs]; exact hle
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ hdiff t) (fun t _ ↦ hbound t) convex_univ (Set.mem_univ y) (Set.mem_univ x)

/-- Continuity of $\varphi \mapsto \Phi_{m,\eta}(\varphi)$ for $\eta \ge 0$. -/
theorem continuous_deLaValleePoussinOsc {m : ℕ} {η : ℝ} (hη : 0 ≤ η) :
    Continuous (deLaValleePoussinOsc m η) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hzero : deLaValleePoussinOsc 0 η = fun _ ↦ 0 := funext fun φ ↦
      le_antisymm (sSup_abs_Icc_le le_rfl fun _ _ ↦ by
        simp only [deLaValleePoussinKernel_zero_left, sub_self, abs_zero, le_refl])
        (deLaValleePoussinOsc_nonneg hη φ)
    rw [hzero]; exact continuous_const
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    exact continuous_sSup_abs_Icc
      (fun φ ↦ ((continuous_deLaValleePoussinKernel m).comp
        (continuous_id.sub continuous_const)).sub continuous_const)
      (L := 36 * (m : ℝ) ^ 2) (by positivity) hη fun θ a b ↦ by
        have h1 := dvp_lipschitz_bound hm (θ - a) (θ - b)
        have h2 := dvp_lipschitz_bound hm (-a) (-b)
        rw [show (θ - a) - (θ - b) = -(a - b) by ring, abs_neg] at h1
        rw [show -a - -b = -(a - b) by ring, abs_neg] at h2
        change |(deLaValleePoussinKernel m (θ - a) - deLaValleePoussinKernel m (-a)) -
          (deLaValleePoussinKernel m (θ - b) - deLaValleePoussinKernel m (-b))| ≤
          36 * (m : ℝ) ^ 2 * |a - b|
        rw [show (deLaValleePoussinKernel m (θ - a) - deLaValleePoussinKernel m (-a)) -
          (deLaValleePoussinKernel m (θ - b) - deLaValleePoussinKernel m (-b)) =
          (deLaValleePoussinKernel m (θ - a) - deLaValleePoussinKernel m (θ - b)) -
            (deLaValleePoussinKernel m (-a) - deLaValleePoussinKernel m (-b)) by ring]
        exact (abs_sub _ _).trans (by linarith)

/-- Shifted-oscillation $L^1$ estimate: for all $m \ge 1$ and $0 \le \eta \le m^{-1}$,
$\frac{1}{2\pi} \int_0^{2\pi} \Phi_{m,\eta}(\varphi)\,d\varphi \le 220 m \eta$. -/
theorem integral_deLaValleePoussinOsc_le {m : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (hη0 : 0 ≤ η) (hη_le : η ≤ (m : ℝ)⁻¹) :
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), deLaValleePoussinOsc m η φ ≤
      220 * (m : ℝ) * η := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcont_osc : Continuous (deLaValleePoussinOsc m η) := continuous_deLaValleePoussinOsc hη0
  have hglob : ∀ φ : ℝ, deLaValleePoussinOsc m η φ ≤ 18 * (m : ℝ) ^ 2 * η := fun φ ↦
    sSup_abs_Icc_le (by positivity) fun θ hθ ↦ by
      have habs : |θ| ≤ η := abs_le.mpr hθ
      have hlip := dvp_lipschitz_bound hm (θ - φ) (-φ)
      rw [show (θ - φ) - (-φ) = θ by ring] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left habs (by positivity))
  by_cases hm4 : m < 4
  · have hm_le3 : (m : ℝ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
    have hle := intervalIntegral_le_const hcont_osc (a := (0 : ℝ)) (b := 2 * Real.pi)
      (by positivity) fun φ _ ↦ hglob φ
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    rw [sub_zero, inv_mul_cancel_left₀ (by positivity)] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (by nlinarith) hη0)
  · have hm_ge4 : 4 ≤ m := not_lt.mp hm4
    have hm4_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
    have hsym : ∀ φ : ℝ, deLaValleePoussinOsc m η (2 * Real.pi - φ) =
        deLaValleePoussinOsc m η φ := by
      have hle : ∀ ψ : ℝ, deLaValleePoussinOsc m η (2 * Real.pi - ψ) ≤
          deLaValleePoussinOsc m η ψ := fun ψ ↦
        sSup_abs_Icc_le (deLaValleePoussinOsc_nonneg hη0 ψ) fun θ hθ ↦ by
          rw [show θ - (2 * Real.pi - ψ) = -(((-θ) - ψ) + 2 * Real.pi) by ring,
            show -(2 * Real.pi - ψ) = -((-ψ) + 2 * Real.pi) by ring,
            deLaValleePoussinKernel_neg, deLaValleePoussinKernel_add_two_pi,
            deLaValleePoussinKernel_neg, deLaValleePoussinKernel_add_two_pi]
          exact le_deLaValleePoussinOsc ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      exact fun φ ↦ le_antisymm (hle φ) (by simpa using hle (2 * Real.pi - φ))
    rw [integral_two_pi_eq_two_mul_pi hcont_osc hsym]
    set a := 2 / (m : ℝ)
    have ha_pos : 0 < a := by positivity
    have ha_pi : a ≤ Real.pi := by
      have : a ≤ 1 / 2 := by dsimp [a]; rw [div_le_iff₀ hm_pos]; linarith
      linarith [Real.pi_gt_three]
    have hint1 : (∫ φ in (0 : ℝ)..a, deLaValleePoussinOsc m η φ) ≤ 36 * (m : ℝ) * η :=
      (intervalIntegral_le_const hcont_osc ha_pos.le fun φ _ ↦ hglob φ).trans_eq
        (by dsimp [a]; field_simp [hm_pos.ne']; ring)
    have hmid : ∀ φ ∈ Set.Icc a Real.pi,
        deLaValleePoussinOsc m η φ ≤ 20 * Real.pi ^ 2 * (1 + Real.pi) * η * (φ ^ 2)⁻¹ := by
      intro φ hφ
      have hφ_pos : 0 < φ := ha_pos.trans_le hφ.1
      have hm_inv : (m : ℝ)⁻¹ ≤ φ / 2 := by
        have h2m : 2 * (m : ℝ)⁻¹ ≤ φ := by simpa [a, div_eq_mul_inv] using hφ.1
        linarith
      have hη_half : η ≤ φ / 2 := hη_le.trans hm_inv
      have hsin_lb : ∀ ψ ∈ Set.Icc (φ - η) (φ + η), φ / (2 * Real.pi) ≤ Real.sin (ψ / 2) := by
        intro ψ hψ
        have hθ_in : φ - ψ ∈ Set.Icc (-η) η := ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
        have hs1 := sin_sub_div_two_le (t := η) (by linarith) hφ.2 hθ_in
        rw [show φ - (φ - ψ) = ψ by ring] at hs1
        have hj := Real.mul_le_sin (by linarith [hη_half] : 0 ≤ (φ - η) / 2)
          (by linarith [hφ.2] : (φ - η) / 2 ≤ Real.pi / 2)
        calc φ / (2 * Real.pi) = 2 / Real.pi * (φ / 4) := by ring
          _ ≤ 2 / Real.pi * ((φ - η) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith [hη_half]) (by positivity)
          _ ≤ Real.sin ((φ - η) / 2) := hj
          _ ≤ Real.sin (ψ / 2) := hs1
      have hderiv_on : ∀ ψ ∈ Set.Icc (φ - η) (φ + η),
          ‖deriv (deLaValleePoussinKernel m) ψ‖ ≤
            20 * Real.pi ^ 2 * (1 + Real.pi) * (φ ^ 2)⁻¹ := by
        intro ψ hψ
        have hslb := hsin_lb ψ hψ
        have hsp : 0 < Real.sin (ψ / 2) := lt_of_lt_of_le (by positivity) hslb
        obtain ⟨dV, hdV, _, htail⟩ := hasDerivAt_dvp_and_bounds hm ψ
        rw [hdV.deriv, Real.norm_eq_abs]
        have ht := htail hsp.ne'
        rw [abs_of_pos hsp] at ht
        have hmsin : (Real.pi)⁻¹ ≤ (m : ℝ) * Real.sin (ψ / 2) := by
          have hmφ : 2 ≤ (m : ℝ) * φ := by
            rw [mul_comm]; exact (div_le_iff₀ hm_pos).mp hφ.1
          calc (Real.pi)⁻¹ ≤ ((m : ℝ) * φ) / (2 * Real.pi) := by
                rw [inv_eq_one_div]; field_simp; linarith
            _ = (m : ℝ) * (φ / (2 * Real.pi)) := by ring
            _ ≤ (m : ℝ) * Real.sin (ψ / 2) := mul_le_mul_of_nonneg_left hslb hm_pos.le
        have hcube : ((m : ℝ) * Real.sin (ψ / 2) ^ 3)⁻¹ ≤ Real.pi * (Real.sin (ψ / 2) ^ 2)⁻¹ := by
          rw [show ((m : ℝ) * Real.sin (ψ / 2) ^ 3)⁻¹ =
            ((m : ℝ) * Real.sin (ψ / 2))⁻¹ * (Real.sin (ψ / 2) ^ 2)⁻¹ by
              field_simp [hm_pos.ne', hsp.ne']]
          exact mul_le_mul_of_nonneg_right
            ((inv_le_comm₀ (by positivity) (by positivity)).mp hmsin) (by positivity)
        have hsqi : (Real.sin (ψ / 2) ^ 2)⁻¹ ≤ 4 * Real.pi ^ 2 * (φ ^ 2)⁻¹ :=
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hslb 2)).trans_eq
            (by field_simp [hφ_pos.ne']; ring)
        have hnn_inv : 0 ≤ (Real.sin (ψ / 2) ^ 2)⁻¹ := by positivity
        calc |dV| ≤ (5 * (1 + Real.pi)) * (Real.sin (ψ / 2) ^ 2)⁻¹ := by nlinarith [Real.pi_pos]
          _ ≤ (5 * (1 + Real.pi)) * (4 * Real.pi ^ 2 * (φ ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hsqi (by positivity)
          _ = 20 * Real.pi ^ 2 * (1 + Real.pi) * (φ ^ 2)⁻¹ := by ring
      have hdiff : Differentiable ℝ (deLaValleePoussinKernel m) := fun t ↦
        (Classical.choose_spec (hasDerivAt_dvp_and_bounds hm t)).1.differentiableAt
      refine sSup_abs_Icc_le (by positivity) fun θ hθ ↦ ?_
      rw [show θ - φ = -(φ - θ) by ring, deLaValleePoussinKernel_neg, deLaValleePoussinKernel_neg]
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (x := φ) (y := φ - θ)
        (fun t _ ↦ hdiff t) hderiv_on (convex_Icc (φ - η) (φ + η))
        ⟨by linarith, by linarith⟩ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      simp only [Real.norm_eq_abs, show (φ - θ) - φ = -θ by ring, abs_neg] at hmvt
      exact hmvt.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr hθ) (by positivity)).trans_eq
        (by ring))
    have hint2 : (∫ φ in a..Real.pi, deLaValleePoussinOsc m η φ) ≤
        10 * Real.pi ^ 2 * (1 + Real.pi) * (m : ℝ) * η := by
      have hci : ContinuousOn (fun φ : ℝ ↦ (φ ^ 2)⁻¹) (Set.Icc a Real.pi) :=
        ContinuousOn.inv₀ (by fun_prop) fun φ hφ ↦ pow_ne_zero 2 (ha_pos.trans_le hφ.1).ne'
      have hle := intervalIntegral_le_of_le_on hcont_osc ha_pi
        (g := fun φ ↦ (20 * Real.pi ^ 2 * (1 + Real.pi) * η) * (φ ^ 2)⁻¹)
        (continuousOn_const.mul hci) hmid
      have hftc : (∫ φ in a..Real.pi, (φ ^ 2)⁻¹) = a⁻¹ - (Real.pi)⁻¹ := by
        have hderiv : ∀ φ ∈ Set.uIcc a Real.pi, HasDerivAt (fun t : ℝ ↦ -t⁻¹) ((φ ^ 2)⁻¹) φ := by
          intro φ hφ; rw [Set.uIcc_of_le ha_pi] at hφ
          simpa using (hasDerivAt_inv (ha_pos.trans_le hφ.1).ne').fun_neg
        have hciu : ContinuousOn (fun φ : ℝ ↦ (φ ^ 2)⁻¹) (Set.uIcc a Real.pi) := by
          rwa [Set.uIcc_of_le ha_pi]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hciu.intervalIntegrable (μ := volume))]; ring
      rw [intervalIntegral.integral_const_mul, hftc] at hle
      have ha_inv : a⁻¹ - (Real.pi)⁻¹ ≤ (m : ℝ) / 2 := by
        have : a⁻¹ = (m : ℝ) / 2 := by dsimp [a]; field_simp [hm_pos.ne']
        linarith [show 0 < (Real.pi)⁻¹ by positivity]
      exact hle.trans ((mul_le_mul_of_nonneg_left ha_inv (by positivity)).trans_eq (by ring))
    have hsp := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := a)
      (c := Real.pi) (hcont_osc.intervalIntegrable (μ := volume) _ _)
      (hcont_osc.intervalIntegrable (μ := volume) _ _)
    have htot : 2 * ∫ φ in (0 : ℝ)..Real.pi, deLaValleePoussinOsc m η φ ≤
        (72 + 20 * Real.pi ^ 2 * (1 + Real.pi)) * (m : ℝ) * η := by linarith
    have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    have hc_le : (2 * Real.pi)⁻¹ * (72 + 20 * Real.pi ^ 2 * (1 + Real.pi)) ≤ 220 := by
      rw [inv_mul_le_iff₀ (by positivity)]; nlinarith [Real.pi_lt_four, Real.pi_gt_three]
    calc (2 * Real.pi)⁻¹ * (2 * ∫ φ in (0 : ℝ)..Real.pi, deLaValleePoussinOsc m η φ)
        ≤ (2 * Real.pi)⁻¹ * ((72 + 20 * Real.pi ^ 2 * (1 + Real.pi)) * (m : ℝ) * η) := hmul
      _ = ((2 * Real.pi)⁻¹ * (72 + 20 * Real.pi ^ 2 * (1 + Real.pi))) * ((m : ℝ) * η) := by ring
      _ ≤ 220 * ((m : ℝ) * η) := mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = 220 * (m : ℝ) * η := by ring

/-! ### 3. Local Supremum $L^1$ Majorant Bound $\le 3$ -/

private def dvpSup (m : ℕ) (η φ : ℝ) : ℝ :=
  sSup ((fun θ ↦ |deLaValleePoussinKernel m (θ - φ)|) '' Set.Icc (-η) η)

private lemma le_dvpSup {m : ℕ} {η φ θ : ℝ} (hθ : θ ∈ Set.Icc (-η) η) :
    |deLaValleePoussinKernel m (θ - φ)| ≤ dvpSup m η φ :=
  le_sSup_abs_Icc ((continuous_deLaValleePoussinKernel m).comp
    (continuous_id.sub continuous_const)) hθ

private lemma dvpSup_nonneg {m : ℕ} {η : ℝ} (hη : 0 ≤ η) (φ : ℝ) : 0 ≤ dvpSup m η φ :=
  (abs_nonneg _).trans (le_dvpSup ⟨by linarith, hη⟩)

private lemma continuous_dvpSup (m : ℕ) (η : ℝ) : Continuous (dvpSup m η) := by
  by_cases hη : 0 ≤ η
  · rcases eq_or_ne m 0 with rfl | hm0
    · have hzero : dvpSup 0 η = fun _ ↦ 0 := funext fun φ ↦
        le_antisymm (sSup_abs_Icc_le le_rfl fun _ _ ↦ by
          simp only [deLaValleePoussinKernel_zero_left, abs_zero, le_refl]) (dvpSup_nonneg hη φ)
      rw [hzero]; exact continuous_const
    · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
      exact continuous_sSup_abs_Icc
        (fun φ ↦ (continuous_deLaValleePoussinKernel m).comp (continuous_id.sub continuous_const))
        (L := 18 * (m : ℝ) ^ 2) (by positivity) hη fun θ a b ↦ by
          rw [abs_sub_comm a b]
          simpa [show (θ - a) - (θ - b) = b - a by ring] using
            dvp_lipschitz_bound hm (θ - a) (θ - b)
  · have hzero : dvpSup m η = fun _ ↦ 0 := funext fun φ ↦ by
      change sSup ((fun θ ↦ |deLaValleePoussinKernel m (θ - φ)|) '' Set.Icc (-η) η) = 0
      rw [Set.Icc_eq_empty (by linarith), Set.image_empty, Real.sSup_empty]
    rw [hzero]; exact continuous_const

private lemma dvp_mul_sin_sq_eq {m : ℕ} (hm : 1 ≤ m) (ψ : ℝ) :
    (m : ℝ) * deLaValleePoussinKernel m ψ * Real.sin (ψ / 2) ^ 2 =
      Real.sin ((m : ℝ) * ψ / 2) ^ 2 * (3 - 4 * Real.sin ((m : ℝ) * ψ / 2) ^ 2) := by
  have h2m := trigFejerKernel_mul_sin_sq (N := 2 * m) (by omega) ψ
  have h1m := trigFejerKernel_mul_sin_sq hm ψ
  have hdbl : Real.sin (((2 * m : ℕ) : ℝ) * ψ / 2) ^ 2 =
      4 * Real.sin ((m : ℝ) * ψ / 2) ^ 2 * (1 - Real.sin ((m : ℝ) * ψ / 2) ^ 2) := by
    rw [show ((2 * m : ℕ) : ℝ) * ψ / 2 = 2 * ((m : ℝ) * ψ / 2) by push_cast; ring,
      Real.sin_two_mul, mul_pow, mul_pow, Real.cos_sq']; ring
  rw [hdbl] at h2m; push_cast at h2m
  rw [deLaValleePoussinKernel_def]; linear_combination h2m - h1m

private lemma abs_dvp_le_three_mul {m : ℕ} (hm : 1 ≤ m) (ψ : ℝ) :
    |deLaValleePoussinKernel m ψ| ≤ 3 * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsin_nat : ∀ (n : ℕ) (x : ℝ), |Real.sin ((n : ℝ) * x)| ≤ (n : ℝ) * |Real.sin x| := by
    intro n x; induction n with
    | zero => simp
    | succ k ih =>
      push_cast; rw [add_one_mul, Real.sin_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 : |Real.sin ((k : ℝ) * x)| * |Real.cos x| ≤ (k : ℝ) * |Real.sin x| :=
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)).trans ih
      have h2 : |Real.cos ((k : ℝ) * x)| * |Real.sin x| ≤ |Real.sin x| :=
        mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
      linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [deLaValleePoussinKernel_def]
    have hnn := trigFejerKernel_nonneg (2 * m) ψ
    have hkm : trigFejerKernel m ψ ≤ (m : ℝ) := by
      rw [trigFejerKernel_def, ite_eq_right_iff.mpr (by omega)]
      have hle : (∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, Real.cos (((k : ℝ) - (l : ℝ)) * ψ)) ≤
          ∑ _k ∈ Finset.range m, ∑ _l ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Real.cos_le_one _
      simpa [inv_mul_cancel_left₀ hm_pos.ne'] using
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hm_pos.le)
    linarith
  · by_cases hsin : Real.sin (ψ / 2) = 0
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      have hψk : ψ = (k : ℝ) * (2 * Real.pi) := by linarith
      have hkN : ∀ {N : ℕ}, 1 ≤ N → trigFejerKernel N ψ = (N : ℝ) := fun {N} hN ↦ by
        have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        rw [trigFejerKernel_def, ite_eq_right_iff.mpr (by omega)]
        have hc1 : ∀ a b : ℕ, Real.cos (((a : ℝ) - (b : ℝ)) * ψ) = 1 := fun a b ↦ by
          rw [hψk, show ((a : ℝ) - (b : ℝ)) * ((k : ℝ) * (2 * Real.pi)) =
            ((((a : ℤ) - (b : ℤ)) * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
          exact Real.cos_int_mul_two_pi _
        simp [hc1, inv_mul_cancel_left₀ hNp.ne']
      rw [deLaValleePoussinKernel_def, hkN (by omega), hkN hm]; push_cast; linarith
    · have hden : 0 < (m : ℝ) * Real.sin (ψ / 2) ^ 2 := mul_pos hm_pos (sq_pos_of_ne_zero hsin)
      have hid := dvp_mul_sin_sq_eq hm ψ
      have hu_le : Real.sin ((m : ℝ) * ψ / 2) ^ 2 ≤ (m : ℝ) ^ 2 * Real.sin (ψ / 2) ^ 2 := by
        have hs := hsin_nat m (ψ / 2)
        rw [show (m : ℝ) * (ψ / 2) = (m : ℝ) * ψ / 2 by ring] at hs
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
        simpa [mul_pow, sq_abs] using hsq
      nlinarith [sq_nonneg (Real.sin ((m : ℝ) * ψ / 2))]

private lemma dvp_tail_bounds {m : ℕ} (hm : 1 ≤ m) {ψ : ℝ} (hsin : Real.sin (ψ / 2) ≠ 0) :
    |deLaValleePoussinKernel m ψ| ≤ ((m : ℝ) * Real.sin (ψ / 2) ^ 2)⁻¹ ∧
      (0 ≤ ψ → (m : ℝ) * ψ ≤ 2 →
        |deLaValleePoussinKernel m ψ| ≤ (9 / 16 : ℝ) * ((m : ℝ) * Real.sin (ψ / 2) ^ 2)⁻¹) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden_pos : 0 < (m : ℝ) * Real.sin (ψ / 2) ^ 2 := mul_pos hm_pos (sq_pos_of_ne_zero hsin)
  set u := Real.sin ((m : ℝ) * ψ / 2) ^ 2
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu1 : u ≤ 1 := by
    dsimp [u]; rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have hval : deLaValleePoussinKernel m ψ = u * (3 - 4 * u) / ((m : ℝ) * Real.sin (ψ / 2) ^ 2) :=
    (eq_div_iff hden_pos.ne').mpr (by linarith [dvp_mul_sin_sq_eq hm ψ])
  rw [hval, abs_div, abs_of_pos hden_pos]
  refine ⟨?_, fun hψ0 hmψ ↦ ?_⟩
  · rw [← one_div]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) hden_pos.le
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - u) (by linarith : 0 ≤ 1 + 4 * u)]
    · nlinarith [sq_nonneg (2 * u - 3 / 4)]
  · have hmψ0 : 0 ≤ (m : ℝ) * ψ := mul_nonneg hm_pos.le hψ0
    have hsin_le : Real.sin ((m : ℝ) * ψ / 2) ≤ Real.sin (Real.pi / 3) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
        (by linarith [Real.pi_gt_three])
    have hsin_nn : 0 ≤ Real.sin ((m : ℝ) * ψ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hu34 : u ≤ 3 / 4 := (pow_le_pow_left₀ hsin_nn hsin_le 2).trans_eq
      (by rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (inv_nonneg.mpr hden_pos.le)
    · nlinarith [mul_nonneg hu0 (by linarith : 0 ≤ 3 - 4 * u)]
    · nlinarith [sq_nonneg (2 * u - 3 / 4)]

private lemma integral_inv_sin_sq_shift {a b c : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hc : c - a < 2 * Real.pi) :
    (∫ φ in b..c, (Real.sin ((φ - a) / 2) ^ 2)⁻¹) =
      2 * (Real.cos ((b - a) / 2) / Real.sin ((b - a) / 2) -
        Real.cos ((c - a) / 2) / Real.sin ((c - a) / 2)) := by
  have hsin_pos : ∀ φ ∈ Set.Icc b c, 0 < Real.sin ((φ - a) / 2) := fun φ hφ ↦
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
  have hderiv : ∀ φ ∈ Set.uIcc b c,
      HasDerivAt (fun x : ℝ ↦ -2 * (Real.cos ((x - a) / 2) / Real.sin ((x - a) / 2)))
        ((Real.sin ((φ - a) / 2) ^ 2)⁻¹) φ := by
    intro φ hφ; rw [Set.uIcc_of_le hbc] at hφ
    have hsp := (hsin_pos φ hφ).ne'
    have hg : HasDerivAt (fun x : ℝ ↦ (x - a) / 2) (1 / 2) φ := by
      simpa using ((hasDerivAt_id φ).sub_const a).div_const (2 : ℝ)
    refine ((hg.cos.div hg.sin hsp).const_mul (-2 : ℝ)).congr_deriv ?_
    have hpyth := Real.sin_sq_add_cos_sq ((φ - a) / 2)
    field_simp [hsp]; nlinarith
  have hci : ContinuousOn (fun φ : ℝ ↦ (Real.sin ((φ - a) / 2) ^ 2)⁻¹) (Set.uIcc b c) := by
    rw [Set.uIcc_of_le hbc]
    exact ContinuousOn.inv₀ (by fun_prop) fun φ hφ ↦ pow_ne_zero 2 (hsin_pos φ hφ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hci.intervalIntegrable (μ := volume))]
  ring

private lemma integral_dvpSup_le_three {m : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (_hη0 : 0 ≤ η) (hη_le : η ≤ (m : ℝ)⁻¹) :
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), dvpSup m η φ ≤ 3 := by
  set t : ℝ := (m : ℝ)⁻¹
  have ht_pos : 0 < t := by positivity
  have hle_t : (∫ φ in (0 : ℝ)..(2 * Real.pi), dvpSup m η φ) ≤
      ∫ φ in (0 : ℝ)..(2 * Real.pi), dvpSup m t φ :=
    intervalIntegral_le_of_le_on (continuous_dvpSup m η) (by positivity)
      (continuous_dvpSup m t).continuousOn fun φ _ ↦
        sSup_abs_Icc_le (dvpSup_nonneg ht_pos.le φ) fun θ hθ ↦
          le_dvpSup ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsym : ∀ φ : ℝ, dvpSup m t (2 * Real.pi - φ) = dvpSup m t φ := by
    have hle : ∀ ψ : ℝ, dvpSup m t (2 * Real.pi - ψ) ≤ dvpSup m t ψ := fun ψ ↦
      sSup_abs_Icc_le (dvpSup_nonneg ht_pos.le ψ) fun θ hθ ↦ by
        rw [show θ - (2 * Real.pi - ψ) = -(((-θ) - ψ) + 2 * Real.pi) by ring,
          deLaValleePoussinKernel_neg, deLaValleePoussinKernel_add_two_pi]
        exact le_dvpSup ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    exact fun φ ↦ le_antisymm (hle φ) (by simpa using hle (2 * Real.pi - φ))
  have h2pi := integral_two_pi_eq_two_mul_pi (continuous_dvpSup m t) hsym
  suffices hhalf : (∫ φ in (0 : ℝ)..Real.pi, dvpSup m t φ) ≤ 3 * Real.pi by
    have h1 : (∫ φ in (0 : ℝ)..(2 * Real.pi), dvpSup m η φ) ≤ 6 * Real.pi := by linarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * Real.pi)⁻¹)).trans_eq
      (by field_simp [Real.pi_pos.ne']; ring)
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [show t = 1 by simp [t]]
    have hv1 : ∀ ψ : ℝ, deLaValleePoussinKernel 1 ψ = 1 + 2 * Real.cos ψ := fun ψ ↦ by
      rw [deLaValleePoussinKernel_def, trigFejerKernel_eq_sum_cos (by omega),
        trigFejerKernel_eq_sum_cos le_rfl]
      rw [show Finset.Ico 1 (2 * 1) = {1} from rfl, show Finset.Ico 1 1 = ∅ from rfl]
      simp; ring
    have hcos1 : Real.cos 1 ≤ 3 / 4 := by
      refine (Real.cos_le_one_div_sqrt_sq_add_one (x := 1)
        (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
      have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt (1 ^ 2 + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (1 ^ 2 + 1)]
    have hsp := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := 2)
      (c := Real.pi) ((continuous_dvpSup 1 1).intervalIntegrable (μ := volume) _ _)
      ((continuous_dvpSup 1 1).intervalIntegrable (μ := volume) _ _)
    have hi1 : (∫ φ in (0 : ℝ)..2, dvpSup 1 1 φ) ≤ 6 :=
      (intervalIntegral_le_const (continuous_dvpSup 1 1) (a := (0 : ℝ)) (b := 2) (C := 3)
        (by norm_num) fun φ _ ↦ sSup_abs_Icc_le (by norm_num) fun θ _ ↦ by
          simpa using abs_dvp_le_three_mul le_rfl (θ - φ)).trans_eq (by norm_num)
    have hi2 : (∫ φ in (2 : ℝ)..Real.pi, dvpSup 1 1 φ) ≤ (Real.pi - 2) * (5 / 2) :=
      intervalIntegral_le_const (continuous_dvpSup 1 1) (by linarith [Real.pi_gt_three])
        fun φ hφ ↦ sSup_abs_Icc_le (by norm_num) fun θ hθ ↦ by
          rw [← deLaValleePoussinKernel_neg, neg_sub, hv1]
          have hc : Real.cos (φ - θ) ≤ 3 / 4 := by
            by_cases hle_pi : φ - θ ≤ Real.pi
            · exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hle_pi
                (by linarith [hφ.1, hθ.2])).trans hcos1
            · push Not at hle_pi; rw [← Real.cos_two_pi_sub (φ - θ)]
              exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith)
                (by linarith [hφ.2, hθ.1, Real.pi_gt_three])).trans hcos1
          exact abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (φ - θ)], by linarith⟩
    linarith [Real.pi_gt_three]
  · have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have ht_half : t ≤ 1 / 2 := by
      dsimp [t]; rw [inv_le_iff_one_le_mul₀' hm_pos]
      linarith [show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm2]
    have hsin_t_lb : (23 / 24 : ℝ) * t ≤ Real.sin t := by
      have h := Real.sin_ge_sub_cube ht_pos.le
      nlinarith [show t ^ 2 ≤ 1 / 4 by nlinarith]
    have hcot_ub : ∀ {x : ℝ}, 0 < x → x < Real.pi / 2 → Real.cos x / Real.sin x ≤ x⁻¹ := by
      intro x hx0 hxpi
      have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
      have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
      have htan := (le_div_iff₀ hc).mp (Real.tan_eq_sin_div_cos x ▸ Real.le_tan hx0.le hxpi)
      rw [div_le_iff₀ hs, inv_mul_eq_div, le_div_iff₀ hx0, mul_comm]; exact htan
    set p₁ := (19 / 10 : ℝ) * t
    set p₂ := (39 / 16 : ℝ) * t
    set p₃ := 3 * t
    have hp₁₂ : p₁ ≤ p₂ := by dsimp [p₁, p₂]; linarith
    have hp₂₃ : p₂ ≤ p₃ := by dsimp [p₂, p₃]; linarith
    have hp₃_pi : p₃ ≤ Real.pi := by dsimp [p₃]; linarith [Real.pi_gt_three]
    have hmid_dom : ∀ φ ∈ Set.Icc p₁ p₃,
        dvpSup m t φ ≤ max ((9 / 16 : ℝ) * ((m : ℝ) * Real.sin ((φ - t) / 2) ^ 2)⁻¹)
          (((m : ℝ) * Real.sin t ^ 2)⁻¹) := by
      intro φ hφ
      refine sSup_abs_Icc_le (by positivity) fun θ hθ ↦ ?_
      rw [← deLaValleePoussinKernel_neg, neg_sub]
      have hsin_lb := sin_sub_div_two_le (by dsimp [p₁] at hφ; linarith [hφ.1])
        (hφ.2.trans hp₃_pi) hθ
      have hsu : 0 < Real.sin ((φ - t) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by dsimp [p₁] at hφ; linarith [hφ.1])
          (by dsimp [p₃] at hφ; linarith [hφ.2, Real.pi_gt_three])
      obtain ⟨hglob, hmed⟩ := dvp_tail_bounds hm (hsu.trans_le hsin_lb).ne'
      by_cases h2t : φ - θ ≤ 2 * t
      · refine (hmed (by dsimp [p₁] at hφ; linarith [hφ.1, hθ.2]) ?_).trans
          (le_max_of_le_left (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsu.le hsin_lb 2) hm_pos.le))
            (by norm_num)))
        calc (m : ℝ) * (φ - θ) ≤ (m : ℝ) * (2 * t) := mul_le_mul_of_nonneg_left h2t hm_pos.le
          _ = 2 := by dsimp [t]; field_simp [hm_pos.ne']
      · push Not at h2t
        have hst_pos : 0 < Real.sin t := by linarith
        have hst_le : Real.sin t ≤ Real.sin ((φ - θ) / 2) := by
          by_cases hw : (φ - θ) / 2 ≤ Real.pi / 2
          · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hw
              (by linarith)
          · push Not at hw; rw [← Real.sin_pi_sub ((φ - θ) / 2)]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
              (by dsimp [p₃] at hφ; linarith [hφ.2, hθ.1, Real.pi_gt_three])
        exact hglob.trans (le_max_of_le_right (inv_anti₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hst_pos.le hst_le 2) hm_pos.le)))
    have hcmp : ((m : ℝ) * Real.sin t ^ 2)⁻¹ ≤
        (9 / 16 : ℝ) * ((m : ℝ) * Real.sin ((23 / 32 : ℝ) * t) ^ 2)⁻¹ := by
      have hsu : 0 < Real.sin ((23 / 32 : ℝ) * t) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
      have hle1 : (4 / 3 : ℝ) * Real.sin ((23 / 32 : ℝ) * t) ≤ Real.sin t := by
        linarith [Real.sin_le (x := (23 / 32 : ℝ) * t) (by positivity)]
      exact (inv_anti₀ (mul_pos hm_pos (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle1 2) hm_pos.le)).trans_eq
        (by field_simp [hm_pos.ne', hsu.ne']; ring)
    have hI1 : (∫ φ in (0 : ℝ)..p₁, dvpSup m t φ) ≤ 57 / 10 :=
      (intervalIntegral_le_const (continuous_dvpSup m t) (by positivity) fun φ _ ↦
        sSup_abs_Icc_le (by positivity) fun θ _ ↦ abs_dvp_le_three_mul hm (θ - φ)).trans_eq
        (by dsimp [p₁, t]; field_simp [hm_pos.ne']; ring)
    have hI2 : (∫ φ in p₁..p₂, dvpSup m t φ) ≤ 104 / 100 := by
      have hci : ContinuousOn (fun φ : ℝ ↦ (Real.sin ((φ - t) / 2) ^ 2)⁻¹) (Set.Icc p₁ p₂) :=
        ContinuousOn.inv₀ (by fun_prop) fun φ hφ ↦ pow_ne_zero 2
          (Real.sin_pos_of_pos_of_lt_pi (by dsimp [p₁] at hφ; linarith [hφ.1])
            (by dsimp [p₂] at hφ; linarith [hφ.2, Real.pi_gt_three])).ne'
      have hle := intervalIntegral_le_of_le_on (continuous_dvpSup m t) hp₁₂
        (g := fun φ ↦ ((9 / 16 : ℝ) * t) * (Real.sin ((φ - t) / 2) ^ 2)⁻¹)
        (continuousOn_const.mul hci) fun φ hφ ↦ by
          refine (hmid_dom φ ⟨hφ.1, hφ.2.trans hp₂₃⟩).trans (max_le ?_ ?_)
          · exact le_of_eq (by dsimp [t]; field_simp [hm_pos.ne'])
          · have hsu : 0 < Real.sin ((φ - t) / 2) :=
              Real.sin_pos_of_pos_of_lt_pi (by dsimp [p₁] at hφ; linarith [hφ.1])
                (by dsimp [p₂] at hφ; linarith [hφ.2, Real.pi_gt_three])
            have hsle : Real.sin ((φ - t) / 2) ≤ Real.sin ((23 / 32 : ℝ) * t) :=
              Real.sin_le_sin_of_le_of_le_pi_div_two
                (by dsimp [p₁] at hφ; linarith [hφ.1, ht_pos, Real.pi_pos])
                (by linarith [Real.pi_gt_three]) (by dsimp [p₂] at hφ; linarith [hφ.2])
            exact hcmp.trans ((mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsu.le hsle 2) hm_pos.le))
              (by norm_num)).trans_eq (by dsimp [t]; field_simp [hm_pos.ne']))
      rw [intervalIntegral.integral_const_mul,
        integral_inv_sin_sq_shift (by dsimp [p₁]; linarith) hp₁₂
          (by dsimp [p₂]; linarith [Real.pi_gt_three]),
        show (p₁ - t) / 2 = (9 / 20 : ℝ) * t by dsimp [p₁]; ring,
        show (p₂ - t) / 2 = (23 / 32 : ℝ) * t by dsimp [p₂]; ring] at hle
      have hc1 := hcot_ub (x := (9 / 20 : ℝ) * t) (by positivity) (by linarith [Real.pi_gt_three])
      have hc2 : (1 - (23 / 64 : ℝ) ^ 2 / 2) / ((23 / 32 : ℝ) * t) ≤
          Real.cos ((23 / 32 : ℝ) * t) / Real.sin ((23 / 32 : ℝ) * t) := by
        have hs_pos : 0 < Real.sin ((23 / 32 : ℝ) * t) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
        have hc_ge : 1 - (23 / 64 : ℝ) ^ 2 / 2 ≤ Real.cos ((23 / 32 : ℝ) * t) := by
          have hsq := pow_le_pow_left₀ (a := (23 / 32 : ℝ) * t) (b := 23 / 64)
            (by positivity) (by linarith) 2
          linarith [Real.one_sub_sq_div_two_le_cos (x := (23 / 32 : ℝ) * t)]
        exact (div_le_div_of_nonneg_left (by norm_num) hs_pos
          (Real.sin_le (by positivity))).trans (div_le_div_of_nonneg_right hc_ge hs_pos.le)
      have hsub : Real.cos ((9 / 20 : ℝ) * t) / Real.sin ((9 / 20 : ℝ) * t) -
          Real.cos ((23 / 32 : ℝ) * t) / Real.sin ((23 / 32 : ℝ) * t) ≤
          ((9 / 20 : ℝ) * t)⁻¹ - (1 - (23 / 64 : ℝ) ^ 2 / 2) / ((23 / 32 : ℝ) * t) := by linarith
      refine hle.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsub two_pos.le) (by positivity)).trans ?_)
      rw [show ((9 / 16 : ℝ) * t) *
        (2 * (((9 / 20 : ℝ) * t)⁻¹ - (1 - (23 / 64 : ℝ) ^ 2 / 2) / ((23 / 32 : ℝ) * t))) =
        (9 / 8 : ℝ) * (20 / 9 - (1 - (23 / 64 : ℝ) ^ 2 / 2) / (23 / 32)) by
          field_simp [ht_pos.ne']; ring]
      norm_num
    have hI3 : (∫ φ in p₂..p₃, dvpSup m t φ) ≤ 64 / 100 := by
      have hle := intervalIntegral_le_const (continuous_dvpSup m t) hp₂₃
        (C := (9 / 16 : ℝ) * ((m : ℝ) * Real.sin ((23 / 32 : ℝ) * t) ^ 2)⁻¹) fun φ hφ ↦ by
          refine (hmid_dom φ ⟨hp₁₂.trans hφ.1, hφ.2⟩).trans (max_le ?_ hcmp)
          have hs23 : 0 < Real.sin ((23 / 32 : ℝ) * t) :=
            Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
          have hsle : Real.sin ((23 / 32 : ℝ) * t) ≤ Real.sin ((φ - t) / 2) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
              (by dsimp [p₃] at hφ; linarith [hφ.2, Real.pi_gt_three])
              (by dsimp [p₂] at hφ; linarith [hφ.1])
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs23.le hsle 2) hm_pos.le)) (by norm_num)
      have hs45 : (45 / 46 : ℝ) * ((23 / 32 : ℝ) * t) ≤ Real.sin ((23 / 32 : ℝ) * t) := by
        have h := Real.sin_ge_sub_cube (x := (23 / 32 : ℝ) * t) (by positivity)
        have hsq := pow_le_pow_left₀ (a := (23 / 32 : ℝ) * t) (b := 23 / 64)
          (by positivity) (by linarith) 2
        nlinarith [hsq]
      have hinv_le : ((m : ℝ) * Real.sin ((23 / 32 : ℝ) * t) ^ 2)⁻¹ ≤
          ((m : ℝ) * ((45 / 46 : ℝ) * ((23 / 32 : ℝ) * t)) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hs45 2) hm_pos.le)
      refine hle.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) (by linarith)).trans ?_)
      rw [show (p₃ - p₂) * ((9 / 16 : ℝ) *
        ((m : ℝ) * ((45 / 46 : ℝ) * ((23 / 32 : ℝ) * t)) ^ 2)⁻¹) = 16 / 25 by
          dsimp [p₂, p₃, t]; field_simp [hm_pos.ne']; ring]
      norm_num
    have hI4 : (∫ φ in p₃..Real.pi, dvpSup m t φ) ≤ 2 := by
      have hci : ContinuousOn (fun φ : ℝ ↦ (Real.sin ((φ - t) / 2) ^ 2)⁻¹)
          (Set.Icc p₃ Real.pi) :=
        ContinuousOn.inv₀ (by fun_prop) fun φ hφ ↦ pow_ne_zero 2
          (Real.sin_pos_of_pos_of_lt_pi (by dsimp [p₃] at hφ; linarith [hφ.1])
            (by linarith [hφ.2])).ne'
      have hle := intervalIntegral_le_of_le_on (continuous_dvpSup m t) hp₃_pi
        (g := fun φ ↦ t * (Real.sin ((φ - t) / 2) ^ 2)⁻¹) (continuousOn_const.mul hci)
        fun φ hφ ↦ sSup_abs_Icc_le (mul_nonneg ht_pos.le (inv_nonneg.mpr (sq_nonneg _)))
          fun θ hθ ↦ by
            rw [← deLaValleePoussinKernel_neg, neg_sub]
            have hsin_lb := sin_sub_div_two_le (by dsimp [p₃] at hφ; linarith [hφ.1]) hφ.2 hθ
            have hsu : 0 < Real.sin ((φ - t) / 2) :=
              Real.sin_pos_of_pos_of_lt_pi (by dsimp [p₃] at hφ; linarith [hφ.1])
                (by linarith [hφ.2])
            refine ((dvp_tail_bounds hm (hsu.trans_le hsin_lb).ne').1).trans ?_
            refine (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hsu.le hsin_lb 2) hm_pos.le)).trans_eq ?_
            dsimp [t]; field_simp [hm_pos.ne']
      rw [intervalIntegral.integral_const_mul,
        integral_inv_sin_sq_shift (by dsimp [p₃]; linarith) hp₃_pi (by linarith [Real.pi_pos]),
        show (p₃ - t) / 2 = t by dsimp [p₃]; ring] at hle
      have hcot_t := hcot_ub ht_pos (by linarith [Real.pi_gt_three])
      have hcot_pi : 0 ≤ Real.cos ((Real.pi - t) / 2) / Real.sin ((Real.pi - t) / 2) :=
        div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith⟩)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three]) (by linarith)).le
      have hsub : Real.cos t / Real.sin t -
          Real.cos ((Real.pi - t) / 2) / Real.sin ((Real.pi - t) / 2) ≤ t⁻¹ := by linarith
      exact hle.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsub two_pos.le) ht_pos.le).trans_eq
        (by field_simp [ht_pos.ne']))
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := p₁)
      (c := Real.pi) ((continuous_dvpSup m t).intervalIntegrable (μ := volume) _ _)
      ((continuous_dvpSup m t).intervalIntegrable (μ := volume) _ _)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (a := p₁) (b := p₂)
      (c := Real.pi) ((continuous_dvpSup m t).intervalIntegrable (μ := volume) _ _)
      ((continuous_dvpSup m t).intervalIntegrable (μ := volume) _ _)
    have hsp3 := intervalIntegral.integral_add_adjacent_intervals (a := p₂) (b := p₃)
      (c := Real.pi) ((continuous_dvpSup m t).intervalIntegrable (μ := volume) _ _)
      ((continuous_dvpSup m t).intervalIntegrable (μ := volume) _ _)
    linarith [Real.pi_gt_d4]

/-! ### 4. Iterated Torus Averages and Product de la Vallée Poussin Oscillation -/

/-- Iterated normalized integral $\frac{1}{(2\pi)^s} \int_{[0, 2\pi]^s} G(\varphi)\,d\varphi$
over $s$ angular coordinates. -/
def torusAvg : (s : ℕ) → ((Fin s → ℝ) → ℝ) → ℝ
  | 0, G => G Fin.elim0
  | s + 1, G => (2 * Real.pi)⁻¹ *
      ∫ φ₀ in (0 : ℝ)..(2 * Real.pi), torusAvg s (fun φ ↦ G (Fin.cons φ₀ φ))

@[simp]
theorem torusAvg_zero (G : (Fin 0 → ℝ) → ℝ) : torusAvg 0 G = G Fin.elim0 := by
  rfl

theorem torusAvg_succ (s : ℕ) (G : (Fin (s + 1) → ℝ) → ℝ) :
    torusAvg (s + 1) G = (2 * Real.pi)⁻¹ *
      ∫ φ₀ in (0 : ℝ)..(2 * Real.pi), torusAvg s (fun φ ↦ G (Fin.cons φ₀ φ)) := by
  rfl

private lemma continuous_finCons {s : ℕ} :
    Continuous (fun p : ℝ × (Fin s → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (s + 1) → ℝ)) :=
  continuous_pi fun r ↦
    Fin.cases continuous_fst (fun q ↦ (continuous_apply q).comp continuous_snd) r

/-- Parametric continuity of `PaperLib.Quadrature.torusAvg` for jointly continuous
integrands. -/
theorem continuous_torusAvg_uncurry {X : Type*} [TopologicalSpace X] (s : ℕ)
    {H : X → (Fin s → ℝ) → ℝ} (hH : Continuous (Function.uncurry H)) :
    Continuous (fun x ↦ torusAvg s (H x)) := by
  induction s generalizing X with
  | zero =>
    change Continuous (fun x ↦ Function.uncurry H (x, Fin.elim0))
    exact hH.comp (continuous_id.prodMk continuous_const)
  | succ s ih =>
    simp only [torusAvg_succ]
    have hH' : Continuous (Function.uncurry fun (p : X × ℝ) (φ : Fin s → ℝ) ↦
        H p.1 (Fin.cons p.2 φ)) :=
      hH.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_finCons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (ih hH') 0
        (2 * Real.pi))

private lemma continuous_slice_torusAvg {s : ℕ} {G : (Fin (s + 1) → ℝ) → ℝ} (hG : Continuous G) :
    Continuous (fun φ₀ : ℝ ↦ torusAvg s (fun φ ↦ G (Fin.cons φ₀ φ))) :=
  continuous_torusAvg_uncurry s (hG.comp continuous_finCons)

/-- Linearity of `PaperLib.Quadrature.torusAvg` under subtraction of continuous functions. -/
theorem torusAvg_sub (s : ℕ) {G₁ G₂ : (Fin s → ℝ) → ℝ}
    (hG₁ : Continuous G₁) (hG₂ : Continuous G₂) :
    torusAvg s (fun φ ↦ G₁ φ - G₂ φ) = torusAvg s G₁ - torusAvg s G₂ := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [torusAvg_succ, torusAvg_succ, torusAvg_succ]
    have hsub : (fun φ₀ ↦ torusAvg s (fun φ ↦ G₁ (Fin.cons φ₀ φ) - G₂ (Fin.cons φ₀ φ))) =
        fun φ₀ ↦ torusAvg s (fun φ ↦ G₁ (Fin.cons φ₀ φ)) -
          torusAvg s (fun φ ↦ G₂ (Fin.cons φ₀ φ)) := funext fun φ₀ ↦
      ih (hG₁.comp (continuous_finCons.comp (continuous_const.prodMk continuous_id)))
        (hG₂.comp (continuous_finCons.comp (continuous_const.prodMk continuous_id)))
    rw [hsub, intervalIntegral.integral_sub
      ((continuous_slice_torusAvg hG₁).intervalIntegrable (μ := volume) _ _)
      ((continuous_slice_torusAvg hG₂).intervalIntegrable (μ := volume) _ _), mul_sub]

/-- Scalar homogeneity of `PaperLib.Quadrature.torusAvg`. -/
theorem torusAvg_const_mul (s : ℕ) (c : ℝ) {G : (Fin s → ℝ) → ℝ} :
    torusAvg s (fun φ ↦ c * G φ) = c * torusAvg s G := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [torusAvg_succ, torusAvg_succ]; simp_rw [ih, intervalIntegral.integral_const_mul]; ring

/-- Monotonicity of `PaperLib.Quadrature.torusAvg` on continuous functions. -/
theorem torusAvg_mono (s : ℕ) {G₁ G₂ : (Fin s → ℝ) → ℝ}
    (hG₁ : Continuous G₁) (hG₂ : Continuous G₂) (hle : ∀ φ, G₁ φ ≤ G₂ φ) :
    torusAvg s G₁ ≤ torusAvg s G₂ := by
  induction s with
  | zero => exact hle Fin.elim0
  | succ s ih =>
    rw [torusAvg_succ, torusAvg_succ]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by positivity)
      ((continuous_slice_torusAvg hG₁).intervalIntegrable (μ := volume) _ _)
      ((continuous_slice_torusAvg hG₂).intervalIntegrable (μ := volume) _ _) fun φ₀ _ ↦ ?_)
      (by positivity)
    exact ih (hG₁.comp (continuous_finCons.comp (continuous_const.prodMk continuous_id)))
      (hG₂.comp (continuous_finCons.comp (continuous_const.prodMk continuous_id)))
      (fun φ ↦ hle (Fin.cons φ₀ φ))

/-- Triangle inequality $|\mathrm{torusAvg}\;s\;G| \le \mathrm{torusAvg}\;s\;|G|$ for continuous
$G$. -/
theorem abs_torusAvg_le (s : ℕ) {G : (Fin s → ℝ) → ℝ} (hG : Continuous G) :
    |torusAvg s G| ≤ torusAvg s (fun φ ↦ |G φ|) := by
  refine abs_le.mpr ⟨?_, torusAvg_mono s hG hG.abs fun φ ↦ le_abs_self (G φ)⟩
  rw [show -torusAvg s (fun φ ↦ |G φ|) = torusAvg s (fun φ ↦ -|G φ|) by
    simpa using (torusAvg_const_mul s (-1) (G := fun φ ↦ |G φ|)).symm]
  exact torusAvg_mono s hG.abs.neg hG fun φ ↦ neg_abs_le (G φ)

private lemma torusAvg_finset_sum {ι : Type*} (t : Finset ι) (s : ℕ)
    {G : ι → (Fin s → ℝ) → ℝ} (hG : ∀ i, Continuous (G i)) :
    torusAvg s (fun φ ↦ ∑ i ∈ t, G i φ) = ∑ i ∈ t, torusAvg s (G i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using torusAvg_const_mul s 0 (G := fun _ ↦ (0 : ℝ))
  | insert i t hi ih =>
    have hsum_cont : Continuous (fun φ ↦ ∑ j ∈ t, G j φ) := by fun_prop
    have hadd : torusAvg s (fun φ ↦ G i φ + ∑ j ∈ t, G j φ) =
        torusAvg s (G i) + torusAvg s (fun φ ↦ ∑ j ∈ t, G j φ) := by
      have hs := torusAvg_sub s (hG i) hsum_cont.neg
      have hn : torusAvg s (fun φ ↦ -∑ j ∈ t, G j φ) = -torusAvg s (fun φ ↦ ∑ j ∈ t, G j φ) := by
        simpa using torusAvg_const_mul s (-1) (G := fun φ ↦ ∑ j ∈ t, G j φ)
      have heq : (fun φ ↦ G i φ - (-fun φ ↦ ∑ j ∈ t, G j φ) φ) =
          fun φ ↦ G i φ + ∑ j ∈ t, G j φ := funext fun φ ↦ sub_neg_eq_add _ _
      change _ = torusAvg s (G i) - torusAvg s (fun φ ↦ -∑ j ∈ t, G j φ) at hs
      rw [heq, hn] at hs; linarith
    rw [show (fun φ ↦ ∑ j ∈ insert i t, G j φ) = fun φ ↦ G i φ + ∑ j ∈ t, G j φ from
      funext fun _ ↦ Finset.sum_insert hi, hadd, ih, Finset.sum_insert hi]

private lemma torusAvg_prod (s : ℕ) {g : Fin s → ℝ → ℝ} :
    torusAvg s (fun φ ↦ ∏ r : Fin s, g r (φ r)) =
      ∏ r : Fin s, ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g r t) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [torusAvg_succ, Fin.prod_univ_succ]
    have hstep : (fun φ₀ : ℝ ↦
        torusAvg s (fun φ ↦ ∏ r : Fin (s + 1), g r ((Fin.cons φ₀ φ : Fin (s + 1) → ℝ) r))) =
        fun φ₀ ↦ g 0 φ₀ * ∏ r : Fin s,
          ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g r.succ t) := by
      ext φ₀; simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [torusAvg_const_mul, ih]
    rw [hstep, intervalIntegral.integral_mul_const, ← mul_assoc]

/-- Coordinatewise $s$-variable reproducing property of the product de la Vallée Poussin kernel. -/
theorem torusAvg_reproducing {s m : ℕ} (hm : 1 ≤ m) {g : (Fin s → ℝ) → ℝ}
    (hg : Continuous g)
    (htrig : ∀ (r : Fin s) (φ : Fin s → ℝ),
      Complex.IsTrigPolyDegLE m (fun t ↦ (g (Function.update φ r t) : ℂ)))
    (θ : Fin s → ℝ) :
    torusAvg s (fun φ ↦ g φ * ∏ r : Fin s, deLaValleePoussinKernel m (θ r - φ r)) = g θ := by
  induction s with
  | zero =>
    simp only [torusAvg_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact congrArg g (Subsingleton.elim Fin.elim0 θ)
  | succ s ih =>
    rw [torusAvg_succ]
    have hinner : ∀ φ₀ : ℝ,
        torusAvg s (fun φ ↦ g (Fin.cons φ₀ φ) *
          ∏ r : Fin (s + 1),
            deLaValleePoussinKernel m (θ r - (Fin.cons φ₀ φ : Fin (s + 1) → ℝ) r)) =
          g (Fin.cons φ₀ (fun r ↦ θ r.succ)) * deLaValleePoussinKernel m (θ 0 - φ₀) := by
      intro φ₀
      have heq : (fun φ : Fin s → ℝ ↦ g (Fin.cons φ₀ φ) *
          ∏ r : Fin (s + 1),
            deLaValleePoussinKernel m (θ r - (Fin.cons φ₀ φ : Fin (s + 1) → ℝ) r)) =
          fun φ ↦ deLaValleePoussinKernel m (θ 0 - φ₀) *
            (g (Fin.cons φ₀ φ) * ∏ r : Fin s, deLaValleePoussinKernel m (θ r.succ - φ r)) := by
        ext φ; rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; ring
      have hg_slice : Continuous (fun φ : Fin s → ℝ ↦ g (Fin.cons φ₀ φ)) :=
        hg.comp (continuous_finCons.comp (continuous_const.prodMk continuous_id))
      rw [heq, torusAvg_const_mul, ih hg_slice (fun r ψ ↦ ?_) (fun r ↦ θ r.succ), mul_comm]
      refine (htrig r.succ (Fin.cons φ₀ ψ)).congr fun t ↦ ?_
      congr 2; ext q; refine Fin.cases ?_ (fun q' ↦ ?_) q
      · simp [Function.update_of_ne (Fin.succ_ne_zero r).symm]
      · by_cases hq : q' = r
        · subst hq; simp
        · simp [hq, Fin.succ_inj.ne.mpr hq]
    simp_rw [hinner]
    have h0 : Complex.IsTrigPolyDegLE m (fun t ↦ (g (Fin.cons t (fun r ↦ θ r.succ)) : ℂ)) :=
      (htrig 0 θ).congr fun t ↦ by congr 2; ext q; exact Fin.cases (by simp) (fun _ ↦ by simp) q
    rw [reproducing_deLaValleePoussinKernel hm h0 (θ 0)]
    congr 1; ext q; exact Fin.cases rfl (fun _ ↦ rfl) q

/-- Fubini interchange between `Quadrature.sphereProbMeasure` and `PaperLib.Quadrature.torusAvg`
for jointly continuous integrands $H \colon S^d \times \mathbb{R}^s \to \mathbb{R}$. -/
theorem integral_torusAvg_comm {d s : ℕ} {H : UnitSphere d × (Fin s → ℝ) → ℝ}
    (hH : Continuous H) :
    (∫ x, torusAvg s (fun φ ↦ H (x, φ)) ∂(sphereProbMeasure d)) =
      torusAvg s (fun φ ↦ ∫ x, H (x, φ) ∂(sphereProbMeasure d)) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [torusAvg_succ]
    let K : UnitSphere d → ℝ → ℝ := fun x φ₀ ↦ torusAvg s (fun φ ↦ H (x, Fin.cons φ₀ φ))
    have hK_cont : Continuous (Function.uncurry K) :=
      continuous_torusAvg_uncurry s
        (H := fun (p : UnitSphere d × ℝ) (φ : Fin s → ℝ) ↦ H (p.1, Fin.cons p.2 φ))
        (hH.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_finCons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
    rw [integral_const_mul]; congr 1
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    let ν := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have : Fact (volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) < ⊤) := ⟨measure_Ioc_lt_top⟩
    have : IsFiniteMeasure ν := inferInstance
    obtain ⟨B, hB⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)))
      |>.exists_bound_of_continuousOn hK_cont.continuousOn
    have hint_prod : Integrable (Function.uncurry K) ((sphereProbMeasure d).prod ν) := by
      refine Integrable.of_bound hK_cont.aestronglyMeasurable B ?_
      exact ((MeasureTheory.measurePreserving_snd
        (μ := sphereProbMeasure d) (ν := ν)).quasiMeasurePreserving.ae
        (ae_restrict_mem measurableSet_Ioc)).mono fun p hp ↦
          hB p ⟨Set.mem_univ p.1, Set.Ioc_subset_Icc_self hp⟩
    change (∫ x, ∫ φ₀, K x φ₀ ∂ν ∂(sphereProbMeasure d)) =
      ∫ φ₀, torusAvg s (fun φ ↦ ∫ x, H (x, Fin.cons φ₀ φ) ∂(sphereProbMeasure d)) ∂ν
    rw [MeasureTheory.integral_integral_swap hint_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ₀ ↦ ?_)
    have hslice : Continuous (fun p : UnitSphere d × (Fin s → ℝ) ↦ H (p.1, Fin.cons φ₀ p.2)) :=
      hH.comp (continuous_fst.prodMk
        (continuous_finCons.comp (continuous_const.prodMk continuous_snd)))
    exact ih hslice

/-- Majorant for the $s$-fold product de la Vallée Poussin shifted oscillation:
$\sum_{r < s} \prod_{q < s} \bigl(\text{if } q = r \text{ then } \Phi_{m,\eta}(\varphi_q)
\text{ else } \sup_{\theta \in [-\eta, \eta]} |V_m(\theta - \varphi_q)|\bigr)$. -/
def prodDvpOsc (s m : ℕ) (η : ℝ) (φ : Fin s → ℝ) : ℝ :=
  ∑ r : Fin s, ∏ q : Fin s,
    if q = r then deLaValleePoussinOsc m η (φ q)
    else sSup ((fun θ ↦ |deLaValleePoussinKernel m (θ - φ q)|) '' Set.Icc (-η) η)

theorem prodDvpOsc_def (s m : ℕ) (η : ℝ) (φ : Fin s → ℝ) :
    prodDvpOsc s m η φ =
      ∑ r : Fin s, ∏ q : Fin s,
        if q = r then deLaValleePoussinOsc m η (φ q)
        else sSup ((fun θ ↦ |deLaValleePoussinKernel m (θ - φ q)|) '' Set.Icc (-η) η) := by
  rfl

private lemma continuous_finset_sum_fun {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_fun {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a u ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `PaperLib.Quadrature.prodDvpOsc`. -/
theorem continuous_prodDvpOsc (s m : ℕ) (η : ℝ) :
    Continuous (prodDvpOsc s m η) := by
  by_cases hη : 0 ≤ η
  · rw [funext (prodDvpOsc_def s m η)]
    have hcont_osc : Continuous (deLaValleePoussinOsc m η) := continuous_deLaValleePoussinOsc hη
    have hcont_sup : Continuous (dvpSup m η) := continuous_dvpSup m η
    have hterm : ∀ (r q : Fin s), Continuous (fun φ : Fin s → ℝ ↦
        if q = r then deLaValleePoussinOsc m η (φ q) else dvpSup m η (φ q)) := by
      intro r q; by_cases hqr : q = r
      · simp only [hqr, ↓reduceIte]; exact hcont_osc.comp (continuous_apply r)
      · simp only [hqr, ↓reduceIte]; exact hcont_sup.comp (continuous_apply q)
    change Continuous (fun φ : Fin s → ℝ ↦ ∑ r : Fin s, ∏ q : Fin s,
      if q = r then deLaValleePoussinOsc m η (φ q) else dvpSup m η (φ q))
    exact continuous_finset_sum_fun Finset.univ fun r _ ↦
      continuous_finset_prod_fun Finset.univ fun q _ ↦ hterm r q
  · have hzero : prodDvpOsc s m η = fun _ ↦ 0 := funext fun φ ↦ by
      rw [prodDvpOsc_def]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ r)]
      simp [deLaValleePoussinOsc_def, Set.Icc_eq_empty (show ¬ -η ≤ η by linarith)]
    rw [hzero]; exact continuous_const

private lemma finset_prod_le_prod_nonneg {ι : Type*} (S : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ S, 0 ≤ f i) (hfg : ∀ i ∈ S, f i ≤ g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a u))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a u)).trans (hfg a (Finset.mem_insert_self a u)))

/-- Pointwise telescoping bound for the $s$-fold product de la Vallée Poussin difference when
$\theta_r \in [-\eta, \eta]$ for all $r < s$. -/
theorem abs_prod_dvp_sub_le {s m : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {θ φ : Fin s → ℝ} (hθ : ∀ r : Fin s, θ r ∈ Set.Icc (-η) η) :
    |(∏ r : Fin s, deLaValleePoussinKernel m (θ r - φ r)) -
        ∏ r : Fin s, deLaValleePoussinKernel m (-φ r)| ≤
      prodDvpOsc s m η φ := by
  induction s with
  | zero => simp [prodDvpOsc_def]
  | succ s ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, prodDvpOsc_def, Fin.sum_univ_succ]
    have hA'_le : |∏ r : Fin s, deLaValleePoussinKernel m (θ r.succ - φ r.succ)| ≤
        ∏ r : Fin s, dvpSup m η (φ r.succ) := by
      rw [Finset.abs_prod]
      exact finset_prod_le_prod_nonneg Finset.univ (fun _ _ ↦ abs_nonneg _)
        fun r _ ↦ le_dvpSup (hθ r.succ)
    have hB0_le : |deLaValleePoussinKernel m (-φ 0)| ≤ dvpSup m η (φ 0) := by
      simpa using le_dvpSup (m := m) (φ := φ 0) (θ := 0) ⟨by linarith, hη⟩
    have htelesc : |deLaValleePoussinKernel m (θ 0 - φ 0) *
          (∏ r : Fin s, deLaValleePoussinKernel m (θ r.succ - φ r.succ)) -
        deLaValleePoussinKernel m (-φ 0) *
          (∏ r : Fin s, deLaValleePoussinKernel m (-φ r.succ))| ≤
        |deLaValleePoussinKernel m (θ 0 - φ 0) - deLaValleePoussinKernel m (-φ 0)| *
          |∏ r : Fin s, deLaValleePoussinKernel m (θ r.succ - φ r.succ)| +
        |deLaValleePoussinKernel m (-φ 0)| *
          |(∏ r : Fin s, deLaValleePoussinKernel m (θ r.succ - φ r.succ)) -
            ∏ r : Fin s, deLaValleePoussinKernel m (-φ r.succ)| := by
      set A₀ := deLaValleePoussinKernel m (θ 0 - φ 0)
      set B₀ := deLaValleePoussinKernel m (-φ 0)
      set A' := ∏ r : Fin s, deLaValleePoussinKernel m (θ r.succ - φ r.succ)
      set B' := ∏ r : Fin s, deLaValleePoussinKernel m (-φ r.succ)
      rw [show A₀ * A' - B₀ * B' = (A₀ - B₀) * A' + B₀ * (A' - B') by ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have hterm0 : (∏ q : Fin (s + 1),
        if q = 0 then deLaValleePoussinOsc m η (φ q) else dvpSup m η (φ q)) =
        deLaValleePoussinOsc m η (φ 0) * ∏ r : Fin s, dvpSup m η (φ r.succ) := by
      rw [Fin.prod_univ_succ]; simp [Fin.succ_ne_zero]
    have hterm_succ : (∑ r : Fin s, ∏ q : Fin (s + 1),
        if q = r.succ then deLaValleePoussinOsc m η (φ q) else dvpSup m η (φ q)) =
        dvpSup m η (φ 0) * prodDvpOsc s m η (fun r ↦ φ r.succ) := by
      rw [prodDvpOsc_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fin.prod_univ_succ, ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero r)]
      congr 1; exact Finset.prod_congr rfl fun q _ ↦ by simp [Fin.succ_inj]; rfl
    change _ ≤ (∏ q : Fin (s + 1), if q = 0 then deLaValleePoussinOsc m η (φ q)
        else dvpSup m η (φ q)) +
      ∑ r : Fin s, ∏ q : Fin (s + 1),
        if q = r.succ then deLaValleePoussinOsc m η (φ q) else dvpSup m η (φ q)
    rw [hterm0, hterm_succ]
    exact htelesc.trans (add_le_add
      (mul_le_mul (le_deLaValleePoussinOsc (hθ 0)) hA'_le (abs_nonneg _)
        (deLaValleePoussinOsc_nonneg hη (φ 0)))
      (mul_le_mul hB0_le (ih fun r ↦ hθ r.succ) (abs_nonneg _) (dvpSup_nonneg hη (φ 0))))

/-- Torus average bound
$\mathrm{torusAvg}\;s\;(\mathrm{prodDvpOsc}\;s\;m\;\eta) \le s \cdot 3^{s - 1} \cdot (220 m \eta)$
for $m \ge 1$ and $0 \le \eta \le m^{-1}$. -/
theorem torusAvg_prodDvpOsc_le {s m : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (hη0 : 0 ≤ η) (hη_le : η ≤ (m : ℝ)⁻¹) :
    torusAvg s (prodDvpOsc s m η) ≤
      (s : ℝ) * (3 : ℝ) ^ (s - 1) * (220 * (m : ℝ) * η) := by
  have hcont_osc : Continuous (deLaValleePoussinOsc m η) := continuous_deLaValleePoussinOsc hη0
  have hcont_sup : Continuous (dvpSup m η) := continuous_dvpSup m η
  have hI_osc := integral_deLaValleePoussinOsc_le hm hη0 hη_le
  have hI_sup_le := integral_dvpSup_le_three hm hη0 hη_le
  have hI_sup_nn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), dvpSup m η t :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by positivity) fun t _ ↦ dvpSup_nonneg hη0 t)
  have hfactor : ∀ (r q : Fin s), Continuous (fun φ : Fin s → ℝ ↦
      if q = r then deLaValleePoussinOsc m η (φ q) else dvpSup m η (φ q)) := by
    intro r q; by_cases hqr : q = r
    · simp only [hqr, ↓reduceIte]; exact hcont_osc.comp (continuous_apply r)
    · simp only [hqr, ↓reduceIte]; exact hcont_sup.comp (continuous_apply q)
  rw [funext (prodDvpOsc_def s m η),
    torusAvg_finset_sum Finset.univ s (fun r ↦ by
      change Continuous (fun φ : Fin s → ℝ ↦ ∏ q : Fin s,
        if q = r then deLaValleePoussinOsc m η (φ q) else dvpSup m η (φ q))
      exact continuous_finset_prod_fun Finset.univ fun q _ ↦ hfactor r q)]
  calc (∑ r : Fin s, torusAvg s (fun φ ↦ ∏ q : Fin s,
        if q = r then deLaValleePoussinOsc m η (φ q) else dvpSup m η (φ q)))
      ≤ ∑ _r : Fin s, (3 : ℝ) ^ (s - 1) * (220 * (m : ℝ) * η) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [torusAvg_prod s (g := fun q t ↦
          if q = r then deLaValleePoussinOsc m η t else dvpSup m η t),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        simp only [↓reduceIte]
        have herase : (∏ q ∈ Finset.univ.erase r, ((2 * Real.pi)⁻¹ *
            ∫ t in (0 : ℝ)..(2 * Real.pi),
              if q = r then deLaValleePoussinOsc m η t else dvpSup m η t)) ≤
            (3 : ℝ) ^ (s - 1) :=
          (finset_prod_le_prod_nonneg (Finset.univ.erase r)
            (fun q hq ↦ by
              simp only [(Finset.mem_erase.mp hq).1, ↓reduceIte]; exact hI_sup_nn)
            (fun q hq ↦ by
              simp only [(Finset.mem_erase.mp hq).1, ↓reduceIte]; exact hI_sup_le)).trans_eq
            (by simp [Finset.card_erase_of_mem (Finset.mem_univ r)])
        have hp := mul_le_mul hI_osc herase (Finset.prod_nonneg fun q hq ↦ by
          simp only [(Finset.mem_erase.mp hq).1, ↓reduceIte]; exact hI_sup_nn) (by positivity)
        linarith
    _ = (s : ℝ) * (3 : ℝ) ^ (s - 1) * (220 * (m : ℝ) * η) := by simp; ring

end PaperLib.Quadrature

end
