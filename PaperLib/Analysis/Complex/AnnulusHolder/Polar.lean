module

public import PaperLib.Analysis.Complex.AnnulusHolder.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Annular Quasiconvexity and Polar-Wirtinger Differential Expansions

This module establishes the annular mean-value inequality (`1 + π / 2` path-length ratio),
lower-order Hölder bounds on open annuli and convex domains, smooth coefficient expansions of
iterated polar derivatives in terms of iterated Wirtinger derivatives, and algebraic rules and
higher-order commutativity for polar differential operators.

## Main declarations

* `Complex.norm_fderiv_le_wirtinger`, `Complex.norm_sub_le_openAnnulus_of_fderiv`,
  `Complex.norm_sub_le_rpow_of_lipschitz`: Fréchet-Wirtinger norm bound, annular mean-value
  inequality, and Lipschitz-to-Hölder conversion.
* `Complex.domainHolderSeminorm_iteratedWirtinger_lt_le_openAnnulus`,
  `Complex.domainHolderSeminorm_iteratedWirtinger_lt_le_convex`: lower-order Hölder bounds on
  open annuli and bounded convex domains.
* `Complex.exists_iteratedPolar_eq_sum_iteratedWirtinger`, `Complex.contDiffOn_iteratedPolar`,
  `Complex.iteratedPolar_succ_right`: polar-to-Wirtinger differential expansion, regularity, and
  mixed-partial commutativity.
* `Complex.polarAngularDeriv_add`, `Complex.polarAngularDeriv_const_mul`,
  `Complex.polarAngularDeriv_mul`, `Complex.polarAngularDeriv_conj`, `Complex.polarRadialDeriv_add`,
  `Complex.polarRadialDeriv_const_mul`, `Complex.polarRadialDeriv_mul`,
  `Complex.polarRadialDeriv_conj`: algebraic derivative rules for polar operators.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ComplexConjugate Finset Real

namespace Complex

/-! ### 1. Annular Quasiconvexity and Lower-Order Hölder Bounds -/

/-- The norm of the real Fréchet derivative of `f : ℂ → ℂ` is controlled by its Wirtinger
partials: `‖fderiv ℝ f z‖ ≤ ‖∂f(z)‖ + ‖∂̄f(z)‖`. -/
theorem norm_fderiv_le_wirtinger (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ ≤ ‖wirtingerPartial f z‖ + ‖wirtingerConjPartial f z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    fun v ↦ ?_
  have hdec : fderiv ℝ f z v =
      v * wirtingerPartial f z + conj v * wirtingerConjPartial f z := by
    have h1 := TauCeti.wirtingerDeriv_add_conjWirtingerDeriv f z v
    have h2 : TauCeti.wirtingerDeriv f z v = v * wirtingerPartial f z := by
      rw [wirtingerPartial_apply, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have h3 : TauCeti.conjWirtingerDeriv f z v = conj v * wirtingerConjPartial f z := by
      rw [wirtingerConjPartial_apply, ← smul_eq_mul, ← map_smulₛₗ, smul_eq_mul, mul_one]
    rw [← h1, h2, h3]
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]
  linarith

/-- For any two unit-modulus complex numbers `u, v`, `‖v - u‖ = 2 * |sin (arg (v / u) / 2)|` and
hence `|arg (v / u)| ≤ (π / 2) * ‖v - u‖`. -/
private lemma abs_arg_div_le_mul_norm_sub {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |Complex.arg (v / u)| ≤ (Real.pi / 2) * ‖v - u‖ := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  set θ : ℝ := Complex.arg (v / u)
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc (v / u)
  have hnorm_div : ‖v / u‖ = 1 := by rw [norm_div, hu, hv, div_one]
  have hdiv_eq : v / u = Complex.exp (θ * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (v / u)
    rw [hnorm_div, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hsub_norm : ‖v - u‖ = ‖Complex.exp (θ * Complex.I) - 1‖ := by
    have : v - u = u * (v / u - 1) := by field_simp [hu0]
    rw [this, norm_mul, hu, one_mul, hdiv_eq]
  have hsin_eq : ‖Complex.exp (θ * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    set φ : ℝ := θ / 2
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
        Complex.exp ((φ : ℂ) * Complex.I) *
          (Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp (-(φ : ℂ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : (φ : ℂ) * Complex.I + (φ : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by
        simp only [φ]; push_cast; ring
      have h2 : (φ : ℂ) * Complex.I + -((φ : ℂ) * Complex.I) = 0 := by ring
      rw [h1, show (φ : ℂ) * Complex.I + -(φ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
    rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hdiff : Complex.exp ((φ : ℂ) * Complex.I) -
        Complex.exp (-(φ : ℂ) * Complex.I) = 2 * Complex.I * Real.sin φ := by
      rw [Complex.exp_mul_I, show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    rw [hdiff, norm_mul, norm_mul, norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hhalf_le : |θ| / 2 ≤ Real.pi / 2 := by
    have : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ_mem.1.le, hθ_mem.2⟩
    linarith
  have hsin_ge : 2 / Real.pi * (|θ| / 2) ≤ Real.sin (|θ| / 2) :=
    Real.mul_le_sin (by positivity) hhalf_le
  have habs_sin : Real.sin (|θ| / 2) = |Real.sin (θ / 2)| := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [hθ_mem.2]))]
    · rw [abs_of_nonpos h, show -θ / 2 = -(θ / 2) by ring, Real.sin_neg,
        abs_of_nonpos (by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(θ / 2)) (by linarith)
            (by linarith [hθ_mem.1])
          rw [Real.sin_neg] at this; linarith)]
  rw [hsub_norm, hsin_eq, ← habs_sin]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : Real.pi * (2 / Real.pi * (|θ| / 2)) ≤ Real.pi * Real.sin (|θ| / 2) :=
    mul_le_mul_of_nonneg_left hsin_ge hpi.le
  have hsimpl : Real.pi * (2 / Real.pi * (|θ| / 2)) = |θ| := by field_simp [hpi.ne']
  linarith

/-- **Annular mean-value inequality**: on any open annulus `openAnnulus r R` (`0 ≤ r`), every
`DifferentiableOn ℝ f (openAnnulus r R)` with `‖fderiv ℝ f z‖ ≤ M` satisfies
`‖f z - f w‖ ≤ (1 + π / 2) * M * ‖z - w‖` for all `z, w ∈ openAnnulus r R`. -/
theorem norm_sub_le_openAnnulus_of_fderiv {r R M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℝ f (openAnnulus r R))
    (hderiv : ∀ z ∈ openAnnulus r R, ‖fderiv ℝ f z‖ ≤ M)
    {z w : ℂ} (hz : z ∈ openAnnulus r R) (hw : w ∈ openAnnulus r R) :
    ‖f z - f w‖ ≤ (1 + Real.pi / 2) * M * ‖z - w‖ := by
  suffices hmain : ∀ a ∈ openAnnulus r R, ∀ b ∈ openAnnulus r R, ‖a‖ ≤ ‖b‖ →
      ‖f b - f a‖ ≤ (1 + Real.pi / 2) * M * ‖b - a‖ by
    rcases le_total ‖z‖ ‖w‖ with hle | hle
    · rw [norm_sub_rev (f z) (f w), norm_sub_rev z w]; exact hmain z hz w hw hle
    · exact hmain w hw z hz hle
  intro a ha b hb hab
  have ha0 : a ≠ 0 := ne_zero_of_mem_openAnnulus hr ha
  have hb0 : b ≠ 0 := ne_zero_of_mem_openAnnulus hr hb
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  set u : ℂ := a / (‖a‖ : ℂ)
  set v : ℂ := b / (‖b‖ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, ha_pos.ne']
  have hv : ‖v‖ = 1 := by simp [v, hb_pos.ne']
  set c : ℂ := (‖a‖ : ℂ) * v
  have hc_norm : ‖c‖ = ‖a‖ := by simp [c, hv]
  have hofReal_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := fun t ↦
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  -- Radial segment `c → b`
  have hrad : ‖f b - f c‖ ≤ M * (‖b‖ - ‖a‖) := by
    let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * v
    have hγ_mem : ∀ t ∈ Set.Icc ‖a‖ ‖b‖, γ t ∈ openAnnulus r R := by
      intro t ht
      rw [mem_openAnnulus]
      have hnt : ‖γ t‖ = t := by
        simp [γ, hv, abs_of_nonneg (ha_pos.le.trans ht.1)]
      rw [hnt]
      exact ⟨(mem_openAnnulus.mp ha).1.trans_le ht.1, ht.2.trans_lt (mem_openAnnulus.mp hb).2⟩
    have hcomp_at : ∀ t ∈ Set.Icc ‖a‖ ‖b‖,
        HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) v) t := fun t ht ↦ by
      have hf_at : DifferentiableAt ℝ f (γ t) :=
        hf.differentiableAt ((isOpen_openAnnulus r R).mem_nhds (hγ_mem t ht))
      have hγ_deriv : HasDerivAt γ v t := by
        simpa using (hofReal_deriv t).mul_const v
      exact hf_at.hasFDerivAt.comp_hasDerivAt t hγ_deriv
    have hcomp_bound : ∀ t ∈ Set.Icc ‖a‖ ‖b‖, ‖fderiv ℝ f (γ t) v‖ ≤ M := fun t ht ↦ by
      calc ‖fderiv ℝ f (γ t) v‖ ≤ ‖fderiv ℝ f (γ t)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * 1 := by
          rw [hv]; exact mul_le_mul_of_nonneg_right (hderiv _ (hγ_mem t ht)) zero_le_one
        _ = M := mul_one M
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc ‖a‖ ‖b‖)
      (fun t ht ↦ (hcomp_at t ht).differentiableAt)
      (fun t ht ↦ by rw [(hcomp_at t ht).deriv]; exact hcomp_bound t ht)
      (convex_Icc ‖a‖ ‖b‖) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    have hγa : γ ‖a‖ = c := rfl
    have hγb : γ ‖b‖ = b := by
      simp [γ, v, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb_pos.ne')]
    have hdist : ‖‖b‖ - ‖a‖‖ = ‖b‖ - ‖a‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
    simpa [Function.comp, hγa, hγb, hdist] using hmv
  -- Circular arc `a → c`
  have harc : ‖f c - f a‖ ≤ M * ‖a‖ * |Complex.arg (v / u)| := by
    set θ : ℝ := Complex.arg (v / u)
    let γ : ℝ → ℂ := fun t ↦ a * Complex.exp ((t : ℂ) * Complex.I)
    have hγ_norm : ∀ t : ℝ, ‖γ t‖ = ‖a‖ := fun t ↦ by
      simp [γ, Complex.norm_exp_ofReal_mul_I]
    have hγ_mem : ∀ t : ℝ, γ t ∈ openAnnulus r R := fun t ↦ by
      rw [mem_openAnnulus, hγ_norm]; exact mem_openAnnulus.mp ha
    have hγ_diff : ∀ t : ℝ, HasDerivAt γ (γ t * Complex.I) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
        simpa using (hofReal_deriv t).mul_const Complex.I
      have h2 := h1.cexp.const_mul a
      convert h2 using 1; ring
    have hcomp_at : ∀ t : ℝ, HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) (γ t * Complex.I)) t :=
      fun t ↦ (hf.differentiableAt
        ((isOpen_openAnnulus r R).mem_nhds (hγ_mem t))).hasFDerivAt.comp_hasDerivAt t (hγ_diff t)
    have hbound : ∀ t : ℝ, ‖deriv (f ∘ γ) t‖ ≤ M * ‖a‖ := fun t ↦ by
      rw [(hcomp_at t).deriv]
      calc ‖fderiv ℝ f (γ t) (γ t * Complex.I)‖
          ≤ ‖fderiv ℝ f (γ t)‖ * ‖γ t * Complex.I‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ f (γ t)‖ * ‖a‖ := by rw [norm_mul, hγ_norm, Complex.norm_I, mul_one]
        _ ≤ M * ‖a‖ := mul_le_mul_of_nonneg_right (hderiv _ (hγ_mem t)) ha_pos.le
    have hγ0 : γ 0 = a := by simp [γ]
    have hγθ : γ θ = c := by
      have hu0 : u ≠ 0 := by intro h; simp [h] at hu
      have hdiv_eq : v / u = Complex.exp (θ * Complex.I) := by
        have h := Complex.norm_mul_exp_arg_mul_I (v / u)
        rw [norm_div, hu, hv, div_one, Complex.ofReal_one, one_mul] at h
        exact h.symm
      rw [show γ θ = a * (v / u) from by simp [γ, hdiv_eq]]
      simp only [c, u]
      have ha_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      field_simp [ha0, ha_ne]
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun t _ ↦ (hcomp_at t).differentiableAt) (fun t _ ↦ hbound t) convex_univ
      (Set.mem_univ 0) (Set.mem_univ θ)
    simpa [Function.comp, hγ0, hγθ, Real.norm_eq_abs, mul_assoc] using hmv
  -- Geometric inequality: `‖b‖ - ‖a‖ ≤ ‖b - a‖` and `‖a‖ * ‖v - u‖ ≤ ‖b - a‖`.
  have hdiff_le : ‖b‖ - ‖a‖ ≤ ‖b - a‖ := by
    have := norm_sub_norm_le b a; linarith
  have hu_le : ‖a‖ * ‖v - u‖ ≤ ‖b - a‖ := by
    have hsq : (‖a‖ * ‖v - u‖) ^ 2 ≤ ‖b - a‖ ^ 2 := by
      have ha_eq : a = (‖a‖ : ℂ) * u := by
        simp [u, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha_pos.ne')]
      have hb_eq : b = (‖b‖ : ℂ) * v := by
        simp [v, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb_pos.ne')]
      have hre : ((b - a) * conj (b - a)).re =
          (‖b‖ - ‖a‖) ^ 2 + ‖a‖ * ‖b‖ * ((v - u) * conj (v - u)).re := by
        have huu : u * conj u = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
        have hvv : v * conj v = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; norm_num
        have hcalc : (b - a) * conj (b - a) =
            ((‖b‖ - ‖a‖ : ℝ) : ℂ) ^ 2 +
              ((‖a‖ * ‖b‖ : ℝ) : ℂ) * ((v - u) * conj (v - u)) := by
          conv_lhs => rw [hb_eq, ha_eq]
          simp only [map_sub, map_mul, Complex.conj_ofReal]
          push_cast
          linear_combination ((‖b‖ : ℂ) ^ 2 - (‖a‖ : ℂ) * (‖b‖ : ℂ)) * hvv +
            ((‖a‖ : ℂ) ^ 2 - (‖a‖ : ℂ) * (‖b‖ : ℂ)) * huu
        rw [hcalc, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re,
          Complex.re_ofReal_mul]
      have hnorm_sq : ∀ x : ℂ, ‖x‖ ^ 2 = (x * conj x).re := fun x ↦ by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hnorm_sq (b - a), hre, mul_pow, hnorm_sq (v - u)]
      have hnonneg : 0 ≤ ((v - u) * conj (v - u)).re := by rw [← hnorm_sq]; positivity
      have ha_sq : ‖a‖ ^ 2 ≤ ‖a‖ * ‖b‖ := by nlinarith
      nlinarith [sq_nonneg (‖b‖ - ‖a‖), mul_le_mul_of_nonneg_right ha_sq hnonneg]
    nlinarith [norm_nonneg (b - a), mul_nonneg ha_pos.le (norm_nonneg (v - u))]
  have harg_le := abs_arg_div_le_mul_norm_sub hu hv
  have harc' : ‖f c - f a‖ ≤ (Real.pi / 2) * M * ‖b - a‖ := by
    calc ‖f c - f a‖ ≤ M * ‖a‖ * |Complex.arg (v / u)| := harc
      _ ≤ M * ‖a‖ * ((Real.pi / 2) * ‖v - u‖) :=
        mul_le_mul_of_nonneg_left harg_le (mul_nonneg hM ha_pos.le)
      _ = (Real.pi / 2) * M * (‖a‖ * ‖v - u‖) := by ring
      _ ≤ (Real.pi / 2) * M * ‖b - a‖ :=
        mul_le_mul_of_nonneg_left hu_le (mul_nonneg (by positivity) hM)
  have hrad' : ‖f b - f c‖ ≤ M * ‖b - a‖ :=
    hrad.trans (mul_le_mul_of_nonneg_left hdiff_le hM)
  calc ‖f b - f a‖ = ‖(f b - f c) + (f c - f a)‖ := by ring_nf
    _ ≤ ‖f b - f c‖ + ‖f c - f a‖ := norm_add_le _ _
    _ ≤ M * ‖b - a‖ + (Real.pi / 2) * M * ‖b - a‖ := add_le_add hrad' harc'
    _ = (1 + Real.pi / 2) * M * ‖b - a‖ := by ring

/-- Convert a Lipschitz bound `‖f z - f w‖ ≤ L * ‖z - w‖` on a bounded subset `U ⊆ closedBall 0 R₀`
into an `α`-Hölder bound for any `α ∈ [0, 1]`, with factor `max 1 (2 * R₀)` independent of `α`. -/
theorem norm_sub_le_rpow_of_lipschitz {U : Set ℂ} {R₀ L α : ℝ} (hL : 0 ≤ L)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hU : ∀ z ∈ U, ‖z‖ ≤ R₀) {f : ℂ → ℂ}
    (hf : ∀ z ∈ U, ∀ w ∈ U, ‖f z - f w‖ ≤ L * ‖z - w‖)
    {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    ‖f z - f w‖ ≤ L * max 1 (2 * R₀) * ‖z - w‖ ^ α := by
  rcases eq_or_ne z w with rfl | hne
  · rw [sub_self, norm_zero, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hL (le_trans zero_le_one (le_max_left _ _)))
      (Real.rpow_nonneg le_rfl _)
  have hd_pos : 0 < ‖z - w‖ := norm_sub_pos_iff.mpr hne
  have hd_le : ‖z - w‖ ≤ max 1 (2 * R₀) :=
    ((norm_sub_le z w).trans (by linarith [hU z hz, hU w hw])).trans (le_max_right _ _)
  have h1_le : 1 ≤ max 1 (2 * R₀) := le_max_left _ _
  have hrpow : ‖z - w‖ ^ (1 - α) ≤ max 1 (2 * R₀) := by
    calc ‖z - w‖ ^ (1 - α) ≤ (max 1 (2 * R₀)) ^ (1 - α) :=
          Real.rpow_le_rpow hd_pos.le hd_le (by linarith)
      _ ≤ (max 1 (2 * R₀)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
      _ = max 1 (2 * R₀) := Real.rpow_one _
  calc ‖f z - f w‖ ≤ L * ‖z - w‖ := hf z hz w hw
    _ = L * (‖z - w‖ ^ (1 - α) * ‖z - w‖ ^ α) := by
      rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
    _ ≤ L * (max 1 (2 * R₀) * ‖z - w‖ ^ α) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hd_pos.le _)) hL
    _ = L * max 1 (2 * R₀) * ‖z - w‖ ^ α := by ring

/-- On an open annulus `openAnnulus r R` (`0 ≤ r`, `R ≤ R₀`), any lower-order iterated Wirtinger
derivative (`m + n < κ`) of `f ∈ C^{κ,α}` is `α`-Hölder with seminorm bounded by
`2 * (1 + π / 2) * max 1 (2 * R₀) * domainCkHolderNorm κ α (openAnnulus r R) f`. -/
theorem domainHolderSeminorm_iteratedWirtinger_lt_le_openAnnulus {κ m n : ℕ} (hmn : m + n < κ)
    {r R R₀ α : ℝ} (hr : 0 ≤ r) (hR : R ≤ R₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : ℂ → ℂ} (hf : IsDomainCkHolder κ α (openAnnulus r R) f) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ openAnnulus r R, ∀ w ∈ openAnnulus r R,
      ‖iteratedWirtinger m n f z - iteratedWirtinger m n f w‖ ≤ C * ‖z - w‖ ^ α) ∧
    domainHolderSeminorm α (openAnnulus r R) (iteratedWirtinger m n f) ≤
      2 * (1 + Real.pi / 2) * max 1 (2 * R₀) * domainCkHolderNorm κ α (openAnnulus r R) f := by
  set U := openAnnulus r R
  have hU_open : IsOpen U := isOpen_openAnnulus r R
  have hcd : ContDiffOn ℝ (κ - (m + n) : ℕ) (iteratedWirtinger m n f) U :=
    contDiffOn_iteratedWirtinger hU_open hf.1 (by omega)
  have hdiff : DifferentiableOn ℝ (iteratedWirtinger m n f) U :=
    hcd.differentiableOn (by norm_cast; omega)
  have hM1 := domainSupNorm_iteratedWirtinger_le (κ := κ) (m := m + 1) (n := n) (by omega) α U f
  have hM2 := domainSupNorm_iteratedWirtinger_le (κ := κ) (m := m) (n := n + 1) (by omega) α U f
  have hbdd1 := hf.2.1 (m + 1) n (by omega)
  have hbdd2 := hf.2.1 m (n + 1) (by omega)
  have hf_sub : ContDiffOn ℝ (m + n + 1 : ℕ) f U := hf.1.of_le (by exact_mod_cast hmn)
  have hderiv : ∀ z ∈ U, ‖fderiv ℝ (iteratedWirtinger m n f) z‖ ≤
      2 * domainCkHolderNorm κ α U f := by
    intro z hz
    have h1 : wirtingerPartial (iteratedWirtinger m n f) z =
        iteratedWirtinger (m + 1) n f z := by rw [iteratedWirtinger_succ_left]
    have h2 : wirtingerConjPartial (iteratedWirtinger m n f) z =
        iteratedWirtinger m (n + 1) f z :=
      (iteratedWirtinger_succ_right hU_open hf_sub hz).symm
    calc ‖fderiv ℝ (iteratedWirtinger m n f) z‖
        ≤ ‖wirtingerPartial (iteratedWirtinger m n f) z‖ +
            ‖wirtingerConjPartial (iteratedWirtinger m n f) z‖ := norm_fderiv_le_wirtinger _ _
      _ = ‖iteratedWirtinger (m + 1) n f z‖ + ‖iteratedWirtinger m (n + 1) f z‖ := by rw [h1, h2]
      _ ≤ domainSupNorm U (iteratedWirtinger (m + 1) n f) +
            domainSupNorm U (iteratedWirtinger m (n + 1) f) :=
          add_le_add (norm_le_domainSupNorm hbdd1 hz) (norm_le_domainSupNorm hbdd2 hz)
      _ ≤ domainCkHolderNorm κ α U f + domainCkHolderNorm κ α U f := add_le_add hM1 hM2
      _ = 2 * domainCkHolderNorm κ α U f := by ring
  have hN_nonneg : 0 ≤ domainCkHolderNorm κ α U f := domainCkHolderNorm_nonneg κ α U f
  have hlip : ∀ z ∈ U, ∀ w ∈ U,
      ‖iteratedWirtinger m n f z - iteratedWirtinger m n f w‖ ≤
        (1 + Real.pi / 2) * (2 * domainCkHolderNorm κ α U f) * ‖z - w‖ := fun z hz w hw ↦
    norm_sub_le_openAnnulus_of_fderiv hr (by positivity) hdiff hderiv hz hw
  have hhol : ∀ z ∈ U, ∀ w ∈ U,
      ‖iteratedWirtinger m n f z - iteratedWirtinger m n f w‖ ≤
        (2 * (1 + Real.pi / 2) * max 1 (2 * R₀) * domainCkHolderNorm κ α U f) * ‖z - w‖ ^ α := by
    intro z hz w hw
    have h := norm_sub_le_rpow_of_lipschitz (by positivity) hα0 hα1
      (fun u hu ↦ (mem_openAnnulus.mp hu).2.le.trans hR) hlip hz hw
    linarith
  have hC_nonneg : 0 ≤ 2 * (1 + Real.pi / 2) * max 1 (2 * R₀) * domainCkHolderNorm κ α U f := by
    have : 0 ≤ max 1 (2 * R₀) := le_trans zero_le_one (le_max_left _ _)
    positivity
  exact ⟨⟨_, hC_nonneg, hhol⟩, domainHolderSeminorm_le hC_nonneg hhol⟩

/-- Convex-domain analogue of `domainHolderSeminorm_iteratedWirtinger_lt_le_openAnnulus`. -/
theorem domainHolderSeminorm_iteratedWirtinger_lt_le_convex {κ m n : ℕ} (hmn : m + n < κ)
    {U : Set ℂ} {R₀ α : ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_bdd : ∀ z ∈ U, ‖z‖ ≤ R₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : ℂ → ℂ} (hf : IsDomainCkHolder κ α U f) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ w ∈ U,
      ‖iteratedWirtinger m n f z - iteratedWirtinger m n f w‖ ≤ C * ‖z - w‖ ^ α) ∧
    domainHolderSeminorm α U (iteratedWirtinger m n f) ≤
      2 * max 1 (2 * R₀) * domainCkHolderNorm κ α U f := by
  have hcd : ContDiffOn ℝ (κ - (m + n) : ℕ) (iteratedWirtinger m n f) U :=
    contDiffOn_iteratedWirtinger hU_open hf.1 (by omega)
  have hdiff : DifferentiableOn ℝ (iteratedWirtinger m n f) U :=
    hcd.differentiableOn (by norm_cast; omega)
  have hM1 := domainSupNorm_iteratedWirtinger_le (κ := κ) (m := m + 1) (n := n) (by omega) α U f
  have hM2 := domainSupNorm_iteratedWirtinger_le (κ := κ) (m := m) (n := n + 1) (by omega) α U f
  have hbdd1 := hf.2.1 (m + 1) n (by omega)
  have hbdd2 := hf.2.1 m (n + 1) (by omega)
  have hf_sub : ContDiffOn ℝ (m + n + 1 : ℕ) f U := hf.1.of_le (by exact_mod_cast hmn)
  have hderiv : ∀ z ∈ U, ‖fderiv ℝ (iteratedWirtinger m n f) z‖ ≤
      2 * domainCkHolderNorm κ α U f := by
    intro z hz
    have h1 : wirtingerPartial (iteratedWirtinger m n f) z =
        iteratedWirtinger (m + 1) n f z := by rw [iteratedWirtinger_succ_left]
    have h2 : wirtingerConjPartial (iteratedWirtinger m n f) z =
        iteratedWirtinger m (n + 1) f z :=
      (iteratedWirtinger_succ_right hU_open hf_sub hz).symm
    calc ‖fderiv ℝ (iteratedWirtinger m n f) z‖
        ≤ ‖wirtingerPartial (iteratedWirtinger m n f) z‖ +
            ‖wirtingerConjPartial (iteratedWirtinger m n f) z‖ := norm_fderiv_le_wirtinger _ _
      _ = ‖iteratedWirtinger (m + 1) n f z‖ + ‖iteratedWirtinger m (n + 1) f z‖ := by rw [h1, h2]
      _ ≤ domainSupNorm U (iteratedWirtinger (m + 1) n f) +
            domainSupNorm U (iteratedWirtinger m (n + 1) f) :=
          add_le_add (norm_le_domainSupNorm hbdd1 hz) (norm_le_domainSupNorm hbdd2 hz)
      _ ≤ domainCkHolderNorm κ α U f + domainCkHolderNorm κ α U f := add_le_add hM1 hM2
      _ = 2 * domainCkHolderNorm κ α U f := by ring
  have hN_nonneg : 0 ≤ domainCkHolderNorm κ α U f := domainCkHolderNorm_nonneg κ α U f
  have hlip : ∀ z ∈ U, ∀ w ∈ U,
      ‖iteratedWirtinger m n f z - iteratedWirtinger m n f w‖ ≤
        (2 * domainCkHolderNorm κ α U f) * ‖z - w‖ := fun z hz w hw ↦
    hU_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun u hu ↦ hdiff.differentiableAt (hU_open.mem_nhds hu)) hderiv hw hz
  have hhol : ∀ z ∈ U, ∀ w ∈ U,
      ‖iteratedWirtinger m n f z - iteratedWirtinger m n f w‖ ≤
        (2 * max 1 (2 * R₀) * domainCkHolderNorm κ α U f) * ‖z - w‖ ^ α := by
    intro z hz w hw
    have h := norm_sub_le_rpow_of_lipschitz (by positivity) hα0 hα1 hU_bdd hlip hz hw
    linarith
  have hC_nonneg : 0 ≤ 2 * max 1 (2 * R₀) * domainCkHolderNorm κ α U f := by
    have : 0 ≤ max 1 (2 * R₀) := le_trans zero_le_one (le_max_left _ _)
    positivity
  exact ⟨⟨_, hC_nonneg, hhol⟩, domainHolderSeminorm_le hC_nonneg hhol⟩

/-! ### 2. Linear Differential Expansion and Uniform Polar-Wirtinger Norm Equivalence -/

/-- The smooth coordinate functions on `ℂ \ {0}` used in the polar-Wirtinger transition. -/
theorem contDiffOn_norm_coe_ne_zero :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (‖z‖ : ℂ)) {z : ℂ | z ≠ 0} := fun z hz ↦
  (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)).contDiffWithinAt

theorem contDiffOn_div_norm_ne_zero :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ z / (‖z‖ : ℂ)) {z : ℂ | z ≠ 0} := by
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (‖z‖)⁻¹) {z : ℂ | z ≠ 0} := fun z hz ↦
    (contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz) |>.contDiffWithinAt
  have heq : (fun z : ℂ ↦ z / (‖z‖ : ℂ)) = fun z : ℂ ↦ (‖z‖)⁻¹ • z := by
    ext z; rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  rw [heq]; exact hinv.smul contDiffOn_id

theorem contDiffOn_conj_div_norm_ne_zero :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ conj z / (‖z‖ : ℂ)) {z : ℂ | z ≠ 0} := by
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (‖z‖)⁻¹) {z : ℂ | z ≠ 0} := fun z hz ↦
    (contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz) |>.contDiffWithinAt
  have heq : (fun z : ℂ ↦ conj z / (‖z‖ : ℂ)) = fun z : ℂ ↦ (‖z‖)⁻¹ • conj z := by
    ext z; rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  rw [heq]; exact hinv.smul Complex.conjCLE.contDiff.contDiffOn

theorem contDiffOn_inv_ne_zero :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ z⁻¹) {z : ℂ | z ≠ 0} := fun _ hz ↦
  contDiffWithinAt_id.inv hz

theorem contDiffOn_conj_inv_ne_zero :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (conj z)⁻¹) {z : ℂ | z ≠ 0} := fun _ hz ↦
  Complex.conjCLE.contDiff.contDiffWithinAt.inv
    ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hz)

/-- A `C^∞` function on `ℂ \ {0}` is uniformly bounded and uniformly `α`-Hölder on
`openAnnulus r₀ R₀` (`0 < r₀`), with a single constant independent of `α ∈ [0, 1]`. -/
theorem exists_smooth_annulus_bound {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) {c : ℂ → ℂ}
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) c {z : ℂ | z ≠ 0}) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ z ∈ openAnnulus r₀ R₀, ‖c z‖ ≤ B) ∧
      (∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ z ∈ openAnnulus r₀ R₀, ∀ w ∈ openAnnulus r₀ R₀,
        ‖c z - c w‖ ≤ B * ‖z - w‖ ^ α) := by
  set K : Set ℂ := closedBall 0 R₀ \ ball 0 r₀
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) R₀).diff isOpen_ball
  have hK_sub : K ⊆ {z : ℂ | z ≠ 0} := fun z hz h0 ↦ by
    subst h0; exact hz.2 (by simpa using hr₀)
  have hA_sub : openAnnulus r₀ R₀ ⊆ K := fun z hz ↦ by
    rw [mem_openAnnulus] at hz
    exact ⟨by simpa [Metric.mem_closedBall] using hz.2.le,
      by simpa [Metric.mem_ball] using hz.1.le⟩
  have hc_cont : ContinuousOn (fun z ↦ ‖c z‖) K :=
    (hc.continuousOn.mono hK_sub).norm
  have hfd_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ c z‖) K := by
    have hc1 : ContDiffOn ℝ 1 c {z : ℂ | z ≠ 0} := hc.of_le (by simp)
    have hfd : ContinuousOn (fderiv ℝ c) {z : ℂ | z ≠ 0} := by
      have := hc1.continuousOn_fderivWithin isOpen_ne.uniqueDiffOn (by simp)
      refine this.congr fun z hz ↦ ?_
      rw [fderivWithin_of_isOpen isOpen_ne hz]
    exact (hfd.mono hK_sub).norm
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hc_cont
  obtain ⟨L, hL⟩ := hK_comp.exists_bound_of_continuousOn hfd_cont
  set M' := max M 0
  set L' := max L 0
  have hM'_nonneg : 0 ≤ M' := le_max_right _ _
  have hL'_nonneg : 0 ≤ L' := le_max_right _ _
  have hc_diff : DifferentiableOn ℝ c (openAnnulus r₀ R₀) :=
    (hc.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableOn one_ne_zero
      |>.mono (hA_sub.trans hK_sub)
  have hc_lip : ∀ z ∈ openAnnulus r₀ R₀, ∀ w ∈ openAnnulus r₀ R₀,
      ‖c z - c w‖ ≤ (1 + Real.pi / 2) * L' * ‖z - w‖ := fun z hz w hw ↦
    norm_sub_le_openAnnulus_of_fderiv hr₀.le hL'_nonneg hc_diff
      (fun u hu ↦ by
        have := hL u (hA_sub hu)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
        exact this.trans (le_max_left _ _))
      hz hw
  set B := max M' ((1 + Real.pi / 2) * L' * max 1 (2 * R₀))
  refine ⟨B, le_trans hM'_nonneg (le_max_left _ _), fun z hz ↦ ?_, fun α hα0 hα1 z hz w hw ↦ ?_⟩
  · have := hM z (hA_sub hz)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact (this.trans (le_max_left _ _)).trans (le_max_left _ _)
  · have h := norm_sub_le_rpow_of_lipschitz (by positivity) hα0 hα1
      (fun u hu ↦ (mem_openAnnulus.mp hu).2.le) hc_lip hz hw
    exact h.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))

/-- Applying `a₁ ∂ + a₂ ∂̄` to a `C^∞`-coefficient combination of Wirtinger derivatives of order
`≤ k` yields a `C^∞`-coefficient combination of Wirtinger derivatives of order `≤ k + 1`. -/
private lemma wirtinger_lincomb_step {k : ℕ} {a₁ a₂ : ℂ → ℂ}
    (ha₁ : ContDiffOn ℝ (⊤ : ℕ∞) a₁ {z : ℂ | z ≠ 0})
    (ha₂ : ContDiffOn ℝ (⊤ : ℕ∞) a₂ {z : ℂ | z ≠ 0})
    {c : ℕ → ℕ → ℂ → ℂ} (hc : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (c a b) {z : ℂ | z ≠ 0}) :
    ∃ c' : ℕ → ℕ → ℂ → ℂ, (∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (c' a b) {z : ℂ | z ≠ 0}) ∧
      ∀ {U : Set ℂ}, IsOpen U → U ⊆ {z : ℂ | z ≠ 0} → ∀ {f g : ℂ → ℂ},
        ContDiffOn ℝ (k + 1 : ℕ) f U →
        (∀ z ∈ U, g z = ∑ s ∈ Finset.range (k + 1), ∑ p ∈ Finset.antidiagonal s,
          c p.1 p.2 z * iteratedWirtinger p.1 p.2 f z) →
        ∀ z ∈ U, a₁ z * wirtingerPartial g z + a₂ z * wirtingerConjPartial g z =
          ∑ s ∈ Finset.range (k + 2), ∑ p ∈ Finset.antidiagonal s,
            c' p.1 p.2 z * iteratedWirtinger p.1 p.2 f z := by
  let c0 : ℕ → ℕ → ℂ → ℂ := fun a b z ↦ if a + b ≤ k then c a b z else 0
  have hc0 : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (c0 a b) {z : ℂ | z ≠ 0} := fun a b ↦ by
    by_cases h : a + b ≤ k
    · simp only [c0, h, ↓reduceIte]; exact hc a b
    · simp only [c0, h, ↓reduceIte]; exact contDiffOn_const
  have hcw : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (wirtingerPartial (c0 a b)) {z : ℂ | z ≠ 0} :=
    fun a b z hz ↦ (contDiffAt_wirtingerPartial
      ((hc0 a b).contDiffAt (isOpen_ne.mem_nhds hz)) (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  have hccw : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (wirtingerConjPartial (c0 a b)) {z : ℂ | z ≠ 0} :=
    fun a b z hz ↦ (contDiffAt_wirtingerConjPartial
      ((hc0 a b).contDiffAt (isOpen_ne.mem_nhds hz)) (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  let c' : ℕ → ℕ → ℂ → ℂ := fun a b z ↦
    a₁ z * wirtingerPartial (c0 a b) z + a₂ z * wirtingerConjPartial (c0 a b) z +
      (if 0 < a then a₁ z * c0 (a - 1) b z else 0) +
      (if 0 < b then a₂ z * c0 a (b - 1) z else 0)
  refine ⟨c', fun a b ↦ ?_, ?_⟩
  · refine (((ha₁.mul (hcw a b)).add (ha₂.mul (hccw a b))).add ?_).add ?_
    · by_cases ha : 0 < a
      · simp only [ha, ↓reduceIte]; exact ha₁.mul (hc0 (a - 1) b)
      · simp only [ha, ↓reduceIte]; exact contDiffOn_const
    · by_cases hb : 0 < b
      · simp only [hb, ↓reduceIte]; exact ha₂.mul (hc0 a (b - 1))
      · simp only [hb, ↓reduceIte]; exact contDiffOn_const
  · intro U hU hUne f g hf hg z hz
    -- Express `g` locally as a finite sum and differentiate term-by-term.
    have hg_ev : g =ᶠ[𝓝 z] fun w ↦ ∑ s ∈ Finset.range (k + 1), ∑ p ∈ Finset.antidiagonal s,
        c0 p.1 p.2 w * iteratedWirtinger p.1 p.2 f w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ by
        rw [hg w hw]
        refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun p hp ↦ ?_
        have hle : p.1 + p.2 ≤ k := by
          rw [Finset.mem_antidiagonal] at hp; rw [Finset.mem_range] at hs; omega
        simp [c0, hle]
    have hc0_d : ∀ a b, DifferentiableAt ℝ (c0 a b) z := fun a b ↦
      ((hc0 a b).contDiffAt (isOpen_ne.mem_nhds (hUne hz))).differentiableAt (by simp)
    have hiw_d : ∀ a b, a + b ≤ k → DifferentiableAt ℝ (iteratedWirtinger a b f) z := fun a b hab ↦
      ((contDiffOn_iteratedWirtinger hU hf (by omega)).contDiffAt (hU.mem_nhds hz)).differentiableAt
        (by norm_cast; omega)
    have hsum_w : ∀ (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 + p.2 ≤ k),
        wirtingerPartial (fun w ↦ ∑ p ∈ S, c0 p.1 p.2 w * iteratedWirtinger p.1 p.2 f w) z =
          ∑ p ∈ S, (wirtingerPartial (c0 p.1 p.2) z * iteratedWirtinger p.1 p.2 f z +
            c0 p.1 p.2 z * iteratedWirtinger (p.1 + 1) p.2 f z) := by
      classical
      intro S
      induction S using Finset.induction with
      | empty =>
        intro _
        rw [Finset.sum_empty]
        change wirtingerPartial (fun _ ↦ 0) z = 0
        rw [wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply,
          (hasFDerivAt_const (0 : ℂ) z).fderiv]; simp
      | @insert q S hq ih =>
        intro hS
        have hq_le : q.1 + q.2 ≤ k := hS q (Finset.mem_insert_self q S)
        have hS_le : ∀ p ∈ S, p.1 + p.2 ≤ k := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
        have hfn : (fun w ↦ ∑ p ∈ insert q S, c0 p.1 p.2 w * iteratedWirtinger p.1 p.2 f w) =
            fun w ↦ c0 q.1 q.2 w * iteratedWirtinger q.1 q.2 f w +
              ∑ p ∈ S, c0 p.1 p.2 w * iteratedWirtinger p.1 p.2 f w := by
          ext w; exact Finset.sum_insert hq
        have hd1 : DifferentiableAt ℝ (fun w ↦ c0 q.1 q.2 w * iteratedWirtinger q.1 q.2 f w) z :=
          (hc0_d q.1 q.2).fun_mul (hiw_d q.1 q.2 hq_le)
        have hd2 : DifferentiableAt ℝ
            (fun w ↦ ∑ p ∈ S, c0 p.1 p.2 w * iteratedWirtinger p.1 p.2 f w) z := by
          refine DifferentiableAt.fun_sum fun p hp ↦
            (hc0_d p.1 p.2).fun_mul (hiw_d p.1 p.2 (hS_le p hp))
        rw [hfn, wirtingerPartial_add hd1 hd2,
          wirtingerPartial_mul (hc0_d q.1 q.2) (hiw_d q.1 q.2 hq_le),
          ih hS_le, Finset.sum_insert hq, iteratedWirtinger_succ_left]
        ring
    have hsum_cw : ∀ (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 + p.2 ≤ k),
        wirtingerConjPartial (fun w ↦ ∑ p ∈ S, c0 p.1 p.2 w * iteratedWirtinger p.1 p.2 f w) z =
          ∑ p ∈ S, (wirtingerConjPartial (c0 p.1 p.2) z * iteratedWirtinger p.1 p.2 f z +
            c0 p.1 p.2 z * iteratedWirtinger p.1 (p.2 + 1) f z) := by
      classical
      intro S
      induction S using Finset.induction with
      | empty =>
        intro _
        rw [Finset.sum_empty]
        change wirtingerConjPartial (fun _ ↦ 0) z = 0
        rw [wirtingerConjPartial_apply, TauCeti.conjWirtingerDeriv_apply,
          (hasFDerivAt_const (0 : ℂ) z).fderiv]; simp
      | @insert q S hq ih =>
        intro hS
        have hq_le : q.1 + q.2 ≤ k := hS q (Finset.mem_insert_self q S)
        have hS_le : ∀ p ∈ S, p.1 + p.2 ≤ k := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
        have hfn : (fun w ↦ ∑ p ∈ insert q S, c0 p.1 p.2 w * iteratedWirtinger p.1 p.2 f w) =
            fun w ↦ c0 q.1 q.2 w * iteratedWirtinger q.1 q.2 f w +
              ∑ p ∈ S, c0 p.1 p.2 w * iteratedWirtinger p.1 p.2 f w := by
          ext w; exact Finset.sum_insert hq
        have hd1 : DifferentiableAt ℝ (fun w ↦ c0 q.1 q.2 w * iteratedWirtinger q.1 q.2 f w) z :=
          (hc0_d q.1 q.2).fun_mul (hiw_d q.1 q.2 hq_le)
        have hd2 : DifferentiableAt ℝ
            (fun w ↦ ∑ p ∈ S, c0 p.1 p.2 w * iteratedWirtinger p.1 p.2 f w) z :=
          DifferentiableAt.fun_sum fun p hp ↦ (hc0_d p.1 p.2).fun_mul (hiw_d p.1 p.2 (hS_le p hp))
        have hsucc : wirtingerConjPartial (iteratedWirtinger q.1 q.2 f) z =
            iteratedWirtinger q.1 (q.2 + 1) f z :=
          (iteratedWirtinger_succ_right hU (hf.of_le (by norm_cast; omega)) hz).symm
        rw [hfn, wirtingerConjPartial_add hd1 hd2,
          wirtingerConjPartial_mul (hc0_d q.1 q.2) (hiw_d q.1 q.2 hq_le),
          ih hS_le, Finset.sum_insert hq, hsucc]
        ring
    -- Flatten the double sum over `T_m = {(a,b) | a + b ≤ m}` using `Finset.sigma` / `biUnion`.
    let T : ℕ → Finset (ℕ × ℕ) := fun m ↦ (Finset.range (m + 1)).biUnion Finset.antidiagonal
    have hT_mem : ∀ m (p : ℕ × ℕ), p ∈ T m ↔ p.1 + p.2 ≤ m := fun m p ↦ by
      simp only [T, Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨fun ⟨s, hs, hp⟩ ↦ by omega, fun h ↦ ⟨p.1 + p.2, by omega, rfl⟩⟩
    have hT_sum : ∀ m (F : ℕ × ℕ → ℂ),
        ∑ s ∈ Finset.range (m + 1), ∑ p ∈ Finset.antidiagonal s, F p = ∑ p ∈ T m, F p := by
      intro m F
      rw [Finset.sum_biUnion]
      intro s₁ _ s₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        rw [Finset.mem_antidiagonal] at hp₁ hp₂
        exact hne (hp₁.symm.trans hp₂)
    have hgw : wirtingerPartial g z =
        ∑ p ∈ T k, (wirtingerPartial (c0 p.1 p.2) z * iteratedWirtinger p.1 p.2 f z +
          c0 p.1 p.2 z * iteratedWirtinger (p.1 + 1) p.2 f z) := by
      rw [wirtingerPartial_apply, hg_ev.wirtingerDeriv_eq, ← wirtingerPartial_apply]
      have hfl : (fun w ↦ ∑ s ∈ Finset.range (k + 1), ∑ p ∈ Finset.antidiagonal s,
            c0 p.1 p.2 w * iteratedWirtinger p.1 p.2 f w) =
          fun w ↦ ∑ p ∈ T k, c0 p.1 p.2 w * iteratedWirtinger p.1 p.2 f w := by
        ext w; exact hT_sum k _
      rw [hfl]
      exact hsum_w (T k) fun p hp ↦ (hT_mem k p).mp hp
    have hgcw : wirtingerConjPartial g z =
        ∑ p ∈ T k, (wirtingerConjPartial (c0 p.1 p.2) z * iteratedWirtinger p.1 p.2 f z +
          c0 p.1 p.2 z * iteratedWirtinger p.1 (p.2 + 1) f z) := by
      rw [wirtingerConjPartial_apply, hg_ev.conjWirtingerDeriv_eq, ← wirtingerConjPartial_apply]
      have hfl : (fun w ↦ ∑ s ∈ Finset.range (k + 1), ∑ p ∈ Finset.antidiagonal s,
            c0 p.1 p.2 w * iteratedWirtinger p.1 p.2 f w) =
          fun w ↦ ∑ p ∈ T k, c0 p.1 p.2 w * iteratedWirtinger p.1 p.2 f w := by
        ext w; exact hT_sum k _
      rw [hfl]
      exact hsum_cw (T k) fun p hp ↦ (hT_mem k p).mp hp
    rw [hgw, hgcw, hT_sum (k + 1)]
    have hsub : T k ⊆ T (k + 1) := fun p hp ↦
      (hT_mem (k + 1) p).mpr (by have := (hT_mem k p).mp hp; omega)
    have hzero_w : ∀ p ∈ T (k + 1), p ∉ T k → wirtingerPartial (c0 p.1 p.2) z = 0 := by
      intro p _ hp
      have hgt : ¬ (p.1 + p.2 ≤ k) := fun h ↦ hp ((hT_mem k p).mpr h)
      have hfn : c0 p.1 p.2 = fun _ ↦ 0 := by ext w; simp [c0, hgt]
      rw [hfn, wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply,
        (hasFDerivAt_const (0 : ℂ) z).fderiv]; simp
    have hzero_cw : ∀ p ∈ T (k + 1), p ∉ T k → wirtingerConjPartial (c0 p.1 p.2) z = 0 := by
      intro p _ hp
      have hgt : ¬ (p.1 + p.2 ≤ k) := fun h ↦ hp ((hT_mem k p).mpr h)
      have hfn : c0 p.1 p.2 = fun _ ↦ 0 := by ext w; simp [c0, hgt]
      rw [hfn, wirtingerConjPartial_apply, TauCeti.conjWirtingerDeriv_apply,
        (hasFDerivAt_const (0 : ℂ) z).fderiv]; simp
    have hshift1 : ∑ p ∈ T k, a₁ z * (c0 p.1 p.2 z * iteratedWirtinger (p.1 + 1) p.2 f z) =
        ∑ p ∈ T (k + 1),
          (if 0 < p.1 then a₁ z * c0 (p.1 - 1) p.2 z else 0) * iteratedWirtinger p.1 p.2 f z := by
      rw [← Finset.sum_filter_add_sum_filter_not (T (k + 1)) (fun p : ℕ × ℕ ↦ 0 < p.1)]
      have h0 : ∑ p ∈ (T (k + 1)).filter (fun p : ℕ × ℕ ↦ ¬ 0 < p.1),
          (if 0 < p.1 then a₁ z * c0 (p.1 - 1) p.2 z else 0) * iteratedWirtinger p.1 p.2 f z = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have h := (Finset.mem_filter.mp hp).2; simp [h]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun p _ ↦ (p.1 + 1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        refine Finset.mem_filter.mpr ⟨(hT_mem (k + 1) _).mpr ?_, by simp⟩
        have := (hT_mem k p).mp hp; dsimp; omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨a₁', b₁'⟩; rcases p₂ with ⟨a₂', b₂'⟩
        simp only [Prod.mk.injEq] at heq; ext <;> dsimp <;> omega
      · intro p hp
        obtain ⟨hpT, hp1⟩ := Finset.mem_filter.mp hp
        refine ⟨(p.1 - 1, p.2), (hT_mem k _).mpr ?_, ?_⟩
        · have := (hT_mem (k + 1) p).mp hpT; dsimp; omega
        · ext
          · dsimp; omega
          · rfl
      · intro p _; simp [mul_assoc]
    have hshift2 : ∑ p ∈ T k, a₂ z * (c0 p.1 p.2 z * iteratedWirtinger p.1 (p.2 + 1) f z) =
        ∑ p ∈ T (k + 1),
          (if 0 < p.2 then a₂ z * c0 p.1 (p.2 - 1) z else 0) * iteratedWirtinger p.1 p.2 f z := by
      rw [← Finset.sum_filter_add_sum_filter_not (T (k + 1)) (fun p : ℕ × ℕ ↦ 0 < p.2)]
      have h0 : ∑ p ∈ (T (k + 1)).filter (fun p : ℕ × ℕ ↦ ¬ 0 < p.2),
          (if 0 < p.2 then a₂ z * c0 p.1 (p.2 - 1) z else 0) * iteratedWirtinger p.1 p.2 f z = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have h := (Finset.mem_filter.mp hp).2; simp [h]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun p _ ↦ (p.1, p.2 + 1)) ?_ ?_ ?_ ?_
      · intro p hp
        refine Finset.mem_filter.mpr ⟨(hT_mem (k + 1) _).mpr ?_, by simp⟩
        have := (hT_mem k p).mp hp; dsimp; omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨a₁', b₁'⟩; rcases p₂ with ⟨a₂', b₂'⟩
        simp only [Prod.mk.injEq] at heq; ext <;> dsimp <;> omega
      · intro p hp
        obtain ⟨hpT, hp2⟩ := Finset.mem_filter.mp hp
        refine ⟨(p.1, p.2 - 1), (hT_mem k _).mpr ?_, ?_⟩
        · have := (hT_mem (k + 1) p).mp hpT; dsimp; omega
        · ext
          · rfl
          · dsimp; omega
      · intro p _; simp [mul_assoc]
    have hstay1 :
        ∑ p ∈ T k, a₁ z * (wirtingerPartial (c0 p.1 p.2) z * iteratedWirtinger p.1 p.2 f z) =
        ∑ p ∈ T (k + 1),
          (a₁ z * wirtingerPartial (c0 p.1 p.2) z) * iteratedWirtinger p.1 p.2 f z := by
      rw [Finset.sum_subset hsub fun p hp1 hp2 ↦ by rw [hzero_w p hp1 hp2, zero_mul, mul_zero]]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hstay2 :
        ∑ p ∈ T k, a₂ z * (wirtingerConjPartial (c0 p.1 p.2) z * iteratedWirtinger p.1 p.2 f z) =
        ∑ p ∈ T (k + 1),
          (a₂ z * wirtingerConjPartial (c0 p.1 p.2) z) * iteratedWirtinger p.1 p.2 f z := by
      rw [Finset.sum_subset hsub fun p hp1 hp2 ↦ by rw [hzero_cw p hp1 hp2, zero_mul, mul_zero]]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [hstay1, hshift1, hstay2, hshift2]
    simp only [c', add_mul, Finset.sum_add_distrib]
    ring

/-- Every iterated polar derivative `iteratedPolar m n f` is a universal linear combination of
iterated Wirtinger derivatives `iteratedWirtinger a b f` (`a + b ≤ m + n`) with `C^∞(ℂ \ {0})`
coefficients independent of `f` and `U`. -/
theorem exists_iteratedPolar_eq_sum_iteratedWirtinger (m n : ℕ) :
    ∃ c : ℕ → ℕ → ℂ → ℂ, (∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (c a b) {z : ℂ | z ≠ 0}) ∧
      ∀ {U : Set ℂ}, IsOpen U → U ⊆ {z : ℂ | z ≠ 0} → ∀ {f : ℂ → ℂ},
        ContDiffOn ℝ (m + n : ℕ) f U → ∀ z ∈ U,
          iteratedPolar m n f z = ∑ s ∈ Finset.range (m + n + 1),
            ∑ p ∈ Finset.antidiagonal s, c p.1 p.2 z * iteratedWirtinger p.1 p.2 f z := by
  induction m with
  | zero =>
    induction n with
    | zero =>
      refine ⟨fun a b _ ↦ if a = 0 ∧ b = 0 then 1 else 0, fun a b ↦ contDiffOn_const, ?_⟩
      intro U _ _ f _ z _; simp [iteratedPolar_zero_zero, iteratedWirtinger_zero_zero]
    | succ n ih =>
      obtain ⟨c, hc, hce⟩ := ih
      have ha₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ Complex.I * z) {z : ℂ | z ≠ 0} :=
        contDiffOn_const.mul contDiffOn_id
      have ha₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ -(Complex.I * conj z)) {z : ℂ | z ≠ 0} :=
        (contDiffOn_const.mul Complex.conjCLE.contDiff.contDiffOn).neg
      obtain ⟨c', hc', hce'⟩ := wirtinger_lincomb_step (k := 0 + n) ha₁ ha₂ hc
      refine ⟨c', hc', fun {U} hU hUne {f} hf z hz ↦ ?_⟩
      have hf_sub : ContDiffOn ℝ (0 + n : ℕ) f U := hf.of_le (by norm_cast; omega)
      have hcd_prev : ContDiffOn ℝ 1 (iteratedPolar 0 n f) U := by
        refine (ContDiffOn.sum fun s hs ↦ ContDiffOn.sum fun p hp ↦ ?_).congr
          (fun w hw ↦ hce hU hUne hf_sub w hw)
        have hle : p.1 + p.2 ≤ 0 + n := by
          rw [Finset.mem_antidiagonal] at hp; rw [Finset.mem_range] at hs; omega
        exact ((hc p.1 p.2).of_le (by simp) |>.mono hUne).mul
          ((contDiffOn_iteratedWirtinger hU hf (by omega)).of_le (by norm_cast; omega))
      have hd_prev : DifferentiableAt ℝ (iteratedPolar 0 n f) z :=
        (hcd_prev.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
      have hstep := hce' hU hUne (hf.of_le (by norm_cast))
        (fun w hw ↦ hce hU hUne hf_sub w hw) z hz
      rw [iteratedPolar_zero_succ, polarAngularDeriv_eq_wirtinger hd_prev,
        show 0 + (n + 1) + 1 = (0 + n) + 2 by omega, ← hstep]
      ring
  | succ m ih =>
    obtain ⟨c, hc, hce⟩ := ih
    obtain ⟨c', hc', hce'⟩ := wirtinger_lincomb_step (k := m + n)
      contDiffOn_div_norm_ne_zero contDiffOn_conj_div_norm_ne_zero hc
    refine ⟨c', hc', fun {U} hU hUne {f} hf z hz ↦ ?_⟩
    have hf_sub : ContDiffOn ℝ (m + n : ℕ) f U := hf.of_le (by norm_cast; omega)
    have hcd_prev : ContDiffOn ℝ 1 (iteratedPolar m n f) U := by
      refine (ContDiffOn.sum fun s hs ↦ ContDiffOn.sum fun p hp ↦ ?_).congr
        (fun w hw ↦ hce hU hUne hf_sub w hw)
      have hle : p.1 + p.2 ≤ m + n := by
        rw [Finset.mem_antidiagonal] at hp; rw [Finset.mem_range] at hs; omega
      exact ((hc p.1 p.2).of_le (by simp) |>.mono hUne).mul
        ((contDiffOn_iteratedWirtinger hU hf (by omega)).of_le (by norm_cast; omega))
    have hd_prev : DifferentiableAt ℝ (iteratedPolar m n f) z :=
      (hcd_prev.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hstep := hce' hU hUne (hf.of_le (by norm_cast; omega))
      (fun w hw ↦ hce hU hUne hf_sub w hw) z hz
    rw [iteratedPolar_succ_left, polarRadialDeriv_eq_wirtinger hd_prev (hUne hz),
      show m + 1 + n + 1 = (m + n) + 2 by omega]
    exact hstep

/-- Smoothness of `iteratedPolar m n f` on an open subset `U ⊆ ℂ \ {0}`. -/
theorem contDiffOn_iteratedPolar {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUne : U ⊆ {z : ℂ | z ≠ 0}) {k m n : ℕ} (hf : ContDiffOn ℝ k f U) (hmn : m + n ≤ k) :
    ContDiffOn ℝ (k - (m + n) : ℕ) (iteratedPolar m n f) U := by
  obtain ⟨c, hc, hce⟩ := exists_iteratedPolar_eq_sum_iteratedWirtinger m n
  have hf_sub : ContDiffOn ℝ (m + n : ℕ) f U := hf.of_le (by norm_cast)
  refine (ContDiffOn.sum fun s hs ↦ ContDiffOn.sum fun p hp ↦ ?_).congr
    (fun z hz ↦ hce hU hUne hf_sub z hz)
  have hle : p.1 + p.2 ≤ m + n := by
    rw [Finset.mem_antidiagonal] at hp; rw [Finset.mem_range] at hs; omega
  exact ((hc p.1 p.2).of_le (by simp) |>.mono hUne).mul
    ((contDiffOn_iteratedWirtinger hU hf (by omega)).of_le (by norm_cast; omega))

/-- Linearity and product rules for polar angular and radial derivatives. -/
theorem polarAngularDeriv_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    polarAngularDeriv (fun w ↦ f w + g w) z = polarAngularDeriv f z + polarAngularDeriv g z := by
  rw [polarAngularDeriv_eq_wirtinger (hf.fun_add hg), polarAngularDeriv_eq_wirtinger hf,
    polarAngularDeriv_eq_wirtinger hg, wirtingerPartial_add hf hg, wirtingerConjPartial_add hf hg]
  ring

theorem polarAngularDeriv_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    polarAngularDeriv (fun w ↦ c * f w) z = c * polarAngularDeriv f z := by
  rw [polarAngularDeriv_eq_wirtinger ((differentiableAt_const c).fun_mul hf),
    polarAngularDeriv_eq_wirtinger hf, wirtingerPartial_const_mul c hf,
    wirtingerConjPartial_const_mul]
  ring

theorem polarAngularDeriv_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    polarAngularDeriv (fun w ↦ f w * g w) z =
      polarAngularDeriv f z * g z + f z * polarAngularDeriv g z := by
  rw [polarAngularDeriv_eq_wirtinger (hf.fun_mul hg), polarAngularDeriv_eq_wirtinger hf,
    polarAngularDeriv_eq_wirtinger hg, wirtingerPartial_mul hf hg, wirtingerConjPartial_mul hf hg]
  ring

theorem polarAngularDeriv_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    polarAngularDeriv (fun w ↦ conj (f w)) z = conj (polarAngularDeriv f z) := by
  have hcd : DifferentiableAt ℝ (fun w ↦ conj (f w)) z :=
    Complex.conjCLE.differentiableAt.comp z hf
  rw [polarAngularDeriv_eq_wirtinger hcd, polarAngularDeriv_eq_wirtinger hf,
    wirtingerPartial_conj hf, wirtingerConjPartial_conj hf]
  simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_conj]; ring

theorem polarRadialDeriv_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hz : z ≠ 0) :
    polarRadialDeriv (fun w ↦ f w + g w) z = polarRadialDeriv f z + polarRadialDeriv g z := by
  rw [polarRadialDeriv_eq_wirtinger (hf.fun_add hg) hz, polarRadialDeriv_eq_wirtinger hf hz,
    polarRadialDeriv_eq_wirtinger hg hz, wirtingerPartial_add hf hg, wirtingerConjPartial_add hf hg]
  ring

theorem polarRadialDeriv_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hz : z ≠ 0) :
    polarRadialDeriv (fun w ↦ c * f w) z = c * polarRadialDeriv f z := by
  rw [polarRadialDeriv_eq_wirtinger ((differentiableAt_const c).fun_mul hf) hz,
    polarRadialDeriv_eq_wirtinger hf hz, wirtingerPartial_const_mul c hf,
    wirtingerConjPartial_const_mul]
  ring

theorem polarRadialDeriv_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hz : z ≠ 0) :
    polarRadialDeriv (fun w ↦ f w * g w) z =
      polarRadialDeriv f z * g z + f z * polarRadialDeriv g z := by
  rw [polarRadialDeriv_eq_wirtinger (hf.fun_mul hg) hz, polarRadialDeriv_eq_wirtinger hf hz,
    polarRadialDeriv_eq_wirtinger hg hz, wirtingerPartial_mul hf hg, wirtingerConjPartial_mul hf hg]
  ring

theorem polarRadialDeriv_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hz : z ≠ 0) :
    polarRadialDeriv (fun w ↦ conj (f w)) z = conj (polarRadialDeriv f z) := by
  have hcd : DifferentiableAt ℝ (fun w ↦ conj (f w)) z :=
    Complex.conjCLE.differentiableAt.comp z hf
  rw [polarRadialDeriv_eq_wirtinger hcd hz, polarRadialDeriv_eq_wirtinger hf hz,
    wirtingerPartial_conj hf, wirtingerConjPartial_conj hf]
  simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_conj]; ring

private lemma polarAngularDeriv_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    polarAngularDeriv f z = polarAngularDeriv g z := by
  rw [polarAngularDeriv_apply, polarAngularDeriv_apply]
  refine Filter.EventuallyEq.deriv_eq ?_
  have hcont : ContinuousAt (fun θ : ℝ ↦ z * Complex.exp (Complex.I * (θ : ℂ))) 0 :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).continuousAt
  have h0 : z * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = z := by simp
  rw [← h0] at h
  exact hcont.eventually h

private lemma polarRadialDeriv_congr {f g : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (h : f =ᶠ[𝓝 z] g) :
    polarRadialDeriv f z = polarRadialDeriv g z := by
  rw [polarRadialDeriv_apply, polarRadialDeriv_apply]
  refine Filter.EventuallyEq.deriv_eq ?_
  have hcont : ContinuousAt (fun t : ℝ ↦ ((‖z‖ + t : ℝ) : ℂ) * (z / (‖z‖ : ℂ))) 0 :=
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
      continuous_const).continuousAt
  have h0 : ((‖z‖ + (0 : ℝ) : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) = z := by
    simp [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
  rw [← h0] at h
  exact hcont.eventually h

/-- Right-successor identity `iteratedPolar m (n + 1) f z = D_τ (iteratedPolar m n f) z` on
`C^{m+n+1}` functions on an open set `U ⊆ ℂ \ {0}`. -/
theorem iteratedPolar_succ_right {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUne : U ⊆ {z : ℂ | z ≠ 0}) {m n : ℕ} (hf : ContDiffOn ℝ (m + n + 1 : ℕ) f U)
    {z : ℂ} (hz : z ∈ U) :
    iteratedPolar m (n + 1) f z = polarAngularDeriv (iteratedPolar m n f) z := by
  induction m generalizing z with
  | zero => rw [iteratedPolar_zero_succ]
  | succ m ih =>
    have hf_sub : ContDiffOn ℝ (m + n + 1 : ℕ) f U := hf.of_le (by norm_cast; omega)
    have hev : iteratedPolar m (n + 1) f =ᶠ[𝓝 z] polarAngularDeriv (iteratedPolar m n f) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hf_sub hw
    have hcd2 : ContDiffAt ℝ 2 (iteratedPolar m n f) z := by
      have := contDiffOn_iteratedPolar hU hUne hf (m := m) (n := n) (by omega)
      exact (this.of_le (by norm_cast; omega)).contDiffAt (hU.mem_nhds hz)
    rw [iteratedPolar_succ_left, polarRadialDeriv_congr (hUne hz) hev,
      polarRadialDeriv_polarAngularDeriv_comm hcd2 (hUne hz), ← iteratedPolar_succ_left]

end Complex

