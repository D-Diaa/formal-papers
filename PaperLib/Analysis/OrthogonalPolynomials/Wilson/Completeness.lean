module

public import PaperLib.Analysis.OrthogonalPolynomials.Wilson.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import TauCeti.Probability.Moments.VanishingMoments

/-!
# Wilson Polynomials: `L²` Completeness and Hilbert Bases

This module proves completeness of the four-parameter Wilson polynomials in
`Lp ℂ 2 (wilsonMeasure a b c d)` and in the positively scaled spaces
`Lp ℂ 2 (ENNReal.ofReal s • wilsonMeasure a b c d)` for real parameters `a, b, c, d > 0` and
`s > 0`, building on `PaperLib.Analysis.OrthogonalPolynomials.Wilson.Basic` and an
exponential-moment vanishing-moments criterion.

## Main declarations

* `Polynomial.memLp_eval_sq_wilsonMeasure`, `Polynomial.memLp_normalizedWilsonPoly_sq`,
  `Polynomial.orthonormalWilsonLp`, `Polynomial.orthonormalWilsonLp_def`,
  `Polynomial.coeFn_orthonormalWilsonLp`, `Polynomial.orthonormal_orthonormalWilsonLp`,
  `Polynomial.orthogonal_span_orthonormalWilsonLp_eq_bot`,
  `Polynomial.dense_span_orthonormalWilsonLp`, `Polynomial.wilsonHilbertBasis`,
  `Polynomial.coe_wilsonHilbertBasis`, `Polynomial.coeFn_wilsonHilbertBasis`.
* `Polynomial.memLp_normalizedWilsonPoly_sq_smul`, `Polynomial.orthonormalWilsonSmulLp`,
  `Polynomial.orthonormalWilsonSmulLp_def`, `Polynomial.coeFn_orthonormalWilsonSmulLp`,
  `Polynomial.orthonormal_orthonormalWilsonSmulLp`,
  `Polynomial.orthogonal_span_orthonormalWilsonSmulLp_eq_bot`,
  `Polynomial.wilsonSmulHilbertBasis`, `Polynomial.coe_wilsonSmulHilbertBasis`,
  `Polynomial.coeFn_wilsonSmulHilbertBasis`.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped Real ComplexConjugate Nat InnerProductSpace

namespace Polynomial

private lemma sqrt_inv_mul_self_eq_one' {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ * x = 1 := by
  rw [← mul_inv, Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']

private lemma wilsonMeasure_eq_restrict_even (a b c d : ℝ) :
    wilsonMeasure a b c d = (wilsonEvenMeasure a b c d).restrict (Set.Ioi 0) := by
  rw [wilsonMeasure_def, wilsonEvenMeasure_def, restrict_withDensity measurableSet_Ioi]

/-- Every polynomial evaluated at `x ^ 2` belongs to `L²(wilsonMeasure a b c d)` over `ℂ`. -/
theorem memLp_eval_sq_wilsonMeasure {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (p : ℝ[X]) :
    MemLp (fun x : ℝ ↦ ((p.eval (x ^ 2) : ℝ) : ℂ)) 2 (wilsonMeasure a b c d) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ((p.eval (x ^ 2) : ℝ) : ℂ))
      (wilsonMeasure a b c d) :=
    (Complex.continuous_ofReal.comp (p.continuous.comp (continuous_pow 2))).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  rw [wilsonMeasure_def, integrable_withDensity_iff
    ((measurable_wilsonWeight a b c d).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ((integrable_eval_sq_mul_wilsonWeight ha hb hc hd (p ^ 2)).integrableOn
    (s := Set.Ioi (0 : ℝ))).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (wilsonWeight_nonneg a b c d x), eval_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- Each normalized Wilson polynomial lies in `L²(wilsonMeasure a b c d)`. -/
theorem memLp_normalizedWilsonPoly_sq {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    MemLp (fun x : ℝ ↦ (((normalizedWilsonPoly a b c d n).eval (x ^ 2) : ℝ) : ℂ)) 2
      (wilsonMeasure a b c d) :=
  memLp_eval_sq_wilsonMeasure ha hb hc hd (normalizedWilsonPoly a b c d n)

/-- The `n`-th orthonormal Wilson polynomial vector in `Lp ℂ 2 (wilsonMeasure a b c d)`. -/
noncomputable def orthonormalWilsonLp (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    Lp ℂ 2 (wilsonMeasure a b c d) :=
  (((Real.sqrt (wilsonNormSq a b c d n))⁻¹ : ℝ) : ℂ) •
    (memLp_normalizedWilsonPoly_sq ha hb hc hd n).toLp
      (fun x : ℝ ↦ (((normalizedWilsonPoly a b c d n).eval (x ^ 2) : ℝ) : ℂ))

/-- Definitional expansion of `Polynomial.orthonormalWilsonLp`. -/
theorem orthonormalWilsonLp_def (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    orthonormalWilsonLp a b c d ha hb hc hd n =
      (((Real.sqrt (wilsonNormSq a b c d n))⁻¹ : ℝ) : ℂ) •
        (memLp_normalizedWilsonPoly_sq ha hb hc hd n).toLp
          (fun x : ℝ ↦ (((normalizedWilsonPoly a b c d n).eval (x ^ 2) : ℝ) : ℂ)) := by rfl

/-- Almost-everywhere pointwise representative of `orthonormalWilsonLp`. -/
theorem coeFn_orthonormalWilsonLp (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    (orthonormalWilsonLp a b c d ha hb hc hd n : ℝ → ℂ) =ᵐ[wilsonMeasure a b c d]
      fun x : ℝ ↦
        (((normalizedWilsonPoly a b c d n).eval (x ^ 2) /
          Real.sqrt (wilsonNormSq a b c d n) : ℝ) : ℂ) := by
  rw [orthonormalWilsonLp_def]
  filter_upwards [Lp.coeFn_smul (((Real.sqrt (wilsonNormSq a b c d n))⁻¹ : ℝ) : ℂ)
      ((memLp_normalizedWilsonPoly_sq ha hb hc hd n).toLp _),
    (memLp_normalizedWilsonPoly_sq ha hb hc hd n).coeFn_toLp] with x hx1 hx2
  simp only [hx1, Pi.smul_apply, smul_eq_mul, hx2]; rw [div_eq_inv_mul, Complex.ofReal_mul]

private lemma integral_wilsonMeasure_ofReal {a b c d : ℝ} (f : ℝ → ℝ) :
    ∫ x, (f x : ℂ) ∂(wilsonMeasure a b c d) =
      ((∫ x in Set.Ioi (0 : ℝ), f x * wilsonWeight a b c d x : ℝ) : ℂ) := by
  rw [wilsonMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_wilsonWeight a b c d).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [show (fun x : ℝ ↦ (ENNReal.ofReal (wilsonWeight a b c d x)).toReal • (f x : ℂ)) =
      fun x : ℝ ↦ ((f x * wilsonWeight a b c d x : ℝ) : ℂ) by
        ext x; rw [ENNReal.toReal_ofReal (wilsonWeight_nonneg a b c d x), Complex.real_smul,
          Complex.ofReal_mul, mul_comm],
    integral_complex_ofReal]

private lemma integral_wilsonMeasure_div_pair {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (dm dn : ℝ) (m n : ℕ) :
    ∫ x, ((((normalizedWilsonPoly a b c d m).eval (x ^ 2) / dm) *
        ((normalizedWilsonPoly a b c d n).eval (x ^ 2) / dn) : ℝ) : ℂ)
        ∂(wilsonMeasure a b c d) =
      (((dm⁻¹ * dn⁻¹) * (if m = n then wilsonNormSq a b c d n else 0) : ℝ) : ℂ) := by
  rw [integral_wilsonMeasure_ofReal]; congr 1
  rw [show (∫ x in Set.Ioi (0 : ℝ),
        ((normalizedWilsonPoly a b c d m).eval (x ^ 2) / dm) *
          ((normalizedWilsonPoly a b c d n).eval (x ^ 2) / dn) * wilsonWeight a b c d x) =
      (dm⁻¹ * dn⁻¹) * ∫ x in Set.Ioi (0 : ℝ),
        (normalizedWilsonPoly a b c d m).eval (x ^ 2) *
          (normalizedWilsonPoly a b c d n).eval (x ^ 2) * wilsonWeight a b c d x by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring,
    integral_Ioi_normalizedWilsonPoly_mul ha hb hc hd m n]

/-- The family `orthonormalWilsonLp` is orthonormal in `Lp ℂ 2 (wilsonMeasure a b c d)`. -/
theorem orthonormal_orthonormalWilsonLp {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Orthonormal ℂ (orthonormalWilsonLp a b c d ha hb hc hd) := by
  rw [orthonormal_iff_ite]; intro m n; rw [L2.inner_def]
  have hae : (fun x : ℝ ↦ inner ℂ (orthonormalWilsonLp a b c d ha hb hc hd m x)
      (orthonormalWilsonLp a b c d ha hb hc hd n x)) =ᵐ[wilsonMeasure a b c d]
      fun x : ℝ ↦ ((((normalizedWilsonPoly a b c d m).eval (x ^ 2) /
          Real.sqrt (wilsonNormSq a b c d m)) *
        ((normalizedWilsonPoly a b c d n).eval (x ^ 2) /
          Real.sqrt (wilsonNormSq a b c d n)) : ℝ) : ℂ) := by
    filter_upwards [coeFn_orthonormalWilsonLp a b c d ha hb hc hd m,
      coeFn_orthonormalWilsonLp a b c d ha hb hc hd n] with x hxm hxn
    rw [hxm, hxn, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [integral_congr_ae hae, integral_wilsonMeasure_div_pair ha hb hc hd]
  split_ifs with h
  · subst h; rw [sqrt_inv_mul_self_eq_one' (wilsonNormSq_pos ha hb hc hd m), Complex.ofReal_one]
  · simp

private lemma integral_odd_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hodd : ∀ x, f (-x) = -f x) : ∫ x : ℝ, f x = 0 := by
  have hneg : ∫ x : ℝ, f (-x) = ∫ x : ℝ, f x := by
    simpa [sub_zero] using integral_sub_left_eq_self (μ := volume) f 0
  simp_rw [hodd, integral_neg] at hneg
  have h2 : (2 : ℝ) • ∫ x : ℝ, f x = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg.symm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma Iio_union_Ioi_ae_eq_univ :
    (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) =ᵐ[volume] Set.univ := by
  rw [ae_eq_univ]
  have hsub : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0)ᶜ = ({0} : Set ℝ) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff]
    exact ⟨fun h ↦ le_antisymm (not_lt.mp fun hgt ↦ h (Or.inr hgt))
      (not_lt.mp fun hlt ↦ h (Or.inl hlt)), fun h0 ↦ by subst h0; simp⟩
  rw [hsub, Real.volume_singleton]

private lemma integral_even_eq_two_smul_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hint : IntegrableOn f (Set.Ioi 0) volume) (heven : ∀ x, f (-x) = f x) :
    ∫ x : ℝ, f x = (2 : ℝ) • ∫ x in Set.Ioi (0 : ℝ), f x := by
  have hneg_eq : ∫ x in Set.Iio (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ) f
    simp only [neg_zero, heven] at h1; rw [setIntegral_congr_set Iio_ae_eq_Iic, ← h1]
  have hint_neg : IntegrableOn f (Set.Iio (0 : ℝ)) volume := by
    have h0 : IntegrableOn (fun x ↦ f (-x)) (Set.Ioi 0) volume :=
      hint.congr (ae_of_all _ fun x ↦ (heven x).symm)
    have hpre : (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio 0 := by ext x; simp
    simpa [hpre] using h0.comp_neg
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_gt hx1 hx2
  rw [← setIntegral_univ, ← setIntegral_congr_set Iio_union_Ioi_ae_eq_univ,
    setIntegral_union hdisj measurableSet_Ioi hint_neg hint, hneg_eq, two_smul]

/-- **Completeness of Wilson polynomials in `L²(wilsonMeasure a b c d)`**: the orthogonal
complement of `span ℂ (range (orthonormalWilsonLp ...))` is trivial. -/
theorem orthogonal_span_orthonormalWilsonLp_eq_bot {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (Submodule.span ℂ (Set.range (orthonormalWilsonLp a b c d ha hb hc hd)))ᗮ = ⊥ := by
  set μ := wilsonMeasure a b c d
  set ν := wilsonEvenMeasure a b c d
  rw [Submodule.eq_bot_iff]; intro g hg
  have hpoly_zero : ∀ n : ℕ,
      ∫ x, (((normalizedWilsonPoly a b c d n).eval (x ^ 2) : ℝ) : ℂ) * g x ∂μ = 0 := by
    intro n
    have horth : inner ℂ (orthonormalWilsonLp a b c d ha hb hc hd n) g = 0 :=
      (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [L2.inner_def] at horth
    have hae : (fun x : ℝ ↦ inner ℂ (orthonormalWilsonLp a b c d ha hb hc hd n x) (g x))
        =ᵐ[μ] fun x : ℝ ↦ (((Real.sqrt (wilsonNormSq a b c d n))⁻¹ : ℝ) : ℂ) *
          ((((normalizedWilsonPoly a b c d n).eval (x ^ 2) : ℝ) : ℂ) * g x) := by
      filter_upwards [coeFn_orthonormalWilsonLp a b c d ha hb hc hd n] with x hx
      rw [hx, RCLike.inner_apply, Complex.conj_ofReal, div_eq_inv_mul, Complex.ofReal_mul]; ring
    rw [integral_congr_ae hae, integral_const_mul] at horth
    exact (mul_eq_zero.mp horth).resolve_left <| Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (Real.sqrt_pos.mpr (wilsonNormSq_pos ha hb hc hd n)).ne')
  have heven_mom : ∀ k : ℕ, ∫ x, ((x : ℂ) ^ (2 * k)) * g x ∂μ = 0 := fun k ↦ by
    obtain ⟨c_coeff, hc_eq⟩ := exists_sum_normalizedWilsonPoly_of_degree_le ha hb hc hd
      (degree_X_pow_le k)
    have hfun : (fun x : ℝ ↦ ((x : ℂ) ^ (2 * k)) * g x) =
        fun x : ℝ ↦ ∑ j ∈ range (k + 1), (c_coeff j : ℂ) *
          ((((normalizedWilsonPoly a b c d j).eval (x ^ 2) : ℝ) : ℂ) * g x) := by
      ext x
      have hev := congrArg (eval (x ^ 2)) hc_eq
      rw [eval_pow, eval_X, ← pow_mul, eval_finsetSum] at hev
      have hcast := congrArg Complex.ofReal hev
      simp only [Complex.ofReal_pow, Complex.ofReal_sum, eval_mul, eval_C,
        Complex.ofReal_mul] at hcast
      rw [hcast, sum_mul]; exact sum_congr rfl fun j _ ↦ by ring
    have hint_j : ∀ j ∈ range (k + 1), Integrable (fun x : ℝ ↦ (c_coeff j : ℂ) *
        ((((normalizedWilsonPoly a b c d j).eval (x ^ 2) : ℝ) : ℂ) * g x)) μ := fun j _ ↦ by
      simpa only [Pi.mul_def] using
        ((memLp_normalizedWilsonPoly_sq ha hb hc hd j).integrable_mul (Lp.memLp g)).const_mul _
    rw [hfun, integral_finsetSum _ hint_j]
    exact sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hpoly_zero j, mul_zero]
  let g₀ : ℝ → ℂ := (Lp.aestronglyMeasurable g).mk g
  have hg₀_meas : StronglyMeasurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hg₀_ae : (g : ℝ → ℂ) =ᵐ[μ] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  let G : ℝ → ℂ := fun x ↦ if 0 < x then g₀ x else if x < 0 then g₀ (-x) else 0
  have hG_even : ∀ x : ℝ, G (-x) = G x := fun x ↦ by
    dsimp only [G]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [ite_eq_left (neg_pos.mpr hx), ite_eq_right (not_lt_of_gt hx), ite_eq_left hx]
    · simp
    · rw [ite_eq_right (not_lt_of_gt (neg_lt_zero.mpr hx)), ite_eq_left (neg_lt_zero.mpr hx),
        ite_eq_left hx, neg_neg]
  have hG_meas : StronglyMeasurable G :=
    StronglyMeasurable.ite measurableSet_Ioi hg₀_meas
      (StronglyMeasurable.ite measurableSet_Iio (hg₀_meas.comp_measurable measurable_neg)
        stronglyMeasurable_const)
  have hg₀_sq_int : IntegrableOn (fun x : ℝ ↦ ‖g₀ x‖ ^ 2 * wilsonWeight a b c d x)
      (Set.Ioi 0) volume := by
    have hg₀_lp : MemLp g₀ 2 μ := (Lp.memLp g).ae_eq hg₀_ae
    have hsq := (memLp_two_iff_integrable_sq_norm hg₀_lp.aestronglyMeasurable).mp hg₀_lp
    rw [show μ = wilsonMeasure a b c d by rfl, wilsonMeasure_def, integrable_withDensity_iff
      ((measurable_wilsonWeight a b c d).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq
    exact hsq.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (wilsonWeight_nonneg a b c d x)])
  have hG_lp : MemLp G 2 ν := by
    refine (memLp_two_iff_integrable_sq_norm hG_meas.aestronglyMeasurable).mpr ?_
    rw [show ν = wilsonEvenMeasure a b c d by rfl, wilsonEvenMeasure_def,
      integrable_withDensity_iff ((measurable_wilsonWeight a b c d).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpos : IntegrableOn (fun x : ℝ ↦
        ‖G x‖ ^ 2 * (ENNReal.ofReal (wilsonWeight a b c d x)).toReal) (Set.Ioi 0) volume :=
      hg₀_sq_int.congr_fun (fun x hx ↦ by
        have hx' : 0 < x := hx
        dsimp only [G]; rw [ite_eq_left hx', ENNReal.toReal_ofReal (wilsonWeight_nonneg a b c d x)])
        measurableSet_Ioi
    have hneg : IntegrableOn (fun x : ℝ ↦
        ‖G x‖ ^ 2 * (ENNReal.ofReal (wilsonWeight a b c d x)).toReal) (Set.Iio 0) volume := by
      have h0 : IntegrableOn (fun x : ℝ ↦
          ‖G (-x)‖ ^ 2 * (ENNReal.ofReal (wilsonWeight a b c d (-x))).toReal)
          (Set.Ioi 0) volume :=
        hpos.congr (ae_of_all _ fun x ↦ by dsimp only; rw [wilsonWeight_even, hG_even])
      have hpre : (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio 0 := by ext x; simp
      simpa [hpre] using h0.comp_neg
    rw [← integrableOn_univ]
    exact (hneg.union hpos).congr_set_ae Iio_union_Ioi_ae_eq_univ.symm
  have hG_mom : ∀ m : ℕ, ∫ x, (algebraMap ℝ ℂ x) ^ m * G x ∂ν = 0 := fun m ↦ by
    have hint_m : Integrable (fun x : ℝ ↦ (algebraMap ℝ ℂ x) ^ m * G x) ν := by
      have hexp := exists_pos_integrable_exp_mul_abs_wilsonEvenMeasure ha hb hc hd
      have hpow_lp : MemLp (fun x : ℝ ↦ (algebraMap ℝ ℂ x) ^ m) 2 ν := by
        have hmeas_p : AEStronglyMeasurable (fun x : ℝ ↦ (algebraMap ℝ ℂ x) ^ m) ν :=
          (Complex.continuous_ofReal.pow m).aestronglyMeasurable
        refine (memLp_two_iff_integrable_sq_norm hmeas_p).mpr ?_
        refine (TauCeti.integrable_pow_of_exp_moment hexp (2 * m)).congr (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Complex.coe_algebraMap, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          ← pow_mul |x|, mul_comm m 2, pow_mul |x|, sq_abs, ← pow_mul]
      simpa only [Pi.mul_def] using hpow_lp.integrable_mul hG_lp
    rw [show ν = wilsonEvenMeasure a b c d by rfl, wilsonEvenMeasure_def,
      integrable_withDensity_iff_integrable_smul' (measurable_wilsonWeight a b c d).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_m
    rw [show ν = wilsonEvenMeasure a b c d by rfl, wilsonEvenMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (measurable_wilsonWeight a b c d).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hev : ∀ x : ℝ, (ENNReal.ofReal (wilsonWeight a b c d (-x))).toReal •
          ((algebraMap ℝ ℂ (-x)) ^ (2 * k) * G (-x)) =
          (ENNReal.ofReal (wilsonWeight a b c d x)).toReal •
          ((algebraMap ℝ ℂ x) ^ (2 * k) * G x) := fun x ↦ by
        rw [wilsonWeight_even, hG_even, map_neg, neg_pow, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [integral_even_eq_two_smul_Ioi hint_m.integrableOn hev]
      have hIoi : ∫ x in Set.Ioi (0 : ℝ), (ENNReal.ofReal (wilsonWeight a b c d x)).toReal •
            ((algebraMap ℝ ℂ x) ^ (2 * k) * G x) =
          ∫ x, ((x : ℂ) ^ (2 * k)) * g x ∂μ := by
        have h1 : ∫ x in Set.Ioi (0 : ℝ), (ENNReal.ofReal (wilsonWeight a b c d x)).toReal •
              ((algebraMap ℝ ℂ x) ^ (2 * k) * G x) =
            ∫ x, ((x : ℂ) ^ (2 * k)) * g₀ x ∂μ := by
          rw [show μ = wilsonMeasure a b c d by rfl, wilsonMeasure_def,
            integral_withDensity_eq_integral_toReal_smul
              (measurable_wilsonWeight a b c d).ennreal_ofReal
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
          have hx' : 0 < x := hx; dsimp only [G]; rw [ite_eq_left hx']; rfl
        rw [h1]; exact integral_congr_ae (by filter_upwards [hg₀_ae] with x hx; rw [hx])
      rw [hIoi, heven_mom k, smul_zero]
    · exact integral_odd_eq_zero fun x ↦ by
        rw [wilsonWeight_even, hG_even, map_neg, neg_pow, pow_succ, pow_mul, neg_one_sq,
          one_pow, one_mul, neg_mul, neg_mul, one_mul, smul_neg]
  have hG_zero : G =ᵐ[ν] 0 :=
    TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp
      (exists_pos_integrable_exp_mul_abs_wilsonEvenMeasure ha hb hc hd) hG_lp hG_mom
  have hG_zero_μ : G =ᵐ[μ] 0 := by
    rw [show μ = ν.restrict (Set.Ioi 0) from wilsonMeasure_eq_restrict_even a b c d]
    exact ae_restrict_of_ae hG_zero
  have hpos_ae : ∀ᵐ x ∂μ, (0 : ℝ) < x := by
    rw [show μ = ν.restrict (Set.Ioi 0) from wilsonMeasure_eq_restrict_even a b c d]
    exact ae_restrict_mem measurableSet_Ioi
  exact Lp.ext <| by
    filter_upwards [hg₀_ae, hG_zero_μ, hpos_ae, Lp.coeFn_zero ℂ 2 μ] with x h1 h2 h3 h4
    rw [h4, h1]; have hGx : G x = 0 := h2; dsimp only [G] at hGx; rwa [ite_eq_left h3] at hGx

/-- The complex linear span of `orthonormalWilsonLp` is dense in `Lp ℂ 2 (wilsonMeasure ...)`. -/
theorem dense_span_orthonormalWilsonLp {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Dense (Submodule.span ℂ (Set.range (orthonormalWilsonLp a b c d ha hb hc hd)) :
      Set (Lp ℂ 2 (wilsonMeasure a b c d))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  exact orthogonal_span_orthonormalWilsonLp_eq_bot ha hb hc hd

/-- **Hilbert basis of `Lp ℂ 2 (wilsonMeasure a b c d)`** formed by the orthonormal Wilson
polynomials for `a, b, c, d > 0`. -/
noncomputable def wilsonHilbertBasis (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (wilsonMeasure a b c d)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_orthonormalWilsonLp ha hb hc hd)
    (orthogonal_span_orthonormalWilsonLp_eq_bot ha hb hc hd)

/-- The basis vectors of `wilsonHilbertBasis` are `orthonormalWilsonLp`. -/
@[simp]
theorem coe_wilsonHilbertBasis (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ⇑(wilsonHilbertBasis a b c d ha hb hc hd) = orthonormalWilsonLp a b c d ha hb hc hd :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Almost-everywhere representative of the `n`-th basis vector of `wilsonHilbertBasis`. -/
theorem coeFn_wilsonHilbertBasis (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    (wilsonHilbertBasis a b c d ha hb hc hd n : ℝ → ℂ) =ᵐ[wilsonMeasure a b c d]
      fun x : ℝ ↦
        (((normalizedWilsonPoly a b c d n).eval (x ^ 2) /
          Real.sqrt (wilsonNormSq a b c d n) : ℝ) : ℂ) := by
  rw [coe_wilsonHilbertBasis]; exact coeFn_orthonormalWilsonLp a b c d ha hb hc hd n

/-! ### Scaled-Measure Completeness Corollary -/

/-- Each normalized Wilson polynomial lies in `L²(ENNReal.ofReal s • wilsonMeasure a b c d)`. -/
theorem memLp_normalizedWilsonPoly_sq_smul {a b c d s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    MemLp (fun x : ℝ ↦ (((normalizedWilsonPoly a b c d n).eval (x ^ 2) : ℝ) : ℂ)) 2
      (ENNReal.ofReal s • wilsonMeasure a b c d) :=
  (memLp_normalizedWilsonPoly_sq ha hb hc hd n).smul_measure ENNReal.ofReal_ne_top

/-- The `n`-th orthonormal Wilson vector for `ENNReal.ofReal s • wilsonMeasure a b c d`. -/
noncomputable def orthonormalWilsonSmulLp (a b c d s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    Lp ℂ 2 (ENNReal.ofReal s • wilsonMeasure a b c d) :=
  (((Real.sqrt (s * wilsonNormSq a b c d n))⁻¹ : ℝ) : ℂ) •
    (memLp_normalizedWilsonPoly_sq_smul (s := s) ha hb hc hd n).toLp
      (fun x : ℝ ↦ (((normalizedWilsonPoly a b c d n).eval (x ^ 2) : ℝ) : ℂ))

/-- Definitional expansion of `Polynomial.orthonormalWilsonSmulLp`. -/
theorem orthonormalWilsonSmulLp_def (a b c d s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    orthonormalWilsonSmulLp a b c d s ha hb hc hd n =
      (((Real.sqrt (s * wilsonNormSq a b c d n))⁻¹ : ℝ) : ℂ) •
        (memLp_normalizedWilsonPoly_sq_smul (s := s) ha hb hc hd n).toLp
          (fun x : ℝ ↦ (((normalizedWilsonPoly a b c d n).eval (x ^ 2) : ℝ) : ℂ)) := by rfl

/-- Almost-everywhere representative of `orthonormalWilsonSmulLp`. -/
theorem coeFn_orthonormalWilsonSmulLp (a b c d s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    (orthonormalWilsonSmulLp a b c d s ha hb hc hd n : ℝ → ℂ) =ᵐ[
        ENNReal.ofReal s • wilsonMeasure a b c d]
      fun x : ℝ ↦
        (((normalizedWilsonPoly a b c d n).eval (x ^ 2) /
          Real.sqrt (s * wilsonNormSq a b c d n) : ℝ) : ℂ) := by
  rw [orthonormalWilsonSmulLp_def]
  filter_upwards [Lp.coeFn_smul (((Real.sqrt (s * wilsonNormSq a b c d n))⁻¹ : ℝ) : ℂ)
      ((memLp_normalizedWilsonPoly_sq_smul (s := s) ha hb hc hd n).toLp _),
    (memLp_normalizedWilsonPoly_sq_smul (s := s) ha hb hc hd n).coeFn_toLp] with x hx1 hx2
  simp only [hx1, Pi.smul_apply, smul_eq_mul, hx2]; rw [div_eq_inv_mul, Complex.ofReal_mul]

/-- The scaled family `orthonormalWilsonSmulLp` is orthonormal for `s > 0`. -/
theorem orthonormal_orthonormalWilsonSmulLp {a b c d s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) :
    Orthonormal ℂ (orthonormalWilsonSmulLp a b c d s ha hb hc hd) := by
  rw [orthonormal_iff_ite]; intro m n; rw [L2.inner_def]
  have hae : (fun x : ℝ ↦ inner ℂ (orthonormalWilsonSmulLp a b c d s ha hb hc hd m x)
      (orthonormalWilsonSmulLp a b c d s ha hb hc hd n x)) =ᵐ[
        ENNReal.ofReal s • wilsonMeasure a b c d]
      fun x : ℝ ↦ ((((normalizedWilsonPoly a b c d m).eval (x ^ 2) /
          Real.sqrt (s * wilsonNormSq a b c d m)) *
        ((normalizedWilsonPoly a b c d n).eval (x ^ 2) /
          Real.sqrt (s * wilsonNormSq a b c d n)) : ℝ) : ℂ) := by
    filter_upwards [coeFn_orthonormalWilsonSmulLp a b c d s ha hb hc hd m,
      coeFn_orthonormalWilsonSmulLp a b c d s ha hb hc hd n] with x hxm hxn
    rw [hxm, hxn, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [integral_congr_ae hae, integral_smul_measure, ENNReal.toReal_ofReal hs.le,
    integral_wilsonMeasure_div_pair ha hb hc hd]
  split_ifs with h
  · subst h
    rw [Complex.real_smul, ← Complex.ofReal_mul,
      show s * ((Real.sqrt (s * wilsonNormSq a b c d m))⁻¹ *
        (Real.sqrt (s * wilsonNormSq a b c d m))⁻¹ * wilsonNormSq a b c d m) =
        (Real.sqrt (s * wilsonNormSq a b c d m))⁻¹ *
        (Real.sqrt (s * wilsonNormSq a b c d m))⁻¹ * (s * wilsonNormSq a b c d m) by ring,
      sqrt_inv_mul_self_eq_one' (mul_pos hs (wilsonNormSq_pos ha hb hc hd m)), Complex.ofReal_one]
  · simp

/-- Completeness of `orthonormalWilsonSmulLp` for `ENNReal.ofReal s • wilsonMeasure`. -/
theorem orthogonal_span_orthonormalWilsonSmulLp_eq_bot {a b c d s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) :
    (Submodule.span ℂ (Set.range (orthonormalWilsonSmulLp a b c d s ha hb hc hd)))ᗮ = ⊥ := by
  set μ := wilsonMeasure a b c d
  set c_s : ENNReal := ENNReal.ofReal s
  rw [Submodule.eq_bot_iff]; intro g hg
  have hg_mu : MemLp (g : ℝ → ℂ) 2 μ := by
    have hinv : ENNReal.ofReal s⁻¹ • (c_s • μ) = μ := by
      rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), inv_mul_cancel₀ hs.ne',
        ENNReal.ofReal_one, one_smul]
    rw [← hinv]; exact (Lp.memLp g).smul_measure ENNReal.ofReal_ne_top
  let g' : Lp ℂ 2 μ := hg_mu.toLp (g : ℝ → ℂ)
  have hg'_orth : g' ∈
      (Submodule.span ℂ (Set.range (orthonormalWilsonLp a b c d ha hb hc hd)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    refine Submodule.span_induction (p := fun v _ ↦ inner ℂ v g' = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨n, rfl⟩
      have horth : inner ℂ (orthonormalWilsonSmulLp a b c d s ha hb hc hd n) g = 0 :=
        (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨n, rfl⟩)
      rw [L2.inner_def] at horth ⊢
      have hae_s : (fun x : ℝ ↦
          inner ℂ (orthonormalWilsonSmulLp a b c d s ha hb hc hd n x) (g x)) =ᵐ[c_s • μ]
          fun x : ℝ ↦ (((Real.sqrt (s * wilsonNormSq a b c d n))⁻¹ : ℝ) : ℂ) *
            ((((normalizedWilsonPoly a b c d n).eval (x ^ 2) : ℝ) : ℂ) * g x) := by
        filter_upwards [coeFn_orthonormalWilsonSmulLp a b c d s ha hb hc hd n] with x hx
        rw [hx, RCLike.inner_apply, Complex.conj_ofReal, div_eq_inv_mul, Complex.ofReal_mul]; ring
      rw [integral_congr_ae hae_s, integral_smul_measure, ENNReal.toReal_ofReal hs.le,
        integral_const_mul, Complex.real_smul] at horth
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      have hrt_ne : (((Real.sqrt (s * wilsonNormSq a b c d n))⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr
          (mul_pos hs (wilsonNormSq_pos ha hb hc hd n))).ne')
      have hzero : ∫ x,
          (((normalizedWilsonPoly a b c d n).eval (x ^ 2) : ℝ) : ℂ) * g x ∂μ = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp horth).resolve_left hs_ne)).resolve_left hrt_ne
      have hae_m : (fun x : ℝ ↦ inner ℂ (orthonormalWilsonLp a b c d ha hb hc hd n x) (g' x))
          =ᵐ[μ] fun x : ℝ ↦ (((Real.sqrt (wilsonNormSq a b c d n))⁻¹ : ℝ) : ℂ) *
            ((((normalizedWilsonPoly a b c d n).eval (x ^ 2) : ℝ) : ℂ) * g x) := by
        filter_upwards [coeFn_orthonormalWilsonLp a b c d ha hb hc hd n,
          hg_mu.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, Complex.conj_ofReal, div_eq_inv_mul, Complex.ofReal_mul]
        ring
      rw [integral_congr_ae hae_m, integral_const_mul, hzero, mul_zero]
    · simp
    · intro u w _ _ hu hw; rw [inner_add_left, hu, hw, add_zero]
    · intro r u _ hu; rw [inner_smul_left, hu, mul_zero]
  have hg'_zero : g' = 0 := by
    rw [orthogonal_span_orthonormalWilsonLp_eq_bot ha hb hc hd] at hg'_orth
    exact (Submodule.mem_bot ℂ).mp hg'_orth
  have hg_zero_mu : ∀ᵐ x ∂μ, (g : ℝ → ℂ) x = 0 := by
    have h0 : (g' : ℝ → ℂ) =ᵐ[μ] 0 := by rw [hg'_zero]; exact Lp.coeFn_zero ℂ 2 μ
    filter_upwards [hg_mu.coeFn_toLp, h0] with x h1 h2; exact h1.symm.trans h2
  have hae_smul : ∀ᵐ x ∂(c_s • μ), (g : ℝ → ℂ) x = 0 := by
    rw [ae_iff] at hg_zero_mu ⊢; simp [c_s, hg_zero_mu]
  exact Lp.ext <| by
    filter_upwards [hae_smul, Lp.coeFn_zero ℂ 2 (c_s • μ)] with x h1 h2; exact h1.trans h2.symm

/-- **Hilbert basis of `Lp ℂ 2 (ENNReal.ofReal s • wilsonMeasure a b c d)`** for `s > 0`. -/
noncomputable def wilsonSmulHilbertBasis (a b c d s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (ENNReal.ofReal s • wilsonMeasure a b c d)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_orthonormalWilsonSmulLp ha hb hc hd hs)
    (orthogonal_span_orthonormalWilsonSmulLp_eq_bot ha hb hc hd hs)

/-- The basis vectors of `wilsonSmulHilbertBasis` are `orthonormalWilsonSmulLp`. -/
@[simp]
theorem coe_wilsonSmulHilbertBasis (a b c d s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) :
    ⇑(wilsonSmulHilbertBasis a b c d s ha hb hc hd hs) =
      orthonormalWilsonSmulLp a b c d s ha hb hc hd :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Almost-everywhere representative of the `n`-th basis vector of `wilsonSmulHilbertBasis`. -/
theorem coeFn_wilsonSmulHilbertBasis (a b c d s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) (n : ℕ) :
    (wilsonSmulHilbertBasis a b c d s ha hb hc hd hs n : ℝ → ℂ) =ᵐ[
        ENNReal.ofReal s • wilsonMeasure a b c d]
      fun x : ℝ ↦
        (((normalizedWilsonPoly a b c d n).eval (x ^ 2) /
          Real.sqrt (s * wilsonNormSq a b c d n) : ℝ) : ℂ) := by
  rw [coe_wilsonSmulHilbertBasis]
  exact coeFn_orthonormalWilsonSmulLp a b c d s ha hb hc hd n

end Polynomial
