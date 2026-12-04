module

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import TauCeti.Analysis.VonNeumannAlgebra.Adjoin

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

/-!
# Unitary Borel Logarithms, Spectral Approximations, and Normal Spectral Distance

Borel functional calculus results (under standard Lean axioms) for unitary, self-adjoint, and
normal operators in concrete von Neumann algebras and $C^*$-algebras:

* Existence of a self-adjoint Borel logarithm $h \in \{u\}'' \le M$ with $0 \le h \le 1$,
  $\sigma_{\mathbb{R}}(h) \subseteq [0, 1]$, and $\exp(2\pi i h) = u$ for every unitary $u \in M$.
* Norm approximation of any unitary in $M$ by finite-spectrum unitaries in $M$.
* Finite orthogonal spectral-projection decomposition of any finite-spectrum unitary in $M$.
* Spectral perturbation bound: for a normal element $b$ of a $C^*$-algebra and any
  $\lambda \in \sigma(a)$, the distance from $\lambda$ to $\sigma(b)$ is at most $\|a - b\|$.
* Self-adjoint Borel sign decomposition, positive spectral cutoffs, and generation of a von
  Neumann algebra by its projections (commutant criterion).

## Main declarations

* `VonNeumannAlgebra.norm_sub_ge_of_mem_spectrum_of_forall_le`
* `VonNeumannAlgebra.exists_spectrum_dist_le_norm_sub`
* `VonNeumannAlgebra.exists_unitary_borelLog_spectrum_Icc`
* `VonNeumannAlgebra.exists_finiteSpectrum_unitary_approx`
* `VonNeumannAlgebra.exists_orthogonal_proj_sum_of_finite_spectrum_unitary`
* `VonNeumannAlgebra.exists_proj_selfAdjoint_sign_split`
* `VonNeumannAlgebra.exists_proj_pos_cutoff`
* `VonNeumannAlgebra.mem_commutant_of_forall_commute_isStarProjection`
-/

open scoped ComplexOrder InnerProductSpace
open TauCeti

namespace VonNeumannAlgebra

public section

section NormalSpectralDistance

/-- **Spectral distance bound for normal operators**: in any unital $C^*$-algebra `A`, if `b` is
normal, `lam ∈ spectrum ℂ a`, and every `μ ∈ spectrum ℂ b` satisfies `d ≤ ‖lam - μ‖` for some
`0 < d`, then `d ≤ ‖a - b‖`. -/
theorem norm_sub_ge_of_mem_spectrum_of_forall_le {A : Type*} [CStarAlgebra A] {a b : A}
    [IsStarNormal b] {lam : ℂ} (hlam : lam ∈ spectrum ℂ a) {d : ℝ} (hd : 0 < d)
    (hdist : ∀ μ ∈ spectrum ℂ b, d ≤ ‖lam - μ‖) : d ≤ ‖a - b‖ := by
  by_contra hlt
  push Not at hlt
  have hne : ∀ μ ∈ spectrum ℂ b, lam - μ ≠ 0 := fun μ hμ h0 ↦ by
    have hle := hdist μ hμ
    rw [h0, norm_zero] at hle
    linarith
  have hcont_sub : ContinuousOn (fun z : ℂ ↦ lam - z) (spectrum ℂ b) :=
    continuousOn_const.sub continuousOn_id
  have hcont_inv : ContinuousOn (fun z : ℂ ↦ (lam - z)⁻¹) (spectrum ℂ b) :=
    fun z hz ↦ (continuousAt_const.sub continuousAt_id).inv₀ (hne z hz) |>.continuousWithinAt
  have hsub : algebraMap ℂ A lam - b = cfc (fun z : ℂ ↦ lam - z) b := by
    rw [cfc_sub (fun _ : ℂ ↦ lam) (fun z : ℂ ↦ z) b, cfc_const lam b, cfc_id' ℂ b]
  let r : A := cfc (fun z : ℂ ↦ (lam - z)⁻¹) b
  have hr_mul : r * (algebraMap ℂ A lam - b) = 1 := by
    dsimp only [r]
    rw [hsub, ← cfc_mul (fun z : ℂ ↦ (lam - z)⁻¹) (fun z : ℂ ↦ lam - z) b hcont_inv hcont_sub]
    have hcongr : cfc (fun z : ℂ ↦ (lam - z)⁻¹ * (lam - z)) b = cfc (fun _ : ℂ ↦ (1 : ℂ)) b :=
      cfc_congr fun z hz ↦ inv_mul_cancel₀ (hne z hz)
    rw [hcongr, cfc_const 1 b, map_one]
  have hmul_r : (algebraMap ℂ A lam - b) * r = 1 := by
    dsimp only [r]
    rw [hsub, ← cfc_mul (fun z : ℂ ↦ lam - z) (fun z : ℂ ↦ (lam - z)⁻¹) b hcont_sub hcont_inv]
    have hcongr : cfc (fun z : ℂ ↦ (lam - z) * (lam - z)⁻¹) b = cfc (fun _ : ℂ ↦ (1 : ℂ)) b :=
      cfc_congr fun z hz ↦ mul_inv_cancel₀ (hne z hz)
    rw [hcongr, cfc_const 1 b, map_one]
  have hr_norm : ‖r‖ ≤ d⁻¹ := by
    refine norm_cfc_le (inv_nonneg.mpr hd.le) fun μ hμ ↦ ?_
    rw [norm_inv]
    exact inv_anti₀ hd (hdist μ hμ)
  have hsmall : ‖(a - b) * r‖ < 1 := by
    calc ‖(a - b) * r‖ ≤ ‖a - b‖ * ‖r‖ := norm_mul_le _ _
      _ ≤ ‖a - b‖ * d⁻¹ := mul_le_mul_of_nonneg_left hr_norm (norm_nonneg _)
      _ < d * d⁻¹ := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hd)
      _ = 1 := mul_inv_cancel₀ hd.ne'
  let u₁ : Aˣ := Units.oneSub ((a - b) * r) hsmall
  let u₂ : Aˣ := ⟨algebraMap ℂ A lam - b, r, hmul_r, hr_mul⟩
  have hprod : ((u₁ * u₂ : Aˣ) : A) = algebraMap ℂ A lam - a := by
    simp only [Units.val_mul, u₁, u₂, Units.val_oneSub, sub_mul, one_mul, mul_assoc, hr_mul,
      mul_one]
    abel
  exact hlam ⟨u₁ * u₂, hprod⟩

/-- In any nontrivial unital $C^*$-algebra `A`, if `b` is normal and `lam ∈ spectrum ℂ a`, then
there exists `μ ∈ spectrum ℂ b` with `‖lam - μ‖ ≤ ‖a - b‖`. -/
theorem exists_spectrum_dist_le_norm_sub {A : Type*} [CStarAlgebra A] [Nontrivial A] {a b : A}
    [IsStarNormal b] {lam : ℂ} (hlam : lam ∈ spectrum ℂ a) :
    ∃ μ ∈ spectrum ℂ b, ‖lam - μ‖ ≤ ‖a - b‖ := by
  have hne : (spectrum ℂ b).Nonempty := spectrum.nonempty b
  have hcomp : IsCompact (spectrum ℂ b) := spectrum.isCompact b
  obtain ⟨μ, hμ, hmin⟩ :=
    hcomp.exists_isMinOn hne (continuous_const.sub continuous_id).norm.continuousOn
  refine ⟨μ, hμ, ?_⟩
  by_cases h0 : ‖lam - μ‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖lam - μ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact norm_sub_ge_of_mem_spectrum_of_forall_le hlam hpos fun ν hν ↦ hmin hν

end NormalSpectralDistance

section UnitaryAndSelfAdjointBorel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma coe_exp_of_mem {M : VonNeumannAlgebra H} (x : M) :
    ((NormedSpace.exp x : M) : H →L[ℂ] H) = NormedSpace.exp (x : H →L[ℂ] H) := by
  have hcont : Continuous (M.toStarSubalgebra.subtype : M → H →L[ℂ] H) :=
    continuous_subtype_val
  have hmem : x ∈ Metric.eball 0 (NormedSpace.expSeries ℂ M).radius := by
    rw [NormedSpace.expSeries_radius_eq_top ℂ M]; exact edist_lt_top _ _
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) M.toStarSubalgebra.subtype.toRingHom hcont x hmem

private lemma borelCalculus_mem_adjoin {a : H →L[ℂ] H} [IsStarNormal a]
    (f : BoundedBorelFunction (spectrum ℂ a)) :
    a.borelCalculus f ∈ VonNeumannAlgebra.adjoin ({a} : Set (H →L[ℂ] H)) := by
  rw [← (VonNeumannAlgebra.adjoin {a}).commutant_commutant, mem_commutant_iff]
  intro B hB
  have hBa : Commute B a := (mem_commutant_iff.mp hB a (subset_adjoin _ rfl)).symm
  exact ((a.forall_commute_borelCalculus_iff B).mpr hBa f).eq

private lemma borelCalculus_exp {a : H →L[ℂ] H} [IsStarNormal a]
    (f : BoundedBorelFunction (spectrum ℂ a)) :
    a.borelCalculus (NormedSpace.exp f) = NormedSpace.exp (a.borelCalculus f) := by
  have hcont : Continuous (a.borelCalculus : BoundedBorelFunction (spectrum ℂ a) → H →L[ℂ] H) :=
    AddMonoidHomClass.continuous_of_bound a.borelCalculus 1 fun g ↦ by
      rw [one_mul]
      exact a.norm_borelCalculus_le (norm_nonneg g)
        fun x ↦ BoundedBorelFunction.norm_coe_le_norm g x
  have hmem : f ∈ Metric.eball 0
      (NormedSpace.expSeries ℂ (BoundedBorelFunction (spectrum ℂ a))).radius := by
    rw [NormedSpace.expSeries_radius_eq_top ℂ (BoundedBorelFunction (spectrum ℂ a))]
    exact edist_lt_top _ _
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) a.borelCalculus.toRingHom hcont f hmem

private lemma boundedBorel_exp_apply {X : Type*} [MeasurableSpace X]
    (f : BoundedBorelFunction X) (x : X) :
    (NormedSpace.exp f : BoundedBorelFunction X) x = Complex.exp (f x) := by
  let ev : BoundedBorelFunction X →+* ℂ :=
    { toFun := fun g ↦ g x
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous ev :=
    AddMonoidHomClass.continuous_of_bound ev.toAddMonoidHom 1 fun g ↦ by
      rw [one_mul]; exact BoundedBorelFunction.norm_coe_le_norm g x
  have hmem : f ∈ Metric.eball 0 (NormedSpace.expSeries ℂ (BoundedBorelFunction X)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top ℂ (BoundedBorelFunction X)]; exact edist_lt_top _ _
  have h := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) ev hcont f hmem
  rw [Complex.exp_eq_exp_ℂ]
  exact h

private lemma indicator_one_isStarProjection {X : Type*} [MeasurableSpace X] {B : Set X}
    (hB : MeasurableSet B) :
    IsStarProjection (BoundedBorelFunction.indicator B hB 1) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    apply BoundedBorelFunction.coe_injective; ext x
    rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.indicator_apply]
    by_cases hx : x ∈ B <;> simp [hx]
  · rw [IsSelfAdjoint]
    apply BoundedBorelFunction.coe_injective; ext x
    rw [BoundedBorelFunction.star_apply, BoundedBorelFunction.indicator_apply]
    by_cases hx : x ∈ B <;> simp [hx]

private lemma indicator_one_mul_disjoint {X : Type*} [MeasurableSpace X] {B₁ B₂ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) :
    BoundedBorelFunction.indicator B₁ hB₁ 1 * BoundedBorelFunction.indicator B₂ hB₂ 1 = 0 := by
  apply BoundedBorelFunction.coe_injective; ext x
  rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.indicator_apply,
    BoundedBorelFunction.indicator_apply, BoundedBorelFunction.zero_apply]
  by_cases hx : x ∈ B₁
  · have hx2 : x ∉ B₂ := Set.disjoint_left.mp hd hx
    simp [hx, hx2]
  · simp [hx]

private lemma borelCalculus_indicator_isStarProjection {a : H →L[ℂ] H} [IsStarNormal a]
    {B : Set (spectrum ℂ a)} (hB : MeasurableSet B) :
    IsStarProjection (a.borelCalculus (BoundedBorelFunction.indicator B hB 1)) := by
  have hp := indicator_one_isStarProjection hB
  exact ⟨by rw [IsIdempotentElem, ← map_mul, hp.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, ← map_star, hp.isSelfAdjoint.star_eq]⟩

private noncomputable def complexNormAngle (z : ℂ) : ℝ :=
  (Real.pi + Complex.arg (-z)) / (2 * Real.pi)

private lemma complexNormAngle_pos (z : ℂ) : 0 < complexNormAngle z := by
  unfold complexNormAngle
  exact div_pos (by linarith [Complex.neg_pi_lt_arg (-z)]) (by positivity)

private lemma complexNormAngle_le_one (z : ℂ) : complexNormAngle z ≤ 1 := by
  unfold complexNormAngle
  rw [div_le_one (by positivity)]
  linarith [Complex.arg_le_pi (-z)]

private lemma measurable_complexNormAngle : Measurable complexNormAngle := by
  unfold complexNormAngle
  exact (measurable_const.add (Complex.measurable_arg.comp continuous_neg.measurable)).div_const _

private lemma exp_two_pi_I_complexNormAngle {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (((2 * Real.pi * complexNormAngle z : ℝ) : ℂ) * Complex.I) = z := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : 2 * Real.pi * complexNormAngle z = Real.pi + Complex.arg (-z) := by
    unfold complexNormAngle; field_simp [h2pi]
  rw [harg]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  have hnorm : ‖-z‖ = 1 := by rw [norm_neg, hz]
  have hpolar := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [hnorm, Complex.ofReal_one, one_mul] at hpolar
  rw [hpolar]; ring

private lemma norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set t : ℝ := a - b
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I - 1).re = Real.cos t - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    have him : ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I - 1).im = Real.sin t := by
      simp [Complex.sin_ofReal_re]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have htrig : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        (2 * Real.sin (t / 2)) ^ 2 := by
      have h1 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have := Real.cos_two_mul' (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rw [h2] at this
        linarith [Real.sin_sq_add_cos_sq (t / 2)]
      have h2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        have := Real.sin_two_mul (t / 2)
        have h3 : 2 * (t / 2) = t := by ring
        rwa [h3] at this
      rw [h1, h2]
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      nlinarith
    rw [htrig]
    have hsin : |2 * Real.sin (t / 2)| ≤ |t| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      calc 2 * |Real.sin (t / 2)|
          ≤ 2 * |t / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
        _ = |t| := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]; ring
    have hsq_le : |2 * Real.sin (t / 2)| ^ 2 ≤ |t| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rwa [sq_abs] at hsq_le
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

private noncomputable def specAngleFun (S : Set ℂ) : BoundedBorelFunction S :=
  BoundedBorelFunction.ofFunction (fun z ↦ ((complexNormAngle z.1 : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (measurable_complexNormAngle.comp continuous_subtype_val.measurable))
    ⟨1, zero_le_one, fun z ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (complexNormAngle_pos z.1).le]
      exact complexNormAngle_le_one z.1⟩

private noncomputable def specSqrtAngleFun (S : Set ℂ) : BoundedBorelFunction S :=
  BoundedBorelFunction.ofFunction (fun z ↦ ((Real.sqrt (complexNormAngle z.1) : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp
        (measurable_complexNormAngle.comp continuous_subtype_val.measurable)))
    ⟨1, zero_le_one, fun z ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (complexNormAngle_le_one z.1)⟩

private noncomputable def specSqrtOneSubAngleFun (S : Set ℂ) : BoundedBorelFunction S :=
  BoundedBorelFunction.ofFunction (fun z ↦ ((Real.sqrt (1 - complexNormAngle z.1) : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp
        (measurable_const.sub
          (measurable_complexNormAngle.comp continuous_subtype_val.measurable))))
    ⟨1, zero_le_one, fun z ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (by linarith [complexNormAngle_pos z.1])⟩

private lemma specAngleFun_apply (S : Set ℂ) (z : S) :
    specAngleFun S z = ((complexNormAngle z.1 : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply _ _ _ z

private lemma specSqrtAngleFun_apply (S : Set ℂ) (z : S) :
    specSqrtAngleFun S z = ((Real.sqrt (complexNormAngle z.1) : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply _ _ _ z

private lemma specSqrtOneSubAngleFun_apply (S : Set ℂ) (z : S) :
    specSqrtOneSubAngleFun S z = ((Real.sqrt (1 - complexNormAngle z.1) : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply _ _ _ z

private lemma borelCalculus_smul_eq_exp_aux {a : H →L[ℂ] H} [IsStarNormal a]
    (angF : BoundedBorelFunction (spectrum ℂ a))
    (hfun : NormedSpace.exp ((2 * Real.pi * Complex.I) • angF) =
      BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))) :
    NormedSpace.exp ((2 * Real.pi * Complex.I) • a.borelCalculus angF) = a := by
  calc NormedSpace.exp ((2 * Real.pi * Complex.I) • a.borelCalculus angF)
      = NormedSpace.exp (a.borelCalculus ((2 * Real.pi * Complex.I) • angF)) := by
        rw [map_smul]
    _ = a.borelCalculus (NormedSpace.exp ((2 * Real.pi * Complex.I) • angF)) :=
        (borelCalculus_exp _).symm
    _ = a.borelCalculus (BoundedBorelFunction.ofContinuousMap
          ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))) := by
        rw [hfun]
    _ = a := ContinuousLinearMap.borelCalculus_restrict_id a

private lemma borelCalculus_sub_id_norm_aux {a : H →L[ℂ] H} [IsStarNormal a]
    (w : BoundedBorelFunction (spectrum ℂ a)) {R : ℝ} (hR : 0 ≤ R)
    (hw : ∀ z : spectrum ℂ a,
      ‖(w - BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))) z‖ ≤ R) :
    ‖a.borelCalculus w - a‖ ≤ R := by
  let idSpec := BoundedBorelFunction.ofContinuousMap
    ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))
  have hid : a.borelCalculus idSpec = a := ContinuousLinearMap.borelCalculus_restrict_id a
  have hsub : a.borelCalculus w - a = a.borelCalculus (w - idSpec) := by
    rw [map_sub, hid]
  rw [hsub]
  exact a.norm_borelCalculus_le hR hw

private lemma borelCalculus_neg_mul_star_aux {a : H →L[ℂ] H} [IsStarNormal a]
    (indB negSqrt : BoundedBorelFunction (spectrum ℂ a))
    (hfn : -(indB * BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))) = star negSqrt * negSqrt) :
    -(a.borelCalculus indB * a) = star (a.borelCalculus negSqrt) * a.borelCalculus negSqrt := by
  let idSpec := BoundedBorelFunction.ofContinuousMap
    ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))
  have hid : a.borelCalculus idSpec = a := ContinuousLinearMap.borelCalculus_restrict_id a
  calc -(a.borelCalculus indB * a)
      = -(a.borelCalculus indB * a.borelCalculus idSpec) := by rw [hid]
    _ = -(a.borelCalculus (indB * idSpec)) := by rw [map_mul]
    _ = a.borelCalculus (-(indB * idSpec)) := (map_neg a.borelCalculus _).symm
    _ = a.borelCalculus (star negSqrt * negSqrt) := by rw [hfn]
    _ = star (a.borelCalculus negSqrt) * a.borelCalculus negSqrt := by rw [map_mul, map_star]

private lemma borelCalculus_one_sub_mul_star_aux {a : H →L[ℂ] H} [IsStarNormal a]
    (indB posSqrt : BoundedBorelFunction (spectrum ℂ a))
    (hfn : (1 - indB) * BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ a)) = star posSqrt * posSqrt) :
    (1 - a.borelCalculus indB) * a =
      star (a.borelCalculus posSqrt) * a.borelCalculus posSqrt := by
  let idSpec := BoundedBorelFunction.ofContinuousMap
    ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))
  have hid : a.borelCalculus idSpec = a := ContinuousLinearMap.borelCalculus_restrict_id a
  calc (1 - a.borelCalculus indB) * a
      = (a.borelCalculus 1 - a.borelCalculus indB) * a.borelCalculus idSpec := by
        rw [map_one, hid]
    _ = a.borelCalculus (1 - indB) * a.borelCalculus idSpec := by rw [map_sub]
    _ = a.borelCalculus ((1 - indB) * idSpec) := (map_mul a.borelCalculus _ _).symm
    _ = a.borelCalculus (star posSqrt * posSqrt) := by rw [hfn]
    _ = star (a.borelCalculus posSqrt) * a.borelCalculus posSqrt := by rw [map_mul, map_star]

private lemma borelCalculus_cutoff_star_aux {a : H →L[ℂ] H} [IsStarNormal a]
    (indB cutSqrt : BoundedBorelFunction (spectrum ℂ a)) (ε : ℂ)
    (hfn : indB * BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ a)) - ε • indB = star cutSqrt * cutSqrt) :
    a.borelCalculus indB * a - ε • a.borelCalculus indB =
      star (a.borelCalculus cutSqrt) * a.borelCalculus cutSqrt := by
  let idSpec := BoundedBorelFunction.ofContinuousMap
    ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))
  have hid : a.borelCalculus idSpec = a := ContinuousLinearMap.borelCalculus_restrict_id a
  calc a.borelCalculus indB * a - ε • a.borelCalculus indB
      = a.borelCalculus indB * a.borelCalculus idSpec - ε • a.borelCalculus indB := by rw [hid]
    _ = a.borelCalculus (indB * idSpec) - a.borelCalculus (ε • indB) := by
        rw [map_mul, map_smul]
    _ = a.borelCalculus (indB * idSpec - ε • indB) := (map_sub a.borelCalculus _ _).symm
    _ = a.borelCalculus (star cutSqrt * cutSqrt) := by rw [hfn]
    _ = star (a.borelCalculus cutSqrt) * a.borelCalculus cutSqrt := by rw [map_mul, map_star]

private lemma exp_two_pi_I_specAngleFun (S : Set ℂ) [CompactSpace S] (hunit : ∀ z ∈ S, ‖z‖ = 1) :
    NormedSpace.exp ((2 * Real.pi * Complex.I) • specAngleFun S) =
      BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict S) := by
  apply BoundedBorelFunction.coe_injective; ext z
  have h1 : (NormedSpace.exp ((2 * Real.pi * Complex.I) • specAngleFun S) :
      BoundedBorelFunction S) z =
      Complex.exp (((2 * Real.pi * Complex.I) • specAngleFun S) z) :=
    boundedBorel_exp_apply _ z
  have h2 : ((2 * Real.pi * Complex.I) • specAngleFun S) z =
      (((2 * Real.pi * complexNormAngle z.1 : ℝ) : ℂ) * Complex.I) := by
    rw [BoundedBorelFunction.smul_apply, specAngleFun_apply]
    push_cast; ring
  have h3 : BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict S) z = z.1 := by
    rw [BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
      ContinuousMap.id_apply]
  rw [h1, h2, h3, exp_two_pi_I_complexNormAngle (hunit z.1 z.2)]

private lemma unitary_coe_mem {M : VonNeumannAlgebra H} {u : M} (hu : u ∈ unitary M) :
    (u : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff] at hu ⊢
  exact ⟨congrArg Subtype.val hu.1, congrArg Subtype.val hu.2⟩

/-- Every unitary `u` in a concrete von Neumann algebra `M` admits a self-adjoint Borel logarithm
$h \in \{u\}'' \le M$ with $0 \le h \le 1$, $\sigma_{\mathbb{R}}(h) \subseteq [0, 1]$, and
$\exp(2\pi i h) = u$. -/
theorem exists_unitary_borelLog_spectrum_Icc {M : VonNeumannAlgebra H} {u : M}
    (hu : u ∈ unitary M) :
    ∃ h : M, IsSelfAdjoint h ∧ 0 ≤ h ∧ h ≤ 1 ∧ spectrum ℝ h ⊆ Set.Icc (0 : ℝ) 1 ∧
      (h : H →L[ℂ] H) ∈ VonNeumannAlgebra.adjoin ({(u : H →L[ℂ] H)} : Set (H →L[ℂ] H)) ∧
      NormedSpace.exp ((2 * Real.pi * Complex.I) • h) = u := by
  have hu' : (u : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := unitary_coe_mem hu
  have _ : IsStarNormal (u : H →L[ℂ] H) :=
    (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hu').1
  have hadj_le : VonNeumannAlgebra.adjoin ({(u : H →L[ℂ] H)} : Set (H →L[ℂ] H)) ≤ M :=
    VonNeumannAlgebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr u.2)
  let angF := specAngleFun (spectrum ℂ (u : H →L[ℂ] H))
  let sqrtF := specSqrtAngleFun (spectrum ℂ (u : H →L[ℂ] H))
  let sqrtOneSubF := specSqrtOneSubAngleFun (spectrum ℂ (u : H →L[ℂ] H))
  have hh_adj : (u : H →L[ℂ] H).borelCalculus angF ∈
      VonNeumannAlgebra.adjoin ({(u : H →L[ℂ] H)} : Set (H →L[ℂ] H)) :=
    borelCalculus_mem_adjoin angF
  let h : M := ⟨(u : H →L[ℂ] H).borelCalculus angF, hadj_le hh_adj⟩
  let k₁ : M := ⟨(u : H →L[ℂ] H).borelCalculus sqrtF, hadj_le (borelCalculus_mem_adjoin sqrtF)⟩
  let k₂ : M :=
    ⟨(u : H →L[ℂ] H).borelCalculus sqrtOneSubF, hadj_le (borelCalculus_mem_adjoin sqrtOneSubF)⟩
  have h_sa : IsSelfAdjoint h := Subtype.ext <| by
    change star ((u : H →L[ℂ] H).borelCalculus angF) = (u : H →L[ℂ] H).borelCalculus angF
    rw [← map_star]
    refine congrArg (u : H →L[ℂ] H).borelCalculus ?_
    apply BoundedBorelFunction.coe_injective; ext z
    rw [BoundedBorelFunction.star_apply, specAngleFun_apply]
    rw [Complex.star_def, Complex.conj_ofReal]
  have h_eq_k1 : h = star k₁ * k₁ := Subtype.ext <| by
    change (u : H →L[ℂ] H).borelCalculus angF =
      star ((u : H →L[ℂ] H).borelCalculus sqrtF) * (u : H →L[ℂ] H).borelCalculus sqrtF
    rw [← map_star, ← map_mul]
    refine congrArg (u : H →L[ℂ] H).borelCalculus ?_
    apply BoundedBorelFunction.coe_injective; ext z
    rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.star_apply,
      specAngleFun_apply, specSqrtAngleFun_apply]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (complexNormAngle_pos z.1).le]
  have h_one_sub : 1 - h = star k₂ * k₂ := Subtype.ext <| by
    change 1 - (u : H →L[ℂ] H).borelCalculus angF =
      star ((u : H →L[ℂ] H).borelCalculus sqrtOneSubF) * (u : H →L[ℂ] H).borelCalculus sqrtOneSubF
    rw [← map_star, ← map_mul, ← map_one (u : H →L[ℂ] H).borelCalculus, ← map_sub]
    refine congrArg (u : H →L[ℂ] H).borelCalculus ?_
    apply BoundedBorelFunction.coe_injective; ext z
    rw [BoundedBorelFunction.sub_apply, BoundedBorelFunction.one_apply,
      BoundedBorelFunction.mul_apply, BoundedBorelFunction.star_apply,
      specAngleFun_apply, specSqrtOneSubAngleFun_apply]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr (complexNormAngle_le_one z.1))]
    push_cast; ring
  have hh_nonneg : 0 ≤ h := h_eq_k1 ▸ star_mul_self_nonneg k₁
  have hh_le_one : h ≤ 1 := sub_nonneg.mp (h_one_sub ▸ star_mul_self_nonneg k₂)
  have hspec : spectrum ℝ h ⊆ Set.Icc (0 : ℝ) 1 := by
    intro r hr
    refine ⟨spectrum_nonneg_of_nonneg hh_nonneg hr, ?_⟩
    have h1r : 1 - r ∈ spectrum ℝ (1 - h) := by
      intro hunit
      obtain ⟨w, hw⟩ := hunit
      apply hr
      refine ⟨-w, ?_⟩
      change ((-w : Mˣ) : M) = algebraMap ℝ M r - h
      rw [Units.val_neg, hw, map_sub, map_one]
      abel
    linarith [spectrum_nonneg_of_nonneg (sub_nonneg.mpr hh_le_one) h1r]
  have : CompactSpace (spectrum ℂ (u : H →L[ℂ] H)) :=
    isCompact_iff_compactSpace.mp (spectrum.isCompact (u : H →L[ℂ] H))
  have hfun : NormedSpace.exp ((2 * Real.pi * Complex.I) • angF) =
      BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ (u : H →L[ℂ] H))) :=
    exp_two_pi_I_specAngleFun (spectrum ℂ (u : H →L[ℂ] H))
      fun _ hz ↦ spectrum.norm_eq_one_of_unitary hu' hz
  have hexp : NormedSpace.exp ((2 * Real.pi * Complex.I) • h) = u := Subtype.ext <| by
    have hcoe_exp : ((NormedSpace.exp ((2 * Real.pi * Complex.I) • h) : M) : H →L[ℂ] H) =
        NormedSpace.exp (((2 * Real.pi * Complex.I) • h : M) : H →L[ℂ] H) :=
      coe_exp_of_mem ((2 * Real.pi * Complex.I) • h)
    have hcoe_h : (((2 * Real.pi * Complex.I) • h : M) : H →L[ℂ] H) =
        (2 * Real.pi * Complex.I) • (u : H →L[ℂ] H).borelCalculus angF :=
      M.toStarSubalgebra.coe_smul (2 * Real.pi * Complex.I) h
    exact hcoe_exp.trans (congrArg NormedSpace.exp hcoe_h |>.trans
      (borelCalculus_smul_eq_exp_aux angF hfun))
  exact ⟨h, h_sa, hh_nonneg, hh_le_one, hspec, hh_adj, hexp⟩

private lemma finset_sum_boundedBorel_apply {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (f : ι → BoundedBorelFunction X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, BoundedBorelFunction.add_apply, ih]

private lemma coe_finset_sum_vna {M : VonNeumannAlgebra H} {ι : Type*} (s : Finset ι) (f : ι → M) :
    ((∑ i ∈ s, f i : M) : H →L[ℂ] H) = ∑ i ∈ s, (f i : H →L[ℂ] H) :=
  map_sum M.toStarSubalgebra.subtype f s

/-- Every unitary `u` in a concrete von Neumann algebra `M` can be approximated arbitrarily
closely in operator norm by a unitary $v \in M$ with finite complex spectrum. -/
theorem exists_finiteSpectrum_unitary_approx {M : VonNeumannAlgebra H} {u : M}
    (hu : u ∈ unitary M) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : M, v ∈ unitary M ∧ (spectrum ℂ v).Finite ∧ ‖v - u‖ < ε := by
  have hu' : (u : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := unitary_coe_mem hu
  have _ : IsStarNormal (u : H →L[ℂ] H) :=
    (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hu').1
  have hadj_le : VonNeumannAlgebra.adjoin ({(u : H →L[ℂ] H)} : Set (H →L[ℂ] H)) ≤ M :=
    VonNeumannAlgebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr u.2)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * Real.pi / ε)
  have hN_pos : 0 < N := Nat.cast_pos.mp (lt_trans (by positivity) hN_gt)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have h2pi_div_N : 2 * Real.pi / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_posR]; linarith [(div_lt_iff₀ hε).mp hN_gt]
  let B : Fin N → Set (spectrum ℂ (u : H →L[ℂ] H)) := fun k ↦
    (fun z : spectrum ℂ (u : H →L[ℂ] H) ↦ complexNormAngle z.1) ⁻¹'
      Set.Ioc ((k : ℝ) / (N : ℝ)) (((k : ℕ) + 1 : ℝ) / (N : ℝ))
  have hB_meas : ∀ k : Fin N, MeasurableSet (B k) := fun k ↦
    measurableSet_Ioc.preimage (measurable_complexNormAngle.comp continuous_subtype_val.measurable)
  have hB_disj : ∀ j k : Fin N, j ≠ k → Disjoint (B j) (B k) := fun j k hjk ↦ by
    rw [Set.disjoint_left]
    intro z hzj hzk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · have hle : ((j : ℕ) + 1 : ℝ) / (N : ℝ) ≤ (k : ℝ) / (N : ℝ) := by
        gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hzj.2, hzk.1]
    · have hle : ((k : ℕ) + 1 : ℝ) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) := by
        gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hzk.2, hzj.1]
  have hB_cover : ∀ z : spectrum ℂ (u : H →L[ℂ] H), ∃ k : Fin N, z ∈ B k := fun z ↦ by
    have hpos : 0 < (N : ℝ) * complexNormAngle z.1 :=
      mul_pos hN_posR (complexNormAngle_pos z.1)
    have hle : (N : ℝ) * complexNormAngle z.1 ≤ (N : ℝ) := by
      nlinarith [complexNormAngle_le_one z.1]
    set m : ℕ := Nat.ceil ((N : ℝ) * complexNormAngle z.1) with hm_def
    have hm_pos : 1 ≤ m := by
      by_contra hlt1
      have hm0 : m = 0 := by omega
      have hcle : (N : ℝ) * complexNormAngle z.1 ≤ (m : ℝ) := hm_def ▸ Nat.le_ceil _
      rw [hm0] at hcle; norm_num at hcle; linarith
    have hm_le : m ≤ N := Nat.ceil_le.mpr hle
    refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
    · rw [div_lt_iff₀ hN_posR]
      by_contra hnot; push Not at hnot
      have hceil : m ≤ m - 1 := Nat.ceil_le.mpr (by simpa [mul_comm] using hnot)
      omega
    · rw [le_div_iff₀ hN_posR]
      have hcast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hm_pos
      rw [hcast]; simpa [mul_comm] using (hm_def ▸ Nat.le_ceil ((N : ℝ) * complexNormAngle z.1))
  let E : Fin N → BoundedBorelFunction (spectrum ℂ (u : H →L[ℂ] H)) := fun k ↦
    BoundedBorelFunction.indicator (B k) (hB_meas k) 1
  let lam : Fin N → ℂ := fun k ↦
    Complex.exp (((2 * Real.pi * ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I)
  let w : BoundedBorelFunction (spectrum ℂ (u : H →L[ℂ] H)) := ∑ k : Fin N, lam k • E k
  have hE_sum : ∑ k : Fin N, E k = 1 := by
    apply BoundedBorelFunction.coe_injective; ext z
    obtain ⟨k₀, hk₀⟩ := hB_cover z
    rw [BoundedBorelFunction.one_apply, finset_sum_boundedBorel_apply, Finset.sum_eq_single k₀]
    · simp [E, BoundedBorelFunction.indicator_apply, Set.indicator_of_mem hk₀]
    · intro k _ hk
      have hnot : z ∉ B k := Set.disjoint_left.mp (hB_disj k₀ k hk.symm) hk₀
      simp [E, BoundedBorelFunction.indicator_apply, Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  have hw_eval : ∀ (z : spectrum ℂ (u : H →L[ℂ] H)) (k : Fin N), z ∈ B k → w z = lam k :=
    fun z k hk ↦ by
      change (∑ j : Fin N, lam j • E j) z = lam k
      rw [finset_sum_boundedBorel_apply, Finset.sum_eq_single k]
      · simp [E, BoundedBorelFunction.smul_apply, BoundedBorelFunction.indicator_apply,
          Set.indicator_of_mem hk]
      · intro j _ hj
        have hnot : z ∉ B j := Set.disjoint_left.mp (hB_disj k j hj.symm) hk
        simp [E, BoundedBorelFunction.smul_apply, BoundedBorelFunction.indicator_apply,
          Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ k) h
  have hw_unitary : w ∈ unitary (BoundedBorelFunction (spectrum ℂ (u : H →L[ℂ] H))) := by
    rw [Unitary.mem_iff]
    have hpt : ∀ z, star (w z) * w z = 1 ∧ w z * star (w z) = 1 := fun z ↦ by
      obtain ⟨k, hk⟩ := hB_cover z
      rw [hw_eval z k hk]
      have hmul : star (lam k) * lam k = 1 := by
        rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]; simp
      exact ⟨hmul, by rw [mul_comm, hmul]⟩
    refine ⟨BoundedBorelFunction.coe_injective (funext fun z ↦ ?_),
      BoundedBorelFunction.coe_injective (funext fun z ↦ ?_)⟩
    · simpa [BoundedBorelFunction.mul_apply, BoundedBorelFunction.star_apply,
        BoundedBorelFunction.one_apply] using (hpt z).1
    · simpa [BoundedBorelFunction.mul_apply, BoundedBorelFunction.star_apply,
        BoundedBorelFunction.one_apply] using (hpt z).2
  let idSpec : BoundedBorelFunction (spectrum ℂ (u : H →L[ℂ] H)) :=
    BoundedBorelFunction.ofContinuousMap
      ((ContinuousMap.id ℂ).restrict (spectrum ℂ (u : H →L[ℂ] H)))
  have hw_dist : ∀ z : spectrum ℂ (u : H →L[ℂ] H), ‖(w - idSpec) z‖ ≤ 2 * Real.pi / (N : ℝ) := by
    intro z
    obtain ⟨k, hk⟩ := hB_cover z
    rw [BoundedBorelFunction.sub_apply, hw_eval z k hk]
    have hid : idSpec z =
        Complex.exp (((2 * Real.pi * complexNormAngle z.1 : ℝ) : ℂ) * Complex.I) := by
      simp only [idSpec, BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply]
      exact (exp_two_pi_I_complexNormAngle (spectrum.norm_eq_one_of_unitary hu' z.2)).symm
    rw [hid]
    refine (norm_exp_I_sub_exp_I_le _ _).trans ?_
    have hdiff : 2 * Real.pi * ((k : ℝ) / (N : ℝ)) - 2 * Real.pi * complexNormAngle z.1 =
        -(2 * Real.pi * (complexNormAngle z.1 - (k : ℝ) / (N : ℝ))) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk.1.le))]
    have hgap : complexNormAngle z.1 - (k : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
      have := hk.2; rw [add_div] at this; linarith
    calc 2 * Real.pi * (complexNormAngle z.1 - (k : ℝ) / (N : ℝ))
        ≤ 2 * Real.pi * (1 / (N : ℝ)) := by gcongr
      _ = 2 * Real.pi / (N : ℝ) := by ring
  let P : Fin N → M := fun k ↦
    ⟨(u : H →L[ℂ] H).borelCalculus (E k), hadj_le (borelCalculus_mem_adjoin (E k))⟩
  let v : M := ⟨(u : H →L[ℂ] H).borelCalculus w, hadj_le (borelCalculus_mem_adjoin w)⟩
  have hP_orth : ∀ j k : Fin N, P j * P k = if j = k then P j else 0 := fun j k ↦ Subtype.ext <| by
    change (u : H →L[ℂ] H).borelCalculus (E j) * (u : H →L[ℂ] H).borelCalculus (E k) = _
    rw [← map_mul]
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true]
      exact congrArg (u : H →L[ℂ] H).borelCalculus
        (indicator_one_isStarProjection (hB_meas j)).isIdempotentElem.eq
    · simp only [hjk, ite_false]
      change (u : H →L[ℂ] H).borelCalculus (E j * E k) = 0
      rw [indicator_one_mul_disjoint (hB_meas j) (hB_meas k) (hB_disj j k hjk), map_zero]
  have hP_sum : ∑ k : Fin N, P k = 1 := Subtype.ext <| by
    rw [coe_finset_sum_vna]
    change ∑ k : Fin N, (u : H →L[ℂ] H).borelCalculus (E k) = 1
    rw [← map_sum, hE_sum, map_one]
  have hv_sum : v = ∑ k : Fin N, lam k • P k := Subtype.ext <| by
    rw [coe_finset_sum_vna]
    change (u : H →L[ℂ] H).borelCalculus (∑ k : Fin N, lam k • E k) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]; rfl
  have hv_unitary : v ∈ unitary M := by
    rw [Unitary.mem_iff] at hw_unitary ⊢
    exact ⟨Subtype.ext <| by
        change star ((u : H →L[ℂ] H).borelCalculus w) * (u : H →L[ℂ] H).borelCalculus w = 1
        rw [← map_star, ← map_mul, hw_unitary.1, map_one],
      Subtype.ext <| by
        change (u : H →L[ℂ] H).borelCalculus w * star ((u : H →L[ℂ] H).borelCalculus w) = 1
        rw [← map_star, ← map_mul, hw_unitary.2, map_one]⟩
  have hv_spec : spectrum ℂ v ⊆ Set.range lam := by
    intro μ hμ
    by_contra hnot
    have hne : ∀ k : Fin N, μ - lam k ≠ 0 := fun k hk ↦ hnot ⟨k, (sub_eq_zero.mp hk).symm⟩
    let R : M := ∑ k : Fin N, (μ - lam k)⁻¹ • P k
    have hsub : algebraMap ℂ M μ - v = ∑ k : Fin N, (μ - lam k) • P k := by
      rw [Algebra.algebraMap_eq_smul_one, ← hP_sum, hv_sum, Finset.smul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (sub_smul μ (lam k) (P k)).symm
    have hmulR : (algebraMap ℂ M μ - v) * R = 1 := by
      rw [hsub, Finset.sum_mul]
      have hterm : ∀ j : Fin N, ((μ - lam j) • P j) * R = P j := fun j ↦ by
        dsimp only [R]; rw [Finset.mul_sum]
        have hinner : ∀ k : Fin N,
            ((μ - lam j) • P j) * ((μ - lam k)⁻¹ • P k) = if j = k then P j else 0 := fun k ↦ by
          rw [smul_mul_smul_comm, hP_orth j k]
          by_cases hjk : j = k
          · subst hjk
            simp only [ite_true]
            rw [mul_inv_cancel₀ (hne j), one_smul]
          · simp only [hjk, ite_false, smul_zero]
        simp_rw [hinner]; simp
      simp_rw [hterm]; exact hP_sum
    have hRmul : R * (algebraMap ℂ M μ - v) = 1 := by
      rw [hsub, Finset.mul_sum]
      have hterm : ∀ j : Fin N, R * ((μ - lam j) • P j) = P j := fun j ↦ by
        dsimp only [R]; rw [Finset.sum_mul]
        have hinner : ∀ k : Fin N,
            ((μ - lam k)⁻¹ • P k) * ((μ - lam j) • P j) = if k = j then P j else 0 := fun k ↦ by
          rw [smul_mul_smul_comm, hP_orth k j]
          by_cases hkj : k = j
          · subst hkj
            simp only [ite_true]
            rw [inv_mul_cancel₀ (hne k), one_smul]
          · simp only [hkj, ite_false, smul_zero]
        simp_rw [hinner]; simp
      simp_rw [hterm]; exact hP_sum
    have hu_unit : IsUnit (algebraMap ℂ M μ - v) :=
      ⟨⟨algebraMap ℂ M μ - v, R, hmulR, hRmul⟩, rfl⟩
    exact hμ hu_unit
  have hv_norm : ‖v - u‖ < ε :=
    lt_of_le_of_lt (borelCalculus_sub_id_norm_aux w (by positivity) hw_dist) h2pi_div_N
  exact ⟨v, hv_unitary, (Set.finite_range lam).subset hv_spec, hv_norm⟩

/-- Spectral decomposition of a finite-spectrum unitary in a concrete von Neumann algebra into
a finite sum of pairwise orthogonal $*$-projections in `M` weighted by unit-modulus scalars. -/
theorem exists_orthogonal_proj_sum_of_finite_spectrum_unitary {M : VonNeumannAlgebra H} {u : M}
    (hu : u ∈ unitary M) (hfin : (spectrum ℂ u).Finite) :
    ∃ (k : ℕ) (lam : Fin k → ℂ) (E : Fin k → M),
      (∀ i, ‖lam i‖ = 1) ∧
      (∀ i, IsStarProjection (E i)) ∧
      (∀ i j, i ≠ j → E i * E j = 0) ∧
      (∑ i, E i = 1) ∧
      u = ∑ i, lam i • E i := by
  have hu' : (u : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := unitary_coe_mem hu
  have _ : IsStarNormal (u : H →L[ℂ] H) :=
    (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hu').1
  have hspec_sub : spectrum ℂ (u : H →L[ℂ] H) ⊆ spectrum ℂ u :=
    AlgHom.spectrum_apply_subset M.toStarSubalgebra.toSubalgebra.val u
  have hfin' : (spectrum ℂ (u : H →L[ℂ] H)).Finite := hfin.subset hspec_sub
  let S : Finset ℂ := hfin'.toFinset
  let e : Fin S.card ≃ S := S.equivFin.symm
  let k : ℕ := S.card
  let lam : Fin k → ℂ := fun i ↦ (e i).1
  have hlam_mem : ∀ i : Fin k, lam i ∈ spectrum ℂ (u : H →L[ℂ] H) := fun i ↦
    hfin'.mem_toFinset.mp (e i).2
  let x : Fin k → spectrum ℂ (u : H →L[ℂ] H) := fun i ↦ ⟨lam i, hlam_mem i⟩
  have hx_inj : Function.Injective x := fun i j hij ↦
    e.injective (Subtype.ext (by exact congrArg (fun z : spectrum ℂ (u : H →L[ℂ] H) ↦ z.1) hij))
  let f : Fin k → BoundedBorelFunction (spectrum ℂ (u : H →L[ℂ] H)) := fun i ↦
    BoundedBorelFunction.indicator ({x i} : Set (spectrum ℂ (u : H →L[ℂ] H)))
      (measurableSet_singleton (x i)) 1
  have hcov : ∀ y : spectrum ℂ (u : H →L[ℂ] H), ∃ i : Fin k, x i = y := fun y ↦ by
    have hyS : y.1 ∈ S := hfin'.mem_toFinset.mpr y.2
    refine ⟨e.symm ⟨y.1, hyS⟩, Subtype.ext ?_⟩
    change (e (e.symm ⟨y.1, hyS⟩)).1 = y.1
    rw [Equiv.apply_symm_apply]
  have hf_sum : ∑ i : Fin k, f i = 1 := by
    apply BoundedBorelFunction.coe_injective; ext y
    obtain ⟨i₀, hi₀⟩ := hcov y
    rw [BoundedBorelFunction.one_apply, finset_sum_boundedBorel_apply, Finset.sum_eq_single i₀]
    · simp [f, BoundedBorelFunction.indicator_apply,
        Set.indicator_of_mem (Set.mem_singleton_iff.mpr hi₀.symm)]
    · intro i _ hi
      have hnot : y ∉ ({x i} : Set (spectrum ℂ (u : H →L[ℂ] H))) := by
        rw [Set.mem_singleton_iff, ← hi₀]; exact fun h ↦ hi (hx_inj h.symm)
      simp [f, BoundedBorelFunction.indicator_apply, Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hf_id : ∑ i : Fin k, lam i • f i =
      BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ (u : H →L[ℂ] H))) := by
    apply BoundedBorelFunction.coe_injective; ext y
    obtain ⟨i₀, hi₀⟩ := hcov y
    rw [BoundedBorelFunction.ofContinuousMap_apply, finset_sum_boundedBorel_apply,
      Finset.sum_eq_single i₀]
    · simp only [f, BoundedBorelFunction.smul_apply, BoundedBorelFunction.indicator_apply,
        Set.indicator_of_mem (Set.mem_singleton_iff.mpr hi₀.symm),
        BoundedBorelFunction.one_apply, mul_one]
      exact congrArg Subtype.val hi₀
    · intro i _ hi
      have hnot : y ∉ ({x i} : Set (spectrum ℂ (u : H →L[ℂ] H))) := by
        rw [Set.mem_singleton_iff, ← hi₀]; exact fun h ↦ hi (hx_inj h.symm)
      simp [f, BoundedBorelFunction.smul_apply, BoundedBorelFunction.indicator_apply,
        Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hadj_le : VonNeumannAlgebra.adjoin ({(u : H →L[ℂ] H)} : Set (H →L[ℂ] H)) ≤ M :=
    VonNeumannAlgebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr u.2)
  let E : Fin k → M := fun i ↦
    ⟨(u : H →L[ℂ] H).borelCalculus (f i), hadj_le (borelCalculus_mem_adjoin (f i))⟩
  refine ⟨k, lam, E, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact spectrum.norm_eq_one_of_unitary hu' (hlam_mem i)
  · intro i
    have hp := borelCalculus_indicator_isStarProjection (a := (u : H →L[ℂ] H))
      (measurableSet_singleton (x i))
    exact ⟨Subtype.ext hp.isIdempotentElem.eq, Subtype.ext hp.isSelfAdjoint.star_eq⟩
  · intro i j hij
    apply Subtype.ext
    change (u : H →L[ℂ] H).borelCalculus (f i) * (u : H →L[ℂ] H).borelCalculus (f j) = 0
    rw [← map_mul, indicator_one_mul_disjoint (measurableSet_singleton (x i))
      (measurableSet_singleton (x j)) (Set.disjoint_singleton.mpr fun h ↦ hij (hx_inj h)), map_zero]
  · apply Subtype.ext
    rw [coe_finset_sum_vna]
    change ∑ i : Fin k, (u : H →L[ℂ] H).borelCalculus (f i) = 1
    rw [← map_sum, hf_sum, map_one]
  · apply Subtype.ext
    rw [coe_finset_sum_vna]
    change (u : H →L[ℂ] H) = ∑ i : Fin k, lam i • (u : H →L[ℂ] H).borelCalculus (f i)
    have hcalc : ∑ i : Fin k, lam i • (u : H →L[ℂ] H).borelCalculus (f i) =
        (u : H →L[ℂ] H).borelCalculus (∑ i : Fin k, lam i • f i) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
    rw [hcalc, hf_id, ContinuousLinearMap.borelCalculus_restrict_id]

private noncomputable def specNegSqrtFun (S : Set ℂ) (C : ℝ) (hC : ∀ z : S, ‖z.1‖ ≤ C) :
    BoundedBorelFunction S :=
  let B : Set S := { z | z.1.re ≤ 0 }
  have hB : MeasurableSet B := measurableSet_Iic.preimage
    (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable)
  BoundedBorelFunction.ofFunction
    (fun z ↦ if z.1.re ≤ 0 then ((Real.sqrt (-z.1.re) : ℝ) : ℂ) else 0)
    (Measurable.ite hB
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp
          (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable).neg))
      measurable_const)
    ⟨Real.sqrt C, Real.sqrt_nonneg _, fun z ↦ by
      by_cases hz : z.1.re ≤ 0
      · simp only [hz, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt
          ((neg_le_abs z.1.re).trans ((Complex.abs_re_le_norm z.1).trans (hC z)))
      · simp [hz, Real.sqrt_nonneg]⟩

private noncomputable def specPosSqrtFun (S : Set ℂ) (C : ℝ) (hC : ∀ z : S, ‖z.1‖ ≤ C) :
    BoundedBorelFunction S :=
  let B : Set S := { z | z.1.re ≤ 0 }
  have hB : MeasurableSet B := measurableSet_Iic.preimage
    (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable)
  BoundedBorelFunction.ofFunction
    (fun z ↦ if z.1.re ≤ 0 then 0 else ((Real.sqrt z.1.re : ℝ) : ℂ))
    (Measurable.ite hB measurable_const
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp
          (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable))))
    ⟨Real.sqrt C, Real.sqrt_nonneg _, fun z ↦ by
      by_cases hz : z.1.re ≤ 0
      · simp [hz, Real.sqrt_nonneg]
      · simp only [hz, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt
          ((le_abs_self z.1.re).trans ((Complex.abs_re_le_norm z.1).trans (hC z)))⟩

private lemma specNegSqrtFun_apply (S : Set ℂ) (C : ℝ) (hC : ∀ z : S, ‖z.1‖ ≤ C) (z : S) :
    specNegSqrtFun S C hC z =
      if z.1.re ≤ 0 then ((Real.sqrt (-z.1.re) : ℝ) : ℂ) else 0 :=
  BoundedBorelFunction.ofFunction_apply _ _ _ z

private lemma specPosSqrtFun_apply (S : Set ℂ) (C : ℝ) (hC : ∀ z : S, ‖z.1‖ ≤ C) (z : S) :
    specPosSqrtFun S C hC z =
      if z.1.re ≤ 0 then 0 else ((Real.sqrt z.1.re : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply _ _ _ z

private noncomputable def specCutoffSqrtFun (S : Set ℂ) (ε C : ℝ) (hε : 0 ≤ ε)
    (hC : ∀ x : S, ‖x.1‖ ≤ C) : BoundedBorelFunction S :=
  let B : Set S := { x | ε ≤ x.1.re }
  have hB : MeasurableSet B := measurableSet_Ici.preimage
    (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable)
  BoundedBorelFunction.ofFunction
    (fun x ↦ if ε ≤ x.1.re then ((Real.sqrt (x.1.re - ε) : ℝ) : ℂ) else 0)
    (Measurable.ite hB
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp
          ((Complex.continuous_re.measurable.comp continuous_subtype_val.measurable).sub
            measurable_const)))
      measurable_const)
    ⟨Real.sqrt C, Real.sqrt_nonneg _, fun x ↦ by
      by_cases hx : ε ≤ x.1.re
      · simp only [hx, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        have h1 : x.1.re ≤ ‖x.1‖ := (le_abs_self _).trans (Complex.abs_re_le_norm x.1)
        linarith [hC x]
      · simp [hx, Real.sqrt_nonneg]⟩

private lemma specCutoffSqrtFun_apply (S : Set ℂ) (ε C : ℝ) (hε : 0 ≤ ε)
    (hC : ∀ x : S, ‖x.1‖ ≤ C) (x : S) :
    specCutoffSqrtFun S ε C hε hC x =
      if ε ≤ x.1.re then ((Real.sqrt (x.1.re - ε) : ℝ) : ℂ) else 0 :=
  BoundedBorelFunction.ofFunction_apply _ _ _ x

/-- Borel sign decomposition of a self-adjoint element `T` in a concrete von Neumann algebra `M`:
there exists a $*$-projection `w ∈ {T}'' ≤ M` commuting with `T` such that `w * T ≤ 0` and
`0 ≤ (1 - w) * T`. -/
theorem exists_proj_selfAdjoint_sign_split {M : VonNeumannAlgebra H} {T : M}
    (hT : IsSelfAdjoint T) :
    ∃ w : M, IsStarProjection w ∧
      (w : H →L[ℂ] H) ∈ VonNeumannAlgebra.adjoin ({(T : H →L[ℂ] H)} : Set (H →L[ℂ] H)) ∧
      Commute w T ∧ w * T ≤ 0 ∧ 0 ≤ (1 - w) * T := by
  have hT' : IsSelfAdjoint (T : H →L[ℂ] H) := congrArg Subtype.val hT.star_eq
  have _ : IsStarNormal (T : H →L[ℂ] H) := hT'.isStarNormal
  have hadj_le : VonNeumannAlgebra.adjoin ({(T : H →L[ℂ] H)} : Set (H →L[ℂ] H)) ≤ M :=
    VonNeumannAlgebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr T.2)
  let B : Set (spectrum ℂ (T : H →L[ℂ] H)) := { z | z.1.re ≤ 0 }
  have hB : MeasurableSet B := measurableSet_Iic.preimage
    (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable)
  let indB : BoundedBorelFunction (spectrum ℂ (T : H →L[ℂ] H)) :=
    BoundedBorelFunction.indicator B hB 1
  let idT : BoundedBorelFunction (spectrum ℂ (T : H →L[ℂ] H)) :=
    BoundedBorelFunction.ofContinuousMap
      ((ContinuousMap.id ℂ).restrict (spectrum ℂ (T : H →L[ℂ] H)))
  have hC : ∀ z : spectrum ℂ (T : H →L[ℂ] H), ‖z.1‖ ≤ ‖(T : H →L[ℂ] H)‖ := fun z ↦
    quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℂ (T : H →L[ℂ] H) z.2)
  let negSqrt := specNegSqrtFun (spectrum ℂ (T : H →L[ℂ] H)) ‖(T : H →L[ℂ] H)‖ hC
  let posSqrt := specPosSqrtFun (spectrum ℂ (T : H →L[ℂ] H)) ‖(T : H →L[ℂ] H)‖ hC
  let w : M := ⟨(T : H →L[ℂ] H).borelCalculus indB, hadj_le (borelCalculus_mem_adjoin indB)⟩
  let k₁ : M := ⟨(T : H →L[ℂ] H).borelCalculus negSqrt, hadj_le (borelCalculus_mem_adjoin negSqrt)⟩
  let k₂ : M := ⟨(T : H →L[ℂ] H).borelCalculus posSqrt, hadj_le (borelCalculus_mem_adjoin posSqrt)⟩
  have hw_proj : IsStarProjection w := by
    have hp := borelCalculus_indicator_isStarProjection (a := (T : H →L[ℂ] H)) hB
    exact ⟨Subtype.ext hp.isIdempotentElem.eq, Subtype.ext hp.isSelfAdjoint.star_eq⟩
  have hcomm : Commute w T := Subtype.ext ((T : H →L[ℂ] H).commute_borelCalculus indB).symm.eq
  have hneg_fn : -(indB * idT) = star negSqrt * negSqrt := by
    apply BoundedBorelFunction.coe_injective; ext z
    have hre_eq : (z.1.re : ℂ) = z.1 := (hT'.mem_spectrum_eq_re z.2).symm
    rw [BoundedBorelFunction.neg_apply, BoundedBorelFunction.mul_apply,
      BoundedBorelFunction.mul_apply, BoundedBorelFunction.star_apply,
      BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
      ContinuousMap.id_apply, BoundedBorelFunction.indicator_apply, specNegSqrtFun_apply]
    change -(Set.indicator B (fun _ ↦ (1 : ℂ)) z * z.1) = _
    by_cases hz : z.1.re ≤ 0
    · have hzB : z ∈ B := hz
      simp only [Set.indicator_of_mem hzB, one_mul, hz, ↓reduceIte, Complex.star_def,
        Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith), Complex.ofReal_neg, hre_eq]
    · have hzB : z ∉ B := hz
      simp [Set.indicator_of_notMem hzB, hz]
  have hpos_fn : (1 - indB) * idT = star posSqrt * posSqrt := by
    apply BoundedBorelFunction.coe_injective; ext z
    have hre_eq : (z.1.re : ℂ) = z.1 := (hT'.mem_spectrum_eq_re z.2).symm
    rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.sub_apply,
      BoundedBorelFunction.one_apply, BoundedBorelFunction.mul_apply,
      BoundedBorelFunction.star_apply, BoundedBorelFunction.ofContinuousMap_apply,
      ContinuousMap.restrict_apply, ContinuousMap.id_apply,
      BoundedBorelFunction.indicator_apply, specPosSqrtFun_apply]
    change (1 - Set.indicator B (fun _ ↦ (1 : ℂ)) z) * z.1 = _
    by_cases hz : z.1.re ≤ 0
    · have hzB : z ∈ B := hz
      simp [Set.indicator_of_mem hzB, hz]
    · have hzB : z ∉ B := hz
      simp only [Set.indicator_of_notMem hzB, sub_zero, one_mul, hz, ↓reduceIte, Complex.star_def,
        Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith), hre_eq]
  have hneg_eq : -(w * T) = star k₁ * k₁ :=
    Subtype.ext (borelCalculus_neg_mul_star_aux indB negSqrt hneg_fn)
  have hpos_eq : (1 - w) * T = star k₂ * k₂ :=
    Subtype.ext (borelCalculus_one_sub_mul_star_aux indB posSqrt hpos_fn)
  refine ⟨w, hw_proj, borelCalculus_mem_adjoin indB, hcomm, ?_, hpos_eq ▸ star_mul_self_nonneg k₂⟩
  exact neg_nonneg.mp (hneg_eq ▸ star_mul_self_nonneg k₁)

/-- Positive spectral cutoff for a nonzero positive operator `D ≥ 0` in a concrete von Neumann
algebra `M`: there exist a nonzero $*$-projection `z ∈ {D}'' ≤ M` commuting with `D` and
`ε > 0` such that `(ε : ℂ) • z ≤ z * D`. -/
theorem exists_proj_pos_cutoff {M : VonNeumannAlgebra H} {D : M} (hD : 0 ≤ D) (hD0 : D ≠ 0) :
    ∃ (z : M) (ε : ℝ), IsStarProjection z ∧ z ≠ 0 ∧ 0 < ε ∧
      (z : H →L[ℂ] H) ∈ VonNeumannAlgebra.adjoin ({(D : H →L[ℂ] H)} : Set (H →L[ℂ] H)) ∧
      Commute z D ∧ (ε : ℂ) • z ≤ z * D := by
  have hD_sa : IsSelfAdjoint (D : H →L[ℂ] H) :=
    congrArg Subtype.val (IsSelfAdjoint.of_nonneg hD).star_eq
  have _ : IsStarNormal (D : H →L[ℂ] H) := hD_sa.isStarNormal
  have hadj_le : VonNeumannAlgebra.adjoin ({(D : H →L[ℂ] H)} : Set (H →L[ℂ] H)) ≤ M :=
    VonNeumannAlgebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr D.2)
  have hnorm_pos : 0 < ‖(D : H →L[ℂ] H)‖ := norm_pos_iff.mpr (fun h ↦ hD0 (Subtype.ext h))
  let ε : ℝ := ‖(D : H →L[ℂ] H)‖ / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let B : Set (spectrum ℂ (D : H →L[ℂ] H)) := { x | ε ≤ x.1.re }
  have hB : MeasurableSet B := measurableSet_Ici.preimage
    (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable)
  let indB : BoundedBorelFunction (spectrum ℂ (D : H →L[ℂ] H)) :=
    BoundedBorelFunction.indicator B hB 1
  let idD : BoundedBorelFunction (spectrum ℂ (D : H →L[ℂ] H)) :=
    BoundedBorelFunction.ofContinuousMap
      ((ContinuousMap.id ℂ).restrict (spectrum ℂ (D : H →L[ℂ] H)))
  let z : M := ⟨(D : H →L[ℂ] H).borelCalculus indB, hadj_le (borelCalculus_mem_adjoin indB)⟩
  have hz_proj : IsStarProjection z := by
    have hp := borelCalculus_indicator_isStarProjection (a := (D : H →L[ℂ] H)) hB
    exact ⟨Subtype.ext hp.isIdempotentElem.eq, Subtype.ext hp.isSelfAdjoint.star_eq⟩
  have hspec_nonneg : ∀ x : spectrum ℂ (D : H →L[ℂ] H), 0 ≤ x.1.re := fun x ↦ by
    have hmem : x.1 ∈ spectrum ℂ D :=
      AlgHom.spectrum_apply_subset M.toStarSubalgebra.toSubalgebra.val D x.2
    have hre : (x.1.re : ℂ) = x.1 := (hD_sa.mem_spectrum_eq_re x.2).symm
    have hr : x.1.re ∈ spectrum ℝ D :=
      (spectrum.algebraMap_mem_iff ℂ).mp (by simpa [hre] using hmem)
    exact spectrum_nonneg_of_nonneg hD hr
  have h_id : (D : H →L[ℂ] H).borelCalculus idD = (D : H →L[ℂ] H) :=
    ContinuousLinearMap.borelCalculus_restrict_id (D : H →L[ℂ] H)
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hz1 : (D : H →L[ℂ] H).borelCalculus indB = 0 := congrArg Subtype.val hz0
    have hD_eq : (D : H →L[ℂ] H) = (D : H →L[ℂ] H).borelCalculus ((1 - indB) * idD) := by
      rw [map_mul, map_sub, map_one, hz1, sub_zero, one_mul, h_id]
    have hle : ‖(D : H →L[ℂ] H)‖ ≤ ε := by
      rw [hD_eq]
      refine (D : H →L[ℂ] H).norm_borelCalculus_le hε.le fun x ↦ ?_
      simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.sub_apply,
        BoundedBorelFunction.one_apply, idD, BoundedBorelFunction.ofContinuousMap_apply,
        ContinuousMap.restrict_apply, ContinuousMap.id_apply, indB,
        BoundedBorelFunction.indicator_apply]
      change ‖(1 - Set.indicator B (fun _ ↦ (1 : ℂ)) x) * x.1‖ ≤ ε
      by_cases hx : ε ≤ x.1.re
      · have hxB : x ∈ B := hx
        simp [Set.indicator_of_mem hxB, hε.le]
      · have hxB : x ∉ B := hx
        simp only [Set.indicator_of_notMem hxB, sub_zero, one_mul]
        have hre_eq : (x.1.re : ℂ) = x.1 := (hD_sa.mem_spectrum_eq_re x.2).symm
        rw [← hre_eq, Complex.norm_real, Real.norm_of_nonneg (hspec_nonneg x)]
        linarith
    dsimp only [ε] at hle
    linarith
  have hC : ∀ x : spectrum ℂ (D : H →L[ℂ] H), ‖x.1‖ ≤ ‖(D : H →L[ℂ] H)‖ := fun x ↦
    quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℂ (D : H →L[ℂ] H) x.2)
  let cutSqrt := specCutoffSqrtFun (spectrum ℂ (D : H →L[ℂ] H)) ε ‖(D : H →L[ℂ] H)‖ hε.le hC
  let k : M := ⟨(D : H →L[ℂ] H).borelCalculus cutSqrt, hadj_le (borelCalculus_mem_adjoin cutSqrt)⟩
  have hdiff_fn : indB * idD - (ε : ℂ) • indB = star cutSqrt * cutSqrt := by
    apply BoundedBorelFunction.coe_injective; ext x
    have hre_eq : (x.1.re : ℂ) = x.1 := (hD_sa.mem_spectrum_eq_re x.2).symm
    rw [BoundedBorelFunction.sub_apply, BoundedBorelFunction.mul_apply,
      BoundedBorelFunction.smul_apply, BoundedBorelFunction.mul_apply,
      BoundedBorelFunction.star_apply, BoundedBorelFunction.ofContinuousMap_apply,
      ContinuousMap.restrict_apply, ContinuousMap.id_apply,
      BoundedBorelFunction.indicator_apply, specCutoffSqrtFun_apply]
    change Set.indicator B (fun _ ↦ (1 : ℂ)) x * x.1 -
        (ε : ℂ) * Set.indicator B (fun _ ↦ (1 : ℂ)) x = _
    by_cases hx : ε ≤ x.1.re
    · have hxB : x ∈ B := hx
      simp only [Set.indicator_of_mem hxB, one_mul, mul_one, hx, ↓reduceIte, Complex.star_def,
        Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hx), Complex.ofReal_sub, hre_eq]
    · have hxB : x ∉ B := hx
      simp [Set.indicator_of_notMem hxB, hx]
  have hdiff_eq : z * D - (ε : ℂ) • z = star k * k :=
    Subtype.ext (borelCalculus_cutoff_star_aux indB cutSqrt (ε : ℂ) hdiff_fn)
  refine ⟨z, ε, hz_proj, hz_ne, hε, borelCalculus_mem_adjoin indB,
    Subtype.ext ((D : H →L[ℂ] H).commute_borelCalculus indB).symm.eq,
    sub_nonneg.mp (hdiff_eq ▸ star_mul_self_nonneg k)⟩

/-- If an operator `x : H →L[ℂ] H` commutes with every $*$-projection in a concrete von Neumann
algebra `A`, then `x ∈ A.commutant`. -/
theorem mem_commutant_of_forall_commute_isStarProjection {A : VonNeumannAlgebra H}
    {x : H →L[ℂ] H} (hcomm : ∀ p : A, IsStarProjection p → Commute x (p : H →L[ℂ] H)) :
    x ∈ A.commutant := by
  have hsa_comm : ∀ h : H →L[ℂ] H, h ∈ A → IsSelfAdjoint h → Commute x h := by
    intro h hhA hh_sa
    have _ : IsStarNormal h := hh_sa.isStarNormal
    have hadj_le : VonNeumannAlgebra.adjoin ({h} : Set (H →L[ℂ] H)) ≤ A :=
      VonNeumannAlgebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hhA)
    have happrox : ∀ ε : ℝ, 0 < ε → ‖x * h - h * x‖ ≤ 2 * ‖x‖ * ε := by
      intro ε hε
      let R : ℝ := ‖h‖ + 1
      have hR : 0 < R := by dsimp only [R]; linarith [norm_nonneg h]
      obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * R / ε)
      have hN_pos : 0 < N := Nat.cast_pos.mp (lt_trans (by positivity) hN_gt)
      have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hstep : 2 * R / (N : ℝ) < ε := by
        rw [div_lt_iff₀ hN_posR]; linarith [(div_lt_iff₀ hε).mp hN_gt]
      let B : Fin N → Set (spectrum ℂ h) := fun k ↦
        (fun z : spectrum ℂ h ↦ z.1.re) ⁻¹'
          Set.Ico (-R + (k : ℝ) * (2 * R / (N : ℝ))) (-R + ((k : ℕ) + 1 : ℝ) * (2 * R / (N : ℝ)))
      have hB_meas : ∀ k : Fin N, MeasurableSet (B k) := fun k ↦
        measurableSet_Ico.preimage
          (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable)
      have hB_disj : ∀ j k : Fin N, j ≠ k → Disjoint (B j) (B k) := fun j k hjk ↦ by
        rw [Set.disjoint_left]
        intro z hzj hzk
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
        · have h1 : ((j : ℕ) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have h2 : ((j : ℕ) + 1 : ℝ) * (2 * R / (N : ℝ)) ≤ (k : ℝ) * (2 * R / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          linarith [hzj.2, hzk.1]
        · have h1 : ((k : ℕ) + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          have h2 : ((k : ℕ) + 1 : ℝ) * (2 * R / (N : ℝ)) ≤ (j : ℝ) * (2 * R / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          linarith [hzk.2, hzj.1]
      have hB_cover : ∀ z : spectrum ℂ h, ∃ k : Fin N, z ∈ B k := fun z ↦ by
        have hre_le : |z.1.re| ≤ ‖h‖ := (Complex.abs_re_le_norm z.1).trans
          (quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℂ h z.2))
        have hlo : -R ≤ z.1.re := by dsimp only [R]; linarith [(abs_le.mp hre_le).1]
        have hhi : z.1.re < R := by dsimp only [R]; linarith [(abs_le.mp hre_le).2]
        let t : ℝ := (z.1.re + R) / (2 * R / (N : ℝ))
        have ht_nn : 0 ≤ t := div_nonneg (by linarith) (by positivity)
        have ht_lt : t < (N : ℝ) := by
          dsimp only [t]
          rw [div_lt_iff₀ (by positivity)]
          have hcancel : (N : ℝ) * (2 * R / (N : ℝ)) = 2 * R := mul_div_cancel₀ _ hN_posR.ne'
          linarith
        set k₀ : ℕ := Nat.floor t
        have hk₀_lt : k₀ < N := (Nat.floor_lt ht_nn).mpr ht_lt
        refine ⟨⟨k₀, hk₀_lt⟩, ?_, ?_⟩
        · have hfl : (k₀ : ℝ) ≤ t := Nat.floor_le ht_nn
          have hmul := mul_le_mul_of_nonneg_right hfl (show (0 : ℝ) ≤ 2 * R / (N : ℝ) by positivity)
          rw [div_mul_cancel₀ _ (show (2 * R / (N : ℝ)) ≠ 0 by positivity)] at hmul
          linarith
        · have hfl : t < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one t
          have hmul := mul_lt_mul_of_pos_right hfl (show (0 : ℝ) < 2 * R / (N : ℝ) by positivity)
          rw [div_mul_cancel₀ _ (show (2 * R / (N : ℝ)) ≠ 0 by positivity)] at hmul
          linarith
      let E : Fin N → BoundedBorelFunction (spectrum ℂ h) := fun k ↦
        BoundedBorelFunction.indicator (B k) (hB_meas k) 1
      let lam : Fin N → ℂ := fun k ↦ ((-R + (k : ℝ) * (2 * R / (N : ℝ)) : ℝ) : ℂ)
      let g : BoundedBorelFunction (spectrum ℂ h) := ∑ k : Fin N, lam k • E k
      let h_approx : H →L[ℂ] H := h.borelCalculus g
      have hcomm_approx : Commute x h_approx := by
        dsimp only [h_approx, g]
        rw [map_sum]
        refine Commute.sum_right _ _ _ fun k _ ↦ ?_
        rw [map_smul]
        refine Commute.smul_right ?_ (lam k)
        let Pk : A := ⟨h.borelCalculus (E k), hadj_le (borelCalculus_mem_adjoin (E k))⟩
        have hPk : IsStarProjection Pk := by
          have hp := borelCalculus_indicator_isStarProjection (a := h) (hB_meas k)
          exact ⟨Subtype.ext hp.isIdempotentElem.eq, Subtype.ext hp.isSelfAdjoint.star_eq⟩
        exact hcomm Pk hPk
      have hdist : ‖h - h_approx‖ ≤ ε := by
        let idSpec : BoundedBorelFunction (spectrum ℂ h) :=
          BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ h))
        have hsub : h - h_approx = h.borelCalculus (idSpec - g) := by
          rw [map_sub, ContinuousLinearMap.borelCalculus_restrict_id]
        rw [hsub]
        refine h.norm_borelCalculus_le hε.le fun z ↦ ?_
        obtain ⟨k, hk⟩ := hB_cover z
        have hgz : g z = lam k := by
          change (∑ j : Fin N, lam j • E j) z = lam k
          rw [finset_sum_boundedBorel_apply, Finset.sum_eq_single k]
          · simp [E, BoundedBorelFunction.smul_apply, BoundedBorelFunction.indicator_apply,
              Set.indicator_of_mem hk]
          · intro j _ hj
            have hnot : z ∉ B j := Set.disjoint_left.mp (hB_disj k j hj.symm) hk
            simp [E, BoundedBorelFunction.smul_apply, BoundedBorelFunction.indicator_apply,
              Set.indicator_of_notMem hnot]
          · intro h'; exact absurd (Finset.mem_univ k) h'
        rw [BoundedBorelFunction.sub_apply, hgz]
        simp only [idSpec, BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
          ContinuousMap.id_apply]
        have hre_eq : (z.1.re : ℂ) = z.1 := (hh_sa.mem_spectrum_eq_re z.2).symm
        rw [← hre_eq]; dsimp only [lam]
        rw [← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hk.1)]
        have hgap : z.1.re - (-R + (k : ℝ) * (2 * R / (N : ℝ))) < 2 * R / (N : ℝ) := by
          have := hk.2; linarith
        linarith
      have heq : x * h - h * x = x * (h - h_approx) - (h - h_approx) * x := by
        have hc : x * h_approx = h_approx * x := hcomm_approx.eq
        calc x * h - h * x = x * h - x * h_approx + h_approx * x - h * x := by rw [hc]; abel
          _ = x * (h - h_approx) - (h - h_approx) * x := by noncomm_ring
      rw [heq]
      calc ‖x * (h - h_approx) - (h - h_approx) * x‖
          ≤ ‖x * (h - h_approx)‖ + ‖(h - h_approx) * x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ * ‖h - h_approx‖ + ‖h - h_approx‖ * ‖x‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖x‖ * ε + ε * ‖x‖ := add_le_add
            (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
        _ = 2 * ‖x‖ * ε := by ring
    have hnorm0 : ‖x * h - h * x‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      by_contra hpos
      push Not at hpos
      have hden : 0 < 2 * ‖x‖ + 1 := by linarith [norm_nonneg x]
      let ε : ℝ := ‖x * h - h * x‖ / (2 * (2 * ‖x‖ + 1))
      have hε : 0 < ε := div_pos hpos (by positivity)
      have hle := happrox ε hε
      have hlt : 2 * ‖x‖ * ε < ‖x * h - h * x‖ := by
        dsimp only [ε]
        have h1 : 2 * ‖x‖ * (‖x * h - h * x‖ / (2 * (2 * ‖x‖ + 1))) =
            ‖x * h - h * x‖ * (‖x‖ / (2 * ‖x‖ + 1)) := by
          field_simp [hden.ne']
        rw [h1]
        have hfrac : ‖x‖ / (2 * ‖x‖ + 1) < 1 := by
          rw [div_lt_one hden]; linarith [norm_nonneg x]
        nlinarith
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  rw [mem_commutant_iff]
  intro y hyA
  let y₁ : H →L[ℂ] H := ((2 : ℂ)⁻¹) • (y + star y)
  let y₂ : H →L[ℂ] H := ((-(2 : ℂ)⁻¹ * Complex.I)) • (y - star y)
  have hsplit : y = y₁ + Complex.I • y₂ := by
    dsimp only [y₁, y₂]; rw [smul_smul]
    have hI : Complex.I * (-(2 : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ := by
      calc Complex.I * (-(2 : ℂ)⁻¹ * Complex.I)
          = -(2 : ℂ)⁻¹ * (Complex.I * Complex.I) := by ring
        _ = -(2 : ℂ)⁻¹ * (-1) := by rw [Complex.I_mul_I]
        _ = (2 : ℂ)⁻¹ := by ring
    rw [hI, ← smul_add, add_add_sub_cancel, ← two_smul ℂ y, smul_smul]; norm_num
  have hy₁A : y₁ ∈ A := SMulMemClass.smul_mem _ (add_mem hyA (star_mem hyA))
  have hy₂A : y₂ ∈ A := SMulMemClass.smul_mem _ (sub_mem hyA (star_mem hyA))
  have hy₁_sa : IsSelfAdjoint y₁ := by
    rw [IsSelfAdjoint]; dsimp only [y₁]; rw [star_smul, star_add, star_star, add_comm]; simp
  have hy₂_sa : IsSelfAdjoint y₂ := by
    rw [IsSelfAdjoint]; dsimp only [y₂]
    rw [star_smul, star_sub, star_star, ← neg_sub y (star y), smul_neg]
    simp
  have hcomm_xy : Commute x y := by
    rw [hsplit]
    exact (hsa_comm y₁ hy₁A hy₁_sa).add_right ((hsa_comm y₂ hy₂A hy₂_sa).smul_right Complex.I)
  exact hcomm_xy.symm

end UnitaryAndSelfAdjointBorel

end

end VonNeumannAlgebra
