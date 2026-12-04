module

public import PaperLib.Probability.BrownianMotion.BrownianExcursion.BridgeDensity

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Dimensional Lebesgue Density of the Standard Brownian Excursion

This module derives the exact finite-dimensional Lebesgue density of `stdBrownianExcursionMeasure`
at strictly ordered interior times `0 < t_0 < t_1 < ... < t_m < 1` from the Brownian bridge density
in `PaperLib.Probability.BrownianMotion.BrownianExcursion.BridgeDensity` and Lévy–Williams–McKean's
three-dimensional Bessel bridge representation
`stdBrownianExcursionMeasure = stdBridgeTripleMeasure.map bessel3NormMap`:

1. **Three-dimensional radial transition kernel**:
   an explicit Householder reflection on `Fin 3 → ℝ` reduces any nonzero basepoint `u` to
   `(0, 0, ‖u‖)`; 2D polar coordinates (`lintegral_comp_polarCoord_symm`), the radial substitution
   `r = √(ρ^2 + z^2)`, Tonelli's theorem, and the 1D fundamental theorem of calculus evaluate
   `∫_{ℝ^3} φ_s^{(3)}(v - u) F(‖v‖) dv = ∫_0^∞ (r / ‖u‖) * p^+_s(‖u‖, r) * F(r) dr`,
   where `p^+_s(x, y) = φ_s(y - x) - φ_s(y + x)` is the killed Brownian transition density on
   `(0, ∞)`.
2. **Brownian excursion finite-dimensional density**:
   iterating the 3D radial transition identity backwards across `v_m, ..., v_1` telescopes the
   radial factors `‖v_i‖ / ‖v_i‖ = 1` and yields the exact finite-dimensional Lebesgue density
   `excursionDensity t` of `stdBrownianExcursionMeasure` on `(0, ∞)^{m+1}`.

## Main declarations

* `ProbabilityTheory.map_eval_stdBrownianExcursionMeasure_eq_withDensity`.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der
  mathematischen Wissenschaften 293, Springer, Berlin, 1999, Chapter XII, §4.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts
  in Mathematics 113, Springer, New York, 1991, Chapter 4, §4.3.
* K. L. Chung, *Excursions in Brownian motion*, Ark. Mat. 14 (1976), 155–177,
  DOI:10.1007/BF02385832.

## Tags

Brownian excursion, Bessel bridge, finite-dimensional density, killed heat kernel, polar coordinates
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace PaperLib.BrownianExcursion

/-! ### 1. Three-Dimensional Radial Transition Kernel -/

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
private def normSq3 (v : Fin 3 → ℝ) : ℝ :=
  (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2

/-- Euclidean norm on `Fin 3 → ℝ`. -/
private def norm3 (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (normSq3 v)

/-- Three-dimensional centered Gaussian heat kernel on `Fin 3 → ℝ`. -/
private def heatKernel3 (s : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  heatKernel s (v 0) * heatKernel s (v 1) * heatKernel s (v 2)

private lemma normSq3_nonneg (v : Fin 3 → ℝ) : 0 ≤ normSq3 v := by
  unfold normSq3; positivity

private lemma norm3_nonneg (v : Fin 3 → ℝ) : 0 ≤ norm3 v :=
  Real.sqrt_nonneg _

private lemma normSq3_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < normSq3 v := by
  by_contra h
  push Not at h
  have h0 : normSq3 v = 0 := le_antisymm h (normSq3_nonneg v)
  unfold normSq3 at h0
  apply hv; ext i
  have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), h0]
  have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), h0]
  have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), h0]
  fin_cases i <;> assumption

private lemma norm3_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < norm3 v :=
  Real.sqrt_pos.mpr (normSq3_pos_of_ne_zero hv)

private lemma heatKernel3_eq (s : ℝ) (v : Fin 3 → ℝ) :
    heatKernel3 s v = (Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3 * Real.exp (-(normSq3 v) / (2 * s)) := by
  unfold heatKernel3 normSq3
  simp only [heatKernel_def]
  rw [show (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(v 0 ^ 2) / (2 * s)) *
      ((Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(v 1 ^ 2) / (2 * s))) *
      ((Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(v 2 ^ 2) / (2 * s))) =
      (Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3 *
      (Real.exp (-(v 0 ^ 2) / (2 * s)) * Real.exp (-(v 1 ^ 2) / (2 * s)) *
        Real.exp (-(v 2 ^ 2) / (2 * s))) by ring]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- Householder reflection on `Fin 3 → ℝ` mapping `![0, 0, norm3 u]` to `u` (when `u ≠ 0`),
preserving Euclidean inner product and Lebesgue volume. -/
private lemma exists_orthogonal_map_e3 (u : Fin 3 → ℝ) (_hu : u ≠ 0) :
    ∃ R : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
      MeasurePreserving R volume volume ∧
      (∀ v, normSq3 (R v) = normSq3 v) ∧
      R ![0, 0, norm3 u] = u := by
  set a : ℝ := norm3 u
  have ha2 : a ^ 2 = normSq3 u := Real.sq_sqrt (normSq3_nonneg u)
  let e3 : Fin 3 → ℝ := ![0, 0, a]
  by_cases hEq : u = e3
  · refine ⟨LinearMap.id, MeasurePreserving.id volume, fun _ ↦ rfl, hEq.symm⟩
  · let w : Fin 3 → ℝ := u - e3
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hEq
    set d : ℝ := normSq3 w
    have hd_pos : 0 < d := normSq3_pos_of_ne_zero hw_ne
    have hsq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = d := rfl
    let dot : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun x y ↦ x 0 * y 0 + x 1 * y 1 + x 2 * y 2
    let R : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun v i ↦ v i - (2 * dot v w / d) * w i
        map_add' := fun x y ↦ by
          ext i
          simp only [Pi.add_apply, dot]
          ring
        map_smul' := fun c x ↦ by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dot]
          ring }
    have hR_inv : R.comp R = LinearMap.id := by
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      have hdot_Rv : dot (R v) w = -dot v w := by
        change (v 0 - 2 * dot v w / d * w 0) * w 0 + (v 1 - 2 * dot v w / d * w 1) * w 1 +
            (v 2 - 2 * dot v w / d * w 2) * w 2 = -dot v w
        have hvw : v 0 * w 0 + v 1 * w 1 + v 2 * w 2 = dot v w := rfl
        field_simp [hd_pos.ne']
        have h1 : w 0 * (v 0 * d - 2 * dot v w * w 0) +
            w 1 * (d * v 1 - 2 * dot v w * w 1) +
            w 2 * (d * v 2 - 2 * dot v w * w 2) =
            (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) * d -
              2 * dot v w * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by ring
        rw [h1, hvw, hsq]; ring
      change R v i - (2 * dot (R v) w / d) * w i = v i
      rw [hdot_Rv]
      change (v i - (2 * dot v w / d) * w i) - (2 * -dot v w / d) * w i = v i
      ring
    have hdet2 : (LinearMap.det R) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp, hR_inv, LinearMap.det_id]
    have hdet_ne : LinearMap.det R ≠ 0 := by
      intro h; rw [h] at hdet2; norm_num at hdet2
    have habs_det : |LinearMap.det R| = 1 := by
      have h1 : |LinearMap.det R| ^ 2 = 1 ^ 2 := by rw [sq_abs, hdet2, one_pow]
      nlinarith [abs_nonneg (LinearMap.det R)]
    have hmp : MeasurePreserving R volume volume := by
      refine ⟨(LinearMap.continuous_on_pi R).measurable, ?_⟩
      rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_ne, abs_inv, habs_det, inv_one,
        ENNReal.ofReal_one, one_smul]
    have hnorm : ∀ v, normSq3 (R v) = normSq3 v := fun v ↦ by
      change (v 0 - 2 * dot v w / d * w 0) ^ 2 + (v 1 - 2 * dot v w / d * w 1) ^ 2 +
          (v 2 - 2 * dot v w / d * w 2) ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
      have hvw : v 0 * w 0 + v 1 * w 1 + v 2 * w 2 = dot v w := rfl
      field_simp [hd_pos.ne']
      have h1 : (v 0 * d - 2 * dot v w * w 0) ^ 2 +
          (d * v 1 - 2 * dot v w * w 1) ^ 2 +
          (d * v 2 - 2 * dot v w * w 2) ^ 2 =
          d ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
            4 * dot v w * d * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) +
            4 * dot v w ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by ring
      rw [h1, hsq, hvw]; ring
    have hRe3 : R e3 = u := by
      have hdot_e3 : 2 * dot e3 w = -d := by
        change 2 * (e3 0 * w 0 + e3 1 * w 1 + e3 2 * w 2) = -(w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)
        simp only [w, e3, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        nlinarith [ha2, show normSq3 u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 from rfl]
      ext i
      change e3 i - (2 * dot e3 w / d) * w i = u i
      rw [hdot_e3, neg_div, div_self hd_pos.ne']
      simp [w]
    exact ⟨R, hmp, hnorm, hRe3⟩

/-- 2D polar coordinate radial integration formula: for measurable `G : ℝ → ℝ≥0∞`,
`∫⁻ (x, y), G (√(x^2 + y^2)) = ENNReal.ofReal (2 * π) * ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * G ρ`. -/
private lemma lintegral_radial2 (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ p : ℝ × ℝ, G (Real.sqrt (p.fst ^ 2 + p.snd ^ 2)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * G ρ := by
  rw [← lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod, setLIntegral_prod _ (by
    have hm1 : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.fst :=
      ENNReal.measurable_ofReal.comp measurable_fst
    have hm2 : Measurable fun p : ℝ × ℝ ↦
        G (Real.sqrt ((polarCoord.symm p).fst ^ 2 + (polarCoord.symm p).snd ^ 2)) := by
      simp_rw [polarCoord_symm_apply]
      exact hG.comp (by fun_prop)
    exact (hm1.smul hm2).aemeasurable)]
  have hinner : ∀ ρ ∈ Ioi (0 : ℝ),
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ρ •
          G (Real.sqrt ((polarCoord.symm (ρ, θ)).fst ^ 2 + (polarCoord.symm (ρ, θ)).snd ^ 2)) =
        ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal ρ * G ρ) := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := hρ
    have hcongr : ∀ θ : ℝ,
        ENNReal.ofReal ρ •
          G (Real.sqrt ((polarCoord.symm (ρ, θ)).fst ^ 2 + (polarCoord.symm (ρ, θ)).snd ^ 2)) =
        ENNReal.ofReal ρ * G ρ := fun θ ↦ by
      have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith
      simp only [smul_eq_mul, polarCoord_symm_apply, hsq, Real.sqrt_sq hρ_pos.le]
    simp_rw [hcongr]
    rw [setLIntegral_const, Real.volume_Ioo]
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  exact lintegral_const_mul _ (ENNReal.measurable_ofReal.mul hG)

/-- 1D radial substitution `r = √(ρ^2 + z^2)` for fixed `z : ℝ`:
`∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * F (√(ρ^2 + z^2)) = ∫⁻ r in Ioi |z|, ENNReal.ofReal r * F r`. -/
private lemma lintegral_rho_sqrt_sq_add (z : ℝ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * F (Real.sqrt (ρ ^ 2 + z ^ 2)) =
      ∫⁻ r in Ioi |z|, ENNReal.ofReal r * F r := by
  let f : ℝ → ℝ := fun ρ ↦ Real.sqrt (ρ ^ 2 + z ^ 2)
  have hf_im : f '' Ioi (0 : ℝ) = Ioi |z| := by
    ext r
    simp only [Set.mem_image, Set.mem_Ioi, f]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      have h1 : z ^ 2 < ρ ^ 2 + z ^ 2 := by nlinarith
      calc |z| = Real.sqrt (z ^ 2) := (Real.sqrt_sq_eq_abs z).symm
        _ < Real.sqrt (ρ ^ 2 + z ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg z) h1
    · intro hr
      have h1 : 0 < r ^ 2 - z ^ 2 := by
        have hlt : |z| ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr (abs_nonneg z) two_ne_zero
        rw [sq_abs] at hlt
        linarith
      refine ⟨Real.sqrt (r ^ 2 - z ^ 2), Real.sqrt_pos.mpr h1, ?_⟩
      rw [Real.sq_sqrt h1.le, sub_add_cancel, Real.sqrt_sq ((abs_nonneg z).trans_lt hr).le]
  have hf_inj : Set.InjOn f (Ioi 0) := fun x hx y hy hxy ↦ by
    have hsq := congrArg (fun u ↦ u ^ 2) hxy
    simp only [f, Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + z ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ y ^ 2 + z ^ 2)] at hsq
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    nlinarith
  have hf_deriv : ∀ ρ ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f (ρ / Real.sqrt (ρ ^ 2 + z ^ 2)) (Ioi 0) ρ := fun ρ hρ ↦ by
    have hpos : 0 < ρ ^ 2 + z ^ 2 := by
      have hρ0 : 0 < ρ := hρ; positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + z ^ 2) (2 * ρ) ρ := by
      simpa using (hasDerivAt_pow 2 ρ).add_const (z ^ 2)
    have h2 : HasDerivAt f (ρ / Real.sqrt (ρ ^ 2 + z ^ 2)) ρ := by
      have hsq := HasDerivAt.sqrt h1 hpos.ne'
      convert hsq using 1
      field_simp [Real.sqrt_pos.mpr hpos |>.ne']
    exact h2.hasDerivWithinAt
  rw [← hf_im,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf_deriv hf_inj
      (fun r ↦ ENNReal.ofReal r * F r)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  have hρ0 : 0 < ρ := hρ
  have hsq_pos : 0 < Real.sqrt (ρ ^ 2 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_of_pos (div_pos hρ0 hsq_pos), ← mul_assoc,
    ← ENNReal.ofReal_mul (div_pos hρ0 hsq_pos).le]
  congr 2
  exact (div_mul_cancel₀ ρ hsq_pos.ne').symm

/-- Three-dimensional radial integral on `Fin 3 → ℝ`:
`∫⁻ v : Fin 3 → ℝ, F (norm3 v) =
  ENNReal.ofReal (4 * π) * ∫⁻ r in Ioi 0, ENNReal.ofReal (r^2) * F r`. -/
private lemma lintegral_radial3 (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ v : Fin 3 → ℝ, F (norm3 v) =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * F r := by
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)
  let e2 := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmp1 : MeasurePreserving e1 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)
  have hmp2 : MeasurePreserving e2 volume volume := volume_preserving_finTwoArrow ℝ
  have hF_norm : Measurable fun v : Fin 3 → ℝ ↦ F (norm3 v) :=
    hF.comp (Real.continuous_sqrt.measurable.comp
      ((((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2)).add
        ((measurable_pi_apply 2).pow_const 2)))
  rw [← hmp1.symm.lintegral_comp_emb e1.symm.measurableEmbedding, Measure.volume_eq_prod,
    lintegral_prod (f := fun a ↦ F (norm3 (e1.symm a)))
      (hF_norm.comp e1.symm.measurable).aemeasurable]
  have hslice : ∀ z : ℝ,
      ∫⁻ xy : Fin 2 → ℝ, F (norm3 (e1.symm (z, xy))) =
        ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi |z|, ENNReal.ofReal r * F r := fun z ↦ by
    rw [← hmp2.symm.lintegral_comp_emb e2.symm.measurableEmbedding]
    have hnorm_eq : ∀ p : ℝ × ℝ,
        norm3 (e1.symm (z, e2.symm p)) =
          Real.sqrt (Real.sqrt (p.fst ^ 2 + p.snd ^ 2) ^ 2 + z ^ 2) := fun p ↦ by
      have hc0 : e1.symm (z, e2.symm p) 0 = p.fst := rfl
      have hc1 : e1.symm (z, e2.symm p) 1 = p.snd := rfl
      have hc2 : e1.symm (z, e2.symm p) 2 = z := rfl
      rw [Real.sq_sqrt (by positivity)]
      change Real.sqrt (e1.symm (z, e2.symm p) 0 ^ 2 + e1.symm (z, e2.symm p) 1 ^ 2 +
        e1.symm (z, e2.symm p) 2 ^ 2) = _
      rw [hc0, hc1, hc2]
    simp_rw [hnorm_eq]
    rw [lintegral_radial2 (fun ρ ↦ F (Real.sqrt (ρ ^ 2 + z ^ 2)))
      (hF.comp (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).add_const _)))]
    rw [lintegral_rho_sqrt_sq_add z F]
  simp_rw [hslice]
  have hset : MeasurableSet {p : ℝ × ℝ | |p.fst| < p.snd} :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd).measurableSet
  have hm : Measurable fun p : ℝ × ℝ ↦
      ({q : ℝ × ℝ | |q.fst| < q.snd}).indicator (fun q ↦ ENNReal.ofReal q.snd * F q.snd) p :=
    ((ENNReal.measurable_ofReal.comp measurable_snd).mul (hF.comp measurable_snd)).indicator hset
  have hinner_meas : Measurable fun z : ℝ ↦ ∫⁻ r in Ioi |z|, ENNReal.ofReal r * F r := by
    have heq : (fun z : ℝ ↦ ∫⁻ r in Ioi |z|, ENNReal.ofReal r * F r) =
        fun z : ℝ ↦ ∫⁻ r : ℝ, ({q : ℝ × ℝ | |q.fst| < q.snd}).indicator
          (fun q ↦ ENNReal.ofReal q.snd * F q.snd) (z, r) := by
      ext z
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hzr : |z| < r <;> simp [hzr]
    rw [heq]
    exact hm.lintegral_prod_right'
  rw [lintegral_const_mul _ hinner_meas]
  have hswap : (∫⁻ z : ℝ, ∫⁻ r in Ioi |z|, ENNReal.ofReal r * F r) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * (ENNReal.ofReal r * F r) := by
    have h1 : (∫⁻ z : ℝ, ∫⁻ r in Ioi |z|, ENNReal.ofReal r * F r) =
        ∫⁻ z : ℝ, ∫⁻ r : ℝ,
          ({q : ℝ × ℝ | |q.fst| < q.snd}).indicator (fun q ↦ ENNReal.ofReal q.snd * F q.snd)
            (z, r) := by
      refine lintegral_congr fun z ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hzr : |z| < r <;> simp [hzr]
    rw [h1, lintegral_lintegral_swap hm.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : 0 < r
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hr)]
      have hinner : (fun z : ℝ ↦
          ({q : ℝ × ℝ | |q.fst| < q.snd}).indicator (fun q ↦ ENNReal.ofReal q.snd * F q.snd)
            (z, r)) =
          (Ioo (-r) r).indicator (fun _ ↦ ENNReal.ofReal r * F r) := by
        ext z
        by_cases hz : |z| < r
        · have hz' : z ∈ Ioo (-r) r := abs_lt.mp hz
          simp [hz, hz']
        · have hz' : z ∉ Ioo (-r) r := fun h ↦ hz (abs_lt.mpr h)
          simp [hz, hz']
      rw [hinner, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
      rw [show r - -r = 2 * r by ring, mul_comm]
    · simp only [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
      have hzero : ∀ z : ℝ,
          ({q : ℝ × ℝ | |q.fst| < q.snd}).indicator (fun q ↦ ENNReal.ofReal q.snd * F q.snd)
            (z, r) = 0 := fun z ↦ by
        have hnot : ¬(|z| < r) := by linarith [abs_nonneg z]
        simp [hnot]
      simp [hzero]
  rw [hswap]
  have h2r : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (2 * r) * (ENNReal.ofReal r * F r) =
        ENNReal.ofReal 2 * (ENNReal.ofReal (r ^ 2) * F r) := fun r hr ↦ by
    have hr0 : 0 < r := hr
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h2r,
    lintegral_const_mul _ (show Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ 2) * F r from
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul hF),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

/-- **Three-dimensional radial transition kernel identity**: for `s > 0`, `u ≠ 0` in `Fin 3 → ℝ`,
and measurable `F : ℝ → ℝ≥0∞`,
`∫⁻ v : Fin 3 → ℝ, ENNReal.ofReal (heatKernel3 s (v - u)) * F (norm3 v) =
  ∫⁻ r in Ioi 0, ENNReal.ofReal (r / norm3 u * killedHeatKernel s (norm3 u) r) * F r`. -/
private lemma lintegral_heatKernel3_radial {s : ℝ} (hs : 0 < s) (u : Fin 3 → ℝ) (hu : u ≠ 0)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ v : Fin 3 → ℝ, ENNReal.ofReal (heatKernel3 s (v - u)) * F (norm3 v) =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r / norm3 u * killedHeatKernel s (norm3 u) r) * F r := by
  set a : ℝ := norm3 u
  have ha : 0 < a := norm3_pos_of_ne_zero hu
  -- Step 1: reduce `u` to `e3 = ![0, 0, a]` via Householder reflection `R`
  obtain ⟨R, hR_mp, hR_norm, hR_e3⟩ := exists_orthogonal_map_e3 u hu
  have hmeas_int : Measurable fun v : Fin 3 → ℝ ↦
      ENNReal.ofReal (heatKernel3 s (v - u)) * F (norm3 v) := by
    have hm1 : Measurable fun v : Fin 3 → ℝ ↦ ENNReal.ofReal (heatKernel3 s (v - u)) :=
      ENNReal.measurable_ofReal.comp
        ((((continuous_heatKernel s).comp ((continuous_apply 0).sub continuous_const)).mul
          ((continuous_heatKernel s).comp ((continuous_apply 1).sub continuous_const))).mul
          ((continuous_heatKernel s).comp ((continuous_apply 2).sub continuous_const))).measurable
    have hm2 : Measurable fun v : Fin 3 → ℝ ↦ F (norm3 v) :=
      hF.comp (Real.continuous_sqrt.measurable.comp
        ((((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2)).add
          ((measurable_pi_apply 2).pow_const 2)))
    exact hm1.mul hm2
  rw [← hR_mp.lintegral_comp hmeas_int]
  have hR_integrand : ∀ v : Fin 3 → ℝ,
      ENNReal.ofReal (heatKernel3 s (R v - u)) * F (norm3 (R v)) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3 *
        Real.exp (-((norm3 v) ^ 2 - 2 * a * v 2 + a ^ 2) / (2 * s))) * F (norm3 v) := fun v ↦ by
    have hdiff : normSq3 (R v - u) = (norm3 v) ^ 2 - 2 * a * v 2 + a ^ 2 := by
      rw [← hR_e3, ← map_sub, hR_norm]
      have hvsq : (norm3 v) ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := Real.sq_sqrt (normSq3_nonneg v)
      have he0 : (![0, 0, a] : Fin 3 → ℝ) 0 = 0 := rfl
      have he1 : (![0, 0, a] : Fin 3 → ℝ) 1 = 0 := rfl
      have he2 : (![0, 0, a] : Fin 3 → ℝ) 2 = a := rfl
      change (v 0 - (![0, 0, a] : Fin 3 → ℝ) 0) ^ 2 +
          (v 1 - (![0, 0, a] : Fin 3 → ℝ) 1) ^ 2 +
          (v 2 - (![0, 0, a] : Fin 3 → ℝ) 2) ^ 2 = (norm3 v) ^ 2 - 2 * a * v 2 + a ^ 2
      rw [he0, he1, he2, hvsq]
      ring
    rw [heatKernel3_eq, hdiff]
    have hnorm_v : norm3 (R v) = norm3 v := by unfold norm3; rw [hR_norm]
    rw [hnorm_v]
  simp_rw [hR_integrand]
  -- Step 2: split `Fin 3 → ℝ` as `z = v 2` and `(x, y) = (v 0, v 1)`
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)
  let e2 := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmp1 : MeasurePreserving e1 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)
  have hmp2 : MeasurePreserving e2 volume volume := volume_preserving_finTwoArrow ℝ
  have hm_all : Measurable fun v : Fin 3 → ℝ ↦
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3 *
        Real.exp (-((norm3 v) ^ 2 - 2 * a * v 2 + a ^ 2) / (2 * s))) * F (norm3 v) := by
    have hmn : Measurable norm3 := Real.continuous_sqrt.measurable.comp
      ((((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2)).add
        ((measurable_pi_apply 2).pow_const 2))
    exact (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        (((((hmn.pow_const 2).sub (measurable_const.mul (measurable_pi_apply 2))).add_const
          (a ^ 2)).neg).div_const (2 * s))))).mul (hF.comp hmn)
  rw [← hmp1.symm.lintegral_comp_emb e1.symm.measurableEmbedding, Measure.volume_eq_prod,
    lintegral_prod (f := fun p ↦
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3 *
        Real.exp (-((norm3 (e1.symm p)) ^ 2 - 2 * a * e1.symm p 2 + a ^ 2) / (2 * s))) *
      F (norm3 (e1.symm p))) (hm_all.comp e1.symm.measurable).aemeasurable]
  -- Step 3: 2D polar coordinates + radial substitution `r = √(ρ^2 + z^2)` for fixed `z`
  have hslice : ∀ z : ℝ,
      ∫⁻ xy : Fin 2 → ℝ,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3 *
          Real.exp (-((norm3 (e1.symm (z, xy))) ^ 2 - 2 * a * e1.symm (z, xy) 2 + a ^ 2) /
            (2 * s))) * F (norm3 (e1.symm (z, xy))) =
      ENNReal.ofReal (2 * Real.pi * (Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3) *
        ∫⁻ r in Ioi |z|,
          ENNReal.ofReal (r * Real.exp (-(r ^ 2 - 2 * a * z + a ^ 2) / (2 * s))) * F r :=
    fun z ↦ by
      rw [← hmp2.symm.lintegral_comp_emb e2.symm.measurableEmbedding]
      have hcoord2 : ∀ p : ℝ × ℝ, e1.symm (z, e2.symm p) 2 = z := fun _ ↦ rfl
      have hnorm_eq : ∀ p : ℝ × ℝ,
          norm3 (e1.symm (z, e2.symm p)) =
            Real.sqrt (Real.sqrt (p.fst ^ 2 + p.snd ^ 2) ^ 2 + z ^ 2) := fun p ↦ by
        have hc0 : e1.symm (z, e2.symm p) 0 = p.fst := rfl
        have hc1 : e1.symm (z, e2.symm p) 1 = p.snd := rfl
        have hc2 : e1.symm (z, e2.symm p) 2 = z := rfl
        rw [Real.sq_sqrt (by positivity)]
        change Real.sqrt (e1.symm (z, e2.symm p) 0 ^ 2 + e1.symm (z, e2.symm p) 1 ^ 2 +
          e1.symm (z, e2.symm p) 2 ^ 2) = _
        rw [hc0, hc1, hc2]
      simp_rw [hcoord2, hnorm_eq]
      let G : ℝ → ℝ≥0∞ := fun ρ ↦
        let r := Real.sqrt (ρ ^ 2 + z ^ 2)
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3 *
          Real.exp (-(r ^ 2 - 2 * a * z + a ^ 2) / (2 * s))) * F r
      have hG_meas : Measurable G := by
        have hr : Measurable fun ρ : ℝ ↦ Real.sqrt (ρ ^ 2 + z ^ 2) :=
          Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).add_const _)
        exact (ENNReal.measurable_ofReal.comp
          (measurable_const.mul (Real.continuous_exp.measurable.comp
            (((((hr.pow_const 2).sub_const _).add_const _).neg).div_const _)))).mul (hF.comp hr)
      change ∫⁻ p : ℝ × ℝ, G (Real.sqrt (p.fst ^ 2 + p.snd ^ 2)) = _
      rw [lintegral_radial2 G hG_meas]
      let H : ℝ → ℝ≥0∞ := fun r ↦
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3 *
          Real.exp (-(r ^ 2 - 2 * a * z + a ^ 2) / (2 * s))) * F r
      change ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * H (Real.sqrt (ρ ^ 2 + z ^ 2)) = _
      rw [lintegral_rho_sqrt_sq_add z H]
      have hcoeff : ENNReal.ofReal (2 * Real.pi * (Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3) =
          ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal ((Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3) :=
        ENNReal.ofReal_mul (by positivity)
      rw [hcoeff, mul_assoc]
      congr 1
      rw [← lintegral_const_mul _ (show Measurable fun r : ℝ ↦
        ENNReal.ofReal (r * Real.exp (-(r ^ 2 - 2 * a * z + a ^ 2) / (2 * s))) * F r from
        (ENNReal.measurable_ofReal.comp
          (measurable_id.mul (Real.continuous_exp.measurable.comp
            (((((measurable_id.pow_const 2).sub_const _).add_const _).neg).div_const _)))).mul hF)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 ≤ r := (abs_nonneg z).trans hr.le
      simp only [H, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3),
        ← ENNReal.ofReal_mul hr0]
      congr 2; ring
  simp_rw [hslice]
  -- Step 4: Tonelli swap `(z, r)` and 1D FTC on `∫_{-r}^r exp(a z / s) dz`
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.fst| < q.snd}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd).measurableSet
  let Φ : ℝ × ℝ → ℝ≥0∞ := S.indicator fun q ↦
    ENNReal.ofReal (q.snd * Real.exp (-(q.snd ^ 2 - 2 * a * q.fst + a ^ 2) / (2 * s))) * F q.snd
  have hΦ_meas : Measurable Φ :=
    ((ENNReal.measurable_ofReal.comp
      (measurable_snd.mul (Real.continuous_exp.measurable.comp
        (((((measurable_snd.pow_const 2).sub
          (measurable_const.mul measurable_fst)).add_const _).neg).div_const _)))).mul
      (hF.comp measurable_snd)).indicator hS
  have hinner_meas : Measurable fun z : ℝ ↦ ∫⁻ r in Ioi |z|,
      ENNReal.ofReal (r * Real.exp (-(r ^ 2 - 2 * a * z + a ^ 2) / (2 * s))) * F r := by
    have heq : (fun z : ℝ ↦ ∫⁻ r in Ioi |z|,
          ENNReal.ofReal (r * Real.exp (-(r ^ 2 - 2 * a * z + a ^ 2) / (2 * s))) * F r) =
        fun z : ℝ ↦ ∫⁻ r : ℝ, Φ (z, r) := by
      ext z
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hzr : |z| < r <;> simp [Φ, S, hzr]
    rw [heq]
    exact hΦ_meas.lintegral_prod_right'
  rw [lintegral_const_mul _ hinner_meas]
  have hswap : (∫⁻ z : ℝ, ∫⁻ r in Ioi |z|,
      ENNReal.ofReal (r * Real.exp (-(r ^ 2 - 2 * a * z + a ^ 2) / (2 * s))) * F r) =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r * Real.exp (-(r ^ 2 + a ^ 2) / (2 * s)) *
          (s / a * (Real.exp (a * r / s) - Real.exp (-(a * r / s))))) * F r := by
    have h1 : (∫⁻ z : ℝ, ∫⁻ r in Ioi |z|,
        ENNReal.ofReal (r * Real.exp (-(r ^ 2 - 2 * a * z + a ^ 2) / (2 * s))) * F r) =
        ∫⁻ z : ℝ, ∫⁻ r : ℝ, Φ (z, r) := by
      refine lintegral_congr fun z ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hzr : |z| < r <;> simp [Φ, S, hzr]
    have hΦ_aem : AEMeasurable (Function.uncurry fun z r ↦ Φ (z, r)) (volume.prod volume) :=
      hΦ_meas.aemeasurable
    rw [h1, lintegral_lintegral_swap hΦ_aem, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : 0 < r
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hr)]
      have hinner : (fun z : ℝ ↦ Φ (z, r)) =
          fun z ↦ (Ioo (-r) r).indicator
            (fun z ↦ ENNReal.ofReal (Real.exp (a * z / s)) *
              (ENNReal.ofReal (r * Real.exp (-(r ^ 2 + a ^ 2) / (2 * s))) * F r)) z := by
        ext z
        by_cases hz : |z| < r
        · have hz' : z ∈ Ioo (-r) r := abs_lt.mp hz
          simp only [Φ, S, Set.mem_ofPred_eq, hz, Set.indicator_of_mem, hz']
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          congr 2
          rw [mul_left_comm, ← Real.exp_add]
          congr 2; ring
        · have hz' : z ∉ Ioo (-r) r := fun h ↦ hz (abs_lt.mpr h)
          simp [Φ, S, hz, hz']
      rw [hinner, lintegral_indicator measurableSet_Ioo,
        lintegral_mul_const _
          (show Measurable fun z : ℝ ↦ ENNReal.ofReal (Real.exp (a * z / s)) from
            ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp
                ((measurable_const.mul measurable_id).div_const _)))]
      -- Evaluate `∫⁻ z in Ioo (-r) r, ENNReal.ofReal (exp (a * z / s))` via FTC
      have hftc : ∫⁻ z in Ioo (-r) r, ENNReal.ofReal (Real.exp (a * z / s)) =
          ENNReal.ofReal (s / a * (Real.exp (a * r / s) - Real.exp (-(a * r / s)))) := by
        have hcont : Continuous (fun z : ℝ ↦ Real.exp (a * z / s)) := by fun_prop
        have hint : IntegrableOn (fun z : ℝ ↦ Real.exp (a * z / s)) (Ioo (-r) r) :=
          (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
        congr 1
        rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
        have hderiv : ∀ z ∈ Set.uIcc (-r) r,
            HasDerivAt (fun x : ℝ ↦ s / a * Real.exp (a * x / s)) (Real.exp (a * z / s)) z :=
          fun z _ ↦ by
            have h1 : HasDerivAt (fun x : ℝ ↦ a * x / s) (a / s) z := by
              have h := ((hasDerivAt_id' z).const_mul a).div_const s
              simpa [mul_one] using h
            have h2 := h1.exp.const_mul (s / a)
            convert h2 using 1
            field_simp [ha.ne', hs.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont.intervalIntegrable _ _)]
        have hneg : a * (-r) / s = -(a * r / s) := by ring
        rw [hneg]; ring
      rw [hftc, ← mul_assoc, ← ENNReal.ofReal_mul (by
        have hlt : -(a * r / s) ≤ a * r / s := by
          have : 0 ≤ a * r / s := by positivity
          linarith
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr hlt)))]
      congr 2; ring
    · simp only [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
      have hzero : ∀ z : ℝ, Φ (z, r) = 0 := fun z ↦ by
        have hnot : ¬(|z| < r) := by linarith [abs_nonneg z]
        simp [Φ, S, hnot]
      simp [hzero]
  rw [hswap, ← lintegral_const_mul _ (by
    have hpos_m : Measurable fun r : ℝ ↦
        ENNReal.ofReal (r * Real.exp (-(r ^ 2 + a ^ 2) / (2 * s)) *
          (s / a * (Real.exp (a * r / s) - Real.exp (-(a * r / s))))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    exact hpos_m.mul hF)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hr
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [killedHeatKernel_def, heatKernel_def, heatKernel_def]
  have hsqrt_sq : (Real.sqrt (2 * Real.pi * s)) ^ 2 = 2 * Real.pi * s :=
    Real.sq_sqrt (by positivity)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * s) := Real.sqrt_pos.mpr (by positivity)
  have hexp1 : Real.exp (-(r ^ 2 + a ^ 2) / (2 * s)) * Real.exp (a * r / s) =
      Real.exp (-((r - a) ^ 2) / (2 * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(r ^ 2 + a ^ 2) / (2 * s)) * Real.exp (-(a * r / s)) =
      Real.exp (-((r + a) ^ 2) / (2 * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcomb : Real.exp (-(r ^ 2 + a ^ 2) / (2 * s)) *
      (Real.exp (a * r / s) - Real.exp (-(a * r / s))) =
      Real.exp (-((r - a) ^ 2) / (2 * s)) - Real.exp (-((r + a) ^ 2) / (2 * s)) := by
    rw [mul_sub, hexp1, hexp2]
  calc 2 * Real.pi * (Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3 *
        (r * Real.exp (-(r ^ 2 + a ^ 2) / (2 * s)) *
          (s / a * (Real.exp (a * r / s) - Real.exp (-(a * r / s)))))
      = (2 * Real.pi * s * (Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3) * (r / a) *
          (Real.exp (-(r ^ 2 + a ^ 2) / (2 * s)) *
            (Real.exp (a * r / s) - Real.exp (-(a * r / s)))) := by ring
    _ = (Real.sqrt (2 * Real.pi * s))⁻¹ * (r / a) *
          (Real.exp (-((r - a) ^ 2) / (2 * s)) - Real.exp (-((r + a) ^ 2) / (2 * s))) := by
        rw [hcomb]
        have hinv : 2 * Real.pi * s * (Real.sqrt (2 * Real.pi * s))⁻¹ ^ 3 =
            (Real.sqrt (2 * Real.pi * s))⁻¹ := by
          set q := Real.sqrt (2 * Real.pi * s)
          have hq : q ^ 2 = 2 * Real.pi * s := hsqrt_sq
          have hq0 : q ≠ 0 := hsqrt_pos.ne'
          calc 2 * Real.pi * s * q⁻¹ ^ 3 = q ^ 2 * q⁻¹ ^ 3 := by rw [hq]
            _ = q⁻¹ := by field_simp [hq0]
        rw [hinv]
    _ = r / a * ((Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-((r - a) ^ 2) / (2 * s)) -
          (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-((r + a) ^ 2) / (2 * s))) := by ring

/-! ### 2. Finite-Dimensional Lebesgue Density of `stdBrownianExcursionMeasure` -/

/-- Inductively integrate out the 3D spatial vectors `(v_0, ..., v_m)` weighted by the 3D Brownian
bridge density, yielding the exact radial integral with `excursionDensity t`. -/
private lemma lintegral_bessel3_bridge_step :
    ∀ {m : ℕ} (t : Fin (m + 1) → unitInterval),
      StrictMono t → 0 < (t 0 : ℝ) → (t (Fin.last m) : ℝ) < 1 →
      ∀ (G : (Fin (m + 1) → ℝ) → ℝ≥0∞), Measurable G →
      ∫⁻ v : Fin (m + 1) → (Fin 3 → ℝ),
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ 3 * heatKernel3 (t 0 : ℝ) (v 0) *
          (∏ i : Fin m, heatKernel3 ((t i.succ : ℝ) - (t i.castSucc : ℝ))
            (v i.succ - v i.castSucc)) *
          heatKernel3 (1 - (t (Fin.last m) : ℝ)) (v (Fin.last m))) *
        G (fun i ↦ norm3 (v i)) =
      ∫⁻ x : Fin (m + 1) → ℝ, ENNReal.ofReal (excursionDensity t x) * G x := by
  have hgen : ∀ (m : ℕ) (t : Fin (m + 1) → unitInterval),
      StrictMono t → 0 < (t 0 : ℝ) →
      ∀ (H : (Fin (m + 1) → ℝ) → ℝ≥0∞), Measurable H →
      ∫⁻ v : Fin (m + 1) → (Fin 3 → ℝ),
        ENNReal.ofReal (heatKernel3 (t 0 : ℝ) (v 0) *
          ∏ i : Fin m, heatKernel3 ((t i.succ : ℝ) - (t i.castSucc : ℝ))
            (v i.succ - v i.castSucc)) *
        H (fun i ↦ norm3 (v i)) =
      ∫⁻ x : Fin (m + 1) → ℝ,
        ({y : Fin (m + 1) → ℝ | ∀ i, 0 < y i}).indicator (fun y ↦
          ENNReal.ofReal (2 * excursionEntryDensity (t 0 : ℝ) (y 0) *
            (∏ i : Fin m, killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
              (y i.castSucc) (y i.succ)) * y (Fin.last m)) * H y) x := by
    intro m
    induction m with
    | zero =>
      intro t _ ht0 H hH
      let eV := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ Fin 3 → ℝ)
      let eX := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
      have hmpV : MeasurePreserving eV volume volume :=
        measurePreserving_piUnique (fun _ : Fin 1 ↦ (volume : Measure (Fin 3 → ℝ)))
      have hmpX : MeasurePreserving eX volume volume :=
        measurePreserving_piUnique (fun _ : Fin 1 ↦ (volume : Measure ℝ))
      rw [← hmpV.symm.lintegral_comp_emb eV.symm.measurableEmbedding,
        ← hmpX.symm.lintegral_comp_emb eX.symm.measurableEmbedding]
      have hlhs : (fun v : Fin 3 → ℝ ↦
          ENNReal.ofReal (heatKernel3 (t 0 : ℝ) (eV.symm v 0) *
            ∏ i : Fin 0, heatKernel3 ((t i.succ : ℝ) - (t i.castSucc : ℝ))
              (eV.symm v i.succ - eV.symm v i.castSucc)) *
          H (fun i ↦ norm3 (eV.symm v i))) =
          fun v : Fin 3 → ℝ ↦
            ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (t 0 : ℝ)))⁻¹ ^ 3 *
              Real.exp (-((norm3 v) ^ 2) / (2 * (t 0 : ℝ)))) * H (eX.symm (norm3 v)) := by
        ext v
        have hv0 : eV.symm v 0 = v := rfl
        have hcomp : (fun i : Fin 1 ↦ norm3 (eV.symm v i)) = eX.symm (norm3 v) := by
          ext i; fin_cases i; rfl
        rw [Fin.prod_univ_zero, mul_one, hv0, hcomp, heatKernel3_eq,
          show normSq3 v = (norm3 v) ^ 2 from (Real.sq_sqrt (normSq3_nonneg v)).symm]
      rw [hlhs]
      let F : ℝ → ℝ≥0∞ := fun r ↦
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (t 0 : ℝ)))⁻¹ ^ 3 *
          Real.exp (-(r ^ 2) / (2 * (t 0 : ℝ)))) * H (eX.symm r)
      have hF : Measurable F :=
        (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hH.comp eX.symm.measurable)
      have hIF : Measurable fun r : ℝ ↦
          (Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ 2) * F r) r :=
        ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul hF).indicator
          measurableSet_Ioi
      rw [lintegral_radial3 F hF, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_const_mul _ hIF]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : 0 < r
      · have hr' : eX.symm r ∈ {y : Fin 1 → ℝ | ∀ i, 0 < y i} := by
          intro i; fin_cases i; exact hr
        simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hr), Set.indicator_of_mem hr', F,
          Fin.prod_univ_zero, mul_one]
        have hx0 : eX.symm r 0 = r := rfl
        have hxl : eX.symm r (Fin.last 0) = r := rfl
        rw [hx0, hxl, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [excursionEntryDensity_def]
        have ht0_sq : (Real.sqrt (2 * Real.pi * (t 0 : ℝ))) ^ 2 = 2 * Real.pi * (t 0 : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hcube : Real.sqrt (2 * Real.pi * (t 0 : ℝ) ^ 3) =
            Real.sqrt (2 * Real.pi * (t 0 : ℝ)) * (t 0 : ℝ) := by
          rw [show 2 * Real.pi * (t 0 : ℝ) ^ 3 = (2 * Real.pi * (t 0 : ℝ)) * (t 0 : ℝ) ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq ht0.le]
        rw [hcube]
        have hsq_pos : 0 < Real.sqrt (2 * Real.pi * (t 0 : ℝ)) := by positivity
        field_simp [hsq_pos.ne', ht0.ne']
        rw [mul_comm Real.pi 2, ht0_sq]
        ring
      · have hr' : eX.symm r ∉ {y : Fin 1 → ℝ | ∀ i, 0 < y i} := by
          intro h; exact hr (h 0)
        rw [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
          Set.indicator_of_notMem hr', mul_zero]
    | succ m ih =>
      intro t ht ht0 H hH
      let tPrev : Fin (m + 1) → unitInterval := fun i ↦ t i.castSucc
      have htPrev : StrictMono tPrev := fun i j hij ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hij)
      have hdt : 0 < (t (Fin.last (m + 1)) : ℝ) - (t (Fin.last m).castSucc : ℝ) :=
        sub_pos.mpr (Subtype.coe_lt_coe.mpr (ht (Fin.castSucc_lt_last (Fin.last m))))
      let eV := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ Fin 3 → ℝ) (Fin.last (m + 1))
      let eX := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
      have hmpV : MeasurePreserving eV volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ Fin 3 → ℝ) (Fin.last (m + 1))
      have hmpX : MeasurePreserving eX volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
      rw [← hmpV.symm.lintegral_comp_emb eV.symm.measurableEmbedding]
      have hm_outer : Measurable fun p : (Fin 3 → ℝ) × (Fin (m + 1) → Fin 3 → ℝ) ↦
          ENNReal.ofReal (heatKernel3 (t 0 : ℝ) (eV.symm p 0) *
            ∏ i : Fin (m + 1), heatKernel3 ((t i.succ : ℝ) - (t i.castSucc : ℝ))
              (eV.symm p i.succ - eV.symm p i.castSucc)) *
          H (fun i ↦ norm3 (eV.symm p i)) := by
        have hmn : ∀ i : Fin (m + 2), Measurable fun v : Fin (m + 2) → Fin 3 → ℝ ↦
            norm3 (v i) := fun i ↦ by
          change Measurable fun v : Fin (m + 2) → Fin 3 → ℝ ↦
            Real.sqrt ((v i 0) ^ 2 + (v i 1) ^ 2 + (v i 2) ^ 2)
          fun_prop
        have hhk3 : ∀ s : ℝ, Measurable (heatKernel3 s) := fun s ↦
          (((continuous_heatKernel s).measurable.comp (measurable_pi_apply 0)).mul
            ((continuous_heatKernel s).measurable.comp (measurable_pi_apply 1))).mul
            ((continuous_heatKernel s).measurable.comp (measurable_pi_apply 2))
        have hm1 : Measurable fun v : Fin (m + 2) → Fin 3 → ℝ ↦
            ENNReal.ofReal (heatKernel3 (t 0 : ℝ) (v 0) *
              ∏ i : Fin (m + 1), heatKernel3 ((t i.succ : ℝ) - (t i.castSucc : ℝ))
                (v i.succ - v i.castSucc)) :=
          ENNReal.measurable_ofReal.comp (((hhk3 _).comp (measurable_pi_apply 0)).mul
            (Finset.measurable_prod Finset.univ fun i _ ↦
              (hhk3 _).comp ((measurable_pi_apply i.succ).sub (measurable_pi_apply i.castSucc))))
        have hm2 : Measurable fun v : Fin (m + 2) → Fin 3 → ℝ ↦ H (fun i ↦ norm3 (v i)) :=
          hH.comp (Measurable.of_eval hmn)
        exact (hm1.mul hm2).comp eV.symm.measurable
      rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm_outer.aemeasurable]
      let HPrev : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun xPrev ↦
        if 0 < xPrev (Fin.last m) then
          ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r / xPrev (Fin.last m) *
              killedHeatKernel ((t (Fin.last (m + 1)) : ℝ) - (t (Fin.last m).castSucc : ℝ))
                (xPrev (Fin.last m)) r) *
            H (eX.symm (r, xPrev))
        else 0
      have hHPrev_meas : Measurable HPrev := by
        have hopen : MeasurableSet {x : Fin (m + 1) → ℝ | 0 < x (Fin.last m)} :=
          (isOpen_lt continuous_const (continuous_apply (Fin.last m))).measurableSet
        refine Measurable.ite hopen ?_ measurable_const
        have hkern1 : Measurable fun p : (Fin (m + 1) → ℝ) × ℝ ↦
            ENNReal.ofReal (p.snd / p.fst (Fin.last m) *
              killedHeatKernel ((t (Fin.last (m + 1)) : ℝ) - (t (Fin.last m).castSucc : ℝ))
                (p.fst (Fin.last m)) p.snd) := by
          have hk : Measurable fun p : (Fin (m + 1) → ℝ) × ℝ ↦
              killedHeatKernel ((t (Fin.last (m + 1)) : ℝ) - (t (Fin.last m).castSucc : ℝ))
                (p.fst (Fin.last m)) p.snd := by
            have hc : Continuous fun p : (Fin (m + 1) → ℝ) × ℝ ↦
                killedHeatKernel ((t (Fin.last (m + 1)) : ℝ) - (t (Fin.last m).castSucc : ℝ))
                  (p.fst (Fin.last m)) p.snd := by
              change Continuous ((fun q : ℝ × ℝ ↦
                killedHeatKernel ((t (Fin.last (m + 1)) : ℝ) - (t (Fin.last m).castSucc : ℝ))
                  q.fst q.snd) ∘ fun p : (Fin (m + 1) → ℝ) × ℝ ↦ (p.fst (Fin.last m), p.snd))
              exact (continuous_killedHeatKernel _).comp
                (((continuous_apply (Fin.last m)).comp continuous_fst).prodMk continuous_snd)
            exact hc.measurable
          exact ENNReal.measurable_ofReal.comp
            ((measurable_snd.div ((measurable_pi_apply (Fin.last m)).comp measurable_fst)).mul hk)
        have hkern : Measurable fun p : (Fin (m + 1) → ℝ) × ℝ ↦
            ENNReal.ofReal (p.snd / p.fst (Fin.last m) *
              killedHeatKernel ((t (Fin.last (m + 1)) : ℝ) - (t (Fin.last m).castSucc : ℝ))
                (p.fst (Fin.last m)) p.snd) * H (eX.symm (p.snd, p.fst)) :=
          hkern1.mul (hH.comp (eX.symm.measurable.comp (measurable_snd.prodMk measurable_fst)))
        exact hkern.lintegral_prod_right'
      have hae_step :
          (fun vPrev : Fin (m + 1) → Fin 3 → ℝ ↦
            ∫⁻ vLast : Fin 3 → ℝ,
              ENNReal.ofReal (heatKernel3 (t 0 : ℝ) (eV.symm (vLast, vPrev) 0) *
                ∏ i : Fin (m + 1), heatKernel3 ((t i.succ : ℝ) - (t i.castSucc : ℝ))
                  (eV.symm (vLast, vPrev) i.succ - eV.symm (vLast, vPrev) i.castSucc)) *
              H (fun i ↦ norm3 (eV.symm (vLast, vPrev) i))) =ᵐ[volume]
          fun vPrev : Fin (m + 1) → Fin 3 → ℝ ↦
            ENNReal.ofReal (heatKernel3 (tPrev 0 : ℝ) (vPrev 0) *
              ∏ i : Fin m, heatKernel3 ((tPrev i.succ : ℝ) - (tPrev i.castSucc : ℝ))
                (vPrev i.succ - vPrev i.castSucc)) *
            HPrev (fun i ↦ norm3 (vPrev i)) := by
        have hae_ne : ∀ᵐ vPrev : Fin (m + 1) → Fin 3 → ℝ ∂volume, vPrev (Fin.last m) ≠ 0 := by
          let eLast := MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (m + 1) ↦ Fin 3 → ℝ) (Fin.last m)
          have hmpLast : MeasurePreserving eLast volume volume :=
            volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin 3 → ℝ) (Fin.last m)
          have hpre_eq : {v : Fin (m + 1) → Fin 3 → ℝ | v (Fin.last m) = 0} =
              eLast ⁻¹' (({0} : Set (Fin 3 → ℝ)) ×ˢ Set.univ) := by
            ext v
            simp [eLast, MeasurableEquiv.piFinSuccAbove]
          have hpre : volume {v : Fin (m + 1) → Fin 3 → ℝ | v (Fin.last m) = 0} = 0 := by
            rw [hpre_eq, hmpLast.measure_preimage
              ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
              Measure.volume_eq_prod, Measure.prod_prod]
            simp
          exact ae_iff.mpr (by simpa using hpre)
        filter_upwards [hae_ne] with vPrev hvne
        have hpos_last : 0 < norm3 (vPrev (Fin.last m)) := norm3_pos_of_ne_zero hvne
        have hpref_nonneg : 0 ≤ heatKernel3 (tPrev 0 : ℝ) (vPrev 0) *
            ∏ i : Fin m, heatKernel3 ((tPrev i.succ : ℝ) - (tPrev i.castSucc : ℝ))
              (vPrev i.succ - vPrev i.castSucc) := by
          have h3 : ∀ s v, 0 ≤ heatKernel3 s v := fun s v ↦
            mul_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
              (heatKernel_nonneg _ _)
          exact mul_nonneg (h3 _ _) (Finset.prod_nonneg fun _ _ ↦ h3 _ _)
        have hsplit : ∀ vLast : Fin 3 → ℝ,
            ENNReal.ofReal (heatKernel3 (t 0 : ℝ) (eV.symm (vLast, vPrev) 0) *
              ∏ i : Fin (m + 1), heatKernel3 ((t i.succ : ℝ) - (t i.castSucc : ℝ))
                (eV.symm (vLast, vPrev) i.succ - eV.symm (vLast, vPrev) i.castSucc)) *
            H (fun i ↦ norm3 (eV.symm (vLast, vPrev) i)) =
            ENNReal.ofReal (heatKernel3 (tPrev 0 : ℝ) (vPrev 0) *
              ∏ i : Fin m, heatKernel3 ((tPrev i.succ : ℝ) - (tPrev i.castSucc : ℝ))
                (vPrev i.succ - vPrev i.castSucc)) *
            (ENNReal.ofReal (heatKernel3 ((t (Fin.last (m + 1)) : ℝ) -
                (t (Fin.last m).castSucc : ℝ)) (vLast - vPrev (Fin.last m))) *
              H (eX.symm (norm3 vLast, fun i ↦ norm3 (vPrev i)))) := fun vLast ↦ by
          have heV_cast : ∀ j : Fin (m + 1), eV.symm (vLast, vPrev) j.castSucc = vPrev j :=
            fun j ↦ by simp [eV, MeasurableEquiv.piFinSuccAbove]
          have heV_last : eV.symm (vLast, vPrev) (Fin.last (m + 1)) = vLast := by
            simp [eV, MeasurableEquiv.piFinSuccAbove]
          have h0 : eV.symm (vLast, vPrev) 0 = vPrev 0 := by
            rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl, heV_cast]
          have hmid : ∀ i : Fin m,
              eV.symm (vLast, vPrev) i.castSucc.succ = vPrev i.succ ∧
              eV.symm (vLast, vPrev) i.castSucc.castSucc = vPrev i.castSucc := fun i ↦ by
            constructor
            · rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext (by simp), heV_cast]
            · exact heV_cast i.castSucc
          have hlast1 : eV.symm (vLast, vPrev) (Fin.last m).succ = vLast := by
            rw [show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext (by simp), heV_last]
          have hlast0 : eV.symm (vLast, vPrev) (Fin.last m).castSucc = vPrev (Fin.last m) :=
            heV_cast (Fin.last m)
          have hnorm_eq : (fun i : Fin (m + 2) ↦ norm3 (eV.symm (vLast, vPrev) i)) =
              eX.symm (norm3 vLast, fun i ↦ norm3 (vPrev i)) := by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [eV, eX, MeasurableEquiv.piFinSuccAbove]
            · intro j
              simp [eV, eX, MeasurableEquiv.piFinSuccAbove]
          rw [Fin.prod_univ_castSucc, h0, hlast1, hlast0, hnorm_eq]
          have hprod_eq :
              (∏ i : Fin m, heatKernel3 ((t i.castSucc.succ : ℝ) - (t i.castSucc.castSucc : ℝ))
                  (eV.symm (vLast, vPrev) i.castSucc.succ -
                    eV.symm (vLast, vPrev) i.castSucc.castSucc)) =
                ∏ i : Fin m, heatKernel3 ((tPrev i.succ : ℝ) - (tPrev i.castSucc : ℝ))
                  (vPrev i.succ - vPrev i.castSucc) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [(hmid i).left, (hmid i).right,
              show i.castSucc.succ = i.succ.castSucc from Fin.ext (by simp)]
          rw [hprod_eq, ← mul_assoc, show (t 0 : ℝ) = (tPrev 0 : ℝ) from rfl,
            ENNReal.ofReal_mul hpref_nonneg, mul_assoc,
            show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext (by simp)]
        simp_rw [hsplit]
        have hF_meas : Measurable fun r : ℝ ↦
            H (eX.symm (r, fun i ↦ norm3 (vPrev i))) :=
          hH.comp (eX.symm.measurable.comp (measurable_id.prodMk measurable_const))
        have hhk3_meas : Measurable fun vLast : Fin 3 → ℝ ↦
            ENNReal.ofReal (heatKernel3 ((t (Fin.last (m + 1)) : ℝ) -
              (t (Fin.last m).castSucc : ℝ)) (vLast - vPrev (Fin.last m))) *
            H (eX.symm (norm3 vLast, fun i ↦ norm3 (vPrev i))) := by
          have hmn : Measurable norm3 := Real.continuous_sqrt.measurable.comp
            ((((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2)).add
              ((measurable_pi_apply 2).pow_const 2))
          exact (ENNReal.measurable_ofReal.comp
            ((((continuous_heatKernel _).comp ((continuous_apply 0).sub continuous_const)).mul
              ((continuous_heatKernel _).comp ((continuous_apply 1).sub continuous_const))).mul
              ((continuous_heatKernel _).comp
                ((continuous_apply 2).sub continuous_const))).measurable).mul
            (hF_meas.comp hmn)
        rw [lintegral_const_mul _ hhk3_meas,
          lintegral_heatKernel3_radial hdt (vPrev (Fin.last m)) hvne _ hF_meas]
        simp only [HPrev, hpos_last, ↓reduceIte]
      rw [lintegral_congr_ae hae_step, ih tPrev htPrev ht0 HPrev hHPrev_meas]
      rw [← hmpX.symm.lintegral_comp_emb eX.symm.measurableEmbedding]
      have hm_rhs : Measurable fun p : ℝ × (Fin (m + 1) → ℝ) ↦
          ({y : Fin (m + 2) → ℝ | ∀ i, 0 < y i}).indicator (fun y ↦
            ENNReal.ofReal (2 * excursionEntryDensity (t 0 : ℝ) (y 0) *
              (∏ i : Fin (m + 1), killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
                (y i.castSucc) (y i.succ)) * y (Fin.last (m + 1))) * H y) (eX.symm p) := by
        have hopen : IsOpen {y : Fin (m + 2) → ℝ | ∀ i, 0 < y i} := by
          have heq : {y : Fin (m + 2) → ℝ | ∀ i, 0 < y i} =
              ⋂ i : Fin (m + 2), {y : Fin (m + 2) → ℝ | 0 < y i} := by ext y; simp
          rw [heq]
          exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
        have hprod : Measurable fun y : Fin (m + 2) → ℝ ↦
            ∏ i : Fin (m + 1), killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
              (y i.castSucc) (y i.succ) :=
          Finset.measurable_prod Finset.univ fun i _ ↦ by
            have hc : Continuous fun y : Fin (m + 2) → ℝ ↦
                killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
                  (y i.castSucc) (y i.succ) := by
              change Continuous ((fun q : ℝ × ℝ ↦
                killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) q.fst q.snd) ∘
                fun y : Fin (m + 2) → ℝ ↦ (y i.castSucc, y i.succ))
              exact (continuous_killedHeatKernel _).comp
                ((continuous_apply i.castSucc).prodMk (continuous_apply i.succ))
            exact hc.measurable
        have hg : Measurable fun y : Fin (m + 2) → ℝ ↦
            ENNReal.ofReal (2 * excursionEntryDensity (t 0 : ℝ) (y 0) *
              (∏ i : Fin (m + 1), killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
                (y i.castSucc) (y i.succ)) * y (Fin.last (m + 1))) * H y :=
          (ENNReal.measurable_ofReal.comp
            (((measurable_const.mul
              ((continuous_excursionEntryDensity _).measurable.comp (measurable_pi_apply 0))).mul
              hprod).mul (measurable_pi_apply (Fin.last (m + 1))))).mul hH
        exact (hg.indicator hopen.measurableSet).comp eX.symm.measurable
      rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm_rhs.aemeasurable]
      refine lintegral_congr fun xPrev ↦ ?_
      by_cases hx : ∀ i : Fin (m + 1), 0 < xPrev i
      · have hx_last : 0 < xPrev (Fin.last m) := hx (Fin.last m)
        simp only [Set.indicator_of_mem (show xPrev ∈ {y : Fin (m + 1) → ℝ | ∀ i, 0 < y i} from hx),
          HPrev, hx_last, ↓reduceIte]
        have hIr : Measurable fun r : ℝ ↦
            (Ioi (0 : ℝ)).indicator (fun r ↦
              ENNReal.ofReal (r / xPrev (Fin.last m) *
                killedHeatKernel ((t (Fin.last (m + 1)) : ℝ) - (t (Fin.last m).castSucc : ℝ))
                  (xPrev (Fin.last m)) r) *
              H (eX.symm (r, xPrev))) r := by
          have hk : Measurable fun r : ℝ ↦
              killedHeatKernel ((t (Fin.last (m + 1)) : ℝ) - (t (Fin.last m).castSucc : ℝ))
                (xPrev (Fin.last m)) r := by
            have hc : Continuous fun r : ℝ ↦
                killedHeatKernel ((t (Fin.last (m + 1)) : ℝ) - (t (Fin.last m).castSucc : ℝ))
                  (xPrev (Fin.last m)) r := by
              change Continuous ((fun q : ℝ × ℝ ↦
                killedHeatKernel ((t (Fin.last (m + 1)) : ℝ) - (t (Fin.last m).castSucc : ℝ))
                  q.fst q.snd) ∘ fun r ↦ (xPrev (Fin.last m), r))
              exact (continuous_killedHeatKernel _).comp (continuous_const.prodMk continuous_id)
            exact hc.measurable
          exact ((ENNReal.measurable_ofReal.comp ((measurable_id.div_const _).mul hk)).mul
            (hH.comp (eX.symm.measurable.comp (measurable_id.prodMk measurable_const)))).indicator
            measurableSet_Ioi
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_const_mul _ hIr]
        refine lintegral_congr fun r ↦ ?_
        by_cases hr : 0 < r
        · have hall : ∀ i : Fin (m + 2), 0 < eX.symm (r, xPrev) i := fun i ↦ by
            refine Fin.lastCases ?_ ?_ i
            · simpa [eX, MeasurableEquiv.piFinSuccAbove] using hr
            · intro j
              simpa [eX, MeasurableEquiv.piFinSuccAbove] using hx j
          simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hr),
            Set.indicator_of_mem (show eX.symm (r, xPrev) ∈ {y | ∀ i, 0 < y i} from hall)]
          have hpref_nn : 0 ≤ 2 *
              excursionEntryDensity (tPrev 0 : ℝ) (xPrev 0) *
              (∏ i : Fin m, killedHeatKernel ((tPrev i.succ : ℝ) - (tPrev i.castSucc : ℝ))
                (xPrev i.castSucc) (xPrev i.succ)) * xPrev (Fin.last m) := by
            have h0 := excursionEntryDensity_nonneg (s := (tPrev 0 : ℝ)) (hx 0).le
            have hp : 0 ≤ ∏ i : Fin m,
                killedHeatKernel ((tPrev i.succ : ℝ) - (tPrev i.castSucc : ℝ))
                  (xPrev i.castSucc) (xPrev i.succ) :=
              Finset.prod_nonneg fun i _ ↦
                killedHeatKernel_nonneg
                  (sub_pos.mpr (Subtype.coe_lt_coe.mpr (htPrev (Fin.castSucc_lt_succ (i := i)))))
                  (hx i.castSucc).le (hx i.succ).le
            positivity
          rw [← mul_assoc, ← ENNReal.ofReal_mul hpref_nn]
          congr 2
          rw [Fin.prod_univ_castSucc]
          have heX_cast : ∀ j : Fin (m + 1), eX.symm (r, xPrev) j.castSucc = xPrev j :=
            fun j ↦ by simp [eX, MeasurableEquiv.piFinSuccAbove]
          have heX_last : eX.symm (r, xPrev) (Fin.last (m + 1)) = r := by
            simp [eX, MeasurableEquiv.piFinSuccAbove]
          have h0 : eX.symm (r, xPrev) 0 = xPrev 0 := by
            rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl, heX_cast]
          have hlast1 : eX.symm (r, xPrev) (Fin.last m).succ = r := by
            rw [show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext (by simp), heX_last]
          have hlast0 : eX.symm (r, xPrev) (Fin.last m).castSucc = xPrev (Fin.last m) :=
            heX_cast (Fin.last m)
          have hprod_eq :
              (∏ i : Fin m, killedHeatKernel
                  ((t i.castSucc.succ : ℝ) - (t i.castSucc.castSucc : ℝ))
                  (eX.symm (r, xPrev) i.castSucc.castSucc) (eX.symm (r, xPrev) i.castSucc.succ)) =
                ∏ i : Fin m, killedHeatKernel ((tPrev i.succ : ℝ) - (tPrev i.castSucc : ℝ))
                  (xPrev i.castSucc) (xPrev i.succ) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [heX_cast i.castSucc,
              show i.castSucc.succ = i.succ.castSucc from Fin.ext (by simp), heX_cast i.succ]
          rw [h0, hlast1, hlast0, heX_last, hprod_eq,
            show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext (by simp),
            show (t 0 : ℝ) = (tPrev 0 : ℝ) from rfl]
          field_simp [hx_last.ne']
        · have hnot : eX.symm (r, xPrev) ∉ {y : Fin (m + 2) → ℝ | ∀ i, 0 < y i} := by
            intro hall
            exact hr (by simpa [eX, MeasurableEquiv.piFinSuccAbove] using hall (Fin.last (m + 1)))
          simp [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
            Set.indicator_of_notMem hnot]
      · simp only [Set.indicator_of_notMem (show xPrev ∉ {y | ∀ i, 0 < y i} from hx)]
        symm
        refine lintegral_eq_zero_iff' ?_ |>.mpr (ae_of_all _ fun r ↦ ?_)
        · exact (hm_rhs.comp (measurable_id.prodMk measurable_const)).aemeasurable
        · have hnot : eX.symm (r, xPrev) ∉ {y : Fin (m + 2) → ℝ | ∀ i, 0 < y i} := by
            intro hall; apply hx; intro j
            have := hall j.castSucc
            simpa [eX, MeasurableEquiv.piFinSuccAbove] using this
          simp [Set.indicator_of_notMem hnot]
  -- Apply `hgen` with terminal weight `(√(2π))^3 * heatKernel3 (1 - t_m) (v_m) * G`
  intro m t ht ht0 ht1 G hG
  have h1m : 0 < 1 - (t (Fin.last m) : ℝ) := sub_pos.mpr ht1
  let H : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ 3 *
      (Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ))))⁻¹ ^ 3 *
      Real.exp (-((x (Fin.last m)) ^ 2) / (2 * (1 - (t (Fin.last m) : ℝ))))) * G x
  have hH : Measurable H :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul hG
  have hlhs_eq : ∀ v : Fin (m + 1) → Fin 3 → ℝ,
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ 3 * heatKernel3 (t 0 : ℝ) (v 0) *
        (∏ i : Fin m, heatKernel3 ((t i.succ : ℝ) - (t i.castSucc : ℝ))
          (v i.succ - v i.castSucc)) *
        heatKernel3 (1 - (t (Fin.last m) : ℝ)) (v (Fin.last m))) *
      G (fun i ↦ norm3 (v i)) =
      ENNReal.ofReal (heatKernel3 (t 0 : ℝ) (v 0) *
        ∏ i : Fin m, heatKernel3 ((t i.succ : ℝ) - (t i.castSucc : ℝ))
          (v i.succ - v i.castSucc)) *
      H (fun i ↦ norm3 (v i)) := fun v ↦ by
    have hpref_nn : 0 ≤ heatKernel3 (t 0 : ℝ) (v 0) *
        ∏ i : Fin m, heatKernel3 ((t i.succ : ℝ) - (t i.castSucc : ℝ))
          (v i.succ - v i.castSucc) := by
      have h3 : ∀ s w, 0 ≤ heatKernel3 s w := fun s w ↦
        mul_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
          (heatKernel_nonneg _ _)
      exact mul_nonneg (h3 _ _) (Finset.prod_nonneg fun _ _ ↦ h3 _ _)
    simp only [H, ← mul_assoc, ← ENNReal.ofReal_mul hpref_nn]
    congr 2
    rw [heatKernel3_eq (1 - (t (Fin.last m) : ℝ)) (v (Fin.last m)),
      show normSq3 (v (Fin.last m)) = (norm3 (v (Fin.last m))) ^ 2 from
        (Real.sq_sqrt (normSq3_nonneg _)).symm]
    ring
  simp_rw [hlhs_eq]
  rw [hgen m t ht ht0 H hH]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : ∀ i : Fin (m + 1), 0 < x i
  · rw [Set.indicator_of_mem (show x ∈ {y | ∀ i, 0 < y i} from hx)]
    simp only [H, excursionDensity_of_pos t hx]
    have hnn : 0 ≤ 2 * excursionEntryDensity (t 0 : ℝ) (x 0) *
        (∏ i : Fin m, killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
          (x i.castSucc) (x i.succ)) * x (Fin.last m) := by
      have h0 := excursionEntryDensity_nonneg (s := (t 0 : ℝ)) (hx 0).le
      have hp : 0 ≤ ∏ i : Fin m,
          killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (x i.castSucc) (x i.succ) :=
        Finset.prod_nonneg fun i _ ↦
          killedHeatKernel_nonneg
            (sub_pos.mpr (Subtype.coe_lt_coe.mpr (ht (Fin.castSucc_lt_succ (i := i)))))
            (hx i.castSucc).le (hx i.succ).le
      have hl : 0 ≤ x (Fin.last m) := (hx (Fin.last m)).le
      positivity
    rw [← mul_assoc, ← ENNReal.ofReal_mul hnn]
    congr 2
    simp only [excursionEntryDensity_def]
    have hpi : 0 < Real.sqrt (2 * Real.pi) := by positivity
    have hpi2 : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hcube : Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ)) ^ 3) =
        Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ))) * (1 - (t (Fin.last m) : ℝ)) := by
      rw [show 2 * Real.pi * (1 - (t (Fin.last m) : ℝ)) ^ 3 =
        (2 * Real.pi * (1 - (t (Fin.last m) : ℝ))) * (1 - (t (Fin.last m) : ℝ)) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq h1m.le]
    have hsq1m : (Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ)))) ^ 2 =
        2 * Real.pi * (1 - (t (Fin.last m) : ℝ)) := Real.sq_sqrt (by positivity)
    have hsq1m_pos : 0 < Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ))) := by positivity
    have hconst : 2 *
        ((Real.sqrt (2 * Real.pi)) ^ 3 *
          (Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ))))⁻¹ ^ 3) =
        2 * Real.sqrt (2 * Real.pi) /
          Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ)) ^ 3) := by
      rw [hcube]
      field_simp [hpi.ne', hsq1m_pos.ne', h1m.ne']
      nlinarith [hpi2, hsq1m]
    calc 2 *
          (x 0 / Real.sqrt (2 * Real.pi * (t 0 : ℝ) ^ 3) *
            Real.exp (-(x 0 ^ 2) / (2 * (t 0 : ℝ)))) *
          (∏ i : Fin m, killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
            (x i.castSucc) (x i.succ)) *
          x (Fin.last m) *
          ((Real.sqrt (2 * Real.pi)) ^ 3 *
            (Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ))))⁻¹ ^ 3 *
            Real.exp (-(x (Fin.last m) ^ 2) / (2 * (1 - (t (Fin.last m) : ℝ)))))
        = (2 *
            ((Real.sqrt (2 * Real.pi)) ^ 3 *
              (Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ))))⁻¹ ^ 3)) *
          (x 0 / Real.sqrt (2 * Real.pi * (t 0 : ℝ) ^ 3) *
            Real.exp (-(x 0 ^ 2) / (2 * (t 0 : ℝ)))) *
          (∏ i : Fin m, killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
            (x i.castSucc) (x i.succ)) *
          x (Fin.last m) *
          Real.exp (-(x (Fin.last m) ^ 2) / (2 * (1 - (t (Fin.last m) : ℝ)))) := by ring
      _ = 2 * Real.sqrt (2 * Real.pi) *
          (x 0 / Real.sqrt (2 * Real.pi * (t 0 : ℝ) ^ 3) *
            Real.exp (-(x 0 ^ 2) / (2 * (t 0 : ℝ)))) *
          (∏ i : Fin m, killedHeatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
            (x i.castSucc) (x i.succ)) *
          (x (Fin.last m) / Real.sqrt (2 * Real.pi * (1 - (t (Fin.last m) : ℝ)) ^ 3) *
            Real.exp (-(x (Fin.last m) ^ 2) / (2 * (1 - (t (Fin.last m) : ℝ))))) := by
        rw [hconst]; ring
  · rw [Set.indicator_of_notMem (show x ∉ {y | ∀ i, 0 < y i} from hx),
      excursionDensity_of_not_pos t hx]
    simp

/-- **Exact finite-dimensional Lebesgue density of `stdBrownianExcursionMeasure`**:
for strictly ordered interior times `0 < t_0 < ... < t_m < 1`, the pushforward of
`stdBrownianExcursionMeasure` along `e ↦ (e (t 0), ..., e (t m))` has Lebesgue density
`excursionDensity t` on `Fin (m + 1) → ℝ` (supported on `(0, ∞)^{m+1}`). -/
theorem map_eval_stdBrownianExcursionMeasure_eq_withDensity {m : ℕ}
    {t : Fin (m + 1) → unitInterval} (ht : StrictMono t)
    (ht0 : 0 < (t 0 : ℝ)) (ht1 : (t (Fin.last m) : ℝ) < 1) :
    (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)).map
        (fun e (i : Fin (m + 1)) ↦ e (t i)) =
      volume.withDensity (fun x : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (excursionDensity t x)) := by
  let evalT : C(unitInterval, ℝ) → (Fin (m + 1) → ℝ) := fun γ i ↦ γ (t i)
  have hevalT_meas : Measurable evalT :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (t i)
  let μ₃ : Measure (Fin 3 → C(unitInterval, ℝ)) :=
    Measure.pi fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
  let eval3 : (Fin 3 → C(unitInterval, ℝ)) → (Fin 3 → Fin (m + 1) → ℝ) :=
    fun b j ↦ evalT (b j)
  have heval3_meas : Measurable eval3 :=
    Measurable.of_eval fun j ↦ hevalT_meas.comp (measurable_pi_apply j)
  have hpi_map : μ₃.map eval3 =
      Measure.pi fun _ : Fin 3 ↦
        volume.withDensity (fun u : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (bridgeDensity t u)) := by
    rw [Measure.pi_map_pi (fun _ ↦ hevalT_meas.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ ↦
      map_eval_stdBrownianBridgeMeasure_eq_withDensity ht ht0 ht1)
  -- Transpose `(Fin 3 → Fin (m+1) → ℝ) ≃ᵐ (Fin (m+1) → Fin 3 → ℝ)` preserving Lebesgue volume
  let e1 := (MeasurableEquiv.curry (Fin 3) (Fin (m + 1)) ℝ).symm
  let eSwap := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) × Fin 3 ↦ ℝ)
    (Equiv.prodComm (Fin 3) (Fin (m + 1)))
  let e2 := MeasurableEquiv.curry (Fin (m + 1)) (Fin 3) ℝ
  let flip : (Fin 3 → Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → Fin 3 → ℝ) :=
    (e1.trans eSwap).trans e2
  have hflip_apply : ∀ w i j, flip w i j = w j i := fun _ _ _ ↦ rfl
  have hflip_symm_apply : ∀ v j i, flip.symm v j i = v i j := fun _ _ _ ↦ rfl
  have hcurry_mp : ∀ (α β : Type) [Fintype α] [Fintype β],
      MeasurePreserving (MeasurableEquiv.curry α β ℝ).symm
        (volume : Measure (α → β → ℝ)) (volume : Measure (α × β → ℝ)) := by
    intro α β _ _
    let e := (MeasurableEquiv.curry α β ℝ).symm
    refine ⟨e.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun a : α ↦ Set.univ.pi (fun b : β ↦ s (a, b))) := by
      ext f
      simp [e, Set.mem_preimage, Prod.forall]
    rw [hpre]
    change (Measure.pi fun _ : α ↦ (volume : Measure (β → ℝ)))
        (Set.univ.pi fun a : α ↦ Set.univ.pi fun b : β ↦ s (a, b)) = _
    rw [Measure.pi_pi]
    have hβ : ∀ a : α, (volume : Measure (β → ℝ)) (Set.univ.pi fun b : β ↦ s (a, b)) =
        ∏ b : β, volume (s (a, b)) := fun a ↦
      Measure.pi_pi (fun _ : β ↦ (volume : Measure ℝ)) _
    simp_rw [hβ]
    rw [Fintype.prod_prod_type]
  have hflip_mp : MeasurePreserving flip volume volume := by
    have hmp1 : MeasurePreserving e1 volume volume := hcurry_mp (Fin 3) (Fin (m + 1))
    have hmpSwap : MeasurePreserving eSwap volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) × Fin 3 ↦ ℝ)
        (Equiv.prodComm (Fin 3) (Fin (m + 1)))
    have hmp2 : MeasurePreserving e2 volume volume :=
      (hcurry_mp (Fin (m + 1)) (Fin 3)).symm
    exact hmp2.comp (hmpSwap.comp hmp1)
  let rad : (Fin (m + 1) → Fin 3 → ℝ) → (Fin (m + 1) → ℝ) := fun v i ↦ norm3 (v i)
  have hrad_meas : Measurable rad := by
    refine Measurable.of_eval fun i ↦ ?_
    change Measurable fun v : Fin (m + 1) → Fin 3 → ℝ ↦
      Real.sqrt ((v i 0) ^ 2 + (v i 1) ^ 2 + (v i 2) ^ 2)
    fun_prop
  have hcomp : (evalT ∘ bessel3NormMap) = rad ∘ (flip ∘ eval3) := by
    ext b i
    simp [Function.comp_apply, evalT, bessel3NormMap_apply, rad, hflip_apply, eval3, norm3, normSq3]
  rw [coe_stdBrownianExcursionMeasure,
    Measure.map_map hevalT_meas continuous_bessel3NormMap.measurable,
    hcomp, ← Measure.map_map hrad_meas (flip.measurable.comp heval3_meas),
    ← Measure.map_map flip.measurable heval3_meas, hpi_map]
  have hpi_wd :
      (Measure.pi fun _ : Fin 3 ↦
        volume.withDensity (fun u : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (bridgeDensity t u))) =
      volume.withDensity (fun w : Fin 3 → Fin (m + 1) → ℝ ↦
        ∏ j : Fin 3, ENNReal.ofReal (bridgeDensity t (w j))) := by
    have hmeas_bd : Measurable fun u : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (bridgeDensity t u) :=
      ENNReal.measurable_ofReal.comp (continuous_bridgeDensity t).measurable
    have hfin : ∀ j : Fin 3,
        SigmaFinite (volume.withDensity fun u : Fin (m + 1) → ℝ ↦
          ENNReal.ofReal (bridgeDensity t u)) := fun _ ↦ by
      rw [← map_eval_stdBrownianBridgeMeasure_eq_withDensity ht ht0 ht1]
      infer_instance
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    let f : Fin 3 → (Fin (m + 1) → ℝ) → ℝ≥0∞ :=
      fun j u ↦ (s j).indicator (fun u ↦ ENNReal.ofReal (bridgeDensity t u)) u
    have hf_meas : ∀ j : Fin 3, Measurable (f j) := fun j ↦ hmeas_bd.indicator (hs j)
    have hind : (Set.univ.pi s).indicator
        (fun w : Fin 3 → Fin (m + 1) → ℝ ↦ ∏ j : Fin 3, ENNReal.ofReal (bridgeDensity t (w j))) =
        fun w : Fin 3 → Fin (m + 1) → ℝ ↦ ∏ j : Fin 3, f j (w j) := by
      ext w
      by_cases hw : w ∈ Set.univ.pi s
      · simp only [Set.indicator_of_mem hw, f]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact (Set.indicator_of_mem (hw j (Set.mem_univ j))
          (fun u ↦ ENNReal.ofReal (bridgeDensity t u))).symm
      · simp only [Set.indicator_of_notMem hw]
        simp only [Set.mem_univ_pi, not_forall] at hw
        obtain ⟨j₀, hj₀⟩ := hw
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm
    rw [hind]
    -- 3-factor Fubini via `piFinSuccAbove` + `finTwoArrow`
    let g3 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ Fin (m + 1) → ℝ) (Fin.last 2)
    let g2 := MeasurableEquiv.finTwoArrow (α := Fin (m + 1) → ℝ)
    have hmp3 : MeasurePreserving g3 volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ Fin (m + 1) → ℝ) (Fin.last 2)
    have hmp2 : MeasurePreserving g2 volume volume :=
      volume_preserving_finTwoArrow (Fin (m + 1) → ℝ)
    have hprod_meas : Measurable fun w : Fin 3 → Fin (m + 1) → ℝ ↦ ∏ j : Fin 3, f j (w j) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hf_meas j).comp (measurable_pi_apply j)
    rw [← hmp3.symm.lintegral_comp_emb g3.symm.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod (f := fun p ↦ ∏ j : Fin 3, f j (g3.symm p j))
        (hprod_meas.comp g3.symm.measurable).aemeasurable]
    have hinner3 : ∀ u2 : Fin (m + 1) → ℝ,
        (∫⁻ q : Fin 2 → Fin (m + 1) → ℝ, ∏ j : Fin 3, f j (g3.symm (u2, q) j)) =
          (∫⁻ u0 : Fin (m + 1) → ℝ, f 0 u0) * (∫⁻ u1 : Fin (m + 1) → ℝ, f 1 u1) * f 2 u2 := by
      intro u2
      rw [← hmp2.symm.lintegral_comp_emb g2.symm.measurableEmbedding, Measure.volume_eq_prod]
      have h3eq : (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
            ∏ j : Fin 3, f j (g3.symm (u2, g2.symm p) j)) =
          fun p ↦ f 0 p.fst * f 1 p.snd * f 2 u2 := by
        ext p
        rw [Fin.prod_univ_three]
        rfl
      rw [h3eq, lintegral_prod (f := fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
          f 0 p.fst * f 1 p.snd * f 2 u2)
        ((((hf_meas 0).comp measurable_fst).mul ((hf_meas 1).comp measurable_snd)).mul
          measurable_const).aemeasurable]
      have hinner2 : ∀ u0 : Fin (m + 1) → ℝ,
          (∫⁻ u1 : Fin (m + 1) → ℝ, f 0 u0 * f 1 u1 * f 2 u2) =
            f 0 u0 * ((∫⁻ u1 : Fin (m + 1) → ℝ, f 1 u1) * f 2 u2) := fun u0 ↦ by
        simp_rw [mul_assoc]
        rw [lintegral_const_mul _ (show Measurable fun u1 : Fin (m + 1) → ℝ ↦ f 1 u1 * f 2 u2 from
            (hf_meas 1).mul measurable_const),
          lintegral_mul_const _ (hf_meas 1)]
      simp_rw [hinner2]
      rw [lintegral_mul_const _ (hf_meas 0), mul_assoc]
    simp_rw [hinner3]
    rw [lintegral_const_mul _ (hf_meas 2), Fin.prod_univ_three]
    have hfg : ∀ j : Fin 3, (∫⁻ u : Fin (m + 1) → ℝ, f j u) =
        (volume.withDensity fun u ↦ ENNReal.ofReal (bridgeDensity t u)) (s j) := fun j ↦ by
      simp only [f, lintegral_indicator (hs j), withDensity_apply _ (hs j)]
    rw [hfg 0, hfg 1, hfg 2]
  rw [hpi_wd]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hrad_meas hs, Measure.map_apply flip.measurable (hrad_meas hs),
    withDensity_apply _ (flip.measurable (hrad_meas hs)), withDensity_apply _ hs]
  rw [← lintegral_indicator (flip.measurable (hrad_meas hs)), ← lintegral_indicator hs]
  rw [← hflip_mp.symm.lintegral_comp_emb flip.symm.measurableEmbedding]
  have hprod_eq : ∀ v : Fin (m + 1) → Fin 3 → ℝ,
      ((flip ⁻¹' (rad ⁻¹' s)).indicator
          (fun w : Fin 3 → Fin (m + 1) → ℝ ↦
            ∏ j : Fin 3, ENNReal.ofReal (bridgeDensity t (w j))) (flip.symm v)) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ 3 * heatKernel3 (t 0 : ℝ) (v 0) *
        (∏ i : Fin m, heatKernel3 ((t i.succ : ℝ) - (t i.castSucc : ℝ))
          (v i.succ - v i.castSucc)) *
        heatKernel3 (1 - (t (Fin.last m) : ℝ)) (v (Fin.last m))) *
      (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (rad v)) := fun v ↦ by
    have hmem_iff : flip.symm v ∈ flip ⁻¹' (rad ⁻¹' s) ↔ rad v ∈ s := by
      simp [Set.mem_preimage]
    by_cases hv : rad v ∈ s
    · have hv' : flip.symm v ∈ flip ⁻¹' (rad ⁻¹' s) := hmem_iff.mpr hv
      simp only [Set.indicator_of_mem hv, Set.indicator_of_mem hv', mul_one,
        Fin.prod_univ_three]
      rw [← ENNReal.ofReal_mul (bridgeDensity_nonneg t _),
        ← ENNReal.ofReal_mul (mul_nonneg (bridgeDensity_nonneg t _) (bridgeDensity_nonneg t _))]
      congr 1
      simp only [bridgeDensity_def, heatKernel3, hflip_symm_apply, Pi.sub_apply]
      set P0 := ∏ i : Fin m, heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
        (v i.succ 0 - v i.castSucc 0)
      set P1 := ∏ i : Fin m, heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
        (v i.succ 1 - v i.castSucc 1)
      set P2 := ∏ i : Fin m, heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ))
        (v i.succ 2 - v i.castSucc 2)
      have hP : P0 * P1 * P2 =
          ∏ i : Fin m,
            heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (v i.succ 0 - v i.castSucc 0) *
            heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (v i.succ 1 - v i.castSucc 1) *
            heatKernel ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (v i.succ 2 - v i.castSucc 2) := by
        simp only [P0, P1, P2, ← Finset.prod_mul_distrib]
      rw [← hP]
      ring
    · have hv' : flip.symm v ∉ flip ⁻¹' (rad ⁻¹' s) := fun h ↦ hv (hmem_iff.mp h)
      simp [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv']
  simp_rw [hprod_eq]
  rw [lintegral_bessel3_bridge_step t ht ht0 ht1 (s.indicator fun _ ↦ (1 : ℝ≥0∞))
    (measurable_const.indicator hs)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

end PaperLib.BrownianExcursion
