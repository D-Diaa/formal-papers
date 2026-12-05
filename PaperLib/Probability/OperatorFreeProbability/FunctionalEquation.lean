module

public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import PaperLib.Probability.OperatorFreeProbability.Basic

import PaperLib.Analysis.FixedPoint.EarleHamilton
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Helton–Rashidi Far–Speicher Functional Equation Uniqueness and Asymptotics

Uniqueness and large-argument asymptotic boundary behavior for operator-valued maps solving the
Helton–Rashidi Far–Speicher quadratic Cauchy functional equation
`b * G b = 1 + (D + η (G b)) * G b` on the operator upper half-space `upperHalfSpace B` of a
unital C⋆-algebra `B`, where `D : B` is self-adjoint and `η : B →CP B` is completely positive.
All declarations are proved under standard Lean axioms.

Pointwise uniqueness at any single `b ∈ upperHalfSpace B` (`eq_of_opValCauchy_eq_at`) is
established by applying the Earle–Hamilton fixed-point theorem
(`Complex.existsUnique_fixedPt_closedBall_subset_ball`) to the second iterate of the holomorphic
resolvent map `w ↦ Ring.inverse (b - D - η w)`. Global uniqueness (`eq_of_opValCauchy_eq`) and
scalar-argument uniqueness at `ξ • 1` (`eq_of_opValCauchy_eq_smul_one`) follow immediately.
Large-argument asymptotics (`tendsto_mul_opValCauchy_eq_one_of_norm_inv_tendsto_zero`) and
imaginary-ray asymptotics (`tendsto_smul_one_mul_opValCauchy_eq_one`) are proved by combining
Banach contraction on small closed balls with clopenness continuation along rays `b + i s • 1`.

## Main declarations

* `ProbabilityTheory.eq_of_opValCauchy_eq_at`, `ProbabilityTheory.eq_of_opValCauchy_eq`,
  `ProbabilityTheory.eq_of_opValCauchy_eq_smul_one`.
* `ProbabilityTheory.tendsto_mul_opValCauchy_eq_one_of_norm_inv_tendsto_zero`,
  `ProbabilityTheory.tendsto_smul_one_mul_opValCauchy_eq_one`.
-/

public section

open scoped CStarAlgebra ComplexOrder ComplexStarModule NNReal Topology
open Filter Metric Set

namespace ProbabilityTheory

/-! ### Auxiliary C⋆-algebra and half-space estimates -/

section Helpers
private lemma ringInverse_eq_of_mul_eq_one_fe {R : Type*} [Ring R] {a b : R}
    (ha : IsUnit a) (h : a * b = 1) : Ring.inverse a = b := by
  rw [← one_mul b, ← Ring.inverse_mul_cancel a ha, mul_assoc, h, mul_one]

private lemma norm_one_le_one_fe (R : Type*) [CStarAlgebra R] : ‖(1 : R)‖ ≤ 1 := by
  by_cases hN : Nontrivial R
  · exact norm_one.le
  · simp [(not_nontrivial_iff_subsingleton.mp hN).elim (1 : R) 0]

private lemma norm_mul_mul_le {B : Type*} [CStarAlgebra B] (a b c : B) :
    ‖a * b * c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ := by grw [norm_mul_le, norm_mul_le]

private lemma norm_imaginaryPart_sub_le {B : Type*} [CStarAlgebra B] (x y : B) :
    ‖(imaginaryPart x : B) - (imaginaryPart y : B)‖ ≤ ‖x - y‖ := by
  rw [← AddSubgroup.coe_sub, ← map_sub, imaginaryPart_apply_coe, norm_smul, norm_neg,
    Complex.norm_I, one_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (2 : ℝ)⁻¹ * ‖(x - y) - star (x - y)‖
      ≤ (2 : ℝ)⁻¹ * (‖x - y‖ + ‖star (x - y)‖) := by gcongr; exact norm_sub_le _ _
    _ = ‖x - y‖ := by rw [norm_star]; ring

private lemma differentiableAt_ringInverse_of_isUnit {B : Type*} [CStarAlgebra B] {x : B}
    (hx : IsUnit x) : DifferentiableAt ℂ Ring.inverse x :=
  (DifferentiableOn.inverse differentiableOn_id fun _ h ↦ h).differentiableAt
    (Units.isOpen.mem_nhds hx)

private lemma inv_imag_smul_one_norm_le {B : Type*} [CStarAlgebra B] {r : ℝ} (hr : 0 < r) :
    ‖Ring.inverse ((r : ℂ) • Complex.I • (1 : B))‖ ≤ r⁻¹ := by
  have h1 :
      ((r : ℂ) • Complex.I • (1 : B)) * ((-(r⁻¹ : ℝ) : ℂ) • Complex.I • (1 : B)) = 1 := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, Complex.I_mul_I, one_mul, neg_one_smul,
      smul_neg, ← neg_smul]; simp [hr.ne']
  have h2 :
      ((-(r⁻¹ : ℝ) : ℂ) • Complex.I • (1 : B)) * ((r : ℂ) • Complex.I • (1 : B)) = 1 := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, Complex.I_mul_I, one_mul, neg_one_smul,
      smul_neg, ← neg_smul]; simp [hr.ne']
  have hu : IsUnit ((r : ℂ) • Complex.I • (1 : B)) := ⟨⟨_, _, h1, h2⟩, rfl⟩
  rw [ringInverse_eq_of_mul_eq_one_fe hu h1, norm_smul, norm_smul, Complex.norm_I, one_mul,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) (norm_one_le_one_fe B)
end Helpers

/-! ### Helton–Rashidi Far–Speicher functional equation uniqueness and asymptotics -/

section HRSUniqueness
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma im_le_zero_of_mem_lowerHalfSpace {w : B} (hw : w ∈ lowerHalfSpace B) :
    (imaginaryPart w : B) ≤ 0 := by
  obtain ⟨ε, hε, hle⟩ := mem_lowerHalfSpace_iff.mp hw
  exact hle.trans (neg_nonpos.mpr (smul_nonneg hε.le zero_le_one))

private lemma imaginaryPart_sub_cp_lowerHalf_ge {D : B} (hD : IsSelfAdjoint D) (η : B →CP B)
    {b : B} {ε : ℝ} (hb : ε • (1 : B) ≤ (imaginaryPart b : B))
    {w : B} (hw : (imaginaryPart w : B) ≤ 0) :
    ε • (1 : B) ≤ (imaginaryPart (b - D - η w) : B) := by
  have hIm_η : (imaginaryPart (η w) : B) ≤ 0 := by
    rw [← _root_.map_imaginaryPart η w]; simpa using map_nonneg η (neg_nonneg.mpr hw)
  rw [map_sub, map_sub, AddSubgroup.coe_sub, AddSubgroup.coe_sub, hD.imaginaryPart,
    ZeroMemClass.coe_zero, sub_zero, sub_eq_add_neg]
  exact hb.trans (le_add_of_nonneg_right (neg_nonneg.mpr hIm_η))

private lemma ringInverse_sub_cp_eq_of_eq {D : B} (η : B →CP B) {x w : B} {ε : ℝ} (hε : 0 < ε)
    (hIm : ε • (1 : B) ≤ (imaginaryPart (x - D - η w) : B)) (heq : x * w = 1 + (D + η w) * w) :
    Ring.inverse (x - D - η.toContinuousLinearMap w) = w :=
  ringInverse_eq_of_mul_eq_one_fe (mem_upperHalfSpace_isUnit_and_norm_inv_le hε hIm).1 (by
    calc (x - D - η.toContinuousLinearMap w) * w
        = x * w - (D + η w) * w := by change (x - D - η w) * w = _; noncomm_ring
      _ = 1 := by rw [heq]; abel)

private lemma imaginaryPart_ringInverse_le_neg_delta {a : B} {ε M : ℝ} (hε : 0 < ε)
    (hM : 0 < M) (hIm : ε • (1 : B) ≤ (imaginaryPart a : B)) (hnorm : ‖a‖ ≤ M) :
    (imaginaryPart (Ring.inverse a) : B) ≤ -((ε / M ^ 2) • (1 : B)) := by
  have ha_unit := (mem_upperHalfSpace_isUnit_and_norm_inv_le hε hIm).1
  set u : B := Ring.inverse a
  have hua : u * a = 1 := Ring.inverse_mul_cancel a ha_unit
  have hau : a * u = 1 := Ring.mul_inverse_cancel a ha_unit
  have hstar_ua : star u * star a = 1 := by rw [← star_mul, hau, star_one]
  have hstar_au : star a * star u = 1 := by rw [← star_mul, hua, star_one]
  have hIm_neg_u : (imaginaryPart (-u) : B) = star u * (imaginaryPart a : B) * u := by
    rw [imaginaryPart_apply_coe (-u), imaginaryPart_apply_coe a, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc]; congr 2
    calc -u - star (-u) = star u * 1 - 1 * u := by rw [star_neg]; noncomm_ring
      _ = star u * (a * u) - (star u * star a) * u := by rw [hau, hstar_ua]
      _ = star u * (a - star a) * u := by noncomm_ring
  have hconj1 : ε • (star u * u) ≤ star u * (imaginaryPart a : B) * u := by
    simpa [mul_smul_comm, smul_mul_assoc, mul_one] using star_left_conjugate_le_conjugate hIm u
  have ha_star_le : a * star a ≤ (M ^ 2) • (1 : B) :=
    (by simpa [Algebra.algebraMap_eq_smul_one] using
      CStarAlgebra.mul_star_le_algebraMap_norm_sq a : a * star a ≤ (‖a‖ ^ 2) • (1 : B)).trans
      (smul_le_smul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg a]) hnorm) zero_le_one)
  have h_inv_pos : IsStrictlyPositive (a * star a) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨mul_star_self_nonneg a, ha_unit.mul ha_unit.star⟩
  have h_inv_eq : Ring.inverse (a * star a) = star u * u :=
    ringInverse_eq_of_mul_eq_one_fe (ha_unit.mul ha_unit.star) (by
      calc (a * star a) * (star u * u) = a * (star a * star u) * u := by simp only [mul_assoc]
        _ = 1 := by rw [hstar_au, mul_one, hau])
  have hM2_unit : IsUnit ((M ^ 2) • (1 : B)) := by
    have hne : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
    refine ⟨⟨(M ^ 2) • 1, (M ^ 2)⁻¹ • 1, ?_, ?_⟩, rfl⟩
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul, one_mul]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hne, one_smul, one_mul]
  have hlow : (M ^ 2)⁻¹ • (1 : B) ≤ star u * u := by
    have h := CStarAlgebra.ringInverse_le_ringInverse ha_star_le h_inv_pos
    rw [h_inv_eq, ringInverse_eq_of_mul_eq_one_fe hM2_unit (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero 2 hM.ne'), one_smul, one_mul])] at h
    exact h
  have hres : (ε / M ^ 2) • (1 : B) ≤ (imaginaryPart (-u) : B) := by
    rw [hIm_neg_u, div_eq_mul_inv, mul_smul]
    exact (smul_le_smul_of_nonneg_left hlow hε.le).trans hconj1
  rw [map_neg, AddSubgroup.coe_neg, le_neg] at hres; exact hres

private lemma mem_closedBall_neg_I_smul_of_lower {z : B} {R r δ : ℝ} (hR0 : 0 ≤ R) (hr0 : 0 ≤ r)
    (hz_im : (imaginaryPart z : B) ≤ -(δ • (1 : B)))
    (hr_sq : ‖z‖ ^ 2 - 2 * R * δ + R ^ 2 ≤ r ^ 2) :
    z ∈ closedBall ((-Complex.I) • (R : ℂ) • (1 : B)) r := by
  rw [mem_closedBall, dist_eq_norm]
  set c : B := (-Complex.I) • (R : ℂ) • (1 : B)
  have hprod : star (z - c) * (z - c) =
      star z * z + (2 * R) • (imaginaryPart z : B) + (R ^ 2) • (1 : B) := by
    have hIm2 : (2 * R) • (imaginaryPart z : B) = ((R : ℂ) * (-Complex.I)) • (z - star z) := by
      rw [imaginaryPart_apply_coe, ← Complex.coe_smul (2 * R), ← Complex.coe_smul (2 : ℝ)⁻¹,
        smul_smul, smul_smul]; congr 1; push_cast; ring
    calc star (z - c) * (z - c)
        = star z * z - star z * c - star c * z + star c * c := by rw [star_sub]; noncomm_ring
      _ = star z * z + ((R : ℂ) * (-Complex.I)) • (z - star z) + (R ^ 2) • (1 : B) := by
            have hc_eq : c = ((R : ℂ) * (-Complex.I)) • (1 : B) := by
              simp [c, smul_smul, mul_comm]
            have hc_star : star c = ((R : ℂ) * Complex.I) • (1 : B) := by
              rw [hc_eq, star_smul, star_one]; congr 1; simp
            rw [hc_star, hc_eq, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm,
              mul_one, one_mul, one_mul]
            have hsc1 :
                ((R : ℂ) * Complex.I) * ((R : ℂ) * (-Complex.I)) = ((R ^ 2 : ℝ) : ℂ) := by
              push_cast; linear_combination -(R : ℂ) ^ 2 * Complex.I_sq
            have hsc2 : (R : ℂ) * Complex.I = -((R : ℂ) * (-Complex.I)) := by ring
            rw [hsc1, Complex.coe_smul, hsc2, neg_smul, sub_neg_eq_add, smul_sub]; abel
      _ = star z * z + (2 * R) • (imaginaryPart z : B) + (R ^ 2) • (1 : B) := by rw [← hIm2]
  have hzz : star z * z ≤ (‖z‖ ^ 2) • (1 : B) := by
    simpa [Algebra.algebraMap_eq_smul_one] using CStarAlgebra.star_mul_le_algebraMap_norm_sq z
  have him_le : (2 * R) • (imaginaryPart z : B) ≤ (-(2 * R * δ)) • (1 : B) :=
    (smul_le_smul_of_nonneg_left hz_im (by positivity)).trans_eq
      (by rw [smul_neg, ← mul_smul, ← neg_smul])
  have hle : star (z - c) * (z - c) ≤ (r ^ 2) • (1 : B) := by
    rw [hprod]
    calc star z * z + (2 * R) • (imaginaryPart z : B) + (R ^ 2) • (1 : B)
        ≤ (‖z‖ ^ 2) • (1 : B) + (-(2 * R * δ)) • (1 : B) + (R ^ 2) • (1 : B) :=
            add_le_add (add_le_add hzz him_le) le_rfl
      _ = (‖z‖ ^ 2 - 2 * R * δ + R ^ 2) • (1 : B) := by
            rw [← add_smul, ← add_smul, ← sub_eq_add_neg]
      _ ≤ (r ^ 2) • (1 : B) := smul_le_smul_of_nonneg_right hr_sq zero_le_one
  have hnorm_sq : ‖z - c‖ ^ 2 ≤ r ^ 2 := by
    rw [sq, ← CStarRing.norm_star_mul_self]
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg (z - c))).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_of_le_one_right (sq_nonneg r) (norm_one_le_one_fe B)
  exact (sq_le_sq₀ (norm_nonneg _) hr0).mp hnorm_sq

/-- **Pointwise Helton–Rashidi Far–Speicher uniqueness**: on a unital C⋆-algebra `B`, for
`IsSelfAdjoint D`, `η : B →CP B`, and a single point `b ∈ upperHalfSpace B`, any two elements
`w₁, w₂ ∈ lowerHalfSpace B` solving `b * wᵢ = 1 + (D + η wᵢ) * wᵢ` coincide. -/
theorem eq_of_opValCauchy_eq_at {D : B} (hD : IsSelfAdjoint D) (η : B →CP B)
    {b : B} (hb : b ∈ upperHalfSpace B) {w₁ w₂ : B}
    (hw₁_low : w₁ ∈ lowerHalfSpace B) (hw₂_low : w₂ ∈ lowerHalfSpace B)
    (hw₁_eq : b * w₁ = 1 + (D + η w₁) * w₁) (hw₂_eq : b * w₂ = 1 + (D + η w₂) * w₂) :
    w₁ = w₂ := by
  obtain ⟨ε, hε, hbIm⟩ := mem_upperHalfSpace_iff.mp hb
  let f : B → B := fun w ↦ Ring.inverse (b - D - η.toContinuousLinearMap w)
  have h_ball_im : ∀ {R : ℝ}, ∀ w ∈ ball ((-Complex.I) • (R : ℂ) • (1 : B)) R,
      (imaginaryPart w : B) ≤ 0 := by
    intro R w hw; rw [mem_ball, dist_eq_norm] at hw
    set c : B := (-Complex.I) • (R : ℂ) • (1 : B)
    have hdiff_norm : ‖(imaginaryPart (w - c) : B)‖ ≤ R :=
      (by simpa using norm_imaginaryPart_sub_le w c :
        ‖(imaginaryPart (w - c) : B)‖ ≤ ‖w - c‖).trans hw.le
    have hle_norm : (imaginaryPart (w - c) : B) ≤ ‖(imaginaryPart (w - c) : B)‖ • (1 : B) := by
      simpa [Algebra.algebraMap_eq_smul_one] using
        (imaginaryPart (w - c)).2.le_algebraMap_norm_self
    have hup : (imaginaryPart (w - c) : B) ≤ R • (1 : B) :=
      hle_norm.trans (smul_le_smul_of_nonneg_right hdiff_norm zero_le_one)
    have hsplit :
        (imaginaryPart w : B) = (imaginaryPart c : B) + (imaginaryPart (w - c) : B) := by
      rw [← AddSubgroup.coe_add, ← map_add, add_sub_cancel]
    have hc_im : (imaginaryPart c : B) = -(R • (1 : B)) := by
      simp [c, imaginaryPart_smul, (IsSelfAdjoint.one B).imaginaryPart, neg_smul]
    rw [hsplit, hc_im]; simpa [neg_add_eq_sub, sub_nonpos] using hup
  have hf_step1 : ∀ {w : B}, (imaginaryPart w : B) ≤ 0 →
      DifferentiableAt ℂ f w ∧ ‖f w‖ ≤ ε⁻¹ ∧ (imaginaryPart (f w) : B) ≤ 0 := by
    intro w hw; have hIm_a := imaginaryPart_sub_cp_lowerHalf_ge hD η hbIm hw
    obtain ⟨hu, hnorm, _⟩ := mem_upperHalfSpace_isUnit_and_norm_inv_le hε hIm_a
    have hd_sub : DifferentiableAt ℂ (fun x ↦ b - D - η.toContinuousLinearMap x) w :=
      (differentiableAt_const (b - D)).sub η.toContinuousLinearMap.differentiableAt
    have hd_f : DifferentiableAt ℂ f w := by
      change DifferentiableAt ℂ (Ring.inverse ∘ fun x ↦ b - D - η.toContinuousLinearMap x) w
      exact (differentiableAt_ringInverse_of_isUnit hu).comp w hd_sub
    exact ⟨hd_f, hnorm, im_le_zero_of_mem_lowerHalfSpace
      (ringInverse_mem_lowerHalfSpace (mem_upperHalfSpace_iff.mpr ⟨ε, hε, hIm_a⟩))⟩
  set K : ℝ := ‖b‖ + ‖D‖ + ‖η 1‖ * ε⁻¹ + 1; have hK : 0 < K := by positivity
  set δ : ℝ := ε / K ^ 2; have hδ : 0 < δ := div_pos hε (sq_pos_of_pos hK)
  set R : ℝ := max (ε⁻¹ + 1) (ε⁻¹ ^ 2 / (2 * δ) + 1)
  have hR : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set r : ℝ := Real.sqrt (max 0 (R ^ 2 + ε⁻¹ ^ 2 - 2 * R * δ))
  have hr_lt_R : r < R := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp
      (by linarith [le_max_right (ε⁻¹ + 1) (ε⁻¹ ^ 2 / (2 * δ) + 1)] : ε⁻¹ ^ 2 / (2 * δ) < R)
    rw [← Real.sqrt_sq hR.le]
    exact Real.sqrt_lt_sqrt (le_max_left _ _) (max_lt (sq_pos_of_pos hR) (by linarith))
  have hf_step2 : ∀ {w : B}, (imaginaryPart w : B) ≤ 0 → ‖w‖ ≤ ε⁻¹ →
      f w ∈ closedBall ((-Complex.I) • (R : ℂ) • (1 : B)) r := by
    intro w hw hw_norm; obtain ⟨_, hfw_norm, _⟩ := hf_step1 hw
    have ha_norm : ‖b - D - η.toContinuousLinearMap w‖ ≤ K := by
      calc ‖b - D - η.toContinuousLinearMap w‖
          ≤ ‖b‖ + ‖D‖ + ‖η 1‖ * ‖w‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_sub_le b D) (η.norm_apply_le w))
        _ ≤ ‖b‖ + ‖D‖ + ‖η 1‖ * ε⁻¹ := by gcongr
        _ ≤ K := by dsimp only [K]; linarith
    have hfw_im := imaginaryPart_ringInverse_le_neg_delta hε hK
      (imaginaryPart_sub_cp_lowerHalf_ge hD η hbIm hw) ha_norm
    have hsq_le : ‖f w‖ ^ 2 - 2 * R * δ + R ^ 2 ≤ r ^ 2 := by
      rw [Real.sq_sqrt (le_max_left _ _)]
      have h1 : ‖f w‖ ^ 2 ≤ ε⁻¹ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (f w)]) hfw_norm
      exact (by linarith : ‖f w‖ ^ 2 - 2 * R * δ + R ^ 2 ≤ R ^ 2 + ε⁻¹ ^ 2 - 2 * R * δ).trans
        (le_max_right _ _)
    exact mem_closedBall_neg_I_smul_of_lower hR.le (Real.sqrt_nonneg _) hfw_im hsq_le
  set c : B := (-Complex.I) • (R : ℂ) • (1 : B)
  obtain ⟨_, _, hwstar_uniq⟩ :=
    Complex.existsUnique_fixedPt_closedBall_subset_ball hR hr_lt_R
      (fun w hw ↦ by
        obtain ⟨hd1, _, him1⟩ := hf_step1 (h_ball_im w hw)
        exact ((hf_step1 him1).1.comp w hd1).differentiableWithinAt)
      (fun w hw ↦ by
        obtain ⟨_, hnorm1, him1⟩ := hf_step1 (h_ball_im w hw); exact hf_step2 him1 hnorm1)
  have h_sol : ∀ {w : B}, w ∈ lowerHalfSpace B → b * w = 1 + (D + η w) * w →
      w ∈ ball c R ∧ (f ∘ f) w = w := by
    intro w hw_low hw_eq
    have him_w := im_le_zero_of_mem_lowerHalfSpace hw_low
    have hIm_a := imaginaryPart_sub_cp_lowerHalf_ge hD η hbIm him_w
    have hfix : f w = w := ringInverse_sub_cp_eq_of_eq η hε hIm_a hw_eq
    have hnorm_w : ‖w‖ ≤ ε⁻¹ := by rw [← hfix]; exact (hf_step1 him_w).2.1
    have hmem := hf_step2 him_w hnorm_w; rw [hfix] at hmem
    exact ⟨closedBall_subset_ball hr_lt_R hmem, by simp [hfix]⟩
  exact (hwstar_uniq w₁ (h_sol hw₁_low hw₁_eq)).trans
    (hwstar_uniq w₂ (h_sol hw₂_low hw₂_eq)).symm

/-- **Helton–Rashidi Far–Speicher functional equation uniqueness**: on a unital C⋆-algebra `B`,
for `IsSelfAdjoint D` and `η : B →CP B`, at most one map `G : B → B` sends `upperHalfSpace B`
into `lowerHalfSpace B` and satisfies `b * G b = 1 + (D + η (G b)) * G b` on `upperHalfSpace B`.
Proved via the Earle–Hamilton fixed-point theorem
`Complex.existsUnique_fixedPt_closedBall_subset_ball`. -/
theorem eq_of_opValCauchy_eq {D : B} (hD : IsSelfAdjoint D) (η : B →CP B) {G₁ G₂ : B → B}
    (hG₁_maps : ∀ b ∈ upperHalfSpace B, G₁ b ∈ lowerHalfSpace B)
    (hG₂_maps : ∀ b ∈ upperHalfSpace B, G₂ b ∈ lowerHalfSpace B)
    (hG₁_eq : ∀ b ∈ upperHalfSpace B, b * G₁ b = 1 + (D + η (G₁ b)) * G₁ b)
    (hG₂_eq : ∀ b ∈ upperHalfSpace B, b * G₂ b = 1 + (D + η (G₂ b)) * G₂ b) :
    ∀ b ∈ upperHalfSpace B, G₁ b = G₂ b :=
  fun b hb ↦ eq_of_opValCauchy_eq_at hD η hb (hG₁_maps b hb) (hG₂_maps b hb)
    (hG₁_eq b hb) (hG₂_eq b hb)

/-- **Scalar-argument Helton–Rashidi Far–Speicher uniqueness**: for `ξ : ℂ` with `0 < ξ.im`,
any two elements `w₁, w₂ ∈ lowerHalfSpace B` solving `(ξ • 1) * wᵢ = 1 + (D + η wᵢ) * wᵢ`
coincide. -/
theorem eq_of_opValCauchy_eq_smul_one {D : B} (hD : IsSelfAdjoint D) (η : B →CP B)
    {ξ : ℂ} (hξ : 0 < ξ.im) {w₁ w₂ : B}
    (hw₁_low : w₁ ∈ lowerHalfSpace B) (hw₂_low : w₂ ∈ lowerHalfSpace B)
    (hw₁_eq : (ξ • (1 : B)) * w₁ = 1 + (D + η w₁) * w₁)
    (hw₂_eq : (ξ • (1 : B)) * w₂ = 1 + (D + η w₂) * w₂) :
    w₁ = w₂ :=
  eq_of_opValCauchy_eq_at hD η (complex_smul_one_mem_upperHalfSpace hξ)
    hw₁_low hw₂_low hw₁_eq hw₂_eq

private lemma norm_ringInverse_add_I_smul_le {b : B} {ε t : ℝ} (hε : 0 < ε)
    (hb : ε • (1 : B) ≤ (imaginaryPart b : B)) (ht : 0 ≤ t) :
    ‖Ring.inverse (b + (t : ℂ) • Complex.I • (1 : B))‖ ≤ ‖Ring.inverse b‖ := by
  have hb_unit := (mem_upperHalfSpace_isUnit_and_norm_inv_le hε hb).1
  set bt : B := b + (t : ℂ) • Complex.I • (1 : B)
  have hbt_im : ε • (1 : B) ≤ (imaginaryPart bt : B) := by
    have h1 : (imaginaryPart bt : B) = (imaginaryPart b : B) + t • (1 : B) := by
      simp [bt, imaginaryPart_smul, (IsSelfAdjoint.one B).imaginaryPart]
    rw [h1]; exact hb.trans (le_add_of_nonneg_right (smul_nonneg ht zero_le_one))
  have hbt_unit := (mem_upperHalfSpace_isUnit_and_norm_inv_le hε hbt_im).1
  have h_star_le : star b * b ≤ star bt * bt := by
    have hIm2 : (2 * t) • (imaginaryPart b : B) = ((t : ℂ) * (-Complex.I)) • (b - star b) := by
      rw [imaginaryPart_apply_coe, ← Complex.coe_smul (2 * t), ← Complex.coe_smul (2 : ℝ)⁻¹,
        smul_smul, smul_smul]; congr 1; push_cast; ring
    have hprod : star bt * bt =
        star b * b + (2 * t) • (imaginaryPart b : B) + (t ^ 2) • (1 : B) := by
      calc star bt * bt
          = star b * b + ((t : ℂ) * (-Complex.I)) • (b - star b) + (t ^ 2) • (1 : B) := by
              have hbt_eq : bt = b + ((t : ℂ) * Complex.I) • (1 : B) := by simp [bt, smul_smul]
              have hbt_star : star bt = star b + ((t : ℂ) * (-Complex.I)) • (1 : B) := by
                rw [hbt_eq, star_add, star_smul, star_one]; congr 2; simp
              rw [hbt_star, hbt_eq, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc,
                smul_mul_smul_comm, mul_one, one_mul, one_mul]
              have hsc1 :
                  ((t : ℂ) * (-Complex.I)) * ((t : ℂ) * Complex.I) = ((t ^ 2 : ℝ) : ℂ) := by
                push_cast; linear_combination -(t : ℂ) ^ 2 * Complex.I_sq
              have hsc2 : (t : ℂ) * Complex.I = -((t : ℂ) * (-Complex.I)) := by ring
              rw [hsc1, Complex.coe_smul, hsc2, neg_smul, smul_sub]; abel
        _ = star b * b + (2 * t) • (imaginaryPart b : B) + (t ^ 2) • (1 : B) := by rw [← hIm2]
    rw [hprod, add_assoc]
    exact le_add_of_nonneg_right
      (add_nonneg (smul_nonneg (by positivity) ((smul_nonneg hε.le zero_le_one).trans hb))
        (smul_nonneg (sq_nonneg t) zero_le_one))
  have hb_sp : IsStrictlyPositive (star b * b) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨star_mul_self_nonneg b, hb_unit.star.mul hb_unit⟩
  have h_inv_eq : ∀ {x : B}, IsUnit x →
      Ring.inverse (star x * x) = Ring.inverse x * star (Ring.inverse x) := fun {x} hx ↦
    ringInverse_eq_of_mul_eq_one_fe (hx.star.mul hx) (by
      calc (star x * x) * (Ring.inverse x * star (Ring.inverse x))
          = star x * (x * Ring.inverse x) * star (Ring.inverse x) := by simp only [mul_assoc]
        _ = 1 := by
            rw [Ring.mul_inverse_cancel x hx, mul_one, ← star_mul,
              Ring.inverse_mul_cancel x hx, star_one])
  have h_inv_le : Ring.inverse bt * star (Ring.inverse bt) ≤
      Ring.inverse b * star (Ring.inverse b) := by
    have h := CStarAlgebra.ringInverse_le_ringInverse h_star_le hb_sp
    rwa [h_inv_eq hb_unit, h_inv_eq hbt_unit] at h
  have hsq : ‖Ring.inverse bt‖ ^ 2 ≤ ‖Ring.inverse b‖ ^ 2 := by
    rw [sq, sq, ← norm_star (Ring.inverse bt), ← CStarRing.norm_star_mul_self, star_star,
      ← norm_star (Ring.inverse b), ← CStarRing.norm_star_mul_self, star_star]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg h_inv_le (mul_star_self_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma existsUnique_fixedPt_quad_contraction {c D : B} (η : B →CP B) {β : ℝ} (hβ0 : 0 ≤ β)
    (hc_norm : ‖c‖ ≤ β) (hK : ‖c‖ * (‖D‖ + ‖η 1‖ * (4 * β)) ≤ (1 / 2 : ℝ)) :
    ∃! u : B, u ∈ closedBall (0 : B) (2 * β) ∧ u = c + c * (D + η u) * u := by
  let Φ : B → B := fun u ↦ c + c * (D + η u) * u
  have hΦ_maps : MapsTo Φ (closedBall (0 : B) (2 * β)) (closedBall (0 : B) (2 * β)) := by
    intro u hu; rw [mem_closedBall_zero_iff] at hu ⊢
    have hDu : ‖D + η u‖ ≤ ‖D‖ + ‖η 1‖ * (4 * β) :=
      (norm_add_le _ _).trans
        (add_le_add le_rfl ((η.norm_apply_le u).trans (by gcongr; linarith)))
    calc ‖Φ u‖ ≤ ‖c‖ + ‖c * (D + η u) * u‖ := norm_add_le _ _
      _ ≤ β + (‖c‖ * (‖D‖ + ‖η 1‖ * (4 * β))) * (2 * β) :=
          add_le_add hc_norm ((norm_mul_mul_le _ _ _).trans (by gcongr))
      _ ≤ β + (1 / 2 : ℝ) * (2 * β) := by gcongr
      _ = 2 * β := by ring
  have hΦ_lip : LipschitzOnWith (1 / 2 : ℝ≥0) Φ (closedBall (0 : B) (2 * β)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [mem_closedBall_zero_iff] at hx hy
    have hdiff_eq : Φ x - Φ y = c * (D + η x) * (x - y) + c * (η (x - y)) * y := by
      dsimp only [Φ]; rw [map_sub]; noncomm_ring
    have hDx : ‖D + η x‖ ≤ ‖D‖ + ‖η 1‖ * (2 * β) :=
      (norm_add_le _ _).trans (add_le_add le_rfl ((η.norm_apply_le x).trans (by gcongr)))
    have hηxy : ‖η (x - y)‖ ≤ ‖η 1‖ * ‖x - y‖ := η.norm_apply_le (x - y)
    rw [hdiff_eq]
    calc ‖c * (D + η x) * (x - y) + c * (η (x - y)) * y‖
        ≤ ‖c * (D + η x) * (x - y)‖ + ‖c * (η (x - y)) * y‖ := norm_add_le _ _
      _ ≤ ‖c‖ * (‖D‖ + ‖η 1‖ * (2 * β)) * ‖x - y‖ +
            ‖c‖ * (‖η 1‖ * ‖x - y‖) * (2 * β) :=
          add_le_add ((norm_mul_mul_le _ _ _).trans (by gcongr))
            ((norm_mul_mul_le _ _ _).trans (by gcongr))
      _ = (‖c‖ * (‖D‖ + ‖η 1‖ * (4 * β))) * ‖x - y‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by gcongr
  let s : Set B := closedBall (0 : B) (2 * β)
  have : CompleteSpace s := isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty s := ⟨⟨0, by simp [s, hβ0]⟩⟩
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) (hΦ_maps.restrict Φ s s) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ hΦ_lip.dist_le_mul x.1 x.2 y.1 y.2⟩
  let u₀ : s := ContractingWith.fixedPoint _ hΦ_contr
  refine ⟨u₀.1, ⟨u₀.2, (congrArg Subtype.val hΦ_contr.fixedPoint_isFixedPt).symm⟩, ?_⟩
  rintro v ⟨hv_mem, hv_eq⟩
  exact congrArg Subtype.val (hΦ_contr.fixedPoint_unique (x := ⟨v, hv_mem⟩)
    (Subtype.ext hv_eq.symm))

/-- **Large-argument asymptotic for solutions of the Helton–Rashidi Far–Speicher equation**:
for `IsSelfAdjoint D`, `η : B →CP B`, and any solution `G : B → B` mapping `upperHalfSpace B`
into `lowerHalfSpace B` and satisfying `b * G b = 1 + (D + η (G b)) * G b`, we have
`‖b * G b - 1‖ → 0` as `‖Ring.inverse b‖ → 0` (`b ∈ upperHalfSpace B`). -/
theorem tendsto_mul_opValCauchy_eq_one_of_norm_inv_tendsto_zero
    {D : B} (hD : IsSelfAdjoint D) (η : B →CP B) {G : B → B}
    (hG_maps : ∀ b ∈ upperHalfSpace B, G b ∈ lowerHalfSpace B)
    (hG_eq : ∀ b ∈ upperHalfSpace B, b * G b = 1 + (D + η (G b)) * G b) :
    Tendsto (fun b : upperHalfSpace B ↦ ‖(b : B) * G b - 1‖)
      (comap (fun b : upperHalfSpace B ↦ ‖Ring.inverse (b : B)‖) (𝓝 0)) (𝓝 0) := by
  set M₀ : ℝ := ‖D‖ + 1; set M₁ : ℝ := ‖η 1‖ + 1
  set δ₀ : ℝ := min (1 / (4 * M₀)) (1 / (4 * M₁))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hG_bound : ∀ b ∈ upperHalfSpace B,
      ‖Ring.inverse b‖ ≤ δ₀ → ‖G b‖ ≤ 2 * ‖Ring.inverse b‖ := by
    intro b hb hβ; obtain ⟨ε, hε, hbIm⟩ := mem_upperHalfSpace_iff.mp hb
    set β : ℝ := ‖Ring.inverse b‖; have hβ0 : 0 ≤ β := norm_nonneg _
    by_cases hβ_pos : 0 < β
    · have hK_bound : ∀ {c : B}, ‖c‖ ≤ β → ‖c‖ * (‖D‖ + ‖η 1‖ * (4 * β)) ≤ (1 / 2 : ℝ) := by
        intro c hc
        have h1 : ‖c‖ * ‖D‖ ≤ 1 / 4 := by
          calc ‖c‖ * ‖D‖ ≤ (1 / (4 * M₀)) * M₀ :=
                mul_le_mul (hc.trans (hβ.trans (min_le_left _ _)))
                  (by linarith : ‖D‖ ≤ M₀) (norm_nonneg D) (by positivity)
            _ = 1 / 4 := by field_simp [show M₀ ≠ 0 by positivity]
        have h2 : ‖c‖ * (‖η 1‖ * (4 * β)) ≤ 1 / 4 := by
          have hβ_sq : β ^ 2 ≤ (1 / (4 * M₁)) ^ 2 :=
            sq_le_sq' (by linarith [show (0 : ℝ) ≤ 1 / (4 * M₁) by positivity])
              (hβ.trans (min_le_right _ _))
          calc ‖c‖ * (‖η 1‖ * (4 * β)) ≤ 4 * M₁ * β ^ 2 := by
                have h3 : ‖c‖ * (‖η 1‖ * (4 * β)) ≤ β * (M₁ * (4 * β)) :=
                  mul_le_mul hc
                    (mul_le_mul_of_nonneg_right (by linarith : ‖η 1‖ ≤ M₁) (by positivity))
                    (by positivity) hβ0
                linarith [show β * (M₁ * (4 * β)) = 4 * M₁ * β ^ 2 by ring]
            _ ≤ 4 * M₁ * (1 / (4 * M₁)) ^ 2 := mul_le_mul_of_nonneg_left hβ_sq (by positivity)
            _ = 1 / (4 * M₁) := by field_simp [show M₁ ≠ 0 by positivity]
            _ ≤ 1 / 4 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [norm_nonneg (η 1)]
        linarith
      let bt : ℝ → B := fun t ↦ b + (t : ℂ) • Complex.I • (1 : B)
      have hbt_uhp : ∀ {t : ℝ}, 0 ≤ t → bt t ∈ upperHalfSpace B := fun {t} ht ↦ by
        refine mem_upperHalfSpace_iff.mpr ⟨ε + t, by linarith, ?_⟩
        have h1 : (imaginaryPart (bt t) : B) = (imaginaryPart b : B) + t • (1 : B) := by
          simp [bt, imaginaryPart_smul, (IsSelfAdjoint.one B).imaginaryPart]
        rw [h1, add_smul]
        exact add_le_add hbIm (smul_le_smul_of_nonneg_right le_rfl zero_le_one)
      have hex_uniq : ∀ s : ℝ, 0 ≤ s →
          ∃! u : B, u ∈ closedBall (0 : B) (2 * β) ∧ bt s * u = 1 + (D + η u) * u := by
        intro s hs; have hbt_unit := mem_upperHalfSpace_isUnit (hbt_uhp hs)
        have hcs_norm : ‖Ring.inverse (bt s)‖ ≤ β := norm_ringInverse_add_I_smul_le hε hbIm hs
        obtain ⟨u, ⟨hu_mem, hu_fix⟩, hu_uniq⟩ :=
          existsUnique_fixedPt_quad_contraction η hβ0 hcs_norm (hK_bound hcs_norm)
        refine ⟨u, ⟨hu_mem, ?_⟩, fun v ⟨hv_mem, hv_eq⟩ ↦ hu_uniq v ⟨hv_mem, ?_⟩⟩
        · calc bt s * u = (bt s * Ring.inverse (bt s)) +
                  ((bt s * Ring.inverse (bt s)) * (D + η u)) * u := by
                conv_lhs => rw [hu_fix]
                rw [mul_add]; simp only [mul_assoc]
            _ = 1 + (D + η u) * u := by rw [Ring.mul_inverse_cancel (bt s) hbt_unit, one_mul]
        · calc v = Ring.inverse (bt s) * (1 + (D + η v) * v) := by
                rw [← hv_eq, ← mul_assoc, Ring.inverse_mul_cancel (bt s) hbt_unit, one_mul]
            _ = Ring.inverse (bt s) + Ring.inverse (bt s) * (D + η v) * v := by noncomm_ring
      let w_ray : ℝ → B := fun s ↦
        if hs : 0 ≤ s then Classical.choose (hex_uniq s hs).exists else 0
      have hw_ray_spec : ∀ {s : ℝ} (hs : 0 ≤ s), w_ray s ∈ closedBall (0 : B) (2 * β) ∧
          bt s * w_ray s = 1 + (D + η (w_ray s)) * w_ray s := fun {s} hs ↦ by
        dsimp only [w_ray]; split_ifs; exact Classical.choose_spec (hex_uniq s hs).exists
      set K_ray : ℝ := ‖b‖ + ‖D‖ + ‖η 1‖ * (2 * β) + 1
      have hK_ray : 0 < K_ray := by positivity
      have hw_ray_lip : ∀ {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s),
          ‖w_ray r - w_ray s‖ ≤ 2 * (1 + (‖D‖ + ‖η 1‖ * (2 * β)) * (2 * β)) *
            ‖Ring.inverse (bt r) - Ring.inverse (bt s)‖ := by
        intro r s hr hs; set ur := w_ray r; set us := w_ray s
        set cr := Ring.inverse (bt r); set cs := Ring.inverse (bt s)
        have hur_norm : ‖ur‖ ≤ 2 * β := mem_closedBall_zero_iff.mp (hw_ray_spec hr).1
        have hus_norm : ‖us‖ ≤ 2 * β := mem_closedBall_zero_iff.mp (hw_ray_spec hs).1
        have hcs_norm : ‖cs‖ ≤ β := norm_ringInverse_add_I_smul_le hε hbIm hs
        have hfix_r : ∀ {t : ℝ} (ht : 0 ≤ t),
            w_ray t = Ring.inverse (bt t) + Ring.inverse (bt t) * (D + η (w_ray t)) * w_ray t :=
          fun {t} ht ↦ by
            calc w_ray t = Ring.inverse (bt t) * (bt t * w_ray t) := by
                  rw [← mul_assoc,
                    Ring.inverse_mul_cancel (bt t) (mem_upperHalfSpace_isUnit (hbt_uhp ht)),
                    one_mul]
              _ = Ring.inverse (bt t) + Ring.inverse (bt t) * (D + η (w_ray t)) * w_ray t := by
                  rw [(hw_ray_spec ht).2]; noncomm_ring
        have hsplit : ur - us = ((cr - cs) + (cr - cs) * (D + η ur) * ur) +
            (cs * (D + η ur) * (ur - us) + cs * (η (ur - us)) * us) := by
          have hur_eq : ur = cr + cr * (D + η ur) * ur := hfix_r hr
          have hus_eq : us = cs + cs * (D + η us) * us := hfix_r hs
          conv_lhs => rw [hur_eq, hus_eq]
          rw [map_sub]; noncomm_ring
        have hDur : ‖D + η ur‖ ≤ ‖D‖ + ‖η 1‖ * (2 * β) :=
          (norm_add_le _ _).trans (add_le_add le_rfl ((η.norm_apply_le ur).trans (by gcongr)))
        have h1 : ‖(cr - cs) + (cr - cs) * (D + η ur) * ur‖ ≤
            (1 + (‖D‖ + ‖η 1‖ * (2 * β)) * (2 * β)) * ‖cr - cs‖ := by
          calc ‖(cr - cs) + (cr - cs) * (D + η ur) * ur‖
              ≤ ‖cr - cs‖ + ‖(cr - cs) * (D + η ur) * ur‖ := norm_add_le _ _
            _ ≤ ‖cr - cs‖ + ‖cr - cs‖ * (‖D‖ + ‖η 1‖ * (2 * β)) * (2 * β) :=
                add_le_add le_rfl ((norm_mul_mul_le _ _ _).trans (by gcongr))
            _ = (1 + (‖D‖ + ‖η 1‖ * (2 * β)) * (2 * β)) * ‖cr - cs‖ := by ring
        have h2 : ‖cs * (D + η ur) * (ur - us) + cs * (η (ur - us)) * us‖ ≤
            (1 / 2 : ℝ) * ‖ur - us‖ := by
          have hη_sub := η.norm_apply_le (ur - us)
          calc ‖cs * (D + η ur) * (ur - us) + cs * (η (ur - us)) * us‖
              ≤ ‖cs * (D + η ur) * (ur - us)‖ + ‖cs * (η (ur - us)) * us‖ := norm_add_le _ _
            _ ≤ ‖cs‖ * (‖D‖ + ‖η 1‖ * (2 * β)) * ‖ur - us‖ +
                  ‖cs‖ * (‖η 1‖ * ‖ur - us‖) * (2 * β) :=
                add_le_add ((norm_mul_mul_le _ _ _).trans (by gcongr))
                  ((norm_mul_mul_le _ _ _).trans (by gcongr))
            _ = (‖cs‖ * (‖D‖ + ‖η 1‖ * (4 * β))) * ‖ur - us‖ := by ring
            _ ≤ (1 / 2 : ℝ) * ‖ur - us‖ := by gcongr; exact hK_bound hcs_norm
        linarith [(hsplit ▸ norm_add_le _ _).trans (add_le_add h1 h2)]
      have hw_ray_cont : ContinuousOn w_ray (Ici 0) := by
        rw [Metric.continuousOn_iff]; intro s hs δ_err hδ_err
        set L_lip : ℝ := 2 * (1 + (‖D‖ + ‖η 1‖ * (2 * β)) * (2 * β))
        have hL_pos : 0 < L_lip := by dsimp only [L_lip]; positivity
        have hinv_cont : ContinuousAt (fun r : ℝ ↦ Ring.inverse (bt r)) s :=
          ContinuousAt.comp (g := Ring.inverse) (f := bt)
            (differentiableAt_ringInverse_of_isUnit
              (mem_upperHalfSpace_isUnit (hbt_uhp hs))).continuousAt
            (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).continuousAt
        obtain ⟨δ₁, hδ₁, hinv_ball⟩ := Metric.continuousAt_iff.mp hinv_cont (δ_err / L_lip)
          (div_pos hδ_err hL_pos)
        refine ⟨δ₁, hδ₁, fun r hr hdist ↦ ?_⟩; rw [dist_eq_norm] at hdist ⊢
        calc ‖w_ray r - w_ray s‖
            ≤ L_lip * ‖Ring.inverse (bt r) - Ring.inverse (bt s)‖ := hw_ray_lip hr hs
          _ < L_lip * (δ_err / L_lip) :=
              mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hinv_ball hdist) hL_pos
          _ = δ_err := mul_div_cancel₀ _ hL_pos.ne'
      let S_neg : Set ℝ := {s ∈ Ici (0 : ℝ) | (imaginaryPart (w_ray s) : B) ≤ 0}
      have h_step_down : ∀ {s : ℝ}, s ∈ S_neg →
          (imaginaryPart (w_ray s) : B) ≤ -((ε / (K_ray + s) ^ 2) • (1 : B)) := by
        rintro s ⟨hs, hu_im⟩
        have hbt_im : ε • (1 : B) ≤ (imaginaryPart (bt s) : B) := by
          have h1 : (imaginaryPart (bt s) : B) = (imaginaryPart b : B) + s • (1 : B) := by
            simp [bt, imaginaryPart_smul, (IsSelfAdjoint.one B).imaginaryPart]
          rw [h1]; exact hbIm.trans (le_add_of_nonneg_right (smul_nonneg hs zero_le_one))
        have hIm_a := imaginaryPart_sub_cp_lowerHalf_ge hD η hbt_im hu_im
        have hu_inv := ringInverse_sub_cp_eq_of_eq η hε hIm_a (hw_ray_spec hs).2
        have ha_norm : ‖bt s - D - η.toContinuousLinearMap (w_ray s)‖ ≤ K_ray + s := by
          have hu_norm : ‖w_ray s‖ ≤ 2 * β := mem_closedBall_zero_iff.mp (hw_ray_spec hs).1
          have hbt_norm : ‖bt s‖ ≤ ‖b‖ + s := by
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hs]
            exact mul_le_of_le_one_right (by linarith [show 0 ≤ s from hs]) (norm_one_le_one_fe B)
          calc ‖bt s - D - η.toContinuousLinearMap (w_ray s)‖
              ≤ ‖bt s‖ + ‖D‖ + ‖η 1‖ * ‖w_ray s‖ :=
                  (norm_sub_le _ _).trans
                    (add_le_add (norm_sub_le _ _) (η.norm_apply_le (w_ray s)))
            _ ≤ (‖b‖ + s) + ‖D‖ + ‖η 1‖ * (2 * β) := by gcongr
            _ ≤ K_ray + s := by dsimp only [K_ray]; linarith
        rw [← hu_inv]
        exact imaginaryPart_ringInverse_le_neg_delta hε
          (by linarith [show 0 ≤ s from hs]) hIm_a ha_norm
      have hS_nonempty : S_neg.Nonempty := by
        set s_big : ℝ := (2 * β)⁻¹ + 1; have hs_big : 0 ≤ s_big := by positivity
        have hbt_im : (ε + s_big) • (1 : B) ≤ (imaginaryPart (bt s_big) : B) := by
          have h1 :
              (imaginaryPart (bt s_big) : B) = (imaginaryPart b : B) + s_big • (1 : B) := by
            simp [bt, imaginaryPart_smul, (IsSelfAdjoint.one B).imaginaryPart]
          rw [h1, add_smul]
          exact add_le_add hbIm (smul_le_smul_of_nonneg_right le_rfl zero_le_one)
        have hG_big_norm : ‖G (bt s_big)‖ ≤ 2 * β := by
          have h2 : (ε + s_big)⁻¹ ≤ 2 * β := by
            rw [inv_le_comm₀ (by linarith) (by positivity)]; dsimp only [s_big]; linarith
          have hIm_a := imaginaryPart_sub_cp_lowerHalf_ge hD η hbt_im
            (im_le_zero_of_mem_lowerHalfSpace (hG_maps _ (hbt_uhp hs_big)))
          have hnorm_a :=
            (mem_upperHalfSpace_isUnit_and_norm_inv_le (by linarith : 0 < ε + s_big) hIm_a).2.1
          have hG_inv := ringInverse_sub_cp_eq_of_eq η (by linarith : 0 < ε + s_big) hIm_a
            (hG_eq _ (hbt_uhp hs_big))
          rw [← hG_inv]; exact hnorm_a.trans h2
        have hw_eq_G : w_ray s_big = G (bt s_big) :=
          (hex_uniq s_big hs_big).unique ⟨(hw_ray_spec hs_big).1, (hw_ray_spec hs_big).2⟩
            ⟨mem_closedBall_zero_iff.mpr hG_big_norm, hG_eq _ (hbt_uhp hs_big)⟩
        refine ⟨s_big, hs_big, ?_⟩; rw [hw_eq_G]
        exact im_le_zero_of_mem_lowerHalfSpace (hG_maps _ (hbt_uhp hs_big))
      have hIm_cont : ContinuousOn (fun s : ℝ ↦ (imaginaryPart (w_ray s) : B)) (Ici 0) := by
        rw [Metric.continuousOn_iff] at hw_ray_cont ⊢
        intro s hs δ_err hδ_err; obtain ⟨δ₁, hδ₁, hball⟩ := hw_ray_cont s hs δ_err hδ_err
        exact ⟨δ₁, hδ₁, fun r hr hdist ↦ by
          rw [dist_eq_norm]; exact (norm_imaginaryPart_sub_le _ _).trans_lt
            (by simpa [dist_eq_norm] using hball r hr hdist)⟩
      have hS_open_in : IsOpen {s : Ici (0 : ℝ) | (s : ℝ) ∈ S_neg} := by
        rw [Metric.isOpen_iff]; rintro ⟨s, hs⟩ hs_mem
        set δ_s : ℝ := ε / (K_ray + s) ^ 2
        have hδ_s : 0 < δ_s := div_pos hε (sq_pos_of_pos (by linarith [show 0 ≤ s from hs]))
        obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousOn_iff.mp hIm_cont s hs δ_s hδ_s
        refine ⟨δ₁, hδ₁, fun ⟨r, hr⟩ hdist ↦ ⟨hr, ?_⟩⟩
        set d : B := (imaginaryPart (w_ray r) : B) - (imaginaryPart (w_ray s) : B)
        have hnorm_lt : ‖d‖ < δ_s := by simpa [d, dist_eq_norm] using hball r hr hdist
        have hle_norm : d ≤ ‖d‖ • (1 : B) := by
          simpa [d, Algebra.algebraMap_eq_smul_one] using
            ((imaginaryPart (w_ray r)).2.sub (imaginaryPart (w_ray s)).2).le_algebraMap_norm_self
        simpa [d, δ_s, sub_add_cancel] using add_le_add
          (hle_norm.trans (smul_le_smul_of_nonneg_right hnorm_lt.le zero_le_one))
          (h_step_down hs_mem)
      have h0_mem : (0 : ℝ) ∈ S_neg := by
        have : PreconnectedSpace (Ici (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ici
        have hclopen : IsClopen {s : Ici (0 : ℝ) | (s : ℝ) ∈ S_neg} :=
          ⟨isClosed_induced_iff.mpr
            ⟨S_neg, hIm_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic, rfl⟩,
           hS_open_in⟩
        obtain ⟨s, hs, hle⟩ := hS_nonempty
        have h0_sub : (⟨0, le_rfl⟩ : Ici (0 : ℝ)) ∈ {s : Ici (0 : ℝ) | (s : ℝ) ∈ S_neg} := by
          rw [hclopen.eq_univ ⟨⟨s, hs⟩, hs, hle⟩]; trivial
        exact h0_sub
      have hIm_a0 := imaginaryPart_sub_cp_lowerHalf_ge hD η hbIm h0_mem.2
      have hw0_eq : b * w_ray 0 = 1 + (D + η (w_ray 0)) * w_ray 0 := by
        simpa [bt] using (hw_ray_spec le_rfl).2
      have hw0_lower : w_ray 0 ∈ lowerHalfSpace B := by
        rw [← ringInverse_sub_cp_eq_of_eq η hε hIm_a0 hw0_eq]
        exact ringInverse_mem_lowerHalfSpace (mem_upperHalfSpace_iff.mpr ⟨ε, hε, hIm_a0⟩)
      rw [eq_of_opValCauchy_eq_at hD η hb (hG_maps b hb) hw0_lower (hG_eq b hb) hw0_eq]
      exact mem_closedBall_zero_iff.mp (hw_ray_spec le_rfl).1
    · have h0' : Ring.inverse b = 0 := norm_le_zero_iff.mp (le_of_not_gt hβ_pos)
      have h1 := Ring.mul_inverse_cancel b (mem_upperHalfSpace_isUnit hb)
      rw [h0', mul_zero] at h1
      have : Subsingleton B := subsingleton_of_zero_eq_one h1
      rw [Subsingleton.elim (G b) 0, norm_zero, le_antisymm (le_of_not_gt hβ_pos) hβ0, mul_zero]
  have hcomap : Tendsto (fun b : upperHalfSpace B ↦ ‖Ring.inverse (b : B)‖)
      (comap (fun b : upperHalfSpace B ↦ ‖Ring.inverse (b : B)‖) (𝓝 0)) (𝓝 0) := tendsto_comap
  have hupper : Tendsto
      (fun b : upperHalfSpace B ↦ (2 * (‖D‖ + ‖η 1‖ * (2 * δ₀))) * ‖Ring.inverse (b : B)‖)
      (comap (fun b : upperHalfSpace B ↦ ‖Ring.inverse (b : B)‖) (𝓝 0)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * (‖D‖ + ‖η 1‖ * (2 * δ₀)))).mul hcomap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [preimage_mem_comap (Metric.ball_mem_nhds (0 : ℝ) hδ₀)] with b hb_ball
  have hβ : ‖Ring.inverse (b : B)‖ ≤ δ₀ := by
    have h := Metric.mem_ball.mp hb_ball
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h; exact h.le
  have hGb := hG_bound b.1 b.2 hβ
  rw [hG_eq b.1 b.2, add_sub_cancel_left]
  calc ‖(D + η (G b.1)) * G b.1‖
      ≤ (‖D‖ + ‖η 1‖ * ‖G b.1‖) * ‖G b.1‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_add_le _ _).trans (add_le_add le_rfl (η.norm_apply_le (G b.1))))
            (norm_nonneg _))
    _ ≤ (‖D‖ + ‖η 1‖ * (2 * δ₀)) * (2 * ‖Ring.inverse (b : B)‖) := by gcongr; linarith
    _ = (2 * (‖D‖ + ‖η 1‖ * (2 * δ₀))) * ‖Ring.inverse (b : B)‖ := by ring

/-- **Imaginary-axis asymptotic for solutions of the Helton–Rashidi Far–Speicher equation**:
for `IsSelfAdjoint D`, `η : B →CP B`, and any solution `G : B → B` mapping `upperHalfSpace B`
into `lowerHalfSpace B` and satisfying `b * G b = 1 + (D + η (G b)) * G b`, we have
`((y : ℂ) • Complex.I • 1) * G ((y : ℂ) • Complex.I • 1) → 1` as `y → atTop`. -/
theorem tendsto_smul_one_mul_opValCauchy_eq_one
    {D : B} (hD : IsSelfAdjoint D) (η : B →CP B) {G : B → B}
    (hG_maps : ∀ b ∈ upperHalfSpace B, G b ∈ lowerHalfSpace B)
    (hG_eq : ∀ b ∈ upperHalfSpace B, b * G b = 1 + (D + η (G b)) * G b) :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) • Complex.I • (1 : B)) * G ((y : ℂ) • Complex.I • (1 : B)))
      atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hy_uhp {y : ℝ} (hy : 0 < y) : (y : ℂ) • Complex.I • (1 : B) ∈ upperHalfSpace B := by
    rw [← mul_smul]; exact complex_smul_one_mem_upperHalfSpace (by simpa using hy)
  let γ : ℝ → upperHalfSpace B := fun y ↦
    if hy : 0 < y then ⟨(y : ℂ) • Complex.I • (1 : B), hy_uhp hy⟩
    else ⟨Complex.I • (1 : B), I_smul_one_mem_upperHalfSpace⟩
  have hγ_val {y : ℝ} (hy : 0 < y) : (γ y : B) = (y : ℂ) • Complex.I • (1 : B) := by
    dsimp only [γ]; split_ifs; rfl
  have hγ_inv : Tendsto (fun y : ℝ ↦ ‖Ring.inverse (γ y : B)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [hγ_val hy]; exact inv_imag_smul_one_norm_le hy
  refine ((tendsto_mul_opValCauchy_eq_one_of_norm_inv_tendsto_zero
    hD η hG_maps hG_eq).comp (tendsto_comap_iff.mpr hγ_inv)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp only [Function.comp_apply, hγ_val hy]

end HRSUniqueness
end ProbabilityTheory
end
