module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Reflection

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Orientation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

/-!
# Hyperbolic Geodesic Orthogonality, Common Perpendiculars, and Inward Triples

1. **Orthogonality (`AreOrthogonal`, `orthoInter`)**: normal form
   (`areOrthogonal_iff_exists_range_eq`), reflection invariance
   (`areOrthogonal_iff_reflection_image_eq`), commuting reflections
   (`areOrthogonal_iff_reflection_comm`), and right interior angles.
2. **Ultraparallel geodesics, common perpendiculars, and reflection factorization**:
   disjoint-closure characterization (`areUltraparallel_iff_disjoint`), unique common perpendicular
   (`commonPerpendicular`), reflection-pair translations (`geodesicReflectionComp_of_areOrthogonal`,
   `areOrthogonal_of_geodesicReflectionComp_eq_conj_dilation`), reflection factorization
   (`reflection_factorization_of_mul_eq_one`), and half-translation cuff-length formula
   (`dist_orthoInter_eq_half_abs_of_geodesicReflectionComp`).
3. **Inward and counterclockwise triples (`AreInwardTriple`, `AreNonSeparatingTriple`,
   `IsCCWInwardTriple`)**: orientation dichotomy and cyclic invariance (`IsCCWInwardTriple.rotate`).
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Set UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation dilation_add dilation_inv dilation_zero
  pslMk_rotation_pi_div_two rotation rotation_add rotation_inv rotation_zero)

/-! ### 1. Orthogonality of Geodesics in `ℍ` -/

section Orthogonality

private theorem range_geodesicLine_mul (a b : PSL(2, ℝ)) :
    Set.range (geodesicLine (a * b)) = a • Set.range (geodesicLine b) := by
  ext z; simp only [Set.mem_range, Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [← ht, ← smul_geodesicLine, inv_smul_smul]⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, by rw [← smul_geodesicLine, ht, smul_inv_smul]⟩⟩

private theorem range_geodesicLine_mul_left_inj (a g₁ g₂ : PSL(2, ℝ)) :
    Set.range (geodesicLine (a * g₁)) = Set.range (geodesicLine (a * g₂)) ↔
      Set.range (geodesicLine g₁) = Set.range (geodesicLine g₂) := by
  rw [range_geodesicLine_mul, range_geodesicLine_mul]
  exact ⟨fun h ↦ by simpa [smul_smul] using congrArg (a⁻¹ • ·) h, fun h ↦ by rw [h]⟩

private theorem pslMk_mul (A B : SL(2, ℝ)) :
    (↑(A * B) : PSL(2, ℝ)) = (↑A : PSL(2, ℝ)) * (↑B : PSL(2, ℝ)) := rfl

private theorem pslMk_inv (A : SL(2, ℝ)) : (↑A⁻¹ : PSL(2, ℝ)) = (↑A : PSL(2, ℝ))⁻¹ := rfl

private theorem pslS_mul_dilation (s : ℝ) : pslS * ↑(dilation s) = ↑(dilation (-s)) * pslS := by
  rw [← pslS_mul_dilation_mul_pslS, mul_assoc, mul_assoc, pslS_mul_self, mul_one]

private theorem reflection_smul_onePoint (m g : PSL(2, ℝ)) (ξ : OnePoint ℝ) :
    (m * pslConjJ (m⁻¹ * g)) • (UpperHalfPlane.J • ξ) =
      m • (UpperHalfPlane.J • (m⁻¹ • (g • ξ))) := by
  rw [mul_smul, ← J_smul_smul_onePoint, mul_smul]

/-- `rotation (π / 4)` sends `0 : OnePoint ℝ` to `1`. -/
theorem rotation_pi_div_four_smul_zero :
    (↑(rotation (π / 4)) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ) := by
  rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  simp [Matrix.SpecialLinearGroup.coe_rotation, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- `rotation (π / 4)` sends `∞ : OnePoint ℝ` to `-1`. -/
theorem rotation_pi_div_four_smul_infty :
    (↑(rotation (π / 4)) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ((-1 : ℝ) : OnePoint ℝ) := by
  rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
  simp [Matrix.SpecialLinearGroup.coe_rotation, Real.cos_pi_div_four, Real.sin_pi_div_four]

private theorem endpoints_of_range_eq {g h : PSL(2, ℝ)}
    (hr : Set.range (geodesicLine g) = Set.range (geodesicLine h)) :
    ({g • ((0 : ℝ) : OnePoint ℝ), g • ∞} : Set (OnePoint ℝ)) =
      {h • ((0 : ℝ) : OnePoint ℝ), h • ∞} := by
  rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hr with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · simp only [mul_smul, dilation_smul_zero, dilation_smul_infty]
  · simp only [mul_smul, dilation_smul_zero, dilation_smul_infty, pslS_smul_zero, pslS_smul_infty,
      Set.pair_comm]

/-- Conjugation by `J` negates the angle of a rotation about `I`. -/
@[simp]
theorem pslConjJ_rotation (θ : ℝ) : pslConjJ (↑(rotation θ) : PSL(2, ℝ)) = ↑(rotation (-θ)) := by
  rw [pslConjJ_mk]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_rotation]

/-- The image of a geodesic line under a geodesic reflection is another explicit geodesic line. -/
theorem geodesicLine_reflection (g h : PSL(2, ℝ)) (t : ℝ) :
    geodesicReflection g (geodesicLine h t) = geodesicLine (g * pslConjJ (g⁻¹ * h)) t := by
  rw [geodesicReflection_apply, smul_geodesicLine, ← geodesicLine_pslConjJ, ← smul_geodesicLine]

/-- The setwise image of a geodesic line under a geodesic reflection. -/
theorem range_geodesicLine_reflection (g h : PSL(2, ℝ)) :
    geodesicReflection g '' Set.range (geodesicLine h) =
      Set.range (geodesicLine (g * pslConjJ (g⁻¹ * h))) := by
  ext z; simp only [Set.mem_image, Set.mem_range]
  exact ⟨fun ⟨_, ⟨t, rfl⟩, htz⟩ ↦ ⟨t, (geodesicLine_reflection g h t).symm.trans htz⟩,
    fun ⟨t, htz⟩ ↦ ⟨geodesicLine h t, ⟨t, rfl⟩, (geodesicLine_reflection g h t).trans htz⟩⟩

/-- `geodesicReflectionComp g₁ g₂` depends only on the underlying geodesic lines. -/
theorem geodesicReflectionComp_eq_of_range_eq {g₁ g₁' g₂ g₂' : PSL(2, ℝ)}
    (h₁ : Set.range (geodesicLine g₁) = Set.range (geodesicLine g₁'))
    (h₂ : Set.range (geodesicLine g₂) = Set.range (geodesicLine g₂')) :
    geodesicReflectionComp g₁ g₂ = geodesicReflectionComp g₁' g₂' :=
  FaithfulSMul.eq_of_smul_eq_smul (α := ℍ) fun _ ↦ by
    simp only [geodesicReflectionComp_smul, geodesicReflection_eq_of_range_eq h₁,
      geodesicReflection_eq_of_range_eq h₂]

/-- Two geodesic lines are *orthogonal* if they intersect at angle `π / 2`. -/
def AreOrthogonal (g₁ g₂ : PSL(2, ℝ)) : Prop :=
  ∃ t₁ t₂ : ℝ, geodesicLine g₁ t₁ = geodesicLine g₂ t₂ ∧
    geodesicAngle (g₁ * ↑(dilation t₁)) (g₂ * ↑(dilation t₂)) = π / 2

/-- Unfolding lemma for `AreOrthogonal`. -/
theorem areOrthogonal_def (g₁ g₂ : PSL(2, ℝ)) :
    AreOrthogonal g₁ g₂ ↔ ∃ t₁ t₂ : ℝ, geodesicLine g₁ t₁ = geodesicLine g₂ t₂ ∧
      geodesicAngle (g₁ * ↑(dilation t₁)) (g₂ * ↑(dilation t₂)) = π / 2 := Iff.rfl

/-- Orthogonality of geodesics is symmetric. -/
theorem AreOrthogonal.symm {g₁ g₂ : PSL(2, ℝ)} (h : AreOrthogonal g₁ g₂) : AreOrthogonal g₂ g₁ :=
  let ⟨t₁, t₂, hpt, hang⟩ := h; ⟨t₂, t₁, hpt.symm, (geodesicAngle_comm _ _).trans hang⟩

/-- Orthogonality of geodesics is symmetric (iff form). -/
theorem areOrthogonal_comm (g₁ g₂ : PSL(2, ℝ)) : AreOrthogonal g₁ g₂ ↔ AreOrthogonal g₂ g₁ :=
  ⟨AreOrthogonal.symm, AreOrthogonal.symm⟩

/-- Orthogonality is invariant under the left action of `PSL(2, ℝ)`. -/
@[simp]
theorem areOrthogonal_mul_left (h g₁ g₂ : PSL(2, ℝ)) :
    AreOrthogonal (h * g₁) (h * g₂) ↔ AreOrthogonal g₁ g₂ := by
  have h1 : ∀ a b₁ b₂ : PSL(2, ℝ), AreOrthogonal b₁ b₂ → AreOrthogonal (a * b₁) (a * b₂) := by
    rintro a b₁ b₂ ⟨t₁, t₂, hpt, hang⟩
    have h0 : geodesicLine (b₁ * ↑(dilation t₁)) 0 = geodesicLine (b₂ * ↑(dilation t₂)) 0 := by
      simpa only [geodesicLine_mul_dilation, add_zero] using hpt
    exact ⟨t₁, t₂, by simp only [← smul_geodesicLine, hpt], by
      rw [mul_assoc, mul_assoc, geodesicAngle_mul a _ _ h0]; exact hang⟩
  exact ⟨fun H ↦ by simpa [inv_mul_cancel_left] using h1 h⁻¹ _ _ H, h1 h g₁ g₂⟩

private theorem areOrthogonal_mul_dilation_right (g₁ g₂ : PSL(2, ℝ)) (s : ℝ) :
    AreOrthogonal g₁ (g₂ * ↑(dilation s)) ↔ AreOrthogonal g₁ g₂ := by
  simp only [areOrthogonal_def]
  exact ⟨fun ⟨t₁, t₂, hpt, hang⟩ ↦ ⟨t₁, s + t₂, by simpa only [geodesicLine_mul_dilation] using hpt,
      by simpa only [mul_assoc, ← pslMk_mul, ← dilation_add] using hang⟩,
    fun ⟨t₁, t₂, hpt, hang⟩ ↦ ⟨t₁, t₂ - s,
      by simpa only [geodesicLine_mul_dilation, add_sub_cancel] using hpt,
      by simpa only [mul_assoc, ← pslMk_mul, ← dilation_add, add_sub_cancel] using hang⟩⟩

private theorem areOrthogonal_mul_pslS_right (g₁ g₂ : PSL(2, ℝ)) :
    AreOrthogonal g₁ (g₂ * pslS) ↔ AreOrthogonal g₁ g₂ := by
  simp only [areOrthogonal_def]
  exact ⟨fun ⟨t₁, t₂, hpt, hang⟩ ↦ by
      rw [mul_assoc, pslS_mul_dilation, ← mul_assoc, geodesicAngle_comm,
        geodesicAngle_mul_pslS_left, geodesicAngle_comm] at hang
      exact ⟨t₁, -t₂, by simpa only [geodesicLine_mul_pslS] using hpt, by linarith⟩,
    fun ⟨t₁, t₂, hpt, hang⟩ ↦ ⟨t₁, -t₂, by simpa only [geodesicLine_mul_pslS, neg_neg] using hpt, by
      rw [mul_assoc, pslS_mul_dilation, neg_neg, ← mul_assoc, geodesicAngle_comm,
        geodesicAngle_mul_pslS_left, geodesicAngle_comm, hang]; ring⟩⟩

/-- Orthogonality depends only on the underlying geodesic line sets. -/
theorem areOrthogonal_of_range_eq {g₁ g₁' g₂ g₂' : PSL(2, ℝ)}
    (h₁ : Set.range (geodesicLine g₁) = Set.range (geodesicLine g₁'))
    (h₂ : Set.range (geodesicLine g₂) = Set.range (geodesicLine g₂')) :
    AreOrthogonal g₁ g₂ ↔ AreOrthogonal g₁' g₂' := by
  have right_eq : ∀ {a b b' : PSL(2, ℝ)},
      Set.range (geodesicLine b) = Set.range (geodesicLine b') →
      (AreOrthogonal a b ↔ AreOrthogonal a b') := fun hb ↦ by
    rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hb with
      ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact (areOrthogonal_mul_dilation_right _ _ s).symm
    · exact ((areOrthogonal_mul_dilation_right _ _ s).trans (areOrthogonal_mul_pslS_right _ _)).symm
  exact (right_eq h₂).trans ((areOrthogonal_comm g₁ g₂').trans
    ((right_eq h₁).trans (areOrthogonal_comm g₂' g₁')))

private theorem geodesicAngle_one_rotation_eq_pi_div_two_iff (θ : ℝ) :
    geodesicAngle (1 : PSL(2, ℝ)) (↑(rotation θ)) = π / 2 ↔ Real.cos (2 * θ) = 0 := by
  rw [geodesicAngle_eq_abs_arg, velocity_one, velocity_rotation_zero, Real.exp_zero,
    Complex.ofReal_one, mul_one, div_mul_cancel_left₀ Complex.I_ne_zero, ← Complex.exp_neg]
  have hexp : Complex.exp (-(2 * (θ : ℂ) * Complex.I)) =
      (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I := by
    rw [show -(2 * (θ : ℂ) * Complex.I) = ((-2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (-2 * θ : ℝ) = -(2 * θ) by ring, Real.cos_neg, Real.sin_neg]; push_cast; ring
  constructor
  · intro h
    have hre_cos := Complex.cos_arg (Complex.exp_ne_zero (-(2 * (θ : ℂ) * Complex.I)))
    have hcos0 : Real.cos (Complex.arg (Complex.exp (-(2 * (θ : ℂ) * Complex.I)))) = 0 := by
      rcases (abs_eq (by positivity)).1 h with ha | ha <;> rw [ha] <;> simp
    have hre0 := (div_eq_zero_iff.1 (hre_cos.symm.trans hcos0)).resolve_right
      (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))
    rw [hexp] at hre0
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero] using hre0
  · intro hcos
    rw [hexp, hcos, Complex.ofReal_zero, zero_sub]
    rcases sq_eq_one_iff.1 (by nlinarith [Real.sin_sq_add_cos_sq (2 * θ), hcos] :
      Real.sin (2 * θ) ^ 2 = 1) with hs1 | hs1 <;>
      simp [hs1, Complex.arg_I, Complex.arg_neg_I, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]

/-- The rotated axis `rotation (π / 4)` is orthogonal to the imaginary axis. -/
theorem areOrthogonal_one_rotation_pi_div_four :
    AreOrthogonal (1 : PSL(2, ℝ)) (↑(rotation (π / 4))) := by
  refine ⟨0, 0, by simp [geodesicLine_zero, UpperHalfPlane.pslMk_smul, rotation_smul_I], ?_⟩
  simp only [dilation_zero, QuotientGroup.mk_one, mul_one]
  rw [geodesicAngle_one_rotation_eq_pi_div_two_iff, show 2 * (π / 4) = π / 2 by ring,
    Real.cos_pi_div_two]

private theorem range_rotation_eq_pi_div_four_of_geodesicAngle {θ : ℝ}
    (h : geodesicAngle (1 : PSL(2, ℝ)) (↑(rotation θ)) = π / 2) :
    Set.range (geodesicLine (↑(rotation θ) : PSL(2, ℝ))) =
      Set.range (geodesicLine (↑(rotation (π / 4)) : PSL(2, ℝ))) := by
  have hcos := (geodesicAngle_one_rotation_eq_pi_div_two_iff θ).1 h
  have h2' : Real.sin (θ - π / 4) * Real.cos (θ - π / 4) = 0 := by
    have hsin_sub : Real.sin (2 * (θ - π / 4)) = 0 := by
      rw [show 2 * (θ - π / 4) = 2 * θ - π / 2 by ring, Real.sin_sub, Real.sin_pi_div_two,
        Real.cos_pi_div_two]; linarith
    linarith [Real.sin_two_mul (θ - π / 4)]
  have hrot1 : ∀ α : ℝ, Real.sin α = 0 → (↑(rotation α) : PSL(2, ℝ)) = 1 := fun α hs ↦ by
    have hcsq : Real.cos α ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq α, hs]
    rcases sq_eq_one_iff.1 hcsq with h1 | h1
    · rw [show rotation α = 1 by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_rotation, hs, h1], QuotientGroup.mk_one]
    · rw [show rotation α = -1 by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_rotation, hs, h1],
        Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]
  have hfac : (↑(rotation θ) : PSL(2, ℝ)) = ↑(rotation (π / 4)) * ↑(rotation (θ - π / 4)) := by
    rw [← pslMk_mul, ← rotation_add, add_sub_cancel]
  rcases mul_eq_zero.1 h2' with hs | hc
  · rw [hfac, hrot1 _ hs, mul_one]
  · have hmk : (↑(rotation (θ - π / 4)) : PSL(2, ℝ)) = pslS := by
      rw [show θ - π / 4 = π / 2 + (θ - π / 4 - π / 2) by ring, rotation_add, pslMk_mul,
        pslMk_rotation_pi_div_two, hrot1 _ (by rw [Real.sin_sub_pi_div_two, hc, neg_zero]), mul_one]
    rw [hfac, hmk, range_geodesicLine_mul_pslS]

/-- **Normal form for orthogonal geodesics**: `g₂` is orthogonal to `g₁` iff `g₂` has the same
image as `g₁ * dilation t * rotation (π / 4)` for some parameter `t : ℝ`. -/
theorem areOrthogonal_iff_exists_range_eq (g₁ g₂ : PSL(2, ℝ)) :
    AreOrthogonal g₁ g₂ ↔
      ∃ t : ℝ, Set.range (geodesicLine g₂) =
        Set.range (geodesicLine (g₁ * ↑(dilation t) * ↑(rotation (π / 4)))) := by
  constructor
  · rintro ⟨t₁, t₂, hpt, hang⟩
    let k := (g₁ * ↑(dilation t₁))⁻¹ * (g₂ * ↑(dilation t₂))
    obtain ⟨θ, hθ⟩ := exists_rotation_eq_of_smul_I_eq_I
      (show k • UpperHalfPlane.I = UpperHalfPlane.I by
        rw [mul_smul, inv_smul_eq_iff, ← geodesicLine_zero (g₁ * ↑(dilation t₁)),
          ← geodesicLine_zero (g₂ * ↑(dilation t₂)), geodesicLine_mul_dilation,
          geodesicLine_mul_dilation, add_zero, add_zero, hpt])
    have hang' : geodesicAngle (1 : PSL(2, ℝ)) (↑(rotation θ)) = π / 2 := by
      have h0 : geodesicLine (1 : PSL(2, ℝ)) 0 = geodesicLine (↑(rotation θ)) 0 := by
        simp [geodesicLine_zero, UpperHalfPlane.pslMk_smul, rotation_smul_I]
      rw [← geodesicAngle_mul (g₁ * ↑(dilation t₁)) _ _ h0, mul_one, ← hθ]
      simpa only [k, mul_inv_cancel_left] using hang
    refine ⟨t₁, ?_⟩
    rw [← range_geodesicLine_mul_dilation g₂ t₂, show g₂ * ↑(dilation t₂) =
        g₁ * ↑(dilation t₁) * ↑(rotation θ) by rw [← hθ]; dsimp only [k]; group,
      range_geodesicLine_mul, range_geodesicLine_mul,
      range_rotation_eq_pi_div_four_of_geodesicAngle hang']
  · rintro ⟨t, hr⟩
    rw [areOrthogonal_of_range_eq rfl hr, ← areOrthogonal_mul_left (g₁ * ↑(dilation t))⁻¹,
      inv_mul_cancel_left, areOrthogonal_of_range_eq (show Set.range (geodesicLine
        ((g₁ * ↑(dilation t))⁻¹ * g₁)) = Set.range (geodesicLine (1 : PSL(2, ℝ))) by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, ← pslMk_inv, dilation_inv,
          ← one_mul (↑(dilation (-t)) : PSL(2, ℝ)), range_geodesicLine_mul_dilation]) rfl]
    exact areOrthogonal_one_rotation_pi_div_four

private theorem geodesicReflectionComp_one_rotation_pi_div_four :
    geodesicReflectionComp (1 : PSL(2, ℝ)) (↑(rotation (π / 4))) = pslS := by
  rw [geodesicReflectionComp_def, one_mul, inv_one, one_mul, pslConjJ_rotation, ← pslMk_inv,
    rotation_inv, ← pslMk_mul, ← rotation_add, show -(π / 4) + -(π / 4) = -(π / 2) by ring,
    ← rotation_inv, pslMk_inv, pslMk_rotation_pi_div_two, pslS_inv]

/-- **Reflection characterization of orthogonality**: two geodesics are orthogonal iff they are
distinct and reflection across the first preserves the second setwise. -/
theorem areOrthogonal_iff_reflection_image_eq (g₁ g₂ : PSL(2, ℝ)) :
    AreOrthogonal g₁ g₂ ↔
      Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂) ∧
        geodesicReflection g₁ '' Set.range (geodesicLine g₂) = Set.range (geodesicLine g₂) := by
  have hred : geodesicReflection g₁ '' Set.range (geodesicLine g₂) = Set.range (geodesicLine g₂) ↔
      geodesicReflection (1 : PSL(2, ℝ)) '' Set.range (geodesicLine (g₁⁻¹ * g₂)) =
        Set.range (geodesicLine (g₁⁻¹ * g₂)) := by
    rw [range_geodesicLine_reflection, range_geodesicLine_reflection, one_mul, inv_one, one_mul,
      ← range_geodesicLine_mul_left_inj g₁⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]
  have hne_red : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂) ↔
      Set.range (geodesicLine (1 : PSL(2, ℝ))) ≠ Set.range (geodesicLine (g₁⁻¹ * g₂)) := by
    rw [← not_iff_not, not_ne_iff, not_ne_iff, ← range_geodesicLine_mul_left_inj g₁⁻¹,
      inv_mul_cancel]
  rw [← areOrthogonal_mul_left g₁⁻¹, inv_mul_cancel, hne_red, hred]; generalize g₁⁻¹ * g₂ = g
  constructor
  · intro horth
    obtain ⟨t, hr⟩ := (areOrthogonal_iff_exists_range_eq 1 g).1 horth; rw [one_mul] at hr
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have hmem : geodesicLine (↑(dilation t) * ↑(rotation (π / 4))) 1 ∈
          Set.range (geodesicLine (1 : PSL(2, ℝ))) := (hr ▸ heq) ▸ ⟨1, rfl⟩
      rw [mem_range_geodesicLine_iff, inv_one, one_smul, ← smul_geodesicLine,
        UpperHalfPlane.pslMk_smul, ← UpperHalfPlane.coe_re, coe_dilation_smul,
        Complex.re_ofReal_mul, UpperHalfPlane.coe_re, mul_eq_zero] at hmem
      have hre0 := hmem.resolve_left (Real.exp_pos t).ne'
      have hsign := sign_re_rotation_smul_mk_of_one_lt (π / 4) (Real.exp_pos 1)
        (Real.one_lt_exp_iff.2 one_pos)
      rw [geodesicLine_def, UpperHalfPlane.pslMk_smul] at hre0
      rw [hre0, sign_zero,
        sign_pos (by rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; positivity)] at hsign
      exact absurd hsign (by decide)
    · rw [hr, range_geodesicLine_reflection, one_mul, inv_one, one_mul, map_mul,
        pslConjJ_dilation, pslConjJ_rotation,
        show (↑(rotation (-(π / 4))) : PSL(2, ℝ)) = ↑(rotation (π / 4)) * pslS by
          rw [← pslMk_rotation_pi_div_two, ← pslMk_mul, ← rotation_add,
            ← Matrix.ProjectiveSpecialLinearGroup.mk_neg]
          congr 1; ext i j; have h34 : π / 4 + π / 2 = -(π / 4) + π := by ring
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.SpecialLinearGroup.coe_rotation, h34, Real.cos_add_pi, Real.sin_add_pi],
        ← mul_assoc, range_geodesicLine_mul_pslS]
  · rintro ⟨hne, himg⟩
    rw [range_geodesicLine_reflection, one_mul, inv_one, one_mul] at himg
    rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq himg.symm with
      ⟨s, hs⟩ | ⟨s, hs⟩
    · exfalso
      have hs2 : g = g * ↑(dilation (2 * s)) := by
        have h1 := congrArg pslConjJ hs
        rwa [pslConjJ_pslConjJ, map_mul, pslConjJ_dilation, hs, mul_assoc, ← pslMk_mul,
          ← dilation_add, ← two_mul] at h1
      have h2s : 2 * s = 0 := geodesicLine_injective 1 (by
        simpa only [one_smul, UpperHalfPlane.pslMk_smul, ← geodesicLine_one_eq_dilation_smul_I,
          ← geodesicLine_zero (1 : PSL(2, ℝ))] using
          congrArg (fun x : PSL(2, ℝ) ↦ x • UpperHalfPlane.I)
            (mul_left_cancel (hs2.symm.trans (mul_one g).symm)))
      rw [show s = 0 by linarith, dilation_zero, QuotientGroup.mk_one, mul_one] at hs
      have hmem : ∀ t, geodesicLine g t ∈ Set.range (geodesicLine (1 : PSL(2, ℝ))) := fun t ↦
        (geodesicReflection_apply_eq_self_iff 1 _).1
          (by rw [geodesicLine_reflection, one_mul, inv_one, one_mul, hs])
      exact hne (range_geodesicLine_eq_of_mem ((geodesicLine_injective g).ne zero_ne_one)
        (hmem 0) (hmem 1) ⟨0, rfl⟩ ⟨1, rfl⟩)
    · obtain ⟨t₁, ht₁⟩ : geodesicLine g (-s / 2) ∈ Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
        rw [← geodesicReflection_apply_eq_self_iff, geodesicLine_reflection, one_mul, inv_one,
          one_mul, hs, geodesicLine_mul_dilation, geodesicLine_mul_pslS]; congr 1; ring
      let k : PSL(2, ℝ) := (↑(dilation t₁) : PSL(2, ℝ))⁻¹ * (g * ↑(dilation (-s / 2)))
      have hkI : k • UpperHalfPlane.I = UpperHalfPlane.I := by
        rw [mul_smul, inv_smul_eq_iff, ← geodesicLine_zero (g * ↑(dilation (-s / 2))),
          geodesicLine_mul_dilation, add_zero, ← ht₁, UpperHalfPlane.pslMk_smul,
          ← geodesicLine_one_eq_dilation_smul_I]
      obtain ⟨θ, hθ⟩ := exists_rotation_eq_of_smul_I_eq_I hkI
      have hconj : pslConjJ k = k * pslS := by
        simp only [k, map_mul, map_inv, pslConjJ_dilation, hs]
        rw [mul_assoc (g * pslS), ← pslMk_mul, ← dilation_add, show s + -s / 2 = s / 2 by ring,
          mul_assoc g, pslS_mul_dilation, show -(s / 2) = -s / 2 by ring]; group
      rw [hθ, pslConjJ_rotation, ← pslMk_rotation_pi_div_two, ← pslMk_mul, ← rotation_add] at hconj
      have hrot1 : (↑(rotation (2 * θ + π / 2)) : PSL(2, ℝ)) = 1 := by
        have hmul : (↑(rotation (-θ)) : PSL(2, ℝ))⁻¹ * ↑(rotation (θ + π / 2)) = 1 := by
          rw [hconj, inv_mul_cancel]
        rw [← pslMk_inv, rotation_inv, neg_neg, ← pslMk_mul, ← rotation_add] at hmul
        simpa only [show θ + (θ + π / 2) = 2 * θ + π / 2 by ring] using hmul
      have hcos : Real.cos (2 * θ) = 0 := by
        rw [QuotientGroup.eq_one_iff,
          Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hrot1
        rw [← Real.sin_add_pi_div_two]
        rcases hrot1 with h1 | h1 <;>
          simpa [Matrix.SpecialLinearGroup.coe_rotation] using
            congrArg (fun M : SL(2, ℝ) ↦ M 0 1) h1
      refine ⟨t₁, -s / 2, ht₁, ?_⟩
      have h0 : geodesicLine (1 : PSL(2, ℝ)) 0 = geodesicLine k 0 := by
        rw [geodesicLine_zero, geodesicLine_zero, one_smul, hkI]
      rw [one_mul, show g * ↑(dilation (-s / 2)) = ↑(dilation t₁) * k by simp [k]]
      have hang := geodesicAngle_mul (↑(dilation t₁) : PSL(2, ℝ)) 1 k h0
      rw [mul_one] at hang; rw [hang, hθ]
      exact (geodesicAngle_one_rotation_eq_pi_div_two_iff θ).2 hcos

/-- **Commuting reflections characterize orthogonality**: two geodesics are orthogonal iff they are
distinct and their geodesic reflections commute. -/
theorem areOrthogonal_iff_reflection_comm (g₁ g₂ : PSL(2, ℝ)) :
    AreOrthogonal g₁ g₂ ↔
      Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂) ∧
        (geodesicReflection g₁ : ℍ → ℍ) ∘ geodesicReflection g₂ =
          (geodesicReflection g₂ : ℍ → ℍ) ∘ geodesicReflection g₁ := by
  constructor
  · intro horth
    obtain ⟨t, hr⟩ := (areOrthogonal_iff_exists_range_eq g₁ g₂).1 horth
    refine ⟨((areOrthogonal_iff_reflection_image_eq g₁ g₂).1 horth).1, funext fun z ↦ ?_⟩
    simp only [Function.comp_apply, ← geodesicReflectionComp_smul]; set a := g₁ * ↑(dilation t)
    have hconj : geodesicReflectionComp a (a * ↑(rotation (π / 4))) = a * pslS * a⁻¹ := by
      simpa only [mul_one, geodesicReflectionComp_one_rotation_pi_div_four] using
        (mul_geodesicReflectionComp_mul_inv a 1 (↑(rotation (π / 4)))).symm
    rw [geodesicReflectionComp_eq_of_range_eq (range_geodesicLine_mul_dilation g₁ t).symm hr,
      geodesicReflectionComp_eq_of_range_eq hr (range_geodesicLine_mul_dilation g₁ t).symm,
      ← geodesicReflectionComp_inv a _, hconj]
    simp only [mul_inv_rev, inv_inv, pslS_inv, mul_assoc]
  · rintro ⟨hne, hcomm⟩
    rw [areOrthogonal_iff_reflection_image_eq]
    have hstep : ∀ z ∈ Set.range (geodesicLine g₂),
        geodesicReflection g₁ z ∈ Set.range (geodesicLine g₂) := fun z hz ↦ by
      rw [← geodesicReflection_apply_eq_self_iff] at hz ⊢
      have hz' := congrFun hcomm z; simp only [Function.comp_apply] at hz'; rw [← hz', hz]
    exact ⟨hne, Set.Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hstep z hz)
      fun z hz ↦ ⟨geodesicReflection g₁ z, hstep z hz, geodesicReflection_geodesicReflection _ z⟩⟩

/-- Two orthogonal geodesics intersect in a unique point of `ℍ`. -/
theorem existsUnique_inter_of_areOrthogonal {g₁ g₂ : PSL(2, ℝ)} (h : AreOrthogonal g₁ g₂) :
    ∃! z : ℍ, z ∈ Set.range (geodesicLine g₁) ∩ Set.range (geodesicLine g₂) := by
  have hne := ((areOrthogonal_iff_reflection_image_eq g₁ g₂).1 h).1
  obtain ⟨t₁, t₂, hpt, _⟩ := h
  refine ⟨geodesicLine g₁ t₁, ⟨⟨t₁, rfl⟩, ⟨t₂, hpt.symm⟩⟩, fun w ⟨hw₁, hw₂⟩ ↦ ?_⟩
  by_contra hw
  exact hne (range_geodesicLine_eq_of_mem hw hw₁ ⟨t₁, rfl⟩ hw₂ ⟨t₂, hpt.symm⟩)

/-- The unique intersection point of two orthogonal geodesics. -/
def orthoInter {g₁ g₂ : PSL(2, ℝ)} (h : AreOrthogonal g₁ g₂) : ℍ :=
  (existsUnique_inter_of_areOrthogonal h).exists.choose

/-- `orthoInter h` lies on the first geodesic. -/
theorem orthoInter_mem_left {g₁ g₂ : PSL(2, ℝ)} (h : AreOrthogonal g₁ g₂) :
    orthoInter h ∈ Set.range (geodesicLine g₁) :=
  (existsUnique_inter_of_areOrthogonal h).exists.choose_spec.1

/-- `orthoInter h` lies on the second geodesic. -/
theorem orthoInter_mem_right {g₁ g₂ : PSL(2, ℝ)} (h : AreOrthogonal g₁ g₂) :
    orthoInter h ∈ Set.range (geodesicLine g₂) :=
  (existsUnique_inter_of_areOrthogonal h).exists.choose_spec.2

/-- Uniqueness characterization of `orthoInter`. -/
theorem orthoInter_eq_of_mem {g₁ g₂ : PSL(2, ℝ)} (h : AreOrthogonal g₁ g₂) {z : ℍ}
    (h₁ : z ∈ Set.range (geodesicLine g₁)) (h₂ : z ∈ Set.range (geodesicLine g₂)) :
    z = orthoInter h :=
  (existsUnique_inter_of_areOrthogonal h).unique ⟨h₁, h₂⟩
    ⟨orthoInter_mem_left h, orthoInter_mem_right h⟩

/-- `orthoInter` is symmetric in the two geodesics. -/
theorem orthoInter_comm {g₁ g₂ : PSL(2, ℝ)} (h : AreOrthogonal g₁ g₂) :
    orthoInter h.symm = orthoInter h :=
  orthoInter_eq_of_mem h (orthoInter_mem_right h.symm) (orthoInter_mem_left h.symm)

/-- `orthoInter` is equivariant under `PSL(2, ℝ)`. -/
theorem orthoInter_mul_left (a : PSL(2, ℝ)) {g₁ g₂ : PSL(2, ℝ)} (h : AreOrthogonal g₁ g₂) :
    orthoInter ((areOrthogonal_mul_left a g₁ g₂).2 h) = a • orthoInter h := by
  symm; refine orthoInter_eq_of_mem _ ?_ ?_
  · obtain ⟨t, ht⟩ := orthoInter_mem_left h; exact ⟨t, by rw [← smul_geodesicLine, ht]⟩
  · obtain ⟨t, ht⟩ := orthoInter_mem_right h; exact ⟨t, by rw [← smul_geodesicLine, ht]⟩

/-- `orthoInter` depends only on the underlying geodesic line sets. -/
theorem orthoInter_eq_of_range_eq {g₁ g₁' g₂ g₂' : PSL(2, ℝ)}
    (h₁ : Set.range (geodesicLine g₁) = Set.range (geodesicLine g₁'))
    (h₂ : Set.range (geodesicLine g₂) = Set.range (geodesicLine g₂'))
    (h : AreOrthogonal g₁ g₂) (h' : AreOrthogonal g₁' g₂') :
    orthoInter h = orthoInter h' :=
  orthoInter_eq_of_mem h' (h₁ ▸ orthoInter_mem_left h) (h₂ ▸ orthoInter_mem_right h)

/-- The interior angle at the intersection point of two orthogonal geodesics is `π / 2`. -/
theorem interiorAngle_eq_pi_div_two_of_areOrthogonal {g₁ g₂ : PSL(2, ℝ)} (h : AreOrthogonal g₁ g₂)
    {B C : ℍ} (hB : B ∈ Set.range (geodesicLine g₁)) (hC : C ∈ Set.range (geodesicLine g₂))
    (hBA : orthoInter h ≠ B) (hCA : orthoInter h ≠ C) :
    UpperHalfPlane.interiorAngle (orthoInter h) B C = π / 2 := by
  have hr₁ := range_geodesicLine_geodesicBetween_of_mem (orthoInter_mem_left h) hB hBA
  have hr₂ := range_geodesicLine_geodesicBetween_of_mem (orthoInter_mem_right h) hC hCA
  obtain ⟨t₁, t₂, hpt, hang⟩ := (areOrthogonal_of_range_eq hr₁ hr₂).2 h
  have heq := orthoInter_eq_of_mem h (by rw [← hr₁]; exact ⟨t₁, rfl⟩)
    (by rw [← hr₂]; exact ⟨t₂, hpt.symm⟩)
  have ht₁ : t₁ = 0 :=
    geodesicLine_injective _ (heq.trans (geodesicLine_geodesicBetween_zero _ _).symm)
  have ht₂ : t₂ = 0 := geodesicLine_injective _
    ((hpt.symm.trans heq).trans (geodesicLine_geodesicBetween_zero _ _).symm)
  rw [ht₁, ht₂, dilation_zero, QuotientGroup.mk_one, mul_one, mul_one] at hang
  rw [UpperHalfPlane.interiorAngle_def]; exact hang

end Orthogonality

/-! ### 2. Ultraparallel Geodesics, Common Perpendicular, and Reflection Factorization -/

section Ultraparallel

/-- Both ideal endpoints of `g₂` lie strictly on the left ideal arc of `g₁`. -/
def EndpointsInLeft (g₁ g₂ : PSL(2, ℝ)) : Prop :=
  g₂ • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryLeftHalfPlane g₁ ∧
    g₂ • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane g₁

/-- Unfolding lemma for `EndpointsInLeft`. -/
theorem endpointsInLeft_def (g₁ g₂ : PSL(2, ℝ)) :
    EndpointsInLeft g₁ g₂ ↔
      g₂ • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryLeftHalfPlane g₁ ∧
        g₂ • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane g₁ := Iff.rfl

/-- `EndpointsInLeft` is invariant under the left action of `PSL(2, ℝ)`. -/
@[simp]
theorem endpointsInLeft_mul_left (h g₁ g₂ : PSL(2, ℝ)) :
    EndpointsInLeft (h * g₁) (h * g₂) ↔ EndpointsInLeft g₁ g₂ := by
  simp only [endpointsInLeft_def, ← smul_boundaryLeftHalfPlane, mul_smul, Set.smul_mem_smul_set_iff]

/-- Two geodesics are *ultraparallel* if both ideal endpoints of the second lie in a common open
ideal arc bounded by the first. -/
def AreUltraparallel (g₁ g₂ : PSL(2, ℝ)) : Prop :=
  EndpointsInLeft g₁ g₂ ∨ EndpointsInLeft (g₁ * pslS) g₂

/-- Unfolding lemma for `AreUltraparallel`. -/
theorem areUltraparallel_def (g₁ g₂ : PSL(2, ℝ)) :
    AreUltraparallel g₁ g₂ ↔ EndpointsInLeft g₁ g₂ ∨ EndpointsInLeft (g₁ * pslS) g₂ := Iff.rfl

/-- Ultraparallelism is invariant under the left action of `PSL(2, ℝ)`. -/
@[simp]
theorem areUltraparallel_mul_left (h g₁ g₂ : PSL(2, ℝ)) :
    AreUltraparallel (h * g₁) (h * g₂) ↔ AreUltraparallel g₁ g₂ := by
  simp only [areUltraparallel_def, mul_assoc, endpointsInLeft_mul_left]

/-- Ultraparallelism depends only on the underlying geodesic line sets. -/
theorem areUltraparallel_of_range_eq {g₁ g₁' g₂ g₂' : PSL(2, ℝ)}
    (h₁ : Set.range (geodesicLine g₁) = Set.range (geodesicLine g₁'))
    (h₂ : Set.range (geodesicLine g₂) = Set.range (geodesicLine g₂')) :
    AreUltraparallel g₁ g₂ ↔ AreUltraparallel g₁' g₂' := by
  have hleft : ∀ {a a' b : PSL(2, ℝ)}, Set.range (geodesicLine a) = Set.range (geodesicLine a') →
      (AreUltraparallel a b ↔ AreUltraparallel a' b) := fun {a a' b} ha ↦ by
    rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq ha with
      ⟨s, rfl⟩ | ⟨s, rfl⟩
    · have hconj : a * ↑(dilation s) * pslS = a * pslS * ↑(dilation (-s)) := by
        rw [mul_assoc a pslS, pslS_mul_dilation, neg_neg, ← mul_assoc]
      simp only [areUltraparallel_def, endpointsInLeft_def, hconj,
        boundaryLeftHalfPlane_mul_dilation]
    · have hconj : a * pslS * ↑(dilation s) * pslS = a * ↑(dilation (-s)) := by
        rw [mul_assoc a, mul_assoc a, pslS_mul_dilation_mul_pslS]
      simp only [areUltraparallel_def, endpointsInLeft_def, hconj,
        boundaryLeftHalfPlane_mul_dilation, or_comm]
  have hright : ∀ {a b b' : PSL(2, ℝ)}, Set.range (geodesicLine b) = Set.range (geodesicLine b') →
      (AreUltraparallel a b ↔ AreUltraparallel a b') := fun hb ↦ by
    rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hb with
      ⟨s, rfl⟩ | ⟨s, rfl⟩
    · simp only [areUltraparallel_def, endpointsInLeft_def, mul_smul, dilation_smul_zero,
        dilation_smul_infty]
    · simp only [areUltraparallel_def, endpointsInLeft_def, mul_smul, dilation_smul_zero,
        dilation_smul_infty, pslS_smul_zero, pslS_smul_infty, and_comm]
  exact (hleft h₁).trans (hright h₂)

private theorem mem_boundaryLeftHalfPlane_one_iff (ξ : OnePoint ℝ) :
    ξ ∈ boundaryLeftHalfPlane (1 : PSL(2, ℝ)) ↔ ∃ x : ℝ, x < 0 ∧ ξ = (x : OnePoint ℝ) := by
  rw [boundaryLeftHalfPlane_def, one_smul]; simp only [Set.mem_image, Set.mem_Iio, eq_comm]

private theorem pslS_smul_coe {x : ℝ} (hx : x ≠ 0) :
    pslS • (x : OnePoint ℝ) = ((-x⁻¹ : ℝ) : OnePoint ℝ) := by
  rw [pslS_def, psl2zToPSL2R_mk, sl2zToPSL2R_apply, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  simp [ModularGroup.coe_S, hx, div_eq_mul_inv]

/-- Membership in `boundaryLeftHalfPlane pslS` is being a positive real number. -/
theorem mem_boundaryLeftHalfPlane_pslS_iff (ξ : OnePoint ℝ) :
    ξ ∈ boundaryLeftHalfPlane pslS ↔ ∃ x : ℝ, 0 < x ∧ ξ = (x : OnePoint ℝ) := by
  rw [boundaryLeftHalfPlane_def]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨-x⁻¹, neg_pos.2 (inv_lt_zero.2 (Set.mem_Iio.1 hx)),
      pslS_smul_coe (Set.mem_Iio.1 hx).ne⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨((-x⁻¹ : ℝ) : OnePoint ℝ), ⟨-x⁻¹, neg_lt_zero.2 (inv_pos.2 hx), rfl⟩, ?_⟩
    change pslS • ((-x⁻¹ : ℝ) : OnePoint ℝ) = (x : OnePoint ℝ)
    rw [pslS_smul_coe (neg_ne_zero.2 (inv_ne_zero hx.ne')), inv_neg, inv_inv, neg_neg]

/-- A real boundary point `x` lies in `boundaryLeftHalfPlane g` for a semicircle with endpoints
`e₀ < e₁` iff `(x - e₀) * (x - e₁) > 0`. -/
theorem coe_mem_boundaryLeftHalfPlane_of_endpoints {g : PSL(2, ℝ)} {e₀ e₁ x : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀) (h₁ : g • (∞ : OnePoint ℝ) = e₁) (he : e₀ < e₁) :
    (x : OnePoint ℝ) ∈ boundaryLeftHalfPlane g ↔ 0 < (x - e₀) * (x - e₁) := by
  rw [coe_mem_boundaryLeftHalfPlane_iff]
  obtain ⟨κ, hκ, hform⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty h₀ h₁
  rw [hform]
  have hsq : ((e₁ - e₀) / 2) ^ 2 - Complex.normSq ((x : ℂ) - (((e₀ + e₁) / 2 : ℝ) : ℂ)) =
      -((x - e₀) * (x - e₁)) := by rw [← Complex.ofReal_sub, Complex.normSq_ofReal]; ring
  rw [hsq, mul_neg, neg_lt_zero]
  exact mul_pos_iff_of_pos_left (mul_pos hκ (sub_pos.2 he))

/-- **Standard position for ultraparallel geodesics**: `g₁` and `g₂` are ultraparallel iff some
`h ∈ PSL(2, ℝ)` carries `g₁` onto the imaginary axis and `g₂` (up to reversal) onto a semicircle
with endpoints `0 < a < b`. -/
theorem areUltraparallel_iff_exists_standard (g₁ g₂ : PSL(2, ℝ)) :
    AreUltraparallel g₁ g₂ ↔
      ∃ (h g₂' : PSL(2, ℝ)) (a b : ℝ), 0 < a ∧ a < b ∧
        Set.range (geodesicLine (h * g₁)) = Set.range (geodesicLine (1 : PSL(2, ℝ))) ∧
        Set.range (geodesicLine g₂') = Set.range (geodesicLine (h * g₂)) ∧
        g₂' • ((0 : ℝ) : OnePoint ℝ) = (a : OnePoint ℝ) ∧
        g₂' • (∞ : OnePoint ℝ) = (b : OnePoint ℝ) := by
  constructor
  · intro hu
    have hu' : AreUltraparallel (1 : PSL(2, ℝ)) (g₁⁻¹ * g₂) := by
      rwa [← areUltraparallel_mul_left g₁⁻¹, inv_mul_cancel] at hu
    have hpos : ∃ k : PSL(2, ℝ),
        Set.range (geodesicLine (k * g₁)) = Set.range (geodesicLine (1 : PSL(2, ℝ))) ∧
        EndpointsInLeft pslS (k * g₂) := by
      rcases hu' with hL | hR
      · refine ⟨pslS * g₁⁻¹, by rw [mul_assoc, inv_mul_cancel, mul_one, ← one_mul pslS,
          range_geodesicLine_mul_pslS], ?_⟩
        simpa only [mul_assoc, mul_one] using (endpointsInLeft_mul_left pslS 1 (g₁⁻¹ * g₂)).2 hL
      · exact ⟨g₁⁻¹, by rw [inv_mul_cancel], by simpa only [one_mul] using hR⟩
    obtain ⟨k, hk1, hk0, hkinf⟩ := hpos
    obtain ⟨x, hx, hx_eq⟩ := (mem_boundaryLeftHalfPlane_pslS_iff _).1 hk0
    obtain ⟨y, hy, hy_eq⟩ := (mem_boundaryLeftHalfPlane_pslS_iff _).1 hkinf
    have hxy : x ≠ y := fun h ↦ OnePoint.coe_ne_infty (0 : ℝ)
      (MulAction.injective (k * g₂) (hx_eq.trans (by rw [h, ← hy_eq])))
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨k, k * g₂, x, y, hx, hlt, hk1, rfl, hx_eq, hy_eq⟩
    · exact ⟨k, k * g₂ * pslS, y, x, hy, hgt, hk1, range_geodesicLine_mul_pslS _,
        by rw [mul_smul, pslS_smul_zero, hy_eq], by rw [mul_smul, pslS_smul_infty, hx_eq]⟩
  · rintro ⟨h, g₂', a, b, ha, hab, h1, h2, h0, hinf⟩
    rw [← areUltraparallel_mul_left h, areUltraparallel_of_range_eq h1 h2.symm]
    right; rw [one_mul]
    exact ⟨(mem_boundaryLeftHalfPlane_pslS_iff _).2 ⟨a, ha, h0⟩,
      (mem_boundaryLeftHalfPlane_pslS_iff _).2 ⟨b, ha.trans hab, hinf⟩⟩

/-- Ultraparallelism is symmetric. -/
theorem AreUltraparallel.symm {g₁ g₂ : PSL(2, ℝ)} (h : AreUltraparallel g₁ g₂) :
    AreUltraparallel g₂ g₁ := by
  obtain ⟨k, g₂', a, b, ha, hab, h1, h2, h0, hinf⟩ :=
    (areUltraparallel_iff_exists_standard g₁ g₂).1 h
  rw [← areUltraparallel_mul_left k, areUltraparallel_of_range_eq h2.symm h1]
  left; exact ⟨by rw [one_smul, coe_mem_boundaryLeftHalfPlane_of_endpoints h0 hinf hab]; nlinarith,
    by rw [one_smul]; exact (infty_mem_boundaryLeftHalfPlane_iff h0 hinf).2 hab⟩

/-- Ultraparallelism is symmetric (iff form). -/
theorem areUltraparallel_comm (g₁ g₂ : PSL(2, ℝ)) :
    AreUltraparallel g₁ g₂ ↔ AreUltraparallel g₂ g₁ :=
  ⟨AreUltraparallel.symm, AreUltraparallel.symm⟩

/-- **Disjoint-closure characterization of ultraparallelism**: two geodesics are ultraparallel iff
their ranges in `ℍ` are disjoint and their ideal endpoint pairs in `OnePoint ℝ` are disjoint. -/
theorem areUltraparallel_iff_disjoint (g₁ g₂ : PSL(2, ℝ)) :
    AreUltraparallel g₁ g₂ ↔
      Disjoint (Set.range (geodesicLine g₁)) (Set.range (geodesicLine g₂)) ∧
        Disjoint ({g₁ • ((0 : ℝ) : OnePoint ℝ), g₁ • ∞} : Set (OnePoint ℝ))
          {g₂ • ((0 : ℝ) : OnePoint ℝ), g₂ • ∞} := by
  constructor
  · intro hu
    obtain ⟨k, g₂', a, b, ha, hab, h1, h2, h0, hinf⟩ :=
      (areUltraparallel_iff_exists_standard g₁ g₂).1 hu
    refine ⟨Set.disjoint_left.2 fun z hz1 hz2 ↦ ?_, Set.disjoint_left.2 fun ξ hξ1 hξ2 ↦ ?_⟩
    · have hkz1 : k • z ∈ Set.range (geodesicLine (1 : PSL(2, ℝ))) :=
        h1 ▸ (range_geodesicLine_mul k g₁ ▸ ⟨z, hz1, rfl⟩)
      have hkz2 : k • z ∈ Set.range (geodesicLine g₂') :=
        h2.symm ▸ (range_geodesicLine_mul k g₂ ▸ ⟨z, hz2, rfl⟩)
      rw [mem_range_geodesicLine_iff, inv_one, one_smul] at hkz1
      obtain ⟨t, ht⟩ := hkz2; linarith [lt_re_geodesicLine h0 hinf hab t, ht ▸ hkz1]
    · have hk1 : k • ξ ∈ ({((0 : ℝ) : OnePoint ℝ), ∞} : Set (OnePoint ℝ)) := by
        have hm : k • ξ ∈ ({(k * g₁) • ((0 : ℝ) : OnePoint ℝ), (k * g₁) • ∞} : Set _) := by
          rcases hξ1 with rfl | rfl <;> simp [mul_smul]
        simpa only [endpoints_of_range_eq h1, one_smul] using hm
      have hk2 : k • ξ ∈ ({(a : OnePoint ℝ), (b : OnePoint ℝ)} : Set (OnePoint ℝ)) := by
        have hm : k • ξ ∈ ({(k * g₂) • ((0 : ℝ) : OnePoint ℝ), (k * g₂) • ∞} : Set _) := by
          rcases hξ2 with rfl | rfl <;> simp [mul_smul]
        rwa [← endpoints_of_range_eq h2, h0, hinf] at hm
      rcases hk1 with h1' | h1' <;> rcases hk2 with h2' | h2'
      · exact ha.ne (OnePoint.coe_injective (h1'.symm.trans h2'))
      · exact (ha.trans hab).ne (OnePoint.coe_injective (h1'.symm.trans h2'))
      · exact OnePoint.coe_ne_infty a (h2'.symm.trans h1')
      · exact OnePoint.coe_ne_infty b (h2'.symm.trans h1')
  · rintro ⟨hdisj, hdisj_end⟩
    rw [← areUltraparallel_mul_left g₁⁻¹, inv_mul_cancel]
    have hne : ∀ {x y : OnePoint ℝ}, x ∈ ({((0 : ℝ) : OnePoint ℝ), ∞} : Set _) →
        y ∈ ({((0 : ℝ) : OnePoint ℝ), ∞} : Set _) → (g₁⁻¹ * g₂) • y ≠ x := fun {x y} hx hy h ↦ by
      have h1 : g₁ • x ∈ ({g₁ • ((0 : ℝ) : OnePoint ℝ), g₁ • ∞} : Set _) := by
        rcases hx with rfl | rfl <;> simp
      have h2 : g₁ • x ∈ ({g₂ • ((0 : ℝ) : OnePoint ℝ), g₂ • ∞} : Set _) := by
        have h' : g₂ • y = g₁ • x := inv_smul_eq_iff.1 (by rwa [← mul_smul])
        rcases hy with rfl | rfl <;> simp [h'.symm]
      exact Set.disjoint_left.1 hdisj_end h1 h2
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 (hne (Or.inr rfl) (Or.inl rfl))
    obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 (hne (Or.inr rfl) (Or.inr rfl))
    have ha0 : a ≠ 0 := fun h ↦ hne (Or.inl rfl) (Or.inl rfl) (by rw [← ha, h])
    have hb0 : b ≠ 0 := fun h ↦ hne (Or.inl rfl) (Or.inr rfl) (by rw [← hb, h])
    have hnot_neg : ¬ a * b < 0 := fun hab_lt ↦ by
      have hab_pos : 0 < -(a * b) := neg_pos.2 hab_lt
      let z : ℍ := UpperHalfPlane.mk ⟨0, √(-(a * b))⟩ (Real.sqrt_pos.2 hab_pos)
      have hz2 : z ∈ Set.range (geodesicLine (g₁⁻¹ * g₂)) := by
        rw [mem_range_geodesicLine_iff_sideForm_eq_zero]
        obtain ⟨κ, _, hform⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty ha.symm hb.symm
        rw [hform, show Complex.normSq ((z : ℂ) - (((a + b) / 2 : ℝ) : ℂ)) = ((b - a) / 2) ^ 2 by
          rw [Complex.normSq_apply]; simp [z, Real.mul_self_sqrt hab_pos.le]; ring,
          sub_self, mul_zero]
      exact Set.disjoint_left.1 hdisj
        (by rw [← mul_one g₁, range_geodesicLine_mul]; exact ⟨z,
          by rw [mem_range_geodesicLine_iff, inv_one, one_smul]; rfl, rfl⟩)
        (by rw [← mul_inv_cancel_left g₁ g₂, range_geodesicLine_mul]; exact ⟨z, hz2, rfl⟩)
    rcases lt_or_gt_of_ne ha0 with ha' | ha' <;> rcases lt_or_gt_of_ne hb0 with hb' | hb'
    · left; exact ⟨(mem_boundaryLeftHalfPlane_one_iff _).2 ⟨a, ha', ha.symm⟩,
        (mem_boundaryLeftHalfPlane_one_iff _).2 ⟨b, hb', hb.symm⟩⟩
    · exact absurd (mul_neg_of_neg_of_pos ha' hb') hnot_neg
    · exact absurd (mul_neg_of_pos_of_neg ha' hb') hnot_neg
    · right; rw [one_mul]; exact ⟨(mem_boundaryLeftHalfPlane_pslS_iff _).2 ⟨a, ha', ha.symm⟩,
        (mem_boundaryLeftHalfPlane_pslS_iff _).2 ⟨b, hb', hb.symm⟩⟩

private theorem reflection_dilation_rotation_onePoint (s x : ℝ) (hx : x ≠ 0) :
    let m : PSL(2, ℝ) := ↑(dilation s) * ↑(rotation (π / 4))
    m • (UpperHalfPlane.J • (m⁻¹ • (x : OnePoint ℝ))) =
      ((Real.exp (2 * s) / x : ℝ) : OnePoint ℝ) := by
  intro m
  have h1 : m * pslConjJ m⁻¹ = ↑(dilation (2 * s)) * pslS := by
    simp only [m, mul_inv_rev, map_mul, pslConjJ_dilation, pslConjJ_rotation,
      ← pslMk_inv, rotation_inv, neg_neg, dilation_inv]
    rw [show (↑(dilation s) : PSL(2, ℝ)) * ↑(rotation (π / 4)) *
        (↑(rotation (π / 4)) * ↑(dilation (-s))) =
        ↑(dilation s) * ((↑(rotation (π / 4)) * ↑(rotation (π / 4))) * ↑(dilation (-s))) by group,
      ← pslMk_mul, ← rotation_add, show π / 4 + π / 4 = π / 2 by ring, pslMk_rotation_pi_div_two,
      pslS_mul_dilation, neg_neg, ← mul_assoc, ← pslMk_mul, ← dilation_add, ← two_mul]
  rw [J_smul_smul_onePoint, ← mul_smul, h1, mul_smul, J_smul_coe,
    pslS_smul_coe (neg_ne_zero.2 hx), inv_neg, neg_neg, dilation_smul_coe, div_eq_mul_inv]

/-- A semicircle centered at `c` of radius `ρ > 0` is orthogonal to a semicircle with endpoints
`a < b` whenever inversion swaps `a` and `b`, i.e. `(c - a) * (c - b) = ρ ^ 2`. -/
theorem areOrthogonal_semicircle_of_swap {c ρ a b : ℝ} {k : PSL(2, ℝ)}
    (hρ : 0 < ρ) (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) (hprod : (c - a) * (c - b) = ρ ^ 2)
    (hk0 : k • ((0 : ℝ) : OnePoint ℝ) = a) (hki : k • (∞ : OnePoint ℝ) = b) :
    AreOrthogonal (upperRightHom c * ↑(dilation (Real.log ρ)) * ↑(rotation (π / 4))) k := by
  set m : PSL(2, ℝ) := upperRightHom c * ↑(dilation (Real.log ρ)) * ↑(rotation (π / 4))
  have hm_refl : ∀ x : ℝ, x ≠ c →
      m • (UpperHalfPlane.J • (m⁻¹ • (x : OnePoint ℝ))) =
        ((c + ρ ^ 2 / (x - c) : ℝ) : OnePoint ℝ) := fun x hx ↦ by
    let mc : PSL(2, ℝ) := ↑(dilation (Real.log ρ)) * ↑(rotation (π / 4))
    rw [show m = upperRightHom c * mc by simp [m, mc, mul_assoc], mul_inv_rev,
      mul_smul (upperRightHom c) mc, mul_smul mc⁻¹ (upperRightHom c)⁻¹,
      (AddChar.map_neg_eq_inv upperRightHom c).symm, upperRightHom_smul_coe,
      show x + -c = x - c by ring,
      reflection_dilation_rotation_onePoint (Real.log ρ) (x - c) (sub_ne_zero.2 hx),
      show Real.exp (2 * Real.log ρ) = ρ ^ 2 by
        rw [mul_comm 2, Real.exp_mul, Real.exp_log hρ, Real.rpow_two],
      upperRightHom_smul_coe, add_comm]
  have hm0 : m • ((0 : ℝ) : OnePoint ℝ) = ((c + ρ : ℝ) : OnePoint ℝ) := by
    simp only [m, mul_smul, rotation_pi_div_four_smul_zero, dilation_smul_coe, Real.exp_log hρ,
      mul_one, upperRightHom_smul_coe, add_comm]
  have hmi : m • (∞ : OnePoint ℝ) = ((c - ρ : ℝ) : OnePoint ℝ) := by
    simp only [m, mul_smul, rotation_pi_div_four_smul_infty, dilation_smul_coe, Real.exp_log hρ,
      mul_neg_one, upperRightHom_smul_coe]; congr 1; ring
  rw [areOrthogonal_iff_reflection_image_eq]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hend := endpoints_of_range_eq heq; rw [hm0, hmi, hk0, hki] at hend
    rcases (hend ▸ Set.mem_insert _ _ :
      ((c + ρ : ℝ) : OnePoint ℝ) ∈ ({(a : OnePoint ℝ), (b : OnePoint ℝ)} : Set _)) with h0 | h0 <;>
    rcases (hend ▸ Set.mem_insert_of_mem _ rfl :
      ((c - ρ : ℝ) : OnePoint ℝ) ∈ ({(a : OnePoint ℝ), (b : OnePoint ℝ)} : Set _)) with hi | hi <;>
      nlinarith [OnePoint.coe_injective h0, OnePoint.coe_injective hi]
  · rw [range_geodesicLine_reflection]; set grefl := m * pslConjJ (m⁻¹ * k)
    have hg0 : grefl • ((0 : ℝ) : OnePoint ℝ) = (b : OnePoint ℝ) := by
      have hJ := reflection_smul_onePoint m k ((0 : ℝ) : OnePoint ℝ)
      rw [J_smul_coe, neg_zero, hk0] at hJ; rw [hJ, hm_refl a hac]; congr 1
      have := sub_ne_zero.2 hac; rw [← hprod]; field_simp; ring
    have hgi : grefl • (∞ : OnePoint ℝ) = (a : OnePoint ℝ) := by
      have hJ := reflection_smul_onePoint m k ∞
      rw [J_smul_infty, hki] at hJ; rw [hJ, hm_refl b hbc]; congr 1
      have := sub_ne_zero.2 hbc; rw [← hprod]; field_simp; ring
    obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq (g := k * pslS)
      (g' := grefl) (by rw [mul_smul, pslS_smul_zero, hki, hg0])
      (by rw [mul_smul, pslS_smul_infty, hk0, hgi])
    rw [hs, range_geodesicLine_mul_dilation, range_geodesicLine_mul_pslS]

/-- **Existence and uniqueness of the common perpendicular**: every pair of ultraparallel geodesics
admits a unique geodesic orthogonal to both. -/
theorem exists_unique_commonPerpendicular {g₁ g₂ : PSL(2, ℝ)} (h : AreUltraparallel g₁ g₂) :
    ∃ k : PSL(2, ℝ), AreOrthogonal g₁ k ∧ AreOrthogonal k g₂ ∧
      ∀ k' : PSL(2, ℝ), AreOrthogonal g₁ k' → AreOrthogonal k' g₂ →
        Set.range (geodesicLine k') = Set.range (geodesicLine k) := by
  obtain ⟨u, g₂', a, b, ha, hab, h1, h2, h0, hinf⟩ :=
    (areUltraparallel_iff_exists_standard g₁ g₂).1 h
  set r : ℝ := √(a * b); have hr_pos : 0 < r := Real.sqrt_pos.2 (mul_pos ha (ha.trans hab))
  have hr_sq : r ^ 2 = a * b := Real.sq_sqrt (mul_pos ha (ha.trans hab)).le
  set s₀ : ℝ := Real.log r; set m₀ : PSL(2, ℝ) := ↑(dilation s₀) * ↑(rotation (π / 4))
  refine ⟨u⁻¹ * m₀, by
      rw [← areOrthogonal_mul_left u, mul_inv_cancel_left]
      exact (areOrthogonal_of_range_eq h1 rfl).2
        ((areOrthogonal_iff_exists_range_eq 1 m₀).2 ⟨s₀, by simp [m₀]⟩),
    by rw [← areOrthogonal_mul_left u, mul_inv_cancel_left]
       exact (areOrthogonal_of_range_eq rfl h2.symm).2 (by
         simpa [m₀, s₀, AddChar.map_zero_eq_one, one_mul] using
           areOrthogonal_semicircle_of_swap (c := 0) hr_pos hab ha.ne' (ha.trans hab).ne'
             (by rw [hr_sq]; ring) h0 hinf), fun k' hk'1 hk'2 ↦ ?_⟩
  obtain ⟨s, hs⟩ := (areOrthogonal_iff_exists_range_eq 1 (u * k')).1
    ((areOrthogonal_of_range_eq h1 rfl).1 ((areOrthogonal_mul_left u g₁ k').2 hk'1))
  rw [one_mul] at hs; set ms : PSL(2, ℝ) := ↑(dilation s) * ↑(rotation (π / 4))
  have hms_img := ((areOrthogonal_iff_reflection_image_eq ms g₂').1
    ((areOrthogonal_of_range_eq hs rfl).1
      ((areOrthogonal_of_range_eq rfl h2.symm).1 ((areOrthogonal_mul_left u k' g₂).2 hk'2)))).2
  rw [range_geodesicLine_reflection] at hms_img; set gref := ms * pslConjJ (ms⁻¹ * g₂')
  have hg0 : gref • ((0 : ℝ) : OnePoint ℝ) = ((Real.exp (2 * s) / a : ℝ) : OnePoint ℝ) := by
    simpa only [J_smul_coe, neg_zero] using
      (reflection_smul_onePoint ms g₂' ((0 : ℝ) : OnePoint ℝ)).trans
        (by rw [h0]; exact reflection_dilation_rotation_onePoint s a ha.ne')
  have hginf : gref • (∞ : OnePoint ℝ) = ((Real.exp (2 * s) / b : ℝ) : OnePoint ℝ) := by
    simpa only [J_smul_infty] using (reflection_smul_onePoint ms g₂' ∞).trans
      (by rw [hinf]; exact reflection_dilation_rotation_onePoint s b (ha.trans hab).ne')
  have hexp_eq : Real.exp (2 * s) = a * b := by
    rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hms_img.symm with
      ⟨t, ht⟩ | ⟨t, ht⟩
    · have hA := OnePoint.coe_injective
        (hg0.symm.trans (by rw [ht, mul_smul, dilation_smul_zero, h0]))
      have hB := OnePoint.coe_injective
        (hginf.symm.trans (by rw [ht, mul_smul, dilation_smul_infty, hinf]))
      rw [div_eq_iff ha.ne'] at hA; rw [div_eq_iff (ha.trans hab).ne'] at hB; nlinarith
    · have hA := OnePoint.coe_injective (hg0.symm.trans
        (by rw [ht, mul_smul, dilation_smul_zero, mul_smul, pslS_smul_zero, hinf]))
      rw [div_eq_iff ha.ne'] at hA; linarith
  have hs_eq : s = s₀ := by
    linarith [Real.exp_injective (show Real.exp (2 * s) = Real.exp (2 * s₀) by
      rw [hexp_eq, mul_comm 2 s₀, Real.exp_mul, Real.exp_log hr_pos, Real.rpow_two, hr_sq])]
  rw [← range_geodesicLine_mul_left_inj u, mul_inv_cancel_left, hs]; dsimp only [ms, m₀]; rw [hs_eq]

/-- A chosen representative of the unique common perpendicular to two ultraparallel geodesics. -/
def commonPerpendicular {g₁ g₂ : PSL(2, ℝ)} (h : AreUltraparallel g₁ g₂) : PSL(2, ℝ) :=
  (exists_unique_commonPerpendicular h).choose

/-- `commonPerpendicular h` is orthogonal to the first geodesic. -/
theorem areOrthogonal_left_commonPerpendicular {g₁ g₂ : PSL(2, ℝ)} (h : AreUltraparallel g₁ g₂) :
    AreOrthogonal g₁ (commonPerpendicular h) :=
  (exists_unique_commonPerpendicular h).choose_spec.1

/-- `commonPerpendicular h` is orthogonal to the second geodesic. -/
theorem areOrthogonal_commonPerpendicular_right {g₁ g₂ : PSL(2, ℝ)} (h : AreUltraparallel g₁ g₂) :
    AreOrthogonal (commonPerpendicular h) g₂ :=
  (exists_unique_commonPerpendicular h).choose_spec.2.1

/-- Any geodesic orthogonal to both `g₁` and `g₂` has the same image as `commonPerpendicular h`. -/
theorem range_eq_commonPerpendicular_of_areOrthogonal {g₁ g₂ k : PSL(2, ℝ)}
    (h : AreUltraparallel g₁ g₂) (h₁ : AreOrthogonal g₁ k) (h₂ : AreOrthogonal k g₂) :
    Set.range (geodesicLine k) = Set.range (geodesicLine (commonPerpendicular h)) :=
  (exists_unique_commonPerpendicular h).choose_spec.2.2 k h₁ h₂

/-- The underlying line of `commonPerpendicular` is symmetric in `g₁` and `g₂`. -/
theorem range_commonPerpendicular_comm {g₁ g₂ : PSL(2, ℝ)} (h : AreUltraparallel g₁ g₂) :
    Set.range (geodesicLine (commonPerpendicular h.symm)) =
      Set.range (geodesicLine (commonPerpendicular h)) :=
  range_eq_commonPerpendicular_of_areOrthogonal h
    (areOrthogonal_commonPerpendicular_right h.symm).symm
    (areOrthogonal_left_commonPerpendicular h.symm).symm

/-- The underlying line of `commonPerpendicular` is equivariant under `PSL(2, ℝ)`. -/
theorem range_commonPerpendicular_mul_left (a : PSL(2, ℝ)) {g₁ g₂ : PSL(2, ℝ)}
    (h : AreUltraparallel g₁ g₂) :
    Set.range (geodesicLine (commonPerpendicular ((areUltraparallel_mul_left a g₁ g₂).2 h))) =
      Set.range (geodesicLine (a * commonPerpendicular h)) :=
  (range_eq_commonPerpendicular_of_areOrthogonal ((areUltraparallel_mul_left a g₁ g₂).2 h)
    ((areOrthogonal_mul_left a g₁ _).2 (areOrthogonal_left_commonPerpendicular h))
    ((areOrthogonal_mul_left a _ g₂).2 (areOrthogonal_commonPerpendicular_right h))).symm

/-- **Product of two reflections across geodesics orthogonal to a common axis**: if `m₁, m₂` are
both orthogonal to `l` meeting `l` at parameters `s₁, s₂`, then `geodesicReflectionComp m₁ m₂` is
the hyperbolic translation along `l` by signed distance `2 * (s₁ - s₂)`. -/
theorem geodesicReflectionComp_of_areOrthogonal {m₁ m₂ l : PSL(2, ℝ)}
    (h₁ : AreOrthogonal m₁ l) (h₂ : AreOrthogonal m₂ l) {s₁ s₂ : ℝ}
    (hs₁ : geodesicLine l s₁ = orthoInter h₁) (hs₂ : geodesicLine l s₂ = orthoInter h₂) :
    geodesicReflectionComp m₁ m₂ = l * ↑(dilation (2 * (s₁ - s₂))) * l⁻¹ := by
  obtain ⟨t₁, hr₁⟩ := (areOrthogonal_iff_exists_range_eq l m₁).1 h₁.symm
  obtain ⟨t₂, hr₂⟩ := (areOrthogonal_iff_exists_range_eq l m₂).1 h₂.symm
  have hfoot : ∀ {m : PSL(2, ℝ)} (hm : AreOrthogonal m l) {s t : ℝ},
      geodesicLine l s = orthoInter hm →
      Set.range (geodesicLine m) =
        Set.range (geodesicLine (l * ↑(dilation t) * ↑(rotation (π / 4)))) → t = s :=
    fun {m} hm {s t} hs hr ↦ geodesicLine_injective l ((orthoInter_eq_of_mem hm (hr ▸ ⟨0, by
      rw [geodesicLine_zero, mul_smul, UpperHalfPlane.pslMk_smul, rotation_smul_I,
        ← geodesicLine_zero, geodesicLine_mul_dilation, add_zero]⟩) ⟨t, rfl⟩).trans hs.symm)
  obtain rfl := hfoot h₁ hs₁ hr₁; obtain rfl := hfoot h₂ hs₂ hr₂
  rw [geodesicReflectionComp_eq_of_range_eq hr₁ hr₂, mul_assoc l (↑(dilation t₁)),
    mul_assoc l (↑(dilation t₂)), ← mul_geodesicReflectionComp_mul_inv l]; congr 2
  let r4 : PSL(2, ℝ) := ↑(rotation (π / 4))
  have hr4_sq : r4 * r4 = pslS := by
    rw [← pslMk_mul, ← rotation_add, show π / 4 + π / 4 = π / 2 by ring, pslMk_rotation_pi_div_two]
  have hr4_conj : pslConjJ r4 = r4⁻¹ := by rw [pslConjJ_rotation, ← pslMk_inv, rotation_inv]
  rw [geodesicReflectionComp_def, show (↑(dilation t₁) * r4)⁻¹ * (↑(dilation t₂) * r4) =
      r4⁻¹ * ↑(dilation (t₂ - t₁)) * r4 by
    rw [mul_inv_rev, mul_assoc r4⁻¹, ← mul_assoc (↑(dilation t₁) : PSL(2, ℝ))⁻¹,
      ← pslMk_inv (dilation t₁), dilation_inv, ← pslMk_mul, ← dilation_add,
      show -t₁ + t₂ = t₂ - t₁ by ring, mul_assoc],
    map_mul, map_mul, map_inv, pslConjJ_dilation, hr4_conj, inv_inv,
    show (↑(dilation t₁) : PSL(2, ℝ)) * r4 * (r4 * ↑(dilation (t₂ - t₁)) * r4⁻¹) *
        (↑(dilation t₂) * r4)⁻¹ =
        ↑(dilation t₁) * ((r4 * r4) * ↑(dilation (t₂ - t₁)) * (r4 * r4)⁻¹) *
        (↑(dilation t₂))⁻¹ by rw [mul_inv_rev]; group,
    hr4_sq, pslS_inv, pslS_mul_dilation_mul_pslS, ← pslMk_inv, dilation_inv,
    ← pslMk_mul, ← dilation_add, ← pslMk_mul, ← dilation_add]; congr 2; ring

/-- Shifting a perpendicular along an axis realizes any translation as
`geodesicReflectionComp m' m`. -/
theorem exists_geodesicReflectionComp_eq_conj_dilation_left {m l : PSL(2, ℝ)}
    (h : AreOrthogonal m l) (τ : ℝ) :
    ∃ m' : PSL(2, ℝ), AreOrthogonal m' l ∧
      geodesicReflectionComp m' m = l * ↑(dilation τ) * l⁻¹ := by
  obtain ⟨s, hs⟩ := orthoInter_mem_right h
  let m' : PSL(2, ℝ) := l * ↑(dilation (s + τ / 2)) * ↑(rotation (π / 4))
  have hm' : AreOrthogonal m' l :=
    ((areOrthogonal_iff_exists_range_eq l m').2 ⟨s + τ / 2, rfl⟩).symm
  refine ⟨m', hm', ?_⟩
  rw [geodesicReflectionComp_of_areOrthogonal hm' h (orthoInter_eq_of_mem hm' ⟨0, by
    rw [geodesicLine_zero, mul_smul, UpperHalfPlane.pslMk_smul, rotation_smul_I,
      ← geodesicLine_zero, geodesicLine_mul_dilation, add_zero]⟩ ⟨s + τ / 2, rfl⟩) hs]
  congr 2; congr 1; congr 1; ring

/-- Shifting a perpendicular along an axis realizes any translation as
`geodesicReflectionComp m m'`. -/
theorem exists_geodesicReflectionComp_eq_conj_dilation_right {m l : PSL(2, ℝ)}
    (h : AreOrthogonal m l) (τ : ℝ) :
    ∃ m' : PSL(2, ℝ), AreOrthogonal m' l ∧
      geodesicReflectionComp m m' = l * ↑(dilation τ) * l⁻¹ := by
  obtain ⟨m', hm', hcomp⟩ := exists_geodesicReflectionComp_eq_conj_dilation_left h (-τ)
  exact ⟨m', hm', by rw [← geodesicReflectionComp_inv, hcomp, mul_inv_rev, mul_inv_rev, inv_inv,
    ← pslMk_inv, dilation_inv, neg_neg, mul_assoc]⟩

/-- **Converse**: if the product of two geodesic reflections is a nontrivial hyperbolic translation
along `l`, then both reflecting geodesics are orthogonal to `l`. -/
theorem areOrthogonal_of_geodesicReflectionComp_eq_conj_dilation {m₁ m₂ l : PSL(2, ℝ)} {τ : ℝ}
    (hτ : τ ≠ 0) (hcomp : geodesicReflectionComp m₁ m₂ = l * ↑(dilation τ) * l⁻¹) :
    AreOrthogonal m₁ l ∧ AreOrthogonal m₂ l := by
  have aux : ∀ {m : PSL(2, ℝ)},
      (∀ z : ℍ, geodesicReflection m ((↑(dilation τ) : PSL(2, ℝ)) • geodesicReflection m z) =
        (↑(dilation (-τ)) : PSL(2, ℝ)) • z) → AreOrthogonal m 1 := fun {m} hconj ↦ by
    let d : PSL(2, ℝ) := ↑(dilation τ)
    have hd_conj : m * pslConjJ (m⁻¹ * d * m) * m⁻¹ = d⁻¹ :=
      FaithfulSMul.eq_of_smul_eq_smul (α := ℍ) fun z ↦ by
        have h1 := hconj z
        rw [geodesicReflection_apply, geodesicReflection_apply, imaginaryAxisReflection_apply,
          imaginaryAxisReflection_apply, ← mul_smul m⁻¹ d, ← mul_smul (m⁻¹ * d) m, J_smul_smul,
          ← mul_smul, smul_smul UpperHalfPlane.J, ← sq, UpperHalfPlane.J_sq, one_smul,
          ← mul_smul] at h1
        rw [← pslMk_inv, dilation_inv]; exact h1
    have hfix_d : ∀ ξ : OnePoint ℝ, d • ξ = ξ ↔ ξ = ((0 : ℝ) : OnePoint ℝ) ∨ ξ = ∞ := fun ξ ↦ by
      induction ξ using OnePoint.rec with
      | infty => exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ dilation_smul_infty τ⟩
      | coe x =>
        rw [dilation_smul_coe, OnePoint.coe_eq_coe]
        simp only [OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]
        exact ⟨fun hx ↦ (mul_eq_zero.1 (by linarith : (Real.exp τ - 1) * x = 0)).resolve_left
          (sub_ne_zero.2 fun h1 ↦ hτ (Real.exp_injective (h1.trans Real.exp_zero.symm))),
          fun hx ↦ by rw [hx, mul_zero]⟩
    have hperm : ∀ ξ : OnePoint ℝ, d • ξ = ξ →
        d • (m • (UpperHalfPlane.J • (m⁻¹ • ξ))) = m • (UpperHalfPlane.J • (m⁻¹ • ξ)) := fun ξ hξ ↦
      (inv_smul_eq_iff.1 (by rw [← hd_conj, mul_smul, mul_smul, inv_smul_smul,
        ← J_smul_smul_onePoint, mul_smul, mul_smul, smul_inv_smul, hξ])).symm
    have hm0 := (hfix_d _).1 (hperm _ (dilation_smul_zero τ))
    have hminf := (hfix_d _).1 (hperm _ (dilation_smul_infty τ))
    have hinj : m • (UpperHalfPlane.J • (m⁻¹ • ((0 : ℝ) : OnePoint ℝ))) ≠
        m • (UpperHalfPlane.J • (m⁻¹ • (∞ : OnePoint ℝ))) := fun heq ↦ by
      have h1 := congrArg (UpperHalfPlane.J • ·) (MulAction.injective m heq)
      simp only [J_smul_J_smul_onePoint] at h1
      exact OnePoint.coe_ne_infty (0 : ℝ) (MulAction.injective m⁻¹ h1)
    rw [areOrthogonal_iff_reflection_image_eq]
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have hI := hconj UpperHalfPlane.I
      rw [geodesicReflection_eq_of_range_eq heq, geodesicReflection_one,
        show imaginaryAxisReflection UpperHalfPlane.I = UpperHalfPlane.I from
          UpperHalfPlane.ext (Complex.ext (by simp [imaginaryAxisReflection_re])
            (by simp [imaginaryAxisReflection_im])),
        UpperHalfPlane.pslMk_smul, UpperHalfPlane.pslMk_smul,
        ← geodesicLine_one_eq_dilation_smul_I, ← geodesicLine_one_eq_dilation_smul_I,
        show imaginaryAxisReflection (geodesicLine 1 τ) = geodesicLine 1 τ by
          rw [← geodesicReflection_one]; exact (geodesicReflection_apply_eq_self_iff 1 _).2
            ⟨τ, rfl⟩] at hI
      exact hτ (by linarith [geodesicLine_injective 1 hI])
    · rw [range_geodesicLine_reflection, mul_one]; set k := m * pslConjJ m⁻¹
      have hk0 : k • ((0 : ℝ) : OnePoint ℝ) =
          m • (UpperHalfPlane.J • (m⁻¹ • ((0 : ℝ) : OnePoint ℝ))) := by
        simpa only [mul_one, one_smul, J_smul_coe, neg_zero] using
          reflection_smul_onePoint m 1 ((0 : ℝ) : OnePoint ℝ)
      have hkinf : k • (∞ : OnePoint ℝ) = m • (UpperHalfPlane.J • (m⁻¹ • (∞ : OnePoint ℝ))) := by
        simpa only [mul_one, one_smul, J_smul_infty] using reflection_smul_onePoint m 1 ∞
      rcases hm0 with hm0 | hm0 <;> rcases hminf with hminf | hminf
      · exact absurd (hm0.trans hminf.symm) hinj
      · obtain ⟨s, hs⟩ := exists_eq_dilation_of_smul_zero_of_smul_infty
          (hk0.trans hm0) (hkinf.trans hminf)
        rw [hs, ← one_mul (↑(dilation s) : PSL(2, ℝ)), range_geodesicLine_mul_dilation]
      · obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq (g := pslS)
          (g' := k) (by rw [pslS_smul_zero, hk0, hm0]) (by rw [pslS_smul_infty, hkinf, hminf])
        rw [hs, range_geodesicLine_mul_dilation, ← one_mul pslS, range_geodesicLine_mul_pslS]
      · exact absurd (hm0.trans hminf.symm) hinj
  have hcomp' : geodesicReflectionComp (l⁻¹ * m₁) (l⁻¹ * m₂) = ↑(dilation τ) := by
    rw [← mul_geodesicReflectionComp_mul_inv l⁻¹ m₁ m₂, hcomp]; group
  have h1 : AreOrthogonal (l⁻¹ * m₁) 1 := aux fun z ↦ by
    rw [← hcomp', geodesicReflectionComp_smul, geodesicReflection_geodesicReflection,
      ← geodesicReflectionComp_smul, ← geodesicReflectionComp_inv, hcomp', ← pslMk_inv,
      dilation_inv]
  have h2 : AreOrthogonal (l⁻¹ * m₂) 1 := aux fun z ↦ by
    rw [show (↑(dilation τ) : PSL(2, ℝ)) • geodesicReflection (l⁻¹ * m₂) z =
        geodesicReflection (l⁻¹ * m₁) z by
      rw [← hcomp', geodesicReflectionComp_smul, geodesicReflection_geodesicReflection],
      ← geodesicReflectionComp_smul, ← geodesicReflectionComp_inv, hcomp', ← pslMk_inv,
      dilation_inv]
  exact ⟨by rwa [← areOrthogonal_mul_left l⁻¹, inv_mul_cancel],
    by rwa [← areOrthogonal_mul_left l⁻¹, inv_mul_cancel]⟩

/-- **Five-line Reflection Factorization Theorem**: if `u, v, w ∈ PSL(2, ℝ)` satisfy `u * v * w = 1`
and are hyperbolic translations along pairwise ultraparallel axes `l_u, l_v, l_w` (with `τ_w ≠ 0`),
then `u`, `v`, `w` factor as the pairwise products of reflections across the three common
perpendiculars `m_uv`, `m_vw`, `m_wu`. -/
theorem reflection_factorization_of_mul_eq_one
    {u v w l_u l_v l_w : PSL(2, ℝ)} {τ_u τ_v τ_w : ℝ} (hτw : τ_w ≠ 0)
    (hu : u = l_u * ↑(dilation τ_u) * l_u⁻¹) (hv : v = l_v * ↑(dilation τ_v) * l_v⁻¹)
    (hw : w = l_w * ↑(dilation τ_w) * l_w⁻¹) (hprod : u * v * w = 1)
    (huv : AreUltraparallel l_u l_v) (hvw : AreUltraparallel l_v l_w)
    (hwu : AreUltraparallel l_w l_u) :
    u = geodesicReflectionComp (commonPerpendicular hwu) (commonPerpendicular huv) ∧
    v = geodesicReflectionComp (commonPerpendicular huv) (commonPerpendicular hvw) ∧
    w = geodesicReflectionComp (commonPerpendicular hvw) (commonPerpendicular hwu) := by
  obtain ⟨m_b, hmb_u, hbu⟩ := exists_geodesicReflectionComp_eq_conj_dilation_left
    (areOrthogonal_left_commonPerpendicular huv).symm τ_u
  obtain ⟨m_a, hma_v, hav⟩ := exists_geodesicReflectionComp_eq_conj_dilation_right
    (areOrthogonal_commonPerpendicular_right huv) τ_v
  obtain ⟨hmb_w, hma_w⟩ := areOrthogonal_of_geodesicReflectionComp_eq_conj_dilation
    (neg_ne_zero.2 hτw) (show geodesicReflectionComp m_b m_a = l_w * ↑(dilation (-τ_w)) * l_w⁻¹ by
      rw [← geodesicReflectionComp_mul_geodesicReflectionComp m_b (commonPerpendicular huv) m_a,
        hbu, hav, ← hu, ← hv, eq_inv_of_mul_eq_one_left hprod, hw, mul_inv_rev, mul_inv_rev,
        inv_inv, ← pslMk_inv, dilation_inv, mul_assoc])
  have hu_eq : u = geodesicReflectionComp (commonPerpendicular hwu) (commonPerpendicular huv) := by
    rw [hu, ← hbu, geodesicReflectionComp_eq_of_range_eq
      (range_eq_commonPerpendicular_of_areOrthogonal hwu hmb_w.symm hmb_u) rfl]
  have hv_eq : v = geodesicReflectionComp (commonPerpendicular huv) (commonPerpendicular hvw) := by
    rw [hv, ← hav, geodesicReflectionComp_eq_of_range_eq rfl
      (range_eq_commonPerpendicular_of_areOrthogonal hvw hma_v.symm hma_w)]
  exact ⟨hu_eq, hv_eq, by
    rw [eq_inv_of_mul_eq_one_right hprod, hu_eq, hv_eq,
      geodesicReflectionComp_mul_geodesicReflectionComp, geodesicReflectionComp_inv]⟩

/-- **Half-translation cuff-length formula**: for `geodesicReflectionComp m₁ m₂` translating along
`l` by `τ`, the distance along `l` between the orthogonal feet of `m₁` and `m₂` is `|τ| / 2`. -/
theorem dist_orthoInter_eq_half_abs_of_geodesicReflectionComp
    {m₁ m₂ l : PSL(2, ℝ)} {τ : ℝ} (h₁ : AreOrthogonal m₁ l) (h₂ : AreOrthogonal m₂ l)
    (hcomp : geodesicReflectionComp m₁ m₂ = l * ↑(dilation τ) * l⁻¹) :
    dist (orthoInter h₁) (orthoInter h₂) = |τ| / 2 := by
  obtain ⟨s₁, hs₁⟩ := orthoInter_mem_right h₁; obtain ⟨s₂, hs₂⟩ := orthoInter_mem_right h₂
  have hd : (↑(dilation (2 * (s₁ - s₂))) : PSL(2, ℝ)) = ↑(dilation τ) := by
    simpa [mul_assoc] using congrArg (fun x ↦ l⁻¹ * x * l)
      ((geodesicReflectionComp_of_areOrthogonal h₁ h₂ hs₁ hs₂).symm.trans hcomp)
  have hτ : 2 * (s₁ - s₂) = τ := geodesicLine_injective 1 (by
    simpa only [UpperHalfPlane.pslMk_smul, ← geodesicLine_one_eq_dilation_smul_I] using
      congrArg (fun x : PSL(2, ℝ) ↦ x • UpperHalfPlane.I) hd)
  rw [← hs₁, ← hs₂, dist_geodesicLine, ← hτ, abs_mul, abs_two, mul_div_cancel_left₀ _ two_ne_zero]

end Ultraparallel

/-! ### 3. Non-Separating Pairwise Ultraparallel Triples -/

section InwardTriples

/-- Three oriented geodesics form an *inward triple* if each has both ideal endpoints of the other
two geodesics strictly on its left ideal arc. -/
def AreInwardTriple (g₀ g₁ g₂ : PSL(2, ℝ)) : Prop :=
  EndpointsInLeft g₀ g₁ ∧ EndpointsInLeft g₀ g₂ ∧ EndpointsInLeft g₁ g₀ ∧
  EndpointsInLeft g₁ g₂ ∧ EndpointsInLeft g₂ g₀ ∧ EndpointsInLeft g₂ g₁

/-- Unfolding lemma for `AreInwardTriple`. -/
theorem areInwardTriple_def (g₀ g₁ g₂ : PSL(2, ℝ)) :
    AreInwardTriple g₀ g₁ g₂ ↔
      EndpointsInLeft g₀ g₁ ∧ EndpointsInLeft g₀ g₂ ∧ EndpointsInLeft g₁ g₀ ∧
      EndpointsInLeft g₁ g₂ ∧ EndpointsInLeft g₂ g₀ ∧ EndpointsInLeft g₂ g₁ := Iff.rfl

/-- `AreInwardTriple` is invariant under the left action of `PSL(2, ℝ)`. -/
@[simp]
theorem areInwardTriple_mul_left (h g₀ g₁ g₂ : PSL(2, ℝ)) :
    AreInwardTriple (h * g₀) (h * g₁) (h * g₂) ↔ AreInwardTriple g₀ g₁ g₂ := by
  simp only [areInwardTriple_def, endpointsInLeft_mul_left]

/-- Three (unoriented) geodesics form a *non-separating pairwise ultraparallel triple* if they can
be oriented into an inward triple. -/
def AreNonSeparatingTriple (g₀ g₁ g₂ : PSL(2, ℝ)) : Prop :=
  ∃ h₀ h₁ h₂ : PSL(2, ℝ), Set.range (geodesicLine h₀) = Set.range (geodesicLine g₀) ∧
    Set.range (geodesicLine h₁) = Set.range (geodesicLine g₁) ∧
    Set.range (geodesicLine h₂) = Set.range (geodesicLine g₂) ∧ AreInwardTriple h₀ h₁ h₂

/-- Unfolding lemma for `AreNonSeparatingTriple`. -/
theorem areNonSeparatingTriple_def (g₀ g₁ g₂ : PSL(2, ℝ)) :
    AreNonSeparatingTriple g₀ g₁ g₂ ↔
      ∃ h₀ h₁ h₂ : PSL(2, ℝ), Set.range (geodesicLine h₀) = Set.range (geodesicLine g₀) ∧
        Set.range (geodesicLine h₁) = Set.range (geodesicLine g₁) ∧
        Set.range (geodesicLine h₂) = Set.range (geodesicLine g₂) ∧
        AreInwardTriple h₀ h₁ h₂ := Iff.rfl

/-- Three oriented geodesics form a *counterclockwise inward triple* if some `h ∈ PSL(2, ℝ)` sends
`g₀` to `pslS` and sends the endpoints of `g₁`, `g₂` to `0 < a₁ < b₁ < a₂ < b₂`. -/
def IsCCWInwardTriple (g₀ g₁ g₂ : PSL(2, ℝ)) : Prop :=
  ∃ (h : PSL(2, ℝ)) (a₁ b₁ a₂ b₂ : ℝ), 0 < a₁ ∧ a₁ < b₁ ∧ b₁ < a₂ ∧ a₂ < b₂ ∧ h * g₀ = pslS ∧
    (h * g₁) • ((0 : ℝ) : OnePoint ℝ) = (a₁ : OnePoint ℝ) ∧
    (h * g₁) • (∞ : OnePoint ℝ) = (b₁ : OnePoint ℝ) ∧
    (h * g₂) • ((0 : ℝ) : OnePoint ℝ) = (a₂ : OnePoint ℝ) ∧
    (h * g₂) • (∞ : OnePoint ℝ) = (b₂ : OnePoint ℝ)

/-- Unfolding lemma for `IsCCWInwardTriple`. -/
theorem isCCWInwardTriple_def (g₀ g₁ g₂ : PSL(2, ℝ)) :
    IsCCWInwardTriple g₀ g₁ g₂ ↔
      ∃ (h : PSL(2, ℝ)) (a₁ b₁ a₂ b₂ : ℝ), 0 < a₁ ∧ a₁ < b₁ ∧ b₁ < a₂ ∧ a₂ < b₂ ∧ h * g₀ = pslS ∧
        (h * g₁) • ((0 : ℝ) : OnePoint ℝ) = (a₁ : OnePoint ℝ) ∧
        (h * g₁) • (∞ : OnePoint ℝ) = (b₁ : OnePoint ℝ) ∧
        (h * g₂) • ((0 : ℝ) : OnePoint ℝ) = (a₂ : OnePoint ℝ) ∧
        (h * g₂) • (∞ : OnePoint ℝ) = (b₂ : OnePoint ℝ) := Iff.rfl

/-- `IsCCWInwardTriple` is invariant under the left action of `PSL(2, ℝ)`. -/
@[simp]
theorem isCCWInwardTriple_mul_left (k g₀ g₁ g₂ : PSL(2, ℝ)) :
    IsCCWInwardTriple (k * g₀) (k * g₁) (k * g₂) ↔ IsCCWInwardTriple g₀ g₁ g₂ := by
  have fwd : ∀ a b₀ b₁ b₂, IsCCWInwardTriple b₀ b₁ b₂ →
      IsCCWInwardTriple (a * b₀) (a * b₁) (a * b₂) :=
    fun a _ _ _ ⟨h, a₁, b₁, a₂, b₂, h1, h2, h3, h4, hg0, hg10, hg1i, hg20, hg2i⟩ ↦
      ⟨h * a⁻¹, a₁, b₁, a₂, b₂, h1, h2, h3, h4, by simp [mul_assoc, hg0],
        by simp [mul_assoc, hg10], by simp [mul_assoc, hg1i],
        by simp [mul_assoc, hg20], by simp [mul_assoc, hg2i]⟩
  exact ⟨fun H ↦ by simpa [inv_mul_cancel_left] using fwd k⁻¹ _ _ _ H, fwd k g₀ g₁ g₂⟩

/-- Every counterclockwise inward triple is an inward triple. -/
theorem IsCCWInwardTriple.areInwardTriple {g₀ g₁ g₂ : PSL(2, ℝ)}
    (h : IsCCWInwardTriple g₀ g₁ g₂) : AreInwardTriple g₀ g₁ g₂ := by
  obtain ⟨u, a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁a₂, hab₂, hg0, hg10, hg1i, hg20, hg2i⟩ := h
  rw [← areInwardTriple_mul_left u, hg0]
  have hp := fun {x : ℝ} (hx : 0 < x) {ξ : OnePoint ℝ} (hξ : ξ = x) ↦
    (mem_boundaryLeftHalfPlane_pslS_iff ξ).2 ⟨x, hx, hξ⟩
  have hcl := fun {g : PSL(2, ℝ)} {e₀ e₁ x : ℝ} (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀)
      (h₁ : g • (∞ : OnePoint ℝ) = e₁) (he : e₀ < e₁) (hx : 0 < (x - e₀) * (x - e₁)) ↦
    (coe_mem_boundaryLeftHalfPlane_of_endpoints h₀ h₁ he).2 hx
  refine ⟨⟨hp ha₁ hg10, hp (ha₁.trans hab₁) hg1i⟩, ⟨hp (by linarith) hg20, hp (by linarith) hg2i⟩,
    ⟨by rw [pslS_smul_zero]; exact (infty_mem_boundaryLeftHalfPlane_iff hg10 hg1i).2 hab₁,
      by rw [pslS_smul_infty]; exact hcl hg10 hg1i hab₁ (by nlinarith)⟩,
    ⟨hg20 ▸ hcl hg10 hg1i hab₁ (by nlinarith), hg2i ▸ hcl hg10 hg1i hab₁ (by nlinarith)⟩,
    ⟨by rw [pslS_smul_zero]; exact (infty_mem_boundaryLeftHalfPlane_iff hg20 hg2i).2 hab₂,
      by rw [pslS_smul_infty]; exact hcl hg20 hg2i hab₂ (by nlinarith)⟩,
    ⟨hg10 ▸ hcl hg20 hg2i hab₂ (by nlinarith), hg1i ▸ hcl hg20 hg2i hab₂ (by nlinarith)⟩⟩

/-- The first two geodesics of a counterclockwise inward triple are ultraparallel. -/
theorem IsCCWInwardTriple.areUltraparallel_01 {g₀ g₁ g₂ : PSL(2, ℝ)}
    (h : IsCCWInwardTriple g₀ g₁ g₂) : AreUltraparallel g₀ g₁ := Or.inl h.areInwardTriple.1

/-- The second and third geodesics of a counterclockwise inward triple are ultraparallel. -/
theorem IsCCWInwardTriple.areUltraparallel_12 {g₀ g₁ g₂ : PSL(2, ℝ)}
    (h : IsCCWInwardTriple g₀ g₁ g₂) : AreUltraparallel g₁ g₂ := Or.inl h.areInwardTriple.2.2.2.1

/-- The third and first geodesics of a counterclockwise inward triple are ultraparallel. -/
theorem IsCCWInwardTriple.areUltraparallel_20 {g₀ g₁ g₂ : PSL(2, ℝ)}
    (h : IsCCWInwardTriple g₀ g₁ g₂) : AreUltraparallel g₂ g₀ := Or.inl h.areInwardTriple.2.2.2.2.1

/-- **Orientation dichotomy**: every inward triple `(g₀, g₁, g₂)` is counterclockwise either as
`(g₀, g₁, g₂)` or as `(g₀, g₂, g₁)`. -/
theorem AreInwardTriple.isCCWInwardTriple_or_swap {g₀ g₁ g₂ : PSL(2, ℝ)}
    (h : AreInwardTriple g₀ g₁ g₂) :
    IsCCWInwardTriple g₀ g₁ g₂ ∨ IsCCWInwardTriple g₀ g₂ g₁ := by
  let u := pslS * g₀⁻¹; have hu0 : u * g₀ = pslS := by simp [u, mul_assoc]
  have hu : AreInwardTriple pslS (u * g₁) (u * g₂) := by
    rw [← hu0]; exact (areInwardTriple_mul_left u g₀ g₁ g₂).2 h
  obtain ⟨a₁, ha₁, hg10⟩ := (mem_boundaryLeftHalfPlane_pslS_iff _).1 hu.1.1
  obtain ⟨b₁, _, hg1i⟩ := (mem_boundaryLeftHalfPlane_pslS_iff _).1 hu.1.2
  obtain ⟨a₂, ha₂, hg20⟩ := (mem_boundaryLeftHalfPlane_pslS_iff _).1 hu.2.1.1
  obtain ⟨b₂, _, hg2i⟩ := (mem_boundaryLeftHalfPlane_pslS_iff _).1 hu.2.1.2
  have hab₁ : a₁ < b₁ := (infty_mem_boundaryLeftHalfPlane_iff hg10 hg1i).1
    (by simpa only [pslS_smul_zero] using hu.2.2.1.1)
  have hab₂ : a₂ < b₂ := (infty_mem_boundaryLeftHalfPlane_iff hg20 hg2i).1
    (by simpa only [pslS_smul_zero] using hu.2.2.2.2.1.1)
  have h12a := (coe_mem_boundaryLeftHalfPlane_of_endpoints hg10 hg1i hab₁).1 (hg20 ▸ hu.2.2.2.1.1)
  have h12b := (coe_mem_boundaryLeftHalfPlane_of_endpoints hg10 hg1i hab₁).1 (hg2i ▸ hu.2.2.2.1.2)
  have h21a := (coe_mem_boundaryLeftHalfPlane_of_endpoints hg20 hg2i hab₂).1 (hg10 ▸ hu.2.2.2.2.2.1)
  rcases lt_or_ge b₁ a₂ with hlt | hge
  · exact Or.inl ⟨u, a₁, b₁, a₂, b₂, ha₁, hab₁, hlt, hab₂, hu0, hg10, hg1i, hg20, hg2i⟩
  · have : a₂ < a₁ := by nlinarith
    have hb₂_lt_a₁ : b₂ < a₁ := by by_contra hle; push Not at hle; nlinarith
    exact Or.inr ⟨u, a₂, b₂, a₁, b₁, ha₂, hab₂, hb₂_lt_a₁, hab₁, hu0, hg20, hg2i, hg10, hg1i⟩

/-- **Cyclic invariance**: if `(g₀, g₁, g₂)` is a counterclockwise inward triple, so is
`(g₁, g₂, g₀)`. -/
theorem IsCCWInwardTriple.rotate {g₀ g₁ g₂ : PSL(2, ℝ)}
    (h : IsCCWInwardTriple g₀ g₁ g₂) : IsCCWInwardTriple g₁ g₂ g₀ := by
  obtain ⟨u, a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁a₂, hab₂, hg0, hg10, hg1i, hg20, hg2i⟩ := h
  set d := √(b₁ - a₁); have hd_pos : 0 < d := Real.sqrt_pos.2 (sub_pos.2 hab₁)
  let A : SL(2, ℝ) := ⟨!![1 / d, -b₁ / d; 1 / d, -a₁ / d], by
    rw [Matrix.det_fin_two_of]
    have hd2 := Real.mul_self_sqrt (sub_pos.2 hab₁).le
    have hne : d ≠ 0 := hd_pos.ne'; field_simp; linarith [hd2]⟩
  have hA_coe : ∀ x : ℝ, x ≠ a₁ →
      (↑A : PSL(2, ℝ)) • (x : OnePoint ℝ) = (((x - b₁) / (x - a₁) : ℝ) : OnePoint ℝ) := by
    intro x hx; have hne : d ≠ 0 := hd_pos.ne'
    have hden : 1 / d * x + -a₁ / d ≠ 0 := by
      rw [show 1 / d * x + -a₁ / d = (x - a₁) / d by ring]; exact div_ne_zero (sub_ne_zero.2 hx) hne
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    change (if 1 / d * x + -a₁ / d = 0 then ∞ else (((1 / d * x + -b₁ / d) /
      (1 / d * x + -a₁ / d) : ℝ) : OnePoint ℝ)) = _
    rw [ite_eq_right_iff.2 (fun h0 ↦ absurd h0 hden), OnePoint.coe_eq_coe,
      div_eq_div_iff hden (sub_ne_zero.2 hx)]; field_simp [hne]; ring
  have hA_a₁ : (↑A : PSL(2, ℝ)) • (a₁ : OnePoint ℝ) = ∞ := by
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_infty_iff]; change 1 / d * a₁ + -a₁ / d = 0; ring
  have hA_inf : (↑A : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ) := by
    have hne : (1 / d : ℝ) ≠ 0 := div_ne_zero one_ne_zero hd_pos.ne'
    rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
    change (if (1 / d : ℝ) = 0 then ∞ else (((1 / d) / (1 / d) : ℝ) : OnePoint ℝ)) = _
    rw [ite_eq_right_iff.2 (fun h0 ↦ absurd h0 hne), div_self hne]
  obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq
    (g := pslS) (g' := (↑A : PSL(2, ℝ)) * (u * g₁))
    (by rw [pslS_smul_zero, mul_smul, hg10, hA_a₁])
    (by rw [pslS_smul_infty, mul_smul, hg1i, hA_coe b₁ hab₁.ne', sub_self, zero_div])
  let k : PSL(2, ℝ) := ↑(dilation s) * (↑A : PSL(2, ℝ)) * u
  have hk1 : k * g₁ = pslS := by
    rw [show k * g₁ = ↑(dilation s) * ((↑A : PSL(2, ℝ)) * (u * g₁)) by dsimp only [k]; group,
      hs, pslS_mul_dilation, ← mul_assoc, ← pslMk_mul, ← dilation_add, add_neg_cancel,
      dilation_zero, QuotientGroup.mk_one, one_mul]
  let e := Real.exp s; have he_pos : 0 < e := Real.exp_pos s
  exact ⟨k, e * ((a₂ - b₁) / (a₂ - a₁)), e * ((b₂ - b₁) / (b₂ - a₁)), e * 1, e * (b₁ / a₁),
    mul_pos he_pos (div_pos (sub_pos.2 hb₁a₂) (by linarith)),
    mul_lt_mul_of_pos_left ((div_lt_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith)) he_pos,
    mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).2 (by linarith)) he_pos,
    mul_lt_mul_of_pos_left ((one_lt_div ha₁).2 hab₁) he_pos, hk1,
    by simp only [k, mul_assoc, mul_smul, hg20, hA_coe a₂ (by linarith), dilation_smul_coe]; rfl,
    by simp only [k, mul_assoc, mul_smul, hg2i, hA_coe b₂ (by linarith), dilation_smul_coe]; rfl,
    by simp only [k, mul_assoc, mul_smul, hg0, pslS_smul_zero, hA_inf, dilation_smul_coe]; rfl,
    by simp only [k, mul_assoc, mul_smul, hg0, pslS_smul_infty, hA_coe 0 ha₁.ne, zero_sub,
      neg_div_neg_eq, dilation_smul_coe]; rfl⟩

end InwardTriples
end TauCeti.UpperHalfPlane
