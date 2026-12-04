module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange

import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Antiunitary Invariance, Mazur–Ulam Linearity, and Support Calculus for Numerical-Radius Isometries

This module establishes the foundational invariance, real-linearity, and directional-derivative
support-function steps for surjective numerical-radius isometries on the algebra `H →L[ℂ] H` of
bounded linear operators on a complex inner product space `H`:

1. **Antiunitary conjugation invariance**: conjugating an operator `A : H →L[ℂ] H` by an
   antiunitary equivalence `V : H ≃ₗᵢ⋆[ℂ] H` conjugates `A.numericalRange` and preserves
   `A.numericalRadius`.
2. **Mazur–Ulam real-linearity**: equipping `H →L[ℂ] H` with the numerical-radius norm promotes any
   surjection `Ψ` with `Ψ 0 = 0` preserving numerical-radius distance to an `ℝ`-linear equivalence
   `ContinuousLinearMap.realLinearEquivOfNumericalRadiusDistEq`.
3. **Directional derivatives and normalization**: asymptotic expansion of `w(B + t • P_x) - t` and
   `w(t • 1 + A) - t` as `t → +∞` pins down `Ψ 1 = μ • 1` and `Ψ (I • 1) = ±(I * μ) • 1` for a
   unimodular scalar `μ : ℂ`, and proves that any normalized (`Ψ 1 = 1`, `Ψ (I • 1) = I • 1`)
   surjective `ℝ`-linear numerical-radius isometry is `ℂ`-linear and preserves adjoints and
   positivity.

## Main declarations

- `ContinuousLinearMap.inner_antilinearIsometryEquiv_map_map`:
  an antiunitary `V : H ≃ₗᵢ⋆[ℂ] H` conjugates the inner product (`⟪V x, V y⟫_ℂ = ⟪y, x⟫_ℂ`).
- `ContinuousLinearMap.numericalRange_antilinearIsometryEquiv_conj`:
  `(V ∘ A ∘ V⁻¹).numericalRange = star '' A.numericalRange`.
- `ContinuousLinearMap.numericalRadius_antilinearIsometryEquiv_conj`:
  `(V ∘ A ∘ V⁻¹).numericalRadius = A.numericalRadius`.
- `ContinuousLinearMap.realLinearEquivOfNumericalRadiusDistEq`:
  Mazur–Ulam `ℝ`-linear equivalence induced by a surjective numerical-radius distance isometry
  fixing `0`, with `@[simp]` evaluation lemma
  `ContinuousLinearMap.realLinearEquivOfNumericalRadiusDistEq_apply`.
- `ContinuousLinearMap.eq_smul_one_and_map_I_smul_one_of_numericalRadius_eq`:
  a surjective `ℝ`-linear numerical-radius isometry sends `1` to `μ • 1` and `I • 1` to
  `±(I * μ) • 1` with `‖μ‖ = 1`.
- `ContinuousLinearMap.map_smul_and_adjoint_and_isPositive_of_normalized`:
  a normalized surjective `ℝ`-linear numerical-radius isometry is `ℂ`-linear and preserves
  adjoints and positive operators.
-/

public section

open scoped InnerProductSpace ComplexConjugate Topology
open Filter
open InnerProductSpace (rankOne rankOne_apply)

namespace ContinuousLinearMap

/-! ### Antiunitary Conjugation Invariance -/

section AntiunitaryInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two bounded operators on a complex inner product space with the same quadratic form on the unit
sphere are equal. -/
lemma eq_of_inner_apply_self_eq {A B : H →L[ℂ] H}
    (h : ∀ x : H, ‖x‖ = 1 → ⟪x, A x⟫_ℂ = ⟪x, B x⟫_ℂ) : A = B := by
  rw [← sub_eq_zero, ← numericalRadius_eq_zero_iff]
  refine le_antisymm ((numericalRadius_le_iff le_rfl).mpr fun x hx ↦ ?_) (numericalRadius_nonneg _)
  rw [sub_apply, inner_sub_right, h x hx, sub_self, norm_zero]

/-- Any norm-preserving conjugate-linear map on a complex inner product space conjugates the inner
product: `⟪f x, f y⟫_ℂ = ⟪y, x⟫_ℂ`. -/
lemma inner_antilinear_eq_of_norm_eq (f : H →ₛₗ[starRingEnd ℂ] H)
    (hf : ∀ x : H, ‖f x‖ = ‖x‖) (x y : H) : ⟪f x, f y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have hpol := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (f x) (f y)
  have hpol' := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) y x
  simp only [RCLike.I_to_complex] at hpol hpol'
  have h1 : ‖f x + f y‖ = ‖y + x‖ := by rw [← map_add, hf, add_comm]
  have h2 : ‖f x - f y‖ = ‖y - x‖ := by rw [← map_sub, hf, norm_sub_rev]
  have h3 : ‖f x - Complex.I • f y‖ = ‖y - Complex.I • x‖ := by
    rw [show f x - Complex.I • f y = f (x + Complex.I • y) by
        rw [map_add, map_smulₛₗ, Complex.conj_I, neg_smul, sub_eq_add_neg], hf,
      show x + Complex.I • y = Complex.I • (y - Complex.I • x) by
        rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm],
      norm_smul, Complex.norm_I, one_mul]
  have h4 : ‖f x + Complex.I • f y‖ = ‖y + Complex.I • x‖ := by
    rw [show f x + Complex.I • f y = f (x - Complex.I • y) by
        rw [map_sub, map_smulₛₗ, Complex.conj_I, neg_smul, sub_neg_eq_add], hf,
      show x - Complex.I • y = (-Complex.I) • (y + Complex.I • x) by
        rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul,
          add_comm, sub_eq_add_neg],
      norm_smul, norm_neg, Complex.norm_I, one_mul]
  rw [hpol, hpol', h1, h2, h3, h4]

/-- An antiunitary `V : H ≃ₗᵢ⋆[ℂ] H` conjugates the inner product: `⟪V x, V y⟫_ℂ = ⟪y, x⟫_ℂ`. -/
lemma inner_antilinearIsometryEquiv_map_map (V : H ≃ₗᵢ⋆[ℂ] H) (x y : H) :
    ⟪V x, V y⟫_ℂ = ⟪y, x⟫_ℂ :=
  inner_antilinear_eq_of_norm_eq V.toLinearEquiv.toLinearMap V.norm_map x y

/-- Conjugating `A : H →L[ℂ] H` by an antiunitary `V : H ≃ₗᵢ⋆[ℂ] H` conjugates the numerical
range: `(V ∘ A ∘ V⁻¹).numericalRange = star '' A.numericalRange`. -/
lemma numericalRange_antilinearIsometryEquiv_conj (V : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) :
    ((V : H →L⋆[ℂ] H).comp (A.comp (V.symm : H →L⋆[ℂ] H))).numericalRange =
      star '' A.numericalRange := by
  ext z
  simp only [mem_numericalRange_iff, comp_apply, LinearIsometryEquiv.coe_coe'', Set.mem_image]
  refine ⟨fun ⟨x, hx, hz⟩ ↦ ⟨⟪V.symm x, A (V.symm x)⟫_ℂ,
      ⟨V.symm x, (V.symm.norm_map x).trans hx, rfl⟩, ?_⟩,
    fun ⟨_, ⟨y, hy, rfl⟩, hz⟩ ↦ ⟨V y, (V.norm_map y).trans hy, ?_⟩⟩
  · rw [← hz, ← V.apply_symm_apply x, inner_antilinearIsometryEquiv_map_map, V.symm_apply_apply,
      RCLike.star_def, inner_conj_symm]
  · rw [← hz, V.symm_apply_apply, inner_antilinearIsometryEquiv_map_map, RCLike.star_def,
      inner_conj_symm]

/-- Conjugating `A : H →L[ℂ] H` by an antiunitary `V : H ≃ₗᵢ⋆[ℂ] H` preserves `numericalRadius`. -/
lemma numericalRadius_antilinearIsometryEquiv_conj (V : H ≃ₗᵢ⋆[ℂ] H)
    (A : H →L[ℂ] H) :
    ((V : H →L⋆[ℂ] H).comp (A.comp (V.symm : H →L⋆[ℂ] H))).numericalRadius = A.numericalRadius := by
  rw [numericalRadius_def, numericalRange_antilinearIsometryEquiv_conj, Set.image_image]
  simp only [norm_star, ← numericalRadius_def]

end AntiunitaryInvariance

/-! ### Step 1: Mazur–Ulam Linearity via the Numerical-Radius Norm -/

section MazurUlam

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
/-- Private type synonym equipping `H →L[ℂ] H` with the numerical-radius norm. -/
private structure WithNumRadius where
  val : H →L[ℂ] H

variable (H) in
private def WithNumRadius.equiv : WithNumRadius H ≃ (H →L[ℂ] H) :=
  ⟨WithNumRadius.val, WithNumRadius.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : AddCommGroup (WithNumRadius H) := (WithNumRadius.equiv H).addCommGroup

private noncomputable instance : Module ℝ (WithNumRadius H) :=
  ({ toEquiv := WithNumRadius.equiv H, map_add' := fun _ _ ↦ rfl } :
    WithNumRadius H ≃+ (H →L[ℂ] H)).module ℝ

private noncomputable instance : Norm (WithNumRadius H) := ⟨fun x ↦ x.val.numericalRadius⟩

private lemma WithNumRadius.normedSpaceCore : NormedSpace.Core ℝ (WithNumRadius H) where
  norm_nonneg x := x.val.numericalRadius_nonneg
  norm_eq_zero_iff x := by
    change x.val.numericalRadius = 0 ↔ x = 0; rw [numericalRadius_eq_zero_iff]
    exact ⟨fun h ↦ by cases x; cases h; rfl, fun h ↦ by rw [h]; rfl⟩
  norm_smul r x := by
    change ((r : ℂ) • x.val).numericalRadius = ‖r‖ * x.val.numericalRadius
    rw [numericalRadius_smul, Complex.norm_real]
  norm_triangle x y := numericalRadius_add_le x.val y.val

private noncomputable instance : NormedAddCommGroup (WithNumRadius H) :=
  NormedAddCommGroup.ofCore WithNumRadius.normedSpaceCore

private noncomputable instance : NormedSpace ℝ (WithNumRadius H) :=
  NormedSpace.ofCore WithNumRadius.normedSpaceCore

private lemma exists_realLinearEquiv_aux
    (Ψ : (H →L[ℂ] H) → (H →L[ℂ] H)) (h0 : Ψ 0 = 0) (hsurj : Function.Surjective Ψ)
    (hdist : ∀ A B, (Ψ A - Ψ B).numericalRadius = (A - B).numericalRadius) :
    (∀ A B, Ψ (A + B) = Ψ A + Ψ B) ∧ (∀ (r : ℝ) A, Ψ (r • A) = r • Ψ A) ∧
      Function.Bijective Ψ := by
  have hiso : Isometry (fun x : WithNumRadius H ↦ WithNumRadius.mk (Ψ x.val)) :=
    Isometry.of_dist_eq fun x y ↦ by rw [dist_eq_norm, dist_eq_norm]; exact hdist x.val y.val
  have hbij : Function.Bijective (fun x : WithNumRadius H ↦ WithNumRadius.mk (Ψ x.val)) :=
    ⟨hiso.injective, fun ⟨B⟩ ↦ let ⟨A, hA⟩ := hsurj B; ⟨⟨A⟩, congrArg WithNumRadius.mk hA⟩⟩
  let eIso : WithNumRadius H ≃ᵢ WithNumRadius H :=
    { Equiv.ofBijective _ hbij with isometry_toFun := hiso }
  let eLin : WithNumRadius H ≃ₗᵢ[ℝ] WithNumRadius H :=
    eIso.toRealLinearIsometryEquivOfMapZero (by change WithNumRadius.mk (Ψ 0) = ⟨0⟩; rw [h0])
  exact ⟨fun A B ↦ congrArg WithNumRadius.val (eLin.map_add ⟨A⟩ ⟨B⟩),
    fun r A ↦ congrArg WithNumRadius.val (eLin.map_smul r ⟨A⟩),
    ⟨fun A B hAB ↦ congrArg WithNumRadius.val (hbij.1 (congrArg WithNumRadius.mk hAB)), hsurj⟩⟩

/-- Mazur–Ulam promotion: any surjective map `Ψ : (H →L[ℂ] H) → (H →L[ℂ] H)` fixing `0` and
preserving the numerical-radius distance `(Ψ A - Ψ B).numericalRadius = (A - B).numericalRadius`
is an `ℝ`-linear equivalence. -/
noncomputable def realLinearEquivOfNumericalRadiusDistEq
    (Ψ : (H →L[ℂ] H) → (H →L[ℂ] H)) (h0 : Ψ 0 = 0) (hsurj : Function.Surjective Ψ)
    (hdist : ∀ A B, (Ψ A - Ψ B).numericalRadius = (A - B).numericalRadius) :
    (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H) :=
  LinearEquiv.ofBijective
    { toFun := Ψ
      map_add' := (exists_realLinearEquiv_aux Ψ h0 hsurj hdist).1
      map_smul' := (exists_realLinearEquiv_aux Ψ h0 hsurj hdist).2.1 }
    (exists_realLinearEquiv_aux Ψ h0 hsurj hdist).2.2

@[simp, grind =] lemma realLinearEquivOfNumericalRadiusDistEq_apply
    (Ψ : (H →L[ℂ] H) → (H →L[ℂ] H)) (h0 : Ψ 0 = 0) (hsurj : Function.Surjective Ψ)
    (hdist : ∀ A B, (Ψ A - Ψ B).numericalRadius = (A - B).numericalRadius) (A : H →L[ℂ] H) :
    realLinearEquivOfNumericalRadiusDistEq Ψ h0 hsurj hdist A = Ψ A := by rfl

lemma realLinearEquivOfNumericalRadiusDistEq_def
    (Ψ : (H →L[ℂ] H) → (H →L[ℂ] H)) (h0 : Ψ 0 = 0) (hsurj : Function.Surjective Ψ)
    (hdist : ∀ A B, (Ψ A - Ψ B).numericalRadius = (A - B).numericalRadius) :
    ⇑(realLinearEquivOfNumericalRadiusDistEq Ψ h0 hsurj hdist) = Ψ := by rfl

end MazurUlam

/-! ### Step 2: Directional Derivative of `numericalRadius` and `Ψ 1`, `Ψ (i • 1)` -/

section Step2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Decompose complex scalar multiplication into real and imaginary `ℝ`-scalar parts. -/
private lemma complex_smul_eq_re_im (c : ℂ) (A : H →L[ℂ] H) :
    c • A = c.re • A + c.im • (Complex.I • A) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul]; rfl

/-- Key quadratic bound for the numerical radius of `B + t • P_x` for `t ≥ 4 * ‖B‖`. -/
private lemma numericalRadius_add_rankOne_bounds {x : H} (hx : ‖x‖ = 1) (B : H →L[ℂ] H)
    {t : ℝ} (ht : 4 * ‖B‖ ≤ t) (ht_pos : 0 < t) :
    ‖(t : ℂ) + ⟪x, B x⟫_ℂ‖ ≤ (B + (t : ℂ) • rankOne ℂ x x).numericalRadius ∧
      (B + (t : ℂ) • rankOne ℂ x x).numericalRadius ≤
        ‖(t : ℂ) + ⟪x, B x⟫_ℂ‖ + 2 * ‖B‖ ^ 2 / t := by
  set a : ℂ := ⟪x, B x⟫_ℂ; set M : ℝ := ‖B‖; set T : H →L[ℂ] H := B + (t : ℂ) • rankOne ℂ x x
  have hx_inner : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
  have hinner_le : ∀ u v : H, ‖⟪u, B v⟫_ℂ‖ ≤ M * ‖u‖ * ‖v‖ := fun u v ↦
    (norm_inner_le_norm u (B v)).trans (by
      calc ‖u‖ * ‖B v‖ ≤ ‖u‖ * (M * ‖v‖) := by gcongr; exact B.le_opNorm v
        _ = M * ‖u‖ * ‖v‖ := by ring)
  refine ⟨?_, ?_⟩
  · have hq := T.norm_inner_apply_self_le_numericalRadius x
    rwa [hx, one_pow, mul_one, show ⟪x, T x⟫_ℂ = (t : ℂ) + a by
      simp only [T, add_apply, smul_apply, rankOne_apply, hx_inner, one_smul, inner_add_right,
        inner_smul_right, mul_one, a]; ring] at hq
  have hta_lower : t - M ≤ ‖(t : ℂ) + a‖ := by
    have ha_le : ‖a‖ ≤ M := by simpa [a, hx] using hinner_le x x
    have h1 := norm_sub_norm_le (t : ℂ) (-a)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos] at h1
    linarith
  rw [numericalRadius_le_iff (by positivity)]; intro z hz
  set α : ℂ := ⟪x, z⟫_ℂ; set y : H := z - α • x; set s : ℝ := ‖y‖
  have hz_eq : z = α • x + y := by simp [y]
  have hpyth : ‖α‖ ^ 2 + s ^ 2 = 1 := by
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • x) y
      (by rw [inner_smul_left, inner_sub_right, inner_smul_right, hx_inner, mul_one, sub_self,
        mul_zero])
    simp only [← sq, ← hz_eq, hz, one_pow, norm_smul, hx, mul_one] at hsq; exact hsq.symm
  have hα_le : ‖α‖ ≤ 1 := by nlinarith [sq_nonneg s, norm_nonneg α]
  have hdecomp : ⟪z, T z⟫_ℂ = ((‖α‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) + a) +
      (conj α) * ⟪x, B y⟫_ℂ + α * ⟪y, B x⟫_ℂ + ⟪y, B y⟫_ℂ := by
    have hzP : ⟪z, (t : ℂ) • rankOne ℂ x x z⟫_ℂ = ((‖α‖ ^ 2 : ℝ) : ℂ) * (t : ℂ) := by
      rw [rankOne_apply, inner_smul_right, inner_smul_right, ← inner_conj_symm z x]
      change (t : ℂ) * (α * conj α) = ((‖α‖ ^ 2 : ℝ) : ℂ) * (t : ℂ)
      rw [Complex.mul_conj', Complex.ofReal_pow, mul_comm]
    have hzB : ⟪z, B z⟫_ℂ =
        ((‖α‖ ^ 2 : ℝ) : ℂ) * a + (conj α) * ⟪x, B y⟫_ℂ + α * ⟪y, B x⟫_ℂ + ⟪y, B y⟫_ℂ := by
      conv_lhs => rw [hz_eq]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, a]
      have hmul : α * (conj α * ⟪x, B x⟫_ℂ) = ((‖α‖ ^ 2 : ℝ) : ℂ) * ⟪x, B x⟫_ℂ := by
        rw [← mul_assoc, Complex.mul_conj', Complex.ofReal_pow]
      linear_combination hmul
    rw [show ⟪z, T z⟫_ℂ = ⟪z, B z⟫_ℂ + ⟪z, (t : ℂ) • rankOne ℂ x x z⟫_ℂ by
      rw [show T z = B z + (t : ℂ) • rankOne ℂ x x z from rfl, inner_add_right], hzB, hzP]; ring
  have h1 : ‖(conj α) * ⟪x, B y⟫_ℂ‖ ≤ M * s := by
    rw [norm_mul, RCLike.norm_conj]
    calc ‖α‖ * ‖⟪x, B y⟫_ℂ‖ ≤ 1 * (M * ‖x‖ * ‖y‖) := by gcongr; exact hinner_le x y
      _ = M * s := by rw [hx]; ring
  have h2 : ‖α * ⟪y, B x⟫_ℂ‖ ≤ M * s := by
    rw [norm_mul]
    calc ‖α‖ * ‖⟪y, B x⟫_ℂ‖ ≤ 1 * (M * ‖y‖ * ‖x‖) := by gcongr; exact hinner_le y x
      _ = M * s := by rw [hx]; ring
  have h3 : ‖⟪y, B y⟫_ℂ‖ ≤ M * s ^ 2 := by simpa [sq, mul_assoc] using hinner_le y y
  have htri : ‖⟪z, T z⟫_ℂ‖ ≤ (1 - s ^ 2) * ‖(t : ℂ) + a‖ + 2 * M * s + M * s ^ 2 := by
    rw [hdecomp]
    have h0 : ‖((‖α‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) + a)‖ = (1 - s ^ 2) * ‖(t : ℂ) + a‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖α‖)]
      congr 1; linarith
    linarith [norm_add_le
      (((‖α‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) + a) + (conj α) * ⟪x, B y⟫_ℂ + α * ⟪y, B x⟫_ℂ) ⟪y, B y⟫_ℂ,
      norm_add_le (((‖α‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) + a) + (conj α) * ⟪x, B y⟫_ℂ) (α * ⟪y, B x⟫_ℂ),
      norm_add_le (((‖α‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) + a)) ((conj α) * ⟪x, B y⟫_ℂ)]
  have h_aux : 2 * M * s - (t / 2) * s ^ 2 ≤ 2 * M ^ 2 / t := by
    rw [le_div_iff₀ ht_pos]; nlinarith [sq_nonneg (t * s - 2 * M)]
  linarith [mul_le_mul_of_nonneg_right (show t / 2 ≤ ‖(t : ℂ) + a‖ - M by linarith) (sq_nonneg s)]

/-- Asymptotics `‖t + a‖ - t → a.re` as `t → +∞`. -/
private lemma tendsto_norm_add_sub_self (a : ℂ) :
    Tendsto (fun t : ℝ ↦ ‖(t : ℂ) + a‖ - t) atTop (𝓝 a.re) := by
  have h_id : ∀ᶠ t : ℝ in atTop,
      ‖(t : ℂ) + a‖ - t = (2 * a.re + ‖a‖ ^ 2 / t) / (‖(1 : ℂ) + (t⁻¹ : ℂ) * a‖ + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht_ne : t ≠ 0 := ht.ne'
    have hnorm : ‖(t : ℂ) + a‖ = t * ‖(1 : ℂ) + (t⁻¹ : ℂ) * a‖ := by
      rw [show (t : ℂ) + a = (t : ℂ) * ((1 : ℂ) + (t⁻¹ : ℂ) * a) by
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne; field_simp [htC],
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hsq : ‖(t : ℂ) + a‖ ^ 2 = t ^ 2 + 2 * t * a.re + ‖a‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_ofReal, Complex.sq_norm]
      simp [Complex.mul_re]; ring
    have h1 : ‖(t : ℂ) + a‖ - t = (2 * t * a.re + ‖a‖ ^ 2) / (‖(t : ℂ) + a‖ + t) := by
      rw [eq_div_iff (show (0 : ℝ) < ‖(t : ℂ) + a‖ + t by positivity).ne']; nlinarith
    rw [h1, hnorm]; field_simp [ht_ne]
  rw [tendsto_congr' h_id]
  have hinv : Tendsto (fun t : ℝ ↦ (t⁻¹ : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have h1 : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa [Complex.ofReal_inv] using h1
  have hnum : Tendsto (fun t : ℝ ↦ 2 * a.re + ‖a‖ ^ 2 / t) atTop (𝓝 (2 * a.re + 0)) :=
    (tendsto_const_nhds (x := 2 * a.re)).add
      ((tendsto_const_nhds (x := ‖a‖ ^ 2)).div_atTop tendsto_id)
  have hden_in : Tendsto (fun t : ℝ ↦ (1 : ℂ) + (t⁻¹ : ℂ) * a) atTop (𝓝 ((1 : ℂ) + 0 * a)) :=
    tendsto_const_nhds.add (hinv.mul tendsto_const_nhds)
  have hden : Tendsto (fun t : ℝ ↦ ‖(1 : ℂ) + (t⁻¹ : ℂ) * a‖ + 1) atTop (𝓝 (1 + 1)) := by
    simpa using hden_in.norm.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hq := hnum.div hden (by norm_num)
  rwa [show (2 * a.re + 0) / (1 + 1) = a.re by ring] at hq

/-- Directional derivative of `numericalRadius` along a rank-one projection `P_x`:
`lim_{t → +∞} (w(B + t P_x) - t) = Re ⟪x, B x⟫_ℂ`. -/
private lemma tendsto_numericalRadius_add_rankOne_sub {x : H} (hx : ‖x‖ = 1) (B : H →L[ℂ] H) :
    Tendsto (fun t : ℝ ↦ (B + (t : ℂ) • rankOne ℂ x x).numericalRadius - t)
      atTop (𝓝 (⟪x, B x⟫_ℂ).re) := by
  have hb : ∀ᶠ t : ℝ in atTop,
      ‖(t : ℂ) + ⟪x, B x⟫_ℂ‖ - t ≤ (B + (t : ℂ) • rankOne ℂ x x).numericalRadius - t ∧
      (B + (t : ℂ) • rankOne ℂ x x).numericalRadius - t ≤
        (‖(t : ℂ) + ⟪x, B x⟫_ℂ‖ - t) + 2 * ‖B‖ ^ 2 / t := by
    filter_upwards [eventually_ge_atTop (max (4 * ‖B‖) 1)] with t ht
    have h := numericalRadius_add_rankOne_bounds hx B (le_trans (le_max_left _ _) ht)
      (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht))
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have htend_hi := (tendsto_norm_add_sub_self ⟪x, B x⟫_ℂ).add
    ((tendsto_const_nhds (x := 2 * ‖B‖ ^ 2)).div_atTop tendsto_id)
  rw [add_zero] at htend_hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_norm_add_sub_self _) htend_hi
    (hb.mono fun _ h ↦ h.1) (hb.mono fun _ h ↦ h.2)

/-- For any operator `C` on a nontrivial Hilbert space and `ε > 0`, there is a unit scalar `ζ`
with `w(ζ • 1 + C) > 1 + w(C) - ε`. -/
private lemma exists_unit_smul_one_add_numericalRadius_ge [Nontrivial H] (C : H →L[ℂ] H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ 1 + C.numericalRadius - ε < (ζ • (1 : H →L[ℂ] H) + C).numericalRadius := by
  obtain ⟨r, ⟨z, hz, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
    (C.numericalRange_nonempty.image norm) (sub_lt_self C.numericalRadius hε)
  obtain ⟨y, hy, rfl⟩ := mem_numericalRange_iff.mp hz
  set α : ℂ := ⟪y, C y⟫_ℂ; set ζ : ℂ := if α = 0 then 1 else α / (‖α‖ : ℂ)
  have hζ : ‖ζ‖ = 1 := by
    by_cases hα : α = 0
    · simp [ζ, hα]
    · simp [ζ, hα, Complex.norm_real]
  have hsum_norm : ‖ζ + α‖ = 1 + ‖α‖ := by
    by_cases hα : α = 0
    · simp [ζ, hα]
    · have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
      have hα_ne : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      rw [show ζ + α = (((1 + ‖α‖ : ℝ) : ℂ) / (‖α‖ : ℂ)) * α by
        simp only [ζ, hα, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_one]; field_simp [hα_ne],
        norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (by linarith), abs_of_pos hα_pos,
        div_mul_cancel₀ _ hα_pos.ne']
  have hle := (ζ • (1 : H →L[ℂ] H) + C).norm_inner_apply_self_le_numericalRadius y
  rw [hy, one_pow, mul_one, show ⟪y, (ζ • (1 : H →L[ℂ] H) + C) y⟫_ℂ = ζ + α by
    rw [add_apply, smul_apply, one_def, id_apply, inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hy]; norm_num; rfl, hsum_norm] at hle
  exact ⟨ζ, hζ, by linarith⟩

/-- Any unit `ξ : ℂ` with `‖1 + ξ‖ ^ 2 = 2` equals `I` or `-I`. -/
private lemma eq_I_or_neg_I_of_norm_one_add_sq {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    (hadd : ‖(1 : ℂ) + ξ‖ ^ 2 = 2) : ξ = Complex.I ∨ ξ = -Complex.I := by
  have hξ_sq : ξ.re ^ 2 + ξ.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hξ; rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
  have hξ_re : ξ.re = 0 := by
    have hexp : ‖(1 : ℂ) + ξ‖ ^ 2 = 1 + 2 * ξ.re + (ξ.re ^ 2 + ξ.im ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hadd, hξ_sq] at hexp; linarith
  rcases sq_eq_one_iff.mp (show ξ.im ^ 2 = 1 by rw [hξ_re] at hξ_sq; linarith) with h1 | h1
  · exact Or.inl (Complex.ext (by simpa using hξ_re) (by simpa using h1))
  · exact Or.inr (Complex.ext (by simpa using hξ_re) (by simpa using h1))

/-- An `ℝ`-linear contraction `L : ℂ →ₗ[ℝ] ℂ` attaining `Re(conj ω * L ζ) ≥ 1` on the unit circle
for every unit `ω` satisfies `‖L 1‖ = 1` and `‖L I‖ = 1`. -/
private lemma realLinear_complex_norm_eq_of_support (L : ℂ →ₗ[ℝ] ℂ)
    (hL : ∀ z : ℂ, ‖L z‖ ≤ ‖z‖)
    (hreach : ∀ ω : ℂ, ‖ω‖ = 1 → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ 1 ≤ (conj ω * L ζ).re) :
    ‖L 1‖ = 1 ∧ ‖L Complex.I‖ = 1 := by
  have hunit_surj : ∀ ω : ℂ, ‖ω‖ = 1 → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ L ζ = ω := fun ω hω ↦ by
    obtain ⟨ζ, hζ, hre⟩ := hreach ω hω
    have hmul_le : ‖conj ω * L ζ‖ ≤ 1 := by
      rw [norm_mul, RCLike.norm_conj, hω, one_mul]; exact (hL ζ).trans hζ.le
    have hre_eq : (conj ω * L ζ).re = 1 := le_antisymm ((Complex.re_le_norm _).trans hmul_le) hre
    have him_eq : (conj ω * L ζ).im = 0 := by
      have h1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hmul_le
      rw [Complex.sq_norm, Complex.normSq_apply, hre_eq] at h1
      nlinarith [sq_nonneg (conj ω * L ζ).im]
    have hprod : conj ω * L ζ = 1 := Complex.ext hre_eq him_eq
    have hω_mul : ω * conj ω = 1 := by rw [Complex.mul_conj', hω, Complex.ofReal_one, one_pow]
    exact ⟨ζ, hζ, by linear_combination ω * hprod - L ζ * hω_mul⟩
  obtain ⟨u, hu, hLu⟩ := hunit_surj 1 (by simp)
  obtain ⟨v, hv, hLv⟩ := hunit_surj Complex.I (by simp)
  have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; norm_num at hu
  have hpar := parallelogram_law_with_norm ℝ u v; rw [hu, hv] at hpar
  have huv_add : 2 ≤ ‖u + v‖ ^ 2 := by
    have h1 := hL (u + v); rw [map_add, hLu, hLv] at h1
    have h2 : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg (u + v), norm_nonneg ((1 : ℂ) + Complex.I)]
  have huv_sub : 2 ≤ ‖u - v‖ ^ 2 := by
    have h1 := hL (u - v); rw [map_sub, hLu, hLv] at h1
    have h2 : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg (u - v), norm_nonneg ((1 : ℂ) - Complex.I)]
  have hvu : v = Complex.I * u ∨ v = -(Complex.I * u) := by
    have hvu_add : ‖(1 : ℂ) + v / u‖ ^ 2 = 2 := by
      have h1 : ‖u + v‖ ^ 2 = 2 := by linarith
      rwa [show u + v = u * (1 + v / u) by field_simp [hu_ne], norm_mul, hu, one_mul] at h1
    rcases eq_I_or_neg_I_of_norm_one_add_sq (by simp [hv, hu]) hvu_add with h | h
    · left; rw [← div_mul_cancel₀ v hu_ne, h]
    · right; rw [← div_mul_cancel₀ v hu_ne, h, neg_mul]
  have hL_iso : ∀ z : ℂ, ‖L z‖ = ‖z‖ := fun z ↦ by
    set w : ℂ := z * conj u
    have hcu : conj u * u = 1 := by rw [Complex.conj_mul', hu, Complex.ofReal_one, one_pow]
    have hzw : z = w.re • u + w.im • (Complex.I * u) := by
      have h1 : (w.re : ℂ) * u + (w.im : ℂ) * (Complex.I * u) = w * u := by
        rw [← mul_assoc, ← add_mul, Complex.re_add_im]
      simpa [Complex.real_smul, w, mul_assoc, hcu] using h1.symm
    have hLw_norm : ‖L z‖ ^ 2 = ‖w‖ ^ 2 := by
      rcases hvu with hv' | hv'
      · rw [hzw, ← hv', map_add, map_smul, map_smul, hLu, hLv, Complex.real_smul,
          Complex.real_smul, mul_one, Complex.re_add_im]
      · have hneg : w.im • (Complex.I * u) = (-w.im) • v := by rw [hv', neg_smul, smul_neg, neg_neg]
        rw [hzw, hneg, map_add, map_smul, map_smul, hLu, hLv, Complex.real_smul, Complex.real_smul,
          mul_one, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
        simp [Complex.mul_re, Complex.mul_im]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (hLw_norm.trans (by rw [norm_mul, RCLike.norm_conj, hu, mul_one]))
  exact ⟨by simpa using hL_iso 1, by simpa using hL_iso Complex.I⟩

/-- If `T.numericalRange ⊆ Metric.sphere 0 1` on a nontrivial complex inner product space, then
`T` is a unimodular scalar multiple of `1`. -/
private lemma eq_smul_one_of_numericalRange_subset_sphere [Nontrivial H] (T : H →L[ℂ] H)
    (hsub : ∀ z ∈ T.numericalRange, ‖z‖ = 1) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ T = μ • (1 : H →L[ℂ] H) := by
  obtain ⟨μ, hμ⟩ := T.numericalRange_nonempty; have hμ_norm : ‖μ‖ = 1 := hsub μ hμ
  have huniq : ∀ z ∈ T.numericalRange, z = μ := fun z hz ↦ by
    have hmid : ‖(1 / 2 : ℝ) • z + (1 / 2 : ℝ) • μ‖ = 1 :=
      hsub _ (T.convex_numericalRange hz hμ (by norm_num) (by norm_num) (by norm_num))
    have hsum : ‖z + μ‖ = 2 := by
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)] at hmid; linarith
    have hpar := parallelogram_law_with_norm ℝ z μ; rw [hsum, hsub z hz, hμ_norm] at hpar
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
  refine ⟨μ, hμ_norm, eq_of_inner_apply_self_eq fun x hx ↦ ?_⟩
  rw [smul_apply, one_def, id_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
  simpa using huniq _ (T.inner_apply_self_mem_numericalRange hx)

/-- A surjective `ℝ`-linear numerical-radius isometry `Ψ` on a nontrivial complex inner product
space sends `1` to `μ • 1` and `I • 1` to `±(I * μ) • 1` with `‖μ‖ = 1`. -/
theorem eq_smul_one_and_map_I_smul_one_of_numericalRadius_eq [Nontrivial H]
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hw : ∀ A, (Ψ A).numericalRadius = A.numericalRadius) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ Ψ 1 = μ • (1 : H →L[ℂ] H) ∧
      (Ψ (Complex.I • (1 : H →L[ℂ] H)) = (Complex.I * μ) • (1 : H →L[ℂ] H) ∨
       Ψ (Complex.I • (1 : H →L[ℂ] H)) = (-(Complex.I * μ)) • (1 : H →L[ℂ] H)) := by
  set V : H →L[ℂ] H := Ψ 1; set W : H →L[ℂ] H := Ψ (Complex.I • (1 : H →L[ℂ] H))
  have hΨ_scalar : ∀ z : ℂ, Ψ (z • (1 : H →L[ℂ] H)) = z.re • V + z.im • W := fun z ↦ by
    rw [complex_smul_eq_re_im, map_add, map_smul, map_smul]
  have hΨ_norm : ∀ z : ℂ, (z.re • V + z.im • W).numericalRadius = ‖z‖ := fun z ↦ by
    rw [← hΨ_scalar z, hw, numericalRadius_smul, numericalRadius_one, mul_one]
  have hLx_unit : ∀ x : H, ‖x‖ = 1 → ‖⟪x, V x⟫_ℂ‖ = 1 ∧ ‖⟪x, W x⟫_ℂ‖ = 1 := fun x hx ↦ by
    let L : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun z ↦ ⟪x, (z.re • V + z.im • W) x⟫_ℂ
        map_add' := fun z₁ z₂ ↦ by
          simp only [Complex.add_re, Complex.add_im, add_smul, add_apply, inner_add_right]; ring
        map_smul' := fun r z ↦ by
          rw [show (r • z).re = r * z.re by simp [Complex.real_smul],
            show (r • z).im = r * z.im by simp [Complex.real_smul], mul_smul, mul_smul, ← smul_add,
            smul_apply, show r • (z.re • V + z.im • W) x = (r : ℂ) • (z.re • V + z.im • W) x
              from rfl, inner_smul_right, RingHom.id_apply, Complex.real_smul] }
    have hL_le : ∀ z : ℂ, ‖L z‖ ≤ ‖z‖ := fun z ↦ by
      have h1 := (z.re • V + z.im • W).norm_inner_apply_self_le_numericalRadius x
      rwa [hx, one_pow, mul_one, hΨ_norm z] at h1
    have hreach : ∀ ω : ℂ, ‖ω‖ = 1 → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ 1 ≤ (conj ω * L ζ).re := fun ω hω ↦ by
      set P : H →L[ℂ] H := rankOne ℂ x x
      have hP_rad : (ω • P).numericalRadius = 1 := by
        rw [numericalRadius_smul, hω, one_mul, numericalRadius_rankOne, hx,
          inner_self_eq_norm_sq_to_K, hx]; norm_num
      have hseq : ∀ n : ℕ, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ 1 + (n : ℝ) - ((n : ℝ) + 1)⁻¹ <
          (Ψ (ζ • (1 : H →L[ℂ] H)) + ((n : ℝ) : ℂ) • (ω • P)).numericalRadius := fun n ↦ by
        set C : H →L[ℂ] H := Ψ.symm (((n : ℝ) : ℂ) • (ω • P))
        have hC_rad : C.numericalRadius = (n : ℝ) := by
          have h1 := hw C
          rw [Ψ.apply_symm_apply, numericalRadius_smul, hP_rad, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at h1; exact h1.symm
        obtain ⟨ζ, hζ, hgt⟩ := exists_unit_smul_one_add_numericalRadius_ge C
          (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
        exact ⟨ζ, hζ, by
          rwa [← hw (ζ • (1 : H →L[ℂ] H) + C), map_add, Ψ.apply_symm_apply, hC_rad] at hgt⟩
      choose ζ hζ_norm hζ_gt using hseq
      obtain ⟨ζ₀, hζ₀_mem, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
        (fun n ↦ by rw [Metric.mem_sphere, dist_zero_right]; exact hζ_norm n)
      refine ⟨ζ₀, by rwa [Metric.mem_sphere, dist_zero_right] at hζ₀_mem, ?_⟩
      have hω_inv : conj ω * ω = 1 := by rw [Complex.conj_mul', hω, Complex.ofReal_one, one_pow]
      have hlim_val : Tendsto (fun k : ℕ ↦
            (Ψ (ζ₀ • (1 : H →L[ℂ] H)) + (((φ k : ℕ) : ℝ) : ℂ) • (ω • P)).numericalRadius -
              (φ k : ℝ)) atTop (𝓝 (conj ω * L ζ₀).re) := by
        have hrew : ∀ k : ℕ,
            (Ψ (ζ₀ • (1 : H →L[ℂ] H)) + (((φ k : ℕ) : ℝ) : ℂ) • (ω • P)).numericalRadius -
              (φ k : ℝ) = ((conj ω • Ψ (ζ₀ • (1 : H →L[ℂ] H))) +
                (((φ k : ℕ) : ℝ) : ℂ) • P).numericalRadius - (φ k : ℝ) := fun k ↦ by
          have h1 := numericalRadius_smul (conj ω)
            (Ψ (ζ₀ • (1 : H →L[ℂ] H)) + (((φ k : ℕ) : ℝ) : ℂ) • (ω • P))
          rw [RCLike.norm_conj, hω, one_mul, smul_add, smul_smul, smul_smul, mul_comm (conj ω),
            mul_assoc, hω_inv, mul_one] at h1; rw [h1]
        simp_rw [hrew]
        have htend := (tendsto_numericalRadius_add_rankOne_sub hx
          (conj ω • Ψ (ζ₀ • (1 : H →L[ℂ] H)))).comp
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        rwa [show ⟪x, (conj ω • Ψ (ζ₀ • (1 : H →L[ℂ] H))) x⟫_ℂ = conj ω * L ζ₀ by
          simp only [smul_apply, inner_smul_right, hΨ_scalar, L, LinearMap.coe_mk,
            AddHom.coe_mk]] at htend
      have hlow_le : ∀ k : ℕ, 1 - ((φ k : ℝ) + 1)⁻¹ - ‖ζ (φ k) - ζ₀‖ ≤
            (Ψ (ζ₀ • (1 : H →L[ℂ] H)) + (((φ k : ℕ) : ℝ) : ℂ) • (ω • P)).numericalRadius -
              (φ k : ℝ) := fun k ↦ by
        have htri := numericalRadius_add_le
          (Ψ (ζ₀ • (1 : H →L[ℂ] H)) + (((φ k : ℕ) : ℝ) : ℂ) • (ω • P))
          (Ψ ((ζ (φ k) - ζ₀) • (1 : H →L[ℂ] H)))
        rw [show Ψ (ζ₀ • (1 : H →L[ℂ] H)) + (((φ k : ℕ) : ℝ) : ℂ) • (ω • P) +
              Ψ ((ζ (φ k) - ζ₀) • (1 : H →L[ℂ] H)) =
            Ψ (ζ (φ k) • (1 : H →L[ℂ] H)) + (((φ k : ℕ) : ℝ) : ℂ) • (ω • P) by
          rw [add_right_comm, ← map_add, ← add_smul, add_sub_cancel],
          hw, numericalRadius_smul, numericalRadius_one, mul_one] at htri
        linarith [hζ_gt (φ k)]
      have hlow_tend : Tendsto (fun k : ℕ ↦ 1 - ((φ k : ℝ) + 1)⁻¹ - ‖ζ (φ k) - ζ₀‖)
          atTop (𝓝 (1 - 0 - 0)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add
            (tendsto_const_nhds (x := (1 : ℝ)))))).sub
          (by simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hφ_tend)
      rw [sub_zero, sub_zero] at hlow_tend
      exact le_of_tendsto_of_tendsto hlow_tend hlim_val (Eventually.of_forall hlow_le)
    have ⟨h1, h2⟩ := realLinear_complex_norm_eq_of_support L hL_le hreach
    exact ⟨by simpa [L] using h1, by simpa [L] using h2⟩
  obtain ⟨μ, hμ_norm, hV⟩ := eq_smul_one_of_numericalRange_subset_sphere V fun z hz ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz; exact (hLx_unit x hx).1
  obtain ⟨ν, hν_norm, hW⟩ := eq_smul_one_of_numericalRange_subset_sphere W fun z hz ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz; exact (hLx_unit x hx).2
  have hsum : ‖μ + ν‖ ^ 2 = 2 := by
    have h1 := hΨ_norm (1 + Complex.I)
    simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.add_im,
      Complex.one_im, Complex.I_im, zero_add, one_smul] at h1
    rw [hV, hW, ← add_smul, numericalRadius_smul, numericalRadius_one, mul_one] at h1
    rw [h1, Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hμ_ne : μ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hμ_norm; norm_num at hμ_norm
  have hξ_add : ‖(1 : ℂ) + ν / μ‖ ^ 2 = 2 := by
    rwa [show μ + ν = μ * (1 + ν / μ) by field_simp [hμ_ne], norm_mul, hμ_norm, one_mul] at hsum
  refine ⟨μ, hμ_norm, hV, ?_⟩
  rcases eq_I_or_neg_I_of_norm_one_add_sq (by simp [hν_norm, hμ_norm]) hξ_add with h | h
  · left; rw [hW, ← div_mul_cancel₀ ν hμ_ne, h]
  · right; rw [hW, ← div_mul_cancel₀ ν hμ_ne, h, neg_mul]

end Step2

/-! ### Step 3: Support Function, `ℂ`-Linearity, Adjoint- and Order-Preservation -/

section Step3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For any operator `A` on a nontrivial complex inner product space,
`lim_{t → +∞} (w(t • 1 + A) - t) = sSup (Complex.re '' W(A))`. -/
private lemma tendsto_numericalRadius_smul_one_add_sub [Nontrivial H] (A : H →L[ℂ] H) :
    Tendsto (fun t : ℝ ↦ ((t : ℂ) • (1 : H →L[ℂ] H) + A).numericalRadius - t)
      atTop (𝓝 (sSup (Complex.re '' A.numericalRange))) := by
  set M : ℝ := ‖A‖; set s : ℝ := sSup (Complex.re '' A.numericalRange)
  have hne : (Complex.re '' A.numericalRange).Nonempty := A.numericalRange_nonempty.image Complex.re
  have hbdd : BddAbove (Complex.re '' A.numericalRange) :=
    ⟨M, fun _ ⟨z, hz, hre⟩ ↦
      hre ▸ (Complex.re_le_norm z).trans (norm_le_opNorm_of_mem_numericalRange hz)⟩
  have hlo : ∀ᶠ t : ℝ in atTop, s ≤ ((t : ℂ) • (1 : H →L[ℂ] H) + A).numericalRadius - t := by
    filter_upwards [eventually_gt_atTop M] with t _
    refine csSup_le hne fun _ ⟨z, hz, hre⟩ ↦ ?_
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    have hq := ((t : ℂ) • (1 : H →L[ℂ] H) + A).norm_inner_apply_self_le_numericalRadius x
    rw [hx, one_pow, mul_one, show ⟪x, ((t : ℂ) • (1 : H →L[ℂ] H) + A) x⟫_ℂ =
      (t : ℂ) + ⟪x, A x⟫_ℂ by
        rw [add_apply, smul_apply, one_def, id_apply, inner_add_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hx]; norm_num] at hq
    have hre' : t + (⟪x, A x⟫_ℂ).re ≤ ‖(t : ℂ) + ⟪x, A x⟫_ℂ‖ := by
      simpa using Complex.re_le_norm ((t : ℂ) + ⟪x, A x⟫_ℂ)
    rw [← hre]; linarith
  have hhi : ∀ᶠ t : ℝ in atTop,
      ((t : ℂ) • (1 : H →L[ℂ] H) + A).numericalRadius - t ≤ s + M ^ 2 / t := by
    filter_upwards [eventually_gt_atTop (max (2 * M) 1)] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht.le)
    have htM : 2 * M < t := lt_of_le_of_lt (le_max_left _ _) ht
    have hs_ge : -M ≤ s := by
      obtain ⟨z, hz⟩ := A.numericalRange_nonempty
      exact (show -M ≤ z.re by
        linarith [Complex.abs_re_le_norm z, neg_abs_le z.re,
          norm_le_opNorm_of_mem_numericalRange hz]).trans (le_csSup hbdd ⟨z, hz, rfl⟩)
    have hts_nonneg : 0 ≤ t + s + M ^ 2 / t := by
      have : 0 ≤ t + s := by linarith
      positivity
    suffices ((t : ℂ) • (1 : H →L[ℂ] H) + A).numericalRadius ≤ t + s + M ^ 2 / t by linarith
    rw [numericalRadius_le_iff hts_nonneg]; intro x hx
    rw [show ⟪x, ((t : ℂ) • (1 : H →L[ℂ] H) + A) x⟫_ℂ = (t : ℂ) + ⟪x, A x⟫_ℂ by
      rw [add_apply, smul_apply, one_def, id_apply, inner_add_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hx]; norm_num]
    set z : ℂ := ⟪x, A x⟫_ℂ
    have hzM : ‖z‖ ≤ M :=
      norm_le_opNorm_of_mem_numericalRange (A.inner_apply_self_mem_numericalRange hx)
    have hz_re : z.re ≤ s := le_csSup hbdd ⟨z, A.inner_apply_self_mem_numericalRange hx, rfl⟩
    have hz_im : z.im ^ 2 ≤ M ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg z.im, Complex.abs_im_le_norm z])
        ((Complex.abs_im_le_norm z).trans hzM)
    refine (sq_le_sq₀ (norm_nonneg _) hts_nonneg).mp ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
    have htz : 0 ≤ t + z.re := by linarith [Complex.abs_re_le_norm z, neg_abs_le z.re]
    have h3 : M ^ 2 ≤ 2 * (t + s) * (M ^ 2 / t) := by
      have hmul : t * (M ^ 2 / t) = M ^ 2 := mul_div_cancel₀ _ ht_pos.ne'
      nlinarith [div_nonneg (sq_nonneg M) ht_pos.le]
    nlinarith [sq_nonneg (M ^ 2 / t)]
  have htend_hi := (tendsto_const_nhds (x := s)).add
    ((tendsto_const_nhds (x := M ^ 2)).div_atTop tendsto_id)
  rw [add_zero] at htend_hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := s)) htend_hi hlo hhi

/-- Support-function preservation for normalized numerical-radius isometries. -/
private lemma sSup_re_numericalRange_smul_eq [Nontrivial H]
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hw : ∀ A, (Ψ A).numericalRadius = A.numericalRadius)
    (h1 : Ψ 1 = 1) (hI : Ψ (Complex.I • (1 : H →L[ℂ] H)) = Complex.I • (1 : H →L[ℂ] H))
    (A : H →L[ℂ] H) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    sSup (Complex.re '' (ζ • Ψ A).numericalRange) =
      sSup (Complex.re '' (ζ • A).numericalRange) := by
  have hΨ_scalar : ∀ z : ℂ, Ψ (z • (1 : H →L[ℂ] H)) = z • (1 : H →L[ℂ] H) := fun z ↦ by
    rw [complex_smul_eq_re_im, map_add, map_smul, map_smul, h1, hI, ← complex_smul_eq_re_im]
  have hζ_inv : ζ * conj ζ = 1 := by rw [Complex.mul_conj', hζ, Complex.ofReal_one, one_pow]
  have hshift : ∀ (B : H →L[ℂ] H) (t : ℝ),
      ((t : ℂ) • (1 : H →L[ℂ] H) + ζ • B).numericalRadius =
        (((t : ℂ) * conj ζ) • (1 : H →L[ℂ] H) + B).numericalRadius := fun B t ↦ by
    rw [← show ζ • (((t : ℂ) * conj ζ) • (1 : H →L[ℂ] H) + B) =
        (t : ℂ) • (1 : H →L[ℂ] H) + ζ • B by
        rw [smul_add, smul_smul, mul_comm ζ ((t : ℂ) * conj ζ), mul_assoc, mul_comm (conj ζ),
          hζ_inv, mul_one], numericalRadius_smul, hζ, one_mul]
  have ht1 := tendsto_numericalRadius_smul_one_add_sub (ζ • Ψ A)
  have hfun_eq : ∀ t : ℝ, ((t : ℂ) • (1 : H →L[ℂ] H) + ζ • Ψ A).numericalRadius - t =
      ((t : ℂ) • (1 : H →L[ℂ] H) + ζ • A).numericalRadius - t := fun t ↦ by
    rw [hshift (Ψ A) t, hshift A t, ← hΨ_scalar ((t : ℂ) * conj ζ), ← map_add, hw, hΨ_scalar]
  simp_rw [hfun_eq] at ht1
  exact tendsto_nhds_unique ht1 (tendsto_numericalRadius_smul_one_add_sub (ζ • A))

/-- Half-space characterization via support function. -/
private lemma forall_re_mul_le_zero_iff_sSup_le_zero [Nontrivial H] (A : H →L[ℂ] H) (ζ : ℂ) :
    (∀ z ∈ A.numericalRange, (ζ * z).re ≤ 0) ↔
      sSup (Complex.re '' (ζ • A).numericalRange) ≤ 0 := by
  have hbdd : BddAbove (Complex.re '' (ζ • A).numericalRange) :=
    ⟨‖ζ • A‖, fun _ ⟨z, hz, hre⟩ ↦
      hre ▸ (Complex.re_le_norm z).trans (norm_le_opNorm_of_mem_numericalRange hz)⟩
  rw [csSup_le_iff hbdd ((ζ • A).numericalRange_nonempty.image Complex.re)]
  refine ⟨fun h _ ⟨w, hw, hre⟩ ↦ ?_,
    fun h z hz ↦ h _ ⟨ζ * z, by rw [numericalRange_smul]; exact ⟨z, hz, rfl⟩, rfl⟩⟩
  rw [numericalRange_smul] at hw; obtain ⟨z, hz, rfl⟩ := hw; exact hre ▸ h z hz

/-- Cartesian decomposition `A = G + I • K` with `G, K` self-adjoint. -/
lemma exists_isSelfAdjoint_cartesian_decomp [CompleteSpace H] (A : H →L[ℂ] H) :
    ∃ G K : H →L[ℂ] H, IsSelfAdjoint G ∧ IsSelfAdjoint K ∧
      A = G + Complex.I • K ∧ A.adjoint = G - Complex.I • K := by
  have hI_half : Complex.I * (-(2 : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ := by
    linear_combination -(2 : ℂ)⁻¹ * Complex.I_mul_I
  refine ⟨((2 : ℂ)⁻¹) • (A + A.adjoint), (-(2 : ℂ)⁻¹ * Complex.I) • (A - A.adjoint), ?_, ?_, ?_, ?_⟩
  · rw [IsSelfAdjoint, star_eq_adjoint, map_smulₛₗ, map_add, adjoint_adjoint]
    simp only [map_inv₀, map_ofNat, add_comm]
  · rw [IsSelfAdjoint, star_eq_adjoint, map_smulₛₗ, map_sub, adjoint_adjoint]
    simp only [map_mul, map_neg, map_inv₀, map_ofNat, Complex.conj_I, mul_neg]
    rw [← neg_sub A A.adjoint, smul_neg, ← neg_smul, neg_neg]
  · ext x; simp only [add_apply, smul_apply, sub_apply, smul_smul, hI_half, smul_add, smul_sub]
    module
  · ext x; simp only [sub_apply, add_apply, smul_apply, smul_smul, hI_half, smul_add, smul_sub]
    module

/-- A normalized surjective `ℝ`-linear numerical-radius isometry (`Ψ 1 = 1`, `Ψ (I • 1) = I • 1`)
on a nontrivial complex Hilbert space is `ℂ`-linear, preserves adjoints, and preserves positive
operators. -/
theorem map_smul_and_adjoint_and_isPositive_of_normalized [CompleteSpace H] [Nontrivial H]
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hw : ∀ A, (Ψ A).numericalRadius = A.numericalRadius)
    (h1 : Ψ 1 = 1) (hI : Ψ (Complex.I • (1 : H →L[ℂ] H)) = Complex.I • (1 : H →L[ℂ] H)) :
    (∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A) ∧
    (∀ A : H →L[ℂ] H, Ψ A.adjoint = (Ψ A).adjoint) ∧
    (∀ A : H →L[ℂ] H, (Ψ A).IsPositive ↔ A.IsPositive) := by
  have hhalf : ∀ (A : H →L[ℂ] H) (ζ : ℂ), ‖ζ‖ = 1 →
      ((∀ z ∈ (Ψ A).numericalRange, (ζ * z).re ≤ 0) ↔
       (∀ z ∈ A.numericalRange, (ζ * z).re ≤ 0)) := fun A ζ hζ ↦ by
    rw [forall_re_mul_le_zero_iff_sSup_le_zero, forall_re_mul_le_zero_iff_sSup_le_zero,
      sSup_re_numericalRange_smul_eq Ψ hw h1 hI A hζ]
  have hline : ∀ (A : H →L[ℂ] H) (ζ : ℂ), ‖ζ‖ = 1 →
      ((∀ z ∈ (Ψ A).numericalRange, (ζ * z).re = 0) ↔
       (∀ z ∈ A.numericalRange, (ζ * z).re = 0)) := fun A ζ hζ ↦ by
    have hp := hhalf A ζ hζ; have hn := hhalf A (-ζ) (by rw [norm_neg, hζ])
    simp only [neg_mul, Complex.neg_re] at hn
    exact ⟨fun h z hz ↦ by
        linarith [hp.mp (fun w hw ↦ (h w hw).le) z hz,
          hn.mp (fun w hw ↦ by linarith [h w hw]) z hz],
      fun h z hz ↦ by
        linarith [hp.mpr (fun w hw ↦ (h w hw).le) z hz,
          hn.mpr (fun w hw ↦ by linarith [h w hw]) z hz]⟩
  have hsa : ∀ A : H →L[ℂ] H, IsSelfAdjoint (Ψ A) ↔ IsSelfAdjoint A := fun A ↦ by
    rw [isSelfAdjoint_iff_im_eq_zero_on_numericalRange,
      isSelfAdjoint_iff_im_eq_zero_on_numericalRange]
    simpa [Complex.I_mul] using hline A Complex.I (by simp)
  have hpos : ∀ A : H →L[ℂ] H, (Ψ A).IsPositive ↔ A.IsPositive := fun A ↦ by
    rw [isPositive_iff_numericalRange, isPositive_iff_numericalRange]
    have hneg1 := hhalf A (-1) (by simp); simp only [neg_mul, one_mul, Complex.neg_re] at hneg1
    have him : (∀ z ∈ (Ψ A).numericalRange, z.im = 0) ↔ (∀ z ∈ A.numericalRange, z.im = 0) := by
      rw [← isSelfAdjoint_iff_im_eq_zero_on_numericalRange,
        ← isSelfAdjoint_iff_im_eq_zero_on_numericalRange]; exact hsa A
    exact ⟨fun h z hz ↦ ⟨him.mp (fun w hw ↦ (h w hw).1) z hz,
        by linarith [hneg1.mp (fun w hw ↦ by linarith [(h w hw).2]) z hz]⟩,
      fun h z hz ↦ ⟨him.mpr (fun w hw ↦ (h w hw).1) z hz,
        by linarith [hneg1.mpr (fun w hw ↦ by linarith [(h w hw).2]) z hz]⟩⟩
  have hI_sa : ∀ G : H →L[ℂ] H, IsSelfAdjoint G → Ψ (Complex.I • G) = Complex.I • Ψ G := by
    intro G hG
    have hΨIG_re : ∀ z ∈ (Ψ (Complex.I • G)).numericalRange, z.re = 0 := by
      simpa using (hline (Complex.I • G) 1 (by simp)).mpr fun z hz ↦ by
        rw [numericalRange_smul] at hz; obtain ⟨w, hw, rfl⟩ := hz
        simp [(isSelfAdjoint_iff_im_eq_zero_on_numericalRange G).mp hG w hw]
    set S : H →L[ℂ] H := (-Complex.I) • Ψ (Complex.I • G)
    have hS_sa : IsSelfAdjoint S := by
      rw [isSelfAdjoint_iff_im_eq_zero_on_numericalRange]
      intro z hz; rw [numericalRange_smul] at hz; obtain ⟨w, hw, rfl⟩ := hz; simp [hΨIG_re w hw]
    have hΨIG_eq : Ψ (Complex.I • G) = Complex.I • S := by simp [S, smul_smul]
    set ζ : ℂ := ((Real.sqrt 2)⁻¹ : ℝ) • ((1 : ℂ) - Complex.I)
    have hIζ_norm : ‖Complex.I * ζ‖ = 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, norm_smul, Real.norm_of_nonneg (by positivity),
        show ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 by
          rw [Complex.norm_def, Complex.normSq_apply]; norm_num,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    have hΨsum_im : ∀ z ∈ (Ψ (G + Complex.I • G)).numericalRange, ((Complex.I * ζ) * z).re = 0 :=
      (hline (G + Complex.I • G) (Complex.I * ζ) hIζ_norm).mpr fun z hz ↦ by
        obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
        have hx_im := (isSelfAdjoint_iff_im_eq_zero_on_numericalRange G).mp hG _
          (G.inner_apply_self_mem_numericalRange hx)
        rw [show ⟪x, (G + Complex.I • G) x⟫_ℂ = (1 + Complex.I) * ⟪x, G x⟫_ℂ by
          simp only [add_apply, smul_apply, inner_add_right, inner_smul_right]; ring, ← mul_assoc,
          show (Complex.I * ζ) * (1 + Complex.I) = (((2 * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I)
            by apply Complex.ext <;> simp [ζ, Complex.real_smul]; ring]
        simp [hx_im]
    have hS_eq : S = Ψ G := eq_of_inner_apply_self_eq fun x hx ↦ by
      have h1' := (isSelfAdjoint_iff_im_eq_zero_on_numericalRange (Ψ G)).mp ((hsa G).mpr hG) _
        ((Ψ G).inner_apply_self_mem_numericalRange hx)
      have h2' := (isSelfAdjoint_iff_im_eq_zero_on_numericalRange S).mp hS_sa _
        (S.inner_apply_self_mem_numericalRange hx)
      have h3' := hΨsum_im _ ((Ψ (G + Complex.I • G)).inner_apply_self_mem_numericalRange hx)
      rw [show ⟪x, Ψ (G + Complex.I • G) x⟫_ℂ = ⟪x, Ψ G x⟫_ℂ + Complex.I * ⟪x, S x⟫_ℂ by
        rw [map_add, hΨIG_eq, add_apply, smul_apply, inner_add_right, inner_smul_right]] at h3'
      simp only [ζ, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.add_im, h1', h2'] at h3'
      have hre_eq : (⟪x, S x⟫_ℂ).re = (⟪x, Ψ G x⟫_ℂ).re := by
        linarith [(mul_eq_zero.mp (show (Real.sqrt 2)⁻¹ *
          ((⟪x, Ψ G x⟫_ℂ).re - (⟪x, S x⟫_ℂ).re) = 0 by linarith)).resolve_left
          (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))]
      exact Complex.ext hre_eq (by rw [h1', h2'])
    rw [hΨIG_eq, hS_eq]
  have hΨ_I : ∀ A : H →L[ℂ] H, Ψ (Complex.I • A) = Complex.I • Ψ A := fun A ↦ by
    obtain ⟨G, K, hG_sa, hK_sa, hA_eq, _⟩ := exists_isSelfAdjoint_cartesian_decomp A
    rw [show Complex.I • A = -K + Complex.I • G by
      rw [hA_eq, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm],
      map_add, map_neg, hI_sa G hG_sa]
    conv_rhs => rw [hA_eq, map_add, hI_sa K hK_sa, smul_add, smul_smul, Complex.I_mul_I,
      neg_one_smul, add_comm]
  have hΨ_smul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A := fun c A ↦ by
    rw [complex_smul_eq_re_im, map_add, map_smul, map_smul, hΨ_I A, ← complex_smul_eq_re_im]
  refine ⟨hΨ_smul, fun A ↦ ?_, hpos⟩
  obtain ⟨G, K, hG_sa, hK_sa, hA_eq, hA_adj⟩ := exists_isSelfAdjoint_cartesian_decomp A
  rw [hA_adj, map_sub, hΨ_smul]
  conv_rhs => rw [hA_eq, map_add, hΨ_smul, map_add, map_smulₛₗ,
    ((hsa G).mpr hG_sa).adjoint_eq, ((hsa K).mpr hK_sa).adjoint_eq]
  simp [sub_eq_add_neg]

end Step3

end ContinuousLinearMap
