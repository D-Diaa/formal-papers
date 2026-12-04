/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Optimization.Conic.HermitianSLemma

/-!
# Beck–Eldar Semidefinite Characterization of Complex Chebyshev Centers

For two noisy continuous linear operator observations `‖R f - r‖ ≤ ε` and `‖S f - s‖ ≤ η` on a
complex Hilbert space `H`, this module formalizes Beck and Eldar's semidefinite program on
`(c, d, t) : ℝ × ℝ × ℝ`, proves attainment of a global SDP minimizer in arbitrary Hilbert
dimension, and — when `H` is finite-dimensional over `ℂ` — proves via the complex inhomogeneous
two-constraint $\mathcal{S}$-lemma that the affine-regularized estimator
`fStar = (cStar • R† R + dStar • S† S)⁻¹ (cStar • R† r + dStar • S† s)` is a Chebyshev center whose
squared worst-case radius equals the optimal SDP objective value. A `Fin 2` counterexample also
shows sharpness of the strictly positive pencil hypothesis.

## Main declarations

- `Optimization.beckEldarSDPObj`, `Optimization.beckEldarSDPObj_def`,
  `Optimization.beckEldarSDPObj_apply`: linear objective
  `(ε ^ 2 - ‖r‖ ^ 2) * c + (η ^ 2 - ‖s‖ ^ 2) * d + t`.
- `Optimization.beckEldarSDPFeasible`, `Optimization.beckEldarSDPFeasible_iff`: conic feasibility
  predicate combining `1 ≤ c • (R† ∘L R) + d • (S† ∘L S)` and `(H × ℂ)` block positivity.
- `Optimization.exists_isMinOn_beckEldarSDP`: existence of a global minimizer of the Beck–Eldar SDP
  on arbitrary complex Hilbert spaces under a strictly positive pencil and Slater strict
  feasibility.
- `Optimization.beckEldar_chebyshev_opt`: Chebyshev center optimality and exact squared minimax
  radius for any optimal Beck–Eldar SDP triple on a finite-dimensional complex Hilbert space.
- `Optimization.beckEldar_minimax_sdp`: combined minimax SDP duality identity.
- `Optimization.exists_beckEldar_pos_sharpness_fin_two`: sharpness of the strictly positive pencil
  hypothesis `hPos` on `EuclideanSpace ℂ (Fin 2)`.
-/

public section

open scoped ComplexConjugate ComplexOrder InnerProduct InnerProductSpace

namespace Optimization

/-! ### Beck–Eldar Complex Chebyshev Center Semidefinite Program -/

section BeckEldar

/-- Linear objective `(ε ^ 2 - ‖r‖ ^ 2) * c + (η ^ 2 - ‖s‖ ^ 2) * d + t` of the Beck–Eldar
semidefinite program evaluated at `p = (c, d, t)`. -/
def beckEldarSDPObj {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [NormedAddCommGroup K₂]
    (r : K₁) (s : K₂) (ε η : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (ε ^ 2 - ‖r‖ ^ 2) * p.1 + (η ^ 2 - ‖s‖ ^ 2) * p.2.1 + p.2.2

/-- Unapplied expansion of `Optimization.beckEldarSDPObj`. -/
lemma beckEldarSDPObj_def {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [NormedAddCommGroup K₂]
    (r : K₁) (s : K₂) (ε η : ℝ) : beckEldarSDPObj r s ε η =
      fun p ↦ (ε ^ 2 - ‖r‖ ^ 2) * p.1 + (η ^ 2 - ‖s‖ ^ 2) * p.2.1 + p.2.2 := by rfl

@[simp, grind =] lemma beckEldarSDPObj_apply {K₁ K₂ : Type*} [NormedAddCommGroup K₁]
    [NormedAddCommGroup K₂] (r : K₁) (s : K₂) (ε η : ℝ) (p : ℝ × ℝ × ℝ) :
    beckEldarSDPObj r s ε η p =
      (ε ^ 2 - ‖r‖ ^ 2) * p.1 + (η ^ 2 - ‖s‖ ^ 2) * p.2.1 + p.2.2 := by rfl

private lemma sSup_norm_sub_nonneg_sq {H : Type*} [NormedAddCommGroup H] {C : Set H}
    (hne : C.Nonempty) (hbdd : BddAbove ((fun f ↦ ‖f‖) '' C)) (g : H) :
    let μ := sSup ((fun f ↦ ‖f - g‖) '' C)
    0 ≤ μ ∧ BddAbove ((fun f ↦ ‖f - g‖) '' C) ∧ (∀ f ∈ C, ‖f - g‖ ^ 2 ≤ μ ^ 2) := by
  obtain ⟨f₀, hf₀⟩ := hne; obtain ⟨M, hM⟩ := hbdd
  have hbdd1 : BddAbove ((fun f ↦ ‖f - g‖) '' C) :=
    ⟨M + ‖g‖, by rintro _ ⟨f, hf, rfl⟩; linarith [norm_sub_le f g, hM ⟨f, hf, rfl⟩]⟩
  exact ⟨(norm_nonneg (f₀ - g)).trans (le_csSup hbdd1 ⟨f₀, hf₀, rfl⟩), hbdd1,
    fun f hf ↦ pow_le_pow_left₀ (norm_nonneg _) (le_csSup hbdd1 ⟨f, hf, rfl⟩) 2⟩

private lemma nonneg_of_forall_hermQuad_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    {v : H} {γ : ℝ} (h : ∀ f : H, 0 ≤ hermQuad P v γ f) : (0 : H →L[ℂ] H) ≤ P := by
  refine ContinuousLinearMap.le_def.mpr (by
    rw [sub_zero]; refine ContinuousLinearMap.isPositive_def'.mpr ⟨hP, fun u ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm]; by_contra! ha
    let a := (⟪u, P u⟫_ℂ).re; let b := -2 * (⟪v, u⟫_ℂ).re; let r := max 1 ((|b| + |γ| + 1) / (-a))
    have hquad := h ((r : ℂ) • u)
    simp only [hermQuad_apply, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.re_ofReal_mul] at hquad
    have hneg_a : 0 < -a := neg_pos.mpr ha
    have hr : 1 ≤ r := le_max_left _ _
    have hmul : |b| + |γ| + 1 ≤ r * (-a) := by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 ((|b| + |γ| + 1) / (-a))) hneg_a.le
      rwa [div_mul_cancel₀ _ hneg_a.ne'] at this
    have hbound : r ^ 2 * a ≤ r * a := mul_le_mul_of_nonpos_right (by nlinarith) ha.le
    nlinarith [neg_abs_le b, neg_abs_le γ, le_abs_self b, le_abs_self γ])

private lemma isSelfAdjoint_ofReal_smul_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    IsSelfAdjoint ((c : ℂ) • A) := by
  rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hA.star_eq]

private lemma isStrictlyPositive_of_one_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : (1 : H →L[ℂ] H) ≤ A) :
    IsStrictlyPositive A := by
  have hpos := ContinuousLinearMap.le_def.mp hA
  refine ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr ⟨by
      simpa only [sub_add_cancel] using hpos.isSelfAdjoint.add (IsSelfAdjoint.one (H →L[ℂ] H)),
    1, zero_lt_one, fun x ↦ ?_⟩
  have hx := hpos.re_inner_nonneg_right x
  rw [FunLike.coe_sub, Pi.sub_apply, show (1 : H →L[ℂ] H) x = x from rfl, inner_sub_right,
    map_sub, sub_nonneg] at hx
  rw [one_mul, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]; exact hx

private lemma beckEldar_complete_square {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : IsStrictlyPositive A) (b f : H) :
    (⟪f - Ring.inverse A b, A (f - Ring.inverse A b)⟫_ℂ).re =
      (⟪f, A f⟫_ℂ).re - 2 * (⟪b, f⟫_ℂ).re + (⟪b, Ring.inverse A b⟫_ℂ).re := by
  have hAf : A (Ring.inverse A b) = b := DFunLike.congr_fun (Ring.mul_inverse_cancel A hA.isUnit) b
  have hsymm : ⟪Ring.inverse A b, A f⟫_ℂ = ⟪b, f⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,
      (ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hA).1.adjoint_eq, hAf]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hAf, hsymm, Complex.sub_re,
    Complex.sub_re, Complex.sub_re,
    show (⟪f, b⟫_ℂ).re = (⟪b, f⟫_ℂ).re by rw [← RCLike.re_to_complex, inner_re_symm]; rfl,
    show (⟪Ring.inverse A b, b⟫_ℂ).re = (⟪b, Ring.inverse A b⟫_ℂ).re by
      rw [← RCLike.re_to_complex, inner_re_symm]; rfl]; ring

private lemma beckEldar_blockOp_inner_re {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : IsStrictlyPositive A) (b : H) (t : ℝ) (x : WithLp 2 (H × ℂ)) :
    RCLike.re ⟪x, ContinuousLinearMap.blockOp A
        (ContinuousLinearMap.toSpanSingleton ℂ (-b)) (innerSL ℂ (-b)) ((t : ℂ) • 1) x⟫_ℂ =
      (⟪x.fst - x.snd • Ring.inverse A b, A (x.fst - x.snd • Ring.inverse A b)⟫_ℂ).re +
        Complex.normSq x.snd * (t - (⟪b, Ring.inverse A b⟫_ℂ).re) := by
  set fS := Ring.inverse A b
  have hAf : A fS = b := DFunLike.congr_fun (Ring.mul_inverse_cancel A hA.isUnit) b
  have hsymm : ⟪fS, A x.fst⟫_ℂ = ⟪b, x.fst⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,
      (ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hA).1.adjoint_eq, hAf]
  rw [ContinuousLinearMap.inner_blockOp_apply, map_add, map_add, map_add]
  change (⟪x.fst, A x.fst⟫_ℂ).re +
    (⟪x.fst, ContinuousLinearMap.toSpanSingleton ℂ (-b) x.snd⟫_ℂ).re +
    (⟪x.snd, innerSL ℂ (-b) x.fst⟫_ℂ).re +
    (⟪x.snd, ((t : ℂ) • (1 : ℂ →L[ℂ] ℂ)) x.snd⟫_ℂ).re = _
  rw [show (⟪x.fst, ContinuousLinearMap.toSpanSingleton ℂ (-b) x.snd⟫_ℂ).re =
      -(x.snd * ⟪x.fst, b⟫_ℂ).re by
      change (⟪x.fst, x.snd • (-b)⟫_ℂ).re = _
      rw [inner_smul_right, inner_neg_right, mul_neg, Complex.neg_re],
    show (⟪x.snd, innerSL ℂ (-b) x.fst⟫_ℂ).re = -(star x.snd * ⟪b, x.fst⟫_ℂ).re by
      simp [innerSL_apply_apply, mul_comm],
    show (⟪x.snd, ((t : ℂ) • (1 : ℂ →L[ℂ] ℂ)) x.snd⟫_ℂ).re = Complex.normSq x.snd * t by
      simp [Complex.normSq_apply]; ring,
    map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, hAf, hsymm, starRingEnd_apply,
    Complex.sub_re, Complex.sub_re, Complex.sub_re,
    show (star x.snd * (x.snd * ⟪fS, b⟫_ℂ)).re = Complex.normSq x.snd * (⟪b, fS⟫_ℂ).re by
      rw [← mul_assoc, Complex.star_def, mul_comm (starRingEnd ℂ x.snd) x.snd, Complex.mul_conj,
        Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_re_symm]; rfl]; ring

section BeckEldarOps

variable {H K₁ K₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

/-- Feasibility predicate for the Beck–Eldar semidefinite program on `p = (c, d, t) : ℝ × ℝ × ℝ`. -/
def beckEldarSDPFeasible (R : H →L[ℂ] K₁) (r : K₁) (S : H →L[ℂ] K₂) (s : K₂) (p : ℝ × ℝ × ℝ) :
    Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
    (1 : H →L[ℂ] H) ≤ (p.1 : ℂ) • (R† ∘L R) + (p.2.1 : ℂ) • (S† ∘L S) ∧
    (0 : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) ≤
      ContinuousLinearMap.blockOp ((p.1 : ℂ) • (R† ∘L R) + (p.2.1 : ℂ) • (S† ∘L S))
        (ContinuousLinearMap.toSpanSingleton ℂ (-((p.1 : ℂ) • (R†) r + (p.2.1 : ℂ) • (S†) s)))
        (innerSL ℂ (-((p.1 : ℂ) • (R†) r + (p.2.1 : ℂ) • (S†) s)))
        ((p.2.2 : ℂ) • (1 : ℂ →L[ℂ] ℂ))

/-- Unfolded form of `Optimization.beckEldarSDPFeasible`. -/
lemma beckEldarSDPFeasible_iff (R : H →L[ℂ] K₁) (r : K₁) (S : H →L[ℂ] K₂)
    (s : K₂) (p : ℝ × ℝ × ℝ) :
    beckEldarSDPFeasible R r S s p ↔ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
      (1 : H →L[ℂ] H) ≤ (p.1 : ℂ) • (R† ∘L R) + (p.2.1 : ℂ) • (S† ∘L S) ∧
      (0 : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) ≤
        ContinuousLinearMap.blockOp ((p.1 : ℂ) • (R† ∘L R) + (p.2.1 : ℂ) • (S† ∘L S))
          (ContinuousLinearMap.toSpanSingleton ℂ (-((p.1 : ℂ) • (R†) r + (p.2.1 : ℂ) • (S†) s)))
          (innerSL ℂ (-((p.1 : ℂ) • (R†) r + (p.2.1 : ℂ) • (S†) s)))
          ((p.2.2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) := Iff.rfl

private lemma isSelfAdjoint_adjoint_comp_self (R : H →L[ℂ] K₁) : IsSelfAdjoint (R† ∘L R) :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self R).isSelfAdjoint

private lemma re_inner_adjoint_comp_self (R : H →L[ℂ] K₁) (f : H) :
    (⟪f, (R† ∘L R) f⟫_ℂ).re = ‖R f‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]

private lemma hermQuad_norm_sub_sq (R : H →L[ℂ] K₁) (r : K₁) (ε : ℝ) (f : H) :
    ‖R f - r‖ ^ 2 - ε ^ 2 = hermQuad (R† ∘L R) ((R†) r) (‖r‖ ^ 2 - ε ^ 2) f := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
    inner_sub_right, map_sub, map_sub, map_sub, RCLike.re_to_complex, RCLike.re_to_complex,
    RCLike.re_to_complex, RCLike.re_to_complex,
    show (⟪R f, R f⟫_ℂ).re = (⟪f, (R† ∘L R) f⟫_ℂ).re by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right],
    show (⟪r, R f⟫_ℂ).re = (⟪(R†) r, f⟫_ℂ).re by
      rw [← RCLike.re_to_complex, ContinuousLinearMap.adjoint_inner_left]; rfl,
    show (⟪R f, r⟫_ℂ).re = (⟪(R†) r, f⟫_ℂ).re by
      rw [← RCLike.re_to_complex, ← RCLike.re_to_complex, inner_re_symm,
        ContinuousLinearMap.adjoint_inner_left],
    show (⟪r, r⟫_ℂ).re = ‖r‖ ^ 2 by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) r, RCLike.re_to_complex],
    hermQuad_apply]; ring

private lemma beckEldar_combo_inner_re (R : H →L[ℂ] K₁) (S : H →L[ℂ] K₂) (c d : ℝ) (f : H) :
    (⟪f, ((c : ℂ) • (R† ∘L R) + (d : ℂ) • (S† ∘L S)) f⟫_ℂ).re =
      c * ‖R f‖ ^ 2 + d * ‖S f‖ ^ 2 := by
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, inner_add_right,
    inner_smul_right, Complex.re_ofReal_mul, Complex.add_re, re_inner_adjoint_comp_self]

private lemma beckEldar_quad_eq (R : H →L[ℂ] K₁) (r : K₁) (S : H →L[ℂ] K₂) (s : K₂)
    (c d : ℝ) (f : H) :
    (⟪f, ((c : ℂ) • (R† ∘L R) + (d : ℂ) • (S† ∘L S)) f⟫_ℂ).re -
        2 * (⟪(c : ℂ) • (R†) r + (d : ℂ) • (S†) s, f⟫_ℂ).re =
      c * (‖R f - r‖ ^ 2 - ‖r‖ ^ 2) + d * (‖S f - s‖ ^ 2 - ‖s‖ ^ 2) := by
  have hr1 := hermQuad_norm_sub_sq R r 0 f; have hs1 := hermQuad_norm_sub_sq S s 0 f
  simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, hermQuad_apply,
    re_inner_adjoint_comp_self] at hr1 hs1
  rw [beckEldar_combo_inner_re]
  simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal, Complex.add_re,
    Complex.re_ofReal_mul]
  rw [hr1, hs1]; ring

private lemma beckEldar_blockOp_nonneg_iff (R : H →L[ℂ] K₁) (r : K₁) (S : H →L[ℂ] K₂) (s : K₂)
    {c d t : ℝ} (h1 : (1 : H →L[ℂ] H) ≤ (c : ℂ) • (R† ∘L R) + (d : ℂ) • (S† ∘L S)) :
    (0 : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) ≤
        ContinuousLinearMap.blockOp ((c : ℂ) • (R† ∘L R) + (d : ℂ) • (S† ∘L S))
          (ContinuousLinearMap.toSpanSingleton ℂ (-((c : ℂ) • (R†) r + (d : ℂ) • (S†) s)))
          (innerSL ℂ (-((c : ℂ) • (R†) r + (d : ℂ) • (S†) s))) ((t : ℂ) • (1 : ℂ →L[ℂ] ℂ)) ↔
      ∀ f : H, 0 ≤ c * (‖R f - r‖ ^ 2 - ‖r‖ ^ 2) + d * (‖S f - s‖ ^ 2 - ‖s‖ ^ 2) + t := by
  let A := (c : ℂ) • (R† ∘L R) + (d : ℂ) • (S† ∘L S); let b := (c : ℂ) • (R†) r + (d : ℂ) • (S†) s
  let M := ContinuousLinearMap.blockOp A (ContinuousLinearMap.toSpanSingleton ℂ (-b))
    (innerSL ℂ (-b)) ((t : ℂ) • (1 : ℂ →L[ℂ] ℂ))
  have hA_sp := isStrictlyPositive_of_one_le h1
  refine ⟨fun hM f ↦ ?_, fun hf ↦ ?_⟩
  · have hx :=
      (ContinuousLinearMap.le_def.mp hM).re_inner_nonneg_right (WithLp.toLp 2 (f, (1 : ℂ)))
    rw [sub_zero] at hx
    have hre := beckEldar_blockOp_inner_re hA_sp b t (WithLp.toLp 2 (f, (1 : ℂ)))
    rw [WithLp.toLp_fst, WithLp.toLp_snd, one_smul, Complex.normSq_one, one_mul,
      beckEldar_complete_square hA_sp,
      show (⟪f, A f⟫_ℂ).re - 2 * (⟪b, f⟫_ℂ).re + (⟪b, Ring.inverse A b⟫_ℂ).re +
        (t - (⟪b, Ring.inverse A b⟫_ℂ).re) =
        c * (‖R f - r‖ ^ 2 - ‖r‖ ^ 2) + d * (‖S f - s‖ ^ 2 - ‖s‖ ^ 2) + t by
        rw [← beckEldar_quad_eq]; ring] at hre
    simpa [RCLike.re_to_complex] using hre ▸ hx
  · have hbound : (⟪b, Ring.inverse A b⟫_ℂ).re ≤ t := by
      have h0 := hf (Ring.inverse A b); rw [← beckEldar_quad_eq] at h0
      have hcs := beckEldar_complete_square hA_sp b (Ring.inverse A b)
      rw [sub_self, map_zero, inner_zero_right, Complex.zero_re] at hcs; linarith
    refine ContinuousLinearMap.le_def.mpr (by
      rw [sub_zero]; refine ContinuousLinearMap.isPositive_def'.mpr
        ⟨ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr
          ⟨(isSelfAdjoint_ofReal_smul_clm (isSelfAdjoint_adjoint_comp_self R) c).add
            (isSelfAdjoint_ofReal_smul_clm (isSelfAdjoint_adjoint_comp_self S) d),
            isSelfAdjoint_ofReal_smul_clm (IsSelfAdjoint.one _) t,
            (ContinuousLinearMap.adjoint_innerSL_apply (-b)).symm⟩, fun x ↦ ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm,
        show RCLike.re ⟪x, M x⟫_ℂ = _ from beckEldar_blockOp_inner_re hA_sp b t x]
      exact add_nonneg
        ((ContinuousLinearMap.nonneg_iff_isPositive.mp hA_sp.nonneg).re_inner_nonneg_right _)
        (mul_nonneg (Complex.normSq_nonneg _) (sub_nonneg.mpr hbound)))

private lemma one_le_clm_iff_forall (R : H →L[ℂ] K₁) (S : H →L[ℂ] K₂) (c d : ℝ) :
    (1 : H →L[ℂ] H) ≤ (c : ℂ) • (R† ∘L R) + (d : ℂ) • (S† ∘L S) ↔
      ∀ u : H, ‖u‖ ^ 2 ≤ c * ‖R u‖ ^ 2 + d * ‖S u‖ ^ 2 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def',
    and_iff_right (((isSelfAdjoint_ofReal_smul_clm (isSelfAdjoint_adjoint_comp_self R) c).add
      (isSelfAdjoint_ofReal_smul_clm (isSelfAdjoint_adjoint_comp_self S) d)).sub
      (IsSelfAdjoint.one _))]
  refine forall_congr' fun u ↦ ?_
  rw [ContinuousLinearMap.reApplyInnerSelf, FunLike.coe_sub, Pi.sub_apply,
    show (1 : H →L[ℂ] H) u = u from rfl, inner_sub_left, map_sub, inner_re_symm,
    inner_self_eq_norm_sq, RCLike.re_to_complex, beckEldar_combo_inner_re, sub_nonneg]

private lemma beckEldar_feasible_of_one_le (R : H →L[ℂ] K₁) (r : K₁) (S : H →L[ℂ] K₂) (s : K₂)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : (1 : H →L[ℂ] H) ≤ (c : ℂ) • (R† ∘L R) + (d : ℂ) • (S† ∘L S)) :
    let A := (c : ℂ) • (R† ∘L R) + (d : ℂ) • (S† ∘L S); let b := (c : ℂ) • (R†) r + (d : ℂ) • (S†) s
    beckEldarSDPFeasible R r S s (c, d, (⟪b, Ring.inverse A b⟫_ℂ).re) := by
  intro A b; have hA_sp := isStrictlyPositive_of_one_le h1
  have hAf : A (Ring.inverse A b) = b :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel A hA_sp.isUnit) b
  have ht : 0 ≤ (⟪b, Ring.inverse A b⟫_ℂ).re := by
    nth_rw 1 [← hAf]; rw [← RCLike.re_to_complex, inner_re_symm]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hA_sp.nonneg).re_inner_nonneg_right _
  refine ⟨hc, hd, ht, h1, (beckEldar_blockOp_nonneg_iff R r S s h1).mpr fun f ↦ ?_⟩
  rw [← beckEldar_quad_eq, ← beckEldar_complete_square hA_sp]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hA_sp.nonneg).re_inner_nonneg_right _

private lemma isClosed_beckEldarSDPFeasible (R : H →L[ℂ] K₁) (r : K₁) (S : H →L[ℂ] K₂) (s : K₂) :
    IsClosed {p : ℝ × ℝ × ℝ | beckEldarSDPFeasible R r S s p} := by
  rw [show {p : ℝ × ℝ × ℝ | beckEldarSDPFeasible R r S s p} =
      {p | 0 ≤ p.1} ∩ {p | 0 ≤ p.2.1} ∩ {p | 0 ≤ p.2.2} ∩
        (⋂ u : H, {p | ‖u‖ ^ 2 ≤ p.1 * ‖R u‖ ^ 2 + p.2.1 * ‖S u‖ ^ 2}) ∩
        (⋂ f : H, {p | 0 ≤ p.1 * (‖R f - r‖ ^ 2 - ‖r‖ ^ 2) +
          p.2.1 * (‖S f - s‖ ^ 2 - ‖s‖ ^ 2) + p.2.2}) by
    ext ⟨c, d, t⟩; simp only [Set.mem_ofPred_eq, beckEldarSDPFeasible_iff, Set.mem_inter_iff,
      Set.mem_iInter]
    refine ⟨fun ⟨hc, hd, ht, h1, hM⟩ ↦ ⟨⟨⟨⟨hc, hd⟩, ht⟩, (one_le_clm_iff_forall R S c d).mp h1⟩,
      (beckEldar_blockOp_nonneg_iff R r S s h1).mp hM⟩, fun ⟨⟨⟨⟨hc, hd⟩, ht⟩, h1⟩, hM⟩ ↦ ?_⟩
    have h1' := (one_le_clm_iff_forall R S c d).mpr h1
    exact ⟨hc, hd, ht, h1', (beckEldar_blockOp_nonneg_iff R r S s h1').mpr hM⟩]
  refine ((((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const (continuous_fst.comp continuous_snd))).inter
    (isClosed_le continuous_const (continuous_snd.comp continuous_snd))).inter
    (isClosed_iInter fun u ↦ isClosed_le continuous_const (by fun_prop))).inter
    (isClosed_iInter fun f ↦ isClosed_le continuous_const (by fun_prop))

/-- **Existence of an optimal solution to the Beck–Eldar SDP**: under a strictly positive convex
combination `(1 - τ) R† R + τ S† S` and Slater strict feasibility, `beckEldarSDPObj` attains its
global minimum over `{q | beckEldarSDPFeasible R r S s q}`. -/
theorem exists_isMinOn_beckEldarSDP {R : H →L[ℂ] K₁} {r : K₁} {S : H →L[ℂ] K₂} {s : K₂} {ε η : ℝ}
    (hPos : ∃ τ ∈ Set.Icc (0 : ℝ) 1,
      IsStrictlyPositive (((1 - τ : ℝ) : ℂ) • (R† ∘L R) + (τ : ℂ) • (S† ∘L S)))
    (hSlater : ∃ f₀ : H, ‖R f₀ - r‖ < ε ∧ ‖S f₀ - s‖ < η) :
    ∃ p : ℝ × ℝ × ℝ, beckEldarSDPFeasible R r S s p ∧
      IsMinOn (beckEldarSDPObj r s ε η) {q | beckEldarSDPFeasible R r S s q} p := by
  obtain ⟨τ, hτ, hsp⟩ := hPos
  obtain ⟨_, κ, hκ, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hsp
  let c₀ := κ⁻¹ * (1 - τ); let d₀ := κ⁻¹ * τ
  have h1₀ : (1 : H →L[ℂ] H) ≤ (c₀ : ℂ) • (R† ∘L R) + (d₀ : ℂ) • (S† ∘L S) := by
    rw [one_le_clm_iff_forall]; intro u
    have hu := hcoer u; rw [RCLike.re_to_complex, beckEldar_combo_inner_re] at hu
    have hmul := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hκ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at hmul
    simpa [c₀, d₀, mul_add, mul_assoc] using hmul
  let p₀ := (c₀, d₀, (⟪(c₀ : ℂ) • (R†) r + (d₀ : ℂ) • (S†) s,
    Ring.inverse ((c₀ : ℂ) • (R† ∘L R) + (d₀ : ℂ) • (S† ∘L S))
      ((c₀ : ℂ) • (R†) r + (d₀ : ℂ) • (S†) s)⟫_ℂ).re)
  have hp₀_feas := beckEldar_feasible_of_one_le R r S s
    (mul_nonneg (inv_nonneg.mpr hκ.le) (sub_nonneg.mpr hτ.2))
    (mul_nonneg (inv_nonneg.mpr hκ.le) hτ.1) h1₀
  let M := beckEldarSDPObj r s ε η p₀
  have hobj_cont : Continuous (beckEldarSDPObj r s ε η) := by
    simp only [beckEldarSDPObj_def]; fun_prop
  obtain ⟨f₀, hf₀₁, hf₀₂⟩ := hSlater
  let δ₁ := ε ^ 2 - ‖R f₀ - r‖ ^ 2; let δ₂ := η ^ 2 - ‖S f₀ - s‖ ^ 2
  have hδ₁ : 0 < δ₁ := sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg (R f₀ - r)]) hf₀₁)
  have hδ₂ : 0 < δ₂ := sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg (S f₀ - s)]) hf₀₂)
  have hsub_bdd : Bornology.IsBounded
      {q | beckEldarSDPFeasible R r S s q ∧ beckEldarSDPObj r s ε η q ≤ M} := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max 0 (max (M / δ₁) (max (M / δ₂)
      (M + |ε ^ 2 - ‖r‖ ^ 2| * max 0 (M / δ₁) + |η ^ 2 - ‖s‖ ^ 2| * max 0 (M / δ₂)))),
      fun q ⟨⟨hc, hd, ht, h1, hM⟩, hobj⟩ ↦ ?_⟩
    have hf₀_ineq := (beckEldar_blockOp_nonneg_iff R r S s h1).mp hM f₀
    simp only [beckEldarSDPObj_apply] at hobj
    have hc_le : q.1 ≤ M / δ₁ := (le_div_iff₀ hδ₁).mpr (by
      dsimp [δ₁, δ₂] at *; linarith [mul_nonneg hδ₂.le hd])
    have hd_le : q.2.1 ≤ M / δ₂ := (le_div_iff₀ hδ₂).mpr (by
      dsimp [δ₁, δ₂] at *; linarith [mul_nonneg hδ₁.le hc])
    have ht_le : q.2.2 ≤ M + |ε ^ 2 - ‖r‖ ^ 2| * max 0 (M / δ₁) +
      |η ^ 2 - ‖s‖ ^ 2| * max 0 (M / δ₂) := by
      linarith [(mul_le_mul_of_nonneg_right (neg_le_abs (ε ^ 2 - ‖r‖ ^ 2)) hc).trans
        (mul_le_mul_of_nonneg_left (hc_le.trans (le_max_right (0 : ℝ) _)) (abs_nonneg _)),
        (mul_le_mul_of_nonneg_right (neg_le_abs (η ^ 2 - ‖s‖ ^ 2)) hd).trans
        (mul_le_mul_of_nonneg_left (hd_le.trans (le_max_right (0 : ℝ) _)) (abs_nonneg _))]
    rw [Prod.norm_def, Prod.norm_def, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd,
      Real.norm_of_nonneg ht]
    exact max_le (hc_le.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (max_le (hd_le.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
        (ht_le.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))))
  obtain ⟨p, hp_mem, hp_min⟩ := (Metric.isCompact_of_isClosed_isBounded
    ((isClosed_beckEldarSDPFeasible R r S s).inter
      (isClosed_le hobj_cont (continuous_const (y := M))))
    hsub_bdd).exists_isMinOn ⟨p₀, hp₀_feas, le_refl M⟩ hobj_cont.continuousOn
  exact ⟨p, hp_mem.1, fun q hq ↦ if hqM : beckEldarSDPObj r s ε η q ≤ M then
    hp_min ⟨hq, hqM⟩ else (hp_min ⟨hp₀_feas, le_refl M⟩).trans (le_of_not_ge hqM)⟩

private lemma beckEldar_feasibleSet_bddAbove {R : H →L[ℂ] K₁} {r : K₁} {S : H →L[ℂ] K₂} {s : K₂}
    {ε η : ℝ} (hPos : ∃ τ ∈ Set.Icc (0 : ℝ) 1,
      IsStrictlyPositive (((1 - τ : ℝ) : ℂ) • (R† ∘L R) + (τ : ℂ) • (S† ∘L S)))
    (hSlater : ∃ f₀ : H, ‖R f₀ - r‖ < ε ∧ ‖S f₀ - s‖ < η) :
    let C := {f : H | ‖R f - r‖ ≤ ε ∧ ‖S f - s‖ ≤ η}
    C.Nonempty ∧ BddAbove ((fun f ↦ ‖f‖) '' C) := by
  obtain ⟨f₀, hf₀₁, hf₀₂⟩ := hSlater; obtain ⟨τ, hτ, hsp⟩ := hPos
  obtain ⟨_, κ, hκ, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hsp
  refine ⟨⟨f₀, hf₀₁.le, hf₀₂.le⟩,
    √(max 0 (((1 - τ) * (ε + ‖r‖) ^ 2 + τ * (η + ‖s‖) ^ 2) / κ)), ?_⟩
  rintro _ ⟨f, ⟨hfR, hfS⟩, rfl⟩
  have hu := hcoer f; rw [RCLike.re_to_complex, beckEldar_combo_inner_re] at hu
  exact Real.le_sqrt_of_sq_le (((le_div_iff₀' hκ).mpr (hu.trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_norm_sub_add (R f) r).trans (by linarith)) 2) (sub_nonneg.mpr hτ.2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_norm_sub_add (S f) s).trans (by linarith)) 2) hτ.1)))).trans (le_max_right _ _))

/-- **Beck–Eldar Chebyshev center optimality theorem**: on a finite-dimensional complex Hilbert
space `H`, any optimal triple `(cStar, dStar, tStar)` of the Beck–Eldar SDP induces a Chebyshev
center `fStar` of `{f : H | ‖R f - r‖ ≤ ε ∧ ‖S f - s‖ ≤ η}` with squared radius equal to the optimal
SDP objective value. -/
theorem beckEldar_chebyshev_opt [FiniteDimensional ℂ H] {R : H →L[ℂ] K₁} {r : K₁}
    {S : H →L[ℂ] K₂} {s : K₂} {ε η : ℝ}
    (hPos : ∃ τ ∈ Set.Icc (0 : ℝ) 1,
      IsStrictlyPositive (((1 - τ : ℝ) : ℂ) • (R† ∘L R) + (τ : ℂ) • (S† ∘L S)))
    (hSlater : ∃ f₀ : H, ‖R f₀ - r‖ < ε ∧ ‖S f₀ - s‖ < η)
    {cStar dStar tStar : ℝ} (hp_feas : beckEldarSDPFeasible R r S s (cStar, dStar, tStar))
    (hp_min : IsMinOn (beckEldarSDPObj r s ε η) {q | beckEldarSDPFeasible R r S s q}
      (cStar, dStar, tStar)) :
    let C : Set H := {f : H | ‖R f - r‖ ≤ ε ∧ ‖S f - s‖ ≤ η}
    let fStar : H := Ring.inverse ((cStar : ℂ) • (R† ∘L R) + (dStar : ℂ) • (S† ∘L S))
      ((cStar : ℂ) • (R†) r + (dStar : ℂ) • (S†) s)
    (∀ g : H, sSup ((fun f ↦ ‖f - fStar‖) '' C) ≤ sSup ((fun f ↦ ‖f - g‖) '' C)) ∧
      sSup ((fun f ↦ ‖f - fStar‖) '' C) ^ 2 = beckEldarSDPObj r s ε η (cStar, dStar, tStar) := by
  intro C fStar; obtain ⟨f₀, hf₀₁, hf₀₂⟩ := hSlater
  obtain ⟨hC_ne, hC_bdd⟩ := beckEldar_feasibleSet_bddAbove hPos ⟨f₀, hf₀₁, hf₀₂⟩
  have hε : 0 ≤ ε := (norm_nonneg _).trans hf₀₁.le; have hη : 0 ≤ η := (norm_nonneg _).trans hf₀₂.le
  have hupper :
      sSup ((fun f ↦ ‖f - fStar‖) '' C) ^ 2 ≤ beckEldarSDPObj r s ε η (cStar, dStar, tStar) := by
    obtain ⟨hc, hd, _, h1, hM⟩ := hp_feas; have hA_sp := isStrictlyPositive_of_one_le h1
    let bStar := (cStar : ℂ) • (R†) r + (dStar : ℂ) • (S†) s
    have ht_ge : (⟪bStar, fStar⟫_ℂ).re ≤ tStar := by
      have hx :=
        (ContinuousLinearMap.le_def.mp hM).re_inner_nonneg_right (WithLp.toLp 2 (fStar, (1 : ℂ)))
      have hre := beckEldar_blockOp_inner_re hA_sp bStar tStar (WithLp.toLp 2 (fStar, (1 : ℂ)))
      rw [WithLp.toLp_fst, WithLp.toLp_snd, one_smul] at hre
      change RCLike.re ⟪_, _⟫_ℂ = (⟪fStar - fStar, _⟫_ℂ).re +
        Complex.normSq 1 * (tStar - (⟪bStar, fStar⟫_ℂ).re) at hre
      rw [sub_self, map_zero, inner_zero_right, Complex.zero_re, zero_add, Complex.normSq_one,
        one_mul] at hre
      rw [sub_zero] at hx; change (0 : ℝ) ≤ RCLike.re _ at hx; rw [hre] at hx; linarith
    have hpt (f : H) (hf : f ∈ C) :
        ‖f - fStar‖ ^ 2 ≤ beckEldarSDPObj r s ε η (cStar, dStar, tStar) := by
      have h1f := (one_le_clm_iff_forall R S cStar dStar).mp h1 (f - fStar)
      rw [← beckEldar_combo_inner_re R S cStar dStar (f - fStar),
        beckEldar_complete_square hA_sp, beckEldar_quad_eq R r S s cStar dStar f] at h1f
      simp only [beckEldarSDPObj_apply]
      linarith [mul_le_mul_of_nonneg_left
          (sub_le_sub_right (pow_le_pow_left₀ (norm_nonneg _) hf.1 2) (‖r‖ ^ 2)) hc,
        mul_le_mul_of_nonneg_left
          (sub_le_sub_right (pow_le_pow_left₀ (norm_nonneg _) hf.2 2) (‖s‖ ^ 2)) hd]
    have hsq := pow_le_pow_left₀ (sSup_norm_sub_nonneg_sq hC_ne hC_bdd fStar).1
      (csSup_le (Set.Nonempty.image _ hC_ne)
        fun y ⟨f, hf, hfeq⟩ ↦ by subst hfeq; exact Real.le_sqrt_of_sq_le (hpt f hf)) 2
    rwa [Real.sq_sqrt ((sq_nonneg ‖f₀ - fStar‖).trans (hpt f₀ ⟨hf₀₁.le, hf₀₂.le⟩))] at hsq
  have hlower (g : H) :
      beckEldarSDPObj r s ε η (cStar, dStar, tStar) ≤ sSup ((fun f ↦ ‖f - g‖) '' C) ^ 2 := by
    let μ := sSup ((fun f ↦ ‖f - g‖) '' C) ^ 2
    obtain ⟨_, _, hle_sq⟩ := sSup_norm_sub_nonneg_sq hC_ne hC_bdd g
    have hq₀ (f : H) : ‖f - g‖ ^ 2 - μ = hermQuad 1 g (‖g‖ ^ 2 - μ) f := by
      have h := hermQuad_norm_sub_sq (1 : H →L[ℂ] H) g (sSup ((fun f ↦ ‖f - g‖) '' C)) f
      rwa [show (1 : H →L[ℂ] H) f = f from rfl, ContinuousLinearMap.adjoint_one,
        show (1 : H →L[ℂ] H) ∘L (1 : H →L[ℂ] H) = 1 from rfl,
        show (1 : H →L[ℂ] H) g = g from rfl] at h
    have himp : ∀ f : H, hermQuad (R† ∘L R) ((R†) r) (‖r‖ ^ 2 - ε ^ 2) f ≤ 0 →
        hermQuad (S† ∘L S) ((S†) s) (‖s‖ ^ 2 - η ^ 2) f ≤ 0 → hermQuad 1 g (‖g‖ ^ 2 - μ) f ≤ 0 :=
      fun f hf1 hf2 ↦ by
        rw [← hermQuad_norm_sub_sq R r ε f] at hf1
        rw [← hermQuad_norm_sub_sq S s η f] at hf2; rw [← hq₀]
        exact sub_nonpos.mpr (hle_sq f ⟨(sq_le_sq₀ (norm_nonneg _) hε).mp (by linarith),
          (sq_le_sq₀ (norm_nonneg _) hη).mp (by linarith)⟩)
    obtain ⟨c, hc, d, hd, hcomb⟩ := (complex_sLemma_two_iff (IsSelfAdjoint.one _)
      (isSelfAdjoint_adjoint_comp_self R) (isSelfAdjoint_adjoint_comp_self S) hPos
      ⟨f₀, by rw [← hermQuad_norm_sub_sq]; nlinarith [norm_nonneg (R f₀ - r)],
        by rw [← hermQuad_norm_sub_sq]; nlinarith [norm_nonneg (S f₀ - s)]⟩).mp himp
    let A := (c : ℂ) • (R† ∘L R) + (d : ℂ) • (S† ∘L S); let b := (c : ℂ) • (R†) r + (d : ℂ) • (S†) s
    have h1_le_A : (1 : H →L[ℂ] H) ≤ A := by
      rw [← sub_nonneg]; refine nonneg_of_forall_hermQuad_nonneg (v := b - g)
        (γ := c * (‖r‖ ^ 2 - ε ^ 2) + d * (‖s‖ ^ 2 - η ^ 2) - (‖g‖ ^ 2 - μ))
        (((isSelfAdjoint_ofReal_smul_clm (isSelfAdjoint_adjoint_comp_self R) c).add
        (isSelfAdjoint_ofReal_smul_clm (isSelfAdjoint_adjoint_comp_self S) d)).sub
        (IsSelfAdjoint.one _)) fun f ↦ ?_
      have hf := hcomb f; simp only [hermQuad_apply, FunLike.coe_sub, Pi.sub_apply,
        show (1 : H →L[ℂ] H) f = f from rfl, A, b, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, inner_sub_left, inner_sub_right, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        Complex.re_ofReal_mul, Complex.sub_re, Complex.add_re] at hf ⊢; linarith
    let fOpt := Ring.inverse A b
    have hAf : A fOpt = b :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel A (isStrictlyPositive_of_one_le h1_le_A).isUnit) b
    have hquad_star : c * (‖R fOpt - r‖ ^ 2 - ‖r‖ ^ 2) + d * (‖S fOpt - s‖ ^ 2 - ‖s‖ ^ 2) =
        -(⟪b, fOpt⟫_ℂ).re := by
      rw [← beckEldar_quad_eq R r S s c d fOpt, hAf,
        show (⟪fOpt, b⟫_ℂ).re = (⟪b, fOpt⟫_ℂ).re by
          rw [← RCLike.re_to_complex, inner_re_symm]; rfl]; ring
    have hcomb_star := hcomb fOpt
    rw [← hq₀, ← hermQuad_norm_sub_sq R r ε fOpt, ← hermQuad_norm_sub_sq S s η fOpt] at hcomb_star
    exact (hp_min (beckEldar_feasible_of_one_le R r S s hc hd h1_le_A)).trans
      (by simp only [beckEldarSDPObj_apply]; nlinarith [sq_nonneg ‖fOpt - g‖])
  have heq_sq := le_antisymm hupper (hlower fStar)
  exact ⟨fun g ↦ (sq_le_sq₀ (sSup_norm_sub_nonneg_sq hC_ne hC_bdd fStar).1
    (sSup_norm_sub_nonneg_sq hC_ne hC_bdd g).1).mp (heq_sq.symm ▸ hlower g), heq_sq⟩

/-- **Beck–Eldar complex Chebyshev center minimax SDP theorem**: attains an optimal SDP triple
`(cStar, dStar, tStar)` whose induced estimator `fStar` is a Chebyshev center and equates the
squared minimax Chebyshev radius with the optimal SDP value. -/
theorem beckEldar_minimax_sdp [FiniteDimensional ℂ H] {R : H →L[ℂ] K₁} {r : K₁}
    {S : H →L[ℂ] K₂} {s : K₂} {ε η : ℝ}
    (hPos : ∃ τ ∈ Set.Icc (0 : ℝ) 1,
      IsStrictlyPositive (((1 - τ : ℝ) : ℂ) • (R† ∘L R) + (τ : ℂ) • (S† ∘L S)))
    (hSlater : ∃ f₀ : H, ‖R f₀ - r‖ < ε ∧ ‖S f₀ - s‖ < η) :
    ∃ cStar dStar tStar : ℝ, beckEldarSDPFeasible R r S s (cStar, dStar, tStar) ∧
      IsMinOn (beckEldarSDPObj r s ε η) {q | beckEldarSDPFeasible R r S s q}
        (cStar, dStar, tStar) ∧
      let C : Set H := {f : H | ‖R f - r‖ ≤ ε ∧ ‖S f - s‖ ≤ η}
      let fStar : H := Ring.inverse ((cStar : ℂ) • (R† ∘L R) + (dStar : ℂ) • (S† ∘L S))
        ((cStar : ℂ) • (R†) r + (dStar : ℂ) • (S†) s)
      (∀ g : H, sSup ((fun f ↦ ‖f - fStar‖) '' C) ≤ sSup ((fun f ↦ ‖f - g‖) '' C)) ∧
        sSup ((fun f ↦ ‖f - fStar‖) '' C) ^ 2 = beckEldarSDPObj r s ε η (cStar, dStar, tStar) ∧
        sInf ((fun g : H ↦ sSup ((fun f ↦ ‖f - g‖) '' C)) '' Set.univ) ^ 2 =
          sInf (beckEldarSDPObj r s ε η '' {q | beckEldarSDPFeasible R r S s q}) := by
  obtain ⟨⟨cStar, dStar, tStar⟩, hp_feas, hp_min⟩ := exists_isMinOn_beckEldarSDP hPos hSlater
  obtain ⟨hcheb, heq_sq⟩ := beckEldar_chebyshev_opt hPos hSlater hp_feas hp_min
  obtain ⟨hC_ne, hC_bdd⟩ := beckEldar_feasibleSet_bddAbove hPos hSlater
  let C : Set H := {f : H | ‖R f - r‖ ≤ ε ∧ ‖S f - s‖ ≤ η}
  let fStar : H := Ring.inverse ((cStar : ℂ) • (R† ∘L R) + (dStar : ℂ) • (S† ∘L S))
    ((cStar : ℂ) • (R†) r + (dStar : ℂ) • (S†) s)
  have hsInf_L : sInf ((fun g : H ↦ sSup ((fun f ↦ ‖f - g‖) '' C)) '' Set.univ) =
      sSup ((fun f ↦ ‖f - fStar‖) '' C) := le_antisymm
    (csInf_le ⟨0, fun _ ⟨g, _, h⟩ ↦ by subst h; exact (sSup_norm_sub_nonneg_sq hC_ne hC_bdd g).1⟩
      ⟨fStar, Set.mem_univ _, rfl⟩)
    (le_csInf ⟨_, ⟨fStar, Set.mem_univ _, rfl⟩⟩ fun _ ⟨g, _, h⟩ ↦ by subst h; exact hcheb g)
  rw [show sInf (beckEldarSDPObj r s ε η '' {q | beckEldarSDPFeasible R r S s q}) =
      beckEldarSDPObj r s ε η (cStar, dStar, tStar) from le_antisymm
      (csInf_le ⟨_, fun _ ⟨q, hq, hqeq⟩ ↦ by subst hqeq; exact hp_min hq⟩ ⟨_, hp_feas, rfl⟩)
      (le_csInf ⟨_, ⟨_, hp_feas, rfl⟩⟩ fun _ ⟨q, hq, hqeq⟩ ↦ by subst hqeq; exact hp_min hq)]
  refine ⟨cStar, dStar, tStar, hp_feas, hp_min, hcheb, heq_sq,
    by dsimp only [C, fStar] at hsInf_L; rw [hsInf_L, heq_sq]⟩

end BeckEldarOps

end BeckEldar

/-! ### Pencil-Positivity Sharpness -/

section Sharpness

/-- Sharpness of the strictly positive pencil hypothesis `hPos` on `EuclideanSpace ℂ (Fin 2)`:
there exist nonzero continuous linear functionals `R, S` and Slater-feasible observation bounds
whose common kernel destroys strict positivity of `(1 - τ) R† R + τ S† S`, renders
`Optimization.beckEldarSDPFeasible` empty, and makes the uncertainty set `C` unbounded. -/
theorem exists_beckEldar_pos_sharpness_fin_two :
    ∃ (R S : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) (r s : ℂ) (ε η : ℝ),
      R ≠ 0 ∧ S ≠ 0 ∧
      (∃ f₀ : EuclideanSpace ℂ (Fin 2), ‖R f₀ - r‖ < ε ∧ ‖S f₀ - s‖ < η) ∧
      (¬ ∃ τ ∈ Set.Icc (0 : ℝ) 1,
        IsStrictlyPositive (((1 - τ : ℝ) : ℂ) • (R† ∘L R) + (τ : ℂ) • (S† ∘L S))) ∧
      (¬ ∃ p : ℝ × ℝ × ℝ, beckEldarSDPFeasible R r S s p) ∧
      let C : Set (EuclideanSpace ℂ (Fin 2)) := {f | ‖R f - r‖ ≤ ε ∧ ‖S f - s‖ ≤ η}
      ¬ BddAbove ((fun f ↦ ‖f‖) '' C) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let R := innerSL ℂ e₀
  have hu_sq : ‖u‖ ^ 2 = 1 := by simp [u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hRu : R u = 0 := by
    simp [R, e₀, u, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  have hR_ne : R ≠ 0 := fun h0 ↦ by
    have h := DFunLike.congr_fun h0 e₀; simp [R, e₀, innerSL_apply_apply] at h
  refine ⟨R, R, 0, 0, 1, 1, hR_ne, hR_ne, ⟨0, by simp, by simp⟩, ?_, ?_, ?_⟩
  · rintro ⟨τ, -, hsp⟩
    obtain ⟨_, κ, hκ, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hsp
    have hu := hcoer u
    rw [RCLike.re_to_complex, beckEldar_combo_inner_re, hRu, norm_zero, hu_sq] at hu; nlinarith
  · rintro ⟨⟨c, d, t⟩, hp⟩
    have h1 := (one_le_clm_iff_forall R R c d).mp hp.2.2.2.1 u
    rw [hu_sq, hRu, norm_zero] at h1; nlinarith
  · intro C ⟨M, hM⟩
    let μ : ℝ := max 0 (M + 1)
    have hmem : (μ : ℂ) • u ∈ C := by simp [C, hRu]
    have hle : ‖(μ : ℂ) • u‖ ≤ M := hM ⟨(μ : ℂ) • u, hmem, rfl⟩
    have hu1 : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _), hu1, mul_one] at hle
    linarith [le_max_right 0 (M + 1)]

end Sharpness

end Optimization
