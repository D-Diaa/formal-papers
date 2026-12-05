module

public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bounded Favard's Theorem and Associated Ultraspherical Polynomials

Constructs monic and orthonormal real polynomial sequences from three-term recurrence coefficients
$(b_n)_{n \ge 0}$ and $(a_{n + 1})_{n \ge 0}$, realizes the recurrence via the self-adjoint
half-line Jacobi operator `JacobiOperator.halfLineJacobi` on $\ell^2(\mathbb{N}; \mathbb{C})$, and
proves the bounded Favard theorem: whenever $(b_n)$ is bounded and $0 < a_{n + 1} \le A$, the
diagonal spectral measure at $e_0$ is a compactly supported Borel probability measure on
$[-(B + 2\sqrt{A}), B + 2\sqrt{A}]$ for which the normalized recurrence polynomials form an
orthonormal polynomial system. We also prove monic orthogonality, a general rescaled Favard
theorem, sharpness counterexamples for $a_1 \le 0$ and $a_1 > 1$, and $[-1, 1]$-orthogonality for
associated ultraspherical polynomials with $\nu \ge 1$ and $c_0 > 0$.

## Main declarations

* Three-term recurrence polynomials (`Polynomial`): `monicThreeTerm_X_mul_zero`,
  `monicThreeTerm_recurrence`, `orthonormalThreeTermPoly`, `orthonormalThreeTermPoly_def`,
  `orthonormalThreeTermPoly_eq_C_mul_monicThreeTerm`,
  `monicThreeTerm_eq_C_mul_orthonormalThreeTermPoly`, `natDegree_orthonormalThreeTermPoly`,
  `orthonormalThreeTermPoly_X_mul_zero`, `orthonormalThreeTermPoly_recurrence`.
* Half-line Jacobi realization and bounded Favard theorem (`MeasureTheory`): `favardOffDiag`,
  `favardDiag`, `favardJacobiOp`, `isSelfAdjoint_favardJacobiOp`, `favardJacobiOp_single_zero`,
  `favardJacobiOp_single_succ`, `aeval_orthonormalThreeTermPoly_favardJacobiOp`, `favardMeasure`,
  `isProbabilityMeasure_favardMeasure`, `favardMeasure_compl_Icc_eq_zero`,
  `favardMeasure_compl_Icc_one_eq_zero`, `hasFiniteMoments_favardMeasure`,
  `polyInner_favardMeasure_eq_re_inner`,
  `isOrthonormalPolySystem_orthonormalThreeTermPoly_favardMeasure`, `favard_monic_orthogonality`,
  `favard_monic_norm_pos`, `favard_exists_measure_Icc`, `favard_exists_measure_Icc_one`.
* Sharpness counterexamples (`MeasureTheory`): `not_exists_measure_orthogonal_of_nonpos_a1`,
  `not_exists_measure_Icc_one_orthogonal_of_one_lt_a1`.
* Associated ultraspherical polynomials (`Polynomial`): `assocUltrasphericalPoly`,
  `assocUltrasphericalPoly_def`, `assocUltrasphericalPoly_recurrence`,
  `assocUltrasphericalPoly_ne_zero`, `natDegree_assocUltrasphericalPoly`,
  `assocUltrasphericalPoly_orthogonality_Icc`.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped ENNReal InnerProductSpace

/-! ### Section 1: Monic and Orthonormal Three-Term Recurrence Polynomials -/

namespace Polynomial

/-- Base-step multiplication relation `X * p_0 = p_1 + α_0 p_0` for
`PaperLib.Polynomial.monicThreeTerm`. -/
theorem monicThreeTerm_X_mul_zero {R : Type*} [CommRing R] (α β : ℕ → R) :
    X * monicThreeTerm α β 0 = monicThreeTerm α β 1 + C (α 0) * monicThreeTerm α β 0 := by
  simp

/-- Monic three-term recurrence:
`X * p_{n + 1} = p_{n + 2} + α_{n + 1} p_{n + 1} + β_{n + 1} p_n`. -/
theorem monicThreeTerm_recurrence {R : Type*} [CommRing R] (α β : ℕ → R) (n : ℕ) :
    X * monicThreeTerm α β (n + 1) =
      monicThreeTerm α β (n + 2) + C (α (n + 1)) * monicThreeTerm α β (n + 1) +
        C (β (n + 1)) * monicThreeTerm α β n := by
  rw [monicThreeTerm_add_two]; ring

section ThreeTerm
variable (b a : ℕ → ℝ)

/-- Normalized three-term recurrence polynomial obtained by scaling
`PaperLib.Polynomial.monicThreeTerm b a n` by
`∏ k ∈ Finset.range n, (Real.sqrt (a (k + 1)))⁻¹`. -/
def orthonormalThreeTermPoly (n : ℕ) : ℝ[X] :=
  C (∏ k ∈ Finset.range n, (Real.sqrt (a (k + 1)))⁻¹) * monicThreeTerm b a n

/-- Definitional formula for `Polynomial.orthonormalThreeTermPoly`. -/
lemma orthonormalThreeTermPoly_def (n : ℕ) :
    orthonormalThreeTermPoly b a n =
      C (∏ k ∈ Finset.range n, (Real.sqrt (a (k + 1)))⁻¹) * monicThreeTerm b a n := by rfl

@[simp, grind =] lemma orthonormalThreeTermPoly_zero : orthonormalThreeTermPoly b a 0 = 1 := by
  simp [orthonormalThreeTermPoly_def]

@[simp, grind =] lemma orthonormalThreeTermPoly_one :
    orthonormalThreeTermPoly b a 1 = C (Real.sqrt (a 1))⁻¹ * (X - C (b 0)) := by
  simp [orthonormalThreeTermPoly_def]

end ThreeTerm

private lemma sqrt_prod_range_eq_prod_sqrt {a : ℕ → ℝ} (ha : ∀ n, 0 < a (n + 1)) (n : ℕ) :
    Real.sqrt (∏ k ∈ Finset.range n, a (k + 1)) = ∏ k ∈ Finset.range n, Real.sqrt (a (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      Real.sqrt_mul (Finset.prod_nonneg fun k _ ↦ (ha k).le), ih]

/-- Scaling bridge expressing `orthonormalThreeTermPoly b a n` via `√(∏ k < n, a (k + 1))`. -/
theorem orthonormalThreeTermPoly_eq_C_mul_monicThreeTerm {b a : ℕ → ℝ}
    (ha : ∀ n, 0 < a (n + 1)) (n : ℕ) :
    orthonormalThreeTermPoly b a n =
      C (Real.sqrt (∏ k ∈ Finset.range n, a (k + 1)))⁻¹ * monicThreeTerm b a n := by
  rw [orthonormalThreeTermPoly_def, sqrt_prod_range_eq_prod_sqrt ha, Finset.prod_inv_distrib]

/-- Inverse scaling bridge recovering `PaperLib.Polynomial.monicThreeTerm b a n` from
`orthonormalThreeTermPoly`. -/
theorem monicThreeTerm_eq_C_mul_orthonormalThreeTermPoly {b a : ℕ → ℝ}
    (ha : ∀ n, 0 < a (n + 1)) (n : ℕ) :
    monicThreeTerm b a n =
      C (Real.sqrt (∏ k ∈ Finset.range n, a (k + 1))) * orthonormalThreeTermPoly b a n := by
  have hne : Real.sqrt (∏ k ∈ Finset.range n, a (k + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Finset.prod_pos fun k _ ↦ ha k)).ne'
  rw [orthonormalThreeTermPoly_eq_C_mul_monicThreeTerm ha, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ hne, map_one, one_mul]

/-- Exact degree of `orthonormalThreeTermPoly b a n` when every `a (k + 1) > 0`. -/
theorem natDegree_orthonormalThreeTermPoly {b a : ℕ → ℝ} (ha : ∀ n, 0 < a (n + 1)) (n : ℕ) :
    (orthonormalThreeTermPoly b a n).natDegree = n := by
  have hne : (Real.sqrt (∏ k ∈ Finset.range n, a (k + 1)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (Finset.prod_pos fun k _ ↦ ha k)).ne'
  rw [orthonormalThreeTermPoly_eq_C_mul_monicThreeTerm ha, natDegree_C_mul hne,
    natDegree_monicThreeTerm]

/-- Symmetric Jacobi recurrence at degree `0`: `X * p̃_0 = √(a_1) p̃_1 + b_0 p̃_0`. -/
theorem orthonormalThreeTermPoly_X_mul_zero {b a : ℕ → ℝ} (ha1 : 0 < a 1) :
    X * orthonormalThreeTermPoly b a 0 =
      C (Real.sqrt (a 1)) * orthonormalThreeTermPoly b a 1 +
        C (b 0) * orthonormalThreeTermPoly b a 0 := by
  rw [orthonormalThreeTermPoly_zero, orthonormalThreeTermPoly_one, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr ha1).ne', map_one, one_mul]; ring

/-- Symmetric Jacobi three-term recurrence for `orthonormalThreeTermPoly`:
`X * p̃_{n + 1} = √(a_{n + 2}) p̃_{n + 2} + b_{n + 1} p̃_{n + 1} + √(a_{n + 1}) p̃_n`. -/
theorem orthonormalThreeTermPoly_recurrence {b a : ℕ → ℝ} (ha : ∀ n, 0 < a (n + 1)) (n : ℕ) :
    X * orthonormalThreeTermPoly b a (n + 1) =
      C (Real.sqrt (a (n + 2))) * orthonormalThreeTermPoly b a (n + 2) +
        C (b (n + 1)) * orthonormalThreeTermPoly b a (n + 1) +
        C (Real.sqrt (a (n + 1))) * orthonormalThreeTermPoly b a n := by
  let c : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, (Real.sqrt (a (j + 1)))⁻¹
  have hc1 : Real.sqrt (a (n + 1)) * c (n + 1) = c n := by
    simp only [c, Finset.prod_range_succ]; field_simp [(Real.sqrt_pos.mpr (ha n)).ne']
  have hc2 : Real.sqrt (a (n + 2)) * c (n + 2) = c (n + 1) := by
    simp only [c, Finset.prod_range_succ]; field_simp [(Real.sqrt_pos.mpr (ha (n + 1))).ne']
  have hca : c (n + 1) * a (n + 1) = Real.sqrt (a (n + 1)) * c n := by
    rw [← hc1]; linear_combination c (n + 1) * (Real.mul_self_sqrt (ha n).le).symm
  rw [orthonormalThreeTermPoly_def, orthonormalThreeTermPoly_def, orthonormalThreeTermPoly_def]
  change X * (C (c (n + 1)) * monicThreeTerm b a (n + 1)) =
    C (Real.sqrt (a (n + 2))) * (C (c (n + 2)) * monicThreeTerm b a (n + 2)) +
      C (b (n + 1)) * (C (c (n + 1)) * monicThreeTerm b a (n + 1)) +
      C (Real.sqrt (a (n + 1))) * (C (c n) * monicThreeTerm b a n)
  have hmul := congrArg (C (c (n + 1)) * ·) (monicThreeTerm_recurrence b a n)
  calc
    X * (C (c (n + 1)) * monicThreeTerm b a (n + 1))
        = C (c (n + 1)) * (X * monicThreeTerm b a (n + 1)) := by ring
    _ = C (c (n + 1)) * monicThreeTerm b a (n + 2) +
          C (b (n + 1)) * (C (c (n + 1)) * monicThreeTerm b a (n + 1)) +
          C (c (n + 1) * a (n + 1)) * monicThreeTerm b a n := by
        rw [hmul, mul_add, mul_add, map_mul]; ring
    _ = C (Real.sqrt (a (n + 2))) * (C (c (n + 2)) * monicThreeTerm b a (n + 2)) +
          C (b (n + 1)) * (C (c (n + 1)) * monicThreeTerm b a (n + 1)) +
          C (Real.sqrt (a (n + 1))) * (C (c n) * monicThreeTerm b a n) := by
        rw [hca, ← hc2, map_mul, map_mul]; ring

end Polynomial

/-! ### Section 2: Half-Line Jacobi Operator and Bounded Favard's Theorem -/

namespace MeasureTheory

section OffDiag
variable (a : ℕ → ℝ) (ha_bdd : BddAbove (Set.range fun n ↦ a (n + 1)))

/-- Off-diagonal sequence `α ∈ ℓ^∞(ℤ; ℝ)` with `α(n) = √(a (n + 1))` for `n ≥ 0` and `0` for
`n < 0`. -/
def favardOffDiag : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨fun m : ℤ ↦ if 0 ≤ m then Real.sqrt (a (m.natAbs + 1)) else 0, by
    rcases ha_bdd with ⟨M, hM⟩; refine memℓp_infty ⟨Real.sqrt M, ?_⟩; rintro _ ⟨m, rfl⟩
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hM ⟨m.natAbs, rfl⟩)
    · simp only [hm, ↓reduceIte, norm_zero]; exact Real.sqrt_nonneg M⟩

/-- Definitional coordinate formula for `MeasureTheory.favardOffDiag`. -/
lemma favardOffDiag_def (m : ℤ) :
    favardOffDiag a ha_bdd m = if 0 ≤ m then Real.sqrt (a (m.natAbs + 1)) else 0 := by rfl

@[simp, grind =] lemma favardOffDiag_apply_natCast (k : ℕ) :
    favardOffDiag a ha_bdd (k : ℤ) = Real.sqrt (a (k + 1)) := by simp [favardOffDiag_def]

@[simp, grind =] lemma favardOffDiag_apply_zero :
    favardOffDiag a ha_bdd 0 = Real.sqrt (a 1) := favardOffDiag_apply_natCast a ha_bdd 0

@[simp, grind =] lemma favardOffDiag_apply_neg {m : ℤ} (hm : m < 0) :
    favardOffDiag a ha_bdd m = 0 := by
  rw [favardOffDiag_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hm)

end OffDiag

/-- Upper bound `‖favardOffDiag a‖ ≤ √A` whenever `a (n + 1) ≤ A` for all `n`. -/
lemma norm_favardOffDiag_le {a : ℕ → ℝ} (ha_bdd : BddAbove (Set.range fun n ↦ a (n + 1)))
    {A : ℝ} (ha_le : ∀ n, a (n + 1) ≤ A) : ‖favardOffDiag a ha_bdd‖ ≤ Real.sqrt A := by
  refine lp.norm_le_of_forall_le (Real.sqrt_nonneg A) fun m ↦ ?_
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    rw [favardOffDiag_apply_natCast, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (ha_le m)
  · rw [favardOffDiag_apply_neg a ha_bdd (not_le.mp hm), norm_zero]; exact Real.sqrt_nonneg A

section Diag
variable (b : ℕ → ℝ) (hb : BddAbove (Set.range fun n ↦ |b n|))

/-- Diagonal sequence `β ∈ ℓ^∞(ℤ; ℝ)` with `β(n) = b n` for `n ≥ 0` and `0` for `n < 0`. -/
def favardDiag : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨fun m : ℤ ↦ if 0 ≤ m then b m.natAbs else 0, by
    rcases hb with ⟨M, hM⟩
    have hM0 : 0 ≤ M := (abs_nonneg (b 0)).trans (hM ⟨0, rfl⟩)
    refine memℓp_infty ⟨M, ?_⟩; rintro _ ⟨m, rfl⟩
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte, Real.norm_eq_abs]; exact hM ⟨m.natAbs, rfl⟩
    · simp only [hm, ↓reduceIte, norm_zero]; exact hM0⟩

/-- Definitional coordinate formula for `MeasureTheory.favardDiag`. -/
lemma favardDiag_def (m : ℤ) : favardDiag b hb m = if 0 ≤ m then b m.natAbs else 0 := by rfl

@[simp, grind =] lemma favardDiag_apply_natCast (k : ℕ) :
    favardDiag b hb (k : ℤ) = b k := by simp [favardDiag_def]

@[simp, grind =] lemma favardDiag_apply_zero :
    favardDiag b hb 0 = b 0 := favardDiag_apply_natCast b hb 0

@[simp, grind =] lemma favardDiag_apply_neg {m : ℤ} (hm : m < 0) : favardDiag b hb m = 0 := by
  rw [favardDiag_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hm)

end Diag

/-- Upper bound `‖favardDiag b‖ ≤ B` whenever `|b n| ≤ B` for all `n`. -/
lemma norm_favardDiag_le {b : ℕ → ℝ} (hb : BddAbove (Set.range fun n ↦ |b n|)) {B : ℝ}
    (hb_le : ∀ n, |b n| ≤ B) : ‖favardDiag b hb‖ ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg (b 0)).trans (hb_le 0)
  refine lp.norm_le_of_forall_le hB0 fun m ↦ ?_
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm; rw [favardDiag_apply_natCast, Real.norm_eq_abs]; exact hb_le m
  · rw [favardDiag_apply_neg b hb (not_le.mp hm), norm_zero]; exact hB0

private lemma lp_single_apply_eq_ite (k j : ℕ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) j = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst h; simp
  · simp [h]

private lemma aeval_C_mul_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (c : ℝ) (p : ℝ[X]) (v : H) :
    Polynomial.aeval T ((C c * p).map (algebraMap ℝ ℂ)) v =
      (c : ℂ) • Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) v := by
  simp [Polynomial.map_mul, Polynomial.map_C, Algebra.algebraMap_eq_smul_one]

private lemma aeval_X_mul_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (p : ℝ[X]) (v : H) :
    Polynomial.aeval T ((X * p).map (algebraMap ℝ ℂ)) v =
      T (Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) v) := by simp [Polynomial.map_mul]

private lemma realSpectralPVM_halfLineJacobi_compl_Icc_eq_zero (α β : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (v : lp (fun _ : ℕ ↦ ℂ) 2) {R : ℝ} (hR : ‖β‖ + 2 * ‖α‖ ≤ R) :
    ((JacobiOperator.halfLineJacobi α β).realSpectralPVM
      (JacobiOperator.isSelfAdjoint_halfLineJacobi α β)).diag v (Set.Icc (-R) R)ᶜ = 0 := by
  have := (JacobiOperator.isSelfAdjoint_halfLineJacobi α β).isStarNormal
  have hκ : Measurable (fun z : spectrum ℂ (JacobiOperator.halfLineJacobi α β) ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [ContinuousLinearMap.realSpectralPVM_diag, Measure.map_apply hκ measurableSet_Icc.compl]
  have hempty : (fun z : spectrum ℂ (JacobiOperator.halfLineJacobi α β) ↦ (z : ℂ).re) ⁻¹'
      (Set.Icc (-R) R)ᶜ = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_not]
    have hzC : (z : ℂ) ∈ ((↑) : ℝ → ℂ) '' spectrum ℝ (JacobiOperator.halfLineJacobi α β) := by
      rw [← JacobiOperator.spectrum_complex_halfLineJacobi_eq_image_real α β]; exact z.2
    rcases hzC with ⟨x, hx, hxz⟩
    have hx_sub := JacobiOperator.spectrum_real_halfLineJacobi_subset_Icc α β hx
    rw [show (z : ℂ).re = x by rw [← hxz, Complex.ofReal_re]]
    exact ⟨by linarith [hx_sub.1], by linarith [hx_sub.2]⟩
  rw [hempty, measure_empty]

private lemma aeval_boundedBorel_id_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (p : ℂ[X]) (z : spectrum ℂ T) :
    (Polynomial.aeval
      (TauCeti.BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ T))) p) z = p.eval (z : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private lemma borelCalculus_aeval_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) [IsStarNormal T] (p : ℂ[X]) :
    T.borelCalculus (Polynomial.aeval
      (TauCeti.BoundedBorelFunction.ofContinuousMap
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ T))) p) = Polynomial.aeval T p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n c =>
    simp [Polynomial.aeval_monomial, map_mul, map_pow, T.borelCalculus_restrict_id,
      AlgHomClass.commutes]

private lemma polyInner_realSpectralPVM_diag_eq_re_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H)
    (f g : ℝ[X]) :
    polyInner ((T.realSpectralPVM hT).diag v) f g =
      (⟪Polynomial.aeval T (f.map (algebraMap ℝ ℂ)) v,
        Polynomial.aeval T (g.map (algebraMap ℝ ℂ)) v⟫_ℂ).re := by
  have := hT.isStarNormal
  let ι : TauCeti.BoundedBorelFunction (spectrum ℂ T) :=
    TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ T))
  let F := Polynomial.aeval ι (f.map (algebraMap ℝ ℂ))
  let G := Polynomial.aeval ι (g.map (algebraMap ℝ ℂ))
  have heval : ∀ (h : ℝ[X]) (z : spectrum ℂ T),
      (Polynomial.aeval ι (h.map (algebraMap ℝ ℂ))) z = ((h.eval (z : ℂ).re : ℝ) : ℂ) :=
    fun h z ↦ by
      rw [aeval_boundedBorel_id_apply, hT.mem_spectrum_eq_re z.2, Polynomial.eval_map_algebraMap,
        Complex.ofReal_re]; exact Polynomial.aeval_ofReal h (z : ℂ).re
  have hκ : Measurable (fun z : spectrum ℂ T ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  have hcomplex :
      ⟪Polynomial.aeval T (f.map (algebraMap ℝ ℂ)) v,
        Polynomial.aeval T (g.map (algebraMap ℝ ℂ)) v⟫_ℂ =
        (polyInner ((T.realSpectralPVM hT).diag v) f g : ℂ) := by
    calc
      ⟪Polynomial.aeval T (f.map (algebraMap ℝ ℂ)) v,
          Polynomial.aeval T (g.map (algebraMap ℝ ℂ)) v⟫_ℂ
          = ⟪T.borelCalculus F v, T.borelCalculus G v⟫_ℂ := by
          rw [borelCalculus_aeval_id, borelCalculus_aeval_id]
      _ = ⟪v, ContinuousLinearMap.adjoint (T.borelCalculus F) (T.borelCalculus G v)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪v, T.borelCalculus (star F * G) v⟫_ℂ := by
          rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp]
      _ = ∫ z, (star F * G) z ∂(T.diagMeasure v) := T.inner_borelCalculus_self (star F * G) v
      _ = ∫ z, (((f.eval (z : ℂ).re * g.eval (z : ℂ).re : ℝ)) : ℂ) ∂(T.diagMeasure v) :=
          integral_congr_ae (Eventually.of_forall fun z ↦ by
            rw [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.star_apply,
              heval f z, heval g z]; simp)
      _ = ((∫ z, f.eval (z : ℂ).re * g.eval (z : ℂ).re ∂(T.diagMeasure v) : ℝ) : ℂ) :=
          integral_complex_ofReal
      _ = (polyInner ((T.realSpectralPVM hT).diag v) f g : ℂ) := by
          congr 1; rw [polyInner_def, ContinuousLinearMap.realSpectralPVM_diag]
          exact (integral_map hκ.aemeasurable
            (f.continuous.mul g.continuous).aestronglyMeasurable).symm
  rw [hcomplex, Complex.ofReal_re]

section FavardOp
variable (b a : ℕ → ℝ) (hb : BddAbove (Set.range fun n ↦ |b n|))
  (ha_bdd : BddAbove (Set.range fun n ↦ a (n + 1)))

/-- Bounded self-adjoint half-line Jacobi operator on `ℓ²(ℕ; ℂ)` for `(b_n)` and `(a_{n + 1})`. -/
def favardJacobiOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  JacobiOperator.halfLineJacobi (favardOffDiag a ha_bdd) (favardDiag b hb)

/-- Definitional equality for `MeasureTheory.favardJacobiOp`. -/
lemma favardJacobiOp_def : favardJacobiOp b a hb ha_bdd =
    JacobiOperator.halfLineJacobi (favardOffDiag a ha_bdd) (favardDiag b hb) := by rfl

/-- The half-line Jacobi operator `favardJacobiOp` is self-adjoint on `ℓ²(ℕ; ℂ)`. -/
theorem isSelfAdjoint_favardJacobiOp : IsSelfAdjoint (favardJacobiOp b a hb ha_bdd) :=
  JacobiOperator.isSelfAdjoint_halfLineJacobi _ _

/-- Action of `favardJacobiOp` on `δ₀`: `J δ₀ = b₀ δ₀ + √(a₁) δ₁`. -/
theorem favardJacobiOp_single_zero :
    favardJacobiOp b a hb ha_bdd (lp.single 2 0 (1 : ℂ)) =
      (b 0 : ℂ) • lp.single 2 0 (1 : ℂ) + (Real.sqrt (a 1) : ℂ) • lp.single 2 1 (1 : ℂ) := by
  ext k; cases k with
  | zero =>
    rw [favardJacobiOp_def, JacobiOperator.halfLineJacobi_apply_zero, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; simp
  | succ m =>
    rw [favardJacobiOp_def, JacobiOperator.halfLineJacobi_apply_succ, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    cases m <;> simp

/-- Action of `favardJacobiOp` on `δ_{n + 1}`:
`J δ_{n + 1} = √(a_{n + 1}) δ_n + b_{n + 1} δ_{n + 1} + √(a_{n + 2}) δ_{n + 2}`. -/
theorem favardJacobiOp_single_succ (n : ℕ) :
    favardJacobiOp b a hb ha_bdd (lp.single 2 (n + 1) (1 : ℂ)) =
      (Real.sqrt (a (n + 1)) : ℂ) • lp.single 2 n (1 : ℂ) +
        (b (n + 1) : ℂ) • lp.single 2 (n + 1) (1 : ℂ) +
        (Real.sqrt (a (n + 2)) : ℂ) • lp.single 2 (n + 2) (1 : ℂ) := by
  ext k; cases k with
  | zero =>
    rw [favardJacobiOp_def, JacobiOperator.halfLineJacobi_apply_zero, lp.coeFn_add, lp.coeFn_add,
      Pi.add_apply, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    cases n <;> simp
  | succ m =>
    rw [favardJacobiOp_def, JacobiOperator.halfLineJacobi_apply_succ, lp.coeFn_add, lp.coeFn_add,
      Pi.add_apply, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      favardOffDiag_apply_natCast, favardOffDiag_apply_natCast, favardDiag_apply_natCast]
    simp only [lp_single_apply_eq_ite]
    by_cases h1 : m + 1 = n
    · subst h1; simp [show m + 2 = m + 1 + 1 by omega, show m ≠ m + 1 + 1 by omega]
    · by_cases h2 : m = n
      · subst h2; simp
      · by_cases h3 : m = n + 1
        · subst h3; simp [show n + 1 + 1 ≠ n by omega]
        · simp [h1, h2, show m + 2 ≠ n + 1 by omega, show m ≠ n + 1 by omega]

/-- The Favard spectral measure on `ℝ`: the diagonal spectral measure of `favardJacobiOp` at `δ₀`.
-/
def favardMeasure : Measure ℝ :=
  ((favardJacobiOp b a hb ha_bdd).realSpectralPVM
    (isSelfAdjoint_favardJacobiOp b a hb ha_bdd)).diag (lp.single 2 0 (1 : ℂ))

/-- Definitional equality for `MeasureTheory.favardMeasure`. -/
lemma favardMeasure_def : favardMeasure b a hb ha_bdd =
    ((favardJacobiOp b a hb ha_bdd).realSpectralPVM
      (isSelfAdjoint_favardJacobiOp b a hb ha_bdd)).diag (lp.single 2 0 (1 : ℂ)) := by rfl

/-- `favardMeasure` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_favardMeasure :
    IsProbabilityMeasure (favardMeasure b a hb ha_bdd) := by
  refine ⟨?_⟩
  rw [favardMeasure_def, TauCeti.ProjValMeasure.diag_univ, ← ofReal_norm,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, ENNReal.ofReal_one, one_pow]

/-- Every `favardMeasure` has finite moments of all orders. -/
theorem hasFiniteMoments_favardMeasure : HasFiniteMoments (favardMeasure b a hb ha_bdd) := by
  have := isProbabilityMeasure_favardMeasure b a hb ha_bdd
  let R := ‖favardDiag b hb‖ + 2 * ‖favardOffDiag a ha_bdd‖
  refine hasFiniteMoments_of_ae_abs_le (R := R) ?_
  rw [ae_iff, show {x : ℝ | ¬ |x| ≤ R} = (Set.Icc (-R) R)ᶜ by ext x; simp [abs_le]]
  exact realSpectralPVM_halfLineJacobi_compl_Icc_eq_zero _ _ _ le_rfl

/-- Polynomial functional calculus bridge: for real polynomials `f, g`, `polyInner μ f g` equals
the real part of `⟪f(J) δ₀, g(J) δ₀⟫_ℂ`. -/
theorem polyInner_favardMeasure_eq_re_inner (f g : ℝ[X]) :
    polyInner (favardMeasure b a hb ha_bdd) f g =
      (⟪Polynomial.aeval (favardJacobiOp b a hb ha_bdd) (f.map (algebraMap ℝ ℂ))
          (lp.single 2 0 (1 : ℂ)),
        Polynomial.aeval (favardJacobiOp b a hb ha_bdd) (g.map (algebraMap ℝ ℂ))
          (lp.single 2 0 (1 : ℂ))⟫_ℂ).re := by
  rw [favardMeasure_def]; exact polyInner_realSpectralPVM_diag_eq_re_inner _ _ _ f g

/-- Polynomial generation of the standard orthonormal basis: `p̃_n(J) δ₀ = δ_n`. -/
theorem aeval_orthonormalThreeTermPoly_favardJacobiOp (ha_pos : ∀ n, 0 < a (n + 1)) (n : ℕ) :
    Polynomial.aeval (favardJacobiOp b a hb ha_bdd)
        ((orthonormalThreeTermPoly b a n).map (algebraMap ℝ ℂ)) (lp.single 2 0 (1 : ℂ)) =
      lp.single 2 n (1 : ℂ) := by
  let J := favardJacobiOp b a hb ha_bdd
  let δ : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun k ↦ lp.single 2 k (1 : ℂ)
  suffices hpair :
      Polynomial.aeval J ((orthonormalThreeTermPoly b a n).map (algebraMap ℝ ℂ)) (δ 0) = δ n ∧
        Polynomial.aeval J ((orthonormalThreeTermPoly b a (n + 1)).map (algebraMap ℝ ℂ)) (δ 0) =
          δ (n + 1) from hpair.1
  induction n with
  | zero =>
    have h0 : Polynomial.aeval J
        ((orthonormalThreeTermPoly b a 0).map (algebraMap ℝ ℂ)) (δ 0) = δ 0 := by
      simp [orthonormalThreeTermPoly_zero]
    refine ⟨h0, ?_⟩
    have hrec := congrArg (fun p ↦ Polynomial.aeval J (p.map (algebraMap ℝ ℂ)) (δ 0))
      (orthonormalThreeTermPoly_X_mul_zero (b := b) (ha_pos 0))
    rw [aeval_X_mul_apply, h0, favardJacobiOp_single_zero, Polynomial.map_add, map_add,
      add_apply, aeval_C_mul_apply, aeval_C_mul_apply, h0] at hrec
    have hsmul : (Real.sqrt (a 1) : ℂ) •
        Polynomial.aeval J ((orthonormalThreeTermPoly b a 1).map (algebraMap ℝ ℂ)) (δ 0) =
        (Real.sqrt (a 1) : ℂ) • δ 1 := by
      rw [add_comm] at hrec; exact (add_right_cancel hrec).symm
    exact smul_right_injective _
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ha_pos 0)).ne') hsmul
  | succ n ih =>
    refine ⟨ih.2, ?_⟩; rcases ih with ⟨ih0, ih1⟩
    have hrec := congrArg (fun p ↦ Polynomial.aeval J (p.map (algebraMap ℝ ℂ)) (δ 0))
      (orthonormalThreeTermPoly_recurrence (b := b) ha_pos n)
    rw [aeval_X_mul_apply, ih1, favardJacobiOp_single_succ, Polynomial.map_add, Polynomial.map_add,
      map_add, map_add, add_apply, add_apply,
      aeval_C_mul_apply, aeval_C_mul_apply, aeval_C_mul_apply, ih1, ih0] at hrec
    have hsmul : (Real.sqrt (a (n + 2)) : ℂ) •
        Polynomial.aeval J ((orthonormalThreeTermPoly b a (n + 2)).map (algebraMap ℝ ℂ)) (δ 0) =
        (Real.sqrt (a (n + 2)) : ℂ) • δ (n + 2) := by
      refine add_right_cancel (b := (b (n + 1) : ℂ) • δ (n + 1) +
        (Real.sqrt (a (n + 1)) : ℂ) • δ n) ?_
      calc
        _ = (Real.sqrt (a (n + 2)) : ℂ) • Polynomial.aeval J
              ((orthonormalThreeTermPoly b a (n + 2)).map (algebraMap ℝ ℂ)) (δ 0) +
              (b (n + 1) : ℂ) • δ (n + 1) + (Real.sqrt (a (n + 1)) : ℂ) • δ n := by abel
        _ = (Real.sqrt (a (n + 1)) : ℂ) • δ n + (b (n + 1) : ℂ) • δ (n + 1) +
              (Real.sqrt (a (n + 2)) : ℂ) • δ (n + 2) := hrec.symm
        _ = _ := by abel
    exact smul_right_injective _
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ha_pos (n + 1))).ne') hsmul

/-- **Bounded Favard's Theorem (orthonormal form)**: `orthonormalThreeTermPoly b a` forms an
orthonormal polynomial system for `favardMeasure b a hb ha_bdd`. -/
theorem isOrthonormalPolySystem_orthonormalThreeTermPoly_favardMeasure
    (ha_pos : ∀ n, 0 < a (n + 1)) :
    IsOrthonormalPolySystem (favardMeasure b a hb ha_bdd) (orthonormalThreeTermPoly b a) := by
  rw [isOrthonormalPolySystem_iff]
  refine ⟨fun n ↦ memLp_two_eval_of_hasFiniteMoments
    (hasFiniteMoments_favardMeasure b a hb ha_bdd) _, fun m n ↦ ?_⟩
  rw [polyInner_favardMeasure_eq_re_inner,
    aeval_orthonormalThreeTermPoly_favardJacobiOp b a hb ha_bdd ha_pos m,
    aeval_orthonormalThreeTermPoly_favardJacobiOp b a hb ha_bdd ha_pos n, lp.inner_single_left]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn]

/-- **Bounded Favard's Theorem (monic orthogonality)**: the monic recurrence polynomials are
pairwise orthogonal for `favardMeasure`, with squared `L²` norm `∏ k < n, a (k + 1)`. -/
theorem favard_monic_orthogonality (ha_pos : ∀ n, 0 < a (n + 1)) (m n : ℕ) :
    polyInner (favardMeasure b a hb ha_bdd)
        (monicThreeTerm b a m) (monicThreeTerm b a n) =
      if m = n then ∏ k ∈ Finset.range n, a (k + 1) else 0 := by
  have horth := isOrthonormalPolySystem_orthonormalThreeTermPoly_favardMeasure b a hb ha_bdd ha_pos
  rw [monicThreeTerm_eq_C_mul_orthonormalThreeTermPoly ha_pos m,
    monicThreeTerm_eq_C_mul_orthonormalThreeTermPoly ha_pos n,
    polyInner_C_mul_left, polyInner_C_mul_right, horth.polyInner_eq m n]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte, mul_one]
    exact Real.mul_self_sqrt (Finset.prod_nonneg fun k _ ↦ (ha_pos k).le)
  · simp [hmn]

/-- Strict positivity of the squared `L²` norm of each monic recurrence polynomial against
`favardMeasure`. -/
theorem favard_monic_norm_pos (ha_pos : ∀ n, 0 < a (n + 1)) (n : ℕ) :
    0 < polyInner (favardMeasure b a hb ha_bdd)
      (monicThreeTerm b a n) (monicThreeTerm b a n) := by
  rw [favard_monic_orthogonality b a hb ha_bdd ha_pos n n]
  simp only [↓reduceIte]; exact Finset.prod_pos fun k _ ↦ ha_pos k

end FavardOp

/-- Support localization of `favardMeasure`: if `|b n| ≤ B` and `a (n + 1) ≤ A` for all `n`, then
`favardMeasure` assigns measure zero to `[-(B + 2 √A), B + 2 √A]ᶜ`. -/
theorem favardMeasure_compl_Icc_eq_zero {b a : ℕ → ℝ}
    (hb : BddAbove (Set.range fun n ↦ |b n|))
    (ha_bdd : BddAbove (Set.range fun n ↦ a (n + 1))) {B A : ℝ}
    (hb_le : ∀ n, |b n| ≤ B) (ha_le : ∀ n, a (n + 1) ≤ A) :
    favardMeasure b a hb ha_bdd
      (Set.Icc (-(B + 2 * Real.sqrt A)) (B + 2 * Real.sqrt A))ᶜ = 0 :=
  realSpectralPVM_halfLineJacobi_compl_Icc_eq_zero _ _ _
    (by linarith [norm_favardDiag_le hb hb_le, norm_favardOffDiag_le ha_bdd ha_le])

/-- Unit-interval support localization: if `b = 0` and `a (n + 1) ≤ 1 / 4` for all `n`, then
`favardMeasure` is supported on `[-1, 1]`. -/
theorem favardMeasure_compl_Icc_one_eq_zero {b a : ℕ → ℝ}
    (hb : BddAbove (Set.range fun n ↦ |b n|))
    (ha_bdd : BddAbove (Set.range fun n ↦ a (n + 1)))
    (hb0 : ∀ n, b n = 0) (ha_le : ∀ n, a (n + 1) ≤ 1 / 4) :
    favardMeasure b a hb ha_bdd (Set.Icc (-1) 1)ᶜ = 0 := by
  have h1 : (0 : ℝ) + 2 * Real.sqrt (1 / 4) = 1 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have h := favardMeasure_compl_Icc_eq_zero hb ha_bdd (B := 0) (A := 1 / 4)
    (fun n ↦ by simp [hb0 n]) ha_le
  rwa [h1] at h

private lemma rescaled_eq_C_mul_monicThreeTerm {q : ℕ → ℝ[X]} {A B b : ℕ → ℝ} {c₀ : ℝ}
    (hq0 : q 0 = C c₀) (hq_zero : X * q 0 = C (A 0) * q 1 + C (b 0) * q 0)
    (hq_rec : ∀ n, X * q (n + 1) =
      C (A (n + 1)) * q (n + 2) + C (b (n + 1)) * q (n + 1) + C (B (n + 1)) * q n)
    (hA_ne : ∀ n, A n ≠ 0) (n : ℕ) :
    q n = C (c₀ * (∏ k ∈ Finset.range n, A k)⁻¹) *
      monicThreeTerm b (fun k ↦ match k with | 0 => 0 | j + 1 => A j * B (j + 1)) n := by
  let a : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | j + 1 => A j * B (j + 1)
  let s : ℕ → ℝ := fun k ↦ c₀ * (∏ j ∈ Finset.range k, A j)⁻¹
  suffices hpair :
      q n = C (s n) * monicThreeTerm b a n ∧
        q (n + 1) = C (s (n + 1)) * monicThreeTerm b a (n + 1) from hpair.1
  induction n with
  | zero =>
    refine ⟨by simp [s, hq0], ?_⟩
    have h1 : C (A 0) * q 1 = C c₀ * (X - C (b 0)) := by
      have := hq_zero; rw [hq0] at this; linear_combination -this
    have hmul := congrArg (C (A 0)⁻¹ * ·) h1
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hA_ne 0), map_one, one_mul] at hmul
    rw [hmul, monicThreeTerm_one, show s 1 = c₀ * (A 0)⁻¹ by simp [s], map_mul]; ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩; rcases ih with ⟨ih0, ih1⟩
    have hs_prev : s (n + 1) * A n = s n := by
      simp only [s, Finset.prod_range_succ, mul_inv]; field_simp [hA_ne n]
    have h2 : C (A (n + 1)) * q (n + 2) = C (s (n + 1)) * monicThreeTerm b a (n + 2) := by
      have hstep := hq_rec n; rw [ih0, ih1] at hstep
      have hB : C (B (n + 1)) * (C (s n) * monicThreeTerm b a n) =
          C (s (n + 1)) * (C (a (n + 1)) * monicThreeTerm b a n) := by
        rw [← hs_prev]; simp only [a, ← mul_assoc, ← map_mul]; congr 2; ring
      rw [monicThreeTerm_add_two]; linear_combination -hstep - hB
    have hmul := congrArg (C (A (n + 1))⁻¹ * ·) h2
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hA_ne (n + 1)), map_one, one_mul] at hmul
    rw [hmul]; simp only [s, Finset.prod_range_succ, mul_inv, ← mul_assoc, ← map_mul]
    congr 2; ring

/-- **General Rescaled Bounded Favard Theorem**: any polynomial sequence `(q_n)` with `q_0 = c_0`
(`c_0 ≠ 0`) obeying `X q_0 = A_0 q_1 + b_0 q_0` and
`X q_{n + 1} = A_{n + 1} q_{n + 2} + b_{n + 1} q_{n + 1} + B_{n + 1} q_n` with `A_n ≠ 0`,
`0 < A_n B_{n + 1} ≤ A_max`, and `|b_n| ≤ B_max` is orthogonal for a Borel probability measure
supported on `[-(B_max + 2 √A_max), B_max + 2 √A_max]`. -/
theorem favard_exists_measure_Icc {q : ℕ → ℝ[X]} {A B b : ℕ → ℝ} {c₀ B_max A_max : ℝ}
    (hc₀ : c₀ ≠ 0) (hq0 : q 0 = C c₀) (hq_zero : X * q 0 = C (A 0) * q 1 + C (b 0) * q 0)
    (hq_rec : ∀ n, X * q (n + 1) =
      C (A (n + 1)) * q (n + 2) + C (b (n + 1)) * q (n + 1) + C (B (n + 1)) * q n)
    (hA_ne : ∀ n, A n ≠ 0) (hAB_pos : ∀ n, 0 < A n * B (n + 1))
    (hAB_le : ∀ n, A n * B (n + 1) ≤ A_max) (hb_le : ∀ n, |b n| ≤ B_max) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ HasFiniteMoments μ ∧
      μ (Set.Icc (-(B_max + 2 * Real.sqrt A_max)) (B_max + 2 * Real.sqrt A_max))ᶜ = 0 ∧
      (∀ m n, m ≠ n → polyInner μ (q m) (q n) = 0) ∧ ∀ n, 0 < polyInner μ (q n) (q n) := by
  let a : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | j + 1 => A j * B (j + 1)
  have hb_bdd : BddAbove (Set.range fun n ↦ |b n|) := ⟨B_max, by rintro _ ⟨n, rfl⟩; exact hb_le n⟩
  have ha_pos : ∀ n, 0 < a (n + 1) := hAB_pos
  have ha_bdd : BddAbove (Set.range fun n ↦ a (n + 1)) :=
    ⟨A_max, by rintro _ ⟨n, rfl⟩; exact hAB_le n⟩
  refine ⟨favardMeasure b a hb_bdd ha_bdd, isProbabilityMeasure_favardMeasure b a hb_bdd ha_bdd,
    hasFiniteMoments_favardMeasure b a hb_bdd ha_bdd,
    favardMeasure_compl_Icc_eq_zero hb_bdd ha_bdd hb_le hAB_le, ?_, ?_⟩
  · intro m n hmn
    rw [rescaled_eq_C_mul_monicThreeTerm hq0 hq_zero hq_rec hA_ne m,
      rescaled_eq_C_mul_monicThreeTerm hq0 hq_zero hq_rec hA_ne n,
      polyInner_C_mul_left, polyInner_C_mul_right,
      favard_monic_orthogonality b a hb_bdd ha_bdd ha_pos m n]
    simp [hmn]
  · intro n
    rw [rescaled_eq_C_mul_monicThreeTerm hq0 hq_zero hq_rec hA_ne n,
      polyInner_C_mul_left, polyInner_C_mul_right, ← mul_assoc]
    have hs_ne : c₀ * (∏ k ∈ Finset.range n, A k)⁻¹ ≠ 0 :=
      mul_ne_zero hc₀ (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_ne k))
    exact mul_pos (mul_self_pos.mpr hs_ne) (favard_monic_norm_pos b a hb_bdd ha_bdd ha_pos n)

/-- Specialization of `favard_exists_measure_Icc` to symmetric (`b = 0`) recurrences with
`0 < A_n B_{n + 1} ≤ 1 / 4`, yielding a Borel probability measure supported on `[-1, 1]`. -/
theorem favard_exists_measure_Icc_one {q : ℕ → ℝ[X]} {A B : ℕ → ℝ} {c₀ : ℝ}
    (hc₀ : c₀ ≠ 0) (hq0 : q 0 = C c₀) (hq_zero : X * q 0 = C (A 0) * q 1)
    (hq_rec : ∀ n, X * q (n + 1) = C (A (n + 1)) * q (n + 2) + C (B (n + 1)) * q n)
    (hA_ne : ∀ n, A n ≠ 0) (hAB_pos : ∀ n, 0 < A n * B (n + 1))
    (hAB_le : ∀ n, A n * B (n + 1) ≤ 1 / 4) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ HasFiniteMoments μ ∧
      μ (Set.Icc (-1) 1)ᶜ = 0 ∧
      (∀ m n, m ≠ n → polyInner μ (q m) (q n) = 0) ∧ ∀ n, 0 < polyInner μ (q n) (q n) := by
  have h1 : (0 : ℝ) + 2 * Real.sqrt (1 / 4) = 1 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have h := favard_exists_measure_Icc (b := fun _ ↦ 0) (B_max := 0) (A_max := 1 / 4)
    hc₀ hq0 (by simpa using hq_zero) (fun n ↦ by simpa using hq_rec n) hA_ne hAB_pos hAB_le
    (fun _ ↦ by simp)
  simpa only [h1] using h

/-! ### Section 3: Sharpness Counterexamples -/

private lemma polyInner_monic_zero_two_eq {μ : Measure ℝ} {b a : ℕ → ℝ} (hμ : HasFiniteMoments μ)
    (hb0 : b 0 = 0) (hb1 : b 1 = 0) :
    polyInner μ (monicThreeTerm b a 0) (monicThreeTerm b a 2) =
      polyInner μ X X - a 1 * polyInner μ 1 1 := by
  have hp1 : monicThreeTerm b a 1 = X := by
    rw [monicThreeTerm_one, hb0, map_zero, sub_zero]
  have hp2 : monicThreeTerm b a 2 = X * X - C (a 1) * 1 := by
    rw [monicThreeTerm_add_two, hb1, map_zero, sub_zero, hp1, monicThreeTerm_zero]
  rw [monicThreeTerm_zero, hp2, polyInner_sub_right hμ, polyInner_C_mul_right,
    ← polyInner_mul_left_comm μ X 1 X, mul_one]

/-- Sharpness of positivity `a₁ > 0`: when `b₀ = b₁ = 0` and `a₁ ≤ 0`, no finite-moment Borel
measure makes `p₀` orthogonal to `p₂` while assigning strictly positive squared norms to `p₀` and
`p₁`. -/
theorem not_exists_measure_orthogonal_of_nonpos_a1 {b a : ℕ → ℝ}
    (hb0 : b 0 = 0) (hb1 : b 1 = 0) (ha1 : a 1 ≤ 0) :
    ¬ ∃ μ : Measure ℝ, HasFiniteMoments μ ∧
      polyInner μ (monicThreeTerm b a 0) (monicThreeTerm b a 2) = 0 ∧
      0 < polyInner μ (monicThreeTerm b a 0) (monicThreeTerm b a 0) ∧
      0 < polyInner μ (monicThreeTerm b a 1) (monicThreeTerm b a 1) := by
  rintro ⟨μ, hμ, h02, h00, h11⟩
  rw [polyInner_monic_zero_two_eq hμ hb0 hb1] at h02
  rw [monicThreeTerm_zero] at h00
  rw [monicThreeTerm_one, hb0, map_zero, sub_zero] at h11
  have hnonneg : 0 ≤ (-a 1) * polyInner μ 1 1 := mul_nonneg (neg_nonneg.mpr ha1) h00.le
  linarith

/-- Sharpness of support localization on `[-1, 1]`: when `b₀ = b₁ = 0` and `1 < a₁`, no
finite-moment Borel measure supported on `[-1, 1]` with `0 < ⟨p₀, p₀⟩_μ` can make `p₀` orthogonal
to `p₂`. -/
theorem not_exists_measure_Icc_one_orthogonal_of_one_lt_a1 {b a : ℕ → ℝ}
    (hb0 : b 0 = 0) (hb1 : b 1 = 0) (ha1 : 1 < a 1) :
    ¬ ∃ μ : Measure ℝ, HasFiniteMoments μ ∧
      μ (Set.Icc (-1) 1)ᶜ = 0 ∧
      0 < polyInner μ (monicThreeTerm b a 0) (monicThreeTerm b a 0) ∧
      polyInner μ (monicThreeTerm b a 0) (monicThreeTerm b a 2) = 0 := by
  rintro ⟨μ, hμ, hsupp, h00, h02⟩
  rw [polyInner_monic_zero_two_eq hμ hb0 hb1] at h02
  rw [monicThreeTerm_zero] at h00
  have hmem : ∀ᵐ x ∂μ, x ∈ Set.Icc (-1 : ℝ) 1 := by rw [ae_iff]; exact hsupp
  have hae : ∀ᵐ x ∂μ,
      (X : ℝ[X]).eval x * (X : ℝ[X]).eval x ≤ (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval x :=
    hmem.mono fun x hx ↦ by simp only [eval_X, eval_one, mul_one]; nlinarith [hx.1, hx.2]
  have hle : polyInner μ X X ≤ polyInner μ 1 1 := by
    rw [polyInner_def, polyInner_def]
    exact integral_mono_ae (integrable_mul_eval_of_hasFiniteMoments hμ X X)
      (integrable_mul_eval_of_hasFiniteMoments hμ 1 1) hae
  nlinarith

end MeasureTheory

/-! ### Section 4: Associated Ultraspherical Polynomials -/

namespace Polynomial

/-- Associated ultraspherical polynomials `q_n^{ν, c₀}(X) ∈ K[X]` over a characteristic-zero field
`K`, defined via `q_0 = 1`, `q_1 = (2(ν + c₀) / (2ν + c₀)) X`, and the three-term recurrence. -/
def assocUltrasphericalPoly (K : Type*) [Field K] [CharZero K] (ν c₀ : K) : ℕ → K[X]
  | 0 => 1
  | 1 => C (2 * (ν + c₀) / (2 * ν + c₀)) * X
  | n + 2 =>
      C (2 * ((n : K) + 1 + ν + c₀) / ((n : K) + 1 + 2 * ν + c₀)) * X *
          assocUltrasphericalPoly K ν c₀ (n + 1) -
        C (((n : K) + 1 + c₀) / ((n : K) + 1 + 2 * ν + c₀)) *
          assocUltrasphericalPoly K ν c₀ n

section AssocUltraspherical
variable (K : Type*) [Field K] [CharZero K] (ν c₀ : K)

/-- Definitional case split for `Polynomial.assocUltrasphericalPoly`. -/
lemma assocUltrasphericalPoly_def (n : ℕ) :
    assocUltrasphericalPoly K ν c₀ n =
      match n with
      | 0 => 1
      | 1 => C (2 * (ν + c₀) / (2 * ν + c₀)) * X
      | k + 2 =>
          C (2 * ((k : K) + 1 + ν + c₀) / ((k : K) + 1 + 2 * ν + c₀)) * X *
              assocUltrasphericalPoly K ν c₀ (k + 1) -
            C (((k : K) + 1 + c₀) / ((k : K) + 1 + 2 * ν + c₀)) *
              assocUltrasphericalPoly K ν c₀ k := by rcases n with _ | _ | k <;> rfl

@[simp, grind =] lemma assocUltrasphericalPoly_zero :
    assocUltrasphericalPoly K ν c₀ 0 = 1 := by rfl

@[simp, grind =] lemma assocUltrasphericalPoly_one :
    assocUltrasphericalPoly K ν c₀ 1 = C (2 * (ν + c₀) / (2 * ν + c₀)) * X := by rfl

/-- Recursive step for `Polynomial.assocUltrasphericalPoly`. -/
lemma assocUltrasphericalPoly_add_two (n : ℕ) :
    assocUltrasphericalPoly K ν c₀ (n + 2) =
      C (2 * ((n : K) + 1 + ν + c₀) / ((n : K) + 1 + 2 * ν + c₀)) * X *
          assocUltrasphericalPoly K ν c₀ (n + 1) -
        C (((n : K) + 1 + c₀) / ((n : K) + 1 + 2 * ν + c₀)) *
          assocUltrasphericalPoly K ν c₀ n := by rfl

end AssocUltraspherical

/-- Cleared three-term recurrence for `assocUltrasphericalPoly K ν c₀`:
`(n + 1 + 2ν + c₀) q_{n + 2} + (n + 1 + c₀) q_n = 2(n + 1 + ν + c₀) X q_{n + 1}` whenever
`n + 1 + 2ν + c₀ ≠ 0`. -/
theorem assocUltrasphericalPoly_recurrence {K : Type*} [Field K] [CharZero K] {ν c₀ : K} {n : ℕ}
    (hden : (n : K) + 1 + 2 * ν + c₀ ≠ 0) :
    C ((n : K) + 1 + 2 * ν + c₀) * assocUltrasphericalPoly K ν c₀ (n + 2) +
        C ((n : K) + 1 + c₀) * assocUltrasphericalPoly K ν c₀ n =
      C (2 * ((n : K) + 1 + ν + c₀)) * X * assocUltrasphericalPoly K ν c₀ (n + 1) := by
  rw [assocUltrasphericalPoly_add_two, mul_sub]
  have h1 : C ((n : K) + 1 + 2 * ν + c₀) *
      (C (2 * ((n : K) + 1 + ν + c₀) / ((n : K) + 1 + 2 * ν + c₀)) * X *
        assocUltrasphericalPoly K ν c₀ (n + 1)) =
      C (2 * ((n : K) + 1 + ν + c₀)) * X * assocUltrasphericalPoly K ν c₀ (n + 1) := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hden]
  have h2 : C ((n : K) + 1 + 2 * ν + c₀) *
      (C (((n : K) + 1 + c₀) / ((n : K) + 1 + 2 * ν + c₀)) *
        assocUltrasphericalPoly K ν c₀ n) =
      C ((n : K) + 1 + c₀) * assocUltrasphericalPoly K ν c₀ n := by
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hden]
  rw [h1, h2]; ring

private lemma assocUltrasphericalPoly_ne_zero_and_natDegree {ν c₀ : ℝ} (hν : 0 < ν) (hc₀ : 0 < c₀)
    (n : ℕ) :
    (assocUltrasphericalPoly ℝ ν c₀ n ≠ 0 ∧ (assocUltrasphericalPoly ℝ ν c₀ n).natDegree = n) ∧
      (assocUltrasphericalPoly ℝ ν c₀ (n + 1) ≠ 0 ∧
        (assocUltrasphericalPoly ℝ ν c₀ (n + 1)).natDegree = n + 1) := by
  induction n with
  | zero =>
    refine ⟨⟨one_ne_zero, natDegree_one⟩, ?_⟩
    have hc : 2 * (ν + c₀) / (2 * ν + c₀) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    rw [assocUltrasphericalPoly_one]
    exact ⟨mul_ne_zero (C_ne_zero.mpr hc) X_ne_zero, by rw [natDegree_C_mul hc, natDegree_X]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩; rcases ih with ⟨⟨hne0, hd0⟩, ⟨hne1, hd1⟩⟩
    have hα : 2 * ((n : ℝ) + 1 + ν + c₀) / ((n : ℝ) + 1 + 2 * ν + c₀) ≠ 0 :=
      (div_pos (by positivity) (by positivity)).ne'
    have hterm1_ne : C (2 * ((n : ℝ) + 1 + ν + c₀) / ((n : ℝ) + 1 + 2 * ν + c₀)) * X *
        assocUltrasphericalPoly ℝ ν c₀ (n + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hα) X_ne_zero) hne1
    have hterm1_deg : (C (2 * ((n : ℝ) + 1 + ν + c₀) / ((n : ℝ) + 1 + 2 * ν + c₀)) * X *
        assocUltrasphericalPoly ℝ ν c₀ (n + 1)).natDegree = n + 2 := by
      rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hα) X_ne_zero) hne1, natDegree_C_mul hα,
        natDegree_X, hd1]; ring
    have hlt :
        (C (((n : ℝ) + 1 + c₀) / ((n : ℝ) + 1 + 2 * ν + c₀)) *
          assocUltrasphericalPoly ℝ ν c₀ n).degree <
        (C (2 * ((n : ℝ) + 1 + ν + c₀) / ((n : ℝ) + 1 + 2 * ν + c₀)) * X *
          assocUltrasphericalPoly ℝ ν c₀ (n + 1)).degree := by
      rw [degree_eq_natDegree hterm1_ne, hterm1_deg]
      refine degree_le_natDegree.trans_lt ?_
      exact_mod_cast (natDegree_C_mul_le _ _).trans_lt (by rw [hd0]; omega)
    rw [assocUltrasphericalPoly_add_two]
    have hdeg_eq := degree_sub_eq_left_of_degree_lt hlt
    rw [degree_eq_natDegree hterm1_ne, hterm1_deg] at hdeg_eq
    have hne2 :
        C (2 * ((n : ℝ) + 1 + ν + c₀) / ((n : ℝ) + 1 + 2 * ν + c₀)) * X *
            assocUltrasphericalPoly ℝ ν c₀ (n + 1) -
          C (((n : ℝ) + 1 + c₀) / ((n : ℝ) + 1 + 2 * ν + c₀)) *
            assocUltrasphericalPoly ℝ ν c₀ n ≠ 0 := by
      intro h0; rw [h0, degree_zero] at hdeg_eq; exact WithBot.bot_ne_coe hdeg_eq
    rw [degree_eq_natDegree hne2] at hdeg_eq
    exact ⟨hne2, WithBot.coe_injective hdeg_eq⟩

/-- Every real associated ultraspherical polynomial with `0 < ν` and `0 < c₀` is nonzero. -/
theorem assocUltrasphericalPoly_ne_zero {ν c₀ : ℝ} (hν : 0 < ν) (hc₀ : 0 < c₀) (n : ℕ) :
    assocUltrasphericalPoly ℝ ν c₀ n ≠ 0 :=
  (assocUltrasphericalPoly_ne_zero_and_natDegree hν hc₀ n).1.1

/-- Every real associated ultraspherical polynomial with `0 < ν` and `0 < c₀` has exact degree
`n`. -/
theorem natDegree_assocUltrasphericalPoly {ν c₀ : ℝ} (hν : 0 < ν) (hc₀ : 0 < c₀) (n : ℕ) :
    (assocUltrasphericalPoly ℝ ν c₀ n).natDegree = n :=
  (assocUltrasphericalPoly_ne_zero_and_natDegree hν hc₀ n).1.2

/-- **Orthogonality of associated ultraspherical polynomials on `[-1, 1]`**: for `ν ≥ 1` and
`c₀ > 0`, there exists a Borel probability measure `μ` with finite moments supported on `[-1, 1]`
making `(assocUltrasphericalPoly ℝ ν c₀ n)_{n ≥ 0}` orthogonal with strictly positive norms. -/
theorem assocUltrasphericalPoly_orthogonality_Icc {ν c₀ : ℝ} (hν : 1 ≤ ν) (hc₀ : 0 < c₀) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ HasFiniteMoments μ ∧
      μ (Set.Icc (-1) 1)ᶜ = 0 ∧
      (∀ m n, m ≠ n →
        polyInner μ (assocUltrasphericalPoly ℝ ν c₀ m)
          (assocUltrasphericalPoly ℝ ν c₀ n) = 0) ∧
      ∀ n, 0 < polyInner μ (assocUltrasphericalPoly ℝ ν c₀ n)
        (assocUltrasphericalPoly ℝ ν c₀ n) := by
  let A : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2 * ν + c₀) / (2 * ((n : ℝ) + ν + c₀))
  let B : ℕ → ℝ := fun n ↦ ((n : ℝ) + c₀) / (2 * ((n : ℝ) + ν + c₀))
  have hν0 : 0 < ν := by linarith
  refine favard_exists_measure_Icc_one (A := A) (B := B) (c₀ := 1) one_ne_zero
    (by simp) ?_ ?_ ?_ ?_ ?_
  · rw [assocUltrasphericalPoly_zero, assocUltrasphericalPoly_one, mul_one, ← mul_assoc, ← map_mul]
    have hprod : A 0 * (2 * (ν + c₀) / (2 * ν + c₀)) = 1 := by
      dsimp only [A]; simp only [Nat.cast_zero, zero_add]
      field_simp [show 2 * ν + c₀ ≠ 0 by linarith, show ν + c₀ ≠ 0 by linarith]
    rw [hprod, map_one, one_mul]
  · intro n
    have hcleared := assocUltrasphericalPoly_recurrence (K := ℝ) (ν := ν) (c₀ := c₀) (n := n)
      (by positivity)
    have hmul := congrArg (C (2 * ((n : ℝ) + 1 + ν + c₀))⁻¹ * ·) hcleared
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul] at hmul
    rw [← hmul]; dsimp only [A, B]; push_cast
    congr 1 <;> congr 1 <;> congr 1 <;> ring
  · intro n; exact (div_pos (by positivity) (by positivity)).ne'
  · intro n; exact mul_pos (div_pos (by positivity) (by positivity))
      (div_pos (by positivity) (by positivity))
  · intro n
    dsimp only [A, B]
    have hd1 : 0 < (n : ℝ) + ν + c₀ := by positivity
    have hd2 : 0 < ((n + 1 : ℕ) : ℝ) + ν + c₀ := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast; nlinarith [mul_nonneg hν0.le (sub_nonneg.mpr hν)]

end Polynomial
