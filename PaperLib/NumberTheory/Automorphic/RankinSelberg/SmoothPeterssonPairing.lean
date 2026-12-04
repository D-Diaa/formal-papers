/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.LocalIwasawa
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothPeterssonLevel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Petersson Equivalence Criteria and Finite-Adelic Smooth Realizations

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothPeterssonLevel`
and `PaperLib.NumberTheory.Automorphic.RankinSelberg.LocalIwasawa`, this module proves the
Petersson pairing
equivalence criterion for smoothed cusp forms, defines the adelically invariant submodule of
finite-adelically smooth vectors together with its canonical level-independent smooth realization,
and constructs open compact principal congruence subgroups of $\mathrm{GL}_n(\mathbb{A}_{F, f})$:

1. **Petersson pairing equivalence for smoothed cusp forms**:
   `AutomorphicForm.nonempty_equiv_of_smoothCuspForm_pairing_ne_zero`.
2. **Finite-adelically smooth subspaces, canonical smooth realizations, and congruence subgroups**:
   `AutomorphicForm.finSmoothSubmodule`, `AutomorphicForm.mem_finSmoothSubmodule_iff`,
   `AutomorphicForm.finSmoothRep`, `AutomorphicForm.coe_finSmoothRep_apply`,
   `AutomorphicForm.finSmoothCuspForm`, `AutomorphicForm.congruenceFinGL`, and
   `AutomorphicForm.mem_congruenceFinGL_iff`.
3. **Right finite-adelic equivariance and open compactness of congruence subgroups**:
   `AutomorphicForm.finSmoothCuspForm_eq_smoothCuspForm`,
   `AutomorphicForm.finSmoothCuspForm_finAdele_right`,
   `AutomorphicForm.mem_sphericalEigenspace_finSmoothRep`, and
   `AutomorphicForm.isOpenCompactSubgroup_congruenceFinGL`.

## Main declarations

- `AutomorphicForm.nonempty_equiv_of_smoothCuspForm_pairing_ne_zero`.
- `AutomorphicForm.finSmoothSubmodule`, `AutomorphicForm.mem_finSmoothSubmodule_iff`,
  `AutomorphicForm.finSmoothRep`, `AutomorphicForm.coe_finSmoothRep_apply`,
  `AutomorphicForm.finSmoothCuspForm`, `AutomorphicForm.congruenceFinGL`,
  `AutomorphicForm.mem_congruenceFinGL_iff`.
- `AutomorphicForm.finSmoothCuspForm_eq_smoothCuspForm`,
  `AutomorphicForm.finSmoothCuspForm_finAdele_right`,
  `AutomorphicForm.mem_sphericalEigenspace_finSmoothRep`,
  `AutomorphicForm.isOpenCompactSubgroup_congruenceFinGL`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm

open Complex Filter Function IsDedekindDomain MeasureTheory Matrix NumberField Set
open TauCeti TauCeti.GlobalNumberFields ValuativeRel
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix
open scoped MatrixGroups NNReal NumberField nonZeroDivisors Pointwise RestrictedProduct Topology
open scoped WithZero

namespace PaperLib

namespace AutomorphicForm.RankinSelberg

/-! ### 1. Petersson Pairing Equivalence Criterion for Smoothed Cusp Forms -/

section PairingEquiv

/-- **Petersson Pairing Equivalence Criterion for Smoothed Cusp Forms**: if two unitary cuspidal
automorphic representations $(\omega, \pi_1)$ and $(\omega, \pi_2)$ of $\mathrm{GL}_n(\mathbb{A}_F)$
share the same unitary central Hecke character $\omega$ and admit smoothed cusp forms whose
Petersson pairing over $Z(\mathbb{A}_F)\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)$ is
nonzero, then $\pi_1$ and $\pi_2$ are isomorphic as continuous representations. -/
theorem nonempty_equiv_of_smoothCuspForm_pairing_ne_zero {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {ω : HeckeCharacter F}
    {π₁ : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H₁}
    {π₂ : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H₂}
    (hπ₁ : IsUnitaryCuspidalAutomorphicRep ω π₁)
    (hπ₂ : IsUnitaryCuspidalAutomorphicRep ω π₂)
    (μQ : @Measure (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))))
    (hposQ : @Measure.IsOpenPosMeasure _ _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ)
    (hfinQ : @IsFiniteMeasure _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ)
    (hinvQ : @IsRightInvariantCosetMeasure _ _ (projectiveAutomorphicSubgroup F n)
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ)
    {ψ₁ ψ₂ : ArchMixedMat F n → ℂ} (hψ₁ : IsAdmissibleArchBump ψ₁)
    (hψ₂ : IsAdmissibleArchBump ψ₂)
    {Kf₁ Kf₂ : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}
    (hKf₁ : IsOpenCompactSubgroup Kf₁) (hKf₂ : IsOpenCompactSubgroup Kf₂)
    (x₁ : H₁) (x₂ : H₂) :
    let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
      borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
    (IsLeftSubgroupInvariant (projectiveAutomorphicSubgroup F n)
      (fun g ↦ smoothCuspForm ω π₁ ψ₁ Kf₁ x₁ g *
        star (smoothCuspForm ω π₂ ψ₂ Kf₂ x₂ g)) ∧
    Integrable (leftCosetEval (projectiveAutomorphicSubgroup F n)
      (fun g ↦ smoothCuspForm ω π₁ ψ₁ Kf₁ x₁ g *
        star (smoothCuspForm ω π₂ ψ₂ Kf₂ x₂ g))) μQ) ∧
    ((∫ z, leftCosetEval (projectiveAutomorphicSubgroup F n)
        (fun g ↦ smoothCuspForm ω π₁ ψ₁ Kf₁ x₁ g *
          star (smoothCuspForm ω π₂ ψ₂ Kf₂ x₂ g)) z ∂μQ) ≠ 0 →
      Nonempty (π₁.Equiv π₂)) := by
  let H_proj := projectiveAutomorphicSubgroup F n
  let Q := RightCosetQuotient H_proj
  let _ : MeasurableSpace Q := borel Q
  have _ : BorelSpace Q := ⟨rfl⟩
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  have hω : ω.shift = 0 := hπ₁.2.1
  have hcs_pair : ∀ (f₁ f₂ : G → ℂ), Continuous f₁ → Continuous f₂ →
      IsCentralAutomorphic ω f₁ → IsCentralAutomorphic ω f₂ →
      Integrable (leftCosetEval H_proj (fun g ↦ (‖f₁ g‖ ^ 2 : ℝ))) μQ →
      Integrable (leftCosetEval H_proj (fun g ↦ (‖f₂ g‖ ^ 2 : ℝ))) μQ →
      Integrable (leftCosetEval H_proj (fun g ↦ f₁ g * star (f₂ g))) μQ ∧
      ‖∫ z, leftCosetEval H_proj (fun g ↦ f₁ g * star (f₂ g)) z ∂μQ‖ ^ 2 ≤
        (∫ z, leftCosetEval H_proj (fun g ↦ (‖f₁ g‖ ^ 2 : ℝ)) z ∂μQ) *
          (∫ z, leftCosetEval H_proj (fun g ↦ (‖f₂ g‖ ^ 2 : ℝ)) z ∂μQ) := by
    intro f₁ f₂ hc₁ hc₂ hce₁ hce₂ hi₁ hi₂
    have hinv₁ := isLeftSubgroupInvariant_norm_sq_of_central hω hce₁
    have hinv₂ := isLeftSubgroupInvariant_norm_sq_of_central hω hce₂
    have hinv_p := isLeftSubgroupInvariant_mul_star_of_central hω hce₁ hce₂
    let n₁ : Q → ℝ := leftCosetEval H_proj (fun g ↦ ‖f₁ g‖)
    let n₂ : Q → ℝ := leftCosetEval H_proj (fun g ↦ ‖f₂ g‖)
    have hinv_n₁ : IsLeftSubgroupInvariant H_proj (fun g ↦ ‖f₁ g‖) := by
      dsimp only [H_proj]
      rw [projectiveAutomorphicSubgroup_def]
      refine IsLeftSubgroupInvariant.sup ?_ ?_
      · rintro _ ⟨z, rfl⟩ g
        dsimp only
        rw [hce₁.2 z g, norm_mul, HeckeCharacter.norm_apply_eq_rpow_shift, hω, Real.rpow_zero,
          one_mul]
      · rintro _ ⟨γ, rfl⟩ g
        dsimp only
        rw [hce₁.1 γ g]
    have hinv_n₂ : IsLeftSubgroupInvariant H_proj (fun g ↦ ‖f₂ g‖) := by
      dsimp only [H_proj]
      rw [projectiveAutomorphicSubgroup_def]
      refine IsLeftSubgroupInvariant.sup ?_ ?_
      · rintro _ ⟨z, rfl⟩ g
        dsimp only
        rw [hce₂.2 z g, norm_mul, HeckeCharacter.norm_apply_eq_rpow_shift, hω, Real.rpow_zero,
          one_mul]
      · rintro _ ⟨γ, rfl⟩ g
        dsimp only
        rw [hce₂.1 γ g]
    have hc_n₁ : Continuous n₁ := continuous_leftCosetEval_of_inv hinv_n₁ hc₁.norm
    have hc_n₂ : Continuous n₂ := continuous_leftCosetEval_of_inv hinv_n₂ hc₂.norm
    have hn₁_sq : (fun z ↦ n₁ z ^ 2) = leftCosetEval H_proj (fun g ↦ (‖f₁ g‖ ^ 2 : ℝ)) := by
      funext z
      refine Quotient.inductionOn z fun g ↦ ?_
      dsimp only [n₁]
      rw [leftCosetEval_mk hinv_n₁ g, leftCosetEval_mk hinv₁ g]
    have hn₂_sq : (fun z ↦ n₂ z ^ 2) = leftCosetEval H_proj (fun g ↦ (‖f₂ g‖ ^ 2 : ℝ)) := by
      funext z
      refine Quotient.inductionOn z fun g ↦ ?_
      dsimp only [n₂]
      rw [leftCosetEval_mk hinv_n₂ g, leftCosetEval_mk hinv₂ g]
    have hcs := integrable_mul_and_sq_integral_le
      hc_n₁.measurable.aestronglyMeasurable hc_n₂.measurable.aestronglyMeasurable
      (fun z ↦ Quotient.inductionOn z fun g ↦ by
        dsimp only [n₁]
        rw [leftCosetEval_mk hinv_n₁ g]
        exact norm_nonneg _)
      (fun z ↦ Quotient.inductionOn z fun g ↦ by
        dsimp only [n₂]
        rw [leftCosetEval_mk hinv_n₂ g]
        exact norm_nonneg _)
      (hn₁_sq.symm ▸ hi₁) (hn₂_sq.symm ▸ hi₂)
    have hnorm_p : ∀ z : Q,
        ‖leftCosetEval H_proj (fun g ↦ f₁ g * star (f₂ g)) z‖ = n₁ z * n₂ z :=
      fun z ↦ Quotient.inductionOn z fun g ↦ by
        dsimp only [n₁, n₂]
        rw [leftCosetEval_mk hinv_p g, leftCosetEval_mk hinv_n₁ g, leftCosetEval_mk hinv_n₂ g,
          norm_mul, norm_star]
    have hc_p : Continuous (leftCosetEval H_proj (fun g ↦ f₁ g * star (f₂ g))) :=
      continuous_leftCosetEval_of_inv hinv_p (hc₁.mul (continuous_star.comp hc₂))
    refine ⟨Integrable.mono' hcs.1 hc_p.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ (hnorm_p z).le), ?_⟩
    rw [← hn₁_sq, ← hn₂_sq]
    calc ‖∫ z, leftCosetEval H_proj (fun g ↦ f₁ g * star (f₂ g)) z ∂μQ‖ ^ 2
        ≤ (∫ z, ‖leftCosetEval H_proj (fun g ↦ f₁ g * star (f₂ g)) z‖ ∂μQ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
      _ = (∫ z, n₁ z * n₂ z ∂μQ) ^ 2 := by
          rw [integral_congr_ae (Filter.Eventually.of_forall hnorm_p)]
      _ ≤ (∫ z, n₁ z ^ 2 ∂μQ) * (∫ z, n₂ z ^ 2 ∂μQ) := hcs.2
  let F₁ := smoothCuspForm ω π₁ ψ₁ Kf₁ x₁
  let F₂ := smoothCuspForm ω π₂ ψ₂ Kf₂ x₂
  have hF₁_c : Continuous F₁ := continuous_smoothCuspForm hπ₁ hψ₁ hKf₁ x₁
  have hF₂_c : Continuous F₂ := continuous_smoothCuspForm hπ₂ hψ₂ hKf₂ x₂
  have hF₁_ce := isCentralAutomorphic_smoothCuspForm hπ₁ hψ₁ hKf₁ x₁
  have hF₂_ce := isCentralAutomorphic_smoothCuspForm hπ₂ hψ₂ hKf₂ x₂
  have hF₁_l2 := (smoothCuspForm_l2_integrable hπ₁ hψ₁ hKf₁ μQ hposQ hfinQ hinvQ x₁).2
  have hF₂_l2 := (smoothCuspForm_l2_integrable hπ₂ hψ₂ hKf₂ μQ hposQ hfinQ hinvQ x₂).2
  have hp_F₁₂ := hcs_pair F₁ F₂ hF₁_c hF₂_c hF₁_ce hF₂_ce hF₁_l2 hF₂_l2
  refine ⟨⟨isLeftSubgroupInvariant_mul_star_of_central hω hF₁_ce hF₂_ce, hp_F₁₂.1⟩,
    fun hne_int ↦ ?_⟩
  obtain ⟨μQ₁, W₁, ι₁, C₁, hC₁, hpos₁, hfin₁, hinv₁, hdense₁, hW₁_inv, hι₁_rt, hι₁_p,
    hfatou₁, _⟩ := exists_model_petersson_bounds_smoothCuspForm hπ₁
  obtain ⟨μQ₂, W₂, ι₂, C₂, hC₂, hpos₂, hfin₂, hinv₂, hdense₂, hW₂_inv, hι₂_rt, hι₂_p,
    hfatou₂, _⟩ := exists_model_petersson_bounds_smoothCuspForm hπ₂
  obtain ⟨c₁, hc₁_pos, hμ_eq₁⟩ :=
    projectiveAutomorphicMeasure_eq_smul n μQ μQ₁ hposQ hfinQ hinvQ hpos₁ hfin₁ hinv₁
  obtain ⟨c₂, hc₂_pos, hμ_eq₂⟩ :=
    projectiveAutomorphicMeasure_eq_smul n μQ μQ₂ hposQ hfinQ hinvQ hpos₂ hfin₂ hinv₂
  obtain ⟨d₁, hd₁_pos, hμ₁_eq_Q⟩ :=
    projectiveAutomorphicMeasure_eq_smul n μQ₁ μQ hpos₁ hfin₁ hinv₁ hposQ hfinQ hinvQ
  let T₁ := archCompactSmoothOp π₁ ψ₁ Kf₁ x₁
  let T₂ := archCompactSmoothOp π₂ ψ₂ Kf₂ x₂
  let I₀ : ℝ := ‖∫ z, leftCosetEval H_proj (fun g ↦ F₁ g * star (F₂ g)) z ∂μQ‖
  have hI₀_pos : 0 < I₀ := norm_pos_iff.mpr hne_int
  let M₂ : ℝ := Real.sqrt (∫ z, leftCosetEval H_proj (fun g ↦ (‖F₂ g‖ ^ 2 : ℝ)) z ∂μQ) + 1
  have hM₂_pos : 0 < M₂ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  let ε₁ : ℝ := min 1 (I₀ / (4 * M₂ * Real.sqrt (c₁ * C₁ + 1)))
  have hε₁_pos : 0 < ε₁ :=
    lt_min zero_lt_one (div_pos hI₀_pos
      (mul_pos (mul_pos (by norm_num) hM₂_pos) (Real.sqrt_pos.mpr (by positivity))))
  obtain ⟨v₁, hv₁W, hv₁_d⟩ := Metric.mem_closure_iff.mp (hdense₁ T₁) ε₁ hε₁_pos
  let w₁ : W₁ := ⟨v₁, hv₁W⟩
  have hw₁_ce : IsCentralAutomorphic ω (ι₁ w₁) := ⟨(hι₁_p w₁).2.1, (hι₁_p w₁).2.2.1⟩
  have hdiff₁_μ₁ := hfatou₁ hψ₁ hKf₁ x₁ w₁
  have hdiff₁_Q : Integrable (leftCosetEval H_proj (fun g ↦ (‖F₁ g - ι₁ w₁ g‖ ^ 2 : ℝ))) μQ ∧
      (∫ z, leftCosetEval H_proj (fun g ↦ (‖F₁ g - ι₁ w₁ g‖ ^ 2 : ℝ)) z ∂μQ) ≤
        c₁ * C₁ * ‖T₁ - w₁.1‖ ^ 2 := by
    rw [hμ_eq₁]
    refine ⟨hdiff₁_μ₁.1.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc₁_pos.le, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hdiff₁_μ₁.2 hc₁_pos.le
  have hw₁_l2_Q : Integrable (leftCosetEval H_proj (fun g ↦ (‖ι₁ w₁ g‖ ^ 2 : ℝ))) μQ := by
    rw [hμ_eq₁]
    exact (hι₁_p w₁).2.2.2.1.smul_measure ENNReal.ofReal_ne_top
  let M₁_w : ℝ := Real.sqrt (∫ z, leftCosetEval H_proj (fun g ↦ (‖ι₁ w₁ g‖ ^ 2 : ℝ)) z ∂μQ) + 1
  have hM₁_pos : 0 < M₁_w := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  let ε₂ : ℝ := min 1 (I₀ / (4 * M₁_w * Real.sqrt (c₂ * C₂ + 1)))
  have hε₂_pos : 0 < ε₂ :=
    lt_min zero_lt_one (div_pos hI₀_pos
      (mul_pos (mul_pos (by norm_num) hM₁_pos) (Real.sqrt_pos.mpr (by positivity))))
  obtain ⟨v₂, hv₂W, hv₂_d⟩ := Metric.mem_closure_iff.mp (hdense₂ T₂) ε₂ hε₂_pos
  let w₂ : W₂ := ⟨v₂, hv₂W⟩
  have hw₂_ce : IsCentralAutomorphic ω (ι₂ w₂) := ⟨(hι₂_p w₂).2.1, (hι₂_p w₂).2.2.1⟩
  have hdiff₂_μ₂ := hfatou₂ hψ₂ hKf₂ x₂ w₂
  have hdiff₂_Q : Integrable (leftCosetEval H_proj (fun g ↦ (‖F₂ g - ι₂ w₂ g‖ ^ 2 : ℝ))) μQ ∧
      (∫ z, leftCosetEval H_proj (fun g ↦ (‖F₂ g - ι₂ w₂ g‖ ^ 2 : ℝ)) z ∂μQ) ≤
        c₂ * C₂ * ‖T₂ - w₂.1‖ ^ 2 := by
    rw [hμ_eq₂]
    refine ⟨hdiff₂_μ₂.1.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc₂_pos.le, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hdiff₂_μ₂.2 hc₂_pos.le
  have hw₂_l2_Q : Integrable (leftCosetEval H_proj (fun g ↦ (‖ι₂ w₂ g‖ ^ 2 : ℝ))) μQ := by
    rw [hμ_eq₂]
    exact (hι₂_p w₂).2.2.2.1.smul_measure ENNReal.ofReal_ne_top
  have hp_diff₁ := hcs_pair (fun g ↦ F₁ g - ι₁ w₁ g) F₂
    (hF₁_c.sub (hι₁_p w₁).1) hF₂_c (isCentralAutomorphic_sub hF₁_ce hw₁_ce) hF₂_ce
    hdiff₁_Q.1 hF₂_l2
  have hp_diff₂ := hcs_pair (ι₁ w₁) (fun g ↦ F₂ g - ι₂ w₂ g)
    (hι₁_p w₁).1 (hF₂_c.sub (hι₂_p w₂).1) hw₁_ce (isCentralAutomorphic_sub hF₂_ce hw₂_ce)
    hw₁_l2_Q hdiff₂_Q.1
  have hp_w₁₂ := hcs_pair (ι₁ w₁) (ι₂ w₂) (hι₁_p w₁).1 (hι₂_p w₂).1 hw₁_ce hw₂_ce
    hw₁_l2_Q hw₂_l2_Q
  have hdecomp : leftCosetEval H_proj (fun g ↦ F₁ g * star (F₂ g)) =
      fun z ↦ (leftCosetEval H_proj (fun g ↦ (F₁ g - ι₁ w₁ g) * star (F₂ g)) z +
        leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (F₂ g - ι₂ w₂ g)) z) +
        leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g)) z := by
    funext z
    refine Quotient.inductionOn z fun g ↦ ?_
    rw [leftCosetEval_mk (isLeftSubgroupInvariant_mul_star_of_central hω hF₁_ce hF₂_ce) g,
      leftCosetEval_mk
        (isLeftSubgroupInvariant_mul_star_of_central hω
          (isCentralAutomorphic_sub hF₁_ce hw₁_ce) hF₂_ce) g,
      leftCosetEval_mk
        (isLeftSubgroupInvariant_mul_star_of_central hω hw₁_ce
          (isCentralAutomorphic_sub hF₂_ce hw₂_ce)) g,
      leftCosetEval_mk (isLeftSubgroupInvariant_mul_star_of_central hω hw₁_ce hw₂_ce) g, star_sub]
    ring
  have hint_sum : (∫ z, leftCosetEval H_proj (fun g ↦ F₁ g * star (F₂ g)) z ∂μQ) =
      ((∫ z, leftCosetEval H_proj (fun g ↦ (F₁ g - ι₁ w₁ g) * star (F₂ g)) z ∂μQ) +
        (∫ z, leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (F₂ g - ι₂ w₂ g)) z ∂μQ)) +
        (∫ z, leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g)) z ∂μQ) := by
    have hd12 : Integrable (fun z ↦
        leftCosetEval H_proj (fun g ↦ (F₁ g - ι₁ w₁ g) * star (F₂ g)) z +
          leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (F₂ g - ι₂ w₂ g)) z) μQ :=
      hp_diff₁.1.add hp_diff₂.1
    rw [hdecomp, integral_add hd12 hp_w₁₂.1, integral_add hp_diff₁.1 hp_diff₂.1]
  have hdist₁ : ‖T₁ - w₁.1‖ < ε₁ := by
    rwa [dist_eq_norm] at hv₁_d
  have hdist₂ : ‖T₂ - w₂.1‖ < ε₂ := by
    rwa [dist_eq_norm] at hv₂_d
  have herr₁ : ‖∫ z, leftCosetEval H_proj (fun g ↦ (F₁ g - ι₁ w₁ g) * star (F₂ g)) z ∂μQ‖ ≤
      I₀ / 4 := by
    have hsq_le : ‖∫ z, leftCosetEval H_proj (fun g ↦ (F₁ g - ι₁ w₁ g) * star (F₂ g)) z ∂μQ‖ ^ 2 ≤
        (I₀ / 4) ^ 2 := by
      have h1 : (∫ z, leftCosetEval H_proj (fun g ↦ (‖F₁ g - ι₁ w₁ g‖ ^ 2 : ℝ)) z ∂μQ) ≤
          (c₁ * C₁ + 1) * ε₁ ^ 2 := by
        have hnsq : ‖T₁ - w₁.1‖ ^ 2 ≤ ε₁ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist₁.le 2
        have hcle : c₁ * C₁ ≤ c₁ * C₁ + 1 := le_add_of_nonneg_right zero_le_one
        exact hdiff₁_Q.2.trans ((mul_le_mul_of_nonneg_left hnsq (mul_pos hc₁_pos hC₁).le).trans
          (mul_le_mul_of_nonneg_right hcle (sq_nonneg ε₁)))
      have h2 : (∫ z, leftCosetEval H_proj (fun g ↦ (‖F₂ g‖ ^ 2 : ℝ)) z ∂μQ) ≤ M₂ ^ 2 := by
        have hnn : 0 ≤ ∫ z, leftCosetEval H_proj (fun g ↦ (‖F₂ g‖ ^ 2 : ℝ)) z ∂μQ :=
          integral_nonneg fun z ↦ Quotient.inductionOn z fun g ↦ by
            rw [leftCosetEval_mk (isLeftSubgroupInvariant_norm_sq_of_central hω hF₂_ce) g]
            exact sq_nonneg _
        rw [← Real.sq_sqrt hnn]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2
      have hε_le : ε₁ ≤ I₀ / (4 * M₂ * Real.sqrt (c₁ * C₁ + 1)) := min_le_right _ _
      have hprod_le : (c₁ * C₁ + 1) * ε₁ ^ 2 * M₂ ^ 2 ≤ (I₀ / 4) ^ 2 := by
        have hrt_pos : 0 < Real.sqrt (c₁ * C₁ + 1) := Real.sqrt_pos.mpr (by positivity)
        have hd_pos : 0 < 4 * M₂ * Real.sqrt (c₁ * C₁ + 1) :=
          mul_pos (mul_pos (by norm_num) hM₂_pos) hrt_pos
        have hmul_ε : 4 * M₂ * Real.sqrt (c₁ * C₁ + 1) * ε₁ ≤ I₀ := by
          rw [mul_comm]
          exact (le_div_iff₀ hd_pos).mp hε_le
        have hsq_m := pow_le_pow_left₀ (mul_nonneg hd_pos.le hε₁_pos.le) hmul_ε 2
        have hsq_rt : Real.sqrt (c₁ * C₁ + 1) ^ 2 = c₁ * C₁ + 1 := Real.sq_sqrt (by positivity)
        have hexp : (4 * M₂ * Real.sqrt (c₁ * C₁ + 1) * ε₁) ^ 2 =
            16 * ((c₁ * C₁ + 1) * ε₁ ^ 2 * M₂ ^ 2) := by
          calc (4 * M₂ * Real.sqrt (c₁ * C₁ + 1) * ε₁) ^ 2
              = 16 * M₂ ^ 2 * Real.sqrt (c₁ * C₁ + 1) ^ 2 * ε₁ ^ 2 := by ring
            _ = 16 * M₂ ^ 2 * (c₁ * C₁ + 1) * ε₁ ^ 2 := by rw [hsq_rt]
            _ = 16 * ((c₁ * C₁ + 1) * ε₁ ^ 2 * M₂ ^ 2) := by ring
        have hdiv : (I₀ / 4) ^ 2 = I₀ ^ 2 / 16 := by ring
        rw [hexp] at hsq_m
        rw [hdiv]
        linarith only [hsq_m]
      have hnn₂ : 0 ≤ ∫ z, leftCosetEval H_proj (fun g ↦ (‖F₂ g‖ ^ 2 : ℝ)) z ∂μQ :=
        integral_nonneg fun z ↦ Quotient.inductionOn z fun g ↦ by
          rw [leftCosetEval_mk (isLeftSubgroupInvariant_norm_sq_of_central hω hF₂_ce) g]
          exact sq_nonneg _
      exact hp_diff₁.2.trans ((mul_le_mul h1 h2 hnn₂ (by positivity)).trans hprod_le)
    exact (abs_le_of_sq_le_sq' hsq_le (div_nonneg hI₀_pos.le (by norm_num))).2
  have herr₂ : ‖∫ z, leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (F₂ g - ι₂ w₂ g)) z ∂μQ‖ ≤
      I₀ / 4 := by
    have hsq_le : ‖∫ z, leftCosetEval H_proj
        (fun g ↦ ι₁ w₁ g * star (F₂ g - ι₂ w₂ g)) z ∂μQ‖ ^ 2 ≤ (I₀ / 4) ^ 2 := by
      have h1 : (∫ z, leftCosetEval H_proj (fun g ↦ (‖F₂ g - ι₂ w₂ g‖ ^ 2 : ℝ)) z ∂μQ) ≤
          (c₂ * C₂ + 1) * ε₂ ^ 2 := by
        have hnsq : ‖T₂ - w₂.1‖ ^ 2 ≤ ε₂ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist₂.le 2
        have hcle : c₂ * C₂ ≤ c₂ * C₂ + 1 := le_add_of_nonneg_right zero_le_one
        exact hdiff₂_Q.2.trans ((mul_le_mul_of_nonneg_left hnsq (mul_pos hc₂_pos hC₂).le).trans
          (mul_le_mul_of_nonneg_right hcle (sq_nonneg ε₂)))
      have h2 : (∫ z, leftCosetEval H_proj (fun g ↦ (‖ι₁ w₁ g‖ ^ 2 : ℝ)) z ∂μQ) ≤ M₁_w ^ 2 := by
        have hnn : 0 ≤ ∫ z, leftCosetEval H_proj (fun g ↦ (‖ι₁ w₁ g‖ ^ 2 : ℝ)) z ∂μQ :=
          integral_nonneg fun z ↦ Quotient.inductionOn z fun g ↦ by
            rw [leftCosetEval_mk (isLeftSubgroupInvariant_norm_sq_of_central hω hw₁_ce) g]
            exact sq_nonneg _
        rw [← Real.sq_sqrt hnn]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2
      have hε_le : ε₂ ≤ I₀ / (4 * M₁_w * Real.sqrt (c₂ * C₂ + 1)) := min_le_right _ _
      have hprod_le : M₁_w ^ 2 * ((c₂ * C₂ + 1) * ε₂ ^ 2) ≤ (I₀ / 4) ^ 2 := by
        have hrt_pos : 0 < Real.sqrt (c₂ * C₂ + 1) := Real.sqrt_pos.mpr (by positivity)
        have hd_pos : 0 < 4 * M₁_w * Real.sqrt (c₂ * C₂ + 1) :=
          mul_pos (mul_pos (by norm_num) hM₁_pos) hrt_pos
        have hmul_ε : 4 * M₁_w * Real.sqrt (c₂ * C₂ + 1) * ε₂ ≤ I₀ := by
          rw [mul_comm]
          exact (le_div_iff₀ hd_pos).mp hε_le
        have hsq_m := pow_le_pow_left₀ (mul_nonneg hd_pos.le hε₂_pos.le) hmul_ε 2
        have hsq_rt : Real.sqrt (c₂ * C₂ + 1) ^ 2 = c₂ * C₂ + 1 := Real.sq_sqrt (by positivity)
        have hexp : (4 * M₁_w * Real.sqrt (c₂ * C₂ + 1) * ε₂) ^ 2 =
            16 * (M₁_w ^ 2 * ((c₂ * C₂ + 1) * ε₂ ^ 2)) := by
          calc (4 * M₁_w * Real.sqrt (c₂ * C₂ + 1) * ε₂) ^ 2
              = 16 * M₁_w ^ 2 * Real.sqrt (c₂ * C₂ + 1) ^ 2 * ε₂ ^ 2 := by ring
            _ = 16 * M₁_w ^ 2 * (c₂ * C₂ + 1) * ε₂ ^ 2 := by rw [hsq_rt]
            _ = 16 * (M₁_w ^ 2 * ((c₂ * C₂ + 1) * ε₂ ^ 2)) := by ring
        have hdiv : (I₀ / 4) ^ 2 = I₀ ^ 2 / 16 := by ring
        rw [hexp] at hsq_m
        rw [hdiv]
        linarith only [hsq_m]
      have hnn_d₂ : 0 ≤ ∫ z, leftCosetEval H_proj (fun g ↦ (‖F₂ g - ι₂ w₂ g‖ ^ 2 : ℝ)) z ∂μQ :=
        integral_nonneg fun z ↦ Quotient.inductionOn z fun g ↦ by
          rw [leftCosetEval_mk
            (isLeftSubgroupInvariant_norm_sq_of_central hω
              (isCentralAutomorphic_sub hF₂_ce hw₂_ce)) g]
          exact sq_nonneg _
      exact hp_diff₂.2.trans ((mul_le_mul h2 h1 hnn_d₂ (by positivity)).trans hprod_le)
    exact (abs_le_of_sq_le_sq' hsq_le (div_nonneg hI₀_pos.le (by norm_num))).2
  have hw₁₂_Q_ne : (∫ z, leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g)) z ∂μQ) ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hint_sum
    have htri : I₀ ≤
        ‖∫ z, leftCosetEval H_proj (fun g ↦ (F₁ g - ι₁ w₁ g) * star (F₂ g)) z ∂μQ‖ +
          ‖∫ z, leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (F₂ g - ι₂ w₂ g)) z ∂μQ‖ := by
      dsimp only [I₀]
      rw [hint_sum]
      exact norm_add_le _ _
    linarith only [htri, herr₁, herr₂, hI₀_pos]
  have hw₁₂_μ₁_ne : (∫ z, leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g)) z ∂μQ₁) ≠ 0 := by
    rw [hμ₁_eq_Q, integral_smul_measure, ENNReal.toReal_ofReal hd₁_pos.le]
    exact smul_ne_zero hd₁_pos.ne' hw₁₂_Q_ne
  exact nonempty_equiv_of_petersson_pairing_ne_zero hω hπ₁.2.2.1 hπ₂.2.2.1 hπ₁.2.2.2.2.1
    hπ₂.2.2.2.2.1 μQ₁ μQ₂ W₁ W₂ ι₁ ι₂ C₁ C₂ hC₁ hC₂ hpos₁ hfin₁ hinv₁ hpos₂ hfin₂ hinv₂
    hdense₁ hdense₂ hW₁_inv hW₂_inv hι₁_rt hι₂_rt hι₁_p hι₂_p w₁ w₂ hw₁₂_μ₁_ne

end PairingEquiv

/-! ### 2. Finite-Adelic Smooth Subspaces, Level-Free Realizations, and Congruence Subgroups -/

section FinSmoothAndCongruence

private lemma isOpenCompactSubgroup_inf {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {K₁ K₂ : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}
    (hK₁ : IsOpenCompactSubgroup K₁) (hK₂ : IsOpenCompactSubgroup K₂) :
    IsOpenCompactSubgroup (K₁ ⊓ K₂) := by
  obtain ⟨ho₁, hc₁⟩ := isOpenCompactSubgroup_iff.mp hK₁
  obtain ⟨ho₂, hc₂⟩ := isOpenCompactSubgroup_iff.mp hK₂
  exact isOpenCompactSubgroup_iff.mpr ⟨ho₁.inter ho₂, hc₁.inter_right hc₂.isClosed⟩

private lemma isOpenCompactSubgroup_conj {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (hf : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    IsOpenCompactSubgroup (Kf.map (MulAut.conj hf).toMonoidHom) := by
  obtain ⟨ho, hc⟩ := isOpenCompactSubgroup_iff.mp hKf
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let conjHomeo : G_fin ≃ₜ G_fin :=
    { toFun := fun k ↦ hf * k * hf⁻¹
      invFun := fun k ↦ hf⁻¹ * k * hf
      left_inv := fun k ↦ by group
      right_inv := fun k ↦ by group
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  have heq : (Kf.map (MulAut.conj hf).toMonoidHom : Set G_fin) = conjHomeo '' (Kf : Set G_fin) := by
    ext x
    exact ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨k, hk, hkx⟩, fun ⟨k, hk, hkx⟩ ↦ ⟨k, hk, hkx⟩⟩
  rw [isOpenCompactSubgroup_iff, heq]
  exact ⟨conjHomeo.isOpenMap _ ho, hc.image conjHomeo.continuous⟩

/-- Submodule $H_{\mathrm{fin}} \le H$ of vectors fixed by $\iota_f(k)$ for all $k$ in some open
compact subgroup of $\mathrm{GL}_n(\mathbb{A}_{F, f})$. -/
def finSmoothSubmodule {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) : Submodule ℂ H where
  carrier := {x : H | ∃ Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)),
    IsOpenCompactSubgroup Kf ∧ ∀ k ∈ Kf, π (glOfFiniteAdele F n k) x = x}
  zero_mem' := ⟨integralFinGL F n, isOpenCompactSubgroup_integralFinGL F n,
    fun _ _ ↦ map_zero _⟩
  add_mem' := by
    rintro x y ⟨K₁, hK₁, hx⟩ ⟨K₂, hK₂, hy⟩
    refine ⟨K₁ ⊓ K₂, isOpenCompactSubgroup_inf hK₁ hK₂, fun k hk ↦ ?_⟩
    rw [map_add, hx k hk.1, hy k hk.2]
  smul_mem' := by
    rintro c x ⟨Kf, hKf, hx⟩
    refine ⟨Kf, hKf, fun k hk ↦ ?_⟩
    rw [ContinuousLinearMap.map_smul, hx k hk]

theorem mem_finSmoothSubmodule_iff {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H} {x : H} :
    x ∈ finSmoothSubmodule π ↔
      ∃ Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)),
        IsOpenCompactSubgroup Kf ∧ ∀ k ∈ Kf, π (glOfFiniteAdele F n k) x = x :=
  Iff.rfl

private lemma finSmoothSubmodule_adelic_mem {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) {x : H} (hx : x ∈ finSmoothSubmodule π) :
    π g x ∈ finSmoothSubmodule π := by
  obtain ⟨Kf, hKf, hx_fix⟩ := hx
  let g_fin := glFinProj F n g
  let g_inf := glInfProj F n g
  refine ⟨Kf.map (MulAut.conj g_fin).toMonoidHom, isOpenCompactSubgroup_conj hKf g_fin, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have hmul : glOfFiniteAdele F n ((MulAut.conj g_fin).toMonoidHom k) * g =
      g * glOfFiniteAdele F n k := by
    have hg : g = glOfInfiniteAdele F n g_inf * glOfFiniteAdele F n g_fin :=
      (glOfInfiniteAdele_mul_glOfFiniteAdele_proj F g).symm
    have hconj : (MulAut.conj g_fin).toMonoidHom k = g_fin * k * g_fin⁻¹ := rfl
    calc glOfFiniteAdele F n ((MulAut.conj g_fin).toMonoidHom k) * g
        = glOfFiniteAdele F n (g_fin * k * g_fin⁻¹) *
            (glOfInfiniteAdele F n g_inf * glOfFiniteAdele F n g_fin) := by rw [hconj, hg]
      _ = (glOfFiniteAdele F n (g_fin * k * g_fin⁻¹) * glOfInfiniteAdele F n g_inf) *
            glOfFiniteAdele F n g_fin := by group
      _ = (glOfInfiniteAdele F n g_inf * glOfFiniteAdele F n (g_fin * k * g_fin⁻¹)) *
            glOfFiniteAdele F n g_fin := by rw [glOfInfiniteAdele_comm_glOfFiniteAdele]
      _ = glOfInfiniteAdele F n g_inf *
            (glOfFiniteAdele F n (g_fin * k * g_fin⁻¹) * glOfFiniteAdele F n g_fin) := by group
      _ = glOfInfiniteAdele F n g_inf * (glOfFiniteAdele F n g_fin * glOfFiniteAdele F n k) := by
          rw [← map_mul, ← map_mul]
          congr 2
          group
      _ = g * glOfFiniteAdele F n k := by
          rw [← mul_assoc, ← hg]
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hmul,
    map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hx_fix k hk]

/-- Restriction of a continuous representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_F)$ to its
$\mathrm{GL}_n(\mathbb{A}_F)$-invariant finite-adelic smooth submodule $H_{\mathrm{fin}}$. -/
def finSmoothRep {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) :
    ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) (finSmoothSubmodule π) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        LinearMap.mkContinuous
          { toFun := fun x ↦ ⟨π g x.1, finSmoothSubmodule_adelic_mem π g x.2⟩
            map_add' := fun x y ↦ Subtype.ext (map_add (π g) x.1 y.1)
            map_smul' := fun c x ↦ Subtype.ext ((π g).map_smul c x.1) }
          ‖π g‖
          (fun x ↦ (π g).le_opNorm x.1)
      map_one' := ContinuousLinearMap.ext fun x ↦ Subtype.ext (by
        change π 1 x.1 = x.1
        rw [map_one]
        rfl)
      map_mul' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun x ↦ Subtype.ext (by
        change π (g₁ * g₂) x.1 = π g₁ (π g₂ x.1)
        rw [map_mul]
        rfl) }

@[simp, grind =]
theorem coe_finSmoothRep_apply {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (x : finSmoothSubmodule π) :
    (finSmoothRep π g x : H) = π g x.1 := by
  rfl

private lemma smoothCuspForm_stabilizer_eq {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {K₁ K₂ : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}
    (hK₁ : IsOpenCompactSubgroup K₁) (hK₂ : IsOpenCompactSubgroup K₂)
    {x : H} (hx₁ : ∀ k ∈ K₁, π (glOfFiniteAdele F n k) x = x)
    (hx₂ : ∀ k ∈ K₂, π (glOfFiniteAdele F n k) x = x) :
    smoothCuspForm ω π ψ K₁ x = smoothCuspForm ω π ψ K₂ x := by
  have hK12 := isOpenCompactSubgroup_inf hK₁ hK₂
  rw [← smoothCuspForm_level_indep hπ hψ hK12 hK₁ hx₁ inf_le_left,
    ← smoothCuspForm_level_indep hπ hψ hK12 hK₂ hx₂ inf_le_right]

/-- Canonical level-independent smooth cusp form realization
$\mathcal{F}_\psi : H_{\mathrm{fin}} \to (\mathrm{GL}_n(\mathbb{A}_F) \to \mathbb{C})$ sending
$x \in H_{\mathrm{fin}}$ to $F_{\psi, K_x}(x)$ for any open compact stabilizer $K_x$ of $x$. -/
def finSmoothCuspForm {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ω : HeckeCharacter F)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (ψ : ArchMixedMat F n → ℂ) :
    finSmoothSubmodule π →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) := by
  classical
  exact if h : IsUnitaryCuspidalAutomorphicRep ω π ∧ IsAdmissibleArchBump ψ then
    { toFun := fun x ↦ smoothCuspForm ω π ψ x.2.choose x.1
      map_add' := fun x y ↦ by
        let K₁ := x.2.choose
        let K₂ := y.2.choose
        have hK₁ : IsOpenCompactSubgroup K₁ := x.2.choose_spec.1
        have hK₂ : IsOpenCompactSubgroup K₂ := y.2.choose_spec.1
        have hx₁ : ∀ k ∈ K₁, π (glOfFiniteAdele F n k) x.1 = x.1 := x.2.choose_spec.2
        have hy₂ : ∀ k ∈ K₂, π (glOfFiniteAdele F n k) y.1 = y.1 := y.2.choose_spec.2
        have hK12 : IsOpenCompactSubgroup (K₁ ⊓ K₂) := isOpenCompactSubgroup_inf hK₁ hK₂
        have hxy : ∀ k ∈ K₁ ⊓ K₂, π (glOfFiniteAdele F n k) (x + y).1 = (x + y).1 := by
          intro k hk
          change π (glOfFiniteAdele F n k) (x.1 + y.1) = x.1 + y.1
          rw [map_add, hx₁ k hk.1, hy₂ k hk.2]
        rw [smoothCuspForm_stabilizer_eq h.1 h.2 (x + y).2.choose_spec.1 hK12
            (x + y).2.choose_spec.2 hxy,
          smoothCuspForm_stabilizer_eq h.1 h.2 hK₁ hK12 hx₁ (fun k hk ↦ hx₁ k hk.1),
          smoothCuspForm_stabilizer_eq h.1 h.2 hK₂ hK12 hy₂ (fun k hk ↦ hy₂ k hk.2)]
        exact map_add (smoothCuspForm ω π ψ (K₁ ⊓ K₂)) x.1 y.1
      map_smul' := fun c x ↦ by
        let K₁ := x.2.choose
        have hK₁ : IsOpenCompactSubgroup K₁ := x.2.choose_spec.1
        have hx₁ : ∀ k ∈ K₁, π (glOfFiniteAdele F n k) x.1 = x.1 := x.2.choose_spec.2
        have hcx : ∀ k ∈ K₁, π (glOfFiniteAdele F n k) (c • x).1 = (c • x).1 := by
          intro k hk
          change π (glOfFiniteAdele F n k) (c • x.1) = c • x.1
          rw [ContinuousLinearMap.map_smul, hx₁ k hk]
        rw [smoothCuspForm_stabilizer_eq h.1 h.2 (c • x).2.choose_spec.1 hK₁
            (c • x).2.choose_spec.2 hcx]
        exact LinearMap.map_smul (smoothCuspForm ω π ψ K₁) c x.1 }
  else 0

theorem finSmoothCuspForm_eq_smoothCuspForm {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : finSmoothSubmodule π)
    (hx_fix : ∀ k ∈ Kf, π (glOfFiniteAdele F n k) x.1 = x.1) :
    finSmoothCuspForm ω π ψ x = smoothCuspForm ω π ψ Kf x.1 := by
  have hall : IsUnitaryCuspidalAutomorphicRep ω π ∧ IsAdmissibleArchBump ψ := ⟨hπ, hψ⟩
  dsimp only [finSmoothCuspForm]
  rw [dite_eq_left_of_eq_true (eq_true hall)]
  exact smoothCuspForm_stabilizer_eq hπ hψ x.2.choose_spec.1 hKf x.2.choose_spec.2 hx_fix

/-- Right $\mathrm{GL}_n(\mathbb{A}_{F, f})$-equivariance of the canonical level-independent smooth
cusp form realization $\mathcal{F}_\psi$ on $H_{\mathrm{fin}}$. -/
theorem finSmoothCuspForm_finAdele_right {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    (x : finSmoothSubmodule π) (hf : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    finSmoothCuspForm ω π ψ (finSmoothRep π (glOfFiniteAdele F n hf) x) g =
      finSmoothCuspForm ω π ψ x (g * glOfFiniteAdele F n hf) := by
  obtain ⟨Kf, hKf, hx_fix⟩ := x.2
  obtain ⟨hKf', htrans⟩ := smoothCuspForm_finAdele_right hπ hψ hKf hf
  have hfix' : ∀ k' ∈ Kf.map (MulAut.conj hf).toMonoidHom,
      π (glOfFiniteAdele F n k') (finSmoothRep π (glOfFiniteAdele F n hf) x).1 =
        (finSmoothRep π (glOfFiniteAdele F n hf) x).1 := by
    rintro _ ⟨k, hk, rfl⟩
    rw [coe_finSmoothRep_apply]
    have hmul : (MulAut.conj hf).toMonoidHom k * hf = hf * k := by
      change (hf * k * hf⁻¹) * hf = hf * k
      group
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      ← map_mul, hmul, map_mul, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, hx_fix k hk]
  rw [finSmoothCuspForm_eq_smoothCuspForm hπ hψ hKf'
      (finSmoothRep π (glOfFiniteAdele F n hf) x) hfix',
    coe_finSmoothRep_apply,
    finSmoothCuspForm_eq_smoothCuspForm hπ hψ hKf x hx_fix, htrans x.1 g]

/-- Compatibility of `sphericalEigenspace` with restriction to `finSmoothSubmodule π`. -/
theorem mem_sphericalEigenspace_finSmoothRep {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {v : HeightOneSpectrum (𝓞 F)} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    {αv : Fin n → ℂˣ} {x : finSmoothSubmodule π}
    (hx : x.1 ∈ sphericalEigenspace n v π αv) :
    x ∈ sphericalEigenspace n v (finSmoothRep π) αv := by
  obtain ⟨hinv, heig⟩ := mem_sphericalEigenspace_iff.mp hx
  have hinv' : ∀ k ∈ localHyperspecialSubgroup F n v,
      finSmoothRep π (glOfAdicCompletion F n v k) x = x := by
    intro k hk
    apply Subtype.ext
    rw [coe_finSmoothRep_apply]
    exact hinv k hk
  refine mem_sphericalEigenspace_iff.mpr ⟨hinv', fun ϖ hϖ k hfin ↦ Subtype.ext ?_⟩
  have hterm : ∀ q : localHyperspecialSubgroup F n v ⧸
      sphericalDoubleCosetStab F n v ϖ (k.1 + 1),
      (sphericalCosetTerm (H := finSmoothSubmodule π) (finSmoothRep π)
        (glOfAdicCompletion F n v) x hinv' ϖ (k.1 + 1) q).1 =
        sphericalCosetTerm π (glOfAdicCompletion F n v) x.1 hinv ϖ (k.1 + 1) q := by
    intro q
    refine Quotient.inductionOn q fun u ↦ ?_
    rw [sphericalCosetTerm_mk, sphericalCosetTerm_mk, coe_finSmoothRep_apply]
  change ((@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
    (sphericalCosetTerm (H := finSmoothSubmodule π) (finSmoothRep π)
      (glOfAdicCompletion F n v) x hinv' ϖ (k.1 + 1))).1 = _
  rw [Submodule.coe_sum, Finset.sum_congr rfl fun q _ ↦ hterm q, heig ϖ hϖ k hfin]
  rfl

private lemma valued_matMul_le_of_left_le_of_right_le_one {K : Type*} [Field K] [Valued K ℤᵐ⁰]
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) K} {r : ℤᵐ⁰}
    (hA : ∀ i j, Valued.v (A i j) ≤ r) (hB : ∀ i j, Valued.v (B i j) ≤ 1) (i j : Fin n) :
    Valued.v ((A * B) i j) ≤ r := by
  rw [Matrix.mul_apply]
  have hsum : ∀ s : Finset (Fin n), Valued.v (∑ l ∈ s, A i l * B l j) ≤ r := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, map_zero]
      exact zero_le
    | insert l s₀ hl ih =>
      rw [Finset.sum_insert hl]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ih)
      rw [map_mul]
      calc Valued.v (A i l) * Valued.v (B l j)
          ≤ r * 1 := mul_le_mul' (hA i l) (hB l j)
        _ = r := mul_one r
  exact hsum Finset.univ

/-- Principal congruence subgroup $K_f(S, m) \le \mathrm{GL}_n(\mathbb{A}_{F, f})$ of elements
$k \in \mathrm{GL}_n(\widehat{\mathcal{O}}_F)$ satisfying $|k_{v, i, j} - \delta_{i, j}|_v \le
\exp(-m)$ at all $v \in S$ and $i, j \in \mathrm{Fin}\,n$. -/
def congruenceFinGL (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) :
    Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) where
  carrier := {k | k ∈ integralFinGL F n ∧
    ∀ v ∈ S, ∀ i j : Fin n,
      Valued.v (k.val i j v - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) ≤
        WithZero.exp (-(m : ℤ))}
  one_mem' := by
    refine ⟨(integralFinGL F n).one_mem, fun v _ i j ↦ ?_⟩
    have h1 : (1 : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)).val i j v =
        (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j := by
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.one_apply_ne hij]
    rw [h1, sub_self, map_zero]
    exact zero_le
  mul_mem' := by
    rintro a b ⟨ha_int, ha_S⟩ ⟨hb_int, hb_S⟩
    refine ⟨(integralFinGL F n).mul_mem ha_int hb_int, fun v hv i j ↦ ?_⟩
    let ev : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F := RestrictedProduct.evalRingHom _ v
    let A : Matrix (Fin n) (Fin n) (v.adicCompletion F) := a.val.map ev
    let B : Matrix (Fin n) (Fin n) (v.adicCompletion F) := b.val.map ev
    have hmul_ab : (a * b).val.map ev = A * B := by
      ext p q
      simp [A, B, Matrix.mul_apply]
    have hdiff : A * B - 1 = (A - 1) * B + (B - 1) := by noncomm_ring
    have hentry : (a * b).val i j v - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j =
        ((A - 1) * B) i j + (B - 1) i j := by
      have h1 := congrFun (congrFun hmul_ab i) j
      rw [Matrix.map_apply] at h1
      change ev ((a * b).val i j) - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j = _
      rw [h1]
      exact congrFun (congrFun hdiff i) j
    have hb_mem := mem_integralFinGL_iff.mp hb_int
    have hB_le : ∀ p q, Valued.v (B p q) ≤ 1 :=
      fun p q ↦ FiniteAdeleRing.mem_integralAdeles.mp (hb_mem.1 p q) v
    have hA1_le : ∀ p q, Valued.v ((A - 1) p q) ≤ WithZero.exp (-(m : ℤ)) :=
      fun p q ↦ ha_S v hv p q
    rw [hentry]
    exact (Valuation.map_add _ _ _).trans
      (max_le (valued_matMul_le_of_left_le_of_right_le_one hA1_le hB_le i j) (hb_S v hv i j))
  inv_mem' := by
    rintro a ⟨ha_int, ha_S⟩
    refine ⟨(integralFinGL F n).inv_mem ha_int, fun v hv i j ↦ ?_⟩
    let ev : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F := RestrictedProduct.evalRingHom _ v
    let A : Matrix (Fin n) (Fin n) (v.adicCompletion F) := a.val.map ev
    let A_inv : Matrix (Fin n) (Fin n) (v.adicCompletion F) := (a⁻¹).val.map ev
    have hmul1 : A * A_inv = 1 := by
      ext p q
      have h1 := congrFun (congrFun (Units.mul_inv a) p) q
      have hev := congrArg ev h1
      simp only [A, A_inv, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul] at hev ⊢
      rw [hev]
      by_cases hpq : p = q
      · subst hpq
        simp
      · simp [Matrix.one_apply_ne hpq]
    have hdiff : A_inv - 1 = -(A - 1) * A_inv := by
      calc A_inv - 1 = 1 * A_inv - A * A_inv := by rw [hmul1, Matrix.one_mul]
        _ = -(A - 1) * A_inv := by noncomm_ring
    have hentry : (a⁻¹).val i j v - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j =
        (-(A - 1) * A_inv) i j := congrFun (congrFun hdiff i) j
    have ha_mem := mem_integralFinGL_iff.mp ha_int
    have hAi_le : ∀ p q, Valued.v (A_inv p q) ≤ 1 :=
      fun p q ↦ FiniteAdeleRing.mem_integralAdeles.mp (ha_mem.2 p q) v
    have hA1_le : ∀ p q, Valued.v ((-(A - 1)) p q) ≤ WithZero.exp (-(m : ℤ)) := by
      intro p q
      rw [Matrix.neg_apply, Valuation.map_neg]
      exact ha_S v hv p q
    rw [hentry]
    exact valued_matMul_le_of_left_le_of_right_le_one hA1_le hAi_le i j

theorem mem_congruenceFinGL_iff {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {m : ℕ}
    {k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)} :
    k ∈ congruenceFinGL F n S m ↔
      k ∈ integralFinGL F n ∧
      ∀ v ∈ S, ∀ i j : Fin n,
        Valued.v (k.val i j v - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) ≤
          WithZero.exp (-(m : ℤ)) :=
  Iff.rfl

/-- Every principal congruence subgroup `congruenceFinGL F n S m` is an open compact subgroup of
$\mathrm{GL}_n(\mathbb{A}_{F, f})$. -/
theorem isOpenCompactSubgroup_congruenceFinGL (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) :
    IsOpenCompactSubgroup (congruenceFinGL F n S m) := by
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  obtain ⟨hI_open, hI_comp⟩ :=
    isOpenCompactSubgroup_iff.mp (isOpenCompactSubgroup_integralFinGL F n)
  let condSet : Set G_fin :=
    ⋂ (v ∈ S) (i : Fin n) (j : Fin n),
      (fun k : G_fin ↦ k.val i j v - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) ⁻¹'
        {z : v.adicCompletion F | Valued.v z ≤ WithZero.exp (-(m : ℤ))}
  have hset_eq : (congruenceFinGL F n S m : Set G_fin) =
      (integralFinGL F n : Set G_fin) ∩ condSet := by
    ext k
    rw [Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe, mem_congruenceFinGL_iff]
    simp [condSet, Set.mem_iInter]
  have hcont_sub : ∀ (v : HeightOneSpectrum (𝓞 F)) (i j : Fin n),
      Continuous (fun k : G_fin ↦
        k.val i j v - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) :=
    fun v i j ↦ ((RestrictedProduct.continuous_eval v).comp
      ((continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val : Continuous fun k : G_fin ↦ k.val)))).sub continuous_const
  have hcond_open : IsOpen condSet :=
    isOpen_biInter_finset fun v _ ↦ isOpen_iInter_of_finite fun i ↦
      isOpen_iInter_of_finite fun j ↦
        (v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero).preimage (hcont_sub v i j)
  have hK_open : IsOpen (congruenceFinGL F n S m : Set G_fin) := by
    rw [hset_eq]
    exact hI_open.inter hcond_open
  have hK_closed : IsClosed (congruenceFinGL F n S m : Set G_fin) :=
    Subgroup.isClosed_of_isOpen (congruenceFinGL F n S m) hK_open
  rw [isOpenCompactSubgroup_iff]
  exact ⟨hK_open, hI_comp.of_isClosed_subset hK_closed fun k hk ↦ (mem_congruenceFinGL_iff.mp hk).1⟩

end FinSmoothAndCongruence

end AutomorphicForm.RankinSelberg

end PaperLib
