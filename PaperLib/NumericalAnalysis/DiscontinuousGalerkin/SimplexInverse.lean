module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.PolySobolevSeminorm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Reference-Triangle Inverse Estimate and Planar Simplicial Sobolev Inverse Inequalities

Reusable mathematical infrastructure on `Vec2 = EuclideanSpace ℝ (Fin 2)` proving the simplicial
polynomial Sobolev inverse inequality and its broken-polynomial and quadratic $H^2 \to H^1$
corollaries:

1. **Reference right-isosceles triangle `FiniteElement.refTriangle2D`**: area, coordinate
   characterization (`mem_refTriangle2D_closedInterior_iff`), and finite-dimensional quotient norm
   equivalence yielding the uniform $W^{l,p}(\widehat{K}) \le C\,W^{m,r}(\widehat{K})$ bound for
   all orders `m ≤ l` and exponents `1 ≤ p, r ≤ ⊤`.
2. **Affine pullback (`FiniteElement.simplexChart`) and shape-regular scaling**: pullback along
   `FiniteElement.simplexChart K : FiniteElement.refTriangle2D → K`, exact Jacobian determinant
   `2 * triArea2D K`, forward and inverse column bounds in `σ_reg` and `inscribedDiam2D K`, and
   iterated chain-rule pullback bounds.
3. **Simplicial polynomial Sobolev inverse inequalities**:
   `exists_polySobolevSeminorm2D_inverse_ineq`, `exists_brokenSobolevSeminorm2D_inverse_ineq`, and
   `exists_sum_secondPartials_sq_le_grad_sq`.

## Main declarations

* Reference triangle characterization & integrability: `mem_refTriangle2D_closedInterior_iff`,
  `integrableOn_abs_iteratedPartial2D_rpow`.
* Sobolev inverse inequalities: `exists_polySobolevSeminorm2D_inverse_ineq`,
  `exists_brokenSobolevSeminorm2D_inverse_ineq`, `exists_sum_secondPartials_sq_le_grad_sq`.
-/

@[expose] public section

namespace NumericalAnalysis.DiscontinuousGalerkin

open FiniteElement.TaylorHood MeasureTheory
open PaperLib.FiniteElement.TaylorHood
open scoped ENNReal InnerProductSpace EuclideanGeometry

/-! ### 1. Reference Triangle and Reference Inverse Estimate -/

section ReferenceInverse

private lemma refTriangle2D_points_zero : FiniteElement.refTriangle2D.points 0 = vec2 0 0 := by
  rw [← FiniteElement.thinTriangle2D_one_eq_refTriangle2D, FiniteElement.thinTriangle2D_points_zero]
  ext i; fin_cases i <;> simp

private lemma refTriangle2D_points_one : FiniteElement.refTriangle2D.points 1 = vec2 1 0 := by
  rw [← FiniteElement.thinTriangle2D_one_eq_refTriangle2D, FiniteElement.thinTriangle2D_points_one]
  ext i; fin_cases i <;> simp

private lemma refTriangle2D_points_two : FiniteElement.refTriangle2D.points 2 = vec2 0 1 := by
  rw [← FiniteElement.thinTriangle2D_one_eq_refTriangle2D, FiniteElement.thinTriangle2D_points_two]
  ext i; fin_cases i <;> simp

private lemma triArea2D_refTriangle2D : triArea2D FiniteElement.refTriangle2D = 1 / 2 := by
  rw [triArea2D_def, triSignedArea2D_def, refTriangle2D_points_zero, refTriangle2D_points_one,
    refTriangle2D_points_two]
  simp

private lemma volume_real_refTriangle2D :
    volume.real FiniteElement.refTriangle2D.closedInterior = 1 / 2 := by
  rw [volume_real_closedInterior_eq_triArea2D, triArea2D_refTriangle2D]

/-- Coordinate characterization of `FiniteElement.refTriangle2D.closedInterior`. -/
theorem mem_refTriangle2D_closedInterior_iff (u : Vec2) :
    u ∈ FiniteElement.refTriangle2D.closedInterior ↔ 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1 := by
  rw [← FiniteElement.refTriangle2D.convexHull_eq_closedInterior,
    convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw_nn, hw_sum, hcomb⟩
    let w' : Fin 3 → ℝ := fun k ↦ if k ∈ s then w k else 0
    have hw'_nn : ∀ k, 0 ≤ w' k := fun k ↦ by by_cases hk : k ∈ s <;> simp [w', hk, hw_nn]
    have hw'_sum : ∑ k : Fin 3, w' k = 1 := by rw [← hw_sum]; simp [w', Finset.sum_ite_mem]
    have hcomb' : w' 0 • FiniteElement.refTriangle2D.points 0 +
        w' 1 • FiniteElement.refTriangle2D.points 1 +
        w' 2 • FiniteElement.refTriangle2D.points 2 = u := by
      rw [← hcomb,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum 0,
        Finset.weightedVSubOfPoint_apply]
      simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
      have hs : ∑ k : Fin 3, w' k • FiniteElement.refTriangle2D.points k =
          ∑ k ∈ s, w k • FiniteElement.refTriangle2D.points k := by
        simp only [w', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [← hs, Fin.sum_univ_three]
    have hu0 := congrArg (fun v : Vec2 ↦ v 0) hcomb'
    have hu1 := congrArg (fun v : Vec2 ↦ v 1) hcomb'
    have hp0 : FiniteElement.refTriangle2D.points 0 = vec2 0 0 := refTriangle2D_points_zero
    have hp1 : FiniteElement.refTriangle2D.points 1 = vec2 1 0 := refTriangle2D_points_one
    have hp2 : FiniteElement.refTriangle2D.points 2 = vec2 0 1 := refTriangle2D_points_two
    simp only [hp0, hp1, hp2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vec2_zero, vec2_one, mul_zero, zero_add, add_zero, mul_one] at hu0 hu1
    rw [Fin.sum_univ_three] at hw'_sum
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hw'_nn 0, hw'_nn 1, hw'_nn 2]
  · rintro ⟨hu0, hu1, husum⟩
    let w : Fin 3 → ℝ := ![1 - u 0 - u 1, u 0, u 1]
    have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w k := fun k _ ↦ by
      fin_cases k <;> simp [w] <;> linarith
    have hw_sum : ∑ k ∈ (Finset.univ : Finset (Fin 3)), w k = 1 := by
      rw [Fin.sum_univ_three]; simp [w]; ring
    refine ⟨Finset.univ, w, hw_nn, hw_sum, ?_⟩
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum 0,
      Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, Fin.sum_univ_three,
      refTriangle2D_points_zero, refTriangle2D_points_one, refTriangle2D_points_two]
    ext m; fin_cases m <;> simp [w]

/-- Integrability of `|iteratedPartial2D α q x| ^ p₀` on `K.closedInterior` for `0 ≤ p₀`. -/
theorem integrableOn_abs_iteratedPartial2D_rpow {K : Affine.Triangle ℝ Vec2} {k l : ℕ}
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) (α : Fin l → Fin 2)
    {p₀ : ℝ} (hp₀ : 0 ≤ p₀) :
    IntegrableOn (fun x ↦ |iteratedPartial2D α q x| ^ p₀) K.closedInterior volume :=
  (((continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule hq α)).rpow_const
    fun _ ↦ Or.inr hp₀).continuousOn).integrableOn_compact K.isCompact_closedInterior

private lemma setIntegral_abs_le_supNormOn_of_refTriangle2D {k l : ℕ} {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) (α : Fin l → Fin 2) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) :
    (∫ x in FiniteElement.refTriangle2D.closedInterior,
        |iteratedPartial2D α q x| ^ p.toReal) ^ (p.toReal)⁻¹ ≤
      FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior
        (iteratedPartial2D α q) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
  let M : ℝ := FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior
    (iteratedPartial2D α q)
  have hM_nn : 0 ≤ M := FiniteElement.supNormOn_nonneg _
  have hbdd : BddAbove
      ((fun x ↦ |iteratedPartial2D α q x|) '' FiniteElement.refTriangle2D.closedInterior) :=
    (FiniteElement.refTriangle2D.isCompact_closedInterior.image
      (continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule hq α))).bddAbove
  have hpt_le : ∀ x ∈ FiniteElement.refTriangle2D.closedInterior,
      |iteratedPartial2D α q x| ^ p.toReal ≤ M ^ p.toReal := fun x hx ↦
    Real.rpow_le_rpow (abs_nonneg _) (FiniteElement.abs_apply_le_supNormOn hbdd hx) hp_pos.le
  have hint_le : ∫ x in FiniteElement.refTriangle2D.closedInterior,
      |iteratedPartial2D α q x| ^ p.toReal ≤ (1 / 2 : ℝ) * M ^ p.toReal := by
    calc ∫ x in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D α q x| ^ p.toReal
        ≤ ∫ _ in FiniteElement.refTriangle2D.closedInterior, M ^ p.toReal :=
          setIntegral_mono_on (integrableOn_abs_iteratedPartial2D_rpow hq α hp_pos.le)
            (integrableOn_const (volume_closedInterior_ne_top FiniteElement.refTriangle2D))
            FiniteElement.refTriangle2D.isClosed_closedInterior.measurableSet hpt_le
      _ = (1 / 2 : ℝ) * M ^ p.toReal := by
          rw [setIntegral_const, smul_eq_mul, volume_real_refTriangle2D]
  have hint_nn : 0 ≤ ∫ x in FiniteElement.refTriangle2D.closedInterior,
      |iteratedPartial2D α q x| ^ p.toReal :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc (∫ x in FiniteElement.refTriangle2D.closedInterior,
        |iteratedPartial2D α q x| ^ p.toReal) ^ (p.toReal)⁻¹
      ≤ ((1 / 2 : ℝ) * M ^ p.toReal) ^ (p.toReal)⁻¹ :=
        Real.rpow_le_rpow hint_nn hint_le (inv_pos.mpr hp_pos).le
    _ ≤ (1 * M ^ p.toReal) ^ (p.toReal)⁻¹ := by gcongr; norm_num
    _ = M := by
        rw [one_mul, ← Real.rpow_mul hM_nn, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

private lemma setIntegral_abs_le_rpow_of_refTriangle2D {k l : ℕ} {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) (α : Fin l → Fin 2) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (hrt : r ≠ ⊤) :
    ∫ x in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D α q x| ≤
      (∫ x in FiniteElement.refTriangle2D.closedInterior,
        |iteratedPartial2D α q x| ^ r.toReal) ^ (r.toReal)⁻¹ := by
  have hr_ge : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr
  rcases eq_or_lt_of_le hr_ge with hr1 | hr_gt
  · rw [← hr1, inv_one, Real.rpow_one]; simp only [Real.rpow_one, le_refl]
  · let μR : Measure Vec2 := volume.restrict FiniteElement.refTriangle2D.closedInterior
    have hconj : r.toReal.HolderConjugate (r.toReal / (r.toReal - 1)) := by
      refine Real.holderConjugate_iff.mpr ⟨hr_gt, ?_⟩
      field_simp [show r.toReal - 1 ≠ 0 by linarith]; ring
    have hf_ae : AEMeasurable (fun x ↦ ENNReal.ofReal |iteratedPartial2D α q x|) μR :=
      (continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule hq α)
        ).measurable.ennreal_ofReal.aemeasurable
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μR hconj hf_ae
      (aemeasurable_const : AEMeasurable (fun _ : Vec2 ↦ (1 : ℝ≥0∞)) μR)
    have hLHS : ∫⁻ x, (ENNReal.ofReal |iteratedPartial2D α q x|) * 1 ∂μR =
        ENNReal.ofReal (∫ x, |iteratedPartial2D α q x| ∂μR) := by
      simp_rw [mul_one]
      have hint_abs : Integrable (fun x ↦ |iteratedPartial2D α q x|) μR :=
        ((continuous_abs.comp
          (continuous_iteratedPartial2D_of_mem_polyFunSubmodule hq α)).continuousOn
          ).integrableOn_compact FiniteElement.refTriangle2D.isCompact_closedInterior
      rw [ofReal_integral_eq_lintegral_ofReal hint_abs
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
    have hRHS1 : (∫⁻ x, ENNReal.ofReal |iteratedPartial2D α q x| ^ r.toReal ∂μR) ^ (1 / r.toReal) =
        ENNReal.ofReal ((∫ x, |iteratedPartial2D α q x| ^ r.toReal ∂μR) ^ (r.toReal)⁻¹) := by
      have hint_rpow : Integrable (fun x ↦ |iteratedPartial2D α q x| ^ r.toReal) μR :=
        integrableOn_abs_iteratedPartial2D_rpow hq α (by linarith)
      have hlin : ∫⁻ x, ENNReal.ofReal |iteratedPartial2D α q x| ^ r.toReal ∂μR =
          ENNReal.ofReal (∫ x, |iteratedPartial2D α q x| ^ r.toReal ∂μR) := by
        have hrw : ∀ x : Vec2, ENNReal.ofReal |iteratedPartial2D α q x| ^ r.toReal =
            ENNReal.ofReal (|iteratedPartial2D α q x| ^ r.toReal) := fun x ↦
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith : 0 ≤ r.toReal)
        simp_rw [hrw]
        exact (ofReal_integral_eq_lintegral_ofReal hint_rpow
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
      rw [hlin, ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity), one_div]
    have hRHS2 : (∫⁻ _ : Vec2, (1 : ℝ≥0∞) ^ (r.toReal / (r.toReal - 1)) ∂μR) ^
        (1 / (r.toReal / (r.toReal - 1))) ≤ 1 := by
      simp only [ENNReal.one_rpow, lintegral_const, one_mul]
      rw [Measure.restrict_apply_univ,
        show volume FiniteElement.refTriangle2D.closedInterior = ENNReal.ofReal (1 / 2) by
          rw [← volume_real_refTriangle2D, measureReal_def,
            ENNReal.ofReal_toReal (volume_closedInterior_ne_top FiniteElement.refTriangle2D)]]
      exact ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr (by norm_num)) (by positivity)
    have hholder' : ∫⁻ x, ENNReal.ofReal |iteratedPartial2D α q x| * 1 ∂μR ≤
        (∫⁻ x, ENNReal.ofReal |iteratedPartial2D α q x| ^ r.toReal ∂μR) ^ (1 / r.toReal) *
          (∫⁻ _ : Vec2, (1 : ℝ≥0∞) ^ (r.toReal / (r.toReal - 1)) ∂μR) ^
            (1 / (r.toReal / (r.toReal - 1))) := by
      simpa [Pi.mul_apply] using hholder
    rw [hLHS, hRHS1] at hholder'
    have hle_enn : ENNReal.ofReal (∫ x, |iteratedPartial2D α q x| ∂μR) ≤
        ENNReal.ofReal ((∫ x, |iteratedPartial2D α q x| ^ r.toReal ∂μR) ^ (r.toReal)⁻¹) :=
      hholder'.trans (mul_le_of_le_one_right' hRHS2)
    exact (ENNReal.ofReal_le_ofReal_iff
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)).mp hle_enn

private lemma exists_refTriangle2D_Linfty_le_L1 (k m l : ℕ) (hml : m ≤ l) :
    ∃ C₀ > 0, ∀ q ∈ Module.polyFunSubmodule Vec2 k,
      polySobolevSeminorm2D FiniteElement.refTriangle2D l ⊤ q ≤
        C₀ * polySobolevSeminorm2D FiniteElement.refTriangle2D m 1 q := by
  classical
  let P := Module.polyFunSubmodule Vec2 k
  let D_m : P →ₗ[ℝ] (Fin m → Fin 2) → (Vec2 → ℝ) :=
    { toFun := fun q γ ↦ iteratedPartial2D γ q.1
      map_add' := fun q₁ q₂ ↦ funext fun γ ↦ iteratedPartial2D_add_poly q₁.2 q₂.2 γ
      map_smul' := fun c q ↦ funext fun γ ↦ iteratedPartial2D_smul_poly c q.2 γ }
  let kerDm := LinearMap.ker D_m
  let Q := P ⧸ kerDm
  let normQ : Q → ℝ := Quotient.lift (s := kerDm.quotientRel)
    (fun q : P ↦ polySobolevSeminorm2D FiniteElement.refTriangle2D m 1 q.1)
    fun q₁ q₂ hrel ↦ by
      have hsub : q₁ - q₂ ∈ kerDm := (kerDm.quotientRel_def).mp hrel
      have hzero : ∀ γ : Fin m → Fin 2, iteratedPartial2D γ (q₁.1 - q₂.1) = 0 := fun γ ↦
        congrFun (LinearMap.mem_ker.mp hsub) γ
      have h_eq : ∀ γ : Fin m → Fin 2, iteratedPartial2D γ q₁.1 = iteratedPartial2D γ q₂.1 :=
        fun γ ↦ sub_eq_zero.mp (by rw [← iteratedPartial2D_sub_poly q₁.2 q₂.2 γ]; exact hzero γ)
      change polySobolevSeminorm2D FiniteElement.refTriangle2D m 1 q₁.1 =
        polySobolevSeminorm2D FiniteElement.refTriangle2D m 1 q₂.1
      rw [polySobolevSeminorm2D_of_ne_top _ _ ENNReal.one_ne_top,
        polySobolevSeminorm2D_of_ne_top _ _ ENNReal.one_ne_top]
      simp_rw [h_eq]
  have hnorm_pos : ∀ z : Q, z ≠ 0 → 0 < normQ z := fun z hz ↦ by
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective kerDm z
    have hnot : q ∉ kerDm := fun hmem ↦ hz ((Submodule.Quotient.mk_eq_zero kerDm).mpr hmem)
    have hex : ∃ γ : Fin m → Fin 2, iteratedPartial2D γ q.1 ≠ 0 := by
      by_contra hall; push Not at hall; exact hnot (LinearMap.mem_ker.mpr (funext hall))
    obtain ⟨γ, hγ⟩ := hex
    have hpt : ∃ x₀ ∈ interior FiniteElement.refTriangle2D.closedInterior,
        iteratedPartial2D γ q.1 x₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hInt : (interior (interior FiniteElement.refTriangle2D.closedInterior)).Nonempty := by
        rw [interior_interior]; exact interior_closedInterior_nonempty FiniteElement.refTriangle2D
      exact hγ (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hInt
        (iteratedPartial2D_mem_polyFunSubmodule q.2 γ) hall)
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hpt
    let c₀ := |iteratedPartial2D γ q.1 x₀| / 2
    have hc₀_pos : 0 < c₀ := half_pos (abs_pos.mpr hx₀_ne)
    let U : Set Vec2 :=
      interior FiniteElement.refTriangle2D.closedInterior ∩ {x | c₀ < |iteratedPartial2D γ q.1 x|}
    have hU_open : IsOpen U := isOpen_interior.inter <| isOpen_lt continuous_const <|
      continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule q.2 γ)
    have hU_sub : U ⊆ FiniteElement.refTriangle2D.closedInterior :=
      Set.inter_subset_left.trans interior_subset
    have hU_pos : 0 < volume.real U := ENNReal.toReal_pos
      (hU_open.measure_pos volume ⟨x₀, hx₀, half_lt_self (abs_pos.mpr hx₀_ne)⟩).ne'
      (ne_top_of_le_ne_top (volume_closedInterior_ne_top FiniteElement.refTriangle2D)
        (measure_mono hU_sub))
    have hint_pos :
        0 < ∫ x in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D γ q.1 x| := by
      have h1 : c₀ * volume.real U ≤ ∫ x in U, |iteratedPartial2D γ q.1 x| := by
        have hconst : c₀ * volume.real U = ∫ _ in U, c₀ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [hconst]
        exact setIntegral_mono_on
          (integrableOn_const (ne_top_of_le_ne_top
            (volume_closedInterior_ne_top FiniteElement.refTriangle2D)
            (measure_mono hU_sub)))
          (((continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule q.2 γ)
            ).continuousOn.integrableOn_compact
            FiniteElement.refTriangle2D.isCompact_closedInterior).mono_set hU_sub)
          hU_open.measurableSet fun x hx ↦ (by simpa using hx.2.le)
      have h2 : ∫ x in U, |iteratedPartial2D γ q.1 x| ≤
          ∫ x in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D γ q.1 x| :=
        setIntegral_mono_set
          ((continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule q.2 γ)
            ).continuousOn.integrableOn_compact
            FiniteElement.refTriangle2D.isCompact_closedInterior)
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hU_sub.eventuallySubset
      exact lt_of_lt_of_le (mul_pos hc₀_pos hU_pos) (h1.trans h2)
    change 0 < polySobolevSeminorm2D FiniteElement.refTriangle2D m 1 q.1
    rw [polySobolevSeminorm2D_of_ne_top _ _ ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
    exact lt_of_lt_of_le hint_pos (Finset.single_le_sum (f := fun α : Fin m → Fin 2 ↦
      ∫ x in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D α q.1 x|)
      (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (Finset.mem_univ γ))
  have _ : Module.Finite ℝ Q := Module.Finite.of_surjective (Submodule.mkQ kerDm)
    (Submodule.Quotient.mk_surjective kerDm)
  let n := Module.finrank ℝ Q
  let e : (Fin n → ℝ) ≃ₗ[ℝ] Q := (Module.finBasis ℝ Q).equivFun.symm
  let eqP : (Fin n → ℝ) → P := fun v ↦ (Submodule.Quotient.mk_surjective kerDm (e v)).choose
  have heqP : ∀ v : Fin n → ℝ, Submodule.Quotient.mk (eqP v) = e v := fun v ↦
    (Submodule.Quotient.mk_surjective kerDm (e v)).choose_spec
  have hnormQ_eq : ∀ q : P, normQ (Submodule.Quotient.mk q) =
      polySobolevSeminorm2D FiniteElement.refTriangle2D m 1 q.1 := fun _ ↦ rfl
  let Φ : (Fin n → ℝ) → ℝ := fun v ↦ normQ (e v)
  have hΦ_add : ∀ v₁ v₂ : Fin n → ℝ, Φ (v₁ + v₂) ≤ Φ v₁ + Φ v₂ := fun v₁ v₂ ↦ by
    have hq_rel : Submodule.Quotient.mk (p := kerDm) (eqP (v₁ + v₂)) =
        Submodule.Quotient.mk (p := kerDm) (eqP v₁ + eqP v₂) := by
      rw [heqP, Submodule.Quotient.mk_add (p := kerDm), heqP, heqP, map_add]
    have hq_eq : Φ (v₁ + v₂) = normQ (Submodule.Quotient.mk (p := kerDm) (eqP v₁ + eqP v₂)) := by
      dsimp only [Φ]; rw [← hq_rel, heqP]
    have hv1 : Φ v₁ = normQ (Submodule.Quotient.mk (p := kerDm) (eqP v₁)) := by
      dsimp only [Φ]; rw [heqP]
    have hv2 : Φ v₂ = normQ (Submodule.Quotient.mk (p := kerDm) (eqP v₂)) := by
      dsimp only [Φ]; rw [heqP]
    rw [hq_eq, hv1, hv2, hnormQ_eq, hnormQ_eq, hnormQ_eq,
      polySobolevSeminorm2D_of_ne_top _ _ ENNReal.one_ne_top,
      polySobolevSeminorm2D_of_ne_top _ _ ENNReal.one_ne_top,
      polySobolevSeminorm2D_of_ne_top _ _ ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, Real.rpow_one, inv_one, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    have hint1 : IntegrableOn (fun x ↦ |iteratedPartial2D γ (eqP v₁).1 x|)
        FiniteElement.refTriangle2D.closedInterior volume :=
      (continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule (eqP v₁).2 γ)
        ).continuousOn.integrableOn_compact FiniteElement.refTriangle2D.isCompact_closedInterior
    have hint2 : IntegrableOn (fun x ↦ |iteratedPartial2D γ (eqP v₂).1 x|)
        FiniteElement.refTriangle2D.closedInterior volume :=
      (continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule (eqP v₂).2 γ)
        ).continuousOn.integrableOn_compact FiniteElement.refTriangle2D.isCompact_closedInterior
    have hint12 : IntegrableOn (fun x ↦ |iteratedPartial2D γ ((eqP v₁).1 + (eqP v₂).1) x|)
        FiniteElement.refTriangle2D.closedInterior volume :=
      (continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule
        (eqP v₁ + eqP v₂).2 γ)).continuousOn.integrableOn_compact
        FiniteElement.refTriangle2D.isCompact_closedInterior
    rw [← integral_add hint1 hint2]
    refine setIntegral_mono_on hint12 (hint1.add hint2)
      FiniteElement.refTriangle2D.isClosed_closedInterior.measurableSet fun x _ ↦ ?_
    change |iteratedPartial2D γ ((eqP v₁).1 + (eqP v₂).1) x| ≤
      |iteratedPartial2D γ (eqP v₁).1 x| + |iteratedPartial2D γ (eqP v₂).1 x|
    rw [iteratedPartial2D_add_poly (eqP v₁).2 (eqP v₂).2 γ, Pi.add_apply]
    exact abs_add_le _ _
  have hΦ_smul : ∀ (c : ℝ) (v : Fin n → ℝ), Φ (c • v) = |c| * Φ v := fun c v ↦ by
    have hq_rel : Submodule.Quotient.mk (p := kerDm) (eqP (c • v)) =
        Submodule.Quotient.mk (p := kerDm) (c • eqP v) := by
      rw [heqP, Submodule.Quotient.mk_smul (p := kerDm), heqP, map_smul]
    have hq_eq : Φ (c • v) = normQ (Submodule.Quotient.mk (p := kerDm) (c • eqP v)) := by
      dsimp only [Φ]; rw [← hq_rel, heqP]
    have hv : Φ v = normQ (Submodule.Quotient.mk (p := kerDm) (eqP v)) := by
      dsimp only [Φ]; rw [heqP]
    rw [hq_eq, hv, hnormQ_eq, hnormQ_eq,
      polySobolevSeminorm2D_of_ne_top _ _ ENNReal.one_ne_top,
      polySobolevSeminorm2D_of_ne_top _ _ ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, Real.rpow_one, inv_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    change ∫ x in FiniteElement.refTriangle2D.closedInterior,
        |iteratedPartial2D γ (c • (eqP v).1) x| =
      |c| * ∫ x in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D γ (eqP v).1 x|
    simp_rw [iteratedPartial2D_smul_poly c (eqP v).2 γ, Pi.smul_apply, smul_eq_mul, abs_mul,
      integral_const_mul]
  have hΦ_lip : ∃ L ≥ 0, ∀ v₁ v₂ : Fin n → ℝ, |Φ v₁ - Φ v₂| ≤ L * ‖v₁ - v₂‖ := by
    let b_norm : Fin n → ℝ := fun i ↦ Φ (Pi.single i 1)
    let L : ℝ := ∑ i : Fin n, b_norm i
    have hL_nn : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ by
      change 0 ≤ normQ (e (Pi.single i 1)); rw [← heqP, hnormQ_eq]
      exact polySobolevSeminorm2D_nonneg _ _ _ _
    have hΦ_le : ∀ w : Fin n → ℝ, Φ w ≤ L * ‖w‖ := fun w ↦ by
      have hw_sum : w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have htri : ∀ (s : Finset (Fin n)),
          Φ (∑ i ∈ s, w i • Pi.single i (1 : ℝ)) ≤ ∑ i ∈ s, |w i| * b_norm i := fun s ↦ by
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have h0 : Φ 0 = 0 := by have := hΦ_smul 0 0; simpa using this
          rw [h0]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (hΦ_add _ _).trans (add_le_add ((hΦ_smul (w a) _).le) ih)
      have h1 := htri Finset.univ
      rw [← hw_sum] at h1
      refine h1.trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [mul_comm (b_norm i) ‖w‖]
        refine mul_le_mul_of_nonneg_right (norm_le_pi_norm w i) ?_
        change 0 ≤ normQ (e (Pi.single i 1)); rw [← heqP, hnormQ_eq]
        exact polySobolevSeminorm2D_nonneg _ _ _ _
    refine ⟨L, hL_nn, fun v₁ v₂ ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
    · have h := hΦ_add (v₁ - v₂) v₂; rw [sub_add_cancel] at h; linarith [hΦ_le (v₁ - v₂)]
    · have h := hΦ_add (v₂ - v₁) v₁; rw [sub_add_cancel] at h
      have hle := hΦ_le (v₂ - v₁)
      rw [norm_sub_rev] at hle
      linarith
  obtain ⟨L_Φ, hL_Φ_nn, hL_Φ⟩ := hΦ_lip
  have hΦ_cont : Continuous Φ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L_Φ, hL_Φ_nn⟩)
      fun v₁ v₂ ↦ by rw [Real.dist_eq, dist_eq_norm]; exact hL_Φ v₁ v₂).continuous
  let Ψ : (Fin n → ℝ) → ℝ :=
    fun v ↦ polySobolevSeminorm2D FiniteElement.refTriangle2D l ⊤ (eqP v).1
  have hΨ_well : ∀ q₁ q₂ : P,
      Submodule.Quotient.mk (p := kerDm) q₁ = Submodule.Quotient.mk (p := kerDm) q₂ →
      polySobolevSeminorm2D FiniteElement.refTriangle2D l ⊤ q₁.1 =
        polySobolevSeminorm2D FiniteElement.refTriangle2D l ⊤ q₂.1 := by
    intro q₁ q₂ hrel
    have hsub : q₁ - q₂ ∈ kerDm := (Submodule.Quotient.eq kerDm).mp hrel
    have hzero_m : ∀ γ : Fin m → Fin 2, iteratedPartial2D γ (q₁.1 - q₂.1) = 0 := fun γ ↦
      congrFun (LinearMap.mem_ker.mp hsub) γ
    have hzero_l : ∀ α : Fin l → Fin 2, iteratedPartial2D α (q₁.1 - q₂.1) = 0 := fun α ↦ by
      obtain ⟨β, γ, hsplit⟩ := exists_split_iteratedPartial2D_of_le hml α
      rw [hsplit, hzero_m γ, iteratedPartial2D_zero_fun]
    have h_eq : ∀ α : Fin l → Fin 2, iteratedPartial2D α q₁.1 = iteratedPartial2D α q₂.1 :=
      fun α ↦ sub_eq_zero.mp (by rw [← iteratedPartial2D_sub_poly q₁.2 q₂.2 α]; exact hzero_l α)
    rw [polySobolevSeminorm2D_top, polySobolevSeminorm2D_top]
    simp_rw [h_eq]
  have hΨ_add : ∀ v₁ v₂ : Fin n → ℝ, Ψ (v₁ + v₂) ≤ Ψ v₁ + Ψ v₂ := fun v₁ v₂ ↦ by
    have hq_rel : Submodule.Quotient.mk (p := kerDm) (eqP (v₁ + v₂)) =
        Submodule.Quotient.mk (p := kerDm) (eqP v₁ + eqP v₂) := by
      rw [heqP, Submodule.Quotient.mk_add (p := kerDm), heqP, heqP, map_add]
    dsimp only [Ψ]
    rw [hΨ_well _ _ hq_rel, polySobolevSeminorm2D_top]
    refine Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦ ?_
    refine FiniteElement.supNormOn_le_of_forall ⟨FiniteElement.refTriangle2D.points 0,
        FiniteElement.refTriangle2D.point_mem_closedInterior 0⟩ fun x hx ↦ ?_
    change |iteratedPartial2D α ((eqP v₁).1 + (eqP v₂).1) x| ≤ _
    rw [iteratedPartial2D_add_poly (eqP v₁).2 (eqP v₂).2 α, Pi.add_apply]
    have hbdd1 : BddAbove ((fun y ↦ |iteratedPartial2D α (eqP v₁).1 y|) ''
        FiniteElement.refTriangle2D.closedInterior) :=
      (FiniteElement.refTriangle2D.isCompact_closedInterior.image
        (continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule (eqP v₁).2 α))
        ).bddAbove
    have hbdd2 : BddAbove ((fun y ↦ |iteratedPartial2D α (eqP v₂).1 y|) ''
        FiniteElement.refTriangle2D.closedInterior) :=
      (FiniteElement.refTriangle2D.isCompact_closedInterior.image
        (continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule (eqP v₂).2 α))
        ).bddAbove
    have h1 := (FiniteElement.abs_apply_le_supNormOn hbdd1 hx).trans
      (Finset.le_sup' (fun β ↦ FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior
        (iteratedPartial2D β (eqP v₁).1)) (Finset.mem_univ α))
    have h2 := (FiniteElement.abs_apply_le_supNormOn hbdd2 hx).trans
      (Finset.le_sup' (fun β ↦ FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior
        (iteratedPartial2D β (eqP v₂).1)) (Finset.mem_univ α))
    rw [← polySobolevSeminorm2D_top] at h1 h2
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hΨ_smul : ∀ (c : ℝ) (v : Fin n → ℝ), Ψ (c • v) = |c| * Ψ v := fun c v ↦ by
    have hq_rel : Submodule.Quotient.mk (p := kerDm) (eqP (c • v)) =
        Submodule.Quotient.mk (p := kerDm) (c • eqP v) := by
      rw [heqP, Submodule.Quotient.mk_smul (p := kerDm), heqP, map_smul]
    dsimp only [Ψ]
    rw [hΨ_well _ _ hq_rel, polySobolevSeminorm2D_top, polySobolevSeminorm2D_top]
    have hsm : ∀ α : Fin l → Fin 2,
        FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior
            (iteratedPartial2D α (c • (eqP v).1)) =
          |c| * FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior
            (iteratedPartial2D α (eqP v).1) :=
      fun α ↦ by rw [iteratedPartial2D_smul_poly c (eqP v).2 α, FiniteElement.supNormOn_smul]
    change Finset.univ.sup' Finset.univ_nonempty (fun α : Fin l → Fin 2 ↦
      FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior
        (iteratedPartial2D α (c • (eqP v).1))) =
      |c| * Finset.univ.sup' Finset.univ_nonempty (fun α : Fin l → Fin 2 ↦
        FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior
          (iteratedPartial2D α (eqP v).1))
    simp_rw [hsm]
    let f : (Fin l → Fin 2) → ℝ := fun α ↦
      FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior
        (iteratedPartial2D α (eqP v).1)
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ α)) (abs_nonneg c)
    · obtain ⟨α₀, -, hα₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      rw [hα₀]
      exact Finset.le_sup' (fun α ↦ |c| * f α) (Finset.mem_univ α₀)
  have hΨ_bound : ∃ M ≥ 0, ∀ v : Fin n → ℝ, Ψ v ≤ M * ‖v‖ := by
    let b_norm : Fin n → ℝ := fun i ↦ Ψ (Pi.single i 1)
    let M : ℝ := ∑ i : Fin n, b_norm i
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ polySobolevSeminorm2D_nonneg _ _ _ _
    refine ⟨M, hM_nn, fun w ↦ ?_⟩
    have hw_sum : w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have htri : ∀ (s : Finset (Fin n)),
        Ψ (∑ i ∈ s, w i • Pi.single i (1 : ℝ)) ≤ ∑ i ∈ s, |w i| * b_norm i := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 : Ψ 0 = 0 := by have := hΨ_smul 0 0; simpa using this
        rw [h0]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (hΨ_add _ _).trans (add_le_add ((hΨ_smul (w a) _).le) ih)
    have h1 := htri Finset.univ
    rw [← hw_sum] at h1
    refine h1.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [mul_comm (b_norm i) ‖w‖]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm w i) (polySobolevSeminorm2D_nonneg _ _ _ _)
  obtain ⟨M_Ψ, hM_Ψ_nn, hM_Ψ⟩ := hΨ_bound
  by_cases hn : n = 0
  · refine ⟨1, zero_lt_one, fun q hq ↦ ?_⟩
    let qp : P := ⟨q, hq⟩
    have hmk0 : Submodule.Quotient.mk (p := kerDm) qp = 0 := by
      have hv0 : e.symm (Submodule.Quotient.mk (p := kerDm) qp) = 0 := by
        ext i; exact Fin.elim0 (hn ▸ i)
      calc Submodule.Quotient.mk (p := kerDm) qp
          = e (e.symm (Submodule.Quotient.mk (p := kerDm) qp)) := (e.apply_symm_apply _).symm
        _ = 0 := by rw [hv0, map_zero]
    have hq_0 : polySobolevSeminorm2D FiniteElement.refTriangle2D l ⊤ q = 0 := by
      have := hΨ_well qp 0 hmk0
      simpa [polySobolevSeminorm2D_zero_fun _ _ le_rfl] using this
    rw [hq_0, one_mul]
    exact polySobolevSeminorm2D_nonneg _ _ _ _
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let v₀ : Fin n → ℝ := Pi.single ⟨0, hn_pos⟩ 1
    have hv₀_mem : v₀ ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by simp [v₀, Pi.norm_single]
    obtain ⟨v_min, hv_sphere, hv_min⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn ⟨v₀, hv₀_mem⟩ hΦ_cont.continuousOn
    have hv_norm : ‖v_min‖ = 1 := by simpa [Metric.mem_sphere] using hv_sphere
    have hv_ne : v_min ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
    have hev_ne : e v_min ≠ 0 := fun h0 ↦ hv_ne (e.injective (by simpa using h0))
    have hΦ_min_pos : 0 < Φ v_min := hnorm_pos (e v_min) hev_ne
    let C₀ : ℝ := max (M_Ψ / Φ v_min) 1
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨C₀, hC₀_pos, fun q hq ↦ ?_⟩
    let qp : P := ⟨q, hq⟩
    let v : Fin n → ℝ := e.symm (Submodule.Quotient.mk (p := kerDm) qp)
    have hq_rel : Submodule.Quotient.mk (p := kerDm) qp =
        Submodule.Quotient.mk (p := kerDm) (eqP v) := by
      rw [heqP]; exact (e.apply_symm_apply _).symm
    have hL_eq : polySobolevSeminorm2D FiniteElement.refTriangle2D l ⊤ q = Ψ v :=
      hΨ_well qp (eqP v) hq_rel
    have hR_eq : polySobolevSeminorm2D FiniteElement.refTriangle2D m 1 q = Φ v := by
      dsimp only [Φ]; rw [← hnormQ_eq qp, hq_rel, heqP]
    rw [hL_eq, hR_eq]
    by_cases hv0 : v = 0
    · rw [hv0]
      have hΨ0 : Ψ 0 = 0 := by have := hΨ_smul 0 0; simpa using this
      rw [hΨ0]
      exact mul_nonneg hC₀_pos.le
        (by dsimp [Φ]; rw [← heqP, hnormQ_eq]; exact polySobolevSeminorm2D_nonneg _ _ _ _)
    · have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let w : Fin n → ℝ := ‖v‖⁻¹ • v
      have hw_mem : w ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ hvn_pos.ne']
      have hmin_w : Φ v_min ≤ Φ w := isMinOn_iff.mp hv_min w hw_mem
      have hΦ_w : Φ w = ‖v‖⁻¹ * Φ v := by
        dsimp [w]; rw [hΦ_smul, abs_of_pos (inv_pos.mpr hvn_pos)]
      rw [hΦ_w] at hmin_w
      have hv_le : ‖v‖ ≤ (Φ v_min)⁻¹ * Φ v := by
        have hmul := mul_le_mul_of_nonneg_left hmin_w hvn_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hvn_pos.ne', one_mul] at hmul
        exact (le_inv_mul_iff₀ hΦ_min_pos).mpr (by rwa [mul_comm])
      calc Ψ v ≤ M_Ψ * ‖v‖ := hM_Ψ v
        _ ≤ M_Ψ * ((Φ v_min)⁻¹ * Φ v) := mul_le_mul_of_nonneg_left hv_le hM_Ψ_nn
        _ = (M_Ψ / Φ v_min) * Φ v := by ring
        _ ≤ C₀ * Φ v := mul_le_mul_of_nonneg_right (le_max_left _ _)
            (by dsimp [Φ]; rw [← heqP, hnormQ_eq]; exact polySobolevSeminorm2D_nonneg _ _ _ _)

private lemma refTriangle2D_inverse_all_exponents (k m l : ℕ) (hml : m ≤ l) :
    ∃ C_ref > 0, ∀ (p r : ℝ≥0∞), 1 ≤ p → 1 ≤ r → ∀ q ∈ Module.polyFunSubmodule Vec2 k,
      polySobolevSeminorm2D FiniteElement.refTriangle2D l p q ≤
        C_ref * polySobolevSeminorm2D FiniteElement.refTriangle2D m r q := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_refTriangle2D_Linfty_le_L1 k m l hml
  refine ⟨(2 : ℝ) ^ (l + m) * C₀, by positivity, fun p r hp hr q hq ↦ ?_⟩
  have hstep1 : polySobolevSeminorm2D FiniteElement.refTriangle2D l p q ≤
      (2 : ℝ) ^ l * polySobolevSeminorm2D FiniteElement.refTriangle2D l ⊤ q := by
    by_cases hpt : p = ⊤
    · subst hpt
      have hge : (1 : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast Nat.one_le_two_pow
      nlinarith [polySobolevSeminorm2D_nonneg FiniteElement.refTriangle2D l ⊤ q]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
      rw [polySobolevSeminorm2D_of_ne_top _ _ hpt, polySobolevSeminorm2D_top]
      let M := Finset.univ.sup' Finset.univ_nonempty fun α : Fin l → Fin 2 ↦
        FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior (iteratedPartial2D α q)
      have hM_nn : 0 ≤ M := (FiniteElement.supNormOn_nonneg _).trans
        (Finset.le_sup' (fun α : Fin l → Fin 2 ↦ FiniteElement.supNormOn
            FiniteElement.refTriangle2D.closedInterior (iteratedPartial2D α q))
          (Finset.mem_univ (fun _ ↦ 0)))
      have hterm : ∀ α : Fin l → Fin 2,
          ∫ x in FiniteElement.refTriangle2D.closedInterior,
            |iteratedPartial2D α q x| ^ p.toReal ≤ M ^ p.toReal :=
        fun α ↦ by
          have h1 := setIntegral_abs_le_supNormOn_of_refTriangle2D hq α hp hpt
          have h2 : FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior
              (iteratedPartial2D α q) ≤ M :=
            Finset.le_sup' (fun β : Fin l → Fin 2 ↦ FiniteElement.supNormOn
                FiniteElement.refTriangle2D.closedInterior (iteratedPartial2D β q))
              (Finset.mem_univ α)
          have hint_nn : 0 ≤ ∫ x in FiniteElement.refTriangle2D.closedInterior,
              |iteratedPartial2D α q x| ^ p.toReal :=
            integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
          have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn _) (h1.trans h2) hp_pos.le
          rwa [← Real.rpow_mul hint_nn, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one] at hrpow
      have hsum_le : (∑ α : Fin l → Fin 2,
          ∫ x in FiniteElement.refTriangle2D.closedInterior,
            |iteratedPartial2D α q x| ^ p.toReal) ≤
          (2 ^ l : ℝ) * M ^ p.toReal := by
        calc ∑ α : Fin l → Fin 2, ∫ x in FiniteElement.refTriangle2D.closedInterior,
                |iteratedPartial2D α q x| ^ p.toReal
            ≤ ∑ _α : Fin l → Fin 2, M ^ p.toReal := Finset.sum_le_sum fun α _ ↦ hterm α
          _ = (2 ^ l : ℝ) * M ^ p.toReal := by
              simp [Finset.sum_const, Fintype.card_fin]
      have hsum_nn : 0 ≤ ∑ α : Fin l → Fin 2,
          ∫ x in FiniteElement.refTriangle2D.closedInterior,
            |iteratedPartial2D α q x| ^ p.toReal :=
        Finset.sum_nonneg fun α _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hcard_pow : ((2 : ℝ) ^ l) ^ (p.toReal)⁻¹ ≤ (2 : ℝ) ^ l := by
        have hp_ge1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
        have hinv_le1 : (p.toReal)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp_ge1
        have h2l_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast Nat.one_le_two_pow
        exact (Real.rpow_le_rpow_of_exponent_le h2l_ge1 hinv_le1).trans_eq (Real.rpow_one _)
      calc (∑ α : Fin l → Fin 2, ∫ x in FiniteElement.refTriangle2D.closedInterior,
              |iteratedPartial2D α q x| ^ p.toReal) ^ (p.toReal)⁻¹
          ≤ ((2 : ℝ) ^ l * M ^ p.toReal) ^ (p.toReal)⁻¹ :=
            Real.rpow_le_rpow hsum_nn hsum_le (inv_pos.mpr hp_pos).le
        _ = ((2 : ℝ) ^ l) ^ (p.toReal)⁻¹ * (M ^ p.toReal) ^ (p.toReal)⁻¹ :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hM_nn _)
        _ = ((2 : ℝ) ^ l) ^ (p.toReal)⁻¹ * M := by
            rw [← Real.rpow_mul hM_nn, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
        _ ≤ (2 : ℝ) ^ l * M := mul_le_mul_of_nonneg_right hcard_pow hM_nn
  have hstep2 : polySobolevSeminorm2D FiniteElement.refTriangle2D m 1 q ≤
      (2 : ℝ) ^ m * polySobolevSeminorm2D FiniteElement.refTriangle2D m r q := by
    by_cases hrt : r = ⊤
    · subst hrt
      rw [polySobolevSeminorm2D_of_ne_top _ _ ENNReal.one_ne_top, polySobolevSeminorm2D_top]
      simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
      let M := Finset.univ.sup' Finset.univ_nonempty fun γ : Fin m → Fin 2 ↦
        FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior (iteratedPartial2D γ q)
      have hterm : ∀ γ : Fin m → Fin 2,
          ∫ x in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D γ q x| ≤ M :=
        fun γ ↦ by
          have h2 := setIntegral_abs_le_supNormOn_of_refTriangle2D hq γ le_rfl ENNReal.one_ne_top
          simp only [ENNReal.toReal_one, Real.rpow_one, inv_one] at h2
          exact h2.trans (Finset.le_sup' (fun δ : Fin m → Fin 2 ↦ FiniteElement.supNormOn
              FiniteElement.refTriangle2D.closedInterior (iteratedPartial2D δ q))
            (Finset.mem_univ γ))
      calc ∑ γ : Fin m → Fin 2,
              ∫ x in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D γ q x|
          ≤ ∑ _γ : Fin m → Fin 2, M := Finset.sum_le_sum fun γ _ ↦ hterm γ
        _ = (2 : ℝ) ^ m * M := by simp [Finset.sum_const, Fintype.card_fin]
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hrt
      have hr_ge1 : (1 : ℝ) ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr
      rw [polySobolevSeminorm2D_of_ne_top _ _ ENNReal.one_ne_top,
        polySobolevSeminorm2D_of_ne_top _ _ hrt]
      simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
      let a : (Fin m → Fin 2) → ℝ := fun γ ↦ (∫ x in FiniteElement.refTriangle2D.closedInterior,
        |iteratedPartial2D γ q x| ^ r.toReal) ^ (r.toReal)⁻¹
      have ha_nn : ∀ γ, 0 ≤ a γ := fun γ ↦
        Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
      have hterm : ∀ γ : Fin m → Fin 2,
          ∫ x in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D γ q x| ≤ a γ :=
        fun γ ↦ setIntegral_abs_le_rpow_of_refTriangle2D hq γ hr hrt
      have hw : ∑ _γ ∈ (Finset.univ : Finset (Fin m → Fin 2)), ((2 : ℝ) ^ m)⁻¹ = 1 := by
        simp [Finset.sum_const, Fintype.card_fin]
      have harith := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
        (fun _ ↦ ((2 : ℝ) ^ m)⁻¹) a (fun _ _ ↦ by positivity) hw (fun γ _ ↦ ha_nn γ) hr_ge1
      simp_rw [← Finset.mul_sum] at harith
      have har_pow : (((2 : ℝ) ^ m)⁻¹ * ∑ γ : Fin m → Fin 2, a γ) ^ r.toReal ≤
          ((2 : ℝ) ^ m)⁻¹ * ∑ γ : Fin m → Fin 2, ∫ x in FiniteElement.refTriangle2D.closedInterior,
            |iteratedPartial2D γ q x| ^ r.toReal := by
        refine harith.trans_eq ?_
        congr 1
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        dsimp only [a]
        rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          inv_mul_cancel₀ hr_pos.ne', Real.rpow_one]
      have har_sum_r : ((2 : ℝ) ^ m)⁻¹ * ∑ γ : Fin m → Fin 2, a γ ≤
          (((2 : ℝ) ^ m)⁻¹ * ∑ γ : Fin m → Fin 2,
            ∫ x in FiniteElement.refTriangle2D.closedInterior,
              |iteratedPartial2D γ q x| ^ r.toReal) ^ (r.toReal)⁻¹ := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun γ _ ↦ ha_nn γ)) _)
          har_pow (inv_pos.mpr hr_pos).le
        rwa [← Real.rpow_mul (mul_nonneg (by positivity) (Finset.sum_nonneg fun γ _ ↦ ha_nn γ)),
          mul_inv_cancel₀ hr_pos.ne', Real.rpow_one] at h1
      have hpow_le : (((2 : ℝ) ^ m)⁻¹) ^ (r.toReal)⁻¹ ≤ 1 := by
        apply Real.rpow_le_one (by positivity)
        · rw [inv_le_one_iff₀]; right; exact_mod_cast Nat.one_le_two_pow
        · exact (inv_pos.mpr hr_pos).le
      let S := ∑ γ : Fin m → Fin 2,
        ∫ x in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D γ q x| ^ r.toReal
      have hS_nn : 0 ≤ S :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      calc ∑ γ : Fin m → Fin 2,
              ∫ x in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D γ q x|
          ≤ ∑ γ : Fin m → Fin 2, a γ := Finset.sum_le_sum fun γ _ ↦ hterm γ
        _ = (2 : ℝ) ^ m * (((2 : ℝ) ^ m)⁻¹ * ∑ γ : Fin m → Fin 2, a γ) := by
            field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity]
        _ ≤ (2 : ℝ) ^ m * ((((2 : ℝ) ^ m)⁻¹ * S) ^ (r.toReal)⁻¹) :=
            mul_le_mul_of_nonneg_left har_sum_r (by positivity)
        _ = (2 : ℝ) ^ m * ((((2 : ℝ) ^ m)⁻¹) ^ (r.toReal)⁻¹ * S ^ (r.toReal)⁻¹) := by
            rw [Real.mul_rpow (by positivity) hS_nn]
        _ ≤ (2 : ℝ) ^ m * (1 * S ^ (r.toReal)⁻¹) := by gcongr
        _ = (2 : ℝ) ^ m * S ^ (r.toReal)⁻¹ := by rw [one_mul]
  calc polySobolevSeminorm2D FiniteElement.refTriangle2D l p q
      ≤ (2 : ℝ) ^ l * polySobolevSeminorm2D FiniteElement.refTriangle2D l ⊤ q := hstep1
    _ ≤ (2 : ℝ) ^ l * (C₀ * polySobolevSeminorm2D FiniteElement.refTriangle2D m 1 q) :=
        mul_le_mul_of_nonneg_left (hC₀ q hq) (by positivity)
    _ ≤ (2 : ℝ) ^ l *
          (C₀ * ((2 : ℝ) ^ m * polySobolevSeminorm2D FiniteElement.refTriangle2D m r q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 hC₀_pos.le) (by positivity)
    _ = (2 : ℝ) ^ (l + m) * C₀ * polySobolevSeminorm2D FiniteElement.refTriangle2D m r q := by
        rw [pow_add]; ring

end ReferenceInverse

/-! ### 2. Affine Scaling and Simplicial Polynomial Sobolev Inverse Inequalities -/

section AffineInverse

private lemma simplexChart_linear_apply (K : Affine.Triangle ℝ Vec2) (u : Vec2) :
    (FiniteElement.simplexChart K).linear u =
      u 0 • (K.points 1 - K.points 0) + u 1 • (K.points 2 - K.points 0) := by
  let A := FiniteElement.simplexChart K
  have hv0 : A 0 = K.points 0 := by
    simpa only [FiniteElement.refSimplex_points_zero] using
      FiniteElement.simplexChart_apply_vertex K 0
  have hv1 : A (EuclideanSpace.single 0 (1 : ℝ)) = K.points 1 := by
    have h := FiniteElement.simplexChart_apply_vertex K (0 : Fin 2).succ
    rwa [FiniteElement.refSimplex_points_succ, Fin.succ_zero_eq_one] at h
  have hv2 : A (EuclideanSpace.single 1 (1 : ℝ)) = K.points 2 := by
    have h := FiniteElement.simplexChart_apply_vertex K (1 : Fin 2).succ
    rwa [FiniteElement.refSimplex_points_succ, Fin.succ_one_eq_two] at h
  have hL0 : A.linear (EuclideanSpace.single 0 (1 : ℝ)) = K.points 1 - K.points 0 := by
    have hv := A.map_vadd (0 : Vec2) (EuclideanSpace.single 0 (1 : ℝ))
    rw [vadd_eq_add, add_zero, vadd_eq_add, hv0, hv1] at hv
    exact eq_sub_of_add_eq hv.symm
  have hL1 : A.linear (EuclideanSpace.single 1 (1 : ℝ)) = K.points 2 - K.points 0 := by
    have hv := A.map_vadd (0 : Vec2) (EuclideanSpace.single 1 (1 : ℝ))
    rw [vadd_eq_add, add_zero, vadd_eq_add, hv0, hv2] at hv
    exact eq_sub_of_add_eq hv.symm
  have hu : u = u 0 • EuclideanSpace.single 0 (1 : ℝ) + u 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext m; fin_cases m <;> simp
  conv_lhs => rw [hu, map_add, map_smul, map_smul, hL0, hL1]

private lemma simplexChart_image_refTriangle2D (K : Affine.Triangle ℝ Vec2) :
    FiniteElement.simplexChart K '' FiniteElement.refTriangle2D.closedInterior =
      K.closedInterior := by
  rw [← FiniteElement.refSimplex_two_eq_refTriangle2D]
  exact FiniteElement.image_closedInterior_simplexChart K

private lemma abs_det_simplexChart (K : Affine.Triangle ℝ Vec2) :
    |LinearMap.det ((FiniteElement.simplexChart K).linear : Vec2 →ₗ[ℝ] Vec2)| =
      2 * triArea2D K := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hL := simplexChart_linear_apply K
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b
      ((FiniteElement.simplexChart K).linear : Vec2 →ₗ[ℝ] Vec2) 0 0 =
      K.points 1 0 - K.points 0 0 := by simp [LinearMap.toMatrix_apply, b, hL]
  have h01 : LinearMap.toMatrix b b
      ((FiniteElement.simplexChart K).linear : Vec2 →ₗ[ℝ] Vec2) 0 1 =
      K.points 2 0 - K.points 0 0 := by simp [LinearMap.toMatrix_apply, b, hL]
  have h10 : LinearMap.toMatrix b b
      ((FiniteElement.simplexChart K).linear : Vec2 →ₗ[ℝ] Vec2) 1 0 =
      K.points 1 1 - K.points 0 1 := by simp [LinearMap.toMatrix_apply, b, hL]
  have h11 : LinearMap.toMatrix b b
      ((FiniteElement.simplexChart K).linear : Vec2 →ₗ[ℝ] Vec2) 1 1 =
      K.points 2 1 - K.points 0 1 := by simp [LinearMap.toMatrix_apply, b, hL]
  rw [h00, h01, h10, h11, triArea2D_def, triSignedArea2D_def, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private noncomputable def matOfLinear (L : Vec2 →ₗ[ℝ] Vec2) (i j : Fin 2) : ℝ :=
  L (EuclideanSpace.single j (1 : ℝ)) i

private lemma matOfLinear_apply (L : Vec2 →ₗ[ℝ] Vec2) (v : Vec2) (i : Fin 2) :
    L v i = ∑ j : Fin 2, matOfLinear L i j * v j := by
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext m; fin_cases m <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  rw [Fin.sum_univ_two]; simp [matOfLinear, smul_eq_mul, mul_comm]

private lemma coordPartial2D_comp_affineEquiv {k : ℕ} (A : Vec2 ≃ᵃ[ℝ] Vec2) {g : Vec2 → ℝ}
    (hg : g ∈ Module.polyFunSubmodule Vec2 k) (i : Fin 2) (u : Vec2) :
    coordPartial2D i (g ∘ A) u =
      ∑ j : Fin 2, matOfLinear (A.linear : Vec2 →ₗ[ℝ] Vec2) j i * coordPartial2D j g (A u) := by
  have hgd : DifferentiableAt ℝ g (A u) :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg).1 (A u)
  have hcomp_deriv : ∀ a : Fin 2,
      coordPartial2D a (g ∘ A) u =
        fderiv ℝ g (A u) (A.linear (EuclideanSpace.single a (1 : ℝ))) := by
    intro a
    have hA_line : HasDerivAt (fun s : ℝ ↦ A (u + s • EuclideanSpace.single a (1 : ℝ)))
        (A.linear (EuclideanSpace.single a (1 : ℝ))) 0 := by
      have hlin : (fun s : ℝ ↦ A (u + s • EuclideanSpace.single a (1 : ℝ))) =
          fun s : ℝ ↦ A u + s • A.linear (EuclideanSpace.single a (1 : ℝ)) := by
        ext s i'
        have h1 : A ((s • EuclideanSpace.single a (1 : ℝ)) +ᵥ u) =
            A.linear (s • EuclideanSpace.single a (1 : ℝ)) +ᵥ A u :=
          A.map_vadd u (s • EuclideanSpace.single a (1 : ℝ))
        rw [vadd_eq_add, vadd_eq_add, add_comm (s • EuclideanSpace.single a (1 : ℝ)) u,
          map_smul, add_comm (s • A.linear (EuclideanSpace.single a (1 : ℝ))) (A u)] at h1
        exact congrArg (fun v : Vec2 ↦ v i') h1
      rw [hlin]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A.linear (EuclideanSpace.single a (1 : ℝ)))
        ).const_add (A u)
    have hgd0 : HasFDerivAt g (fderiv ℝ g (A u))
        (A (u + (0 : ℝ) • EuclideanSpace.single a (1 : ℝ))) := by
      simpa using hgd.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ g (A (u + s • EuclideanSpace.single a (1 : ℝ))))
        (fderiv ℝ g (A u) (A.linear (EuclideanSpace.single a (1 : ℝ)))) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hgd0 hA_line
    fin_cases a <;> exact hline.deriv
  have hg_partial : ∀ j : Fin 2,
      coordPartial2D j g (A u) = fderiv ℝ g (A u) (EuclideanSpace.single j (1 : ℝ)) := by
    intro j
    have hl : HasDerivAt (fun s : ℝ ↦ A u + s • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))
        ).const_add (A u)
    have hgd0 : HasFDerivAt g (fderiv ℝ g (A u))
        (A u + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
      simpa using hgd.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ g (A u + s • EuclideanSpace.single j (1 : ℝ)))
        (fderiv ℝ g (A u) (EuclideanSpace.single j (1 : ℝ))) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hgd0 hl
    fin_cases j <;> exact hline.deriv
  rw [hcomp_deriv i]
  have hvec : A.linear (EuclideanSpace.single i (1 : ℝ)) =
      ∑ j : Fin 2, matOfLinear (A.linear : Vec2 →ₗ[ℝ] Vec2) j i •
        EuclideanSpace.single j (1 : ℝ) := by
    ext m; rw [Fin.sum_univ_two]; fin_cases m <;> simp [matOfLinear]
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, hg_partial j]

private lemma matOfLinear_simplexChart_bound {σ_reg : ℝ} (K : Affine.Triangle ℝ Vec2)
    (hreg : Metric.diam K.closedInterior ≤ σ_reg * inscribedDiam2D K) (i j : Fin 2) :
    |matOfLinear ((FiniteElement.simplexChart K).linear : Vec2 →ₗ[ℝ] Vec2) i j| ≤
      σ_reg * inscribedDiam2D K := by
  have hcol : ∀ a : Fin 2,
      (FiniteElement.simplexChart K).linear (EuclideanSpace.single a (1 : ℝ)) =
        if a = 0 then K.points 1 - K.points 0 else K.points 2 - K.points 0 := fun a ↦ by
    rw [simplexChart_linear_apply]
    fin_cases a <;> simp
  have hnorm_le : ‖(FiniteElement.simplexChart K).linear (EuclideanSpace.single j (1 : ℝ))‖ ≤
      Metric.diam K.closedInterior := by
    rw [hcol j]
    split_ifs
    · rw [← dist_eq_norm, dist_comm]
      exact Metric.dist_le_diam_of_mem K.isCompact_closedInterior.isBounded
        (K.point_mem_closedInterior 0) (K.point_mem_closedInterior 1)
    · rw [← dist_eq_norm, dist_comm]
      exact Metric.dist_le_diam_of_mem K.isCompact_closedInterior.isBounded
        (K.point_mem_closedInterior 0) (K.point_mem_closedInterior 2)
  have hcoord : |matOfLinear ((FiniteElement.simplexChart K).linear : Vec2 →ₗ[ℝ] Vec2) i j| ≤
      ‖(FiniteElement.simplexChart K).linear (EuclideanSpace.single j (1 : ℝ))‖ := by
    change |((FiniteElement.simplexChart K).linear (EuclideanSpace.single j (1 : ℝ))) i| ≤ _
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
      ((FiniteElement.simplexChart K).linear (EuclideanSpace.single j (1 : ℝ))) i
  exact (hcoord.trans hnorm_le).trans hreg

private lemma matOfLinear_simplexChart_symm_bound {σ_reg : ℝ} (K : Affine.Triangle ℝ Vec2)
    (hreg : Metric.diam K.closedInterior ≤ σ_reg * inscribedDiam2D K) (i j : Fin 2) :
    |matOfLinear ((FiniteElement.simplexChart K).symm.linear : Vec2 →ₗ[ℝ] Vec2) i j| ≤
      (2 / 3 * σ_reg) * (inscribedDiam2D K)⁻¹ := by
  let L := ((FiniteElement.simplexChart K).linear : Vec2 →ₗ[ℝ] Vec2)
  let Linv := ((FiniteElement.simplexChart K).symm.linear : Vec2 →ₗ[ℝ] Vec2)
  let detL := matOfLinear L 0 0 * matOfLinear L 1 1 - matOfLinear L 0 1 * matOfLinear L 1 0
  have hdet_eq : detL = LinearMap.det L := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [detL, LinearMap.toMatrix_apply, b, matOfLinear]
  have hdet_abs : |detL| = 2 * triArea2D K := by rw [hdet_eq]; exact abs_det_simplexChart K
  have hL_inv_0 : L (Linv (EuclideanSpace.single 0 (1 : ℝ))) = EuclideanSpace.single 0 (1 : ℝ) := by
    change (FiniteElement.simplexChart K).linear
      ((FiniteElement.simplexChart K).symm.linear _) = _; simp
  have hL_inv_1 : L (Linv (EuclideanSpace.single 1 (1 : ℝ))) = EuclideanSpace.single 1 (1 : ℝ) := by
    change (FiniteElement.simplexChart K).linear
      ((FiniteElement.simplexChart K).symm.linear _) = _; simp
  have hsolve : ∀ i' j' : Fin 2,
      |matOfLinear Linv i' j'| = |matOfLinear L (1 - j') (1 - i')| / |detL| := fun i' j' ↦ by
    have heq : detL * matOfLinear Linv i' j' =
        (if i' = j' then 1 else -1) * matOfLinear L (1 - j') (1 - i') := by
      have h00 := congrArg (fun v : Vec2 ↦ v 0) hL_inv_0
      have h10 := congrArg (fun v : Vec2 ↦ v 1) hL_inv_0
      have h01 := congrArg (fun v : Vec2 ↦ v 0) hL_inv_1
      have h11 := congrArg (fun v : Vec2 ↦ v 1) hL_inv_1
      rw [matOfLinear_apply, Fin.sum_univ_two] at h00 h10 h01 h11
      simp only at h00 h10 h01 h11
      change matOfLinear L 0 0 * matOfLinear Linv 0 0 +
        matOfLinear L 0 1 * matOfLinear Linv 1 0 = 1 at h00
      change matOfLinear L 1 0 * matOfLinear Linv 0 0 +
        matOfLinear L 1 1 * matOfLinear Linv 1 0 = 0 at h10
      change matOfLinear L 0 0 * matOfLinear Linv 0 1 +
        matOfLinear L 0 1 * matOfLinear Linv 1 1 = 0 at h01
      change matOfLinear L 1 0 * matOfLinear Linv 0 1 +
        matOfLinear L 1 1 * matOfLinear Linv 1 1 = 1 at h11
      fin_cases i' <;> fin_cases j' <;> simp only [detL, Fin.isValue, ↓reduceIte, one_ne_zero,
        zero_ne_one, sub_self, sub_zero, Fin.zero_eta, Fin.mk_one]
      · calc (matOfLinear L 0 0 * matOfLinear L 1 1 - matOfLinear L 0 1 * matOfLinear L 1 0) *
            matOfLinear Linv 0 0
          _ = matOfLinear L 1 1 *
                (matOfLinear L 0 0 * matOfLinear Linv 0 0 +
                  matOfLinear L 0 1 * matOfLinear Linv 1 0) -
              matOfLinear L 0 1 *
                (matOfLinear L 1 0 * matOfLinear Linv 0 0 +
                  matOfLinear L 1 1 * matOfLinear Linv 1 0) := by ring
          _ = 1 * matOfLinear L 1 1 := by rw [h00, h10]; ring
      · calc (matOfLinear L 0 0 * matOfLinear L 1 1 - matOfLinear L 0 1 * matOfLinear L 1 0) *
            matOfLinear Linv 0 1
          _ = matOfLinear L 1 1 *
                (matOfLinear L 0 0 * matOfLinear Linv 0 1 +
                  matOfLinear L 0 1 * matOfLinear Linv 1 1) -
              matOfLinear L 0 1 *
                (matOfLinear L 1 0 * matOfLinear Linv 0 1 +
                  matOfLinear L 1 1 * matOfLinear Linv 1 1) := by ring
          _ = -1 * matOfLinear L 0 1 := by rw [h01, h11]; ring
      · calc (matOfLinear L 0 0 * matOfLinear L 1 1 - matOfLinear L 0 1 * matOfLinear L 1 0) *
            matOfLinear Linv 1 0
          _ = matOfLinear L 0 0 *
                (matOfLinear L 1 0 * matOfLinear Linv 0 0 +
                  matOfLinear L 1 1 * matOfLinear Linv 1 0) -
              matOfLinear L 1 0 *
                (matOfLinear L 0 0 * matOfLinear Linv 0 0 +
                  matOfLinear L 0 1 * matOfLinear Linv 1 0) := by ring
          _ = -1 * matOfLinear L 1 0 := by rw [h00, h10]; ring
      · calc (matOfLinear L 0 0 * matOfLinear L 1 1 - matOfLinear L 0 1 * matOfLinear L 1 0) *
            matOfLinear Linv 1 1
          _ = matOfLinear L 0 0 *
                (matOfLinear L 1 0 * matOfLinear Linv 0 1 +
                  matOfLinear L 1 1 * matOfLinear Linv 1 1) -
              matOfLinear L 1 0 *
                (matOfLinear L 0 0 * matOfLinear Linv 0 1 +
                  matOfLinear L 0 1 * matOfLinear Linv 1 1) := by ring
          _ = 1 * matOfLinear L 0 0 := by rw [h01, h11]; ring
    have hdet_ne : detL ≠ 0 := abs_ne_zero.mp (by rw [hdet_abs]; linarith [triArea2D_pos K])
    have habs_eq : |detL| * |matOfLinear Linv i' j'| = |matOfLinear L (1 - j') (1 - i')| := by
      rw [← abs_mul, heq, abs_mul]
      have hsign : |(if i' = j' then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
      rw [hsign, one_mul]
    rw [← habs_eq, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hdet_ne)]
  have hperim_ge : 3 * inscribedDiam2D K ≤ triPerimeter2D K := by
    rw [triPerimeter2D_def, Fin.sum_univ_three]
    linarith [inscribedDiam2D_le_edgeLength2D K 0, inscribedDiam2D_le_edgeLength2D K 1,
      inscribedDiam2D_le_edgeLength2D K 2]
  have harea_ge : 3 / 4 * (inscribedDiam2D K) ^ 2 ≤ triArea2D K := by
    have hperim_pos := triPerimeter2D_pos K
    have hinsc_def := inscribedDiam2D_eq_four_mul_triArea2D_div_triPerimeter2D K
    rw [eq_div_iff hperim_pos.ne'] at hinsc_def
    nlinarith [inscribedDiam2D_pos K]
  have hdet_ge : 3 / 2 * (inscribedDiam2D K) ^ 2 ≤ |detL| := by rw [hdet_abs]; linarith
  have hdet_pos : 0 < |detL| := by rw [hdet_abs]; linarith [triArea2D_pos K]
  have hinsc_pos : 0 < inscribedDiam2D K := inscribedDiam2D_pos K
  have hnum := matOfLinear_simplexChart_bound K hreg (1 - j) (1 - i)
  rw [hsolve i j, div_le_iff₀ hdet_pos]
  calc |matOfLinear L (1 - j) (1 - i)|
      ≤ σ_reg * inscribedDiam2D K := hnum
    _ = (2 / 3 * σ_reg) * (inscribedDiam2D K)⁻¹ * (3 / 2 * (inscribedDiam2D K) ^ 2) := by
        field_simp [hinsc_pos.ne']
    _ ≤ (2 / 3 * σ_reg) * (inscribedDiam2D K)⁻¹ * |detL| := by
        have hσ_nn : 0 ≤ σ_reg := by
          have := inscribedDiam2D_le_diam_closedInterior K
          nlinarith [inscribedDiam2D_pos K]
        exact mul_le_mul_of_nonneg_left hdet_ge (by positivity)

private lemma abs_iteratedPartial2D_comp_affineEquiv_le {k l : ℕ} (A : Vec2 ≃ᵃ[ℝ] Vec2)
    {g : Vec2 → ℝ} (hg : g ∈ Module.polyFunSubmodule Vec2 k)
    {M : ℝ} (hM : ∀ i j : Fin 2, |matOfLinear (A.linear : Vec2 →ₗ[ℝ] Vec2) j i| ≤ M)
    (hM_nn : 0 ≤ M) (α : Fin l → Fin 2) (u : Vec2) :
    |iteratedPartial2D α (g ∘ A) u| ≤
      M ^ l * ∑ β : Fin l → Fin 2, |iteratedPartial2D β g (A u)| := by
  induction l generalizing g with
  | zero => rw [Fintype.sum_unique]; simp [pow_zero, iteratedPartial2D_zero]
  | succ l ih =>
    have hsplit_eq : iteratedPartial2D α (g ∘ A) u =
        iteratedPartial2D (fun j : Fin l ↦ α j.succ) (coordPartial2D (α 0) (g ∘ A)) u :=
      congrFun (coordPartial2D_iteratedPartial2D_comm (α 0) (fun j ↦ α j.succ)
        (FiniteElement.comp_affineEquiv_mem_polyFunSubmodule A hg)) u
    have hcoord_eq : coordPartial2D (α 0) (g ∘ A) =
        fun v ↦ ∑ j : Fin 2, matOfLinear (A.linear : Vec2 →ₗ[ℝ] Vec2) j (α 0) *
          ((coordPartial2D j g) ∘ A) v :=
      funext fun v ↦ coordPartial2D_comp_affineEquiv A hg (α 0) v
    have hcd_mem := fun j : Fin 2 ↦ coordPartial2D_mem_polyFunSubmodule hg j
    have hcd_comp_mem := fun j : Fin 2 ↦
      FiniteElement.comp_affineEquiv_mem_polyFunSubmodule A (hcd_mem j)
    rw [hsplit_eq, hcoord_eq]
    have hlin := congrFun (iteratedPartial2D_linear_comb (fun j : Fin l ↦ α j.succ) hcd_comp_mem
      (fun j ↦ matOfLinear (A.linear : Vec2 →ₗ[ℝ] Vec2) j (α 0))) u
    rw [hlin]
    have htri : |∑ j : Fin 2, matOfLinear (A.linear : Vec2 →ₗ[ℝ] Vec2) j (α 0) *
        iteratedPartial2D (fun m ↦ α m.succ) ((coordPartial2D j g) ∘ A) u| ≤
        ∑ j : Fin 2, M * (M ^ l * ∑ γ : Fin l → Fin 2,
          |iteratedPartial2D γ (coordPartial2D j g) (A u)|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (hM (α 0) j) (ih (hcd_mem j) (fun m ↦ α m.succ)) (abs_nonneg _) hM_nn
    refine htri.trans_eq ?_
    have hreord : (∑ j : Fin 2, ∑ γ : Fin l → Fin 2,
        |iteratedPartial2D γ (coordPartial2D j g) (A u)|) =
        ∑ β : Fin (l + 1) → Fin 2, |iteratedPartial2D β g (A u)| := by
      let e : Fin 2 × (Fin l → Fin 2) ≃ (Fin (l + 1) → Fin 2) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun β ↦ (β 0, fun m ↦ β m.succ)
          left_inv := fun ⟨j, γ⟩ ↦ Prod.ext rfl (funext fun m ↦ rfl)
          right_inv := fun β ↦ funext fun i ↦ by
            cases i using Fin.cases with | zero => rfl | succ m => rfl }
      rw [← Fintype.sum_prod_type (f := fun p : Fin 2 × (Fin l → Fin 2) ↦
        |iteratedPartial2D p.2 (coordPartial2D p.1 g) (A u)|)]
      refine Finset.sum_bij (fun p _ ↦ e p) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ e.injective h) (fun β _ ↦ ⟨e.symm β, Finset.mem_univ _,
          e.apply_symm_apply β⟩) fun p _ ↦ ?_
      have hcomm := congrFun (coordPartial2D_iteratedPartial2D_comm p.1 p.2 hg) (A u)
      have hcons : iteratedPartial2D (e p) g (A u) =
          coordPartial2D p.1 (iteratedPartial2D p.2 g) (A u) :=
        congrFun (iteratedPartial2D_cons p.1 p.2 g) (A u)
      rw [hcons, hcomm]
    have hsum_mul : ∑ x : Fin 2, M * (M ^ l * ∑ γ : Fin l → Fin 2,
        |iteratedPartial2D γ (coordPartial2D x g) (A u)|) =
        M * (M ^ l * ∑ x : Fin 2, ∑ γ : Fin l → Fin 2,
          |iteratedPartial2D γ (coordPartial2D x g) (A u)|) := by
      simp_rw [← Finset.mul_sum]
    rw [hsum_mul, hreord, pow_succ', mul_assoc]

private lemma polySobolevSeminorm2D_pullback_le {k l : ℕ} (A : Vec2 ≃ᵃ[ℝ] Vec2)
    (K₁ K₂ : Affine.Triangle ℝ Vec2) (himg : A '' K₁.closedInterior = K₂.closedInterior)
    {g : Vec2 → ℝ} (hg : g ∈ Module.polyFunSubmodule Vec2 k)
    {M : ℝ} (hM : ∀ i j : Fin 2, |matOfLinear (A.linear : Vec2 →ₗ[ℝ] Vec2) j i| ≤ M)
    (hM_nn : 0 ≤ M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    polySobolevSeminorm2D K₁ l p (g ∘ A) ≤
      (4 : ℝ) ^ l * M ^ l *
        (|LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2)|⁻¹) ^ ((p⁻¹).toReal) *
        polySobolevSeminorm2D K₂ l p g := by
  have hdet_pos : 0 < |LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2)| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' A.linear).ne_zero
  by_cases hpt : p = ⊤
  · subst hpt
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one,
      polySobolevSeminorm2D_top]
    refine Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦ ?_
    refine FiniteElement.supNormOn_le_of_forall
      ⟨K₁.points 0, K₁.point_mem_closedInterior 0⟩ fun u hu ↦ ?_
    have hAu : A u ∈ K₂.closedInterior := himg ▸ ⟨u, hu, rfl⟩
    let S := Finset.univ.sup' Finset.univ_nonempty fun β : Fin l → Fin 2 ↦
      FiniteElement.supNormOn K₂.closedInterior (iteratedPartial2D β g)
    have hsum_le : ∑ β : Fin l → Fin 2, |iteratedPartial2D β g (A u)| ≤ (2 : ℝ) ^ l * S := by
      calc ∑ β : Fin l → Fin 2, |iteratedPartial2D β g (A u)|
          ≤ ∑ _β : Fin l → Fin 2, S := Finset.sum_le_sum fun β _ ↦ by
            have hbdd : BddAbove ((fun x ↦ |iteratedPartial2D β g x|) '' K₂.closedInterior) :=
              (K₂.isCompact_closedInterior.image
                (continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule hg β))
                ).bddAbove
            exact (FiniteElement.abs_apply_le_supNormOn hbdd hAu).trans
              (Finset.le_sup' (fun δ : Fin l → Fin 2 ↦
                FiniteElement.supNormOn K₂.closedInterior (iteratedPartial2D δ g))
                (Finset.mem_univ β))
        _ = (2 : ℝ) ^ l * S := by simp [Finset.sum_const, Fintype.card_fin]
    have h4 : (2 : ℝ) ^ l ≤ (4 : ℝ) ^ l := by gcongr; norm_num
    have hS_nn : 0 ≤ S := (FiniteElement.supNormOn_nonneg _).trans
      (Finset.le_sup' (fun β : Fin l → Fin 2 ↦
        FiniteElement.supNormOn K₂.closedInterior (iteratedPartial2D β g))
        (Finset.mem_univ (fun _ ↦ 0)))
    calc |iteratedPartial2D α (g ∘ A) u|
        ≤ M ^ l * ∑ β : Fin l → Fin 2, |iteratedPartial2D β g (A u)| :=
          abs_iteratedPartial2D_comp_affineEquiv_le A hg hM hM_nn α u
      _ ≤ M ^ l * ((2 : ℝ) ^ l * S) := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hM_nn _)
      _ ≤ M ^ l * ((4 : ℝ) ^ l * S) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hS_nn) (pow_nonneg hM_nn _)
      _ = (4 : ℝ) ^ l * M ^ l * S := by ring
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
    have hp_ge1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
    rw [polySobolevSeminorm2D_of_ne_top _ _ hpt, polySobolevSeminorm2D_of_ne_top _ _ hpt,
      ENNReal.toReal_inv]
    have hpt_rpow : ∀ α : Fin l → Fin 2, ∀ u : Vec2,
        |iteratedPartial2D α (g ∘ A) u| ^ p.toReal ≤
          M ^ ((l : ℝ) * p.toReal) * (2 : ℝ) ^ (l * (p.toReal - 1)) *
            ∑ β : Fin l → Fin 2, |iteratedPartial2D β g (A u)| ^ p.toReal := fun α u ↦ by
      have h1 := Real.rpow_le_rpow (abs_nonneg _)
        (abs_iteratedPartial2D_comp_affineEquiv_le A hg hM hM_nn α u) hp_pos.le
      rw [Real.mul_rpow (pow_nonneg hM_nn _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul hM_nn] at h1
      have hw : ∑ _β ∈ (Finset.univ : Finset (Fin l → Fin 2)), ((2 : ℝ) ^ l)⁻¹ = 1 := by
        simp [Finset.sum_const, Fintype.card_fin]
      have har := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
        (fun _ ↦ ((2 : ℝ) ^ l)⁻¹) (fun β ↦ (2 : ℝ) ^ l * |iteratedPartial2D β g (A u)|)
        (fun _ _ ↦ by positivity) hw (fun _ _ ↦ by positivity) hp_ge1
      have hLHS_eq : (∑ β : Fin l → Fin 2, ((2 : ℝ) ^ l)⁻¹ *
          ((2 : ℝ) ^ l * |iteratedPartial2D β g (A u)|)) =
          ∑ β : Fin l → Fin 2, |iteratedPartial2D β g (A u)| := by
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        field_simp [show (2 : ℝ) ^ l ≠ 0 by positivity]
      have hRHS_eq : (∑ β : Fin l → Fin 2, ((2 : ℝ) ^ l)⁻¹ *
          ((2 : ℝ) ^ l * |iteratedPartial2D β g (A u)|) ^ p.toReal) =
          (2 : ℝ) ^ ((l : ℝ) * (p.toReal - 1)) *
            ∑ β : Fin l → Fin 2, |iteratedPartial2D β g (A u)| ^ p.toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Real.mul_rpow (by positivity) (abs_nonneg _), ← mul_assoc,
          show ((2 : ℝ) ^ l)⁻¹ * ((2 : ℝ) ^ l) ^ p.toReal =
              (2 : ℝ) ^ ((l : ℝ) * (p.toReal - 1)) by
            have h2l : (2 : ℝ) ^ l = (2 : ℝ) ^ (l : ℝ) := (Real.rpow_natCast 2 l).symm
            rw [h2l, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_add (by norm_num)]
            congr 1; ring]
      rw [hLHS_eq, hRHS_eq] at har
      calc |iteratedPartial2D α (g ∘ A) u| ^ p.toReal
          ≤ M ^ ((l : ℝ) * p.toReal) *
              (∑ β : Fin l → Fin 2, |iteratedPartial2D β g (A u)|) ^ p.toReal := by
            simpa using h1
        _ ≤ M ^ ((l : ℝ) * p.toReal) * ((2 : ℝ) ^ ((l : ℝ) * (p.toReal - 1)) *
              ∑ β : Fin l → Fin 2, |iteratedPartial2D β g (A u)| ^ p.toReal) :=
            mul_le_mul_of_nonneg_left har (Real.rpow_nonneg hM_nn _)
        _ = M ^ ((l : ℝ) * p.toReal) * (2 : ℝ) ^ ((l : ℝ) * (p.toReal - 1)) *
              ∑ β : Fin l → Fin 2, |iteratedPartial2D β g (A u)| ^ p.toReal := by ring
    have hint_A_eq : ∀ β : Fin l → Fin 2,
        ∫ u in K₁.closedInterior, |iteratedPartial2D β g (A u)| ^ p.toReal =
          |LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2)|⁻¹ *
            ∫ x in K₂.closedInterior, |iteratedPartial2D β g x| ^ p.toReal := fun β ↦ by
      let Ac : Vec2 →ᴬ[ℝ] Vec2 := A.toContinuousAffineEquiv.toContinuousAffineMap
      have hf' : ∀ u ∈ K₁.closedInterior, HasFDerivWithinAt (A : Vec2 → Vec2) Ac.contLinear
          K₁.closedInterior u := fun u _ ↦ Ac.hasFDerivWithinAt
      have hdet : Ac.contLinear.det = LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2) := rfl
      have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
        K₁.isClosed_closedInterior.measurableSet hf' A.injective.injOn
        (fun x ↦ |iteratedPartial2D β g x| ^ p.toReal)
      rw [himg] at hchg
      simp_rw [hdet, smul_eq_mul] at hchg
      rw [integral_const_mul] at hchg
      rw [hchg, ← mul_assoc, inv_mul_cancel₀ hdet_pos.ne', one_mul]
    have hcomp_mem := FiniteElement.comp_affineEquiv_mem_polyFunSubmodule A hg
    have hint_sum : ∀ α : Fin l → Fin 2,
        ∫ u in K₁.closedInterior, |iteratedPartial2D α (g ∘ A) u| ^ p.toReal ≤
          M ^ ((l : ℝ) * p.toReal) * (2 : ℝ) ^ ((l : ℝ) * (p.toReal - 1)) *
            |LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2)|⁻¹ *
            ∑ β : Fin l → Fin 2, ∫ x in K₂.closedInterior, |iteratedPartial2D β g x| ^ p.toReal :=
      fun α ↦ by
        have hintL := integrableOn_abs_iteratedPartial2D_rpow (K := K₁) hcomp_mem α hp_pos.le
        have hintR_term : ∀ β : Fin l → Fin 2,
            IntegrableOn (fun u ↦ |iteratedPartial2D β g (A u)| ^ p.toReal)
              K₁.closedInterior volume := fun β ↦
          (((continuous_abs.comp ((continuous_iteratedPartial2D_of_mem_polyFunSubmodule hg β).comp
            A.toContinuousAffineEquiv.continuous)).rpow_const
            fun _ ↦ Or.inr hp_pos.le).continuousOn).integrableOn_compact
            K₁.isCompact_closedInterior
        have hintR : IntegrableOn (fun u ↦
            M ^ ((l : ℝ) * p.toReal) * (2 : ℝ) ^ ((l : ℝ) * (p.toReal - 1)) *
              ∑ β : Fin l → Fin 2, |iteratedPartial2D β g (A u)| ^ p.toReal)
            K₁.closedInterior volume :=
          (integrable_finsetSum Finset.univ fun β _ ↦ hintR_term β).const_mul _
        have hmono := setIntegral_mono_on hintL hintR K₁.isClosed_closedInterior.measurableSet
          fun u _ ↦ hpt_rpow α u
        rw [integral_const_mul, integral_finsetSum Finset.univ fun β _ ↦ hintR_term β] at hmono
        simp_rw [hint_A_eq, ← Finset.mul_sum] at hmono
        exact hmono.trans_eq (by ring)
    have hS_nn : 0 ≤ ∑ β : Fin l → Fin 2,
        ∫ x in K₂.closedInterior, |iteratedPartial2D β g x| ^ p.toReal :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have htot_le : (∑ α : Fin l → Fin 2,
        ∫ u in K₁.closedInterior, |iteratedPartial2D α (g ∘ A) u| ^ p.toReal) ≤
        ((4 : ℝ) ^ ((l : ℝ) * p.toReal) * M ^ ((l : ℝ) * p.toReal) *
          |LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2)|⁻¹) *
          ∑ β : Fin l → Fin 2, ∫ x in K₂.closedInterior, |iteratedPartial2D β g x| ^ p.toReal := by
      have h2_bound : (2 : ℝ) ^ l * (2 : ℝ) ^ (l * (p.toReal - 1)) ≤
          (4 : ℝ) ^ ((l : ℝ) * p.toReal) := by
        have h2l : (2 : ℝ) ^ l = (2 : ℝ) ^ (l : ℝ) := (Real.rpow_natCast 2 l).symm
        rw [h2l, ← Real.rpow_add (by norm_num),
          show (l : ℝ) + (l : ℝ) * (p.toReal - 1) = (l : ℝ) * p.toReal by ring]
        exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
      calc ∑ α : Fin l → Fin 2,
            ∫ u in K₁.closedInterior, |iteratedPartial2D α (g ∘ A) u| ^ p.toReal
          ≤ ∑ _α : Fin l → Fin 2,
              M ^ ((l : ℝ) * p.toReal) * (2 : ℝ) ^ ((l : ℝ) * (p.toReal - 1)) *
                |LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2)|⁻¹ *
                ∑ β : Fin l → Fin 2,
                  ∫ x in K₂.closedInterior, |iteratedPartial2D β g x| ^ p.toReal :=
            Finset.sum_le_sum fun α _ ↦ hint_sum α
        _ = ((2 : ℝ) ^ l * (2 : ℝ) ^ ((l : ℝ) * (p.toReal - 1))) * (M ^ ((l : ℝ) * p.toReal) *
              |LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2)|⁻¹ *
              ∑ β : Fin l → Fin 2,
                ∫ x in K₂.closedInterior, |iteratedPartial2D β g x| ^ p.toReal) := by
            simp [Finset.sum_const, Fintype.card_fin]; ring
        _ ≤ ((4 : ℝ) ^ ((l : ℝ) * p.toReal) * M ^ ((l : ℝ) * p.toReal) *
              |LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2)|⁻¹) *
              ∑ β : Fin l → Fin 2,
                ∫ x in K₂.closedInterior, |iteratedPartial2D β g x| ^ p.toReal := by
            have := mul_le_mul_of_nonneg_right h2_bound (by positivity :
              0 ≤ M ^ ((l : ℝ) * p.toReal) * |LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2)|⁻¹ *
                ∑ β : Fin l → Fin 2, ∫ x in K₂.closedInterior, |iteratedPartial2D β g x| ^ p.toReal)
            linarith
    have hsum_nn : 0 ≤ ∑ α : Fin l → Fin 2,
        ∫ u in K₁.closedInterior, |iteratedPartial2D α (g ∘ A) u| ^ p.toReal :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hrpow := Real.rpow_le_rpow hsum_nn htot_le (inv_pos.mpr hp_pos).le
    rw [Real.mul_rpow (by positivity) hS_nn,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hdet_pos.le),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hM_nn _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hM_nn,
      show ((l : ℝ) * p.toReal) * (p.toReal)⁻¹ = l by field_simp [hp_pos.ne'],
      Real.rpow_natCast, Real.rpow_natCast] at hrpow
    exact hrpow

/-- **Simplicial polynomial Sobolev inverse inequality** (`\label{thm:dg-simplex-inverse-ineq}`):
for every shape-regularity bound `σ_reg > 0`, polynomial degree `k`, and differentiation orders
`m ≤ l`, there exists `C > 0` depending only on `σ_reg`, `k`, `l`, and `m` such that for every
`σ_reg`-shape-regular planar affine triangle `K`, every `p, r : ℝ≥0∞` with `1 ≤ p` and `1 ≤ r`,
and every `q ∈ Module.polyFunSubmodule Vec2 k`,
`polySobolevSeminorm2D K l p q ≤
  C * (inscribedDiam2D K) ^ ((m : ℝ) - (l : ℝ) + 2 * ((p⁻¹).toReal - (r⁻¹).toReal)) *
    polySobolevSeminorm2D K m r q`. -/
theorem exists_polySobolevSeminorm2D_inverse_ineq {σ_reg : ℝ} (hσ : 0 < σ_reg) (k : ℕ)
    {m l : ℕ} (hml : m ≤ l) :
    ∃ C > 0, ∀ K : Affine.Triangle ℝ Vec2,
      Metric.diam K.closedInterior ≤ σ_reg * inscribedDiam2D K →
      ∀ (p r : ℝ≥0∞), 1 ≤ p → 1 ≤ r →
      ∀ q ∈ Module.polyFunSubmodule Vec2 k,
        polySobolevSeminorm2D K l p q ≤
          C * (inscribedDiam2D K) ^ ((m : ℝ) - (l : ℝ) + 2 * ((p⁻¹).toReal - (r⁻¹).toReal)) *
            polySobolevSeminorm2D K m r q := by
  by_cases hσ1 : σ_reg < 1
  · refine ⟨1, zero_lt_one, fun K hreg ↦ ?_⟩
    exfalso
    have hle := (inscribedDiam2D_le_diam_closedInterior K).trans hreg
    nlinarith [inscribedDiam2D_pos K]
  · have hσ_ge1 : 1 ≤ σ_reg := not_lt.mp hσ1
    obtain ⟨C_ref, hC_ref_pos, hC_ref⟩ := refTriangle2D_inverse_all_exponents k m l hml
    let C : ℝ := C_ref * (4 : ℝ) ^ (l + m) * ((2 / 3 : ℝ) * σ_reg) ^ l * σ_reg ^ m * σ_reg ^ 2
    refine ⟨C, by positivity, fun K hreg p r hp hr q hq ↦ ?_⟩
    let A := FiniteElement.simplexChart K
    let qHat : Vec2 → ℝ := q ∘ A
    have hqHat : qHat ∈ Module.polyFunSubmodule Vec2 k :=
      FiniteElement.comp_affineEquiv_mem_polyFunSubmodule A hq
    have hA_img : A '' FiniteElement.refTriangle2D.closedInterior = K.closedInterior :=
      simplexChart_image_refTriangle2D K
    have hAinv_img : A.symm '' K.closedInterior = FiniteElement.refTriangle2D.closedInterior := by
      rw [← hA_img]; ext u; simp
    have hdetA : |LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2)| = 2 * triArea2D K :=
      abs_det_simplexChart K
    have hdetAinv : |LinearMap.det (A.symm.linear : Vec2 →ₗ[ℝ] Vec2)| = (2 * triArea2D K)⁻¹ := by
      have hmul := LinearEquiv.det_mul_det_symm A.linear
      change LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2) *
          LinearMap.det (A.symm.linear : Vec2 →ₗ[ℝ] Vec2) = 1 at hmul
      have hmul_abs := congrArg abs hmul
      rw [abs_mul, abs_one, hdetA] at hmul_abs
      nlinarith [inv_mul_cancel₀ (show 2 * triArea2D K ≠ 0 by linarith [triArea2D_pos K]),
        abs_nonneg (LinearMap.det (A.symm.linear : Vec2 →ₗ[ℝ] Vec2))]
    have h2area_pos : 0 < 2 * triArea2D K := by linarith [triArea2D_pos K]
    have hinsc_pos : 0 < inscribedDiam2D K := inscribedDiam2D_pos K
    have hpull_K : polySobolevSeminorm2D K l p q ≤
        (4 : ℝ) ^ l * ((2 / 3 * σ_reg) * (inscribedDiam2D K)⁻¹) ^ l *
          (2 * triArea2D K) ^ ((p⁻¹).toReal) *
          polySobolevSeminorm2D FiniteElement.refTriangle2D l p qHat := by
      have hq_eq : q = qHat ∘ A.symm := by ext x; simp [qHat]
      have h1 := polySobolevSeminorm2D_pullback_le (l := l) A.symm K
        FiniteElement.refTriangle2D hAinv_img hqHat
        (fun i j ↦ matOfLinear_simplexChart_symm_bound K hreg j i) (by positivity) hp
      rwa [← hq_eq, hdetAinv, inv_inv] at h1
    have hpull_ref : polySobolevSeminorm2D FiniteElement.refTriangle2D m r qHat ≤
        (4 : ℝ) ^ m * (σ_reg * inscribedDiam2D K) ^ m *
          ((2 * triArea2D K)⁻¹) ^ ((r⁻¹).toReal) * polySobolevSeminorm2D K m r q :=
      (polySobolevSeminorm2D_pullback_le (l := m) A FiniteElement.refTriangle2D K hA_img hq
        (fun i j ↦ matOfLinear_simplexChart_bound K hreg j i) (by positivity) hr
        ).trans_eq (by rw [hdetA])
    have h2area_lo : 3 / 2 * (inscribedDiam2D K) ^ 2 ≤ 2 * triArea2D K := by
      have hperim_ge : 3 * inscribedDiam2D K ≤ triPerimeter2D K := by
        rw [triPerimeter2D_def, Fin.sum_univ_three]
        linarith [inscribedDiam2D_le_edgeLength2D K 0, inscribedDiam2D_le_edgeLength2D K 1,
          inscribedDiam2D_le_edgeLength2D K 2]
      have hperim_pos := triPerimeter2D_pos K
      have hinsc_def := inscribedDiam2D_eq_four_mul_triArea2D_div_triPerimeter2D K
      rw [eq_div_iff hperim_pos.ne'] at hinsc_def
      nlinarith
    have h2area_hi : 2 * triArea2D K ≤ (σ_reg * inscribedDiam2D K) ^ 2 := by
      have h1 : 2 * triArea2D K ≤ edgeLength2D K 0 * edgeLength2D K 2 := by
        have h2a : 2 * triArea2D K =
            |(K.points 2 - K.points 1) 0 * (K.points 0 - K.points 1) 1 -
              (K.points 0 - K.points 1) 0 * (K.points 2 - K.points 1) 1| := by
          rw [triArea2D_def, triSignedArea2D_def, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [show 2 * (|(K.points 1 0 - K.points 0 0) * (K.points 2 1 - K.points 0 1) -
              (K.points 2 0 - K.points 0 0) * (K.points 1 1 - K.points 0 1)| / 2) =
              |(K.points 1 0 - K.points 0 0) * (K.points 2 1 - K.points 0 1) -
              (K.points 2 0 - K.points 0 0) * (K.points 1 1 - K.points 0 1)| by ring]
          congr 1; simp only [PiLp.sub_apply]; ring
        have hcs : |(K.points 2 - K.points 1) 0 * (K.points 0 - K.points 1) 1 -
            (K.points 0 - K.points 1) 0 * (K.points 2 - K.points 1) 1| ≤
            ‖K.points 2 - K.points 1‖ * ‖K.points 0 - K.points 1‖ := by
          have hsq : |(K.points 2 - K.points 1) 0 * (K.points 0 - K.points 1) 1 -
              (K.points 0 - K.points 1) 0 * (K.points 2 - K.points 1) 1| ^ 2 ≤
              (‖K.points 2 - K.points 1‖ * ‖K.points 0 - K.points 1‖) ^ 2 := by
            rw [sq_abs, mul_pow, norm_sq_eq_coord_sum, norm_sq_eq_coord_sum]
            nlinarith [sq_nonneg ((K.points 2 - K.points 1) 0 * (K.points 0 - K.points 1) 0 +
              (K.points 2 - K.points 1) 1 * (K.points 0 - K.points 1) 1)]
          nlinarith [abs_nonneg ((K.points 2 - K.points 1) 0 * (K.points 0 - K.points 1) 1 -
              (K.points 0 - K.points 1) 0 * (K.points 2 - K.points 1) 1),
            mul_nonneg (norm_nonneg (K.points 2 - K.points 1))
              (norm_nonneg (K.points 0 - K.points 1))]
        rw [h2a]
        refine hcs.trans_eq ?_
        rw [edgeLength2D_def, edgeLength2D_def, show (0 : Fin 3) + 1 = 1 by decide,
          show (0 : Fin 3) + 2 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide,
          show (2 : Fin 3) + 2 = 1 by decide, dist_comm (K.points 1) (K.points 2),
          dist_eq_norm, dist_eq_norm]
      have h0 := (edgeLength2D_le_diam_closedInterior K 0).trans hreg
      have h2' := (edgeLength2D_le_diam_closedInterior K 2).trans hreg
      nlinarith [edgeLength2D_pos K 0, edgeLength2D_pos K 2]
    have hp_inv_nn : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
    have hp_inv_le1 : (p⁻¹).toReal ≤ 1 := by
      have hp_inv_le : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp_inv_le
    have hr_inv_nn : 0 ≤ (r⁻¹).toReal := ENNReal.toReal_nonneg
    have hdet_p : (2 * triArea2D K) ^ ((p⁻¹).toReal) ≤
        σ_reg ^ 2 * (inscribedDiam2D K) ^ (2 * (p⁻¹).toReal) := by
      have h1 : (2 * triArea2D K) ^ ((p⁻¹).toReal) ≤
          (σ_reg ^ 2 * (inscribedDiam2D K) ^ 2) ^ ((p⁻¹).toReal) :=
        Real.rpow_le_rpow h2area_pos.le (by simpa [mul_pow] using h2area_hi) hp_inv_nn
      rw [Real.mul_rpow (sq_nonneg σ_reg) (sq_nonneg (inscribedDiam2D K)),
        ← Real.rpow_natCast σ_reg 2, ← Real.rpow_natCast (inscribedDiam2D K) 2,
        ← Real.rpow_mul hσ.le, ← Real.rpow_mul hinsc_pos.le] at h1
      have hσ_rpow : σ_reg ^ ((2 : ℝ) * (p⁻¹).toReal) ≤ σ_reg ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hσ_ge1 (by linarith)
      rw [Real.rpow_two] at hσ_rpow
      have h1' : (2 * triArea2D K) ^ ((p⁻¹).toReal) ≤
          σ_reg ^ ((2 : ℝ) * (p⁻¹).toReal) * (inscribedDiam2D K) ^ ((2 : ℝ) * (p⁻¹).toReal) := by
        simpa [mul_comm (2 : ℝ) (p⁻¹).toReal] using h1
      exact h1'.trans (mul_le_mul_of_nonneg_right hσ_rpow (Real.rpow_nonneg hinsc_pos.le _))
    have hdet_r : ((2 * triArea2D K)⁻¹) ^ ((r⁻¹).toReal) ≤
        (inscribedDiam2D K) ^ (-2 * (r⁻¹).toReal) := by
      have hinv_le : (2 * triArea2D K)⁻¹ ≤ ((inscribedDiam2D K) ^ 2)⁻¹ := by
        rw [inv_le_inv₀ h2area_pos (by positivity)]
        linarith [sq_nonneg (inscribedDiam2D K)]
      have h1 := Real.rpow_le_rpow (by positivity) hinv_le hr_inv_nn
      rw [← Real.rpow_natCast (inscribedDiam2D K) 2, ← Real.rpow_neg hinsc_pos.le,
        ← Real.rpow_mul hinsc_pos.le] at h1
      simpa [mul_comm (2 : ℝ)] using h1
    have h_l_pow : ((inscribedDiam2D K)⁻¹) ^ l = (inscribedDiam2D K) ^ (-(l : ℝ)) := by
      rw [← Real.rpow_natCast (inscribedDiam2D K)⁻¹ l, ← Real.rpow_neg_one,
        ← Real.rpow_mul hinsc_pos.le, neg_one_mul]
    have h_m_pow : (inscribedDiam2D K) ^ m = (inscribedDiam2D K) ^ (m : ℝ) :=
      (Real.rpow_natCast _ _).symm
    have h_pull_combine : polySobolevSeminorm2D K l p q ≤
        (4 : ℝ) ^ l * ((2 / 3 * σ_reg) ^ l * (inscribedDiam2D K) ^ (-(l : ℝ))) *
          (σ_reg ^ 2 * (inscribedDiam2D K) ^ (2 * (p⁻¹).toReal)) *
          (C_ref * ((4 : ℝ) ^ m * (σ_reg ^ m * (inscribedDiam2D K) ^ (m : ℝ)) *
            (inscribedDiam2D K) ^ (-2 * (r⁻¹).toReal) * polySobolevSeminorm2D K m r q)) := by
      have hstep1 : polySobolevSeminorm2D K l p q ≤
          (4 : ℝ) ^ l * ((2 / 3 * σ_reg) * (inscribedDiam2D K)⁻¹) ^ l *
            (2 * triArea2D K) ^ ((p⁻¹).toReal) *
            (C_ref * polySobolevSeminorm2D FiniteElement.refTriangle2D m r qHat) :=
        hpull_K.trans (mul_le_mul_of_nonneg_left (hC_ref p r hp hr qHat hqHat) (by positivity))
      have hstep2 : (4 : ℝ) ^ l * ((2 / 3 * σ_reg) * (inscribedDiam2D K)⁻¹) ^ l *
            (2 * triArea2D K) ^ ((p⁻¹).toReal) *
            (C_ref * polySobolevSeminorm2D FiniteElement.refTriangle2D m r qHat) ≤
          (4 : ℝ) ^ l * ((2 / 3 * σ_reg) * (inscribedDiam2D K)⁻¹) ^ l *
            (2 * triArea2D K) ^ ((p⁻¹).toReal) *
            (C_ref * ((4 : ℝ) ^ m * (σ_reg * inscribedDiam2D K) ^ m *
              ((2 * triArea2D K)⁻¹) ^ ((r⁻¹).toReal) * polySobolevSeminorm2D K m r q)) := by
        gcongr
      have hstep3 : (4 : ℝ) ^ l * ((2 / 3 * σ_reg) * (inscribedDiam2D K)⁻¹) ^ l *
            (2 * triArea2D K) ^ ((p⁻¹).toReal) *
            (C_ref * ((4 : ℝ) ^ m * (σ_reg * inscribedDiam2D K) ^ m *
              ((2 * triArea2D K)⁻¹) ^ ((r⁻¹).toReal) * polySobolevSeminorm2D K m r q)) ≤
          (4 : ℝ) ^ l * ((2 / 3 * σ_reg) ^ l * (inscribedDiam2D K) ^ (-(l : ℝ))) *
            (σ_reg ^ 2 * (inscribedDiam2D K) ^ (2 * (p⁻¹).toReal)) *
            (C_ref * ((4 : ℝ) ^ m * (σ_reg ^ m * (inscribedDiam2D K) ^ (m : ℝ)) *
              (inscribedDiam2D K) ^ (-2 * (r⁻¹).toReal) * polySobolevSeminorm2D K m r q)) := by
        rw [mul_pow (2 / 3 * σ_reg), mul_pow σ_reg (inscribedDiam2D K), h_l_pow, h_m_pow]
        have hC_nn : 0 ≤ C_ref * ((4 : ℝ) ^ m * (σ_reg ^ m * (inscribedDiam2D K) ^ (m : ℝ)) *
            ((2 * triArea2D K)⁻¹) ^ ((r⁻¹).toReal) * polySobolevSeminorm2D K m r q) := by
          have := polySobolevSeminorm2D_nonneg K m r q
          positivity
        gcongr
        exact polySobolevSeminorm2D_nonneg K m r q
      exact (hstep1.trans hstep2).trans hstep3
    calc polySobolevSeminorm2D K l p q
        ≤ (4 : ℝ) ^ l * ((2 / 3 * σ_reg) ^ l * (inscribedDiam2D K) ^ (-(l : ℝ))) *
            (σ_reg ^ 2 * (inscribedDiam2D K) ^ (2 * (p⁻¹).toReal)) *
            (C_ref * ((4 : ℝ) ^ m * (σ_reg ^ m * (inscribedDiam2D K) ^ (m : ℝ)) *
              (inscribedDiam2D K) ^ (-2 * (r⁻¹).toReal) * polySobolevSeminorm2D K m r q)) :=
          h_pull_combine
      _ = C * ((inscribedDiam2D K) ^ (m : ℝ) * (inscribedDiam2D K) ^ (-(l : ℝ)) *
            (inscribedDiam2D K) ^ (2 * (p⁻¹).toReal) * (inscribedDiam2D K) ^ (-2 * (r⁻¹).toReal)) *
            polySobolevSeminorm2D K m r q := by
          dsimp only [C]; rw [pow_add (4 : ℝ) l m]; ring
      _ = C * (inscribedDiam2D K) ^ ((m : ℝ) - (l : ℝ) + 2 * ((p⁻¹).toReal - (r⁻¹).toReal)) *
            polySobolevSeminorm2D K m r q := by
          rw [← Real.rpow_add hinsc_pos, ← Real.rpow_add hinsc_pos, ← Real.rpow_add hinsc_pos]
          have hexp : (m : ℝ) + (-(l : ℝ)) + 2 * (p⁻¹).toReal + (-2 * (r⁻¹).toReal) =
              (m : ℝ) - (l : ℝ) + 2 * ((p⁻¹).toReal - (r⁻¹).toReal) := by ring
          rw [hexp]

/-- **Broken-polynomial Sobolev inverse inequality**: elementwise inverse estimate for all
`v : brokenPolySubmodule D mesh k` across every `K ∈ mesh` under `IsShapeRegularMesh2D mesh σ_reg`.
-/
theorem exists_brokenSobolevSeminorm2D_inverse_ineq (D : Set Vec2)
    (mesh : Finset (Affine.Triangle ℝ Vec2)) {σ_reg : ℝ} (hreg : IsShapeRegularMesh2D mesh σ_reg)
    (k : ℕ) {m l : ℕ} (hml : m ≤ l) :
    ∃ C > 0, ∀ (v : brokenPolySubmodule D mesh k), ∀ K ∈ mesh,
      ∀ (p r : ℝ≥0∞), 1 ≤ p → 1 ≤ r →
      brokenSobolevSeminorm2D D mesh k l p v K ≤
        C * (inscribedDiam2D K) ^ ((m : ℝ) - (l : ℝ) + 2 * ((p⁻¹).toReal - (r⁻¹).toReal)) *
          brokenSobolevSeminorm2D D mesh k m r v K := by
  obtain ⟨hσ_pos, hreg_diam⟩ := (isShapeRegularMesh2D_iff mesh σ_reg).mp hreg
  obtain ⟨C, hC_pos, hC⟩ := exists_polySobolevSeminorm2D_inverse_ineq hσ_pos k hml
  exact ⟨C, hC_pos, fun v K hK p r hp hr ↦ hC K (hreg_diam K hK) p r hp hr
    (cellPoly D mesh k v K) (cellPoly_mem_polyFunSubmodule D mesh k v K)⟩

/-- **Quadratic $H^2 \to H^1$ polynomial inverse inequality**: for every `σ_reg`-shape-regular
triangle `K` and `q ∈ Module.polyFunSubmodule Vec2 k`, the sum of squared $L^2(K)$ norms of all
second partials is bounded by `C * (inscribedDiam2D K ^ 2)⁻¹ * ∫_K ‖grad2D q‖²`. -/
theorem exists_sum_secondPartials_sq_le_grad_sq {σ_reg : ℝ} (hσ : 0 < σ_reg) (k : ℕ) :
    ∃ C > 0, ∀ K : Affine.Triangle ℝ Vec2,
      Metric.diam K.closedInterior ≤ σ_reg * inscribedDiam2D K →
      ∀ q ∈ Module.polyFunSubmodule Vec2 k,
        (∑ α : Fin 2 → Fin 2, ∫ x in K.closedInterior, (iteratedPartial2D α q x) ^ 2) ≤
          C * ((inscribedDiam2D K) ^ 2)⁻¹ * ∫ x in K.closedInterior, ‖grad2D q x‖ ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_polySobolevSeminorm2D_inverse_ineq hσ k (m := 1) (l := 2) (by decide)
  refine ⟨C₁ ^ 2, sq_pos_of_pos hC₁_pos, fun K hreg q hq ↦ ?_⟩
  have hinv := hC₁ K hreg 2 2 (by norm_num) (by norm_num) q hq
  rw [sub_self, mul_zero, add_zero, show ((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) = -1 by norm_num] at hinv
  have hinsc_pos : 0 < inscribedDiam2D K := inscribedDiam2D_pos K
  rw [Real.rpow_neg_one] at hinv
  have hsq := sq_le_sq' (by
    have := polySobolevSeminorm2D_nonneg K 2 2 q
    have := polySobolevSeminorm2D_nonneg K 1 2 q
    nlinarith [inv_pos.mpr hinsc_pos]) hinv
  rw [polySobolevSeminorm2D_sq_two, mul_pow, mul_pow, inv_pow,
    polySobolevSeminorm2D_one_two_sq K hq] at hsq
  exact hsq

end AffineInverse

end NumericalAnalysis.DiscontinuousGalerkin
