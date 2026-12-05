module

public import PaperLib.Analysis.Interpolation.Holmstedt
public import PaperLib.Analysis.Interpolation.StripPoisson

import PaperLib.Analysis.Interpolation.Reiteration
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Complex-to-Real Comparison Embeddings, Complex Reiteration, and Weighted-Sequence Strictness

Combining `StripPoisson`, `Holmstedt`, and `Reiteration`, this module completes the comparison
theory between Calderón's complex interpolation space `[X₀, X₁]_θ` and Peetre's real interpolation
scale `(X₀, X₁)_{θ, q}`: class `𝒞(θ)` membership of `[X₀, X₁]_θ` and the continuous injective
embedding `(X₀, X₁)_{θ, 1} →L[ℂ] [X₀, X₁]_θ`, reiteration of complex interpolation spaces by the
real method `([X₀, X₁]_{θ₀}, [X₀, X₁]_{θ₁})_{η, q} ≃L[ℂ] (X₀, X₁)_{(1 - η)θ₀ + ηθ₁, q}`, and
isometric identification `[ℓ²_0(ℕ), ℓ²_1(ℕ)]_{1/2} ≃ₗᵢ[ℂ] ℓ²(ℕ)` proving strictness of both
inclusions `(W)_{1/2, 1} ⊂ [W]_{1/2} ⊂ (W)_{1/2, ∞}`.

## Main declarations

- `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_ofInter_le_jFunctional`,
  `TauCeti.CompatibleCouple.ComplexMethodSpace.isClassCJ`,
  `TauCeti.CompatibleCouple.ComplexMethodSpace.ofKMethodSpaceOne`,
  `TauCeti.CompatibleCouple.ComplexMethodSpace.isClassCK`,
  `TauCeti.CompatibleCouple.ComplexMethodSpace.isClassC`
- `TauCeti.CompatibleCouple.complexMethodCouple`,
  `TauCeti.CompatibleCouple.complexMethodReiterateEquiv`
- `TauCeti.CompatibleCouple.weightedLpComplexMethodEquiv`,
  `TauCeti.CompatibleCouple.exists_strict_mem_complexMethod_notMem_kMethod_one`,
  `TauCeti.CompatibleCouple.exists_strict_mem_kMethod_top_notMem_complexMethod`
-/

public noncomputable section

open Complex.HadamardThreeLines Filter MeasureTheory Set Topology
open scoped ENNReal ZeroAtInfty

namespace TauCeti.CompatibleCouple

/-! ### 1. Complex-to-Real Class Memberships and `(X₀, X₁)_{θ, 1} →L[ℂ] [X₀, X₁]_θ` -/

section ComplexRealClasses
variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] {C : CompatibleCouple ℂ X₀ X₁ V}
namespace ComplexMethodSpace
/-- **Scaled `J`-functional intersection bound for `[X₀, X₁]_θ`.** -/
theorem norm_ofInter_le_jFunctional {θ : ℝ} (hθ : θ ∈ Icc 0 1) {t : ℝ} (ht : 0 < t)
    (x : C.inter) : ‖ofInter θ x‖ ≤ t ^ (-θ) * C.jFunctional t x := by
  rw [jFunctional_def]; exact norm_ofInter_le_rpow_neg_mul_max hθ ht x

/-- For `θ ∈ [0, 1]`, Calderón's complex interpolation space `[X₀, X₁]_θ` belongs to `𝒞_J(θ)`. -/
theorem isClassCJ {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    C.IsClassCJ θ (toSum : C.ComplexMethodSpace θ →L[ℂ] C.SumSpace) :=
  C.isClassCJ_iff.2 ⟨toSum_injective, (ofInter θ).toLinearMap, 1,
    fun u ↦ toSum_ofInter hθ u, zero_le_one,
    fun _ ht u ↦ (norm_ofInter_le_jFunctional hθ ht u).trans_eq (one_mul _).symm⟩
section Complete
variable [CompleteSpace X₀] [CompleteSpace X₁]
/-- **Continuous embedding `(X₀, X₁)_{θ, 1} →L[ℂ] [X₀, X₁]_θ`** commuting with `toSum`. -/
def ofKMethodSpaceOne {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    C.KMethodSpace θ 1 →L[ℂ] C.ComplexMethodSpace θ :=
  ((isClassCJ_iff_exists_ofKMethodSpaceOne hθ).1 (isClassCJ (Ioo_subset_Icc_self hθ))).2.choose

@[simp, grind =] theorem toSum_ofKMethodSpaceOne {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (u : C.KMethodSpace θ 1) : toSum (ofKMethodSpaceOne hθ u) = KMethodSpace.toSum u :=
  ((isClassCJ_iff_exists_ofKMethodSpaceOne hθ).1
    (isClassCJ (Ioo_subset_Icc_self hθ))).2.choose_spec u

/-- Injectivity of `(X₀, X₁)_{θ, 1} →L[ℂ] [X₀, X₁]_θ`. -/
theorem ofKMethodSpaceOne_injective {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Function.Injective (ofKMethodSpaceOne (C := C) hθ) := fun _ _ h ↦
  KMethodSpace.toSumₗ_injective (by simpa using congrArg toSum h)

@[simp, grind =] theorem ofKMethodSpaceOne_ofInter {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (x : C.inter) :
    ofKMethodSpaceOne hθ (KMethodSpace.ofInter θ 1 hθ x) = ofInter θ x :=
  ext (by simp [toSum_ofInter (Ioo_subset_Icc_self hθ)])

/-- For Banach spaces `X₀, X₁` and `θ ∈ (0, 1)`, `[X₀, X₁]_θ` belongs to `𝒞_K(θ)`. -/
theorem isClassCK {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    C.IsClassCK θ (toSum : C.ComplexMethodSpace θ →L[ℂ] C.SumSpace) :=
  isClassCK_iff_exists_toKMethodSpaceTop.2
    ⟨toSum_injective, toKMethodSpaceTop hθ, fun u ↦ by simp⟩

/-- For Banach spaces `X₀, X₁` and `θ ∈ (0, 1)`, `[X₀, X₁]_θ` belongs to `𝒞(θ)`. -/
theorem isClassC {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    C.IsClassC θ (toSum : C.ComplexMethodSpace θ →L[ℂ] C.SumSpace) :=
  C.isClassC_iff.2 ⟨isClassCK hθ, isClassCJ (Ioo_subset_Icc_self hθ)⟩
end Complete
end ComplexMethodSpace
end ComplexRealClasses

/-! ### 2. Reiteration of Complex Interpolation Spaces by the Real Method -/

section ComplexScale
variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V)
/-- Compatible couple `([X₀, X₁]_{θ₀}, [X₀, X₁]_{θ₁})` inside `X₀ + X₁`. -/
def complexMethodCouple (θ₀ θ₁ : ℝ) :
    CompatibleCouple ℂ (C.ComplexMethodSpace θ₀) (C.ComplexMethodSpace θ₁) C.SumSpace :=
  ⟨ComplexMethodSpace.toSum, ComplexMethodSpace.toSum, ComplexMethodSpace.toSum_injective,
    ComplexMethodSpace.toSum_injective⟩

/-- Definitional unfolding of `complexMethodCouple`. -/
theorem complexMethodCouple_def (θ₀ θ₁ : ℝ) :
    C.complexMethodCouple θ₀ θ₁ = ⟨ComplexMethodSpace.toSum, ComplexMethodSpace.toSum,
      ComplexMethodSpace.toSum_injective, ComplexMethodSpace.toSum_injective⟩ := (rfl)

@[simp, grind =] theorem complexMethodCouple_embed₀ (θ₀ θ₁ : ℝ) :
    (C.complexMethodCouple θ₀ θ₁).embed₀ = ComplexMethodSpace.toSum := (rfl)

@[simp, grind =] theorem complexMethodCouple_embed₁ (θ₀ θ₁ : ℝ) :
    (C.complexMethodCouple θ₀ θ₁).embed₁ = ComplexMethodSpace.toSum := (rfl)

section ComplexScaleEquiv
variable [CompleteSpace X₀] [CompleteSpace X₁] {θ₀ θ₁ η : ℝ}
/-- **Reiteration of Calderón's complex interpolation spaces by the real method**
`([X₀, X₁]_{θ₀}, [X₀, X₁]_{θ₁})_{η, q} ≃L[ℂ] (X₀, X₁)_{(1 - η)θ₀ + ηθ₁, q}`. -/
def complexMethodReiterateEquiv (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁)
    (hη : η ∈ Ioo 0 1) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    (C.complexMethodCouple θ₀ θ₁).KMethodSpace η q ≃L[ℂ]
      C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q :=
  reiterateEquivOfClassC C (C.complexMethodCouple θ₀ θ₁)
    (Ioo_subset_Icc_self hθ₀) (Ioo_subset_Icc_self hθ₁) hθne hη
    ((C.complexMethodCouple_embed₀ θ₀ θ₁).symm ▸ ComplexMethodSpace.isClassC hθ₀)
    ((C.complexMethodCouple_embed₁ θ₀ θ₁).symm ▸ ComplexMethodSpace.isClassC hθ₁)

@[simp, grind =] theorem toSumₗ_complexMethodReiterateEquiv (hθ₀ : θ₀ ∈ Ioo 0 1)
    (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁) (hη : η ∈ Ioo 0 1) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (w : (C.complexMethodCouple θ₀ θ₁).KMethodSpace η q) :
    KMethodSpace.toSumₗ (C.complexMethodReiterateEquiv hθ₀ hθ₁ hθne hη q w) =
      (C.complexMethodCouple θ₀ θ₁).sumSpaceEmbed (KMethodSpace.toSumₗ w) :=
  toSumₗ_reiterateEquivOfClassC C (C.complexMethodCouple θ₀ θ₁)
    (Ioo_subset_Icc_self hθ₀) (Ioo_subset_Icc_self hθ₁) hθne hη _ _ w

@[simp, grind =] theorem sumSpaceEmbed_toSumₗ_complexMethodReiterateEquiv_symm (hθ₀ : θ₀ ∈ Ioo 0 1)
    (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁) (hη : η ∈ Ioo 0 1) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q) : (C.complexMethodCouple θ₀ θ₁).sumSpaceEmbed
      (KMethodSpace.toSumₗ ((C.complexMethodReiterateEquiv hθ₀ hθ₁ hθne hη q).symm u)) =
      KMethodSpace.toSumₗ u :=
  sumSpaceEmbed_toSumₗ_reiterateEquivOfClassC_symm C (C.complexMethodCouple θ₀ θ₁)
    (Ioo_subset_Icc_self hθ₀) (Ioo_subset_Icc_self hθ₁) hθne hη _ _ u
end ComplexScaleEquiv
end ComplexScale

/-! ### 3. Weighted Sequence Complex Interpolation Isometry and Strictness of the Sandwich -/

section WeightedStrictness
private abbrev WCouple := weightedLp ℂ ℂ 2 2 0 1

private theorem weightedLp_embed₁_norm_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    ‖WCouple.embed₁ x j‖ = ((2 : ℝ) ^ ((1 : ℝ) * j))⁻¹ * ‖x j‖ := by
  have heq : WCouple.embed₁ x j = (((2 : ℝ) ^ ((1 : ℝ) * j) : ℝ) : ℂ)⁻¹ • x j :=
    weightedLp_embed₁_apply x j
  rw [heq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem diffContOnCl_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set ℂ} (I : Finset ℕ) {f : ℕ → ℂ → E} (hf : ∀ j ∈ I, DiffContOnCl ℂ (f j) s) :
    DiffContOnCl ℂ (fun z ↦ ∑ j ∈ I, f j z) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using diffContOnCl_const (c := (0 : E))
  | insert a I ha ih => simpa only [Pi.add_def, Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a I)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem norm_sumSpaceEmbed_weightedLp_apply_le (u : WCouple.SumSpace) (j : ℕ) :
    ‖WCouple.sumSpaceEmbed u j‖ ≤ ‖u‖ := by
  refine WCouple.le_norm_sumSpace_iff.2 fun x₀ x₁ hx ↦ ?_
  have ha : WCouple.sumSpaceEmbed u j = WCouple.embed₀ x₀ j + WCouple.embed₁ x₁ j := by
    rw [← hx, map_add, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, Pi.add_apply]
  have h0 : WCouple.embed₀ x₀ j = x₀ j := by simp
  rw [ha, h0]; refine (norm_add_le _ _).trans
    (add_le_add (lp.norm_apply_le_norm (by norm_num) x₀ j) ?_)
  rw [weightedLp_embed₁_norm_apply]; exact (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (Real.one_le_rpow one_le_two (by positivity)))).trans
    (lp.norm_apply_le_norm (by norm_num) x₁ j)

private theorem sum_range_weighted_norm_sq_le_trace_norm (N : ℕ) (g : WCouple.stripTraces) :
    ∑ j ∈ Finset.range N, ‖(((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) •
      WCouple.sumSpaceEmbed (WCouple.stripFunction g ((1 / 2 : ℝ) : ℂ)) j‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  set w : ℕ → ℂ := fun j ↦ (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) •
    WCouple.sumSpaceEmbed (WCouple.stripFunction g ((1 / 2 : ℝ) : ℂ)) j
  by_cases hsum0 : ∑ j ∈ Finset.range N, ‖w j‖ ^ 2 = 0
  · rw [hsum0]; positivity
  have hsum_pos : 0 < ∑ j ∈ Finset.range N, ‖w j‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hsum0)
  set S := Real.sqrt (∑ j ∈ Finset.range N, ‖w j‖ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.2 hsum_pos
  have hF := WCouple.isStripFunction_stripFunction g
  set c : ℕ → ℂ := fun j ↦ (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) * star (w j) / (S : ℂ)
  have hc0_sq : ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-(1 / 2 : ℝ) * j) * ‖c j‖) ^ 2 = 1 := by
    rw [show ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-(1 / 2 : ℝ) * j) * ‖c j‖) ^ 2 =
      (∑ j ∈ Finset.range N, ‖w j‖ ^ 2) / S ^ 2 by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [c, norm_div, norm_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * j)),
          Real.norm_of_nonneg hS_pos.le, ← mul_div_assoc, ← mul_assoc, ← Real.rpow_add two_pos,
          show -(1 / 2 : ℝ) * j + (1 / 2 : ℝ) * j = 0 by ring, Real.rpow_zero, one_mul, div_pow],
      Real.sq_sqrt hsum_pos.le, div_self hsum_pos.ne']
  let eval_j (j : ℕ) : WCouple.SumSpace →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ℕ ↦ ℂ) j).comp WCouple.sumSpaceEmbed
  have heval_j (j : ℕ) (v : WCouple.SumSpace) : eval_j j v = WCouple.sumSpaceEmbed v j := rfl
  set Φ : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.range N,
    Complex.exp ((z - ((1 / 2 : ℝ) : ℂ)) * ((j : ℝ) * Real.log 2 : ℝ)) * c j *
      eval_j j (WCouple.stripFunction g z)
  have hΦ_diff : DiffContOnCl ℂ Φ (verticalStrip 0 1) :=
    diffContOnCl_finset_sum (Finset.range N) fun j _ ↦ by
      have he : Differentiable ℂ (fun z : ℂ ↦
        Complex.exp ((z - ((1 / 2 : ℝ) : ℂ)) * ((j : ℝ) * Real.log 2 : ℝ)) * c j) := by fun_prop
      exact he.diffContOnCl.smul ((eval_j j).differentiable.comp_diffContOnCl hF.diffContOnCl)
  have hexp_norm (z : ℂ) (j : ℕ) :
      ‖Complex.exp ((z - ((1 / 2 : ℝ) : ℂ)) * ((j : ℝ) * Real.log 2 : ℝ))‖ =
        (2 : ℝ) ^ ((z.re - 1 / 2) * j) := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos two_pos]; congr 1
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      mul_zero, sub_zero]; ring
  obtain ⟨M, hM⟩ := hF.exists_norm_le
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' verticalClosedStrip 0 1) :=
    ⟨∑ j ∈ Finset.range N, (2 : ℝ) ^ ((1 / 2 : ℝ) * j) * ‖c j‖ * max M 0, by
      rintro _ ⟨z, hz, rfl⟩; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, norm_mul, hexp_norm, heval_j]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_right (by linarith [hz.2]) (Nat.cast_nonneg j))) (norm_nonneg _))
        ((norm_sumSpaceEmbed_weightedLp_apply_le _ j).trans ((hM z hz).trans (le_max_left M 0)))
        (norm_nonneg _) (by positivity)⟩
  have hcs (x : lp (fun _ : ℕ ↦ ℂ) 2) :
      ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-(1 / 2 : ℝ) * j) * ‖c j‖) * ‖x j‖ ≤ ‖x‖ := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N)
      (fun j ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) * ‖c j‖) (fun j ↦ ‖x j‖)
    rw [hc0_sq, Real.sqrt_one, one_mul] at h1
    exact h1.trans (Real.sqrt_le_iff.2 ⟨norm_nonneg x, by
      simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x
        (Finset.range N)⟩)
  set gp : C₀(ℝ, lp (fun _ : ℕ ↦ ℂ) 2) × C₀(ℝ, lp (fun _ : ℕ ↦ ℂ) 2) := g.1
  have hΦ_bdy0 (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {0}) : ‖Φ z‖ ≤ ‖gp.1‖ := by
    have hz_re : z.re = 0 := hz
    have hz0 : z = (z.im : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im z, hz_re, Complex.ofReal_zero, zero_add]
    have h0 (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) : WCouple.embed₀ x j = x j := by simp
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul, norm_mul, hexp_norm, hz_re, zero_sub, heval_j, hz0, WCouple.stripFunction_mul_I,
        sumSpaceEmbed_fstToSum]
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero] using (congrArg
          (fun v ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) * ‖c j‖ * ‖v‖) (h0 (gp.1 z.im) j)).le)).trans
      ((hcs (gp.1 z.im)).trans (ZeroAtInftyContinuousMap.norm_coe_le_norm gp.1 z.im))
  have hΦ_bdy1 (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {1}) : ‖Φ z‖ ≤ ‖gp.2‖ := by
    have hz_re : z.re = 1 := hz
    have hz1 : z = 1 + (z.im : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im z, hz_re, Complex.ofReal_one]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)).trans
      ((hcs (gp.2 z.im)).trans (ZeroAtInftyContinuousMap.norm_coe_le_norm gp.2 z.im))
    have hv : ‖eval_j j (WCouple.stripFunction g z)‖ =
        ((2 : ℝ) ^ ((1 : ℝ) * j))⁻¹ * ‖gp.2 z.im j‖ := by
      rw [heval_j, hz1, WCouple.stripFunction_one_add_mul_I, sumSpaceEmbed_sndToSum]
      simpa only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] using
        weightedLp_embed₁_norm_apply (gp.2 z.im) j
    rw [norm_mul, norm_mul, hexp_norm, hz_re, hv, ← mul_assoc,
      mul_right_comm ((2 : ℝ) ^ ((1 - 1 / 2 : ℝ) * j)), ← Real.rpow_neg two_pos.le,
      ← Real.rpow_add two_pos]
    exact (congrArg (· * ‖c j‖ * ‖gp.2 z.im j‖) (congrArg ((2 : ℝ) ^ ·) (by ring))).le
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    Φ (z := ((1 / 2 : ℝ) : ℂ))
    (by simp [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]; norm_num)
    hΦ_diff hΦ_bdd hΦ_bdy0 hΦ_bdy1
  have hΦ_half : Φ ((1 / 2 : ℝ) : ℂ) = (S : ℂ) := by
    rw [show Φ ((1 / 2 : ℝ) : ℂ) = ∑ j ∈ Finset.range N, ((‖w j‖ ^ 2 / S : ℝ) : ℂ) from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [sub_self, zero_mul, Complex.exp_zero, one_mul, heval_j,
          show c j * WCouple.sumSpaceEmbed (WCouple.stripFunction g ((1 / 2 : ℝ) : ℂ)) j =
            (star (w j) * w j) / (S : ℂ) by simp only [c, w, smul_eq_mul]; ring,
          Complex.star_def, Complex.conj_mul', Complex.ofReal_div, Complex.ofReal_pow],
      ← Complex.ofReal_sum, ← Finset.sum_div, ← Real.sq_sqrt hsum_pos.le, sq,
      mul_div_cancel_right₀ S hS_pos.ne']
  have hS_le_g : S ≤ ‖g‖ := by
    rw [Complex.ofReal_re] at hhad
    exact (by rw [hΦ_half, Complex.norm_real, Real.norm_of_nonneg hS_pos.le] :
      S = ‖Φ ((1 / 2 : ℝ) : ℂ)‖).le.trans (hhad.trans ((mul_le_mul
        (Real.rpow_le_rpow (norm_nonneg _) (norm_fst_le gp) (by norm_num))
        (Real.rpow_le_rpow (norm_nonneg _) (norm_snd_le gp) (by norm_num)) (by positivity)
        (by positivity)).trans_eq
        (by rw [← Real.rpow_add' (norm_nonneg gp) (by norm_num), sub_add_cancel, Real.rpow_one]
            rfl)))
  nlinarith [Real.sq_sqrt hsum_pos.le, norm_nonneg g]

private theorem weightedLp_complexMethod_norm_ge (u : WCouple.ComplexMethodSpace (1 / 2)) :
    Memℓp (fun j : ℕ ↦ (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) •
      WCouple.sumSpaceEmbed (ComplexMethodSpace.toSum u) j) 2 ∧
    eLpNorm (fun j : ℕ ↦ (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) •
      WCouple.sumSpaceEmbed (ComplexMethodSpace.toSum u) j) 2 Measure.count ≤
      ENNReal.ofReal ‖u‖ := by
  set w : ℕ → ℂ := fun j ↦ (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) •
    WCouple.sumSpaceEmbed (ComplexMethodSpace.toSum u) j
  have hfin_sum (N : ℕ) : ∑ j ∈ Finset.range N, ‖w j‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hle_r (r : ℝ) (hr : ‖u‖ < r) : ∑ j ∈ Finset.range N, ‖w j‖ ^ 2 ≤ r ^ 2 := by
      obtain ⟨g, rfl, hg⟩ := ComplexMethodSpace.norm_lt_iff.1 hr
      have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      exact ((Finset.sum_congr rfl fun j _ ↦ by
        simp only [w, ComplexMethodSpace.toSum_mk, stripEval_apply, h12]).le.trans
        (sum_range_weighted_norm_sq_le_trace_norm N g)).trans
        (pow_le_pow_left₀ (norm_nonneg g) hg.le 2)
    have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact ge_of_tendsto (by simpa only [add_zero] using
      ((tendsto_const_nhds (x := ‖u‖)).add hinv0).pow 2)
      (Eventually.of_forall fun n ↦ hle_r _ (lt_add_of_pos_right ‖u‖ (by positivity)))
  have hs := summable_of_sum_range_le (fun j ↦ sq_nonneg ‖w j‖) hfin_sum
  refine ⟨memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs), ?_⟩
  rw [eLpNorm_count_eq_tsum (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
    show (∑' j : ℕ, ‖w j‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal (∑' j : ℕ, ‖w j‖ ^ 2) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs]
      exact tsum_congr fun j ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          Real.rpow_two],
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    ((Real.rpow_le_rpow (tsum_nonneg fun _ ↦ sq_nonneg _) (hs.tsum_le_of_sum_range_le hfin_sum)
      (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg u)]; norm_num))

private def gaussianFactor (δ : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((δ : ℂ) * (z - ((1 / 2 : ℝ) : ℂ)) ^ 2 +
    (((1 / 2 : ℝ) : ℂ) - z) * ((j : ℝ) * Real.log 2 : ℝ))

private theorem norm_gaussianFactor (δ : ℝ) (j : ℕ) (z : ℂ) : ‖gaussianFactor δ j z‖ =
    Real.exp (δ * ((z.re - 1 / 2) ^ 2 - z.im ^ 2)) * (2 : ℝ) ^ ((1 / 2 - z.re) * j) := by
  rw [gaussianFactor, Complex.norm_exp, Real.rpow_def_of_pos two_pos, ← Real.exp_add]; congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, sq, mul_zero, sub_zero, zero_sub]; ring

private def gaussianLineTrace {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (j : ℕ) (c : ℂ) :
    C₀(ℝ, lp (fun _ : ℕ ↦ ℂ) 2) where
  toFun y := gaussianFactor δ j ((a : ℂ) + (y : ℂ) * Complex.I) •
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 j ((((2 : ℝ) ^ ((a - 1 / 2) * j) : ℝ) : ℂ) * c)
  continuous_toFun := by
    have hf : Continuous (gaussianFactor δ j) := by
      change Continuous fun z ↦ Complex.exp ((δ : ℂ) * (z - ((1 / 2 : ℝ) : ℂ)) ^ 2 +
        (((1 / 2 : ℝ) : ℂ) - z) * ((j : ℝ) * Real.log 2 : ℝ))
      fun_prop
    exact (hf.comp (by fun_prop)).smul continuous_const
  zero_at_infty' := by
    set v := lp.single (E := fun _ : ℕ ↦ ℂ) 2 j ((((2 : ℝ) ^ ((a - 1 / 2) * j) : ℝ) : ℂ) * c)
    have hsq : Tendsto (fun y : ℝ ↦ y ^ 2) (cocompact ℝ) atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr
        fun y ↦ by simp
    have hbot : Tendsto (fun y : ℝ ↦ δ * ((a - 1 / 2) ^ 2 - y ^ 2)) (cocompact ℝ) atBot :=
      ((tendsto_atBot_add_const_left _ ((a - 1 / 2) ^ 2)
        (tendsto_neg_atTop_atBot.comp hsq)).const_mul_atBot hδ).congr
        fun y ↦ by simp [sub_eq_add_neg]
    have h0 := ((Real.tendsto_exp_atBot.comp hbot).mul_const
      ((2 : ℝ) ^ ((1 / 2 - a) * j))).mul_const ‖v‖
    rw [zero_mul, zero_mul] at h0; exact squeeze_zero_norm (fun _ ↦ (norm_smul _ _).le)
      (h0.congr fun y ↦ by rw [norm_gaussianFactor]; simp)

private theorem norm_sum_gaussianLineTrace_le {δ : ℝ} (hδ : 0 < δ) {a : ℝ}
    (ha : (a - 1 / 2) ^ 2 ≤ 1 / 4) (d : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ j ∈ s, gaussianLineTrace hδ a j (d j)‖ ≤
      Real.exp (δ / 4) * Real.sqrt (∑ j ∈ s, ‖d j‖ ^ 2) := by
  classical
  refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun y ↦ ?_
  have heq : (∑ j ∈ s, gaussianLineTrace hδ a j (d j)) y = ∑ j ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ)
      2 j (gaussianFactor δ j ((a : ℂ) + (y : ℂ) * Complex.I) *
        ((((2 : ℝ) ^ ((a - 1 / 2) * j) : ℝ) : ℂ) * d j)) := by
    rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change gaussianFactor δ j ((a : ℂ) + (y : ℂ) * Complex.I) •
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 j ((((2 : ℝ) ^ ((a - 1 / 2) * j) : ℝ) : ℂ) * d j) = _
    simp only [← smul_eq_mul, lp.single_smul]
  rw [heq]; refine (Real.le_sqrt_of_sq_le (lp.norm_sum_single_sq (E := fun _ : ℕ ↦ ℂ) _ s).le).trans
    (by rw [← Real.sqrt_sq (Real.exp_pos (δ / 4)).le, ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_mul, norm_gaussianFactor, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), show ((a : ℂ) + (y : ℂ) * Complex.I).re = a by simp,
          show ((a : ℂ) + (y : ℂ) * Complex.I).im = y by simp]
        have hp : (2 : ℝ) ^ ((1 / 2 - a) * j) * (2 : ℝ) ^ ((a - 1 / 2) * j) = 1 := by
          rw [← Real.rpow_add two_pos, show (1 / 2 - a) * j + (a - 1 / 2) * j = 0 by ring,
            Real.rpow_zero]
        rw [show Real.exp (δ * ((a - 1 / 2) ^ 2 - y ^ 2)) * (2 : ℝ) ^ ((1 / 2 - a) * j) *
            ((2 : ℝ) ^ ((a - 1 / 2) * j) * ‖d j‖) =
          Real.exp (δ * ((a - 1 / 2) ^ 2 - y ^ 2)) * ‖d j‖ by
            linear_combination Real.exp (δ * ((a - 1 / 2) ^ 2 - y ^ 2)) * ‖d j‖ * hp, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (Real.exp_le_exp.2 (by nlinarith [sq_nonneg y])) 2) (sq_nonneg _))

private theorem exists_gaussian_stripTrace {δ : ℝ} (hδ : 0 < δ) (d : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∃ g : WCouple.stripTraces, (∀ j : ℕ, (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) •
        WCouple.sumSpaceEmbed (WCouple.stripEval (1 / 2 : ℂ) g) j = d j) ∧
      ‖g‖ ≤ Real.exp (δ / 4) * ‖d‖ := by
  let s₀ (j : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 j ((((2 : ℝ) ^ ((0 - 1 / 2 : ℝ) * j) : ℝ) : ℂ) * d j)
  let s₁ (j : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 j ((((2 : ℝ) ^ ((1 - 1 / 2 : ℝ) * j) : ℝ) : ℂ) * d j)
  have hmem_inter (j : ℕ) : (s₀ j, s₁ j) ∈ WCouple.inter := by
    rw [WCouple.mem_inter_iff]; ext k; simp only [weightedLp_embed₀_apply, weightedLp_embed₁_apply]
    by_cases hkj : k = j
    · subst hkj; simp only [s₀, s₁, lp.single_apply_self, zero_mul, Real.rpow_zero, smul_eq_mul,
        ← mul_assoc]; congr 1
      have h1 : (((1 : ℝ) : ℂ))⁻¹ * (((2 : ℝ) ^ ((0 - 1 / 2 : ℝ) * k) : ℝ) : ℂ) =
          (((2 : ℝ) ^ ((0 - 1 / 2 : ℝ) * k) : ℝ) : ℂ) := by simp
      have h2 : (((2 : ℝ) ^ ((1 : ℝ) * k) : ℝ) : ℂ)⁻¹ *
          (((2 : ℝ) ^ ((1 - 1 / 2 : ℝ) * k) : ℝ) : ℂ) =
          (((2 : ℝ) ^ ((0 - 1 / 2 : ℝ) * k) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Real.rpow_neg two_pos.le,
          ← Real.rpow_add two_pos]
        congr 2; ring
      exact h1.trans h2.symm
    · simp only [s₀, s₁, lp.single_apply_ne _ j _ hkj, smul_zero]
  let x_inter (j : ℕ) : WCouple.inter := ⟨(s₀ j, s₁ j), hmem_inter j⟩
  have hF_j (j : ℕ) : WCouple.IsStripFunction
      (fun z ↦ gaussianFactor δ j z • WCouple.fstToSum (s₀ j))
      (gaussianLineTrace hδ 0 j (d j), gaussianLineTrace hδ 1 j (d j)) := by
    have hdiff : Differentiable ℂ (gaussianFactor δ j) := by
      change Differentiable ℂ fun z ↦ Complex.exp ((δ : ℂ) * (z - ((1 / 2 : ℝ) : ℂ)) ^ 2 +
        (((1 / 2 : ℝ) : ℂ) - z) * ((j : ℝ) * Real.log 2 : ℝ))
      fun_prop
    refine ⟨(hdiff.smul_const _).diffContOnCl, isBounded_iff_forall_norm_le.2
      ⟨Real.exp (δ / 4) * (2 : ℝ) ^ ((1 / 2 : ℝ) * j) * ‖WCouple.fstToSum (s₀ j)‖, ?_⟩,
      fun y ↦ by simp [gaussianLineTrace, s₀, zero_add], fun y ↦ by
        have h := congrArg (fun v ↦ gaussianFactor δ j (1 + (y : ℂ) * Complex.I) • v)
          (WCouple.fstToSum_interFst (x_inter j))
        simpa [gaussianLineTrace, s₁, x_inter] using h⟩
    rintro _ ⟨z, hz, rfl⟩; rw [norm_smul, norm_gaussianFactor]
    have hre_sq : (z.re - 1 / 2) ^ 2 - z.im ^ 2 ≤ 1 / 4 := by nlinarith [hz.1, hz.2, sq_nonneg z.im]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left hre_sq hδ.le).trans_eq (by ring)))
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_right (by linarith [hz.1]) (Nat.cast_nonneg j)))
      (by positivity) (by positivity)) (norm_nonneg _)
  let trace_j (j : ℕ) : WCouple.stripTraces :=
    ⟨(gaussianLineTrace hδ 0 j (d j), gaussianLineTrace hδ 1 j (d j)),
      mem_stripTraces_iff.2 ⟨_, hF_j j⟩⟩
  have hsum_norm_sq (s : Finset ℕ) :
      ‖∑ j ∈ s, trace_j j‖ ≤ Real.exp (δ / 4) * Real.sqrt (∑ j ∈ s, ‖d j‖ ^ 2) := by
    classical
    rw [← WCouple.stripTraces.norm_coe, Submodule.coe_sum]; refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · rw [Prod.fst_sum]; exact norm_sum_gaussianLineTrace_le hδ (by norm_num) (⇑d) s
    · rw [Prod.snd_sum]; exact norm_sum_gaussianLineTrace_le hδ (by norm_num) (⇑d) s
  have hd_sum : Summable fun j : ℕ ↦ ‖d j‖ ^ 2 := by
    simpa [Real.rpow_two] using (memℓp_gen_iff (by norm_num)).1 (lp.memℓp d)
  have hsummable_trace : Summable trace_j := by
    refine (cauchySeq_tendsto_of_complete ?_).elim fun g hg ↦ ⟨g, hg⟩
    rw [cauchySeq_finset_iff_vanishing_norm]; intro ε hε
    obtain ⟨s₀', hs₀'⟩ := summable_iff_vanishing_norm.1 hd_sum
      ((ε / Real.exp (δ / 4)) ^ 2) (by positivity)
    refine ⟨s₀', fun s hs ↦ (hsum_norm_sq s).trans_lt ?_⟩; have hlt := hs₀' s hs
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hlt
    exact (mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hlt) (Real.exp_pos _)).trans_eq
      (by rw [Real.sqrt_sq (by positivity), mul_div_cancel₀ _ (Real.exp_pos _).ne'])
  refine ⟨∑' j : ℕ, trace_j j, fun k ↦ ?_,
    le_of_tendsto hsummable_trace.hasSum.norm (Eventually.of_forall fun s ↦
      (hsum_norm_sq s).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_iff.2 ⟨norm_nonneg d, by
          simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) d s⟩)
        (Real.exp_pos _).le))⟩
  let eval_k : WCouple.stripTraces →L[ℂ] ℂ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ℕ ↦ ℂ) k).comp WCouple.sumSpaceEmbed).comp
      (WCouple.stripEval ((1 / 2 : ℝ) : ℂ))
  have hhas := hsummable_trace.hasSum.mapL eval_k; have hterm (j : ℕ) : eval_k (trace_j j) =
      if j = k then (((2 : ℝ) ^ ((0 - 1 / 2 : ℝ) * k) : ℝ) : ℂ) * d k else 0 := by
    have hstrip : WCouple.stripEval ((1 / 2 : ℝ) : ℂ) (trace_j j) = WCouple.fstToSum (s₀ j) := by
      rw [stripEval_apply, stripFunction_eq (hF_j j)
        (by simp [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]; norm_num)]
      simp [gaussianFactor]
    change WCouple.sumSpaceEmbed (WCouple.stripEval ((1 / 2 : ℝ) : ℂ) (trace_j j)) k = _
    have h0 (x : lp (fun _ : ℕ ↦ ℂ) 2) : WCouple.embed₀ x k = x k := by simp
    rw [hstrip, sumSpaceEmbed_fstToSum, h0]
    by_cases hjk : j = k
    · subst hjk; simp [s₀]
    · simp only [s₀, lp.single_apply_ne _ j _ (Ne.symm hjk),
        ite_eq_right_iff.2 fun h ↦ (hjk h).elim]
  simp_rw [hterm] at hhas; have hval := hhas.unique (hasSum_ite_eq k _)
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  change (((2 : ℝ) ^ ((1 / 2 : ℝ) * k) : ℝ) : ℂ) • eval_k (∑' j : ℕ, trace_j j) = d k
  rw [hval, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add two_pos,
    show (1 / 2 : ℝ) * k + (0 - 1 / 2 : ℝ) * k = 0 by ring, Real.rpow_zero, Complex.ofReal_one,
    one_mul]

private theorem weightedLp_complexMethod_of_lp (d : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∃ u : WCouple.ComplexMethodSpace (1 / 2), (∀ j : ℕ, (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) •
        WCouple.sumSpaceEmbed (ComplexMethodSpace.toSum u) j = d j) ∧ ‖u‖ ≤ ‖d‖ := by
  obtain ⟨g₁, hg₁_eq, _⟩ := exists_gaussian_stripTrace one_pos d
  have h12_eq : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  refine ⟨ComplexMethodSpace.mk (1 / 2) g₁,
    fun j ↦ by simpa only [ComplexMethodSpace.toSum_mk, h12_eq] using hg₁_eq j, ?_⟩
  have hlim : Tendsto (fun δ : ℝ ↦ Real.exp (δ / 4) * ‖d‖) (𝓝[>] 0) (𝓝 ‖d‖) := by
    have hc : Continuous fun δ : ℝ ↦ Real.exp (δ / 4) * ‖d‖ := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ ?_)
  obtain ⟨g, hg_eq, hg_norm⟩ := exists_gaussian_stripTrace hδ d
  have hmk : ComplexMethodSpace.mk (1 / 2) g₁ = ComplexMethodSpace.mk (1 / 2) g :=
    ComplexMethodSpace.mk_eq_mk_iff.2 (WCouple.sumSpace_ext (funext fun j ↦ by
      rw [h12_eq]; exact smul_right_injective ℂ (Complex.ofReal_ne_zero.2 (by positivity))
        ((hg₁_eq j).trans (hg_eq j).symm)))
  exact hmk ▸ (ComplexMethodSpace.norm_mk_le g).trans hg_norm

private def weightedLpComplexToLp :
    WCouple.ComplexMethodSpace (1 / 2) →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun u := ⟨fun j ↦ (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) •
      WCouple.sumSpaceEmbed (ComplexMethodSpace.toSum u) j,
    (weightedLp_complexMethod_norm_ge u).1⟩
  map_add' u v := lp.ext <| funext fun j ↦ by rw [lp.coeFn_add, Pi.add_apply]; simp [mul_add]
  map_smul' c u := lp.ext <| funext fun j ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]; simp [mul_left_comm]

private def weightedLpComplexLinearEquiv :
    WCouple.ComplexMethodSpace (1 / 2) ≃ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearEquiv.ofBijective weightedLpComplexToLp
    ⟨fun u v h ↦ ComplexMethodSpace.ext (WCouple.sumSpaceEmbed_injective
      (funext fun j ↦ smul_right_injective ℂ (Complex.ofReal_ne_zero.2 (by positivity))
        (congr_arg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x j) h))),
     fun d ↦ let ⟨u, hu_eq, _⟩ := weightedLp_complexMethod_of_lp d; ⟨u, lp.ext (funext hu_eq)⟩⟩

/-- **Isometric complex interpolation identification `[ℓ²_0(ℕ), ℓ²_1(ℕ)]_{1/2} ≃ₗᵢ[ℂ] ℓ²(ℕ)`.** -/
def weightedLpComplexMethodEquiv :
    (weightedLp ℂ ℂ 2 2 0 1).ComplexMethodSpace (1 / 2) ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearIsometryEquiv.ofBounds weightedLpComplexLinearEquiv
    (fun u ↦ by
      have h := (weightedLp_complexMethod_norm_ge u).2
      change eLpNorm (⇑(weightedLpComplexLinearEquiv u)) 2 Measure.count ≤ ENNReal.ofReal ‖u‖ at h
      rw [lp.eLpNorm_count _, ← ofReal_norm] at h
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg u)).1 h)
    (fun d ↦ by
      obtain ⟨u, hu_eq, hu_norm⟩ := weightedLp_complexMethod_of_lp d
      exact (weightedLpComplexLinearEquiv.symm_apply_eq.2 (lp.ext (funext hu_eq)).symm) ▸ hu_norm)

@[simp, grind =] theorem weightedLpComplexMethodEquiv_apply
    (u : (weightedLp ℂ ℂ 2 2 0 1).ComplexMethodSpace (1 / 2)) (j : ℕ) :
    weightedLpComplexMethodEquiv u j = (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) •
      (weightedLp ℂ ℂ 2 2 0 1).sumSpaceEmbed (ComplexMethodSpace.toSum u) j := (rfl)

@[simp, grind =] theorem sumSpaceEmbed_toSum_weightedLpComplexMethodEquiv_symm_apply
    (d : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    (weightedLp ℂ ℂ 2 2 0 1).sumSpaceEmbed
        (ComplexMethodSpace.toSum (weightedLpComplexMethodEquiv.symm d)) j =
      (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ)⁻¹ • d j := by
  have h := congr_arg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x j)
    (weightedLpComplexMethodEquiv.apply_symm_apply d)
  simp only [weightedLpComplexMethodEquiv_apply] at h
  rw [← h, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]

/-- Membership in `(W)_{1/2, 1}` is `ℓ¹_{1/2}(ℕ; ℂ)` summability. -/
theorem mem_kMethod_weightedLp_half_one_iff {u : (weightedLp ℂ ℂ 2 2 0 1).SumSpace} :
    u ∈ (weightedLp ℂ ℂ 2 2 0 1).kMethod (1 / 2) 1 ↔
      Memℓp (fun j : ℕ ↦ (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) •
        (weightedLp ℂ ℂ 2 2 0 1).sumSpaceEmbed u j) 1 := by
  simpa using mem_kMethod_weightedLp_iff (𝕜 := ℂ) (A := ℂ) (q₀ := 2) (q₁ := 2)
    zero_ne_one (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) le_rfl (u := u)

/-- Membership in `(W)_{1/2, ∞}` is `ℓ^∞_{1/2}(ℕ; ℂ)` boundedness. -/
theorem mem_kMethod_weightedLp_half_top_iff {u : (weightedLp ℂ ℂ 2 2 0 1).SumSpace} :
    u ∈ (weightedLp ℂ ℂ 2 2 0 1).kMethod (1 / 2) ∞ ↔
      Memℓp (fun j : ℕ ↦ (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) •
        (weightedLp ℂ ℂ 2 2 0 1).sumSpaceEmbed u j) ∞ := by
  simpa using mem_kMethod_weightedLp_iff (𝕜 := ℂ) (A := ℂ) (q₀ := 2) (q₁ := 2)
    zero_ne_one (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) (le_top : (1 : ℝ≥0∞) ≤ ∞) (u := u)

/-- **Strictness of `(W)_{1/2, 1} ⊂ [W]_{1/2}`.** -/
theorem exists_strict_mem_complexMethod_notMem_kMethod_one :
    ∃ u : (weightedLp ℂ ℂ 2 2 0 1).ComplexMethodSpace (1 / 2),
      (∀ j : ℕ, (weightedLp ℂ ℂ 2 2 0 1).sumSpaceEmbed (ComplexMethodSpace.toSum u) j =
        (((2 : ℝ) ^ (-(1 / 2 : ℝ) * j) * ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ)) ∧
      ComplexMethodSpace.toSum u ∉ (weightedLp ℂ ℂ 2 2 0 1).kMethod (1 / 2) 1 ∧
      ¬ Function.Surjective (ComplexMethodSpace.ofKMethodSpaceOne
        (C := weightedLp ℂ ℂ 2 2 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)) := by
  have hd_mem : Memℓp (fun j : ℕ ↦ ((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hs : Summable fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))
    exact hs.congr fun j ↦ by
      rw [ENNReal.toReal_ofNat, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Nat.cast_add, Nat.cast_one, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  set d : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun j ↦ ((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ), hd_mem⟩
  set u := weightedLpComplexMethodEquiv.symm d
  have hu_coord (j : ℕ) : WCouple.sumSpaceEmbed (ComplexMethodSpace.toSum u) j =
      (((2 : ℝ) ^ (-(1 / 2 : ℝ) * j) * ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
    rw [sumSpaceEmbed_toSum_weightedLpComplexMethodEquiv_symm_apply]
    change (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ)⁻¹ * ((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) = _
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Real.rpow_neg two_pos.le, neg_mul]
  have hnot_mem : ComplexMethodSpace.toSum u ∉ WCouple.kMethod (1 / 2) 1 := by
    rw [mem_kMethod_weightedLp_half_one_iff,
      memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    refine fun h ↦ ((summable_nat_add_iff 1).not.2 Real.not_summable_natCast_inv)
      (h.congr fun j ↦ ?_)
    have hw : (((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) •
        WCouple.sumSpaceEmbed (ComplexMethodSpace.toSum u) j = d j :=
      congr_arg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x j)
        (weightedLpComplexMethodEquiv.apply_symm_apply d)
    rw [ENNReal.toReal_one, Real.rpow_one, hw]; change ‖((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one]
  refine ⟨u, hu_coord, hnot_mem, fun hsurj ↦ ?_⟩; obtain ⟨v, hv⟩ := hsurj u
  have hv_eq : ComplexMethodSpace.toSum u = KMethodSpace.toSumₗ v := by
    rw [← hv, ComplexMethodSpace.toSum_ofKMethodSpaceOne, KMethodSpace.toSum_apply]
  exact hnot_mem (hv_eq ▸ KMethodSpace.toSumₗ_mem v)

/-- **Strictness of `[W]_{1/2} ⊂ (W)_{1/2, ∞}`.** -/
theorem exists_strict_mem_kMethod_top_notMem_complexMethod :
    ∃ v : (weightedLp ℂ ℂ 2 2 0 1).KMethodSpace (1 / 2) ∞,
      (∀ j : ℕ, (weightedLp ℂ ℂ 2 2 0 1).sumSpaceEmbed (KMethodSpace.toSum v) j =
        (((2 : ℝ) ^ (-(1 / 2 : ℝ) * j) : ℝ) : ℂ)) ∧
      (∀ u : (weightedLp ℂ ℂ 2 2 0 1).ComplexMethodSpace (1 / 2),
        ComplexMethodSpace.toSum u ≠ KMethodSpace.toSum v) ∧
      ¬ Function.Surjective (ComplexMethodSpace.toKMethodSpaceTop
        (C := weightedLp ℂ ℂ 2 2 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)) := by
  set c : lp (fun _ : ℕ ↦ ℂ) ∞ := ⟨fun _ ↦ 1,
    memℓp_infty_iff.2 ⟨1, by rintro _ ⟨j, rfl⟩; exact norm_one.le⟩⟩
  set v := (weightedLpKMethodEquiv (𝕜 := ℂ) (A := ℂ) (q₀ := 2) (q₁ := 2) (q := ∞)
    zero_ne_one (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)).symm c
  have hv_coord (j : ℕ) : WCouple.sumSpaceEmbed (KMethodSpace.toSum v) j =
      (((2 : ℝ) ^ (-(1 / 2 : ℝ) * j) : ℝ) : ℂ) := by
    rw [KMethodSpace.toSum_apply, sumSpaceEmbed_toSumₗ_weightedLpKMethodEquiv_symm_apply
      (𝕜 := ℂ) (A := ℂ) (q₀ := 2) (q₁ := 2) (q := ∞)
      zero_ne_one (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) c j]
    have hc1 : c j = 1 := rfl
    rw [hc1, smul_eq_mul, mul_one, ← RCLike.ofReal_inv, ← Real.rpow_neg two_pos.le,
      show -(((1 - 1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 1) * j) = -(1 / 2 : ℝ) * j by ring]; rfl
  have hnot_complex (u : WCouple.ComplexMethodSpace (1 / 2))
      (heq : ComplexMethodSpace.toSum u = KMethodSpace.toSum v) : False := by
    have ht := ((memℓp_gen_iff (by norm_num)).1
      (weightedLp_complexMethod_norm_ge u).1).tendsto_atTop_zero
    rw [show (fun j : ℕ ↦ ‖(((2 : ℝ) ^ ((1 / 2 : ℝ) * j) : ℝ) : ℂ) •
        WCouple.sumSpaceEmbed (ComplexMethodSpace.toSum u) j‖ ^ (2 : ℝ≥0∞).toReal) =
          fun _ ↦ (1 : ℝ) by
      ext j; rw [heq, hv_coord j, smul_eq_mul, ← Complex.ofReal_mul, ← Real.rpow_add two_pos,
        show (1 / 2 : ℝ) * j + -(1 / 2 : ℝ) * j = 0 by ring, Real.rpow_zero, Complex.ofReal_one,
        norm_one, Real.one_rpow]] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  exact ⟨v, hv_coord, hnot_complex, fun hsurj ↦
    let ⟨u, hu⟩ := hsurj v; hnot_complex u (by simpa using congrArg KMethodSpace.toSumₗ hu)⟩
end WeightedStrictness
end TauCeti.CompatibleCouple
