module

public import PaperLib.NumberTheory.ClassFieldHecke.RademacherExpansion
public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.UniformConvergence
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Petersson–Poincaré Series of Weight 12 and Kloosterman–Bessel Expansion of `τ(n)`

Constructs the weight-12 level-1 Poincaré series `P_{12,1}` as a `CuspForm 𝒮ℒ 12`, establishes
proportionality `P_{12,1} = β • Δ` via `CuspForm.exists_smul_discriminant_of_weight_eq_twelve`,
unfolds its Fourier coefficients into `peterssonTauTerm n c` via
`RademacherProof.integral_exp_sub_inv_div_one_add_mul_I_pow`, and proves that `β ∈ ℝ` with `0 < β`.
-/

open MeasureTheory Complex Filter Function Set
open UpperHalfPlane hiding I
open TauCeti.RademacherProof
open scoped BigOperators MatrixGroups ModularForm Topology Manifold Real

namespace TauCeti.PeterssonProof

/-! ### 1. Bottom-Row Lifting, Poincaré Series `P_{12,1}`, and `CuspForm 𝒮ℒ 12` -/

private noncomputable def liftSL (v : EisensteinSeries.gammaSet 1 1 0) : SL(2, ℤ) :=
  let h := (EisensteinSeries.mem_gammaSet_one v.1).mp v.2
  let a := h.choose
  let b := h.choose_spec.choose
  ⟨!![b, -a; v.1 0, v.1 1], by
    rw [Matrix.det_fin_two_of]
    have hab := h.choose_spec.choose_spec
    linarith⟩

private lemma liftSL_bottom_zero (v : EisensteinSeries.gammaSet 1 1 0) :
    (liftSL v : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = v.1 0 := rfl

private lemma liftSL_bottom_one (v : EisensteinSeries.gammaSet 1 1 0) :
    (liftSL v : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = v.1 1 := rfl

private lemma exp_two_pi_I_smul_eq_of_bottom_row {γ₁ γ₂ : SL(2, ℤ)}
    (h10 : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
    (h11 : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1)
    (z : ℍ) :
    Complex.exp (2 * Real.pi * I * ((γ₁ • z : ℍ) : ℂ)) =
      Complex.exp (2 * Real.pi * I * ((γ₂ • z : ℍ) : ℂ)) := by
  let a₁ : ℤ := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  let b₁ : ℤ := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  let a₂ : ℤ := (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  let b₂ : ℤ := (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  let c : ℤ := (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  let d : ℤ := (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hdet1 : a₁ * d - b₁ * c = 1 := by
    have hd := γ₁.prop
    rw [Matrix.det_fin_two] at hd
    simpa [a₁, b₁, c, d, h10, h11] using hd
  have hdet2 : a₂ * d - b₂ * c = 1 := by
    have hd := γ₂.prop
    rw [Matrix.det_fin_two] at hd
    simpa [a₂, b₂, c, d] using hd
  let k : ℤ := b₁ * a₂ - a₁ * b₂
  have hkc : k * c = a₁ - a₂ := by
    calc k * c = a₂ * (b₁ * c) - a₁ * (b₂ * c) := by dsimp only [k]; ring
      _ = a₂ * (a₁ * d - 1) - a₁ * (a₂ * d - 1) := by
          rw [show b₁ * c = a₁ * d - 1 by linarith, show b₂ * c = a₂ * d - 1 by linarith]
      _ = a₁ - a₂ := by ring
  have hkd : k * d = b₁ - b₂ := by
    calc k * d = b₁ * (a₂ * d) - b₂ * (a₁ * d) := by dsimp only [k]; ring
      _ = b₁ * (b₂ * c + 1) - b₂ * (b₁ * c + 1) := by
          rw [show a₂ * d = b₂ * c + 1 by linarith, show a₁ * d = b₁ * c + 1 by linarith]
      _ = b₁ - b₂ := by ring
  have hden : (c : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
    simpa [ModularGroup.denom_apply, c, d] using UpperHalfPlane.denom_ne_zero γ₂ z
  have hdiff : ((γ₁ • z : ℍ) : ℂ) = ((γ₂ • z : ℍ) : ℂ) + (k : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [eq_intCast, Complex.ofReal_intCast]
    have h10' : ((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) = (c : ℂ) := by exact_mod_cast h10
    have h11' : ((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) = (d : ℂ) := by exact_mod_cast h11
    change ((a₁ : ℂ) * (z : ℂ) + (b₁ : ℂ)) /
        (((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (z : ℂ) +
          ((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) =
      ((a₂ : ℂ) * (z : ℂ) + (b₂ : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) + (k : ℂ)
    rw [h10', h11', div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden]
    have hkcC : (k : ℂ) * (c : ℂ) = (a₁ : ℂ) - (a₂ : ℂ) := by exact_mod_cast hkc
    have hkdC : (k : ℂ) * (d : ℂ) = (b₁ : ℂ) - (b₂ : ℂ) := by exact_mod_cast hkd
    linear_combination -(z : ℂ) * hkcC - hkdC
  rw [hdiff, mul_add, Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [h1, mul_one]

private lemma neg_mem_gammaSet_one {v : Fin 2 → ℤ} (hv : v ∈ EisensteinSeries.gammaSet 1 1 0) :
    -v ∈ EisensteinSeries.gammaSet 1 1 0 := by
  rw [EisensteinSeries.mem_gammaSet_one] at hv ⊢
  simpa using hv.neg_left.neg_right

private lemma neg_SL_smul (γ : SL(2, ℤ)) (z : ℍ) : (-γ) • z = γ • z := by
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, map_neg, Complex.ofReal_neg,
    neg_mul, ← neg_add, neg_div_neg_eq]

private noncomputable def poincareSummand (v : EisensteinSeries.gammaSet 1 1 0) (z : ℍ) : ℂ :=
  EisensteinSeries.eisSummand 12 v.1 z *
    Complex.exp (2 * Real.pi * I * ((liftSL v • z : ℍ) : ℂ))

private noncomputable def poincareRaw (z : ℍ) : ℂ :=
  (2 : ℂ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand v z

private lemma norm_exp_two_pi_I_uhp (w : ℍ) :
    ‖Complex.exp (2 * Real.pi * I * (w : ℂ))‖ = Real.exp (-2 * Real.pi * w.im) := by
  rw [Complex.norm_exp]
  congr 1
  have h : 2 * (Real.pi : ℂ) * I * (w : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * (I * (w : ℂ)) := by
    push_cast; ring
  rw [h, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, mul_neg, neg_mul, sub_zero, UpperHalfPlane.coe_im]

private lemma norm_exp_two_pi_I_uhp_le_one (w : ℍ) :
    ‖Complex.exp (2 * Real.pi * I * (w : ℂ))‖ ≤ 1 := by
  rw [norm_exp_two_pi_I_uhp]
  exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, w.im_pos])

private lemma norm_poincareSummand_le (v : EisensteinSeries.gammaSet 1 1 0) (z : ℍ) :
    ‖poincareSummand v z‖ ≤ ‖EisensteinSeries.eisSummand 12 v.1 z‖ := by
  dsimp only [poincareSummand]
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_exp_two_pi_I_uhp_le_one _)

private lemma poincareSummand_neg (v : EisensteinSeries.gammaSet 1 1 0) (z : ℍ) :
    poincareSummand ⟨-v.1, neg_mem_gammaSet_one v.2⟩ z = poincareSummand v z := by
  dsimp only [poincareSummand, EisensteinSeries.eisSummand]
  have h1 : ((-v.1 0 : ℤ) : ℂ) * (z : ℂ) + ((-v.1 1 : ℤ) : ℂ) =
      -(((v.1 0 : ℤ) : ℂ) * (z : ℂ) + (v.1 1 : ℤ)) := by push_cast; ring
  have hpow : (-(((v.1 0 : ℤ) : ℂ) * (z : ℂ) + (v.1 1 : ℤ))) ^ (-(12 : ℤ)) =
      (((v.1 0 : ℤ) : ℂ) * (z : ℂ) + (v.1 1 : ℤ)) ^ (-(12 : ℤ)) := by
    rw [zpow_neg, zpow_neg, show (12 : ℤ) = ((12 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast,
      Even.neg_pow (by decide)]
  have hexp : Complex.exp (2 * Real.pi * I * ((liftSL ⟨-v.1, neg_mem_gammaSet_one v.2⟩ • z : ℍ) :
      ℂ)) = Complex.exp (2 * Real.pi * I * ((liftSL v • z : ℍ) : ℂ)) := by
    rw [← neg_SL_smul (liftSL v) z]
    exact exp_two_pi_I_smul_eq_of_bottom_row
      (by simp [liftSL_bottom_zero]) (by simp [liftSL_bottom_one]) z
  simp only [Pi.neg_apply, h1, hpow, hexp]

private lemma summable_norm_poincareSummand (z : ℍ) :
    Summable fun v : EisensteinSeries.gammaSet 1 1 0 ↦ ‖poincareSummand v z‖ :=
  ((EisensteinSeries.summable_norm_eisSummand (k := 12) (by norm_num) z).subtype _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun v ↦ norm_poincareSummand_le v z)

private lemma summable_poincareSummand (z : ℍ) :
    Summable fun v : EisensteinSeries.gammaSet 1 1 0 ↦ poincareSummand v z :=
  (summable_norm_poincareSummand z).of_norm

private def gammaSetOneEquiv (A : SL(2, ℤ)) :
    EisensteinSeries.gammaSet 1 1 0 ≃ EisensteinSeries.gammaSet 1 1 0 :=
  (EisensteinSeries.gammaSetEquiv (N := 1) (r := 1) 0 A).trans
    (EisensteinSeries.gammaSet_one_equiv 1 _ 0)

private lemma poincareSummand_SL2_apply (v : EisensteinSeries.gammaSet 1 1 0) (A : SL(2, ℤ))
    (z : ℍ) :
    poincareSummand v (A • z) =
      (UpperHalfPlane.denom A z) ^ (12 : ℤ) * poincareSummand (gammaSetOneEquiv A v) z := by
  dsimp only [poincareSummand]
  rw [EisensteinSeries.eisSummand_SL2_apply 12 v.1 A z, mul_assoc]
  congr 1
  have hsmul : liftSL v • (A • z) = (liftSL v * A) • z := by rw [mul_smul]
  rw [hsmul]
  have h10 : ((liftSL v * A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
      ((liftSL (gammaSetOneEquiv A v) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
    rw [liftSL_bottom_zero]
    change ∑ j : Fin 2, (liftSL v : Matrix (Fin 2) (Fin 2) ℤ) 1 j *
      (A : Matrix (Fin 2) (Fin 2) ℤ) j 0 = Matrix.vecMul v.1 (A : Matrix (Fin 2) (Fin 2) ℤ) 0
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, liftSL_bottom_zero, liftSL_bottom_one]
  have h11 : ((liftSL v * A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
      ((liftSL (gammaSetOneEquiv A v) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    rw [liftSL_bottom_one]
    change ∑ j : Fin 2, (liftSL v : Matrix (Fin 2) (Fin 2) ℤ) 1 j *
      (A : Matrix (Fin 2) (Fin 2) ℤ) j 1 = Matrix.vecMul v.1 (A : Matrix (Fin 2) (Fin 2) ℤ) 1
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, liftSL_bottom_zero, liftSL_bottom_one]
  exact congrArg _ (exp_two_pi_I_smul_eq_of_bottom_row h10 h11 z)

private lemma poincareRaw_slash_eq (A : SL(2, ℤ)) :
    (poincareRaw ∣[(12 : ℤ)] A) = poincareRaw := by
  ext z
  rw [ModularForm.SL_slash_apply]
  dsimp only [poincareRaw]
  simp_rw [poincareSummand_SL2_apply _ A z]
  rw [tsum_mul_left, (gammaSetOneEquiv A).tsum_eq (fun v ↦ poincareSummand v z)]
  have hden : UpperHalfPlane.denom A z ≠ 0 := UpperHalfPlane.denom_ne_zero A z
  have hpow : UpperHalfPlane.denom A z ^ (12 : ℤ) * UpperHalfPlane.denom A z ^ (-(12 : ℤ)) = 1 := by
    rw [← zpow_add₀ hden, add_neg_cancel, zpow_zero]
  calc (2 : ℂ)⁻¹ * (UpperHalfPlane.denom A z ^ (12 : ℤ) *
          ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand v z) *
        UpperHalfPlane.denom A z ^ (-(12 : ℤ))
      = (2 : ℂ)⁻¹ * (UpperHalfPlane.denom A z ^ (12 : ℤ) *
          UpperHalfPlane.denom A z ^ (-(12 : ℤ))) *
        ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand v z := by ring
    _ = (2 : ℂ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand v z := by
        rw [hpow, mul_one]

private lemma poincareSummand_extension_differentiableOn (v : EisensteinSeries.gammaSet 1 1 0) :
    DifferentiableOn ℂ (↑ₕ(poincareSummand v)) {z : ℂ | 0 < z.im} := by
  let γ := liftSL v
  let a : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ)
  let b : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)
  let c : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ)
  let d : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)
  have hlin : ∀ z ∈ {z : ℂ | 0 < z.im}, c * z + d ≠ 0 := fun z hz ↦ by
    have h := UpperHalfPlane.denom_ne_zero γ ⟨z, hz⟩
    rw [ModularGroup.denom_apply] at h
    simpa [c, d] using h
  have hexp : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (2 * Real.pi * I * ((a * z + b) / (c * z + d))))
      {z : ℂ | 0 < z.im} := by
    refine DifferentiableOn.cexp (DifferentiableOn.const_mul ?_ _)
    exact DifferentiableOn.div (by fun_prop) (by fun_prop) hlin
  refine ((EisensteinSeries.eisSummand_extension_differentiableOn 12 v.1).mul hexp).congr ?_
  intro z hz
  lift z to ℍ using hz
  simp only [Pi.mul_apply, UpperHalfPlane.comp_ofComplex, poincareSummand]
  congr 2
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [eq_intCast, Complex.ofReal_intCast, a, b, c, d, γ]

private lemma poincareRaw_tendstoLocallyUniformly :
    TendstoLocallyUniformly
      (fun s : Finset (EisensteinSeries.gammaSet 1 1 0) ↦ fun z : ℍ ↦
        ∑ v ∈ s, poincareSummand v z)
      (fun z : ℍ ↦ ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand v z) Filter.atTop := by
  have hk' : (2 : ℝ) < (12 : ℝ) := by norm_num
  have p_sum : Summable fun v : EisensteinSeries.gammaSet 1 1 0 ↦ ‖v.1‖ ^ (-(12 : ℝ)) :=
    (EisensteinSeries.summable_one_div_norm_rpow hk').subtype _
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, HABK⟩ := UpperHalfPlane.subset_verticalStrip_of_isCompact hK
  refine (tendstoUniformlyOn_tsum
    (hu := p_sum.mul_left <| EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(12 : ℝ)))
    (fun v z hz ↦ ?_)).mono HABK
  refine (norm_poincareSummand_le v z).trans ?_
  have hb := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := (12 : ℝ)) (by norm_num)
    v.1 hB hz
  simpa only [EisensteinSeries.eisSummand, norm_zpow, ← Real.rpow_intCast, Int.cast_neg,
    show ((12 : ℤ) : ℝ) = (12 : ℝ) by norm_num] using hb

private lemma poincareRaw_mdifferentiable : MDiff poincareRaw := by
  have hsum_loc : TendstoLocallyUniformlyOn
      (fun s : Finset (EisensteinSeries.gammaSet 1 1 0) ↦
        ↑ₕ(fun z : ℍ ↦ ∑ v ∈ s, poincareSummand v z))
      (↑ₕ(fun z : ℍ ↦ ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand v z))
      Filter.atTop {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← UpperHalfPlane.range_coe, ← image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
      exact poincareRaw_tendstoLocallyUniformly
    · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
        mapsTo_range_iff, Set.mem_univ, forall_const]
  have hdiff_sum : DifferentiableOn ℂ
      (↑ₕ(fun z : ℍ ↦ ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand v z))
      {z : ℂ | 0 < z.im} :=
    hsum_loc.differentiableOn
      (Eventually.of_forall fun s ↦ by
        refine (DifferentiableOn.fun_sum (u := s)
          (A := fun v ↦ poincareSummand v ∘ UpperHalfPlane.ofComplex)
          fun v _ ↦ poincareSummand_extension_differentiableOn v).congr fun z _ ↦ ?_
        simp only [Function.comp_apply])
      isOpen_upperHalfPlaneSet
  intro τ
  have hdiff : DifferentiableAt ℂ (↑ₕpoincareRaw) τ.1 := by
    have hdiffOn : DifferentiableOn ℂ (↑ₕpoincareRaw) {z : ℂ | 0 < z.im} :=
      (hdiff_sum.const_mul (2 : ℂ)⁻¹).congr fun z hz ↦ by
        lift z to ℍ using hz
        simp only [UpperHalfPlane.comp_ofComplex, poincareRaw]
    exact hdiffOn.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  convert MDifferentiableAt.comp τ hdiff.mdifferentiableAt τ.mdifferentiable_coe
  exact funext fun z ↦ (UpperHalfPlane.comp_ofComplex poincareRaw z).symm

private lemma poincareRaw_T_zpow (n : ℤ) (z : ℍ) :
    poincareRaw (ModularGroup.T ^ n • z) = poincareRaw z := by
  have h := congrFun (poincareRaw_slash_eq (ModularGroup.T ^ n)) z
  rw [ModularForm.SL_slash_apply] at h
  have hden : UpperHalfPlane.denom (ModularGroup.T ^ n : SL(2, ℤ)) z = 1 := by
    rw [ModularGroup.denom_apply, ModularGroup.coe_T_zpow]
    simp
  rw [hden, one_zpow, mul_one] at h
  exact h

private lemma norm_poincareRaw_le_atImInfty :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 2 ≤ z.im →
      ‖poincareRaw z‖ ≤ Real.exp (-2 * Real.pi * z.im) + C * z.im⁻¹ ^ 8 := by
  have hk4 : (2 : ℝ) < (4 : ℝ) := by norm_num
  let r0 : ℝ := EisensteinSeries.r ⟨⟨1, 2⟩, two_pos⟩ ^ (-(4 : ℝ))
  have hr0_nn : 0 ≤ r0 := Real.rpow_nonneg (EisensteinSeries.r_pos _).le _
  have hsumm4 : Summable fun v : EisensteinSeries.gammaSet 1 1 0 ↦ r0 * ‖v.1‖ ^ (-(4 : ℝ)) :=
    ((EisensteinSeries.summable_one_div_norm_rpow hk4).subtype _).mul_left r0
  refine ⟨∑' v : EisensteinSeries.gammaSet 1 1 0, r0 * ‖v.1‖ ^ (-(4 : ℝ)),
    tsum_nonneg fun _ ↦ mul_nonneg hr0_nn (Real.rpow_nonneg (norm_nonneg _) _), fun z hz ↦ ?_⟩
  obtain ⟨n, hn⟩ := ModularGroup_T_zpow_mem_verticalStrip z one_pos
  simp only [Nat.cast_one, one_mul] at hn
  let w : ℍ := ModularGroup.T ^ n • z
  have hw_im : w.im = z.im := by
    change ((ModularGroup.T ^ n • z : ℍ) : ℂ).im = z.im
    rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
    simp
  have hw_strip : w ∈ UpperHalfPlane.verticalStrip 1 2 :=
    UpperHalfPlane.verticalStrip_anti_right 1 hz hn
  rw [← poincareRaw_T_zpow n z]
  change ‖poincareRaw w‖ ≤ Real.exp (-2 * Real.pi * z.im) + _
  dsimp only [poincareRaw]
  rw [norm_mul, norm_inv, Complex.norm_ofNat]
  let g : EisensteinSeries.gammaSet 1 1 0 → ℝ := fun v ↦
    if v.1 0 = 0 then Real.exp (-2 * Real.pi * z.im)
    else (r0 * ‖v.1‖ ^ (-(4 : ℝ))) * z.im⁻¹ ^ 8
  have hle : ∀ v : EisensteinSeries.gammaSet 1 1 0, ‖poincareSummand v w‖ ≤ g v := fun v ↦ by
    dsimp only [g]
    split_ifs with hv0
    · have hv1 : v.1 1 = 1 ∨ v.1 1 = -1 := by
        have hcop := (EisensteinSeries.mem_gammaSet_one v.1).mp v.2
        rw [hv0, isCoprime_zero_left] at hcop
        exact Int.isUnit_iff.mp hcop
      have heis1 : ‖EisensteinSeries.eisSummand 12 v.1 w‖ = 1 := by
        dsimp only [EisensteinSeries.eisSummand]
        rw [hv0, Int.cast_zero, zero_mul, zero_add]
        rcases hv1 with h | h <;> simp [h]
      have him : (liftSL v • w).im = z.im := by
        rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
        have h10 : ((liftSL v : SL(2, ℤ)) 1 0 : ℤ) = 0 := by
          simpa [hv0] using liftSL_bottom_zero v
        have h11 : ((liftSL v : SL(2, ℤ)) 1 1 : ℤ) = v.1 1 := liftSL_bottom_one v
        rw [h10, h11, Int.cast_zero, zero_mul, zero_add, hw_im]
        rcases hv1 with h | h <;> simp [h]
      dsimp only [poincareSummand]
      rw [norm_mul, heis1, one_mul, norm_exp_two_pi_I_uhp, him]
    · refine (norm_poincareSummand_le v w).trans ?_
      dsimp only [EisensteinSeries.eisSummand]
      rw [norm_zpow, zpow_neg, show (12 : ℤ) = ((12 : ℕ) : ℤ) by rfl, zpow_natCast, ← inv_pow]
      have hge_im : z.im ≤ ‖((v.1 0 : ℤ) : ℂ) * (w : ℂ) + (v.1 1 : ℤ)‖ := by
        have habs : (1 : ℝ) ≤ |(v.1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hv0
        calc z.im = 1 * w.im := by rw [one_mul, hw_im]
          _ ≤ |(v.1 0 : ℝ)| * w.im := mul_le_mul_of_nonneg_right habs w.im_pos.le
          _ = |(((v.1 0 : ℤ) : ℂ) * (w : ℂ) + (v.1 1 : ℤ)).im| := by
              rw [Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im,
                Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, abs_mul,
                show (w : ℂ).im = w.im from rfl, abs_of_pos w.im_pos]
          _ ≤ ‖((v.1 0 : ℤ) : ℂ) * (w : ℂ) + (v.1 1 : ℤ)‖ := Complex.abs_im_le_norm _
      have hinv_le : ‖((v.1 0 : ℤ) : ℂ) * (w : ℂ) + (v.1 1 : ℤ)‖⁻¹ ≤ z.im⁻¹ :=
        inv_anti₀ (by linarith) hge_im
      have hsplit : ‖((v.1 0 : ℤ) : ℂ) * (w : ℂ) + (v.1 1 : ℤ)‖⁻¹ ^ 12 =
          ‖((v.1 0 : ℤ) : ℂ) * (w : ℂ) + (v.1 1 : ℤ)‖⁻¹ ^ 4 *
            ‖((v.1 0 : ℤ) : ℂ) * (w : ℂ) + (v.1 1 : ℤ)‖⁻¹ ^ 8 := by ring
      have h4 : ‖((v.1 0 : ℤ) : ℂ) * (w : ℂ) + (v.1 1 : ℤ)‖⁻¹ ^ 4 ≤ r0 * ‖v.1‖ ^ (-(4 : ℝ)) := by
        have hb := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := (4 : ℝ))
          (by norm_num) v.1 two_pos hw_strip
        rwa [Real.rpow_neg (norm_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, ← inv_pow] at hb
      rw [hsplit]
      exact mul_le_mul h4 (pow_le_pow_left₀ (by positivity) hinv_le 8) (by positivity)
        (mul_nonneg hr0_nn (Real.rpow_nonneg (norm_nonneg _) _))
  let s0 : Finset (EisensteinSeries.gammaSet 1 1 0) :=
    {⟨![0, 1], (EisensteinSeries.mem_gammaSet_one _).mpr
        (isCoprime_zero_left.mpr isUnit_one)⟩,
     ⟨![0, -1], (EisensteinSeries.mem_gammaSet_one _).mpr
        (isCoprime_zero_left.mpr isUnit_one.neg)⟩}
  have hmem_s0 : ∀ v : EisensteinSeries.gammaSet 1 1 0, v.1 0 = 0 ↔ v ∈ s0 := fun v ↦ by
    constructor
    · intro hv0
      have hv1 : v.1 1 = 1 ∨ v.1 1 = -1 := by
        have hcop := (EisensteinSeries.mem_gammaSet_one v.1).mp v.2
        rw [hv0, isCoprime_zero_left] at hcop
        exact Int.isUnit_iff.mp hcop
      rcases hv1 with h | h
      · refine Finset.mem_insert_self _ _ |> Eq.subst ?_
        ext i; fin_cases i <;> simp [hv0, h]
      · refine Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> Eq.subst ?_
        ext i; fin_cases i <;> simp [hv0, h]
    · intro hv
      simp only [s0, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> rfl
  have hg_le : ∀ v : EisensteinSeries.gammaSet 1 1 0,
      g v ≤ (if v ∈ s0 then Real.exp (-2 * Real.pi * z.im) else 0) +
        (r0 * ‖v.1‖ ^ (-(4 : ℝ))) * z.im⁻¹ ^ 8 := fun v ↦ by
    dsimp only [g]
    by_cases h0 : v.1 0 = 0
    · simp only [h0, (hmem_s0 v).mp h0, ↓reduceIte]
      exact le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg hr0_nn (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity))
    · simp only [h0, mt (hmem_s0 v).mpr h0, ↓reduceIte, zero_add, le_refl]
  have hsumm_s0 : Summable (fun v : EisensteinSeries.gammaSet 1 1 0 ↦
      if v ∈ s0 then Real.exp (-2 * Real.pi * z.im) else 0) :=
    summable_of_ne_finset_zero (s := s0) fun v hv ↦ by simp [hv]
  have hsumm_rhs : Summable fun v : EisensteinSeries.gammaSet 1 1 0 ↦
      (if v ∈ s0 then Real.exp (-2 * Real.pi * z.im) else 0) +
        (r0 * ‖v.1‖ ^ (-(4 : ℝ))) * z.im⁻¹ ^ 8 :=
    hsumm_s0.add (hsumm4.mul_right _)
  have hcard_s0 : s0.card = 2 := by
    refine Finset.card_pair fun h ↦ ?_
    have h1 := congrFun (congrArg Subtype.val h) 1
    simp at h1
  have htsum_s0 : (∑' v : EisensteinSeries.gammaSet 1 1 0,
      if v ∈ s0 then Real.exp (-2 * Real.pi * z.im) else 0) =
      2 * Real.exp (-2 * Real.pi * z.im) := by
    rw [tsum_eq_sum (s := s0) (fun v hv ↦ by simp [hv])]
    simp [hcard_s0]
  have hbound : ∑' v : EisensteinSeries.gammaSet 1 1 0, ‖poincareSummand v w‖ ≤
      2 * Real.exp (-2 * Real.pi * z.im) +
        (∑' v : EisensteinSeries.gammaSet 1 1 0, r0 * ‖v.1‖ ^ (-(4 : ℝ))) * z.im⁻¹ ^ 8 := by
    calc ∑' v : EisensteinSeries.gammaSet 1 1 0, ‖poincareSummand v w‖
        ≤ ∑' v : EisensteinSeries.gammaSet 1 1 0,
            ((if v ∈ s0 then Real.exp (-2 * Real.pi * z.im) else 0) +
              (r0 * ‖v.1‖ ^ (-(4 : ℝ))) * z.im⁻¹ ^ 8) :=
          (summable_norm_poincareSummand w).tsum_le_tsum (fun v ↦ (hle v).trans (hg_le v))
            hsumm_rhs
      _ = (∑' v : EisensteinSeries.gammaSet 1 1 0,
              if v ∈ s0 then Real.exp (-2 * Real.pi * z.im) else 0) +
            ∑' v : EisensteinSeries.gammaSet 1 1 0, (r0 * ‖v.1‖ ^ (-(4 : ℝ))) * z.im⁻¹ ^ 8 :=
          hsumm_s0.tsum_add (hsumm4.mul_right _)
      _ = 2 * Real.exp (-2 * Real.pi * z.im) +
            (∑' v : EisensteinSeries.gammaSet 1 1 0, r0 * ‖v.1‖ ^ (-(4 : ℝ))) * z.im⁻¹ ^ 8 := by
          rw [htsum_s0, tsum_mul_right]
  have hnorm_sum := norm_tsum_le_tsum_norm (summable_norm_poincareSummand w)
  have hstep := hnorm_sum.trans hbound
  have h2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by positivity
  calc (2 : ℝ)⁻¹ * ‖∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand v w‖
      ≤ (2 : ℝ)⁻¹ * (2 * Real.exp (-2 * Real.pi * z.im) +
          (∑' v : EisensteinSeries.gammaSet 1 1 0, r0 * ‖v.1‖ ^ (-(4 : ℝ))) * z.im⁻¹ ^ 8) :=
        mul_le_mul_of_nonneg_left hstep h2
    _ = Real.exp (-2 * Real.pi * z.im) +
          (2 : ℝ)⁻¹ *
            ((∑' v : EisensteinSeries.gammaSet 1 1 0, r0 * ‖v.1‖ ^ (-(4 : ℝ))) * z.im⁻¹ ^ 8) := by
        ring
    _ ≤ Real.exp (-2 * Real.pi * z.im) +
          (∑' v : EisensteinSeries.gammaSet 1 1 0, r0 * ‖v.1‖ ^ (-(4 : ℝ))) * z.im⁻¹ ^ 8 := by
        have hnn : 0 ≤ (∑' v : EisensteinSeries.gammaSet 1 1 0, r0 * ‖v.1‖ ^ (-(4 : ℝ))) *
            z.im⁻¹ ^ 8 :=
          mul_nonneg (tsum_nonneg fun _ ↦ mul_nonneg hr0_nn (Real.rpow_nonneg (norm_nonneg _) _))
            (by positivity)
        linarith

private lemma poincareRaw_isZeroAtImInfty : IsZeroAtImInfty poincareRaw := by
  obtain ⟨C, _, hC⟩ := norm_poincareRaw_le_atImInfty
  rw [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter]
  refine squeeze_zero_norm' (a := fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im) + C * z.im⁻¹ ^ 8)
    ?_ ?_
  · filter_upwards [Filter.preimage_mem_comap (Filter.Ici_mem_atTop (2 : ℝ))] with z hz
    exact hC z hz
  · have h1 : Tendsto (fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im)) atImInfty (nhds 0) := by
      have hneg : Tendsto (fun y : ℝ ↦ -2 * Real.pi * y) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id
      exact (Real.tendsto_exp_atBot.comp hneg).comp tendsto_comap
    have h2 : Tendsto (fun z : ℍ ↦ C * z.im⁻¹ ^ 8) atImInfty (nhds 0) := by
      have hinv : Tendsto (fun y : ℝ ↦ C * y⁻¹ ^ 8) atTop (nhds (C * 0 ^ 8)) :=
        ((tendsto_inv_atTop_zero.pow 8).const_mul C)
      rw [zero_pow (by decide), mul_zero] at hinv
      exact hinv.comp tendsto_comap
    simpa using h1.add h2

private noncomputable def poincareTwelve : CuspForm 𝒮ℒ 12 where
  toFun := poincareRaw
  slash_action_eq' _ hA := by
    obtain ⟨A, rfl⟩ := hA
    exact poincareRaw_slash_eq A
  holo' := poincareRaw_mdifferentiable
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [poincareRaw_slash_eq γ]
    exact poincareRaw_isZeroAtImInfty

private lemma exists_beta_poincareTwelve :
    ∃ β : ℂ, poincareTwelve = β • CuspForm.discriminant := by
  obtain ⟨β, hβ⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve poincareTwelve
  exact ⟨β, hβ.symm⟩

/-! ### 2. Fourier Unfolding of `P_{12,1}` into Kloosterman–Bessel Sums -/

private noncomputable def posGammaEquiv :
    (Σ k : ℕ, (ZMod (k + 1))ˣ × ℤ) ≃ {v : EisensteinSeries.gammaSet 1 1 0 // 0 < v.1 0} where
  toFun p :=
    let k := p.1
    let u := p.2.1
    let m := p.2.2
    let h := (u : ZMod (k + 1)).val
    have hcop_nat : Nat.Coprime h (k + 1) := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact u.isUnit
    have hcop_int : IsCoprime ((k + 1 : ℕ) : ℤ) (m * ((k + 1 : ℕ) : ℤ) + (h : ℤ)) := by
      have h1 : IsCoprime ((k + 1 : ℕ) : ℤ) (h : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr hcop_nat.symm)
      simpa [add_comm, mul_comm] using h1.add_mul_right_right m
    ⟨⟨![((k + 1 : ℕ) : ℤ), m * ((k + 1 : ℕ) : ℤ) + (h : ℤ)],
      (EisensteinSeries.mem_gammaSet_one _).mpr hcop_int⟩, Nat.cast_pos.mpr (Nat.succ_pos k)⟩
  invFun v :=
    let c : ℕ := (v.1.1 0).toNat
    have hc_pos : 0 < c := by have := v.2; omega
    let k : ℕ := c - 1
    have hk_eq : ((k + 1 : ℕ) : ℤ) = v.1.1 0 := by have := v.2; omega
    let d : ℤ := v.1.1 1
    let m : ℤ := d / ((k + 1 : ℕ) : ℤ)
    let r : ℕ := (d % ((k + 1 : ℕ) : ℤ)).toNat
    have hr_lt : r < k + 1 := by
      have hmod := Int.emod_lt_of_pos d (by positivity : (0 : ℤ) < ((k + 1 : ℕ) : ℤ))
      have hnn := Int.emod_nonneg d (by positivity : ((k + 1 : ℕ) : ℤ) ≠ 0)
      omega
    have hd_eq : m * ((k + 1 : ℕ) : ℤ) + (r : ℤ) = d := by
      have hnn := Int.emod_nonneg d (by positivity : ((k + 1 : ℕ) : ℤ) ≠ 0)
      have hdiv := Int.mul_ediv_add_emod d ((k + 1 : ℕ) : ℤ)
      rw [mul_comm, Int.toNat_of_nonneg hnn]
      exact hdiv
    have hcop_r : Nat.Coprime r (k + 1) := by
      have hcop := (EisensteinSeries.mem_gammaSet_one v.1.1).mp v.1.2
      change IsCoprime (v.1.1 0) d at hcop
      rw [← hk_eq, ← hd_eq] at hcop
      have h1 : IsCoprime ((k + 1 : ℕ) : ℤ) (r : ℤ) := by
        simpa [add_comm, mul_comm] using hcop.add_mul_right_right (-m)
      exact (Nat.isCoprime_iff_coprime.mp h1).symm
    ⟨k, (((ZMod.isUnit_iff_coprime r (k + 1)).mpr hcop_r).unit, m)⟩
  left_inv p := by
    rcases p with ⟨k, u, m⟩
    have hval_lt : (u : ZMod (k + 1)).val < k + 1 := ZMod.val_lt _
    have hc_eq : (((k + 1 : ℕ) : ℤ).toNat) - 1 = k := by omega
    have hmod_eq : (m * ((k + 1 : ℕ) : ℤ) + ((u : ZMod (k + 1)).val : ℤ)) %
        ((k + 1 : ℕ) : ℤ) = ((u : ZMod (k + 1)).val : ℤ) := by
      rw [Int.mul_add_emod_self_right,
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hval_lt)]
    have hdiv_eq : (m * ((k + 1 : ℕ) : ℤ) + ((u : ZMod (k + 1)).val : ℤ)) /
        ((k + 1 : ℕ) : ℤ) = m := by
      rw [Int.mul_add_ediv_right _ _ (by positivity),
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hval_lt), add_zero]
    have hpair : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) {r₁ : ℕ} (hcop₁ : Nat.Coprime r₁ (k₁ + 1))
        {u₂ : (ZMod (k₂ + 1))ˣ} {m₁ m₂ : ℤ},
        r₁ = (u₂ : ZMod (k₂ + 1)).val → m₁ = m₂ →
        HEq ((((ZMod.isUnit_iff_coprime r₁ (k₁ + 1)).mpr hcop₁).unit), m₁) (u₂, m₂) := by
      intro k₁ k₂ hk r₁ hcop₁ u₂ m₁ m₂ hr hm
      subst hk
      simp only [heq_eq_eq]
      refine Prod.ext (Units.ext ?_) hm
      simp only [IsUnit.unit_spec, hr, ZMod.natCast_zmod_val]
    dsimp only
    have hk : ((![((k + 1 : ℕ) : ℤ), m * ((k + 1 : ℕ) : ℤ) + ((u : ZMod (k + 1)).val : ℤ)] 0).toNat)
        - 1 = k := by
      simp only [Matrix.cons_val_zero]; exact hc_eq
    refine Sigma.ext hk ?_
    apply hpair hk
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hc_eq, hmod_eq, Int.toNat_natCast]
      exact (ZMod.isUnit_iff_coprime _ _).mp (by simp)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hc_eq, hmod_eq, Int.toNat_natCast]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hc_eq]
      exact hdiv_eq
  right_inv v := by
    ext i
    have hv0 : 0 < v.1.1 0 := v.2
    let k : ℕ := (v.1.1 0).toNat - 1
    have hk_eq : ((k + 1 : ℕ) : ℤ) = v.1.1 0 := by omega
    have hnn := Int.emod_nonneg (v.1.1 1) (by positivity : ((k + 1 : ℕ) : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (v.1.1 1) (by positivity : (0 : ℤ) < ((k + 1 : ℕ) : ℤ))
    have hr_lt : (v.1.1 1 % ((k + 1 : ℕ) : ℤ)).toNat < k + 1 := by omega
    fin_cases i
    · simpa [k] using hk_eq
    · change (v.1.1 1 / ((k + 1 : ℕ) : ℤ)) * ((k + 1 : ℕ) : ℤ) +
        (((IsUnit.unit _ : (ZMod (k + 1))ˣ) : ZMod (k + 1)).val : ℤ) = v.1.1 1
      rw [IsUnit.unit_spec, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt, Int.toNat_of_nonneg hnn]
      have hdiv := Int.mul_ediv_add_emod (v.1.1 1) ((k + 1 : ℕ) : ℤ)
      linarith

private lemma poincareRaw_eq_exp_add_pos_tsum (z : ℍ) :
    poincareRaw z = Complex.exp (2 * Real.pi * I * (z : ℂ)) +
      ∑' p : Σ k : ℕ, (ZMod (k + 1))ˣ × ℤ, poincareSummand (posGammaEquiv p).1 z := by
  let S := EisensteinSeries.gammaSet 1 1 0
  let vpos : S := ⟨![0, 1], (EisensteinSeries.mem_gammaSet_one _).mpr
    (isCoprime_zero_left.mpr isUnit_one)⟩
  let vneg : S := ⟨![0, -1], (EisensteinSeries.mem_gammaSet_one _).mpr
    (isCoprime_zero_left.mpr isUnit_one.neg)⟩
  have hsum_all := summable_poincareSummand z
  have hsplit1 : (∑' v : S, poincareSummand v z) =
      (∑' v : {v : S // v.1 0 = 0}, poincareSummand v.1 z) +
        (∑' v : {v : S // v.1 0 ≠ 0}, poincareSummand v.1 z) :=
    (hsum_all.tsum_subtype_add_tsum_subtype_compl {v : S | v.1 0 = 0}).symm
  have hzero_term : (∑' v : {v : S // v.1 0 = 0}, poincareSummand v.1 z) =
      2 * Complex.exp (2 * Real.pi * I * (z : ℂ)) := by
    let e0 : Bool ≃ {v : S // v.1 0 = 0} :=
      { toFun := fun b ↦ if b then ⟨vpos, rfl⟩ else ⟨vneg, rfl⟩
        invFun := fun v ↦ decide (v.1.1 1 = 1)
        left_inv := fun b ↦ by cases b <;> decide
        right_inv := fun v ↦ by
          have hv1 : v.1.1 1 = 1 ∨ v.1.1 1 = -1 := by
            have hcop := (EisensteinSeries.mem_gammaSet_one v.1.1).mp v.1.2
            rw [v.2, isCoprime_zero_left] at hcop
            exact Int.isUnit_iff.mp hcop
          rcases hv1 with h | h
          · simp only [h, decide_true, ↓reduceIte]
            ext i; fin_cases i <;> simp [vpos, v.2, h]
          · simp only [h, show (-1 : ℤ) ≠ 1 by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
            ext i; fin_cases i <;> simp [vneg, v.2, h] }
    rw [← e0.tsum_eq, tsum_fintype, Fintype.sum_bool]
    have hp : poincareSummand vpos z = Complex.exp (2 * Real.pi * I * (z : ℂ)) := by
      dsimp only [poincareSummand, EisensteinSeries.eisSummand]
      have heis : ((vpos.1 0 : ℤ) : ℂ) * (z : ℂ) + (vpos.1 1 : ℤ) = 1 := by simp [vpos]
      rw [heis, one_zpow, one_mul]
      have hexp := exp_two_pi_I_smul_eq_of_bottom_row (γ₁ := liftSL vpos) (γ₂ := 1)
        (by simp [liftSL_bottom_zero, vpos]) (by simp [liftSL_bottom_one, vpos]) z
      simpa using hexp
    have hn : poincareSummand vneg z = Complex.exp (2 * Real.pi * I * (z : ℂ)) := by
      have hvneg_eq : vneg = ⟨-vpos.1, neg_mem_gammaSet_one vpos.2⟩ := by
        ext i; fin_cases i <;> simp [vpos, vneg]
      rw [hvneg_eq, poincareSummand_neg, hp]
    simp only [e0, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true, hp, hn]
    ring
  have hnz_split : (∑' v : {v : S // v.1 0 ≠ 0}, poincareSummand v.1 z) =
      2 * ∑' v : {v : S // 0 < v.1 0}, poincareSummand v.1 z := by
    have hsum_nz : Summable fun v : {v : S // v.1 0 ≠ 0} ↦ poincareSummand v.1 z :=
      hsum_all.subtype _
    have hsp := (hsum_nz.tsum_subtype_add_tsum_subtype_compl
      {v : {v : S // v.1 0 ≠ 0} | 0 < v.1.1 0}).symm
    let epos : {v : S // 0 < v.1 0} ≃
        {v : {v : S // v.1 0 ≠ 0} // v ∈ {v : {v : S // v.1 0 ≠ 0} | 0 < v.1.1 0}} :=
      { toFun := fun v ↦ ⟨⟨v.1, ne_of_gt v.2⟩, v.2⟩
        invFun := fun v ↦ ⟨v.1.1, v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eneg : {v : S // 0 < v.1 0} ≃
        {v : {v : S // v.1 0 ≠ 0} // v ∈ ({v : {v : S // v.1 0 ≠ 0} | 0 < v.1.1 0}ᶜ)} :=
      { toFun := fun v ↦ ⟨⟨⟨-v.1.1, neg_mem_gammaSet_one v.1.2⟩,
            by simp [ne_of_gt v.2]⟩,
            by change ¬ 0 < (-v.1.1) 0; simp; omega⟩
        invFun := fun v ↦ ⟨⟨-v.1.1.1, neg_mem_gammaSet_one v.1.1.2⟩, by
          have h1 : v.1.1.1 0 ≠ 0 := v.1.2
          have h2 : ¬ 0 < v.1.1.1 0 := v.2
          simp; omega⟩
        left_inv := fun v ↦ by ext i; simp
        right_inv := fun v ↦ by ext i; simp }
    rw [hsp, ← epos.tsum_eq, ← eneg.tsum_eq]
    have hneg_eq : (∑' v : {v : S // 0 < v.1 0}, poincareSummand (eneg v).1.1 z) =
        ∑' v : {v : S // 0 < v.1 0}, poincareSummand v.1 z :=
      tsum_congr fun v ↦ poincareSummand_neg v.1 z
    rw [hneg_eq]
    change (∑' v : {v : S // 0 < v.1 0}, poincareSummand v.1 z) +
      (∑' v : {v : S // 0 < v.1 0}, poincareSummand v.1 z) = _
    ring
  dsimp only [poincareRaw]
  rw [hsplit1, hzero_term, hnz_split, ← posGammaEquiv.tsum_eq (fun v ↦ poincareSummand v.1 z)]
  ring

private noncomputable def linePoint (x : ℝ) : ℍ := ⟨(x : ℂ) + I, by simp⟩

private lemma linePoint_mem_verticalStrip {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    linePoint x ∈ UpperHalfPlane.verticalStrip 1 1 := by
  refine ⟨?_, by simp [linePoint]⟩
  rw [show (linePoint x).re = x by simp [linePoint], abs_of_pos hx.1]
  exact hx.2

private lemma integral_exp_sub_mul_Ioc_one (n : ℕ) :
    (∫ x in Set.Ioc (0 : ℝ) 1,
      Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
        Complex.exp (2 * Real.pi * I * ((x : ℂ) + I))) =
      if n = 1 then 1 else 0 := by
  have hfun : (fun x : ℝ ↦
      Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
        Complex.exp (2 * Real.pi * I * ((x : ℂ) + I))) =
      fun x : ℝ ↦ Complex.exp (2 * Real.pi * ((n : ℂ) - 1)) *
        CircleMethod.stdExp (((1 - (n : ℤ) : ℤ) : ℝ) * x) := by
    ext x
    rw [← Complex.exp_add, CircleMethod.stdExp_def, ← Complex.exp_add]
    congr 1
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination 2 * (Real.pi : ℂ) * (1 - (n : ℂ)) * hI2
  rw [hfun, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
  have hint := CircleMethod.integral_stdExp_intCast_mul (1 - (n : ℤ))
  have harg : (fun x : ℝ ↦ CircleMethod.stdExp (((1 - (n : ℤ) : ℤ) : ℝ) * x)) =
      fun x : ℝ ↦ CircleMethod.stdExp ((1 - (n : ℤ) : ℤ) * x) := rfl
  rw [harg, hint]
  by_cases hn : n = 1
  · subst hn; simp
  · have hne : (1 - (n : ℤ)) ≠ 0 := by omega
    simp [hn, hne]

private lemma single_poincare_fiber_integral {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (u : (ZMod (k + 1))ˣ) :
    HasSum
      (fun m : ℤ ↦ ∫ x in Set.Ioc (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
          poincareSummand (posGammaEquiv ⟨k, u, m⟩).1 (linePoint x))
      (((2 * Real.pi * (n : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
        (ZMod.stdExpChar (k + 1)
          ((u⁻¹ : (ZMod (k + 1))ˣ) + (n : ZMod (k + 1)) * (u : ZMod (k + 1))) /
          ((k + 1 : ℕ) : ℂ)) *
        Complex.besselJ 11 ((4 * Real.pi * Real.sqrt (n : ℝ) / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
  let c : ℕ := k + 1
  let h : ℕ := (u : ZMod c).val
  let a : ℕ := ((u⁻¹ : (ZMod c)ˣ) : ZMod c).val
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have hdvd : (c : ℤ) ∣ (a : ℤ) * (h : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [a, h]
    simp [Units.inv_mul]
  let b_int : ℤ := ((a : ℤ) * (h : ℤ) - 1) / (c : ℤ)
  have hdet0 : (a : ℤ) * (h : ℤ) - b_int * (c : ℤ) = 1 := by
    have hmul : (c : ℤ) * b_int = (a : ℤ) * (h : ℤ) - 1 := Int.mul_ediv_cancel' hdvd
    linarith
  let g : ℝ → ℂ := fun y ↦
    Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((y : ℂ) + I)) *
      (((c : ℂ) * ((y : ℂ) + I) + (h : ℂ)) ^ (-(12 : ℤ)) *
        Complex.exp (2 * Real.pi * I * ((a : ℂ) / (c : ℂ) -
          1 / ((c : ℂ) * ((c : ℂ) * ((y : ℂ) + I) + (h : ℂ))))))
  have hshift : ∀ m : ℤ, ∀ x : ℝ,
      Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
        poincareSummand (posGammaEquiv ⟨k, u, m⟩).1 (linePoint x) = g (x + (m : ℝ)) := by
    intro m x
    let γm : SL(2, ℤ) :=
      ⟨!![(a : ℤ), (a : ℤ) * m + b_int; (c : ℤ), m * (c : ℤ) + (h : ℤ)], by
        rw [Matrix.det_fin_two_of]; linear_combination hdet0⟩
    have hγm_eq :
        Complex.exp (2 * Real.pi * I * ((liftSL (posGammaEquiv ⟨k, u, m⟩).1 • linePoint x : ℍ) :
          ℂ)) = Complex.exp (2 * Real.pi * I * ((γm • linePoint x : ℍ) : ℂ)) :=
      exp_two_pi_I_smul_eq_of_bottom_row
        (by simp [liftSL_bottom_zero, γm, posGammaEquiv, c])
        (by simp [liftSL_bottom_one, γm, posGammaEquiv, c, h]) (linePoint x)
    have hγm_val : ((γm • linePoint x : ℍ) : ℂ) =
        (a : ℂ) / (c : ℂ) -
          1 / ((c : ℂ) * ((c : ℂ) * (((x + (m : ℝ) : ℝ) : ℂ) + I) + (h : ℂ))) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [γm, eq_intCast, Complex.ofReal_intCast, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, linePoint, UpperHalfPlane.coe_mk]
      have hden_eq : ((c : ℤ) : ℂ) * ((x : ℂ) + I) + ((m * (c : ℤ) + (h : ℤ) : ℤ) : ℂ) =
          (c : ℂ) * (((x + (m : ℝ) : ℝ) : ℂ) + I) + (h : ℂ) := by push_cast; ring
      have hden_ne : (c : ℂ) * (((x + (m : ℝ) : ℝ) : ℂ) + I) + (h : ℂ) ≠ 0 := by
        rw [← hden_eq]
        have hd := UpperHalfPlane.denom_ne_zero γm (linePoint x)
        rw [ModularGroup.denom_apply] at hd
        simpa [γm, linePoint] using hd
      rw [hden_eq]
      apply mul_left_cancel₀ (mul_ne_zero hc_ne hden_ne)
      have h1 : (c : ℂ) * ((c : ℂ) * (((x + (m : ℝ) : ℝ) : ℂ) + I) + (h : ℂ)) *
          ((((a : ℤ) : ℂ) * ((x : ℂ) + I) + (((a : ℤ) * m + b_int : ℤ) : ℂ)) /
            ((c : ℂ) * (((x + (m : ℝ) : ℝ) : ℂ) + I) + (h : ℂ))) =
          (c : ℂ) * (((a : ℤ) : ℂ) * ((x : ℂ) + I) + (((a : ℤ) * m + b_int : ℤ) : ℂ)) := by
        rw [mul_assoc, mul_div_cancel₀ _ hden_ne]
      have h2 : (c : ℂ) * ((c : ℂ) * (((x + (m : ℝ) : ℝ) : ℂ) + I) + (h : ℂ)) *
          ((a : ℂ) / (c : ℂ) -
            1 / ((c : ℂ) * ((c : ℂ) * (((x + (m : ℝ) : ℝ) : ℂ) + I) + (h : ℂ)))) =
          ((c : ℂ) * (((x + (m : ℝ) : ℝ) : ℂ) + I) + (h : ℂ)) * (a : ℂ) - 1 := by
        rw [mul_sub, mul_one_div_cancel (mul_ne_zero hc_ne hden_ne), mul_comm (c : ℂ), mul_assoc,
          mul_div_cancel₀ _ hc_ne]
      rw [h1, h2]
      have hdetC : (a : ℂ) * (h : ℂ) - (b_int : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet0
      push_cast
      linear_combination -hdetC
    have hexp_n : Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) =
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * (((x + (m : ℝ) : ℝ) : ℂ) + I)) := by
      rw [show -2 * (Real.pi : ℂ) * I * (n : ℂ) * (((x + (m : ℝ) : ℝ) : ℂ) + I) =
          -2 * (Real.pi : ℂ) * I * (n : ℂ) * ((x : ℂ) + I) +
            ((-((n : ℤ) * m) : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have heis_eq : EisensteinSeries.eisSummand 12 (posGammaEquiv ⟨k, u, m⟩).1.1 (linePoint x) =
        ((c : ℂ) * (((x + (m : ℝ) : ℝ) : ℂ) + I) + (h : ℂ)) ^ (-(12 : ℤ)) := by
      simp only [EisensteinSeries.eisSummand, posGammaEquiv, Equiv.coe_fn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, linePoint, UpperHalfPlane.coe_mk]
      congr 1; push_cast [c, h]; ring
    dsimp only [poincareSummand, g]
    rw [heis_eq, hγm_eq, hγm_val, hexp_n]
  have hg_sub : ∀ t : ℝ, g (-t - (h : ℝ) / (c : ℝ)) =
      ((c : ℂ) ^ 12)⁻¹ *
        Complex.exp (2 * Real.pi * I * (((a : ℂ) + (n : ℂ) * (h : ℂ)) / (c : ℂ))) *
        (Complex.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) -
            ((2 * Real.pi / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)) /
          (1 + (t : ℂ) * I) ^ 12) := fun t ↦ by
    dsimp only [g]
    have hlin : (c : ℂ) * (((-t - (h : ℝ) / (c : ℝ) : ℝ) : ℂ) + I) + (h : ℂ) =
        (c : ℂ) * I * (1 + (t : ℂ) * I) := by
      push_cast
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      field_simp [hc_ne]
      linear_combination -(c : ℂ) * (t : ℂ) * hI2
    have hpow12 : ((c : ℂ) * I * (1 + (t : ℂ) * I)) ^ (-(12 : ℤ)) =
        ((c : ℂ) ^ 12)⁻¹ * ((1 + (t : ℂ) * I) ^ 12)⁻¹ := by
      rw [zpow_neg, show (12 : ℤ) = ((12 : ℕ) : ℤ) by rfl, zpow_natCast, mul_pow, mul_pow,
        show I ^ 12 = (I ^ 2) ^ 6 by ring, Complex.I_sq]
      norm_num
      rw [mul_comm]
    rw [hlin, hpow12]
    have hexp_comb :
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * (((-t - (h : ℝ) / (c : ℝ) : ℝ) : ℂ) + I)) *
          Complex.exp (2 * Real.pi * I * ((a : ℂ) / (c : ℂ) -
            1 / ((c : ℂ) * ((c : ℂ) * I * (1 + (t : ℂ) * I))))) =
        Complex.exp (2 * Real.pi * I * (((a : ℂ) + (n : ℂ) * (h : ℂ)) / (c : ℂ))) *
          Complex.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) -
            ((2 * Real.pi / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hden := one_add_mul_I_ne_zero t
      have h1 : 2 * (Real.pi : ℂ) * I *
          (1 / ((c : ℂ) * ((c : ℂ) * I * (1 + (t : ℂ) * I)))) =
          ((2 * Real.pi / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I) := by
        push_cast
        field_simp [hc_ne, hden, Complex.I_ne_zero]
      have h2 : -2 * (Real.pi : ℂ) * I * (n : ℂ) * (((-t - (h : ℝ) / (c : ℝ) : ℝ) : ℂ) + I) =
          2 * Real.pi * I * ((n : ℂ) * (h : ℂ) / (c : ℂ)) +
            ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) := by
        push_cast
        linear_combination -2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I_sq
      rw [h2, mul_sub, h1]
      ring
    calc Complex.exp (-2 * Real.pi * I * (n : ℂ) * (((-t - (h : ℝ) / (c : ℝ) : ℝ) : ℂ) + I)) *
          (((c : ℂ) ^ 12)⁻¹ * ((1 + (t : ℂ) * I) ^ 12)⁻¹ *
            Complex.exp (2 * Real.pi * I * ((a : ℂ) / (c : ℂ) -
              1 / ((c : ℂ) * ((c : ℂ) * I * (1 + (t : ℂ) * I))))))
        = ((c : ℂ) ^ 12)⁻¹ *
            (Complex.exp (-2 * Real.pi * I * (n : ℂ) *
                (((-t - (h : ℝ) / (c : ℝ) : ℝ) : ℂ) + I)) *
              Complex.exp (2 * Real.pi * I * ((a : ℂ) / (c : ℂ) -
                1 / ((c : ℂ) * ((c : ℂ) * I * (1 + (t : ℂ) * I)))))) *
            ((1 + (t : ℂ) * I) ^ 12)⁻¹ := by ring
      _ = ((c : ℂ) ^ 12)⁻¹ *
            Complex.exp (2 * Real.pi * I * (((a : ℂ) + (n : ℂ) * (h : ℂ)) / (c : ℂ))) *
            (Complex.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) -
                ((2 * Real.pi / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)) /
              (1 + (t : ℂ) * I) ^ 12) := by
          rw [hexp_comb, div_eq_mul_inv]; ring
  have hg_int : Integrable g := by
    have hsub_int : Integrable (fun t : ℝ ↦ g (-t - (h : ℝ) / (c : ℝ))) := by
      simp_rw [hg_sub]
      refine Integrable.const_mul ?_ _
      have hcont : Continuous (fun t : ℝ ↦
          Complex.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) -
              ((2 * Real.pi / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)) /
            (1 + (t : ℂ) * I) ^ 12) := by
        refine Continuous.div (Complex.continuous_exp.comp (Continuous.sub (by fun_prop)
          (Continuous.div continuous_const (by fun_prop) fun t ↦ one_add_mul_I_ne_zero t)))
          (by fun_prop) fun t ↦ pow_ne_zero 12 (one_add_mul_I_ne_zero t)
      refine (integrable_inv_one_add_sq.const_mul (Real.exp (2 * Real.pi * (n : ℝ)))).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [norm_div, Complex.norm_exp, div_eq_mul_inv, ← norm_inv]
      have hre : (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) -
          ((2 * Real.pi / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)).re ≤
          2 * Real.pi * (n : ℝ) := by
        rw [Complex.sub_re]
        have h1 : (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I)).re =
            2 * Real.pi * (n : ℝ) := by simp
        have h2 : 0 ≤ (((2 * Real.pi / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)).re := by
          rw [div_eq_mul_inv, show (1 + (t : ℂ) * I)⁻¹ =
              ((1 - (t : ℂ) * I) / (((1 + t ^ 2 : ℝ) : ℂ))) by
            have hden := one_add_mul_I_ne_zero t
            have hne : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast (by positivity : 1 + t ^ 2 ≠ 0)
            field_simp [hden, hne]
            push_cast; have hI2 := Complex.I_sq; linear_combination (t : ℂ) ^ 2 * hI2]
          have hre_div : (((2 * Real.pi / (c : ℝ) ^ 2 : ℝ) : ℂ) *
              ((1 - (t : ℂ) * I) / ((1 + t ^ 2 : ℝ) : ℂ))).re =
              (2 * Real.pi / (c : ℝ) ^ 2) / (1 + t ^ 2) := by
            rw [show ((2 * Real.pi / (c : ℝ) ^ 2 : ℝ) : ℂ) *
                ((1 - (t : ℂ) * I) / ((1 + t ^ 2 : ℝ) : ℂ)) =
                (((2 * Real.pi / (c : ℝ) ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) * (1 - (t : ℂ) * I) by
              push_cast; ring, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
            simp
          rw [hre_div]; positivity
        linarith
      have hinv12 := norm_inv_one_add_mul_I_pow_le (m := 12) (by omega) t
      rw [← inv_pow]
      exact mul_le_mul (Real.exp_le_exp.mpr hre) hinv12 (norm_nonneg _) (Real.exp_nonneg _)
    have hneg : Integrable (fun y : ℝ ↦ g (y - (h : ℝ) / (c : ℝ))) := by
      simpa [sub_eq_add_neg] using hsub_int.comp_neg
    simpa [sub_add_cancel] using hneg.comp_add_right ((h : ℝ) / (c : ℝ))
  have hcover : (⋃ m : ℤ, Set.Ioc (m : ℝ) ((m : ℝ) + 1)) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
    refine ⟨⌈y⌉ - 1, ?_, ?_⟩
    · have := Int.ceil_lt_add_one y; push_cast; linarith
    · have := Int.le_ceil y; push_cast; linarith
  have hdisj : Pairwise (Disjoint on fun m : ℤ ↦ Set.Ioc (m : ℝ) ((m : ℝ) + 1)) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy1 hy2
    simp only [Set.mem_Ioc] at hy1 hy2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith
    · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith
  have hiU := MeasureTheory.hasSum_integral_iUnion (f := g) (μ := volume)
    (fun _ ↦ measurableSet_Ioc) hdisj (by rw [hcover]; exact hg_int.integrableOn)
  rw [hcover, MeasureTheory.setIntegral_univ] at hiU
  have hpiece : ∀ m : ℤ,
      (∫ x in Set.Ioc (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
          poincareSummand (posGammaEquiv ⟨k, u, m⟩).1 (linePoint x)) =
      ∫ y in Set.Ioc (m : ℝ) ((m : ℝ) + 1), g y := fun m ↦ by
    simp_rw [hshift m]
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le (by linarith : (m : ℝ) ≤ (m : ℝ) + 1),
      intervalIntegral.integral_comp_add_right]
    simp only [zero_add, add_comm (1 : ℝ)]
  simp_rw [hpiece]
  have heval : ∫ y : ℝ, g y =
      ((2 * Real.pi * (n : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
        (ZMod.stdExpChar c ((u⁻¹ : (ZMod c)ˣ) + (n : ZMod c) * (u : ZMod c)) / (c : ℂ)) *
        Complex.besselJ 11 ((4 * Real.pi * Real.sqrt (n : ℝ) / (c : ℝ) : ℝ) : ℂ) := by
    have hchg : ∫ y : ℝ, g y = ∫ t : ℝ, g (-t - (h : ℝ) / (c : ℝ)) := by
      have h1 : ∫ y : ℝ, g y = ∫ y : ℝ, g (y - (h : ℝ) / (c : ℝ)) :=
        (MeasureTheory.integral_sub_right_eq_self g ((h : ℝ) / (c : ℝ))).symm
      rw [h1, ← MeasureTheory.integral_neg_eq_self (fun y : ℝ ↦ g (y - (h : ℝ) / (c : ℝ)))]
    rw [hchg]
    simp_rw [hg_sub]
    rw [integral_const_mul]
    have hA : (0 : ℝ) < 2 * Real.pi * (n : ℝ) := by positivity
    have hB : (0 : ℝ) < 2 * Real.pi / (c : ℝ) ^ 2 := by positivity
    rw [integral_exp_sub_inv_div_one_add_mul_I_pow (m := 12) (by omega) hA hB]
    have hAB : (2 * Real.pi * (n : ℝ)) / (2 * Real.pi / (c : ℝ) ^ 2) = (n : ℝ) * (c : ℝ) ^ 2 := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [hpi, hc_pos.ne']
    have harg : 2 * Real.sqrt ((2 * Real.pi * (n : ℝ)) * (2 * Real.pi / (c : ℝ) ^ 2)) =
        4 * Real.pi * Real.sqrt (n : ℝ) / (c : ℝ) := by
      rw [show (2 * Real.pi * (n : ℝ)) * (2 * Real.pi / (c : ℝ) ^ 2) =
          (2 * Real.pi / (c : ℝ)) ^ 2 * (n : ℝ) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    have hrpow : ((n : ℝ) * (c : ℝ) ^ 2) ^ ((11 : ℝ) / 2) =
        (n : ℝ) ^ ((11 : ℝ) / 2) * (c : ℝ) ^ 11 := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (c : ℝ) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    have h11 : (((12 - 1 : ℕ) : ℝ)) = (11 : ℝ) := by norm_num
    have h11C : (((12 - 1 : ℕ) : ℂ)) = (11 : ℂ) := by norm_num
    rw [hAB, harg, h11, h11C, hrpow]
    have hchar : Complex.exp (2 * Real.pi * I * (((a : ℂ) + (n : ℂ) * (h : ℂ)) / (c : ℂ))) =
        ZMod.stdExpChar c ((u⁻¹ : (ZMod c)ˣ) + (n : ZMod c) * (u : ZMod c)) := by
      have hcast : ((u⁻¹ : (ZMod c)ˣ) : ZMod c) + (n : ZMod c) * (u : ZMod c) =
          ((a + n * h : ℕ) : ZMod c) := by
        push_cast [a, h]; simp
      rw [hcast, ZMod.stdExpChar_natCast, CircleMethod.stdExp_def]
      congr 1; push_cast; ring
    rw [hchar]
    push_cast
    field_simp [hc_ne]
  rwa [heval] at hiU

private lemma hasSum_petersson_of_poincareTwelve {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun c : ℕ ↦
        ((2 * Real.pi * (n : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
          (Int.kloostermanSum 1 (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
          Complex.besselJ 11 ((4 * Real.pi * Real.sqrt (n : ℝ) / ((c + 1 : ℕ) : ℝ) : ℝ) : ℂ))
      ((UpperHalfPlane.qExpansion 1 poincareTwelve).coeff n - if n = 1 then 1 else 0) := by
  have hper : Periodic ((poincareTwelve : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex poincareTwelve one_mem_strictPeriods_SL
  have hq := UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral (f := (poincareTwelve : ℍ → ℂ))
    one_pos hper poincareTwelve.holo' (ModularFormClass.bdd_at_infty poincareTwelve) n one_pos
  simp only [Complex.ofReal_one, one_div, inv_one, one_mul] at hq
  rw [intervalIntegral.integral_of_le zero_le_one] at hq
  have hint_eq : (UpperHalfPlane.qExpansion 1 poincareTwelve).coeff n =
      ∫ x in Set.Ioc (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
          poincareRaw (linePoint x) := by
    rw [hq]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    change (Function.Periodic.qParam 1 ((x : ℂ) + (UpperHalfPlane.I : ℂ)) ^ n)⁻¹ *
      poincareRaw (linePoint x) = _
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one,
      ← Complex.exp_nat_mul, ← Complex.exp_neg, linePoint, UpperHalfPlane.coe_I]
    congr 2; ring
  let F : (Σ k : ℕ, (ZMod (k + 1))ˣ × ℤ) → ℝ → ℂ := fun p x ↦
    Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
      poincareSummand (posGammaEquiv p).1 (linePoint x)
  let r1 : ℝ := EisensteinSeries.r ⟨⟨1, 1⟩, one_pos⟩ ^ (-(12 : ℝ))
  have hbound_x : ∀ p, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      ‖F p x‖ ≤ Real.exp (2 * Real.pi * (n : ℝ)) *
        (r1 * ‖(posGammaEquiv p).1.1‖ ^ (-(12 : ℝ))) := by
    intro p x hx
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * I * (n : ℂ) * ((x : ℂ) + I)).re = 2 * Real.pi * (n : ℝ) := by
      have : -2 * (Real.pi : ℂ) * I * (n : ℂ) * ((x : ℂ) + I) =
          ((-2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (I * ((x : ℂ) + I)) := by push_cast; ring
      rw [this, Complex.mul_re]; simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    refine (norm_poincareSummand_le _ _).trans ?_
    have hb := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 12) (by norm_num)
      (posGammaEquiv p).1.1 one_pos (linePoint_mem_verticalStrip hx)
    simpa only [EisensteinSeries.eisSummand, one_div, ← zpow_neg, norm_zpow, ← Real.rpow_intCast,
      Int.cast_neg, Int.cast_ofNat, r1] using hb
  have hF_int : ∀ p, IntegrableOn (F p) (Set.Ioc (0 : ℝ) 1) := fun p ↦ by
    have hcont : Continuous (F p) := by
      have h1 : Continuous (fun x : ℝ ↦
          Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I))) := by fun_prop
      have h2 : Continuous (fun x : ℝ ↦ poincareSummand (posGammaEquiv p).1 (linePoint x)) := by
        have hd := poincareSummand_extension_differentiableOn (posGammaEquiv p).1
        have hc := hd.continuousOn.comp_continuous (f := fun x : ℝ ↦ ((x : ℂ) + I)) (by fun_prop)
          (fun x ↦ by simp)
        refine hc.congr fun x ↦ ?_
        simpa [linePoint] using UpperHalfPlane.comp_ofComplex
          (poincareSummand (posGammaEquiv p).1) (linePoint x)
      exact h1.mul h2
    exact hcont.integrableOn_Ioc
  have hsumm_norm_int : Summable fun p ↦ ∫ x in Set.Ioc (0 : ℝ) 1, ‖F p x‖ := by
    have hsumm_v : Summable fun p : Σ k : ℕ, (ZMod (k + 1))ˣ × ℤ ↦
        Real.exp (2 * Real.pi * (n : ℝ)) * (r1 * ‖(posGammaEquiv p).1.1‖ ^ (-(12 : ℝ))) := by
      have hk' : (2 : ℝ) < (12 : ℝ) := by norm_num
      have h1 : Summable fun v : {v : EisensteinSeries.gammaSet 1 1 0 // 0 < v.1 0} ↦
          ‖v.1.1‖ ^ (-(12 : ℝ)) :=
        ((EisensteinSeries.summable_one_div_norm_rpow hk').subtype _).subtype _
      exact ((posGammaEquiv.summable_iff.mpr h1).mul_left r1).mul_left _
    refine hsumm_v.of_nonneg_of_le (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    calc ∫ x in Set.Ioc (0 : ℝ) 1, ‖F p x‖
        ≤ ∫ _x in Set.Ioc (0 : ℝ) 1,
            Real.exp (2 * Real.pi * (n : ℝ)) * (r1 * ‖(posGammaEquiv p).1.1‖ ^ (-(12 : ℝ))) :=
          MeasureTheory.setIntegral_mono_on (hF_int p).norm continuous_const.integrableOn_Ioc
            measurableSet_Ioc (hbound_x p)
      _ = Real.exp (2 * Real.pi * (n : ℝ)) * (r1 * ‖(posGammaEquiv p).1.1‖ ^ (-(12 : ℝ))) := by
          simp
  have hsum_F := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsumm_norm_int
  have hval_tsum : (∫ x in Set.Ioc (0 : ℝ) 1, ∑' p, F p x) =
      (UpperHalfPlane.qExpansion 1 poincareTwelve).coeff n - if n = 1 then 1 else 0 := by
    rw [hint_eq]
    have hpt : ∀ x : ℝ,
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) * poincareRaw (linePoint x) =
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
          Complex.exp (2 * Real.pi * I * ((x : ℂ) + I)) + ∑' p, F p x := fun x ↦ by
      rw [poincareRaw_eq_exp_add_pos_tsum (linePoint x), mul_add, ← tsum_mul_left]
      rfl
    simp_rw [hpt]
    have h1int : IntegrableOn (fun x : ℝ ↦
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
          Complex.exp (2 * Real.pi * I * ((x : ℂ) + I))) (Set.Ioc (0 : ℝ) 1) :=
      (by fun_prop : Continuous _).integrableOn_Ioc
    have h2int : IntegrableOn (fun x : ℝ ↦ ∑' p, F p x) (Set.Ioc (0 : ℝ) 1) := by
      have hcont : Continuous (fun x : ℝ ↦
          Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) * poincareRaw (linePoint x) -
          Complex.exp (-2 * Real.pi * I * (n : ℂ) * ((x : ℂ) + I)) *
            Complex.exp (2 * Real.pi * I * ((x : ℂ) + I))) := by
        have hp_cont : Continuous (fun x : ℝ ↦ poincareRaw (linePoint x)) := by
          have h1 : Continuous poincareRaw := poincareRaw_mdifferentiable.continuous
          have h2 : Continuous linePoint :=
            continuous_induced_rng.mpr (by change Continuous (fun x : ℝ ↦ (x : ℂ) + I); fun_prop)
          exact h1.comp h2
        exact ((by fun_prop : Continuous _).mul hp_cont).sub (by fun_prop)
      refine hcont.integrableOn_Ioc.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
      dsimp only
      rw [hpt x]; ring
    rw [MeasureTheory.integral_add h1int h2int, integral_exp_sub_mul_Ioc_one n]
    ring
  rw [hval_tsum] at hsum_F
  refine hsum_F.sigma fun k ↦ ?_
  have hfiber : ∀ u : (ZMod (k + 1))ˣ,
      HasSum (fun m : ℤ ↦ ∫ x in Set.Ioc (0 : ℝ) 1, F ⟨k, u, m⟩ x)
        (((2 * Real.pi * (n : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
          (ZMod.stdExpChar (k + 1)
            ((u⁻¹ : (ZMod (k + 1))ˣ) + (n : ZMod (k + 1)) * (u : ZMod (k + 1))) /
              ((k + 1 : ℕ) : ℂ)) *
          Complex.besselJ 11 ((4 * Real.pi * Real.sqrt (n : ℝ) / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) :=
    fun u ↦ single_poincare_fiber_integral hn k u
  have hprod : HasSum (fun q : (ZMod (k + 1))ˣ × ℤ ↦ ∫ x in Set.Ioc (0 : ℝ) 1, F ⟨k, q⟩ x)
      (∑ u : (ZMod (k + 1))ˣ,
        ((2 * Real.pi * (n : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
          (ZMod.stdExpChar (k + 1)
            ((u⁻¹ : (ZMod (k + 1))ˣ) + (n : ZMod (k + 1)) * (u : ZMod (k + 1))) /
              ((k + 1 : ℕ) : ℂ)) *
          Complex.besselJ 11 ((4 * Real.pi * Real.sqrt (n : ℝ) / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
    have hsumm_q : Summable fun q : (ZMod (k + 1))ˣ × ℤ ↦
        ∫ x in Set.Ioc (0 : ℝ) 1, F ⟨k, q⟩ x :=
      hsum_F.summable.comp_injective (sigma_mk_injective (i := k))
    have hsum_q := hsumm_q.hasSum
    have htot := hsum_q.prod_fiberwise hfiber
    rwa [htot.unique (hasSum_fintype _)] at hsum_q
  convert hprod using 1
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
  congr 2; congr 1
  rw [Int.kloostermanSum_eq_sum]
  simp only [Int.cast_one, one_mul, Int.cast_natCast]
  exact (Fintype.sum_equiv (Equiv.inv (ZMod (k + 1))ˣ)
    (fun u ↦ ZMod.stdExpChar (k + 1)
      ((u⁻¹ : (ZMod (k + 1))ˣ) + (n : ZMod (k + 1)) * (u : ZMod (k + 1))))
    (fun v ↦ ZMod.stdExpChar (k + 1)
      ((v : ZMod (k + 1)) + (n : ZMod (k + 1)) * ((v⁻¹ : (ZMod (k + 1))ˣ) : ZMod (k + 1))))
    fun u ↦ by simp).symm

/-! ### 3. Reality and Positivity of `β` -/

private lemma besselJ_nat_real_hasSum (m : ℕ) (x : ℝ) :
    HasSum
      (fun j : ℕ ↦
        (((-1 : ℝ) ^ j * (x / 2) ^ (2 * j + m) /
          ((j.factorial : ℝ) * ((j + m).factorial : ℝ)) : ℝ) : ℂ))
      (Complex.besselJ (m : ℂ) (x : ℂ)) := by
  have hcard : (0 : Multiset ℂ).card ≤ ({((m : ℂ) + 1)} : Multiset ℂ).card := by simp
  have h := (Complex.hasSum_regularizedHGFun hcard (-((x : ℂ) / 2) ^ 2)).mul_left
    (((x : ℂ) / 2) ^ (m : ℂ))
  change HasSum _ (Complex.besselJ (m : ℂ) (x : ℂ)) at h
  refine h.congr_fun fun j ↦ ?_
  rw [Complex.cpow_natCast, Complex.regularizedHGFunCoeff_zero_singleton]
  have hgam : Complex.Gamma ((m : ℂ) + 1 + (j : ℂ)) = (((j + m).factorial : ℕ) : ℂ) := by
    rw [show (m : ℂ) + 1 + (j : ℂ) = (((j + m : ℕ) : ℂ) + 1) by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  rw [hgam, show (-((x : ℂ) / 2) ^ 2) ^ j = (-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ (2 * j) by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]]
  push_cast
  rw [pow_add ((x : ℂ) / 2) (2 * j) m]
  have h1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have h2 : ((j + m).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (j + m)).ne'
  field_simp [h1, h2]

private lemma besselJ_nat_im_eq_zero (m : ℕ) (x : ℝ) :
    (Complex.besselJ (m : ℂ) (x : ℂ)).im = 0 := by
  have h := Complex.imCLM.hasSum (besselJ_nat_real_hasSum m x)
  simpa using h.unique hasSum_zero

private lemma besselJ_nat_re_hasSum (m : ℕ) (x : ℝ) :
    HasSum
      (fun j : ℕ ↦
        (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + m) /
          ((j.factorial : ℝ) * ((j + m).factorial : ℝ)))
      (Complex.besselJ (m : ℂ) (x : ℂ)).re :=
  (Complex.reCLM.hasSum (besselJ_nat_real_hasSum m x)).congr_fun fun j ↦ by
    rw [Complex.reCLM_apply, Complex.ofReal_re]

private lemma nonneg_of_hasSum_even_add_odd {f : ℕ → ℝ} {S : ℝ} (hS : HasSum f S)
    (hpair : ∀ k : ℕ, 0 ≤ f (2 * k) + f (2 * k + 1)) : 0 ≤ S := by
  have hmono : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have htend : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (2 * N), f i) atTop (nhds S) :=
    hS.tendsto_sum_nat.comp hmono
  refine ge_of_tendsto' htend fun N ↦ ?_
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, add_assoc]
    exact add_nonneg ih (hpair N)

private lemma besselJ_eleven_term_antitone {y : ℝ} (hy : 0 ≤ y) {j : ℕ}
    (hsq : y ^ 2 ≤ ((j + 1 : ℕ) : ℝ) * ((j + 12 : ℕ) : ℝ)) :
    y ^ (2 * (j + 1) + 11) / (((j + 1).factorial : ℝ) * (((j + 1) + 11).factorial : ℝ)) ≤
      y ^ (2 * j + 11) / ((j.factorial : ℝ) * ((j + 11).factorial : ℝ)) := by
  have hfac1 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hfac2 : (((j + 1) + 11).factorial : ℝ) =
      ((j + 12 : ℕ) : ℝ) * ((j + 11).factorial : ℝ) := by
    rw [show j + 1 + 11 = (j + 11) + 1 by omega, Nat.factorial_succ]; push_cast; rfl
  have hpow : y ^ (2 * (j + 1) + 11) = y ^ (2 * j + 11) * y ^ 2 := by
    rw [show 2 * (j + 1) + 11 = 2 * j + 11 + 2 by omega, pow_add]
  rw [hfac1, hfac2, hpow]
  have hd2 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * ((j + 12 : ℕ) : ℝ) := by positivity
  rw [show ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) *
      (((j + 12 : ℕ) : ℝ) * ((j + 11).factorial : ℝ)) =
      ((j.factorial : ℝ) * ((j + 11).factorial : ℝ)) *
        (((j + 1 : ℕ) : ℝ) * ((j + 12 : ℕ) : ℝ)) by ring,
    div_mul_eq_div_div, div_le_iff₀ hd2]
  calc y ^ (2 * j + 11) * y ^ 2 / ((j.factorial : ℝ) * ((j + 11).factorial : ℝ))
      = y ^ (2 * j + 11) / ((j.factorial : ℝ) * ((j + 11).factorial : ℝ)) * y ^ 2 := by ring
    _ ≤ y ^ (2 * j + 11) / ((j.factorial : ℝ) * ((j + 11).factorial : ℝ)) *
          (((j + 1 : ℕ) : ℝ) * ((j + 12 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

private lemma besselJ_eleven_re_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * Real.pi) :
    0 ≤ (Complex.besselJ 11 (x : ℂ)).re ∧
      (Complex.besselJ 11 (x : ℂ)).re ≤ (x / 2) ^ 11 / ((11 : ℕ).factorial : ℝ) := by
  let a : ℕ → ℝ := fun j ↦ (x / 2) ^ (2 * j + 11) / ((j.factorial : ℝ) * ((j + 11).factorial : ℝ))
  have hS : HasSum (fun j ↦ (-1 : ℝ) ^ j * a j) (Complex.besselJ 11 (x : ℂ)).re := by
    have h := besselJ_nat_re_hasSum 11 x
    simpa only [Nat.cast_ofNat, a, mul_div_assoc] using h
  have hanti : ∀ j : ℕ, a (j + 1) ≤ a j := fun j ↦ by
    have hxsq : (x / 2) ^ 2 ≤ 12 := by
      have hpi := Real.pi_lt_d2
      have hx2 : x / 2 ≤ 3.15 := by linarith
      nlinarith
    have hden : (12 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((j + 12 : ℕ) : ℝ) := by
      have : (12 : ℕ) ≤ (j + 1) * (j + 12) := by nlinarith
      exact_mod_cast this
    exact besselJ_eleven_term_antitone (by positivity) (hxsq.trans hden)
  constructor
  · refine nonneg_of_hasSum_even_add_odd hS fun k ↦ ?_
    simp only [Even.neg_one_pow (even_two_mul k), one_mul,
      Odd.neg_one_pow ⟨k, rfl⟩, neg_mul, ← sub_eq_add_neg]
    linarith [hanti (2 * k)]
  · have hshift : HasSum (fun j : ℕ ↦ -((-1 : ℝ) ^ (j + 1) * a (j + 1)))
        (-((Complex.besselJ 11 (x : ℂ)).re - a 0)) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr hS
      simp only [Finset.sum_range_one, pow_zero, one_mul] at h1
      exact h1.neg
    have hnn := nonneg_of_hasSum_even_add_odd hshift fun k ↦ ?_
    · have ha0 : a 0 = (x / 2) ^ 11 / ((11 : ℕ).factorial : ℝ) := by simp [a]
      linarith
    · have h2 : a (2 * (k + 1)) ≤ a (2 * k + 1) := by
        simpa [show 2 * (k + 1) = (2 * k + 1) + 1 by omega] using hanti (2 * k + 1)
      simp only [Odd.neg_one_pow ⟨k, rfl⟩, neg_mul, one_mul, neg_neg,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Even.neg_one_pow (even_two_mul (k + 1))]
      linarith

private lemma besselJ_eleven_four_pi_pos :
    0 < (Complex.besselJ 11 ((4 * Real.pi : ℝ) : ℂ)).re := by
  let a : ℕ → ℝ := fun j ↦
    (2 * Real.pi) ^ (2 * j + 11) / ((j.factorial : ℝ) * ((j + 11).factorial : ℝ))
  have hS : HasSum (fun j ↦ (-1 : ℝ) ^ j * a j)
      (Complex.besselJ 11 ((4 * Real.pi : ℝ) : ℂ)).re := by
    have h := besselJ_nat_re_hasSum 11 (4 * Real.pi)
    have hhalf : (4 * Real.pi : ℝ) / 2 = 2 * Real.pi := by ring
    simpa only [Nat.cast_ofNat, a, hhalf, mul_div_assoc] using h
  have htail : 0 ≤ (Complex.besselJ 11 ((4 * Real.pi : ℝ) : ℂ)).re -
      ∑ j ∈ Finset.range 10, (-1 : ℝ) ^ j * a j := by
    have h1 := (hasSum_nat_add_iff' 10).mpr hS
    refine nonneg_of_hasSum_even_add_odd h1 fun k ↦ ?_
    have hev : Even (2 * k + 10) := ⟨k + 5, by omega⟩
    have hodd : Odd (2 * k + 1 + 10) := ⟨k + 5, by omega⟩
    simp only [hev.neg_one_pow, one_mul, hodd.neg_one_pow, neg_mul, ← sub_eq_add_neg]
    have hanti : a (2 * k + 1 + 10) ≤ a (2 * k + 10) := by
      have hj : 2 * k + 1 + 10 = (2 * k + 10) + 1 := by omega
      rw [hj]
      have hsq : (2 * Real.pi) ^ 2 ≤ 40 := by
        have hpi := Real.pi_lt_d2
        nlinarith [Real.pi_pos]
      have hden : (40 : ℝ) ≤ (((2 * k + 10) + 1 : ℕ) : ℝ) * (((2 * k + 10) + 12 : ℕ) : ℝ) := by
        have : (40 : ℕ) ≤ ((2 * k + 10) + 1) * ((2 * k + 10) + 12) := by nlinarith
        exact_mod_cast this
      exact besselJ_eleven_term_antitone (by positivity) (hsq.trans hden)
    linarith
  have hpref : 0 < ∑ j ∈ Finset.range 10, (-1 : ℝ) ^ j * a j := by
    let z : ℝ := (2 * Real.pi) ^ 2
    have hz_lo : (3947 / 100 : ℝ) ≤ z := by
      have hpi := Real.pi_gt_d4
      dsimp only [z]; nlinarith
    have hz_hi : z ≤ (3948 / 100 : ℝ) := by
      have hpi := Real.pi_lt_d4
      dsimp only [z]; nlinarith [Real.pi_pos]
    have hfac_out : ∑ j ∈ Finset.range 10, (-1 : ℝ) ^ j * a j =
        (2 * Real.pi) ^ 11 *
          ∑ j ∈ Finset.range 10,
            (-1 : ℝ) ^ j * z ^ j / ((j.factorial : ℝ) * ((j + 11).factorial : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [a, z]
      rw [pow_add, pow_mul]
      ring
    rw [hfac_out]
    refine mul_pos (by positivity) ?_
    have hev : ∀ j : ℕ, (3947 / 100 : ℝ) ^ j ≤ z ^ j :=
      fun j ↦ pow_le_pow_left₀ (by norm_num) hz_lo j
    have hodd : ∀ j : ℕ, z ^ j ≤ (3948 / 100 : ℝ) ^ j :=
      fun j ↦ pow_le_pow_left₀ (by positivity) hz_hi j
    have hsum10 :
        (∑ j ∈ Finset.range 10,
          (-1 : ℝ) ^ j * z ^ j / ((j.factorial : ℝ) * ((j + 11).factorial : ℝ))) ≥
        (3947 / 100 : ℝ) ^ 0 / (((0 : ℕ).factorial : ℝ) * ((11 : ℕ).factorial : ℝ)) -
        (3948 / 100 : ℝ) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((12 : ℕ).factorial : ℝ)) +
        (3947 / 100 : ℝ) ^ 2 / (((2 : ℕ).factorial : ℝ) * ((13 : ℕ).factorial : ℝ)) -
        (3948 / 100 : ℝ) ^ 3 / (((3 : ℕ).factorial : ℝ) * ((14 : ℕ).factorial : ℝ)) +
        (3947 / 100 : ℝ) ^ 4 / (((4 : ℕ).factorial : ℝ) * ((15 : ℕ).factorial : ℝ)) -
        (3948 / 100 : ℝ) ^ 5 / (((5 : ℕ).factorial : ℝ) * ((16 : ℕ).factorial : ℝ)) +
        (3947 / 100 : ℝ) ^ 6 / (((6 : ℕ).factorial : ℝ) * ((17 : ℕ).factorial : ℝ)) -
        (3948 / 100 : ℝ) ^ 7 / (((7 : ℕ).factorial : ℝ) * ((18 : ℕ).factorial : ℝ)) +
        (3947 / 100 : ℝ) ^ 8 / (((8 : ℕ).factorial : ℝ) * ((19 : ℕ).factorial : ℝ)) -
        (3948 / 100 : ℝ) ^ 9 / (((9 : ℕ).factorial : ℝ) * ((20 : ℕ).factorial : ℝ)) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h0 := div_le_div_of_nonneg_right (hev 0)
        (by positivity : (0 : ℝ) ≤ ((0 : ℕ).factorial : ℝ) * ((11 : ℕ).factorial : ℝ))
      have h1 := div_le_div_of_nonneg_right (hodd 1)
        (by positivity : (0 : ℝ) ≤ ((1 : ℕ).factorial : ℝ) * ((12 : ℕ).factorial : ℝ))
      have h2 := div_le_div_of_nonneg_right (hev 2)
        (by positivity : (0 : ℝ) ≤ ((2 : ℕ).factorial : ℝ) * ((13 : ℕ).factorial : ℝ))
      have h3 := div_le_div_of_nonneg_right (hodd 3)
        (by positivity : (0 : ℝ) ≤ ((3 : ℕ).factorial : ℝ) * ((14 : ℕ).factorial : ℝ))
      have h4 := div_le_div_of_nonneg_right (hev 4)
        (by positivity : (0 : ℝ) ≤ ((4 : ℕ).factorial : ℝ) * ((15 : ℕ).factorial : ℝ))
      have h5 := div_le_div_of_nonneg_right (hodd 5)
        (by positivity : (0 : ℝ) ≤ ((5 : ℕ).factorial : ℝ) * ((16 : ℕ).factorial : ℝ))
      have h6 := div_le_div_of_nonneg_right (hev 6)
        (by positivity : (0 : ℝ) ≤ ((6 : ℕ).factorial : ℝ) * ((17 : ℕ).factorial : ℝ))
      have h7 := div_le_div_of_nonneg_right (hodd 7)
        (by positivity : (0 : ℝ) ≤ ((7 : ℕ).factorial : ℝ) * ((18 : ℕ).factorial : ℝ))
      have h8 := div_le_div_of_nonneg_right (hev 8)
        (by positivity : (0 : ℝ) ≤ ((8 : ℕ).factorial : ℝ) * ((19 : ℕ).factorial : ℝ))
      have h9 := div_le_div_of_nonneg_right (hodd 9)
        (by positivity : (0 : ℝ) ≤ ((9 : ℕ).factorial : ℝ) * ((20 : ℕ).factorial : ℝ))
      norm_num
      linarith
    have hnum : (0 : ℝ) <
        (3947 / 100 : ℝ) ^ 0 / (((0 : ℕ).factorial : ℝ) * ((11 : ℕ).factorial : ℝ)) -
        (3948 / 100 : ℝ) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((12 : ℕ).factorial : ℝ)) +
        (3947 / 100 : ℝ) ^ 2 / (((2 : ℕ).factorial : ℝ) * ((13 : ℕ).factorial : ℝ)) -
        (3948 / 100 : ℝ) ^ 3 / (((3 : ℕ).factorial : ℝ) * ((14 : ℕ).factorial : ℝ)) +
        (3947 / 100 : ℝ) ^ 4 / (((4 : ℕ).factorial : ℝ) * ((15 : ℕ).factorial : ℝ)) -
        (3948 / 100 : ℝ) ^ 5 / (((5 : ℕ).factorial : ℝ) * ((16 : ℕ).factorial : ℝ)) +
        (3947 / 100 : ℝ) ^ 6 / (((6 : ℕ).factorial : ℝ) * ((17 : ℕ).factorial : ℝ)) -
        (3948 / 100 : ℝ) ^ 7 / (((7 : ℕ).factorial : ℝ) * ((18 : ℕ).factorial : ℝ)) +
        (3947 / 100 : ℝ) ^ 8 / (((8 : ℕ).factorial : ℝ) * ((19 : ℕ).factorial : ℝ)) -
        (3948 / 100 : ℝ) ^ 9 / (((9 : ℕ).factorial : ℝ) * ((20 : ℕ).factorial : ℝ)) := by
      norm_num [Nat.factorial]
    linarith
  linarith

private lemma petersson_term_one_im_zero (c : ℕ) :
    (((2 * Real.pi * ((1 : ℕ) : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
      (Int.kloostermanSum 1 ((1 : ℕ) : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
      Complex.besselJ 11
        ((4 * Real.pi * Real.sqrt ((1 : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) : ℝ) : ℂ)).im = 0 := by
  have hkl : (Int.kloostermanSum 1 ((1 : ℕ) : ℤ) (c + 1)).im = 0 :=
    Complex.conj_eq_iff_im.mp (Int.star_kloostermanSum 1 1 (c + 1))
  have hbes : (Complex.besselJ 11
      ((4 * Real.pi * Real.sqrt ((1 : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) : ℝ) : ℂ)).im = 0 := by
    simpa only [Nat.cast_ofNat] using besselJ_nat_im_eq_zero 11 _
  have hkl_div : (Int.kloostermanSum 1 ((1 : ℕ) : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)).im = 0 := by
    rw [div_eq_mul_inv, show (((c + 1 : ℕ) : ℂ))⁻¹ = ((((c + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) by
      push_cast; rfl, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hkl]
    ring
  rw [Complex.mul_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hkl_div, hbes]
  ring

private lemma hasSum_inv_succ_mul_succ :
    HasSum (fun c : ℕ ↦ (1 : ℝ) / (((c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have htel : ∀ N : ℕ,
      (∑ c ∈ Finset.range N, (1 : ℝ) / (((c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ))) =
        1 - 1 / ((N + 1 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [h1, h2]
      ring
  simp_rw [htel]
  have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun N ↦ by push_cast; rfl)
  simpa using hlim

/-- **Petersson's Kloosterman–Bessel expansion for `τ(n)`**: there exists `β > 0` with
`HasSum (peterssonTauTerm 1) (β - 1)` and, for all `n ≥ 2`,
`HasSum (fun c ↦ peterssonTauTerm n c / β) (τ(n))`. -/
public theorem petersson_tau_expansion :
    ∃ β : ℝ, 0 < β ∧
      HasSum (fun c : ℕ ↦
        ((2 * Real.pi * ((1 : ℕ) : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
          (Int.kloostermanSum 1 ((1 : ℕ) : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
          Complex.besselJ 11
            ((4 * Real.pi * Real.sqrt ((1 : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) : ℝ) : ℂ))
        ((β : ℂ) - 1) ∧
      ∀ {n : ℕ}, 2 ≤ n →
        HasSum (fun c : ℕ ↦
          (((2 * Real.pi * (n : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
            (Int.kloostermanSum 1 (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
            Complex.besselJ 11
              ((4 * Real.pi * Real.sqrt (n : ℝ) / ((c + 1 : ℕ) : ℝ) : ℝ) : ℂ)) / (β : ℂ))
          ((UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff n) := by
  obtain ⟨βC, hβC⟩ := exists_beta_poincareTwelve
  have hcoeff : ∀ n : ℕ,
      (UpperHalfPlane.qExpansion 1 poincareTwelve).coeff n =
        βC * (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff n := fun n ↦ by
    have hsmul := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL βC
      CuspForm.discriminant
    rw [hβC, show (⇑(βC • CuspForm.discriminant) : ℍ → ℂ) = βC • ⇑CuspForm.discriminant from rfl,
      hsmul, PowerSeries.coeff_smul, smul_eq_mul, CuspForm.coe_discriminant]
  have h1 := hasSum_petersson_of_poincareTwelve (n := 1) le_rfl
  simp only [↓reduceIte, hcoeff 1, _root_.ModularForm.discriminant_qExpansion_coeff_one,
    mul_one] at h1
  have hβC_im : βC.im = 0 := by
    have him := Complex.imCLM.hasSum h1
    simp only [Complex.imCLM_apply, petersson_term_one_im_zero, Complex.sub_im, Complex.one_im,
      sub_zero] at him
    exact him.unique hasSum_zero
  let β : ℝ := βC.re
  have hβ_eq : (β : ℂ) = βC := Complex.ext rfl hβC_im.symm
  rw [← hβ_eq] at h1
  have hβ_pos : 0 < β := by
    have hre := Complex.reCLM.hasSum h1
    simp only [Complex.reCLM_apply, Complex.sub_re, Complex.ofReal_re, Complex.one_re] at hre
    have hshift := (hasSum_nat_add_iff' 1).mpr hre
    simp only [Finset.sum_range_one] at hshift
    have h0_pos : 0 < (((2 * Real.pi * ((1 : ℕ) : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
        (Int.kloostermanSum 1 ((1 : ℕ) : ℤ) (0 + 1) / ((0 + 1 : ℕ) : ℂ)) *
        Complex.besselJ 11
          ((4 * Real.pi * Real.sqrt ((1 : ℕ) : ℝ) / ((0 + 1 : ℕ) : ℝ) : ℝ) : ℂ)).re := by
      have hkl1 : Int.kloostermanSum 1 1 1 = 1 := by
        rw [Int.kloostermanSum_eq_sum]
        simp
      simp only [Nat.cast_one, Real.one_rpow, mul_one, Real.sqrt_one, zero_add, div_one, hkl1]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos (by positivity) besselJ_eleven_four_pi_pos
    have htail_bound : ∀ c : ℕ,
        |(((2 * Real.pi * ((1 : ℕ) : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
          (Int.kloostermanSum 1 ((1 : ℕ) : ℤ) ((c + 1) + 1) / (((c + 1) + 1 : ℕ) : ℂ)) *
          Complex.besselJ 11
            ((4 * Real.pi * Real.sqrt ((1 : ℕ) : ℝ) / (((c + 1) + 1 : ℕ) : ℝ) : ℝ) : ℂ)).re| ≤
        ((2 * Real.pi) ^ 12 / (512 * ((11 : ℕ).factorial : ℝ))) *
          (1 / (((c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ))) := fun c ↦ by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_div, Complex.norm_natCast]
      simp only [Nat.cast_one, Real.one_rpow, Real.sqrt_one, mul_one]
      have hkl_le : ‖Int.kloostermanSum 1 1 (c + 2)‖ / ((c + 2 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (Int.norm_kloostermanSum_le 1 1 (c + 2))
      have hx_le : 4 * Real.pi / ((c + 2 : ℕ) : ℝ) ≤ 2 * Real.pi := by
        rw [div_le_iff₀ (by positivity)]
        have : (2 : ℝ) ≤ ((c + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ c + 2)
        nlinarith [Real.pi_pos]
      have hbes_re := besselJ_eleven_re_bounds (by positivity) hx_le
      have hbes_im : (Complex.besselJ 11 ((4 * Real.pi / ((c + 2 : ℕ) : ℝ) : ℝ) : ℂ)).im = 0 := by
        simpa only [Nat.cast_ofNat] using besselJ_nat_im_eq_zero 11 _
      have hbes_norm : ‖Complex.besselJ 11 ((4 * Real.pi / ((c + 2 : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤
          (2 * Real.pi / ((c + 2 : ℕ) : ℝ)) ^ 11 / ((11 : ℕ).factorial : ℝ) := by
        rw [show Complex.besselJ 11 ((4 * Real.pi / ((c + 2 : ℕ) : ℝ) : ℝ) : ℂ) =
            ((Complex.besselJ 11 ((4 * Real.pi / ((c + 2 : ℕ) : ℝ) : ℝ) : ℂ)).re : ℂ) by
            exact Complex.ext rfl hbes_im,
          Complex.norm_real, Real.norm_of_nonneg hbes_re.1]
        convert hbes_re.2 using 2
        ring
      have hstep1 : 2 * Real.pi * (‖Int.kloostermanSum 1 1 (c + 2)‖ / ((c + 2 : ℕ) : ℝ)) *
          ‖Complex.besselJ 11 ((4 * Real.pi / ((c + 2 : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤
          2 * Real.pi * ((2 * Real.pi / ((c + 2 : ℕ) : ℝ)) ^ 11 / ((11 : ℕ).factorial : ℝ)) :=
        mul_le_mul (mul_le_of_le_one_right (by positivity) hkl_le) hbes_norm
          (norm_nonneg _) (by positivity)
      refine hstep1.trans ?_
      have hpow9 : (512 : ℝ) ≤ ((c + 2 : ℕ) : ℝ) ^ 9 := by
        have h2 : (2 : ℝ) ≤ ((c + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ c + 2)
        have h29 : (2 : ℝ) ^ 9 ≤ ((c + 2 : ℕ) : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) h2 9
        linarith [show (2 : ℝ) ^ 9 = 512 by norm_num]
      have hmul_le : ((c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ) ≤ ((c + 2 : ℕ) : ℝ) ^ 2 := by
        have : ((c + 1 : ℕ) : ℝ) ≤ ((c + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : c + 1 ≤ c + 2)
        nlinarith
      have hden_le : (512 * ((11 : ℕ).factorial : ℝ)) *
          (((c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ)) ≤
          ((c + 2 : ℕ) : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) := by
        have h11 : ((c + 2 : ℕ) : ℝ) ^ 11 = ((c + 2 : ℕ) : ℝ) ^ 9 * ((c + 2 : ℕ) : ℝ) ^ 2 := by
          ring
        rw [h11]
        have h512 : 512 * (((c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ)) ≤
            ((c + 2 : ℕ) : ℝ) ^ 9 * ((c + 2 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul hpow9 hmul_le (by positivity) (by positivity)
        have hfac_nn : (0 : ℝ) ≤ ((11 : ℕ).factorial : ℝ) := by positivity
        nlinarith
      rw [div_pow, show 2 * Real.pi * ((2 * Real.pi) ^ 11 / ((c + 2 : ℕ) : ℝ) ^ 11 /
          ((11 : ℕ).factorial : ℝ)) =
          (2 * Real.pi) ^ 12 / (((c + 2 : ℕ) : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ)) by ring,
        show (2 * Real.pi) ^ 12 / (512 * ((11 : ℕ).factorial : ℝ)) *
          (1 / (((c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ))) =
          (2 * Real.pi) ^ 12 / ((512 * ((11 : ℕ).factorial : ℝ)) *
            (((c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ))) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have hsum_abs_le :
        -(β - 1 - (((2 * Real.pi * ((1 : ℕ) : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
          (Int.kloostermanSum 1 ((1 : ℕ) : ℤ) (0 + 1) / ((0 + 1 : ℕ) : ℂ)) *
          Complex.besselJ 11
            ((4 * Real.pi * Real.sqrt ((1 : ℕ) : ℝ) / ((0 + 1 : ℕ) : ℝ) : ℝ) : ℂ)).re) ≤
        (2 * Real.pi) ^ 12 / (512 * ((11 : ℕ).factorial : ℝ)) := by
      have hdom := hasSum_inv_succ_mul_succ.mul_left
        ((2 * Real.pi) ^ 12 / (512 * ((11 : ℕ).factorial : ℝ)))
      rw [mul_one] at hdom
      exact hasSum_le (fun c ↦ by linarith [(abs_le.mp (htail_bound c)).1]) hshift.neg hdom
    have hconst_lt : (2 * Real.pi) ^ 12 / (512 * ((11 : ℕ).factorial : ℝ)) < 1 := by
      have hpi : 2 * Real.pi < 63 / 10 := by linarith [Real.pi_lt_d2]
      have hpow : (2 * Real.pi) ^ 12 < (63 / 10 : ℝ) ^ 12 :=
        pow_lt_pow_left₀ hpi (by positivity) (by decide)
      have hnum : (63 / 10 : ℝ) ^ 12 < 512 * ((11 : ℕ).factorial : ℝ) := by
        norm_num [Nat.factorial]
      exact (div_lt_one (by positivity)).mpr (hpow.trans hnum)
    linarith
  refine ⟨β, hβ_pos, h1, fun {n} hn ↦ ?_⟩
  have hn_ge1 : 1 ≤ n := by omega
  have hne1 : n ≠ 1 := by omega
  have hn_sum := hasSum_petersson_of_poincareTwelve hn_ge1
  simp only [hne1, ↓reduceIte, sub_zero, hcoeff n, ← hβ_eq] at hn_sum
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
  have hdiv := hn_sum.div_const (β : ℂ)
  rwa [mul_div_cancel_left₀ _ hβ_ne] at hdiv

end TauCeti.PeterssonProof
