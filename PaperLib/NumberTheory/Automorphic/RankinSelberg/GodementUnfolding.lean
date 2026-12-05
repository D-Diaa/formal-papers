/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.GodementSingularVanishing
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicHaarUnimodular
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicMatrixPoisson
import PaperLib.NumberTheory.Automorphic.RankinSelberg.GodementParabolicUnfolding
import PaperLib.NumberTheory.Automorphic.RankinSelberg.GodementThetaDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Adelic Godement–Jacquet Matrix Theta Unfolding and Entire Zeta Continuation ($n \ge 2$)

Rapid decay and weight-$n$ theta inversion of the nonsingular $\mathrm{GL}_n(F)$ radial kernel on
$\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)^1$, radial-coset Haar unfolding, and
entire continuation of global adelic Godement–Jacquet matrix zeta integrals ($n \ge 2$).

## Main declarations

- `CuspidalStandardL.exists_entire_godementZeta_eqOn_rightHalfPlane`

## Source correspondence

Godement–Jacquet (1972), Theorem 13.8: entire continuation of global standard matrix zeta integrals
for cuspidal automorphic forms on $\mathrm{GL}_n(\mathbb{A}_F)$ with $n \ge 2$.

## Source clarifications

None.
-/
public noncomputable section

open AutomorphicForm

open MeasureTheory hiding RightCosetQuotient
open Complex Filter Function IsDedekindDomain Matrix Measure Module NumberField
open NumberField.AdelicTheta.Global NumberField.InfinitePlace Set Topology TauCeti
open TauCeti.GlobalNumberFields PaperLib.GodementJacquet.MellinContinuation
open PaperLib.GodementJacquet.ParabolicRank
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal NumberField NumberField.AdeleRing
open scoped NumberField.AdelicTheta.Global Pointwise SchwartzMap nonZeroDivisors

namespace PaperLib

open GodementJacquet.StandardL AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.CuspidalStandardL
/-- Second-countable topology on `ℂ` via `ℝ × ℝ`. -/
noncomputable local instance instSecondCountableComplexGU : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology
section NonsingularKernelAndThetaInversion
private def godementRadialKernel_gu {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μQ₁ : NormOneQuotMeas F n) (Φ : AdelicVecSchwartz F (n * n))
    (φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (x : Set.Ioi (0 : ℝ)) : ℂ :=
  let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
    borel (RightCosetQuotient (rationalNormOneGL F n))
  ∫ z, leftCosetEval (rationalNormOneGL F n)
    (fun g₁ ↦ (∑' γ : GL (Fin n) F,
      Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix γ.val *
        (adelicRadialSection F n x * g₁.1).val))) *
      φ (adelicRadialSection F n x * g₁.1)) z ∂μQ₁

private lemma continuous_godementRadialKernel_gu {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (hn : 1 ≤ n) (μQ₁ : NormOneQuotMeas F n)
    (hfinQ₁ : @IsFiniteMeasure _ (borel (RightCosetQuotient (rationalNormOneGL F n))) μQ₁)
    (Φ : AdelicVecSchwartz F (n * n))
    {φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hφ : IsCuspidalDecayProfile φ) :
    Continuous (godementRadialKernel_gu μQ₁ Φ φ) := by
  let G₁ := adelicNormOneGL F n; let Λ₁ := rationalNormOneGL F n
  let _ : MeasurableSpace G₁ := borel G₁; have _ : BorelSpace G₁ := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient Λ₁) := borel (RightCosetQuotient Λ₁)
  have _ : BorelSpace (RightCosetQuotient Λ₁) := ⟨rfl⟩
  have _ : IsFiniteMeasure μQ₁ := hfinQ₁
  have _ : SecondCountableTopology (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  have _ : SecondCountableTopology G₁ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : DiscreteTopology Λ₁ := discreteTopology_rationalNormOneGL F n
  have _ : Countable (GL (Fin n) F) := countable_gl_rat_gu F n
  obtain ⟨hmat_up, ⟨C_low, hC_low, K_low, hmat_low⟩, hmat_loc⟩ := exists_matTheta_mahler_bounds hn Φ
  obtain ⟨C_up, _, K_up, hup_spec⟩ := hmat_up 0
  obtain ⟨C_φu, _, hφ_u⟩ := hφ.2.2.2 K_up; obtain ⟨C_φl, hCφl, hφ_l⟩ := hφ.2.2.2 K_low
  let inj_gl : GL (Fin n) F → {M : Matrix (Fin n) (Fin n) F // M ≠ 0} :=
    fun γ ↦ ⟨γ.val, gl_ne_zero_gu hn γ⟩
  have hinj_gl : Function.Injective inj_gl := fun _ _ h ↦ Units.ext (congrArg Subtype.val h)
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  let r₀ : Set.Ioi (0 : ℝ) := ⟨x₀.1 / 2, half_pos x₀.2⟩
  let r_lat : ℕ := Module.finrank ℝ (Fin (n * n) → NumberField.mixedEmbedding.mixedSpace F) + 1
  let B_r₀ : ℝ := max (C_up * C_φu) (C_low * C_φl * ((r₀.1 ^ r_lat)⁻¹))
  have hmeas_x : ∀ x : Set.Ioi (0 : ℝ), AEStronglyMeasurable (leftCosetEval Λ₁
      (fun g₁ ↦ (∑' γ : GL (Fin n) F, Φ (matToVec ((algebraMap F _).mapMatrix γ.val *
        (adelicRadialSection F n x * g₁.1).val))) *
        φ (adelicRadialSection F n x * g₁.1))) μQ₁ := fun x ↦
    (measurable_leftCosetEval_of_discrete Λ₁ (isLeftInv_godementIntegrand_gu Φ hφ x) <|
      (measurable_tsum_complex_gu
        (fun γ ↦ (Φ.continuous.comp ((continuous_matToVec_const_mul_gu _).comp
          ((continuous_const (y := adelicRadialSection F n x)).mul
            continuous_subtype_val))).measurable)
        (fun g₁ ↦ Summable.of_norm ((((summable_norm_adelicMatSchwartz_bimul Φ 1
          (adelicRadialSection F n x * g₁.1)).congr
            fun _ ↦ by rw [Units.val_one, Matrix.one_mul]).comp_injective
            (fun _ _ h ↦ Units.ext h)).congr fun _ ↦ rfl))).mul
        (hφ.1.comp (continuous_const.mul continuous_subtype_val)).measurable).aestronglyMeasurable
  have hnhds_r₀ : {x : Set.Ioi (0 : ℝ) | r₀.1 ≤ x.1} ∈ 𝓝 x₀ :=
    Filter.mem_of_superset
      ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds (half_lt_self x₀.2))
      fun _ hx ↦ hx.le
  have hbdd_r₀ : ∀ᶠ x in 𝓝 x₀, ∀ᵐ z ∂μQ₁, ‖leftCosetEval Λ₁ (fun g₁ ↦
      (∑' γ : GL (Fin n) F, Φ (matToVec ((algebraMap F _).mapMatrix γ.val *
        (adelicRadialSection F n x * g₁.1).val))) *
        φ (adelicRadialSection F n x * g₁.1)) z‖ ≤ B_r₀ := by
    refine Filter.Eventually.mono hnhds_r₀ fun x hx_ge ↦ Filter.Eventually.of_forall fun z ↦ ?_
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z
    rw [leftCosetEval_mk (isLeftInv_godementIntegrand_gu Φ hφ x), norm_mul]
    have hsb := (summable_norm_adelicMatSchwartz_bimul Φ 1
      (adelicRadialSection F n x * g₁.1)).congr fun _ ↦ by rw [Units.val_one, Matrix.one_mul]
    have hsnz := hsb.comp_injective
      (Subtype.val_injective (p := fun M : Matrix (Fin n) (Fin n) F ↦ M ≠ 0))
    have hgl_le : ‖∑' γ : GL (Fin n) F, Φ (matToVec ((algebraMap F _).mapMatrix γ.val *
        (adelicRadialSection F n x * g₁.1).val))‖ ≤
        ∑' X : {M : Matrix (Fin n) (Fin n) F // M ≠ 0},
          ‖Φ (matToVec ((algebraMap F _).mapMatrix X.1 *
            (adelicRadialSection F n x * g₁.1).val))‖ :=
      (norm_tsum_le_tsum_norm (hsnz.comp_injective hinj_gl)).trans
        (Summable.tsum_le_tsum_of_inj inj_gl hinj_gl (fun _ _ ↦ norm_nonneg _)
          (fun _ ↦ le_rfl) (hsnz.comp_injective hinj_gl) hsnz)
    rcases le_total 1 x.1 with hx1 | hx1
    · have hu := hup_spec x g₁ hx1; rw [pow_zero, inv_one, mul_one] at hu
      have hmp := pow_pos (mahlerHeight_pos g₁.1) K_up
      refine (mul_le_mul (hgl_le.trans hu) (hφ_u x g₁) (norm_nonneg _) (by positivity)).trans ?_
      have hprod_eq : (C_up * (mahlerHeight g₁.1) ^ K_up) *
          (C_φu * (((mahlerHeight g₁.1) ^ K_up)⁻¹)) = C_up * C_φu := by
        calc _ = C_up * C_φu * ((mahlerHeight g₁.1) ^ K_up *
            ((mahlerHeight g₁.1) ^ K_up)⁻¹) := by ring
          _ = C_up * C_φu := by rw [mul_inv_cancel₀ hmp.ne', mul_one]
      rw [hprod_eq]; exact le_max_left _ _
    · have hmp := pow_pos (mahlerHeight_pos g₁.1) K_low
      have hpw := inv_anti₀ (pow_pos r₀.2 r_lat) (pow_le_pow_left₀ r₀.2.le hx_ge r_lat)
      refine (mul_le_mul (hgl_le.trans (hmat_low x g₁ hx1)) (hφ_l x g₁) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hC_low.le hmp.le) (inv_nonneg.mpr (pow_nonneg x.2.le _)))).trans ?_
      calc _ = C_low * C_φl * (x.1 ^ r_lat)⁻¹ *
              ((mahlerHeight g₁.1) ^ K_low * ((mahlerHeight g₁.1) ^ K_low)⁻¹) := by ring
        _ = C_low * C_φl * (x.1 ^ r_lat)⁻¹ := by rw [mul_inv_cancel₀ hmp.ne', mul_one]
        _ ≤ B_r₀ :=
              (mul_le_mul_of_nonneg_left hpw (mul_pos hC_low hCφl).le).trans (le_max_right _ _)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B_r₀)
    (Filter.Eventually.of_forall hmeas_x) hbdd_r₀ (integrable_const B_r₀)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z
  simp_rw [leftCosetEval_mk (isLeftInv_godementIntegrand_gu Φ hφ _)]
  obtain ⟨_, hw_sum, hw_le⟩ := hmat_loc g₁ r₀
  exact ((continuousOn_tsum
    (fun γ ↦ (Φ.continuous.comp ((continuous_matToVec_const_mul_gu _).comp
      ((continuous_adelicRadialSection F n).mul (continuous_const (y := g₁.1))))).continuousOn)
    (hw_sum.comp_injective hinj_gl) (fun γ x hx ↦ hw_le x hx (inj_gl γ))).continuousAt hnhds_r₀).mul
    ((hφ.1.comp ((continuous_adelicRadialSection F n).mul continuous_const)).continuousAt)

private lemma preimage_expMeasEquiv_upperRegion_gu :
    expMeasEquiv ⁻¹' (upperRegion posNorm) = Set.Ici (0 : ℝ) := by
  ext u
  have he : (expMeasEquiv u).1 = Real.exp u := rfl
  have hp : ∀ x : Set.Ioi (0 : ℝ), posNorm x = x.1 := fun _ ↦ rfl
  rw [Set.mem_preimage, mem_upperRegion_iff, hp, he, Set.mem_Ici, Real.one_le_exp_iff]

private lemma hasRapidNormDecay_godementRadialKernel_gu {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (hn : 1 ≤ n) (μQ₁ : NormOneQuotMeas F n)
    (hfinQ₁ : @IsFiniteMeasure _ (borel (RightCosetQuotient (rationalNormOneGL F n))) μQ₁)
    (Φ : AdelicVecSchwartz F (n * n))
    {φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hφ : IsCuspidalDecayProfile φ) :
    HasRapidNormDecay mulHaarPos posNorm (godementRadialKernel_gu μQ₁ Φ φ) := by
  let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
    borel (RightCosetQuotient (rationalNormOneGL F n))
  have _ : BorelSpace (RightCosetQuotient (rationalNormOneGL F n)) := ⟨rfl⟩
  have _ : IsFiniteMeasure μQ₁ := hfinQ₁
  have hcont := continuous_godementRadialKernel_gu hn μQ₁ hfinQ₁ Φ hφ
  rw [hasRapidNormDecay_iff]
  refine ⟨continuous_subtype_val.measurable, hcont.aestronglyMeasurable, fun B ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (B + 1)
  obtain ⟨C_N, hCN_pos, K_N, hN_spec⟩ := (exists_matTheta_mahler_bounds hn Φ).1 N
  obtain ⟨C_φ, hCφ_pos, hφ_dec⟩ := hφ.2.2.2 K_N
  let C_tot : ℝ := C_N * C_φ * μQ₁.real Set.univ
  have hK_le : ∀ x : Set.Ioi (0 : ℝ), 1 ≤ x.1 →
      ‖godementRadialKernel_gu μQ₁ Φ φ x‖ ≤ C_tot * ((x.1 ^ N)⁻¹) := fun x hx1 ↦ by
    refine (norm_integral_le_of_norm_le_const (C := C_N * C_φ * ((x.1 ^ N)⁻¹))
      (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq (by dsimp [C_tot]; ring)
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z
    rw [leftCosetEval_mk (isLeftInv_godementIntegrand_gu Φ hφ x), norm_mul]
    let inj_gl : GL (Fin n) F → {M : Matrix (Fin n) (Fin n) F // M ≠ 0} :=
      fun γ ↦ ⟨γ.val, gl_ne_zero_gu hn γ⟩
    have hinj : Function.Injective inj_gl := fun _ _ h ↦ Units.ext (congrArg Subtype.val h)
    have hsb := (summable_norm_adelicMatSchwartz_bimul Φ 1
      (adelicRadialSection F n x * g₁.1)).congr fun _ ↦ by rw [Units.val_one, Matrix.one_mul]
    have hsnz := hsb.comp_injective
      (Subtype.val_injective (p := fun M : Matrix (Fin n) (Fin n) F ↦ M ≠ 0))
    have hgl_le : ‖∑' γ : GL (Fin n) F, Φ (matToVec ((algebraMap F _).mapMatrix γ.val *
        (adelicRadialSection F n x * g₁.1).val))‖ ≤
        C_N * (mahlerHeight g₁.1) ^ K_N * ((x.1 ^ N)⁻¹) := by
      have h1 : ‖∑' γ : GL (Fin n) F, Φ (matToVec ((algebraMap F _).mapMatrix γ.val *
          (adelicRadialSection F n x * g₁.1).val))‖ ≤
          ∑' X : {M : Matrix (Fin n) (Fin n) F // M ≠ 0},
            ‖Φ (matToVec ((algebraMap F _).mapMatrix X.1 *
              (adelicRadialSection F n x * g₁.1).val))‖ :=
        (norm_tsum_le_tsum_norm (hsnz.comp_injective hinj)).trans
          (Summable.tsum_le_tsum_of_inj inj_gl hinj (fun _ _ ↦ norm_nonneg _)
            (fun _ ↦ le_rfl) (hsnz.comp_injective hinj) hsnz)
      exact h1.trans (hN_spec x g₁ hx1)
    have hmp := pow_pos (mahlerHeight_pos g₁.1) K_N
    calc _ ≤ (C_N * (mahlerHeight g₁.1) ^ K_N * ((x.1 ^ N)⁻¹)) *
          (C_φ * (((mahlerHeight g₁.1) ^ K_N)⁻¹)) :=
          mul_le_mul hgl_le (hφ_dec x g₁) (norm_nonneg _) (by positivity)
      _ = C_N * C_φ * ((x.1 ^ N)⁻¹) *
            ((mahlerHeight g₁.1) ^ K_N * ((mahlerHeight g₁.1) ^ K_N)⁻¹) := by ring
      _ = C_N * C_φ * ((x.1 ^ N)⁻¹) := by rw [mul_inv_cancel₀ hmp.ne', mul_one]
  have hmp_exp : MeasurePreserving expMeasEquiv MeasureTheory.volume mulHaarPos :=
    ⟨expMeasEquiv.measurable, rfl⟩
  rw [← hmp_exp.integrableOn_comp_preimage expMeasEquiv.measurableEmbedding,
    preimage_expMeasEquiv_upperRegion_gu]
  have hexp_base : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ici 0) MeasureTheory.volume := by
    rw [show Set.Ici (0 : ℝ) = (Homeomorph.neg ℝ) ⁻¹' Set.Iic 0 by ext; simp [Homeomorph.neg]]
    exact ((Measure.measurePreserving_neg MeasureTheory.volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr (integrableOn_exp_Iic 0)
  have hm_pull : Measurable (fun u : ℝ ↦
      ‖godementRadialKernel_gu μQ₁ Φ φ (expMeasEquiv u)‖ * (posNorm (expMeasEquiv u)) ^ B) :=
    (hcont.norm.measurable.comp expMeasEquiv.measurable).mul
      ((continuous_subtype_val.measurable.comp expMeasEquiv.measurable).pow_const B)
  refine (hexp_base.const_mul C_tot).mono' hm_pull.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
  dsimp only [Function.comp_def]
  have hp := Real.exp_pos u
  have hexp_u : posNorm (expMeasEquiv u) = Real.exp u := rfl
  rw [hexp_u, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hp.le B))]
  have hkle := hK_le (expMeasEquiv u) (Real.one_le_exp hu)
  change ‖godementRadialKernel_gu μQ₁ Φ φ (expMeasEquiv u)‖ ≤ C_tot * ((Real.exp u ^ N)⁻¹) at hkle
  calc _ ≤ (C_tot * (((Real.exp u) ^ N)⁻¹)) * (Real.exp u) ^ B :=
        mul_le_mul_of_nonneg_right hkle (Real.rpow_nonneg hp.le B)
    _ = C_tot * Real.exp ((B - (N : ℝ)) * u) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hp.le, mul_assoc, ← Real.rpow_add hp,
          Real.rpow_def_of_pos hp, Real.log_exp]; congr 2; ring
    _ ≤ C_tot * Real.exp (-u) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by have hu0 : 0 ≤ u := hu; nlinarith))
          (by dsimp [C_tot]; positivity)

private lemma godementRadialKernel_theta_inversion_gu {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (hn : 2 ≤ n) (μQ₁ : NormOneQuotMeas F n)
    (hfinQ₁ : @IsFiniteMeasure _ (borel (RightCosetQuotient (rationalNormOneGL F n))) μQ₁)
    (hcontra_μQ₁ :
      let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
        borel (RightCosetQuotient (rationalNormOneGL F n))
      Measure.map (contragredientNormOneQuot F n) μQ₁ = μQ₁)
    (htower_Q₁ : TowerUnfoldProp μQ₁)
    (Φ : AdelicVecSchwartz F (n * n))
    {φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hφ : IsCuspidalDecayProfile φ)
    (hφ_dual : IsCuspidalDecayProfile (fun g ↦ φ (contragredientGL g))) (x : Set.Ioi (0 : ℝ)) :
    godementRadialKernel_gu μQ₁ Φ φ x = normPower (posNorm x) (-(n : ℂ)) *
      godementRadialKernel_gu μQ₁ (adelicMatTranspose (adelicMatFourier Φ))
        (fun g ↦ φ (contragredientGL g)) (posInv x) := by
  let G₁ := adelicNormOneGL F n; let Λ₁ := rationalNormOneGL F n
  let _ : MeasurableSpace (RightCosetQuotient Λ₁) := borel (RightCosetQuotient Λ₁)
  have _ : BorelSpace (RightCosetQuotient Λ₁) := ⟨rfl⟩
  have _ : IsFiniteMeasure μQ₁ := hfinQ₁
  have _ : Countable (Matrix (Fin n) (Fin n) F) := countable_matrix_rat_gu F n
  have hn1 : 1 ≤ n := by omega
  let ΦDual := adelicMatTranspose (adelicMatFourier Φ); let φDual := fun g ↦ φ (contragredientGL g)
  let e_gli : GL (Fin n) F ≃ invertibleStratum n F :=
    Equiv.ofBijective (fun γ ↦ ⟨γ.val, ⟨γ, rfl⟩⟩)
      ⟨fun _ _ h ↦ Units.ext (congrArg Subtype.val h), fun ⟨_, γ, rfl⟩ ↦ ⟨γ, rfl⟩⟩
  have hsplit : ∀ {f : Matrix (Fin n) (Fin n) F → ℂ}, Summable (fun M ↦ ‖f M‖) →
      (∑' M, f M) =
        f 0 + (∑' Z : singularRankStrata n F, f Z.1) + ∑' γ : GL (Fin n) F, f γ.val := by
    intro f hf
    have hpt : ∀ M, f M = ({0} : Set (Matrix (Fin n) (Fin n) F)).indicator f M +
        (singularRankStrata n F).indicator f M + (invertibleStratum n F).indicator f M := fun M ↦ by
      rcases (mat_eq_zero_union_singular_union_invertible n F).symm ▸ Set.mem_univ M with
        (h0 | hs) | ⟨γ, rfl⟩
      · have hs0 : M ∉ singularRankStrata n F :=
          fun hm ↦ Set.disjoint_singleton_left.mp (disjoint_zero_singularRankStrata n F)
            ((Set.mem_singleton_iff.mp h0) ▸ hm)
        have hi0 : M ∉ invertibleStratum n F :=
          fun ⟨γ, hγ⟩ ↦ gl_ne_zero_gu hn1 γ (hγ.trans (Set.mem_singleton_iff.mp h0))
        rw [Set.indicator_of_mem h0, Set.indicator_of_notMem hs0, Set.indicator_of_notMem hi0,
          add_zero, add_zero]
      · have h0s : M ∉ ({0} : Set (Matrix (Fin n) (Fin n) F)) :=
          fun h0 ↦ Set.disjoint_singleton_left.mp (disjoint_zero_singularRankStrata n F)
            ((Set.mem_singleton_iff.mp h0) ▸ hs)
        have his : M ∉ invertibleStratum n F :=
          Set.disjoint_left.mp (disjoint_singularRankStrata_invertibleStratum n F) hs
        rw [Set.indicator_of_notMem h0s, Set.indicator_of_mem hs, Set.indicator_of_notMem his,
          zero_add, add_zero]
      · have h0i : γ.val ∉ ({0} : Set (Matrix (Fin n) (Fin n) F)) :=
          fun h0 ↦ gl_ne_zero_gu hn1 γ (Set.mem_singleton_iff.mp h0)
        have hsi : γ.val ∉ singularRankStrata n F :=
          fun hs ↦ Set.disjoint_left.mp (disjoint_singularRankStrata_invertibleStratum n F) hs
            ⟨γ, rfl⟩
        rw [Set.indicator_of_notMem h0i, Set.indicator_of_notMem hsi,
          Set.indicator_of_mem (show γ.val ∈ invertibleStratum n F from ⟨γ, rfl⟩),
          zero_add, zero_add]
    have hf0 := hf.of_norm.indicator ({0} : Set (Matrix (Fin n) (Fin n) F))
    have hfs := hf.of_norm.indicator (singularRankStrata n F)
    have hfi := hf.of_norm.indicator (invertibleStratum n F)
    rw [show (∑' M, f M) = ∑' M, (({0} : Set (Matrix (Fin n) (Fin n) F)).indicator f M +
        (singularRankStrata n F).indicator f M + (invertibleStratum n F).indicator f M) from
        tsum_congr hpt,
      (hf0.add hfs).tsum_add hfi, hf0.tsum_add hfs,
      tsum_eq_single 0 (fun M hM ↦ Set.indicator_of_notMem hM f),
      Set.indicator_of_mem (Set.mem_singleton 0) f,
      ← tsum_subtype (singularRankStrata n F) f, ← tsum_subtype (invertibleStratum n F) f,
      ← e_gli.tsum_eq]
    rfl
  have htr_br : ∀ (r : Set.Ioi (0 : ℝ)) (g₁ : G₁) (X : Matrix (Fin n) (Fin n) F),
      (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X * (adelicRadialSection F n r * g₁.1).val =
      (((adelicRadialSection F n (posInv r) * (contragredientNormOneGL F n g₁).1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.transpose).transpose := fun r g₁ X ↦ by
    have hc : contragredientGL (adelicRadialSection F n (posInv r) *
        (contragredientNormOneGL F n g₁).1) = adelicRadialSection F n r * g₁.1 := by
      rw [map_mul, contragredientGL_adelicRadialSection, posInv_posInv_gu,
        coe_contragredientNormOneGL, contragredientGL_apply_contragredientGL]
    rw [Matrix.transpose_mul, ← coe_contragredientGL, hc]; rfl
  have hφ_c_eq : ∀ g₁ : G₁, φDual (adelicRadialSection F n (posInv x) *
      (contragredientNormOneGL F n g₁).1) = φ (adelicRadialSection F n x * g₁.1) := fun g₁ ↦ by
    dsimp [φDual]; rw [coe_contragredientNormOneGL, map_mul, contragredientGL_adelicRadialSection,
      posInv_posInv_gu, contragredientGL_apply_contragredientGL]
  have hmat_ps : ∀ g₁ : G₁, Φ 0 * φ (adelicRadialSection F n x * g₁.1) +
      (∑' X : singularRankStrata n F, Φ (matToVec ((algebraMap F _).mapMatrix X.1 *
        (adelicRadialSection F n x * g₁.1).val))) * φ (adelicRadialSection F n x * g₁.1) +
      (∑' γ : GL (Fin n) F, Φ (matToVec ((algebraMap F _).mapMatrix γ.val *
        (adelicRadialSection F n x * g₁.1).val))) * φ (adelicRadialSection F n x * g₁.1) =
      normPower (posNorm x) (-(n : ℂ)) *
        (adelicMatFourier Φ 0 * φ (adelicRadialSection F n x * g₁.1) +
          leftMatSum (singularRankStrata n F) (adelicMatFourier Φ) x g₁ *
            φ (adelicRadialSection F n x * g₁.1) +
          (∑' γ : GL (Fin n) F,
            adelicMatFourier Φ (matToVec (((adelicRadialSection F n x * g₁.1)⁻¹).val *
              (algebraMap F _).mapMatrix γ.val))) *
            φ (adelicRadialSection F n x * g₁.1)) := fun g₁ ↦ by
    have hp := adelic_mat_poisson_summation Φ 1 (adelicRadialSection F n x * g₁.1)
    have hp1 : (∑' X : Matrix (Fin n) (Fin n) F,
        Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X *
          (adelicRadialSection F n x * g₁.1).val))) =
        (((glAdelicNorm F n (adelicRadialSection F n x * g₁.1) : ℝ≥0) : ℝ)⁻¹ : ℂ) ^ n *
          ∑' Y : Matrix (Fin n) (Fin n) F,
            adelicMatFourier Φ (matToVec (((adelicRadialSection F n x * g₁.1)⁻¹).val *
              (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Y)) := by
      have hl : (∑' X : Matrix (Fin n) (Fin n) F,
          Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X *
            (adelicRadialSection F n x * g₁.1).val))) =
          ∑' X : Matrix (Fin n) (Fin n) F,
            Φ (matToVec ((1 : GL (Fin n) (AdeleRing (𝓞 F) F)).val *
              (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X *
              (adelicRadialSection F n x * g₁.1).val)) :=
        tsum_congr fun _ ↦ by rw [Units.val_one, Matrix.one_mul]
      have hr : (∑' Y : Matrix (Fin n) (Fin n) F,
          adelicMatFourier Φ (matToVec (((adelicRadialSection F n x * g₁.1)⁻¹).val *
            (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Y *
            ((1 : GL (Fin n) (AdeleRing (𝓞 F) F))⁻¹).val))) =
          ∑' Y : Matrix (Fin n) (Fin n) F,
            adelicMatFourier Φ (matToVec (((adelicRadialSection F n x * g₁.1)⁻¹).val *
              (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Y)) :=
        tsum_congr fun _ ↦ by rw [inv_one, Units.val_one, Matrix.mul_one]
      rw [hl, hp, hr]
      simp only [map_one, Units.val_one, NNReal.coe_one, inv_one, Complex.ofReal_one, one_pow,
        one_mul]
    have hnx : (((glAdelicNorm F n (adelicRadialSection F n x * g₁.1) : ℝ≥0) : ℝ)⁻¹ : ℂ) ^ n =
        normPower (posNorm x) (-(n : ℂ)) := by
      rw [show ((glAdelicNorm F n (adelicRadialSection F n x * g₁.1) : ℝ≥0) : ℝ) = x.1 by
        rw [map_mul, mem_adelicNormOneGL_iff.mp g₁.2, mul_one]
        exact glAdelicNorm_adelicRadialSection F hn1 x,
        show posNorm x = x.1 from rfl, normPower_def, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
        inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg x.2.le, Real.rpow_def_of_pos x.2,
        Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hnx, hsplit ((summable_norm_adelicMatSchwartz_bimul Φ 1
        (adelicRadialSection F n x * g₁.1)).congr fun _ ↦ by rw [Units.val_one, Matrix.one_mul]),
      hsplit ((summable_norm_adelicMatSchwartz_bimul (adelicMatFourier Φ)
        (adelicRadialSection F n x * g₁.1)⁻¹ 1).congr fun _ ↦ by
        rw [Units.val_one, Matrix.mul_one])] at hp1
    have h0a : (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix (0 : Matrix (Fin n) (Fin n) F) = 0 :=
      map_zero _
    rw [h0a, Matrix.zero_mul, Matrix.mul_zero, matToVec_zero] at hp1
    have hm := congrArg (· * φ (adelicRadialSection F n x * g₁.1)) hp1
    simp_rw [leftMatSum_gu_eq] at hm ⊢; linear_combination hm
  have horig_zero := integral_origin_cuspidal_eq_zero_gu hn μQ₁ hfinQ₁ hcontra_μQ₁ htower_Q₁
    hφ hφ_dual x
  obtain ⟨hinv_φ, hint_φ⟩ := inv_and_int_phi_gu μQ₁ hfinQ₁ hφ x
  have hinv_gl : ∀ (g₀ : GL (Fin n) F) {M}, M ∈ invertibleStratum n F →
      g₀.val * M ∈ invertibleStratum n F := fun g₀ {_} ⟨γ, hγ⟩ ↦ ⟨g₀ * γ, by rw [← hγ]; rfl⟩
  obtain ⟨hinv_lsd, hint_lsd⟩ := leftMatSum_inv_and_int_gu hn1 μQ₁ hfinQ₁ hsing_gl_gu
    (adelicMatTranspose Φ) (posInv x) (posInv x) hφ_dual
  obtain ⟨hinv_ls, hint_ls, heq_ls⟩ := contragredient_pullback_gu μQ₁ hcontra_μQ₁ hinv_lsd hint_lsd
  have hls_pt : (fun g₁ : G₁ ↦ leftMatSum (singularRankStrata n F) (adelicMatTranspose Φ)
      (posInv x) (contragredientNormOneGL F n g₁) *
      φDual (adelicRadialSection F n (posInv x) * (contragredientNormOneGL F n g₁).1)) =
      fun g₁ ↦ (∑' X : singularRankStrata n F, Φ (matToVec ((algebraMap F _).mapMatrix X.1 *
        (adelicRadialSection F n x * g₁.1).val))) * φ (adelicRadialSection F n x * g₁.1) :=
    funext fun g₁ ↦ by
      rw [hφ_c_eq g₁]; congr 1
      let e_st : singularRankStrata n F ≃ singularRankStrata n F :=
        { toFun := fun X ↦ ⟨X.1.transpose, by
            rw [mem_singularRankStrata_iff, Matrix.rank_transpose]
            exact mem_singularRankStrata_iff.mp X.2⟩
          invFun := fun X ↦ ⟨X.1.transpose, by
            rw [mem_singularRankStrata_iff, Matrix.rank_transpose]
            exact mem_singularRankStrata_iff.mp X.2⟩
          left_inv := fun X ↦ Subtype.ext (Matrix.transpose_transpose X.1)
          right_inv := fun X ↦ Subtype.ext (Matrix.transpose_transpose X.1) }
      rw [leftMatSum_gu_eq, ← e_st.tsum_eq]
      exact tsum_congr fun X ↦ by
        change adelicMatTranspose Φ (matToVec (_ * (algebraMap F _).mapMatrix X.1.transpose)) = _
        rw [adelicMatTranspose_apply, ← htr_br x g₁ X.1]
  rw [hls_pt] at hinv_ls hint_ls heq_ls
  have hlhs_sing_zero : (∫ z, leftCosetEval Λ₁ (fun g₁ ↦ (∑' X : singularRankStrata n F,
      Φ (matToVec ((algebraMap F _).mapMatrix X.1 * (adelicRadialSection F n x * g₁.1).val))) *
        φ (adelicRadialSection F n x * g₁.1)) z ∂μQ₁) = 0 :=
    heq_ls.trans (integral_singularRankStrata_eq_zero_gu hn1 μQ₁ hfinQ₁ htower_Q₁
      (adelicMatTranspose Φ) (posInv x) (posInv x) hφ_dual)
  obtain ⟨hinv_lid, hint_lid⟩ := leftMatSum_inv_and_int_gu hn1 μQ₁ hfinQ₁ hinv_gl
    (adelicMatTranspose Φ) (posInv x) (posInv x) hφ_dual
  obtain ⟨_, hint_li, _⟩ := contragredient_pullback_gu μQ₁ hcontra_μQ₁ hinv_lid hint_lid
  have hli_pt : (fun g₁ : G₁ ↦ leftMatSum (invertibleStratum n F) (adelicMatTranspose Φ)
      (posInv x) (contragredientNormOneGL F n g₁) *
      φDual (adelicRadialSection F n (posInv x) * (contragredientNormOneGL F n g₁).1)) =
      fun g₁ ↦ (∑' γ : GL (Fin n) F, Φ (matToVec ((algebraMap F _).mapMatrix γ.val *
        (adelicRadialSection F n x * g₁.1).val))) * φ (adelicRadialSection F n x * g₁.1) :=
    funext fun g₁ ↦ by
      rw [hφ_c_eq g₁]; congr 1
      let e_tg : GL (Fin n) F ≃ invertibleStratum n F :=
        { toFun := fun γ ↦ ⟨((contragredientGL γ)⁻¹).val, ⟨(contragredientGL γ)⁻¹, rfl⟩⟩
          invFun := fun Z ↦ (contragredientGL (e_gli.symm Z))⁻¹
          left_inv := fun γ ↦ by
            dsimp only
            rw [show e_gli.symm ⟨((contragredientGL γ)⁻¹).val, _⟩ = (contragredientGL γ)⁻¹ from
              e_gli.injective (e_gli.apply_symm_apply _), map_inv, inv_inv,
              contragredientGL_apply_contragredientGL]
          right_inv := fun Z ↦ Subtype.ext <| by
            dsimp only; rw [map_inv, inv_inv, contragredientGL_apply_contragredientGL]
            exact congrArg Subtype.val (e_gli.apply_symm_apply Z) }
      rw [leftMatSum_gu_eq, ← e_tg.tsum_eq]
      exact tsum_congr fun γ ↦ by
        change adelicMatTranspose Φ (matToVec (_ *
          (algebraMap F _).mapMatrix ((contragredientGL γ)⁻¹).val)) = _
        rw [adelicMatTranspose_apply, ← map_inv, coe_contragredientGL, inv_inv, ← htr_br x g₁ γ.val]
  rw [hli_pt] at hint_li
  obtain ⟨hinv_rs, hint_rs⟩ := leftMatSum_inv_and_int_gu hn1 μQ₁ hfinQ₁ hsing_gl_gu
    (adelicMatFourier Φ) x x hφ
  have hrhs_sing_zero := integral_singularRankStrata_eq_zero_gu hn1 μQ₁ hfinQ₁ htower_Q₁
    (adelicMatFourier Φ) x x hφ
  obtain ⟨hinv_ri, hint_ri⟩ := leftMatSum_inv_and_int_gu hn1 μQ₁ hfinQ₁ hinv_gl
    (adelicMatFourier Φ) x x hφ
  have hri_pt : (fun g₁ : G₁ ↦ leftMatSum (invertibleStratum n F) (adelicMatFourier Φ) x g₁ *
      φ (adelicRadialSection F n x * g₁.1)) =
      fun g₁ ↦ (∑' γ : GL (Fin n) F, adelicMatFourier Φ (matToVec
        (((adelicRadialSection F n x * g₁.1)⁻¹).val * (algebraMap F _).mapMatrix γ.val))) *
        φ (adelicRadialSection F n x * g₁.1) :=
    funext fun _ ↦ by congr 1; exact (e_gli.tsum_eq _).symm
  rw [hri_pt] at hinv_ri hint_ri
  obtain ⟨_, _, heq_rd⟩ := contragredient_pullback_gu μQ₁ hcontra_μQ₁ hinv_ri hint_ri
  have hrd_pt : (fun g₁ : G₁ ↦ (∑' γ : GL (Fin n) F, adelicMatFourier Φ (matToVec
      (((adelicRadialSection F n x * (contragredientNormOneGL F n g₁).1)⁻¹).val *
        (algebraMap F _).mapMatrix γ.val))) *
      φ (adelicRadialSection F n x * (contragredientNormOneGL F n g₁).1)) =
      fun g₁ ↦ (∑' γ : GL (Fin n) F, ΦDual (matToVec ((algebraMap F _).mapMatrix γ.val *
        (adelicRadialSection F n (posInv x) * g₁.1).val))) *
        φDual (adelicRadialSection F n (posInv x) * g₁.1) := funext fun g₁ ↦ by
    have hφ_r : φ (adelicRadialSection F n x * (contragredientNormOneGL F n g₁).1) =
        φDual (adelicRadialSection F n (posInv x) * g₁.1) := by
      dsimp [φDual]; rw [coe_contragredientNormOneGL, map_mul, contragredientGL_adelicRadialSection,
        posInv_posInv_gu]
    rw [hφ_r]; congr 1
    let e_tg : GL (Fin n) F ≃ GL (Fin n) F :=
      { toFun := fun γ ↦ (contragredientGL γ)⁻¹, invFun := fun γ ↦ (contragredientGL γ)⁻¹
        left_inv := fun γ ↦ by
          dsimp only; rw [map_inv, inv_inv, contragredientGL_apply_contragredientGL]
        right_inv := fun γ ↦ by
          dsimp only; rw [map_inv, inv_inv, contragredientGL_apply_contragredientGL] }
    rw [← e_tg.tsum_eq]; refine tsum_congr fun γ ↦ ?_
    change adelicMatFourier Φ (matToVec (_ *
      (algebraMap F _).mapMatrix ((contragredientGL γ)⁻¹).val)) =
      adelicMatTranspose (adelicMatFourier Φ) (matToVec _)
    rw [adelicMatTranspose_apply, ← map_inv, coe_contragredientGL, inv_inv,
      htr_br (posInv x) g₁ γ.val, posInv_posInv_gu, Matrix.transpose_transpose]
  rw [hrd_pt] at heq_rd
  have hcoset_ps : ∀ z : RightCosetQuotient Λ₁,
      Φ 0 * leftCosetEval Λ₁ (fun g₁ ↦ φ (adelicRadialSection F n x * g₁.1)) z +
        leftCosetEval Λ₁ (fun g₁ ↦ (∑' X : singularRankStrata n F,
          Φ (matToVec ((algebraMap F _).mapMatrix X.1 * (adelicRadialSection F n x * g₁.1).val))) *
          φ (adelicRadialSection F n x * g₁.1)) z +
        leftCosetEval Λ₁ (fun g₁ ↦ (∑' γ : GL (Fin n) F,
          Φ (matToVec ((algebraMap F _).mapMatrix γ.val *
            (adelicRadialSection F n x * g₁.1).val))) *
          φ (adelicRadialSection F n x * g₁.1)) z =
      normPower (posNorm x) (-(n : ℂ)) *
        (adelicMatFourier Φ 0 * leftCosetEval Λ₁ (fun g₁ ↦ φ (adelicRadialSection F n x * g₁.1)) z +
          leftCosetEval Λ₁ (fun g₁ ↦ leftMatSum (singularRankStrata n F)
            (adelicMatFourier Φ) x g₁ * φ (adelicRadialSection F n x * g₁.1)) z +
          leftCosetEval Λ₁ (fun g₁ ↦ (∑' γ : GL (Fin n) F, adelicMatFourier Φ (matToVec
            (((adelicRadialSection F n x * g₁.1)⁻¹).val * (algebraMap F _).mapMatrix γ.val))) *
            φ (adelicRadialSection F n x * g₁.1)) z) := fun z ↦ by
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z
    rw [leftCosetEval_mk hinv_φ, leftCosetEval_mk hinv_ls,
      leftCosetEval_mk (isLeftInv_godementIntegrand_gu Φ hφ x),
      leftCosetEval_mk hinv_rs, leftCosetEval_mk hinv_ri]
    exact hmat_ps g₁
  have hint_eq := integral_congr_ae (μ := μQ₁) (Filter.Eventually.of_forall hcoset_ps)
  have hl12 : Integrable (fun z ↦ Φ 0 *
      leftCosetEval Λ₁ (fun g₁ ↦ φ (adelicRadialSection F n x * g₁.1)) z +
      leftCosetEval Λ₁ (fun g₁ ↦ (∑' X : singularRankStrata n F,
        Φ (matToVec ((algebraMap F _).mapMatrix X.1 * (adelicRadialSection F n x * g₁.1).val))) *
        φ (adelicRadialSection F n x * g₁.1)) z) μQ₁ := (hint_φ.const_mul (Φ 0)).add hint_ls
  have hr12 : Integrable (fun z ↦ adelicMatFourier Φ 0 *
      leftCosetEval Λ₁ (fun g₁ ↦ φ (adelicRadialSection F n x * g₁.1)) z +
      leftCosetEval Λ₁ (fun g₁ ↦ leftMatSum (singularRankStrata n F)
        (adelicMatFourier Φ) x g₁ * φ (adelicRadialSection F n x * g₁.1)) z) μQ₁ :=
    (hint_φ.const_mul (adelicMatFourier Φ 0)).add hint_rs
  rw [integral_add hl12 hint_li, integral_add (hint_φ.const_mul _) hint_ls, integral_const_mul,
    horig_zero, mul_zero, hlhs_sing_zero, add_zero, zero_add,
    integral_const_mul, integral_add hr12 hint_ri,
    integral_add (hint_φ.const_mul _) hint_rs, integral_const_mul,
    horig_zero, mul_zero, hrhs_sing_zero, add_zero, zero_add, ← heq_rd] at hint_eq
  exact hint_eq

private def UnfoldHaarProp_gu {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μQ₁ : NormOneQuotMeas F n) (c_rad : ℝ) : Prop :=
  ∀ Φ_fn : GL (Fin n) (AdeleRing (𝓞 F) F) → ℝ≥0∞,
    @Measurable _ _ (borel (GL (Fin n) (AdeleRing (𝓞 F) F))) _ Φ_fn →
    (let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
       borel (GL (Fin n) (AdeleRing (𝓞 F) F))
     let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
       borel (RightCosetQuotient (rationalNormOneGL F n))
     (∫⁻ g, Φ_fn g ∂adelicGLHaar F n) = ENNReal.ofReal c_rad * ∫⁻ x : Set.Ioi (0 : ℝ),
      (∫⁻ z_q, leftCosetEval (rationalNormOneGL F n) (fun g₁ ↦ ∑' γ : GL (Fin n) F,
        Φ_fn (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) z_q ∂μQ₁) ∂mulHaarPos)

private def RadialUnfoldRel_gu {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μQ₁ : NormOneQuotMeas F n) (c_rad : ℝ) (u : GL (Fin n) (AdeleRing (𝓞 F) F) → ℝ) : Prop :=
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (AdeleRing (𝓞 F) F))
  let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
    borel (RightCosetQuotient (rationalNormOneGL F n))
  (∀ (x : Set.Ioi (0 : ℝ)) (g₁ : adelicNormOneGL F n),
    Summable (fun γ ↦ u (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1))) ∧
  (∀ x, Integrable (leftCosetEval (rationalNormOneGL F n) (fun g₁ ↦ ∑' γ,
    u (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1))) μQ₁) ∧
  Integrable (fun x ↦ ∫ z_q, leftCosetEval (rationalNormOneGL F n) (fun g₁ ↦ ∑' γ,
    u (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) z_q ∂μQ₁) mulHaarPos ∧
  Integrable u (adelicGLHaar F n) ∧
  (∫ g, u g ∂adelicGLHaar F n) = c_rad * ∫ x, (∫ z_q, leftCosetEval (rationalNormOneGL F n)
    (fun g₁ ↦ ∑' γ, u (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) z_q ∂μQ₁)
      ∂mulHaarPos

private lemma nonneg_radial_unfold_gu {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μQ₁ : NormOneQuotMeas F n)
    (hfinQ₁ : @IsFiniteMeasure _ (borel (RightCosetQuotient (rationalNormOneGL F n))) μQ₁)
    {c_rad : ℝ} (hc_rad : 0 < c_rad) (hunfold_G : UnfoldHaarProp_gu μQ₁ c_rad)
    {H_z : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} {W_rad : Set.Ioi (0 : ℝ) → ℝ}
    (hW_int : Integrable W_rad mulHaarPos)
    (hHz_sum_le : ∀ (x : Set.Ioi (0 : ℝ)) (g₁ : adelicNormOneGL F n),
      Summable (fun γ : GL (Fin n) F ↦
        ‖H_z (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)‖) ∧
      (∑' γ : GL (Fin n) F,
        ‖H_z (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)‖) ≤ W_rad x)
    {u : GL (Fin n) (AdeleRing (𝓞 F) F) → ℝ}
    (hu_m : @Measurable _ _ (borel (GL (Fin n) (AdeleRing (𝓞 F) F))) _ u)
    (hu_nn : ∀ g, 0 ≤ u g) (hu_le : ∀ g, u g ≤ ‖H_z g‖) :
    RadialUnfoldRel_gu μQ₁ c_rad u := by
  dsimp only [RadialUnfoldRel_gu]
  let G := GL (Fin n) (AdeleRing (𝓞 F) F); let G₁ := adelicNormOneGL F n
  let Λ₁ := rationalNormOneGL F n
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace G₁ := borel G₁; have _ : BorelSpace G₁ := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient Λ₁) := borel (RightCosetQuotient Λ₁)
  have _ : BorelSpace (RightCosetQuotient Λ₁) := ⟨rfl⟩
  have _ : IsFiniteMeasure μQ₁ := hfinQ₁
  have _ : SecondCountableTopology G :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  have _ : SecondCountableTopology G₁ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology (RightCosetQuotient Λ₁) :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_rightCosetQuotient Λ₁
  have _ : DiscreteTopology Λ₁ := discreteTopology_rationalNormOneGL F n
  have _ : Countable (GL (Fin n) F) := countable_gl_rat_gu F n
  let Γ_G : Subgroup G := Λ₁.map G₁.subtype
  let _ : MeasurableSpace (RightCosetQuotient Γ_G) := borel (RightCosetQuotient Γ_G)
  have _ : BorelSpace (RightCosetQuotient Γ_G) := ⟨rfl⟩
  have hΓG_mem : ∀ k : Γ_G, ∃ y ∈ Λ₁, y.1 = k.1 := fun k ↦ by
    obtain ⟨y, hyΛ, hy⟩ := k.2; exact ⟨y, hyΛ, hy⟩
  have _ : DiscreteTopology Γ_G := DiscreteTopology.of_continuous_injective
    (f := fun k : Γ_G ↦ (⟨⟨k.1, by obtain ⟨y, _, hy⟩ := hΓG_mem k; exact hy ▸ y.2⟩,
      by obtain ⟨y, hyΛ, hy⟩ := hΓG_mem k; rwa [show (⟨k.1, _⟩ : G₁) = y from Subtype.ext hy.symm]⟩
      : Λ₁))
    (Topology.IsInducing.subtypeVal.continuous_iff.mpr
      (Topology.IsInducing.subtypeVal.continuous_iff.mpr continuous_subtype_val))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (Subtype.mk.inj h)))
  let ι_rad : Set.Ioi (0 : ℝ) × RightCosetQuotient Λ₁ → RightCosetQuotient Γ_G := fun p ↦
    Quotient.liftOn p.2 (fun g₁ ↦ Quotient.mk (QuotientGroup.rightRel Γ_G)
      (adelicRadialSection F n p.1 * g₁.1)) fun a b hab ↦ Quotient.sound <| by
        change QuotientGroup.rightRel Γ_G _ _; rw [QuotientGroup.rightRel_apply]
        have hr : (adelicRadialSection F n p.1 * b.1) * (adelicRadialSection F n p.1 * a.1)⁻¹ =
            (b * a⁻¹ : G₁).1 := by
          let ρx := adelicRadialSection F n p.1
          calc (ρx * b.1) * (ρx * a.1)⁻¹ = ρx * (b.1 * a.1⁻¹) * ρx⁻¹ := by group
            _ = (b.1 * a.1⁻¹) * (ρx * ρx⁻¹) := by
                rw [← mul_assoc (b.1 * a.1⁻¹),
                  ← adelicRadialSection_comm F n p.1 (b.1 * a.1⁻¹), mul_assoc]
            _ = (b * a⁻¹ : G₁).1 := by rw [mul_inv_cancel, mul_one]; rfl
        rw [hr]; exact ⟨b * a⁻¹,
          QuotientGroup.rightRel_apply.mp (hab : QuotientGroup.rightRel Λ₁ a b), rfl⟩
  have hι_cont : Continuous ι_rad := by
    have hq := IsOpenMap.isQuotientMap
      (IsOpenMap.prodMap (IsOpenMap.id (X := Set.Ioi (0 : ℝ)))
        (AdelicRankinSelberg.QuotientHaar.isOpenMap_rightCosetMk Λ₁))
      (continuous_id.prodMap continuous_quot_mk)
      (Function.surjective_id.prodMap Quotient.exists_rep)
    rw [hq.continuous_iff]
    exact continuous_quot_mk.comp (((continuous_adelicRadialSection F n).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))
  let S_G : G → ℝ := fun g ↦ ∑' γ : GL (Fin n) F, u (rationalGLHom (𝓞 F) F n γ * g)
  have hSG_inv : IsLeftSubgroupInvariant Γ_G S_G := by
    rintro _ ⟨γ₀, hγ₀, rfl⟩ g; obtain ⟨g₀, hg₀⟩ := mem_rationalNormOneGL_iff.mp hγ₀
    dsimp only [S_G]; conv_rhs => rw [← (Equiv.mulRight g₀).tsum_eq]
    refine tsum_congr fun γ ↦ ?_
    change u (rationalGLHom (𝓞 F) F n γ * (γ₀.1 * g)) = _
    rw [Equiv.coe_mulRight, hg₀, map_mul, mul_assoc]
  have hm_joint : Measurable (fun p : Set.Ioi (0 : ℝ) × RightCosetQuotient Λ₁ ↦
      leftCosetEval Λ₁ (fun g₁ ↦ ∑' γ : GL (Fin n) F,
        u (adelicRadialSection F n p.1 * rationalGLHom (𝓞 F) F n γ * g₁.1)) p.2) := by
    have hSG_m := measurable_leftCosetEval_of_discrete Γ_G hSG_inv
      (Measurable.tsum fun _ ↦ hu_m.comp (continuous_const.mul continuous_id).measurable)
    have heq : (fun p : Set.Ioi (0 : ℝ) × RightCosetQuotient Λ₁ ↦ leftCosetEval Λ₁
        (fun g₁ ↦ ∑' γ : GL (Fin n) F, u (adelicRadialSection F n p.1 *
          rationalGLHom (𝓞 F) F n γ * g₁.1)) p.2) = leftCosetEval Γ_G S_G ∘ ι_rad :=
      funext fun ⟨x, z_q⟩ ↦ by
        obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z_q
        rw [leftCosetEval_mk (inv_rad_gu u x), Function.comp_apply]
        change _ = leftCosetEval Γ_G S_G (Quotient.mk _ (adelicRadialSection F n x * g₁.1))
        rw [leftCosetEval_mk hSG_inv]; dsimp only [S_G]
        exact tsum_congr fun γ ↦ by rw [← mul_assoc, adelicRadialSection_comm F n x]
    rw [heq]; exact hSG_m.comp hι_cont.measurable
  have hsu : ∀ (x : Set.Ioi (0 : ℝ)) (g₁ : G₁), Summable (fun γ ↦ u (adelicRadialSection F n x *
      rationalGLHom (𝓞 F) F n γ * g₁.1)) :=
    fun x g₁ ↦ Summable.of_nonneg_of_le (fun _ ↦ hu_nn _) (fun _ ↦ hu_le _) (hHz_sum_le x g₁).1
  have hint_x : ∀ x, Integrable (leftCosetEval Λ₁ (fun g₁ ↦ ∑' γ,
      u (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1))) μQ₁ := fun x ↦
    (integrable_const (W_rad x)).mono'
      (measurable_leftCosetEval_of_discrete Λ₁ (inv_rad_gu u x)
        (Measurable.tsum fun _ ↦ hu_m.comp
          (continuous_const.mul continuous_subtype_val).measurable)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z_q ↦ by
        obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z_q
        rw [leftCosetEval_mk (inv_rad_gu u x), Real.norm_of_nonneg (tsum_nonneg fun _ ↦ hu_nn _)]
        exact ((hsu x g₁).tsum_le_tsum (fun _ ↦ hu_le _) (hHz_sum_le x g₁).1).trans
          (hHz_sum_le x g₁).2)
  let I_u : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ ∫ z_q, leftCosetEval Λ₁ (fun g₁ ↦ ∑' γ,
    u (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) z_q ∂μQ₁
  have hIu_nn : ∀ x, 0 ≤ I_u x := fun x ↦ integral_nonneg fun z_q ↦ by
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z_q
    rw [leftCosetEval_mk (inv_rad_gu u x)]; exact tsum_nonneg fun _ ↦ hu_nn _
  have hIu_int : Integrable I_u mulHaarPos :=
    (hW_int.const_mul (μQ₁.real Set.univ)).mono'
      (hm_joint.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hIu_nn x)]
        have hm := integral_mono (hint_x x) (integrable_const (W_rad x)) fun z_q ↦ by
          obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z_q; rw [leftCosetEval_mk (inv_rad_gu u x)]
          exact ((hsu x g₁).tsum_le_tsum (fun _ ↦ hu_le _) (hHz_sum_le x g₁).1).trans
            (hHz_sum_le x g₁).2
        rwa [integral_const, smul_eq_mul] at hm)
  have hlin := hunfold_G (fun g ↦ ENNReal.ofReal (u g)) hu_m.ennreal_ofReal
  have dinner : ∀ x, (∫⁻ z_q, leftCosetEval (rationalNormOneGL F n) (fun g₁ ↦ ∑' γ : GL (Fin n) F,
      ENNReal.ofReal (u (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)))
      z_q ∂μQ₁) = ENNReal.ofReal (I_u x) := fun x ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (hint_x x) (Filter.Eventually.of_forall fun z_q ↦ by
      obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z_q; rw [leftCosetEval_mk (inv_rad_gu u x)]
      exact tsum_nonneg fun _ ↦ hu_nn _)]
    refine lintegral_congr fun z_q ↦ ?_
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z_q
    rw [leftCosetEval_mk (inv_rad_gu (fun g ↦ ENNReal.ofReal (u g)) x),
      leftCosetEval_mk (inv_rad_gu u x),
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hu_nn _) (hsu x g₁)]
  change (∫⁻ g, ENNReal.ofReal (u g) ∂adelicGLHaar F n) = ENNReal.ofReal c_rad *
    ∫⁻ x : Set.Ioi (0 : ℝ), (∫⁻ z_q, leftCosetEval (rationalNormOneGL F n)
      (fun g₁ ↦ ∑' γ : GL (Fin n) F,
        ENNReal.ofReal (u (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)))
      z_q ∂μQ₁) ∂mulHaarPos at hlin
  simp_rw [dinner] at hlin
  rw [← ofReal_integral_eq_lintegral_ofReal hIu_int (Filter.Eventually.of_forall hIu_nn),
    ← ENNReal.ofReal_mul hc_rad.le] at hlin
  have hu_int : Integrable u (adelicGLHaar F n) := ⟨hu_m.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hu_nn), hlin]
    exact ENNReal.ofReal_lt_top⟩
  refine ⟨hsu, hint_x, hIu_int, hu_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hu_nn)
    hu_m.aestronglyMeasurable, hlin,
    ENNReal.toReal_ofReal (mul_nonneg hc_rad.le (integral_nonneg hIu_nn))]

private lemma integral_adelicGLHaar_eq_globalZetaIntegral_gu {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (hn : 1 ≤ n) (μQ₁ : NormOneQuotMeas F n)
    (hfinQ₁ : @IsFiniteMeasure _ (borel (RightCosetQuotient (rationalNormOneGL F n))) μQ₁)
    {c_rad : ℝ} (hc_rad : 0 < c_rad) (hunfold_G : UnfoldHaarProp_gu μQ₁ c_rad)
    (Φ : AdelicVecSchwartz F (n * n))
    {φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hφ : IsCuspidalDecayProfile φ)
    {z : ℂ} (hz : godementConvAbscissa F n < z.re) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := borel _
    Integrable (fun g ↦ Φ (matToVec g.val) * φ g * normPower (glAdelicModulus F g) z)
      (adelicGLHaar F n) ∧
    (∫ g, Φ (matToVec g.val) * φ g * normPower (glAdelicModulus F g) z ∂adelicGLHaar F n) =
      (c_rad : ℂ) *
        globalZetaIntegral mulHaarPos posNorm (godementRadialKernel_gu μQ₁ Φ φ) (fun _ ↦ 1) z := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F); let G₁ := adelicNormOneGL F n
  let Λ₁ := rationalNormOneGL F n
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace G₁ := borel G₁; have _ : BorelSpace G₁ := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient Λ₁) := borel (RightCosetQuotient Λ₁)
  have _ : BorelSpace (RightCosetQuotient Λ₁) := ⟨rfl⟩
  have _ : IsFiniteMeasure μQ₁ := hfinQ₁
  have _ : SecondCountableTopology G :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  have _ : SecondCountableTopology G₁ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : DiscreteTopology Λ₁ := discreteTopology_rationalNormOneGL F n
  have _ : Countable (GL (Fin n) F) := countable_gl_rat_gu F n
  let H_z : G → ℂ := fun g ↦ Φ (matToVec g.val) * φ g * normPower (glAdelicModulus F g) z
  have hmod_cont : Continuous (glAdelicModulus F (n := n)) := by
    rw [show glAdelicModulus F (n := n) = fun g ↦ ((glAdelicNorm F n g : ℝ≥0) : ℝ) from
      funext fun g ↦ by rw [glAdelicModulus_def, ← glAdelicNorm_apply F]]
    exact NNReal.continuous_coe.comp (Units.continuous_val.comp (continuous_glAdelicNorm F n))
  have hHz_cont : Continuous H_z :=
    ((Φ.continuous.comp ((continuous_matToVec_const_mul_gu
      (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))).congr
      fun g ↦ by rw [Matrix.one_mul])).mul hφ.1).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (Real.continuousOn_log.comp_continuous hmod_cont fun g ↦ (glAdelicModulus_pos F g).ne'))))
  have hHz_eval : ∀ (x : Set.Ioi (0 : ℝ)) (γ : GL (Fin n) F) (g₁ : G₁),
      H_z (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1) =
        Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix γ.val *
          (adelicRadialSection F n x * g₁.1).val)) *
          φ (adelicRadialSection F n x * g₁.1) * normPower (posNorm x) z := fun x γ g₁ ↦ by
    have hmod_r : glAdelicModulus F (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1) =
        posNorm x := by
      rw [adelicRadialSection_comm F n x, mul_assoc,
        show rationalGLHom (𝓞 F) F n γ = glDiagonal F γ from Units.ext (Matrix.ext fun i j ↦
          (rationalGLHom_val_apply (𝓞 F) F n γ i j).trans (coe_glDiagonal_apply F γ i j).symm),
        glAdelicModulus_rat_mul_left, glAdelicModulus_mul, glAdelicModulus_def,
        ← glAdelicNorm_apply F, glAdelicNorm_adelicRadialSection F hn x,
        glAdelicModulus_def, ← glAdelicNorm_apply F, mem_adelicNormOneGL_iff.mp g₁.2,
        Units.val_one, NNReal.coe_one, mul_one]
    dsimp only [H_z]
    rw [hmod_r, adelicRadialSection_comm F n x (rationalGLHom (𝓞 F) F n γ),
      mul_assoc (rationalGLHom (𝓞 F) F n γ), hφ.2.1 γ, Units.val_mul]
    rfl
  let r_lat : ℕ := Module.finrank ℝ (Fin (n * n) → NumberField.mixedEmbedding.mixedSpace F) + 1
  obtain ⟨N_up, hN_up⟩ := exists_nat_ge (z.re + 1)
  obtain ⟨hmat_up, ⟨C_low, hC_low, K_low, hmat_low⟩, _⟩ := exists_matTheta_mahler_bounds hn Φ
  obtain ⟨C_up, hC_up, K_up, hup_spec⟩ := hmat_up N_up
  obtain ⟨C_φu, _, hφ_u⟩ := hφ.2.2.2 K_up; obtain ⟨C_φl, _, hφ_l⟩ := hφ.2.2.2 K_low
  let W_rad : Set.Ioi (0 : ℝ) → ℝ := fun x ↦
    if 1 ≤ x.1 then C_up * C_φu * ((x.1 ^ N_up)⁻¹) * x.1 ^ z.re
    else C_low * C_φl * ((x.1 ^ r_lat)⁻¹) * x.1 ^ z.re
  have hHz_sum_le : ∀ (x : Set.Ioi (0 : ℝ)) (g₁ : G₁),
      Summable (fun γ : GL (Fin n) F ↦
        ‖H_z (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)‖) ∧
      (∑' γ : GL (Fin n) F,
        ‖H_z (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)‖) ≤ W_rad x := by
    intro x g₁
    let inj_gl : GL (Fin n) F → {M : Matrix (Fin n) (Fin n) F // M ≠ 0} :=
      fun γ ↦ ⟨γ.val, gl_ne_zero_gu hn γ⟩
    have hinj : Function.Injective inj_gl := fun _ _ h ↦ Units.ext (congrArg Subtype.val h)
    let f_mat : Matrix (Fin n) (Fin n) F → ℝ := fun M ↦
      ‖Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix M *
        (adelicRadialSection F n x * g₁.1).val))‖
    have hsb : Summable f_mat := (summable_norm_adelicMatSchwartz_bimul Φ 1
      (adelicRadialSection F n x * g₁.1)).congr fun _ ↦ by rw [Units.val_one, Matrix.one_mul]
    have hsnz := hsb.comp_injective
      (Subtype.val_injective (p := fun M : Matrix (Fin n) (Fin n) F ↦ M ≠ 0))
    have hpt_n : ∀ γ, ‖H_z (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)‖ =
        ((f_mat ∘ Subtype.val) ∘ inj_gl) γ *
          (‖φ (adelicRadialSection F n x * g₁.1)‖ * x.1 ^ z.re) := fun γ ↦ by
      rw [hHz_eval, show posNorm x = x.1 from rfl, norm_mul, norm_mul, norm_normPower x.2,
        mul_assoc]; rfl
    refine ⟨by simp_rw [hpt_n]; exact (hsnz.comp_injective hinj).mul_right _, ?_⟩
    simp_rw [hpt_n]; rw [tsum_mul_right]
    have hgl_le := Summable.tsum_le_tsum_of_inj (f := (f_mat ∘ Subtype.val) ∘ inj_gl)
      (g := f_mat ∘ Subtype.val) inj_gl hinj (fun _ _ ↦ norm_nonneg _)
      (fun _ ↦ le_rfl) (hsnz.comp_injective hinj) hsnz
    have hnn_rhs : 0 ≤ ‖φ (adelicRadialSection F n x * g₁.1)‖ * x.1 ^ z.re :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg x.2.le _)
    dsimp only [W_rad]; by_cases hx1 : 1 ≤ x.1
    · rw [ite_eq_left hx1]; have hmp := pow_pos (mahlerHeight_pos g₁.1) K_up
      calc _ ≤ (C_up * (mahlerHeight g₁.1) ^ K_up * ((x.1 ^ N_up)⁻¹)) *
            (C_φu * (((mahlerHeight g₁.1) ^ K_up)⁻¹) * x.1 ^ z.re) :=
            mul_le_mul (hgl_le.trans (hup_spec x g₁ hx1))
              (mul_le_mul_of_nonneg_right (hφ_u x g₁) (Real.rpow_nonneg x.2.le _)) hnn_rhs
              (mul_nonneg (mul_nonneg hC_up.le hmp.le) (inv_nonneg.mpr (pow_nonneg x.2.le _)))
        _ = C_up * C_φu * ((x.1 ^ N_up)⁻¹) * x.1 ^ z.re *
              ((mahlerHeight g₁.1) ^ K_up * ((mahlerHeight g₁.1) ^ K_up)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hmp.ne', mul_one]
    · rw [ite_eq_right hx1]; have hmp := pow_pos (mahlerHeight_pos g₁.1) K_low
      calc _ ≤ (C_low * (mahlerHeight g₁.1) ^ K_low * ((x.1 ^ r_lat)⁻¹)) *
            (C_φl * (((mahlerHeight g₁.1) ^ K_low)⁻¹) * x.1 ^ z.re) :=
            mul_le_mul (hgl_le.trans (hmat_low x g₁ (le_of_not_ge hx1)))
              (mul_le_mul_of_nonneg_right (hφ_l x g₁) (Real.rpow_nonneg x.2.le _)) hnn_rhs
              (mul_nonneg (mul_nonneg hC_low.le hmp.le) (inv_nonneg.mpr (pow_nonneg x.2.le _)))
        _ = C_low * C_φl * ((x.1 ^ r_lat)⁻¹) * x.1 ^ z.re *
              ((mahlerHeight g₁.1) ^ K_low * ((mahlerHeight g₁.1) ^ K_low)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hmp.ne', mul_one]
  have hW_int : Integrable W_rad mulHaarPos := by
    have hexp_val : ∀ u : ℝ, (expMeasEquiv u).1 = Real.exp u := fun _ ↦ rfl
    have hmp_exp : MeasurePreserving expMeasEquiv MeasureTheory.volume mulHaarPos :=
      ⟨expMeasEquiv.measurable, rfl⟩
    rw [← hmp_exp.integrable_comp_emb expMeasEquiv.measurableEmbedding, ← integrableOn_univ,
      ← Set.Iio_union_Ici (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · let δ_z : ℝ := z.re - (r_lat : ℝ)
      have hδ : 0 < δ_z := sub_pos.mpr (show (r_lat : ℝ) < z.re from hz)
      let sc : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ δ_z hδ.ne'
      have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (δ_z * u)) (Set.Iic 0) MeasureTheory.volume := by
        have hm : IntegrableOn Real.exp (Set.Iic 0) (Measure.map sc MeasureTheory.volume) := by
          change IntegrableOn Real.exp _ (Measure.map (δ_z * ·) _)
          rw [Real.map_volume_mul_left hδ.ne', IntegrableOn, Measure.restrict_smul]
          exact (integrableOn_exp_Iic 0).smul_measure ENNReal.ofReal_ne_top
        rw [show Set.Iic (0 : ℝ) = sc ⁻¹' Set.Iic 0 by
          ext u; change u ≤ 0 ↔ δ_z * u ≤ 0
          exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hδ.le h,
            fun h ↦ nonpos_of_mul_nonpos_right h hδ⟩]
        exact sc.toMeasurableEquiv.measurableEmbedding.integrableOn_map_iff.mp hm
      refine IntegrableOn.congr_fun ((h1.mono_set Set.Iio_subset_Iic_self).const_mul (C_low * C_φl))
        (fun u (hu : u < 0) ↦ ?_) measurableSet_Iio
      dsimp only [Function.comp_apply, W_rad, δ_z]
      rw [hexp_val, ite_eq_right (not_le.mpr (Real.exp_lt_one_iff.mpr hu))]
      have hp := Real.exp_pos u
      rw [← Real.rpow_natCast, ← Real.rpow_neg hp.le, mul_assoc (C_low * C_φl), ← Real.rpow_add hp,
        Real.rpow_def_of_pos hp, Real.log_exp]; congr 2; ring
    · have hexp_n : IntegrableOn (fun u : ℝ ↦ (C_up * C_φu) * Real.exp (-u))
          (Set.Ici 0) MeasureTheory.volume := by
        refine ((show IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ici 0) _ from ?_)).const_mul _
        rw [show Set.Ici (0 : ℝ) = (Homeomorph.neg ℝ) ⁻¹' Set.Iic 0 by ext; simp [Homeomorph.neg]]
        exact ((Measure.measurePreserving_neg MeasureTheory.volume).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).mpr (integrableOn_exp_Iic 0)
      have hm_up : Measurable (fun u : ℝ ↦ (C_up * C_φu) * Real.exp ((z.re - (N_up : ℝ)) * u)) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).measurable
      refine IntegrableOn.congr_fun (hexp_n.mono' hm_up.aestronglyMeasurable ?_)
        (fun u (hu : 0 ≤ u) ↦ ?_) measurableSet_Ici
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by have hu0 : 0 ≤ u := hu; nlinarith)) (by positivity)
      · dsimp only [Function.comp_apply, W_rad]; rw [hexp_val, ite_eq_left (Real.one_le_exp hu)]
        have hp := Real.exp_pos u
        rw [← Real.rpow_natCast, ← Real.rpow_neg hp.le, mul_assoc (C_up * C_φu), ← Real.rpow_add hp,
          Real.rpow_def_of_pos hp, Real.log_exp]; congr 2; ring
  have h_nn : ∀ {u : G → ℝ}, Measurable u → (∀ g, 0 ≤ u g) → (∀ g, u g ≤ ‖H_z g‖) →
      RadialUnfoldRel_gu μQ₁ c_rad u :=
    fun hu_m hu_nn hu_le ↦ nonneg_radial_unfold_gu μQ₁ hfinQ₁ hc_rad hunfold_G hW_int hHz_sum_le
      hu_m hu_nn hu_le
  obtain ⟨_, hint_norm_x, _, hint_norm_G, _⟩ :=
    h_nn hHz_cont.norm.measurable (fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl)
  have hHz_int : Integrable H_z (adelicGLHaar F n) :=
    hint_norm_G.mono' hHz_cont.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  have h_real : ∀ {u : G → ℝ}, Measurable u → (∀ g, |u g| ≤ ‖H_z g‖) →
      RadialUnfoldRel_gu μQ₁ c_rad u := by
    intro u hu_m hu_abs
    let u_p : G → ℝ := fun g ↦ max (u g) 0; let u_m : G → ℝ := fun g ↦ max (-u g) 0
    have hp := h_nn (u := u_p) (hu_m.max measurable_const) (fun _ ↦ le_max_right _ _)
      (fun g ↦ max_le ((le_abs_self _).trans (hu_abs g)) (norm_nonneg _))
    have hm := h_nn (u := u_m) (hu_m.neg.max measurable_const) (fun _ ↦ le_max_right _ _)
      (fun g ↦ max_le ((neg_le_abs _).trans (hu_abs g)) (norm_nonneg _))
    have hsub : ∀ g, u g = u_p g - u_m g := fun g ↦ by
      dsimp [u_p, u_m]; rcases le_total 0 (u g) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hsu : ∀ (x : Set.Ioi (0 : ℝ)) (g₁ : G₁), Summable (fun γ ↦ u (adelicRadialSection F n x *
        rationalGLHom (𝓞 F) F n γ * g₁.1)) :=
      fun x g₁ ↦ ((hp.1 x g₁).sub (hm.1 x g₁)).congr fun _ ↦ (hsub _).symm
    have hcx : ∀ x, leftCosetEval Λ₁ (fun g₁ ↦ ∑' γ,
        u (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) =
        fun z_q ↦ leftCosetEval Λ₁ (fun g₁ ↦ ∑' γ,
          u_p (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) z_q -
        leftCosetEval Λ₁ (fun g₁ ↦ ∑' γ,
          u_m (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) z_q := fun x ↦
      funext fun z_q ↦ by
        obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z_q
        rw [leftCosetEval_mk (inv_rad_gu u x), leftCosetEval_mk (inv_rad_gu u_p x),
          leftCosetEval_mk (inv_rad_gu u_m x), ← (hp.1 x g₁).tsum_sub (hm.1 x g₁)]
        exact tsum_congr fun _ ↦ hsub _
    have hIx : (fun x ↦ ∫ z_q, leftCosetEval Λ₁ (fun g₁ ↦ ∑' γ,
        u (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) z_q ∂μQ₁) =
        fun x ↦ (∫ z_q, leftCosetEval Λ₁ (fun g₁ ↦ ∑' γ,
          u_p (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) z_q ∂μQ₁) -
        ∫ z_q, leftCosetEval Λ₁ (fun g₁ ↦ ∑' γ,
          u_m (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) z_q ∂μQ₁ :=
      funext fun x ↦ by rw [hcx x, integral_sub (hp.2.1 x) (hm.2.1 x)]
    refine ⟨hsu, fun x ↦ (hcx x) ▸ (hp.2.1 x).sub (hm.2.1 x), hIx ▸ hp.2.2.1.sub hm.2.2.1,
      (funext hsub) ▸ hp.2.2.2.1.sub hm.2.2.2.1, ?_⟩
    rw [hIx, integral_sub hp.2.2.1 hm.2.2.1, funext hsub, integral_sub hp.2.2.2.1 hm.2.2.2.1,
      hp.2.2.2.2, hm.2.2.2.2, mul_sub]
  let H_re : G → ℝ := fun g ↦ (H_z g).re; let H_im : G → ℝ := fun g ↦ (H_z g).im
  have hre := h_real (u := H_re) (Complex.continuous_re.measurable.comp hHz_cont.measurable)
    (fun g ↦ Complex.abs_re_le_norm (H_z g))
  have him := h_real (u := H_im) (Complex.continuous_im.measurable.comp hHz_cont.measurable)
    (fun g ↦ Complex.abs_im_le_norm (H_z g))
  refine ⟨hHz_int, ?_⟩
  let S_Hz : Set.Ioi (0 : ℝ) → G₁ → ℂ := fun x g₁ ↦
    ∑' γ, H_z (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)
  have hSHz_s : ∀ (x : Set.Ioi (0 : ℝ)) (g₁ : G₁),
      Summable (fun γ ↦ H_z (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) :=
    fun x g₁ ↦ (hHz_sum_le x g₁).1.of_norm
  have hSHz_int : ∀ x, Integrable (leftCosetEval Λ₁ (S_Hz x)) μQ₁ := fun x ↦
    (hint_norm_x x).mono'
      (measurable_leftCosetEval_of_discrete Λ₁ (inv_rad_gu H_z x)
        (measurable_tsum_complex_gu
          (fun _ ↦ hHz_cont.measurable.comp
            (continuous_const.mul continuous_subtype_val).measurable)
          (hSHz_s x))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z_q ↦ by
        obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z_q
        rw [leftCosetEval_mk (inv_rad_gu H_z x),
          leftCosetEval_mk (inv_rad_gu (fun g ↦ ‖H_z g‖) x)]
        exact norm_tsum_le_tsum_norm (hHz_sum_le x g₁).1)
  let J_z : Set.Ioi (0 : ℝ) → ℂ :=
    fun x ↦ godementRadialKernel_gu μQ₁ Φ φ x * 1 * normPower (posNorm x) z
  have hJz_eq : ∀ x, J_z x = ∫ z_q, leftCosetEval Λ₁ (S_Hz x) z_q ∂μQ₁ := fun x ↦ by
    dsimp only [J_z, godementRadialKernel_gu]; rw [mul_one, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z_q ↦ ?_)
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z_q; dsimp only [S_Hz]
    rw [leftCosetEval_mk (isLeftInv_godementIntegrand_gu Φ hφ x),
      leftCosetEval_mk (inv_rad_gu H_z x)]
    have hs_gl : Summable (fun γ : GL (Fin n) F ↦
        Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix γ.val *
          (adelicRadialSection F n x * g₁.1).val))) :=
      Summable.of_norm ((((summable_norm_adelicMatSchwartz_bimul Φ 1
        (adelicRadialSection F n x * g₁.1)).congr fun _ ↦ by
          rw [Units.val_one, Matrix.one_mul]).comp_injective
          (fun _ _ h ↦ Units.ext h)).congr fun _ ↦ rfl)
    rw [← hs_gl.tsum_mul_right, ← (hs_gl.mul_right _).tsum_mul_right]
    exact tsum_congr fun γ ↦ (hHz_eval x γ g₁).symm
  let re_rad : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ ∫ z_q, leftCosetEval Λ₁ (fun g₁ ↦ ∑' γ,
    H_re (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) z_q ∂μQ₁
  let im_rad : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ ∫ z_q, leftCosetEval Λ₁ (fun g₁ ↦ ∑' γ,
    H_im (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) z_q ∂μQ₁
  have hJz_re : ∀ x, Complex.reCLM (J_z x) = re_rad x := fun x ↦ by
    rw [hJz_eq x, ← Complex.reCLM.integral_comp_comm (hSHz_int x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z_q ↦ ?_)
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z_q; dsimp only [S_Hz]
    rw [leftCosetEval_mk (inv_rad_gu H_z x), leftCosetEval_mk (inv_rad_gu H_re x),
      Complex.reCLM.map_tsum (hSHz_s x g₁)]; rfl
  have hJz_im : ∀ x, Complex.imCLM (J_z x) = im_rad x := fun x ↦ by
    rw [hJz_eq x, ← Complex.imCLM.integral_comp_comm (hSHz_int x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z_q ↦ ?_)
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z_q; dsimp only [S_Hz]
    rw [leftCosetEval_mk (inv_rad_gu H_z x), leftCosetEval_mk (inv_rad_gu H_im x),
      Complex.imCLM.map_tsum (hSHz_s x g₁)]; rfl
  have hJz_decomp : J_z = fun x ↦
      Complex.ofRealCLM (re_rad x) + Complex.ofRealCLM (im_rad x) * Complex.I :=
    funext fun x ↦ by rw [← hJz_re x, ← hJz_im x]; exact (Complex.re_add_im (J_z x)).symm
  have hJz_int : Integrable J_z mulHaarPos := hJz_decomp ▸
    (Complex.ofRealCLM.integrable_comp hre.2.2.1).add
      ((Complex.ofRealCLM.integrable_comp him.2.2.1).mul_const Complex.I)
  rw [globalZetaIntegral_def, show posRegion posNorm = Set.univ from
    Set.eq_univ_of_forall fun x ↦ mem_posRegion_iff.mpr x.2, Measure.restrict_univ]
  change _ = (c_rad : ℂ) * ∫ x, J_z x ∂mulHaarPos
  refine Complex.ext ?_ ?_
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change Complex.reCLM (∫ g, H_z g ∂_) = c_rad * Complex.reCLM (∫ x, J_z x ∂_)
    rw [← Complex.reCLM.integral_comp_comm hHz_int, ← Complex.reCLM.integral_comp_comm hJz_int]
    simp_rw [hJz_re]; exact hre.2.2.2.2
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change Complex.imCLM (∫ g, H_z g ∂_) = c_rad * Complex.imCLM (∫ x, J_z x ∂_)
    rw [← Complex.imCLM.integral_comp_comm hHz_int, ← Complex.imCLM.integral_comp_comm hJz_int]
    simp_rw [hJz_im]; exact him.2.2.2.2

/-- **Entire Continuation of Global Adelic Godement–Jacquet Matrix Zeta Integrals ($n \ge 2$)**:
for any unitary cuspidal automorphic representation $(\omega, \pi)$ of $\mathrm{GL}_n(\mathbb{A}_F)$
with $n \ge 2$, any smoothed cusp form `smoothCuspForm ω π ψ Kf v`, and any global matrix
Schwartz–Bruhat function `Φ : AdelicVecSchwartz F (n * n)`, there exists an entire function
`Z_ext : ℂ → ℂ` (`AnalyticOnNhd ℂ Z_ext Set.univ` and `Differentiable ℂ Z_ext`) that agrees on the
right half-plane `{z : ℂ | godementConvAbscissa F n < z.re}` with the absolutely convergent global
Godement–Jacquet matrix zeta integral over `adelicGLHaar F n`. -/
theorem exists_entire_godementZeta_eqOn_rightHalfPlane
    {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 2 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (v : H) (Φ : AdelicVecSchwartz F (n * n)) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    ∃ Z_ext : ℂ → ℂ,
      AnalyticOnNhd ℂ Z_ext Set.univ ∧
      Differentiable ℂ Z_ext ∧
      ∀ z : ℂ, godementConvAbscissa F n < z.re →
        Integrable (fun g ↦ Φ (matToVec g.val) * smoothCuspForm ω π ψ Kf v g *
          normPower (glAdelicModulus F g) z) (adelicGLHaar F n) ∧
        Z_ext z = ∫ g, Φ (matToVec g.val) * smoothCuspForm ω π ψ Kf v g *
          normPower (glAdelicModulus F g) z ∂adelicGLHaar F n := by
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (AdeleRing (𝓞 F) F))
  have hn1 : 1 ≤ n := by omega
  obtain ⟨μQ, _, _, _, _, hposQ, hfinQ, hinvQ, _⟩ := exists_dense_model_smoothCuspForm hπ
  obtain ⟨μQ₁, c_rad, hc_rad, _, hfinQ₁, _, hcontra_μQ₁, hunfold_G, htower_Q₁⟩ :=
    exists_adelicNormOneQuotientMeasure F hn1 μQ hposQ hfinQ hinvQ
  obtain ⟨hF₀, hF₀_dual⟩ := isCuspidalDecayProfile_smoothCuspForm hn1 hπ hψ hKf v
  let F₀ := smoothCuspForm ω π ψ Kf v
  let F₀Dual := fun g ↦ F₀ (contragredientGL g)
  let ΦDual := adelicMatTranspose (adelicMatFourier Φ)
  let K := godementRadialKernel_gu μQ₁ Φ F₀
  let KDual := godementRadialKernel_gu μQ₁ ΦDual F₀Dual
  let φ_one : Set.Ioi (0 : ℝ) → ℂ := fun _ ↦ 1
  have hK := hasRapidNormDecay_godementRadialKernel_gu hn1 μQ₁ hfinQ₁ Φ hF₀
  have hKDual := hasRapidNormDecay_godementRadialKernel_gu hn1 μQ₁ hfinQ₁ ΦDual hF₀_dual
  have hdiff_c := differentiable_completedZetaExt n hK hKDual
    (φ := φ_one) (φDual := φ_one) (M := 1) (MDual := 1)
    aestronglyMeasurable_const (fun _ ↦ by change ‖(1 : ℂ)‖ ≤ 1; rw [norm_one])
    aestronglyMeasurable_const (fun _ ↦ by change ‖(1 : ℂ)‖ ≤ 1; rw [norm_one])
  let Z_ext : ℂ → ℂ :=
    fun z ↦ (c_rad : ℂ) * completedZetaExt mulHaarPos posNorm n K KDual φ_one φ_one z
  have hZ_diff : Differentiable ℂ Z_ext := hdiff_c.const_mul (c_rad : ℂ)
  refine ⟨Z_ext, fun z _ ↦ hZ_diff.analyticAt z, hZ_diff, fun z hz ↦ ?_⟩
  obtain ⟨hint_z, hunf_z⟩ := integral_adelicGLHaar_eq_globalZetaIntegral_gu hn1 μQ₁ hfinQ₁
    hc_rad hunfold_G Φ hF₀ hz
  refine ⟨hint_z, ?_⟩
  rw [hunf_z]; dsimp only [Z_ext]; congr 1
  exact (globalZetaIntegral_eq_completedZetaExt_of_theta_inversion posInv measurePreserving_posInv
    (fun _ _ ↦ rfl) (fun x _ ↦ x.2) mulHaarPos_unit_eq_zero hK hKDual (M := 1) (MDual := 1)
    aestronglyMeasurable_const (fun _ ↦ by rw [norm_one])
    aestronglyMeasurable_const (fun _ ↦ by rw [norm_one])
    (fun x _ ↦ by
      change K x * 1 = normPower (posNorm x) (-(n : ℂ)) * (KDual (posInv x) * 1)
      rw [mul_one, mul_one]
      exact godementRadialKernel_theta_inversion_gu hn μQ₁ hfinQ₁ hcontra_μQ₁ htower_Q₁
        Φ hF₀ hF₀_dual x) z).symm
end NonsingularKernelAndThetaInversion
end AutomorphicForm.RankinSelberg.CuspidalStandardL

end PaperLib
