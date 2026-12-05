/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.AdelicGaussian
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.GodementParabolicUnfolding
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicHaarUnimodular
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicMatrixPoisson
import PaperLib.NumberTheory.Automorphic.RankinSelberg.GodementThetaDecay
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Adelic Godement–Jacquet Singular and Origin Matrix Strata Vanishing ($n \ge 2$)

Establishes identical vanishing of all singular matrix rank strata ($1 \le s < n$) and of the
origin cuspidal period ($n \ge 2$) on $\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)^1$.

## Main declarations

- `AutomorphicForm.RankinSelberg.CuspidalStandardL.exists_zero_vanishing_nonZero_fourier_test`

## Source correspondence

Godement–Jacquet (1972), §12–§13: parabolic constant-term vanishing of singular matrix orbits and
vector-Poisson elimination of the zero-matrix orbital term for $n \ge 2$.

## Source clarifications

None.
-/
public noncomputable section

open AutomorphicForm
open PaperLib.AutomorphicForm hiding
  glOfAdicCompletion_val_apply glOfAdicCompletion_val_snd_of_ne
  glOfCompletion_val_apply glOfCompletion_val_fst_of_ne

open Complex Filter Function IsDedekindDomain Matrix MeasureTheory Measure Module NumberField
open NumberField.AdelicTheta.Global NumberField.InfinitePlace Set Topology TauCeti
open TauCeti.GlobalNumberFields PaperLib.GodementJacquet.MellinContinuation
open PaperLib.GodementJacquet.ParabolicRank
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal NumberField NumberField.AdeleRing
open scoped NumberField.AdelicTheta.Global Pointwise SchwartzMap nonZeroDivisors

namespace PaperLib

open GodementJacquet.StandardL AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.CuspidalStandardL
/-- Second-countable topology on `ℂ` via `ℝ × ℝ`. -/
noncomputable local instance instSecondCountableComplexGSV : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology
section SingularAndOriginVanishing
lemma posInv_posInv_gu (x : Set.Ioi (0 : ℝ)) : posInv (posInv x) = x :=
  Subtype.ext (inv_inv x.1)

private def col0Mat_gu {n : ℕ} {R : Type*} [Zero R] (i₀ : Fin n) (w : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j = i₀ then w i else 0

lemma hsing_gl_gu {F : Type*} [Field F] {n : ℕ} (g₀ : GL (Fin n) F)
    {M : Matrix (Fin n) (Fin n) F} (hM : M ∈ singularRankStrata n F) :
    g₀.val * M ∈ singularRankStrata n F := by
  rw [mem_singularRankStrata_iff,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp g₀.isUnit)]
  exact mem_singularRankStrata_iff.mp hM

lemma inv_and_int_phi_gu {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μQ₁ : NormOneQuotMeas F n)
    (hfinQ₁ : @IsFiniteMeasure _ (borel (RightCosetQuotient (rationalNormOneGL F n))) μQ₁)
    {φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hφ : IsCuspidalDecayProfile φ)
    (x : Set.Ioi (0 : ℝ)) :
    let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) := borel _
    IsLeftSubgroupInvariant (rationalNormOneGL F n)
      (fun g₁ : adelicNormOneGL F n ↦ φ (adelicRadialSection F n x * g₁.1)) ∧
    Integrable (leftCosetEval (rationalNormOneGL F n)
      (fun g₁ ↦ φ (adelicRadialSection F n x * g₁.1))) μQ₁ := by
  let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) := borel _
  have _ : BorelSpace (RightCosetQuotient (rationalNormOneGL F n)) := ⟨rfl⟩
  have _ : IsFiniteMeasure μQ₁ := hfinQ₁
  have hinv : IsLeftSubgroupInvariant (rationalNormOneGL F n)
      (fun g₁ : adelicNormOneGL F n ↦ φ (adelicRadialSection F n x * g₁.1)) := fun γ₀ hγ₀ g₁ ↦ by
    obtain ⟨g₀, hg₀⟩ := mem_rationalNormOneGL_iff.mp hγ₀; dsimp only; rw [Subgroup.coe_mul]
    rw [← mul_assoc, adelicRadialSection_comm F n x γ₀.1, mul_assoc, hg₀, hφ.2.1 g₀]
  obtain ⟨C_φ0, _, hφ_d0⟩ := hφ.2.2.2 0
  refine ⟨hinv, (integrable_const C_φ0).mono'
    (continuous_def.mpr fun U hU ↦ isOpen_coinduced.mpr <| by
      change IsOpen ((leftCosetEval (rationalNormOneGL F n) _ ∘ Quotient.mk _) ⁻¹' U)
      rw [show leftCosetEval (rationalNormOneGL F n) _ ∘ Quotient.mk _ = _ from
        funext (leftCosetEval_mk hinv)]
      exact hU.preimage
        (hφ.1.comp (continuous_const.mul continuous_subtype_val))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by
      obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z
      rw [leftCosetEval_mk hinv]; simpa using hφ_d0 x g₁)⟩

private lemma integral_leftMat_rankStratum_eq_zero_gu {F : Type*} [Field F] [NumberField F]
    {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    (μQ₁ : NormOneQuotMeas F n)
    (hfinQ₁ : @IsFiniteMeasure _ (borel (RightCosetQuotient (rationalNormOneGL F n))) μQ₁)
    (htower_Q₁ : TowerUnfoldProp μQ₁)
    {S_inv : Set (Matrix (Fin n) (Fin n) F)} (hS_rank : ∀ Z ∈ S_inv, Z.rank = s)
    (hS_gl : ∀ (γ : GL (Fin n) F) {Z}, Z ∈ S_inv → γ.val * Z ∈ S_inv)
    (Ψ : AdelicVecSchwartz F (n * n)) (r x : Set.Ioi (0 : ℝ))
    {φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hφ : IsCuspidalDecayProfile φ) :
    let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
      borel (RightCosetQuotient (rationalNormOneGL F n))
    (∫ z, leftCosetEval (rationalNormOneGL F n)
      (fun g₁ ↦ leftMatSum S_inv Ψ r g₁ * φ (adelicRadialSection F n x * g₁.1)) z ∂μQ₁) = 0 := by
  let G₁ := adelicNormOneGL F n; let Λ₁ := rationalNormOneGL F n
  let P_s := ratParabolicNormOne F (n := n) s
  let _ : MeasurableSpace G₁ := borel G₁; have _ : BorelSpace G₁ := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient Λ₁) := borel (RightCosetQuotient Λ₁)
  have _ : Countable (Matrix (Fin n) (Fin n) F) := countable_matrix_rat_gu F n
  let F_base : Set (Matrix (Fin n) (Fin n) F) := {Y | Y ∈ S_inv ∧ rankProjector n s F * Y = Y}
  have _ : Countable F_base := Subtype.countable
  let glToΛ₁ : GL (Fin n) F ≃ Λ₁ := Equiv.ofBijective
    (fun g ↦ ⟨⟨rationalGLHom (𝓞 F) F n g,
        mem_adelicNormOneGL_iff.mpr (glAdelicNorm_rationalGL F g)⟩,
      mem_rationalNormOneGL_iff.mpr ⟨g, rfl⟩⟩)
    ⟨fun g₁ g₂ h ↦ Units.ext <| Matrix.ext fun i j ↦ AdeleRing.algebraMap_injective (𝓞 F) F <|
      congrArg (fun u : Λ₁ ↦ u.1.1.val i j) h,
     fun γ ↦ by
      obtain ⟨g, hg⟩ := mem_rationalNormOneGL_iff.mp γ.2
      exact ⟨g, Subtype.ext (Subtype.ext hg.symm)⟩⟩
  have hgl_mul : ∀ g₁ g₂, glToΛ₁ (g₁ * g₂) = glToΛ₁ g₁ * glToΛ₁ g₂ :=
    fun g₁ g₂ ↦ Subtype.ext (Subtype.ext (map_mul _ g₁ g₂))
  have hgl_symm_mul : ∀ γ₁ γ₂, glToΛ₁.symm (γ₁ * γ₂) = glToΛ₁.symm γ₁ * glToΛ₁.symm γ₂ :=
    fun γ₁ γ₂ ↦ glToΛ₁.injective (by simp [hgl_mul])
  have hgl_symm_inv : ∀ γ, glToΛ₁.symm γ⁻¹ = (glToΛ₁.symm γ)⁻¹ :=
    fun γ ↦ glToΛ₁.injective <| by
      rw [glToΛ₁.apply_symm_apply, show glToΛ₁ (glToΛ₁.symm γ)⁻¹ = (glToΛ₁ (glToΛ₁.symm γ))⁻¹
        from Subtype.ext (Subtype.ext (map_inv _ _)), glToΛ₁.apply_symm_apply]
  have hmem_Ps : ∀ γ : Λ₁,
      γ ∈ P_s.subgroupOf Λ₁ ↔ glToΛ₁.symm γ ∈ maximalParabolicSubgroup n s F :=
    fun γ ↦ ⟨fun ⟨p₀, hp₀, heq⟩ ↦ by
        rwa [← show glToΛ₁ p₀ = γ from Subtype.ext (Subtype.ext heq), glToΛ₁.symm_apply_apply],
      fun hm ↦ ⟨glToΛ₁.symm γ, hm, congrArg (fun u : Λ₁ ↦ u.1.1) (glToΛ₁.apply_symm_apply γ)⟩⟩
  let K_s : G₁ → ℂ := leftMatSum F_base Ψ r
  have hsum_mat : ∀ h₁ : G₁, Summable (fun M : Matrix (Fin n) (Fin n) F ↦
      ‖Ψ (matToVec (((adelicRadialSection F n r * h₁.1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix M))‖) :=
    fun h₁ ↦ (summable_norm_adelicMatSchwartz_bimul Ψ
      (adelicRadialSection F n r * h₁.1)⁻¹ 1).congr fun M ↦ by rw [Units.val_one, Matrix.mul_one]
  have hKs_meas : Measurable K_s := measurable_tsum_complex_gu
    (fun Y ↦ (Ψ.continuous.comp ((continuous_matToVec_inv_mul_gu _).comp
      ((continuous_const (y := adelicRadialSection F n r)).mul
        continuous_subtype_val))).measurable)
    (fun h₁ ↦ Summable.of_norm
      (((hsum_mat h₁).comp_injective Subtype.val_injective).congr fun _ ↦ rfl))
  have hKs_unip : ∀ X h₁, K_s (adelicUnipNormOne hsn.le X * h₁) = K_s h₁ := fun X h₁ ↦ by
    refine tsum_congr fun Y ↦ ?_
    have hrow_ad : rankProjector n s (AdeleRing (𝓞 F) F) *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Y.1 =
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Y.1 := by
      have h := congrArg (RingHom.mapMatrix (algebraMap F (AdeleRing (𝓞 F) F))) Y.2.2
      rwa [map_mul, show (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix (rankProjector n s F) =
        rankProjector n s (AdeleRing (𝓞 F) F) from Matrix.ext fun i j ↦ by
          by_cases hij : i = j <;> simp [rankProjector_def, Matrix.diagonal, hij]] at h
    have hu_inv : (twoBlockUnipotentGL hsn.le X)⁻¹ ∈
        maximalUnipotentSubgroup n s (AdeleRing (𝓞 F) F) := by
      rw [twoBlockUnipotentGL_eq_maximalUnipotentUnit_gu hsn.le X]
      exact (maximalUnipotentSubgroup n s _).inv_mem
        (maximalUnipotentUnit_mem_maximalUnipotentSubgroup n s _)
    have habs := coe_mem_maximalUnipotent_mul_of_rankProjector_mul_eq_self hu_inv hrow_ad
    refine congrArg (Ψ ∘ matToVec) ?_
    change ((adelicRadialSection F n r * (twoBlockUnipotentGL hsn.le X * h₁.1))⁻¹).val * _ = _
    rw [← mul_assoc, adelicRadialSection_comm F n r, mul_assoc, _root_.mul_inv_rev,
      Units.val_mul, Matrix.mul_assoc, habs]
  have hmul_arg : ∀ (γ : Λ₁) (h₁ : G₁) M,
      ((adelicRadialSection F n r * ((γ : G₁) * h₁).1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix M =
      ((adelicRadialSection F n r * h₁.1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix (((glToΛ₁.symm γ)⁻¹).val * M) := by
    intro γ h₁ M
    have hγ : (γ : G₁).1 = rationalGLHom (𝓞 F) F n (glToΛ₁.symm γ) :=
      (congrArg (fun u : Λ₁ ↦ u.1.1) (glToΛ₁.apply_symm_apply γ)).symm
    change ((adelicRadialSection F n r * ((γ : G₁).1 * h₁.1))⁻¹).val * _ = _
    rw [← mul_assoc, adelicRadialSection_comm F n r (γ : G₁).1, mul_assoc, _root_.mul_inv_rev,
      Units.val_mul, Matrix.mul_assoc, hγ, ← map_inv]; congr 1
    rw [show (rationalGLHom (𝓞 F) F n (glToΛ₁.symm γ)⁻¹).val =
      (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix ((glToΛ₁.symm γ)⁻¹).val from
      Matrix.ext fun i j ↦ rationalGLHom_val_apply (𝓞 F) F n (glToΛ₁.symm γ)⁻¹ i j, ← map_mul]
  have hKs_Ps : IsLeftSubgroupInvariant P_s K_s := fun p₁ hp₁ h₁ ↦ by
    let γ_p : Λ₁ := ⟨p₁, ratParabolicNormOne_le_gu F s hp₁⟩
    have hp₀ := (hmem_Ps γ_p).mp hp₁
    let e_Fb : F_base ≃ F_base :=
      { toFun := fun Y ↦ ⟨((glToΛ₁.symm γ_p)⁻¹).val * Y.1, hS_gl _ Y.2.1,
          rankProjector_mul_parabolic_mul_eq ((maximalParabolicSubgroup n s F).inv_mem hp₀) Y.2.2⟩
        invFun := fun Y ↦ ⟨(glToΛ₁.symm γ_p).val * Y.1, hS_gl _ Y.2.1,
          rankProjector_mul_parabolic_mul_eq hp₀ Y.2.2⟩
        left_inv := fun Y ↦
          Subtype.ext (by dsimp only; rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul])
        right_inv := fun Y ↦
          Subtype.ext (by dsimp only; rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]) }
    change K_s ((γ_p : G₁) * h₁) = K_s h₁; dsimp only [K_s]; rw [leftMatSum_gu_eq, leftMatSum_gu_eq]
    conv_rhs => rw [← e_Fb.tsum_eq]
    exact tsum_congr fun Y ↦ congrArg (Ψ ∘ matToVec) (hmul_arg γ_p h₁ Y.1)
  have hex_coset : ∀ Z : S_inv, ∃! c : RightCosetQuotient (P_s.subgroupOf Λ₁),
      ∀ γ : Λ₁, Quotient.mk _ γ = c →
        rankProjector n s F * ((glToΛ₁.symm γ).val * Z.1) = (glToΛ₁.symm γ).val * Z.1 := fun Z ↦ by
    obtain ⟨c₀, hc₀, hc₀_u⟩ := existsUnique_parabolicCoset_of_rank_eq hsn.le (hS_rank Z.1 Z.2)
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective c₀
    refine ⟨Quotient.mk _ (glToΛ₁ g₀⁻¹), fun γ hγ ↦ ?_, fun c' hc' ↦ ?_⟩
    · have hm : glToΛ₁ g₀⁻¹ * γ⁻¹ ∈ P_s.subgroupOf Λ₁ :=
        QuotientGroup.rightRel_apply.mp (Quotient.exact hγ)
      have hm' := (hmem_Ps (glToΛ₁ g₀⁻¹ * γ⁻¹)).mp hm
      rw [hgl_symm_mul, glToΛ₁.symm_apply_apply, hgl_symm_inv] at hm'
      exact (hc₀ (glToΛ₁.symm γ)⁻¹ (QuotientGroup.eq.mpr
        (by simpa [_root_.mul_inv_rev] using (maximalParabolicSubgroup n s F).inv_mem hm'))).1
    · obtain ⟨γ, rfl⟩ := Quotient.exists_rep c'; have hrγ := hc' γ rfl
      have hq_eq : (QuotientGroup.mk (glToΛ₁.symm γ)⁻¹ :
          GL (Fin n) F ⧸ maximalParabolicSubgroup n s F) = QuotientGroup.mk g₀ :=
        hc₀_u _ fun g hg ↦ by
          have hmem : (glToΛ₁.symm γ) * g ∈ maximalParabolicSubgroup n s F := by
            simpa using QuotientGroup.eq.mp hg.symm
          have hrg : rankProjector n s F * ((g⁻¹).val * Z.1) = (g⁻¹).val * Z.1 := by
            rw [show (g⁻¹).val * Z.1 = (((glToΛ₁.symm γ) * g)⁻¹).val * ((glToΛ₁.symm γ).val * Z.1)
              by rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc,
                ← Matrix.mul_assoc ((glToΛ₁.symm γ)⁻¹).val, Units.inv_mul, Matrix.one_mul]]
            exact rankProjector_mul_parabolic_mul_eq
              ((maximalParabolicSubgroup n s F).inv_mem hmem) hrγ
          exact ⟨hrg, fun _ hu ↦ coe_mem_maximalUnipotent_mul_of_rankProjector_mul_eq_self hu hrg⟩
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      rw [hmem_Ps, hgl_symm_mul, glToΛ₁.symm_apply_apply, hgl_symm_inv]
      have hinv_m := (maximalParabolicSubgroup n s F).inv_mem (QuotientGroup.eq.mp hq_eq)
      simpa [_root_.mul_inv_rev] using hinv_m
  choose cosetOf hcosetOf hcosetOf_uniq using hex_coset
  let e_str : (RightCosetQuotient (P_s.subgroupOf Λ₁) × F_base) ≃ S_inv :=
    { toFun := fun p ↦ ⟨((glToΛ₁.symm p.1.out)⁻¹).val * p.2.1, hS_gl _ p.2.2.1⟩
      invFun := fun Z ↦ (cosetOf Z, ⟨(glToΛ₁.symm (cosetOf Z).out).val * Z.1,
        hS_gl _ Z.2, hcosetOf Z _ (Quotient.out_eq _)⟩)
      left_inv := fun ⟨c, Y⟩ ↦ by
        let Z : S_inv := ⟨((glToΛ₁.symm c.out)⁻¹).val * Y.1, hS_gl _ Y.2.1⟩
        have hc : cosetOf Z = c := (hcosetOf_uniq Z c fun γ hγ ↦ by
          have hp0 : ((c.out : G₁) * (γ : G₁)⁻¹) ∈ P_s := by
            have hrel := QuotientGroup.rightRel_apply.mp
              (Quotient.exact (hγ.trans (Quotient.out_eq c).symm))
            simpa [Subgroup.mem_subgroupOf] using hrel
          have hp := (hmem_Ps (c.out * γ⁻¹)).mp hp0
          rw [hgl_symm_mul, hgl_symm_inv] at hp
          rw [show (glToΛ₁.symm γ).val * Z.1 =
            (((glToΛ₁.symm c.out) * (glToΛ₁.symm γ)⁻¹)⁻¹).val * Y.1 by
              dsimp [Z]; simp [Matrix.mul_assoc]]
          exact rankProjector_mul_parabolic_mul_eq
            ((maximalParabolicSubgroup n s F).inv_mem hp) Y.2.2).symm
        refine Prod.ext hc (Subtype.ext ?_)
        change (glToΛ₁.symm (cosetOf Z).out).val * Z.1 = Y.1
        rw [hc]; dsimp [Z]; simp [← Matrix.mul_assoc]
      right_inv := fun Z ↦ Subtype.ext (by simp [← Matrix.mul_assoc]) }
  obtain ⟨C_M, hCM_pos, K_M, hM_b⟩ := exists_leftMat_mahler_bound (by omega) Ψ r
  have hcoset_b : ∀ g₁ : G₁,
      Summable (fun c ↦ leftCosetEval (P_s.subgroupOf Λ₁) (fun γ : Λ₁ ↦ ‖K_s ((γ : G₁) * g₁)‖) c) ∧
      (∑' c, leftCosetEval (P_s.subgroupOf Λ₁) (fun γ : Λ₁ ↦ ‖K_s ((γ : G₁) * g₁)‖) c) ≤
        C_M * (mahlerHeight g₁.1) ^ K_M := fun g₁ ↦ by
    let fZ : S_inv → ℝ :=
      (fun M ↦ ‖Ψ (matToVec (((adelicRadialSection F n r * g₁.1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix M))‖) ∘ Subtype.val
    have hsZ := (hsum_mat g₁).comp_injective (Subtype.val_injective (p := (· ∈ S_inv)))
    have hsp : Summable (fZ ∘ e_str) := e_str.summable_iff.mpr hsZ
    have hle_c : ∀ c, leftCosetEval (P_s.subgroupOf Λ₁) (fun γ : Λ₁ ↦ ‖K_s ((γ : G₁) * g₁)‖) c ≤
        ∑' Y : F_base, (fZ ∘ e_str) (c, Y) := fun c ↦ by
      have h1 : leftCosetEval (P_s.subgroupOf Λ₁) (fun γ : Λ₁ ↦ ‖K_s ((γ : G₁) * g₁)‖) c =
          ‖K_s (((c.out : Λ₁) : G₁) * g₁)‖ := by
        conv_lhs => rw [← (Quotient.out_eq c :
          Quotient.mk (QuotientGroup.rightRel (P_s.subgroupOf Λ₁)) c.out = c)]
        exact leftCosetEval_mk (fun p hp k ↦ by
          rw [Subgroup.coe_mul, mul_assoc]; exact congrArg (‖·‖) (hKs_Ps p hp _)) _
      rw [h1, show K_s (((c.out : Λ₁) : G₁) * g₁) = ∑' Y : F_base,
        Ψ (matToVec (((adelicRadialSection F n r * g₁.1)⁻¹).val *
          (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix (e_str (c, Y)).1)) from
        tsum_congr fun Y ↦ congrArg (Ψ ∘ matToVec) (hmul_arg c.out g₁ Y.1)]
      exact norm_tsum_le_tsum_norm ((hsp.prod_factor c).congr fun _ ↦ rfl)
    have hsc := Summable.of_nonneg_of_le (fun c ↦ by
      obtain ⟨k, rfl⟩ := Quotient.exists_rep c
      rw [leftCosetEval_mk (fun p hp γ ↦ by
        rw [Subgroup.coe_mul, mul_assoc]; exact congrArg (‖·‖) (hKs_Ps p hp _))]
      exact norm_nonneg _) hle_c hsp.prod
    refine ⟨hsc, (hsc.tsum_le_tsum hle_c hsp.prod).trans ?_⟩
    rw [← hsp.tsum_prod' hsp.prod_factor]
    change (∑' p, fZ (e_str p)) ≤ _; rw [e_str.tsum_eq fZ]
    exact (Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) hsZ (hsum_mat g₁)).trans (hM_b g₁)
  have hZ_eq : ∀ g₁ : G₁, leftMatSum S_inv Ψ r g₁ =
      ∑' c, leftCosetEval (P_s.subgroupOf Λ₁) (fun γ : Λ₁ ↦ K_s ((γ : G₁) * g₁)) c := fun g₁ ↦ by
    have hsp_n := ((e_str.summable_iff.mpr
      ((hsum_mat g₁).comp_injective Subtype.val_injective))).congr fun _ ↦ rfl
    have hsp_c := hsp_n.of_norm
    rw [leftMatSum_gu_eq, ← e_str.tsum_eq,
      hsp_c.tsum_prod' (fun b ↦ (hsp_n.prod_factor b).of_norm)]
    refine tsum_congr fun c ↦ ?_
    have h1 : leftCosetEval (P_s.subgroupOf Λ₁) (fun γ : Λ₁ ↦ K_s ((γ : G₁) * g₁)) c =
        K_s (((c.out : Λ₁) : G₁) * g₁) := by
      conv_lhs => rw [← (Quotient.out_eq c :
        Quotient.mk (QuotientGroup.rightRel (P_s.subgroupOf Λ₁)) c.out = c)]
      exact leftCosetEval_mk (fun p hp k ↦ by
        rw [Subgroup.coe_mul, mul_assoc]; exact hKs_Ps p hp _) _
    rw [h1]; dsimp only [K_s]; rw [leftMatSum_gu_eq]
    exact tsum_congr fun Y ↦ (congrArg (Ψ ∘ matToVec) (hmul_arg c.out g₁ Y.1)).symm
  simp_rw [hZ_eq]
  exact integral_parabolicCosetSum_eq_zero_gu hs1 hsn μQ₁ hfinQ₁ htower_Q₁ hφ x
    hKs_meas hKs_Ps hKs_unip hCM_pos hcoset_b

lemma integral_singularRankStrata_eq_zero_gu {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (hn : 1 ≤ n)
    (μQ₁ : NormOneQuotMeas F n)
    (hfinQ₁ : @IsFiniteMeasure _ (borel (RightCosetQuotient (rationalNormOneGL F n))) μQ₁)
    (htower_Q₁ : TowerUnfoldProp μQ₁)
    (Ψ : AdelicVecSchwartz F (n * n)) (r x : Set.Ioi (0 : ℝ))
    {φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hφ : IsCuspidalDecayProfile φ) :
    let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
      borel (RightCosetQuotient (rationalNormOneGL F n))
    (∫ z, leftCosetEval (rationalNormOneGL F n)
      (fun g₁ ↦ leftMatSum (singularRankStrata n F) Ψ r g₁ *
        φ (adelicRadialSection F n x * g₁.1)) z ∂μQ₁) = 0 := by
  let Λ₁ := rationalNormOneGL F n
  let _ : MeasurableSpace (RightCosetQuotient Λ₁) := borel (RightCosetQuotient Λ₁)
  have _ : Countable (Matrix (Fin n) (Fin n) F) := countable_matrix_rat_gu F n
  let S_rk : ℕ → Set (Matrix (Fin n) (Fin n) F) := fun s ↦ {Z | Z.rank = s}
  have hrk_gl : ∀ s (g₀ : GL (Fin n) F) {M}, M ∈ S_rk s → g₀.val * M ∈ S_rk s :=
    fun s g₀ {M} hM ↦ by
      rw [Set.mem_ofPred_eq, Matrix.rank_mul_eq_right_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det _).mp g₀.isUnit), hM]
  let e_sig : (Σ s : Finset.Ico 1 n, S_rk s.1) ≃ singularRankStrata n F :=
    { toFun := fun p ↦ ⟨p.2.1, mem_singularRankStrata_iff.mpr <| by
        have hm := Finset.mem_Ico.mp p.1.2; rw [p.2.2]; exact ⟨by omega, hm.2⟩⟩
      invFun := fun Z ↦ ⟨⟨Z.1.rank, Finset.mem_Ico.mpr <| by
        obtain ⟨h0, hlt⟩ := mem_singularRankStrata_iff.mp Z.2; exact ⟨Nat.succ_le_of_lt h0, hlt⟩⟩,
        ⟨Z.1, rfl⟩⟩
      left_inv := fun ⟨⟨s, _⟩, ⟨_, hZ⟩⟩ ↦
        Sigma.ext (Subtype.ext hZ) (by dsimp only at hZ ⊢; subst hZ; rfl)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsplit_g : ∀ g₁, leftMatSum (singularRankStrata n F) Ψ r g₁ *
      φ (adelicRadialSection F n x * g₁.1) = ∑ s ∈ Finset.Ico 1 n,
        leftMatSum (S_rk s) Ψ r g₁ * φ (adelicRadialSection F n x * g₁.1) := fun g₁ ↦ by
    have hsa := (summable_norm_adelicMatSchwartz_bimul Ψ
      (adelicRadialSection F n r * g₁.1)⁻¹ 1).congr fun _ ↦ by rw [Units.val_one, Matrix.mul_one]
    have hss := Summable.of_norm
      ((e_sig.summable_iff.mpr (hsa.comp_injective Subtype.val_injective)).congr fun _ ↦ rfl)
    rw [leftMatSum_gu_eq, ← e_sig.tsum_eq, hss.tsum_sigma, tsum_fintype]
    change (∑ b : Finset.Ico 1 n, ∑' c : S_rk b.1,
      Ψ (matToVec (((adelicRadialSection F n r * g₁.1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix c.1))) * _ = _
    simp_rw [leftMatSum_gu_eq]
    rw [Finset.sum_coe_sort (Finset.Ico 1 n) (fun s ↦ ∑' c : S_rk s,
      Ψ (matToVec (((adelicRadialSection F n r * g₁.1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix c.1))), Finset.sum_mul]
  have hlhs_eq : leftCosetEval Λ₁ (fun g₁ ↦ leftMatSum (singularRankStrata n F) Ψ r g₁ *
      φ (adelicRadialSection F n x * g₁.1)) = fun z ↦ ∑ s ∈ Finset.Ico 1 n,
        leftCosetEval Λ₁ (fun g₁ ↦ leftMatSum (S_rk s) Ψ r g₁ *
          φ (adelicRadialSection F n x * g₁.1)) z := funext fun z ↦ by
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z
    rw [leftCosetEval_mk (leftMatSum_inv_and_int_gu hn μQ₁ hfinQ₁ hsing_gl_gu Ψ r x hφ).1, hsplit_g]
    exact Finset.sum_congr rfl fun s _ ↦
      (leftCosetEval_mk (leftMatSum_inv_and_int_gu hn μQ₁ hfinQ₁ (hrk_gl s) Ψ r x hφ).1 g₁).symm
  rw [hlhs_eq]
  have hint_sum_int : ∀ S : Finset ℕ, (∀ s ∈ S, Integrable (leftCosetEval Λ₁
      (fun g₁ ↦ leftMatSum (S_rk s) Ψ r g₁ * φ (adelicRadialSection F n x * g₁.1))) μQ₁) →
      Integrable (fun z ↦ ∑ s ∈ S, leftCosetEval Λ₁ (fun g₁ ↦ leftMatSum (S_rk s) Ψ r g₁ *
        φ (adelicRadialSection F n x * g₁.1)) z) μQ₁ := by
    intro S; induction S using Finset.cons_induction with
    | empty => intro _; simp
    | cons a T ha ih =>
      intro hi; simp_rw [Finset.sum_cons]
      exact (hi a (Finset.mem_cons_self a T)).add
        (ih fun s hs ↦ hi s (Finset.mem_cons_of_mem hs))
  have hint_sum_zero : ∀ S : Finset ℕ, (∀ s ∈ S, Integrable (leftCosetEval Λ₁
      (fun g₁ ↦ leftMatSum (S_rk s) Ψ r g₁ * φ (adelicRadialSection F n x * g₁.1))) μQ₁) →
      (∀ s ∈ S, (∫ z, leftCosetEval Λ₁ (fun g₁ ↦ leftMatSum (S_rk s) Ψ r g₁ *
        φ (adelicRadialSection F n x * g₁.1)) z ∂μQ₁) = 0) →
      (∫ z, (∑ s ∈ S, leftCosetEval Λ₁ (fun g₁ ↦ leftMatSum (S_rk s) Ψ r g₁ *
        φ (adelicRadialSection F n x * g₁.1)) z) ∂μQ₁) = 0 := by
    intro S; induction S using Finset.cons_induction with
    | empty => intro _ _; simp
    | cons a T ha ih =>
      intro hi hz; simp_rw [Finset.sum_cons]
      rw [integral_add (hi a (Finset.mem_cons_self a T))
          (hint_sum_int T fun s hs ↦ hi s (Finset.mem_cons_of_mem hs)),
        hz a (Finset.mem_cons_self a T),
        ih (fun s hs ↦ hi s (Finset.mem_cons_of_mem hs))
          (fun s hs ↦ hz s (Finset.mem_cons_of_mem hs)), add_zero]
  refine hint_sum_zero (Finset.Ico 1 n)
    (fun s _ ↦ (leftMatSum_inv_and_int_gu hn μQ₁ hfinQ₁ (hrk_gl s) Ψ r x hφ).2) fun s hs ↦ ?_
  obtain ⟨hs1, hsn⟩ := Finset.mem_Ico.mp hs
  exact integral_leftMat_rankStratum_eq_zero_gu hs1 hsn μQ₁ hfinQ₁ htower_Q₁
    (fun _ hZ ↦ hZ) (hrk_gl s) Ψ r x hφ

/-- Existence of an adelic vector Schwartz–Bruhat test function `Φ_v : AdelicVecSchwartz F n`
($n \ge 1$) vanishing at `0` whose vector Fourier transform is nonzero at `0`, constructed via
one-parameter radial differentiation of `adelicGaussian F`. -/
theorem exists_zero_vanishing_nonZero_fourier_test (F : Type*) [Field F] [NumberField F]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ Φ_v : AdelicVecSchwartz F n, Φ_v 0 = 0 ∧ adelicVecFourier Φ_v 0 ≠ 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let ψ_1 : AdelicSchwartz F := adelicGaussian F
  let ψ_0 : AdelicSchwartz F := oneParamDeriv (radialIdele F) ψ_1
  have hc₁_ne : adelicFourier ψ_1 0 ≠ 0 := adelicFourier_adelicGaussian_zero_ne_zero
  have hc₀_ne : adelicFourier ψ_0 0 ≠ 0 := by
    rw [adelicFourier_oneParamDeriv_zero, ideleNorm_radialIdele, posRealLog_posRealExp,
      Complex.ofReal_one, neg_one_mul]
    exact neg_ne_zero.mpr hc₁_ne
  refine ⟨AdelicVecSchwartz.piProd fun i : Fin n ↦ if i = i₀ then ψ_0 else ψ_1, ?_, ?_⟩
  · rw [AdelicVecSchwartz.piProd_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by simp [ψ_0, oneParamDeriv_apply_zero (radialIdele F) ψ_1])
  · rw [adelicVecFourier_piProd, AdelicVecSchwartz.piProd_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      by_cases hi : i = i₀ <;> [simpa [hi] using hc₀_ne; simpa [hi] using hc₁_ne]

lemma integral_origin_cuspidal_eq_zero_gu {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (hn : 2 ≤ n)
    (μQ₁ : NormOneQuotMeas F n)
    (hfinQ₁ : @IsFiniteMeasure _ (borel (RightCosetQuotient (rationalNormOneGL F n))) μQ₁)
    (hcontra_μQ₁ :
      let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
        borel (RightCosetQuotient (rationalNormOneGL F n))
      Measure.map (contragredientNormOneQuot F n) μQ₁ = μQ₁)
    (htower_Q₁ : TowerUnfoldProp μQ₁)
    {φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hφ : IsCuspidalDecayProfile φ)
    (hφ_dual : IsCuspidalDecayProfile (fun g ↦ φ (contragredientGL g))) (x : Set.Ioi (0 : ℝ)) :
    let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
      borel (RightCosetQuotient (rationalNormOneGL F n))
    (∫ z, leftCosetEval (rationalNormOneGL F n)
      (fun g₁ ↦ φ (adelicRadialSection F n x * g₁.1)) z ∂μQ₁) = 0 := by
  let G₁ := adelicNormOneGL F n; let Λ₁ := rationalNormOneGL F n
  let _ : MeasurableSpace (RightCosetQuotient Λ₁) := borel (RightCosetQuotient Λ₁)
  have _ : BorelSpace (RightCosetQuotient Λ₁) := ⟨rfl⟩
  have _ : IsFiniteMeasure μQ₁ := hfinQ₁
  have hn1 : 1 < n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let ψ_1 : AdelicSchwartz F := adelicGaussian F
  let ψ_0 : AdelicSchwartz F := oneParamDeriv (radialIdele F) ψ_1
  have hψ1_zero : ψ_1 0 = 1 := adelicGaussian_apply_zero
  have hψ0_zero : ψ_0 0 = 0 := oneParamDeriv_apply_zero (radialIdele F) ψ_1
  have hc₁_ne : adelicFourier ψ_1 0 ≠ 0 := adelicFourier_adelicGaussian_zero_ne_zero
  have hc₀_ne : adelicFourier ψ_0 0 ≠ 0 := by
    rw [adelicFourier_oneParamDeriv_zero, ideleNorm_radialIdele, posRealLog_posRealExp,
      Complex.ofReal_one, neg_one_mul]
    exact neg_ne_zero.mpr hc₁_ne
  let Φ_v : AdelicVecSchwartz F n :=
    AdelicVecSchwartz.piProd fun i : Fin n ↦ if i = i₀ then ψ_0 else ψ_1
  have hΦv_zero : Φ_v 0 = 0 := by
    rw [AdelicVecSchwartz.piProd_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hψ0_zero])
  have hΦv_hat_ne : adelicVecFourier Φ_v 0 ≠ 0 := by
    rw [adelicVecFourier_piProd, AdelicVecSchwartz.piProd_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      by_cases hi : i = i₀ <;> [simpa [hi] using hc₀_ne; simpa [hi] using hc₁_ne]
  let S_col0 : Set (Matrix (Fin n) (Fin n) F) := {Z | Z ≠ 0 ∧ ∀ i j : Fin n, j ≠ i₀ → Z i j = 0}
  have hS_rank : ∀ Z ∈ S_col0, Z.rank = 1 := by
    rintro Z ⟨hZ_ne, hZ_col⟩
    have hpos := (rank_pos_iff_ne_zero Z).mpr hZ_ne
    have hproj : Z * rankProjector n 1 F = Z := Matrix.ext fun i j ↦ by
      rw [rankProjector_def, Matrix.mul_diagonal]
      by_cases hj : j = i₀
      · subst hj; rw [ite_eq_left (show (i₀ : ℕ) < 1 from Nat.zero_lt_one), mul_one]
      · rw [ite_eq_right (show ¬ (j : ℕ) < 1 from fun hlt ↦
          hj (Fin.ext (by change (j : ℕ) = 0; omega))), mul_zero, hZ_col i j hj]
    have hle1 : Z.rank ≤ 1 := by
      rw [← hproj]
      exact (Matrix.rank_mul_le_right Z _).trans_eq (rank_rankProjector_of_le (by omega) F)
    omega
  have hS_gl : ∀ (γ : GL (Fin n) F) {Z}, Z ∈ S_col0 → γ.val * Z ∈ S_col0 := by
    intro γ Z ⟨hZ_ne, hZ_col⟩
    refine ⟨fun h0 ↦ hZ_ne (by
        calc Z = (γ⁻¹).val * (γ.val * Z) := by simp [← Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.mul_zero]),
      fun (i : Fin n) (j : Fin n) hj ↦ by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hZ_col k j hj, mul_zero]⟩
  let e_col0 : {ξ : Fin n → F // ξ ≠ 0} ≃ S_col0 :=
    { toFun := fun ξ ↦ ⟨col0Mat_gu i₀ ξ.1, fun h0 ↦ ξ.2 (funext fun i ↦ by
          have hi := congrFun (congrFun h0 i) i₀
          dsimp only [col0Mat_gu, Matrix.of_apply, Pi.zero_apply] at hi
          rwa [ite_eq_left rfl] at hi),
        fun _ _ hj ↦ by dsimp only [col0Mat_gu, Matrix.of_apply]; exact ite_eq_right hj⟩
      invFun := fun Z ↦ ⟨fun i ↦ Z.1 i i₀, fun h0 ↦ Z.2.1 (Matrix.ext fun i j ↦ by
        by_cases hj : j = i₀; · { subst hj; exact congrFun h0 i }; · exact Z.2.2 i j hj)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by
        dsimp only [col0Mat_gu, Matrix.of_apply]; rw [ite_eq_left rfl])
      right_inv := fun Z ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        dsimp only [col0Mat_gu, Matrix.of_apply]
        by_cases hj : j = i₀; · { subst hj; rw [ite_eq_left rfl] }
        · rw [ite_eq_right hj, Z.2.2 i j hj]) }
  let Φ_mat : AdelicVecSchwartz F (n * n) := AdelicVecSchwartz.piProd fun p ↦
    if (finProdFinEquiv.symm p).2 = i₀ then
      (if (finProdFinEquiv.symm p).1 = i₀ then ψ_0 else ψ_1) else ψ_1
  let ψ_1_hat : AdelicSchwartz F := (adelicFourier ψ_1 0)⁻¹ • adelicFourier ψ_1
  have hψ1h_0 : ψ_1_hat 0 = 1 := by rw [AdelicSchwartz.smul_apply]; exact inv_mul_cancel₀ hc₁_ne
  let Ψ_mat : AdelicVecSchwartz F (n * n) := AdelicVecSchwartz.piProd fun p ↦
    if (finProdFinEquiv.symm p).2 = i₀ then
      (if (finProdFinEquiv.symm p).1 = i₀ then adelicFourier ψ_0 else adelicFourier ψ_1)
    else ψ_1_hat
  have hΦm_c : ∀ u, Φ_mat (matToVec (col0Mat_gu i₀ u)) = Φ_v u := fun u ↦ by
    rw [AdelicVecSchwartz.piProd_apply, AdelicVecSchwartz.piProd_apply,
      ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_eq_single i₀]
    · simp only [Equiv.symm_apply_apply, matToVec_apply, col0Mat_gu, Matrix.of_apply, ↓reduceIte]
    · intro j _ hj; simp only [Equiv.symm_apply_apply, matToVec_apply, col0Mat_gu,
        Matrix.of_apply, hj, ↓reduceIte, hψ1_zero]
    · exact fun ha ↦ (ha (Finset.mem_univ i₀)).elim
  have hΨm_c : ∀ u, Ψ_mat (matToVec (col0Mat_gu i₀ u)) = adelicVecFourier Φ_v u := fun u ↦ by
    rw [adelicVecFourier_piProd, AdelicVecSchwartz.piProd_apply, AdelicVecSchwartz.piProd_apply,
      ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_eq_single i₀]
    · simp only [Equiv.symm_apply_apply, matToVec_apply, col0Mat_gu, Matrix.of_apply, ↓reduceIte]
      by_cases hi : i = i₀ <;> simp only [hi, ↓reduceIte]
    · intro j _ hj; simp only [Equiv.symm_apply_apply, matToVec_apply, col0Mat_gu,
        Matrix.of_apply, hj, ↓reduceIte, hψ1h_0]
    · exact fun ha ↦ (ha (Finset.mem_univ i₀)).elim
  let r₁ : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  have hcol0_m : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (ξ : Fin n → F),
      ((adelicRadialSection F n r₁ * g)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix (col0Mat_gu i₀ ξ) =
      col0Mat_gu i₀ ((g⁻¹).val *ᵥ fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (ξ i)) := fun g ξ ↦ by
    rw [adelicRadialSection_one, one_mul]; ext i j; dsimp only [col0Mat_gu]
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hj : j = i₀
    · subst hj
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.of_apply, ↓reduceIte]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hj, ↓reduceIte,
        map_zero, mul_zero, Finset.sum_const_zero]
  have hps_pt : ∀ g₁ : G₁, leftMatSum S_col0 Φ_mat r₁ g₁ =
      adelicVecFourier Φ_v 0 + leftMatSum S_col0 Ψ_mat r₁ (contragredientNormOneGL F n g₁) := by
    intro g₁
    have hp := adelic_vec_poisson_summation Φ_v (contragredientGL g₁.1)
    have hn_c : glAdelicNorm F n (contragredientGL g₁.1) = 1 := by
      rw [← coe_contragredientNormOneGL]
      exact mem_adelicNormOneGL_iff.mp (contragredientNormOneGL F n g₁).2
    rw [hn_c, Units.val_one, NNReal.coe_one, Complex.ofReal_one, inv_one, one_mul] at hp
    let e_nz : (↑(({0} : Finset (Fin n → F)) : Set _)ᶜ : Type _) ≃ {ξ : Fin n → F // ξ ≠ 0} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp
    have hz_v : (fun i : Fin n ↦ algebraMap F (AdeleRing (𝓞 F) F) ((0 : Fin n → F) i)) = 0 :=
      funext fun _ ↦ map_zero _
    have hlhs : (∑' ξ : Fin n → F, Φ_v ((fun i ↦ algebraMap F _ (ξ i)) ᵥ*
        (contragredientGL g₁.1).val)) = leftMatSum S_col0 Φ_mat r₁ g₁ := by
      have hs1 := (summable_norm_adelicVecSchwartz_mulVec Φ_v (contragredientGL g₁.1)).of_norm
      rw [← hs1.sum_add_tsum_compl (s := ({0} : Finset (Fin n → F))), Finset.sum_singleton,
        hz_v, Matrix.zero_vecMul, hΦv_zero, zero_add]
      rw [leftMatSum_gu_eq, ← (e_nz.trans e_col0).tsum_eq]
      refine tsum_congr fun ξ ↦ ?_
      rw [show (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (ξ.1 i)) ᵥ* (contragredientGL g₁.1).val =
        ((g₁.1)⁻¹).val *ᵥ fun i ↦ algebraMap F _ (ξ.1 i) from funext fun _ ↦ by
          simp [Matrix.vecMul, Matrix.mulVec, dotProduct, coe_contragredientGL, mul_comm]]
      change _ = Φ_mat (matToVec (((adelicRadialSection F n r₁ * g₁.1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix (col0Mat_gu i₀ ξ.1)))
      rw [hcol0_m g₁.1 ξ.1, hΦm_c]
    have hrhs : (∑' η : Fin n → F, adelicVecFourier Φ_v (((contragredientGL g₁.1)⁻¹).val *ᵥ
        fun i ↦ algebraMap F _ (η i))) = adelicVecFourier Φ_v 0 +
          leftMatSum S_col0 Ψ_mat r₁ (contragredientNormOneGL F n g₁) := by
      have hs2 : Summable (fun η : Fin n → F ↦ adelicVecFourier Φ_v
          (((contragredientGL g₁.1)⁻¹).val *ᵥ fun i ↦ algebraMap F _ (η i))) :=
        ((summable_norm_adelicVecSchwartz_mulVec (adelicVecFourier Φ_v) g₁.1).congr fun η ↦ by
          congr 2; rw [← map_inv, coe_contragredientGL, inv_inv]
          funext _; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]).of_norm
      rw [← hs2.sum_add_tsum_compl (s := ({0} : Finset (Fin n → F))), Finset.sum_singleton,
        hz_v, Matrix.mulVec_zero]
      congr 1; rw [leftMatSum_gu_eq, ← (e_nz.trans e_col0).tsum_eq]
      refine tsum_congr fun η ↦ ?_
      change _ = Ψ_mat (matToVec
        (((adelicRadialSection F n r₁ * (contragredientNormOneGL F n g₁).1)⁻¹).val *
          (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix (col0Mat_gu i₀ η.1)))
      rw [coe_contragredientNormOneGL, hcol0_m (contragredientGL g₁.1) η.1, hΨm_c]
    rw [← hlhs, ← hrhs, hp]
  let φDual := fun g ↦ φ (contragredientGL g)
  obtain ⟨hinv_lhs, _⟩ := leftMatSum_inv_and_int_gu (by omega) μQ₁ hfinQ₁ hS_gl Φ_mat r₁ x hφ
  obtain ⟨hinv_d0, hint_d0⟩ :=
    leftMatSum_inv_and_int_gu (by omega) μQ₁ hfinQ₁ hS_gl Ψ_mat r₁ (posInv x) hφ_dual
  obtain ⟨hinv_r2_raw, hint_r2_raw, hint_eq_r2⟩ :=
    contragredient_pullback_gu μQ₁ hcontra_μQ₁ hinv_d0 hint_d0
  have hr2_fn_eq : (fun g₁ : G₁ ↦ leftMatSum S_col0 Ψ_mat r₁ (contragredientNormOneGL F n g₁) *
      φDual (adelicRadialSection F n (posInv x) * (contragredientNormOneGL F n g₁).1)) =
      fun g₁ ↦ leftMatSum S_col0 Ψ_mat r₁ (contragredientNormOneGL F n g₁) *
        φ (adelicRadialSection F n x * g₁.1) := funext fun g₁ ↦ by
    congr 1; dsimp only [φDual]
    rw [coe_contragredientNormOneGL, map_mul, contragredientGL_adelicRadialSection,
      posInv_posInv_gu, contragredientGL_apply_contragredientGL]
  rw [hr2_fn_eq] at hinv_r2_raw hint_r2_raw hint_eq_r2
  have hrhs_dual_zero : (∫ z, leftCosetEval Λ₁ (fun g₁ ↦
      leftMatSum S_col0 Ψ_mat r₁ (contragredientNormOneGL F n g₁) *
        φ (adelicRadialSection F n x * g₁.1)) z ∂μQ₁) = 0 :=
    hint_eq_r2.trans (integral_leftMat_rankStratum_eq_zero_gu le_rfl hn1 μQ₁ hfinQ₁ htower_Q₁
      hS_rank hS_gl Ψ_mat r₁ (posInv x) hφ_dual)
  obtain ⟨hinv_φ, hint_φ⟩ := inv_and_int_phi_gu μQ₁ hfinQ₁ hφ x
  have hlhs_zero := integral_leftMat_rankStratum_eq_zero_gu le_rfl hn1 μQ₁ hfinQ₁ htower_Q₁
    hS_rank hS_gl Φ_mat r₁ x hφ
  have hpt_coset : leftCosetEval Λ₁ (fun g₁ ↦ leftMatSum S_col0 Φ_mat r₁ g₁ *
      φ (adelicRadialSection F n x * g₁.1)) =
      fun z ↦ adelicVecFourier Φ_v 0 *
        leftCosetEval Λ₁ (fun g₁ ↦ φ (adelicRadialSection F n x * g₁.1)) z +
        leftCosetEval Λ₁ (fun g₁ ↦ leftMatSum S_col0 Ψ_mat r₁
          (contragredientNormOneGL F n g₁) * φ (adelicRadialSection F n x * g₁.1)) z :=
    funext fun z ↦ by
      obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z
      rw [leftCosetEval_mk hinv_lhs, leftCosetEval_mk hinv_φ, leftCosetEval_mk hinv_r2_raw,
        hps_pt g₁, add_mul]
  rw [hpt_coset, integral_add (hint_φ.const_mul _) hint_r2_raw, integral_const_mul,
    hrhs_dual_zero, add_zero] at hlhs_zero
  exact (mul_eq_zero.mp hlhs_zero).resolve_left hΦv_hat_ne
end SingularAndOriginVanishing
end AutomorphicForm.RankinSelberg.CuspidalStandardL

end PaperLib
