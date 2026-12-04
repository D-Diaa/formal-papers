/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain

import all PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
import all PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Sharp Higher-Power Siegel Moments (`p + 2 ≤ N`)

Refines the dyadic shell envelope of `SiegelShellMoment` via `m_max - m_min ≤ N * |M₀| + S_p` to
prove sharp general-power Siegel moments `∫⁻ g in siegelSL 𝕜 N c₀ M, powEnv p g ∂μ < ⊤` for all
`p + 2 ≤ N` over `ℝ` and `ℂ`, lifting across the archimedean product `BalSiegel`, left cusp
translates, and any congruence fundamental domain `C.fundDom` (`moment_cong_fund_pow`).
-/

public noncomputable section

open Filter Function Matrix MeasureTheory NumberField Set
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal NumberField Pointwise
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel

namespace PaperLib.Algebra.KTheory.BorelRegulator.HigherSiegelMoment

/-! ### 1. Sharp General-Power Siegel Moment (`p + 2 ≤ N`) -/

/-- General `p`-th power cusp integrand `ENNReal.ofReal ((1 + slEnv g) ^ p)` on `SL_N(𝕜)`
(`\label{def:br-hsm-pow}`). -/
@[expose]
def powEnv {𝕜 : Type*} [NormedField 𝕜] {N : ℕ} (p : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + slEnv g) ^ p)

/-- Unfolding rule for `powEnv` (`\label{def:br-hsm-pow}`). -/
@[simp]
theorem powEnv_apply {𝕜 : Type*} [NormedField 𝕜] {N : ℕ} (p : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    powEnv p g = ENNReal.ofReal ((1 + slEnv g) ^ p) :=
  rfl

/-- Pointwise lower bound `1 ≤ powEnv p g` (`\label{def:br-hsm-pow}`). -/
theorem one_le_powEnv {𝕜 : Type*} [NormedField 𝕜] {N : ℕ} (p : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    (1 : ℝ≥0∞) ≤ powEnv p g := by
  rw [powEnv_apply, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (le_add_of_nonneg_right (slEnv_nonneg g)))

/-- Global `p`-th power archimedean envelope integrand on `ArchProd F₀ N`
(`\label{def:br-hsm-pow}`). -/
@[expose]
def powArch {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (p : ℕ)
    (x : ArchProd F₀ N) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + archEnv x) ^ p)

/-- Unfolding rule for `powArch` (`\label{def:br-hsm-pow}`). -/
@[simp]
theorem powArch_apply {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (p : ℕ)
    (x : ArchProd F₀ N) :
    powArch p x = ENNReal.ofReal ((1 + archEnv x) ^ p) :=
  rfl

/-- Pointwise lower bound `1 ≤ powArch p x` (`\label{def:br-hsm-pow}`). -/
theorem one_le_powArch {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (p : ℕ)
    (x : ArchProd F₀ N) :
    (1 : ℝ≥0∞) ≤ powArch p x := by
  rw [powArch_apply, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (le_add_of_nonneg_right (archEnv_nonneg x)))

private theorem moment_siegel_pow_core {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {N p : ℕ} (hpN : p + 2 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [MeasurableSpace (GL (Fin N) 𝕜)] [BorelSpace (GL (Fin N) 𝕜)]
    [MeasurableSpace PGL(N, 𝕜)] [BorelSpace PGL(N, 𝕜)]
    (hd_vec : ∀ f : (Fin N → 𝕜) →ₗ[𝕜] (Fin N → 𝕜),
      |(f.restrictScalars ℝ).det| = ‖f.det‖ ^ Module.finrank ℝ 𝕜)
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (hhaar_dom : ∃ C : ℝ≥0, ∀ K : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜),
      IsCompact K → μ K ≤ C * Dynamics.pglExplicitHaar 𝕜 N (projSL 𝕜 N '' K))
    {c₀ M : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    (∫⁻ g in siegelSL 𝕜 N c₀ M, powEnv p g ∂μ) < ⊤ := by
  classical
  have hN1 : 1 ≤ N := by omega
  obtain ⟨C_dom, hC_dom⟩ := hhaar_dom
  set M₀ : ℤ := ⌊Real.logb 2 (c₀ / 2)⌋
  let ValidM : Set (Fin N → ℤ) :=
    { m | -(N : ℤ) ≤ ∑ i : Fin N, m i ∧ (∑ i : Fin N, m i) ≤ 0 ∧
      ∀ (j : ℕ) (hj : j + 1 < N), M₀ ≤ m ⟨j, Nat.lt_of_succ_lt hj⟩ - m ⟨j + 1, hj⟩ }
  let U_M : Set (GL (Fin N) 𝕜) :=
    { u | u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜 ∧
      ∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M }
  let slShell (m : Fin N → ℤ) : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜) :=
    { g | ∃ (u : GL (Fin N) 𝕜) (d : Fin N → ℝ) (k : GL (Fin N) 𝕜),
        u ∈ U_M ∧ (∀ i, (2 : ℝ) ^ (m i) ≤ d i ∧ d i ≤ (2 : ℝ) ^ (m i + 1)) ∧
        k ∈ unitarySubgroup (GL (Fin N) 𝕜) ∧
        g.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
          (k : Matrix (Fin N) (Fin N) 𝕜) }
  have hslShell_cp : ∀ m : Fin N → ℤ, IsCompact (slShell m) := fun m ↦ by
    let U_mat : Set (Matrix (Fin N) (Fin N) 𝕜) :=
      { A | A.IsUpperTriangular ∧ (∀ i, A i i = 1) ∧ ∀ i j : Fin N, i < j → ‖A i j‖ ≤ M }
    have hU_cl : IsClosed U_mat := by
      have h1 : IsClosed {A : Matrix (Fin N) (Fin N) 𝕜 | A.IsUpperTriangular} := by
        have hEq : {A : Matrix (Fin N) (Fin N) 𝕜 | A.IsUpperTriangular} =
            ⋂ (i : Fin N) (j : Fin N) (_ : j < i), {A | A i j = 0} := by
          ext A
          simp [Matrix.IsUpperTriangular, Matrix.BlockTriangular]
        rw [hEq]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
          isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
      have h2 : IsClosed {A : Matrix (Fin N) (Fin N) 𝕜 | ∀ i : Fin N, A i i = 1} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun i ↦
          isClosed_eq ((continuous_apply i).comp (continuous_apply i)) continuous_const
      have h3 : IsClosed {A : Matrix (Fin N) (Fin N) 𝕜 | ∀ i j : Fin N, i < j → ‖A i j‖ ≤ M} := by
        have hEq : {A : Matrix (Fin N) (Fin N) 𝕜 | ∀ i j : Fin N, i < j → ‖A i j‖ ≤ M} =
            ⋂ (i : Fin N) (j : Fin N) (_ : i < j), {A | ‖A i j‖ ≤ M} := by
          ext A
          simp
        rw [hEq]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
          isClosed_le (continuous_norm.comp ((continuous_apply j).comp (continuous_apply i)))
            continuous_const
      exact h1.inter (h2.inter h3)
    have hU_cp : IsCompact U_mat :=
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
        isCompact_closedBall (0 : 𝕜) (max M 1)).of_isClosed_subset hU_cl fun A hA i _ j _ ↦ by
          simp only [Metric.mem_closedBall, dist_zero_right]
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact (hA.2.2 i j hij).trans (le_max_left M 1)
          · rw [hA.2.1 i, norm_one]
            exact le_max_right M 1
          · rw [hA.1 hji, norm_zero]
            exact le_trans zero_le_one (le_max_right M 1)
    let D_set : Set (Fin N → ℝ) :=
      Set.univ.pi fun i : Fin N ↦ Set.Icc ((2 : ℝ) ^ (m i)) ((2 : ℝ) ^ (m i + 1))
    have hD_cp : IsCompact D_set := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK_cp : IsCompact (Units.val '' (unitarySubgroup (GL (Fin N) 𝕜) : Set (GL (Fin N) 𝕜))) :=
      Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.image Units.continuous_val
    let prodMap : Matrix (Fin N) (Fin N) 𝕜 × (Fin N → ℝ) × Matrix (Fin N) (Fin N) 𝕜 →
        Matrix (Fin N) (Fin N) 𝕜 :=
      fun p ↦ p.1 * Matrix.diagonal (fun i ↦ (p.2.1 i : 𝕜)) * p.2.2
    have hpm_cont : Continuous prodMap :=
      (continuous_fst.mul (Continuous.matrix_diagonal (continuous_pi fun i ↦
        RCLike.continuous_ofReal.comp ((continuous_apply i).comp
          (continuous_fst.comp continuous_snd))))).mul (continuous_snd.comp continuous_snd)
    let imgSet := prodMap '' (U_mat ×ˢ (D_set ×ˢ
      (Units.val '' (unitarySubgroup (GL (Fin N) 𝕜) : Set (GL (Fin N) 𝕜)))))
    have himg_cp : IsCompact imgSet := (hU_cp.prod (hD_cp.prod hK_cp)).image hpm_cont
    have hpre_eq : slShell m = Subtype.val ⁻¹' imgSet := by
      ext g
      constructor
      · rintro ⟨u, d, k, ⟨hu, huM⟩, hd, hk, hg_eq⟩
        have hu' : (u : Matrix (Fin N) (Fin N) 𝕜).IsUpperTriangular ∧
            ∀ i, (u : Matrix (Fin N) (Fin N) 𝕜) i i = 1 := by
          have h1 := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
          rwa [Matrix.isUpperUnitriangular_def] at h1
        exact ⟨((u : Matrix (Fin N) (Fin N) 𝕜), d, (k : Matrix (Fin N) (Fin N) 𝕜)),
          ⟨⟨hu'.1, hu'.2, huM⟩, fun i _ ↦ hd i, ⟨k, hk, rfl⟩⟩, hg_eq.symm⟩
      · rintro ⟨⟨A, d, K⟩, ⟨⟨hA1, hA2, hA3⟩, hd, ⟨k, hk, rfl⟩⟩, hg_eq⟩
        have hAtri : A.IsUpperUnitriangular := by
          rw [Matrix.isUpperUnitriangular_def]
          exact ⟨hA1, hA2⟩
        have hA_unit : IsUnit A :=
          (Matrix.isUnit_iff_isUnit_det A).mpr (by rw [hAtri.det_eq_one]; exact isUnit_one)
        let u : GL (Fin N) 𝕜 := hA_unit.unit
        have hu_val : (u : Matrix (Fin N) (Fin N) 𝕜) = A := IsUnit.unit_spec hA_unit
        refine ⟨u, d, k, ⟨?_, fun i j hij ↦ ?_⟩, fun i ↦ hd i trivial, hk, ?_⟩
        · rw [TauCeti.UpperUnitriangularGroup.mem_iff, hu_val]
          exact hAtri
        · rw [hu_val]
          exact hA3 i j hij
        · rw [hu_val]
          exact hg_eq.symm
    rw [hpre_eq]
    have hcl_pre : IsClosed (Subtype.val ⁻¹' imgSet : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜)) :=
      himg_cp.isClosed.preimage Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous
    exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.isCompact_iff.mpr
      (himg_cp.of_isClosed_subset
        (Matrix.SpecialLinearGroup.isClosedEmbedding_val.isClosedMap _ hcl_pre)
        (Set.image_preimage_subset _ _))
  have hcover : siegelSL 𝕜 N c₀ M ⊆ ⋃ m : ValidM, slShell m.1 := by
    intro g hg
    rw [mem_siegelSL, Dynamics.siegelSetGL_def] at hg
    obtain ⟨u, d, k, hu, huM, hd_pos, hd_ratio, hk, hg_eq⟩ := hg
    have hdet_u : ‖(u : Matrix (Fin N) (Fin N) 𝕜).det‖ = 1 := by
      rw [(TauCeti.UpperUnitriangularGroup.mem_iff.mp hu).det_eq_one, norm_one]
    have hdet_k : ‖(k : Matrix (Fin N) (Fin N) 𝕜).det‖ = 1 := by
      have hkU := TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk
      have hkk : (k : Matrix (Fin N) (Fin N) 𝕜)ᴴ * (k : Matrix (Fin N) (Fin N) 𝕜) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hkU
      have h1 : star (k : Matrix (Fin N) (Fin N) 𝕜).det *
          (k : Matrix (Fin N) (Fin N) 𝕜).det = 1 := by
        rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hkk, Matrix.det_one]
      have h2 : ‖(k : Matrix (Fin N) (Fin N) 𝕜).det‖ ^ 2 = 1 := by
        have := congrArg (‖·‖) h1
        simp only [norm_mul, norm_star, norm_one, ← sq] at this
        exact this
      nlinarith [norm_nonneg (k : Matrix (Fin N) (Fin N) 𝕜).det]
    have hd_prod : ∏ i : Fin N, d i = 1 := by
      have h1 : ‖(g.toGL : Matrix (Fin N) (Fin N) 𝕜).det‖ = 1 := by
        change ‖g.1.det‖ = 1
        rw [g.2, norm_one]
      rw [hg_eq, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, hdet_u, hdet_k,
        one_mul, mul_one, Matrix.det_diagonal, norm_prod] at h1
      have h2 : (∏ i : Fin N, ‖(d i : 𝕜)‖) = ∏ i : Fin N, d i :=
        Finset.prod_congr rfl fun i _ ↦ by rw [RCLike.norm_ofReal, abs_of_pos (hd_pos i)]
      rwa [h2] at h1
    let m : Fin N → ℤ := fun i ↦ ⌊Real.logb 2 (d i)⌋
    have hm_bounds : ∀ i, (2 : ℝ) ^ (m i) ≤ d i ∧ d i < (2 : ℝ) ^ (m i + 1) := fun i ↦ by
      have h1 : (m i : ℝ) ≤ Real.logb 2 (d i) := Int.floor_le _
      have h2 : Real.logb 2 (d i) < (m i : ℝ) + 1 := Int.lt_floor_add_one _
      have hpow_le : (2 : ℝ) ^ (m i) = (2 : ℝ) ^ (m i : ℝ) := (Real.rpow_intCast 2 (m i)).symm
      have hpow_lt : (2 : ℝ) ^ (m i + 1) = (2 : ℝ) ^ ((m i : ℝ) + 1) := by
        rw [← Real.rpow_intCast 2 (m i + 1), Int.cast_add, Int.cast_one]
      have hd_eq : d i = (2 : ℝ) ^ (Real.logb 2 (d i)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (hd_pos i)).symm
      rw [hpow_le, hpow_lt]
      refine ⟨?_, ?_⟩
      · conv_rhs => rw [hd_eq]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
      · conv_lhs => rw [hd_eq]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h2
    have hm_valid : m ∈ ValidM := by
      refine ⟨?_, ?_, ?_⟩
      · have hprod_lt : (1 : ℝ) < (2 : ℝ) ^ ((∑ i : Fin N, m i) + (N : ℤ)) := by
          rw [← hd_prod]
          let i₀ : Fin N := ⟨0, by omega⟩
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          have h2 : ∏ i : Fin N, (2 : ℝ) ^ (m i + 1) =
              (2 : ℝ) ^ ((∑ i : Fin N, m i) + (N : ℤ)) := by
            rw [prod_two_zpow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin]
            simp
          rw [← h2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, d i :=
            Finset.prod_pos fun i _ ↦ hd_pos i
          have hrest_le : ∏ i ∈ Finset.univ.erase i₀, d i ≤
              ∏ i ∈ Finset.univ.erase i₀, (2 : ℝ) ^ (m i + 1) :=
            Finset.prod_le_prod₀ (fun i _ ↦ (hd_pos i).le) fun i _ ↦ (hm_bounds i).2.le
          exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (hm_bounds i₀).2 hrest_pos)
            (mul_le_mul_of_nonneg_left hrest_le (zpow_pos (by norm_num) _).le)
        by_contra hle
        push Not at hle
        have : (2 : ℝ) ^ ((∑ i : Fin N, m i) + (N : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        simp only [zpow_zero] at this
        linarith
      · have hprod_le : (2 : ℝ) ^ (∑ i : Fin N, m i) ≤ 1 := by
          rw [← hd_prod, ← prod_two_zpow]
          gcongr with i _
          exact (hm_bounds i).1
        by_contra hgt
        push Not at hgt
        have : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ (∑ i : Fin N, m i) :=
          zpow_lt_zpow_right₀ (by norm_num) hgt
        simp only [zpow_zero] at this
        linarith
      · intro j hj
        have hlt : (c₀ / 2) * (2 : ℝ) ^ (m ⟨j + 1, hj⟩) <
            (2 : ℝ) ^ (m ⟨j, Nat.lt_of_succ_lt hj⟩) := by
          have h1 := (hm_bounds ⟨j + 1, hj⟩).1
          have h2 := (hm_bounds ⟨j, Nat.lt_of_succ_lt hj⟩).2
          rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] at h2
          have h3 : c₀ * (2 : ℝ) ^ (m ⟨j + 1, hj⟩) ≤ c₀ * d ⟨j + 1, hj⟩ :=
            mul_le_mul_of_nonneg_left h1 hc₀.le
          linarith [hd_ratio j hj]
        have hdiv : c₀ / 2 < (2 : ℝ) ^ (m ⟨j, Nat.lt_of_succ_lt hj⟩ - m ⟨j + 1, hj⟩) := by
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), lt_div_iff₀ (zpow_pos (by norm_num) _)]
          exact hlt
        have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hdiv
        rw [← Real.rpow_intCast (2 : ℝ), Real.logb_rpow (by norm_num) (by norm_num)] at hlog
        exact Int.le_of_lt (Int.floor_lt.mpr hlog)
    exact Set.mem_iUnion.mpr ⟨⟨m, hm_valid⟩, u, d, k, ⟨hu, huM⟩,
      fun i ↦ ⟨(hm_bounds i).1, (hm_bounds i).2.le⟩, hk, hg_eq⟩
  let Φ : ValidM → (Finset.Icc (-(N : ℤ)) 0) × (Fin (N - 1) → ℕ) := fun m ↦
    (⟨∑ k : Fin N, m.1 k, Finset.mem_Icc.mpr ⟨m.2.1, m.2.2.1⟩⟩,
      fun j ↦ (m.1 ⟨j.1, by omega⟩ - m.1 ⟨j.1 + 1, by omega⟩ - M₀).toNat)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ hEq
    have hsum_eq : ∑ k : Fin N, m₁ k = ∑ k : Fin N, m₂ k := congrArg (fun x ↦ x.1.1) hEq
    have hdiff_eq : ∀ (j : ℕ) (hj : j + 1 < N),
        m₁ ⟨j, Nat.lt_of_succ_lt hj⟩ - m₁ ⟨j + 1, hj⟩ =
          m₂ ⟨j, Nat.lt_of_succ_lt hj⟩ - m₂ ⟨j + 1, hj⟩ := fun j hj ↦ by
      have hcast := congrArg (Nat.cast (R := ℤ)) (congrFun (congrArg Prod.snd hEq) ⟨j, by omega⟩)
      dsimp only [Φ] at hcast
      rw [Int.ofNat_toNat, Int.ofNat_toNat, max_eq_left (sub_nonneg.mpr (hm₁.2.2 j hj)),
        max_eq_left (sub_nonneg.mpr (hm₂.2.2 j hj))] at hcast
      linarith
    have hshift : ∀ k : Fin N, m₁ k - m₂ k = m₁ ⟨0, by omega⟩ - m₂ ⟨0, by omega⟩ := fun ⟨k, hk⟩ ↦ by
      induction k with
      | zero => rfl
      | succ k ihk => linarith [hdiff_eq k hk, ihk (Nat.lt_of_succ_lt hk)]
    have hzero : m₁ ⟨0, by omega⟩ - m₂ ⟨0, by omega⟩ = 0 := by
      have hsum_diff : ∑ k : Fin N, (m₁ k - m₂ k) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
      have hconst : ∑ k : Fin N, (m₁ k - m₂ k) =
          (N : ℤ) * (m₁ ⟨0, by omega⟩ - m₂ ⟨0, by omega⟩) := by
        simp_rw [hshift]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hconst] at hsum_diff
      exact (mul_eq_zero.mp hsum_diff).resolve_left (Int.natCast_ne_zero.mpr (by omega))
    exact Subtype.ext (funext fun k ↦ by linarith [hshift k, hzero])
  set d_rk : ℕ := Module.finrank ℝ 𝕜
  have hd_pos : 1 ≤ d_rk := Nat.succ_le_of_lt (Module.finrank_pos (R := ℝ) (M := 𝕜))
  set B₁ : ℝ≥0∞ := (Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)
  have hB₁_lt : B₁ < ⊤ := (isCompact_closedBall (0 : 𝕜) 1).measure_lt_top
  set C_vol : ℝ≥0∞ :=
    (C_dom : ℝ≥0∞) * (B₁ ^ (N * N) * ENNReal.ofReal (M ^ (d_rk * (N * (N - 1) / 2))) *
      ENNReal.ofReal ((8 : ℝ) ^ (d_rk * (N * N))))
  have hC_vol_lt : C_vol < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top hB₁_lt) ENNReal.ofReal_lt_top)
        ENNReal.ofReal_lt_top)
  have hshell_vol : ∀ m : ValidM,
      μ (slShell m.1) ≤
        C_vol * ENNReal.ofReal
          ((2 : ℝ) ^ ((d_rk : ℤ) * ∑ k : Fin N, (2 * (k.1 : ℤ) + 1) * m.1 k)) := by
    intro ⟨m, _⟩
    let a : Fin N → ℝ := fun i ↦ 8 * (2 : ℝ) ^ (m i)
    have ha_pos : ∀ i, 0 < a i := fun _ ↦ by positivity
    let eRev : Fin N ≃ Fin N := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    let revPi := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ (Fin N → 𝕜)) eRev
    have hrev_apply : ∀ (X : Fin N → Fin N → 𝕜) (i : Fin N), revPi X i = X (Fin.rev i) := by
      intro X i
      change Equiv.piCongrLeft (fun _ : Fin N ↦ (Fin N → 𝕜)) eRev X i = X (Fin.rev i)
      simpa [eRev] using
        Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ (Fin N → 𝕜)) eRev X (Fin.rev i)
    have hrev_mp : MeasurePreserving revPi
        (Measure.pi fun _ : Fin N ↦ Dynamics.vecAddHaar 𝕜 N)
        (Measure.pi fun _ : Fin N ↦ Dynamics.vecAddHaar 𝕜 N) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N ↦ Dynamics.vecAddHaar 𝕜 N) eRev
    let T_pi : Set (Fin N → Fin N → 𝕜) := revPi ⁻¹' (gsBox 𝕜 N M N (fun i ↦ a (Fin.rev i)))
    let T : Set (Matrix (Fin N) (Fin N) 𝕜) := Matrix.of.symm ⁻¹' T_pi
    have hT_meas : MeasurableSet T :=
      ((meas_gsBox N M N _).preimage revPi.measurable).preimage
        (Matrix.ofMeasurableEquiv _ _ _).symm.measurable
    have hcp_m : IsCompact (slShell m) := hslShell_cp m
    have hmeas_img : MeasurableSet (projSL 𝕜 N '' slShell m) :=
      (hcp_m.image (cont_projSL 𝕜 N)).isClosed.measurableSet
    have hsub : Units.val '' ((Matrix.ProjGenLinGroup.mk (n := Fin N) (R := 𝕜)) ⁻¹'
        (projSL 𝕜 N '' slShell m) ∩ Dynamics.detShellGL 𝕜 N) ⊆ T := by
      rintro _ ⟨g, ⟨⟨g₀, ⟨u, d₀, k, ⟨hu, huM⟩, hd₀, hk, hg₀_eq⟩, hπeq⟩, hgD⟩, rfl⟩
      rw [Dynamics.mem_detShellGL] at hgD
      obtain ⟨c, hzg⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hπeq
      have hg_eq : (g : Matrix (Fin N) (Fin N) 𝕜) =
          (c : 𝕜) • ((u : Matrix (Fin N) (Fin N) 𝕜) *
            Matrix.diagonal (fun i ↦ (d₀ i : 𝕜)) *
            (k : Matrix (Fin N) (Fin N) 𝕜)) := by
        have h1 := congrArg Units.val hzg.symm
        rw [Units.val_mul] at h1
        have hg₀_coe : (g₀.toGL : Matrix (Fin N) (Fin N) 𝕜) = g₀.1 := rfl
        rw [hg₀_coe, hg₀_eq] at h1
        ext i j
        have h2 := congrFun (congrFun h1 i) j
        simpa [Matrix.GeneralLinearGroup.scalar, Matrix.mul_diagonal, mul_comm] using h2
      have hc_pos : 0 < ‖(c : 𝕜)‖ := norm_pos_iff.mpr c.ne_zero
      have hdet_g₀ : ‖g₀.1.det‖ = 1 := by rw [g₀.2, norm_one]
      have hdet_g : ‖(g : Matrix (Fin N) (Fin N) 𝕜).det‖ = ‖(c : 𝕜)‖ ^ N := by
        have h1 := congrArg Units.val hzg.symm
        have hg_sm : (g : Matrix (Fin N) (Fin N) 𝕜) = (c : 𝕜) • g₀.1 := by
          ext i j
          have h2 := congrFun (congrFun h1 i) j
          simpa [Matrix.GeneralLinearGroup.scalar, Matrix.mul_diagonal, mul_comm] using h2
        rw [hg_sm, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, hdet_g₀, mul_one]
      have hc_le4 : ‖(c : 𝕜)‖ ≤ 4 := by
        have hpow : ‖(c : 𝕜)‖ ^ N ≤ (4 : ℝ) ^ N := by
          calc ‖(c : 𝕜)‖ ^ N = ‖(g : Matrix (Fin N) (Fin N) 𝕜).det‖ := hdet_g.symm
            _ ≤ (2 : ℝ) ^ N := hgD.2.le
            _ ≤ (4 : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
        by_contra hgt
        push Not at hgt
        linarith [pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 4) (by omega : N ≠ 0)]
      set ω : 𝕜 := ((‖(c : 𝕜)‖⁻¹ : ℝ) : 𝕜) * (c : 𝕜)
      have hω_norm : ‖ω‖ = 1 := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hc_pos),
          inv_mul_cancel₀ hc_pos.ne']
      have hω_star : star ω * ω = 1 := by
        have hconj_eq : star ω * ω = ((‖ω‖ ^ 2 : ℝ) : 𝕜) := by
          rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
        rw [hconj_eq, hω_norm, one_pow, RCLike.ofReal_one]
      have hω_ne : ω ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hω_norm
        norm_num at hω_norm
      let sω : GL (Fin N) 𝕜 := Matrix.GeneralLinearGroup.scalar (Fin N) (Units.mk0 ω hω_ne)
      have hsω_u : sω ∈ unitarySubgroup (GL (Fin N) 𝕜) := by
        rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff']
        change (Matrix.diagonal (fun _ : Fin N ↦ ω))ᴴ * Matrix.diagonal (fun _ : Fin N ↦ ω) = 1
        ext i j
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, -RCLike.star_def, hω_star]
      let k' : GL (Fin N) 𝕜 := sω * k
      let d' : Fin N → ℝ := fun i ↦ ‖(c : 𝕜)‖ * d₀ i
      have hd₀_pos : ∀ i, 0 < d₀ i := fun i ↦
        lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) (m i)) (hd₀ i).1
      have hd'_pos : ∀ i, 0 < d' i := fun i ↦ mul_pos hc_pos (hd₀_pos i)
      have hd'_le : ∀ i, d' i ≤ a i := fun i ↦ by
        dsimp only [d', a]
        have h1 : d₀ i ≤ 2 * (2 : ℝ) ^ (m i) := by
          have := (hd₀ i).2
          rwa [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] at this
        have h2 := mul_le_mul hc_le4 h1 (hd₀_pos i).le (by norm_num)
        linarith
      have hg_eq' : (g : Matrix (Fin N) (Fin N) 𝕜) =
          (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d' i : 𝕜)) *
            (k' : Matrix (Fin N) (Fin N) 𝕜) := by
        rw [hg_eq]
        have hd'_mat : Matrix.diagonal (fun i ↦ (d' i : 𝕜)) =
            (‖(c : 𝕜)‖ : 𝕜) • Matrix.diagonal (fun i ↦ (d₀ i : 𝕜)) := by
          ext i j
          simp [Matrix.diagonal_apply, d', RCLike.ofReal_mul]
        have hω_mat : (sω : Matrix (Fin N) (Fin N) 𝕜) = ω • 1 := by
          ext i j
          simp [sω, Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply, Matrix.one_apply]
        have hsmul_d : (‖(c : 𝕜)‖ : 𝕜) * ω = (c : 𝕜) := by
          simp only [ω, ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
            RCLike.ofReal_one, one_mul]
        change (c : 𝕜) • _ = _ * _ * ((sω * k : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜)
        rw [Units.val_mul, hd'_mat, hω_mat, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm ω, hsmul_d]
      change revPi (Matrix.of.symm (g : Matrix (Fin N) (Fin N) 𝕜)) ∈
        gsBox 𝕜 N M N (fun i ↦ a (Fin.rev i))
      have hrev_g : revPi (Matrix.of.symm (g : Matrix (Fin N) (Fin N) 𝕜)) =
          fun i : Fin N ↦
            ((u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun j ↦ (d' j : 𝕜)) *
              (k' : Matrix (Fin N) (Fin N) 𝕜)) (Fin.rev i) := by
        funext i
        rw [hrev_apply, hg_eq']
        rfl
      rw [hrev_g]
      exact rev_mem_gsBox hu huM (mul_mem hsω_u hk) hd'_pos hd'_le
    have hvol := pi_gsBox_le (𝕜 := 𝕜) (n := N) M hM hd_vec N le_rfl
      (fun i ↦ a (Fin.rev i)) (fun i ↦ ha_pos (Fin.rev i))
    have hpre_vol : Dynamics.matAddHaar 𝕜 N T =
        (Measure.pi fun _ : Fin N ↦ Dynamics.vecAddHaar 𝕜 N)
          (gsBox 𝕜 N M N (fun i ↦ a (Fin.rev i))) := by
      rw [Dynamics.matAddHaar_apply 𝕜 N hT_meas]
      exact hrev_mp.measure_preimage (meas_gsBox N M N _).nullMeasurableSet
    have hpgl_le : Dynamics.pglExplicitHaar 𝕜 N (projSL 𝕜 N '' slShell m) ≤
        B₁ ^ (N * N) * ENNReal.ofReal (M ^ (d_rk * (N * (N - 1) / 2))) *
          ENNReal.ofReal ((8 : ℝ) ^ (d_rk * (N * N))) *
          ENNReal.ofReal ((2 : ℝ) ^ ((d_rk : ℤ) * ∑ k : Fin N, (2 * (k.1 : ℤ) + 1) * m k)) := by
      refine (Dynamics.pglExplicitHaar_le_matAddHaar hmeas_img hsub).trans
        (hpre_vol.le.trans (hvol.trans (le_of_eq ?_)))
      have hreidx :
          ∏ j : Fin N, ENNReal.ofReal ((a (Fin.rev j)) ^ (d_rk * (N + N - 1 - 2 * j.1))) =
          ∏ k : Fin N, ENNReal.ofReal ((a k) ^ (d_rk * (2 * k.1 + 1))) := by
        refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans
          (Equiv.prod_comp eRev (fun k ↦ ENNReal.ofReal ((a k) ^ (d_rk * (2 * k.1 + 1)))))
        simp only [eRev, Equiv.coe_fn_mk, Fin.val_rev]
        congr 3
        have hj : j.1 < N := j.2
        omega
      have hsum_odds : ∀ r : ℕ, ∑ k : Fin r, (2 * k.1 + 1) = r * r := fun r ↦ by
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, ihr]
          ring
      have hprod_eval :
          ∏ k : Fin N, ENNReal.ofReal ((a k) ^ (d_rk * (2 * k.1 + 1))) =
          ENNReal.ofReal ((8 : ℝ) ^ (d_rk * (N * N))) *
            ENNReal.ofReal
              ((2 : ℝ) ^ ((d_rk : ℤ) * ∑ k : Fin N, (2 * (k.1 : ℤ) + 1) * m k)) := by
        have hfactor : ∀ k : Fin N,
            ENNReal.ofReal ((a k) ^ (d_rk * (2 * k.1 + 1))) =
              ENNReal.ofReal ((8 : ℝ) ^ (d_rk * (2 * k.1 + 1))) *
                ENNReal.ofReal
                  ((2 : ℝ) ^ ((d_rk : ℤ) * ((2 * (k.1 : ℤ) + 1) * m k))) := fun k ↦ by
          dsimp only [a]
          rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [← zpow_natCast ((2 : ℝ) ^ (m k)), ← _root_.zpow_mul]
          congr 1
          push_cast
          ring
        simp_rw [hfactor, Finset.prod_mul_distrib]
        congr 1
        · rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),
            Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum_odds N]
        · rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),
            prod_two_zpow, ← Finset.mul_sum]
      rw [hreidx, hprod_eval]
      ring
    calc μ (slShell m)
        ≤ (C_dom : ℝ≥0∞) * Dynamics.pglExplicitHaar 𝕜 N (projSL 𝕜 N '' slShell m) :=
          hC_dom (slShell m) hcp_m
      _ ≤ (C_dom : ℝ≥0∞) * (B₁ ^ (N * N) * ENNReal.ofReal (M ^ (d_rk * (N * (N - 1) / 2))) *
            ENNReal.ofReal ((8 : ℝ) ^ (d_rk * (N * N))) *
            ENNReal.ofReal ((2 : ℝ) ^ ((d_rk : ℤ) * ∑ k : Fin N, (2 * (k.1 : ℤ) + 1) * m k))) := by
          gcongr
      _ = C_vol * ENNReal.ofReal
            ((2 : ℝ) ^ ((d_rk : ℤ) * ∑ k : Fin N, (2 * (k.1 : ℤ) + 1) * m k)) := by
          dsimp [C_vol]
          ring
  set K_u : ℝ := (N : ℝ) ^ 3 * (1 + M) ^ N * 2
  set C_env : ℝ := 1 + K_u * K_u * (2 : ℝ) ^ ((N : ℤ) * |M₀|)
  have hshell_env : ∀ (m : ValidM), ∀ g ∈ slShell m.1,
      (1 + slEnv g) ^ p ≤
        C_env ^ p * (2 : ℝ) ^ ((p : ℤ) * ∑ j : Fin (N - 1), (((Φ m).2 j : ℕ) : ℤ)) := by
    intro m g ⟨u, d, k, ⟨hu, huM⟩, hd, hk, hg_eq⟩
    let S_p : ℤ := ∑ j : Fin (N - 1), (((Φ m).2 j : ℕ) : ℤ)
    have hdiff_le : ∀ a b : Fin N, |m.1 a - m.1 b| ≤ (N : ℤ) * |M₀| + S_p := fun a b ↦ by
      have h1 := tel_abs_diff m.1 a b
      have h2 : (∑ j : Fin (N - 1), |m.1 ⟨j.1, by omega⟩ - m.1 ⟨j.1 + 1, by omega⟩|) ≤
          ∑ j : Fin (N - 1), (|M₀| + (((Φ m).2 j : ℕ) : ℤ)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hdecomp : m.1 ⟨j.1, by omega⟩ - m.1 ⟨j.1 + 1, by omega⟩ =
            M₀ + (((Φ m).2 j : ℕ) : ℤ) := by
          dsimp only [Φ]
          rw [Int.ofNat_toNat, max_eq_left (sub_nonneg.mpr (m.2.2.2 j.1 (by omega)))]
          ring
        rw [hdecomp]
        exact (abs_add_le M₀ _).trans (add_le_add le_rfl (le_of_eq (abs_of_nonneg (by positivity))))
      have h3 : (∑ _j : Fin (N - 1), |M₀|) ≤ (N : ℤ) * |M₀| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by omega) (abs_nonneg M₀)
      rw [Finset.sum_add_distrib] at h2
      linarith
    have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN1⟩, Finset.mem_univ _⟩
    let m_max : ℤ := Finset.univ.sup' huniv_ne m.1
    let m_min : ℤ := Finset.univ.inf' huniv_ne m.1
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' huniv_ne m.1
    obtain ⟨b₀, _, hb₀⟩ := Finset.exists_mem_eq_inf' huniv_ne m.1
    have hgap_le : m_max - m_min ≤ (N : ℤ) * |M₀| + S_p := by
      dsimp only [m_max, m_min]
      rw [ha₀, hb₀]
      exact (le_abs_self _).trans (hdiff_le a₀ b₀)
    have hkU : (k : Matrix (Fin N) (Fin N) 𝕜) ∈ Matrix.unitaryGroup (Fin N) 𝕜 :=
      TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk
    have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
    have hu_entry : ∀ i j : Fin N,
        ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ (1 + M) ^ N := fun i j ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · calc ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M := huM i j hij
          _ ≤ 1 + M := by linarith
          _ = (1 + M) ^ 1 := (pow_one _).symm
          _ ≤ (1 + M) ^ N := pow_le_pow_right₀ (by linarith) hN1
      · rw [hu'.apply_diag i, norm_one]
        exact one_le_pow₀ (by linarith)
      · rw [hu'.isUpperTriangular hji, norm_zero]
        positivity
    have hnorm_g : matNorm g ≤ K_u * (2 : ℝ) ^ m_max := by
      have hent : ∀ i j : Fin N,
          ‖g.1 i j‖ ≤ (N : ℝ) * (1 + M) ^ N * 2 * (2 : ℝ) ^ m_max := fun i j ↦ by
        rw [hg_eq, Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ l : Fin N,
            ‖((u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun r ↦ (d r : 𝕜))) i l *
              (k : Matrix (Fin N) (Fin N) 𝕜) l j‖ ≤
              (1 + M) ^ N * 2 * (2 : ℝ) ^ m_max := fun l ↦ by
          rw [Matrix.mul_diagonal, norm_mul, norm_mul, RCLike.norm_ofReal,
            abs_of_pos (lt_of_lt_of_le (zpow_pos (by norm_num) _) (hd l).1)]
          have hk1 := unitary_entry_le hkU l j
          have hd_l : d l ≤ 2 * (2 : ℝ) ^ m_max := by
            calc d l ≤ (2 : ℝ) ^ (m.1 l + 1) := (hd l).2
              _ = 2 * (2 : ℝ) ^ (m.1 l) := by rw [zpow_add_one₀ (by norm_num), mul_comm]
              _ ≤ 2 * (2 : ℝ) ^ m_max :=
                mul_le_mul_of_nonneg_left
                  (zpow_le_zpow_right₀ (by norm_num) (Finset.le_sup' m.1 (Finset.mem_univ l)))
                  (by norm_num)
          calc ‖(u : Matrix (Fin N) (Fin N) 𝕜) i l‖ * d l *
                ‖(k : Matrix (Fin N) (Fin N) 𝕜) l j‖
              ≤ ((1 + M) ^ N * (2 * (2 : ℝ) ^ m_max)) * 1 :=
                mul_le_mul (mul_le_mul (hu_entry i l) hd_l
                  (lt_of_lt_of_le (zpow_pos (by norm_num) _) (hd l).1).le (by positivity))
                  hk1 (norm_nonneg _) (by positivity)
            _ = (1 + M) ^ N * 2 * (2 : ℝ) ^ m_max := by ring
        calc ∑ l : Fin N, ‖((u : Matrix (Fin N) (Fin N) 𝕜) *
                Matrix.diagonal (fun r ↦ (d r : 𝕜))) i l *
                (k : Matrix (Fin N) (Fin N) 𝕜) l j‖
            ≤ ∑ _l : Fin N, ((1 + M) ^ N * 2 * (2 : ℝ) ^ m_max) :=
              Finset.sum_le_sum fun l _ ↦ hterm l
          _ = (N : ℝ) * (1 + M) ^ N * 2 * (2 : ℝ) ^ m_max := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      rw [matNorm_def]
      calc ∑ i : Fin N, ∑ j : Fin N, ‖g.1 i j‖
          ≤ ∑ _i : Fin N, ∑ _j : Fin N, ((N : ℝ) * (1 + M) ^ N * 2 * (2 : ℝ) ^ m_max) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hent i j
        _ = K_u * (2 : ℝ) ^ m_max := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K_u]
            ring
    have hnorm_inv : matNorm g⁻¹ ≤ K_u * (2 : ℝ) ^ (-m_min) := by
      have hd_pos_p : ∀ i, 0 < d i := fun i ↦
        lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) (m.1 i)) (hd i).1
      let aGL : GL (Fin N) 𝕜 :=
        Units.mkOfMulEqOne (Matrix.diagonal fun i ↦ (d i : 𝕜))
          (Matrix.diagonal fun i ↦ ((d i : 𝕜))⁻¹) (by
            ext i j
            simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with h
            · exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hd_pos_p i).ne')
            · rfl)
      have htoGL_eq : g.toGL = u * aGL * k := Units.ext hg_eq
      have hinv_eq : (g⁻¹).1 = ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) *
          Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) *
          ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) := by
        have h1 : (g⁻¹).toGL = k⁻¹ * aGL⁻¹ * u⁻¹ := by
          rw [map_inv, htoGL_eq]
          group
        have h2 := congrArg Units.val h1
        have ha_inv : ((aGL⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) =
            Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) := by
          ext i j
          change (Matrix.diagonal fun l ↦ ((d l : 𝕜))⁻¹) i j = _
          simp [Matrix.diagonal_apply]
        have hg_inv_coe : ((g⁻¹).toGL : Matrix (Fin N) (Fin N) 𝕜) = (g⁻¹).1 := rfl
        rw [hg_inv_coe, Units.val_mul, Units.val_mul, ha_inv] at h2
        exact h2
      have hk_invU : ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) ∈
          Matrix.unitaryGroup (Fin N) 𝕜 :=
        TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp (inv_mem hk)
      have hu_inv_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem hu)
      have hu_inv_le := Dynamics.norm_inv_upperUnitriangular_le hu hM huM
      have hu_inv_ent : ∀ i j : Fin N,
          ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ (1 + M) ^ N := fun i j ↦ by
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact hu_inv_le i j hij
        · rw [hu_inv_tri.apply_diag i, norm_one]
          exact one_le_pow₀ (by linarith)
        · rw [hu_inv_tri.isUpperTriangular hji, norm_zero]
          positivity
      have hent : ∀ i j : Fin N,
          ‖(g⁻¹).1 i j‖ ≤ (N : ℝ) * (1 + M) ^ N * 2 * (2 : ℝ) ^ (-m_min) := fun i j ↦ by
        rw [hinv_eq, Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ l : Fin N,
            ‖(((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) *
                Matrix.diagonal (fun r ↦ ((d r)⁻¹ : 𝕜))) i l *
              ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) l j‖ ≤
              (1 + M) ^ N * 2 * (2 : ℝ) ^ (-m_min) := fun l ↦ by
          rw [Matrix.mul_diagonal, norm_mul, norm_mul, norm_inv, RCLike.norm_ofReal,
            abs_of_pos (hd_pos_p l)]
          have hk1 := unitary_entry_le hk_invU i l
          have hd_l : (d l)⁻¹ ≤ 2 * (2 : ℝ) ^ (-m_min) := by
            have hinv1 : (d l)⁻¹ ≤ (2 : ℝ) ^ (-m.1 l) := by
              rw [_root_.zpow_neg]
              exact inv_anti₀ (zpow_pos (by norm_num) _) (hd l).1
            have hneg_le : -m.1 l ≤ -m_min := neg_le_neg (Finset.inf'_le m.1 (Finset.mem_univ l))
            calc (d l)⁻¹ ≤ (2 : ℝ) ^ (-m.1 l) := hinv1
              _ ≤ (2 : ℝ) ^ (-m_min) := zpow_le_zpow_right₀ (by norm_num) hneg_le
              _ ≤ 2 * (2 : ℝ) ^ (-m_min) := by
                linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-m_min)]
          calc ‖((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i l‖ * (d l)⁻¹ *
                ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) l j‖
              ≤ (1 * (2 * (2 : ℝ) ^ (-m_min))) * (1 + M) ^ N :=
                mul_le_mul (mul_le_mul hk1 hd_l (inv_pos.mpr (hd_pos_p l)).le zero_le_one)
                  (hu_inv_ent l j) (norm_nonneg _) (by positivity)
            _ = (1 + M) ^ N * 2 * (2 : ℝ) ^ (-m_min) := by ring
        calc ∑ l : Fin N, ‖(((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) *
                Matrix.diagonal (fun r ↦ ((d r)⁻¹ : 𝕜))) i l *
                ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) l j‖
            ≤ ∑ _l : Fin N, ((1 + M) ^ N * 2 * (2 : ℝ) ^ (-m_min)) :=
              Finset.sum_le_sum fun l _ ↦ hterm l
          _ = (N : ℝ) * (1 + M) ^ N * 2 * (2 : ℝ) ^ (-m_min) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      rw [matNorm_def]
      calc ∑ i : Fin N, ∑ j : Fin N, ‖(g⁻¹).1 i j‖
          ≤ ∑ _i : Fin N, ∑ _j : Fin N, ((N : ℝ) * (1 + M) ^ N * 2 * (2 : ℝ) ^ (-m_min)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hent i j
        _ = K_u * (2 : ℝ) ^ (-m_min) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K_u]
            ring
    have hsp_nn : (0 : ℤ) ≤ S_p := Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have h1_le_2sp : (1 : ℝ) ≤ (2 : ℝ) ^ S_p := one_le_zpow₀ (by norm_num) hsp_nn
    have henv_le : 1 + slEnv g ≤ C_env * (2 : ℝ) ^ S_p := by
      have hz : (2 : ℝ) ^ m_max * (2 : ℝ) ^ (-m_min) ≤
          (2 : ℝ) ^ ((N : ℤ) * |M₀|) * (2 : ℝ) ^ S_p := by
        rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← sub_eq_add_neg]
        exact zpow_le_zpow_right₀ (by norm_num) hgap_le
      calc 1 + slEnv g
          ≤ 1 + (K_u * (2 : ℝ) ^ m_max) * (K_u * (2 : ℝ) ^ (-m_min)) :=
            add_le_add le_rfl (mul_le_mul hnorm_g hnorm_inv (matNorm_nonneg _) (by positivity))
        _ = 1 + K_u * K_u * ((2 : ℝ) ^ m_max * (2 : ℝ) ^ (-m_min)) := by ring
        _ ≤ 1 + K_u * K_u * ((2 : ℝ) ^ ((N : ℤ) * |M₀|) * (2 : ℝ) ^ S_p) := by
            gcongr
        _ ≤ (2 : ℝ) ^ S_p + K_u * K_u * (2 : ℝ) ^ ((N : ℤ) * |M₀|) * (2 : ℝ) ^ S_p := by
            linarith [h1_le_2sp]
        _ = C_env * (2 : ℝ) ^ S_p := by
            dsimp [C_env]
            ring
    calc (1 + slEnv g) ^ p
        ≤ (C_env * (2 : ℝ) ^ S_p) ^ p :=
          pow_le_pow_left₀ (add_nonneg zero_le_one (slEnv_nonneg g)) henv_le p
      _ = C_env ^ p * (2 : ℝ) ^ ((p : ℤ) * S_p) := by
          rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ S_p) p, ← _root_.zpow_mul, mul_comm S_p]
  set W : ℤ := ∑ j : Fin (N - 1), (j.1 + 1 : ℤ) * ((N - 1 - j.1 : ℕ) : ℤ)
  set C_exp : ℝ≥0∞ := ENNReal.ofReal (C_env ^ p * (2 : ℝ) ^ (-(d_rk : ℤ) * M₀ * W))
  have hterm_le : ∀ m : ValidM,
      ENNReal.ofReal (C_env ^ p * (2 : ℝ) ^ ((p : ℤ) * ∑ j : Fin (N - 1), (((Φ m).2 j : ℕ) : ℤ))) *
        (C_vol * ENNReal.ofReal
          ((2 : ℝ) ^ ((d_rk : ℤ) * ∑ k : Fin N, (2 * (k.1 : ℤ) + 1) * m.1 k))) ≤
        (C_vol * C_exp) * ∏ j : Fin (N - 1), ((2 : ℝ≥0∞)⁻¹) ^ ((Φ m).2 j) := fun m ↦ by
    let S_p : ℤ := ∑ j : Fin (N - 1), (((Φ m).2 j : ℕ) : ℤ)
    have hsum_le : (N : ℤ) * (∑ k : Fin N, m.1 k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg N) m.2.2.1
    have hdiff_decomp : ∀ j : Fin (N - 1),
        m.1 ⟨j.1, by omega⟩ - m.1 ⟨j.1 + 1, by omega⟩ =
          M₀ + (((Φ m).2 j : ℕ) : ℤ) := fun j ↦ by
      dsimp only [Φ]
      rw [Int.ofNat_toNat, max_eq_left (sub_nonneg.mpr (m.2.2.2 j.1 (by omega)))]
      ring
    have hexp_le : ∑ k : Fin N, (2 * (k.1 : ℤ) + 1) * m.1 k ≤
        -(M₀ * W) - ((N - 1 : ℕ) : ℤ) * S_p := by
      rw [abel_sum_exp m.1]
      have hge : M₀ * W + ((N - 1 : ℕ) : ℤ) * S_p ≤
          ∑ j : Fin (N - 1), (j.1 + 1 : ℤ) * ((N - 1 - j.1 : ℕ) : ℤ) *
            (m.1 ⟨j.1, by omega⟩ - m.1 ⟨j.1 + 1, by omega⟩) := by
        have hW : M₀ * W = ∑ j : Fin (N - 1),
            (j.1 + 1 : ℤ) * ((N - 1 - j.1 : ℕ) : ℤ) * M₀ := by
          dsimp only [W]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hN1_sum : ((N - 1 : ℕ) : ℤ) * S_p =
            ∑ j : Fin (N - 1), ((N - 1 : ℕ) : ℤ) * (((Φ m).2 j : ℕ) : ℤ) := by
          dsimp only [S_p]
          rw [Finset.mul_sum]
        rw [hW, hN1_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hdiff_decomp j, mul_add]
        have hj : j.1 < N - 1 := j.2
        have hcoeff : ((N - 1 : ℕ) : ℤ) ≤ (j.1 + 1 : ℤ) * ((N - 1 - j.1 : ℕ) : ℤ) := by
          have h0 : (0 : ℤ) ≤ (j.1 : ℤ) := Int.natCast_nonneg _
          have h1 : (0 : ℤ) ≤ ((N - 1 - j.1 : ℕ) : ℤ) - 1 := by omega
          have heq : (j.1 + 1 : ℤ) * ((N - 1 - j.1 : ℕ) : ℤ) - ((N - 1 : ℕ) : ℤ) =
              (j.1 : ℤ) * (((N - 1 - j.1 : ℕ) : ℤ) - 1) := by
            have hcast : ((N - 1 - j.1 : ℕ) : ℤ) = ((N - 1 : ℕ) : ℤ) - (j.1 : ℤ) := by omega
            rw [hcast]
            ring
          nlinarith
        nlinarith [Int.natCast_nonneg ((Φ m).2 j), hcoeff]
      linarith [hsum_le, hge]
    have hsp_nn : (0 : ℤ) ≤ S_p := Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have hd_exp_le : (p : ℤ) * S_p + (d_rk : ℤ) * ∑ k : Fin N, (2 * (k.1 : ℤ) + 1) * m.1 k ≤
        -(d_rk : ℤ) * M₀ * W - S_p := by
      have h1 := mul_le_mul_of_nonneg_left hexp_le (Int.natCast_nonneg d_rk)
      have hd1 : (1 : ℤ) ≤ (d_rk : ℤ) := Int.ofNat_le.mpr hd_pos
      have hp1 : (p : ℤ) + 1 ≤ ((N - 1 : ℕ) : ℤ) := by omega
      have hp_drk : (p : ℤ) + 1 ≤ (d_rk : ℤ) * ((N - 1 : ℕ) : ℤ) :=
        hp1.trans (le_mul_of_one_le_left (by omega) hd1)
      nlinarith [h1, hp_drk, hsp_nn]
    have hpow_le : C_env ^ p * (2 : ℝ) ^ ((p : ℤ) * S_p) *
          (2 : ℝ) ^ ((d_rk : ℤ) * ∑ k : Fin N, (2 * (k.1 : ℤ) + 1) * m.1 k) ≤
        (C_env ^ p * (2 : ℝ) ^ (-(d_rk : ℤ) * M₀ * W)) *
          ∏ j : Fin (N - 1), ((2 : ℝ)⁻¹) ^ ((Φ m).2 j) := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num)]
      refine (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hd_exp_le)
        (by positivity)).trans_eq ?_
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), ← mul_assoc]
      congr 1
      dsimp only [S_p]
      rw [← Finset.sum_neg_distrib, ← prod_two_zpow]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [_root_.zpow_neg, zpow_natCast, inv_pow]
    have hofReal :
        ENNReal.ofReal (C_env ^ p * (2 : ℝ) ^ ((p : ℤ) * S_p)) *
          ENNReal.ofReal ((2 : ℝ) ^ ((d_rk : ℤ) * ∑ k : Fin N, (2 * (k.1 : ℤ) + 1) * m.1 k)) ≤
        C_exp * ∏ j : Fin (N - 1), ((2 : ℝ≥0∞)⁻¹) ^ ((Φ m).2 j) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine (ENNReal.ofReal_le_ofReal hpow_le).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]
    calc ENNReal.ofReal (C_env ^ p * (2 : ℝ) ^ ((p : ℤ) * S_p)) *
          (C_vol * ENNReal.ofReal
            ((2 : ℝ) ^ ((d_rk : ℤ) * ∑ k : Fin N, (2 * (k.1 : ℤ) + 1) * m.1 k)))
        = C_vol * (ENNReal.ofReal (C_env ^ p * (2 : ℝ) ^ ((p : ℤ) * S_p)) *
            ENNReal.ofReal
              ((2 : ℝ) ^ ((d_rk : ℤ) * ∑ k : Fin N, (2 * (k.1 : ℤ) + 1) * m.1 k))) := by ring
      _ ≤ C_vol * (C_exp * ∏ j : Fin (N - 1), ((2 : ℝ≥0∞)⁻¹) ^ ((Φ m).2 j)) := by
          gcongr
      _ = (C_vol * C_exp) * ∏ j : Fin (N - 1), ((2 : ℝ≥0∞)⁻¹) ^ ((Φ m).2 j) := by ring
  have hgeom_lt :
      ∑' x : (Finset.Icc (-(N : ℤ)) 0) × (Fin (N - 1) → ℕ),
        ∏ j : Fin (N - 1), ((2 : ℝ≥0∞)⁻¹) ^ (x.2 j) < ⊤ := by
    rw [tsum_prod']
    simp_rw [tsum_geom_pi, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.pow_lt_top (by simp))
  have htsum_le :
      ∑' m : ValidM, ∏ j : Fin (N - 1), ((2 : ℝ≥0∞)⁻¹) ^ ((Φ m).2 j) ≤
        ∑' x : (Finset.Icc (-(N : ℤ)) 0) × (Fin (N - 1) → ℕ),
          ∏ j : Fin (N - 1), ((2 : ℝ≥0∞)⁻¹) ^ (x.2 j) :=
    tsum_comp_le_tsum_of_injective hΦ_inj
      (fun x : (Finset.Icc (-(N : ℤ)) 0) × (Fin (N - 1) → ℕ) ↦
        ∏ j : Fin (N - 1), ((2 : ℝ≥0∞)⁻¹) ^ (x.2 j))
  have _ : Countable ValidM := by
    have _ : Countable (Fin N → ℤ) := inferInstance
    exact Subtype.countable
  calc ∫⁻ g in siegelSL 𝕜 N c₀ M, powEnv p g ∂μ
      ≤ ∫⁻ g in ⋃ m : ValidM, slShell m.1, powEnv p g ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' m : ValidM, ∫⁻ g in slShell m.1, powEnv p g ∂μ :=
        lintegral_iUnion_le (fun m : ValidM ↦ slShell m.1) (powEnv p)
    _ ≤ ∑' m : ValidM,
          ENNReal.ofReal
            (C_env ^ p * (2 : ℝ) ^ ((p : ℤ) * ∑ j : Fin (N - 1), (((Φ m).2 j : ℕ) : ℤ))) *
          μ (slShell m.1) := by
        refine tsum_le_tsum fun m ↦ ?_
        have hmeas_sh : MeasurableSet (slShell m.1) := (hslShell_cp m.1).isClosed.measurableSet
        calc ∫⁻ g in slShell m.1, powEnv p g ∂μ
            ≤ ∫⁻ _ in slShell m.1,
                ENNReal.ofReal
                  (C_env ^ p * (2 : ℝ) ^ ((p : ℤ) *
                    ∑ j : Fin (N - 1), (((Φ m).2 j : ℕ) : ℤ))) ∂μ :=
              setLIntegral_mono' hmeas_sh fun g hg ↦
                ENNReal.ofReal_le_ofReal (hshell_env m g hg)
          _ = _ := setLIntegral_const _ _
    _ ≤ ∑' m : ValidM,
          ENNReal.ofReal
            (C_env ^ p * (2 : ℝ) ^ ((p : ℤ) * ∑ j : Fin (N - 1), (((Φ m).2 j : ℕ) : ℤ))) *
          (C_vol * ENNReal.ofReal
            ((2 : ℝ) ^ ((d_rk : ℤ) * ∑ k : Fin N, (2 * (k.1 : ℤ) + 1) * m.1 k))) := by
        refine tsum_le_tsum fun m ↦ ?_
        have hm := hshell_vol m
        gcongr
    _ ≤ ∑' m : ValidM, (C_vol * C_exp) * ∏ j : Fin (N - 1), ((2 : ℝ≥0∞)⁻¹) ^ ((Φ m).2 j) :=
        tsum_le_tsum hterm_le
    _ = (C_vol * C_exp) * ∑' m : ValidM, ∏ j : Fin (N - 1), ((2 : ℝ≥0∞)⁻¹) ^ ((Φ m).2 j) :=
        ENNReal.tsum_mul_left
    _ ≤ (C_vol * C_exp) *
          ∑' x : (Finset.Icc (-(N : ℤ)) 0) × (Fin (N - 1) → ℕ),
            ∏ j : Fin (N - 1), ((2 : ℝ≥0∞)⁻¹) ^ (x.2 j) := by
        gcongr
    _ < ⊤ :=
        ENNReal.mul_lt_top (ENNReal.mul_lt_top hC_vol_lt ENNReal.ofReal_lt_top) hgeom_lt

/-- **Sharp General-Power Siegel Moment on `SL_N(ℝ)` (`p + 2 ≤ N`)**
(`\label{thm:br-hsm-moment}`). -/
theorem moment_siegel_pow_real {N p : ℕ} (hpN : p + 2 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μ.IsHaarMeasure]
    {c₀ M : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    (∫⁻ g in siegelSL ℝ N c₀ M, powEnv p g ∂μ) < ⊤ := by
  let _ : MeasurableSpace (GL (Fin N) ℝ) := borel _
  have _ : BorelSpace (GL (Fin N) ℝ) := ⟨rfl⟩
  let _ : MeasurableSpace PGL(N, ℝ) := borel _
  have _ : BorelSpace PGL(N, ℝ) := ⟨rfl⟩
  have hd_vec : ∀ f : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ),
      |(f.restrictScalars ℝ).det| = ‖f.det‖ ^ Module.finrank ℝ ℝ := fun f ↦ by
    simp [Real.norm_eq_abs]
  exact moment_siegel_pow_core hpN hd_vec μ (haar_pgl_real (by omega) μ) hc₀ hM

/-- **Sharp General-Power Siegel Moment on `SL_N(ℂ)` (`p + 2 ≤ N`)**
(`\label{thm:br-hsm-moment}`). -/
theorem moment_siegel_pow_cpx {N p : ℕ} (hpN : p + 2 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μ.IsHaarMeasure]
    {c₀ M : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    (∫⁻ g in siegelSL ℂ N c₀ M, powEnv p g ∂μ) < ⊤ := by
  let _ : MeasurableSpace (GL (Fin N) ℂ) := borel _
  have _ : BorelSpace (GL (Fin N) ℂ) := ⟨rfl⟩
  let _ : MeasurableSpace PGL(N, ℂ) := borel _
  have _ : BorelSpace PGL(N, ℂ) := ⟨rfl⟩
  have hd_vec : ∀ f : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ),
      |(f.restrictScalars ℝ).det| = ‖f.det‖ ^ Module.finrank ℝ ℂ := fun f ↦ by
    rw [LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_eq_norm_sq,
      Complex.finrank_real_complex, abs_of_nonneg (by positivity)]
  exact moment_siegel_pow_core hpN hd_vec μ (haar_pgl_cpx (by omega) μ) hc₀ hM

private theorem haar_siegel_pow_real {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μ.IsHaarMeasure]
    {c₀ M : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    μ (siegelSL ℝ N c₀ M) < ⊤ := by
  calc μ (siegelSL ℝ N c₀ M)
      = ∫⁻ _ in siegelSL ℝ N c₀ M, (1 : ℝ≥0∞) ∂μ := (setLIntegral_one _).symm
    _ ≤ ∫⁻ g in siegelSL ℝ N c₀ M, powEnv 0 g ∂μ := lintegral_mono (one_le_powEnv 0)
    _ < ⊤ := moment_siegel_pow_real (by omega) μ hc₀ hM

private theorem haar_siegel_pow_cpx {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μ.IsHaarMeasure]
    {c₀ M : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    μ (siegelSL ℂ N c₀ M) < ⊤ := by
  calc μ (siegelSL ℂ N c₀ M)
      = ∫⁻ _ in siegelSL ℂ N c₀ M, (1 : ℝ≥0∞) ∂μ := (setLIntegral_one _).symm
    _ ≤ ∫⁻ g in siegelSL ℂ N c₀ M, powEnv 0 g ∂μ := lintegral_mono (one_le_powEnv 0)
    _ < ⊤ := moment_siegel_pow_cpx (by omega) μ hc₀ hM

private theorem moment_balSiegel_pow_aux (F₀ : Type*) [Field F₀] [NumberField F₀]
    {N p : ℕ} (hpN : p + 2 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μ : Measure ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ))) [μ.IsHaarMeasure]
    {c₀ M B : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    (∫⁻ x in (BalSiegel F₀ N c₀ M B :
        Set ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
          (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ))),
      powArch p (x : ArchProd F₀ N) ∂μ) < ⊤ := by
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := locCompact_sl ℝ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℝ) := secCount_sl ℝ N
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := locCompact_sl ℂ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℂ) := secCount_sl ℂ N
  have _ : BorelSpace (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) := Pi.borelSpace
  have _ : BorelSpace (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) := Pi.borelSpace
  have _ : BorelSpace ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)) := Prod.borelSpace
  let S_bal : Set ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)) := BalSiegel F₀ N c₀ M B
  have hsub : S_bal ⊆
      (Set.univ.pi fun _ : RealPlace F₀ ↦ siegelSL ℝ N c₀ M) ×ˢ
        (Set.univ.pi fun _ : ComplexPlace F₀ ↦ siegelSL ℂ N c₀ M) := by
    rintro x ⟨_, _, _, _, hR, hC⟩
    refine ⟨fun w _ ↦ ?_, fun w _ ↦ ?_⟩
    · obtain ⟨u, d, k, hu, huM, hd_pos, hd_rat, _, hk, hx⟩ := hR w
      exact ⟨u, d, k, hu, huM, hd_pos, hd_rat, hk, hx⟩
    · obtain ⟨u, d, k, hu, huM, hd_pos, hd_rat, _, hk, hx⟩ := hC w
      exact ⟨u, d, k, hu, huM, hd_pos, hd_rat, hk, hx⟩
  let μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ) := Measure.haar
  let μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ) := Measure.haar
  let μPiR : Measure (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) :=
    Measure.pi fun _ ↦ μR
  let μPiC : Measure (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) :=
    Measure.pi fun _ ↦ μC
  let μProd0 := μPiR.prod μPiC
  have _ : μPiR.IsHaarMeasure := inferInstance
  have _ : μPiC.IsHaarMeasure := inferInstance
  have _ : μProd0.IsHaarMeasure := inferInstance
  let νR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ) := μR.restrict (siegelSL ℝ N c₀ M)
  let νC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ) := μC.restrict (siegelSL ℂ N c₀ M)
  have _ : IsFiniteMeasure νR :=
    ⟨by rw [Measure.restrict_apply_univ]; exact haar_siegel_pow_real (by omega) μR hc₀ hM⟩
  have _ : IsFiniteMeasure νC :=
    ⟨by rw [Measure.restrict_apply_univ]; exact haar_siegel_pow_cpx (by omega) μC hc₀ hM⟩
  have hmeasR : Measurable (powEnv p : Matrix.SpecialLinearGroup (Fin N) ℝ → ℝ≥0∞) :=
    ENNReal.measurable_ofReal.comp (((continuous_pow p).measurable).comp
      (measurable_const.add (meas_slEnv ℝ N)))
  have hmeasC : Measurable (powEnv p : Matrix.SpecialLinearGroup (Fin N) ℂ → ℝ≥0∞) :=
    ENNReal.measurable_ofReal.comp (((continuous_pow p).measurable).comp
      (measurable_const.add (meas_slEnv ℂ N)))
  have hpoint : ∀ x : (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ),
      powArch p (x : ArchProd F₀ N) ≤
        (∏ w : RealPlace F₀, powEnv p (x.1 w)) * (∏ w : ComplexPlace F₀, powEnv p (x.2 w)) := by
    intro x
    let xA : ArchProd F₀ N := x
    have h1 := one_add_sum_le_prod Finset.univ (f := fun w : RealPlace F₀ ↦ slEnv (xA.1 w))
      (fun w _ ↦ slEnv_nonneg (xA.1 w))
    have h2 := one_add_sum_le_prod Finset.univ (f := fun w : ComplexPlace F₀ ↦ slEnv (xA.2 w))
      (fun w _ ↦ slEnv_nonneg (xA.2 w))
    have hle : 1 + archEnv xA ≤
        (∏ w : RealPlace F₀, (1 + slEnv (xA.1 w))) *
          (∏ w : ComplexPlace F₀, (1 + slEnv (xA.2 w))) := by
      have ha : 0 ≤ ∑ w : RealPlace F₀, slEnv (xA.1 w) :=
        Finset.sum_nonneg fun w _ ↦ slEnv_nonneg _
      have hb : 0 ≤ ∑ w : ComplexPlace F₀, slEnv (xA.2 w) :=
        Finset.sum_nonneg fun w _ ↦ slEnv_nonneg _
      have h12 : 1 + archEnv xA ≤
          (1 + ∑ w : RealPlace F₀, slEnv (xA.1 w)) *
            (1 + ∑ w : ComplexPlace F₀, slEnv (xA.2 w)) := by
        rw [archEnv_apply]
        nlinarith
      exact h12.trans (mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1))
    have hnn : 0 ≤ 1 + archEnv xA := add_nonneg zero_le_one (archEnv_nonneg xA)
    have hpow := pow_le_pow_left₀ hnn hle p
    rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow] at hpow
    refine (ENNReal.ofReal_le_ofReal hpow).trans_eq ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun w _ ↦ pow_nonneg
        (add_nonneg zero_le_one (slEnv_nonneg (xA.1 w))) p),
      ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ pow_nonneg
        (add_nonneg zero_le_one (slEnv_nonneg (xA.1 w))) p),
      ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ pow_nonneg
        (add_nonneg zero_le_one (slEnv_nonneg (xA.2 w))) p)]
    rfl
  have hProd_lt : (∫⁻ x in (Set.univ.pi fun _ : RealPlace F₀ ↦ siegelSL ℝ N c₀ M) ×ˢ
        (Set.univ.pi fun _ : ComplexPlace F₀ ↦ siegelSL ℂ N c₀ M),
        powArch p (x : ArchProd F₀ N) ∂μProd0) < ⊤ := by
    rw [← Measure.prod_restrict, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    have hmeasProdR : Measurable
        (fun f : RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ ↦
          ∏ w : RealPlace F₀, powEnv p (f w)) :=
      Finset.measurable_prod Finset.univ fun w _ ↦ hmeasR.comp (measurable_pi_apply w)
    have hmeasProdC : Measurable
        (fun g : ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ ↦
          ∏ w : ComplexPlace F₀, powEnv p (g w)) :=
      Finset.measurable_prod Finset.univ fun w _ ↦ hmeasC.comp (measurable_pi_apply w)
    calc (∫⁻ x, powArch p (x : ArchProd F₀ N) ∂(Measure.pi fun _ : RealPlace F₀ ↦ νR).prod
            (Measure.pi fun _ : ComplexPlace F₀ ↦ νC))
        ≤ ∫⁻ x, (∏ w : RealPlace F₀, powEnv p (x.1 w)) *
            (∏ w : ComplexPlace F₀, powEnv p (x.2 w))
            ∂(Measure.pi fun _ : RealPlace F₀ ↦ νR).prod
              (Measure.pi fun _ : ComplexPlace F₀ ↦ νC) := lintegral_mono hpoint
      _ = (∫⁻ f, ∏ w : RealPlace F₀, powEnv p (f w) ∂Measure.pi fun _ ↦ νR) *
            (∫⁻ g, ∏ w : ComplexPlace F₀, powEnv p (g w) ∂Measure.pi fun _ ↦ νC) :=
          lintegral_prod_mul hmeasProdR.aemeasurable hmeasProdC.aemeasurable
      _ = (∏ _ : RealPlace F₀, ∫⁻ g in siegelSL ℝ N c₀ M, powEnv p g ∂μR) *
            (∏ _ : ComplexPlace F₀, ∫⁻ g in siegelSL ℂ N c₀ M, powEnv p g ∂μC) := by
          rw [lintegral_pi_prod_fintype (fun _ ↦ νR) (powEnv p) hmeasR,
            lintegral_pi_prod_fintype (fun _ ↦ νC) (powEnv p) hmeasC]
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.prod_lt_top fun _ _ ↦ moment_siegel_pow_real hpN μR hc₀ hM)
          (ENNReal.prod_lt_top fun _ _ ↦ moment_siegel_pow_cpx hpN μC hc₀ hM)
  let fp : (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) → ℝ≥0∞ :=
    fun x ↦ powArch p (x : ArchProd F₀ N)
  have hBal0_lt : (∫⁻ x in S_bal, fp x ∂μProd0) < ⊤ :=
    (lintegral_mono_set hsub).trans_lt hProd_lt
  have hsmul : μ = (Measure.haarScalarFactor μ μProd0 : ℝ≥0∞) • μProd0 := by
    rw [← ENNReal.smul_def]
    exact Measure.isMulLeftInvariant_eq_smul μ μProd0
  change (∫⁻ x in S_bal, fp x ∂μ) < ⊤
  rw [hsmul, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hBal0_lt

/-- **Global `p`-th Power Siegel Moment on `BalSiegel` (`p + 2 ≤ N`)**
(`\label{thm:br-hsm-moment}`). -/
theorem moment_balSiegel_pow (F₀ : Type*) [Field F₀] [NumberField F₀]
    {N p : ℕ} (hpN : p + 2 ≤ N)
    [m : MeasurableSpace (ArchProd F₀ N)] [b : BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [hμ : μ.IsHaarMeasure]
    {c₀ M B : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    (∫⁻ x in BalSiegel F₀ N c₀ M B, powArch p x ∂μ) < ⊤ := by
  let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := borel _
  have _ : BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := ⟨rfl⟩
  let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := ⟨rfl⟩
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℝ) := secCount_sl ℝ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℂ) := secCount_sl ℂ N
  have _ : BorelSpace (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) := Pi.borelSpace
  have _ : BorelSpace (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) := Pi.borelSpace
  have hbProd : BorelSpace ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)) := Prod.borelSpace
  have hmeq : m = Prod.instMeasurableSpace :=
    (@BorelSpace.measurable_eq _ _ m b).trans hbProd.measurable_eq.symm
  cases hmeq
  exact @moment_balSiegel_pow_aux F₀ _ _ N p hpN _ _ _ _ μ hμ c₀ M B hc₀ hM

/-- **General `p`-th Power Moment on Left Cusp Translates (`p + 2 ≤ N`)**
(`\label{thm:br-hsm-moment}`). -/
theorem moment_shift_siegel_pow (F₀ : Type*) [Field F₀] [NumberField F₀]
    {N p : ℕ} (hpN : p + 2 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (θ : ArchProd F₀ N) {c₀ M B : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    (∫⁻ x in θ⁻¹ • BalSiegel F₀ N c₀ M B, powArch p x ∂μ) < ⊤ := by
  let shiftHomeo : ArchProd F₀ N ≃ₜ ArchProd F₀ N := Homeomorph.mulLeft θ⁻¹
  have hmp : MeasurePreserving shiftHomeo μ μ :=
    ⟨shiftHomeo.continuous.measurable, map_mul_left_eq_self μ θ⁻¹⟩
  have himg : shiftHomeo '' BalSiegel F₀ N c₀ M B = θ⁻¹ • BalSiegel F₀ N c₀ M B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Set.smul_mem_smul_set hy
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  have hmeas_fp : Measurable (powArch p : ArchProd F₀ N → ℝ≥0∞) := by
    have hcont : Continuous (archEnv : ArchProd F₀ N → ℝ) := by
      have hEq : (archEnv : ArchProd F₀ N → ℝ) = fun x ↦
          (∑ w : RealPlace F₀, ∑ i : Fin N, ∑ j : Fin N, ‖(x.1 w).1 i j‖ *
            ∑ i' : Fin N, ∑ j' : Fin N, ‖((x.1 w)⁻¹).1 i' j'‖) +
          (∑ w : ComplexPlace F₀, ∑ i : Fin N, ∑ j : Fin N, ‖(x.2 w).1 i j‖ *
            ∑ i' : Fin N, ∑ j' : Fin N, ‖((x.2 w)⁻¹).1 i' j'‖) := by
        funext x
        rw [archEnv_apply]
        congr 1
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [slEnv_def, matNorm_def, matNorm_def, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [slEnv_def, matNorm_def, matNorm_def, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
      rw [hEq]
      fun_prop
    exact ENNReal.measurable_ofReal.comp (((continuous_pow p).comp
      (continuous_const.add hcont)).measurable)
  rw [← himg, ← hmp.setLIntegral_comp_emb shiftHomeo.measurableEmbedding (powArch p)]
  have hbound : ∀ s : ArchProd F₀ N,
      powArch p (shiftHomeo s) ≤
        ENNReal.ofReal ((1 + archEnv θ⁻¹) ^ p) * powArch p s := fun s ↦ by
    have hnn : 0 ≤ 1 + archEnv (θ⁻¹ * s) := add_nonneg zero_le_one (archEnv_nonneg (θ⁻¹ * s))
    have hle := pow_le_pow_left₀ hnn (archEnv_mul θ⁻¹ s) p
    rw [mul_pow] at hle
    have hc_nn : 0 ≤ (1 + archEnv θ⁻¹) ^ p :=
      pow_nonneg (add_nonneg zero_le_one (archEnv_nonneg θ⁻¹)) p
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_mul hc_nn)
  calc ∫⁻ s in BalSiegel F₀ N c₀ M B, powArch p (shiftHomeo s) ∂μ
      ≤ ∫⁻ s in BalSiegel F₀ N c₀ M B,
          ENNReal.ofReal ((1 + archEnv θ⁻¹) ^ p) * powArch p s ∂μ :=
        lintegral_mono hbound
    _ = ENNReal.ofReal ((1 + archEnv θ⁻¹) ^ p) *
          ∫⁻ s in BalSiegel F₀ N c₀ M B, powArch p s ∂μ := lintegral_const_mul _ hmeas_fp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (moment_balSiegel_pow F₀ hpN μ hc₀ hM)

/-- **General `p`-th Power Moment on `C.fundDom` (`p + 2 ≤ N`)**: integrates `(1 + archEnv q) ^ p`
finitely over every congruence fundamental domain `C.fundDom` (`\label{thm:br-hsm-moment}`). -/
theorem moment_cong_fund_pow {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N p : ℕ} (hpN : p + 2 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N) :
    (∫⁻ q in C.fundDom, powArch p q ∂μ) < ⊤ := by
  have hsub : C.fundDom ⊆
      ⋃ a : Fin C.numCusps,
        (C.archMat a)⁻¹ • BalSiegel F₀ N C.ratioParam C.unipParam C.balParam := by
    intro q hq
    refine Set.mem_iUnion.mpr ⟨C.cuspIdx q, C.archMat (C.cuspIdx q) * q, C.fundSiegel q hq, ?_⟩
    change (C.archMat (C.cuspIdx q))⁻¹ * (C.archMat (C.cuspIdx q) * q) = q
    group
  calc ∫⁻ q in C.fundDom, powArch p q ∂μ
      ≤ ∫⁻ q in ⋃ a : Fin C.numCusps,
          (C.archMat a)⁻¹ • BalSiegel F₀ N C.ratioParam C.unipParam C.balParam,
          powArch p q ∂μ := lintegral_mono_set hsub
    _ ≤ ∑ a : Fin C.numCusps,
          ∫⁻ q in (C.archMat a)⁻¹ • BalSiegel F₀ N C.ratioParam C.unipParam C.balParam,
            powArch p q ∂μ :=
        (lintegral_iUnion_le _ _).trans_eq
          (tsum_eq_sum fun a ha ↦ False.elim (ha (Finset.mem_univ a)))
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun a _ ↦
        moment_shift_siegel_pow F₀ hpN μ (C.archMat a) C.posRatio C.nonnegUnip


/-! ### 2. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `powEnv`, `powArch`, `one_le_powArch`, and
`moment_cong_fund_pow` at exponent `p = 10` (`\label{prop:br-hsm-ground}`). -/
theorem ground_higher_siegel_moment :
    (1 : ℝ≥0∞) ≤ powArch 10 (1 : ArchProd ℚ 12) ∧
      let _ : MeasurableSpace (ArchProd ℚ 12) := borel (ArchProd ℚ 12)
      ∀ (μ : Measure (ArchProd ℚ 12)), μ.IsHaarMeasure →
        (∫⁻ q in (congCover ℚ (by omega)).fundDom, powArch 10 q ∂μ) < ⊤ := by
  let _ : MeasurableSpace (ArchProd ℚ 12) := borel (ArchProd ℚ 12)
  have _ : BorelSpace (ArchProd ℚ 12) := ⟨rfl⟩
  exact ⟨one_le_powArch 10 1, fun μ hμ ↦
    moment_cong_fund_pow (by omega) μ (congCover ℚ (by omega))⟩

end PaperLib.Algebra.KTheory.BorelRegulator.HigherSiegelMoment

end
