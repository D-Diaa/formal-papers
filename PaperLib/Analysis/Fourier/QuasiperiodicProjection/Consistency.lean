/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.QuasiperiodicProjection.BoxMean
public import PaperLib.Analysis.Fourier.QuasiperiodicProjection.ProjectionMatrix
public import PaperLib.Analysis.Fourier.QuasiperiodicProjection.TorusDescent

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Coefficient Consistency, Parseval Identity, and Directional Decay

Coefficient consistency theorem
(`MeasureTheory.tendstoBoxMean_comp_transpose_mul_planeWave_neg_of_mem`), off-lattice vanishing
(`MeasureTheory.tendstoBoxMean_comp_transpose_mul_planeWave_neg_of_notMem`),
quasiperiodic Parseval identities (`MeasureTheory.tendstoBoxMean_mul_conj_comp_transpose`,
`MeasureTheory.tendstoBoxMean_norm_sq_comp_transpose`), uniform generalized Fourier synthesis
(`MeasureTheory.tendstoUniformly_sum_parentFourierCoeff_comp_transpose`), directional decay along
`‖P *ᵥ k‖₂`, `projBandFinset` truncation error bounds, and positive/negative witnesses.

## Main declarations

* `MeasureTheory.tendstoBoxMean_comp_transpose_mul_planeWave_neg_of_mem`
* `MeasureTheory.tendstoBoxMean_comp_transpose_mul_planeWave_neg_of_notMem`
* `MeasureTheory.tendstoBoxMean_mul_conj_comp_transpose`
* `MeasureTheory.tendstoBoxMean_norm_sq_comp_transpose`
* `MeasureTheory.tendstoUniformly_sum_parentFourierCoeff_comp_transpose`
* `MeasureTheory.exists_norm_mul_norm_parentFourierCoeff_le`
* `MeasureTheory.exists_norm_parentFourierCoeff_le_norm_mulVec_rpow`
* `MeasureTheory.norm_sub_sum_le_tsum_compl`
* `MeasureTheory.norm_sub_sum_projBandFinset_le`
* `MeasureTheory.tendsto_tsum_compl_intBoxFinset_zero`
* `MeasureTheory.tendstoBoxMean_norm_sq_oneSqrtTwo_witness`
* `MeasureTheory.not_consistent_of_not_hasQIndepCols_witness`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate Matrix Real

namespace MeasureTheory

section ConsistencyAndParseval

open UnitAddTorus

variable {d n : ℕ}

private lemma integrableOn_box_of_continuous {E : Type*} [NormedAddCommGroup E]
    (L : ℝ) {f : (Fin d → ℝ) → E} (hf : Continuous f) :
    IntegrableOn f (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L)) :=
  hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma mFourier_comp_toUnitTorus_transpose {T : ℝ} (hT : 0 < T)
    (P : Matrix (Fin d) (Fin n) ℝ) (k : Fin n → ℤ) (z : Fin d → ℝ) :
    mFourier k (toUnitTorus T (Pᵀ *ᵥ z)) =
      planeWave ((2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k j : ℝ)))) z := by
  rw [mFourier_toUnitTorus hT.ne', planeWave_mulVec_transpose]

private theorem trigPoly_consistency {T : ℝ} (hT : 0 < T) (P : Matrix (Fin d) (Fin n) ℝ)
    (hP : P.HasQIndepCols) (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (k₀ : Fin n → ℤ) :
    TendstoBoxMean d
      (fun z ↦ (∑ k ∈ s, c k * mFourier k (toUnitTorus T (Pᵀ *ᵥ z))) *
        planeWave (-((2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k₀ j : ℝ))))) z)
      (if k₀ ∈ s then c k₀ else 0) := by
  classical
  let q : (Fin n → ℤ) → Fin d → ℝ := fun k ↦ (2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k j : ℝ)))
  have hrew : (fun z : Fin d → ℝ ↦
      (∑ k ∈ s, c k * mFourier k (toUnitTorus T (Pᵀ *ᵥ z))) * planeWave (-(q k₀)) z) =
      fun z ↦ ∑ k ∈ s, c k * planeWave (q k - q k₀) z := by
    funext z
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mFourier_comp_toUnitTorus_transpose hT, mul_assoc, ← planeWave_add, ← sub_eq_add_neg]
  rw [hrew]
  have hinj : Function.Injective q := hP.smul_injective (div_pos Real.two_pi_pos hT).ne'
  have hlim : (if k₀ ∈ s then c k₀ else 0) =
      ∑ k ∈ s, c k * (if q k - q k₀ = 0 then 1 else 0) := by
    have hite (k : Fin n → ℤ) :
        (if q k - q k₀ = 0 then (1 : ℂ) else 0) = if k = k₀ then 1 else 0 := by
      simp [sub_eq_zero, hinj.eq_iff]
    simp_rw [hite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  rw [hlim]
  refine TendstoBoxMean.finset_sum s _ _ (fun k _ ↦ continuous_const.mul (continuous_planeWave _))
    fun k _ ↦ ?_
  simpa using (tendstoBoxMean_planeWave d (q k - q k₀)).const_mul (c k)

private theorem trigPoly_offLattice {T : ℝ} (hT : 0 < T) (P : Matrix (Fin d) (Fin n) ℝ)
    (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) {q : Fin d → ℝ}
    (hq : ∀ k : Fin n → ℤ, (2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k j : ℝ))) ≠ q) :
    TendstoBoxMean d
      (fun z ↦ (∑ k ∈ s, c k * mFourier k (toUnitTorus T (Pᵀ *ᵥ z))) * planeWave (-q) z) 0 := by
  let q_of : (Fin n → ℤ) → Fin d → ℝ := fun k ↦ (2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k j : ℝ)))
  have hrew : (fun z : Fin d → ℝ ↦
      (∑ k ∈ s, c k * mFourier k (toUnitTorus T (Pᵀ *ᵥ z))) * planeWave (-q) z) =
      fun z ↦ ∑ k ∈ s, c k * planeWave (q_of k - q) z := by
    funext z
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mFourier_comp_toUnitTorus_transpose hT, mul_assoc, ← planeWave_add, ← sub_eq_add_neg]
  rw [hrew, show (0 : ℂ) = ∑ _k ∈ s, (0 : ℂ) by simp]
  refine TendstoBoxMean.finset_sum s _ _ (fun k _ ↦ continuous_const.mul (continuous_planeWave _))
    fun k _ ↦ ?_
  have hne : q_of k - q ≠ 0 := sub_ne_zero.2 (hq k)
  simpa [hne] using (tendstoBoxMean_planeWave d (q_of k - q)).const_mul (c k)

private lemma exists_trigPoly_close (g : C(UnitAddTorus (Fin n), ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ),
      ‖g - ∑ k ∈ s, c k • mFourier k‖ < ε := by
  have hmem : g ∈ (Submodule.span ℂ (Set.range (mFourier (d := Fin n)))).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  obtain ⟨h, hh, hdist⟩ := Metric.mem_closure_iff.1 hmem ε hε
  obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hh
  refine ⟨f.support, f, ?_⟩
  rw [dist_eq_norm] at hdist
  simpa only [Finsupp.sum] using hdist

private lemma norm_mFourierCoeff_sub_trigPoly_le (g : C(UnitAddTorus (Fin n), ℂ))
    (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (k₀ : Fin n → ℤ) :
    ‖mFourierCoeff g k₀ - (if k₀ ∈ s then c k₀ else 0)‖ ≤
      ‖g - ∑ k ∈ s, c k • mFourier k‖ := by
  classical
  let p : C(UnitAddTorus (Fin n), ℂ) := ∑ k ∈ s, c k • mFourier k
  have hp : mFourierCoeff p k₀ = if k₀ ∈ s then c k₀ else 0 := by
    have hcoeff : ∀ (t : Finset (Fin n → ℤ)),
        mFourierCoeff (∑ k ∈ t, c k • mFourier k : C(UnitAddTorus (Fin n), ℂ)) k₀ =
          if k₀ ∈ t then c k₀ else 0 := fun t ↦ by
      induction t using Finset.induction with
      | empty => simp [mFourierCoeff]
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, ContinuousMap.coe_add, mFourierCoeff_add
          ((ContinuousMap.continuous _).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((ContinuousMap.continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)),
          ContinuousMap.coe_smul, mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
          ih]
        by_cases hk : k₀ = a
        · subst hk; simp [ha]
        · simp [hk]
    exact hcoeff s
  have hsub : mFourierCoeff (g - p) k₀ = mFourierCoeff g k₀ - mFourierCoeff p k₀ := by
    have hneg : mFourierCoeff (-(p : UnitAddTorus (Fin n) → ℂ)) k₀ = -mFourierCoeff p k₀ := by
      simpa only [neg_one_smul, neg_one_mul] using mFourierCoeff_smul (-1 : ℂ) p k₀
    rw [ContinuousMap.coe_sub, sub_eq_add_neg, mFourierCoeff_add
      ((ContinuousMap.continuous _).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((ContinuousMap.continuous _).neg.integrable_of_hasCompactSupport (.of_compactSpace _)),
      hneg, ← sub_eq_add_neg]
  rw [← hp, ← hsub]
  exact TauCeti.UnitAddTorus.norm_mFourierCoeff_le
    (fun z ↦ (g - p).norm_coe_le_norm z) k₀

/-- **Bohr–Fourier Coefficient Consistency Theorem**: If `F : (Fin n → ℝ) → ℂ` is continuous
and `T`-periodic (`0 < T`), and `P : Matrix (Fin d) (Fin n) ℝ` has `ℚ`-linearly independent
columns (`HasQIndepCols P`), then for every `k : Fin n → ℤ`, the Bohr–Fourier box mean of
`z ↦ F (Pᵀ *ᵥ z)` at frequency `q = (2π / T) • (P *ᵥ k)` equals `parentFourierCoeff T F k`. -/
theorem tendstoBoxMean_comp_transpose_mul_planeWave_neg_of_mem {T : ℝ} (hT : 0 < T)
    {P : Matrix (Fin d) (Fin n) ℝ} (hP : P.HasQIndepCols) {F : (Fin n → ℝ) → ℂ}
    (hFc : Continuous F) (hFp : IsBoxPeriodic T F) (k₀ : Fin n → ℤ) :
    TendstoBoxMean d
      (fun z ↦ F (Pᵀ *ᵥ z) * planeWave (-((2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k₀ j : ℝ))))) z)
      (parentFourierCoeff T F k₀) := by
  let g : C(UnitAddTorus (Fin n), ℂ) := ⟨toTorusFun T F, continuous_toTorusFun hFc hFp⟩
  have hf_cont : Continuous (fun z : Fin d → ℝ ↦
      F (Pᵀ *ᵥ z) * planeWave (-((2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k₀ j : ℝ))))) z) :=
    (hFc.comp (ContinuousLinearMap.continuous (Matrix.mulVecLin Pᵀ).toContinuousLinearMap)).mul
      (continuous_planeWave _)
  refine tendstoBoxMean_of_uniform_approx (fun L _ ↦ integrableOn_box_of_continuous L hf_cont) ?_
  intro ε hε
  obtain ⟨s, c, hclose⟩ := exists_trigPoly_close g hε
  let q0 := (2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k₀ j : ℝ)))
  let Q : (Fin d → ℝ) → ℂ :=
    fun z ↦ (∑ k ∈ s, c k * mFourier k (toUnitTorus T (Pᵀ *ᵥ z))) * planeWave (-q0) z
  have hQ_cont : Continuous Q :=
    (continuous_finsetSum s fun k _ ↦ continuous_const.mul ((mFourier k).continuous.comp
      ((continuous_toUnitTorus n T).comp
        (ContinuousLinearMap.continuous (Matrix.mulVecLin Pᵀ).toContinuousLinearMap)))).mul
      (continuous_planeWave _)
  refine ⟨Q, if k₀ ∈ s then c k₀ else 0,
    fun L _ ↦ integrableOn_box_of_continuous L hQ_cont, fun z ↦ ?_, ?_,
    trigPoly_consistency hT P hP s c k₀⟩
  · have hz : g (toUnitTorus T (Pᵀ *ᵥ z)) = F (Pᵀ *ᵥ z) := toTorusFun_toUnitTorus hT.ne' hFp _
    have hdiff : F (Pᵀ *ᵥ z) * planeWave (-q0) z - Q z =
        (g - ∑ k ∈ s, c k • mFourier k) (toUnitTorus T (Pᵀ *ᵥ z)) * planeWave (-q0) z := by
      simp only [Q, q0, hz, ContinuousMap.coe_sub, ContinuousMap.coe_sum,
        ContinuousMap.coe_smul, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, norm_mul, norm_planeWave, mul_one]
    exact ((g - ∑ k ∈ s, c k • mFourier k).norm_coe_le_norm _).trans hclose.le
  · rw [parentFourierCoeff_eq_mFourierCoeff hT hFp]
    exact (norm_mFourierCoeff_sub_trigPoly_le g s c k₀).trans hclose.le

/-- **Off-lattice vanishing theorem**: if `q` is not in the projected frequency lattice
`{(2π / T) • (P *ᵥ k) | k : Fin n → ℤ}`, then the Bohr–Fourier box mean of `z ↦ F (Pᵀ *ᵥ z)` at
frequency `q` converges to `0`. -/
theorem tendstoBoxMean_comp_transpose_mul_planeWave_neg_of_notMem {T : ℝ} (hT : 0 < T)
    (P : Matrix (Fin d) (Fin n) ℝ) {F : (Fin n → ℝ) → ℂ}
    (hFc : Continuous F) (hFp : IsBoxPeriodic T F) {q : Fin d → ℝ}
    (hq : ∀ k : Fin n → ℤ, (2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k j : ℝ))) ≠ q) :
    TendstoBoxMean d (fun z ↦ F (Pᵀ *ᵥ z) * planeWave (-q) z) 0 := by
  let g : C(UnitAddTorus (Fin n), ℂ) := ⟨toTorusFun T F, continuous_toTorusFun hFc hFp⟩
  have hf_cont : Continuous (fun z : Fin d → ℝ ↦ F (Pᵀ *ᵥ z) * planeWave (-q) z) :=
    (hFc.comp (ContinuousLinearMap.continuous (Matrix.mulVecLin Pᵀ).toContinuousLinearMap)).mul
      (continuous_planeWave _)
  refine tendstoBoxMean_of_uniform_approx (fun L _ ↦ integrableOn_box_of_continuous L hf_cont) ?_
  intro ε hε
  obtain ⟨s, c, hclose⟩ := exists_trigPoly_close g hε
  let Q : (Fin d → ℝ) → ℂ :=
    fun z ↦ (∑ k ∈ s, c k * mFourier k (toUnitTorus T (Pᵀ *ᵥ z))) * planeWave (-q) z
  have hQ_cont : Continuous Q :=
    (continuous_finsetSum s fun k _ ↦ continuous_const.mul ((mFourier k).continuous.comp
      ((continuous_toUnitTorus n T).comp
        (ContinuousLinearMap.continuous (Matrix.mulVecLin Pᵀ).toContinuousLinearMap)))).mul
      (continuous_planeWave _)
  refine ⟨Q, 0, fun L _ ↦ integrableOn_box_of_continuous L hQ_cont, fun z ↦ ?_,
    by simpa using hε.le, trigPoly_offLattice hT P s c hq⟩
  have hz : g (toUnitTorus T (Pᵀ *ᵥ z)) = F (Pᵀ *ᵥ z) := toTorusFun_toUnitTorus hT.ne' hFp _
  have hdiff : F (Pᵀ *ᵥ z) * planeWave (-q) z - Q z =
      (g - ∑ k ∈ s, c k • mFourier k) (toUnitTorus T (Pᵀ *ᵥ z)) * planeWave (-q) z := by
    simp only [Q, hz, ContinuousMap.coe_sub, ContinuousMap.coe_sum,
      ContinuousMap.coe_smul, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdiff, norm_mul, norm_planeWave, mul_one]
  exact ((g - ∑ k ∈ s, c k • mFourier k).norm_coe_le_norm _).trans hclose.le

/-- **Quasiperiodic inner-product Parseval identity**: for continuous `T`-periodic parent
functions `F, G`, `boxMean d L (fun z ↦ conj (F (Pᵀ *ᵥ z)) * G (Pᵀ *ᵥ z))` converges to
`∑' k, conj (parentFourierCoeff T F k) * parentFourierCoeff T G k`. -/
theorem tendstoBoxMean_mul_conj_comp_transpose {T : ℝ} (hT : 0 < T)
    {P : Matrix (Fin d) (Fin n) ℝ} (hP : P.HasQIndepCols) {F G : (Fin n → ℝ) → ℂ}
    (hFc : Continuous F) (hFp : IsBoxPeriodic T F)
    (hGc : Continuous G) (hGp : IsBoxPeriodic T G) :
    TendstoBoxMean d (fun z ↦ star (F (Pᵀ *ᵥ z)) * G (Pᵀ *ᵥ z))
      (∑' k : Fin n → ℤ, star (parentFourierCoeff T F k) * parentFourierCoeff T G k) := by
  let gF : C(UnitAddTorus (Fin n), ℂ) := ⟨toTorusFun T F, continuous_toTorusFun hFc hFp⟩
  let gG : C(UnitAddTorus (Fin n), ℂ) := ⟨toTorusFun T G, continuous_toTorusFun hGc hGp⟩
  have htoLp (g : C(UnitAddTorus (Fin n), ℂ)) (k : Fin n → ℤ) :
      mFourierCoeff
        (ContinuousMap.toLp 2 (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) ℂ g) k =
        mFourierCoeff g k :=
    integral_congr_ae (ae_eq_rfl.mul <|
      ContinuousMap.coeFn_toLp (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) g)
  have hparseval := hasSum_prod_mFourierCoeff
    (ContinuousMap.toLp 2 (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) ℂ gF)
    (ContinuousMap.toLp 2 (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) ℂ gG)
  have htsum : ∑' k : Fin n → ℤ, star (parentFourierCoeff T F k) * parentFourierCoeff T G k =
      ∫ t : UnitAddTorus (Fin n), star (toTorusFun T F t) * toTorusFun T G t := by
    have hcoeff (k : Fin n → ℤ) :
        star (parentFourierCoeff T F k) * parentFourierCoeff T G k =
          conj (mFourierCoeff (ContinuousMap.toLp 2
              (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) ℂ gF) k) *
            mFourierCoeff (ContinuousMap.toLp 2
              (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) ℂ gG) k := by
      rw [parentFourierCoeff_eq_mFourierCoeff hT hFp, parentFourierCoeff_eq_mFourierCoeff hT hGp,
        RCLike.star_def, htoLp gF k, htoLp gG k]
      rfl
    simp_rw [hcoeff]
    rw [hparseval.tsum_eq, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) gF,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) gG] with t htF htG
    rw [htF, htG]; rfl
  have hFG_per : IsBoxPeriodic T (fun x ↦ star (F x) * G x) := (hFp.comp star).mul hGp
  have hzero : parentFourierCoeff T (fun x ↦ star (F x) * G x) 0 =
      ∫ t : UnitAddTorus (Fin n), star (toTorusFun T F t) * toTorusFun T G t := by
    rw [parentFourierCoeff_eq_mFourierCoeff hT hFG_per,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective hT.ne' t
    dsimp only
    rw [toTorusFun_toUnitTorus hT.ne' hFG_per,
      toTorusFun_toUnitTorus hT.ne' hFp, toTorusFun_toUnitTorus hT.ne' hGp]
  rw [htsum, ← hzero]
  refine (tendstoBoxMean_comp_transpose_mul_planeWave_neg_of_mem hT hP
    (hFc.star.mul hGc) hFG_per 0).congr fun z ↦ ?_
  rw [show (fun j : Fin n ↦ ((0 : Fin n → ℤ) j : ℝ)) = 0 from by ext; simp,
    Matrix.mulVec_zero, smul_zero, neg_zero, planeWave_zero, mul_one]; rfl

/-- **Quasiperiodic $L^2$ Parseval identity**: `boxMean d L (fun z ↦ ‖F (Pᵀ *ᵥ z)‖ ^ 2)`
converges to `∑' k : Fin n → ℤ, ‖parentFourierCoeff T F k‖ ^ 2`. -/
theorem tendstoBoxMean_norm_sq_comp_transpose {T : ℝ} (hT : 0 < T)
    {P : Matrix (Fin d) (Fin n) ℝ} (hP : P.HasQIndepCols) {F : (Fin n → ℝ) → ℂ}
    (hFc : Continuous F) (hFp : IsBoxPeriodic T F) :
    TendstoBoxMean d (fun z ↦ ‖F (Pᵀ *ᵥ z)‖ ^ 2)
      (∑' k : Fin n → ℤ, ‖parentFourierCoeff T F k‖ ^ 2) := by
  have hC := tendstoBoxMean_mul_conj_comp_transpose hT hP hFc hFp hFc hFp
  have hre : TendstoBoxMean d (fun z ↦ ‖F (Pᵀ *ᵥ z)‖ ^ 2)
      (∑' k : Fin n → ℤ, star (parentFourierCoeff T F k) * parentFourierCoeff T F k).re := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp hC).congr fun L ↦ ?_
    have hfun : (fun z : Fin d → ℝ ↦ ((‖F (Pᵀ *ᵥ z)‖ ^ 2 : ℝ) : ℂ)) =
        fun z ↦ star (F (Pᵀ *ᵥ z)) * F (Pᵀ *ᵥ z) := funext fun z ↦ by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    dsimp only [Function.comp_def]
    rw [← hfun, boxMean_ofReal, Complex.ofReal_re]
  have hsum : Summable (fun k : Fin n → ℤ ↦ ‖parentFourierCoeff T F k‖ ^ 2) := by
    let gF : C(UnitAddTorus (Fin n), ℂ) := ⟨toTorusFun T F, continuous_toTorusFun hFc hFp⟩
    have htoLp (k : Fin n → ℤ) :
        mFourierCoeff (ContinuousMap.toLp 2
            (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) ℂ gF) k =
          mFourierCoeff gF k :=
      integral_congr_ae (ae_eq_rfl.mul <|
        ContinuousMap.coeFn_toLp (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) gF)
    have hsq := (hasSum_sq_mFourierCoeff
      (ContinuousMap.toLp 2 (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) ℂ gF)).summable
    have heq : (fun k : Fin n → ℤ ↦ ‖mFourierCoeff (ContinuousMap.toLp 2
        (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) ℂ gF) k‖ ^ 2) =
        fun k ↦ ‖parentFourierCoeff T F k‖ ^ 2 := funext fun k ↦ by
      rw [htoLp k]
      change ‖mFourierCoeff (toTorusFun T F) k‖ ^ 2 = ‖parentFourierCoeff T F k‖ ^ 2
      rw [parentFourierCoeff_eq_mFourierCoeff hT hFp]
    rwa [heq] at hsq
  have hmul : (fun k : Fin n → ℤ ↦ star (parentFourierCoeff T F k) * parentFourierCoeff T F k) =
      fun k ↦ ((‖parentFourierCoeff T F k‖ ^ 2 : ℝ) : ℂ) := funext fun k ↦ by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  have hlim : (∑' k : Fin n → ℤ, star (parentFourierCoeff T F k) * parentFourierCoeff T F k).re =
      ∑' k : Fin n → ℤ, ‖parentFourierCoeff T F k‖ ^ 2 := by
    rw [hmul, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rwa [hlim] at hre

/-- **Uniform generalized Fourier series representation**: when `parentFourierCoeff T F` is
summable (e.g. `F ∈ C^s` with `n < s`), the generalized Fourier series converges uniformly on
`Fin d → ℝ` to `z ↦ F (Pᵀ *ᵥ z)`. -/
theorem tendstoUniformly_sum_parentFourierCoeff_comp_transpose {T : ℝ} (hT : 0 < T)
    (P : Matrix (Fin d) (Fin n) ℝ) {F : (Fin n → ℝ) → ℂ}
    (hFc : Continuous F) (hFp : IsBoxPeriodic T F)
    (hsum : Summable (parentFourierCoeff T F)) :
    TendstoUniformly
      (fun (S : Finset (Fin n → ℤ)) (z : Fin d → ℝ) ↦
        ∑ k ∈ S, parentFourierCoeff T F k *
          planeWave ((2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k j : ℝ)))) z)
      (fun z ↦ F (Pᵀ *ᵥ z)) Filter.atTop := by
  let g : C(UnitAddTorus (Fin n), ℂ) := ⟨toTorusFun T F, continuous_toTorusFun hFc hFp⟩
  have hsum_g : Summable (mFourierCoeff g) := by
    change Summable (fun k ↦ mFourierCoeff (toTorusFun T F) k)
    simp_rw [← parentFourierCoeff_eq_mFourierCoeff hT hFp]
    exact hsum
  have hhas : HasSum (fun k ↦ mFourierCoeff g k • mFourier k) g :=
    hasSum_mFourier_series_of_summable hsum_g
  have htu : TendstoUniformly
      (fun (S : Finset (Fin n → ℤ)) (w : UnitAddTorus (Fin n)) ↦
        ∑ k ∈ S, mFourierCoeff g k * mFourier k w) g Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_nhds] at hhas
    filter_upwards [hhas ε hε] with S hS w
    have hpt := (ContinuousMap.norm_coe_le_norm (g - ∑ k ∈ S, mFourierCoeff g k • mFourier k) w)
    rw [ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ← dist_eq_norm] at hpt
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul] at hpt
    refine hpt.trans_lt ?_
    simpa [ContinuousMap.coe_sum, Finset.sum_apply, dist_comm, dist_eq_norm] using hS
  rw [Metric.tendstoUniformly_iff] at htu ⊢
  intro ε hε
  filter_upwards [htu ε hε] with S hS z
  have h1 := hS (toUnitTorus T (Pᵀ *ᵥ z))
  have h2 : g (toUnitTorus T (Pᵀ *ᵥ z)) = F (Pᵀ *ᵥ z) := toTorusFun_toUnitTorus hT.ne' hFp _
  have h3 : (∑ k ∈ S, mFourierCoeff g k * mFourier k (toUnitTorus T (Pᵀ *ᵥ z))) =
      ∑ k ∈ S, parentFourierCoeff T F k *
        planeWave ((2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k j : ℝ)))) z := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change mFourierCoeff (toTorusFun T F) k * mFourier k (toUnitTorus T (Pᵀ *ᵥ z)) = _
    rw [← parentFourierCoeff_eq_mFourierCoeff hT hFp, mFourier_comp_toUnitTorus_transpose hT]
  rwa [← h2, ← h3]

end ConsistencyAndParseval

section DecayAndTruncation

open UnitAddTorus

variable {d n : ℕ}

/-- Polynomial decay bound in both `1 + ‖k‖` and the projected frequency `‖P *ᵥ k‖₂`:
for `F ∈ C^s` `T`-periodic (`0 < T`), there exists `C > 0` such that `(1 + ‖k‖)^s * ‖F_k‖ ≤ C`
and `‖P *ᵥ k‖₂^s * ‖F_k‖ ≤ C` for all `k : Fin n → ℤ`. -/
theorem exists_norm_mul_norm_parentFourierCoeff_le {T : ℝ} (hT : 0 < T)
    (P : Matrix (Fin d) (Fin n) ℝ) {F : (Fin n → ℝ) → ℂ} (hFp : IsBoxPeriodic T F)
    {s : ℕ} (hFs : ContDiff ℝ s F) :
    ∃ C > 0, ∀ k : Fin n → ℤ,
      (1 + ‖k‖) ^ s * ‖parentFourierCoeff T F k‖ ≤ C ∧
        ‖WithLp.toLp 2 (P *ᵥ (fun j ↦ (k j : ℝ)))‖ ^ s * ‖parentFourierCoeff T F k‖ ≤ C := by
  let S : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := T • ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hlift : (fun y : Fin n → ℝ ↦ toTorusFun T F fun i ↦ (y i : UnitAddCircle)) = F ∘ S := by
    funext y; rw [toTorusFun_coe hFp]; rfl
  have hcd : ContDiff ℝ s fun y : Fin n → ℝ ↦ toTorusFun T F fun i ↦ (y i : UnitAddCircle) := by
    rw [hlift]; exact hFs.comp S.contDiff
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_forall_norm_iteratedFDeriv_le (toTorusFun T F)
    (hcd.continuous_iteratedFDeriv le_rfl)
  obtain ⟨M₀, hM₀⟩ := TauCeti.UnitAddTorus.exists_forall_norm_iteratedFDeriv_le (toTorusFun T F)
    ((hcd.of_le (show ((0 : ℕ) : WithTop ℕ∞) ≤ s by simp)).continuous_iteratedFDeriv le_rfl)
  have h0_bound (k : Fin n → ℤ) : ‖parentFourierCoeff T F k‖ ≤ M₀ := by
    rw [parentFourierCoeff_eq_mFourierCoeff hT hFp]
    exact TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun z ↦ by
      obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
      simpa [norm_iteratedFDeriv_zero] using hM₀ y) k
  have hs_bound (k : Fin n → ℤ) : ‖k‖ ^ s * ‖parentFourierCoeff T F k‖ ≤ M := by
    rw [parentFourierCoeff_eq_mFourierCoeff hT hFp]
    refine le_trans ?_ (TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le hcd hM k)
    gcongr
    nlinarith [mul_nonneg (by linarith [Real.two_le_pi] : (0 : ℝ) ≤ 2 * Real.pi - 1)
      (norm_nonneg k)]
  let A : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin n, |P i j|
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let C₀ : ℝ := 2 ^ s * (max M₀ 0 + max M 0) + 1
  have hC0 (k : Fin n → ℤ) : (1 + ‖k‖) ^ s * ‖parentFourierCoeff T F k‖ ≤ C₀ := by
    have hpow : (1 + ‖k‖) ^ s ≤ 2 ^ s * (1 + ‖k‖ ^ s) := by
      calc (1 + ‖k‖) ^ s ≤ 2 ^ (s - 1) * (1 ^ s + ‖k‖ ^ s) :=
            add_pow_le zero_le_one (norm_nonneg k) s
        _ ≤ 2 ^ s * (1 + ‖k‖ ^ s) := by
            rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le s 1]
    calc (1 + ‖k‖) ^ s * ‖parentFourierCoeff T F k‖
        ≤ 2 ^ s * (1 + ‖k‖ ^ s) * ‖parentFourierCoeff T F k‖ := by gcongr
      _ = 2 ^ s * (‖parentFourierCoeff T F k‖ + ‖k‖ ^ s * ‖parentFourierCoeff T F k‖) := by ring
      _ ≤ 2 ^ s * (max M₀ 0 + max M 0) := by
          gcongr
          · exact (h0_bound k).trans (le_max_left _ _)
          · exact (hs_bound k).trans (le_max_left _ _)
      _ ≤ C₀ := by linarith
  refine ⟨C₀ * A ^ s, by positivity, fun k ↦ ⟨?_, ?_⟩⟩
  · exact (hC0 k).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA))
  · have hpow_le : ‖WithLp.toLp 2 (P *ᵥ (fun j ↦ (k j : ℝ)))‖ ^ s ≤ A ^ s * ‖k‖ ^ s := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_euclidean_mulVec_int_le P k) s
    calc ‖WithLp.toLp 2 (P *ᵥ (fun j ↦ (k j : ℝ)))‖ ^ s * ‖parentFourierCoeff T F k‖
        ≤ (A ^ s * ‖k‖ ^ s) * ‖parentFourierCoeff T F k‖ := by gcongr
      _ = A ^ s * (‖k‖ ^ s * ‖parentFourierCoeff T F k‖) := by ring
      _ ≤ A ^ s * C₀ := by
          gcongr
          exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
            (by linarith [norm_nonneg k]) s) (norm_nonneg _)).trans (hC0 k)
      _ = C₀ * A ^ s := by ring

/-- Inverse-power directional decay along projected frequencies: under `HasQIndepCols P` and
`F ∈ C^s`, there exists `C > 0` such that `‖F_k‖ ≤ C * ‖P *ᵥ k‖₂ ^ (-(s : ℝ))` for all
`k ≠ 0`. -/
theorem exists_norm_parentFourierCoeff_le_norm_mulVec_rpow {T : ℝ} (hT : 0 < T)
    {P : Matrix (Fin d) (Fin n) ℝ} (hP : P.HasQIndepCols) {F : (Fin n → ℝ) → ℂ}
    (hFp : IsBoxPeriodic T F) {s : ℕ} (hFs : ContDiff ℝ s F) :
    ∃ C > 0, ∀ k : Fin n → ℤ, k ≠ 0 →
      ‖parentFourierCoeff T F k‖ ≤
        C * ‖WithLp.toLp 2 (P *ᵥ (fun j ↦ (k j : ℝ)))‖ ^ (-(s : ℝ)) := by
  obtain ⟨C, hC, hdec⟩ := exists_norm_mul_norm_parentFourierCoeff_le hT P hFp hFs
  refine ⟨C, hC, fun k hk ↦ ?_⟩
  have hpos : 0 < ‖WithLp.toLp 2 (P *ᵥ (fun j ↦ (k j : ℝ)))‖ :=
    hP.norm_euclidean_mulVec_pos hk
  have hle : ‖WithLp.toLp 2 (P *ᵥ (fun j ↦ (k j : ℝ)))‖ ^ s * ‖parentFourierCoeff T F k‖ ≤ C :=
    (hdec k).2
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hpos s)).2 (by rwa [mul_comm])

/-- Uniform truncation error bound for finite subsets `S : Finset (Fin n → ℤ)`. -/
theorem norm_sub_sum_le_tsum_compl {T : ℝ} (hT : 0 < T) (P : Matrix (Fin d) (Fin n) ℝ)
    {F : (Fin n → ℝ) → ℂ} (hFc : Continuous F) (hFp : IsBoxPeriodic T F)
    (hsum : Summable fun k : Fin n → ℤ ↦ ‖parentFourierCoeff T F k‖)
    (S : Finset (Fin n → ℤ)) (z : Fin d → ℝ) :
    ‖F (Pᵀ *ᵥ z) - ∑ k ∈ S, parentFourierCoeff T F k *
        planeWave ((2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k j : ℝ)))) z‖ ≤
      ∑' k : {k : Fin n → ℤ // k ∉ S}, ‖parentFourierCoeff T F k‖ := by
  have hhas : HasSum (fun k : Fin n → ℤ ↦ parentFourierCoeff T F k *
      planeWave ((2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k j : ℝ)))) z) (F (Pᵀ *ᵥ z)) := by
    let g : C(UnitAddTorus (Fin n), ℂ) := ⟨toTorusFun T F, continuous_toTorusFun hFc hFp⟩
    have hsum_g : Summable (mFourierCoeff g) := by
      change Summable (fun k ↦ mFourierCoeff (toTorusFun T F) k)
      refine Summable.of_norm ?_
      simp_rw [← parentFourierCoeff_eq_mFourierCoeff hT hFp]
      exact hsum
    have hpt := hasSum_mFourier_series_apply_of_summable hsum_g (toUnitTorus T (Pᵀ *ᵥ z))
    rw [ContinuousMap.coe_mk, toTorusFun_toUnitTorus hT.ne' hFp] at hpt
    refine hpt.congr_fun fun k ↦ ?_
    rw [smul_eq_mul, ← parentFourierCoeff_eq_mFourierCoeff hT hFp,
      mFourier_comp_toUnitTorus_transpose hT]
  rw [← hhas.tsum_eq, ← hhas.summable.sum_add_tsum_subtype_compl S, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm (hhas.summable.norm.subtype (· ∉ S))).trans_eq ?_
  refine tsum_congr fun k ↦ ?_
  rw [norm_mul, norm_planeWave, mul_one]

/-- Truncation error bound for the reduced projection band `Matrix.projBandFinset P N D` against the
full box `Matrix.intBoxFinset n N` plus the exterior tail. -/
theorem norm_sub_sum_projBandFinset_le {T : ℝ} (hT : 0 < T) (P : Matrix (Fin d) (Fin n) ℝ)
    {F : (Fin n → ℝ) → ℂ} (hFc : Continuous F) (hFp : IsBoxPeriodic T F)
    (hsum : Summable fun k : Fin n → ℤ ↦ ‖parentFourierCoeff T F k‖)
    (N : ℕ) (D : ℝ) (z : Fin d → ℝ) :
    ‖F (Pᵀ *ᵥ z) - ∑ k ∈ Matrix.projBandFinset P N D, parentFourierCoeff T F k *
        planeWave ((2 * Real.pi / T) • (P *ᵥ (fun j ↦ (k j : ℝ)))) z‖ ≤
      (∑ k ∈ Matrix.intBoxFinset n N \ Matrix.projBandFinset P N D,
        ‖parentFourierCoeff T F k‖) +
      ∑' k : {k : Fin n → ℤ // k ∉ Matrix.intBoxFinset n N}, ‖parentFourierCoeff T F k‖ := by
  classical
  have h1 := norm_sub_sum_le_tsum_compl hT P hFc hFp hsum (Matrix.projBandFinset P N D) z
  have hsub := Matrix.projBandFinset_subset_intBoxFinset P N D
  have hsum_box : Summable (fun k : {k : Fin n → ℤ // k ∉ Matrix.projBandFinset P N D} ↦
      ‖parentFourierCoeff T F k‖) := hsum.subtype _
  let Tset : Finset {k : Fin n → ℤ // k ∉ Matrix.projBandFinset P N D} :=
    (Matrix.intBoxFinset n N \ Matrix.projBandFinset P N D).subtype
      (· ∉ Matrix.projBandFinset P N D)
  have hsplit := hsum_box.sum_add_tsum_subtype_compl Tset
  have hfin : ∑ k ∈ Tset, ‖parentFourierCoeff T F k.1‖ =
      ∑ k ∈ Matrix.intBoxFinset n N \ Matrix.projBandFinset P N D,
        ‖parentFourierCoeff T F k‖ :=
    Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ by simpa [Tset] using hk)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_sdiff.1 hk).2⟩, by simpa [Tset] using hk, rfl⟩)
      (fun _ _ ↦ rfl)
  have hcompl_eq :
      (∑' k : {k : {k : Fin n → ℤ // k ∉ Matrix.projBandFinset P N D} // k ∉ Tset},
        ‖parentFourierCoeff T F k‖) =
      ∑' k : {k : Fin n → ℤ // k ∉ Matrix.intBoxFinset n N}, ‖parentFourierCoeff T F k‖ := by
    let e : {k : {k : Fin n → ℤ // k ∉ Matrix.projBandFinset P N D} // k ∉ Tset} ≃
        {k : Fin n → ℤ // k ∉ Matrix.intBoxFinset n N} :=
      { toFun := fun k ↦ ⟨k.1.1, fun hk ↦ k.2 (by simp [Tset, hk, k.1.2])⟩
        invFun := fun k ↦ ⟨⟨k.1, fun hk ↦ k.2 (hsub hk)⟩, by simp [Tset, k.2]⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact e.tsum_eq fun k ↦ ‖parentFourierCoeff T F k‖
  rw [← hsplit, hfin, hcompl_eq] at h1
  exact h1

/-- The exterior box tail `∑' k ∉ intBoxFinset n N, ‖parentFourierCoeff T F k‖` tends to `0` as
`N → ∞`. -/
theorem tendsto_tsum_compl_intBoxFinset_zero {T : ℝ} (hT : 0 < T) {F : (Fin n → ℝ) → ℂ}
    (hFp : IsBoxPeriodic T F) {s : ℕ} (hs : n < s) (hFs : ContDiff ℝ s F) :
    Tendsto (fun N : ℕ ↦ ∑' k : {k : Fin n → ℤ // k ∉ Matrix.intBoxFinset n N},
      ‖parentFourierCoeff T F k‖) atTop (𝓝 0) := by
  have hsum := summable_norm_parentFourierCoeff hT hFp hs hFs
  have hco : Tendsto (fun N : ℕ ↦ Matrix.intBoxFinset n N) atTop
      (atTop : Filter (Finset (Fin n → ℤ))) := by
    rw [Filter.tendsto_atTop]
    intro S
    rw [Filter.eventually_atTop]
    refine ⟨S.sup fun k ↦ Finset.univ.sup fun j ↦ (k j).natAbs, fun N hN k hk ↦ ?_⟩
    rw [Matrix.mem_intBoxFinset]
    intro j
    have hj : (k j).natAbs ≤ N :=
      le_trans (Finset.le_sup (f := fun j ↦ (k j).natAbs) (Finset.mem_univ j))
        ((Finset.le_sup (f := fun k ↦ Finset.univ.sup fun j ↦ (k j).natAbs) hk).trans hN)
    rw [abs_le]
    constructor <;> omega
  exact (tendsto_tsum_compl_atTop_zero fun k ↦ ‖parentFourierCoeff T F k‖).comp hco

end DecayAndTruncation

section Witnesses

open UnitAddTorus

/-- Non-trivial 1D quasiperiodic witness from a 2D `2π`-periodic trigonometric polynomial
`F(x₀, x₁) = exp (i x₀) + 2 exp (i x₁)` projected along `[1, √2]`: exact parent Fourier
coefficients `1` and `2`, and exact Parseval box-mean limit `5`. -/
theorem tendstoBoxMean_norm_sq_oneSqrtTwo_witness :
    let F : (Fin 2 → ℝ) → ℂ := fun x ↦
      Complex.exp (Complex.I * (x 0 : ℂ)) + 2 * Complex.exp (Complex.I * (x 1 : ℂ))
    IsBoxPeriodic (2 * Real.pi) F ∧
      parentFourierCoeff (2 * Real.pi) F ![1, 0] = 1 ∧
      parentFourierCoeff (2 * Real.pi) F ![0, 1] = 2 ∧
      TendstoBoxMean 1 (fun z ↦ ‖F (Matrix.oneSqrtTwoMatrixᵀ *ᵥ z)‖ ^ 2) 5 := by
  let F : (Fin 2 → ℝ) → ℂ := fun x ↦
    Complex.exp (Complex.I * (x 0 : ℂ)) + 2 * Complex.exp (Complex.I * (x 1 : ℂ))
  have hper : IsBoxPeriodic (2 * Real.pi) F := fun x m ↦ by
    simp only [F, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
      mul_add, Complex.exp_add]
    have htwo : ((2 : ℝ) : ℂ) = 2 := by norm_num
    have h0 : Complex.exp (Complex.I * ((m 0 : ℂ) * ((2 : ℂ) * Real.pi))) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨m 0, by ring⟩
    have h1 : Complex.exp (Complex.I * ((m 1 : ℂ) * ((2 : ℂ) * Real.pi))) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨m 1, by ring⟩
    rw [htwo]
    rw [h0, h1, mul_one, mul_one]
  have hcont : Continuous F := by fun_prop
  have hF_torus : toTorusFun (2 * Real.pi) F =
      (mFourier ![1, 0] : UnitAddTorus (Fin 2) → ℂ) + (2 : ℂ) • mFourier ![0, 1] := by
    ext w
    obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe w
    rw [toTorusFun_coe hper, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      TauCeti.UnitAddTorus.mFourier_coe_apply, TauCeti.UnitAddTorus.mFourier_coe_apply]
    simp only [F, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
      Int.cast_zero, one_mul, zero_mul, add_zero, zero_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring_nf
  have hcoeff (k : Fin 2 → ℤ) : parentFourierCoeff (2 * Real.pi) F k =
      (if k = ![1, 0] then 1 else 0) + (if k = ![0, 1] then 2 else 0) := by
    rw [parentFourierCoeff_eq_mFourierCoeff Real.two_pi_pos hper, hF_torus,
      mFourierCoeff_add
        ((mFourier ![1, 0]).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (((mFourier ![0, 1]).continuous.const_smul (2 : ℂ)).integrable_of_hasCompactSupport
          (.of_compactSpace _)),
      mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    have h1 : (Pi.single (![1, 0] : Fin 2 → ℤ) (1 : ℂ) : (Fin 2 → ℤ) → ℂ) k =
        if k = ![1, 0] then 1 else 0 := by
      simp [Pi.single_apply]
    have h2 : (Pi.single (![0, 1] : Fin 2 → ℤ) (1 : ℂ) : (Fin 2 → ℤ) → ℂ) k =
        if k = ![0, 1] then 1 else 0 := by
      simp [Pi.single_apply]
    rw [h1, h2, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hne : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 1] := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  refine ⟨hper, by simpa [hne] using hcoeff ![1, 0], by simpa [hne.symm] using hcoeff ![0, 1], ?_⟩
  have hpar := tendstoBoxMean_norm_sq_comp_transpose Real.two_pi_pos
    Matrix.hasQIndepCols_oneSqrtTwo hcont hper
  have htsum : ∑' k : Fin 2 → ℤ, ‖parentFourierCoeff (2 * Real.pi) F k‖ ^ 2 = 5 := by
    have hterm (k : Fin 2 → ℤ) : ‖parentFourierCoeff (2 * Real.pi) F k‖ ^ 2 =
        (if k = ![1, 0] then 1 else 0) + (if k = ![0, 1] then 4 else 0) := by
      rw [hcoeff k]
      by_cases h1 : k = ![1, 0]
      · subst h1; simp [hne]
      · by_cases h2 : k = ![0, 1]
        · subst h2; simp [hne.symm]; norm_num
        · simp [h1, h2]
    simp_rw [hterm]
    rw [Summable.tsum_add (summable_of_ne_finset_zero (s := {![1, 0]}) fun k hk ↦ by
        simp at hk; simp [hk])
      (summable_of_ne_finset_zero (s := {![0, 1]}) fun k hk ↦ by
        simp at hk; simp [hk])]
    simp; norm_num
  rwa [htsum] at hpar

/-- Negative consistency witness: when `HasQIndepCols` fails (`P = [1, 1]`), the 2D `2π`-periodic
function `F(x₀, x₁) = exp (i (x₀ - x₁))` projects to the constant `1`, so its box mean at `q = 0`
equals `1`, while its parent `(0, 0)` Fourier coefficient is `0`. -/
theorem not_consistent_of_not_hasQIndepCols_witness :
    let F : (Fin 2 → ℝ) → ℂ := fun x ↦ Complex.exp (Complex.I * ((x 0 - x 1 : ℝ) : ℂ))
    IsBoxPeriodic (2 * Real.pi) F ∧
      ¬ Matrix.HasQIndepCols Matrix.oneOneMatrix ∧
      TendstoBoxMean 1 (fun z ↦ F (Matrix.oneOneMatrixᵀ *ᵥ z) * planeWave 0 z) 1 ∧
      parentFourierCoeff (2 * Real.pi) F 0 = 0 := by
  let F : (Fin 2 → ℝ) → ℂ := fun x ↦ Complex.exp (Complex.I * ((x 0 - x 1 : ℝ) : ℂ))
  have hper : IsBoxPeriodic (2 * Real.pi) F := fun x m ↦ by
    simp only [F, Pi.add_apply, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast]
    have htwo : ((2 : ℝ) : ℂ) = 2 := by norm_num
    have harg : Complex.I * (((x 0 : ℂ) + (m 0 : ℂ) * ((2 : ℂ) * Real.pi)) -
        ((x 1 : ℂ) + (m 1 : ℂ) * ((2 : ℂ) * Real.pi))) =
        Complex.I * ((x 0 : ℂ) - x 1) + ((m 0 - m 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [htwo, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨hper, Matrix.not_hasQIndepCols_oneOne, ?_, ?_⟩
  · have hconst : (fun z : Fin 1 → ℝ ↦ F (Matrix.oneOneMatrixᵀ *ᵥ z) * planeWave 0 z) =
        fun _ ↦ 1 := funext fun z ↦ by
      simp [F, Matrix.mulVec, dotProduct]
    rw [hconst]
    exact tendstoBoxMean_const 1 1
  · rw [parentFourierCoeff_eq_mFourierCoeff Real.two_pi_pos hper]
    have hF_torus : toTorusFun (2 * Real.pi) F = mFourier ![1, -1] := by
      ext w
      obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe w
      rw [toTorusFun_coe hper, TauCeti.UnitAddTorus.mFourier_coe_apply]
      simp only [F, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
        Int.cast_neg, one_mul, neg_mul, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      congr 1; ring
    rw [hF_torus, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    have hne : (0 : Fin 2 → ℤ) ≠ ![1, -1] := fun h ↦ by
      have h0 := congrFun h 0; simp at h0
    simp [hne]

end Witnesses

end MeasureTheory

end
