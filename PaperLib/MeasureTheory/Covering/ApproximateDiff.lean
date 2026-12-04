/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Covering.ApproximateDiff.Basic
public import PaperLib.MeasureTheory.Covering.ApproximateDiff.WhitneyLusin
public import PaperLib.MeasureTheory.Covering.ApproximateDiff.FedererArea

public import TauCeti.Analysis.SpecialFunctions.CantorFunction
public import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Approximate Differentiability, Chain Rule, Inverse Derivative, and Examples

This umbrella module re-exports the core theory of approximate differentiability
(`MeasureTheory.Covering.ApproximateDiff.Basic`), Whitney's $C^1$ approximation theorem and
Lusin metric completeness (`MeasureTheory.Covering.ApproximateDiff.WhitneyLusin`), and
Federer's area formula with Lusin condition (N) redefinition
(`MeasureTheory.Covering.ApproximateDiff.FedererArea`), and adds:

1. **Chain Rule**: `MeasureTheory.ae_hasApproxDiffAtOn_comp` and
   `MeasureTheory.ae_approxDeriv_comp`.
2. **Inverse Approximate Derivative**: `OpenPartialHomeomorph.ae_hasApproxDiffAtOn_symm`
   and `OpenPartialHomeomorph.ae_approxDeriv_symm`.
3. **`[Nontrivial]` Separation Witnesses**:
   - `MeasureTheory.exists_hasApproxDiffAt_not_differentiableAt`: an explicit function on any
     nontrivial finite-dimensional space that is approximately differentiable at `0` with
     `approxDeriv` zero, yet discontinuous and non-differentiable at `0`.
   - `MeasureTheory.not_satisfiesLusinN_cantorFunction`: the Cantor–Lebesgue function is
     differentiable (hence approximately differentiable) almost everywhere yet fails Lusin's
     condition (N).

## Main declarations

* `MeasureTheory.ae_hasApproxDiffAtOn_comp`, `MeasureTheory.ae_approxDeriv_comp`
* `OpenPartialHomeomorph.ae_hasApproxDiffAtOn_symm`, `OpenPartialHomeomorph.ae_approxDeriv_symm`
* `MeasureTheory.exists_hasApproxDiffAt_not_differentiableAt`
* `MeasureTheory.not_satisfiesLusinN_cantorFunction`
-/

@[expose] public section

open Filter Function Metric Set Topology MeasureTheory.Measure
open scoped ENNReal NNReal ContDiff

namespace MeasureTheory

section ChainRule

private lemma aemeasurable_exhaust_contDiff_pieces {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : EuclideanSpace ℝ (Fin n) → F} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) (hg_meas : AEStronglyMeasurable g (volume.restrict V))
    (hg_diff : ∀ᵐ y ∂(volume.restrict V), ∃ L, HasApproxDiffAtOn g V y L) :
    ∃ (L : ℕ → Set (EuclideanSpace ℝ (Fin n))) (h : ℕ → EuclideanSpace ℝ (Fin n) → F),
      (∀ j, IsCompact (L j)) ∧ (∀ j, L j ⊆ V) ∧ (∀ j, ContDiff ℝ 1 (h j)) ∧
      (∀ j, EqOn (h j) g (L j)) ∧ (∀ j, ∀ y ∈ L j, fderiv ℝ (h j) y = approxDeriv g V y) ∧
      MeasurableSet (V \ ⋃ j, L j) ∧ volume (V \ ⋃ j, L j) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let V_m : ℕ → Set E := fun m ↦ V ∩ ball 0 (m + 1 : ℝ)
  have hV_m_open : ∀ m, IsOpen (V_m m) := fun m ↦ hV.inter isOpen_ball
  have hV_m_fin : ∀ m, volume (V_m m) < ⊤ := fun m ↦
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have hV_m_cov : V = ⋃ m : ℕ, V_m m := by
    ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨m, hm⟩ := exists_nat_gt ‖y‖
      exact mem_iUnion.2 ⟨m, hy, mem_ball_zero_iff.2 (hm.trans (by linarith))⟩
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hy; exact hm.1
  have hpiece : ∀ m k : ℕ, ∃ K ⊆ V_m m, IsCompact K ∧
      volume (V_m m \ K) < (2⁻¹ : ℝ≥0∞) ^ (k + 1) ∧
      ∃ h : E → F, ContDiff ℝ 1 h ∧ EqOn h g K ∧
        ∀ y ∈ K, fderiv ℝ h y = approxDeriv g V y := fun m k ↦ by
    have hg_m : ∀ᵐ y ∂(volume.restrict (V_m m)), ∃ L, HasApproxDiffAtOn g (V_m m) y L := by
      have hsub := ae_mono (Measure.restrict_mono (show V_m m ⊆ V from inter_subset_left) le_rfl)
        hg_diff
      have hmem := ae_restrict_mem (μ := volume) (hV_m_open m).measurableSet
      filter_upwards [hsub, hmem] with y ⟨L, hL⟩ hy
      exact ⟨L, (hasApproxDiffAtOn_of_subset_isOpen_iff (hV_m_open m) inter_subset_left hy).2 hL⟩
    obtain ⟨K, hKV, hK_comp, hvol, h, hh_cd, hh_eq, hh_fd⟩ :=
      exists_isCompact_contDiff_eqOn_of_ae_hasApproxDiffAtOn (hV_m_open m) (hV_m_fin m)
        (hg_meas.mono_measure
          (Measure.restrict_mono (show V_m m ⊆ V from inter_subset_left) le_rfl))
        hg_m (ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)) (k + 1))
    refine ⟨K, hKV, hK_comp, hvol, h, hh_cd, hh_eq, fun y hyK ↦ ?_⟩
    rw [hh_fd y hyK, approxDeriv_eq_of_subset_isOpen (hV_m_open m) inter_subset_left (hKV hyK)]
  choose L_mk hL_sub_m hL_comp_mk hL_vol_mk h_mk hh_cd_mk hh_eq_mk hh_fd_mk using hpiece
  let L : ℕ → Set E := fun j ↦ L_mk (Nat.unpair j).1 (Nat.unpair j).2
  let h : ℕ → E → F := fun j ↦ h_mk (Nat.unpair j).1 (Nat.unpair j).2
  have hL_comp : ∀ j, IsCompact (L j) := fun j ↦ hL_comp_mk _ _
  have hL_sub : ∀ j, L j ⊆ V := fun j ↦ (hL_sub_m _ _).trans inter_subset_left
  let N : Set E := V \ ⋃ j, L j
  have hN_meas : MeasurableSet N :=
    hV.measurableSet.diff (.iUnion fun j ↦ (hL_comp j).measurableSet)
  have hN_vol : volume N = 0 := by
    have hN_sub : N ⊆ ⋃ m : ℕ, V_m m \ ⋃ k : ℕ, L_mk m k := fun y ⟨hyV, hyL⟩ ↦ by
      rw [hV_m_cov] at hyV
      obtain ⟨m, hym⟩ := mem_iUnion.1 hyV
      refine mem_iUnion.2 ⟨m, hym, fun hyk ↦ hyL ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hyk
      exact mem_iUnion.2 ⟨Nat.pair m k, by simpa [L] using hk⟩
    have hm_vol : ∀ m : ℕ, volume (V_m m \ ⋃ k : ℕ, L_mk m k) = 0 := fun m ↦ by
      rw [← nonpos_iff_eq_zero]
      have hle : ∀ k : ℕ, volume (V_m m \ ⋃ k' : ℕ, L_mk m k') ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) :=
        fun k ↦ (measure_mono (sdiff_subset_sdiff_right (subset_iUnion (L_mk m) k))).trans
          (hL_vol_mk m k).le
      exact ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) |>.comp
        (tendsto_add_atTop_nat 1)) (Eventually.of_forall hle)
    exact measure_mono_null hN_sub (measure_iUnion_null hm_vol)
  exact ⟨L, h, hL_comp, hL_sub, fun j ↦ hh_cd_mk _ _, fun j ↦ hh_eq_mk _ _,
    fun j ↦ hh_fd_mk _ _, hN_meas, hN_vol⟩

/-- **Chain Rule for Approximate Derivatives.**
If `f : E → E` is a.e. strongly measurable and a.e. approximately differentiable on an open set
`U` with `(approxDeriv f U x).det ≠ 0` a.e. on `U`, `f '' U ⊆ V` for an open set `V`, and
`g : E → F` is a.e. strongly measurable and a.e. approximately differentiable on `V`, then `g ∘ f`
is a.e. strongly measurable and a.e. approximately differentiable on `U` with approximate
derivative `(approxDeriv g V (f x)).comp (approxDeriv f U x)`. -/
theorem ae_hasApproxDiffAtOn_comp {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → F} {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V)
    (hf_meas : AEStronglyMeasurable f (volume.restrict U))
    (hf : ∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn f U x L)
    (hdet : ∀ᵐ x ∂(volume.restrict U), (approxDeriv f U x).det ≠ 0)
    (hf_img : f '' U ⊆ V)
    (hg_meas : AEStronglyMeasurable g (volume.restrict V))
    (hg : ∀ᵐ y ∂(volume.restrict V), ∃ L, HasApproxDiffAtOn g V y L) :
    AEStronglyMeasurable (g ∘ f) (volume.restrict U) ∧
      ∀ᵐ x ∂(volume.restrict U),
        HasApproxDiffAtOn (g ∘ f) U x ((approxDeriv g V (f x)).comp (approxDeriv f U x)) ∧
        approxDeriv (g ∘ f) U x = (approxDeriv g V (f x)).comp (approxDeriv f U x) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨A, U_sing, Z, hA_disj, hA_meas, hA_sub, hA_inj, hA_cd, hA_det, hU_sing_meas,
    hU_sing_sub, hU_sing_det, _, hZ_meas, hZ_sub, hZ_vol, hU_eq, _, _, _⟩ :=
    exists_pairwise_disjoint_injOn_approxDiff hU hf_meas hf
  have hU_sing_vol : volume U_sing = 0 := by
    have hae : ∀ᵐ x ∂(volume.restrict U), x ∉ U_sing := by
      filter_upwards [hdet] with x hx_det hxS
      exact hx_det (hU_sing_det x hxS)
    have hset : {a : E | ¬a ∉ U_sing} = U_sing := by ext; simp
    rw [ae_iff, hset, Measure.restrict_apply hU_sing_meas, inter_eq_left.2 hU_sing_sub] at hae
    exact hae
  obtain ⟨L, h, hL_comp, _, hh_cd, hh_eq, hh_fd, hNV_meas, hNV_vol⟩ :=
    aemeasurable_exhaust_contDiff_pieces hV hg_meas hg
  let N_V : Set E := V \ ⋃ j, L j
  choose f_p hf_p_cd hf_p_eq hf_p_fd using hA_cd
  let S : ℕ → ℕ → Set E := fun p j ↦ A p ∩ (f_p p) ⁻¹' L j
  have hS_meas : ∀ p j, MeasurableSet (S p j) := fun p j ↦
    (hA_meas p).inter ((hL_comp j).measurableSet.preimage (hf_p_cd p).continuous.measurable)
  have hS_sub : ∀ p j, S p j ⊆ U := fun p j ↦ inter_subset_left.trans (hA_sub p)
  have hpre_NV_vol : ∀ p : ℕ, volume (A p ∩ (f_p p) ⁻¹' N_V) = 0 := fun p ↦ by
    have hlin0 :
        ∫⁻ x in A p, ENNReal.ofReal |(fderiv ℝ (f_p p) x).det| *
          N_V.indicator (1 : E → ℝ≥0∞) (f_p p x) = 0 := by
      rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hA_meas p)
        (fun x _ ↦ ((hf_p_cd p).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
        ((hf_p_eq p).injOn_iff.2 (hA_inj p)) (N_V.indicator (1 : E → ℝ≥0∞))]
      refine le_antisymm ?_ zero_le
      calc ∫⁻ y in f_p p '' A p, N_V.indicator (1 : E → ℝ≥0∞) y
          ≤ ∫⁻ y, N_V.indicator (1 : E → ℝ≥0∞) y :=
            lintegral_mono' Measure.restrict_le_self le_rfl
        _ = volume (V \ ⋃ j, L j) := by
            rw [show N_V = V \ ⋃ j, L j from rfl, lintegral_indicator hNV_meas]; simp
        _ = 0 := hNV_vol
    have hmeas_int : Measurable fun x ↦
        ENNReal.ofReal |(fderiv ℝ (f_p p) x).det| * N_V.indicator (1 : E → ℝ≥0∞) (f_p p x) :=
      (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
        (ContinuousLinearMap.continuous_det.measurable.comp
          (((hf_p_cd p).continuous_fderiv one_ne_zero).measurable)))).mul
        ((measurable_const.indicator hNV_meas).comp (hf_p_cd p).continuous.measurable)
    have hae0 := (lintegral_eq_zero_iff hmeas_int).1 hlin0
    have hsub_ae : ∀ᵐ x ∂(volume.restrict (A p)), f_p p x ∉ N_V := by
      filter_upwards [hae0, ae_restrict_mem (hA_meas p)] with x hx0 hxA
      have hdet_ne : ENNReal.ofReal |(fderiv ℝ (f_p p) x).det| ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos, hf_p_fd p x hxA]
        exact hA_det p x hxA
      have hind0 : N_V.indicator (1 : E → ℝ≥0∞) (f_p p x) = 0 :=
        (mul_eq_zero.1 hx0).resolve_left hdet_ne
      intro hxNV
      simp [hxNV] at hind0
    have hset : {a : E | ¬f_p p a ∉ N_V} = (f_p p) ⁻¹' N_V := by ext; simp
    rw [ae_iff, hset, Measure.restrict_apply' (hA_meas p), inter_comm] at hsub_ae
    exact hsub_ae
  let U_cov : Set E := ⋃ k : ℕ, S (Nat.unpair k).1 (Nat.unpair k).2
  have hU_cov_meas : MeasurableSet U_cov :=
    .iUnion fun k ↦ hS_meas (Nat.unpair k).1 (Nat.unpair k).2
  have hU_cov_sub : U_cov ⊆ U := iUnion_subset fun k ↦ hS_sub _ _
  have hU_diff_vol : volume (U \ U_cov) = 0 := by
    have hsub : U \ U_cov ⊆ U_sing ∪ Z ∪ ⋃ p : ℕ, A p ∩ (f_p p) ⁻¹' N_V := fun x ⟨hxU, hxC⟩ ↦ by
      have hx_copy := hxU
      rw [hU_eq] at hxU
      rcases hxU with (hxA | hxS) | hxZ
      · obtain ⟨p, hxp⟩ := mem_iUnion.1 hxA
        have hfxV : f x ∈ V := hf_img ⟨x, hx_copy, rfl⟩
        rw [← hf_p_eq p hxp] at hfxV
        by_cases hfxL : f_p p x ∈ ⋃ j : ℕ, L j
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hfxL
          exfalso
          refine hxC (mem_iUnion.2 ⟨Nat.pair p j, ?_⟩)
          simpa [S] using ⟨hxp, hj⟩
        · exact Or.inr (mem_iUnion.2 ⟨p, hxp, hfxV, hfxL⟩)
      · exact Or.inl (Or.inl hxS)
      · exact Or.inl (Or.inr hxZ)
    exact measure_mono_null hsub
      (measure_union_null (measure_union_null hU_sing_vol hZ_vol)
        (measure_iUnion_null hpre_NV_vol))
  have hU_ae : U =ᵐ[volume] U_cov := by
    refine ae_eq_set.2 ⟨hU_diff_vol, ?_⟩
    rw [sdiff_eq_empty.2 hU_cov_sub, measure_empty]
  have hpiece_aesm : ∀ k : ℕ,
      AEStronglyMeasurable (g ∘ f) (volume.restrict (S (Nat.unpair k).1 (Nat.unpair k).2)) :=
    fun k ↦ by
    let p := (Nat.unpair k).1
    let j := (Nat.unpair k).2
    have heq : EqOn (h j ∘ f_p p) (g ∘ f) (S p j) := fun x hx ↦ by
      change h j (f_p p x) = g (f x)
      rw [hh_eq j hx.2, hf_p_eq p hx.1]
    exact (((hh_cd j).continuous.comp (hf_p_cd p).continuous).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self).congr
      ((ae_restrict_iff' (hS_meas p j)).2 (ae_of_all _ fun x hx ↦ heq hx))
  have hgf_aesm : AEStronglyMeasurable (g ∘ f) (volume.restrict U) := by
    rw [Measure.restrict_congr_set hU_ae, aestronglyMeasurable_iUnion_iff]
    exact hpiece_aesm
  refine ⟨hgf_aesm, ?_⟩
  have hpiece_ae : ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict (S (Nat.unpair k).1 (Nat.unpair k).2)),
      HasApproxDiffAtOn (g ∘ f) U x ((approxDeriv g V (f x)).comp (approxDeriv f U x)) ∧
      approxDeriv (g ∘ f) U x = (approxDeriv g V (f x)).comp (approxDeriv f U x) := fun k ↦ by
    let p := (Nat.unpair k).1
    let j := (Nat.unpair k).2
    have hcomp_cd : ContDiff ℝ 1 (h j ∘ f_p p) := ContDiff.comp (hh_cd j) (hf_p_cd p)
    have hcomp_diff : ∀ᵐ x ∂(volume.restrict U),
        ∃ M, HasApproxDiffAtOn (h j ∘ f_p p) U x M := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hxU
      exact ⟨fderiv ℝ (h j ∘ f_p p) x,
        (hcomp_cd.differentiable one_ne_zero x).hasFDerivAt.hasApproxDiffAtOn
          (TauCeti.interior_subset_essentialInterior (by rw [hU.interior_eq]; exact hxU))⟩
    have heq : EqOn (h j ∘ f_p p) (g ∘ f) (S p j) := fun x hx ↦ by
      change h j (f_p p x) = g (f x)
      rw [hh_eq j hx.2, hf_p_eq p hx.1]
    have hT7 := ae_approxDeriv_eq_of_eqOn hU.measurableSet.nullMeasurableSet
      (hS_meas p j).nullMeasurableSet (hS_sub p j)
      hcomp_cd.continuous.aestronglyMeasurable hgf_aesm hcomp_diff heq
    filter_upwards [hT7, ae_restrict_mem (hS_meas p j)] with x ⟨hdiff, hderiv⟩ hxS
    have hfd_comp :
        fderiv ℝ (h j ∘ f_p p) x = (approxDeriv g V (f x)).comp (approxDeriv f U x) := by
      have h1 : HasFDerivAt (h j ∘ f_p p)
          ((fderiv ℝ (h j) (f_p p x)).comp (fderiv ℝ (f_p p) x)) x :=
        ((hh_cd j).differentiable one_ne_zero (f_p p x)).hasFDerivAt.comp x
          ((hf_p_cd p).differentiable one_ne_zero x).hasFDerivAt
      rw [h1.fderiv, hf_p_fd p x hxS.1, hh_fd j (f_p p x) hxS.2, hf_p_eq p hxS.1]
    have happrox_comp :
        approxDeriv (h j ∘ f_p p) U x = (approxDeriv g V (f x)).comp (approxDeriv f U x) := by
      rw [← hfd_comp]
      exact ((hcomp_cd.differentiable one_ne_zero x).hasFDerivAt).approxDeriv_eq
        hU.measurableSet.nullMeasurableSet hcomp_cd.continuous.aestronglyMeasurable
        (TauCeti.interior_subset_essentialInterior (by rw [hU.interior_eq]; exact hS_sub p j hxS))
    rw [happrox_comp] at hdiff hderiv
    exact ⟨hdiff, hderiv⟩
  rw [Measure.restrict_congr_set hU_ae]
  exact (ae_restrict_iUnion_iff (fun k ↦ S (Nat.unpair k).1 (Nat.unpair k).2) _).2 hpiece_ae

/-- **Chain Rule for `approxDeriv` (derivative equality form).** -/
theorem ae_approxDeriv_comp {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → F} {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V)
    (hf_meas : AEStronglyMeasurable f (volume.restrict U))
    (hf : ∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn f U x L)
    (hdet : ∀ᵐ x ∂(volume.restrict U), (approxDeriv f U x).det ≠ 0)
    (hf_img : f '' U ⊆ V)
    (hg_meas : AEStronglyMeasurable g (volume.restrict V))
    (hg : ∀ᵐ y ∂(volume.restrict V), ∃ L, HasApproxDiffAtOn g V y L) :
    ∀ᵐ x ∂(volume.restrict U),
      approxDeriv (g ∘ f) U x = (approxDeriv g V (f x)).comp (approxDeriv f U x) :=
  (ae_hasApproxDiffAtOn_comp hU hV hf_meas hf hdet hf_img hg_meas hg).2.mono fun _ h ↦ h.2

end ChainRule

end MeasureTheory

section InverseApproxDiff

open MeasureTheory

/-- **Inverse Approximate Derivative.**
Let `Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))` be
a.e. approximately differentiable on `Φ.source` and satisfy Lusin's condition (N) on `Φ.source`.
Then `Φ.symm` is a.e. approximately differentiable on `Φ.target` with approximate derivative
`Ring.inverse (approxDeriv Φ Φ.source (Φ.symm y))` almost everywhere on `Φ.target`. -/
theorem OpenPartialHomeomorph.ae_hasApproxDiffAtOn_symm {n : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ_diff : ∀ᵐ x ∂(volume.restrict Φ.source), ∃ L, HasApproxDiffAtOn Φ Φ.source x L)
    (hN : SatisfiesLusinN Φ Φ.source) :
    ∀ᵐ y ∂(volume.restrict Φ.target),
      HasApproxDiffAtOn Φ.symm Φ.target y
        (Ring.inverse (approxDeriv Φ Φ.source (Φ.symm y))) ∧
      approxDeriv Φ.symm Φ.target y =
        Ring.inverse (approxDeriv Φ Φ.source (Φ.symm y)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hΦ_meas : AEStronglyMeasurable Φ (volume.restrict Φ.source) :=
    Φ.continuousOn.aestronglyMeasurable Φ.open_source.measurableSet
  have hΦsymm_meas : AEStronglyMeasurable Φ.symm (volume.restrict Φ.target) :=
    Φ.continuousOn_invFun.aestronglyMeasurable Φ.open_target.measurableSet
  obtain ⟨A, U_sing, Z, _, hA_meas, hA_sub, hA_inj, hA_cd, hA_det, _, hU_sing_sub, _, hU_sing_vol,
    _, hZ_sub, hZ_vol, hU_eq, _, _, _⟩ :=
    exists_pairwise_disjoint_injOn_approxDiff Φ.open_source hΦ_meas hΦ_diff
  let B : ℕ → Set E := fun p ↦ Φ '' A p
  have hB_meas : ∀ p, MeasurableSet (B p) := fun p ↦ by
    obtain ⟨g, hg_cd, hg_eq, _⟩ := hA_cd p
    dsimp [B]; rw [← hg_eq.image_eq]
    exact measurable_image_of_fderivWithin (hA_meas p)
      (fun x _ ↦ (hg_cd.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (hg_eq.injOn_iff.2 (hA_inj p))
  have hB_sub : ∀ p, B p ⊆ Φ.target := fun p y ⟨x, hxA, hxy⟩ ↦
    hxy ▸ Φ.map_source (hA_sub p hxA)
  have hZ_img_vol : volume (Φ '' Z) = 0 := hN.image_eq_zero hZ_sub hZ_vol
  have htgt_diff_vol : volume (Φ.target \ ⋃ p, B p) = 0 := by
    have hsub : Φ.target \ ⋃ p, B p ⊆ Φ '' U_sing ∪ Φ '' Z := fun y ⟨hyT, hyB⟩ ↦ by
      rw [← Φ.image_source_eq_target] at hyT
      obtain ⟨x, hxS, rfl⟩ := hyT
      rw [hU_eq] at hxS
      rcases hxS with (hxA | hxSing) | hxZ
      · obtain ⟨p, hxp⟩ := mem_iUnion.1 hxA
        exact (hyB (mem_iUnion.2 ⟨p, x, hxp, rfl⟩)).elim
      · exact Or.inl ⟨x, hxSing, rfl⟩
      · exact Or.inr ⟨x, hxZ, rfl⟩
    exact measure_mono_null hsub (measure_union_null hU_sing_vol hZ_img_vol)
  have htgt_ae : Φ.target =ᵐ[volume] ⋃ p, B p := by
    refine ae_eq_set.2 ⟨htgt_diff_vol, ?_⟩
    rw [sdiff_eq_empty.2 (iUnion_subset hB_sub), measure_empty]
  have hpiece_ae : ∀ p : ℕ, ∀ᵐ y ∂(volume.restrict (B p)),
      HasApproxDiffAtOn Φ.symm Φ.target y
        (Ring.inverse (approxDeriv Φ Φ.source (Φ.symm y))) ∧
      approxDeriv Φ.symm Φ.target y =
        Ring.inverse (approxDeriv Φ Φ.source (Φ.symm y)) := fun p ↦ by
    obtain ⟨g, hg_cd, hg_eq, hg_fd⟩ := hA_cd p
    let mkEquiv : ∀ x : ↥(A p), E ≃L[ℝ] E := fun x ↦
      ((fderiv ℝ g x.1 : E →ₗ[ℝ] E).equivOfDetNeZero
        (by rw [hg_fd x.1 x.2]; exact hA_det p x.1 x.2)).toContinuousLinearEquiv
    have hmk_coe : ∀ x : ↥(A p), (mkEquiv x : E →L[ℝ] E) = fderiv ℝ g x.1 := fun x ↦ by
      ext v; rfl
    have hstrict : ∀ x : ↥(A p), HasStrictFDerivAt g (mkEquiv x : E →L[ℝ] E) x.1 := fun x ↦
      hmk_coe x ▸ hg_cd.hasStrictFDerivAt one_ne_zero
    let ψ : ↥(A p) → OpenPartialHomeomorph E E := fun x ↦ (hstrict x).toOpenPartialHomeomorph g
    let D_nz : Set E := {z : E | (fderiv ℝ g z).det ≠ 0}
    have hD_nz_open : IsOpen D_nz :=
      (isClosed_singleton.preimage (ContinuousLinearMap.continuous_det.comp
        (hg_cd.continuous_fderiv one_ne_zero))).isOpen_compl
    let V_open : ↥(A p) → Set E := fun x ↦ (ψ x).target ∩ (ψ x).symm ⁻¹' D_nz
    have hV_open : ∀ x : ↥(A p), IsOpen (V_open x) := fun x ↦
      (ψ x).isOpen_inter_preimage_symm hD_nz_open
    let W : ↥(A p) → Set E := fun x ↦ Φ.target ∩ Φ.symm ⁻¹' (ψ x).source ∩ V_open x
    have hW_open : ∀ x : ↥(A p), IsOpen (W x) := fun x ↦
      (Φ.isOpen_inter_preimage_symm (ψ x).open_source).inter (hV_open x)
    obtain ⟨T, hTc, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable W hW_open
    have hBp_cov : B p ⊆ ⋃ x ∈ T, W x := by
      rw [hT_cov]
      rintro y ⟨x, hxA, rfl⟩
      refine mem_iUnion.2 ⟨⟨x, hxA⟩, ⟨⟨Φ.map_source (hA_sub p hxA), ?_⟩, ?_⟩⟩
      · change Φ.symm (Φ x) ∈ (ψ ⟨x, hxA⟩).source
        rw [Φ.left_inv (hA_sub p hxA)]
        exact (hstrict ⟨x, hxA⟩).mem_toOpenPartialHomeomorph_source
      · have hgx : (ψ ⟨x, hxA⟩) x = Φ x := by change g x = Φ x; exact hg_eq hxA
        refine ⟨?_, ?_⟩
        · rw [← hgx]; exact (hstrict ⟨x, hxA⟩).image_mem_toOpenPartialHomeomorph_target
        · change (fderiv ℝ g ((ψ ⟨x, hxA⟩).symm (Φ x))).det ≠ 0
          rw [← hgx, (ψ ⟨x, hxA⟩).left_inv (hstrict ⟨x, hxA⟩).mem_toOpenPartialHomeomorph_source,
            hg_fd x hxA]
          exact hA_det p x hxA
    have hsub_ae : ∀ x₀ : ↥T, ∀ᵐ y ∂(volume.restrict (B p ∩ W x₀.1)),
        HasApproxDiffAtOn Φ.symm Φ.target y
          (Ring.inverse (approxDeriv Φ Φ.source (Φ.symm y))) ∧
        approxDeriv Φ.symm Φ.target y =
          Ring.inverse (approxDeriv Φ Φ.source (Φ.symm y)) := fun x₀ ↦ by
      let x₀' := x₀.1
      let S := B p ∩ W x₀'
      have hS_meas : MeasurableSet S := (hB_meas p).inter (hW_open x₀').measurableSet
      let U₀ := Φ.target ∩ V_open x₀'
      have hU₀_open : IsOpen U₀ := Φ.open_target.inter (hV_open x₀')
      have hS_subU₀ : S ⊆ U₀ := fun y hy ↦ ⟨hy.2.1.1, hy.2.2⟩
      have hU₀_sub : U₀ ⊆ Φ.target := inter_subset_left
      have hψ_meas : AEStronglyMeasurable (ψ x₀').symm (volume.restrict U₀) :=
        ((ψ x₀').symm.continuousOn.mono
          (inter_subset_right.trans inter_subset_left)).aestronglyMeasurable
          hU₀_open.measurableSet
      have hΦs_meas : AEStronglyMeasurable Φ.symm (volume.restrict U₀) :=
        hΦsymm_meas.mono_measure (Measure.restrict_mono hU₀_sub le_rfl)
      have hEqOn : EqOn (ψ x₀').symm Φ.symm S := fun y hy ↦ by
        obtain ⟨⟨x, hxA, hxy⟩, ⟨_, hy_src⟩, _⟩ := hy
        have hx_eq : Φ.symm y = x := by rw [← hxy, Φ.left_inv (hA_sub p hxA)]
        have hx_psrc : x ∈ (ψ x₀').source := by rwa [← hx_eq]
        have hgx : (ψ x₀') x = y := by change g x = y; rw [hg_eq hxA, hxy]
        rw [hx_eq, ← hgx, (ψ x₀').left_inv hx_psrc]
      have hψ_hasFDeriv : ∀ y ∈ U₀, ∃ e : E ≃L[ℝ] E,
          (e : E →L[ℝ] E) = fderiv ℝ g ((ψ x₀').symm y) ∧
          HasFDerivAt (ψ x₀').symm (e.symm : E →L[ℝ] E) y := fun y hyU₀ ↦ by
        have hy_tgt : y ∈ (ψ x₀').target := hyU₀.2.1
        have hx_det : (fderiv ℝ g ((ψ x₀').symm y)).det ≠ 0 := hyU₀.2.2
        let e : E ≃L[ℝ] E :=
          ((fderiv ℝ g ((ψ x₀').symm y) : E →ₗ[ℝ] E).equivOfDetNeZero
            hx_det).toContinuousLinearEquiv
        have he_coe : (e : E →L[ℝ] E) = fderiv ℝ g ((ψ x₀').symm y) := by ext v; rfl
        have hψ_at : HasFDerivAt (ψ x₀') (e : E →L[ℝ] E) ((ψ x₀').symm y) := by
          have hg_at : HasFDerivAt g (e : E →L[ℝ] E) ((ψ x₀').symm y) :=
            he_coe ▸ (hg_cd.differentiable one_ne_zero _).hasFDerivAt
          exact hg_at.congr_of_eventuallyEq
            (Filter.Eventually.mono
              ((ψ x₀').open_source.mem_nhds ((ψ x₀').map_target hy_tgt)) fun _ _ ↦ rfl)
        exact ⟨e, he_coe, (ψ x₀').hasFDerivAt_symm hy_tgt hψ_at⟩
      have hψ_diff : ∀ᵐ y ∂(volume.restrict U₀), ∃ L, HasApproxDiffAtOn (ψ x₀').symm U₀ y L := by
        filter_upwards [ae_restrict_mem hU₀_open.measurableSet] with y hyU₀
        obtain ⟨e, _, he_symm⟩ := hψ_hasFDeriv y hyU₀
        exact ⟨_, he_symm.hasApproxDiffAtOn
          (TauCeti.interior_subset_essentialInterior (by rw [hU₀_open.interior_eq]; exact hyU₀))⟩
      have hT7 := ae_approxDeriv_eq_of_eqOn hU₀_open.measurableSet.nullMeasurableSet
        hS_meas.nullMeasurableSet hS_subU₀ hψ_meas hΦs_meas hψ_diff hEqOn
      filter_upwards [hT7, ae_restrict_mem hS_meas] with y ⟨hdiffU₀, hderivU₀⟩ hyS
      have hyU₀ : y ∈ U₀ := hS_subU₀ hyS
      obtain ⟨e, he_coe, he_symm⟩ := hψ_hasFDeriv y hyU₀
      have hy_dens : y ∈ TauCeti.essentialInterior volume U₀ :=
        TauCeti.interior_subset_essentialInterior (by rw [hU₀_open.interior_eq]; exact hyU₀)
      have hψ_approx : approxDeriv (ψ x₀').symm U₀ y = (e.symm : E →L[ℝ] E) :=
        he_symm.approxDeriv_eq hU₀_open.measurableSet.nullMeasurableSet hψ_meas hy_dens
      have hΦ_symm_in_Ap : Φ.symm y ∈ A p := by
        obtain ⟨x, hxA, hxy⟩ := hyS.1
        rw [← hxy, Φ.left_inv (hA_sub p hxA)]
        exact hxA
      have he_eq : (e : E →L[ℝ] E) = approxDeriv Φ Φ.source (Φ.symm y) := by
        rw [he_coe, hEqOn hyS, hg_fd (Φ.symm y) hΦ_symm_in_Ap]
      have hinv_eq : (e.symm : E →L[ℝ] E) =
          Ring.inverse (approxDeriv Φ Φ.source (Φ.symm y)) := by
        rw [← he_eq]
        exact (Ring.inverse_unit e.toUnit).symm
      rw [hψ_approx, hinv_eq] at hdiffU₀ hderivU₀
      refine ⟨(hasApproxDiffAtOn_of_subset_isOpen_iff hU₀_open hU₀_sub hyU₀).1 hdiffU₀, ?_⟩
      rw [← approxDeriv_eq_of_subset_isOpen hU₀_open hU₀_sub hyU₀, hderivU₀]
    have hT_count : Countable (↥T) := hTc.to_subtype
    have hcov_sub : B p ⊆ ⋃ x₀ : ↥T, B p ∩ W x₀.1 := fun y hyB ↦ by
      have hyU := hBp_cov hyB
      simp only [mem_iUnion, exists_prop] at hyU ⊢
      obtain ⟨x₀, hx₀T, hyW⟩ := hyU
      exact ⟨⟨x₀, hx₀T⟩, hyB, hyW⟩
    have hcov_eq : B p = ⋃ x₀ : ↥T, B p ∩ W x₀.1 :=
      Subset.antisymm hcov_sub (iUnion_subset fun _ ↦ inter_subset_left)
    rw [hcov_eq]
    exact (ae_restrict_iUnion_iff (fun x₀ : ↥T ↦ B p ∩ W x₀.1) _).2 hsub_ae
  rw [Measure.restrict_congr_set htgt_ae]
  exact (ae_restrict_iUnion_iff B _).2 hpiece_ae

/-- **Inverse Approximate Derivative (derivative equality form).** -/
theorem OpenPartialHomeomorph.ae_approxDeriv_symm {n : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ_diff : ∀ᵐ x ∂(volume.restrict Φ.source), ∃ L, HasApproxDiffAtOn Φ Φ.source x L)
    (hN : SatisfiesLusinN Φ Φ.source) :
    ∀ᵐ y ∂(volume.restrict Φ.target),
      approxDeriv Φ.symm Φ.target y =
        Ring.inverse (approxDeriv Φ Φ.source (Φ.symm y)) :=
  (Φ.ae_hasApproxDiffAtOn_symm hΦ_diff hN).mono fun _ h ↦ h.2

end InverseApproxDiff

section Witnesses

open MeasureTheory

/-- **Non-differentiable approximately differentiable witness.**
On any nontrivial finite-dimensional real normed space `E` equipped with an additive Haar measure,
there exists `f : E → ℝ` that is approximately differentiable at `0` with
`approxDeriv f univ 0 = 0`, yet is discontinuous and not differentiable at `0`. -/
theorem exists_hasApproxDiffAt_not_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] :
    ∃ f : E → ℝ, HasApproxDiffAt f 0 0 ∧ approxDeriv f univ 0 = 0 ∧
      ¬ ContinuousAt f 0 ∧ ¬ DifferentiableAt ℝ f 0 := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let seq : ℕ → E := fun m ↦ ((m + 1 : ℝ)⁻¹) • v₀
  let S : Set E := range seq
  let f : E → ℝ := fun x ↦ if x ∈ S then 1 else 0
  have hf0 : f 0 = 0 := by
    dsimp [f]; split_ifs with h0
    · rcases h0 with ⟨m, hm⟩
      have hnz : ((m + 1 : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
      exact (hv₀ ((smul_eq_zero.1 hm).resolve_left hnz)).elim
    · rfl
  have hS_vol : volume S = 0 := by
    have h0 : volume ({0} : Set E) = 0 := by simp
    have hsing : ∀ x : E, volume ({x} : Set E) = 0 := fun x ↦ by
      rw [show ({x} : Set E) = (-x + ·) ⁻¹' {0} by ext y; simp [eq_comm],
        measure_preimage_add, h0]
    rw [show S = ⋃ m : ℕ, {seq m} by ext y; simp [S, eq_comm]]
    exact measure_iUnion_null fun m ↦ hsing (seq m)
  have hf_ae0 : {y : E | f y = 0} =ᵐ[volume] univ := by
    refine ae_eq_set.2 ⟨by simp, ?_⟩
    have hsub : univ \ {y : E | f y = 0} ⊆ S := fun y hy ↦ by
      by_contra hyS
      exact hy.2 (by dsimp [f]; split_ifs; rfl)
    exact measure_mono_null hsub hS_vol
  have huniv_dens : (0 : E) ∈ TauCeti.essentialInterior volume univ :=
    TauCeti.interior_subset_essentialInterior (by rw [interior_univ]; trivial)
  have hdiff : HasApproxDiffAt f 0 0 := fun ε hε ↦ by
    have hsub : {y : E | f y = 0} ⊆
        {y ∈ (univ : Set E) | ‖f y - f 0 - (0 : E →L[ℝ] ℝ) (y - 0)‖ ≤ ε * ‖y - 0‖} :=
      fun y hy ↦ by
      simp only [mem_ofPred_eq, mem_univ, true_and] at hy ⊢
      simp [hy, hf0, mul_nonneg hε.le (norm_nonneg _)]
    refine TauCeti.essentialInterior_mono hsub ?_
    rw [TauCeti.essentialInterior_congr_ae hf_ae0]
    exact huniv_dens
  have hf_aesm : AEStronglyMeasurable f (volume.restrict univ) := by
    refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr ?_
    have hae : (fun _ : E ↦ (0 : ℝ)) =ᵐ[volume] f :=
      (eventuallyEqSet_iff.1 hf_ae0).mono fun y hy ↦ (hy.2 trivial).symm
    exact hae.filter_mono ae_restrict_le
  have hderiv : approxDeriv f univ 0 = 0 :=
    hdiff.approxDeriv_eq MeasurableSet.univ.nullMeasurableSet hf_aesm
  have hseq_tend : Tendsto seq atTop (𝓝 (0 : E)) := by
    have hinv : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using hinv.smul_const v₀
  have hnot_cont : ¬ ContinuousAt f 0 := fun hcont ↦ by
    have hlim : Tendsto (fun m : ℕ ↦ f (seq m)) atTop (𝓝 (f 0)) := hcont.tendsto.comp hseq_tend
    have hconst : (fun m : ℕ ↦ f (seq m)) = fun _ ↦ (1 : ℝ) := funext fun m ↦ by
      dsimp [f]; split_ifs with h
      · rfl
      · exact (h ⟨m, rfl⟩).elim
    rw [hconst, hf0] at hlim
    exact one_ne_zero (tendsto_const_nhds_iff.1 hlim)
  exact ⟨f, hdiff, hderiv, hnot_cont, fun hd ↦ hnot_cont hd.continuousAt⟩

/-- **Failure of Lusin's condition (N) despite a.e. differentiability.**
The Cantor–Lebesgue function `TauCeti.cantorFunction` is differentiable (hence approximately
differentiable) almost everywhere on `ℝ`, yet maps the Lebesgue-null Cantor set onto `[0, 1]` of
measure `1`, so it does not satisfy Lusin's condition (N) on `Set.univ`. -/
theorem not_satisfiesLusinN_cantorFunction :
    ¬ SatisfiesLusinN TauCeti.cantorFunction univ := by
  intro hN
  have h1 : volume (TauCeti.cantorFunction '' cantorSet) = 0 :=
    hN.image_eq_zero (subset_univ _) TauCeti.volume_cantorSet
  rw [TauCeti.image_cantorFunction_cantorSet, Real.volume_Icc] at h1
  norm_num at h1

/-- `TauCeti.cantorFunction` is approximately differentiable with zero approximate derivative
almost everywhere on `ℝ`, witnessing that a.e. approximate differentiability does not imply
Lusin's condition (N). -/
theorem ae_hasApproxDiffAt_cantorFunction :
    ∀ᵐ x : ℝ, HasApproxDiffAt TauCeti.cantorFunction x 0 ∧
      approxDeriv TauCeti.cantorFunction univ x = 0 := by
  filter_upwards [TauCeti.ae_hasDerivAt_cantorFunction] with x hx
  have hfd : HasFDerivAt TauCeti.cantorFunction (0 : ℝ →L[ℝ] ℝ) x := by
    simpa using hx.hasFDerivAt
  refine ⟨hfd.hasApproxDiffAt, hfd.approxDeriv_eq MeasurableSet.univ.nullMeasurableSet
    TauCeti.continuous_cantorFunction.aestronglyMeasurable ?_⟩
  exact TauCeti.interior_subset_essentialInterior (by rw [interior_univ]; trivial)

end Witnesses
