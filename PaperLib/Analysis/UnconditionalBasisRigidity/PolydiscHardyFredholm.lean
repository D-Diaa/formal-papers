/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Open
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Strictly Singular Operators, Fredholm Index 0, and Continuous Right Inverses

This module proves the Fredholm-theoretic core of the Albiac–Ansorena–Wojtaszczyk direct-sum
splitting proof for `PolydiscHardy p d × Y`:

1. **Strictly singular perturbations of the identity** (`IsStrictlySingular`,
   `isFredholm_and_index_zero_id_sub_of_isStrictlySingular`): on a Banach space `Y` over `ℝ` or
   `ℂ`, if `U : Y →L[𝕜] Y` is strictly singular then `id - U` is Fredholm of index `0`,
   proved via Mazur's basic-sequence construction and connectedness of `ℝ`.
2. **Continuous right inverses from Fredholm compositions**
   (`exists_rightInverse_of_isFredholm_comp`): if `T ∘L S` is Fredholm on a Banach space `Y`, then
   `T.range` is closed of finite codimension with a closed finite-dimensional complement and a
   continuous linear right inverse `R₀ : T.range →L[𝕜] Z_B`.
-/

noncomputable section

open Filter Set Topology

namespace PolydiscHardyFredholm

public section

/-! ### Section 2: Strictly Singular Perturbations and Fredholm Index 0 -/

/-- A continuous linear operator `U : Y →L[𝕜] Y` on a normed space is **strictly singular** if
it is not bounded below on any closed infinite-dimensional subspace of `Y`. -/
def IsStrictlySingular {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (U : Y →L[𝕜] Y) : Prop :=
  ∀ M : Submodule 𝕜 Y, IsClosed (M : Set Y) → ¬ Module.Finite 𝕜 M →
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : M, c * ‖x‖ ≤ ‖U x‖

/-- Unfolding characterization of `IsStrictlySingular`. -/
theorem isStrictlySingular_iff {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (U : Y →L[𝕜] Y) :
    IsStrictlySingular U ↔
      ∀ M : Submodule 𝕜 Y, IsClosed (M : Set Y) → ¬ Module.Finite 𝕜 M →
        ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : M, c * ‖x‖ ≤ ‖U x‖ :=
  Iff.rfl

private lemma IsStrictlySingular.smul {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {U : Y →L[𝕜] Y}
    (hU : IsStrictlySingular U) (a : 𝕜) : IsStrictlySingular (a • U) := by
  intro M hM_closed hM_inf ⟨c, hc, hbd⟩
  by_cases ha : a = 0
  · have hne : M ≠ ⊥ := fun hbot ↦ hM_inf (by rw [hbot]; infer_instance)
    obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have h1 := hbd ⟨x, hxM⟩
    simp only [ha, zero_smul, zero_apply, norm_zero] at h1
    have hpos : 0 < ‖(⟨x, hxM⟩ : M)‖ :=
      norm_pos_iff.mpr (fun h ↦ hx0 (congrArg Subtype.val h))
    linarith [mul_pos hc hpos]
  · refine hU M hM_closed hM_inf ⟨c / ‖a‖, div_pos hc (norm_pos_iff.mpr ha), fun x ↦ ?_⟩
    have h1 := hbd x
    simp only [smul_apply, norm_smul] at h1
    exact (div_mul_eq_mul_div c ‖a‖ ‖x‖).le.trans
      ((div_le_iff₀' (norm_pos_iff.mpr ha)).mpr (by linarith))

private lemma closedComplemented_of_finiteDimensional {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (S : Submodule 𝕜 Y) [FiniteDimensional 𝕜 S] :
    S.ClosedComplemented := by
  let b := Module.finBasis 𝕜 S
  have hcoord : ∀ i : Fin (Module.finrank 𝕜 S),
      ∃ g : Y →L[𝕜] 𝕜, ∀ x : S, g x = b.repr x i := by
    intro i
    let fi : S →L[𝕜] 𝕜 :=
      (LinearMap.proj i ∘ₗ b.equivFun.toLinearMap).toContinuousLinearMap
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq S fi
    exact ⟨g, fun x ↦ by simpa [fi] using hg x⟩
  choose g hg using hcoord
  refine ⟨∑ i : Fin (Module.finrank 𝕜 S), (g i).smulRight (b i), fun x ↦ ?_⟩
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  conv_rhs => rw [← b.sum_repr x]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hg i x]

private lemma isClosedEmbedding_of_le_norm {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E →L[𝕜] F) {c : ℝ} (hc : 0 < c) (hf : ∀ x : E, c * ‖x‖ ≤ ‖f x‖) :
    Topology.IsClosedEmbedding f := by
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) f := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
    have h1 := hf (x - y)
    calc
      ‖x - y‖ = c⁻¹ * (c * ‖x - y‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * ‖f (x - y)‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  exact hanti.isClosedEmbedding f.uniformContinuous

private lemma exists_pos_le_norm_of_isStrictMap_injective {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E →L[𝕜] F) (hs : Topology.IsStrictMap f) (hinj : Function.Injective f) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖f x‖ := by
  have hemb : Topology.IsEmbedding f :=
    Topology.isEmbedding_iff_isStrictMap_injective.mpr ⟨hs, hinj⟩
  have hnhds : Metric.ball (0 : E) 1 ∈ Filter.comap f (𝓝 (0 : F)) := by
    rw [← map_zero f, ← hemb.nhds_eq_comap]
    exact Metric.ball_mem_nhds 0 zero_lt_one
  rw [Filter.mem_comap] at hnhds
  obtain ⟨U, hU, hsub⟩ := hnhds
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ, hδ, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let y : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hy_norm : ‖y‖ = 1 := by
      dsimp only [y]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos),
        inv_mul_cancel₀ hx_pos.ne']
    have hfy_ge : δ ≤ ‖f y‖ := by
      by_contra hlt
      push Not at hlt
      have hmem : f y ∈ U := hball (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      have hy_ball : y ∈ Metric.ball (0 : E) 1 := hsub hmem
      rw [Metric.mem_ball, dist_zero_right, hy_norm] at hy_ball
      exact lt_irrefl 1 hy_ball
    have hfy_eq : ‖f y‖ = ‖x‖⁻¹ * ‖f x‖ := by
      dsimp only [y]
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos)]
    rw [hfy_eq] at hfy_ge
    calc
      δ * ‖x‖ ≤ (‖x‖⁻¹ * ‖f x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hfy_ge hx_pos.le
      _ = ‖f x‖ := by field_simp [hx_pos.ne']

private lemma exists_mazur_cofg {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (W : Submodule 𝕜 Y) (hW_closed : IsClosed (W : Set Y))
    (E : Submodule 𝕜 Y) (_hEW : E ≤ W) [FiniteDimensional 𝕜 E]
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ N : Submodule 𝕜 Y, N ≤ W ∧ IsClosed (N : Set Y) ∧ (N.comap W.subtype).CoFG ∧
      ∀ x ∈ E, ∀ z ∈ N, (1 - δ) * ‖x‖ ≤ ‖x + z‖ := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hcov : Metric.sphere (0 : E) 1 ⊆
      ⋃ y ∈ Metric.sphere (0 : E) 1, Metric.ball y δ := fun x hx ↦
    Set.mem_biUnion hx (Metric.mem_ball_self hδ0)
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ :=
    hcomp.elim_finite_subcover_image (fun y _ ↦ Metric.isOpen_ball) hcov
  have hdual : ∀ y : E, y ∈ s → ∃ g : StrongDual 𝕜 Y, ‖g‖ = 1 ∧ g (y : Y) = 1 := by
    intro y hy
    have hyn : ‖(y : Y)‖ = 1 := by
      have h1 : y ∈ Metric.sphere (0 : E) 1 := hs_sub hy
      rwa [Metric.mem_sphere, dist_zero_right] at h1
    obtain ⟨g, hg1, hg2⟩ := exists_dual_vector 𝕜 (y : Y) (by rw [hyn]; norm_num)
    exact ⟨g, hg1, by rw [hg2, hyn, RCLike.ofReal_one]⟩
  choose g hg_norm hg_val using fun y : s ↦ hdual y.1 y.2
  let N : Submodule 𝕜 Y := W ⊓ ⨅ y : s, (g y).ker
  have hNW : N ≤ W := inf_le_left
  have hN_closed : IsClosed (N : Set Y) := by
    refine hW_closed.inter ?_
    have hcoe : ((⨅ y : s, (g y).ker : Submodule 𝕜 Y) : Set Y) =
        ⋂ y : s, ((g y).ker : Set Y) := by
      ext x; simp
    rw [hcoe]
    exact isClosed_iInter fun y ↦ (g y).isClosed_ker
  have hN_cofg : (N.comap W.subtype).CoFG := by
    have hrew : N.comap W.subtype = ⨅ y : s, ((g y).comp W.subtypeL).ker := by
      ext w
      simp [N]
    rw [hrew]
    have : Fintype s := hs_fin.fintype
    have hker_cofg : ∀ y : s, (((g y).comp W.subtypeL).ker).CoFG := fun y ↦ by
      let e := (((g y).comp W.subtypeL).toLinearMap).quotKerEquivRange
      exact Module.Finite.equiv e.symm
    have hfin_inf : ∀ (t : Finset s), (⨅ y ∈ t, ((g y).comp W.subtypeL).ker).CoFG := by
      intro t
      induction t using Finset.induction with
      | empty => simp [Submodule.CoFG.top]
      | insert a t' _ ih =>
        rw [Finset.iInf_insert]
        exact (hker_cofg a).inf ih
    have heq : (⨅ y : s, ((g y).comp W.subtypeL).ker) =
        ⨅ y ∈ (Finset.univ : Finset s), ((g y).comp W.subtypeL).ker := by
      ext w; simp
    rw [heq]
    exact hfin_inf Finset.univ
  refine ⟨N, hNW, hN_closed, hN_cofg, fun x hxE z hzN ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let x₀ : E := ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, E.smul_mem _ hxE⟩
  have hx₀_sphere : x₀ ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖((‖x‖⁻¹ : ℝ) : 𝕜) • x‖ = 1
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos),
      inv_mul_cancel₀ hx_pos.ne']
  obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs_cov hx₀_sphere)
  have hxy_norm : ‖(x₀ : Y) - (y : Y)‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hxy
  let ys : s := ⟨y, hys⟩
  have hgz : g ys z = 0 := by
    have hz1 : z ∈ ⨅ y' : s, (g y').ker := hzN.2
    exact (Submodule.mem_iInf _).mp hz1 ys
  have hgx0 : 1 - δ ≤ ‖g ys (x₀ : Y)‖ := by
    have hdiff : ‖g ys ((x₀ : Y) - (y : Y))‖ ≤ δ := by
      calc
        ‖g ys ((x₀ : Y) - (y : Y))‖ ≤ ‖g ys‖ * ‖(x₀ : Y) - (y : Y)‖ :=
          (g ys).le_opNorm _
        _ = ‖(x₀ : Y) - (y : Y)‖ := by rw [hg_norm ys, one_mul]
        _ ≤ δ := hxy_norm.le
    have htri := norm_add_le (g ys (x₀ : Y)) (-(g ys ((x₀ : Y) - (y : Y))))
    rw [← sub_eq_add_neg, ← map_sub, sub_sub_cancel, hg_val ys, norm_one, norm_neg] at htri
    linarith
  have hgx : (1 - δ) * ‖x‖ ≤ ‖g ys x‖ := by
    have hscale : g ys (x₀ : Y) = ((‖x‖⁻¹ : ℝ) : 𝕜) * g ys x := by
      change g ys (((‖x‖⁻¹ : ℝ) : 𝕜) • x) = _
      rw [map_smul, smul_eq_mul]
    rw [hscale, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos)] at hgx0
    calc
      (1 - δ) * ‖x‖ ≤ (‖x‖⁻¹ * ‖g ys x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hgx0 hx_pos.le
      _ = ‖g ys x‖ := by field_simp [hx_pos.ne']
  calc
    (1 - δ) * ‖x‖ ≤ ‖g ys x‖ := hgx
    _ = ‖g ys (x + z)‖ := by rw [map_add, hgz, add_zero]
    _ ≤ ‖g ys‖ * ‖x + z‖ := (g ys).le_opNorm _
    _ = ‖x + z‖ := by rw [hg_norm ys, one_mul]

private lemma bernoulli_prod_sub {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (hd0 : ∀ i ∈ s, 0 ≤ d i) (hd1 : ∀ i ∈ s, d i ≤ 1) :
    1 - ∑ i ∈ s, d i ≤ ∏ i ∈ s, (1 - d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ d a := hd0 a (Finset.mem_insert_self _ _)
    have ha1 : d a ≤ 1 := hd1 a (Finset.mem_insert_self _ _)
    have ht := ih (fun i hi ↦ hd0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hd1 i (Finset.mem_insert_of_mem hi))
    have hts : 0 ≤ ∑ i ∈ t, d i :=
      Finset.sum_nonneg fun i hi ↦ hd0 i (Finset.mem_insert_of_mem hi)
    have h1 : (1 - d a) * (1 - ∑ i ∈ t, d i) ≤ (1 - d a) * ∏ i ∈ t, (1 - d i) :=
      mul_le_mul_of_nonneg_left ht (by linarith)
    nlinarith

/-- Semi-Fredholm structure of `id - V` for strictly singular `V` on a Banach space `Y`:
finite-dimensional complemented kernel, closed complement `W` on which `id - V` is bounded below,
strictness, and closed range. -/
private lemma semiFredholm_id_sub_of_isStrictlySingular {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {V : Y →L[𝕜] Y} (hV : IsStrictlySingular V) :
    let A := ContinuousLinearMap.id 𝕜 Y - V
    FiniteDimensional 𝕜 A.ker ∧ A.ker.ClosedComplemented ∧
      ∃ (W : Submodule 𝕜 Y) (_ : A.ker.IsTopCompl W) (c : ℝ),
        0 < c ∧ (∀ w : W, c * ‖w‖ ≤ ‖A w‖) ∧
        Topology.IsStrictMap A ∧ IsClosed (A.range : Set Y) := by
  classical
  intro A
  have hker_fin : FiniteDimensional 𝕜 A.ker := by
    by_contra hinf
    refine hV A.ker A.isClosed_ker hinf ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : A x.1 = 0 := x.2
    have hVx : V x.1 = x.1 := by
      have : x.1 - V x.1 = 0 := hx
      exact (sub_eq_zero.mp this).symm
    rw [one_mul, hVx]
    exact le_rfl
  have hker_compl : A.ker.ClosedComplemented := closedComplemented_of_finiteDimensional A.ker
  obtain ⟨W, hKW⟩ := hker_compl.exists_isTopCompl
  have hW_closed : IsClosed (W : Set Y) := hKW.isClosed'
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have hAW_inj : Function.Injective (A.domRestrict W) := fun w₁ w₂ h ↦ by
    have hsub : A (w₁.1 - w₂.1) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    have hmem : w₁.1 - w₂.1 ∈ A.ker ⊓ W := ⟨hsub, W.sub_mem w₁.2 w₂.2⟩
    rw [hKW.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext (sub_eq_zero.mp hmem)
  -- Show A is bounded below on W by contradiction via Mazur's basic sequence construction
  have hbd_below : ∃ c : ℝ, 0 < c ∧ ∀ w : W, c * ‖w‖ ≤ ‖A w‖ := by
    by_contra hnot
    -- First: on every closed finite-codim N ≤ W and ε > 0, ∃ unit u ∈ N with ‖A u‖ < ε
    have hsmall : ∀ (N : Submodule 𝕜 Y), N ≤ W → IsClosed (N : Set Y) →
        (N.comap W.subtype).CoFG → ∀ ε : ℝ, 0 < ε →
        ∃ u : Y, u ∈ N ∧ ‖u‖ = 1 ∧ ‖A u‖ < ε := by
      intro N hNW hN_closed hN_cofg ε hε
      by_contra hno
      push Not at hno
      let N' : Submodule 𝕜 W := N.comap W.subtype
      have hN'_closed : IsClosed (N' : Set W) := hN_closed.preimage continuous_subtype_val
      have : CompleteSpace N' := hN'_closed.completeSpace_coe
      have : N'.CoFG := hN_cofg
      have hbd_N' : ∀ x : N',
          ε * ‖x‖ ≤ ‖((A.domRestrict W).domRestrict N') x‖ := fun x ↦ by
        by_cases hx0 : x = 0
        · simp [hx0]
        have hx_pos : 0 < ‖(x.1 : Y)‖ :=
          norm_pos_iff.mpr fun h ↦ hx0 (Subtype.ext (Subtype.ext h))
        let u : Y := ((‖(x.1 : Y)‖⁻¹ : ℝ) : 𝕜) • (x.1 : Y)
        have huN : u ∈ N := N.smul_mem _ x.2
        have hu_norm : ‖u‖ = 1 := by
          dsimp only [u]
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos),
            inv_mul_cancel₀ hx_pos.ne']
        have hAu := hno u huN hu_norm
        have hAu_eq : ‖A u‖ = ‖(x.1 : Y)‖⁻¹ * ‖A (x.1 : Y)‖ := by
          dsimp only [u]
          rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos)]
        rw [hAu_eq] at hAu
        change ε * ‖(x.1 : Y)‖ ≤ ‖A (x.1 : Y)‖
        calc
          ε * ‖(x.1 : Y)‖ ≤ (‖(x.1 : Y)‖⁻¹ * ‖A (x.1 : Y)‖) * ‖(x.1 : Y)‖ :=
            mul_le_mul_of_nonneg_right hAu hx_pos.le
          _ = ‖A (x.1 : Y)‖ := by field_simp [hx_pos.ne']
      have hclemb := isClosedEmbedding_of_le_norm ((A.domRestrict W).domRestrict N') hε hbd_N'
      have hstrict : Topology.IsStrictMap (A.domRestrict W) ∧
          IsClosed ((A.domRestrict W).range : Set Y) :=
        ((A.domRestrict W).isStrictMap_isClosed_range_iff_restrict N' hN'_closed).mpr
          ⟨hclemb.isStrictMap, hclemb.isClosed_range⟩
      exact hnot (exists_pos_le_norm_of_isStrictMap_injective (A.domRestrict W) hstrict.1 hAW_inj)
    -- Build Mazur basic sequence (u_n, N_n) with N_0 = W ≥ N_1 ≥ ...
    let Data (n : ℕ) :=
      { p : (Fin n → Y) × Submodule 𝕜 Y //
        (∀ i : Fin n,
          p.1 i ∈ W ∧ ‖p.1 i‖ = 1 ∧ ‖A (p.1 i)‖ < (1 / 2 : ℝ) ^ (i.1 + 4)) ∧
        p.2 ≤ W ∧ IsClosed (p.2 : Set Y) ∧ (p.2.comap W.subtype).CoFG ∧
        (∀ x ∈ Submodule.span 𝕜 (Set.range p.1), ∀ z ∈ p.2,
          (1 - (1 / 2 : ℝ) ^ (n + 3)) * ‖x‖ ≤ ‖x + z‖) }
    have hinit : Data 0 :=
      ⟨(Fin.elim0, W), fun i ↦ i.elim0, le_rfl, hW_closed,
        by
          have htop : W.comap W.subtype = ⊤ := by ext w; simp
          rw [htop]; exact Submodule.CoFG.top,
        fun x hx _ _ ↦ by
          have hbot : Submodule.span 𝕜 (Set.range (Fin.elim0 : Fin 0 → Y)) = ⊥ := by
            rw [Set.range_eq_empty, Submodule.span_empty]
          rw [hbot, Submodule.mem_bot] at hx
          simp [hx]⟩
    have hnext : ∀ n (d : Data n),
        ∃ d' : Data (n + 1),
          (∀ i : Fin n, d'.1.1 i.castSucc = d.1.1 i) ∧
          d'.1.1 (Fin.last n) ∈ d.1.2 ∧
          d'.1.2 ≤ d.1.2 := by
      intro n ⟨⟨u, N⟩, hu, hNW, hNc, hNcofg, hmaz⟩
      obtain ⟨un, hunN, hun_norm, hun_A⟩ :=
        hsmall N hNW hNc hNcofg ((1 / 2 : ℝ) ^ (n + 4)) (by positivity)
      let u' : Fin (n + 1) → Y := Fin.snoc u un
      have hu'W : ∀ i : Fin (n + 1), u' i ∈ W := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [u'] using hNW hunN
        · simpa [u'] using (hu j).1
      let E' : Submodule 𝕜 Y := Submodule.span 𝕜 (Set.range u')
      have hE'W : E' ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hu'W i)
      have : FiniteDimensional 𝕜 E' :=
        FiniteDimensional.span_of_finite 𝕜 (Set.finite_range u')
      obtain ⟨M, hMW, hMc, hMcofg, hMmaz⟩ :=
        exists_mazur_cofg W hW_closed E' hE'W (δ := (1 / 2 : ℝ) ^ (n + 1 + 3)) (by positivity)
      let N' : Submodule 𝕜 Y := N ⊓ M
      have hN'W : N' ≤ W := inf_le_left.trans hNW
      have hN'c : IsClosed (N' : Set Y) := hNc.inter hMc
      have hN'cofg : (N'.comap W.subtype).CoFG := by
        rw [Submodule.comap_inf]
        exact hNcofg.inf hMcofg
      refine ⟨⟨⟨u', N'⟩, fun i ↦ ?_, hN'W, hN'c, hN'cofg,
          fun x hx z hz ↦ hMmaz x hx z hz.2⟩,
        fun i ↦ by simp [u'], by simp [u', hunN], inf_le_left⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [u', Fin.snoc_last, Fin.val_last] using ⟨hNW hunN, hun_norm, hun_A⟩
      · simpa only [u', Fin.snoc_castSucc, Fin.val_castSucc] using hu j
    let seq : ∀ n : ℕ, Data n := fun n ↦
      Nat.recOn n hinit fun k prev ↦ Classical.choose (hnext k prev)
    have hseq_ext : ∀ n (i : Fin n), (seq (n + 1)).1.1 i.castSucc = (seq n).1.1 i :=
      fun n i ↦ (Classical.choose_spec (hnext n (seq n))).1 i
    have hseq_mem : ∀ n, (seq (n + 1)).1.1 (Fin.last n) ∈ (seq n).1.2 :=
      fun n ↦ (Classical.choose_spec (hnext n (seq n))).2.1
    have hseq_anti : ∀ n, (seq (n + 1)).1.2 ≤ (seq n).1.2 :=
      fun n ↦ (Classical.choose_spec (hnext n (seq n))).2.2
    let u : ℕ → Y := fun k ↦ (seq (k + 1)).1.1 (Fin.last k)
    have hu_agree : ∀ n (i : Fin n), (seq n).1.1 i = u i.1 := by
      intro n
      induction n with
      | zero => intro i; exact i.elim0
      | succ n ih =>
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rfl
        · rw [hseq_ext n j, ih j]; rfl
    have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ ((seq (k + 1)).2.1 (Fin.last k)).2.1
    have hu_A : ∀ k, ‖A (u k)‖ < (1 / 2 : ℝ) ^ (k + 4) := fun k ↦
      ((seq (k + 1)).2.1 (Fin.last k)).2.2
    have hN_anti : Antitone (fun n ↦ (seq n).1.2) :=
      antitone_nat_of_succ_le hseq_anti
    have hu_in_N : ∀ k j, k ≤ j → u j ∈ (seq k).1.2 := fun k j hkj ↦
      hN_anti hkj (hseq_mem j)
    -- Partial sum inequality: ‖S_k‖ ≤ (4/3) * ‖S_m‖ for k ≤ m
    have hpart_le : ∀ (a : ℕ → 𝕜) (k m : ℕ), k ≤ m →
        (3 / 4 : ℝ) * ‖∑ i ∈ Finset.range k, a i • u i‖ ≤
          ‖∑ i ∈ Finset.range m, a i • u i‖ := by
      intro a k m hkm
      have hprod_le : (∏ j ∈ Finset.Ico k m, (1 - (1 / 2 : ℝ) ^ (j + 3))) *
          ‖∑ i ∈ Finset.range k, a i • u i‖ ≤
            ‖∑ i ∈ Finset.range m, a i • u i‖ := by
        induction m, hkm using Nat.le_induction with
        | base => simp
        | succ m hkm ih =>
          rw [Finset.prod_Ico_succ_top hkm, Finset.sum_range_succ]
          have hSm_mem : (∑ i ∈ Finset.range m, a i • u i) ∈
              Submodule.span 𝕜 (Set.range (seq m).1.1) := by
            refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
            have him : i < m := Finset.mem_range.mp hi
            rw [← hu_agree m ⟨i, him⟩]
            exact Submodule.subset_span ⟨⟨i, him⟩, rfl⟩
          have hum_mem : a m • u m ∈ (seq m).1.2 :=
            Submodule.smul_mem _ _ (hu_in_N m m le_rfl)
          have hstep_m := (seq m).2.2.2.2.2 _ hSm_mem _ hum_mem
          have h1m_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (m + 3) := by
            have : (1 / 2 : ℝ) ^ (m + 3) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith
          calc
            (∏ j ∈ Finset.Ico k m, (1 - (1 / 2 : ℝ) ^ (j + 3))) *
                (1 - (1 / 2 : ℝ) ^ (m + 3)) *
                ‖∑ i ∈ Finset.range k, a i • u i‖
                = (1 - (1 / 2 : ℝ) ^ (m + 3)) *
                    ((∏ j ∈ Finset.Ico k m, (1 - (1 / 2 : ℝ) ^ (j + 3))) *
                      ‖∑ i ∈ Finset.range k, a i • u i‖) := by ring
            _ ≤ (1 - (1 / 2 : ℝ) ^ (m + 3)) * ‖∑ i ∈ Finset.range m, a i • u i‖ :=
              mul_le_mul_of_nonneg_left ih h1m_nn
            _ ≤ ‖(∑ i ∈ Finset.range m, a i • u i) + a m • u m‖ := hstep_m
      have hgeom : ∑ j ∈ Finset.Ico k m, (1 / 2 : ℝ) ^ (j + 3) ≤ 1 / 4 := by
        calc
          ∑ j ∈ Finset.Ico k m, (1 / 2 : ℝ) ^ (j + 3)
              ≤ ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 3) :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦
                  Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) (fun _ _ _ ↦ by positivity)
          _ = (1 / 8 : ℝ) * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
          _ ≤ (1 / 8 : ℝ) * 2 := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                rw [geom_sum_eq (by norm_num)]
                have hnn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
                have hdiv : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) =
                    2 - 2 * (1 / 2 : ℝ) ^ m := by ring
                linarith
          _ = 1 / 4 := by norm_num
      have hbern := bernoulli_prod_sub (Finset.Ico k m) (fun j ↦ (1 / 2 : ℝ) ^ (j + 3))
        (fun _ _ ↦ by positivity) (fun _ _ ↦ pow_le_one₀ (by norm_num) (by norm_num))
      exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans hprod_le
    -- Coefficient bound and ‖A x‖ ≤ (1/2) ‖x‖ on span {u_k}
    have hcoeff_bd : ∀ (a : ℕ → 𝕜) (k m : ℕ), k < m →
        ‖a k‖ ≤ 3 * ‖∑ i ∈ Finset.range m, a i • u i‖ := fun a k m hkm ↦ by
      have h1 := hpart_le a k m hkm.le
      have h2 := hpart_le a (k + 1) m hkm
      have hdiff : a k • u k =
          (∑ i ∈ Finset.range (k + 1), a i • u i) -
            ∑ i ∈ Finset.range k, a i • u i := by
        rw [Finset.sum_range_succ, add_sub_cancel_left]
      have hnorm_ak : ‖a k‖ = ‖a k • u k‖ := by rw [norm_smul, hu_norm k, mul_one]
      have htri := norm_sub_le (∑ i ∈ Finset.range (k + 1), a i • u i)
        (∑ i ∈ Finset.range k, a i • u i)
      have hnn := norm_nonneg (∑ i ∈ Finset.range m, a i • u i)
      rw [hnorm_ak, hdiff]
      linarith
    have hA_span : ∀ x ∈ Submodule.span 𝕜 (Set.range u),
        ‖A x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
      intro x hx
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
      obtain ⟨c, rfl⟩ := hx
      let m : ℕ := c.support.sup id + 1
      have hrew : (∑ i ∈ c.support, c i • u i) = ∑ i ∈ Finset.range m, c i • u i := by
        refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr ?_)
          (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])
        exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      change ‖A (∑ i ∈ c.support, c i • u i)‖ ≤
        (1 / 2 : ℝ) * ‖∑ i ∈ c.support, c i • u i‖
      rw [hrew, map_sum]
      calc
        ‖∑ i ∈ Finset.range m, A (c i • u i)‖
            ≤ ∑ i ∈ Finset.range m, ‖A (c i • u i)‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range m, ‖c i‖ * ‖A (u i)‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, norm_smul]
        _ ≤ ∑ i ∈ Finset.range m, (3 * ‖∑ j ∈ Finset.range m, c j • u j‖) *
              (1 / 2 : ℝ) ^ (i + 4) := by
              refine Finset.sum_le_sum fun i hi ↦
                mul_le_mul (hcoeff_bd c i m (Finset.mem_range.mp hi))
                  (hu_A i).le (norm_nonneg _) (by positivity)
        _ = (3 * ‖∑ j ∈ Finset.range m, c j • u j‖) *
              ((1 / 16 : ℝ) * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ (3 * ‖∑ j ∈ Finset.range m, c j • u j‖) * ((1 / 16 : ℝ) * 2) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
                (by positivity)
              rw [geom_sum_eq (by norm_num)]
              have hnn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
              have hdiv : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) =
                  2 - 2 * (1 / 2 : ℝ) ^ m := by ring
              linarith
        _ ≤ (1 / 2 : ℝ) * ‖∑ j ∈ Finset.range m, c j • u j‖ := by
              have hnn := norm_nonneg (∑ j ∈ Finset.range m, c j • u j)
              linarith
    -- Linear independence of u and contradiction with IsStrictlySingular V on closure (span u)
    have hu_linIndep : LinearIndependent 𝕜 u := by
      rw [linearIndependent_iff']
      intro s c hsum i hi
      let m : ℕ := s.sup id + 1
      let a : ℕ → 𝕜 := fun j ↦ if j ∈ s then c j else 0
      have hrew : (∑ j ∈ Finset.range m, a j • u j) = 0 := by
        have h2 : (∑ j ∈ s, c j • u j) = ∑ j ∈ s, a j • u j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [a, hj]
        have h1 : (∑ j ∈ s, a j • u j) = ∑ j ∈ Finset.range m, a j • u j := by
          refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))) ?_
          intro j _ hj; simp [a, hj]
        rw [← h1, ← h2, hsum]
      have hbd := hcoeff_bd a i m (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
      rw [hrew, norm_zero, mul_zero] at hbd
      have ha0 : a i = 0 := norm_le_zero_iff.mp hbd
      simpa [a, hi] using ha0
    let M : Submodule 𝕜 Y := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
    have hM_closed : IsClosed (M : Set Y) := Submodule.isClosed_topologicalClosure _
    have hM_inf : ¬ Module.Finite 𝕜 M := fun hfin ↦ by
      let uM : ℕ → M := fun k ↦ ⟨u k, Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨k, rfl⟩)⟩
      have huM_li : LinearIndependent 𝕜 uM :=
        LinearIndependent.of_comp M.subtype
          (show LinearIndependent 𝕜 (M.subtype ∘ uM) from hu_linIndep)
      let n := Module.finrank 𝕜 M + 1
      have hli_fin : LinearIndependent 𝕜 (fun i : Fin n ↦ uM i.1) :=
        huM_li.comp Fin.val Fin.val_injective
      have hle := hli_fin.fintype_card_le_finrank
      simp [n] at hle
    have hA_M : ∀ x ∈ M, ‖A x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := fun x hx ↦ by
      have hcl : IsClosed {y : Y | ‖A y‖ ≤ (1 / 2 : ℝ) * ‖y‖} :=
        isClosed_le (continuous_norm.comp A.continuous) (continuous_const.mul continuous_norm)
      exact closure_minimal (s := (Submodule.span 𝕜 (Set.range u) : Set Y))
        (fun y hy ↦ hA_span y hy) hcl hx
    refine hV M hM_closed hM_inf ⟨1 / 2, by norm_num, fun x ↦ ?_⟩
    have h1 := hA_M x.1 x.2
    have hsub : x.1 = A x.1 + V x.1 := by change x.1 = (x.1 - V x.1) + V x.1; abel
    have htri : ‖x.1‖ ≤ ‖A x.1‖ + ‖V x.1‖ := by
      conv_lhs => rw [hsub]
      exact norm_add_le _ _
    change (1 / 2 : ℝ) * ‖x.1‖ ≤ ‖V x.1‖
    linarith
  obtain ⟨c, hc, hbd⟩ := hbd_below
  have hclemb := isClosedEmbedding_of_le_norm (A.domRestrict W) hc hbd
  have hW_cofg : W.CoFG := Submodule.FG.cofg_of_isCompl hKW.isCompl .of_finite
  have hstrict : Topology.IsStrictMap A ∧ IsClosed (A.range : Set Y) :=
    (A.isStrictMap_isClosed_range_iff_restrict W hW_closed).mpr
      ⟨hclemb.isStrictMap, hclemb.isClosed_range⟩
  exact ⟨hker_fin, hker_compl, W, hKW, c, hc, hbd, hstrict.1, hstrict.2⟩

/-- **Fredholm index `0` for strictly singular perturbations of the identity**: if
`U : Y →L[𝕜] Y` is strictly singular on a Banach space `Y` over `ℝ` or `ℂ`, then `id - U`
is a Fredholm operator of index `0`. -/
theorem isFredholm_and_index_zero_id_sub_of_isStrictlySingular
    {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {U : Y →L[𝕜] Y} (hU : IsStrictlySingular U) :
    (ContinuousLinearMap.id 𝕜 Y - U).IsFredholm ∧
      (ContinuousLinearMap.id 𝕜 Y - U).index = 0 := by
  classical
  let T : ℝ → (Y →L[𝕜] Y) := fun t ↦ ContinuousLinearMap.id 𝕜 Y - (t : 𝕜) • U
  have hofR : Continuous (fun t : ℝ ↦ (t : 𝕜)) := RCLike.continuous_ofReal
  have hT_cont : Continuous T := continuous_const.sub (hofR.smul continuous_const)
  let S : Set ℝ := {t : ℝ | (T t).IsFredholm ∧ (T t).index = 0}
  have h0_mem : (0 : ℝ) ∈ S := by
    have hT0 : T 0 = ContinuousLinearMap.id 𝕜 Y := by simp [T]
    refine ⟨by rw [hT0]; exact ContinuousLinearMap.IsFredholm.id, ?_⟩
    rw [hT0]
    exact LinearMap.index_of_bijective Function.bijective_id
  -- S is open in ℝ by openness of Fredholm operators and local constancy of index
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have h1 : ∀ᶠ A in 𝓝 (T t), A.IsFredholm := ht.1.eventually_nhds
    have h2 : ∀ᶠ A in 𝓝 (T t), A.index = (T t).index := ht.1.eventually_nhds_index_eq
    have h3 : ∀ᶠ s in 𝓝 t, (T s).IsFredholm ∧ (T s).index = (T t).index :=
      (hT_cont.continuousAt.eventually (h1.and h2))
    exact h3.mono fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  -- S is closed in ℝ
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro t₀ ht₀
    -- Show T t₀ is Fredholm first
    have hT₀_fred : (T t₀).IsFredholm := by
      obtain ⟨hK₀_fin, hK₀_compl, W₀, hKW₀, c, hc, hbd, hstrict, hR₀_closed⟩ :=
        semiFredholm_id_sub_of_isStrictlySingular (hU.smul (t₀ : 𝕜))
      refine ⟨hstrict, hR₀_closed, hK₀_fin, ?_, hK₀_compl⟩
      -- Prove R₀.CoFG by contradiction
      by_contra hnot_cofg
      let K₀ : Submodule 𝕜 Y := (T t₀).ker
      let R₀ : Submodule 𝕜 Y := (T t₀).range
      let k : ℕ := Module.finrank 𝕜 K₀ + 1
      -- Construct a k-dimensional subspace F disjoint from R₀
      have hex_F : ∀ n : ℕ, ∃ F : Submodule 𝕜 Y,
          FiniteDimensional 𝕜 F ∧ Disjoint R₀ F ∧ Module.finrank 𝕜 F = n := by
        intro n
        induction n with
        | zero =>
          exact ⟨⊥, inferInstance, disjoint_bot_right, finrank_bot 𝕜 Y⟩
        | succ n ih =>
          obtain ⟨F, hF_fin, hRF, hF_dim⟩ := ih
          have hnot_top : R₀ ⊔ F ≠ ⊤ := fun htop ↦ by
            have h1 : FiniteDimensional 𝕜 (Y ⧸ R₀) := by
              let φ : F →ₗ[𝕜] Y ⧸ R₀ := R₀.mkQ.comp F.subtype
              have hsurj : Function.Surjective φ := fun q ↦ by
                obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective R₀ q
                have hy : y ∈ R₀ ⊔ F := by rw [htop]; trivial
                obtain ⟨r, hr, f, hf, rfl⟩ := Submodule.mem_sup.mp hy
                refine ⟨⟨f, hf⟩, ?_⟩
                have hr0 : R₀.mkQ r = 0 := by
                  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
                  exact hr
                change R₀.mkQ f = R₀.mkQ (r + f)
                rw [map_add, hr0, zero_add]
              exact Module.Finite.of_surjective φ hsurj
            exact hnot_cofg h1
          obtain ⟨v, hv⟩ : ∃ v : Y, v ∉ R₀ ⊔ F := by
            by_contra hall; push Not at hall
            exact hnot_top (Submodule.eq_top_iff'.mpr hall)
          let F' : Submodule 𝕜 Y := F ⊔ Submodule.span 𝕜 {v}
          have hvF : v ∉ F := fun h ↦ hv (Submodule.mem_sup_right h)
          have hRF' : Disjoint R₀ F' := by
            rw [Submodule.disjoint_def]
            intro y hyR hyF'
            obtain ⟨f, hf, w, hw, rfl⟩ := Submodule.mem_sup.mp hyF'
            obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
            by_cases ha : a = 0
            · simp only [ha, zero_smul, add_zero] at hyR ⊢
              exact Submodule.disjoint_def.mp hRF f hyR hf
            · exfalso
              have hv_mem : v ∈ R₀ ⊔ F := by
                have h1 : a • v = (f + a • v) - f := by abel
                have h2 : a • v ∈ R₀ ⊔ F := by
                  rw [h1]
                  exact Submodule.sub_mem _ (Submodule.mem_sup_left hyR)
                    (Submodule.mem_sup_right hf)
                simpa [inv_smul_smul₀ ha] using Submodule.smul_mem _ a⁻¹ h2
              exact hv hv_mem
          have hF_disj_v : Disjoint F (Submodule.span 𝕜 {v}) := by
            rw [Submodule.disjoint_def]
            intro y hyF hyv
            obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hyv
            by_cases ha : a = 0
            · simp [ha]
            · exfalso
              exact hvF (by simpa [inv_smul_smul₀ ha] using F.smul_mem a⁻¹ hyF)
          have hv_ne : v ≠ 0 := fun h ↦ hv (h ▸ Submodule.zero_mem _)
          have hspan_dim : Module.finrank 𝕜 (Submodule.span 𝕜 {v}) = 1 :=
            finrank_span_singleton hv_ne
          have hdim : Module.finrank 𝕜 F' = n + 1 := by
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq F (Submodule.span 𝕜 {v})
            rw [hF_disj_v.eq_bot, finrank_bot, add_zero, hF_dim, hspan_dim] at h1
            exact h1
          exact ⟨F', inferInstance, hRF', hdim⟩
      obtain ⟨F, hF_fin, hRF, hF_dim⟩ := hex_F k
      -- Positive separation η > 0 between unit sphere of F and closed subspace R₀
      have : ProperSpace F := FiniteDimensional.proper_rclike 𝕜 F
      have hF_nontriv : Nontrivial F :=
        Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank 𝕜 F)
      have hS_ne : (Metric.sphere (0 : F) 1).Nonempty := by
        obtain ⟨x, hx0⟩ := exists_ne (0 : F)
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        refine ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hcont_dist : Continuous fun f : F ↦ Metric.infDist (f : Y) (R₀ : Set Y) :=
        (Metric.continuous_infDist_pt (R₀ : Set Y)).comp continuous_subtype_val
      obtain ⟨f₀, hf₀_mem, hf₀_min⟩ :=
        (isCompact_sphere (0 : F) 1).exists_isMinOn hS_ne hcont_dist.continuousOn
      set η : ℝ := Metric.infDist (f₀ : Y) (R₀ : Set Y)
      have hη_pos : 0 < η := by
        have hf₀_ne : (f₀ : Y) ≠ 0 := by
          rw [Metric.mem_sphere, dist_zero_right] at hf₀_mem
          exact norm_ne_zero_iff.mp
            (by rw [show ‖(f₀ : Y)‖ = ‖f₀‖ from rfl, hf₀_mem]; norm_num)
        have hf₀_notMem : (f₀ : Y) ∉ (R₀ : Set Y) := fun h ↦
          hf₀_ne (Submodule.disjoint_def.mp hRF (f₀ : Y) h f₀.2)
        exact (hR₀_closed.notMem_iff_infDist_pos ⟨0, R₀.zero_mem⟩).mp hf₀_notMem
      have hsep : ∀ r ∈ R₀, ∀ f ∈ F, η * ‖f‖ ≤ ‖r + f‖ := by
        intro r hr f hf
        by_cases hf0 : f = 0
        · simp [hf0]
        have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
        let f₁ : F := ⟨((‖f‖⁻¹ : ℝ) : 𝕜) • f, F.smul_mem _ hf⟩
        have hf₁_mem : f₁ ∈ Metric.sphere (0 : F) 1 := by
          rw [Metric.mem_sphere, dist_zero_right]
          change ‖((‖f‖⁻¹ : ℝ) : 𝕜) • f‖ = 1
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hf_pos),
            inv_mul_cancel₀ hf_pos.ne']
        have h1 : η ≤ Metric.infDist (f₁ : Y) (R₀ : Set Y) := hf₀_min hf₁_mem
        have h2 : Metric.infDist (f₁ : Y) (R₀ : Set Y) ≤
            ‖(f₁ : Y) - (-((‖f‖⁻¹ : ℝ) : 𝕜)) • r‖ := by
          have hr' : (-((‖f‖⁻¹ : ℝ) : 𝕜)) • r ∈ (R₀ : Set Y) :=
            R₀.smul_mem (-((‖f‖⁻¹ : ℝ) : 𝕜)) hr
          simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hr'
        have h3 : ‖(f₁ : Y) - (-((‖f‖⁻¹ : ℝ) : 𝕜)) • r‖ =
            ‖f‖⁻¹ * ‖r + f‖ := by
          have heq : (f₁ : Y) - (-((‖f‖⁻¹ : ℝ) : 𝕜)) • r =
              ((‖f‖⁻¹ : ℝ) : 𝕜) • (r + f) := by
            change ((‖f‖⁻¹ : ℝ) : 𝕜) • f - (-((‖f‖⁻¹ : ℝ) : 𝕜)) • r = _
            rw [neg_smul, sub_neg_eq_add, smul_add, add_comm]
          rw [heq, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hf_pos)]
        rw [h3] at h2
        have h4 : η ≤ ‖f‖⁻¹ * ‖r + f‖ := h1.trans h2
        calc
          η * ‖f‖ ≤ (‖f‖⁻¹ * ‖r + f‖) * ‖f‖ :=
            mul_le_mul_of_nonneg_right h4 hf_pos.le
          _ = ‖r + f‖ := by field_simp [hf_pos.ne']
      have hsep_r : ∀ r ∈ R₀, ∀ f ∈ F, ‖r‖ ≤ (1 + η⁻¹) * ‖r + f‖ := by
        intro r hr f hf
        have hf_le : ‖f‖ ≤ η⁻¹ * ‖r + f‖ := by
          have h1 := hsep r hr f hf
          calc
            ‖f‖ = η⁻¹ * (η * ‖f‖) := by
              rw [← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul]
            _ ≤ η⁻¹ * ‖r + f‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hη_pos.le)
        have htri : ‖r‖ ≤ ‖r + f‖ + ‖f‖ := by
          have : r = (r + f) - f := by abel
          conv_lhs => rw [this]
          exact norm_sub_le _ _
        linarith
      -- Pick s ∈ S close to t₀ so ‖T s - T t₀‖ < c / (2 * (1 + η⁻¹))
      set ε : ℝ := c / (2 * (1 + η⁻¹))
      have hε_pos : 0 < ε := by positivity
      have hopen : IsOpen {s : ℝ | ‖T s - T t₀‖ < ε} :=
        isOpen_lt (continuous_norm.comp (hT_cont.sub continuous_const)) continuous_const
      have ht₀_in : t₀ ∈ {s : ℝ | ‖T s - T t₀‖ < ε} := by simp [hε_pos]
      obtain ⟨s, hs_near, hs_S⟩ := mem_closure_iff.mp ht₀ _ hopen ht₀_in
      -- Show (T s)(W₀) ∩ F = ⊥ and T s is injective on W₀
      have hTs_W₀F : ∀ w : W₀, ∀ f ∈ F, T s w.1 + f = 0 → w = 0 ∧ f = 0 := by
        intro w f hf hsum
        have h1 : c * ‖w.1‖ ≤ (1 + η⁻¹) * ‖T t₀ w.1 + f‖ :=
          (hbd w).trans (hsep_r (T t₀ w.1) ⟨w.1, rfl⟩ f hf)
        have h2 : ‖T t₀ w.1 + f‖ = ‖(T t₀ - T s) w.1‖ := by
          have heq : T t₀ w.1 + f = (T t₀ - T s) w.1 := by
            change T t₀ w.1 + f = T t₀ w.1 - T s w.1
            rw [eq_neg_of_add_eq_zero_right hsum, sub_eq_add_neg]
          rw [heq]
        have h3 : ‖(T t₀ - T s) w.1‖ ≤ ‖T s - T t₀‖ * ‖w.1‖ := by
          have hnorm : ‖T t₀ - T s‖ = ‖T s - T t₀‖ := norm_sub_rev _ _
          simpa only [hnorm] using (T t₀ - T s).le_opNorm w.1
        have hw0 : w = 0 := by
          by_contra hne
          have hw_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr fun h ↦ hne (Subtype.ext h)
          have hlt : (1 + η⁻¹) * ‖T s - T t₀‖ < c := by
            have h1' : (1 + η⁻¹) * ‖T s - T t₀‖ < (1 + η⁻¹) * ε :=
              mul_lt_mul_of_pos_left hs_near (by positivity)
            have h2' : (1 + η⁻¹) * ε = c / 2 := by
              dsimp only [ε]; field_simp [(show (0 : ℝ) < 1 + η⁻¹ by positivity).ne']
            linarith
          have h4 : c * ‖w.1‖ ≤ (1 + η⁻¹) * ‖T s - T t₀‖ * ‖w.1‖ := by
            calc
              c * ‖w.1‖ ≤ (1 + η⁻¹) * ‖T t₀ w.1 + f‖ := h1
              _ = (1 + η⁻¹) * ‖(T t₀ - T s) w.1‖ := by rw [h2]
              _ ≤ (1 + η⁻¹) * (‖T s - T t₀‖ * ‖w.1‖) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
              _ = (1 + η⁻¹) * ‖T s - T t₀‖ * ‖w.1‖ := by ring
          nlinarith
        refine ⟨hw0, ?_⟩
        rw [hw0, Submodule.coe_zero, map_zero, zero_add] at hsum
        exact hsum
      -- Dimension comparison using (T s).index = 0 to get k = finrank K₀ + 1 ≤ finrank K₀
      let W_s : Submodule 𝕜 Y := W₀.map (T s).toLinearMap
      let R_s : Submodule 𝕜 Y := (T s).range
      let K_s : Submodule 𝕜 Y := (T s).ker
      have hWs_le_Rs : W_s ≤ R_s := by
        rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
      have hWs_disj_F : Disjoint W_s F := by
        rw [Submodule.disjoint_def]
        rintro y ⟨w, hw, rfl⟩ hyF
        have h := hTs_W₀F ⟨w, hw⟩ (-T s w) (F.neg_mem hyF) (add_neg_cancel _)
        have hw0 : w = 0 := congrArg Subtype.val h.1
        rw [hw0, map_zero]
      have hKs_disj_W₀ : Disjoint K_s W₀ := by
        rw [Submodule.disjoint_def]
        intro w hwK hwW
        have h := hTs_W₀F ⟨w, hwW⟩ 0 F.zero_mem
          (by change T s w + 0 = 0; rw [show T s w = 0 from hwK, add_zero])
        exact congrArg Subtype.val h.1
      have : FiniteDimensional 𝕜 K_s := hs_S.1.finite_ker
      have : FiniteDimensional 𝕜 (Y ⧸ R_s) := hs_S.1.finite_coker
      -- Surjective map ψ : K₀ →ₗ[𝕜] (R_s.map W_s.mkQ)
      let Q_R : Submodule 𝕜 (Y ⧸ W_s) := R_s.map W_s.mkQ
      let ψ : K₀ →ₗ[𝕜] Q_R :=
        LinearMap.codRestrict Q_R (W_s.mkQ.comp ((T s).toLinearMap.comp K₀.subtype))
          fun x ↦ ⟨T s x.1, ⟨x.1, rfl⟩, rfl⟩
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨_, ⟨y, ⟨x, rfl⟩, rfl⟩⟩
        have hx : x ∈ K₀ ⊔ W₀ := by rw [hKW₀.isCompl.sup_eq_top]; trivial
        obtain ⟨k₀, hk₀, w₀, hw₀, rfl⟩ := Submodule.mem_sup.mp hx
        refine ⟨⟨k₀, hk₀⟩, Subtype.ext ?_⟩
        have hw0 : W_s.mkQ (T s w₀) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨w₀, hw₀, rfl⟩
        change W_s.mkQ (T s k₀) = W_s.mkQ (T s (k₀ + w₀))
        rw [map_add, map_add, hw0, add_zero]
      have : FiniteDimensional 𝕜 Q_R := Module.Finite.of_surjective ψ hψ_surj
      -- Embed K_s into ker ψ via projection K₀.projectionOnto W₀
      let projK₀ : Y →ₗ[𝕜] K₀ := K₀.projectionOnto W₀ hKW₀.isCompl
      have hproj_ker : ∀ x : K_s, projK₀ x.1 ∈ LinearMap.ker ψ := fun x ↦ by
        change ψ (projK₀ x.1) = 0
        apply Subtype.ext
        change W_s.mkQ (T s (projK₀ x.1).1) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have hx_sum : (projK₀ x.1).1 +
            (W₀.projectionOnto K₀ hKW₀.isCompl.symm x.1).1 = x.1 := by
          have := Submodule.projection_add_projection_eq_self hKW₀.isCompl x.1
          exact this
        have hT_eq : T s (projK₀ x.1).1 =
            T s (-(W₀.projectionOnto K₀ hKW₀.isCompl.symm x.1).1) := by
          have h0 : T s x.1 = 0 := x.2
          rw [← hx_sum, map_add] at h0
          rw [map_neg]
          exact eq_neg_of_add_eq_zero_left h0
        rw [hT_eq]
        exact ⟨-(W₀.projectionOnto K₀ hKW₀.isCompl.symm x.1).1,
          W₀.neg_mem (W₀.projectionOnto K₀ hKW₀.isCompl.symm x.1).2, rfl⟩
      let ιK : K_s →ₗ[𝕜] LinearMap.ker ψ :=
        LinearMap.codRestrict (LinearMap.ker ψ) (projK₀.comp K_s.subtype) hproj_ker
      have hιK_inj : Function.Injective ιK := fun x₁ x₂ h ↦ by
        have hp0 : projK₀ (x₁.1 - x₂.1) = 0 := by
          rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val h)
        have hW : x₁.1 - x₂.1 ∈ W₀ := by
          have := Submodule.projection_add_projection_eq_self hKW₀.isCompl (x₁.1 - x₂.1)
          have h0 : (projK₀ (x₁.1 - x₂.1)).1 = 0 := congrArg Subtype.val hp0
          change (projK₀ (x₁.1 - x₂.1)).1 +
            (W₀.projectionOnto K₀ hKW₀.isCompl.symm (x₁.1 - x₂.1)).1 =
              x₁.1 - x₂.1 at this
          rw [h0, zero_add] at this
          rw [← this]
          exact (W₀.projectionOnto K₀ hKW₀.isCompl.symm (x₁.1 - x₂.1)).2
        have hK : x₁.1 - x₂.1 ∈ K_s := K_s.sub_mem x₁.2 x₂.2
        exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp hKs_disj_W₀ _ hK hW))
      have hfin_K : Module.finrank 𝕜 K_s ≤ Module.finrank 𝕜 (LinearMap.ker ψ) :=
        LinearMap.finrank_le_finrank_of_injective hιK_inj
      have hrn : Module.finrank 𝕜 Q_R + Module.finrank 𝕜 (LinearMap.ker ψ) =
          Module.finrank 𝕜 K₀ := by
        have h1 := LinearMap.finrank_range_add_finrank_ker ψ
        rwa [LinearMap.range_eq_top.mpr hψ_surj, finrank_top] at h1
      -- Third isomorphism theorem: (Y ⧸ W_s) ⧸ Q_R ≃ₗ[𝕜] Y ⧸ R_s
      let eQuot : ((Y ⧸ W_s) ⧸ Q_R) ≃ₗ[𝕜] (Y ⧸ R_s) :=
        Submodule.quotientQuotientEquivQuotient W_s R_s hWs_le_Rs
      have : FiniteDimensional 𝕜 ((Y ⧸ W_s) ⧸ Q_R) := Module.Finite.equiv eQuot.symm
      have : FiniteDimensional 𝕜 (Y ⧸ W_s) :=
        Module.Finite.of_submodule_quotient Q_R
      have hquot_add : Module.finrank 𝕜 (Y ⧸ R_s) + Module.finrank 𝕜 Q_R =
          Module.finrank 𝕜 (Y ⧸ W_s) := by
        have h1 := Q_R.finrank_quotient_add_finrank
        rwa [eQuot.finrank_eq] at h1
      have hidx0 : Module.finrank 𝕜 K_s = Module.finrank 𝕜 (Y ⧸ R_s) := by
        have h1 :
            (Module.finrank 𝕜 K_s : ℤ) - (Module.finrank 𝕜 (Y ⧸ R_s) : ℤ) = 0 := by
          simpa [K_s, R_s, LinearMap.index_eq_finrank_sub] using hs_S.2
        omega
      -- Embed F injectively into Y ⧸ W_s
      let ιF : F →ₗ[𝕜] Y ⧸ W_s := W_s.mkQ.comp F.subtype
      have hιF_inj : Function.Injective ιF := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro f hf
        have hmem : f.1 ∈ W_s := by
          rw [← Submodule.Quotient.mk_eq_zero]
          exact hf
        exact Subtype.ext (Submodule.disjoint_def.mp hWs_disj_F f.1 hmem f.2)
      have hF_le : Module.finrank 𝕜 F ≤ Module.finrank 𝕜 (Y ⧸ W_s) :=
        LinearMap.finrank_le_finrank_of_injective hιF_inj
      omega
    -- Once T t₀ is Fredholm, index local constancy forces (T t₀).index = 0
    have hev : ∀ᶠ s in 𝓝 t₀, (T s).index = (T t₀).index :=
      hT_cont.continuousAt.eventually hT₀_fred.eventually_nhds_index_eq
    obtain ⟨U₀, hU₀_sub, hU₀_open, ht₀_U₀⟩ := mem_nhds_iff.mp hev
    obtain ⟨s, hs_U₀, hs_S⟩ := mem_closure_iff.mp ht₀ U₀ hU₀_open ht₀_U₀
    exact ⟨hT₀_fred, (hU₀_sub hs_U₀).symm.trans hs_S.2⟩
  -- Connectedness of ℝ gives S = Set.univ, so 1 ∈ S
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, h0_mem⟩
  have h1_mem : (1 : ℝ) ∈ S := by rw [hS_univ]; trivial
  simpa [S, T] using h1_mem

/-! ### Section 3: Continuous Right Inverse from Fredholm Composition -/

/-- If `T : Z_B →L[𝕜] Y` and `S : Y →L[𝕜] Z_B` have Fredholm composition `T ∘L S` on a
Banach space `Y`, then `T.range` admits a closed finite-dimensional topological complement
`F_Y` in `Y` and a continuous linear right inverse `R₀ : T.range →L[𝕜] Z_B` satisfying
`T (R₀ y) = y`. -/
theorem exists_rightInverse_of_isFredholm_comp
    {𝕜 Z_B Y : Type*} [RCLike 𝕜]
    [AddCommGroup Z_B] [Module 𝕜 Z_B] [TopologicalSpace Z_B]
    [IsTopologicalAddGroup Z_B] [ContinuousSMul 𝕜 Z_B]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : Z_B →L[𝕜] Y) (S : Y →L[𝕜] Z_B)
    (hF : (T.comp S).IsFredholm) :
    ∃ (F_Y : Submodule 𝕜 Y) (_ : T.range.IsTopCompl F_Y)
      (R₀ : T.range →L[𝕜] Z_B),
      FiniteDimensional 𝕜 F_Y ∧ ∀ y : T.range, T (R₀ y) = y := by
  classical
  let A : Y →L[𝕜] Y := T.comp S
  obtain ⟨pkg⟩ := hF.nonempty_fredholmPackage
  have hAR_le : A.range ≤ T.range := by
    rintro _ ⟨y, rfl⟩; exact ⟨S y, rfl⟩
  have hTR_cofg : T.range.CoFG := hF.finite_coker.of_le hAR_le
  -- Decompose T.range = A.range ⊕ G where G = T.range ⊓ pkg.decCodom.X₀ is finite-dimensional
  let G : Submodule 𝕜 Y := T.range ⊓ pkg.decCodom.X₀
  have : FiniteDimensional 𝕜 pkg.decCodom.X₀ := pkg.decCodom.finite_X₀
  have hG_fin : FiniteDimensional 𝕜 G :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_right : G ≤ pkg.decCodom.X₀))
      (Submodule.inclusion_injective _)
  -- T.range is closed as the preimage of the finite-dimensional subspace G under q₀
  let q₀ : Y →L[𝕜] Y :=
    ContinuousLinearMap.id 𝕜 Y - pkg.decCodom.X₁.subtypeL.comp pkg.decCodom.proj
  have hq₀_memX₀ : ∀ y : Y, q₀ y ∈ pkg.decCodom.X₀ := fun y ↦ by
    have hdec := Submodule.projection_add_projection_eq_self pkg.decCodom.isTopCompl.isCompl y
    have hsub : q₀ y =
        (pkg.decCodom.X₀.projectionOnto pkg.decCodom.X₁
          pkg.decCodom.isTopCompl.isCompl.symm y : Y) := by
      change y - (pkg.decCodom.X₁.projectionOnto pkg.decCodom.X₀
        pkg.decCodom.isTopCompl.isCompl y : Y) = _
      exact (eq_sub_of_add_eq' hdec).symm
    rw [hsub]
    exact (pkg.decCodom.X₀.projectionOnto pkg.decCodom.X₁
      pkg.decCodom.isTopCompl.isCompl.symm y).2
  have hTR_closed : IsClosed (T.range : Set Y) := by
    have hG_closed : IsClosed (G : Set Y) := G.isClosed_of_finiteDimensional
    have hpre : (T.range : Set Y) = q₀ ⁻¹' (G : Set Y) := by
      ext y
      have hproj_mem : (pkg.decCodom.proj y : Y) ∈ T.range := by
        have hm : (pkg.decCodom.proj y : Y) ∈ A.range := by
          rw [pkg.range_eq]; exact (pkg.decCodom.proj y).2
        exact hAR_le hm
      constructor
      · intro hy
        exact ⟨T.range.sub_mem hy hproj_mem, hq₀_memX₀ y⟩
      · intro hy
        have hdecomp : y = q₀ y + (pkg.decCodom.proj y : Y) := by
          change y = (y - (pkg.decCodom.proj y : Y)) + (pkg.decCodom.proj y : Y)
          abel
        rw [hdecomp]
        exact T.range.add_mem hy.1 hproj_mem
    rw [hpre]
    exact hG_closed.preimage q₀.continuous
  have : T.range.CoFG := hTR_cofg
  have hTR_compl : T.range.ClosedComplemented :=
    Submodule.ClosedComplemented.of_finiteDimensional_quotient hTR_closed
  obtain ⟨F_Y, hRF⟩ := hTR_compl.exists_isTopCompl
  have hFY_fin : FiniteDimensional 𝕜 F_Y :=
    .of_fg (hTR_cofg.fg_of_isCompl hRF.isCompl)
  -- Right inverse on A.range = pkg.decCodom.X₁
  let R_A : pkg.decCodom.X₁ →L[𝕜] Z_B :=
    S.comp (pkg.decDom.X₁.subtypeL.comp pkg.equiv.symm.toContinuousLinearMap)
  have hRA_right : ∀ y : pkg.decCodom.X₁, T (R_A y) = (y : Y) := fun y ↦ by
    change (T.comp S) (pkg.decDom.X₁.subtypeL (pkg.equiv.symm y)) = (y : Y)
    have h1 := congrArg (fun f : Y →L[𝕜] Y ↦ f (pkg.decDom.X₁.subtypeL (pkg.equiv.symm y)))
      pkg.eq_equiv
    change A (pkg.decDom.X₁.subtypeL (pkg.equiv.symm y)) = (y : Y)
    rw [h1]
    simp [FredholmDecomposition.proj]
  -- Right inverse on finite-dimensional G
  let bG := Module.finBasis 𝕜 G
  have hlift : ∀ i : Fin (Module.finrank 𝕜 G), ∃ z : Z_B, T z = (bG i : Y) := fun i ↦
    (bG i).2.1
  choose zG hzG using hlift
  let L_G_lin : G →ₗ[𝕜] Z_B :=
    ∑ i : Fin (Module.finrank 𝕜 G),
      (LinearMap.proj i ∘ₗ bG.equivFun.toLinearMap).smulRight (zG i)
  let L_G : G →L[𝕜] Z_B := ⟨L_G_lin, L_G_lin.continuous_of_finiteDimensional⟩
  have hLG_right : ∀ g : G, T (L_G g) = (g : Y) := fun g ↦ by
    have hLG_val : L_G g = ∑ i : Fin (Module.finrank 𝕜 G), bG.repr g i • zG i := by
      simp [L_G, L_G_lin]
    rw [hLG_val, map_sum]
    have h1 : (∑ i : Fin (Module.finrank 𝕜 G), T (bG.repr g i • zG i)) =
        ∑ i, bG.repr g i • (bG i : Y) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hzG i]
    rw [h1]
    have h2 : (∑ i : Fin (Module.finrank 𝕜 G), bG.repr g i • (bG i : Y)) =
        ((∑ i, bG.repr g i • bG i : G) : Y) := by
      rw [Submodule.coe_sum]; rfl
    rw [h2, bG.sum_repr g]
  -- Combine via pkg.decCodom.proj and complementary projection into G
  let p₁ : T.range →L[𝕜] pkg.decCodom.X₁ := pkg.decCodom.proj.comp T.range.subtypeL
  let p₀_Y : T.range →L[𝕜] Y := T.range.subtypeL - pkg.decCodom.X₁.subtypeL.comp p₁
  have hp₀_mem : ∀ y : T.range, p₀_Y y ∈ G := fun y ↦ by
    have h1 : pkg.decCodom.X₁.subtypeL (p₁ y) ∈ T.range := by
      have hm : (p₁ y : Y) ∈ A.range := by rw [pkg.range_eq]; exact (p₁ y).2
      exact hAR_le hm
    exact ⟨T.range.sub_mem y.2 h1, hq₀_memX₀ y.1⟩
  let p₀ : T.range →L[𝕜] G := p₀_Y.codRestrict G hp₀_mem
  let R₀ : T.range →L[𝕜] Z_B := R_A.comp p₁ + L_G.comp p₀
  refine ⟨F_Y, hRF, R₀, hFY_fin, fun y ↦ ?_⟩
  change T (R_A (p₁ y) + L_G (p₀ y)) = (y : Y)
  rw [map_add, hRA_right, hLG_right]
  change (p₁ y : Y) + (y.1 - (p₁ y : Y)) = y.1
  abel


end

end PolydiscHardyFredholm
