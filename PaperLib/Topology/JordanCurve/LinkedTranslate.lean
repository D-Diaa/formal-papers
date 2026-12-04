module

public import PaperLib.Topology.JordanCurve.ArcCrossing
public import PaperLib.Topology.JordanCurve.Enclosure
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Topology.ConnectedComponents

/-!
# Jordan-Disc Neighborhoods, Continuum Crossing, and Stable Linked Translates

This module develops three foundational tools for full planar continua (`X ⊆ ℂ` compact, connected,
with connected complement `Xᶜ`):

1. **Jordan-disc neighborhoods (`TauCeti.exists_isJordanCurve_subset_of_isOpen`)**: every full
   planar continuum `X ⊆ ℂ` admits arbitrarily tight enclosing Jordan curves `J` with
   `X ⊆ jordanInside J` and `filledHull J ⊆ U` for any open neighborhood `U ⊇ X` (and hence
   `filledHull J ⊆ Metric.thickening ε X` for every `ε > 0`).
2. **Alternating-endpoints continuum crossing
   (`TauCeti.IsJordanCurve.inter_nonempty_of_curveSeparates_of_subset_filledHull`)**: if four
   points `a, b, c, d` alternate on a planar Jordan curve `J` (`CurveSeparates J a b c d`), then
   any two compact connected subsets `K₁, K₂ ⊆ filledHull J` joining `a` to `b` and `c` to `d`
   intersect.
3. **Stable linked translates of nonconvex full planar continua
   (`TauCeti.exists_stable_linked_jordan_enclosure`, `TauCeti.exists_stable_linked_translate`,
   `TauCeti.exists_stable_linked_translate_hausdorffEDist`)**: every nonconvex full planar
   continuum `X ⊆ ℂ` admits a nonzero translation vector `t₀` that stably links `X` to its
   translate: for all compact connected `Y` sufficiently close to `X` (in two-sided thickening or
   Hausdorff distance) and all `t` sufficiently close to `t₀`, `Y` intersects `Y + t`.

## Main declarations

* `TauCeti.exists_isJordanCurve_subset_of_isOpen`,
  `TauCeti.exists_isJordanCurve_subset_thickening_of_isCompact_isConnected`,
  `TauCeti.exists_isJordanCurve_cthickening_subset_thickening`.
* `TauCeti.IsJordanCurve.inter_nonempty_of_curveSeparates_of_subset_filledHull`.
* `TauCeti.exists_stable_linked_jordan_enclosure`,
  `TauCeti.exists_stable_linked_translate`,
  `TauCeti.exists_stable_linked_translate_hausdorffEDist`.
* `TauCeti.exists_nonconvex_full_planar_continuum`.
-/

public section

namespace TauCeti

open Bornology Complex Function Metric Set Topology
open scoped ENNReal

/-! ### 1. Jordan-disc neighborhoods of full planar continua -/

private lemma isClosed_setOf_ne_and_inv_sub_mem {K : Set ℂ} (hK : IsClosed K)
    (hKb : IsBounded K) (z₀ : ℂ) :
    IsClosed {z : ℂ | z ≠ z₀ ∧ (z - z₀)⁻¹ ∈ K} := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hKb
  set M' := max M 1
  have hne : ∀ z : ℂ, M'⁻¹ ≤ ‖z - z₀‖ → z ≠ z₀ := fun z hz h0 ↦ by
    rw [h0, sub_self, norm_zero] at hz
    exact not_le.mpr (inv_pos.mpr (lt_of_lt_of_le one_pos (le_max_right _ _))) hz
  have heq : {z : ℂ | z ≠ z₀ ∧ (z - z₀)⁻¹ ∈ K} =
      {z : ℂ | M'⁻¹ ≤ ‖z - z₀‖} ∩ (fun z : ℂ ↦ (z - z₀)⁻¹) ⁻¹' K := by
    ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    refine ⟨fun ⟨hz, hzK⟩ ↦ ⟨?_, hzK⟩, fun ⟨hz, hzK⟩ ↦ ⟨hne z hz, hzK⟩⟩
    have hle : ‖z - z₀‖⁻¹ ≤ M' := by rw [← norm_inv]; exact (hM _ hzK).trans (le_max_left _ _)
    simpa [inv_inv] using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hz))) hle
  exact heq ▸ ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
    sub_ne_zero.mpr (hne z hz)).preimage_isClosed_of_isClosed
    (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))) hK

private lemma isSimplyConnected_inverted_compl {X : Set ℂ} {z₀ : ℂ}
    (hXc : IsCompact X) (hXconn : IsConnected X) (hXfull : IsConnected Xᶜ) (hz₀ : z₀ ∈ X) :
    IsSimplyConnected (insert 0 ((fun z : ℂ ↦ (z - z₀)⁻¹) '' Xᶜ)) := by
  classical
  set ι : ℂ → ℂ := fun z ↦ (z - z₀)⁻¹; set ι_inv : ℂ → ℂ := fun w ↦ z₀ + w⁻¹
  set Ω : Set ℂ := insert 0 (ι '' Xᶜ)
  have hinv₁ : ∀ z, ι_inv (ι z) = z := fun z ↦ by simp [ι, ι_inv]
  have hinv₂ : ∀ w, ι (ι_inv w) = w := fun w ↦ by simp [ι, ι_inv]
  have hι_inj : Injective ι := inv_injective.comp (sub_left_injective (b := z₀))
  have hXc_unbdd : ¬ IsBounded Xᶜ := fun hb ↦
    NormedSpace.unbounded_univ ℝ ℂ (union_compl_self X ▸ hXc.isBounded.union hb)
  have hΩ_open : IsOpen Ω :=
    isOpen_insert_zero_image_inv_sub hXc.isClosed.isOpen_compl (by simpa using hXc.isBounded)
  have hΩ_conn : IsConnected Ω := ⟨⟨0, mem_insert 0 _⟩,
    (hXfull.isPreconnected.image ι ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦
      hz (by have h : z = z₀ := sub_eq_zero.mp h0; exact h ▸ hz₀))).subset_closure
      (subset_insert 0 _) ((closure_image_inv_sub hXc_unbdd).symm ▸
        insert_subset_insert (image_mono subset_closure))⟩
  refine isSimplyConnected_of_filledHull_subset hΩ_open hΩ_conn fun w hw ↦ by_contra fun hwΩ ↦ ?_
  obtain ⟨V, hVo, hCV, hVc, hVfr⟩ :=
    hΩ_open.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier
      (Metric.isCompact_of_isClosed_isBounded hΩ_open.isClosed_compl.connectedComponentIn
        (mem_filledHull_iff.mp hw))
  have h0_notMem : ∀ u ∈ Ωᶜ, u ≠ 0 := fun u hu h0 ↦ hu (h0 ▸ mem_insert 0 _)
  set A' : Set ℂ := ι_inv '' (Ωᶜ ∩ closure V)
  have hA'_closed : IsClosed A' := ((hVc.inter_left hΩ_open.isClosed_compl).image_of_continuousOn
    (continuousOn_const.add (continuousOn_inv₀.mono fun u hu ↦ h0_notMem u hu.1))).isClosed
  set U₁ : Set ℂ := {z : ℂ | z ≠ z₀} ∩ ι ⁻¹' V
  have hU₁_open : IsOpen U₁ := ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
    sub_ne_zero.mpr hz).isOpen_inter_preimage isOpen_ne hVo
  have hΩc_mem : ∀ u ∈ Ωᶜ, ι_inv u ∈ X ∧ ι_inv u ≠ z₀ := fun u hu ↦
    ⟨by_contra fun hX ↦ hu (mem_insert_of_mem 0 ⟨ι_inv u, hX, hinv₂ u⟩), fun h0 ↦
      h0_notMem u hu (inv_eq_zero.mp (by simpa [ι_inv] using h0))⟩
  have hXU₁ : X ∩ U₁ = A' := by
    ext z; simp only [mem_inter_iff, U₁, mem_ofPred_eq, mem_preimage, A', mem_image]
    refine ⟨fun ⟨hzX, hzne, hzV⟩ ↦ ⟨ι z, ⟨fun hmem ↦ ?_, subset_closure hzV⟩, hinv₁ z⟩, ?_⟩
    · rcases mem_insert_iff.mp hmem with h0 | ⟨y, hy, hyz⟩
      · exact hzne (sub_eq_zero.mp (inv_eq_zero.mp h0))
      · exact hy (hι_inj hyz ▸ hzX)
    · rintro ⟨u, ⟨huΩ, hucl⟩, rfl⟩
      have hcl : closure V = V ∪ frontier V := by
        rw [frontier, hVo.interior_eq, union_sdiff_cancel subset_closure]
      have huV : u ∈ V := (hcl ▸ hucl).resolve_right fun hfr ↦ disjoint_left.mp hVfr hfr huΩ
      exact ⟨(hΩc_mem u huΩ).1, (hΩc_mem u huΩ).2, by rwa [hinv₂ u]⟩
  obtain ⟨z, hzX, hzU₁, hzU₂⟩ := hXconn.isPreconnected U₁ A'ᶜ hU₁_open hA'_closed.isOpen_compl
    (fun z _ ↦ if hA : z ∈ A' then Or.inl (hXU₁ ▸ hA).2 else Or.inr hA)
    (hXU₁ ▸ ⟨ι_inv w, w, ⟨hwΩ, subset_closure (hCV (mem_connectedComponentIn hwΩ))⟩, rfl⟩)
    ⟨z₀, hz₀, fun ⟨u, ⟨huΩ, _⟩, hu0⟩ ↦ (hΩc_mem u huΩ).2 hu0⟩
  exact hzU₂ (hXU₁ ▸ ⟨hzX, hzU₁⟩)

private lemma exists_isJordanCurve_subset_of_isOpen_nontrivial {X U : Set ℂ} {z₀ z₁ : ℂ}
    (hXc : IsCompact X) (hXconn : IsConnected X) (hXfull : IsConnected Xᶜ)
    (hUo : IsOpen U) (hXU : X ⊆ U) (hz₀ : z₀ ∈ X) (hz₁ : z₁ ∈ X) (hz₁₀ : z₁ ≠ z₀) :
    ∃ J : Set ℂ, IsJordanCurve J ∧ X ⊆ jordanInside J ∧ filledHull J ⊆ U := by
  set ι : ℂ → ℂ := fun z ↦ (z - z₀)⁻¹; set ι_inv : ℂ → ℂ := fun w ↦ z₀ + w⁻¹
  set Ω : Set ℂ := insert 0 (ι '' Xᶜ)
  have hinv₁ : ∀ z, ι_inv (ι z) = z := fun z ↦ by simp [ι, ι_inv]
  have hinv₂ : ∀ w, ι (ι_inv w) = w := fun w ↦ by simp [ι, ι_inv]
  have hι_inj : Injective ι := inv_injective.comp (sub_left_injective (b := z₀))
  have hι_inv_inj : Injective ι_inv := (add_right_injective z₀).comp inv_injective
  have hΩ_open : IsOpen Ω :=
    isOpen_insert_zero_image_inv_sub hXc.isClosed.isOpen_compl (by simpa using hXc.isBounded)
  have hΩ_ne : Ω ≠ univ := fun huniv ↦ by
    rcases mem_insert_iff.mp (huniv ▸ mem_univ (ι z₁)) with h0 | ⟨y, hy, hyz⟩
    · exact hz₁₀ (sub_eq_zero.mp (inv_eq_zero.mp h0))
    · exact hy (hι_inj hyz ▸ hz₁)
  obtain ⟨φ, hφ⟩ := exists_isNormalizedRiemannMapOn hΩ_open
    (isSimplyConnected_inverted_compl hXc hXconn hXfull hz₀) hΩ_ne (mem_insert 0 _)
  set ψ : ℂ → ℂ := Function.invFunOn φ Ω
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    hφ.image_eq ▸ DifferentiableOn.invFunOn hφ.differentiableOn hΩ_open hφ.injOn
  have hψ_left : LeftInvOn ψ φ Ω := hφ.injOn.leftInvOn_invFunOn
  have hψ_right : RightInvOn ψ φ (ball 0 1) := hφ.surjOn.rightInvOn_invFunOn
  have hψ_bij : BijOn ψ (ball 0 1) Ω :=
    ⟨hφ.surjOn.mapsTo_invFunOn, hψ_right.injOn, hψ_left.surjOn hφ.mapsTo⟩
  have hψ0 : ψ 0 = 0 := calc ψ 0 = ψ (φ 0) := by rw [hφ.map_base]
    _ = 0 := hψ_left (mem_insert 0 _)
  set K_U : Set ℂ := insert 0 (ι '' Uᶜ)
  have hKU_sub : K_U ⊆ Ω := insert_subset_insert (image_mono (compl_subset_compl.mpr hXU))
  have hKU_comp : IsCompact K_U := by
    have hcl : IsClosed K_U := by
      rw [← closure_eq_iff_isClosed, closure_insert_zero_image_inv_sub,
        hUo.isClosed_compl.closure_eq]
    have hnot : z₀ ∉ closure Uᶜ := by
      rw [hUo.isClosed_compl.closure_eq, mem_compl_iff, not_not]; exact hXU hz₀
    exact Metric.isCompact_of_isClosed_isBounded hcl ((isBounded_image_inv_sub hnot).insert 0)
  obtain ⟨_, ⟨w_m, hw_m, rfl⟩, hmax⟩ :=
    (hKU_comp.image_of_continuousOn (hφ.differentiableOn.continuousOn.mono hKU_sub)).exists_isMaxOn
      ⟨φ 0, mem_image_of_mem φ (mem_insert 0 _)⟩ continuous_norm.continuousOn
  have hM_lt : ‖φ w_m‖ < 1 := mem_ball_zero_iff.mp (hφ.mapsTo (hKU_sub hw_m))
  let r : ℝ := (‖φ w_m‖ + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg (φ w_m)]
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hφKU_ball : φ '' K_U ⊆ ball 0 r := fun u hu ↦
    mem_ball_zero_iff.mpr (by dsimp only [r]; linarith [show ‖u‖ ≤ ‖φ w_m‖ from hmax hu])
  have hSr_sub : sphere (0 : ℂ) r ⊆ ball 0 1 :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
  have hBr_sub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1.le
  have hCBr_sub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hψ_ne0 : ∀ u ∈ ball (0 : ℂ) 1 \ {0}, ψ u ≠ 0 := fun u hu h0 ↦
    hu.2 (by rw [← hψ_right hu.1, h0, hφ.map_base]; rfl)
  set J : Set ℂ := (ι_inv ∘ ψ) '' sphere (0 : ℂ) r
  set W : Set ℂ := (ι_inv ∘ ψ) '' (ball (0 : ℂ) r \ {0})
  have hcont_ιψ {S : Set ℂ} (hS : S ⊆ ball (0 : ℂ) 1 \ {0}) : ContinuousOn (ι_inv ∘ ψ) S :=
    (continuousOn_const.add (continuousOn_inv₀.mono fun w hw ↦ by
      obtain ⟨u, hu, rfl⟩ := hw; exact hψ_ne0 u (hS hu))).comp
      (hψ_diff.continuousOn.mono (hS.trans sdiff_subset)) (mapsTo_image ψ _)
  have hJ : IsJordanCurve J := (isJordanCurve_sphere 0 hr0).image
    (hcont_ιψ fun u hu ↦ ⟨hSr_sub hu, fun h0 ↦ by
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu; linarith⟩)
    (hι_inv_inj.injOn.comp (hψ_bij.injOn.mono hSr_sub) (mapsTo_image ψ _))
  have hW_eq : W = {z : ℂ | z ≠ z₀} ∩ ι ⁻¹' (Ω ∩ φ ⁻¹' ball 0 r) := by
    ext z
    simp only [W, mem_image, comp_apply, mem_sdiff, mem_ball_zero_iff, mem_singleton_iff,
      mem_inter_iff, mem_ofPred_eq, mem_preimage]
    refine ⟨?_, fun ⟨hzne, hιΩ, hφr⟩ ↦ ⟨φ (ι z), ⟨hφr, fun h0 ↦ inv_ne_zero (sub_ne_zero.mpr hzne)
      (by change ι z = 0; rw [← hψ_left hιΩ, h0, hψ0])⟩, by rw [hψ_left hιΩ, hinv₁]⟩⟩
    rintro ⟨u, ⟨hur, hu0⟩, rfl⟩
    have hu1 : u ∈ ball (0 : ℂ) 1 := hBr_sub (mem_ball_zero_iff.mpr hur)
    exact ⟨fun h0 ↦ hψ_ne0 u ⟨hu1, hu0⟩ (inv_eq_zero.mp (by simpa [ι_inv] using h0)),
      by rw [hinv₂]; exact hψ_bij.mapsTo hu1, by rw [hinv₂, hψ_right hu1]; exact hur⟩
  have hW_open : IsOpen W := hW_eq ▸ ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
    sub_ne_zero.mpr hz).isOpen_inter_preimage isOpen_ne
    (hφ.differentiableOn.continuousOn.isOpen_inter_preimage hΩ_open isOpen_ball)
  have hWJ_disj : Disjoint W J := disjoint_left.mpr fun _ ⟨u, ⟨hur, _⟩, hu⟩ ⟨v, hv, hv'⟩ ↦ by
    have heq := hψ_bij.injOn (hBr_sub hur) (hSr_sub hv) (hι_inv_inj (hu.trans hv'.symm))
    rw [heq, mem_ball_zero_iff] at hur; rw [mem_sphere_zero_iff_norm] at hv; linarith
  obtain ⟨ρ, hρ0, hρsub⟩ := Metric.mem_nhds_iff.mp
    ((hφ.differentiableOn.continuousOn.isOpen_inter_preimage hΩ_open isOpen_ball).mem_nhds
      ⟨mem_insert 0 _, by rw [mem_preimage, hφ.map_base]; exact mem_ball_self hr0⟩)
  have hW_unbdd : ¬ IsBounded W := fun hb ↦ by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
    set t : ℝ := min (ρ / 2) (|M| + ‖z₀‖ + 1)⁻¹
    have ht0 : 0 < t := lt_min (half_pos hρ0) (by positivity)
    have hmemW : ι_inv (t : ℂ) ∈ W := hW_eq ▸
      ⟨fun h0 ↦ Complex.ofReal_ne_zero.mpr ht0.ne' (inv_eq_zero.mp (by simpa [ι_inv] using h0)),
        by simpa [hinv₂] using hρsub (mem_ball_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
          exact (min_le_left _ _).trans_lt (half_lt_self hρ0)))⟩
    have h1 : ‖(t : ℂ)⁻¹‖ ≤ ‖z₀ + (t : ℂ)⁻¹‖ + ‖z₀‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (z₀ + (t : ℂ)⁻¹) z₀
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le] at h1
    linarith [hM _ hmemW, (le_inv_comm₀ (by positivity) ht0).mpr (min_le_right _ _), le_abs_self M]
  have hW_out : W ⊆ (filledHull J)ᶜ := fun z hzW hzH ↦ hW_unbdd ((mem_filledHull_iff.mp hzH).subset
    (((isConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) (0 : ℂ)
      hr0).isPreconnected.image _ (hcont_ιψ fun u ⟨h1, h2⟩ ↦ ⟨hBr_sub h1, h2⟩))
      |>.subset_connectedComponentIn hzW (disjoint_left.mp hWJ_disj)))
  have hWJ_eq : W ∪ J = {z : ℂ | z ≠ z₀ ∧ ι z ∈ ψ '' closedBall (0 : ℂ) r} := by
    ext z
    simp only [mem_union, W, J, mem_image, comp_apply, mem_sdiff, mem_singleton_iff, mem_ofPred_eq]
    refine ⟨?_, fun ⟨hzne, u, hu, hψu⟩ ↦ ?_⟩
    · rintro (⟨u, ⟨hur, hu0⟩, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨fun h0 ↦ hψ_ne0 u ⟨hBr_sub hur, hu0⟩ (inv_eq_zero.mp (by simpa [ι_inv] using h0)),
          by rw [hinv₂]; exact ⟨u, ball_subset_closedBall hur, rfl⟩⟩
      · have hu0 : u ≠ 0 := fun h0 ↦ by rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu; linarith
        exact ⟨fun h0 ↦ hψ_ne0 u ⟨hSr_sub hu, hu0⟩ (inv_eq_zero.mp (by simpa [ι_inv] using h0)),
          by rw [hinv₂]; exact ⟨u, sphere_subset_closedBall hu, rfl⟩⟩
    · have hu0 : u ≠ 0 := fun h0 ↦
        inv_ne_zero (sub_ne_zero.mpr hzne) (by change ι z = 0; rw [← hψu, h0, hψ0])
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hu) with heq | hlt
      · exact Or.inr ⟨u, mem_sphere_zero_iff_norm.mpr heq, by rw [hψu, hinv₁]⟩
      · exact Or.inl ⟨u, ⟨mem_ball_zero_iff.mpr hlt, hu0⟩, by rw [hψu, hinv₁]⟩
  have hWJ_closed : IsClosed (W ∪ J) := hWJ_eq ▸
    let hKc := (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      (hψ_diff.continuousOn.mono hCBr_sub)
    isClosed_setOf_ne_and_inv_sub_mem hKc.isClosed hKc.isBounded z₀
  set D : Set ℂ := (W ∪ J)ᶜ
  have hD_bdd : IsBounded D := isBounded_iff_forall_norm_le.mpr ⟨‖z₀‖ + ρ⁻¹, fun z hzD ↦ by
    by_cases hzz : z = z₀
    · subst hzz; linarith [inv_pos.mpr hρ0]
    · have hnotB : ρ ≤ ‖z - z₀‖⁻¹ := by
        rw [← norm_inv]; exact not_lt.mp fun hlt ↦
          hzD (Or.inl (hW_eq ▸ ⟨hzz, hρsub (mem_ball_zero_iff.mpr hlt)⟩))
      have hle : ‖z - z₀‖ ≤ ρ⁻¹ := by simpa [inv_inv] using inv_anti₀ hρ0 hnotB
      calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
        _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + ρ⁻¹ := by linarith⟩
  have hD_fr : frontier D ⊆ J := fun z hz ↦
    (not_not.mp fun h ↦ hz.2 (hWJ_closed.isOpen_compl.interior_eq.symm ▸ h)).resolve_left
      fun hzW ↦ by
        obtain ⟨y, hyW, hyD⟩ := mem_closure_iff.mp hz.1 W hW_open hzW; exact hyD (Or.inl hyW)
  have hX_sub_D : X ⊆ D := fun z hzX hWJ ↦ by
    obtain ⟨hzne, u, hu, hψu⟩ := hWJ_eq ▸ hWJ
    rcases mem_insert_iff.mp (hψu ▸ hψ_bij.mapsTo (hCBr_sub hu)) with h0 | ⟨y, hy, hyz⟩
    · exact hzne (sub_eq_zero.mp (inv_eq_zero.mp h0))
    · exact hy (hι_inj hyz ▸ hzX)
  refine ⟨J, hJ, fun z hzX ↦ mem_jordanInside_iff.mpr
      ⟨subset_filledHull_of_frontier_subset hD_bdd hD_fr (hX_sub_D hzX),
        fun hzJ ↦ hX_sub_D hzX (Or.inr hzJ)⟩,
    fun z hzH ↦ by_contra fun hzU ↦ ?_⟩
  have hιKU : ι z ∈ K_U := mem_insert_of_mem 0 (mem_image_of_mem ι hzU)
  exact hW_out (hW_eq ▸ ⟨fun h0 ↦ hzU (hXU (h0 ▸ hz₀)), hKU_sub hιKU,
    hφKU_ball (mem_image_of_mem φ hιKU)⟩) hzH

/-- **Jordan-disc neighborhood of a full planar continuum inside an open set.**
For any compact connected set `X ⊆ ℂ` with connected complement `Xᶜ` and any open set `U ⊇ X`,
there exists a Jordan curve `J ⊆ ℂ` such that `X ⊆ jordanInside J` and `filledHull J ⊆ U`. -/
theorem exists_isJordanCurve_subset_of_isOpen {X U : Set ℂ}
    (hXc : IsCompact X) (hXconn : IsConnected X) (hXfull : IsConnected Xᶜ)
    (hUo : IsOpen U) (hXU : X ⊆ U) :
    ∃ J : Set ℂ, IsJordanCurve J ∧ X ⊆ jordanInside J ∧ filledHull J ⊆ U := by
  obtain ⟨z₀, hz₀⟩ := hXconn.nonempty
  by_cases hsub : X.Subsingleton
  · obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUo z₀ (hXU hz₀)
    have hr2 : 0 < r / 2 := half_pos hr
    refine ⟨sphere z₀ (r / 2), isJordanCurve_sphere z₀ hr2, ?_, ?_⟩
    · rw [hsub.eq_singleton_of_mem hz₀, jordanInside_sphere z₀ hr2.le, singleton_subset_iff]
      exact mem_ball_self hr2
    · rw [filledHull_sphere z₀ hr2.le]
      exact (closedBall_subset_ball (half_lt_self hr)).trans hrU
  · obtain ⟨z₁, hz₁, hz₁₀⟩ : ∃ z₁ ∈ X, z₁ ≠ z₀ := by
      by_contra! hall; exact hsub fun a ha b hb ↦ (hall a ha).trans (hall b hb).symm
    exact exists_isJordanCurve_subset_of_isOpen_nontrivial hXc hXconn hXfull hUo hXU hz₀ hz₁ hz₁₀

/-- **Jordan-disc neighborhood inside an `ε`-thickening.**
For every full planar continuum `X ⊆ ℂ` and every `ε > 0`, there exists a Jordan curve `J ⊆ ℂ`
with `X ⊆ jordanInside J` and `filledHull J ⊆ Metric.thickening ε X`. -/
theorem exists_isJordanCurve_subset_thickening_of_isCompact_isConnected {X : Set ℂ} {ε : ℝ}
    (hXc : IsCompact X) (hXconn : IsConnected X) (hXfull : IsConnected Xᶜ) (hε : 0 < ε) :
    ∃ J : Set ℂ, IsJordanCurve J ∧ X ⊆ jordanInside J ∧ filledHull J ⊆ Metric.thickening ε X :=
  exists_isJordanCurve_subset_of_isOpen hXc hXconn hXfull isOpen_thickening
    (self_subset_thickening hε X)

/-- **Two-sided thickening Jordan-disc neighborhood.**
For every full planar continuum `X ⊆ ℂ` and every `ε > 0`, there exist a Jordan curve `J ⊆ ℂ` and
`e > 0` such that `Metric.cthickening e X ⊆ jordanInside J` and
`filledHull J ⊆ Metric.thickening ε X`. -/
theorem exists_isJordanCurve_cthickening_subset_thickening {X : Set ℂ} {ε : ℝ}
    (hXc : IsCompact X) (hXconn : IsConnected X) (hXfull : IsConnected Xᶜ) (hε : 0 < ε) :
    ∃ (J : Set ℂ) (e : ℝ), 0 < e ∧ IsJordanCurve J ∧
      Metric.cthickening e X ⊆ jordanInside J ∧ filledHull J ⊆ Metric.thickening ε X := by
  obtain ⟨J, hJ, hXsub, hJsub⟩ :=
    exists_isJordanCurve_subset_thickening_of_isCompact_isConnected hXc hXconn hXfull hε
  obtain ⟨e, he0, hesub⟩ := hXc.exists_cthickening_subset_open hJ.isOpen_jordanInside hXsub
  exact ⟨J, e, he0, hJ, hesub, hJsub⟩

/-! ### 2. Alternating-endpoints crossing for continua inside a Jordan disc -/

private lemma exists_pos_dist_le_of_disjoint_isCompact {A B : Set ℂ}
    (hAc : IsCompact A) (hAne : A.Nonempty) (hBc : IsCompact B) (hBne : B.Nonempty)
    (hdisj : Disjoint A B) :
    ∃ m > 0, ∀ a ∈ A, ∀ b ∈ B, m ≤ dist a b := by
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ :=
    (hAc.prod hBc).exists_isMinOn (hAne.prod hBne)
      (continuous_dist.comp (continuous_fst.prodMk continuous_snd)).continuousOn
  exact ⟨dist a₀ b₀, dist_pos.mpr fun h ↦ disjoint_left.mp hdisj ha₀ (h ▸ hb₀),
    fun a ha b hb ↦ hmin (show (a, b) ∈ A ×ˢ B from ⟨ha, hb⟩)⟩

private lemma joinedIn_inter_thickening_of_convex {C L : Set ℂ} {p q : ℂ} {ε : ℝ}
    (hC : Convex ℝ C) (hLconn : IsConnected L) (hLC : L ⊆ C) (hp : p ∈ L) (hq : q ∈ L)
    (hε : 0 < ε) :
    JoinedIn (C ∩ Metric.thickening ε L) p q := by
  classical
  set U : Set ℂ := C ∩ Metric.thickening ε L; set S : Set ℂ := {x ∈ L | JoinedIn U p x}
  have hlocal : ∀ x ∈ L, ∀ y ∈ L ∩ ball x ε, JoinedIn U x y := fun x hx y ⟨hyL, hyB⟩ ↦
    ⟨Path.segment x y, fun t ↦
      have hmem : Path.segment x y t ∈ segment ℝ x y := Path.range_segment x y ▸ mem_range_self t
      ⟨hC.segment_subset (hLC hx) (hLC hyL) hmem,
        ball_subset_thickening hx ε ((convex_ball x ε).segment_subset (mem_ball_self hε) hyB hmem)⟩⟩
  by_contra hnot
  obtain ⟨z, hzL, hzV₁, hzV₂⟩ := hLconn.isPreconnected (⋃ x ∈ S, ball x ε) (⋃ x ∈ L \ S, ball x ε)
    (isOpen_biUnion fun _ _ ↦ isOpen_ball) (isOpen_biUnion fun _ _ ↦ isOpen_ball)
    (fun x hx ↦ if hxS : x ∈ S then Or.inl (mem_biUnion hxS (mem_ball_self hε))
      else Or.inr (mem_biUnion ⟨hx, hxS⟩ (mem_ball_self hε)))
    ⟨p, hp, mem_biUnion ⟨hp, JoinedIn.refl ⟨hLC hp, self_subset_thickening hε L hp⟩⟩
      (mem_ball_self hε)⟩
    ⟨q, hq, mem_biUnion ⟨hq, fun h ↦ hnot h.2⟩ (mem_ball_self hε)⟩
  obtain ⟨x₁, hx₁S, hzx₁⟩ := mem_iUnion₂.mp hzV₁
  obtain ⟨x₂, ⟨hx₂L, hx₂notS⟩, hzx₂⟩ := mem_iUnion₂.mp hzV₂
  exact hx₂notS ⟨hx₂L, (hx₁S.2.trans (hlocal x₁ hx₁S.1 z ⟨hzL, hzx₁⟩)).trans
    (hlocal x₂ hx₂L z ⟨hzL, hzx₂⟩).symm⟩

/-- **Alternating-endpoints crossing for continua inside a Jordan disc.**
Let `J ⊆ ℂ` be a planar Jordan curve with `CurveSeparates J a b c d`. If `K₁, K₂ ⊆ filledHull J`
are compact and connected with `a, b ∈ K₁` and `c, d ∈ K₂`, then `(K₁ ∩ K₂).Nonempty`. -/
theorem IsJordanCurve.inter_nonempty_of_curveSeparates_of_subset_filledHull
    {J K₁ K₂ : Set ℂ} {a b c d : ℂ}
    (hJ : IsJordanCurve J) (hsep : CurveSeparates J a b c d)
    (hK₁c : IsCompact K₁) (hK₁conn : IsConnected K₁) (hK₁sub : K₁ ⊆ filledHull J)
    (hK₂c : IsCompact K₂) (hK₂conn : IsConnected K₂) (hK₂sub : K₂ ⊆ filledHull J)
    (ha : a ∈ K₁) (hb : b ∈ K₁) (hc : c ∈ K₂) (hd : d ∈ K₂) :
    (K₁ ∩ K₂).Nonempty := by
  by_contra hempty
  have hdisjK : Disjoint K₁ K₂ := disjoint_left.mpr fun z hz₁ hz₂ ↦ hempty ⟨z, hz₁, hz₂⟩
  obtain ⟨e, heS, -, heD⟩ := hJ.exists_homeomorph_image_sphere
  set L₁ : Set ℂ := e.symm '' K₁; set L₂ : Set ℂ := e.symm '' K₂
  have hL₁sub : L₁ ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, rfl⟩ := heD ▸ hK₁sub hz; simpa using hw
  have hL₂sub : L₂ ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, rfl⟩ := heD ▸ hK₂sub hz; simpa using hw
  have hL₁conn : IsConnected L₁ := hK₁conn.image e.symm e.symm.continuous.continuousOn
  have hL₂conn : IsConnected L₂ := hK₂conn.image e.symm e.symm.continuous.continuousOn
  obtain ⟨m, hm0, hm⟩ := exists_pos_dist_le_of_disjoint_isCompact (hK₁c.image e.symm.continuous)
    hL₁conn.nonempty (hK₂c.image e.symm.continuous) hL₂conn.nonempty
    (Set.disjoint_image_of_injective e.symm.injective hdisjK)
  have hdisj_th : Disjoint (Metric.thickening (m / 3) L₁) (Metric.thickening (m / 3) L₂) :=
    disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      obtain ⟨u, hu, hzu⟩ := mem_thickening_iff.mp hz₁
      obtain ⟨v, hv, hzv⟩ := mem_thickening_iff.mp hz₂
      have htri := dist_triangle u z v; rw [dist_comm u z] at htri; linarith [hm u hu v hv]
  obtain ⟨γ₁, hγ₁⟩ := joinedIn_inter_thickening_of_convex (ε := m / 3) (convex_closedBall (0 : ℂ) 1)
    hL₁conn hL₁sub (mem_image_of_mem e.symm ha) (mem_image_of_mem e.symm hb) (by positivity)
  obtain ⟨γ₂, hγ₂⟩ := joinedIn_inter_thickening_of_convex (ε := m / 3) (convex_closedBall (0 : ℂ) 1)
    hL₂conn hL₂sub (mem_image_of_mem e.symm hc) (mem_image_of_mem e.symm hd) (by positivity)
  have hsepS : CurveSeparates (sphere (0 : ℂ) 1) (e.symm a) (e.symm b) (e.symm c) (e.symm d) := by
    have h := hsep.image_homeomorph e.symm
    have hinvS : e.symm '' J = sphere (0 : ℂ) 1 := by
      rw [← heS]; exact e.symm_image_image (sphere (0 : ℂ) 1)
    rwa [hinvS] at h
  obtain ⟨s, t, hst⟩ :=
    (isJordanCurve_sphere 0 one_pos).exists_eq_of_curveSeparates_of_subset_filledHull hsepS
      (by rw [filledHull_sphere 0 zero_le_one]; rintro _ ⟨s, rfl⟩; exact (hγ₁ s).1)
      (by rw [filledHull_sphere 0 zero_le_one]; rintro _ ⟨t, rfl⟩; exact (hγ₂ t).1)
  exact disjoint_left.mp hdisj_th (hγ₁ s).2 (hst ▸ (hγ₂ t).2)

/-! ### 3. Supporting-line gap and stable linked translates -/

private lemma nonempty_interior_convexHull_of_not_convex {X : Set ℂ}
    (hXconn : IsConnected X) (hXnc : ¬ Convex ℝ X) :
    (interior (convexHull ℝ X)).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  by_contra hne
  obtain ⟨p₀, hp₀⟩ := hXconn.nonempty
  set W : Submodule ℝ ℂ := (affineSpan ℝ X).direction
  have hWne : W ≠ ⊤ := fun htop ↦ hne <| by
    ext z; simp only [AffineSubspace.mem_top, iff_true]
    have hmem : z - p₀ ∈ W := htop ▸ Submodule.mem_top
    simpa [vadd_eq_add, sub_add_cancel] using
      AffineSubspace.vadd_mem_of_mem_direction hmem (subset_affineSpan ℝ X hp₀)
  have hfin_lt : Module.finrank ℝ W < 2 := by
    simpa [Complex.finrank_real_complex] using Submodule.finrank_lt hWne
  have hX_dir : ∀ z ∈ X, z - p₀ ∈ W := fun z hz ↦
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ X hz) (subset_affineSpan ℝ X hp₀)
  by_cases hdim0 : Module.finrank ℝ W = 0
  · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hdim0
    exact hXnc (Set.subsingleton_singleton.anti fun z hz ↦
      sub_eq_zero.mp (by simpa [hWbot] using hX_dir z hz)).convex
  · obtain ⟨⟨v, _⟩, hv_span⟩ := finrank_eq_one_iff'.mp (show Module.finrank ℝ W = 1 by omega)
    have hv0 : v ≠ 0 := fun h0 ↦ hv_span.1 (Subtype.ext h0)
    let f : ℝ → ℂ := fun t ↦ p₀ + t • v
    have hX_line : X ⊆ range f := fun z hz ↦ by
      obtain ⟨t, ht⟩ := hv_span.2 ⟨z - p₀, hX_dir z hz⟩
      have htv : t • v = z - p₀ := congrArg Subtype.val ht
      exact ⟨t, by change p₀ + t • v = z; rw [htv, add_sub_cancel]⟩
    have hker : LinearMap.ker ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v) = ⊥ := by
      rw [LinearMap.ker_eq_bot]; intro a b hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; simpa using hab))
        |>.resolve_right hv0)
    have hf_ind : IsInducing f := (Homeomorph.addLeft p₀).isInducing.comp
      (LinearMap.isClosedEmbedding_of_injective hker).isInducing
    have himg : f '' (f ⁻¹' X) = X := image_preimage_eq_of_subset hX_line
    have hSconv : Convex ℝ (f ⁻¹' X) :=
      (hf_ind.isPreconnected_image.mp (himg.symm ▸ hXconn.isPreconnected)).convex
    exact hXnc (himg ▸ by simpa [f, add_comm, image_image] using
      (hSconv.linear_image ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v)).translate p₀)

private lemma exists_support_gap_of_not_convex {X : Set ℂ}
    (hXc : IsCompact X) (hXconn : IsConnected X) (hXfull : IsConnected Xᶜ)
    (hXnc : ¬ Convex ℝ X) :
    ∃ (u y : ℂ) (a b : ℝ), ‖u‖ = 1 ∧ a < b ∧
      (∀ z ∈ (fun z ↦ u * (z - y)) '' X, z.im ≤ 0) ∧
      (a : ℂ) ∈ (fun z ↦ u * (z - y)) '' X ∧
      (b : ℂ) ∈ (fun z ↦ u * (z - y)) '' X ∧
      ∀ x ∈ Ioo a b, (x : ℂ) ∉ (fun z ↦ u * (z - y)) '' X := by
  set K : Set ℂ := convexHull ℝ X
  have hKconv : Convex ℝ K := convex_convexHull ℝ X
  have hKcomp : IsCompact K := hXc.convexHull
  have hXfull_eq : filledHull X = X := filledHull_eq_self hXfull.isPreconnected fun hb ↦
    NormedSpace.unbounded_univ ℝ ℂ (union_compl_self X ▸ hXc.isBounded.union hb)
  obtain ⟨y, hyfr, hyX⟩ : ∃ y ∈ frontier K, y ∉ X := by
    by_contra! hsub
    have hKsub : K ⊆ filledHull X := subset_filledHull_of_frontier_subset hKcomp.isBounded hsub
    rw [hXfull_eq] at hKsub
    exact hXnc ((Subset.antisymm (subset_convexHull ℝ X) hKsub) ▸ hKconv)
  have hyK : y ∈ K := hKcomp.isClosed.closure_eq ▸ hyfr.1
  obtain ⟨L, hLne, hLle⟩ := geometric_hahn_banach_of_nonempty_interior_point hKconv hyfr.2
    (nonempty_interior_convexHull_of_not_convex hXconn hXnc)
  set v : ℂ := ⟨L Complex.I, L 1⟩
  have hL_eq : ∀ z : ℂ, L z = (v * z).im := fun z ↦ by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := Complex.ext (by simp) (by simp)
    conv_lhs => rw [hz, map_add, map_smul, map_smul]
    simp [v, smul_eq_mul, mul_comm]
  have hv0 : v ≠ 0 := fun h0 ↦ hLne <| ContinuousLinearMap.ext fun z ↦ by
    rw [hL_eq z, h0, zero_mul, Complex.zero_im, zero_apply]
  set u : ℂ := v / (‖v‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      div_self (norm_pos_iff.mpr hv0).ne']
  set T : ℂ → ℂ := fun z ↦ u * (z - y); set X' : Set ℂ := T '' X
  have hX'_im : ∀ z ∈ X', z.im ≤ 0 := by
    rintro _ ⟨z, hzX, rfl⟩
    have hsub : T z = (v * (z - y)) / (‖v‖ : ℂ) := by simp [T, u, div_mul_eq_mul_div]
    rw [hsub, Complex.div_ofReal_im, mul_sub, Complex.sub_im, ← hL_eq z, ← hL_eq y]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hLle z (subset_convexHull ℝ X hzX))) (norm_nonneg v)
  have hT_inj : Injective T :=
    (mul_right_injective₀ (norm_pos_iff.mp (by rw [hu_norm]; exact one_pos))).comp
      (sub_left_injective (b := y))
  have hTy : T y = 0 := by simp [T]
  have h0X' : (0 : ℂ) ∉ X' := fun ⟨z, hzX, hzy⟩ ↦ hyX (hT_inj (hzy.trans hTy.symm) ▸ hzX)
  have h0_hull : (0 : ℂ) ∈ convexHull ℝ X' := by
    let A : ℂ →ᵃ[ℝ] ℂ :=
      { toFun := T, linear := (ContinuousLinearMap.mulLeftRight ℝ ℂ u 1).toLinearMap
        map_vadd' := fun p w ↦ by
          simp only [T, vadd_eq_add, ContinuousLinearMap.coe_coe,
            ContinuousLinearMap.mulLeftRight_apply, mul_one]; ring }
    exact (by simpa [A, X', K] using A.image_convexHull X : T '' K = convexHull ℝ X') ▸
      ⟨y, hyK, hTy⟩
  rw [convexHull_eq] at h0_hull
  obtain ⟨ι, t, w, z, hw0, hw1, hzX', hsum⟩ := h0_hull
  rw [t.centerMass_eq_of_sum_1 z hw1] at hsum
  set t' := t.filter fun i ↦ 0 < w i
  have hzero_of_notMem : ∀ i ∈ t, i ∉ t' → w i = 0 := fun i hit hit' ↦ by
    simp only [t', Finset.mem_filter, not_and, not_lt] at hit'
    exact le_antisymm (hit' hit) (hw0 i hit)
  have hsum_eq : ∑ i ∈ t', w i • z i = 0 := hsum ▸
    Finset.sum_subset (Finset.filter_subset _ t) fun i hit hit' ↦ by
      rw [hzero_of_notMem i hit hit', zero_smul]
  have hw1' : ∑ i ∈ t', w i = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ t) hzero_of_notMem).trans hw1
  have ht'_ne : t'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hw1'; norm_num at hw1'
  have him_zero : ∀ i ∈ t', (z i).im = 0 := fun i hi ↦ by
    have hsum_im : ∑ j ∈ t', -(w j * (z j).im) = 0 := by
      have h := congrArg Complex.im hsum_eq
      simp only [Complex.im_sum, Complex.smul_im, smul_eq_mul, Complex.zero_im] at h
      rw [Finset.sum_neg_distrib, h, neg_zero]
    have hnn : ∀ j ∈ t', 0 ≤ -(w j * (z j).im) := fun j hj ↦
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Finset.mem_filter.mp hj).2.le
        (hX'_im (z j) (hzX' j (Finset.mem_filter.mp hj).1)))
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_im i hi
    exact (mul_eq_zero.mp (by linarith)).resolve_left (Finset.mem_filter.mp hi).2.ne'
  have hre_ne0 : ∀ i ∈ t', (z i).re ≠ 0 := fun i hi hre ↦ by
    have hz0 : z i = 0 := Complex.ext hre (him_zero i hi)
    exact h0X' (hz0 ▸ hzX' i (Finset.mem_filter.mp hi).1)
  have hsum_re : ∑ i ∈ t', w i * (z i).re = 0 := by
    simpa [Complex.re_sum, Complex.smul_re] using congrArg Complex.re hsum_eq
  obtain ⟨i₁, hi₁, hre₁⟩ : ∃ i ∈ t', (z i).re < 0 := by
    by_contra! hge
    linarith [Finset.sum_pos (fun i hi ↦ mul_pos (Finset.mem_filter.mp hi).2
      (lt_of_le_of_ne (hge i hi) (hre_ne0 i hi).symm)) ht'_ne]
  obtain ⟨i₂, hi₂, hre₂⟩ : ∃ i ∈ t', 0 < (z i).re := by
    by_contra! hle
    have hneg := Finset.sum_pos (fun i hi ↦ neg_pos.mpr (mul_neg_of_pos_of_neg
      (Finset.mem_filter.mp hi).2 (lt_of_le_of_ne (hle i hi) (hre_ne0 i hi)))) ht'_ne
    rw [Finset.sum_neg_distrib, hsum_re, neg_zero] at hneg; linarith
  set E : Set ℝ := {x : ℝ | (x : ℂ) ∈ X'}
  have hX'c : IsCompact X' := hXc.image (by dsimp only [T]; fun_prop)
  have hEc : IsCompact E := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hX'c.isBounded
    exact Metric.isCompact_of_isClosed_isBounded
      (hX'c.isClosed.preimage Complex.continuous_ofReal)
      (isBounded_iff_forall_norm_le.mpr ⟨M, fun x hx ↦ by
        simpa [Complex.norm_real] using hM (x : ℂ) hx⟩)
  have hre_mem : ∀ i ∈ t', (z i).re ∈ E := fun i hi ↦ by
    have heq : ((z i).re : ℂ) = z i := Complex.ext rfl (him_zero i hi).symm
    exact heq ▸ hzX' i (Finset.mem_filter.mp hi).1
  obtain ⟨a, haE, hamax⟩ := (hEc.inter_right isClosed_Iic).exists_isMaxOn
    ⟨(z i₁).re, hre_mem i₁ hi₁, hre₁.le⟩ continuous_id.continuousOn
  obtain ⟨b, hbE, hbmin⟩ := (hEc.inter_right isClosed_Ici).exists_isMinOn
    ⟨(z i₂).re, hre_mem i₂ hi₂, hre₂.le⟩ continuous_id.continuousOn
  have ha0 : a < 0 := lt_of_le_of_ne haE.2 fun h0 ↦ h0X' (by simpa [E, h0] using haE.1)
  have hb0 : 0 < b := lt_of_le_of_ne hbE.2 fun h0 ↦ h0X' (by simpa [E, ← h0] using hbE.1)
  refine ⟨u, y, a, b, hu_norm, ha0.trans hb0, hX'_im, haE.1, hbE.1, fun x hx hxX' ↦ ?_⟩
  rcases le_total x 0 with hx0 | hx0
  · exact not_lt.mpr (hamax ⟨hxX', hx0⟩) hx.1
  · exact not_lt.mpr (hbmin ⟨hxX', hx0⟩) hx.2

private lemma convex_reProdIm {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t) :
    Convex ℝ (s ×ℂ t) :=
  (hs.prod ht).linear_preimage Complex.equivRealProdLm.toLinearMap

private lemma isJordanCurve_and_filledHull_frontier_reProdIm {xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) :
    IsJordanCurve (frontier (Icc xL xR ×ℂ Icc yB yT)) ∧
      filledHull (frontier (Icc xL xR ×ℂ Icc yB yT)) = Icc xL xR ×ℂ Icc yB yT := by
  set R : Set ℂ := Icc xL xR ×ℂ Icc yB yT; set U : Set ℂ := Ioo xL xR ×ℂ Ioo yB yT
  have hRcomp : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hRint : interior R = U := by rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hUcl : closure U = R := by
    rw [Complex.closure_reProdIm, closure_Ioo hx.ne, closure_Ioo hy.ne]
  have hU_open : IsOpen U := hRint ▸ isOpen_interior
  have hJ : IsJordanCurve (frontier R) :=
    isJordanCurve_frontier_of_convex (convex_reProdIm (convex_Icc xL xR) (convex_Icc yB yT))
      (hRint ▸ ⟨⟨(xL + xR) / 2, (yB + yT) / 2⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩) hRcomp.isBounded
  have hfr_eq : frontier U = frontier R := by
    rw [frontier, frontier, hUcl, hU_open.interior_eq, hRcomp.isClosed.closure_eq, hRint]
  have hU_eq : U = filledHull (frontier R) \ frontier R := by
    have h := (hfr_eq ▸ hJ).eq_filledHull_sdiff_of_isOpen_of_isBounded hU_open
      (hRcomp.isBounded.subset (hRint ▸ interior_subset))
    rwa [hfr_eq] at h
  refine ⟨hJ, ?_⟩
  calc filledHull (frontier R)
      = (filledHull (frontier R) \ frontier R) ∪ frontier R :=
          (sdiff_union_of_subset subset_filledHull).symm
    _ = U ∪ (R \ U) := by rw [← hU_eq, frontier, hRcomp.isClosed.closure_eq, hRint]
    _ = R := union_sdiff_cancel (hRint ▸ interior_subset)

private lemma curveSeparates_frontier_reProdIm_top {xL xR yB yT x₁ x₂ x₃ x₄ : ℝ}
    (hL : xL < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄) (h4R : x₄ < xR)
    (hy : yB < yT) :
    CurveSeparates (frontier (Icc xL xR ×ℂ Icc yB yT))
      ⟨x₁, yT⟩ ⟨x₃, yT⟩ ⟨x₂, yT⟩ ⟨x₄, yT⟩ := by
  set R : Set ℂ := Icc xL xR ×ℂ Icc yB yT; set C : Set ℂ := frontier R
  have hC_eq : C = R \ (Ioo xL xR ×ℂ Ioo yB yT) := by
    change frontier R = _
    rw [frontier, (isCompact_Icc.reProdIm isCompact_Icc).isClosed.closure_eq,
      Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hmem_top : ∀ x : ℝ, xL ≤ x → x ≤ xR → (⟨x, yT⟩ : ℂ) ∈ C := fun x h1 h2 ↦
    hC_eq ▸ ⟨⟨⟨h1, h2⟩, ⟨hy.le, le_rfl⟩⟩, fun h ↦ h.2.2.ne rfl⟩
  set A : Set ℂ := C ∩ {z : ℂ | z.im = yT ∧ x₁ ≤ z.re ∧ z.re ≤ x₃}
  set B : Set ℂ := (C ∩ {z : ℂ | z.re ≤ x₁}) ∪ (C ∩ {z : ℂ | x₃ ≤ z.re}) ∪
    (C ∩ {z : ℂ | z.im = yB})
  have hAB : A ∪ B = C := Subset.antisymm (union_subset inter_subset_left
    (union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left))
    fun z hz ↦ by
      have hz' := hC_eq ▸ hz
      rcases le_or_gt z.re x₁ with hle₁ | hgt₁; · exact Or.inr (Or.inl (Or.inl ⟨hz, hle₁⟩))
      rcases le_or_gt x₃ z.re with hge₃ | hlt₃; · exact Or.inr (Or.inl (Or.inr ⟨hz, hge₃⟩))
      rcases eq_or_lt_of_le hz'.1.2.1 with hB | hgtB; · exact Or.inr (Or.inr ⟨hz, hB.symm⟩)
      exact Or.inl ⟨hz, le_antisymm hz'.1.2.2
        (not_lt.mp fun h ↦ hz'.2 ⟨⟨hL.trans hgt₁, hlt₃.trans (h34.trans h4R)⟩, ⟨hgtB, h⟩⟩),
        hgt₁.le, hlt₃.le⟩
  have hinter : A ∩ B ⊆ {⟨x₁, yT⟩, ⟨x₃, yT⟩} := by
    rintro z ⟨⟨-, hzT, h1, h3⟩, (⟨-, hle1⟩ | ⟨-, hge3⟩) | ⟨-, hzB⟩⟩
    · exact Or.inl (Complex.ext (le_antisymm hle1 h1) hzT)
    · exact Or.inr (Complex.ext (le_antisymm h3 hge3) hzT)
    · change z.im = yB at hzB; linarith
  refine curveSeparates_of_isClosed_cover
    (isClosed_frontier.inter ((isClosed_eq continuous_im continuous_const).inter
      ((isClosed_le continuous_const continuous_re).inter
        (isClosed_le continuous_re continuous_const))))
    (((isClosed_frontier.inter (isClosed_le continuous_re continuous_const)).union
      (isClosed_frontier.inter (isClosed_le continuous_const continuous_re))).union
      (isClosed_frontier.inter (isClosed_eq continuous_im continuous_const)))
    hAB hinter (hmem_top x₁ hL.le (by linarith)) (hmem_top x₃ (by linarith) (by linarith))
    (fun h ↦ (h12.trans h23).ne (congrArg Complex.re h))
    ⟨hmem_top x₂ (by linarith) (by linarith), rfl, h12.le, h23.le⟩
    (by rintro (h | h) <;> linarith [congrArg Complex.re h])
    (Or.inl (Or.inr ⟨hmem_top x₄ (by linarith) h4R.le, h34.le⟩))
    (by rintro (h | h) <;> linarith [congrArg Complex.re h])

private lemma exists_four_access_points {X : Set ℂ} {a b : ℝ}
    (hXc : IsCompact X) (hab : a < b) (hXim : ∀ z ∈ X, z.im ≤ 0)
    (haX : (a : ℂ) ∈ X) (hbX : (b : ℂ) ∈ X) (hgap : ∀ x ∈ Ioo a b, (x : ℂ) ∉ X) :
    ∃ (w p₁ p₂ q₁ q₂ : ℂ), w ≠ 0 ∧
      p₁ ∈ frontier X ∧ p₂ ∈ frontier X ∧
      q₁ ∈ frontier ((· + w) '' X) ∧ q₂ ∈ frontier ((· + w) '' X) ∧
      p₁.re < q₁.re ∧ q₁.re < p₂.re ∧ p₂.re < q₂.re ∧
      (∀ z : ℂ, z.re = p₁.re → p₁.im ≤ z.im → z ∉ (· + w) '' X) ∧
      (∀ z : ℂ, z.re = p₂.re → p₂.im ≤ z.im → z ∉ (· + w) '' X) ∧
      (∀ z : ℂ, z.re = q₁.re → q₁.im ≤ z.im → z ∉ X) ∧
      (∀ z : ℂ, z.re = q₂.re → q₂.im ≤ z.im → z ∉ X) := by
  set p₁ : ℂ := (a : ℂ); set p₂ : ℂ := (b : ℂ); let x₀ : ℝ := (a + b) / 2
  obtain ⟨ρ, hρ0, hρX⟩ := Metric.isOpen_iff.mp hXc.isClosed.isOpen_compl (x₀ : ℂ)
    (hgap x₀ ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩)
  set y₀ : ℝ := min (ρ / 3) ((b - a) / 4)
  have hy₀ : 0 < y₀ := lt_min (by positivity) (by linarith)
  have hdisc_disj : Disjoint (closedBall (x₀ : ℂ) (2 * y₀)) X :=
    disjoint_left.mpr fun z hzB hzX ↦
      hρX (closedBall_subset_ball (by linarith [min_le_left (ρ / 3) ((b - a) / 4)]) hzB) hzX
  set v : ℂ := ⟨x₀, -y₀⟩; set w : ℂ := v - p₁
  have hw_re : w.re = (b - a) / 2 := by simp [w, v, p₁, x₀]; ring
  have hw_im : w.im = -y₀ := by simp [w, v, p₁]
  have hw0 : w ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp [hw_im] at this; linarith
  obtain ⟨r₀, hr₀X, hr₀max⟩ := hXc.exists_isMaxOn ⟨p₁, haX⟩ continuous_re.continuousOn
  obtain ⟨r, ⟨hrX, hr_re_eq⟩, hrmax_im⟩ :=
    (hXc.inter_right (isClosed_eq continuous_re continuous_const)).exists_isMaxOn
      ⟨r₀, hr₀X, rfl⟩ continuous_im.continuousOn
  have hr_max_re : ∀ z ∈ X, z.re ≤ r.re := fun z hz ↦ hr_re_eq ▸ hr₀max hz
  have hb_le_r : b ≤ r.re := by simpa [p₂] using hr_max_re p₂ hbX
  set q₁ : ℂ := p₁ + w; set q₂ : ℂ := r + w
  have hq₁_eq : q₁ = v := by simp [q₁, w]
  have hfr_of_ray : ∀ z ∈ X, (∀ t : ℝ, 0 < t → (z + (t : ℂ) * Complex.I) ∉ X) → z ∈ frontier X :=
    fun z hz hray ↦ ⟨subset_closure hz, fun hzint ↦ by
      obtain ⟨s, hs0, hsX⟩ := Metric.isOpen_iff.mp isOpen_interior z hzint
      refine hray (s / 2) (half_pos hs0) (interior_subset (hsX (mem_ball.mpr ?_)))
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (half_pos hs0).le]
      exact half_lt_self hs0⟩
  have hp₁_fr : p₁ ∈ frontier X := hfr_of_ray p₁ haX fun t ht h ↦ by
    have := hXim _ h; simp [p₁] at this; linarith
  have hp₂_fr : p₂ ∈ frontier X := hfr_of_ray p₂ hbX fun t ht h ↦ by
    have := hXim _ h; simp [p₂] at this; linarith
  have hr_fr : r ∈ frontier X := hfr_of_ray r hrX fun t ht h ↦ by
    have := hrmax_im ⟨h, (by simp : (r + (t : ℂ) * Complex.I).re = r.re).trans hr_re_eq⟩
    simp at this; linarith
  have hfr_trans : ∀ z ∈ frontier X, z + w ∈ frontier ((· + w) '' X) := fun z hz ↦
    (Homeomorph.addRight w).image_frontier X ▸ mem_image_of_mem _ hz
  refine ⟨w, p₁, p₂, q₁, q₂, hw0, hp₁_fr, hp₂_fr, hfr_trans p₁ hp₁_fr, hfr_trans r hr_fr,
    by simp [p₁, hq₁_eq, v, x₀]; linarith, by simp [p₂, hq₁_eq, v, x₀]; linarith,
    by simp [p₂, q₂, hw_re]; linarith, ?_, ?_, ?_, ?_⟩
  · rintro z _ hzim ⟨u, huX, huz⟩
    have him := congrArg Complex.im huz; simp [p₁, hw_im] at hzim him; linarith [hXim u huX]
  · rintro z _ hzim ⟨u, huX, huz⟩
    have him := congrArg Complex.im huz; simp [p₂, hw_im] at hzim him; linarith [hXim u huX]
  · intro z hzre hzim hzX
    have hqre : z.re = x₀ := by simpa [hq₁_eq, v] using hzre
    have hqim : -y₀ ≤ z.im := by simpa [hq₁_eq, v] using hzim
    have hsub : z - (x₀ : ℂ) = (z.im : ℂ) * Complex.I := Complex.ext (by simp [hqre]) (by simp)
    exact disjoint_left.mp hdisc_disj (mem_closedBall_iff_norm.mpr (by
      rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_nonpos (hXim z hzX)]; linarith)) hzX
  · intro z hzre _ hzX
    have hre : z.re = r.re + (b - a) / 2 := by simpa [q₂, hw_re] using hzre
    linarith [hr_max_re z hzX]

private lemma exists_stable_linked_jordan_enclosure_normalized {X : Set ℂ} {a b : ℝ}
    (hXc : IsCompact X) (hXconn : IsConnected X) (hXfull : IsConnected Xᶜ)
    (hab : a < b) (hXim : ∀ z ∈ X, z.im ≤ 0)
    (haX : (a : ℂ) ∈ X) (hbX : (b : ℂ) ∈ X) (hgap : ∀ x ∈ Ioo a b, (x : ℂ) ∉ X) :
    ∃ (w : ℂ) (J : Set ℂ) (ε₀ η₀ : ℝ) (p₁ p₂ q₁ q₂ : ℂ) (P₁ P₂ V₁ V₂ : Set ℂ),
      w ≠ 0 ∧ IsJordanCurve J ∧ 0 < ε₀ ∧ 0 < η₀ ∧
      p₁ ∈ frontier X ∧ p₂ ∈ frontier X ∧
      q₁ ∈ frontier ((· + w) '' X) ∧ q₂ ∈ frontier ((· + w) '' X) ∧
      IsOpen P₁ ∧ IsOpen P₂ ∧ IsOpen V₁ ∧ IsOpen V₂ ∧
      p₁ ∈ P₁ ∧ p₂ ∈ P₂ ∧ q₁ ∈ V₁ ∧ q₂ ∈ V₂ ∧
      Disjoint P₁ P₂ ∧ Disjoint P₁ V₁ ∧ Disjoint P₁ V₂ ∧
      Disjoint P₂ V₁ ∧ Disjoint P₂ V₂ ∧ Disjoint V₁ V₂ ∧
      Metric.cthickening ε₀ X ⊆ jordanInside J ∧
      ∀ w' : ℂ, dist w' w < η₀ →
        Disjoint (closure P₁ ∪ closure P₂) ((· + w') '' filledHull J) ∧
        Disjoint (closure V₁ ∪ closure V₂) (filledHull J) ∧
        ∀ {K₁ K₂ : Set ℂ} {p₁' p₂' q₁' q₂' : ℂ},
          IsCompact K₁ → IsConnected K₁ → K₁ ⊆ filledHull J →
          p₁' ∈ P₁ → p₂' ∈ P₂ → p₁' ∈ K₁ → p₂' ∈ K₁ →
          IsCompact K₂ → IsConnected K₂ → K₂ ⊆ (· + w') '' filledHull J →
          q₁' ∈ V₁ → q₂' ∈ V₂ → q₁' ∈ K₂ → q₂' ∈ K₂ →
          (K₁ ∩ K₂).Nonempty := by
  obtain ⟨w, p₁, p₂, q₁, q₂, hw0, hp₁_fr, hp₂_fr, hq₁_fr, hq₂_fr,
    hord₁, hord₂, hord₃, hray₁, hray₂, hray₃, hray₄⟩ :=
    exists_four_access_points hXc hab hXim haX hbX hgap
  set Xw : Set ℂ := (· + w) '' X
  have hXw_comp : IsCompact Xw := hXc.image (continuous_id.add continuous_const)
  have hp₁X : p₁ ∈ X := hXc.isClosed.closure_eq ▸ hp₁_fr.1
  have hp₂X : p₂ ∈ X := hXc.isClosed.closure_eq ▸ hp₂_fr.1
  have hq₁Xw : q₁ ∈ Xw := hXw_comp.isClosed.closure_eq ▸ hq₁_fr.1
  have hq₂Xw : q₂ ∈ Xw := hXw_comp.isClosed.closure_eq ▸ hq₂_fr.1
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hXc.union hXw_comp).isBounded
  set B : ℝ := max M 0 + 1
  have hB : 0 < B := by linarith [le_max_right M 0]
  have hrect : ∀ z ∈ X ∪ Xw, -B < z.re ∧ z.re < B ∧ -B < z.im ∧ z.im < B := fun z hz ↦ by
    have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans (hM z hz))
    have him := abs_le.mp ((Complex.abs_im_le_norm z).trans (hM z hz))
    have hMB : M < B := by linarith [le_max_left M 0]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  set R : Set ℂ := Icc (-B) B ×ℂ Icc (-B) B
  have hp₁_in := hrect p₁ (Or.inl hp₁X); have hp₂_in := hrect p₂ (Or.inl hp₂X)
  have hq₁_in := hrect q₁ (Or.inr hq₁Xw); have hq₂_in := hrect q₂ (Or.inr hq₂Xw)
  let seg (z₀ : ℂ) : Set ℂ := {z₀.re} ×ℂ Icc z₀.im B
  have hseg_comp (z₀ : ℂ) : IsCompact (seg z₀) := isCompact_singleton.reProdIm isCompact_Icc
  obtain ⟨m₁, hm₁0, hm₁⟩ := exists_pos_dist_le_of_disjoint_isCompact
    ((hseg_comp p₁).union (hseg_comp p₂)) ⟨p₁, Or.inl ⟨rfl, le_rfl, hp₁_in.2.2.2.le⟩⟩
    hXw_comp ⟨q₁, hq₁Xw⟩ (disjoint_union_left.mpr
      ⟨disjoint_left.mpr fun z ⟨hr, hi, _⟩ ↦ hray₁ z hr hi,
       disjoint_left.mpr fun z ⟨hr, hi, _⟩ ↦ hray₂ z hr hi⟩)
  obtain ⟨m₂, hm₂0, hm₂⟩ := exists_pos_dist_le_of_disjoint_isCompact
    ((hseg_comp q₁).union (hseg_comp q₂)) ⟨q₁, Or.inl ⟨rfl, le_rfl, hq₁_in.2.2.2.le⟩⟩
    hXc ⟨p₁, hp₁X⟩ (disjoint_union_left.mpr
      ⟨disjoint_left.mpr fun z ⟨hr, hi, _⟩ ↦ hray₃ z hr hi,
       disjoint_left.mpr fun z ⟨hr, hi, _⟩ ↦ hray₄ z hr hi⟩)
  set m_sep : ℝ := min m₁ m₂; have hm_sep : 0 < m_sep := lt_min hm₁0 hm₂0
  set g := min (min (q₁.re - p₁.re) (p₂.re - q₁.re)) (q₂.re - p₂.re)
  set bnd := min (min (p₁.re + B) (B - q₂.re))
    (min (min (p₁.im + B) (q₁.im + B)) (min (p₂.im + B) (q₂.im + B)))
  set top := min (min (B - p₁.im) (B - q₁.im)) (min (B - p₂.im) (B - q₂.im))
  set r₀ : ℝ := min (min (g / 3) (m_sep / 4)) (min bnd top)
  have hg : 0 < g := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hbnd : 0 < bnd := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  have htop : 0 < top := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (by linarith))
  have hr₀ : 0 < r₀ := lt_min (lt_min (by positivity) (by positivity)) (lt_min hbnd htop)
  have hr₀_le1 : r₀ ≤ g / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_le2 : r₀ ≤ m_sep / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_g : 2 * r₀ < g := by linarith
  have hr₀_m : 2 * r₀ ≤ m_sep / 2 := by linarith
  have hr₀_b : r₀ ≤ bnd := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_t : r₀ ≤ top := (min_le_right _ _).trans (min_le_right _ _)
  simp only [g, lt_min_iff] at hr₀_g; simp only [bnd, top, le_min_iff] at hr₀_b hr₀_t
  let tube (z₀ : ℂ) : Set ℂ := Icc (z₀.re - r₀) (z₀.re + r₀) ×ℂ Icc (z₀.im - r₀) B
  set T₁ := tube p₁; set T₂ := tube q₁; set T₃ := tube p₂; set T₄ := tube q₂
  have htube_comp (z₀ : ℂ) : IsCompact (tube z₀) := isCompact_Icc.reProdIm isCompact_Icc
  have htube_conn (z₀ : ℂ) (hz : z₀.im ≤ B) : IsConnected (tube z₀) :=
    (convex_reProdIm (convex_Icc _ _) (convex_Icc _ _)).isConnected
      ⟨z₀, ⟨by linarith, by linarith⟩, ⟨by linarith, hz⟩⟩
  have htube_dist (z₀ z : ℂ) (hz0 : z₀.im ≤ B) (hz : z ∈ tube z₀) :
      ∃ s ∈ seg z₀, dist z s ≤ 2 * r₀ := by
    refine ⟨⟨z₀.re, max z₀.im z.im⟩, ⟨rfl, le_max_left _ _, max_le hz0 hz.2.2⟩, ?_⟩
    rw [dist_eq_norm]
    have hre : |z.re - z₀.re| ≤ r₀ := abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have him : |z.im - max z₀.im z.im| ≤ r₀ := by
      rcases le_total z₀.im z.im with hle | hle
      · rw [max_eq_right hle, sub_self, abs_zero]; exact hr₀.le
      · rw [max_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; linarith [hz.2.1]
    calc ‖z - ⟨z₀.re, max z₀.im z.im⟩‖
        ≤ |(z - ⟨z₀.re, max z₀.im z.im⟩).re| + |(z - ⟨z₀.re, max z₀.im z.im⟩).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ r₀ + r₀ := by simpa using add_le_add hre him
      _ = 2 * r₀ := by ring
  have hT_dist₁₃ : ∀ z ∈ T₁ ∪ T₃, ∀ u ∈ Xw, m_sep / 2 ≤ dist z u := fun z hz u hu ↦ by
    rcases hz with hz₁ | hz₃
    · obtain ⟨s, hs, hzs⟩ := htube_dist p₁ z hp₁_in.2.2.2.le hz₁
      have htri := dist_triangle s z u; rw [dist_comm s z] at htri
      linarith [hm₁ s (Or.inl hs) u hu, min_le_left m₁ m₂]
    · obtain ⟨s, hs, hzs⟩ := htube_dist p₂ z hp₂_in.2.2.2.le hz₃
      have htri := dist_triangle s z u; rw [dist_comm s z] at htri
      linarith [hm₁ s (Or.inr hs) u hu, min_le_left m₁ m₂]
  have hT_dist₂₄ : ∀ z ∈ T₂ ∪ T₄, ∀ u ∈ X, m_sep / 2 ≤ dist z u := fun z hz u hu ↦ by
    rcases hz with hz₂ | hz₄
    · obtain ⟨s, hs, hzs⟩ := htube_dist q₁ z hq₁_in.2.2.2.le hz₂
      have htri := dist_triangle s z u; rw [dist_comm s z] at htri
      linarith [hm₂ s (Or.inl hs) u hu, min_le_right m₁ m₂]
    · obtain ⟨s, hs, hzs⟩ := htube_dist q₂ z hq₂_in.2.2.2.le hz₄
      have htri := dist_triangle s z u; rw [dist_comm s z] at htri
      linarith [hm₂ s (Or.inr hs) u hu, min_le_right m₁ m₂]
  have htd {z₁ z₂ : ℂ} (h : 2 * r₀ < z₂.re - z₁.re) : Disjoint (tube z₁) (tube z₂) :=
    disjoint_left.mpr fun z h₁ h₂ ↦ by linarith [h₁.1.2, h₂.1.1]
  have hT₁₂ : Disjoint T₁ T₂ := htd hr₀_g.1.1; have hT₂₃ : Disjoint T₂ T₃ := htd hr₀_g.1.2
  have hT₃₄ : Disjoint T₃ T₄ := htd hr₀_g.2
  have hT₁₃ : Disjoint T₁ T₃ := htd (z₁ := p₁) (z₂ := p₂) (by linarith)
  have hT₁₄ : Disjoint T₁ T₄ := htd (z₁ := p₁) (z₂ := q₂) (by linarith)
  have hT₂₄ : Disjoint T₂ T₄ := htd (z₁ := q₁) (z₂ := q₂) (by linarith)
  have htube_R {z₀ : ℂ} (h1 : -B + r₀ ≤ z₀.re) (h2 : z₀.re + r₀ ≤ B) (h3 : -B + r₀ ≤ z₀.im) :
      tube z₀ ⊆ R := fun z ⟨⟨hl, hr⟩, ⟨hb, ht⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, ht⟩⟩
  have hT₁R : T₁ ⊆ R := htube_R (by linarith) (by linarith) (by linarith)
  have hT₂R : T₂ ⊆ R := htube_R (by linarith) (by linarith) (by linarith)
  have hT₃R : T₃ ⊆ R := htube_R (by linarith) (by linarith) (by linarith)
  have hT₄R : T₄ ⊆ R := htube_R (by linarith) (by linarith) (by linarith)
  have hXXw_intR : X ∪ Xw ⊆ interior R := by
    rw [Complex.interior_reProdIm, interior_Icc]
    intro z hz; obtain ⟨h1, h2, h3, h4⟩ := hrect z hz; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  obtain ⟨δ_R, hδ_R0, hδ_Rsub⟩ :=
    (hXc.union hXw_comp).exists_cthickening_subset_open isOpen_interior hXXw_intR
  set d : ℝ := min (m_sep / 8) (δ_R / 3)
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨J, ε₀, hε₀, hJ, hε₀_sub, hJ_sub⟩ :=
    exists_isJordanCurve_cthickening_subset_thickening hXc hXconn hXfull hd0
  set P₁ := ball p₁ (r₀ / 2); set P₂ := ball p₂ (r₀ / 2)
  set V₁ := ball q₁ (r₀ / 2); set V₂ := ball q₂ (r₀ / 2)
  have hcl_tube (z₀ : ℂ) (htop : r₀ ≤ B - z₀.im) :
      closure (ball z₀ (r₀ / 2)) ⊆ tube z₀ := fun z hz ↦ by
    have hle := mem_closedBall_iff_norm.mp (closure_ball_subset_closedBall hz)
    have hre := abs_le.mp
      (by simpa [Complex.sub_re] using (Complex.abs_re_le_norm (z - z₀)).trans hle)
    have him := abs_le.mp
      (by simpa [Complex.sub_im] using (Complex.abs_im_le_norm (z - z₀)).trans hle)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hP₁_sub : closure P₁ ⊆ T₁ := hcl_tube p₁ hr₀_t.1.1
  have hV₁_sub : closure V₁ ⊆ T₂ := hcl_tube q₁ hr₀_t.1.2
  have hP₂_sub : closure P₂ ⊆ T₃ := hcl_tube p₂ hr₀_t.2.1
  have hV₂_sub : closure V₂ ⊆ T₄ := hcl_tube q₂ hr₀_t.2.2
  have hJ_fr := isJordanCurve_and_filledHull_frontier_reProdIm
    (xL := -B) (xR := B) (yB := -B) (yT := B) (by linarith) (by linarith)
  have hsep_R := curveSeparates_frontier_reProdIm_top
    (xL := -B) (xR := B) (yB := -B) (yT := B) hp₁_in.1 hord₁ hord₂ hord₃ hq₂_in.2.1 (by linarith)
  refine ⟨w, J, ε₀, d, p₁, p₂, q₁, q₂, P₁, P₂, V₁, V₂, hw0, hJ, hε₀, hd0,
    hp₁_fr, hp₂_fr, hq₁_fr, hq₂_fr, isOpen_ball, isOpen_ball, isOpen_ball, isOpen_ball,
    mem_ball_self (half_pos hr₀), mem_ball_self (half_pos hr₀),
    mem_ball_self (half_pos hr₀), mem_ball_self (half_pos hr₀),
    hT₁₃.mono (subset_closure.trans hP₁_sub) (subset_closure.trans hP₂_sub),
    hT₁₂.mono (subset_closure.trans hP₁_sub) (subset_closure.trans hV₁_sub),
    hT₁₄.mono (subset_closure.trans hP₁_sub) (subset_closure.trans hV₂_sub),
    hT₂₃.symm.mono (subset_closure.trans hP₂_sub) (subset_closure.trans hV₁_sub),
    hT₃₄.mono (subset_closure.trans hP₂_sub) (subset_closure.trans hV₂_sub),
    hT₂₄.mono (subset_closure.trans hV₁_sub) (subset_closure.trans hV₂_sub),
    hε₀_sub, fun w' hw' ↦ ?_⟩
  have hdist_add {u x : ℂ} : dist (u + w') (x + w) ≤ dist u x + dist w' w := by
    have htri := dist_triangle (u + w') (x + w') (x + w)
    have h1 : dist (u + w') (x + w') = dist u x := by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]
    have h2 : dist (x + w') (x + w) = dist w' w := by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
    linarith
  have hQ_R : filledHull J ⊆ R := fun z hz ↦ by
    obtain ⟨x, hx, hzx⟩ := mem_thickening_iff.mp (hJ_sub hz)
    exact interior_subset (hδ_Rsub (mem_cthickening_of_dist_le z x δ_R (X ∪ Xw) (Or.inl hx)
      (by linarith [min_le_right (m_sep / 8) (δ_R / 3)])))
  have hQw'_R : (· + w') '' filledHull J ⊆ R := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hzx⟩ := mem_thickening_iff.mp (hJ_sub hz)
    exact interior_subset (hδ_Rsub (mem_cthickening_of_dist_le _ _ δ_R (X ∪ Xw)
      (Or.inr (mem_image_of_mem _ hx))
      (by linarith [hdist_add (u := z) (x := x), min_le_right (m_sep / 8) (δ_R / 3)])))
  have hT₁₃_disj : Disjoint (T₁ ∪ T₃) ((· + w') '' filledHull J) :=
    disjoint_left.mpr fun z hzT ⟨u, huQ, huz⟩ ↦ by
      obtain ⟨x, hxX, hux⟩ := mem_thickening_iff.mp (hJ_sub huQ)
      have hd_uz : dist z (x + w) ≤ dist u x + dist w' w := by
        simpa [show u + w' = z from huz] using hdist_add (u := u) (x := x)
      linarith [hT_dist₁₃ z hzT (x + w) (mem_image_of_mem _ hxX),
        min_le_left (m_sep / 8) (δ_R / 3)]
  have hT₂₄_disj : Disjoint (T₂ ∪ T₄) (filledHull J) :=
    disjoint_left.mpr fun z hzT hzQ ↦ by
      obtain ⟨x, hxX, hzx⟩ := mem_thickening_iff.mp (hJ_sub hzQ)
      linarith [hT_dist₂₄ z hzT x hxX, min_le_left (m_sep / 8) (δ_R / 3)]
  refine ⟨hT₁₃_disj.mono_left (union_subset_union hP₁_sub hP₂_sub),
    hT₂₄_disj.mono_left (union_subset_union hV₁_sub hV₂_sub),
    fun {K₁ K₂ p₁' p₂' q₁' q₂'} hK₁c hK₁conn hK₁sub hp₁'P hp₂'P hp₁'K hp₂'K
        hK₂c hK₂conn hK₂sub hq₁'V hq₂'V hq₁'K hq₂'K ↦ ?_⟩
  obtain ⟨z, hz₁, hz₂⟩ :=
    hJ_fr.1.inter_nonempty_of_curveSeparates_of_subset_filledHull hsep_R
      (((htube_comp p₁).union hK₁c).union (htube_comp p₂))
      (IsConnected.union ⟨_, Or.inr hp₂'K, hP₂_sub (subset_closure hp₂'P)⟩
        (IsConnected.union ⟨_, hP₁_sub (subset_closure hp₁'P), hp₁'K⟩
          (htube_conn p₁ hp₁_in.2.2.2.le) hK₁conn) (htube_conn p₂ hp₂_in.2.2.2.le))
      (hJ_fr.2.symm ▸ union_subset (union_subset hT₁R (hK₁sub.trans hQ_R)) hT₃R)
      (((htube_comp q₁).union hK₂c).union (htube_comp q₂))
      (IsConnected.union ⟨_, Or.inr hq₂'K, hV₂_sub (subset_closure hq₂'V)⟩
        (IsConnected.union ⟨_, hV₁_sub (subset_closure hq₁'V), hq₁'K⟩
          (htube_conn q₁ hq₁_in.2.2.2.le) hK₂conn) (htube_conn q₂ hq₂_in.2.2.2.le))
      (hJ_fr.2.symm ▸ union_subset (union_subset hT₂R (hK₂sub.trans hQw'_R)) hT₄R)
      (Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hp₁_in.2.2.2], le_rfl⟩⟩))
      (Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hp₂_in.2.2.2], le_rfl⟩⟩)
      (Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hq₁_in.2.2.2], le_rfl⟩⟩))
      (Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hq₂_in.2.2.2], le_rfl⟩⟩)
  have hz_not_T₁₃ : z ∉ T₁ ∪ T₃ := fun hzT ↦ by
    rcases hz₂ with (hzT₂ | hzK₂) | hzT₄
    · exact hzT.elim (fun h1 ↦ disjoint_left.mp hT₁₂ h1 hzT₂)
        (fun h3 ↦ disjoint_left.mp hT₂₃ hzT₂ h3)
    · exact disjoint_left.mp hT₁₃_disj hzT (hK₂sub hzK₂)
    · exact hzT.elim (fun h1 ↦ disjoint_left.mp hT₁₄ h1 hzT₄)
        (fun h3 ↦ disjoint_left.mp hT₃₄ h3 hzT₄)
  have hzK₁ : z ∈ K₁ := hz₁.elim (fun h ↦ h.resolve_left fun h1 ↦ hz_not_T₁₃ (Or.inl h1))
    (fun h3 ↦ (hz_not_T₁₃ (Or.inr h3)).elim)
  have hzK₂ : z ∈ K₂ := hz₂.elim (fun h ↦ h.resolve_left fun h2 ↦
      disjoint_left.mp hT₂₄_disj (Or.inl h2) (hK₁sub hzK₁))
    (fun h4 ↦ (disjoint_left.mp hT₂₄_disj (Or.inr h4) (hK₁sub hzK₁)).elim)
  exact ⟨z, hzK₁, hzK₂⟩

/-- **Stable linked Jordan enclosure for a nonconvex full planar continuum.**
Let `X ⊆ ℂ` be compact, connected, full (`IsConnected Xᶜ`), and nonconvex (`¬ Convex ℝ X`).
Then there exist a nonzero translation vector `w : ℂ`, a Jordan curve `J ⊆ ℂ`, margins `ε₀, η₀ > 0`,
boundary points `p₁, p₂ ∈ frontier X` and `q₁, q₂ ∈ frontier ((· + w) '' X)`, and pairwise disjoint
open neighborhoods `P₁, P₂, V₁, V₂` of these four points such that:
1. `Metric.cthickening ε₀ X ⊆ jordanInside J`;
2. for every `w'` with `dist w' w < η₀`, `closure P₁ ∪ closure P₂` is disjoint from
   `(· + w') '' filledHull J`, and `closure V₁ ∪ closure V₂` is disjoint from `filledHull J`;
3. for every `w'` with `dist w' w < η₀`, any compact connected `K₁ ⊆ filledHull J` meeting both
   `P₁` and `P₂` intersects any compact connected `K₂ ⊆ (· + w') '' filledHull J` meeting both
   `V₁` and `V₂`. -/
theorem exists_stable_linked_jordan_enclosure {X : Set ℂ}
    (hXc : IsCompact X) (hXconn : IsConnected X) (hXfull : IsConnected Xᶜ)
    (hXnc : ¬ Convex ℝ X) :
    ∃ (w : ℂ) (J : Set ℂ) (ε₀ η₀ : ℝ) (p₁ p₂ q₁ q₂ : ℂ) (P₁ P₂ V₁ V₂ : Set ℂ),
      w ≠ 0 ∧ IsJordanCurve J ∧ 0 < ε₀ ∧ 0 < η₀ ∧
      p₁ ∈ frontier X ∧ p₂ ∈ frontier X ∧
      q₁ ∈ frontier ((· + w) '' X) ∧ q₂ ∈ frontier ((· + w) '' X) ∧
      IsOpen P₁ ∧ IsOpen P₂ ∧ IsOpen V₁ ∧ IsOpen V₂ ∧
      p₁ ∈ P₁ ∧ p₂ ∈ P₂ ∧ q₁ ∈ V₁ ∧ q₂ ∈ V₂ ∧
      Disjoint P₁ P₂ ∧ Disjoint P₁ V₁ ∧ Disjoint P₁ V₂ ∧
      Disjoint P₂ V₁ ∧ Disjoint P₂ V₂ ∧ Disjoint V₁ V₂ ∧
      Metric.cthickening ε₀ X ⊆ jordanInside J ∧
      ∀ w' : ℂ, dist w' w < η₀ →
        Disjoint (closure P₁ ∪ closure P₂) ((· + w') '' filledHull J) ∧
        Disjoint (closure V₁ ∪ closure V₂) (filledHull J) ∧
        ∀ {K₁ K₂ : Set ℂ} {p₁' p₂' q₁' q₂' : ℂ},
          IsCompact K₁ → IsConnected K₁ → K₁ ⊆ filledHull J →
          p₁' ∈ P₁ → p₂' ∈ P₂ → p₁' ∈ K₁ → p₂' ∈ K₁ →
          IsCompact K₂ → IsConnected K₂ → K₂ ⊆ (· + w') '' filledHull J →
          q₁' ∈ V₁ → q₂' ∈ V₂ → q₁' ∈ K₂ → q₂' ∈ K₂ →
          (K₁ ∩ K₂).Nonempty := by
  obtain ⟨u, y, a, b, hu, hab, hX'im, haX', hbX', hgap⟩ :=
    exists_support_gap_of_not_convex hXc hXconn hXfull hXnc
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact one_pos)
  let T : ℂ ≃ᵢ ℂ :=
    { toFun := fun z ↦ u * (z - y), invFun := fun z ↦ y + u⁻¹ * z
      left_inv := fun z ↦ by dsimp only; rw [inv_mul_cancel_left₀ hu0, add_sub_cancel]
      right_inv := fun z ↦ by dsimp only; rw [add_sub_cancel_left, mul_inv_cancel_left₀ hu0]
      isometry_toFun := Isometry.of_dist_eq fun z₁ z₂ ↦ by
        simp only [dist_eq_norm, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, hu, one_mul] }
  obtain ⟨w', J', ε₀, η₀, p₁', p₂', q₁', q₂', P₁', P₂', V₁', V₂',
    hw'0, hJ', hε₀, hη₀, hp₁'fr, hp₂'fr, hq₁'fr, hq₂'fr,
    hP₁'o, hP₂'o, hV₁'o, hV₂'o, hp₁'P, hp₂'P, hq₁'V, hq₂'V,
    hd1, hd2, hd3, hd4, hd5, hd6, hε₀_sub, hmain⟩ :=
    exists_stable_linked_jordan_enclosure_normalized (hXc.image T.continuous)
      (hXconn.image T T.continuous.continuousOn)
      ((Set.image_compl_eq T.bijective).symm ▸ hXfull.image T T.continuous.continuousOn) hab
      hX'im haX' hbX' hgap
  set w : ℂ := u⁻¹ * w'; let e : ℂ ≃ₜ ℂ := T.symm.toHomeomorph; set J : Set ℂ := T.symm '' J'
  have hT_trans (S : Set ℂ) (t : ℂ) :
      T.symm '' ((· + t) '' S) = (· + u⁻¹ * t) '' (T.symm '' S) := by
    rw [← image_comp, ← image_comp]
    exact image_congr fun s _ ↦ by change y + u⁻¹ * (s + t) = y + u⁻¹ * s + u⁻¹ * t; ring
  have hJ_hull : filledHull J = T.symm '' filledHull J' := (image_filledHull_homeomorph e J').symm
  have hJ_in : jordanInside J = T.symm '' jordanInside J' :=
    (image_jordanInside_homeomorph e J').symm
  have hX_symm : X = T.symm '' (T '' X) := (T.symm_image_image X).symm
  have hXw_symm : (· + w) '' X = T.symm '' ((· + w') '' (T '' X)) := by rw [hT_trans, ← hX_symm]
  have himg_cl (S : Set ℂ) : closure (T.symm '' S) = T.symm '' closure S := (e.image_closure S).symm
  refine ⟨w, J, ε₀, η₀, T.symm p₁', T.symm p₂', T.symm q₁', T.symm q₂',
    T.symm '' P₁', T.symm '' P₂', T.symm '' V₁', T.symm '' V₂',
    mul_ne_zero (inv_ne_zero hu0) hw'0, hJ'.image_homeomorph e, hε₀, hη₀,
    hX_symm.symm ▸ (e.image_frontier _ ▸ mem_image_of_mem _ hp₁'fr),
    hX_symm.symm ▸ (e.image_frontier _ ▸ mem_image_of_mem _ hp₂'fr),
    hXw_symm.symm ▸ (e.image_frontier _ ▸ mem_image_of_mem _ hq₁'fr),
    hXw_symm.symm ▸ (e.image_frontier _ ▸ mem_image_of_mem _ hq₂'fr),
    e.isOpenMap _ hP₁'o, e.isOpenMap _ hP₂'o, e.isOpenMap _ hV₁'o, e.isOpenMap _ hV₂'o,
    mem_image_of_mem _ hp₁'P, mem_image_of_mem _ hp₂'P,
    mem_image_of_mem _ hq₁'V, mem_image_of_mem _ hq₂'V,
    Set.disjoint_image_of_injective T.symm.injective hd1,
    Set.disjoint_image_of_injective T.symm.injective hd2,
    Set.disjoint_image_of_injective T.symm.injective hd3,
    Set.disjoint_image_of_injective T.symm.injective hd4,
    Set.disjoint_image_of_injective T.symm.injective hd5,
    Set.disjoint_image_of_injective T.symm.injective hd6, ?_, fun v hv ↦ ?_⟩
  · rw [hJ_in]
    intro z hz
    have hTz : T z ∈ Metric.cthickening ε₀ (T '' X) := by
      rw [mem_cthickening_iff] at hz ⊢; rwa [Metric.infEDist_image T.isometry]
    simpa [T.symm_apply_apply] using mem_image_of_mem T.symm (hε₀_sub hTz)
  · have huv : dist (u * v) w' < η₀ := by
      have : dist (u * v) w' = dist v w := by
        rw [dist_eq_norm, dist_eq_norm,
          show u * v - w' = u * (v - w) by simp [w, mul_sub, mul_inv_cancel_left₀ hu0],
          norm_mul, hu, one_mul]
      rwa [this]
    obtain ⟨hdisjP, hdisjV, hcross⟩ := hmain (u * v) huv
    have hQ_trans : (· + v) '' filledHull J = T.symm '' ((· + u * v) '' filledHull J') := by
      rw [hJ_hull, hT_trans, inv_mul_cancel_left₀ hu0]
    refine ⟨by rw [himg_cl, himg_cl, ← image_union, hQ_trans]
               exact Set.disjoint_image_of_injective T.symm.injective hdisjP,
      by rw [himg_cl, himg_cl, ← image_union, hJ_hull]
         exact Set.disjoint_image_of_injective T.symm.injective hdisjV,
      fun hK₁c hK₁conn hK₁sub hp₁'P hp₂'P hp₁'K hp₂'K
          hK₂c hK₂conn hK₂sub hq₁'V hq₂'V hq₁'K hq₂'K ↦ ?_⟩
    have hmem_symm {S : Set ℂ} {x : ℂ} (hx : x ∈ T.symm '' S) : T x ∈ S := by
      obtain ⟨s, hs, rfl⟩ := hx; simpa using hs
    obtain ⟨z', ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hz12⟩⟩ := hcross
      (hK₁c.image T.continuous) (hK₁conn.image T T.continuous.continuousOn)
      (by rintro _ ⟨z, hz, rfl⟩; obtain ⟨z', hz', rfl⟩ := hJ_hull ▸ hK₁sub hz; simpa using hz')
      (hmem_symm hp₁'P) (hmem_symm hp₂'P) (mem_image_of_mem T hp₁'K) (mem_image_of_mem T hp₂'K)
      (hK₂c.image T.continuous) (hK₂conn.image T T.continuous.continuousOn)
      (by rintro _ ⟨z, hz, rfl⟩; obtain ⟨z', hz', rfl⟩ := hQ_trans ▸ hK₂sub hz; simpa using hz')
      (hmem_symm hq₁'V) (hmem_symm hq₂'V) (mem_image_of_mem T hq₁'K) (mem_image_of_mem T hq₂'K)
    exact ⟨z₁, hz₁, T.injective hz12 ▸ hz₂⟩

/-- **Stable linked translates of nonconvex full planar continua.**
Let `X ⊆ ℂ` be compact, connected, full (`IsConnected Xᶜ`), and not convex (`¬ Convex ℝ X`).
Then there exist `t₀ ≠ 0`, `η > 0`, and `δ > 0` such that for every compact connected `Y ⊆ ℂ`
with `Y ⊆ Metric.thickening δ X` and `X ⊆ Metric.thickening δ Y`, and every `t : ℂ` with
`dist t t₀ < η`, `(Y ∩ ((· + t) '' Y)).Nonempty`. -/
theorem exists_stable_linked_translate {X : Set ℂ}
    (hXc : IsCompact X) (hXconn : IsConnected X) (hXfull : IsConnected Xᶜ)
    (hXnc : ¬ Convex ℝ X) :
    ∃ (t₀ : ℂ) (η δ : ℝ), t₀ ≠ 0 ∧ 0 < η ∧ 0 < δ ∧
      ∀ {Y : Set ℂ}, IsCompact Y → IsConnected Y →
        Y ⊆ Metric.thickening δ X → X ⊆ Metric.thickening δ Y →
        ∀ t : ℂ, dist t t₀ < η → (Y ∩ ((· + t) '' Y)).Nonempty := by
  obtain ⟨w, J, ε₀, η₀, p₁, p₂, q₁, q₂, P₁, P₂, V₁, V₂, hw0, _, hε₀, hη₀,
    hp₁fr, hp₂fr, hq₁fr, hq₂fr, hP₁o, hP₂o, hV₁o, hV₂o, hp₁P, hp₂P, hq₁V, hq₂V,
    -, -, -, -, -, -, hε₀_sub, hmain⟩ :=
    exists_stable_linked_jordan_enclosure hXc hXconn hXfull hXnc
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hP₁o p₁ hp₁P
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hP₂o p₂ hp₂P
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.isOpen_iff.mp hV₁o q₁ hq₁V
  obtain ⟨r₄, hr₄, hball₄⟩ := Metric.isOpen_iff.mp hV₂o q₂ hq₂V
  set δ : ℝ := min (min ε₀ (min r₁ r₂)) (min (r₃ / 2) (r₄ / 2))
  have hδ0 : 0 < δ := lt_min (lt_min hε₀ (lt_min hr₁ hr₂)) (lt_min (by positivity) (by positivity))
  set η : ℝ := min η₀ δ
  have hXw_cl : IsClosed ((· + w) '' X) := (hXc.image (continuous_id.add continuous_const)).isClosed
  obtain ⟨x₁, hx₁X, hx₁w⟩ : q₁ ∈ (· + w) '' X := hXw_cl.closure_eq ▸ hq₁fr.1
  obtain ⟨x₂, hx₂X, hx₂w⟩ : q₂ ∈ (· + w) '' X := hXw_cl.closure_eq ▸ hq₂fr.1
  refine ⟨w, η, δ, hw0, lt_min hη₀ hδ0, hδ0, fun {Y} hYc hYconn hYX hXY t ht ↦ ?_⟩
  have hY_sub : Y ⊆ filledHull J :=
    hYX.trans ((thickening_subset_cthickening δ X).trans
      ((cthickening_mono ((min_le_left _ _).trans (min_le_left _ _)) X).trans
        (hε₀_sub.trans (jordanInside_subset_filledHull J))))
  obtain ⟨p₁', hp₁'Y, hp₁'d⟩ := mem_thickening_iff.mp (hXY (hXc.isClosed.closure_eq ▸ hp₁fr.1))
  obtain ⟨p₂', hp₂'Y, hp₂'d⟩ := mem_thickening_iff.mp (hXY (hXc.isClosed.closure_eq ▸ hp₂fr.1))
  obtain ⟨y₁, hy₁Y, hy₁d⟩ := mem_thickening_iff.mp (hXY hx₁X)
  obtain ⟨y₂, hy₂Y, hy₂d⟩ := mem_thickening_iff.mp (hXY hx₂X)
  have htδ : dist t w < δ := ht.trans_le (min_le_right _ _)
  have hV_mem {x y q : ℂ} {r : ℝ} (hxw : x + w = q) (hxy : dist x y < δ) (hδr : δ ≤ r / 2) :
      dist (y + t) q < r := by
    rw [← hxw]
    have htri := dist_triangle (y + t) (x + t) (x + w)
    have h1 : dist (y + t) (x + t) = dist x y := by
      rw [dist_comm x y, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]
    have h2 : dist (x + t) (x + w) = dist t w := by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
    linarith
  have hp₁'P : p₁' ∈ P₁ := hball₁ (mem_ball.mpr <| by
    rw [dist_comm p₁' p₁]
    exact hp₁'d.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hp₂'P : p₂' ∈ P₂ := hball₂ (mem_ball.mpr <| by
    rw [dist_comm p₂' p₂]
    exact hp₂'d.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  exact (hmain t (ht.trans_le (min_le_left _ _))).2.2 hYc hYconn hY_sub
    hp₁'P hp₂'P hp₁'Y hp₂'Y (hYc.image (continuous_id.add continuous_const))
    (hYconn.image _ (continuous_id.add continuous_const).continuousOn) (image_mono hY_sub)
    (hball₃ (mem_ball.mpr (hV_mem hx₁w hy₁d ((min_le_right _ _).trans (min_le_left _ _)))))
    (hball₄ (mem_ball.mpr (hV_mem hx₂w hy₂d ((min_le_right _ _).trans (min_le_right _ _)))))
    (mem_image_of_mem _ hy₁Y) (mem_image_of_mem _ hy₂Y)

/-- **Hausdorff-distance form of `TauCeti.exists_stable_linked_translate`.**
Let `X ⊆ ℂ` be compact, connected, full (`IsConnected Xᶜ`), and not convex (`¬ Convex ℝ X`).
Then there exist `t₀ ≠ 0`, `η > 0`, and `δ > 0` such that for every compact connected `Y ⊆ ℂ`
with `Metric.hausdorffEDist Y X < ENNReal.ofReal δ` and every `t : ℂ` with `dist t t₀ < η`,
`(Y ∩ ((· + t) '' Y)).Nonempty`. -/
theorem exists_stable_linked_translate_hausdorffEDist {X : Set ℂ}
    (hXc : IsCompact X) (hXconn : IsConnected X) (hXfull : IsConnected Xᶜ)
    (hXnc : ¬ Convex ℝ X) :
    ∃ (t₀ : ℂ) (η δ : ℝ), t₀ ≠ 0 ∧ 0 < η ∧ 0 < δ ∧
      ∀ {Y : Set ℂ}, IsCompact Y → IsConnected Y →
        Metric.hausdorffEDist Y X < ENNReal.ofReal δ →
        ∀ t : ℂ, dist t t₀ < η → (Y ∩ ((· + t) '' Y)).Nonempty := by
  obtain ⟨t₀, η, δ, ht₀, hη, hδ, hmain⟩ :=
    exists_stable_linked_translate hXc hXconn hXfull hXnc
  refine ⟨t₀, η, δ, ht₀, hη, hδ, fun {Y} hYc hYconn hH t ht ↦
    hmain hYc hYconn
      (fun y hy ↦ mem_thickening_iff_infEDist_lt.mpr
        ((Metric.infEDist_le_hausdorffEDist_of_mem hy).trans_lt hH))
      (fun x hx ↦ mem_thickening_iff_infEDist_lt.mpr
        ((Metric.infEDist_le_hausdorffEDist_of_mem hx).trans_lt
          (by rwa [Metric.hausdorffEDist_comm])))
      t ht⟩

/-! ### 4. Concrete non-vacuity witness -/

/-- **Non-vacuity witness**: the L-shaped union of `[0, 1]` and `[0, I]` in `ℂ` is a compact,
connected, full (`IsConnected Xᶜ`), nonconvex planar continuum, satisfying all hypotheses of
`TauCeti.exists_stable_linked_translate`. -/
theorem exists_nonconvex_full_planar_continuum :
    ∃ X : Set ℂ, IsCompact X ∧ IsConnected X ∧ IsConnected Xᶜ ∧ ¬ Convex ℝ X := by
  set L : Set ℂ := segment ℝ (0 : ℂ) 1 ∪ segment ℝ (0 : ℂ) Complex.I
  have hseg_c : ∀ a b : ℂ, IsCompact (segment ℝ a b) := fun a b ↦ by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  have hmem_L : ∀ z : ℂ, z ∈ L ↔
      (0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = 0) ∨ (z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ 1) := fun z ↦ by
    simp only [L, mem_union, segment_eq_image]
    refine ⟨?_, fun h ↦ h.elim (fun ⟨h0, h1, him⟩ ↦
        Or.inl ⟨z.re, ⟨h0, h1⟩, Complex.ext (by simp) (by simp [him])⟩)
      (fun ⟨hre, h0, h1⟩ ↦ Or.inr ⟨z.im, ⟨h0, h1⟩, Complex.ext (by simp [hre]) (by simp)⟩)⟩
    rintro (⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    · exact Or.inl ⟨by simpa using ht0, by simpa using ht1, by simp⟩
    · exact Or.inr ⟨by simp, by simpa using ht0, by simpa using ht1⟩
  have hLnc : ¬ Convex ℝ L := fun hconv ↦ by
    have hmid : (1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • Complex.I ∈ L :=
      hconv (Or.inl (right_mem_segment ℝ 0 1)) (Or.inr (right_mem_segment ℝ 0 Complex.I))
        (by norm_num) (by norm_num) (by norm_num)
    rcases (hmem_L _).mp hmid with ⟨_, _, him⟩ | ⟨hre, _, _⟩
    · norm_num [Complex.smul_im] at him
    · norm_num [Complex.smul_re] at hre
  have hLfull : IsConnected Lᶜ := by
    set H₁ : Set ℂ := {z : ℂ | z.re < 0}; set H₂ : Set ℂ := {z : ℂ | z.im < 0}
    set H₃ : Set ℂ := {z : ℂ | 1 < z.re}; set H₄ : Set ℂ := {z : ℂ | 1 < z.im}
    set H₅ : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
    have hLc_eq : Lᶜ = (((H₁ ∪ H₂) ∪ H₃) ∪ H₄) ∪ H₅ := by
      ext z
      simp only [mem_compl_iff, hmem_L, mem_union, mem_inter_iff,
        H₁, H₂, H₃, H₄, H₅, mem_ofPred_eq]
      refine ⟨fun h ↦ ?_, fun h₁ h₂ ↦ by
        rcases h₁ with ((((h1 | h2) | h3) | h4) | ⟨h1, h2⟩) <;>
          rcases h₂ with ⟨a1, a2, a3⟩ | ⟨b1, b2, b3⟩ <;> linarith⟩
      by_cases h1 : z.re < 0; · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      by_cases h2 : z.im < 0; · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      by_cases h3 : 1 < z.re; · exact Or.inl (Or.inl (Or.inr h3))
      by_cases h4 : 1 < z.im; · exact Or.inl (Or.inr h4)
      push Not at h1 h2 h3 h4
      exact Or.inr ⟨lt_of_le_of_ne h1 fun heq ↦ h (Or.inr ⟨heq.symm, h2, h4⟩),
        lt_of_le_of_ne h2 fun heq ↦ h (Or.inl ⟨h1, h3, heq.symm⟩)⟩
    rw [hLc_eq]
    have hc₁₂ := IsConnected.union ⟨-1 - Complex.I, by simp, by simp⟩
      ((convex_halfSpace_re_lt 0).isConnected ⟨-1 - Complex.I, by simp⟩)
      ((convex_halfSpace_im_lt 0).isConnected ⟨-1 - Complex.I, by simp⟩)
    have hc₁₂₃ := IsConnected.union ⟨2 - Complex.I, Or.inr (by simp), by simp⟩ hc₁₂
      ((convex_halfSpace_re_gt 1).isConnected ⟨2 - Complex.I, by simp⟩)
    have hc₁₂₃₄ := IsConnected.union
      ⟨-1 + 2 * Complex.I, Or.inl (Or.inl (by simp)), by simp⟩ hc₁₂₃
      ((convex_halfSpace_im_gt 1).isConnected ⟨-1 + 2 * Complex.I, by simp⟩)
    exact IsConnected.union
      ⟨2 + Complex.I, Or.inl (Or.inr (by simp [H₃])), by simp [H₅]⟩ hc₁₂₃₄
      (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isConnected
        ⟨2 + Complex.I, by simp⟩)
  exact ⟨L, (hseg_c 0 1).union (hseg_c 0 Complex.I),
    IsConnected.union ⟨0, left_mem_segment ℝ 0 1, left_mem_segment ℝ 0 Complex.I⟩
      ((convex_segment (0 : ℂ) 1).isConnected ⟨0, left_mem_segment ℝ 0 1⟩)
      ((convex_segment (0 : ℂ) Complex.I).isConnected ⟨0, left_mem_segment ℝ 0 Complex.I⟩),
    hLfull, hLnc⟩

end TauCeti
