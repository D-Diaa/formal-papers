module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.AnnulusCollarTwist
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceDescent

import PaperLib.Topology.Circle.MapDegree
import PaperLib.Topology.SurfaceMappingClass.AnnulusStripCover
import PaperLib.Topology.SurfaceMappingClass.AnnulusTheorem
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Seam Chart Sub-Collars, Isotopy Extension, and Twist Identification

Reusable chart-level infrastructure for manipulating self-homeomorphisms near the seam curves
`handleSeamCurve g i` on `HandleSurface g`:

1. `TopologicalSpace.extendAmbientIsotopyToChart`: extends an ambient isotopy of `ℂ` supported
   inside `{r₁ < ‖w‖ < r₂} ⊆ seamChartTarget` by the identity outside `φ.symm '' {r₁ < ‖w‖ < r₂}`.
2. `TopologicalSpace.collarCircleIsotopyOnAnnulus`: tapers a circle ambient isotopy radially to
   the identity outside `{r₁ < ‖w‖ < r₂}` while realizing it on `{‖w‖ = r₀}`.
3. `TopologicalSpace.zero_mem_jordanInside_of_homotopy_id`: shows `0 ∈ jordanInside (range g)`
   when `g : C(Circle, ℂ)` is injective, avoids `0`, and `g / ‖g‖` is homotopic to `id`.
4. `TopologicalSpace.seamInvChart`, `TopologicalSpace.chartSubCollar`,
   `TopologicalSpace.isAnnularCollar_chartSubCollar`,
   `TopologicalSpace.mk_twist_chartSubCollar_pos_eq`,
   `TopologicalSpace.mk_twist_chartSubCollar_neg_eq`: identifies Dehn twists supported on one-sided
   sub-collars `{1 ≤ ‖w‖ ≤ r₀}` (on either the positive or negative side of `handleSeamCurve g i`)
   with the canonical seam Dehn twist class along `handleSeamCollar g i`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### Section 1: Chart Isotopy Extension, Collar Rotation, and Winding Inclusion -/

section ChartTools

/-- Extend an ambient isotopy `H` of `ℂ` supported inside `{r₁ < ‖w‖ < r₂} ⊆ seamChartTarget`
along a chart `φ : OpenPartialHomeomorph (HandleSurface g) ℂ` with `φ.target = seamChartTarget`,
fixing the complement of `φ.symm '' {r₁ < ‖w‖ < r₂}` pointwise. -/
theorem extendAmbientIsotopyToChart {g : ℕ} (φ : OpenPartialHomeomorph (HandleSurface g) ℂ)
    (hφ : φ.target = seamChartTarget) {r₁ r₂ : ℝ}
    (hr₁ : (1 / 2 : ℝ) < r₁) (hr₂ : r₂ < 2)
    (H : TauCeti.AmbientIsotopy ℂ)
    (hH_fix : ∀ (t : I) (w : ℂ), ‖w‖ ≤ r₁ ∨ r₂ ≤ ‖w‖ → H.toContinuousMap (t, w) = w) :
    ∃ Φ : TauCeti.AmbientIsotopy (HandleSurface g),
      (∀ (t : I) (w : ℂ), r₁ ≤ ‖w‖ → ‖w‖ ≤ r₂ →
        Φ.toContinuousMap (t, φ.symm w) = φ.symm (H.toContinuousMap (t, w))) ∧
      (∀ (t : I) (q : HandleSurface g),
        q ∉ φ.symm '' {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} → Φ.toContinuousMap (t, q) = q) := by
  let A : Set ℂ := closedAnnulus r₁ r₂
  have hA_sub : A ⊆ φ.target := fun w hw ↦ by
    rw [hφ, seamChartTarget_def, mem_ofPred_eq]
    exact ⟨hr₁.trans_le hw.1, hw.2.trans_lt hr₂⟩
  have hA_comp : CompactSpace A := isCompact_iff_compactSpace.mp (isCompact_closedAnnulus r₁ r₂)
  have hH_pres : ∀ (t : I) (w : A), H.toContinuousMap (t, w.1) ∈ A := fun t w ↦ by
    by_contra hnot
    have hinv_mem : H.symm.toContinuousMap (t, H.toContinuousMap (t, w.1)) = w.1 :=
      H.symm_apply_apply_slice t w.1
    have hout : ‖H.toContinuousMap (t, w.1)‖ ≤ r₁ ∨ r₂ ≤ ‖H.toContinuousMap (t, w.1)‖ := by
      simp only [A, mem_closedAnnulus_iff, not_and_or, not_le] at hnot
      exact hnot.imp le_of_lt le_of_lt
    have hfix' : H.symm.toContinuousMap (t, H.toContinuousMap (t, w.1)) =
        H.toContinuousMap (t, w.1) := by
      apply (H.isHomeomorph_apply t).injective
      change H.toContinuousMap (t, H.symm.toContinuousMap (t, H.toContinuousMap (t, w.1))) =
        H.toContinuousMap (t, H.toContinuousMap (t, w.1))
      rw [H.apply_symm_apply_slice, hH_fix t _ hout]
    exact hnot (by rw [← hfix', hinv_mem]; exact w.2)
  have hHsymm_pres : ∀ (t : I) (w : A), H.symm.toContinuousMap (t, w.1) ∈ A := fun t w ↦ by
    by_contra hnot
    have hout : ‖H.symm.toContinuousMap (t, w.1)‖ ≤ r₁ ∨
        r₂ ≤ ‖H.symm.toContinuousMap (t, w.1)‖ := by
      simp only [A, mem_closedAnnulus_iff, not_and_or, not_le] at hnot
      exact hnot.imp le_of_lt le_of_lt
    have hfix' := hH_fix t _ hout
    rw [H.apply_symm_apply_slice] at hfix'
    exact hnot (by rw [← hfix']; exact w.2)
  let H_A : TauCeti.AmbientIsotopy A :=
    { toFun := fun p ↦ ⟨H.toContinuousMap (p.1, p.2.1), hH_pres p.1 p.2⟩
      continuous_toFun :=
        (H.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left' := fun w ↦ Subtype.ext (H.map_zero_left w.1)
      isHomeomorph_total' :=
        ({ toFun := fun p : I × A ↦ (p.1, ⟨H.toContinuousMap (p.1, p.2.1), hH_pres p.1 p.2⟩)
           invFun := fun p : I × A ↦
             (p.1, ⟨H.symm.toContinuousMap (p.1, p.2.1), hHsymm_pres p.1 p.2⟩)
           left_inv := fun ⟨t, w⟩ ↦ Prod.ext rfl (Subtype.ext (H.symm_apply_apply_slice t w.1))
           right_inv := fun ⟨t, w⟩ ↦ Prod.ext rfl (Subtype.ext (H.apply_symm_apply_slice t w.1))
           continuous_toFun := continuous_fst.prodMk
             ((H.continuous.comp (continuous_fst.prodMk
               (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
           continuous_invFun := continuous_fst.prodMk
             ((H.symm.continuous.comp (continuous_fst.prodMk
               (continuous_subtype_val.comp continuous_snd))).subtype_mk _) } :
          (I × A) ≃ₜ (I × A)).isHomeomorph }
  let ι : A → HandleSurface g := fun w ↦ φ.symm w.1
  have hι_cont : Continuous ι :=
    φ.continuousOn_invFun.comp_continuous continuous_subtype_val fun w ↦ hA_sub w.2
  have hι_inj : Function.Injective ι := fun w₁ w₂ h ↦ Subtype.ext <| by
    have := congrArg φ h
    rwa [φ.right_inv (hA_sub w₁.2), φ.right_inv (hA_sub w₂.2)] at this
  let B : Set A := {w : A | ‖w.1‖ = r₁ ∨ ‖w.1‖ = r₂}
  have hBc_img : ι '' Bᶜ = φ.symm '' {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := by
    ext q; simp only [mem_image, mem_compl_iff, B, mem_ofPred_eq, Subtype.exists, ι]
    constructor
    · rintro ⟨w, hwA, hnot, rfl⟩
      exact ⟨w, ⟨lt_of_le_of_ne hwA.1 (fun h ↦ hnot (Or.inl h.symm)),
        lt_of_le_of_ne hwA.2 (fun h ↦ hnot (Or.inr h))⟩, rfl⟩
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      exact ⟨w, ⟨h1.le, h2.le⟩, fun h ↦ by rcases h with h | h <;> linarith, rfl⟩
  have hopen_int : IsOpen (ι '' Bᶜ) := by
    rw [hBc_img, φ.symm_image_eq_source_inter_preimage
      (fun w hw ↦ hA_sub ⟨(mem_ofPred_eq.mp hw).1.le, (mem_ofPred_eq.mp hw).2.le⟩)]
    exact φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
  have hH_A_bd : ∀ (t : I), ∀ w ∈ B, H_A.toContinuousMap (t, w) = w := fun t w hw ↦
    Subtype.ext (hH_fix t w.1 (hw.imp le_of_eq ge_of_eq))
  obtain ⟨Φ, hΦ_in, hΦ_out⟩ := TauCeti.exists_extendAmbientIsotopy_of_open_interior
    ι hι_cont hι_inj hopen_int H_A hH_A_bd
  refine ⟨Φ, fun t w h1 h2 ↦ hΦ_in t ⟨w, h1, h2⟩, fun t q hq ↦ ?_⟩
  by_cases hqr : q ∈ Set.range ι
  · obtain ⟨w, rfl⟩ := hqr
    have hwB : w ∈ B := by
      by_contra hnot
      exact hq (hBc_img ▸ ⟨w, hnot, rfl⟩)
    rw [hΦ_in t w, hH_A_bd t w hwB]
  · exact hΦ_out t hqr

/-- Piecewise-linear radial bump function on `ℝ`, equal to `0` outside `(r₁, r₂)` and `1` at
`r₀`. -/
def annulusBump (r₁ r₀ r₂ : ℝ) (r : ℝ) : I :=
  if r ≤ r₁ then 0
  else if r ≤ r₀ then
    ⟨max 0 (min 1 ((r - r₁) / (r₀ - r₁))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  else if r ≤ r₂ then
    ⟨max 0 (min 1 ((r₂ - r) / (r₂ - r₀))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  else 0

lemma continuous_annulusBump {r₁ r₀ r₂ : ℝ} (h10 : r₁ < r₀) (h02 : r₀ < r₂) :
    Continuous (annulusBump r₁ r₀ r₂) := by
  have h10p : 0 < r₀ - r₁ := sub_pos.mpr h10
  have h02p : 0 < r₂ - r₀ := sub_pos.mpr h02
  unfold annulusBump
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ fun r hr ↦ ?_
  · refine (continuous_if_le continuous_id continuous_const ?_ ?_ fun r hr ↦ ?_).continuousOn
    · exact (Continuous.subtype_mk
        (continuous_const.max (continuous_const.min
          ((continuous_id.sub continuous_const).div_const _))) _).continuousOn
    · refine (continuous_if_le continuous_id continuous_const ?_ continuousOn_const
        fun r hr ↦ ?_).continuousOn
      · exact (Continuous.subtype_mk
          (continuous_const.max (continuous_const.min
            ((continuous_const.sub continuous_id).div_const _))) _).continuousOn
      · dsimp only [id] at hr
        apply Subtype.ext
        change max 0 (min 1 ((r₂ - r) / (r₂ - r₀))) = 0
        rw [hr, sub_self, zero_div]
        norm_num
    · dsimp only [id] at hr
      apply Subtype.ext
      change max 0 (min 1 ((r - r₁) / (r₀ - r₁))) =
        (if r ≤ r₂ then (⟨max 0 (min 1 ((r₂ - r) / (r₂ - r₀))), _⟩ : I) else 0).1
      rw [hr]
      simp [h02.le, div_self h10p.ne', div_self h02p.ne']
  · apply Subtype.ext
    change (0 : ℝ) = (if r ≤ r₀ then (⟨max 0 (min 1 ((r - r₁) / (r₀ - r₁))), _⟩ : I) else _).1
    rw [hr]
    simp [h10.le]

lemma annulusBump_at_r₀ {r₁ r₀ r₂ : ℝ} (h10 : r₁ < r₀) :
    annulusBump r₁ r₀ r₂ r₀ = 1 := by
  apply Subtype.ext
  unfold annulusBump
  simp [not_le.mpr h10, div_self (sub_pos.mpr h10).ne']

lemma annulusBump_of_outside {r₁ r₀ r₂ r : ℝ} (h10 : r₁ < r₀) (h02 : r₀ < r₂)
    (hr : r ≤ r₁ ∨ r₂ ≤ r) : annulusBump r₁ r₀ r₂ r = 0 := by
  apply Subtype.ext
  unfold annulusBump
  rcases hr with h1 | h2
  · simp [h1]
  · simp only [not_le.mpr (by linarith : r₁ < r), not_le.mpr (by linarith : r₀ < r), ↓reduceIte]
    split_ifs with hle
    · have hreq : r = r₂ := le_antisymm hle h2
      simp [hreq]
    · rfl

/-- Product of two elements of the unit interval `I`. -/
def mulUnitI (a b : I) : I :=
  ⟨(a : ℝ) * (b : ℝ), mul_nonneg a.2.1 b.2.1,
    (mul_le_mul a.2.2 b.2.2 b.2.1 zero_le_one).trans_eq (one_mul 1)⟩

/-- Unit-circle normalization `‖z‖⁻¹ • z` of a nonzero complex number `z`. -/
def normalizeCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

/-- Underlying map of `collarCircleIsotopyOnAnnulus`. -/
def collarCircleMap (r₁ r₀ r₂ : ℝ) (Ψ : TauCeti.AmbientIsotopy Circle) (p : I × ℂ) : ℂ :=
  if h : p.2 = 0 then 0
  else ‖p.2‖ • (Ψ.toContinuousMap
    (mulUnitI p.1 (annulusBump r₁ r₀ r₂ ‖p.2‖), normalizeCircle p.2 h) : ℂ)

/-- Taper a circle ambient isotopy `Φ_S` radially onto `{r₁ < ‖z‖ < r₂}`, fixing `{‖z‖ ≤ r₁}`
and `{r₂ ≤ ‖z‖}` pointwise and restricting to `Φ_S` on `{‖z‖ = r₀}`. -/
def collarCircleIsotopyOnAnnulus {r₁ r₀ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h10 : r₁ < r₀) (h02 : r₀ < r₂) (Φ_S : TauCeti.AmbientIsotopy Circle) :
    TauCeti.AmbientIsotopy ℂ := by
  have hF_norm (Ψ : TauCeti.AmbientIsotopy Circle) (t : I) (z : ℂ) :
      ‖collarCircleMap r₁ r₀ r₂ Ψ (t, z)‖ = ‖z‖ := by
    unfold collarCircleMap; split_ifs with hz
    · change z = 0 at hz; rw [hz]
    · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), Circle.norm_coe, mul_one]
  have hF_out (Ψ : TauCeti.AmbientIsotopy Circle) (t : I) {z : ℂ} (hz : ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖) :
      collarCircleMap r₁ r₀ r₂ Ψ (t, z) = z := by
    unfold collarCircleMap; split_ifs with hz0
    · exact hz0.symm
    · have hb := annulusBump_of_outside h10 h02 hz
      have hm : mulUnitI t (annulusBump r₁ r₀ r₂ ‖z‖) = 0 := Subtype.ext (by simp [mulUnitI, hb])
      rw [hm, Ψ.map_zero_left]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz0) z
  have hF_comp (Ψ₁ Ψ₂ : TauCeti.AmbientIsotopy Circle)
      (hcomp : ∀ t u, Ψ₁.toContinuousMap (t, Ψ₂.toContinuousMap (t, u)) = u) (t : I) (z : ℂ) :
      collarCircleMap r₁ r₀ r₂ Ψ₁ (t, collarCircleMap r₁ r₀ r₂ Ψ₂ (t, z)) = z := by
    by_cases hz : z = 0
    · subst hz; simp [collarCircleMap]
    · set w := collarCircleMap r₁ r₀ r₂ Ψ₂ (t, z)
      have hne : w ≠ 0 := by
        intro h0; have := hF_norm Ψ₂ t z; rw [show collarCircleMap r₁ r₀ r₂ Ψ₂ (t, z) = w from rfl,
          h0, norm_zero] at this
        exact hz (norm_eq_zero.mp this.symm)
      have hn : ‖w‖ = ‖z‖ := hF_norm Ψ₂ t z
      have hu : normalizeCircle w hne =
          Ψ₂.toContinuousMap
            (mulUnitI t (annulusBump r₁ r₀ r₂ ‖z‖), normalizeCircle z hz) := by
        apply Subtype.ext
        change ‖w‖⁻¹ • w = _
        rw [hn]; simp only [w, collarCircleMap, hz, ↓reduceDIte]
        exact inv_smul_smul₀ (norm_ne_zero_iff.mpr hz) _
      simp only [collarCircleMap, hne, ↓reduceDIte, hn, hu, hcomp]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z
  have hF_cont (Ψ : TauCeti.AmbientIsotopy Circle) : Continuous (collarCircleMap r₁ r₀ r₂ Ψ) := by
    rw [continuous_iff_continuousAt]; rintro ⟨t₀, z₀⟩
    by_cases hz0 : z₀ = 0
    · subst hz0
      have hU : (Set.univ : Set I) ×ˢ Metric.ball (0 : ℂ) r₁ ∈ 𝓝 (t₀, (0 : ℂ)) :=
        prod_mem_nhds Filter.univ_mem (Metric.ball_mem_nhds 0 hr₁)
      refine continuous_snd.continuousAt.congr (Filter.eventually_of_mem hU ?_)
      rintro ⟨t, z⟩ ⟨_, hz⟩
      exact (hF_out Ψ t (Or.inl (mem_ball_zero_iff.mp hz).le)).symm
    · have hne_open : IsOpen ((Set.univ : Set I) ×ˢ ({(0 : ℂ)}ᶜ : Set ℂ)) :=
        isOpen_univ.prod isClosed_singleton.isOpen_compl
      have hs_cont : Continuous (fun p : I × ℂ ↦ mulUnitI p.1 (annulusBump r₁ r₀ r₂ ‖p.2‖)) :=
        Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp ((continuous_annulusBump h10 h02).comp
            (continuous_norm.comp continuous_snd)))) _
      let uMap : I × ℂ → Circle := fun p ↦ if h : p.2 = 0 then 1 else normalizeCircle p.2 h
      have hu_at : ContinuousAt uMap (t₀, z₀) := by
        have hnz : ‖z₀‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
        have hnorm_at : ContinuousAt (fun p : I × ℂ ↦ ‖p.2‖) (t₀, z₀) :=
          (continuous_norm.comp continuous_snd).continuousAt
        refine (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr ?_
        refine ((hnorm_at.inv₀ hnz).smul continuous_snd.continuousAt).congr
          (Filter.eventually_of_mem (hne_open.mem_nhds ⟨trivial, hz0⟩) fun ⟨t, z⟩ ⟨_, hz⟩ ↦ ?_)
        have hz' : z ≠ 0 := hz
        change ‖z‖⁻¹ • z = (uMap (t, z) : ℂ)
        simp [uMap, hz', normalizeCircle]
      refine ((continuous_norm.comp continuous_snd).continuousAt.smul
        (continuous_subtype_val.continuousAt.comp
          (Ψ.continuous.continuousAt.comp (hs_cont.continuousAt.prodMk hu_at)))).congr
        (Filter.eventually_of_mem (hne_open.mem_nhds ⟨trivial, hz0⟩) fun ⟨t, z⟩ ⟨_, hz⟩ ↦ ?_)
      have hz' : z ≠ 0 := hz
      change ‖z‖ • (Ψ.toContinuousMap (mulUnitI t (annulusBump r₁ r₀ r₂ ‖z‖), uMap (t, z)) : ℂ) =
        collarCircleMap r₁ r₀ r₂ Ψ (t, z)
      simp [collarCircleMap, uMap, hz']
  exact
    { toFun := collarCircleMap r₁ r₀ r₂ Φ_S
      continuous_toFun := hF_cont Φ_S
      map_zero_left' := fun z ↦ by
        unfold collarCircleMap; split_ifs with hz
        · exact hz.symm
        · rw [show mulUnitI 0 (annulusBump r₁ r₀ r₂ ‖z‖) = 0 from Subtype.ext (by simp [mulUnitI]),
            Φ_S.map_zero_left]
          exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z
      isHomeomorph_total' :=
        ({ toFun := fun p : I × ℂ ↦ (p.1, collarCircleMap r₁ r₀ r₂ Φ_S p)
           invFun := fun p : I × ℂ ↦ (p.1, collarCircleMap r₁ r₀ r₂ Φ_S.symm p)
           left_inv := fun ⟨t, z⟩ ↦
             Prod.ext rfl (hF_comp Φ_S.symm Φ_S Φ_S.symm_apply_apply_slice t z)
           right_inv := fun ⟨t, z⟩ ↦
             Prod.ext rfl (hF_comp Φ_S Φ_S.symm Φ_S.apply_symm_apply_slice t z)
           continuous_toFun := continuous_fst.prodMk (hF_cont Φ_S)
           continuous_invFun := continuous_fst.prodMk (hF_cont Φ_S.symm) } :
          (I × ℂ) ≃ₜ (I × ℂ)).isHomeomorph }

theorem collarCircleIsotopyOnAnnulus_fix {r₁ r₀ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h10 : r₁ < r₀) (h02 : r₀ < r₂) (Φ_S : TauCeti.AmbientIsotopy Circle) (t : I) {z : ℂ}
    (hz : ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖) :
    (collarCircleIsotopyOnAnnulus hr₁ h10 h02 Φ_S).toContinuousMap (t, z) = z := by
  change collarCircleMap r₁ r₀ r₂ Φ_S (t, z) = z
  unfold collarCircleMap; split_ifs with hz0
  · exact hz0.symm
  · have hb := annulusBump_of_outside h10 h02 hz
    have hm : mulUnitI t (annulusBump r₁ r₀ r₂ ‖z‖) = 0 := Subtype.ext (by simp [mulUnitI, hb])
    rw [hm, Φ_S.map_zero_left]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz0) z

@[simp]
theorem collarCircleIsotopyOnAnnulus_norm {r₁ r₀ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h10 : r₁ < r₀) (h02 : r₀ < r₂) (Φ_S : TauCeti.AmbientIsotopy Circle) (t : I) (z : ℂ) :
    ‖(collarCircleIsotopyOnAnnulus hr₁ h10 h02 Φ_S).toContinuousMap (t, z)‖ = ‖z‖ := by
  change ‖collarCircleMap r₁ r₀ r₂ Φ_S (t, z)‖ = ‖z‖
  unfold collarCircleMap; split_ifs with hz
  · change z = 0 at hz; rw [hz]
  · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), Circle.norm_coe, mul_one]

theorem collarCircleIsotopyOnAnnulus_final_sphere {r₁ r₀ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h10 : r₁ < r₀) (h02 : r₀ < r₂) (Φ_S : TauCeti.AmbientIsotopy Circle) (u : Circle) :
    (collarCircleIsotopyOnAnnulus hr₁ h10 h02 Φ_S).finalHomeomorph ((r₀ : ℂ) * (u : ℂ)) =
      (r₀ : ℂ) * (Φ_S.finalHomeomorph u : ℂ) := by
  have hr₀ : 0 < r₀ := hr₁.trans h10
  have hne : (r₀ : ℂ) * (u : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀.ne') (Circle.coe_ne_zero u)
  have hnorm : ‖(r₀ : ℂ) * (u : ℂ)‖ = r₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le, Circle.norm_coe, mul_one]
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
  change collarCircleMap r₁ r₀ r₂ Φ_S (1, (r₀ : ℂ) * (u : ℂ)) = _
  simp only [collarCircleMap, hne, ↓reduceDIte, hnorm]
  have hb := annulusBump_at_r₀ (r₂ := r₂) h10
  have hm : mulUnitI 1 (annulusBump r₁ r₀ r₂ r₀) = 1 := Subtype.ext (by simp [mulUnitI, hb])
  have hu : normalizeCircle ((r₀ : ℂ) * (u : ℂ)) hne = u := by
    apply Subtype.ext
    change ‖(r₀ : ℂ) * (u : ℂ)‖⁻¹ • ((r₀ : ℂ) * (u : ℂ)) = (u : ℂ)
    rw [hnorm, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr₀.ne',
      Complex.ofReal_one, one_mul]
  rw [hm, hu, ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply,
    Complex.real_smul]

/-- An injective loop `g : C(Circle, ℂ)` avoiding `0` whose radial projection `u ↦ g u / ‖g u‖`
is homotopic to `id` encloses `0` in its Jordan interior. -/
theorem zero_mem_jordanInside_of_homotopy_id (g : C(Circle, ℂ))
    (hinj : Function.Injective g) (hne : ∀ u : Circle, g u ≠ 0)
    (hhom : (ContinuousMap.id Circle).Homotopic
      (⟨fun u ↦ ⟨g u / (‖g u‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
          have hn : ‖g u‖ ≠ 0 := norm_ne_zero_iff.mpr (hne u)
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hn]⟩,
        Continuous.subtype_mk
          (g.continuous.div (Complex.continuous_ofReal.comp g.continuous.norm)
            fun u ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne u))) _⟩ :
        C(Circle, Circle))) :
    (0 : ℂ) ∈ TauCeti.jordanInside (Set.range g) := by
  have hC : TauCeti.IsJordanCurve (Set.range g) :=
    TauCeti.isJordanCurve_iff.mpr
      ⟨(Continuous.isClosedEmbedding g.continuous hinj).toHomeomorph.symm⟩
  by_contra hnot
  have h0_notC : (0 : ℂ) ∉ Set.range g := fun ⟨u, hu⟩ ↦ hne u hu
  have h0_notFH : (0 : ℂ) ∉ TauCeti.filledHull (Set.range g) := fun hFH ↦
    hnot (TauCeti.mem_jordanInside_iff.mpr ⟨hFH, h0_notC⟩)
  obtain ⟨ψ, hψ_sph, -, hψ_disk⟩ := hC.exists_homeomorph_image_sphere
  let γ : C(Circle, Circle) :=
    ⟨fun u ↦ ⟨g u / (‖g u‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
        have hn : ‖g u‖ ≠ 0 := norm_ne_zero_iff.mpr (hne u)
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hn]⟩,
      Continuous.subtype_mk
        (g.continuous.div (Complex.continuous_ofReal.comp g.continuous.norm)
          fun u ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne u))) _⟩
  have hdeg1 : γ.circleDegree = 1 := by
    rw [← ContinuousMap.circleDegree_eq_of_homotopic hhom, ContinuousMap.circleDegree_id]
  have hψ_ne : ∀ (t : I) (u : Circle), ψ ((1 - (t : ℝ)) • ψ.symm (g u)) ≠ 0 := fun t u h0 ↦ by
    have hmem_s : ψ.symm (g u) ∈ Metric.sphere (0 : ℂ) 1 := by
      have : g u ∈ ψ '' Metric.sphere (0 : ℂ) 1 := hψ_sph.symm ▸ ⟨u, rfl⟩
      rcases this with ⟨w, hw, hwg⟩
      rwa [← hwg, ψ.symm_apply_apply]
    have hmem_d : (1 - (t : ℝ)) • ψ.symm (g u) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]),
        mem_sphere_zero_iff_norm.mp hmem_s, mul_one]
      linarith [t.2.1]
    have hmem_FH : ψ ((1 - (t : ℝ)) • ψ.symm (g u)) ∈ TauCeti.filledHull (Set.range g) :=
      hψ_disk ▸ ⟨_, hmem_d, rfl⟩
    exact h0_notFH (h0 ▸ hmem_FH)
  let c0 : Circle := ⟨ψ 0 / (‖ψ 0‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    have h0ne : ψ 0 ≠ 0 := by
      have := hψ_ne 1 1
      simpa using this
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h0ne)]⟩
  have hcont_K : Continuous (fun p : I × Circle ↦ ψ ((1 - (p.1 : ℝ)) • ψ.symm (g p.2))) :=
    ψ.continuous.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (ψ.symm.continuous.comp (g.continuous.comp continuous_snd)))
  have hhom0 : γ.Homotopic (ContinuousMap.const Circle c0) :=
    ⟨⟨⟨fun p ↦ ⟨ψ ((1 - (p.1 : ℝ)) • ψ.symm (g p.2)) /
          (‖ψ ((1 - (p.1 : ℝ)) • ψ.symm (g p.2))‖ : ℂ),
        mem_sphere_zero_iff_norm.mpr <| by
          have hn : ‖ψ ((1 - (p.1 : ℝ)) • ψ.symm (g p.2))‖ ≠ 0 :=
            norm_ne_zero_iff.mpr (hψ_ne p.1 p.2)
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hn]⟩,
        Continuous.subtype_mk
          (hcont_K.div (Complex.continuous_ofReal.comp hcont_K.norm)
            fun p ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hψ_ne p.1 p.2))) _⟩,
      fun u ↦ Subtype.ext (by
        change ψ ((1 - (0 : ℝ)) • ψ.symm (g u)) / _ = g u / _
        simp),
      fun u ↦ Subtype.ext (by
        change ψ ((1 - (1 : ℝ)) • ψ.symm (g u)) / _ = ψ 0 / _
        simp)⟩⟩
  have hdeg0 : γ.circleDegree = 0 := by
    rw [ContinuousMap.circleDegree_eq_of_homotopic hhom0, ContinuousMap.circleDegree_const]
  omega

end ChartTools

/-! ### Section 2: Inverted Seam Chart and Sub-Collar Twist Identification -/

section SeamSubCollars

/-- Complex inversion `w ↦ w⁻¹` as an `OpenPartialHomeomorph` on `seamChartTarget`. -/
def invOnSeamChartTarget : OpenPartialHomeomorph ℂ ℂ where
  toFun := fun w ↦ w⁻¹
  invFun := fun w ↦ w⁻¹
  source := seamChartTarget
  target := seamChartTarget
  map_source' := fun w hw ↦ by
    have hpos : 0 < ‖w‖ := by linarith [hw.1]
    refine ⟨?_, ?_⟩
    · rw [norm_inv]; exact (lt_inv_comm₀ (by norm_num) hpos).mpr (by norm_num; exact hw.2)
    · rw [norm_inv]; exact (inv_lt_comm₀ hpos (by norm_num)).mpr (by norm_num; exact hw.1)
  map_target' := fun w hw ↦ by
    have hpos : 0 < ‖w‖ := by linarith [hw.1]
    refine ⟨?_, ?_⟩
    · rw [norm_inv]; exact (lt_inv_comm₀ (by norm_num) hpos).mpr (by norm_num; exact hw.2)
    · rw [norm_inv]; exact (inv_lt_comm₀ hpos (by norm_num)).mpr (by norm_num; exact hw.1)
  left_inv' := fun w _ ↦ inv_inv w
  right_inv' := fun w _ ↦ inv_inv w
  open_source := isOpen_seamChartTarget
  open_target := isOpen_seamChartTarget
  continuousOn_toFun := continuousOn_inv₀.mono fun w hw ↦ by
    intro h0; have := hw.1; rw [h0, norm_zero] at this; norm_num at this
  continuousOn_invFun := continuousOn_inv₀.mono fun w hw ↦ by
    intro h0; have := hw.1; rw [h0, norm_zero] at this; norm_num at this

/-- Inverted seam chart `w ↦ (handleSeamChart g i q)⁻¹` on `handleSeamSource g i`, exchanging
`handleSeamPosSide g i` and `handleSeamNegSide g i`. -/
def seamInvChart (g : ℕ) (i : Fin g) : OpenPartialHomeomorph (HandleSurface g) ℂ :=
  (handleSeamChart g i).trans invOnSeamChartTarget

@[simp]
theorem seamInvChart_source (g : ℕ) (i : Fin g) :
    (seamInvChart g i).source = handleSeamSource g i := by
  ext q
  simp only [seamInvChart, OpenPartialHomeomorph.trans_source, invOnSeamChartTarget,
    mem_inter_iff, mem_preimage]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (handleSeamChart g i).map_source h⟩⟩

@[simp]
theorem seamInvChart_target (g : ℕ) (i : Fin g) :
    (seamInvChart g i).target = seamChartTarget := by
  ext w
  simp only [seamInvChart, OpenPartialHomeomorph.trans_target, invOnSeamChartTarget,
    mem_inter_iff, mem_preimage]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, invOnSeamChartTarget.map_target h⟩⟩

@[simp]
theorem seamInvChart_symm_apply (g : ℕ) (i : Fin g) (w : ℂ) :
    (seamInvChart g i).symm w = (handleSeamChart g i).symm w⁻¹ := rfl

/-- Annular sub-collar `(θ, s) ↦ φ.symm ((1 + (r₀ - 1) * s) * exp(2πi θ))` inside `{1 ≤ ‖w‖ ≤ r₀}`
for any chart `φ` with target `seamChartTarget` and `1 < r₀ < 5 / 4`. -/
def chartSubCollar {g : ℕ} (φ : OpenPartialHomeomorph (HandleSurface g) ℂ)
    (hφ : φ.target = seamChartTarget) {r₀ : ℝ} (hr₁ : 1 < r₀) (hr₂ : r₀ < 5 / 4) :
    C(CompactAnnulus, HandleSurface g) where
  toFun p := φ.symm
    (((1 + (r₀ - 1) * (p.2 : ℝ) : ℝ) : ℂ) * (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ))
  continuous_toFun := by
    refine φ.continuousOn_invFun.comp_continuous ?_ fun p ↦ ?_
    · exact (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_const.mul
          (continuous_subtype_val.comp continuous_snd)))).mul
        (continuous_subtype_val.comp
          ((AddCircle.homeomorphCircle one_ne_zero).continuous.comp continuous_fst))
    · rw [hφ, seamChartTarget_def, mem_ofPred_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by nlinarith [p.2.2.1]), Circle.norm_coe, mul_one]
      exact ⟨by nlinarith [p.2.2.1], by nlinarith [p.2.2.2]⟩

@[simp]
theorem chartSubCollar_apply {g : ℕ} (φ : OpenPartialHomeomorph (HandleSurface g) ℂ)
    (hφ : φ.target = seamChartTarget) {r₀ : ℝ} (hr₁ : 1 < r₀) (hr₂ : r₀ < 5 / 4)
    (p : CompactAnnulus) :
    chartSubCollar φ hφ hr₁ hr₂ p =
      φ.symm (((1 + (r₀ - 1) * (p.2 : ℝ) : ℝ) : ℂ) *
        (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ)) := rfl

theorem isAnnularCollar_chartSubCollar {g : ℕ}
    (φ : OpenPartialHomeomorph (HandleSurface g) ℂ) (hφ : φ.target = seamChartTarget)
    {r₀ : ℝ} (hr₁ : 1 < r₀) (hr₂ : r₀ < 5 / 4) :
    IsAnnularCollar (∅ : Set (HandleSurface g)) (chartSubCollar φ hφ hr₁ hr₂) := by
  let ψ : CompactAnnulus → ℂ := fun p ↦
    ((1 + (r₀ - 1) * (p.2 : ℝ) : ℝ) : ℂ) * (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ)
  have hnorm_ψ (p : CompactAnnulus) : ‖ψ p‖ = 1 + (r₀ - 1) * (p.2 : ℝ) := by
    dsimp only [ψ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [p.2.2.1]),
      Circle.norm_coe, mul_one]
  have hψ_mem (p : CompactAnnulus) : ψ p ∈ φ.target := by
    rw [hφ, seamChartTarget_def, mem_ofPred_eq, hnorm_ψ]
    exact ⟨by nlinarith [p.2.2.1], by nlinarith [p.2.2.2]⟩
  refine IsAnnularCollar.of_injective ?_ ?_ (Set.disjoint_empty _)
  · intro p q hpq
    have h1 := congrArg φ hpq
    change φ (φ.symm (ψ p)) = φ (φ.symm (ψ q)) at h1
    rw [φ.right_inv (hψ_mem p), φ.right_inv (hψ_mem q)] at h1
    have hn := congrArg norm h1; rw [hnorm_ψ, hnorm_ψ] at hn
    have hs : p.2 = q.2 := Subtype.ext (mul_left_cancel₀ (sub_pos.mpr hr₁).ne' (by linarith))
    have hc : (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ) =
        (AddCircle.homeomorphCircle one_ne_zero q.1 : ℂ) := by
      dsimp only [ψ] at h1; rw [hs] at h1
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by nlinarith [q.2.2.1])) h1
    exact Prod.ext ((AddCircle.homeomorphCircle one_ne_zero).injective (Subtype.ext hc)) hs
  · have himg : chartSubCollar φ hφ hr₁ hr₂ '' annulusInterior =
        φ.symm '' {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < r₀} := by
      change (φ.symm ∘ ψ) '' annulusInterior = _
      rw [Set.image_comp]; congr 1
      ext w; simp only [mem_image, mem_annulusInterior_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨p, ⟨h0, h1⟩, rfl⟩; rw [hnorm_ψ]; exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h1, h2⟩
        have hpos : 0 < ‖w‖ := by linarith
        let u : Circle := ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']⟩
        let s : ℝ := (‖w‖ - 1) / (r₀ - 1)
        have hs0 : 0 < s := div_pos (by linarith) (by linarith)
        have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        refine ⟨((AddCircle.homeomorphCircle one_ne_zero).symm u, ⟨s, hs0.le, hs1.le⟩),
          ⟨hs0, hs1⟩, ?_⟩
        dsimp only [ψ]; rw [(AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply]
        change ((1 + (r₀ - 1) * ((‖w‖ - 1) / (r₀ - 1)) : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) = w
        rw [mul_div_cancel₀ _ (sub_pos.mpr hr₁).ne', add_sub_cancel,
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
    rw [himg, φ.symm_image_eq_source_inter_preimage
      (fun w hw ↦ by rw [hφ]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)]
    exact φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))

/-- A `k`-fold Dehn twist along a positive-side sub-collar `{1 ≤ ‖w‖ ≤ r₀}` of `handleSeamChart g i`
has the same mapping class as the `k`-fold Dehn twist along `handleSeamCollar g i`. -/
theorem mk_twist_chartSubCollar_pos_eq {g : ℕ} (i : Fin g) {r₀ : ℝ}
    (hr₁ : 1 < r₀) (hr₂ : r₀ < 5 / 4) (k : ℤ) :
    Homeomorph.MappingClassGroup.mk
      ((isAnnularCollar_chartSubCollar (handleSeamChart g i) rfl hr₁ hr₂).twistHomeomorph k) =
      Homeomorph.MappingClassGroup.mk
        ((isAnnularCollar_handleSeamCollar g i).twistHomeomorph k) := by
  let a : ℝ := 1 / 2
  let b : ℝ := 2 * (r₀ - 3 / 4)
  have ha0 : 0 < a := by norm_num [a]
  have hab : a < b := by dsimp only [a, b]; linarith
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hcomp : chartSubCollar (handleSeamChart g i) rfl hr₁ hr₂ =
      (handleSeamCollar g i).comp (shrinkCollar ha0 hab hb1) := by
    ext p
    change (handleSeamChart g i).symm _ = (handleSeamChart g i).symm _
    congr 2
    change ((1 + (r₀ - 1) * (p.2 : ℝ) : ℝ) : ℂ) =
      ((3 / 4 + (a + (b - a) * (p.2 : ℝ)) / 2 : ℝ) : ℂ)
    congr 1; dsimp only [a, b]; ring
  have hsh := isAnnularCollar_shrinkCollar ha0 hab hb1
  have hsub := isAnnularCollar_chartSubCollar (handleSeamChart g i) rfl hr₁ hr₂
  have htw_eq : hsub.twistHomeomorph k =
      extendFixingCollar (isAnnularCollar_handleSeamCollar g i) (hsh.relTwist k) := by
    ext q
    by_cases hq : q ∈ Set.range (handleSeamCollar g i)
    · obtain ⟨p, rfl⟩ := hq
      change hsub.twistHomeomorph k (handleSeamCollar g i p) =
        Function.extend (handleSeamCollar g i)
          (fun r ↦ handleSeamCollar g i ((hsh.relTwist k).1 r)) id (handleSeamCollar g i p)
      rw [(isAnnularCollar_handleSeamCollar g i).injective.extend_apply,
        IsAnnularCollar.coe_relTwist]
      by_cases hp : p ∈ Set.range (shrinkCollar ha0 hab hb1)
      · obtain ⟨r, rfl⟩ := hp
        rw [hsh.twistHomeomorph_apply_collar k r]
        have heq : handleSeamCollar g i (shrinkCollar ha0 hab hb1 r) =
            chartSubCollar (handleSeamChart g i) rfl hr₁ hr₂ r := by rw [hcomp]; rfl
        rw [heq, hsub.twistHomeomorph_apply_collar k r, hcomp]; rfl
      · rw [hsh.twistHomeomorph_apply_of_notMem_range k hp]
        refine hsub.twistHomeomorph_apply_of_notMem_range k ?_
        rintro ⟨r, hr⟩
        rw [hcomp] at hr
        exact hp ⟨r, (isAnnularCollar_handleSeamCollar g i).injective hr⟩
    · have hq' : q ∉ Set.range (chartSubCollar (handleSeamChart g i) rfl hr₁ hr₂) := by
        rintro ⟨r, rfl⟩; rw [hcomp] at *; exact hq ⟨shrinkCollar ha0 hab hb1 r, rfl⟩
      rw [hsub.twistHomeomorph_apply_of_notMem_range k hq']
      change q = Function.extend (handleSeamCollar g i)
        (fun r ↦ handleSeamCollar g i ((hsh.relTwist k).1 r)) id q
      rw [Function.extend_apply' _ _ _ hq]; rfl
  have hseam_eq : (isAnnularCollar_handleSeamCollar g i).twistHomeomorph k =
      extendFixingCollar (isAnnularCollar_handleSeamCollar g i) (annulusTwist k) := by
    ext q
    by_cases hq : q ∈ Set.range (handleSeamCollar g i)
    · obtain ⟨p, rfl⟩ := hq
      rw [(isAnnularCollar_handleSeamCollar g i).twistHomeomorph_apply_collar]
      change _ = Function.extend (handleSeamCollar g i)
        (fun r ↦ handleSeamCollar g i ((annulusTwist k).1 r)) id (handleSeamCollar g i p)
      rw [(isAnnularCollar_handleSeamCollar g i).injective.extend_apply]; rfl
    · rw [(isAnnularCollar_handleSeamCollar g i).twistHomeomorph_apply_of_notMem_range k hq]
      change q = Function.extend (handleSeamCollar g i)
        (fun r ↦ handleSeamCollar g i ((annulusTwist k).1 r)) id q
      rw [Function.extend_apply' _ _ _ hq]; rfl
  rw [htw_eq, hseam_eq]
  refine mk_eq_mk_of_relIsotopic_collar (isAnnularCollar_handleSeamCollar g i) ?_
  have h1 : Homeomorph.RelMappingClassGroup.mk (hsh.relTwist k) =
      hsh.dehnTwistClass k := (hsh.dehnTwistClass_def k).symm
  rw [h1, ← hsh.dehnTwistClass_one_zpow k, dehnTwistClass_shrinkCollar_eq ha0 hab hb1,
    ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, annulusTwistHom_ofAdd]

/-- A `k`-fold Dehn twist along a negative-side sub-collar `{1 ≤ ‖w‖ ≤ r₀}` of `seamInvChart g i`
has the same mapping class as the `k`-fold Dehn twist along `handleSeamCollar g i`. -/
theorem mk_twist_chartSubCollar_neg_eq {g : ℕ} (i : Fin g) {r₀ : ℝ}
    (hr₁ : 1 < r₀) (hr₂ : r₀ < 5 / 4) (k : ℤ) :
    Homeomorph.MappingClassGroup.mk
      ((isAnnularCollar_chartSubCollar (seamInvChart g i)
        (seamInvChart_target g i) hr₁ hr₂).twistHomeomorph k) =
      Homeomorph.MappingClassGroup.mk
        ((isAnnularCollar_handleSeamCollar g i).twistHomeomorph k) := by
  let ρ : ℝ → ℝ := fun s ↦ 2 * ((1 + (r₀ - 1) * s)⁻¹ - 3 / 4)
  have hρ_pos (s : I) : 0 < 1 + (r₀ - 1) * (s : ℝ) := by nlinarith [s.2.1]
  have hρ_lo (s : I) : 1 / 10 < ρ s := by
    dsimp only [ρ]
    have h1 : 1 + (r₀ - 1) * (s : ℝ) < 5 / 4 := by nlinarith [s.2.2]
    have h2 : (4 / 5 : ℝ) < (1 + (r₀ - 1) * (s : ℝ))⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (hρ_pos s)]; linarith
    linarith
  have hρ_hi (s : I) : ρ s ≤ 1 / 2 := by
    dsimp only [ρ]
    have h1 : 1 ≤ 1 + (r₀ - 1) * (s : ℝ) := by nlinarith [s.2.1]
    have h2 : (1 + (r₀ - 1) * (s : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  have hρ1_lo : 1 / 10 < ρ 1 := by simpa using hρ_lo 1
  have hρ1_hi : ρ 1 ≤ 1 / 2 := by simpa using hρ_hi 1
  have hρ0_val : ρ 0 = 1 / 2 := by norm_num [ρ]
  have hρ1_val : ρ 1 = 2 * (r₀⁻¹ - 3 / 4) := by simp [ρ]
  let j : C(CompactAnnulus, CompactAnnulus) :=
    ⟨fun p ↦ (-p.1, ⟨ρ p.2, by linarith [hρ_lo p.2], by linarith [hρ_hi p.2]⟩),
      continuous_fst.neg.prodMk (Continuous.subtype_mk
        (continuous_const.mul (((continuous_const.add (continuous_const.mul
          (continuous_subtype_val.comp continuous_snd))).inv₀
            fun p ↦ (hρ_pos p.2).ne').sub continuous_const)) _)⟩
  have hj_comp : chartSubCollar (seamInvChart g i) (seamInvChart_target g i) hr₁ hr₂ =
      (handleSeamCollar g i).comp j := by
    ext p
    change (handleSeamChart g i).symm
      ((((1 + (r₀ - 1) * (p.2 : ℝ) : ℝ) : ℂ) *
        (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ))⁻¹) =
      (handleSeamChart g i).symm
        (((3 / 4 + ρ p.2 / 2 : ℝ) : ℂ) *
          (AddCircle.homeomorphCircle one_ne_zero (-p.1) : ℂ))
    congr 1
    rw [mul_inv, ← Complex.ofReal_inv]
    have hcirc : (AddCircle.homeomorphCircle one_ne_zero (-p.1) : ℂ) =
        (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ)⁻¹ := by
      induction p.1 using QuotientAddGroup.induction_on with
      | H θ =>
        rw [← QuotientAddGroup.mk_neg, AddCircle.homeomorphCircle_apply,
          AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
          AddCircle.toCircle_apply_mk, mul_neg, Circle.exp_neg, Circle.coe_inv]
    have hrad : (3 / 4 + ρ p.2 / 2 : ℝ) = (1 + (r₀ - 1) * (p.2 : ℝ))⁻¹ := by dsimp only [ρ]; ring
    rw [hcirc, hrad]
  have hρ_anti : ∀ s₁ s₂ : I, (s₁ : ℝ) < (s₂ : ℝ) → ρ s₂ < ρ s₁ := fun s₁ s₂ h ↦ by
    dsimp only [ρ]
    have hlt : 1 + (r₀ - 1) * (s₁ : ℝ) < 1 + (r₀ - 1) * (s₂ : ℝ) := by nlinarith
    have hinv := inv_strictAnti₀ (hρ_pos s₁) hlt
    linarith
  have hρ1_lt_ρ0 : ρ 1 < ρ 0 := by simpa using hρ_anti 0 1 zero_lt_one
  have hj : IsAnnularCollar annulusBoundary j := by
    refine IsAnnularCollar.of_injective ?_ ?_ ?_
    · rintro ⟨θ₁, s₁⟩ ⟨θ₂, s₂⟩ h
      have hθ : θ₁ = θ₂ := neg_injective (congrArg Prod.fst h)
      have hρeq : ρ s₁ = ρ s₂ := congrArg (fun p : CompactAnnulus ↦ p.2.1) h
      have hs : s₁ = s₂ := by
        apply Subtype.ext
        rcases lt_trichotomy (s₁ : ℝ) (s₂ : ℝ) with hlt | heq | hgt
        · exact absurd hρeq (hρ_anti s₁ s₂ hlt).ne'
        · exact heq
        · exact absurd hρeq (hρ_anti s₂ s₁ hgt).ne
      exact Prod.ext hθ hs
    · have himg : j '' annulusInterior =
          Set.univ ×ˢ {s : Set.Icc (0 : ℝ) 1 | ρ 1 < s.1 ∧ s.1 < ρ 0} := by
        ext ⟨θ, s⟩
        simp only [mem_image, mem_annulusInterior_iff, mem_prod, mem_univ, mem_ofPred_eq, true_and]
        constructor
        · rintro ⟨⟨θ', s'⟩, ⟨h0, h1⟩, hq⟩
          have hs : s.1 = ρ s' := (congrArg (fun p : CompactAnnulus ↦ p.2.1) hq).symm
          rw [hs]
          exact ⟨by simpa using hρ_anti s' 1 h1, by simpa using hρ_anti 0 s' h0⟩
        · rintro ⟨hlo, hhi⟩
          have hval_pos : 0 < s.1 / 2 + 3 / 4 := by linarith [s.2.1]
          let u : ℝ := ((s.1 / 2 + 3 / 4)⁻¹ - 1) / (r₀ - 1)
          have hlt1 : s.1 / 2 + 3 / 4 < 1 := by linarith
          have hgt_inv : r₀⁻¹ < s.1 / 2 + 3 / 4 := by linarith
          have hinv_gt1 : 1 < (s.1 / 2 + 3 / 4)⁻¹ := (one_lt_inv₀ hval_pos).mpr hlt1
          have hinv_ltr : (s.1 / 2 + 3 / 4)⁻¹ < r₀ := by
            rw [inv_lt_comm₀ hval_pos (by linarith)]; exact hgt_inv
          have hu0 : 0 < u := div_pos (by linarith) (by linarith)
          have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          refine ⟨(-θ, ⟨u, hu0.le, hu1.le⟩), ⟨hu0, hu1⟩, Prod.ext (neg_neg θ) (Subtype.ext ?_)⟩
          change ρ u = s.1
          dsimp only [ρ, u]
          rw [mul_div_cancel₀ _ (sub_pos.mpr hr₁).ne', add_sub_cancel, inv_inv]; ring
      rw [himg]
      exact isOpen_univ.prod ((isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const))
    · rw [Set.disjoint_left]
      rintro _ ⟨⟨θ, s⟩, hs, rfl⟩ hbd
      rw [mem_annulusBoundary_iff] at hbd
      rcases hbd with h0 | h1
      · change ρ s = 0 at h0; linarith [hρ_lo s]
      · change ρ s = 1 at h1; linarith [hρ_hi s]
  -- Compute `hj.dehnTwistClass 1 = annulusTwistHom (ofAdd 1)` via explicit strip lift.
  have hdehn1 : hj.dehnTwistClass 1 = annulusTwistHom (Multiplicative.ofAdd 1) := by
    let ψ : ℝ → ℝ := fun y ↦
      if y ≤ ρ 1 then 0
      else if y ≤ ρ 0 then 1 - ((y / 2 + 3 / 4)⁻¹ - 1) / (r₀ - 1)
      else 1
    have hψ_cont : Continuous ψ := by
      let ψ_mid : ℝ → ℝ := fun y ↦ 1 - (((max (ρ 1) y) / 2 + 3 / 4)⁻¹ - 1) / (r₀ - 1)
      have hψ_mid_cont : Continuous ψ_mid :=
        continuous_const.sub ((((continuous_const.max continuous_id).div_const 2 |>.add
          continuous_const).inv₀ (fun y ↦ by
            dsimp only [Pi.add_apply, id_eq]; linarith [le_max_left (ρ 1) y])).sub
            continuous_const |>.div_const _)
      have hmid_cont : Continuous (fun y : ℝ ↦ if y ≤ ρ 0 then ψ_mid y else 1) :=
        continuous_if_le continuous_id continuous_const hψ_mid_cont.continuousOn continuousOn_const
          fun y hy ↦ by
            have hy' : y = ρ 0 := hy
            dsimp only [ψ_mid]; rw [hy', max_eq_right hρ1_lt_ρ0.le, hρ0_val]; norm_num
      unfold ψ
      refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ fun y hy ↦ ?_
      · refine hmid_cont.continuousOn.congr fun y hy ↦ ?_
        have hle : ρ 1 ≤ y := hy
        dsimp only
        split_ifs with h0
        · dsimp only [ψ_mid]; rw [max_eq_right hle]
        · rfl
      · have hy' : y = ρ 1 := hy
        rw [hy', ite_eq_left_iff.mpr (fun h ↦ absurd hρ1_lt_ρ0.le h), hρ1_val]
        have : 2 * (r₀⁻¹ - 3 / 4) / 2 + 3 / 4 = r₀⁻¹ := by ring
        rw [this, inv_inv, div_self (sub_pos.mpr hr₁).ne', sub_self]
    let F : TauCeti.annulusStrip ≃ₜ TauCeti.annulusStrip :=
      { toFun := fun z ↦ ⟨z.1 + (ψ z.1.im : ℂ), by
          have hz := z.2
          simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.add_im, Complex.ofReal_im,
            add_zero] at hz ⊢; exact hz⟩
        invFun := fun z ↦ ⟨z.1 - (ψ z.1.im : ℂ), by
          have hz := z.2
          simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.sub_im, Complex.ofReal_im,
            sub_zero] at hz ⊢; exact hz⟩
        left_inv := fun z ↦ Subtype.ext (by simp)
        right_inv := fun z ↦ Subtype.ext (by simp)
        continuous_toFun := continuous_induced_rng.mpr
          (continuous_subtype_val.add (Complex.continuous_ofReal.comp
            (hψ_cont.comp (Complex.continuous_im.comp continuous_subtype_val))))
        continuous_invFun := continuous_induced_rng.mpr
          (continuous_subtype_val.sub (Complex.continuous_ofReal.comp
            (hψ_cont.comp (Complex.continuous_im.comp continuous_subtype_val)))) }
    have hFcov : ∀ z : TauCeti.annulusStrip,
        TauCeti.stripToAnnulus (F z) = (hj.relTwist 1).1 (TauCeti.stripToAnnulus z) := by
      intro z
      rw [IsAnnularCollar.coe_relTwist]
      by_cases h1 : z.1.im ≤ ρ 1
      · have hψ0 : ψ z.1.im = 0 := by simp [ψ, h1]
        have hnot : TauCeti.stripToAnnulus z ∉ j '' annulusInterior := by
          rintro ⟨p, hp, hpeq⟩
          have him : ρ p.2 = z.1.im := by
            simpa [j, TauCeti.stripToAnnulus_apply] using
              congrArg (fun q : CompactAnnulus ↦ q.2.1) hpeq
          rw [mem_annulusInterior_iff] at hp
          have hlt : ρ 1 < ρ p.2 := by simpa using hρ_anti p.2 1 hp.2
          linarith
        rw [hj.twistHomeomorph_apply_of_notMem_interior 1 hnot]
        congr 1; exact Subtype.ext (by change z.1 + (ψ z.1.im : ℂ) = z.1; rw [hψ0]; simp)
      · by_cases h2 : ρ 0 ≤ z.1.im
        · have hψ1 : ψ z.1.im = 1 := by
            unfold ψ; simp only [h1, ↓reduceIte]
            split_ifs with hle
            · have heq : z.1.im = ρ 0 := le_antisymm hle h2
              rw [heq, hρ0_val]; norm_num
            · rfl
          have hnot : TauCeti.stripToAnnulus z ∉ j '' annulusInterior := by
            rintro ⟨p, hp, hpeq⟩
            have him : ρ p.2 = z.1.im := by
              simpa [j, TauCeti.stripToAnnulus_apply] using
                congrArg (fun q : CompactAnnulus ↦ q.2.1) hpeq
            rw [mem_annulusInterior_iff] at hp
            have hlt : ρ p.2 < ρ 0 := by simpa using hρ_anti 0 p.2 hp.1
            linarith
          rw [hj.twistHomeomorph_apply_of_notMem_interior 1 hnot, TauCeti.stripToAnnulus_eq_iff]
          exact ⟨1, by change z.1 + (ψ z.1.im : ℂ) = z.1 + (1 : ℤ); rw [hψ1]; simp⟩
        · push Not at h1 h2
          have hval_pos : 0 < z.1.im / 2 + 3 / 4 := by linarith
          let u : ℝ := ((z.1.im / 2 + 3 / 4)⁻¹ - 1) / (r₀ - 1)
          have hlt1 : z.1.im / 2 + 3 / 4 < 1 := by linarith
          have hgt_inv : r₀⁻¹ < z.1.im / 2 + 3 / 4 := by linarith
          have hinv_gt1 : 1 < (z.1.im / 2 + 3 / 4)⁻¹ := (one_lt_inv₀ hval_pos).mpr hlt1
          have hinv_ltr : (z.1.im / 2 + 3 / 4)⁻¹ < r₀ := by
            rw [inv_lt_comm₀ hval_pos (by linarith)]; exact hgt_inv
          have hu0 : 0 < u := div_pos (by linarith) (by linarith)
          have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have hψu : ψ z.1.im = 1 - u := by
            simp [ψ, not_le.mpr h1, h2.le, u]
          let p : CompactAnnulus := (-(z.1.re : AddCircle (1 : ℝ)), ⟨u, hu0.le, hu1.le⟩)
          have hp : j p = TauCeti.stripToAnnulus z := by
            rw [TauCeti.stripToAnnulus_apply]
            refine Prod.ext (neg_neg _) (Subtype.ext ?_)
            change ρ u = z.1.im
            dsimp only [ρ, u]
            rw [mul_div_cancel₀ _ (sub_pos.mpr hr₁).ne', add_sub_cancel, inv_inv]; ring
          rw [← hp, hj.twistHomeomorph_apply_collar 1 p, annulusTwistHomeo_apply,
            TauCeti.stripToAnnulus_apply]
          refine Prod.ext ?_ (Subtype.ext ?_)
          · change ((z.1.re + ψ z.1.im : ℝ) : AddCircle (1 : ℝ)) =
              -(-(z.1.re : AddCircle (1 : ℝ)) + (((1 : ℤ) : ℝ) * u : ℝ))
            rw [hψu, Int.cast_one, one_mul, neg_add, neg_neg, sub_eq_add_neg,
              add_left_comm, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add,
              AddCircle.coe_period, zero_add, QuotientAddGroup.mk_neg]
          · change (z.1 + (ψ z.1.im : ℂ)).im = ρ u
            simp only [Complex.add_im, Complex.ofReal_im, add_zero]
            dsimp only [ρ, u]
            rw [mul_div_cancel₀ _ (sub_pos.mpr hr₁).ne', add_sub_cancel, inv_inv]; ring
    have hψ0 : ψ 0 = 0 := by simp [ψ, (by linarith : (0 : ℝ) ≤ ρ 1)]
    have hψ1 : ψ 1 = 1 := by
      simp [ψ, not_le.mpr (by linarith : ρ 1 < 1),
        not_le.mpr (by linarith : ρ 0 < 1)]
    rw [IsAnnularCollar.dehnTwistClass_def, annulusTwistHom_ofAdd,
      Homeomorph.RelMappingClassGroup.mk_eq_mk_iff]
    have hmem : annulusTwist (-1) * hj.relTwist 1 ∈
        Homeomorph.relIsotopyIdentitySubgroup CompactAnnulus annulusBoundary := by
      refine mem_relIsotopyIdentitySubgroup_annulus_of_zero_twist _ fun G hGcov hG0 ↦ ?_
      let G₀ : TauCeti.annulusStrip ≃ₜ TauCeti.annulusStrip :=
        { toFun := fun z ↦ ⟨(F z : ℂ) - ((F z : ℂ).im : ℂ), by
            have hz := (F z).2
            simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.sub_im, Complex.ofReal_im,
              sub_zero] at hz ⊢; exact hz⟩
          invFun := fun z ↦ F.symm ⟨z.1 + (z.1.im : ℂ), by
            have hz := z.2
            simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.add_im, Complex.ofReal_im,
              add_zero] at hz ⊢; exact hz⟩
          left_inv := fun z ↦ (congrArg F.symm (Subtype.ext (by simp))).trans (F.symm_apply_apply z)
          right_inv := fun z ↦ Subtype.ext (by dsimp only; rw [F.apply_symm_apply]; simp)
          continuous_toFun := continuous_induced_rng.mpr
            ((continuous_subtype_val.comp F.continuous).sub
              (Complex.continuous_ofReal.comp
                (Complex.continuous_im.comp (continuous_subtype_val.comp F.continuous))))
          continuous_invFun := F.symm.continuous.comp (continuous_induced_rng.mpr
            (continuous_subtype_val.add (Complex.continuous_ofReal.comp
              (Complex.continuous_im.comp continuous_subtype_val)))) }
      have hG₀cov : ∀ z, TauCeti.stripToAnnulus (G₀ z) =
          (annulusTwist (-1) * hj.relTwist 1).1 (TauCeti.stripToAnnulus z) := fun z ↦ by
        change TauCeti.stripToAnnulus (G₀ z) =
          annulusTwistHomeo (-1) ((hj.relTwist 1).1 (TauCeti.stripToAnnulus z))
        rw [← hFcov z, TauCeti.stripToAnnulus_apply, TauCeti.stripToAnnulus_apply,
          annulusTwistHomeo_apply]
        refine Prod.ext ?_ (Subtype.ext (by simp [G₀]))
        change (((F z : ℂ) - ((F z : ℂ).im : ℂ)).re : AddCircle (1 : ℝ)) =
          ((F z : ℂ).re : AddCircle (1 : ℝ)) + (((-1 : ℤ) : ℝ) * (F z : ℂ).im : ℝ)
        rw [Complex.sub_re, Complex.ofReal_re, Int.cast_neg, Int.cast_one, neg_one_mul,
          sub_eq_add_neg, QuotientAddGroup.mk_add]
      have hG₀0 : G₀ ⟨0, by simp [TauCeti.annulusStrip_def]⟩ =
          ⟨0, by simp [TauCeti.annulusStrip_def]⟩ := Subtype.ext (by
        change (0 + (ψ 0 : ℂ)) - ((0 + (ψ 0 : ℂ)).im : ℂ) = 0; simp [hψ0])
      have hG_eq : G = G₀ := Homeomorph.ext fun z ↦ congrFun
        (TauCeti.isCoveringMap_stripToAnnulus.eq_of_comp_eq G.continuous G₀.continuous
          (funext fun w ↦ by rw [Function.comp_apply, Function.comp_apply, hGcov, hG₀cov])
          ⟨0, by simp [TauCeti.annulusStrip_def]⟩ (by rw [hG₀0]; exact Subtype.ext hG0)) z
      rw [hG_eq]
      change (Complex.I + (ψ 1 : ℂ)) - ((Complex.I + (ψ 1 : ℂ)).im : ℂ) = Complex.I
      simp [hψ1]
    have hrel := Homeomorph.mem_relIsotopyIdentitySubgroup_iff.mp hmem
    have hmul : hj.relTwist 1 = annulusTwist 1 * (annulusTwist (-1) * hj.relTwist 1) := by
      rw [← mul_assoc, ← annulusTwist_add, add_neg_cancel, annulusTwist_zero, one_mul]
    rw [hmul]
    simpa [mul_one] using ((Homeomorph.IsRelIsotopic.refl_of_mem (annulusTwist 1).2).mul hrel).symm
  have hsub := isAnnularCollar_chartSubCollar (seamInvChart g i) (seamInvChart_target g i) hr₁ hr₂
  have htw_eq : hsub.twistHomeomorph k =
      extendFixingCollar (isAnnularCollar_handleSeamCollar g i) (hj.relTwist k) := by
    ext q
    by_cases hq : q ∈ Set.range (handleSeamCollar g i)
    · obtain ⟨p, rfl⟩ := hq
      change hsub.twistHomeomorph k (handleSeamCollar g i p) =
        Function.extend (handleSeamCollar g i)
          (fun r ↦ handleSeamCollar g i ((hj.relTwist k).1 r)) id (handleSeamCollar g i p)
      rw [(isAnnularCollar_handleSeamCollar g i).injective.extend_apply,
        IsAnnularCollar.coe_relTwist]
      by_cases hp : p ∈ Set.range j
      · obtain ⟨r, rfl⟩ := hp
        rw [hj.twistHomeomorph_apply_collar k r]
        have heq : handleSeamCollar g i (j r) =
            chartSubCollar (seamInvChart g i) (seamInvChart_target g i) hr₁ hr₂ r := by
          rw [hj_comp]; rfl
        rw [heq, hsub.twistHomeomorph_apply_collar k r, hj_comp]; rfl
      · rw [hj.twistHomeomorph_apply_of_notMem_range k hp]
        refine hsub.twistHomeomorph_apply_of_notMem_range k ?_
        rintro ⟨r, hr⟩; rw [hj_comp] at hr
        exact hp ⟨r, (isAnnularCollar_handleSeamCollar g i).injective hr⟩
    · have hq' : q ∉ Set.range
          (chartSubCollar (seamInvChart g i) (seamInvChart_target g i) hr₁ hr₂) := by
        rintro ⟨r, rfl⟩; rw [hj_comp] at *; exact hq ⟨j r, rfl⟩
      rw [hsub.twistHomeomorph_apply_of_notMem_range k hq']
      change q = Function.extend (handleSeamCollar g i)
        (fun r ↦ handleSeamCollar g i ((hj.relTwist k).1 r)) id q
      rw [Function.extend_apply' _ _ _ hq]; rfl
  have hseam_eq : (isAnnularCollar_handleSeamCollar g i).twistHomeomorph k =
      extendFixingCollar (isAnnularCollar_handleSeamCollar g i) (annulusTwist k) := by
    ext q
    by_cases hq : q ∈ Set.range (handleSeamCollar g i)
    · obtain ⟨p, rfl⟩ := hq
      rw [(isAnnularCollar_handleSeamCollar g i).twistHomeomorph_apply_collar]
      change _ = Function.extend (handleSeamCollar g i)
        (fun r ↦ handleSeamCollar g i ((annulusTwist k).1 r)) id (handleSeamCollar g i p)
      rw [(isAnnularCollar_handleSeamCollar g i).injective.extend_apply]; rfl
    · rw [(isAnnularCollar_handleSeamCollar g i).twistHomeomorph_apply_of_notMem_range k hq]
      change q = Function.extend (handleSeamCollar g i)
        (fun r ↦ handleSeamCollar g i ((annulusTwist k).1 r)) id q
      rw [Function.extend_apply' _ _ _ hq]; rfl
  rw [htw_eq, hseam_eq]
  refine mk_eq_mk_of_relIsotopic_collar (isAnnularCollar_handleSeamCollar g i) ?_
  have h1 : Homeomorph.RelMappingClassGroup.mk (hj.relTwist k) =
      hj.dehnTwistClass k := (hj.dehnTwistClass_def k).symm
  rw [h1, ← hj.dehnTwistClass_one_zpow k, hdehn1,
    ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, annulusTwistHom_ofAdd]

end SeamSubCollars

end TopologicalSpace
