module

public import PaperLib.AlgebraicTopology.Homotopy.PointedCechCover
public import PaperLib.Geometry.Metric.HadamardSimplexRealization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Ray-Ball Cover Nerves and Exterior Homotopy Maps for $\mathrm{CAT}(0)$ Spaces

This module develops pointed ray-ball covers of `Metric.GeodesicRay x₀`, double-radius refinement
with base-separation bounds, the exterior partition-of-unity map into the nerve realization,
induced homomorphisms from fundamental groups of closed-ball complements to nerve fundamental
groups, and the barycentric nerve-to-complement map with radius-change homotopy coherence under
standard Lean axioms.

## Main definitions

- `PaperLib.Metric.rayBallCover`: pointed open cover of `Metric.GeodesicRay x₀` by evaluation
  balls centered at points of a finite set `S` containing `w`.
- `PaperLib.Metric.rayGoodRegion`: exterior good region around radius `r`.
- `PaperLib.Metric.rayCoverNerveMap`, `PaperLib.Metric.rayAtInfinityToNerveMap`,
  `PaperLib.Metric.rayAtInfinityToNerve`: partition-of-unity exterior-to-nerve map and induced
  fundamental-group homomorphism.
- `PaperLib.Metric.nerveToComplement`: barycentric realization map from the ray-ball cover nerve
  into the exterior complement `(K : Set X)ᶜ`.

## Main results

- `PaperLib.Metric.rayBallCover_idx`, `PaperLib.Metric.rayBallCover_base`,
  `PaperLib.Metric.rayBallCover_sets`, `PaperLib.Metric.exists_rayBallCover_refines`.
- `PaperLib.Metric.rayGoodRegion_def`, `PaperLib.Metric.mem_rayGoodRegion_iff`,
  `PaperLib.Metric.isOpen_rayGoodRegion`, `PaperLib.Metric.ray_mem_rayGoodRegion`,
  `PaperLib.Metric.exists_closedBall_compl_catZeroContract_mem_rayGoodRegion`,
  `PaperLib.Metric.rayCoverNerveMap_apply_val`,
  `PaperLib.Metric.rayCoverNerveMap_dist_lt_of_mem_support`,
  `PaperLib.Metric.rayCoverNerveMap_base`, `PaperLib.Metric.catZeroContract_geodesicRay`,
  `PaperLib.Metric.catZeroContract_geodesicRay_eq_min`,
  `PaperLib.Metric.rayAtInfinityToNerveMap_apply`,
  `PaperLib.Metric.rayAtInfinityToNerveMap_apply_eq_base`,
  `PaperLib.Metric.rayAtInfinityToNerveMap_base`,
  `PaperLib.Metric.rayAtInfinityToNerve_eq_mapOfEq`,
  `PaperLib.Metric.rayAtInfinityToNerve_eq_of_refines`,
  `PaperLib.Metric.mapOfEq_fundamentalGroupMulEquivOfPath_symm_const`,
  `PaperLib.Metric.fundamentalGroupMulEquivOfPath_mapOfEq_eq`,
  `PaperLib.Metric.mapOfEq_eq_of_pointed_homotopy`,
  `PaperLib.Metric.nerve_straightLine_pointed_homotopy`.
- `PaperLib.Metric.nerveToComplement_apply_val`, `PaperLib.Metric.nerveToComplement_base`,
  `PaperLib.Metric.nerveToComplement_homotopy_of_refines`.

## References

* G. R. Conner and H. Fischer, *The fundamental group of a visual boundary versus the fundamental
  group at infinity*, Topology Appl. **129** (2003), no. 1, 73–78,
  doi:10.1016/S0166-8641(02)00140-2.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften **319**, Springer-Verlag, Berlin (1999), Chapter II.8,
  ISBN 978-3-540-64324-1, doi:10.1007/978-3-662-12494-9.
-/

public section

open Set Topology ContinuousMap

namespace PaperLib.Metric

open PaperLib.TopologicalSpace _root_.Metric _root_.TopologicalSpace

universe u

/-! ### 1. Pointed Ray-Ball Covers and Double-Radius Refinement -/

section RayBallCover

variable {X : Type u} [MetricSpace X] {x₀ : X}

/-- Pointed open cover of `Metric.GeodesicRay x₀` by evaluation balls
`{η | dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c}` centered at points of a finite set `S`
containing `w`. -/
@[expose] def rayBallCover (w : GeodesicRay x₀) (S : Finset (GeodesicRay x₀)) (hw : w ∈ S)
    (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c) :
    CechOpenCover (GeodesicRay x₀) w where
  Idx := ↥S
  base := ⟨w, hw⟩
  sets c := {η : GeodesicRay x₀ | dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c}
  isOpen_sets c := GeodesicRay.isOpen_eval_ball hr.le (c.1 ⟨r, hr.le⟩) (rad c)
  nonempty_sets c := ⟨c.1, by simp [hrad c]⟩
  mem_base := by simp [hrad ⟨w, hw⟩]
  iUnion_eq_univ := by
    ext η; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]; exact hcov η

/-- Index type of `PaperLib.Metric.rayBallCover`. -/
theorem rayBallCover_idx (w : GeodesicRay x₀) (S : Finset (GeodesicRay x₀)) (hw : w ∈ S)
    (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c) :
    (rayBallCover w S hw r hr rad hrad hcov).Idx = ↥S := rfl

/-- Base index of `PaperLib.Metric.rayBallCover`. -/
@[simp] theorem rayBallCover_base (w : GeodesicRay x₀) (S : Finset (GeodesicRay x₀)) (hw : w ∈ S)
    (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c) :
    (rayBallCover w S hw r hr rad hrad hcov).base = ⟨w, hw⟩ := rfl

/-- Open sets of `PaperLib.Metric.rayBallCover`. -/
@[simp] theorem rayBallCover_sets (w : GeodesicRay x₀) (S : Finset (GeodesicRay x₀)) (hw : w ∈ S)
    (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (c : ↥S) : (rayBallCover w S hw r hr rad hrad hcov).sets c =
      {η : GeodesicRay x₀ | dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c} := rfl

/-- Every pointed open cover `U` of `GeodesicRay x₀` at `w` is refined by the doubled-radius
ray-ball cover at a sufficiently large radius `r ≥ r₀`, with radii bounded by `δ_max` and
base-separation bounds away from `w`. -/
theorem exists_rayBallCover_refines [ProperSpace X] [TauCeti.IsCATZeroSpace X]
    (w : GeodesicRay x₀) (U : CechOpenCover (GeodesicRay x₀) w) (r₀ δ_max : ℝ)
    (hr₀ : 0 < r₀) (hδ : 0 < δ_max) :
    ∃ (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ)
      (_hrad : ∀ c, 0 < rad c)
      (_hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
      (φ : ↥S → U.Idx),
      r₀ ≤ r ∧ (∀ c, rad c ≤ δ_max) ∧ φ ⟨w, hw⟩ = U.base ∧
      (∀ c, ∀ η : GeodesicRay x₀,
        dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c → η ∈ U.sets (φ c)) ∧
      (∀ c : ↥S, c.1 ≠ w → 2 * rad c ≤ dist (w ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩)) := by
  classical
  let idxChoice : GeodesicRay x₀ → U.Idx := fun γ ↦
    if γ = w then U.base
    else (mem_iUnion.mp (U.iUnion_eq_univ.symm ▸ mem_univ γ)).choose
  have hidx_w : idxChoice w = U.base := by simp [idxChoice]
  have hmem_idx (γ : GeodesicRay x₀) : γ ∈ U.sets (idxChoice γ) := by
    by_cases hγ : γ = w
    · subst hγ; simpa [idxChoice] using U.mem_base
    · simp only [idxChoice, hγ, ↓reduceIte]
      exact (mem_iUnion.mp (U.iUnion_eq_univ.symm ▸ mem_univ γ)).choose_spec
  have hnhds (γ : GeodesicRay x₀) : ∃ (rγ : ℝ) (hrγ : 0 < rγ), ∃ εγ > 0,
      {η : GeodesicRay x₀ | dist (η ⟨rγ, hrγ.le⟩) (γ ⟨rγ, hrγ.le⟩) < εγ} ⊆
        U.sets (idxChoice γ) :=
    GeodesicRay.exists_radius_eps_subset_of_mem_nhds
      ((U.isOpen_sets (idxChoice γ)).mem_nhds (hmem_idx γ))
  choose rFun hrFun εFun hεFun hsubFun using hnhds
  let B : GeodesicRay x₀ → Set (GeodesicRay x₀) := fun γ ↦
    {η : GeodesicRay x₀ |
      dist (η ⟨rFun γ, (hrFun γ).le⟩) (γ ⟨rFun γ, (hrFun γ).le⟩) < εFun γ / 2}
  obtain ⟨T₀, hT₀⟩ := isCompact_univ.elim_finite_subcover B
    (fun γ ↦ GeodesicRay.isOpen_eval_ball (hrFun γ).le _ _)
    (fun γ _ ↦ mem_iUnion.mpr ⟨γ, by simp [B, half_pos (hεFun γ)]⟩)
  let T : Finset (GeodesicRay x₀) := insert w T₀
  have hT_ne : T.Nonempty := ⟨w, Finset.mem_insert_self w T₀⟩
  let r : ℝ := max r₀ (T.sup' hT_ne rFun)
  have hr₀_le : r₀ ≤ r := le_max_left _ _
  have hr : 0 < r := hr₀.trans_le hr₀_le
  have hr_le (γ : GeodesicRay x₀) (hγ : γ ∈ T) : rFun γ ≤ r :=
    (Finset.le_sup' rFun hγ).trans (le_max_right _ _)
  let εmin : ℝ := T.inf' hT_ne (fun γ ↦ εFun γ / 2)
  have hεmin_pos : 0 < εmin := (Finset.lt_inf'_iff hT_ne).mpr fun γ _ ↦ half_pos (hεFun γ)
  have hεmin_le (γ : GeodesicRay x₀) (hγ : γ ∈ T) : εmin ≤ εFun γ / 2 :=
    Finset.inf'_le (fun γ ↦ εFun γ / 2) hγ
  let ε₁ : ℝ := min δ_max εmin / 8
  have hε₁_pos : 0 < ε₁ := div_pos (lt_min hδ hεmin_pos) (by norm_num)
  let Kout : Set (GeodesicRay x₀) :=
    {η : GeodesicRay x₀ | 2 * ε₁ ≤ dist (η ⟨r, hr.le⟩) (w ⟨r, hr.le⟩)}
  have hKout_cpt : IsCompact Kout := (isClosed_le continuous_const
    ((GeodesicRay.continuous_eval_const x₀ ⟨r, hr.le⟩).dist continuous_const)).isCompact
  let Uout : ↥Kout → Set (GeodesicRay x₀) := fun c ↦
    {η : GeodesicRay x₀ | dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < ε₁ / 2}
  obtain ⟨Tout, hTout⟩ := hKout_cpt.elim_finite_subcover Uout
    (fun c ↦ GeodesicRay.isOpen_eval_ball hr.le _ _)
    (fun η hη ↦ mem_iUnion.mpr ⟨⟨η, hη⟩, by simp [Uout, half_pos hε₁_pos]⟩)
  let S₀ : Finset (GeodesicRay x₀) := Tout.image Subtype.val
  let S : Finset (GeodesicRay x₀) := insert w S₀
  have hw : w ∈ S := Finset.mem_insert_self w S₀
  let rad : ↥S → ℝ := fun c ↦ if c.1 = w then 2 * ε₁ else ε₁ / 2
  have hrad (c : ↥S) : 0 < rad c := by dsimp only [rad]; split_ifs <;> positivity
  have hrad_le (c : ↥S) : rad c ≤ δ_max := by
    have : ε₁ ≤ δ_max / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    dsimp only [rad]; split_ifs <;> linarith
  have hS₀_Kout {c : GeodesicRay x₀} (hc : c ∈ S₀) : c ∈ Kout := by
    obtain ⟨⟨c, hcK⟩, _, rfl⟩ := Finset.mem_image.mp hc; exact hcK
  have hS₀_ne_w {c : GeodesicRay x₀} (hc : c ∈ S₀) : c ≠ w := fun heq ↦ by
    have hmem : c ∈ Kout := hS₀_Kout hc
    simp only [Kout, mem_ofPred_eq, heq, dist_self] at hmem; linarith
  have hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c := by
    intro η
    by_cases hηw : dist (η ⟨r, hr.le⟩) (w ⟨r, hr.le⟩) < 2 * ε₁
    · exact ⟨⟨w, hw⟩, by simpa [rad] using hηw⟩
    · obtain ⟨⟨c, hcK⟩, hcTout, hdist⟩ :=
      mem_iUnion₂.mp (hTout (by simpa [Kout] using le_of_not_gt hηw))
      dsimp only [Uout, mem_ofPred_eq] at hdist
      have hcS₀ : c ∈ S₀ := Finset.mem_image_of_mem Subtype.val hcTout
      exact ⟨⟨c, Finset.mem_insert_of_mem hcS₀⟩, by simpa [rad, hS₀_ne_w hcS₀] using hdist⟩
  have hT_cov (c : GeodesicRay x₀) : ∃ γ ∈ T, c ∈ B γ := by
    obtain ⟨γ, hγT₀, hcB⟩ := mem_iUnion₂.mp (hT₀ (mem_univ c))
    exact ⟨γ, Finset.mem_insert_of_mem hγT₀, hcB⟩
  let φ : ↥S → U.Idx := fun c ↦ if c.1 = w then U.base else idxChoice (hT_cov c.1).choose
  have hφ : ∀ c : ↥S, ∀ η : GeodesicRay x₀,
      dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c → η ∈ U.sets (φ c) := by
    intro c η hdist
    have hε₁_min : 4 * ε₁ ≤ εmin := by
      have : ε₁ ≤ εmin / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith
    by_cases hcw : c.1 = w
    · have hwT : w ∈ T := Finset.mem_insert_self w T₀
      have hdist_r : dist (η ⟨r, hr.le⟩) (w ⟨r, hr.le⟩) < 4 * ε₁ := by
        simp only [rad, hcw, ↓reduceIte] at hdist; linarith
      have hmon := GeodesicRay.dist_le_of_le η w (hrFun w).le (hr_le w hwT)
      have hdist_w : dist (η ⟨rFun w, (hrFun w).le⟩) (w ⟨rFun w, (hrFun w).le⟩) < εFun w := by
        linarith [hεmin_le w hwT, hεFun w]
      simpa [φ, hcw, hidx_w] using hsubFun w hdist_w
    · let γ := (hT_cov c.1).choose
      have hγT : γ ∈ T := (hT_cov c.1).choose_spec.1
      have hcB : dist (c.1 ⟨rFun γ, (hrFun γ).le⟩) (γ ⟨rFun γ, (hrFun γ).le⟩) < εFun γ / 2 :=
        (hT_cov c.1).choose_spec.2
      have hdist_r : dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < ε₁ := by
        simp only [rad, hcw, ↓reduceIte] at hdist; linarith
      have hmon := GeodesicRay.dist_le_of_le η c.1 (hrFun γ).le (hr_le γ hγT)
      have htri := dist_triangle (η ⟨rFun γ, (hrFun γ).le⟩) (c.1 ⟨rFun γ, (hrFun γ).le⟩)
        (γ ⟨rFun γ, (hrFun γ).le⟩)
      have hdist_γ : dist (η ⟨rFun γ, (hrFun γ).le⟩) (γ ⟨rFun γ, (hrFun γ).le⟩) < εFun γ := by
        linarith [hεmin_le γ hγT, hεFun γ]
      simpa [φ, hcw] using hsubFun γ hdist_γ
  have hsep : ∀ c : ↥S, c.1 ≠ w → 2 * rad c ≤ dist (w ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) := fun c hcw ↦ by
    have hdk : 2 * ε₁ ≤ dist (c.1 ⟨r, hr.le⟩) (w ⟨r, hr.le⟩) :=
      hS₀_Kout ((Finset.mem_insert.mp c.2).resolve_left hcw)
    rw [dist_comm] at hdk; simp only [rad, hcw, ↓reduceIte]; linarith
  exact ⟨S, hw, r, hr, rad, hrad, hcov, φ, hr₀_le, hrad_le, by simp [φ], hφ, hsep⟩

end RayBallCover

/-! ### 2. Exterior Good Region, Partition-of-Unity Nerve Map, and Local Homomorphism -/

section GoodRegionAndNerveMap

variable {X : Type u} [MetricSpace X]

/-- Exterior good region around radius `r` where points lie within `rad c` of some cover center
`c r` and within `δ_near` of some geodesic ray evaluation `η r`. -/
def rayGoodRegion (x₀ : X) (S : Finset (GeodesicRay x₀)) (r : ℝ) (hr : 0 < r)
    (rad : ↥S → ℝ) (δ_near : ℝ) : Set X :=
  (⋃ c : ↥S, _root_.Metric.ball (c.1 ⟨r, hr.le⟩) (rad c)) ∩
    (⋃ η : GeodesicRay x₀, _root_.Metric.ball (η ⟨r, hr.le⟩) δ_near)

/-- Definitional unfolding of `PaperLib.Metric.rayGoodRegion`. -/
theorem rayGoodRegion_def (x₀ : X) (S : Finset (GeodesicRay x₀)) (r : ℝ) (hr : 0 < r)
    (rad : ↥S → ℝ) (δ_near : ℝ) :
    rayGoodRegion x₀ S r hr rad δ_near =
      (⋃ c : ↥S, _root_.Metric.ball (c.1 ⟨r, hr.le⟩) (rad c)) ∩
        (⋃ η : GeodesicRay x₀, _root_.Metric.ball (η ⟨r, hr.le⟩) δ_near) := by
  rw [rayGoodRegion]

/-- Membership characterization for `PaperLib.Metric.rayGoodRegion`. -/
theorem mem_rayGoodRegion_iff {x₀ : X} {S : Finset (GeodesicRay x₀)} {r : ℝ} {hr : 0 < r}
    {rad : ↥S → ℝ} {δ_near : ℝ} {y : X} :
    y ∈ rayGoodRegion x₀ S r hr rad δ_near ↔
      (∃ c : ↥S, dist y (c.1 ⟨r, hr.le⟩) < rad c) ∧
        (∃ η : GeodesicRay x₀, dist y (η ⟨r, hr.le⟩) < δ_near) := by
  simp [rayGoodRegion_def, mem_iUnion, mem_ball]

/-- `PaperLib.Metric.rayGoodRegion` is open in `X`. -/
theorem isOpen_rayGoodRegion (x₀ : X) (S : Finset (GeodesicRay x₀)) (r : ℝ) (hr : 0 < r)
    (rad : ↥S → ℝ) (δ_near : ℝ) :
    IsOpen (rayGoodRegion x₀ S r hr rad δ_near) := by
  rw [rayGoodRegion_def]
  exact (isOpen_iUnion fun _ ↦ isOpen_ball).inter (isOpen_iUnion fun _ ↦ isOpen_ball)

/-- Every ray evaluation `η r` lies in `PaperLib.Metric.rayGoodRegion` when the ray balls cover
`GeodesicRay x₀` and `0 < δ_near`. -/
theorem ray_mem_rayGoodRegion {x₀ : X} {S : Finset (GeodesicRay x₀)} {r : ℝ} (hr : 0 < r)
    {rad : ↥S → ℝ} {δ_near : ℝ} (hδ : 0 < δ_near)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (η : GeodesicRay x₀) :
    η ⟨r, hr.le⟩ ∈ rayGoodRegion x₀ S r hr rad δ_near :=
  mem_rayGoodRegion_iff.mpr ⟨hcov η, ⟨η, by simpa using hδ⟩⟩

/-- In a proper $\mathrm{CAT}(0)$ space, radial geodesic contractions from outside a sufficiently
large closed ball `closedBall x₀ R` (`R ≥ max 1 r`) land inside `PaperLib.Metric.rayGoodRegion`. -/
theorem exists_closedBall_compl_catZeroContract_mem_rayGoodRegion [ProperSpace X]
    [TauCeti.IsCATZeroSpace X] (x₀ : X) (S : Finset (GeodesicRay x₀)) (r : ℝ) (hr : 0 < r)
    (rad : ↥S → ℝ) (δ_near : ℝ) (hδ : 0 < δ_near)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c) :
    ∃ R ≥ max 1 r, ∀ x ∉ closedBall x₀ R,
      catZeroContract x₀ r x ∈ rayGoodRegion x₀ S r hr rad δ_near := by
  obtain ⟨R₀, -, hR₀⟩ := exists_closedBall_compl_catZeroContract_mem hr
    (isOpen_rayGoodRegion x₀ S r hr rad δ_near) (ray_mem_rayGoodRegion hr hδ hcov)
  refine ⟨max (max 1 r) R₀, le_max_left _ _, fun x hx ↦ hR₀ x ?_⟩
  exact fun hmem ↦ hx (closedBall_subset_closedBall (le_max_right _ _) hmem)

private lemma faces_finite_of_finite {ι : Type*} [Finite ι]
    (K : AbstractSimplicialComplex ι) : K.faces.Finite := by
  let _ := Fintype.ofFinite ι
  exact (Finset.univ : Finset ι).powerset.finite_toSet.subset
    fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)

private lemma mem_range_realization_coe_of_finite {ι : Type*} [Fintype ι]
    (K : AbstractSimplicialComplex ι) {z : ι → ℝ} (hnn : ∀ i, 0 ≤ z i)
    (hsum : ∑ i, z i = 1) (hsupp : (Finsupp.equivFunOnFinite.symm z).support ∈ K) :
    z ∈ range (fun x : K.Realization ↦ (x.1 : ι → ℝ)) := by
  classical
  let f : ι →₀ ℝ := Finsupp.equivFunOnFinite.symm z
  have hf_mem : f ∈ (AbstractSimplicialComplex.standardGeometricComplex K).space := by
    rw [AbstractSimplicialComplex.mem_realization_iff]
    refine ⟨f.support, hsupp, ?_⟩
    rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_, Finset.Subset.rfl⟩
    · simpa only [f, Finsupp.equivFunOnFinite_symm_apply_apply] using hnn i
    · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simpa only [f, Finsupp.equivFunOnFinite_symm_apply_apply] using hsum
  exact ⟨⟨f, hf_mem⟩, funext fun i ↦ by simp [f]⟩

private lemma totalWeight_pos {x₀ : X} {S : Finset (GeodesicRay x₀)} {r : ℝ} (hr : 0 < r)
    {rad : ↥S → ℝ} {δ_near : ℝ} (y : ↥(rayGoodRegion x₀ S r hr rad δ_near)) :
    0 < ∑ c : ↥S, max (0 : ℝ) (rad c - dist y.1 (c.1 ⟨r, hr.le⟩)) := by
  obtain ⟨⟨c₀, hc₀⟩, -⟩ := mem_rayGoodRegion_iff.mp y.2
  let f : ↥S → ℝ := fun c ↦ max (0 : ℝ) (rad c - dist y.1 (c.1 ⟨r, hr.le⟩))
  have hpos : (0 : ℝ) < f c₀ := lt_max_of_lt_right (sub_pos.mpr hc₀)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := f) (fun _ _ ↦ le_max_left _ _)
    (Finset.mem_univ c₀))

private lemma rayCoverNerveCoords_mem_range {x₀ : X} (w : GeodesicRay x₀)
    (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ)
    (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (δ_near : ℝ) (hδ_near : ∀ c, δ_near ≤ rad c)
    (y : ↥(rayGoodRegion x₀ S r hr rad δ_near)) :
    let W := rayBallCover w S hw r hr (fun c ↦ 2 * rad c)
      (fun c ↦ mul_pos zero_lt_two (hrad c))
      (fun η ↦ let ⟨c, hc⟩ := hcov η; ⟨c, lt_trans hc (lt_two_mul_self (hrad c))⟩)
    let weight : ↥S → ℝ := fun c ↦ max 0 (rad c - dist y.1 (c.1 ⟨r, hr.le⟩))
    let total : ℝ := ∑ c : ↥S, weight c
    (fun c : ↥S ↦ weight c / total) ∈ range (fun z : W.nerve.Realization ↦ (z.1 : ↥S → ℝ)) := by
  classical
  intro W weight total
  have htot : 0 < total := totalWeight_pos hr y
  let f : ↥S →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun c : ↥S ↦ weight c / total)
  let g : W.Idx →₀ ℝ := f
  have hg_mem : g ∈ (AbstractSimplicialComplex.standardGeometricComplex W.nerve).space := by
    rw [AbstractSimplicialComplex.mem_realization_iff]
    refine ⟨g.support, ?_, ?_⟩
    · rw [AbstractSimplicialComplex.mem_nerve_iff]
      obtain ⟨⟨c₀, hc₀⟩, ⟨η, hη⟩⟩ := mem_rayGoodRegion_iff.mp y.2
      let c₀W : W.Idx := c₀
      have hmem_c₀ : c₀W ∈ g.support := by
        change c₀ ∈ f.support
        rw [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply]
        exact (div_pos (lt_max_of_lt_right (sub_pos.mpr hc₀)) htot).ne'
      refine ⟨⟨c₀W, hmem_c₀⟩, η, mem_iInter₂.mpr fun (c : W.Idx) hc ↦ ?_⟩
      let cS : ↥S := c; change cS ∈ f.support at hc
      rw [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply] at hc
      have hdist_c : dist y.1 (cS.1 ⟨r, hr.le⟩) < rad cS := by
        by_contra hle
        have h0 : weight cS = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_gt hle))
        exact hc (by simp [h0])
      have htri := dist_triangle (η ⟨r, hr.le⟩) y.1 (cS.1 ⟨r, hr.le⟩)
      rw [dist_comm (η ⟨r, hr.le⟩) y.1] at htri
      change dist (η ⟨r, hr.le⟩) (cS.1 ⟨r, hr.le⟩) < 2 * rad cS
      linarith [hδ_near cS]
    · rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      refine ⟨fun i ↦ ?_, ?_, Finset.Subset.rfl⟩
      · let iS : ↥S := i; change 0 ≤ f iS
        simpa only [f, Finsupp.equivFunOnFinite_symm_apply_apply] using
          div_nonneg (le_max_left _ _) htot.le
      · change (f.sum fun _ x ↦ x) = 1
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp only [f, Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [← Finset.sum_div, div_self htot.ne']
  exact ⟨⟨g, hg_mem⟩, funext fun i ↦ by
    let iS : ↥S := i; change f iS = weight iS / total; simp [f]⟩

/-- Partition-of-unity continuous map from the exterior good region into the nerve realization of
the doubled-radius ray-ball cover. -/
noncomputable def rayCoverNerveMap {x₀ : X} (w : GeodesicRay x₀) (S : Finset (GeodesicRay x₀))
    (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (δ_near : ℝ) (hδ_near : ∀ c, δ_near ≤ rad c) :
    C(↥(rayGoodRegion x₀ S r hr rad δ_near),
      (rayBallCover w S hw r hr (fun c ↦ 2 * rad c) (fun c ↦ mul_pos zero_lt_two (hrad c))
        (fun η ↦ let ⟨c, hc⟩ := hcov η; ⟨c, lt_trans hc (lt_two_mul_self (hrad c))⟩)
      ).nerve.Realization) :=
  let W := rayBallCover w S hw r hr (fun c ↦ 2 * rad c) (fun c ↦ mul_pos zero_lt_two (hrad c))
    (fun η ↦ let ⟨c, hc⟩ := hcov η; ⟨c, lt_trans hc (lt_two_mul_self (hrad c))⟩)
  let _ : Finite W.Idx := inferInstanceAs (Finite ↥S)
  let e := W.nerve.realizationHomeomorphRange (faces_finite_of_finite W.nerve)
  let coords : ↥(rayGoodRegion x₀ S r hr rad δ_near) →
      range (fun z : W.nerve.Realization ↦ (z.1 : ↥S → ℝ)) := fun y ↦
    ⟨fun c ↦ max 0 (rad c - dist y.1 (c.1 ⟨r, hr.le⟩)) /
        ∑ d : ↥S, max 0 (rad d - dist y.1 (d.1 ⟨r, hr.le⟩)),
      rayCoverNerveCoords_mem_range w S hw r hr rad hrad hcov δ_near hδ_near y⟩
  have hcont_w (c : ↥S) : Continuous (fun y : ↥(rayGoodRegion x₀ S r hr rad δ_near) ↦
      max 0 (rad c - dist y.1 (c.1 ⟨r, hr.le⟩))) :=
    continuous_const.max (continuous_const.sub (continuous_subtype_val.dist continuous_const))
  have hcont_tot : Continuous (fun y : ↥(rayGoodRegion x₀ S r hr rad δ_near) ↦
      ∑ d : ↥S, max 0 (rad d - dist y.1 (d.1 ⟨r, hr.le⟩))) :=
    continuous_finsetSum Finset.univ fun d _ ↦ hcont_w d
  ⟨fun y ↦ e.symm (coords y), e.symm.continuous.comp <| Continuous.subtype_mk
    (continuous_pi fun c ↦ (hcont_w c).div hcont_tot fun y ↦ (totalWeight_pos hr y).ne') _⟩

/-- Barycentric coordinate formula for `PaperLib.Metric.rayCoverNerveMap`. -/
@[simp] theorem rayCoverNerveMap_apply_val {x₀ : X} (w : GeodesicRay x₀)
    (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ)
    (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (δ_near : ℝ) (hδ_near : ∀ c, δ_near ≤ rad c)
    (y : ↥(rayGoodRegion x₀ S r hr rad δ_near)) (c : ↥S) :
    (rayCoverNerveMap w S hw r hr rad hrad hcov δ_near hδ_near y).1 c =
      max 0 (rad c - dist y.1 (c.1 ⟨r, hr.le⟩)) /
        ∑ d : ↥S, max 0 (rad d - dist y.1 (d.1 ⟨r, hr.le⟩)) := by
  let W := rayBallCover w S hw r hr (fun c ↦ 2 * rad c) (fun c ↦ mul_pos zero_lt_two (hrad c))
    (fun η ↦ let ⟨c, hc⟩ := hcov η; ⟨c, lt_trans hc (lt_two_mul_self (hrad c))⟩)
  let _ : Finite W.Idx := inferInstanceAs (Finite ↥S)
  have h := AbstractSimplicialComplex.coe_realizationHomeomorphRange_symm_apply
    W.nerve (faces_finite_of_finite W.nerve)
    ⟨fun d ↦ max 0 (rad d - dist y.1 (d.1 ⟨r, hr.le⟩)) /
        ∑ e : ↥S, max 0 (rad e - dist y.1 (e.1 ⟨r, hr.le⟩)),
      rayCoverNerveCoords_mem_range w S hw r hr rad hrad hcov δ_near hδ_near y⟩
  change (((W.nerve.realizationHomeomorphRange _).symm _).1 : ↥S → ℝ) c = _
  rw [h]

/-- Support bound for `PaperLib.Metric.rayCoverNerveMap`: every active vertex center lies
within `rad c` of the image point. -/
theorem rayCoverNerveMap_dist_lt_of_mem_support {x₀ : X} (w : GeodesicRay x₀)
    (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ)
    (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (δ_near : ℝ) (hδ_near : ∀ c, δ_near ≤ rad c)
    (y : ↥(rayGoodRegion x₀ S r hr rad δ_near))
    {c : ↥S} (hc : c ∈ (rayCoverNerveMap w S hw r hr rad hrad hcov δ_near hδ_near y).1.support) :
    dist y.1 (c.1 ⟨r, hr.le⟩) < rad c := by
  have hc0 : (rayCoverNerveMap w S hw r hr rad hrad hcov δ_near hδ_near y).1 c ≠ 0 :=
    Finsupp.mem_support_iff.mp hc
  rw [rayCoverNerveMap_apply_val] at hc0
  by_contra hle
  have h0 : max 0 (rad c - dist y.1 (c.1 ⟨r, hr.le⟩)) = 0 :=
    max_eq_left (sub_nonpos.mpr (le_of_not_gt hle))
  exact hc0 (by simp [h0])

/-- When all centers other than `w` satisfy `rad c ≤ dist (w r) (c r)`,
`PaperLib.Metric.rayCoverNerveMap` sends `w r` to the base vertex of the doubled-radius cover
nerve. -/
theorem rayCoverNerveMap_base {x₀ : X} (w : GeodesicRay x₀) (S : Finset (GeodesicRay x₀))
    (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (δ_near : ℝ) (hδ_near_pos : 0 < δ_near) (hδ_near : ∀ c, δ_near ≤ rad c)
    (hsep : ∀ c : ↥S, c.1 ≠ w → rad c ≤ dist (w ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩)) :
    rayCoverNerveMap w S hw r hr rad hrad hcov δ_near hδ_near
        ⟨w ⟨r, hr.le⟩, ray_mem_rayGoodRegion hr hδ_near_pos hcov w⟩ =
      (rayBallCover w S hw r hr (fun c ↦ 2 * rad c)
        (fun c ↦ mul_pos zero_lt_two (hrad c))
        (fun η ↦ let ⟨c, hc⟩ := hcov η; ⟨c, lt_trans hc (lt_two_mul_self (hrad c))⟩)
      ).baseVertex := by
  rw [AbstractSimplicialComplex.Realization.eq_vertex_iff,
    rayBallCover_base, rayCoverNerveMap_apply_val]
  have hzero (d : ↥S) (hd : d ≠ ⟨w, hw⟩) :
      max 0 (rad d - dist (w ⟨r, hr.le⟩) (d.1 ⟨r, hr.le⟩)) = 0 :=
    max_eq_left (sub_nonpos.mpr (hsep d (fun h ↦ hd (Subtype.ext h))))
  have hsum : (∑ d : ↥S, max 0 (rad d - dist (w ⟨r, hr.le⟩) (d.1 ⟨r, hr.le⟩))) =
      max 0 (rad ⟨w, hw⟩ - dist (w ⟨r, hr.le⟩) (w ⟨r, hr.le⟩)) :=
    Finset.sum_eq_single ⟨w, hw⟩ (fun d _ hd ↦ hzero d hd) (fun h ↦ absurd (Finset.mem_univ _) h)
  have hpos : 0 < max 0 (rad ⟨w, hw⟩ - dist (w ⟨r, hr.le⟩) (w ⟨r, hr.le⟩)) := by
    simpa [dist_self] using hrad ⟨w, hw⟩
  rw [hsum, div_self hpos.ne']

end GoodRegionAndNerveMap

section RayAtInfinityToNerve

variable {X : Type u} [MetricSpace X] [ProperSpace X] [TauCeti.IsCATZeroSpace X] {x₀ : X}

omit [ProperSpace X] in
/-- Contracting a geodesic ray `w` at `s ≥ r ≥ 0` radially to radius `r` gives `w r`. -/
theorem catZeroContract_geodesicRay (w : GeodesicRay x₀) {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hrs : r ≤ s) :
    catZeroContract x₀ r (w ⟨s, hs⟩) = w ⟨r, hr⟩ := by
  rcases hrs.eq_or_lt with rfl | hlt
  · exact catZeroContract_of_dist_le (by rw [w.dist_base_apply])
  · have hs_pos : 0 < s := hr.trans_lt hlt
    have hnot : ¬ dist x₀ (w ⟨s, hs⟩) ≤ r := by rw [w.dist_base_apply]; exact not_le.mpr hlt
    rw [catZeroContract_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), w.dist_base_apply]
    let σ : ℝ → X := fun u ↦ w ⟨max 0 (u * s), le_max_left _ _⟩
    have hσ : TauCeti.IsGeodesicSegment σ x₀ (w ⟨s, hs⟩) := by
      refine ⟨by simp [σ], by simp [σ, max_eq_right hs], fun u hu v hv ↦ ?_⟩
      simp only [σ, max_eq_right (mul_nonneg hu.1 hs), max_eq_right (mul_nonneg hv.1 hs),
        GeodesicRay.dist_apply, GeodesicRay.dist_base_apply, ← sub_mul, abs_mul, abs_of_pos hs_pos]
    have hu : r / s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr hs, (div_le_one hs_pos).mpr hrs⟩
    have hmax : max 0 (r / s * s) = r := by rw [div_mul_cancel₀ _ hs_pos.ne', max_eq_right hr]
    simpa [σ, hmax] using (hσ.eq_catZeroGeodesic hu).symm

omit [ProperSpace X] in
/-- Contracting a geodesic ray `w r` radially to radius `s` gives `w (min r s)`. -/
theorem catZeroContract_geodesicRay_eq_min (w : GeodesicRay x₀) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) :
    catZeroContract x₀ s (w ⟨r, hr⟩) = w ⟨min r s, le_min hr hs⟩ := by
  rcases le_total r s with h | h
  · rw [← show (⟨r, hr⟩ : Ici (0 : ℝ)) = ⟨min r s, le_min hr hs⟩ from
      Subtype.ext (min_eq_left h).symm]
    exact catZeroContract_of_dist_le (by rwa [w.dist_base_apply])
  · rw [← show (⟨s, hs⟩ : Ici (0 : ℝ)) = ⟨min r s, le_min hr hs⟩ from
      Subtype.ext (min_eq_right h).symm]
    exact catZeroContract_geodesicRay w hs hr h

private lemma catZeroContract_rayComplementBasepoint (w : GeodesicRay x₀) {r R : ℝ}
    (hr : 0 < r) (hRr : max 1 r ≤ R) :
    catZeroContract x₀ r
        (rayTailBasepoint w ⟨closedBall x₀ R, isCompact_closedBall x₀ R⟩).1 =
      w ⟨r, hr.le⟩ := by
  have hrt : rayTailEscapeTime w ⟨closedBall x₀ R, isCompact_closedBall x₀ R⟩ = R + 1 :=
    rayTailEscapeTime_closedBall w (by linarith [le_max_left (1 : ℝ) r])
  have hle : r ≤ rayTailEscapeTime w ⟨closedBall x₀ R, isCompact_closedBall x₀ R⟩ := by
    rw [hrt]; linarith [le_max_right (1 : ℝ) r]
  exact catZeroContract_geodesicRay w hr.le
    (rayTailEscapeTime_nonneg w ⟨closedBall x₀ R, isCompact_closedBall x₀ R⟩) hle

/-- Underlying pointed continuous map from `(closedBall x₀ R)ᶜ` to `|N(U)|` factoring through the
partition-of-unity nerve map of a double-radius ray-ball cover. -/
noncomputable def rayAtInfinityToNerveMap (w : GeodesicRay x₀)
    (U : CechOpenCover (GeodesicRay x₀) w) (S : Finset (GeodesicRay x₀)) (hw : w ∈ S)
    (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (φ : ↥S → U.Idx)
    (hφ : ∀ c : ↥S, ∀ η : GeodesicRay x₀,
      dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c → η ∈ U.sets (φ c))
    (δ_near : ℝ) (hδ_near : ∀ c : ↥S, δ_near ≤ rad c) (R : ℝ)
    (hR : ∀ x ∉ closedBall x₀ R, catZeroContract x₀ r x ∈ rayGoodRegion x₀ S r hr rad δ_near) :
    C(↥((closedBall x₀ R)ᶜ), U.nerve.Realization) := by
  classical
  let W := rayBallCover w S hw r hr (fun c ↦ 2 * rad c)
    (fun c ↦ mul_pos zero_lt_two (hrad c))
    (fun η ↦ let ⟨c, hc⟩ := hcov η; ⟨c, lt_trans hc (lt_two_mul_self (hrad c))⟩)
  let fCont : C(↥((closedBall x₀ R)ᶜ), ↥(rayGoodRegion x₀ S r hr rad δ_near)) :=
    ⟨fun x ↦ ⟨catZeroContract x₀ r x.1, hR x.1 x.2⟩,
      ((continuous_catZeroContract x₀ r).comp continuous_subtype_val).subtype_mk _⟩
  let fNerve := rayCoverNerveMap w S hw r hr rad hrad hcov δ_near hδ_near
  let fSimp := (CechOpenCover.nerveSimplicialMap (V := W) (U := U) φ fun c η hη ↦
    have hη' : dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c := hη
    hφ c η hη').realizationMap
  exact fSimp.comp (fNerve.comp fCont)

omit [ProperSpace X] in
/-- Evaluation formula for `PaperLib.Metric.rayAtInfinityToNerveMap`. -/
theorem rayAtInfinityToNerveMap_apply (w : GeodesicRay x₀)
    (U : CechOpenCover (GeodesicRay x₀) w) [DecidableEq U.Idx]
    (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ)
    (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (φ : ↥S → U.Idx)
    (hφ : ∀ c : ↥S, ∀ η : GeodesicRay x₀,
      dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c → η ∈ U.sets (φ c))
    (δ_near : ℝ) (hδ_near : ∀ c : ↥S, δ_near ≤ rad c) (R : ℝ)
    (hR : ∀ x ∉ closedBall x₀ R, catZeroContract x₀ r x ∈ rayGoodRegion x₀ S r hr rad δ_near)
    (x : ↥((closedBall x₀ R)ᶜ)) :
    rayAtInfinityToNerveMap w U S hw r hr rad hrad hcov φ hφ δ_near hδ_near R hR x =
      (CechOpenCover.nerveSimplicialMap
        (V := rayBallCover w S hw r hr (fun c ↦ 2 * rad c)
          (fun c ↦ mul_pos zero_lt_two (hrad c))
          (fun η ↦ let ⟨c, hc⟩ := hcov η; ⟨c, lt_trans hc (lt_two_mul_self (hrad c))⟩))
        (U := U) φ fun c η hη ↦
          have hη' : dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c := hη
          hφ c η hη').realizationMap
        (rayCoverNerveMap w S hw r hr rad hrad hcov δ_near hδ_near
          ⟨catZeroContract x₀ r x.1, hR x.1 x.2⟩) := by
  have hdec : ‹DecidableEq U.Idx› = fun a b ↦ Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  subst hdec
  rw [rayAtInfinityToNerveMap]; rfl

omit [ProperSpace X] in
/-- Any point whose radial contraction to `r` equals `w r` maps to `U.baseVertex` under
`PaperLib.Metric.rayAtInfinityToNerveMap`. -/
theorem rayAtInfinityToNerveMap_apply_eq_base (w : GeodesicRay x₀)
    (U : CechOpenCover (GeodesicRay x₀) w) (S : Finset (GeodesicRay x₀)) (hw : w ∈ S)
    (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (φ : ↥S → U.Idx) (hφ0 : φ ⟨w, hw⟩ = U.base)
    (hφ : ∀ c : ↥S, ∀ η : GeodesicRay x₀,
      dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c → η ∈ U.sets (φ c))
    (hsep : ∀ c : ↥S, c.1 ≠ w → rad c ≤ dist (w ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩))
    (δ_near : ℝ) (hδ_near_pos : 0 < δ_near) (hδ_near : ∀ c : ↥S, δ_near ≤ rad c)
    (R : ℝ)
    (hR : ∀ x ∉ closedBall x₀ R, catZeroContract x₀ r x ∈ rayGoodRegion x₀ S r hr rad δ_near)
    (z : ↥((closedBall x₀ R)ᶜ)) (hz : catZeroContract x₀ r z.1 = w ⟨r, hr.le⟩) :
    rayAtInfinityToNerveMap w U S hw r hr rad hrad hcov φ hφ δ_near hδ_near R hR z =
      U.baseVertex := by
  classical
  rw [rayAtInfinityToNerveMap_apply]
  have hpt : (⟨catZeroContract x₀ r z.1, hR z.1 z.2⟩ : ↥(rayGoodRegion x₀ S r hr rad δ_near)) =
      ⟨w ⟨r, hr.le⟩, ray_mem_rayGoodRegion hr hδ_near_pos hcov w⟩ := Subtype.ext hz
  rw [hpt, rayCoverNerveMap_base w S hw r hr rad hrad hcov δ_near hδ_near_pos hδ_near hsep,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex, rayBallCover_base]
  let W := rayBallCover w S hw r hr (fun c ↦ 2 * rad c) (fun c ↦ mul_pos zero_lt_two (hrad c))
    (fun η ↦ let ⟨c, hc⟩ := hcov η; ⟨c, lt_trans hc (lt_two_mul_self (hrad c))⟩)
  let wS : ↥S := ⟨w, hw⟩; let wW : W.Idx := wS; let φW : W.Idx → U.Idx := φ
  have hna : (CechOpenCover.nerveSimplicialMap (V := W) (U := U) φW (fun c η hη ↦
      have hη' : dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c := hη
      hφ c η hη')) wW = φ wS :=
    CechOpenCover.nerveSimplicialMap_apply (V := W) (U := U) φW _ wW
  change U.nerve.vertex
    (CechOpenCover.nerveSimplicialMap (V := W) (U := U) φW _ wW) = U.baseVertex
  rw [hna, hφ0]

/-- Value of `PaperLib.Metric.rayAtInfinityToNerveMap` at the ray complement basepoint is
`U.baseVertex`. -/
theorem rayAtInfinityToNerveMap_base (w : GeodesicRay x₀) (U : CechOpenCover (GeodesicRay x₀) w)
    (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ)
    (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (φ : ↥S → U.Idx) (hφ0 : φ ⟨w, hw⟩ = U.base)
    (hφ : ∀ c : ↥S, ∀ η : GeodesicRay x₀,
      dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c → η ∈ U.sets (φ c))
    (hsep : ∀ c : ↥S, c.1 ≠ w → rad c ≤ dist (w ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩))
    (δ_near : ℝ) (hδ_near_pos : 0 < δ_near) (hδ_near : ∀ c : ↥S, δ_near ≤ rad c)
    (R : ℝ) (hRr : max 1 r ≤ R)
    (hR : ∀ x ∉ closedBall x₀ R, catZeroContract x₀ r x ∈ rayGoodRegion x₀ S r hr rad δ_near) :
    rayAtInfinityToNerveMap w U S hw r hr rad hrad hcov φ hφ δ_near hδ_near R hR
        (rayTailBasepoint w ⟨closedBall x₀ R, isCompact_closedBall x₀ R⟩) = U.baseVertex :=
  rayAtInfinityToNerveMap_apply_eq_base w U S hw r hr rad hrad hcov φ hφ0 hφ hsep δ_near
    hδ_near_pos hδ_near R hR _ (catZeroContract_rayComplementBasepoint w hr hRr)

/-- Forward homomorphism from `π₁(X \ B(x₀, R), p_R(w))` to `π₁(|N(U)|, *_U)` induced by radial
contraction followed by `PaperLib.Metric.rayCoverNerveMap` and the refinement simplicial map `φ`. -/
noncomputable def rayAtInfinityToNerve (w : GeodesicRay x₀)
    (U : CechOpenCover (GeodesicRay x₀) w) (S : Finset (GeodesicRay x₀)) (hw : w ∈ S)
    (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (φ : ↥S → U.Idx) (hφ0 : φ ⟨w, hw⟩ = U.base)
    (hφ : ∀ c : ↥S, ∀ η : GeodesicRay x₀,
      dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c → η ∈ U.sets (φ c))
    (hsep : ∀ c : ↥S, c.1 ≠ w → rad c ≤ dist (w ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩))
    (δ_near : ℝ) (hδ_near_pos : 0 < δ_near) (hδ_near : ∀ c : ↥S, δ_near ≤ rad c)
    (R : ℝ) (hRr : max 1 r ≤ R)
    (hR : ∀ x ∉ closedBall x₀ R, catZeroContract x₀ r x ∈ rayGoodRegion x₀ S r hr rad δ_near) :
    FundamentalGroup ↥((closedBall x₀ R)ᶜ)
        (rayTailBasepoint w ⟨closedBall x₀ R, isCompact_closedBall x₀ R⟩) →*
      FundamentalGroup U.nerve.Realization U.baseVertex :=
  FundamentalGroup.mapOfEq
    (rayAtInfinityToNerveMap w U S hw r hr rad hrad hcov φ hφ δ_near hδ_near R hR)
    (rayAtInfinityToNerveMap_base w U S hw r hr rad hrad hcov φ hφ0 hφ hsep δ_near
      hδ_near_pos hδ_near R hRr hR)

/-- Evaluation formula for `PaperLib.Metric.rayAtInfinityToNerve` via `FundamentalGroup.mapOfEq`. -/
theorem rayAtInfinityToNerve_eq_mapOfEq (w : GeodesicRay x₀)
    (U : CechOpenCover (GeodesicRay x₀) w) (S : Finset (GeodesicRay x₀)) (hw : w ∈ S)
    (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (φ : ↥S → U.Idx) (hφ0 : φ ⟨w, hw⟩ = U.base)
    (hφ : ∀ c : ↥S, ∀ η : GeodesicRay x₀,
      dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c → η ∈ U.sets (φ c))
    (hsep : ∀ c : ↥S, c.1 ≠ w → rad c ≤ dist (w ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩))
    (δ_near : ℝ) (hδ_near_pos : 0 < δ_near) (hδ_near : ∀ c : ↥S, δ_near ≤ rad c)
    (R : ℝ) (hRr : max 1 r ≤ R)
    (hR : ∀ x ∉ closedBall x₀ R, catZeroContract x₀ r x ∈ rayGoodRegion x₀ S r hr rad δ_near) :
    rayAtInfinityToNerve w U S hw r hr rad hrad hcov φ hφ0 hφ hsep δ_near
        hδ_near_pos hδ_near R hRr hR =
      FundamentalGroup.mapOfEq
        (rayAtInfinityToNerveMap w U S hw r hr rad hrad hcov φ hφ δ_near hδ_near R hR)
        (rayAtInfinityToNerveMap_base w U S hw r hr rad hrad hcov φ hφ0 hφ hsep δ_near
          hδ_near_pos hδ_near R hRr hR) := by rw [rayAtInfinityToNerve]

private lemma fundamentalGroupMulEquivOfPath_symm_const_eq {B : Type*} [TopologicalSpace B]
    (b₀ b₁ : B) (hb : b₁ = b₀) (p : Path b₀ b₁) (hp : ∀ u, p u = b₀)
    (g : FundamentalGroup B b₁) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm g =
      { asHom := Path.Homotopic.Quotient.cast g.asHom hb.symm hb.symm } := by
  subst hb
  rw [show p = Path.refl _ from Path.ext (funext hp),
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
  obtain ⟨q⟩ := g; induction q using Quotient.inductionOn with | h γ => rfl

/-- If `f` is constant at `b₀` along a path `γ`, then `mapOfEq f h₀` commutes with inverse
basepoint change along `γ`. -/
theorem mapOfEq_fundamentalGroupMulEquivOfPath_symm_const {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) {a₀ a₁ : A} {b₀ : B}
    (γ : Path a₀ a₁) (h₀ : f a₀ = b₀) (h₁ : f a₁ = b₀) (hconst : ∀ u, f (γ u) = b₀)
    (g : FundamentalGroup A a₁) :
    FundamentalGroup.mapOfEq f h₀ ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm g) =
      FundamentalGroup.mapOfEq f h₁ g := by
  subst h₀; rw [FundamentalGroup.mapOfEq_rfl]
  have hnat := FundamentalGroup.map_fundamentalGroupMulEquivOfPath f γ
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm g)
  rw [MulEquiv.apply_symm_apply] at hnat
  have hsymm : FundamentalGroup.map f a₀
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm g) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map f.continuous)).symm
        (FundamentalGroup.map f a₁ g) := by
    apply (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map f.continuous)).injective
    rw [MulEquiv.apply_symm_apply, hnat]
  rw [hsymm, fundamentalGroupMulEquivOfPath_symm_const_eq (f a₀) (f a₁) h₁
    (γ.map f.continuous) hconst (FundamentalGroup.map f a₁ g), FundamentalGroup.mapOfEq_apply]
  rfl

/-- Homotopy between `f₀` and `f₁` intertwines `FundamentalGroup.mapOfEq f₀` and `mapOfEq f₁` via
basepoint change along any path `p` homotopic to the basepoint trace `H.evalAt a`. -/
theorem fundamentalGroupMulEquivOfPath_mapOfEq_eq {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {a : A} {y₀ y₁ : B} (f₀ f₁ : C(A, B)) (h₀ : f₀ a = y₀) (h₁ : f₁ a = y₁)
    (p : Path y₀ y₁) (H : f₀.Homotopy f₁) (hp : (p.cast h₀ h₁).Homotopic (H.evalAt a))
    (g : FundamentalGroup A a) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p (FundamentalGroup.mapOfEq f₀ h₀ g) =
      FundamentalGroup.mapOfEq f₁ h₁ g := by
  subst h₀ h₁
  rw [FundamentalGroup.mapOfEq_rfl, FundamentalGroup.mapOfEq_rfl]
  rw [fundamentalGroupMulEquivOfPath_congr (by simpa using hp)]
  exact H.fundamentalGroupMulEquivOfPath_evalAt_map a g

/-- A homotopy `f₀ ≃ f₁` constant at `y₀` along the basepoint `a` induces equal homomorphisms on
fundamental groups. -/
theorem mapOfEq_eq_of_pointed_homotopy {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {a : A} {y₀ : B} (f₀ f₁ : C(A, B)) (h₀ : f₀ a = y₀) (h₁ : f₁ a = y₀)
    (H : f₀.Homotopy f₁) (hconst : ∀ t, H (t, a) = y₀) :
    FundamentalGroup.mapOfEq f₀ h₀ = FundamentalGroup.mapOfEq f₁ h₁ := by
  refine MonoidHom.ext fun g ↦ ?_
  have hp : ((Path.refl y₀).cast h₀ h₁).Homotopic (H.evalAt a) := ⟨{
    toFun := fun q ↦ H (q.2, a)
    continuous_toFun := H.continuous.comp (continuous_snd.prodMk continuous_const)
    map_zero_left := fun s ↦ by change H (s, a) = _; rw [hconst s]; rfl
    map_one_left := fun _ ↦ rfl
    prop' := fun t s hs ↦ by
      rcases hs with rfl | rfl
      · change H (0, a) = ((Path.refl y₀).cast h₀ h₁) 0
        rw [Path.cast_coe, Path.refl_apply, H.apply_zero, h₀]
      · change H (1, a) = ((Path.refl y₀).cast h₀ h₁) 1
        rw [Path.cast_coe, Path.refl_apply, H.apply_one, h₁] }⟩
  simpa only [FundamentalGroup.fundamentalGroupMulEquivOfPath_refl, MulEquiv.refl_apply] using
    fundamentalGroupMulEquivOfPath_mapOfEq_eq f₀ f₁ h₀ h₁ (Path.refl y₀) H hp g

/-- Pointed homotopy equality on `π₁` for two continuous maps into a simplicial complex
realization `|U|` whose supports lie in a finite set `V` and always span a simplex of `U`. -/
theorem nerve_straightLine_pointed_homotopy {A : Type*} [TopologicalSpace A]
    {ι : Type*} [DecidableEq ι] (U : AbstractSimplicialComplex ι) (V : Finset ι) {a₀ : A}
    {v₀ : ι} (F₁ F₂ : C(A, U.Realization)) (hF₁0 : F₁ a₀ = AbstractSimplicialComplex.vertex U v₀)
    (hF₂0 : F₂ a₀ = AbstractSimplicialComplex.vertex U v₀)
    (hsupp₁ : ∀ x, (F₁ x).1.support ⊆ V) (hsupp₂ : ∀ x, (F₂ x).1.support ⊆ V)
    (hunion : ∀ x, (F₁ x).1.support ∪ (F₂ x).1.support ∈ U) :
    FundamentalGroup.mapOfEq F₁ hF₁0 = FundamentalGroup.mapOfEq F₂ hF₂0 := by
  classical
  let L : AbstractSimplicialComplex ↥V :=
    { faces := {σ : Finset ↥V | σ.image Subtype.val ∈ U}
      isRelLowerSet_faces := fun {σ} hσ ↦
        ⟨Finset.image_nonempty.mp (U.isRelLowerSet_faces hσ).1, fun τ hτσ hτ ↦
          (U.isRelLowerSet_faces hσ).2 (Finset.image_subset_image hτσ)
            (Finset.image_nonempty.mpr hτ)⟩
      singleton_mem := fun a ↦ by
        change ({a} : Finset ↥V).image Subtype.val ∈ U; rw [Finset.image_singleton]
        exact U.singleton_mem a.1 }
  let ιMap : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex U.toPreAbstractSimplicialComplex :=
    ⟨Subtype.val, fun _ hσ ↦ hσ⟩
  let e := L.realizationHomeomorphRange (faces_finite_of_finite L)
  let zFun : unitInterval × A → ↥V → ℝ := fun p a ↦
    (1 - (p.1 : ℝ)) * (F₁ p.2).1 a.1 + (p.1 : ℝ) * (F₂ p.2).1 a.1
  have hsum_eq (F : U.Realization) (hF : F.1.support ⊆ V) : (∑ a : ↥V, F.1 a.1) = 1 := by
    rw [← Finset.sum_subtype V (fun _ ↦ Iff.rfl) (fun u ↦ F.1 u),
      ← Finset.sum_subset hF (fun u _ hu ↦ Finsupp.notMem_support_iff.mp hu)]
    exact AbstractSimplicialComplex.Realization.sum_eq_one U F
  have hsum_z (p : unitInterval × A) : ∑ a : ↥V, zFun p a = 1 := by
    simp only [zFun, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_eq (F₁ p.2) (hsupp₁ p.2), hsum_eq (F₂ p.2) (hsupp₂ p.2)]
    ring
  have hz_mem (p : unitInterval × A) :
      zFun p ∈ range (fun y : L.Realization ↦ (y.1 : ↥V → ℝ)) := by
    refine mem_range_realization_coe_of_finite L (fun a ↦ add_nonneg
      (mul_nonneg (sub_nonneg.mpr p.1.2.2) (AbstractSimplicialComplex.Realization.nonneg _ _ _))
      (mul_nonneg p.1.2.1 (AbstractSimplicialComplex.Realization.nonneg _ _ _))) (hsum_z p) ?_
    change ((Finsupp.equivFunOnFinite.symm (zFun p)).support).image Subtype.val ∈ U
    have hne : ((Finsupp.equivFunOnFinite.symm (zFun p)).support).Nonempty := by
      by_contra h_emp; rw [Finset.not_nonempty_iff_eq_empty] at h_emp
      have h0 : ∀ a : ↥V, zFun p a = 0 := fun a ↦ by
        have ha : a ∉ (Finsupp.equivFunOnFinite.symm (zFun p)).support :=
          h_emp ▸ Finset.notMem_empty a
        rwa [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply, not_not] at ha
      have hs := hsum_z p; simp [h0] at hs
    have hsub : ((Finsupp.equivFunOnFinite.symm (zFun p)).support).image Subtype.val ⊆
        (F₁ p.2).1.support ∪ (F₂ p.2).1.support := by
      intro u hu; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      rw [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply] at ha
      by_cases h1 : (F₁ p.2).1 a.1 = 0
      · by_cases h2 : (F₂ p.2).1 a.1 = 0
        · exact absurd (by simp [zFun, h1, h2]) ha
        · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h2)
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h1)
    exact (U.isRelLowerSet_faces (hunion p.2)).2 hsub (Finset.image_nonempty.mpr hne)
  have hz_cont : Continuous (fun p ↦ (⟨zFun p, hz_mem p⟩ :
      range (fun y : L.Realization ↦ (y.1 : ↥V → ℝ)))) := by
    refine Continuous.subtype_mk (continuous_pi fun a ↦ ?_) _
    have ht : Continuous (fun p : unitInterval × A ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hFc (F : C(A, U.Realization)) : Continuous (fun p : unitInterval × A ↦ (F p.2).1 a.1) :=
      ((continuous_apply a.1).comp (AbstractSimplicialComplex.continuous_realization_coe U)).comp
        (F.continuous.comp continuous_snd)
    exact ((continuous_const.sub ht).mul (hFc F₁)).add (ht.mul (hFc F₂))
  have hval (p : unitInterval × A) (u : ι) :
      (ιMap.realizationMap (e.symm ⟨zFun p, hz_mem p⟩) : ι →₀ ℝ) u =
        (1 - (p.1 : ℝ)) * (F₁ p.2).1 u + (p.1 : ℝ) * (F₂ p.2).1 u := by
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
    by_cases hu : u ∈ V
    · change Finsupp.mapDomain Subtype.val (e.symm ⟨zFun p, hz_mem p⟩).1 u = _
      rw [← show (Subtype.val : ↥V → ι) ⟨u, hu⟩ = u from rfl,
        Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
      exact congrFun (AbstractSimplicialComplex.coe_realizationHomeomorphRange_symm_apply
        L (faces_finite_of_finite L) ⟨zFun p, hz_mem p⟩) ⟨u, hu⟩
    · have hnot1 : (F₁ p.2).1 u = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hu (hsupp₁ p.2 h)
      have hnot2 : (F₂ p.2).1 u = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hu (hsupp₂ p.2 h)
      rw [hnot1, hnot2, mul_zero, mul_zero, add_zero]
      change Finsupp.mapDomain Subtype.val (e.symm ⟨zFun p, hz_mem p⟩).1 u = 0
      exact Finsupp.mapDomain_of_notMem_range _ u (by simpa using hu)
  let H : F₁.Homotopy F₂ :=
    { toFun := fun p ↦ ιMap.realizationMap (e.symm ⟨zFun p, hz_mem p⟩)
      continuous_toFun := ιMap.realizationMap.continuous.comp (e.symm.continuous.comp hz_cont)
      map_zero_left := fun x ↦ Subtype.ext <| Finsupp.ext fun u ↦ by rw [hval (0, x) u]; simp
      map_one_left := fun x ↦ Subtype.ext <| Finsupp.ext fun u ↦ by rw [hval (1, x) u]; simp }
  refine mapOfEq_eq_of_pointed_homotopy F₁ F₂ hF₁0 hF₂0 H
    fun t ↦ Subtype.ext <| Finsupp.ext fun u ↦ ?_
  change (ιMap.realizationMap (e.symm ⟨zFun (t, a₀), hz_mem (t, a₀)⟩)).1 u = _
  rw [hval (t, a₀) u, hF₁0, hF₂0]; ring

private lemma rayAtInfinityToNerve_comp_bondingAtInfinity_eq (w : GeodesicRay x₀)
    (U : CechOpenCover (GeodesicRay x₀) w) (S : Finset (GeodesicRay x₀)) (hw : w ∈ S)
    (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (φ : ↥S → U.Idx) (hφ0 : φ ⟨w, hw⟩ = U.base)
    (hφ : ∀ c : ↥S, ∀ η : GeodesicRay x₀,
      dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c → η ∈ U.sets (φ c))
    (hsep : ∀ c : ↥S, c.1 ≠ w → rad c ≤ dist (w ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩))
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ : ∀ c : ↥S, δ ≤ rad c) (R : ℝ) (hRr : max 1 r ≤ R)
    (hR : ∀ x ∉ closedBall x₀ R, catZeroContract x₀ r x ∈ rayGoodRegion x₀ S r hr rad δ)
    {R₃ : ℝ} (hR_le : R ≤ R₃) :
    let B : Compacts X := ⟨closedBall x₀ R, isCompact_closedBall x₀ R⟩
    let B₃ : Compacts X := ⟨closedBall x₀ R₃, isCompact_closedBall x₀ R₃⟩
    let hB : B ≤ B₃ := closedBall_subset_closedBall hR_le
    let incl : C(↥((B₃ : Set X)ᶜ), ↥((B : Set X)ᶜ)) :=
      ⟨fun z ↦ ⟨z.1, fun hm ↦ z.2 (hB hm)⟩, Continuous.subtype_mk continuous_subtype_val _⟩
    let F := (rayAtInfinityToNerveMap w U S hw r hr rad hrad hcov φ hφ δ hδ R hR).comp incl
    ∀ hF_base : F (rayTailBasepoint w B₃) = U.baseVertex,
      (rayAtInfinityToNerve w U S hw r hr rad hrad hcov φ hφ0 hφ hsep δ
          hδ_pos hδ R hRr hR).comp (rayTailBonding w hB) =
        FundamentalGroup.mapOfEq F hF_base := by
  intro B B₃ hB incl F hF_base
  let f := rayAtInfinityToNerveMap w U S hw r hr rad hrad hcov φ hφ δ hδ R hR
  have hf_base : f (rayTailBasepoint w B) = U.baseVertex :=
    rayAtInfinityToNerveMap_base w U S hw r hr rad hrad hcov φ hφ0 hφ hsep δ hδ_pos hδ R hRr hR
  let γ := rayTailPath w le_rfl (rayTailEscapeTime_mono w hB)
  have hγ_const (u : unitInterval) : f (γ u) = U.baseVertex := by
    refine rayAtInfinityToNerveMap_apply_eq_base w U S hw r hr rad hrad hcov φ hφ0 hφ hsep δ
      hδ_pos hδ R hR _ ?_
    have hR0 : 0 ≤ R := by linarith [le_max_left (1 : ℝ) r]
    have ht : rayTailEscapeTime w B = R + 1 := rayTailEscapeTime_closedBall w hR0
    have ht3 : rayTailEscapeTime w B₃ = R₃ + 1 := rayTailEscapeTime_closedBall w (hR0.trans hR_le)
    have hle : r ≤ (1 - (u : ℝ)) * rayTailEscapeTime w B + (u : ℝ) * rayTailEscapeTime w B₃ := by
      rw [ht, ht3]; nlinarith [u.2.1, sub_nonneg.mpr u.2.2, le_max_right (1 : ℝ) r]
    change catZeroContract x₀ r (γ u : X) = w ⟨r, hr.le⟩
    rw [rayTailPath_apply]
    exact catZeroContract_geodesicRay w hr.le _ hle
  have hrefl_symm (g : FundamentalGroup ↥((B₃ : Set X)ᶜ) (rayTailBasepoint w B₃)) :
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (rayTailPath w (K := B₃) le_rfl le_rfl)).symm g = g := by
    rw [fundamentalGroupMulEquivOfPath_congr (rayTailPath_refl_homotopic w le_rfl),
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]; rfl
  refine MonoidHom.ext fun g ↦ ?_
  have hbt := DFunLike.congr_fun
    (rayTailBonding_comp_rayTailPath w hB (le_rfl : rayTailEscapeTime w B₃ ≤ _)) g
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hrefl_symm] at hbt
  rw [MonoidHom.comp_apply, rayAtInfinityToNerve_eq_mapOfEq, hbt,
    mapOfEq_fundamentalGroupMulEquivOfPath_symm_const f γ hf_base hF_base hγ_const]
  exact FundamentalGroup.mapOfEq_comp f incl rfl hF_base g

private lemma rayAtInfinityToNerve_eq_of_le (w : GeodesicRay x₀)
    (U : CechOpenCover (GeodesicRay x₀) w) (S₁ : Finset (GeodesicRay x₀)) (hw₁ : w ∈ S₁)
    (r₁ : ℝ) (hr₁ : 0 < r₁) (rad₁ : ↥S₁ → ℝ) (hrad₁ : ∀ c, 0 < rad₁ c)
    (hcov₁ : ∀ η : GeodesicRay x₀, ∃ c : ↥S₁, dist (η ⟨r₁, hr₁.le⟩) (c.1 ⟨r₁, hr₁.le⟩) < rad₁ c)
    (φ₁ : ↥S₁ → U.Idx) (hφ₁0 : φ₁ ⟨w, hw₁⟩ = U.base)
    (hφ₁ : ∀ c : ↥S₁, ∀ η : GeodesicRay x₀,
      dist (η ⟨r₁, hr₁.le⟩) (c.1 ⟨r₁, hr₁.le⟩) < 2 * rad₁ c → η ∈ U.sets (φ₁ c))
    (hsep₁ : ∀ c : ↥S₁, c.1 ≠ w → rad₁ c ≤ dist (w ⟨r₁, hr₁.le⟩) (c.1 ⟨r₁, hr₁.le⟩))
    (δ₁ : ℝ) (hδ₁_pos : 0 < δ₁) (hδ₁ : ∀ c : ↥S₁, δ₁ ≤ rad₁ c) (R₁ : ℝ) (hRr₁ : max 1 r₁ ≤ R₁)
    (hR₁ : ∀ x ∉ closedBall x₀ R₁, catZeroContract x₀ r₁ x ∈ rayGoodRegion x₀ S₁ r₁ hr₁ rad₁ δ₁)
    (S₂ : Finset (GeodesicRay x₀)) (hw₂ : w ∈ S₂) (r₂ : ℝ) (hr₂ : 0 < r₂) (rad₂ : ↥S₂ → ℝ)
    (hrad₂ : ∀ c, 0 < rad₂ c)
    (hcov₂ : ∀ η : GeodesicRay x₀, ∃ c : ↥S₂, dist (η ⟨r₂, hr₂.le⟩) (c.1 ⟨r₂, hr₂.le⟩) < rad₂ c)
    (φ₂ : ↥S₂ → U.Idx) (hφ₂0 : φ₂ ⟨w, hw₂⟩ = U.base)
    (hφ₂ : ∀ c : ↥S₂, ∀ η : GeodesicRay x₀,
      dist (η ⟨r₂, hr₂.le⟩) (c.1 ⟨r₂, hr₂.le⟩) < 2 * rad₂ c → η ∈ U.sets (φ₂ c))
    (hsep₂ : ∀ c : ↥S₂, c.1 ≠ w → rad₂ c ≤ dist (w ⟨r₂, hr₂.le⟩) (c.1 ⟨r₂, hr₂.le⟩))
    (δ₂ : ℝ) (hδ₂_pos : 0 < δ₂) (hδ₂ : ∀ c : ↥S₂, δ₂ ≤ rad₂ c) (R₂ : ℝ) (hRr₂ : max 1 r₂ ≤ R₂)
    (hR₂ : ∀ x ∉ closedBall x₀ R₂, catZeroContract x₀ r₂ x ∈ rayGoodRegion x₀ S₂ r₂ hr₂ rad₂ δ₂)
    (hr₁₂ : r₁ ≤ r₂) :
    ∃ (R₃ : ℝ) (hR₃ : max R₁ R₂ ≤ R₃),
      let B₁ : Compacts X := ⟨closedBall x₀ R₁, isCompact_closedBall x₀ R₁⟩
      let B₂ : Compacts X := ⟨closedBall x₀ R₂, isCompact_closedBall x₀ R₂⟩
      let B₃ : Compacts X := ⟨closedBall x₀ R₃, isCompact_closedBall x₀ R₃⟩
      let h₁₃ : B₁ ≤ B₃ := closedBall_subset_closedBall ((le_max_left R₁ R₂).trans hR₃)
      let h₂₃ : B₂ ≤ B₃ := closedBall_subset_closedBall ((le_max_right R₁ R₂).trans hR₃)
      (rayAtInfinityToNerve w U S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁0 hφ₁ hsep₁ δ₁ hδ₁_pos hδ₁
          R₁ hRr₁ hR₁).comp (rayTailBonding w h₁₃) =
        (rayAtInfinityToNerve w U S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ φ₂ hφ₂0 hφ₂ hsep₂ δ₂ hδ₂_pos hδ₂
          R₂ hRr₂ hR₂).comp (rayTailBonding w h₂₃) := by
  classical
  let O : Set X := ⋃ η : GeodesicRay x₀, _root_.Metric.ball (η ⟨r₂, hr₂.le⟩) (min δ₁ δ₂)
  have hO : IsOpen O := isOpen_iUnion fun _ ↦ isOpen_ball
  obtain ⟨R₀, _, hR₀⟩ := exists_closedBall_compl_catZeroContract_mem hr₂ hO
    fun η ↦ mem_iUnion.mpr ⟨η, mem_ball_self (lt_min hδ₁_pos hδ₂_pos)⟩
  let R₃ : ℝ := max (max R₁ R₂) R₀
  have hR₃ : max R₁ R₂ ≤ R₃ := le_max_left _ _
  refine ⟨R₃, hR₃, ?_⟩
  intro B₁ B₂ B₃ h₁₃ h₂₃
  let incl₁ : C(↥((B₃ : Set X)ᶜ), ↥((B₁ : Set X)ᶜ)) :=
    ⟨fun z ↦ ⟨z.1, fun hm ↦ z.2 (h₁₃ hm)⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  let incl₂ : C(↥((B₃ : Set X)ᶜ), ↥((B₂ : Set X)ᶜ)) :=
    ⟨fun z ↦ ⟨z.1, fun hm ↦ z.2 (h₂₃ hm)⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  let f₁ := rayAtInfinityToNerveMap w U S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁ δ₁ hδ₁ R₁ hR₁
  let f₂ := rayAtInfinityToNerveMap w U S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ φ₂ hφ₂ δ₂ hδ₂ R₂ hR₂
  have hR₁_le_R₃ : R₁ ≤ R₃ := (le_max_left R₁ R₂).trans hR₃
  have hR₂_le_R₃ : R₂ ≤ R₃ := (le_max_right R₁ R₂).trans hR₃
  have hf₁_base3 : f₁ (incl₁ (rayTailBasepoint w B₃)) = U.baseVertex :=
    rayAtInfinityToNerveMap_apply_eq_base w U S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁0 hφ₁ hsep₁
      δ₁ hδ₁_pos hδ₁ R₁ hR₁ _ (catZeroContract_rayComplementBasepoint w hr₁ (hRr₁.trans hR₁_le_R₃))
  have hf₂_base3 : f₂ (incl₂ (rayTailBasepoint w B₃)) = U.baseVertex :=
    rayAtInfinityToNerveMap_apply_eq_base w U S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ φ₂ hφ₂0 hφ₂ hsep₂
      δ₂ hδ₂_pos hδ₂ R₂ hR₂ _ (catZeroContract_rayComplementBasepoint w hr₂ (hRr₂.trans hR₂_le_R₃))
  let F₁ : C(↥((B₃ : Set X)ᶜ), U.nerve.Realization) := f₁.comp incl₁
  let F₂ : C(↥((B₃ : Set X)ᶜ), U.nerve.Realization) := f₂.comp incl₂
  have hLHS := rayAtInfinityToNerve_comp_bondingAtInfinity_eq w U S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
    φ₁ hφ₁0 hφ₁ hsep₁ δ₁ hδ₁_pos hδ₁ R₁ hRr₁ hR₁ hR₁_le_R₃ hf₁_base3
  have hRHS := rayAtInfinityToNerve_comp_bondingAtInfinity_eq w U S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂
    φ₂ hφ₂0 hφ₂ hsep₂ δ₂ hδ₂_pos hδ₂ R₂ hRr₂ hR₂ hR₂_le_R₃ hf₂_base3
  rw [hLHS, hRHS]
  have hmem_F {S : Finset (GeodesicRay x₀)} {hw : w ∈ S} {r : ℝ} {hr : 0 < r}
      {rad : ↥S → ℝ} {hrad : ∀ c, 0 < rad c}
      {hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c}
      {φ : ↥S → U.Idx}
      {hφ : ∀ c : ↥S, ∀ η : GeodesicRay x₀,
        dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c → η ∈ U.sets (φ c)}
      {δ : ℝ} {hδ : ∀ c : ↥S, δ ≤ rad c} {R : ℝ}
      {hR : ∀ x ∉ closedBall x₀ R, catZeroContract x₀ r x ∈ rayGoodRegion x₀ S r hr rad δ}
      {incl : C(↥((B₃ : Set X)ᶜ), ↥((closedBall x₀ R)ᶜ))}
      (x : ↥((B₃ : Set X)ᶜ)) {u : U.Idx}
      (hu : u ∈ ((rayAtInfinityToNerveMap w U S hw r hr rad hrad hcov φ hφ δ hδ R hR).comp
        incl x).1.support) :
      ∃ c : ↥S, c ∈ (rayCoverNerveMap w S hw r hr rad hrad hcov δ hδ
        ⟨catZeroContract x₀ r (incl x).1, hR _ (incl x).2⟩).1.support ∧ u = φ c := by
    rw [ContinuousMap.comp_apply, rayAtInfinityToNerveMap_apply,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap] at hu
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨c, hc, CechOpenCover.nerveSimplicialMap_apply _ _ c⟩
  let A : Finset U.Idx := Finset.univ.image φ₁ ∪ Finset.univ.image φ₂
  have hsupp_F₁ (x : ↥((B₃ : Set X)ᶜ)) : (F₁ x).1.support ⊆ A := fun u hu ↦ by
    obtain ⟨c, _, rfl⟩ := hmem_F x hu
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ₁ (Finset.mem_univ c))
  have hsupp_F₂ (x : ↥((B₃ : Set X)ᶜ)) : (F₂ x).1.support ⊆ A := fun u hu ↦ by
    obtain ⟨c, _, rfl⟩ := hmem_F x hu
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ₂ (Finset.mem_univ c))
  refine nerve_straightLine_pointed_homotopy U.nerve A F₁ F₂ hf₁_base3 hf₂_base3 hsupp_F₁ hsupp_F₂
    fun x ↦ ?_
  have hx0 : x.1 ∉ closedBall x₀ R₀ :=
    fun hm ↦ x.2 (closedBall_subset_closedBall (le_max_right _ _) hm)
  obtain ⟨η, hη⟩ := mem_iUnion.mp (hR₀ x.1 hx0)
  rw [mem_ball] at hη
  have hη_lt₁ : dist (η ⟨r₁, hr₁.le⟩) (catZeroContract x₀ r₁ x.1) < δ₁ := by
    have hlip := (lipschitzWith_one_catZeroContract x₀ r₁).dist_le_mul
      (catZeroContract x₀ r₂ x.1) (η ⟨r₂, hr₂.le⟩)
    rw [NNReal.coe_one, one_mul, catZeroContract_comp x₀ hr₁₂ x.1,
      catZeroContract_geodesicRay η hr₁.le hr₂.le hr₁₂] at hlip
    rw [dist_comm]; exact hlip.trans_lt (hη.trans_le (min_le_left _ _))
  have hη_lt₂ : dist (η ⟨r₂, hr₂.le⟩) (catZeroContract x₀ r₂ x.1) < δ₂ := by
    rw [dist_comm]; exact hη.trans_le (min_le_right _ _)
  rw [AbstractSimplicialComplex.mem_nerve_iff]
  refine ⟨Finset.Nonempty.mono Finset.subset_union_left
      (U.nerve.isRelLowerSet_faces (AbstractSimplicialComplex.support_mem U.nerve (F₁ x))).1,
    η, mem_iInter₂.mpr fun u hu ↦ ?_⟩
  rcases Finset.mem_union.mp hu with hu₁ | hu₂
  · obtain ⟨c, hc, rfl⟩ := hmem_F x hu₁
    have hdist_c := rayCoverNerveMap_dist_lt_of_mem_support w S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
      δ₁ hδ₁ ⟨catZeroContract x₀ r₁ (incl₁ x).1, hR₁ _ (incl₁ x).2⟩ hc
    have htri := dist_triangle (η ⟨r₁, hr₁.le⟩) (catZeroContract x₀ r₁ x.1) (c.1 ⟨r₁, hr₁.le⟩)
    exact hφ₁ c η (by dsimp only [incl₁, ContinuousMap.coe_mk] at hdist_c; linarith [hδ₁ c])
  · obtain ⟨c, hc, rfl⟩ := hmem_F x hu₂
    have hdist_c := rayCoverNerveMap_dist_lt_of_mem_support w S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂
      δ₂ hδ₂ ⟨catZeroContract x₀ r₂ (incl₂ x).1, hR₂ _ (incl₂ x).2⟩ hc
    have htri := dist_triangle (η ⟨r₂, hr₂.le⟩) (catZeroContract x₀ r₂ x.1) (c.1 ⟨r₂, hr₂.le⟩)
    exact hφ₂ c η (by dsimp only [incl₂, ContinuousMap.coe_mk] at hdist_c; linarith [hδ₂ c])

/-- Independence of choice of ray-ball cover refinement and exterior radius for
`PaperLib.Metric.rayAtInfinityToNerve`: if `V.Refines U`, the induced homomorphisms commute with
`bondingPiOne` and `rayTailBonding` on a sufficiently large exterior ball complement. -/
theorem rayAtInfinityToNerve_eq_of_refines (w : GeodesicRay x₀)
    {V U : CechOpenCover (GeodesicRay x₀) w} (hVU : V.Refines U)
    (S₁ : Finset (GeodesicRay x₀)) (hw₁ : w ∈ S₁) (r₁ : ℝ) (hr₁ : 0 < r₁) (rad₁ : ↥S₁ → ℝ)
    (hrad₁ : ∀ c, 0 < rad₁ c)
    (hcov₁ : ∀ η : GeodesicRay x₀, ∃ c : ↥S₁, dist (η ⟨r₁, hr₁.le⟩) (c.1 ⟨r₁, hr₁.le⟩) < rad₁ c)
    (φ₁ : ↥S₁ → V.Idx) (hφ₁0 : φ₁ ⟨w, hw₁⟩ = V.base)
    (hφ₁ : ∀ c : ↥S₁, ∀ η : GeodesicRay x₀,
      dist (η ⟨r₁, hr₁.le⟩) (c.1 ⟨r₁, hr₁.le⟩) < 2 * rad₁ c → η ∈ V.sets (φ₁ c))
    (hsep₁ : ∀ c : ↥S₁, c.1 ≠ w → rad₁ c ≤ dist (w ⟨r₁, hr₁.le⟩) (c.1 ⟨r₁, hr₁.le⟩))
    (δ₁ : ℝ) (hδ₁_pos : 0 < δ₁) (hδ₁ : ∀ c : ↥S₁, δ₁ ≤ rad₁ c) (R₁ : ℝ) (hRr₁ : max 1 r₁ ≤ R₁)
    (hR₁ : ∀ x ∉ closedBall x₀ R₁, catZeroContract x₀ r₁ x ∈ rayGoodRegion x₀ S₁ r₁ hr₁ rad₁ δ₁)
    (S₂ : Finset (GeodesicRay x₀)) (hw₂ : w ∈ S₂) (r₂ : ℝ) (hr₂ : 0 < r₂) (rad₂ : ↥S₂ → ℝ)
    (hrad₂ : ∀ c, 0 < rad₂ c)
    (hcov₂ : ∀ η : GeodesicRay x₀, ∃ c : ↥S₂, dist (η ⟨r₂, hr₂.le⟩) (c.1 ⟨r₂, hr₂.le⟩) < rad₂ c)
    (φ₂ : ↥S₂ → U.Idx) (hφ₂0 : φ₂ ⟨w, hw₂⟩ = U.base)
    (hφ₂ : ∀ c : ↥S₂, ∀ η : GeodesicRay x₀,
      dist (η ⟨r₂, hr₂.le⟩) (c.1 ⟨r₂, hr₂.le⟩) < 2 * rad₂ c → η ∈ U.sets (φ₂ c))
    (hsep₂ : ∀ c : ↥S₂, c.1 ≠ w → rad₂ c ≤ dist (w ⟨r₂, hr₂.le⟩) (c.1 ⟨r₂, hr₂.le⟩))
    (δ₂ : ℝ) (hδ₂_pos : 0 < δ₂) (hδ₂ : ∀ c : ↥S₂, δ₂ ≤ rad₂ c) (R₂ : ℝ) (hRr₂ : max 1 r₂ ≤ R₂)
    (hR₂ : ∀ x ∉ closedBall x₀ R₂, catZeroContract x₀ r₂ x ∈ rayGoodRegion x₀ S₂ r₂ hr₂ rad₂ δ₂) :
    ∃ (R₃ : ℝ) (hR₃ : max R₁ R₂ ≤ R₃),
      let B₁ : Compacts X := ⟨closedBall x₀ R₁, isCompact_closedBall x₀ R₁⟩
      let B₂ : Compacts X := ⟨closedBall x₀ R₂, isCompact_closedBall x₀ R₂⟩
      let B₃ : Compacts X := ⟨closedBall x₀ R₃, isCompact_closedBall x₀ R₃⟩
      let h₁₃ : B₁ ≤ B₃ := closedBall_subset_closedBall ((le_max_left R₁ R₂).trans hR₃)
      let h₂₃ : B₂ ≤ B₃ := closedBall_subset_closedBall ((le_max_right R₁ R₂).trans hR₃)
      (CechOpenCover.bondingPiOne hVU).comp
          ((rayAtInfinityToNerve w V S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁0 hφ₁ hsep₁ δ₁
            hδ₁_pos hδ₁ R₁ hRr₁ hR₁).comp (rayTailBonding w h₁₃)) =
        (rayAtInfinityToNerve w U S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ φ₂ hφ₂0 hφ₂ hsep₂ δ₂
          hδ₂_pos hδ₂ R₂ hRr₂ hR₂).comp (rayTailBonding w h₂₃) := by
  classical
  obtain ⟨ψ, hψ0, hψ⟩ := (CechOpenCover.refines_iff V U).mp hVU
  let φ' : ↥S₁ → U.Idx := ψ ∘ φ₁
  have hφ'0 : φ' ⟨w, hw₁⟩ = U.base := by simp [φ', hφ₁0, hψ0]
  have hφ' : ∀ c : ↥S₁, ∀ η : GeodesicRay x₀,
      dist (η ⟨r₁, hr₁.le⟩) (c.1 ⟨r₁, hr₁.le⟩) < 2 * rad₁ c → η ∈ U.sets (φ' c) :=
    fun c η hη ↦ hψ (φ₁ c) (hφ₁ c η hη)
  have hcomp_map :
      (CechOpenCover.bondingPiOne hVU).comp
          (rayAtInfinityToNerve w V S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁0 hφ₁ hsep₁ δ₁
            hδ₁_pos hδ₁ R₁ hRr₁ hR₁) =
        rayAtInfinityToNerve w U S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ' hφ'0 hφ' hsep₁ δ₁
          hδ₁_pos hδ₁ R₁ hRr₁ hR₁ := by
    rw [CechOpenCover.bondingPiOne_eq_of_map hVU ψ hψ0 hψ, rayAtInfinityToNerve_eq_mapOfEq,
      rayAtInfinityToNerve_eq_mapOfEq]
    refine MonoidHom.ext fun g ↦ ?_
    rw [MonoidHom.comp_apply]
    have hcomp := FundamentalGroup.mapOfEq_comp
      (CechOpenCover.nerveSimplicialMap ψ hψ).realizationMap
      (rayAtInfinityToNerveMap w V S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁ δ₁ hδ₁ R₁ hR₁)
      (rayAtInfinityToNerveMap_base w V S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁0 hφ₁ hsep₁ δ₁
        hδ₁_pos hδ₁ R₁ hRr₁ hR₁)
      (by rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex,
        CechOpenCover.nerveSimplicialMap_apply, hψ0]) g
    refine hcomp.trans ?_
    have hmap_eq :
        ((CechOpenCover.nerveSimplicialMap (V := V) (U := U) ψ hψ).realizationMap).comp
          (rayAtInfinityToNerveMap w V S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁ δ₁ hδ₁ R₁ hR₁) =
        rayAtInfinityToNerveMap w U S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ' hφ' δ₁ hδ₁ R₁ hR₁ := by
      dsimp only [rayAtInfinityToNerveMap]
      rw [← ContinuousMap.comp_assoc,
        ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
      congr 2
      let W₁ := rayBallCover w S₁ hw₁ r₁ hr₁ (fun c ↦ 2 * rad₁ c)
        (fun c ↦ mul_pos zero_lt_two (hrad₁ c))
        (fun η ↦ let ⟨c, hc⟩ := hcov₁ η; ⟨c, lt_trans hc (lt_two_mul_self (hrad₁ c))⟩)
      let φ₁W : W₁.Idx → V.Idx := φ₁; let φ'W : W₁.Idx → U.Idx := φ'
      refine PreAbstractSimplicialComplex.SimplicialMap.ext (funext fun c ↦ ?_)
      change ((CechOpenCover.nerveSimplicialMap (V := V) (U := U) ψ hψ).comp
        (CechOpenCover.nerveSimplicialMap (V := W₁) (U := V) φ₁W _)) c =
        CechOpenCover.nerveSimplicialMap (V := W₁) (U := U) φ'W _ c
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        CechOpenCover.nerveSimplicialMap_apply]
      exact (congrArg ψ
          (CechOpenCover.nerveSimplicialMap_apply (V := W₁) (U := V) φ₁W _ c)).trans
        (CechOpenCover.nerveSimplicialMap_apply (V := W₁) (U := U) φ'W _ c).symm
    exact FundamentalGroup.mapOfEq_congr hmap_eq _ _ g
  rcases le_total r₁ r₂ with hr₁₂ | hr₂₁
  · obtain ⟨R₃, hR₃, heq⟩ := rayAtInfinityToNerve_eq_of_le w U S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
      φ' hφ'0 hφ' hsep₁ δ₁ hδ₁_pos hδ₁ R₁ hRr₁ hR₁ S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ φ₂ hφ₂0 hφ₂
      hsep₂ δ₂ hδ₂_pos hδ₂ R₂ hRr₂ hR₂ hr₁₂
    refine ⟨R₃, hR₃, ?_⟩
    intro B₁ B₂ B₃ h₁₃ h₂₃
    rw [← MonoidHom.comp_assoc, hcomp_map]
    exact heq
  · obtain ⟨R₃, hR₃, heq⟩ := rayAtInfinityToNerve_eq_of_le w U S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂
      φ₂ hφ₂0 hφ₂ hsep₂ δ₂ hδ₂_pos hδ₂ R₂ hRr₂ hR₂ S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ' hφ'0
      hφ' hsep₁ δ₁ hδ₁_pos hδ₁ R₁ hRr₁ hR₁ hr₂₁
    refine ⟨R₃, by simpa only [max_comm] using hR₃, ?_⟩
    intro B₁ B₂ B₃ h₁₃ h₂₃
    rw [← MonoidHom.comp_assoc, hcomp_map]
    exact heq.symm

end RayAtInfinityToNerve

/-! ### 3. Barycentric Nerve-to-Complement Map and Radius-Change Homotopy Coherence -/

section NerveToComplement

variable {X : Type u} [MetricSpace X] [ProperSpace X] [TauCeti.IsCATZeroSpace X] {x₀ : X}

omit [TauCeti.IsCATZeroSpace X] in
/-- Escape-time upper bound from closed-ball containment. -/
theorem rayEscapeTime_le_of_subset_closedBall {K : Compacts X} {R_K : ℝ}
    (hKR : (K : Set X) ⊆ closedBall x₀ R_K) {r : ℝ} (hr : max 1 R_K + 1 ≤ r)
    (w : GeodesicRay x₀) : rayTailEscapeTime w K ≤ r := by
  let B : Compacts X := ⟨closedBall x₀ (max 1 R_K), isCompact_closedBall x₀ (max 1 R_K)⟩
  have hKB : K ≤ B := hKR.trans (closedBall_subset_closedBall (le_max_right _ _))
  have hmono := rayTailEscapeTime_mono w hKB
  have hB : rayTailEscapeTime w B = max 1 R_K + 1 :=
    rayTailEscapeTime_closedBall w (by linarith [le_max_left (1 : ℝ) R_K])
  linarith

omit [ProperSpace X] [TauCeti.IsCATZeroSpace X] in
/-- Any point `η r` with `max 1 R_K + 1 ≤ r` lies in `(K : Set X)ᶜ`. -/
theorem ray_notMem_of_subset_closedBall {K : Compacts X} {R_K : ℝ}
    (hKR : (K : Set X) ⊆ closedBall x₀ R_K) {r : ℝ} (hr : max 1 R_K + 1 ≤ r)
    (η : GeodesicRay x₀) :
    η ⟨r, (by linarith [le_max_left (1 : ℝ) R_K] : 0 ≤ r)⟩ ∈ (K : Set X)ᶜ := fun hm ↦ by
  have hd : dist x₀ (η ⟨r, (by linarith [le_max_left (1 : ℝ) R_K] : 0 ≤ r)⟩) ≤ R_K := by
    rw [dist_comm]; exact mem_closedBall.mp (hKR hm)
  rw [η.dist_base_apply] at hd; linarith [le_max_left (1 : ℝ) R_K, le_max_right (1 : ℝ) R_K]

private lemma catZeroBarycentric_rayBall_mem_ball (w : GeodesicRay x₀)
    (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r)
    (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (hrad_le : ∀ c, rad c ≤ 1)
    (z : (rayBallCover w S hw r hr rad hrad hcov).nerve.Realization) :
    ∃ η : GeodesicRay x₀,
      (∀ c ∈ z.1.support, η ∈ (rayBallCover w S hw r hr rad hrad hcov).sets c) ∧
      dist (catZeroBarycentricMap (rayBallCover w S hw r hr rad hrad hcov).nerve
        (fun c ↦ c.1 ⟨r, hr.le⟩) z) (η ⟨r, hr.le⟩) < 1 := by
  let W := rayBallCover w S hw r hr rad hrad hcov
  have hsupp := AbstractSimplicialComplex.support_mem W.nerve z
  rw [AbstractSimplicialComplex.mem_nerve_iff] at hsupp
  obtain ⟨η, hη⟩ := hsupp.2
  have hη_mem : ∀ c ∈ z.1.support, η ∈ W.sets c := mem_iInter₂.mp hη
  refine ⟨η, hη_mem, mem_ball.mp (catZeroBarycentricMap_mem_ball W.nerve
    (fun c ↦ c.1 ⟨r, hr.le⟩) one_pos fun c hc ↦ ?_)⟩
  rw [mem_ball, dist_comm]; exact (hη_mem c hc).trans_le (hrad_le c)

/-- Barycentric continuous map from the nerve realization of a ray-ball cover at radius
`r ≥ 2 * max 1 R_K + 2` (with radii `rad ≤ 1`) into `(K : Set X)ᶜ`. -/
noncomputable def nerveToComplement (w : GeodesicRay x₀) (K : Compacts X) (R_K : ℝ)
    (hKR : (K : Set X) ⊆ closedBall x₀ R_K) (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ)
    (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (hr_ge : 2 * max 1 R_K + 2 ≤ r) (hrad_le : ∀ c, rad c ≤ 1) :
    C((rayBallCover w S hw r hr rad hrad hcov).nerve.Realization, ↥((K : Set X)ᶜ)) :=
  let W := rayBallCover w S hw r hr rad hrad hcov
  let F := catZeroBarycentricMap W.nerve (fun c ↦ c.1 ⟨r, hr.le⟩)
  { toFun := fun z ↦ ⟨F z, fun hm ↦ by
      obtain ⟨η, -, hball⟩ :=
        catZeroBarycentric_rayBall_mem_ball w S hw r hr rad hrad hcov hrad_le z
      have hdx : dist x₀ (F z) ≤ R_K := by rw [dist_comm]; exact mem_closedBall.mp (hKR hm)
      have htri := dist_triangle x₀ (F z) (η ⟨r, hr.le⟩)
      rw [η.dist_base_apply] at htri; linarith [le_max_left (1 : ℝ) R_K, le_max_right (1 : ℝ) R_K]⟩
    continuous_toFun := F.continuous.subtype_mk _ }

/-- Coordinate evaluation of `PaperLib.Metric.nerveToComplement` in `X`. -/
@[simp] theorem nerveToComplement_apply_val (w : GeodesicRay x₀) (K : Compacts X) (R_K : ℝ)
    (hKR : (K : Set X) ⊆ closedBall x₀ R_K) (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ)
    (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (hr_ge : 2 * max 1 R_K + 2 ≤ r) (hrad_le : ∀ c, rad c ≤ 1)
    (z : (rayBallCover w S hw r hr rad hrad hcov).nerve.Realization) :
    (nerveToComplement w K R_K hKR S hw r hr rad hrad hcov hr_ge hrad_le z : X) =
      catZeroBarycentricMap (rayBallCover w S hw r hr rad hrad hcov).nerve
        (fun c ↦ c.1 ⟨r, hr.le⟩) z := by rw [nerveToComplement]; rfl

/-- `PaperLib.Metric.nerveToComplement` maps the base vertex to `w r`. -/
theorem nerveToComplement_base (w : GeodesicRay x₀) (K : Compacts X) (R_K : ℝ)
    (hKR : (K : Set X) ⊆ closedBall x₀ R_K) (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ)
    (hr : 0 < r) (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (hr_ge : 2 * max 1 R_K + 2 ≤ r) (hrad_le : ∀ c, rad c ≤ 1) :
    nerveToComplement w K R_K hKR S hw r hr rad hrad hcov hr_ge hrad_le
        (rayBallCover w S hw r hr rad hrad hcov).baseVertex =
      ⟨w ⟨r, hr.le⟩, ray_notMem_of_subset_closedBall hKR
        (by linarith [le_max_left (1 : ℝ) R_K]) w⟩ := by
  refine Subtype.ext ?_
  rw [nerveToComplement_apply_val]
  exact catZeroBarycentricMap_vertex _ (fun c : ↥S ↦ c.1 ⟨r, hr.le⟩) ⟨w, hw⟩

/-- Radius-change and refinement homotopy coherence for `PaperLib.Metric.nerveToComplement`:
transporting the barycentric nerve map along `rayTailPath` and `rayTailBonding` commutes with
`CechOpenCover.bondingPiOne`. -/
theorem nerveToComplement_homotopy_of_refines (w : GeodesicRay x₀) {K₁ K₂ : Compacts X}
    (h₁₂ : K₁ ≤ K₂) (R₁ : ℝ) (hR₁_ge : 1 ≤ R₁) (hK₁R : (K₁ : Set X) ⊆ closedBall x₀ R₁)
    (R₂ : ℝ) (hK₂R : (K₂ : Set X) ⊆ closedBall x₀ R₂) (S₁ : Finset (GeodesicRay x₀))
    (hw₁ : w ∈ S₁) (r₁ : ℝ) (hr₁ : 0 < r₁) (rad₁ : ↥S₁ → ℝ) (hrad₁ : ∀ c, 0 < rad₁ c)
    (hcov₁ : ∀ η : GeodesicRay x₀, ∃ c : ↥S₁, dist (η ⟨r₁, hr₁.le⟩) (c.1 ⟨r₁, hr₁.le⟩) < rad₁ c)
    (hr₁_ge : 2 * R₁ + 2 ≤ r₁) (hrad₁_le : ∀ c, rad₁ c ≤ 1) (S₂ : Finset (GeodesicRay x₀))
    (hw₂ : w ∈ S₂) (r₂ : ℝ) (hr₂ : 0 < r₂) (rad₂ : ↥S₂ → ℝ) (hrad₂ : ∀ c, 0 < rad₂ c)
    (hcov₂ : ∀ η : GeodesicRay x₀, ∃ c : ↥S₂, dist (η ⟨r₂, hr₂.le⟩) (c.1 ⟨r₂, hr₂.le⟩) < rad₂ c)
    (hr₂_ge : 2 * max 1 R₂ + 2 ≤ r₂) (hrad₂_le : ∀ c, rad₂ c ≤ 1) (hr₁₂ : r₁ ≤ r₂)
    (h₂₁ : (rayBallCover w S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂).Refines
      (rayBallCover w S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁))
    (g : FundamentalGroup (rayBallCover w S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂).nerve.Realization
      (rayBallCover w S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂).baseVertex) :
    let F₁ := nerveToComplement w K₁ R₁ hK₁R S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
      (by rwa [max_eq_right hR₁_ge]) hrad₁_le
    let F₂ := nerveToComplement w K₂ R₂ hK₂R S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ hr₂_ge hrad₂_le
    let ht₁ : rayTailEscapeTime w K₁ ≤ r₁ :=
      rayEscapeTime_le_of_subset_closedBall hK₁R (by linarith [max_le hR₁_ge le_rfl]) w
    let ht₂ : rayTailEscapeTime w K₂ ≤ r₂ :=
      rayEscapeTime_le_of_subset_closedBall hK₂R (by linarith [le_max_left (1 : ℝ) R₂]) w
    rayTailBonding w h₁₂
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w le_rfl ht₂)).symm
          (FundamentalGroup.mapOfEq F₂
            (nerveToComplement_base w K₂ R₂ hK₂R S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ hr₂_ge hrad₂_le)
            g)) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w le_rfl ht₁)).symm
        (FundamentalGroup.mapOfEq F₁
          (nerveToComplement_base w K₁ R₁ hK₁R S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
            (by rwa [max_eq_right hR₁_ge]) hrad₁_le)
          (CechOpenCover.bondingPiOne h₂₁ g)) := by
  classical
  intro F₁ F₂ ht₁ ht₂
  let V₁ := rayBallCover w S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
  let V₂ := rayBallCover w S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂
  obtain ⟨φ, hφ0, hφ⟩ := (CechOpenCover.refines_iff V₂ V₁).mp h₂₁
  let Φ : C(V₂.nerve.Realization, V₁.nerve.Realization) :=
    (CechOpenCover.nerveSimplicialMap (V := V₂) (U := V₁) φ hφ).realizationMap
  have hΦ_base : Φ V₂.baseVertex = V₁.baseVertex := by
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex,
      CechOpenCover.nerveSimplicialMap_apply, hφ0]
  let incl₁₂ : C(↥((K₂ : Set X)ᶜ), ↥((K₁ : Set X)ᶜ)) :=
    ⟨fun z ↦ ⟨z.1, fun hm ↦ z.2 (h₁₂ hm)⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  let G₂ : C(V₂.nerve.Realization, ↥((K₁ : Set X)ᶜ)) := incl₁₂.comp F₂
  let G₁ : C(V₂.nerve.Realization, ↥((K₁ : Set X)ᶜ)) := F₁.comp Φ
  have hF₁_base : F₁ V₁.baseVertex = ⟨w ⟨r₁, hr₁.le⟩,
      ray_notMem_of_subset_closedBall hK₁R (by linarith [max_le hR₁_ge le_rfl]) w⟩ :=
    nerveToComplement_base w K₁ R₁ hK₁R S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
      (by rwa [max_eq_right hR₁_ge]) hrad₁_le
  have hF₂_base : F₂ V₂.baseVertex = ⟨w ⟨r₂, hr₂.le⟩,
      ray_notMem_of_subset_closedBall hK₂R (by linarith [le_max_left (1 : ℝ) R₂]) w⟩ :=
    nerveToComplement_base w K₂ R₂ hK₂R S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ hr₂_ge hrad₂_le
  have hG₁_base : G₁ V₂.baseVertex = ⟨w ⟨r₁, hr₁.le⟩,
      not_mem_of_rayTailEscapeTime_le w K₁ ht₁⟩ := by
    refine Subtype.ext ?_; change (F₁ (Φ V₂.baseVertex)).1 = _; rw [hΦ_base, hF₁_base]
  have hG₂_base : G₂ V₂.baseVertex = ⟨w ⟨r₂, hr₂.le⟩,
      not_mem_of_rayTailEscapeTime_le w K₁ (ht₁.trans hr₁₂)⟩ := by
    refine Subtype.ext ?_; change (F₂ V₂.baseVertex).1 = _; rw [hF₂_base]
  have hLHS_step :
      rayTailBonding w h₁₂
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w le_rfl ht₂)).symm
            (FundamentalGroup.mapOfEq F₂ hF₂_base g)) =
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (rayTailPath w le_rfl (ht₁.trans hr₁₂))).symm
          (FundamentalGroup.mapOfEq G₂ hG₂_base g) := by
    have hcomp_bt := DFunLike.congr_fun (rayTailBonding_comp_rayTailPath w h₁₂ ht₂)
      (FundamentalGroup.mapOfEq F₂ hF₂_base g)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hcomp_bt
    rw [hcomp_bt]; congr 1
    exact (FundamentalGroup.mapOfEq_comp incl₁₂ F₂ hF₂_base rfl g).trans
      (FundamentalGroup.mapOfEq_congr rfl _ _ g)
  have hRHS_step :
      FundamentalGroup.mapOfEq F₁ hF₁_base (CechOpenCover.bondingPiOne h₂₁ g) =
        FundamentalGroup.mapOfEq G₁ hG₁_base g := by
    rw [CechOpenCover.bondingPiOne_eq_of_map h₂₁ φ hφ0 hφ]
    exact (FundamentalGroup.mapOfEq_comp F₁ Φ hΦ_base hF₁_base g).trans
      (FundamentalGroup.mapOfEq_congr rfl _ _ g)
  rw [hLHS_step, hRHS_step]
  have htrans :
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (rayTailPath w le_rfl (ht₁.trans hr₁₂))).symm
        (FundamentalGroup.mapOfEq G₂ hG₂_base g) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w le_rfl ht₁)).symm
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w ht₁ hr₁₂)).symm
          (FundamentalGroup.mapOfEq G₂ hG₂_base g)) := by
    have hhom := rayTailPath_trans_homotopic w le_rfl ht₁ hr₁₂
    have heq_equiv : FundamentalGroup.fundamentalGroupMulEquivOfPath
          (rayTailPath w le_rfl (ht₁.trans hr₁₂)) =
        (FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w le_rfl ht₁)).trans
          (FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w ht₁ hr₁₂)) := by
      rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
      exact fundamentalGroupMulEquivOfPath_congr hhom.symm
    rw [heq_equiv]; rfl
  rw [htrans]; congr 1
  have hF₂_dist (z : V₂.nerve.Realization) : ∃ η : GeodesicRay x₀,
      (∀ c ∈ z.1.support, η ∈ V₂.sets c) ∧ dist (F₂ z).1 (η ⟨r₂, hr₂.le⟩) < 1 ∧
      r₂ - 1 < dist x₀ (F₂ z).1 ∧ dist x₀ (F₂ z).1 < r₂ + 1 := by
    obtain ⟨η, hη_mem, hball⟩ :=
      catZeroBarycentric_rayBall_mem_ball w S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ hrad₂_le z
    rw [← nerveToComplement_apply_val w K₂ R₂ hK₂R S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ hr₂_ge hrad₂_le z]
      at hball
    have htri₁ := dist_triangle x₀ (F₂ z).1 (η ⟨r₂, hr₂.le⟩)
    have htri₂ := dist_triangle x₀ (η ⟨r₂, hr₂.le⟩) (F₂ z).1
    rw [η.dist_base_apply] at htri₁ htri₂
    rw [dist_comm (η ⟨r₂, hr₂.le⟩) (F₂ z).1] at htri₂
    exact ⟨η, hη_mem, hball, by linarith, by linarith⟩
  let s₁ : unitInterval → ℝ := fun t ↦ (1 - (t : ℝ)) * (r₂ + 1) + (t : ℝ) * r₁
  have hs₁_ge (t : unitInterval) : r₁ ≤ s₁ t := by
    dsimp only [s₁]; nlinarith [t.2.1, sub_nonneg.mpr t.2.2]
  have hs₁_pos (t : unitInterval) : 0 < s₁ t := hr₁.trans_le (hs₁_ge t)
  have hF₂_dist_pos (z : V₂.nerve.Realization) : 0 < dist x₀ (F₂ z).1 := by
    obtain ⟨_, _, _, hlow, _⟩ := hF₂_dist z; linarith
  have hH₁_mem (t : unitInterval) (z : V₂.nerve.Realization) :
      catZeroContract x₀ (s₁ t) (F₂ z).1 ∈ (K₁ : Set X)ᶜ := by
    intro hm
    have hdx : dist x₀ (catZeroContract x₀ (s₁ t) (F₂ z).1) ≤ R₁ := by
      rw [dist_comm]; exact mem_closedBall.mp (hK₁R hm)
    rw [dist_catZeroContract (hs₁_pos t).le] at hdx
    obtain ⟨_, _, _, hlow, _⟩ := hF₂_dist z
    have := lt_min (by linarith : r₁ - 1 < dist x₀ (F₂ z).1)
      (by linarith [hs₁_ge t] : r₁ - 1 < s₁ t)
    linarith
  have hH₁_cont : Continuous (fun p : unitInterval × V₂.nerve.Realization ↦
      catZeroContract x₀ (s₁ p.1) (F₂ p.2).1) := by
    have heq : (fun p : unitInterval × V₂.nerve.Realization ↦
        catZeroContract x₀ (s₁ p.1) (F₂ p.2).1) =
        fun p ↦ TauCeti.catZeroGeodesic x₀ (F₂ p.2).1 (min 1 (s₁ p.1 / dist x₀ (F₂ p.2).1)) := by
      ext p; rw [catZeroContract_def]; have hd_pos := hF₂_dist_pos p.2
      by_cases h : dist x₀ (F₂ p.2).1 ≤ s₁ p.1
      · simp only [h, ↓reduceIte, min_eq_left ((one_le_div hd_pos).mpr h)]
      · push Not at h
        simp only [not_le.mpr h, ↓reduceIte, min_eq_right ((div_lt_one hd_pos).mpr h).le]
    rw [heq]
    have hs₁_cont : Continuous (fun p : unitInterval × V₂.nerve.Realization ↦ s₁ p.1) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    have hF₂_cont : Continuous (fun p : unitInterval × V₂.nerve.Realization ↦ (F₂ p.2).1) :=
      continuous_subtype_val.comp (F₂.continuous.comp continuous_snd)
    exact TauCeti.continuous_catZeroGeodesic.comp (continuous_const.prodMk (hF₂_cont.prodMk
      (continuous_const.min (hs₁_cont.div (continuous_const.dist hF₂_cont)
        fun p ↦ (hF₂_dist_pos p.2).ne'))))
  let M : C(V₂.nerve.Realization, ↥((K₁ : Set X)ᶜ)) :=
    ⟨fun z ↦ ⟨catZeroContract x₀ (s₁ 1) (F₂ z).1, hH₁_mem 1 z⟩,
      ((continuous_catZeroContract x₀ (s₁ 1)).comp
        (continuous_subtype_val.comp F₂.continuous)).subtype_mk _⟩
  let H₁ : G₂.Homotopy M :=
    { toFun := fun p ↦ ⟨catZeroContract x₀ (s₁ p.1) (F₂ p.2).1, hH₁_mem p.1 p.2⟩
      continuous_toFun := hH₁_cont.subtype_mk _
      map_zero_left := fun z ↦ Subtype.ext <| by
        obtain ⟨_, _, _, _, hup⟩ := hF₂_dist z
        change catZeroContract x₀ (s₁ 0) (F₂ z).1 = (F₂ z).1
        rw [show s₁ 0 = r₂ + 1 by simp [s₁]]; exact catZeroContract_of_dist_le hup.le
      map_one_left := fun _ ↦ rfl }
  have hs1_eq : s₁ 1 = r₁ := by simp [s₁]
  have hH₂_mem (t : unitInterval) (z : V₂.nerve.Realization) :
      TauCeti.catZeroGeodesic (M z).1 (G₁ z).1 (t : ℝ) ∈ (K₁ : Set X)ᶜ := by
    obtain ⟨η, hη_mem, hball₂, _, _⟩ := hF₂_dist z
    have hdist₁ : dist (M z).1 (η ⟨r₁, hr₁.le⟩) < 1 := by
      have hlip := (lipschitzWith_one_catZeroContract x₀ r₁).dist_le_mul (F₂ z).1 (η ⟨r₂, hr₂.le⟩)
      rw [NNReal.coe_one, one_mul, catZeroContract_geodesicRay η hr₁.le hr₂.le hr₁₂] at hlip
      change dist (catZeroContract x₀ (s₁ 1) (F₂ z).1) (η ⟨r₁, hr₁.le⟩) < 1
      rw [hs1_eq]; exact hlip.trans_lt hball₂
    have hdist_G₁ : dist (G₁ z).1 (η ⟨r₁, hr₁.le⟩) < 1 := by
      dsimp only [G₁, ContinuousMap.comp_apply]
      rw [nerveToComplement_apply_val w K₁ R₁ hK₁R S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
        (by rwa [max_eq_right hR₁_ge]) hrad₁_le (Φ z)]
      refine mem_ball.mp (catZeroBarycentricMap_mem_ball V₁.nerve (fun c ↦ c.1 ⟨r₁, hr₁.le⟩)
        one_pos fun d hd ↦ ?_)
      dsimp only [Φ] at hd
      rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap] at hd
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      rw [CechOpenCover.nerveSimplicialMap_apply]
      have hdist_d : dist (η ⟨r₁, hr₁.le⟩) ((φ c).1 ⟨r₁, hr₁.le⟩) < rad₁ (φ c) := hφ c (hη_mem c hc)
      rw [mem_ball, dist_comm]; exact hdist_d.trans_le (hrad₁_le (φ c))
    have hconv := isGeodesicallyConvex_iff.mp (isGeodesicallyConvex_closedBall (η ⟨r₁, hr₁.le⟩) 1)
      (TauCeti.isGeodesicSegment_catZeroGeodesic (M z).1 (G₁ z).1)
      (mem_closedBall.mpr hdist₁.le) (mem_closedBall.mpr hdist_G₁.le) (t : ℝ) t.2
    intro hm
    have hdx : dist x₀ (TauCeti.catZeroGeodesic (M z).1 (G₁ z).1 (t : ℝ)) ≤ R₁ := by
      rw [dist_comm]; exact mem_closedBall.mp (hK₁R hm)
    have htri := dist_triangle x₀ (TauCeti.catZeroGeodesic (M z).1 (G₁ z).1 (t : ℝ))
      (η ⟨r₁, hr₁.le⟩)
    rw [η.dist_base_apply] at htri
    have hball_le : dist (TauCeti.catZeroGeodesic (M z).1 (G₁ z).1 (t : ℝ)) (η ⟨r₁, hr₁.le⟩) ≤ 1 :=
      mem_closedBall.mp hconv
    linarith
  let H₂ : M.Homotopy G₁ :=
    { toFun := fun p ↦ ⟨TauCeti.catZeroGeodesic (M p.2).1 (G₁ p.2).1 (p.1 : ℝ), hH₂_mem p.1 p.2⟩
      continuous_toFun := (TauCeti.continuous_catZeroGeodesic_unitInterval.comp
        (((continuous_subtype_val.comp (M.continuous.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (G₁.continuous.comp continuous_snd))).prodMk
          continuous_fst)).subtype_mk _
      map_zero_left := fun z ↦ Subtype.ext (TauCeti.catZeroGeodesic_zero _ _)
      map_one_left := fun z ↦ Subtype.ext (TauCeti.catZeroGeodesic_one _ _) }
  let H : G₂.Homotopy G₁ := H₁.trans H₂
  let τ₁ : unitInterval → ℝ := fun t ↦
    if (t : ℝ) ≤ 1 / 2 then min r₂ ((1 - 2 * (t : ℝ)) * (r₂ + 1) + (2 * (t : ℝ)) * r₁) else r₁
  have hτ₁_cont : Continuous τ₁ := by
    refine Continuous.if_le ?_ continuous_const continuous_subtype_val continuous_const
      fun t ht ↦ ?_
    · exact continuous_const.min (((continuous_const.sub
        (continuous_const.mul continuous_subtype_val)).mul continuous_const).add
        ((continuous_const.mul continuous_subtype_val).mul continuous_const))
    · rw [ht]; norm_num; exact hr₁₂
  have hτ₁_ge (t : unitInterval) : r₁ ≤ τ₁ t := by
    dsimp only [τ₁]; split_ifs with ht
    · exact le_min hr₁₂ (by nlinarith [t.2.1, show 0 ≤ 1 - 2 * (t : ℝ) by linarith])
    · exact le_rfl
  have hH_base (t : unitInterval) :
      (H.evalAt V₂.baseVertex t : X) = w ⟨τ₁ t, mem_Ici.mpr (hr₁.le.trans (hτ₁_ge t))⟩ := by
    change (H (t, V₂.baseVertex) : X) = _
    rw [ContinuousMap.Homotopy.trans_apply]; split_ifs with ht
    · dsimp only [H₁]; change catZeroContract x₀ (s₁ ⟨2 * (t : ℝ), _⟩) (F₂ V₂.baseVertex).1 = _
      rw [hF₂_base, catZeroContract_geodesicRay_eq_min w (hs₁_pos ⟨2 * (t : ℝ), _⟩).le hr₂.le]
      exact congrArg w (Subtype.ext (by simp only [τ₁, ht, ↓reduceIte, s₁]))
    · have hM_base : (M V₂.baseVertex : X) = w ⟨r₁, hr₁.le⟩ := by
        change catZeroContract x₀ (s₁ 1) (F₂ V₂.baseVertex).1 = _
        rw [hs1_eq, hF₂_base]; exact catZeroContract_geodesicRay w hr₁.le hr₂.le hr₁₂
      dsimp only [H₂]; change TauCeti.catZeroGeodesic (M V₂.baseVertex).1 (G₁ V₂.baseVertex).1 _ = _
      rw [hM_base, show (G₁ V₂.baseVertex : X) = w ⟨r₁, hr₁.le⟩ by rw [hG₁_base],
        TauCeti.catZeroGeodesic_self]
      exact congrArg w (Subtype.ext (by simp only [τ₁, ht, ↓reduceIte]))
  let τ₂ : unitInterval → ℝ := fun t ↦ (t : ℝ) * r₁ + (1 - (t : ℝ)) * r₂
  have hτ₂_cont : Continuous τ₂ := (continuous_subtype_val.mul continuous_const).add
    ((continuous_const.sub continuous_subtype_val).mul continuous_const)
  have hτ₂_ge (t : unitInterval) : r₁ ≤ τ₂ t := by
    dsimp only [τ₂]; nlinarith [t.2.1, sub_nonneg.mpr t.2.2]
  let κ : unitInterval × unitInterval → ℝ := fun q ↦ (1 - (q.1 : ℝ)) * τ₂ q.2 + (q.1 : ℝ) * τ₁ q.2
  have hκ_cont : Continuous κ :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (hτ₂_cont.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hτ₁_cont.comp continuous_snd))
  have hκ_ge (q : unitInterval × unitInterval) : r₁ ≤ κ q := by
    dsimp only [κ]; nlinarith [q.1.2.1, sub_nonneg.mpr q.1.2.2, hτ₁_ge q.2, hτ₂_ge q.2]
  have hp_hom : (((rayTailPath w ht₁ hr₁₂).symm).cast hG₂_base hG₁_base).Homotopic
      (H.evalAt V₂.baseVertex) := by
    refine ⟨{
      toFun := fun q ↦ ⟨w ⟨κ q, mem_Ici.mpr (hr₁.le.trans (hκ_ge q))⟩,
        not_mem_of_rayTailEscapeTime_le w K₁ (ht₁.trans (hκ_ge q))⟩
      continuous_toFun :=
        Continuous.subtype_mk (w.1.continuous.comp (Continuous.subtype_mk hκ_cont _)) _
      map_zero_left := fun t ↦ Subtype.ext <| by
        change w ⟨κ (0, t), _⟩ = (((rayTailPath w ht₁ hr₁₂).symm).cast hG₂_base hG₁_base t : X)
        rw [Path.cast_coe,
          Path.symm_apply]; dsimp only [Function.comp_apply]; rw [rayTailPath_apply]
        exact congrArg w (Subtype.ext (by simp [κ, τ₂, unitInterval.coe_symm_eq]))
      map_one_left := fun t ↦ Subtype.ext <| by
        change w ⟨κ (1, t), _⟩ = (H.evalAt V₂.baseVertex t : X)
        rw [hH_base t]; exact congrArg w (Subtype.ext (by simp [κ]))
      prop' := fun u t ht ↦ by
        rcases ht with rfl | rfl
        · refine Subtype.ext ?_
          change w ⟨κ (u, 0), _⟩ = ((((rayTailPath w ht₁ hr₁₂).symm).cast hG₂_base hG₁_base) 0 : X)
          rw [Path.source, hG₂_base]; refine congrArg w (Subtype.ext ?_); simp only [κ, τ₂, τ₁]
          split_ifs with h0
          · change (1 - (u : ℝ)) * (0 * r₁ + (1 - 0) * r₂) +
              (u : ℝ) * min r₂ ((1 - 2 * 0) * (r₂ + 1) + 2 * 0 * r₁) = r₂
            rw [show (1 - 2 * (0 : ℝ)) * (r₂ + 1) + 2 * 0 * r₁ = r₂ + 1 by ring,
              min_eq_left (by linarith)]; ring
          · exact absurd (by norm_num) h0
        · refine Subtype.ext ?_
          change w ⟨κ (u, 1), _⟩ = ((((rayTailPath w ht₁ hr₁₂).symm).cast hG₂_base hG₁_base) 1 : X)
          rw [Path.target, hG₁_base]; refine congrArg w (Subtype.ext ?_); simp only [κ, τ₂, τ₁]
          split_ifs with h1
          · exact absurd h1 (by norm_num)
          · change (1 - (u : ℝ)) * (1 * r₁ + (1 - 1) * r₂) + (u : ℝ) * r₁ = r₁; ring }⟩
  rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_symm]
  exact fundamentalGroupMulEquivOfPath_mapOfEq_eq G₂ G₁ hG₂_base hG₁_base
    (rayTailPath w ht₁ hr₁₂).symm H hp_hom g

end NerveToComplement

section Witness

private noncomputable def realRay (dir : ℝ) (hdir : |dir| = 1) : GeodesicRay (0 : ℝ) :=
  ⟨⟨fun t ↦ dir * (t : ℝ), continuous_const.mul continuous_subtype_val⟩, by simp, fun s t ↦ by
    dsimp only [ContinuousMap.coe_mk]; rw [Real.dist_eq, ← mul_sub, abs_mul, hdir, one_mul]⟩

private theorem rayGoodRegion_fin2_real_witness :
    ∃ (w : GeodesicRay (0 : ℝ)) (S : Finset (GeodesicRay (0 : ℝ))) (hw : w ∈ S)
      (rad : ↥S → ℝ) (hrad : ∀ c, 0 < rad c)
      (hcov : ∀ η : GeodesicRay (0 : ℝ), ∃ c : ↥S,
        dist (η ⟨1, zero_le_one⟩) (c.1 ⟨1, zero_le_one⟩) < rad c),
      (rayBallCover w S hw 1 zero_lt_one rad hrad hcov).base = ⟨w, hw⟩ ∧
      (1 : ℝ) ∈ rayGoodRegion (0 : ℝ) S 1 zero_lt_one rad (1 / 2) := by
  classical
  let wPos := realRay 1 (by norm_num); let wNeg := realRay (-1) (by norm_num)
  let S : Finset (GeodesicRay (0 : ℝ)) := {wPos, wNeg}
  have hw : wPos ∈ S := Finset.mem_insert_self wPos {wNeg}
  let rad : ↥S → ℝ := fun _ ↦ 1 / 2
  have hrad : ∀ c : ↥S, 0 < rad c := fun _ ↦ by norm_num [rad]
  have hwPos1 : wPos ⟨1, zero_le_one⟩ = 1 := by change (1 : ℝ) * (1 : ℝ) = 1; norm_num
  have hwNeg1 : wNeg ⟨1, zero_le_one⟩ = -1 := by change (-1 : ℝ) * (1 : ℝ) = -1; norm_num
  have hcov : ∀ η : GeodesicRay (0 : ℝ),
      ∃ c : ↥S, dist (η ⟨1, zero_le_one⟩) (c.1 ⟨1, zero_le_one⟩) < rad c := fun η ↦ by
    have hd : |η ⟨1, zero_le_one⟩| = 1 := by
      simpa [Real.dist_eq] using η.dist_apply_base ⟨1, zero_le_one⟩
    rcases abs_eq zero_le_one |>.mp hd with h1 | hm1
    · exact ⟨⟨wPos, hw⟩, by rw [h1, hwPos1, dist_self]; norm_num [rad]⟩
    · exact ⟨⟨wNeg, Finset.mem_insert_of_mem (Finset.mem_singleton_self wNeg)⟩,
        by rw [hm1, hwNeg1, dist_self]; norm_num [rad]⟩
  refine ⟨wPos, S, hw, rad, hrad, hcov, rayBallCover_base wPos S hw 1 zero_lt_one rad hrad hcov, ?_⟩
  rw [mem_rayGoodRegion_iff]
  exact ⟨⟨⟨wPos, hw⟩, by rw [hwPos1, dist_self]; norm_num [rad]⟩,
    ⟨wPos, by rw [hwPos1, dist_self]; norm_num⟩⟩

end Witness

end PaperLib.Metric
