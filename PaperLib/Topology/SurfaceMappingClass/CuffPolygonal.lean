module

public import PaperLib.Topology.SurfaceMappingClass.CuffAnnulus
public import PaperLib.Topology.SurfaceMappingClass.KleinBigon

import PaperLib.Topology.SurfaceMappingClass.SeamCollar
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Topology.JordanCurve.Interval

/-!
# Polygonal Arc Shortcutting, Periodic Extensions, and Annular Core-Curve Winding

Geometric and topological building blocks for `CuffApprox`:

- `TauCeti.UpperHalfPlane.finite_axis_translates_inter_compact`: only finitely many `Γ`-translates
  of a hyperbolic axis `L₀ = Set.range (geodesicLine h₀)` meet any compact `K ⊆ ℍ` (preserving
  ideal endpoint orientations).
- `TauCeti.UpperHalfPlane.exists_convex_ball_segment_subset`,
  `TauCeti.UpperHalfPlane.segment_inter_segment_eq_singleton_of_unit_ne`,
  `TauCeti.UpperHalfPlane.unit_dir_ne_of_sphere_ne`,
  `TauCeti.UpperHalfPlane.exists_closedBall_exit_param`: Klein-convexity, unit-direction
  separation on hyperbolic spheres, and ball-exit parameter extraction.
- `TauCeti.UpperHalfPlane.local_segment_transport`: transports the local transverse Klein segment
  property along `Γ`-translates.
- `TauCeti.UpperHalfPlane.exists_shortcut_periodic_arc`: shortcuts a transverse simple polygonal
  path onto disjoint endpoint stubs avoiding a finite chord family `L`.
- `TauCeti.UpperHalfPlane.exists_periodic_param_of_arc`: extends a fundamental arc `α_H : I → ℍ`
  with disjoint non-adjacent translates to a continuous injective `g₀`-periodic parametrization.
- `TauCeti.UpperHalfPlane.isJordanCurve_and_zero_mem_filledHull_annulusProj`: shows that projecting
  any `g₀`-periodic simple curve in `ℍ` through `annulusProj h₀ τ₀` yields a planar Jordan curve
  enclosing `0`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

/-! ### 1. Klein-Disk and Hyperbolic Geometry Helpers -/

section KleinGeometryHelpers

/-- The image of an open set in `ℍ` under `kleinVal` is open in `ℂ`. -/
theorem isOpen_kleinVal_image {U : Set ℍ} (hU : IsOpen U) : IsOpen (kleinVal '' U) := by
  have h1 : kleinVal '' U = (Subtype.val : ball (0 : ℂ) 1 → ℂ) '' (kleinHomeomorph '' U) := by
    ext w; simp [kleinVal_def]
  rw [h1]
  exact isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ (kleinHomeomorph.isOpenMap _ hU)

/-- `kleinVal : ℍ → ℂ` is injective. -/
theorem kleinVal_injective : Injective kleinVal := fun _ _ h ↦
  kleinHomeomorph.injective (Subtype.ext h)

/-- `kleinVal : ℍ → ℂ` is continuous. -/
theorem continuous_kleinVal : Continuous kleinVal :=
  continuous_subtype_val.comp kleinHomeomorph.continuous

/-- The `kleinVal` image of a `PSL(2, ℝ)`-translate of `Set.range (geodesicLine h)` is the open
Euclidean chord between `chordStart (g * h)` and `chordEnd (g * h)`. -/
theorem kleinVal_smul_geodesicLine_range (g h : PSL(2, ℝ)) :
    kleinVal '' (g • Set.range (geodesicLine h)) =
      openSegment ℝ (chordStart (g * h)) (chordEnd (g * h)) := by
  change (fun z : ℍ ↦ (kleinHomeomorph z : ℂ)) '' (g • Set.range (geodesicLine h)) = _
  rw [smul_geodesicLine_range, image_kleinHomeomorph_range_geodesicLine]
  rfl

/-- Any point in `ball (0 : ℂ) 1` on the closed chord `segment ℝ (chordStart g) (chordEnd g)` lies
in the open chord `openSegment ℝ (chordStart g) (chordEnd g)`. -/
theorem mem_openSegment_of_mem_ball_inter_chord (g : PSL(2, ℝ)) {w : ℂ}
    (hwB : w ∈ ball (0 : ℂ) 1) (hwS : w ∈ segment ℝ (chordStart g) (chordEnd g)) :
    w ∈ openSegment ℝ (chordStart g) (chordEnd g) := by
  have h1 : w ≠ chordStart g := fun h ↦ by
    have hnorm := mem_ball_zero_iff.mp hwB
    rw [h, chordStart_def, Circle.norm_coe] at hnorm; linarith
  have h2 : w ≠ chordEnd g := fun h ↦ by
    have hnorm := mem_ball_zero_iff.mp hwB
    rw [h, chordEnd_def, Circle.norm_coe] at hnorm; linarith
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hwS
  refine ⟨u, v, lt_of_le_of_ne hu fun hu0 ↦ h2 ?_, lt_of_le_of_ne hv fun hv0 ↦ h1 ?_, huv, rfl⟩
  · have hv1 : v = 1 := by linarith
    simp [← hu0, hv1]
  · have hu1 : u = 1 := by linarith
    simp [hu1, ← hv0]

private lemma zpow_smul_chordEndpoints {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} {Γ : Subgroup PSL(2, ℝ)} {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹) (γ : Γ) (k : ℤ) :
    chordStart (((γ * g₀ ^ k : Γ) : PSL(2, ℝ)) * h₀) = chordStart ((γ : PSL(2, ℝ)) * h₀) ∧
    chordEnd (((γ * g₀ ^ k : Γ) : PSL(2, ℝ)) * h₀) = chordEnd ((γ : PSL(2, ℝ)) * h₀) := by
  have hfix : ∀ (m : ℤ), ((g₀ : PSL(2, ℝ)) ^ m) • (h₀ • ((0 : ℝ) : OnePoint ℝ)) =
      h₀ • ((0 : ℝ) : OnePoint ℝ) ∧
      ((g₀ : PSL(2, ℝ)) ^ m) • (h₀ • (∞ : OnePoint ℝ)) = h₀ • (∞ : OnePoint ℝ) := by
    have h1 : (g₀ : PSL(2, ℝ)) • (h₀ • ((0 : ℝ) : OnePoint ℝ)) = h₀ • ((0 : ℝ) : OnePoint ℝ) ∧
        (g₀ : PSL(2, ℝ)) • (h₀ • (∞ : OnePoint ℝ)) = h₀ • (∞ : OnePoint ℝ) :=
      ⟨by rw [hg₀, mul_smul, mul_smul, inv_smul_smul, dilation_smul_zero],
       by rw [hg₀, mul_smul, mul_smul, inv_smul_smul, dilation_smul_infty]⟩
    have hinv : (g₀ : PSL(2, ℝ))⁻¹ • (h₀ • ((0 : ℝ) : OnePoint ℝ)) =
        h₀ • ((0 : ℝ) : OnePoint ℝ) ∧
        (g₀ : PSL(2, ℝ))⁻¹ • (h₀ • (∞ : OnePoint ℝ)) = h₀ • (∞ : OnePoint ℝ) :=
      ⟨by simpa only [inv_smul_smul] using congrArg ((g₀ : PSL(2, ℝ))⁻¹ • ·) h1.1.symm,
       by simpa only [inv_smul_smul] using congrArg ((g₀ : PSL(2, ℝ))⁻¹ • ·) h1.2.symm⟩
    intro m; induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      exact ⟨by rw [zpow_add, zpow_one, mul_smul, h1.1, ih.1],
        by rw [zpow_add, zpow_one, mul_smul, h1.2, ih.2]⟩
    | pred n ih =>
      exact ⟨by rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, hinv.1, ih.1],
        by rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, hinv.2, ih.2]⟩
  simp only [chordStart_def, chordEnd_def, Subgroup.coe_mul, Subgroup.coe_zpow, mul_smul]
  exact ⟨by rw [(hfix k).1], by rw [(hfix k).2]⟩

/-- Only finitely many `Γ`-translates of `Set.range (geodesicLine h₀)` meet any compact set
`K ⊆ ℍ`; each intersecting translate coincides (with matching ideal endpoints) with one indexed
by a finite set `S : Finset Γ`. -/
theorem finite_axis_translates_inter_compact {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {K : Set ℍ} (hK : IsCompact K) :
    ∃ S : Finset Γ, ∀ γ : Γ, (γ • Set.range (geodesicLine h₀) ∩ K).Nonempty →
      ∃ γ' ∈ S, γ • Set.range (geodesicLine h₀) = γ' • Set.range (geodesicLine h₀) ∧
        chordStart ((γ : PSL(2, ℝ)) * h₀) = chordStart ((γ' : PSL(2, ℝ)) * h₀) ∧
        chordEnd ((γ : PSL(2, ℝ)) * h₀) = chordEnd ((γ' : PSL(2, ℝ)) * h₀) := by
  classical
  set P_L : Set ℍ := geodesicLine h₀ '' Icc 0 τ₀
  have hPL_cpt : IsCompact P_L := isCompact_Icc.image (isometry_geodesicLine h₀).continuous
  have hfin : {γ : Γ | (γ • P_L ∩ K).Nonempty}.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hPL_cpt hK).subset
      fun γ hγ ↦ by rw [mem_ofPred_eq, Set.image_smul]; exact hγ
  refine ⟨hfin.toFinset, fun γ ⟨z, ⟨_, ⟨t, rfl⟩, hzt⟩, hzK⟩ ↦ ?_⟩
  set k : ℤ := ⌊t / τ₀⌋
  have hk_le : (k : ℝ) * τ₀ ≤ t := (le_div_iff₀ hτ₀).mp (Int.floor_le (t / τ₀))
  have ht_lt : t < ((k : ℝ) + 1) * τ₀ := (div_lt_iff₀ hτ₀).mp (Int.lt_floor_add_one (t / τ₀))
  set γ' : Γ := γ * g₀ ^ k
  have hmem' : z ∈ γ' • P_L := by
    refine ⟨geodesicLine h₀ (t - k * τ₀), ⟨t - k * τ₀, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    dsimp only [γ']; rw [mul_smul, zpow_smul_geodesicLine hg₀, sub_add_cancel]; exact hzt
  have hγ'_S : γ' ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨z, hmem', hzK⟩
  have heq : γ • Set.range (geodesicLine h₀) = γ' • Set.range (geodesicLine h₀) := by
    dsimp only [γ']; rw [mul_smul, zpow_smul_range_geodesicLine hg₀]
  have hend := zpow_smul_chordEndpoints hg₀ γ k
  exact ⟨γ', hγ'_S, heq, hend.1.symm, hend.2.symm⟩

/-- For a convex set `K ⊆ ℂ` containing an open ball around `p` and a point `u ∈ K`, any segment
`segment ℝ p v` with `v` sufficiently close to `u` remains inside `K ∪ ball u r_u`. -/
theorem exists_convex_ball_segment_subset {K : Set ℂ} (hK : Convex ℝ K)
    {p u : ℂ} {r_in r_u : ℝ} (hr_in : 0 < r_in) (hr_u : 0 < r_u)
    (hp : ball p r_in ⊆ K) (hu : u ∈ K) :
    ∃ δ > (0 : ℝ), ∀ v ∈ ball u δ, segment ℝ p v ⊆ K ∪ ball u r_u := by
  set ε : ℝ := min (1 / 2) (r_u / (2 * (‖p - u‖ + r_in + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hr_u (by positivity))
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have hε_bnd : ε * ‖p - u‖ < r_u / 2 := by
    have h1 : ε ≤ r_u / (2 * (‖p - u‖ + r_in + 1)) := min_le_right _ _
    have hden : (0 : ℝ) < 2 * (‖p - u‖ + r_in + 1) := by positivity
    calc ε * ‖p - u‖ ≤ r_u / (2 * (‖p - u‖ + r_in + 1)) * ‖p - u‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < r_u / (2 * (‖p - u‖ + r_in + 1)) * (‖p - u‖ + r_in + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hr_u hden)
      _ = r_u / 2 := by field_simp [hden.ne']
  set δ : ℝ := min (ε * r_in) (r_u / 2)
  refine ⟨δ, lt_min (mul_pos hε_pos hr_in) (half_pos hr_u), fun v hv w hw ↦ ?_⟩
  rw [segment_eq_image] at hw; obtain ⟨t, ht, rfl⟩ := hw
  have hvu1 : ‖v - u‖ < ε * r_in :=
    lt_of_lt_of_le (Complex.dist_eq v u ▸ mem_ball.mp hv) (min_le_left _ _)
  have hvu2 : ‖v - u‖ < r_u / 2 :=
    lt_of_lt_of_le (Complex.dist_eq v u ▸ mem_ball.mp hv) (min_le_right _ _)
  by_cases htle : t ≤ 1 - ε
  · left
    have h1t_pos : 0 < 1 - t := by linarith
    set q : ℂ := p + (t / (1 - t)) • (v - u)
    have hqK : q ∈ K := hp <| by
      rw [mem_ball, Complex.dist_eq]
      have hsub : q - p = (t / (1 - t)) • (v - u) := by simp [q]
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg ht.1 h1t_pos.le)]
      have hdiv : t / (1 - t) ≤ 1 / ε := by
        rw [div_le_div_iff₀ h1t_pos hε_pos]; nlinarith [ht.2]
      calc t / (1 - t) * ‖v - u‖ ≤ (1 / ε) * ‖v - u‖ :=
            mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
        _ < (1 / ε) * (ε * r_in) := mul_lt_mul_of_pos_left hvu1 (one_div_pos.mpr hε_pos)
        _ = r_in := by field_simp [hε_pos.ne']
    have heq : (1 - t) • p + t • v = (1 - t) • q + t • u := by
      dsimp only [q]
      have h1t_c : (1 : ℂ) - (t : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr h1t_pos.ne'
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
      field_simp [h1t_c]; ring
    dsimp only; rw [heq]; exact hK hqK hu (by linarith) ht.1 (sub_add_cancel 1 t)
  · right
    rw [mem_ball, Complex.dist_eq]
    have hdiff : ((1 - t) • p + t • v) - u = (1 - t) • (p - u) + t • (v - u) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hdiff]
    have htri := norm_add_le ((1 - t) • (p - u)) (t • (v - u))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1] at htri
    have h1 : (1 - t) * ‖p - u‖ ≤ ε * ‖p - u‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 : t * ‖v - u‖ ≤ 1 * (r_u / 2) :=
      mul_le_mul ht.2 hvu2.le (norm_nonneg _) zero_le_one
    linarith

/-- Two Euclidean segments from a common origin `q` with distinct unit direction vectors meet only
at `{q}`. -/
theorem segment_inter_segment_eq_singleton_of_unit_ne {q u v : ℂ}
    (hu : u ≠ q) (hv : v ≠ q)
    (hdir : (‖u - q‖⁻¹ : ℝ) • (u - q) ≠ (‖v - q‖⁻¹ : ℝ) • (v - q)) :
    segment ℝ q u ∩ segment ℝ q v = {q} := by
  refine Subset.antisymm (fun w ⟨hw1, hw2⟩ ↦ ?_) (fun z hz ↦ by
    rw [mem_singleton_iff.mp hz]; exact ⟨left_mem_segment ℝ q u, left_mem_segment ℝ q v⟩)
  by_contra hwq
  rw [mem_singleton_iff] at hwq
  obtain ⟨s, hs, hws⟩ := segment_eq_image' ℝ q u ▸ hw1
  obtain ⟨t, ht, hwt⟩ := segment_eq_image' ℝ q v ▸ hw2
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h ↦ hwq (by simpa [← h] using hws.symm)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h ↦ hwq (by simpa [← h] using hwt.symm)
  have heq : s • (u - q) = t • (v - q) := add_left_cancel (hws.trans hwt.symm)
  have hnorm : s * ‖u - q‖ = t * ‖v - q‖ := by
    have := congrArg norm heq
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg ht0.le] at this
  have hnu : 0 < ‖u - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
  have hnv : 0 < ‖v - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  apply hdir
  have hsc := congrArg ((s * ‖u - q‖)⁻¹ • ·) heq
  nth_rw 2 [hnorm] at hsc
  rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs0.ne', mul_one,
    smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht0.ne', mul_one] at hsc
  exact hsc

/-- Distinct points on a hyperbolic sphere `sphere q ρ` (`0 < ρ`) have distinct Klein unit
direction vectors from `kleinVal q`. -/
theorem unit_dir_ne_of_sphere_ne {q x y : ℍ} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : dist x q = ρ) (hy : dist y q = ρ) (hxy : x ≠ y) :
    kleinVal x ≠ kleinVal q ∧ kleinVal y ≠ kleinVal q ∧
    (‖kleinVal x - kleinVal q‖⁻¹ : ℝ) • (kleinVal x - kleinVal q) ≠
      (‖kleinVal y - kleinVal q‖⁻¹ : ℝ) • (kleinVal y - kleinVal q) := by
  have hxq : x ≠ q := fun h ↦ by rw [h, dist_self] at hx; linarith
  have hyq : y ≠ q := fun h ↦ by rw [h, dist_self] at hy; linarith
  have hkxq : kleinVal x ≠ kleinVal q := fun h ↦ hxq (kleinVal_injective h)
  have hkyq : kleinVal y ≠ kleinVal q := fun h ↦ hyq (kleinVal_injective h)
  refine ⟨hkxq, hkyq, fun heq ↦ hxy ?_⟩
  have hstep : ∀ (a b : ℍ), dist a q = ρ → dist b q = ρ →
      kleinVal a ≠ kleinVal q → kleinVal b ≠ kleinVal q →
      ‖kleinVal a - kleinVal q‖ ≤ ‖kleinVal b - kleinVal q‖ →
      (‖kleinVal a - kleinVal q‖⁻¹ : ℝ) • (kleinVal a - kleinVal q) =
        (‖kleinVal b - kleinVal q‖⁻¹ : ℝ) • (kleinVal b - kleinVal q) →
      a = b := by
    intro a b ha hb hka hkb hle hdir
    have hna : 0 < ‖kleinVal a - kleinVal q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hka)
    have hnb : 0 < ‖kleinVal b - kleinVal q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hkb)
    set t : ℝ := ‖kleinVal a - kleinVal q‖ / ‖kleinVal b - kleinVal q‖
    have hmem : kleinVal a ∈ segment ℝ (kleinVal q) (kleinVal b) := by
      refine segment_eq_image' ℝ (kleinVal q) (kleinVal b) ▸
        ⟨t, ⟨div_nonneg hna.le hnb.le, (div_le_one hnb).mpr hle⟩, ?_⟩
      dsimp only [t]
      have hmul := congrArg (‖kleinVal a - kleinVal q‖ • ·) hdir
      rw [smul_smul, mul_inv_cancel₀ hna.ne', one_smul, smul_smul, ← div_eq_mul_inv] at hmul
      rw [← hmul, add_sub_cancel]
    have hseg := image_kleinHomeomorph_geodesicSegment q b
    change (kleinHomeomorph a : ℂ) ∈ segment ℝ (kleinHomeomorph q : ℂ) (kleinHomeomorph b : ℂ)
      at hmem
    rw [← hseg] at hmem
    obtain ⟨w, hw, hwa⟩ := hmem
    have hwa' : w = a := kleinVal_injective hwa
    subst hwa'
    obtain ⟨s, hs, hsw⟩ := (mem_geodesicSegment_iff q b w).mp hw
    have hd : dist q w = s := by
      rw [← hsw]
      nth_rw 1 [← geodesicLine_geodesicBetween_zero q b]
      rw [(isometry_geodesicLine _).dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hs.1]
    have hs_eq : s = dist q b := by rw [← hd, dist_comm q w, ha, dist_comm q b, hb]
    rw [← hsw, hs_eq, geodesicLine_geodesicBetween_dist]
  rcases le_total ‖kleinVal x - kleinVal q‖ ‖kleinVal y - kleinVal q‖ with hle | hle
  · exact hstep x y hx hy hkxq hkyq hle heq
  · exact (hstep y x hy hx hkyq hkxq hle heq.symm).symm

/-- Given a continuous curve `γ : ℝ → ℍ` starting at the center `γ 0 = q` of `closedBall q ρ`
(`0 < ρ`) and reaching `γ L ∉ closedBall q ρ` (`0 < L`), extracts the last exit parameter
`s ∈ (0, L)` where `dist (γ s) q = ρ`, with `γ t ∉ closedBall q ρ` for all `t ∈ (s, L]`. -/
theorem exists_closedBall_exit_param {γ : ℝ → ℍ} (hγ : Continuous γ)
    {q : ℍ} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (h0 : γ 0 = q) (hL_out : γ L ∉ closedBall q ρ) :
    ∃ s ∈ Ioo (0 : ℝ) L, dist (γ s) q = ρ ∧ ∀ t ∈ Ioc s L, γ t ∉ closedBall q ρ := by
  have hS_cl : IsClosed {s ∈ Icc (0 : ℝ) L | γ s ∈ closedBall q ρ} :=
    isClosed_Icc.inter (isClosed_closedBall.preimage hγ)
  have h0_in : (0 : ℝ) ∈ {s ∈ Icc (0 : ℝ) L | γ s ∈ closedBall q ρ} :=
    ⟨⟨le_rfl, hL.le⟩, h0 ▸ mem_closedBall_self hρ.le⟩
  obtain ⟨s, hs_mem, hs_max⟩ :=
    (isCompact_Icc.of_isClosed_subset hS_cl fun _ h ↦ h.1).exists_isMaxOn
      ⟨0, h0_in⟩ continuous_id.continuousOn
  have hs_lt : s < L := lt_of_le_of_ne hs_mem.1.2 fun h ↦ hL_out (h ▸ hs_mem.2)
  have hs_pos : 0 < s := by
    obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hγ) 0
      (show γ 0 ∈ ball q ρ by rw [h0]; exact mem_ball_self hρ)
    set s₁ := min (η / 2) (L / 2)
    have hs₁_pos : 0 < s₁ := lt_min (half_pos hη) (half_pos hL)
    have hs₁_in : s₁ ∈ {s ∈ Icc (0 : ℝ) L | γ s ∈ closedBall q ρ} :=
      ⟨⟨hs₁_pos.le, (min_le_right _ _).trans (by linarith)⟩,
        ball_subset_closedBall (hη_sub (by
          rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₁_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)))⟩
    exact lt_of_lt_of_le hs₁_pos (hs_max hs₁_in)
  have hs_dist : dist (γ s) q = ρ := le_antisymm hs_mem.2 (le_of_not_gt fun hlt ↦ by
    obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hγ) s hlt
    set step := min (η / 2) ((L - s) / 2)
    have hstep : 0 < step := lt_min (half_pos hη) (by linarith)
    have hs₁_in : s + step ∈ {s ∈ Icc (0 : ℝ) L | γ s ∈ closedBall q ρ} :=
      ⟨⟨by linarith, by linarith [min_le_right (η / 2) ((L - s) / 2)]⟩,
        ball_subset_closedBall (hη_sub (by
          rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hstep]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)))⟩
    have hle : s + step ≤ s := hs_max hs₁_in
    linarith)
  exact ⟨s, ⟨hs_pos, hs_lt⟩, hs_dist, fun t ht hmem ↦
    not_le_of_gt ht.1 (hs_max ⟨⟨by linarith [ht.1], ht.2⟩, hmem⟩)⟩

/-- Transports the local transverse Klein segment property of a `g₁`-invariant set `C ⊆ ℍ` from
`z` (with respect to `γ₂ • L₀`) to `g₁ • z` (with respect to `(g₁ * γ₂) • L₀`). -/
theorem local_segment_transport {Γ : Subgroup PSL(2, ℝ)} {h₀ : PSL(2, ℝ)} {C : Set ℍ}
    (g₁ : Γ) (hg₁C : g₁ • C = C) (γ₂ : Γ) {z : ℍ}
    {r₀ : ℝ} (hr₀ : 0 < r₀) {u₀ v₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1) (hv₀ : v₀ ∈ ball (0 : ℂ) 1)
    (hcr_u₀ : TauCeti.cross2 (chordEnd ((γ₂ : PSL(2, ℝ)) * h₀) -
        chordStart ((γ₂ : PSL(2, ℝ)) * h₀)) (u₀ - chordStart ((γ₂ : PSL(2, ℝ)) * h₀)) < 0)
    (hcr_v₀ : 0 < TauCeti.cross2 (chordEnd ((γ₂ : PSL(2, ℝ)) * h₀) -
        chordStart ((γ₂ : PSL(2, ℝ)) * h₀)) (v₀ - chordStart ((γ₂ : PSL(2, ℝ)) * h₀)))
    (hloc₀ : ball (kleinVal z) r₀ ∩ (kleinVal '' C) = ball (kleinVal z) r₀ ∩ segment ℝ u₀ v₀) :
    ∃ r > (0 : ℝ), ∃ u v : ℂ, u ∈ ball (0 : ℂ) 1 ∧ v ∈ ball (0 : ℂ) 1 ∧
      TauCeti.cross2 (chordEnd (((g₁ * γ₂ : Γ) : PSL(2, ℝ)) * h₀) -
        chordStart (((g₁ * γ₂ : Γ) : PSL(2, ℝ)) * h₀))
        (u - chordStart (((g₁ * γ₂ : Γ) : PSL(2, ℝ)) * h₀)) < 0 ∧
      0 < TauCeti.cross2 (chordEnd (((g₁ * γ₂ : Γ) : PSL(2, ℝ)) * h₀) -
        chordStart (((g₁ * γ₂ : Γ) : PSL(2, ℝ)) * h₀))
        (v - chordStart (((g₁ * γ₂ : Γ) : PSL(2, ℝ)) * h₀)) ∧
      ball (kleinVal (g₁ • z)) r ∩ (kleinVal '' C) =
        ball (kleinVal (g₁ • z)) r ∩ segment ℝ u v := by
  set z_u : ℍ := kleinHomeomorph.symm ⟨u₀, hu₀⟩
  set z_v : ℍ := kleinHomeomorph.symm ⟨v₀, hv₀⟩
  let φ : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 :=
    (kleinHomeomorph.symm.trans (Homeomorph.smul (g₁ : PSL(2, ℝ)))).trans kleinHomeomorph
  have hφ_eq (w : ℍ) : (φ (kleinHomeomorph w) : ℂ) = kleinVal (g₁ • w) := by
    simp [φ, kleinVal_def, Subgroup.smul_def]
  have hU_open : IsOpen ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ''
      (φ '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' ball (kleinVal z) r₀))) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
      (φ.isOpenMap _ (isOpen_ball.preimage continuous_subtype_val))
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hU_open (kleinVal (g₁ • z))
    ⟨φ (kleinHomeomorph z), ⟨kleinHomeomorph z, mem_ball_self hr₀, rfl⟩, hφ_eq z⟩
  have hzu_right : g₁ • z_u ∈ rightHalfPlane (((g₁ * γ₂ : Γ) : PSL(2, ℝ)) * h₀) := by
    have h1 : (g₁ : PSL(2, ℝ)) • z_u ∈ (g₁ : PSL(2, ℝ)) •
        rightHalfPlane ((γ₂ : PSL(2, ℝ)) * h₀) :=
      ⟨z_u, (mem_rightHalfPlane_iff_cross2_kleinHomeomorph_neg _ _).mpr
        (by simpa [z_u, kleinHomeomorph.apply_symm_apply, chordStart_def, chordEnd_def]
          using hcr_u₀), rfl⟩
    rw [smul_rightHalfPlane, ← mul_assoc] at h1; simpa [Subgroup.smul_def] using h1
  have hzv_left : g₁ • z_v ∈ leftHalfPlane (((g₁ * γ₂ : Γ) : PSL(2, ℝ)) * h₀) := by
    have h1 : (g₁ : PSL(2, ℝ)) • z_v ∈ (g₁ : PSL(2, ℝ)) •
        leftHalfPlane ((γ₂ : PSL(2, ℝ)) * h₀) :=
      ⟨z_v, (mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos _ _).mpr
        (by simpa [z_v, kleinHomeomorph.apply_symm_apply, chordStart_def, chordEnd_def]
          using hcr_v₀), rfl⟩
    rw [smul_leftHalfPlane, ← mul_assoc] at h1; simpa [Subgroup.smul_def] using h1
  have hseg_eq : segment ℝ (kleinVal (g₁ • z_u)) (kleinVal (g₁ • z_v)) =
      kleinVal '' (g₁ • geodesicSegment z_u z_v) := by
    have h1 := image_kleinHomeomorph_geodesicSegment (g₁ • z_u) (g₁ • z_v)
    change _ = (fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) '' ((g₁ : PSL(2, ℝ)) • geodesicSegment z_u z_v)
    rw [smul_geodesicSegment]; exact h1.symm
  have hseg0_eq : segment ℝ u₀ v₀ = kleinVal '' geodesicSegment z_u z_v := by
    simpa [z_u, z_v, kleinVal_def] using (image_kleinHomeomorph_geodesicSegment z_u z_v).symm
  have hwx_ball {x : ℍ} (hx : kleinVal x ∈ ball (kleinVal (g₁ • z)) r) :
      kleinVal (g₁⁻¹ • x) ∈ ball (kleinVal z) r₀ := by
    rcases hball_sub hx with ⟨_, ⟨y, hy, rfl⟩, hEq⟩
    have hy_eq : kleinHomeomorph (g₁⁻¹ • x) = y :=
      φ.injective (Subtype.ext (by rw [hφ_eq, smul_inv_smul, hEq]))
    rw [← hy_eq] at hy; exact hy
  refine ⟨r, hr, kleinVal (g₁ • z_u), kleinVal (g₁ • z_v), (kleinHomeomorph _).2,
    (kleinHomeomorph _).2, (mem_rightHalfPlane_iff_cross2_kleinHomeomorph_neg _ _).mp hzu_right,
    (mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos _ _).mp hzv_left, ?_⟩
  ext w; simp only [mem_inter_iff]; constructor
  · rintro ⟨hwB, ⟨x, hxC, rfl⟩⟩
    have hxC' : g₁⁻¹ • x ∈ C := by
      rw [← hg₁C] at hxC; obtain ⟨y, hy, rfl⟩ := hxC; simpa using hy
    have hmem0 := ((Set.ext_iff.mp hloc₀ (kleinVal (g₁⁻¹ • x))).mp
      ⟨hwx_ball hwB, ⟨g₁⁻¹ • x, hxC', rfl⟩⟩).2
    rw [hseg0_eq] at hmem0; obtain ⟨y, hy, hyEq⟩ := hmem0
    have hyx : y = g₁⁻¹ • x := kleinVal_injective hyEq
    exact ⟨hwB, hseg_eq ▸ ⟨x, ⟨y, hy, by dsimp only; rw [hyx, smul_inv_smul]⟩, rfl⟩⟩
  · rintro ⟨hwB, hwS⟩
    rw [hseg_eq] at hwS; obtain ⟨x, hx, rfl⟩ := hwS
    have hmem_seg : kleinVal (g₁⁻¹ • x) ∈ segment ℝ u₀ v₀ := by
      rw [hseg0_eq]; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, by simp⟩
    obtain ⟨y, hyC, hyEq⟩ := ((Set.ext_iff.mp hloc₀ (kleinVal (g₁⁻¹ • x))).mpr
      ⟨hwx_ball hwB, hmem_seg⟩).2
    have hyx : y = g₁⁻¹ • x := kleinVal_injective hyEq
    exact ⟨hwB, ⟨x, hg₁C ▸ ⟨y, hyC, by dsimp only; rw [hyx, smul_inv_smul]⟩, rfl⟩⟩

end KleinGeometryHelpers

/-! ### 2. Polygonal Arc Shortcutting, Periodic Extension, and Annular Winding -/

section PolygonalAndPeriodic

/-- Shortcuts a simple polygonal path `P` from `a₁` to `b₁` (transverse to a finite chord family
`L` with no vertices on `L`) onto disjoint straight endpoint stubs `segment ℝ p₀ a₁` and
`segment ℝ b₁ p₁` avoiding `L`, yielding an injective path `α : Path p₀ p₁` crossing every chord
in `L` finitely many times and locally as a transverse Euclidean straight segment. -/
theorem exists_shortcut_periodic_arc {p₀ p₁ a₁ b₁ : ℂ}
    (L : Finset (ℂ × ℂ))
    (hseg_disj : Disjoint (segment ℝ p₀ a₁) (segment ℝ b₁ p₁))
    (hseg₀_L : ∀ s ∈ L, Disjoint (segment ℝ p₀ a₁) (segment ℝ s.1 s.2))
    (hseg₁_L : ∀ s ∈ L, Disjoint (segment ℝ b₁ p₁) (segment ℝ s.1 s.2))
    (P : TauCeti.PolygonalPath) (hPs : P.IsSimple) (hP0 : P.start = a₁) (hP1 : P.finish = b₁)
    (hp₀_not : p₀ ∉ P.trace) (hp₁_not : p₁ ∉ P.trace)
    (hP_cr : ∀ s ∈ L, ∀ i : Fin P.numSegments,
      TauCeti.cross2
        (P.pts[i.1 + 1]'(P.lt_pts_length_succ i) -
         P.pts[i.1]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ i)))
        (s.2 - s.1) ≠ 0)
    (hP_fin : ∀ s ∈ L, (P.trace ∩ segment ℝ s.1 s.2).Finite)
    (hP_vert : ∀ s ∈ L, ∀ k : Fin P.pts.length, P.pts[k] ∉ segment ℝ s.1 s.2) :
    ∃ α : Path p₀ p₁, Injective α ∧
      Set.range α ⊆ segment ℝ p₀ a₁ ∪ P.trace ∪ segment ℝ b₁ p₁ ∧
      (∀ s ∈ L, (Set.range α ∩ segment ℝ s.1 s.2).Finite) ∧
      (∀ s ∈ L, ∀ w ∈ Set.range α, w ∈ segment ℝ s.1 s.2 →
        w ∈ P.trace ∧
        ∃ r > (0 : ℝ), ∃ u v : ℂ, u ∈ P.trace ∧ v ∈ P.trace ∧
          TauCeti.cross2 (s.2 - s.1) (u - s.1) < 0 ∧
          0 < TauCeti.cross2 (s.2 - s.1) (v - s.1) ∧
          ball w r ∩ Set.range α = ball w r ∩ segment ℝ u v) := by
  classical
  obtain ⟨-, hPs_adj, hPs_non⟩ := P.isSimple_iff.mp hPs
  let γP : Path a₁ b₁ := P.toPath.cast hP0.symm hP1.symm
  have hγP_inj : Injective γP := hPs.injective_toPath
  have hγP_rng : Set.range γP = P.trace := P.range_toPath
  have hS0_cl : IsClosed {t : I | γP t ∈ segment ℝ p₀ a₁} :=
    (TauCeti.range_segmentPath p₀ a₁ ▸
      isCompact_range (TauCeti.complexSegmentPath p₀ a₁).continuous).isClosed.preimage γP.continuous
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hS0_cl.isCompact.exists_isMaxOn
    ⟨0, by simp only [Set.mem_ofPred_eq, γP.source]; exact right_mem_segment ℝ p₀ a₁⟩
    continuous_id.continuousOn
  have hS1_cl : IsClosed {t : I | t₀ ≤ t ∧ γP t ∈ segment ℝ b₁ p₁} :=
    isClosed_Ici.inter ((TauCeti.range_segmentPath b₁ p₁ ▸
      isCompact_range (TauCeti.complexSegmentPath b₁ p₁).continuous).isClosed.preimage
      γP.continuous)
  obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hS1_cl.isCompact.exists_isMinOn
    ⟨1, t₀.2.2, by simp only [γP.target]; exact left_mem_segment ℝ b₁ p₁⟩
    continuous_id.continuousOn
  have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h ↦
    Set.disjoint_left.mp hseg_disj (h ▸ ht₀_mem) ht₁_mem.2
  set x₀ := γP t₀
  set x₁ := γP t₁
  have hx₀_ne : x₀ ≠ p₀ := fun h ↦ hp₀_not (h ▸ hγP_rng ▸ mem_range_self t₀)
  have hx₁_ne : x₁ ≠ p₁ := fun h ↦ hp₁_not (h ▸ hγP_rng ▸ mem_range_self t₁)
  have hseg_x₀_sub : segment ℝ p₀ x₀ ⊆ segment ℝ p₀ a₁ :=
    (convex_segment p₀ a₁).segment_subset (left_mem_segment ℝ p₀ a₁) ht₀_mem
  have hseg_x₁_sub : segment ℝ x₁ p₁ ⊆ segment ℝ b₁ p₁ :=
    (convex_segment b₁ p₁).segment_subset ht₁_mem.2 (right_mem_segment ℝ b₁ p₁)
  let segL : Path p₀ x₀ := TauCeti.complexSegmentPath p₀ x₀
  let segR : Path x₁ p₁ := TauCeti.complexSegmentPath x₁ p₁
  have hmid_mem (s : I) : (t₀ : ℝ) + (s : ℝ) * ((t₁ : ℝ) - (t₀ : ℝ)) ∈ I :=
    ⟨by nlinarith [t₀.2.1, s.2.1, show (t₀ : ℝ) < t₁ from ht₀_lt_t₁],
     by nlinarith [t₁.2.2, s.2.2, show (t₀ : ℝ) < t₁ from ht₀_lt_t₁]⟩
  let mid : Path x₀ x₁ :=
    { toFun := fun s ↦ γP ⟨(t₀ : ℝ) + (s : ℝ) * ((t₁ : ℝ) - (t₀ : ℝ)), hmid_mem s⟩
      continuous_toFun := γP.continuous.comp ((continuous_const.add
        (continuous_subtype_val.mul continuous_const)).subtype_mk hmid_mem)
      source' := by simp [x₀]
      target' := by simp [x₁] }
  have hmid_inj : Injective mid := fun s₁ s₂ h ↦ Subtype.ext <| by
    have h1 := congrArg Subtype.val (hγP_inj h)
    have hpos : (0 : ℝ) < (t₁ : ℝ) - (t₀ : ℝ) := sub_pos.mpr ht₀_lt_t₁
    nlinarith
  have hmid_rng : Set.range mid = γP '' Icc t₀ t₁ := by
    have hpos : (0 : ℝ) < (t₁ : ℝ) - (t₀ : ℝ) := sub_pos.mpr ht₀_lt_t₁
    ext z; simp only [mem_range, mem_image, mem_Icc]; constructor
    · rintro ⟨s, rfl⟩
      exact ⟨⟨(t₀ : ℝ) + (s : ℝ) * ((t₁ : ℝ) - (t₀ : ℝ)), hmid_mem s⟩,
        ⟨by change (t₀ : ℝ) ≤ _; nlinarith [s.2.1],
         by change _ ≤ (t₁ : ℝ); nlinarith [s.2.2]⟩, rfl⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨⟨((t : ℝ) - (t₀ : ℝ)) / ((t₁ : ℝ) - (t₀ : ℝ)),
        div_nonneg (sub_nonneg.mpr (show (t₀ : ℝ) ≤ t from ht1)) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right (show (t : ℝ) ≤ t₁ from ht2) _)⟩,
        congrArg γP (Subtype.ext <| by
          change (t₀ : ℝ) + ((t : ℝ) - (t₀ : ℝ)) / ((t₁ : ℝ) - (t₀ : ℝ)) *
            ((t₁ : ℝ) - (t₀ : ℝ)) = t
          rw [div_mul_cancel₀ _ hpos.ne', add_sub_cancel])⟩
  let α : Path p₀ p₁ := (segL.trans mid).trans segR
  have hsegL_mid : Set.range segL ∩ Set.range mid = {x₀} := by
    rw [TauCeti.range_segmentPath, hmid_rng]
    refine Subset.antisymm (fun z ⟨hzS, ⟨t, ⟨ht1, _⟩, htz⟩⟩ ↦ ?_) (by
      rintro z rfl; exact ⟨right_mem_segment ℝ p₀ x₀, ⟨t₀, ⟨le_rfl, ht₀_lt_t₁.le⟩, rfl⟩⟩)
    have hmem : t ∈ {t : I | γP t ∈ segment ℝ p₀ a₁} := by
      change γP t ∈ segment ℝ p₀ a₁; rw [htz]; exact hseg_x₀_sub hzS
    have hteq : t = t₀ := le_antisymm (ht₀_max hmem) ht1
    rw [← htz, hteq]; rfl
  have hmid_segR : Set.range mid ∩ Set.range segR = {x₁} := by
    rw [TauCeti.range_segmentPath, hmid_rng]
    refine Subset.antisymm (fun z ⟨⟨t, ⟨ht1, ht2⟩, htz⟩, hzS⟩ ↦ ?_) (by
      rintro z rfl; exact ⟨⟨t₁, ⟨ht₀_lt_t₁.le, le_rfl⟩, rfl⟩, left_mem_segment ℝ x₁ p₁⟩)
    have hmem : t ∈ {t : I | t₀ ≤ t ∧ γP t ∈ segment ℝ b₁ p₁} :=
      ⟨ht1, by rw [htz]; exact hseg_x₁_sub hzS⟩
    have hteq : t = t₁ := le_antisymm ht2 (ht₁_min hmem)
    rw [← htz, hteq]; rfl
  have hsegL_segR : Disjoint (Set.range segL) (Set.range segR) := by
    rw [TauCeti.range_segmentPath, TauCeti.range_segmentPath]
    exact hseg_disj.mono hseg_x₀_sub hseg_x₁_sub
  have hα_inj : Injective α := by
    have h1 := TauCeti.injective_path_trans_of_inter_singleton
      (TauCeti.injective_segmentPath hx₀_ne.symm) hmid_inj hsegL_mid
    have h2 : Set.range (segL.trans mid) ∩ Set.range segR = {x₁} := by
      rw [Path.trans_range, Set.union_inter_distrib_right, hsegL_segR.inter_eq, empty_union,
        hmid_segR]
    exact TauCeti.injective_path_trans_of_inter_singleton h1
      (TauCeti.injective_segmentPath hx₁_ne) h2
  have hα_rng : Set.range α = segment ℝ p₀ x₀ ∪ γP '' Icc t₀ t₁ ∪ segment ℝ x₁ p₁ := by
    rw [Path.trans_range, Path.trans_range, TauCeti.range_segmentPath, TauCeti.range_segmentPath,
      hmid_rng]
  have hα_sub : Set.range α ⊆ segment ℝ p₀ a₁ ∪ P.trace ∪ segment ℝ b₁ p₁ := by
    rw [hα_rng]
    rintro w ((hL | ⟨u, -, rfl⟩) | hR)
    · exact Or.inl (Or.inl (hseg_x₀_sub hL))
    · exact Or.inl (Or.inr (hγP_rng ▸ mem_range_self u))
    · exact Or.inr (hseg_x₁_sub hR)
  have hinter_sub : ∀ s ∈ L, Set.range α ∩ segment ℝ s.1 s.2 ⊆
      P.trace ∩ segment ℝ s.1 s.2 := fun s hs w ⟨hwα, hwS⟩ ↦ by
    refine ⟨?_, hwS⟩
    rw [hα_rng] at hwα
    rcases hwα with (hL | ⟨u, -, rfl⟩) | hR
    · exact (Set.disjoint_left.mp (hseg₀_L s hs) (hseg_x₀_sub hL) hwS).elim
    · exact hγP_rng ▸ mem_range_self u
    · exact (Set.disjoint_left.mp (hseg₁_L s hs) (hseg_x₁_sub hR) hwS).elim
  refine ⟨α, hα_inj, hα_sub, fun s hs ↦ (hP_fin s hs).subset (hinter_sub s hs),
    fun s hs w hwα hwS ↦ ?_⟩
  have hwP : w ∈ P.trace := (hinter_sub s hs ⟨hwα, hwS⟩).1
  refine ⟨hwP, ?_⟩
  rw [P.trace_def, Set.mem_iUnion] at hwP
  obtain ⟨i, hwi⟩ := hwP
  set a_i := P.pts[i.1]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ i))
  set b_i := P.pts[i.1 + 1]'(P.lt_pts_length_succ i)
  have hwa : w ≠ a_i := fun h ↦
    hP_vert s hs ⟨i.1, Nat.lt_of_succ_lt (P.lt_pts_length_succ i)⟩
      (show a_i ∈ segment ℝ s.1 s.2 from h ▸ hwS)
  have hwb : w ≠ b_i := fun h ↦
    hP_vert s hs ⟨i.1 + 1, P.lt_pts_length_succ i⟩ (by change b_i ∈ _; exact h ▸ hwS)
  have hseg_i_in : segment ℝ a_i b_i ⊆ P.trace := by
    rw [← P.seg_def i]; exact (Set.subset_iUnion P.seg i).trans (P.trace_def ▸ Subset.rfl)
  have hw_open_i : w ∈ openSegment ℝ a_i b_i := by
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := P.seg_def i ▸ hwi
    refine ⟨u, v, lt_of_le_of_ne hu fun hu0 ↦ hwb ?_, lt_of_le_of_ne hv fun hv0 ↦ hwa ?_, huv, rfl⟩
    · have hv1 : v = 1 := by linarith
      simp [← hu0, hv1]; rfl
    · have hu1 : u = 1 := by linarith
      simp [hu1, ← hv0]; rfl
  have hw_not_stubs : w ∉ segment ℝ p₀ x₀ ∪ segment ℝ x₁ p₁ := fun h ↦ h.elim
    (fun hL ↦ Set.disjoint_left.mp (hseg₀_L s hs) (hseg_x₀_sub hL) hwS)
    (fun hR ↦ Set.disjoint_left.mp (hseg₁_L s hs) (hseg_x₁_sub hR) hwS)
  have hrest_cl : IsClosed ((segment ℝ p₀ x₀ ∪ segment ℝ x₁ p₁) ∪
      ⋃ (j : Fin P.numSegments) (_ : j ≠ i), P.seg j) :=
    ((TauCeti.range_segmentPath p₀ x₀ ▸
      isCompact_range (TauCeti.complexSegmentPath p₀ x₀).continuous).isClosed.union
      (TauCeti.range_segmentPath x₁ p₁ ▸
        isCompact_range (TauCeti.complexSegmentPath x₁ p₁).continuous).isClosed).union
      (isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ by
        rw [P.seg_def, ← TauCeti.range_segmentPath]
        exact (isCompact_range (TauCeti.complexSegmentPath _ _).continuous).isClosed)
  have hw_not_rest : w ∉ (segment ℝ p₀ x₀ ∪ segment ℝ x₁ p₁) ∪
      ⋃ (j : Fin P.numSegments) (_ : j ≠ i), P.seg j := by
    rintro (hS | hJ)
    · exact hw_not_stubs hS
    · simp only [mem_iUnion] at hJ; obtain ⟨j, hji, hwj⟩ := hJ
      rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hsucc | hgap
        · have hmem : w ∈ P.seg j ∩ P.seg i := ⟨hwj, hwi⟩
          rw [hPs_adj j i hsucc] at hmem; exact hwa hmem
        · exact Set.disjoint_left.mp (hPs_non j i hgap) hwj hwi
      · exact hji (Fin.ext heq)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with hsucc | hgap
        · have hmem : w ∈ P.seg i ∩ P.seg j := ⟨hwi, hwj⟩
          rw [hPs_adj i j hsucc] at hmem
          have hbj : P.pts[j.1]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ j)) = b_i := by
            dsimp [b_i]; congr 1; omega
          exact hwb (hmem.trans hbj)
        · exact Set.disjoint_left.mp (hPs_non i j hgap) hwi hwj
  obtain ⟨r_rest, hr_rest, hb_rest⟩ := Metric.isOpen_iff.mp hrest_cl.isOpen_compl w hw_not_rest
  have hpre_not : w ∉ γP '' (Icc (0 : I) t₀ ∪ Icc t₁ 1) := by
    rintro ⟨u, hu, huw⟩
    have ht_eq : w ∈ γP '' Icc t₀ t₁ := by
      rw [hα_rng] at hwα
      rcases hwα with (hL | hM) | hR
      · exact (hw_not_stubs (Or.inl hL)).elim
      · exact hM
      · exact (hw_not_stubs (Or.inr hR)).elim
    obtain ⟨v, hv, hvw⟩ := ht_eq
    have huv : u = v := hγP_inj (huw.trans hvw.symm)
    subst huv
    rcases hu with hle | hge
    · have : u = t₀ := le_antisymm hle.2 hv.1
      subst this; exact hw_not_stubs (Or.inl (huw ▸ right_mem_segment ℝ p₀ x₀))
    · have : u = t₁ := le_antisymm hv.2 hge.1
      subst this; exact hw_not_stubs (Or.inr (huw ▸ left_mem_segment ℝ x₁ p₁))
  have hout_cl : IsClosed (γP '' (Icc (0 : I) t₀ ∪ Icc t₁ 1)) :=
    ((isCompact_Icc.union isCompact_Icc).image γP.continuous).isClosed
  obtain ⟨r_out, hr_out, hb_out⟩ := Metric.isOpen_iff.mp hout_cl.isOpen_compl w hpre_not
  set r := min r_rest r_out
  have hcr_ne : TauCeti.cross2 (b_i - a_i) (s.2 - s.1) ≠ 0 := hP_cr s hs i
  have hw_cr0 : TauCeti.cross2 (s.2 - s.1) (w - s.1) = 0 := by
    obtain ⟨q, -, hq⟩ := segment_eq_image' ℝ s.1 s.2 ▸ hwS
    rw [← hq, add_sub_cancel_left]; simp [TauCeti.cross2_apply]; ring
  obtain ⟨θ, hθ, hw_eq⟩ := openSegment_eq_image' ℝ a_i b_i ▸ hw_open_i
  have hcr_diff : TauCeti.cross2 (s.2 - s.1) (b_i - s.1) -
      TauCeti.cross2 (s.2 - s.1) (a_i - s.1) = -TauCeti.cross2 (b_i - a_i) (s.2 - s.1) := by
    simp [TauCeti.cross2_apply]; ring
  have hcr_comb : (1 - θ) * TauCeti.cross2 (s.2 - s.1) (a_i - s.1) +
      θ * TauCeti.cross2 (s.2 - s.1) (b_i - s.1) = 0 := by
    have h1 : w - s.1 = (1 - θ) • (a_i - s.1) + θ • (b_i - s.1) := by
      rw [← hw_eq]; simp only [Complex.real_smul]; push_cast; ring
    have h2 : TauCeti.cross2 (s.2 - s.1) ((1 - θ) • (a_i - s.1) + θ • (b_i - s.1)) =
        (1 - θ) * TauCeti.cross2 (s.2 - s.1) (a_i - s.1) +
        θ * TauCeti.cross2 (s.2 - s.1) (b_i - s.1) := by
      simp [TauCeti.cross2_apply]; ring
    rw [← h2, ← h1, hw_cr0]
  have hloc_eq : ball w r ∩ Set.range α = ball w r ∩ segment ℝ a_i b_i := by
    ext z; simp only [mem_inter_iff]; constructor
    · rintro ⟨hzB, hzα⟩
      rw [hα_rng] at hzα
      rcases hzα with (hL | ⟨u, -, rfl⟩) | hR
      · exact absurd (Or.inl (Or.inl hL)) (hb_rest (ball_subset_ball (min_le_left _ _) hzB))
      · have huP : γP u ∈ P.trace := hγP_rng ▸ mem_range_self u
        rw [P.trace_def, Set.mem_iUnion] at huP; obtain ⟨j, hj⟩ := huP
        by_cases hji : j = i
        · subst hji; exact ⟨hzB, P.seg_def j ▸ hj⟩
        · exact absurd (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hji, hj⟩))
            (hb_rest (ball_subset_ball (min_le_left _ _) hzB))
      · exact absurd (Or.inl (Or.inr hR)) (hb_rest (ball_subset_ball (min_le_left _ _) hzB))
    · rintro ⟨hzB, hzS⟩
      obtain ⟨u, rfl⟩ := hγP_rng ▸ (P.trace_def ▸ Set.mem_iUnion.mpr ⟨i, P.seg_def i ▸ hzS⟩)
      have hu_in : u ∈ Icc t₀ t₁ := by
        have hnot := hb_out (ball_subset_ball (min_le_right _ _) hzB)
        exact ⟨le_of_not_gt fun hlt ↦ hnot ⟨u, Or.inl ⟨u.2.1, hlt.le⟩, rfl⟩,
          le_of_not_gt fun hgt ↦ hnot ⟨u, Or.inr ⟨hgt.le, u.2.2⟩, rfl⟩⟩
      exact ⟨hzB, hα_rng ▸ Or.inl (Or.inr ⟨u, hu_in, rfl⟩)⟩
  rcases lt_or_gt_of_ne hcr_ne with hneg | hpos
  · exact ⟨r, lt_min hr_rest hr_out, a_i, b_i, hseg_i_in (left_mem_segment ℝ a_i b_i),
      hseg_i_in (right_mem_segment ℝ a_i b_i), by nlinarith [hθ.1, hθ.2],
      by nlinarith [hθ.1, hθ.2], hloc_eq⟩
  · exact ⟨r, lt_min hr_rest hr_out, b_i, a_i, hseg_i_in (right_mem_segment ℝ a_i b_i),
      hseg_i_in (left_mem_segment ℝ a_i b_i), by nlinarith [hθ.1, hθ.2],
      by nlinarith [hθ.1, hθ.2], by rwa [segment_symm]⟩

/-- Integer shift formula for any `g₀`-periodic curve `c : ℝ → ℍ`. -/
theorem periodic_param_add_int {Γ : Subgroup PSL(2, ℝ)} {g₀ : Γ} {c : ℝ → ℍ}
    (hc_per : ∀ t : ℝ, c (t + 1) = g₀ • c t) (k : ℤ) (t : ℝ) :
    c (t + k) = (g₀ ^ k) • c t := by
  have hinv : ∀ s : ℝ, c (s - 1) = g₀⁻¹ • c s := fun s ↦ by
    have h1 := hc_per (s - 1); rw [sub_add_cancel] at h1
    simpa only [inv_smul_smul] using congrArg (g₀⁻¹ • ·) h1.symm
  induction k using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hc_per, ih, ← mul_smul, ← zpow_one_add, add_comm]
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, hinv, ih, ← mul_smul, ← zpow_neg_one,
      ← zpow_add, neg_add_eq_sub, sub_eq_add_neg, add_comm, ← sub_eq_add_neg]

/-- Extends a continuous injective arc `α_H : I → ℍ` from `p₀` to `g₀ • p₀` whose adjacent
translates meet only at `{g₀ • p₀}` and whose translates by `|k| ≥ 2` are disjoint from
`Set.range α_H` to a continuous injective `g₀`-periodic parametrization `c : ℝ → ℍ`. -/
theorem exists_periodic_param_of_arc {Γ : Subgroup PSL(2, ℝ)} (g₀ : Γ) {p₀ : ℍ}
    (α_H : I → ℍ) (hαH_cont : Continuous α_H) (hαH_inj : Injective α_H)
    (hαH_0 : α_H 0 = p₀) (hαH_1 : α_H 1 = g₀ • p₀)
    (hαH_adj : (g₀ • Set.range α_H) ∩ Set.range α_H = {g₀ • p₀})
    (hαH_far : ∀ k : ℤ, 2 ≤ |k| → Disjoint ((g₀ ^ k) • Set.range α_H) (Set.range α_H)) :
    ∃ c : ℝ → ℍ, Continuous c ∧ Injective c ∧
      Set.range c = ⋃ k : ℤ, (g₀ ^ k) • Set.range α_H ∧
      (∀ t : ℝ, c (t + 1) = g₀ • c t) ∧
      (∀ k : ℤ, (g₀ ^ k) • Set.range c = Set.range c) := by
  let c : ℝ → ℍ := fun t ↦
    (g₀ ^ ⌊t⌋) • α_H ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hc_per : ∀ t : ℝ, c (t + 1) = g₀ • c t := fun t ↦ by
    simp only [c, Int.floor_add_one, Int.fract_add_one]
    rw [add_comm ⌊t⌋ 1, zpow_one_add, mul_smul]
  have hc_piece : ∀ (k : ℤ) (t : ℝ) (ht : t ∈ Icc (k : ℝ) (k + 1)),
      c t = (g₀ ^ k) • α_H ⟨t - k, sub_nonneg.mpr ht.1, by linarith [ht.2]⟩ := fun k t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hfl : ⌊(k : ℝ) + 1⌋ = k + 1 := by exact_mod_cast Int.floor_intCast (k + 1)
      have hsub0 : (⟨Int.fract ((k : ℝ) + 1), Int.fract_nonneg _,
          (Int.fract_lt_one _).le⟩ : I) = 0 :=
        Subtype.ext (by simp [Int.fract, hfl])
      have hsub1 : (⟨(k : ℝ) + 1 - k, sub_nonneg.mpr ht.1, by linarith [ht.2]⟩ : I) = 1 :=
        Subtype.ext (by simp)
      dsimp only [c]; rw [hsub0, hsub1, hfl, hαH_0, hαH_1, ← mul_smul, ← zpow_add_one]
    · have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩
      dsimp only [c]; congr 1
      · rw [hfl]
      · exact congrArg α_H (Subtype.ext (by simp [Int.fract, hfl]))
  have hc_cont : Continuous c := by
    rw [continuous_iff_continuousAt]; intro t₀
    set k : ℤ := ⌊t₀⌋
    have hcont_on : ∀ m : ℤ, ContinuousOn c (Icc (m : ℝ) (m + 1)) := fun m ↦ by
      have hclamp : Continuous (fun t : ℝ ↦ (⟨max 0 (min 1 (t - m)),
          le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ : I)) :=
        Continuous.subtype_mk
          (continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))) _
      have hg : ContinuousOn (fun t : ℝ ↦ (g₀ ^ m) • α_H ⟨max 0 (min 1 (t - m)),
          le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) (Icc (m : ℝ) (m + 1)) :=
        ((continuous_const_smul (g₀ ^ m)).comp (hαH_cont.comp hclamp)).continuousOn
      refine hg.congr fun t ht ↦ ?_
      rw [hc_piece m t ht]
      congr 2; apply Subtype.ext; dsimp only
      rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]
    have hm1 : ContinuousOn c (Icc ((k - 1 : ℤ) : ℝ) k) := by simpa using hcont_on (k - 1)
    have hunion : ContinuousOn c (Icc ((k - 1 : ℤ) : ℝ) k ∪ Icc (k : ℝ) (k + 1)) :=
      hm1.union_of_isClosed (hcont_on k) isClosed_Icc isClosed_Icc
    refine hunion.continuousAt (Filter.mem_of_superset
      (isOpen_Ioo.mem_nhds ⟨show ((k - 1 : ℤ) : ℝ) < t₀ by push_cast; linarith [Int.floor_le t₀],
        Int.lt_floor_add_one t₀⟩) fun t ht ↦ ?_)
    rcases le_total t k with hle | hge
    · exact Or.inl ⟨ht.1.le, hle⟩
    · exact Or.inr ⟨hge, ht.2.le⟩
  have hc_inj : Injective c := fun t₁ t₂ h ↦ by
    set k₁ := ⌊t₁⌋; set k₂ := ⌊t₂⌋
    set s₁ : I := ⟨Int.fract t₁, Int.fract_nonneg t₁, (Int.fract_lt_one t₁).le⟩
    set s₂ : I := ⟨Int.fract t₂, Int.fract_nonneg t₂, (Int.fract_lt_one t₂).le⟩
    have hs₁_lt : (s₁ : ℝ) < 1 := Int.fract_lt_one t₁
    have hs₂_lt : (s₂ : ℝ) < 1 := Int.fract_lt_one t₂
    have heq : (g₀ ^ (k₁ - k₂)) • α_H s₁ = α_H s₂ := by
      have h1 := congrArg ((g₀ ^ (-k₂)) • ·) h
      dsimp only [c] at h1
      rw [← mul_smul, ← mul_smul, ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, one_smul,
        neg_add_eq_sub] at h1
      exact h1
    by_cases h0 : k₁ - k₂ = 0
    · rw [h0, zpow_zero, one_smul] at heq
      have hkeq : k₁ = k₂ := sub_eq_zero.mp h0
      have hseq : t₁ - k₁ = t₂ - k₂ := by
        simpa only [s₁, s₂, Int.fract] using congrArg Subtype.val (hαH_inj heq)
      rw [hkeq] at hseq; linarith
    · by_cases h1 : k₁ - k₂ = 1
      · rw [h1, zpow_one] at heq
        have hmem : α_H s₂ ∈ (g₀ • Set.range α_H) ∩ Set.range α_H :=
          ⟨⟨α_H s₁, mem_range_self s₁, heq⟩, mem_range_self s₂⟩
        rw [hαH_adj, mem_singleton_iff, ← hαH_1] at hmem
        exact (hs₂_lt.ne (congrArg Subtype.val (hαH_inj hmem))).elim
      · by_cases hm1 : k₁ - k₂ = -1
        · rw [hm1, zpow_neg_one] at heq
          have hmem : α_H s₁ ∈ (g₀ • Set.range α_H) ∩ Set.range α_H :=
            ⟨⟨α_H s₂, mem_range_self s₂, by simpa using congrArg (g₀ • ·) heq.symm⟩,
              mem_range_self s₁⟩
          rw [hαH_adj, mem_singleton_iff, ← hαH_1] at hmem
          exact (hs₁_lt.ne (congrArg Subtype.val (hαH_inj hmem))).elim
        · have hge2 : 2 ≤ |k₁ - k₂| := by
            rcases le_or_gt 0 (k₁ - k₂) with hnn | hneg
            · rw [abs_of_nonneg hnn]; omega
            · rw [abs_of_neg hneg]; omega
          exact (Set.disjoint_left.mp (hαH_far (k₁ - k₂) hge2)
            ⟨α_H s₁, mem_range_self s₁, heq⟩ (mem_range_self s₂)).elim
  have hC_cov : Set.range c = ⋃ k : ℤ, (g₀ ^ k) • Set.range α_H := by
    ext z; simp only [mem_range, mem_iUnion, mem_smul_set]; constructor
    · rintro ⟨t, rfl⟩; exact ⟨⌊t⌋, α_H _, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨k, _, ⟨s, rfl⟩, rfl⟩
      rcases eq_or_lt_of_le s.2.2 with hs1 | hs_lt
      · have hs : s = 1 := Subtype.ext hs1
        refine ⟨(k + 1 : ℤ), ?_⟩
        rw [hc_piece (k + 1) (k + 1 : ℤ) ⟨by push_cast; linarith, by push_cast; linarith⟩, hs]
        have hsub0 : (⟨((k + 1 : ℤ) : ℝ) - ((k + 1 : ℤ) : ℝ),
            sub_nonneg.mpr (by push_cast; linarith), by push_cast; linarith⟩ : I) = 0 :=
          Subtype.ext (sub_self _)
        rw [hsub0, hαH_0, hαH_1, ← mul_smul, ← zpow_add_one]
      · refine ⟨k + s, ?_⟩
        rw [hc_piece k (k + s) ⟨by linarith [s.2.1], by linarith⟩]
        congr 2; exact Subtype.ext (by ring)
  have hC_zpow : ∀ k : ℤ, (g₀ ^ k) • Set.range c = Set.range c := fun k ↦ by
    ext z; simp only [mem_smul_set, mem_range]; constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t + k, periodic_param_add_int hc_per k t⟩
    · rintro ⟨t, rfl⟩
      exact ⟨c (t - k), ⟨t - k, rfl⟩, by
        rw [← periodic_param_add_int hc_per k (t - k), sub_add_cancel]⟩
  exact ⟨c, hc_cont, hc_inj, hC_cov, hc_per, hC_zpow⟩

/-- Projecting any continuous injective `g₀`-periodic curve `c' : ℝ → ℍ` through
`annulusProj h₀ τ₀` yields a planar Jordan curve enclosing `0`. -/
theorem isJordanCurve_and_zero_mem_filledHull_annulusProj
    {Γ : Subgroup PSL(2, ℝ)} {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {c' : ℝ → ℍ} (hc'_cont : Continuous c') (hc'_inj : Injective c')
    (hc'_per : ∀ t : ℝ, c' (t + 1) = g₀ • c' t) :
    TauCeti.IsJordanCurve (annulusProj h₀ τ₀ '' Set.range c') ∧
    (0 : ℂ) ∈ TauCeti.filledHull (annulusProj h₀ τ₀ '' Set.range c') := by
  set φ : ℝ → ℂ := fun t ↦ annulusProj h₀ τ₀ (c' t)
  have hφ_cont : Continuous φ := (continuous_annulusProj h₀ hτ₀).comp hc'_cont
  have hφ_per : ∀ (k : ℤ) (t : ℝ), φ (t + k) = φ t := fun k t ↦ by
    dsimp only [φ]
    rw [periodic_param_add_int hc'_per k t]
    exact (annulusProj_eq_iff h₀ hτ₀ g₀ hg₀ _ _).mpr ⟨k, rfl⟩
  have hφ_rng : φ '' Icc (0 : ℝ) 1 = annulusProj h₀ τ₀ '' Set.range c' := by
    ext w; simp only [mem_image, mem_range]; constructor
    · rintro ⟨t, -, rfl⟩; exact ⟨c' t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨t - ⌊t⌋, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      simpa [sub_eq_add_neg] using hφ_per (-⌊t⌋) t
  have hφ_inj : InjOn φ (Ico (0 : ℝ) 1) := fun s hs t ht heq ↦ by
    obtain ⟨k, hk⟩ := (annulusProj_eq_iff h₀ hτ₀ g₀ hg₀ (c' s) (c' t)).mp heq
    have hst : s = t + k := hc'_inj (by rw [periodic_param_add_int hc'_per]; exact hk)
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [hs.1, ht.2])
      have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hs.2, ht.1])
      omega
    rw [hk0, Int.cast_zero, add_zero] at hst; exact hst
  have hJ_jc : TauCeti.IsJordanCurve (annulusProj h₀ τ₀ '' Set.range c') := by
    rw [← hφ_rng]
    exact TauCeti.isJordanCurve_image_Icc zero_lt_one hφ_cont.continuousOn
      (by simpa using (hφ_per 1 0).symm) hφ_inj
  refine ⟨hJ_jc, ?_⟩
  by_contra hnot0
  have hlog : TauCeti.HasContinuousLogOn (fun z ↦ z - 0) (annulusProj h₀ τ₀ '' Set.range c') :=
    (TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull hJ_jc.isClosed
      hJ_jc.isCompact.isBounded).mpr hnot0
  obtain ⟨L, hL_cont, hL_exp⟩ := TauCeti.hasContinuousLogOn_iff.mp hlog
  set x : ℝ → ℝ := fun t ↦ ((fermiCoord h₀).symm (c' t)).1
  set y : ℝ → ℝ := fun t ↦ ((fermiCoord h₀).symm (c' t)).2
  have hx_cont : Continuous x :=
    continuous_fst.comp ((fermiCoord h₀).symm.continuous.comp hc'_cont)
  have hy_cont : Continuous y :=
    continuous_snd.comp ((fermiCoord h₀).symm.continuous.comp hc'_cont)
  have hxy_per : x 1 = x 0 + τ₀ ∧ y 1 = y 0 := by
    have h1 := hc'_per 0; rw [zero_add] at h1
    rcases hp : (fermiCoord h₀).symm (c' 0) with ⟨t₀, r₀⟩
    have hc0 : fermiCoord h₀ (t₀, r₀) = c' 0 := by rw [← hp, Homeomorph.apply_symm_apply]
    have h2 : (fermiCoord h₀).symm (c' 1) = (t₀ + τ₀, r₀) := by
      rw [h1, ← hc0, Subgroup.smul_def, ← zpow_one (g₀ : PSL(2, ℝ)),
        zpow_smul_fermiCoord h₀ τ₀ g₀ hg₀, Int.cast_one, one_mul, Homeomorph.symm_apply_apply]
    exact ⟨by simp [x, h2, hp], by simp [y, h2, hp]⟩
  set h : ℝ → ℂ := fun t ↦ L (φ t) - ((y t : ℂ) + ((2 * π * (x t / τ₀) : ℝ) : ℂ) * Complex.I)
  have hh_cont : Continuous h := by
    have hLφ : Continuous (fun t ↦ L (φ t)) :=
      hL_cont.comp_continuous hφ_cont fun t ↦ ⟨c' t, mem_range_self t, rfl⟩
    exact hLφ.sub ((Complex.continuous_ofReal.comp hy_cont).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul (hx_cont.div_const τ₀))).mul
        continuous_const))
  have hh_exp : ∀ t : ℝ, Complex.exp (h t) = 1 := fun t ↦ by
    have hφ_eq : φ t = Complex.exp ((y t : ℂ) + ((2 * π * (x t / τ₀) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [φ]
      have hc_eq : fermiCoord h₀ (x t, y t) = c' t := (fermiCoord h₀).apply_symm_apply (c' t)
      rw [← hc_eq, annulusProj_fermiCoord, Complex.exp_add, Complex.ofReal_exp, Circle.coe_exp]
    have hL_eq : Complex.exp (L (φ t)) = φ t := by
      simpa only [sub_zero] using hL_exp (φ t) ⟨c' t, mem_range_self t, rfl⟩
    dsimp only [h]
    rw [Complex.exp_sub, hL_eq, hφ_eq, div_self (Complex.exp_ne_zero _)]
  set ψ : ℝ → ℝ := fun t ↦ (h t).im / (2 * π)
  have hψ_cont : Continuous ψ := (Complex.continuous_im.comp hh_cont).div_const (2 * π)
  have hψ_int : ∀ t : ℝ, ∃ n : ℤ, ψ t = n := fun t ↦ by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hh_exp t)
    refine ⟨n, ?_⟩
    dsimp only [ψ]; rw [hn]
    have him : (↑n * (2 * ↑π * Complex.I)).im = n * (2 * π) := by
      simp [Complex.mul_im, Complex.mul_re]
    rw [him, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) * π ≠ 0)]
  have hψ_diff : ψ 1 = ψ 0 - 1 := by
    have hφ1 : φ 1 = φ 0 := by simpa using hφ_per 1 0
    have hdiff : h 1 - h 0 = -(2 * π : ℂ) * Complex.I := by
      dsimp only [h]
      rw [hφ1, hxy_per.2, hxy_per.1]
      have hdiv : (x 0 + τ₀) / τ₀ = x 0 / τ₀ + 1 := by field_simp [hτ₀.ne']
      rw [hdiv]; push_cast; ring
    have him : (h 1).im - (h 0).im = -(2 * π) := by
      have := congrArg Complex.im hdiff
      simpa [Complex.sub_im, Complex.mul_im, Complex.mul_re] using this
    dsimp only [ψ]
    field_simp [show (2 : ℝ) * π ≠ 0 by positivity]
    linarith
  obtain ⟨t_mid, -, ht_mid⟩ := intermediate_value_Icc' zero_le_one hψ_cont.continuousOn
    (show ψ 0 - 1 / 2 ∈ Icc (ψ 1) (ψ 0) by constructor <;> linarith)
  obtain ⟨n₀, hn₀⟩ := hψ_int 0
  obtain ⟨n₁, hn₁⟩ := hψ_int t_mid
  rw [hn₀, hn₁] at ht_mid
  have h2 : ((2 * (n₀ - n₁) : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
  have h2z : 2 * (n₀ - n₁) = 1 := Int.cast_injective h2
  omega

end PolygonalAndPeriodic

end TauCeti.UpperHalfPlane

end
