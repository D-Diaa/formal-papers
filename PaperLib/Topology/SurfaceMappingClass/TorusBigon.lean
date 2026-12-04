module

public import PaperLib.Topology.Circle.MapDegree
public import PaperLib.Topology.SurfaceMappingClass.BigonPush
public import PaperLib.Topology.SurfaceMappingClass.BrickGraph
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.PantsGraph
public import PaperLib.Topology.SurfaceMappingClass.TorusTaming
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.SurfaceMappingClass.AnnulusTheorem
import PaperLib.Topology.SurfaceMappingClass.BigonElimination
import Mathlib.Topology.Compactness.Compact

/-!
# Planar Bigon and Collar Infrastructure for Curves on the Two-Torus

Under standard Lean axioms, planar bigon, theta-graph circular-arc selection, extended-bigon
filled-hull, and
local collar-parametrization lemmas supporting the classification of essential simple closed
curves on `Circle × Circle` in `PaperLib.Topology.SurfaceMappingClass.TorusPants`.

## Main declarations

- `TopologicalSpace.isJordanCurve_bottom_bigon`
- `TopologicalSpace.bigon_props_of_not_mem_jordanInside`
- `TopologicalSpace.exists_circularArc_not_mem_jordanInside`
- `TopologicalSpace.filledHull_ext_subset_union_collar`
- `TopologicalSpace.exists_homeo_circleDegree_of_ambientIsotopic`
- `TopologicalSpace.exists_openArc_component_circle`
- `TopologicalSpace.collar_nhd_vertical`
- `TopologicalSpace.mem_exp_Ioo_of_ne`
- `TopologicalSpace.collar_arc_subset_openArc`
- `TopologicalSpace.exists_liftC_arc_path`
- `TopologicalSpace.polar_box_no_crossing_openArc`
-/

public section

noncomputable section

open Complex Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### Section 1: Bigon Properties and Theta-Graph Circular-Arc Selection -/

section ThetaGraph

/-- A bottom-return arc `γ_α` and a circular arc `β` on `sphere 0 r₀` sharing only their
endpoints form a Jordan curve. -/
theorem isJordanCurve_bottom_bigon {r₀ r₁ a b : ℝ} (hr₀ : 0 < r₀)
    (hab : a < b) (hba : b < a + 2 * π) {p q : ℂ}
    (hend : (p = r₀ • (Circle.exp a : ℂ) ∧ q = r₀ • (Circle.exp b : ℂ)) ∨
      (p = r₀ • (Circle.exp b : ℂ) ∧ q = r₀ • (Circle.exp a : ℂ)))
    (γ_α : Path p q) (hγ_inj : Function.Injective γ_α)
    (hγ_int : ∀ t : I, t ≠ 0 → t ≠ 1 → r₀ < ‖γ_α t‖ ∧ ‖γ_α t‖ < r₁) :
    let β : Set ℂ := (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b
    Set.range γ_α ∩ β = {p, q} ∧ IsJordanCurve (Set.range γ_α ∪ β) := by
  intro β
  have hnorm_rad : ∀ θ : ℝ, ‖r₀ • (Circle.exp θ : ℂ)‖ = r₀ := fun θ ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr₀.le, Circle.norm_coe, mul_one]
  let δ : Path p q :=
    if h : p = r₀ • (Circle.exp a : ℂ) ∧ q = r₀ • (Circle.exp b : ℂ) then
      (circArcPath r₀ a b).cast h.1 h.2
    else
      have h' : p = r₀ • (Circle.exp b : ℂ) ∧ q = r₀ • (Circle.exp a : ℂ) :=
        hend.resolve_left h
      (circArcPath r₀ b a).cast h'.1 h'.2
  have hδ_inj : Function.Injective δ := by
    dsimp only [δ]; split_ifs with h
    · exact circArcPath_injective hr₀ hab.ne (by rw [abs_of_pos (by linarith)]; linarith)
    · exact circArcPath_injective hr₀ hab.ne' (by rw [abs_of_neg (by linarith)]; linarith)
  have hδ_rng : Set.range δ = β := by
    dsimp only [δ]; split_ifs with h
    · exact circArcPath_range hab
    · have hsym : Set.range (circArcPath r₀ b a) = Set.range (circArcPath r₀ a b) := by
        ext z; simp only [mem_range]
        refine ⟨fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, ?_⟩,
          fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, ?_⟩⟩
        · rw [circArcPath_apply]; rw [circArcPath_apply] at ht
          rw [show (1 - (unitInterval.symm t : ℝ)) * a + (unitInterval.symm t : ℝ) * b =
              (1 - (t : ℝ)) * b + (t : ℝ) * a by simp [unitInterval.symm]; ring]
          exact ht
        · rw [circArcPath_apply]; rw [circArcPath_apply] at ht
          rw [show (1 - (unitInterval.symm t : ℝ)) * b + (unitInterval.symm t : ℝ) * a =
              (1 - (t : ℝ)) * a + (t : ℝ) * b by simp [unitInterval.symm]; ring]
          exact ht
      exact hsym.trans (circArcPath_range hab)
  have hmeet : Set.range γ_α ∩ β = {p, q} := by
    ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨θ, -, hθeq⟩⟩
      by_cases hs0 : s = 0
      · exact Or.inl (by rw [hs0, γ_α.source])
      · by_cases hs1 : s = 1
        · exact Or.inr (by rw [hs1, γ_α.target])
        · have hnr : ‖γ_α s‖ = r₀ := by rw [← hθeq]; exact hnorm_rad θ
          linarith [(hγ_int s hs0 hs1).1]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, γ_α.source⟩, hδ_rng ▸ ⟨0, δ.source⟩⟩
      · exact ⟨⟨1, γ_α.target⟩, hδ_rng ▸ ⟨1, δ.target⟩⟩
  refine ⟨hmeet, ?_⟩
  rw [← hδ_rng]
  exact isJordanCurve_range_union_range_of_inter_eq_pair hγ_inj hδ_inj (by rwa [hδ_rng])

/-- Geometric properties of a bottom-return bigon `range γ_α ∪ β` excluding `0` from its
interior. -/
theorem bigon_props_of_not_mem_jordanInside {r₀ r₁ a b : ℝ}
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hab : a < b) (hba : b < a + 2 * π)
    {p q : ℂ}
    (hend : (p = r₀ • (Circle.exp a : ℂ) ∧ q = r₀ • (Circle.exp b : ℂ)) ∨
      (p = r₀ • (Circle.exp b : ℂ) ∧ q = r₀ • (Circle.exp a : ℂ)))
    (γ_α : Path p q) (hγ_inj : Function.Injective γ_α)
    (hγ_int : ∀ t : I, t ≠ 0 → t ≠ 1 → r₀ < ‖γ_α t‖ ∧ ‖γ_α t‖ < r₁)
    (h0not : (0 : ℂ) ∉ jordanInside (Set.range γ_α ∪
      (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b)) :
    let β : Set ℂ := (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b
    Set.range γ_α ∩ β = {p, q} ∧
    IsJordanCurve (Set.range γ_α ∪ β) ∧
    filledHull (Set.range γ_α ∪ β) ⊆ {z : ℂ | r₀ ≤ ‖z‖ ∧ ‖z‖ < r₁} ∧
    jordanInside (Set.range γ_α ∪ β) ⊆ openAnnulus r₀ r₁ ∧
    sphere (0 : ℂ) r₀ \ β ⊆ jordanOutside (Set.range γ_α ∪ β) := by
  intro β
  have hnorm_rad : ∀ θ : ℝ, ‖r₀ • (Circle.exp θ : ℂ)‖ = r₀ := fun θ ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr₀.le, Circle.norm_coe, mul_one]
  have hp : ‖p‖ = r₀ := by rcases hend with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hnorm_rad _
  have hq : ‖q‖ = r₀ := by rcases hend with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hnorm_rad _
  obtain ⟨hmeet, hJ⟩ := isJordanCurve_bottom_bigon hr₀ hab hba hend γ_α hγ_inj hγ_int
  have hp_β : p ∈ β := by
    rcases hend with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
    · exact ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
  have hq_β : q ∈ β := by
    rcases hend with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
    · exact ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
  have hsub_ann : Set.range γ_α ∪ β ⊆ {z : ℂ | r₀ ≤ ‖z‖ ∧ ‖z‖ < r₁} := by
    rintro z (⟨t, rfl⟩ | ⟨θ, -, rfl⟩)
    · by_cases h0 : t = 0
      · rw [h0, γ_α.source]; exact ⟨hp.ge, hp.symm ▸ hr₀₁⟩
      · by_cases h1 : t = 1
        · rw [h1, γ_α.target]; exact ⟨hq.ge, hq.symm ▸ hr₀₁⟩
        · exact ⟨(hγ_int t h0 h1).1.le, (hγ_int t h0 h1).2⟩
    · change r₀ ≤ ‖r₀ • (Circle.exp θ : ℂ)‖ ∧
        ‖r₀ • (Circle.exp θ : ℂ)‖ < r₁
      rw [hnorm_rad θ]; exact ⟨le_rfl, hr₀₁⟩
  have h0_out : (0 : ℂ) ∈ jordanOutside (Set.range γ_α ∪ β) :=
    mem_jordanOutside_iff.mpr fun h ↦ h0not (mem_jordanInside_iff.mpr ⟨h, fun h0m ↦ by
      have := (hsub_ann h0m).1; rw [norm_zero] at this; linarith⟩)
  have hball_out : ball (0 : ℂ) r₀ ⊆ jordanOutside (Set.range γ_α ∪ β) := by
    rcases hJ.subset_jordanInside_or_jordanOutside (convex_ball (0 : ℂ) r₀).isPreconnected
        (Set.disjoint_left.mpr fun z hz hzm ↦ by
          linarith [mem_ball_zero_iff.mp hz, (hsub_ann hzm).1]) with hin | hout
    · exact absurd (hin (mem_ball_self hr₀))
        (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _) · h0_out)
    · exact hout
  have hfill_lt : filledHull (Set.range γ_α ∪ β) ⊆ ball (0 : ℂ) r₁ := by
    have hEnc : JordanStrictlyEncloses (Set.range γ_α ∪ β) (sphere 0 r₁) := by
      rw [jordanStrictlyEncloses_iff, jordanInside_sphere 0 (hr₀.trans hr₀₁).le]
      intro z hz; exact mem_ball_zero_iff.mpr (hsub_ann hz).2
    rw [← jordanInside_sphere 0 (hr₀.trans hr₀₁).le]
    exact hEnc.filledHull_subset_jordanInside hJ (isJordanCurve_sphere 0 (hr₀.trans hr₀₁))
  have hfill_sub :
      filledHull (Set.range γ_α ∪ β) ⊆ {z : ℂ | r₀ ≤ ‖z‖ ∧ ‖z‖ < r₁} :=
    fun z hz ↦
      ⟨not_lt.mp fun hlt ↦
        (mem_jordanOutside_iff.mp (hball_out (mem_ball_zero_iff.mpr hlt))) hz,
       mem_ball_zero_iff.mp (hfill_lt hz)⟩
  have hsph_out : sphere (0 : ℂ) r₀ \ β ⊆ jordanOutside (Set.range γ_α ∪ β) := by
    intro w ⟨hwS, hwβ⟩
    have hwn := mem_sphere_zero_iff_norm.mp hwS
    have hseg_disj : Disjoint (segment ℝ (0 : ℂ) w) (Set.range γ_α ∪ β) := by
      rw [Set.disjoint_left]; intro z hz hzm
      rw [segment_eq_image] at hz; obtain ⟨t, ht, rfl⟩ := hz
      have hzn : ‖(1 - t) • (0 : ℂ) + t • w‖ = t * r₀ := by
        simp [Real.norm_of_nonneg ht.1, hwn]
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simp only [sub_self, zero_smul, one_smul, zero_add] at hzm
        rcases hzm with ⟨s, hs⟩ | hwβ'
        · by_cases hs0 : s = 0
          · exact hwβ (by rw [← hs, hs0, γ_α.source]; exact hp_β)
          · by_cases hs1 : s = 1
            · exact hwβ (by rw [← hs, hs1, γ_α.target]; exact hq_β)
            · linarith [(hγ_int s hs0 hs1).1, hs ▸ hwn]
        · exact hwβ hwβ'
      · have := (hsub_ann hzm).1; nlinarith
    rcases hJ.subset_jordanInside_or_jordanOutside (convex_segment (0 : ℂ) w).isPreconnected
        hseg_disj with hin | hout
    · exact absurd (hin (left_mem_segment ℝ (0 : ℂ) w))
        (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _) · h0_out)
    · exact hout (right_mem_segment ℝ (0 : ℂ) w)
  have hin_sub : jordanInside (Set.range γ_α ∪ β) ⊆ openAnnulus r₀ r₁ := fun z hz ↦ by
    have hF := hfill_sub (jordanInside_subset_filledHull _ hz)
    rw [mem_openAnnulus_iff]
    refine ⟨lt_of_le_of_ne hF.1 fun heq ↦ ?_, hF.2⟩
    by_cases hzβ : z ∈ β
    · exact (mem_jordanInside_iff.mp hz).2 (Or.inr hzβ)
    · exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _) hz
        (hsph_out ⟨mem_sphere_zero_iff_norm.mpr heq.symm, hzβ⟩)
  exact ⟨hmeet, hJ, hfill_sub, hin_sub, hsph_out⟩

/-- **Theta-graph circular-arc selection**: selects an arc `[a, b]` on `sphere 0 r₀` between `p`
and `q` such that `0 ∉ jordanInside (range γ_α ∪ β)`. -/
theorem exists_circularArc_not_mem_jordanInside {r₀ r₁ : ℝ} (hr₀ : 0 < r₀)
    {p q : ℂ} (hp : ‖p‖ = r₀) (hq : ‖q‖ = r₀) (hpq : p ≠ q)
    (γ_α : Path p q) (hγ_inj : Function.Injective γ_α)
    (hγ_int : ∀ t : I, t ≠ 0 → t ≠ 1 → r₀ < ‖γ_α t‖ ∧ ‖γ_α t‖ < r₁) :
    ∃ a b : ℝ, a < b ∧ b < a + 2 * π ∧
      ((p = r₀ • (Circle.exp a : ℂ) ∧ q = r₀ • (Circle.exp b : ℂ)) ∨
        (p = r₀ • (Circle.exp b : ℂ) ∧ q = r₀ • (Circle.exp a : ℂ))) ∧
      (0 : ℂ) ∉ jordanInside (Set.range γ_α ∪
        (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b) := by
  have hp0 : p ≠ 0 := norm_pos_iff.mp (hp.symm ▸ hr₀)
  have hq0 : q ≠ 0 := norm_pos_iff.mp (hq.symm ▸ hr₀)
  let up : Circle := ⟨p / (r₀ : ℂ), by simpa [hp] using norm_div_norm_mem_unitSphere hp0⟩
  let uq : Circle := ⟨q / (r₀ : ℂ), by simpa [hq] using norm_div_norm_mem_unitSphere hq0⟩
  have hup_eq : r₀ • (up : ℂ) = p := by
    simp [up, Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr₀.ne')]
  have huq_eq : r₀ • (uq : ℂ) = q := by
    simp [uq, Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr₀.ne')]
  obtain ⟨θp, hθp⟩ := Circle.exp_surjective up
  obtain ⟨θq₀, hθq₀⟩ := Circle.exp_surjective uq
  let k : ℤ := ⌊(θq₀ - θp) / (2 * π)⌋
  let θq : ℝ := θq₀ - k * (2 * π)
  have hpi : 0 < 2 * π := by positivity
  have hθq_ge : θp ≤ θq := by
    have := (le_div_iff₀ hpi).mp (Int.floor_le ((θq₀ - θp) / (2 * π))); dsimp [θq]; linarith
  have hθq_lt : θq < θp + 2 * π := by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((θq₀ - θp) / (2 * π)))
    dsimp [θq]; linarith
  have hθq_exp : Circle.exp θq = uq := by
    dsimp [θq]
    rw [show θq₀ - (k : ℝ) * (2 * π) = θq₀ + ((-k : ℤ) : ℝ) * (2 * π) by
          push_cast; ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hθq₀]
  have hθpq_lt : θp < θq := lt_of_le_of_ne hθq_ge fun h ↦
    hpq (by rw [← hup_eq, ← huq_eq, ← hθp, ← hθq_exp, h])
  have hp_eq : r₀ • (Circle.exp θp : ℂ) = p := hθp ▸ hup_eq
  have hq_eq : r₀ • (Circle.exp θq : ℂ) = q := hθq_exp ▸ huq_eq
  have hp2_eq : r₀ • (Circle.exp (θp + 2 * π) : ℂ) = p := by
    rw [Circle.exp_add_two_pi]; exact hp_eq
  let γ₁ : Path p q := (circArcPath r₀ θp θq).cast hp_eq.symm hq_eq.symm
  let γ₂ : Path p q := (circArcPath r₀ (θp + 2 * π) θq).cast hp2_eq.symm hq_eq.symm
  have hγ₁_inj : Function.Injective γ₁ :=
    circArcPath_injective hr₀ hθpq_lt.ne (by rw [abs_of_pos (by linarith)]; linarith)
  have hγ₂_inj : Function.Injective γ₂ :=
    circArcPath_injective hr₀ (by linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  have hγ₁_norm : ∀ t : I, ‖γ₁ t‖ = r₀ := fun t ↦ by
    change ‖circArcPath r₀ θp θq t‖ = r₀
    rw [circArcPath_apply, norm_smul, Real.norm_of_nonneg hr₀.le, Circle.norm_coe, mul_one]
  have hγ₂_norm : ∀ t : I, ‖γ₂ t‖ = r₀ := fun t ↦ by
    change ‖circArcPath r₀ (θp + 2 * π) θq t‖ = r₀
    rw [circArcPath_apply, norm_smul, Real.norm_of_nonneg hr₀.le, Circle.norm_coe, mul_one]
  have hγ_inter : ∀ (δ : Path p q), (∀ t : I, ‖δ t‖ = r₀) →
      Set.range γ_α ∩ Set.range δ = {p, q} := fun δ hδn ↦ by
    ext z; simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      by_cases hs0 : s = 0
      · exact Or.inl (by rw [hs0, γ_α.source])
      · by_cases hs1 : s = 1
        · exact Or.inr (by rw [hs1, γ_α.target])
        · linarith [(hγ_int s hs0 hs1).1, ht ▸ hδn t]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, γ_α.source⟩, ⟨0, δ.source⟩⟩
      · exact ⟨⟨1, γ_α.target⟩, ⟨1, δ.target⟩⟩
  have hα_ne0 : ∀ t : I, γ_α t ≠ 0 := fun t ↦ by
    by_cases h0 : t = 0
    · rw [h0, γ_α.source]; exact hp0
    · by_cases h1 : t = 1
      · rw [h1, γ_α.target]; exact hq0
      · exact norm_pos_iff.mp (hr₀.trans (hγ_int t h0 h1).1)
  have hloop_simple : ∀ (δ : Path p q), Function.Injective δ →
      Set.range γ_α ∩ Set.range δ = {p, q} →
      ∀ ⦃s t : I⦄, (γ_α.trans δ.symm) s = (γ_α.trans δ.symm) t →
        s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro δ hδ_inj hmeet s t hst
    have hsplit : ∀ {a b : I}, (a : ℝ) ≤ 1 / 2 → 1 / 2 ≤ (b : ℝ) →
        (γ_α.trans δ.symm) a = (γ_α.trans δ.symm) b → a = b ∨ (a = 0 ∧ b = 1) := by
      intro a b ha hb hab
      rw [Path.trans_apply] at hab; simp only [ha, ↓reduceDIte] at hab
      by_cases hb_eq : (b : ℝ) = 1 / 2
      · rw [Path.trans_apply] at hab; simp only [hb_eq.le, ↓reduceDIte] at hab
        exact Or.inl (Subtype.ext (by
          have := congrArg Subtype.val (hγ_inj hab); dsimp at this; linarith))
      · have hb' : ¬ (b : ℝ) ≤ 1 / 2 := not_le.mpr (lt_of_le_of_ne hb (Ne.symm hb_eq))
        rw [Path.trans_apply] at hab; simp only [hb', ↓reduceDIte] at hab
        have hmem : γ_α ⟨2 * (a : ℝ), ⟨by linarith [a.2.1], by linarith⟩⟩ ∈
            ({p, q} : Set ℂ) := by
          rw [← hmeet]
          exact ⟨⟨⟨2 * (a : ℝ), ⟨by linarith [a.2.1], by linarith⟩⟩, rfl⟩,
            ⟨unitInterval.symm ⟨2 * (b : ℝ) - 1,
              ⟨by linarith, by linarith [b.2.2]⟩⟩, hab.symm⟩⟩
        rcases hmem with hEqp | hEqq
        · exact Or.inr
            ⟨Subtype.ext (by
              have := congrArg Subtype.val (hγ_inj (hEqp.trans γ_α.source.symm))
              dsimp at this; change (a : ℝ) = 0; linarith),
             Subtype.ext (by
              have := congrArg Subtype.val (hδ_inj (hab.symm.trans (hEqp.trans δ.source.symm)))
              dsimp [unitInterval.symm] at this; change (b : ℝ) = 1; linarith)⟩
        · exact Or.inl (Subtype.ext <| by
            have h1 := congrArg Subtype.val (hγ_inj (hEqq.trans γ_α.target.symm))
            have h2 := congrArg Subtype.val (hδ_inj (hab.symm.trans (hEqq.trans δ.target.symm)))
            dsimp [unitInterval.symm] at h1 h2; linarith)
    rcases le_total (s : ℝ) (1 / 2) with hs | hs <;>
      rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · left; rw [Path.trans_apply, Path.trans_apply] at hst
      simp only [hs, ht, ↓reduceDIte] at hst
      exact Subtype.ext (by have := congrArg Subtype.val (hγ_inj hst); dsimp at this; linarith)
    · rcases hsplit hs ht hst with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hsplit ht hs hst.symm with h | ⟨ht0, hs1⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨hs1, ht0⟩)
    · left
      by_cases hs_eq : (s : ℝ) = 1 / 2
      · rcases hsplit hs_eq.le ht hst with h | ⟨hs0, _⟩
        · exact h
        · exfalso; rw [hs0] at hs_eq; norm_num at hs_eq
      · by_cases ht_eq : (t : ℝ) = 1 / 2
        · rcases hsplit ht_eq.le hs hst.symm with h | ⟨ht0, _⟩
          · exact h.symm
          · exfalso; rw [ht0] at ht_eq; norm_num at ht_eq
        · have hs' : ¬ (s : ℝ) ≤ 1 / 2 := not_le.mpr (lt_of_le_of_ne hs (Ne.symm hs_eq))
          have ht' : ¬ (t : ℝ) ≤ 1 / 2 := not_le.mpr (lt_of_le_of_ne ht (Ne.symm ht_eq))
          rw [Path.trans_apply, Path.trans_apply] at hst
          simp only [hs', ht', ↓reduceDIte] at hst
          exact Subtype.ext (by
            have := congrArg Subtype.val (hδ_inj hst); dsimp [unitInterval.symm] at this; linarith)
  have hL_ne0 : ∀ (δ : Path p q), (∀ t : I, ‖δ t‖ = r₀) →
      ∀ t : I, (γ_α.trans δ.symm) t ≠ 0 := fun δ hδn t ↦ by
    rw [Path.trans_apply]; split_ifs
    · exact hα_ne0 _
    · exact norm_pos_iff.mp (by rw [Path.symm_apply]; exact hr₀.trans_eq (hδn _).symm)
  let u_α : Path up uq :=
    { toFun := fun t ↦
        ⟨γ_α t / (‖γ_α t‖ : ℂ), norm_div_norm_mem_unitSphere (hα_ne0 t)⟩
      continuous_toFun :=
        (γ_α.continuous.div
          (Complex.continuous_ofReal.comp (continuous_norm.comp γ_α.continuous))
          fun t ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hα_ne0 t))).subtype_mk _
      source' := Subtype.ext (by simp [up, γ_α.source, hp])
      target' := Subtype.ext (by simp [uq, γ_α.target, hq]) }
  let u₁ : Path up uq :=
    { toFun := fun t ↦ Circle.exp ((1 - (t : ℝ)) * θp + (t : ℝ) * θq)
      continuous_toFun := by fun_prop
      source' := by simp [hθp]
      target' := by simp [hθq_exp] }
  let u₂ : Path up uq :=
    { toFun := fun t ↦ Circle.exp ((1 - (t : ℝ)) * (θp + 2 * π) + (t : ℝ) * θq)
      continuous_toFun := by fun_prop
      source' := by simp [hθp]
      target' := by simp [hθq_exp] }
  have hdeg_arc : ∀ (θa : ℝ) (ha : r₀ • (Circle.exp θa : ℂ) = p)
      (ua : Path up uq)
      (hua : ∀ t : I, ua t = Circle.exp ((1 - (t : ℝ)) * θa + (t : ℝ) * θq))
      (hn : ∀ t : I, ‖((circArcPath r₀ θa θq).cast ha.symm hq_eq.symm) t‖ = r₀),
      Circle.degree (radialLoop
        (γ_α.trans ((circArcPath r₀ θa θq).cast ha.symm hq_eq.symm).symm) (hL_ne0 _ hn)) =
        Circle.degree (u_α.trans ua.symm) := by
    intro θa ha ua hua hn
    refine Circle.degree_congr _ _ fun t ↦ Subtype.ext ?_
    refine (coe_radialLoop_apply _ _ t).trans ?_
    rw [Path.trans_apply, Path.trans_apply]; split_ifs
    · rfl
    · simp only [Path.symm_apply]
      have hne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
      change circArcPath r₀ θa θq _ / (‖circArcPath r₀ θa θq _‖ : ℂ) = (ua _ : ℂ)
      rw [circArcPath_apply, hua, norm_smul, Real.norm_of_nonneg hr₀.le, Circle.norm_coe,
        mul_one, Complex.real_smul, mul_div_cancel_left₀ _ hne]
  have hdeg1_eq := hdeg_arc θp hp_eq u₁ (fun _ ↦ rfl) hγ₁_norm
  have hdeg2_eq := hdeg_arc (θp + 2 * π) hp2_eq u₂ (fun _ ↦ rfl) hγ₂_norm
  have hdiff_deg :
      Circle.degree (u_α.trans u₂.symm) - Circle.degree (u_α.trans u₁.symm) = 1 := by
    have hang1 : Circle.angleChange u₁ = θq - θp := by
      rw [Circle.angleChange_eq_sub u₁
        (θ := fun t : I ↦ (1 - (t : ℝ)) * θp + (t : ℝ) * θq)
        (by fun_prop) (fun _ ↦ rfl)]; simp
    have hang2 : Circle.angleChange u₂ = θq - (θp + 2 * π) := by
      rw [Circle.angleChange_eq_sub u₂
        (θ := fun t : I ↦ (1 - (t : ℝ)) * (θp + 2 * π) + (t : ℝ) * θq)
        (by fun_prop) (fun _ ↦ rfl)]; simp
    have h1 : (Circle.degree (u_α.trans u₁.symm) : ℝ) * (2 * π) =
        Circle.angleChange u_α - (θq - θp) := by
      rw [← Circle.angleChange_eq_degree_mul, Circle.angleChange_trans, Circle.angleChange_symm,
        hang1]; ring
    have h2 : (Circle.degree (u_α.trans u₂.symm) : ℝ) * (2 * π) =
        Circle.angleChange u_α - (θq - (θp + 2 * π)) := by
      rw [← Circle.angleChange_eq_degree_mul, Circle.angleChange_trans, Circle.angleChange_symm,
        hang2]; ring
    exact_mod_cast mul_right_cancel₀ hpi.ne' (show ((Circle.degree (u_α.trans u₂.symm) -
      Circle.degree (u_α.trans u₁.symm) : ℤ) : ℝ) * (2 * π) = (1 : ℝ) * (2 * π) by
        push_cast; linarith)
  have htri1 := radialLoop_degree_trichotomy (γ_α.trans γ₁.symm)
    (hloop_simple γ₁ hγ₁_inj (hγ_inter γ₁ hγ₁_norm)) (hL_ne0 γ₁ hγ₁_norm)
  have htri2 := radialLoop_degree_trichotomy (γ_α.trans γ₂.symm)
    (hloop_simple γ₂ hγ₂_inj (hγ_inter γ₂ hγ₂_norm)) (hL_ne0 γ₂ hγ₂_norm)
  have hchoice :
      Circle.degree (u_α.trans u₁.symm) = 0 ∨ Circle.degree (u_α.trans u₂.symm) = 0 := by
    have h1 := hdeg1_eq ▸ htri1.1
    have h2 := hdeg2_eq ▸ htri2.1
    rcases h1 with a | a | a <;> rcases h2 with b | b | b <;> omega
  rcases hchoice with h1 | h2
  · refine ⟨θp, θq, hθpq_lt, hθq_lt, Or.inl ⟨hp_eq.symm, hq_eq.symm⟩, ?_⟩
    rw [← circArcPath_range hθpq_lt]
    change (0 : ℂ) ∉ jordanInside (Set.range γ_α ∪ Set.range γ₁)
    rw [← Path.symm_range (γ := γ₁), ← Path.trans_range]
    exact htri1.2.mpr (hdeg1_eq.trans h1)
  · have hγ₂_rng : Set.range γ₂ =
        (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc θq (θp + 2 * π) := by
      have hsym : Set.range (circArcPath r₀ (θp + 2 * π) θq) =
          Set.range (circArcPath r₀ θq (θp + 2 * π)) := by
        ext z; simp only [mem_range]
        refine ⟨fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, ?_⟩,
          fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, ?_⟩⟩
        · rw [circArcPath_apply]; rw [circArcPath_apply] at ht
          rw [show (1 - (unitInterval.symm t : ℝ)) * θq +
              (unitInterval.symm t : ℝ) * (θp + 2 * π) =
              (1 - (t : ℝ)) * (θp + 2 * π) + (t : ℝ) * θq by
            simp [unitInterval.symm]; ring]
          exact ht
        · rw [circArcPath_apply]; rw [circArcPath_apply] at ht
          rw [show (1 - (unitInterval.symm t : ℝ)) * (θp + 2 * π) +
              (unitInterval.symm t : ℝ) * θq =
              (1 - (t : ℝ)) * θq + (t : ℝ) * (θp + 2 * π) by
            simp [unitInterval.symm]; ring]
          exact ht
      exact hsym.trans (circArcPath_range hθq_lt)
    refine ⟨θq, θp + 2 * π, hθq_lt, by linarith, Or.inr ⟨hp2_eq.symm, hq_eq.symm⟩, ?_⟩
    rw [← hγ₂_rng, ← Path.symm_range (γ := γ₂), ← Path.trans_range]
    exact htri2.2.mpr (hdeg2_eq.trans h2)

end ThetaGraph

/-! ### Section 2: Extended Bigon Filled-Hull Lemma -/

section ExtendedBigon

private lemma injective_path_trans {x y z : ℂ} {p : Path x y} {q : Path y z}
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hinter : Set.range p ∩ Set.range q = {y}) : Function.Injective (p.trans q) := by
  intro s t hst
  have hcross : ∀ {a b : I}, (a : ℝ) ≤ 1 / 2 → ¬ (b : ℝ) ≤ 1 / 2 →
      (p.trans q) a = (p.trans q) b → False := by
    intro a b ha hb hab
    rw [Path.trans_apply, Path.trans_apply] at hab
    simp only [ha, hb, ↓reduceDIte] at hab
    have hy : q ⟨2 * (b : ℝ) - 1,
        ⟨by linarith [not_le.mp hb], by linarith [b.2.2]⟩⟩ = y := by
      have hm : q ⟨2 * (b : ℝ) - 1,
          ⟨by linarith [not_le.mp hb], by linarith [b.2.2]⟩⟩ ∈ ({y} : Set ℂ) := by
        rw [← hinter]
        exact ⟨⟨⟨2 * (a : ℝ), ⟨by linarith [a.2.1], by linarith⟩⟩, hab⟩,
          ⟨⟨2 * (b : ℝ) - 1,
            ⟨by linarith [not_le.mp hb], by linarith [b.2.2]⟩⟩, rfl⟩⟩
      exact mem_singleton_iff.mp hm
    have hb0 := congrArg Subtype.val (hq (hy.trans q.source.symm))
    dsimp at hb0; linarith
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [Path.trans_apply, Path.trans_apply] at hst
    simp only [hs, ht, ↓reduceDIte] at hst
    exact Subtype.ext (by have := congrArg Subtype.val (hp hst); dsimp at this; linarith)
  · exact (hcross hs ht hst).elim
  · exact (hcross ht hs hst.symm).elim
  · rw [Path.trans_apply, Path.trans_apply] at hst
    simp only [hs, ht, ↓reduceDIte] at hst
    exact Subtype.ext (by have := congrArg Subtype.val (hq hst); dsimp at this; linarith)

/-- Radial straight-line path at angle `θ` from radius `rA` to radius `rB`. -/
private def radSegPath (rA rB θ : ℝ) :
    Path (rA • (Circle.exp θ : ℂ)) (rB • (Circle.exp θ : ℂ)) where
  toFun t := ((1 - (t : ℝ)) * rA + (t : ℝ) * rB) • (Circle.exp θ : ℂ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma radSegPath_injective {rA rB θ : ℝ} (hne : rA ≠ rB) :
    Function.Injective (radSegPath rA rB θ) := by
  intro s t hst
  have h1 : ((1 - (s : ℝ)) * rA + (s : ℝ) * rB : ℝ) =
      (1 - (t : ℝ)) * rA + (t : ℝ) * rB := by
    have hu : (Circle.exp θ : ℂ) ≠ 0 := by
      intro h; have := Circle.norm_coe (Circle.exp θ); rw [h, norm_zero] at this; norm_num at this
    change ((1 - (s : ℝ)) * rA + (s : ℝ) * rB) • (Circle.exp θ : ℂ) =
      ((1 - (t : ℝ)) * rA + (t : ℝ) * rB) • (Circle.exp θ : ℂ) at hst
    exact Complex.ofReal_injective (mul_right_cancel₀ hu (by simpa [Complex.real_smul] using hst))
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hne.symm) (by linarith))

private lemma radSegPath_range_le {rA rB θ : ℝ} (hle : rA < rB) :
    Set.range (radSegPath rA rB θ) =
      (fun r : ℝ ↦ r • (Circle.exp θ : ℂ)) '' Icc rA rB := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(1 - (t : ℝ)) * rA + (t : ℝ) * rB,
      ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    let t : ℝ := (r - rA) / (rB - rA)
    refine ⟨⟨t, div_nonneg (by linarith [hr.1]) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [hr.2])⟩, ?_⟩
    have hlin : (1 - t) * rA + t * rB = r := by dsimp [t]; field_simp; ring
    change ((1 - t) * rA + t * rB) • (Circle.exp θ : ℂ) = r • (Circle.exp θ : ℂ)
    rw [hlin]

private lemma radSegPath_range_gt {rA rB θ : ℝ} (hgt : rB < rA) :
    Set.range (radSegPath rA rB θ) =
      (fun r : ℝ ↦ r • (Circle.exp θ : ℂ)) '' Icc rB rA := by
  have hsym : Set.range (radSegPath rA rB θ) = Set.range (radSegPath rB rA θ) := by
    ext z; simp only [mem_range]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, ?_⟩,
      fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, ?_⟩⟩
    · change ((1 - (1 - (t : ℝ))) * rB + (1 - (t : ℝ)) * rA) • (Circle.exp θ : ℂ) = z
      rw [show (1 - (1 - (t : ℝ))) * rB + (1 - (t : ℝ)) * rA =
        (1 - (t : ℝ)) * rA + (t : ℝ) * rB by ring]; exact ht
    · change ((1 - (1 - (t : ℝ))) * rA + (1 - (t : ℝ)) * rB) • (Circle.exp θ : ℂ) = z
      rw [show (1 - (1 - (t : ℝ))) * rA + (1 - (t : ℝ)) * rB =
        (1 - (t : ℝ)) * rB + (t : ℝ) * rA by ring]; exact ht
  exact hsym.trans (radSegPath_range_le hgt)

/-- **Extended bigon filled-hull bound**: extending a bottom return bigon `(α, β)` through
the radial collar `[r_lo, r₀] × [a, b]` produces a Jordan curve `α_ext ∪ β_ext` whose filled
hull is contained in `filledHull (α ∪ β) ∪ C_collar`. -/
theorem filledHull_ext_subset_union_collar {r_lo r₀ r₁ a b : ℝ}
    (hr_lo : 0 < r_lo) (hr_lo₀ : r_lo < r₀) (hr₀₁ : r₀ < r₁)
    (hab : a < b) (hba : b < a + 2 * π)
    (γ_α : Path (r₀ • (Circle.exp a : ℂ)) (r₀ • (Circle.exp b : ℂ)))
    (hγ_inj : Function.Injective γ_α)
    (hγ_int : ∀ t : I, t ≠ 0 → t ≠ 1 → r₀ < ‖γ_α t‖ ∧ ‖γ_α t‖ < r₁)
    (hJ : IsJordanCurve
      (Set.range γ_α ∪ (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b))
    (hfill_sub :
      filledHull
          (Set.range γ_α ∪ (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b) ⊆
        {z : ℂ | r₀ ≤ ‖z‖ ∧ ‖z‖ < r₁}) :
    let leg_p : Set ℂ := (fun r : ℝ ↦ r • (Circle.exp a : ℂ)) '' Icc r_lo r₀
    let leg_q : Set ℂ := (fun r : ℝ ↦ r • (Circle.exp b : ℂ)) '' Icc r_lo r₀
    let α_ext : Set ℂ := leg_p ∪ Set.range γ_α ∪ leg_q
    let β_ext : Set ℂ := (fun θ : ℝ ↦ r_lo • (Circle.exp θ : ℂ)) '' Icc a b
    let C_collar : Set ℂ :=
      {z : ℂ | r_lo ≤ ‖z‖ ∧ ‖z‖ ≤ r₀ ∧
        ∃ θ ∈ Icc a b, z = ‖z‖ • (Circle.exp θ : ℂ)}
    r_lo • (Circle.exp a : ℂ) ≠ r_lo • (Circle.exp b : ℂ) ∧
    α_ext ∩ β_ext = {r_lo • (Circle.exp a : ℂ), r_lo • (Circle.exp b : ℂ)} ∧
    IsClosed α_ext ∧ IsClosed β_ext ∧ IsConnected α_ext ∧ IsConnected β_ext ∧
    IsJordanCurve (α_ext ∪ β_ext) ∧
    filledHull (α_ext ∪ β_ext) ⊆
      filledHull (Set.range γ_α ∪
        (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b) ∪ C_collar := by
  intro leg_p leg_q α_ext β_ext C_collar
  let β : Set ℂ := (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b
  have hr₀ : 0 < r₀ := hr_lo.trans hr_lo₀
  have hexp_ne : Circle.exp a ≠ Circle.exp b := fun h ↦ by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h
    have hpi : 0 < 2 * π := by positivity
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · simp at hk; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  have hpq' : r_lo • (Circle.exp a : ℂ) ≠ r_lo • (Circle.exp b : ℂ) := fun h ↦
    hexp_ne (Subtype.ext (smul_right_injective ℂ hr_lo.ne' h))
  have hnorm_rad : ∀ (r θ : ℝ), 0 ≤ r → ‖r • (Circle.exp θ : ℂ)‖ = r :=
    fun r θ hr ↦ by rw [norm_smul, Real.norm_of_nonneg hr, Circle.norm_coe, mul_one]
  have hγ_ge : ∀ t : I, r₀ ≤ ‖γ_α t‖ := fun t ↦ by
    by_cases h0 : t = 0
    · rw [h0, γ_α.source, hnorm_rad r₀ a hr₀.le]
    · by_cases h1 : t = 1
      · rw [h1, γ_α.target, hnorm_rad r₀ b hr₀.le]
      · exact (hγ_int t h0 h1).1.le
  have hlp_α : leg_p ∩ Set.range γ_α = {r₀ • (Circle.exp a : ℂ)} := by
    ext z; simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, ⟨t, ht⟩⟩
      have hreq : r = r₀ := le_antisymm hr.2 (by
        have h1 := hγ_ge t; rw [ht, hnorm_rad r a (hr_lo.le.trans hr.1)] at h1; exact h1)
      rw [hreq]
    · rintro rfl; exact ⟨⟨r₀, ⟨hr_lo₀.le, le_rfl⟩, rfl⟩, ⟨0, γ_α.source⟩⟩
  have hα_lq : Set.range γ_α ∩ leg_q = {r₀ • (Circle.exp b : ℂ)} := by
    ext z; simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, ht⟩, ⟨r, hr, rfl⟩⟩
      have hreq : r = r₀ := le_antisymm hr.2 (by
        have h1 := hγ_ge t; rw [ht, hnorm_rad r b (hr_lo.le.trans hr.1)] at h1; exact h1)
      rw [hreq]
    · rintro rfl; exact ⟨⟨1, γ_α.target⟩, ⟨r₀, ⟨hr_lo₀.le, le_rfl⟩, rfl⟩⟩
  have hlp_lq : Disjoint leg_p leg_q := by
    rw [Set.disjoint_left]; rintro _ ⟨r₁', hr₁', rfl⟩ ⟨r₂', hr₂', heq⟩
    have hr_eq : r₁' = r₂' := by
      have := congrArg norm heq
      rw [hnorm_rad r₁' a (hr_lo.le.trans hr₁'.1),
        hnorm_rad r₂' b (hr_lo.le.trans hr₂'.1)] at this
      exact this.symm
    subst hr_eq
    exact hexp_ne (Subtype.ext (smul_right_injective ℂ (hr_lo.trans_le hr₁'.1).ne' heq.symm))
  let γ_ext : Path (r_lo • (Circle.exp a : ℂ)) (r_lo • (Circle.exp b : ℂ)) :=
    (radSegPath r_lo r₀ a).trans (γ_α.trans (radSegPath r₀ r_lo b))
  have hγ_ext_rng : Set.range γ_ext = α_ext := by
    rw [Path.trans_range, Path.trans_range, radSegPath_range_le hr_lo₀,
      radSegPath_range_gt hr_lo₀, ← union_assoc]
  have hγ_ext_inj : Function.Injective γ_ext := by
    have h2 : Function.Injective (γ_α.trans (radSegPath r₀ r_lo b)) :=
      injective_path_trans hγ_inj (radSegPath_injective hr_lo₀.ne')
        (by rw [radSegPath_range_gt hr_lo₀]; exact hα_lq)
    refine injective_path_trans (radSegPath_injective hr_lo₀.ne) h2 ?_
    rw [radSegPath_range_le hr_lo₀, Path.trans_range, radSegPath_range_gt hr_lo₀,
      inter_union_distrib_left, hlp_α, Set.disjoint_iff_inter_eq_empty.mp hlp_lq, union_empty]
  let γ_β' : Path (r_lo • (Circle.exp a : ℂ)) (r_lo • (Circle.exp b : ℂ)) :=
    circArcPath r_lo a b
  have hγ_β'_inj : Function.Injective γ_β' :=
    circArcPath_injective hr_lo hab.ne (by rw [abs_of_pos (by linarith)]; linarith)
  have hγ_β'_rng : Set.range γ_β' = β_ext := circArcPath_range hab
  have hinter :
      α_ext ∩ β_ext = {r_lo • (Circle.exp a : ℂ), r_lo • (Circle.exp b : ℂ)} := by
    ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hzα, ⟨θ, -, rfl⟩⟩
      rcases hzα with (⟨r, hr, heq⟩ | ⟨t, ht⟩) | ⟨r, hr, heq⟩
      · have hr_eq : r = r_lo := by
          have := congrArg norm heq
          rwa [hnorm_rad r a (hr_lo.le.trans hr.1), hnorm_rad r_lo θ hr_lo.le] at this
        left; rw [← heq, hr_eq]
      · exfalso
        have h1 := hγ_ge t; rw [ht, hnorm_rad r_lo θ hr_lo.le] at h1; linarith
      · have hr_eq : r = r_lo := by
          have := congrArg norm heq
          rwa [hnorm_rad r b (hr_lo.le.trans hr.1), hnorm_rad r_lo θ hr_lo.le] at this
        right; rw [← heq, hr_eq]
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inl ⟨r_lo, ⟨le_rfl, hr_lo₀.le⟩, rfl⟩),
          ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩⟩
      · exact ⟨Or.inr ⟨r_lo, ⟨le_rfl, hr_lo₀.le⟩, rfl⟩,
          ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩⟩
  have hJ_ext : IsJordanCurve (α_ext ∪ β_ext) := by
    rw [← hγ_ext_rng, ← hγ_β'_rng]
    exact isJordanCurve_range_union_range_of_inter_eq_pair hγ_ext_inj hγ_β'_inj
      (by rwa [hγ_ext_rng, hγ_β'_rng])
  let E : Set ℂ := (filledHull (Set.range γ_α ∪ β) ∪ C_collar)ᶜ
  have h0E : (0 : ℂ) ∈ E := by
    rintro (hF | hC)
    · have := (hfill_sub hF).1; rw [norm_zero] at this; linarith
    · have := hC.1; rw [norm_zero] at this; linarith
  have hrad_in_E :
      ∀ w : ℂ, w ∈ E → ‖w‖ ≤ r₀ → ∀ t : I, ((t : ℝ) • w) ∈ E := by
    intro w hwE hwn t
    by_cases ht1 : (t : ℝ) = 1
    · rwa [ht1, one_smul]
    · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
      rintro (hF | hC)
      · have h1 := (hfill_sub hF).1
        rw [norm_smul, Real.norm_of_nonneg t.2.1] at h1
        nlinarith [t.2.1]
      · have htw_norm : ‖(t : ℝ) • w‖ = (t : ℝ) * ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg t.2.1]
        have ht_pos : 0 < (t : ℝ) := by
          by_contra hle; push Not at hle
          have ht0 : (t : ℝ) = 0 := le_antisymm hle t.2.1
          have h0_le : r_lo ≤ ‖(t : ℝ) • w‖ := hC.1
          rw [ht0, zero_smul, norm_zero] at h0_le; linarith
        have hw_ge : r_lo ≤ ‖w‖ := by
          have : (t : ℝ) * ‖w‖ ≤ ‖w‖ := by nlinarith [norm_nonneg w]
          linarith [hC.1]
        obtain ⟨θ, hθ, hθeq⟩ := hC.2.2
        have hweq : w = ‖w‖ • (Circle.exp θ : ℂ) := by
          have h1 : (t : ℝ) • w = (t : ℝ) • (‖w‖ • (Circle.exp θ : ℂ)) := by
            rw [hθeq, htw_norm, mul_smul]
          exact smul_right_injective ℂ ht_pos.ne' h1
        exact hwE (Or.inr ⟨hw_ge, hwn, θ, hθ, hweq⟩)
  have hE_conn : IsPreconnected E := by
    refine (IsPathConnected.isConnected ⟨0, h0E, fun z hzE ↦ ?_⟩).isPreconnected
    by_cases hzn : ‖z‖ ≤ r₀
    · refine ⟨{ toFun := fun t ↦ (t : ℝ) • z
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp }, fun t ↦ hrad_in_E z hzE hzn t⟩
    · push Not at hzn
      have hz_out : z ∈ jordanOutside (Set.range γ_α ∪ β) :=
        mem_jordanOutside_iff.mpr fun h ↦ hzE (Or.inl h)
      have h0_out : (0 : ℂ) ∈ jordanOutside (Set.range γ_α ∪ β) :=
        mem_jordanOutside_iff.mpr fun h ↦ h0E (Or.inl h)
      obtain ⟨γ, hγ_out⟩ := hJ.isPathConnected_jordanOutside.joinedIn z hz_out 0 h0_out
      let S : Set I := {t : I | ‖γ t‖ ≤ r₀}
      have hS_comp : IsCompact S := isCompact_univ.of_isClosed_subset
        (isClosed_le (continuous_norm.comp γ.continuous) continuous_const) (subset_univ _)
      have hS_ne : S.Nonempty :=
        ⟨1, by change ‖γ 1‖ ≤ r₀; rw [γ.target, norm_zero]; exact hr₀.le⟩
      obtain ⟨t₁, ht₁S, ht₁_min⟩ :=
        hS_comp.exists_isMinOn hS_ne continuous_id.continuousOn
      have ht₁_pos : 0 < (t₁ : ℝ) := lt_of_le_of_ne t₁.2.1 fun h0 ↦ by
        have ht₁0 : t₁ = 0 := Subtype.ext h0.symm
        have : ‖γ 0‖ ≤ r₀ := ht₁0 ▸ ht₁S
        rw [γ.source] at this; linarith
      have ht₁_norm : ‖γ t₁‖ = r₀ := by
        refine le_antisymm ht₁S (not_lt.mp fun hlt ↦ ?_)
        have hopen : IsOpen {t : I | ‖γ t‖ < r₀} :=
          isOpen_lt (continuous_norm.comp γ.continuous) continuous_const
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen t₁ hlt
        let t' : I := ⟨max 0 ((t₁ : ℝ) - δ / 2), le_max_left _ _,
          max_le zero_le_one (by linarith [t₁.2.2])⟩
        have ht'_lt : t' < t₁ := by
          change max 0 ((t₁ : ℝ) - δ / 2) < (t₁ : ℝ)
          exact max_lt ht₁_pos (by linarith)
        have ht'_ball : t' ∈ Metric.ball t₁ δ := by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
          have hge : (t₁ : ℝ) - δ / 2 ≤ (t' : ℝ) := le_max_right _ _
          have hle : (t' : ℝ) < (t₁ : ℝ) := ht'_lt
          constructor <;> linarith
        have ht'_S : t' ∈ S := by
          change ‖γ t'‖ ≤ r₀; exact le_of_lt (hδ_sub ht'_ball)
        exact not_lt.mpr (ht₁_min ht'_S) ht'_lt
      have hγt₁_E : γ t₁ ∈ E := by
        rintro (hF | hC)
        · exact (mem_jordanOutside_iff.mp (hγ_out t₁)) hF
        · obtain ⟨θ, hθ, hθeq⟩ := hC.2.2
          rw [ht₁_norm] at hθeq
          exact (mem_jordanOutside_iff.mp (hγ_out t₁))
            (subset_filledHull (Or.inr ⟨θ, hθ, hθeq.symm⟩))
      let p1 : Path 0 (γ t₁) :=
        { toFun := fun t ↦ (t : ℝ) • γ t₁
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      let p2 : Path (γ t₁) z :=
        { toFun := fun t ↦ γ ⟨(1 - (t : ℝ)) * (t₁ : ℝ),
            by nlinarith [t.2.1, t.2.2, t₁.2.1],
            by nlinarith [t.2.1, t.2.2, t₁.2.1, t₁.2.2]⟩
          continuous_toFun := γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
          source' := by simp
          target' := by simp [γ.source] }
      refine ⟨p1.trans p2, fun t ↦ ?_⟩
      rw [Path.trans_apply]; split_ifs with h
      · exact hrad_in_E (γ t₁) hγt₁_E ht₁_norm.le _
      · let s : I := ⟨(1 - (2 * (t : ℝ) - 1)) * (t₁ : ℝ),
          by nlinarith [t.2.1, t.2.2, t₁.2.1, not_le.mp h],
          by nlinarith [t.2.1, t.2.2, t₁.2.1, t₁.2.2, not_le.mp h]⟩
        change γ s ∈ E
        by_cases hs1 : s = t₁
        · rw [hs1]; exact hγt₁_E
        · have hs_lt : s < t₁ := lt_of_le_of_ne
            (by change (1 - (2 * (t : ℝ) - 1)) * (t₁ : ℝ) ≤ (t₁ : ℝ)
                nlinarith [t₁.2.1, not_le.mp h]) hs1
          have hsn : r₀ < ‖γ s‖ := not_le.mp fun hS ↦ not_lt.mpr (ht₁_min hS) hs_lt
          rintro (hF | hC)
          · exact (mem_jordanOutside_iff.mp (hγ_out s)) hF
          · linarith [hC.2.1]
  have hE_disj : Disjoint E (α_ext ∪ β_ext) := by
    rw [Set.disjoint_left]; intro z hzE hzm
    apply hzE
    rcases hzm with ((⟨r, hr, rfl⟩ | hzα) | ⟨r, hr, rfl⟩) | ⟨θ, hθ, rfl⟩
    · refine Or.inr ⟨?_, ?_, a, ⟨le_rfl, hab.le⟩, ?_⟩
      · rw [hnorm_rad r a (hr_lo.le.trans hr.1)]; exact hr.1
      · rw [hnorm_rad r a (hr_lo.le.trans hr.1)]; exact hr.2
      · rw [hnorm_rad r a (hr_lo.le.trans hr.1)]
    · exact Or.inl (subset_filledHull (Or.inl hzα))
    · refine Or.inr ⟨?_, ?_, b, ⟨hab.le, le_rfl⟩, ?_⟩
      · rw [hnorm_rad r b (hr_lo.le.trans hr.1)]; exact hr.1
      · rw [hnorm_rad r b (hr_lo.le.trans hr.1)]; exact hr.2
      · rw [hnorm_rad r b (hr_lo.le.trans hr.1)]
    · refine Or.inr ⟨?_, ?_, θ, hθ, ?_⟩
      · rw [hnorm_rad r_lo θ hr_lo.le]
      · rw [hnorm_rad r_lo θ hr_lo.le]; exact hr_lo₀.le
      · rw [hnorm_rad r_lo θ hr_lo.le]
  have hE_out : E ⊆ jordanOutside (α_ext ∪ β_ext) := by
    rcases hJ_ext.subset_jordanInside_or_jordanOutside hE_conn hE_disj with hin | hout
    · exfalso
      obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le.mp hJ_ext.isBounded_jordanInside)
      let w : ℂ := ((max (r₁ + 1) (|R| + 1) : ℝ) : ℂ)
      have hw_norm : ‖w‖ = max (r₁ + 1) (|R| + 1) := by
        simp only [w, Complex.norm_real, Real.norm_eq_abs]
        exact abs_of_pos (lt_of_lt_of_le (by positivity) (le_max_right _ _))
      have hwE : w ∈ E := by
        rintro (hF | hC)
        · have := (hfill_sub hF).2
          linarith [le_max_left (r₁ + 1) (|R| + 1)]
        · linarith [hC.2.1, le_max_left (r₁ + 1) (|R| + 1)]
      have hle := hR w (hin hwE)
      linarith [le_abs_self R, le_max_right (r₁ + 1) (|R| + 1)]
    · exact hout
  refine ⟨hpq', hinter,
    hγ_ext_rng ▸ (isCompact_range γ_ext.continuous).isClosed,
    hγ_β'_rng ▸ (isCompact_range γ_β'.continuous).isClosed,
    hγ_ext_rng ▸ isConnected_range γ_ext.continuous,
    hγ_β'_rng ▸ isConnected_range γ_β'.continuous,
    hJ_ext, fun z hzF ↦ ?_⟩
  by_contra hnot
  exact (mem_jordanOutside_iff.mp (hE_out hnot)) hzF

end ExtendedBigon

/-! ### Section 3: Local Collar and Circle-Arc Helpers -/

section CollarAndArcs

/-- Transport of a `Circle` parametrization and its coordinate winding degrees across an ambient
isotopy on `Circle × Circle`. -/
theorem exists_homeo_circleDegree_of_ambientIsotopic {C C' : Set (Circle × Circle)}
    (hIso : IsAmbientlyIsotopicSet C C') (e : Circle ≃ₜ C) :
    ∃ e' : Circle ≃ₜ C',
      (⟨fun u ↦ (e' u).1.1,
        continuous_fst.comp (continuous_subtype_val.comp e'.continuous)⟩ :
        C(Circle, Circle)).circleDegree =
      (⟨fun u ↦ (e u).1.1,
        continuous_fst.comp (continuous_subtype_val.comp e.continuous)⟩ :
        C(Circle, Circle)).circleDegree ∧
      (⟨fun u ↦ (e' u).1.2,
        continuous_snd.comp (continuous_subtype_val.comp e'.continuous)⟩ :
        C(Circle, Circle)).circleDegree =
      (⟨fun u ↦ (e u).1.2,
        continuous_snd.comp (continuous_subtype_val.comp e.continuous)⟩ :
        C(Circle, Circle)).circleDegree := by
  obtain ⟨Φ, hΦ⟩ := hIso
  let e' : Circle ≃ₜ C' :=
    e.trans ((Φ.finalHomeomorph.image C).trans (Homeomorph.setCongr hΦ))
  refine ⟨e', ?_, ?_⟩
  · symm; refine ContinuousMap.homotopic_iff_circleDegree_eq.mp ⟨{
      toContinuousMap := ⟨fun p ↦ (Φ.toContinuousMap (p.1, (e p.2).1)).1, by fun_prop⟩
      map_zero_left := fun u ↦ by change (Φ.toContinuousMap (0, (e u).1)).1 = _; simp
      map_one_left := fun u ↦ by
        change (Φ.toContinuousMap (1, (e u).1)).1 = (Φ.finalHomeomorph (e u).1).1
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] }⟩
  · symm; refine ContinuousMap.homotopic_iff_circleDegree_eq.mp ⟨{
      toContinuousMap := ⟨fun p ↦ (Φ.toContinuousMap (p.1, (e p.2).1)).2, by fun_prop⟩
      map_zero_left := fun u ↦ by change (Φ.toContinuousMap (0, (e u).1)).2 = _; simp
      map_one_left := fun u ↦ by
        change (Φ.toContinuousMap (1, (e u).1)).2 = (Φ.finalHomeomorph (e u).1).2
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] }⟩

/-- Every nonempty proper open subset `V` of `Circle` contains a maximal open arc around any
`v₀ ∈ V` whose endpoints lie outside `V`. -/
theorem exists_openArc_component_circle {V : Set Circle} (hV : IsOpen V)
    {v₀ v_out : Circle} (hv₀ : v₀ ∈ V) (hout : v_out ∉ V) :
    ∃ c d : ℝ, c < d ∧ d ≤ c + 2 * π ∧
      v₀ ∈ Circle.exp '' Ioo c d ∧
      Circle.exp '' Ioo c d ⊆ V ∧
      Circle.exp c ∉ V ∧ Circle.exp d ∉ V := by
  obtain ⟨θ_out, rfl⟩ := Circle.exp_surjective v_out
  obtain ⟨θ₀', rfl⟩ := Circle.exp_surjective v₀
  let k : ℤ := ⌊(θ₀' - θ_out) / (2 * π)⌋
  let θ₀ : ℝ := θ₀' - k * (2 * π)
  have hpi : 0 < 2 * π := by positivity
  have hθ₀_exp : Circle.exp θ₀ = Circle.exp θ₀' := by
    dsimp [θ₀]
    rw [show θ₀' - (k : ℝ) * (2 * π) = θ₀' + ((-k : ℤ) : ℝ) * (2 * π) by
          push_cast; ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hθ₀_ge : θ_out ≤ θ₀ := by
    have := (le_div_iff₀ hpi).mp (Int.floor_le ((θ₀' - θ_out) / (2 * π)))
    dsimp [θ₀]; linarith
  have hθ₀_lt : θ₀ < θ_out + 2 * π := by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((θ₀' - θ_out) / (2 * π)))
    dsimp [θ₀]; linarith
  have hθ₀_gt : θ_out < θ₀ :=
    lt_of_le_of_ne hθ₀_ge fun h ↦ hout (h ▸ hθ₀_exp.symm ▸ hv₀)
  let S : Set ℝ := Circle.exp ⁻¹' V
  have hS_open : IsOpen S := hV.preimage Circle.exp.continuous
  let SL : Set ℝ := Icc θ_out θ₀ ∩ Sᶜ
  let SR : Set ℝ := Icc θ₀ (θ_out + 2 * π) ∩ Sᶜ
  have hSL_comp : IsCompact SL := isCompact_Icc.inter_right hS_open.isClosed_compl
  have hSR_comp : IsCompact SR := isCompact_Icc.inter_right hS_open.isClosed_compl
  have hSL_ne : SL.Nonempty := ⟨θ_out, ⟨le_rfl, hθ₀_gt.le⟩, hout⟩
  have hSR_ne : SR.Nonempty := ⟨θ_out + 2 * π, ⟨hθ₀_lt.le, le_rfl⟩, by
    change Circle.exp (θ_out + 2 * π) ∉ V; rwa [Circle.exp_add_two_pi]⟩
  obtain ⟨c, hcSL, hc_max⟩ := hSL_comp.exists_isMaxOn hSL_ne continuous_id.continuousOn
  obtain ⟨d, hdSR, hd_min⟩ := hSR_comp.exists_isMinOn hSR_ne continuous_id.continuousOn
  have hθ₀_S : θ₀ ∈ S := show Circle.exp θ₀ ∈ V by rwa [hθ₀_exp]
  have hc_lt : c < θ₀ := lt_of_le_of_ne hcSL.1.2 fun h ↦ hcSL.2 (h ▸ hθ₀_S)
  have hd_gt : θ₀ < d := lt_of_le_of_ne hdSR.1.1 fun h ↦ hdSR.2 (h.symm ▸ hθ₀_S)
  refine ⟨c, d, hc_lt.trans hd_gt, by linarith [hcSL.1.1, hdSR.1.2],
    ⟨θ₀, ⟨hc_lt, hd_gt⟩, hθ₀_exp⟩, ?_, hcSL.2, hdSR.2⟩
  rintro _ ⟨t, ht, rfl⟩
  by_contra hnot
  rcases le_total t θ₀ with hle | hge
  · exact not_lt.mpr (hc_max ⟨⟨by linarith [hcSL.1.1, ht.1], hle⟩, hnot⟩) ht.1
  · exact not_lt.mpr (hd_min ⟨⟨hge, by linarith [hdSR.1.2, ht.2]⟩, hnot⟩) ht.2

/-- Local collar parametrization around any crossing point `v₀ ∈ Circle` where `ψ v₀` lies in
`Ioo (θ₁ + k * 2π - η) (θ₁ + k * 2π + η)`. -/
theorem collar_nhd_vertical {C : Set (Circle × Circle)} {θ₁ η : ℝ} {F : Set Circle}
    (e : Circle ≃ₜ C) (ψ : C(Circle, ℝ)) (hψ : ∀ u, Circle.exp (ψ u) = (e u).1.2)
    (hF_fin : F.Finite)
    (hcol : C ∩ ((Set.univ : Set Circle) ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))) =
      F ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η)))
    {v₀ : Circle} {k : ℤ} {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (θ₁ - η) (θ₁ + η))
    (hψv₀ : ψ v₀ = s₀ + k * (2 * π)) :
    let u₀ : Circle := (e v₀).1.1
    u₀ ∈ F ∧
    ∃ (O : Set Circle) (τ : ℝ → Circle),
      IsOpen O ∧ v₀ ∈ O ∧
      ContinuousOn τ (Icc (θ₁ - η) (θ₁ + η)) ∧
      (∀ s ∈ Icc (θ₁ - η) (θ₁ + η), (e (τ s)).1 = (u₀, Circle.exp s) ∧
        ψ (τ s) = s + k * (2 * π)) ∧
      O = τ '' Ioo (θ₁ - η) (θ₁ + η) := by
  intro u₀
  have hpi : 0 < 2 * π := by positivity
  have hIcc_exp : ∀ s ∈ Icc (θ₁ - η) (θ₁ + η),
      Circle.exp s ∈ Circle.exp '' Icc (θ₁ - η) (θ₁ + η) := fun s hs ↦ ⟨s, hs, rfl⟩
  have hu₀_mem : (u₀, Circle.exp s₀) ∈
      C ∩ ((Set.univ : Set Circle) ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))) := by
    have he2 : (e v₀).1.2 = Circle.exp s₀ := by
      rw [← hψ v₀, hψv₀, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact ⟨by rw [← he2]; exact (e v₀).2,
      ⟨mem_univ _, hIcc_exp s₀ (Ioo_subset_Icc_self hs₀)⟩⟩
  have hu₀F : u₀ ∈ F := (hcol ▸ hu₀_mem).1
  have hseg_C : ∀ s ∈ Icc (θ₁ - η) (θ₁ + η), (u₀, Circle.exp s) ∈ C := by
    intro s hs
    have h1 : (u₀, Circle.exp s) ∈ F ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η)) :=
      ⟨hu₀F, hIcc_exp s hs⟩
    rw [← hcol] at h1; exact h1.1
  let τ : ℝ → Circle := fun s ↦
    @dite _ (s ∈ Icc (θ₁ - η) (θ₁ + η)) (Classical.propDecidable _)
      (fun h ↦ e.symm ⟨(u₀, Circle.exp s), hseg_C s h⟩) (fun _ ↦ v₀)
  have hτ_eq : ∀ s ∈ Icc (θ₁ - η) (θ₁ + η), (e (τ s)).1 = (u₀, Circle.exp s) :=
    fun s hs ↦ by
      dsimp only [τ]; simp only [hs, ↓reduceDIte]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨(u₀, Circle.exp s), hseg_C s hs⟩)
  have hτ_cont : ContinuousOn τ (Icc (θ₁ - η) (θ₁ + η)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Icc (θ₁ - η) (θ₁ + η)).domRestrict τ =
        fun s : Icc (θ₁ - η) (θ₁ + η) ↦
          e.symm ⟨(u₀, Circle.exp s.1), hseg_C s.1 s.2⟩ :=
      funext fun s ↦ by dsimp only [Set.domRestrict, τ]; simp only [s.2, ↓reduceDIte]
    rw [hEq]
    exact e.symm.continuous.comp
      ((continuous_const.prodMk (Circle.exp.continuous.comp continuous_subtype_val)).subtype_mk _)
  have hτ_s₀ : τ s₀ = v₀ := by
    apply e.injective; apply Subtype.ext
    rw [hτ_eq s₀ (Ioo_subset_Icc_self hs₀)]
    have he2 : (e v₀).1.2 = Circle.exp s₀ := by
      rw [← hψ v₀, hψv₀, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact Prod.ext rfl he2.symm
  have hτ_ψ : ∀ s ∈ Icc (θ₁ - η) (θ₁ + η), ψ (τ s) = s + k * (2 * π) := by
    let g : ℝ → ℝ := fun s ↦ (ψ (τ s) - s) / (2 * π)
    have hg_cont : ContinuousOn g (Icc (θ₁ - η) (θ₁ + η)) :=
      ((ψ.continuous.comp_continuousOn hτ_cont).sub continuousOn_id).div_const (2 * π)
    have hg_int : ∀ s ∈ Icc (θ₁ - η) (θ₁ + η), ∃ m : ℤ, g s = m := fun s hs ↦ by
      have hexp : Circle.exp (ψ (τ s)) = Circle.exp s := by
        rw [hψ (τ s)]; exact congrArg Prod.snd (hτ_eq s hs)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
      exact ⟨m, by dsimp [g]; rw [hm]; field_simp; ring⟩
    have hconn : IsConnected (g '' Icc (θ₁ - η) (θ₁ + η)) :=
      (isConnected_Icc (by linarith [hs₀.1, hs₀.2])).image g hg_cont
    have hs0_val : g s₀ = (k : ℝ) := by dsimp [g]; rw [hτ_s₀, hψv₀]; field_simp; ring
    have hg_const : ∀ s ∈ Icc (θ₁ - η) (θ₁ + η), g s = (k : ℝ) := by
      intro s hs
      obtain ⟨m, hm⟩ := hg_int s hs
      by_contra hne
      have hne_m : (m : ℝ) ≠ (k : ℝ) := hm ▸ hne
      rcases lt_or_gt_of_ne hne_m with hlt | hgt
      · have hdisj : g '' Icc (θ₁ - η) (θ₁ + η) ⊆
            Iio ((k : ℝ) - 1 / 2) ∪ Ioi ((k : ℝ) - 1 / 2) := by
          rintro _ ⟨x, hx, rfl⟩; obtain ⟨n, hn⟩ := hg_int x hx; rw [hn]
          by_cases hnk : n < k
          · left; change (n : ℝ) < (k : ℝ) - 1 / 2
            have : (n : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hnk
            linarith
          · right; change (k : ℝ) - 1 / 2 < (n : ℝ)
            have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast not_lt.mp hnk
            linarith
        have h1 : (g '' Icc (θ₁ - η) (θ₁ + η) ∩ Iio ((k : ℝ) - 1 / 2)).Nonempty :=
          ⟨g s, ⟨s, hs, rfl⟩, by
            change g s < (k : ℝ) - 1 / 2; rw [hm]
            have : (m : ℝ) ≤ (k : ℝ) - 1 := by
              exact_mod_cast Int.le_sub_one_of_lt (by exact_mod_cast hlt : m < k)
            linarith⟩
        have h2 : (g '' Icc (θ₁ - η) (θ₁ + η) ∩ Ioi ((k : ℝ) - 1 / 2)).Nonempty :=
          ⟨g s₀, ⟨s₀, Ioo_subset_Icc_self hs₀, rfl⟩, by
            change (k : ℝ) - 1 / 2 < g s₀; rw [hs0_val]; linarith⟩
        obtain ⟨y, -, hy1, hy2⟩ := hconn.2 _ _ isOpen_Iio isOpen_Ioi hdisj h1 h2
        rw [mem_Iio] at hy1; rw [mem_Ioi] at hy2; linarith
      · have hdisj : g '' Icc (θ₁ - η) (θ₁ + η) ⊆
            Iio ((k : ℝ) + 1 / 2) ∪ Ioi ((k : ℝ) + 1 / 2) := by
          rintro _ ⟨x, hx, rfl⟩; obtain ⟨n, hn⟩ := hg_int x hx; rw [hn]
          by_cases hnk : n ≤ k
          · left; change (n : ℝ) < (k : ℝ) + 1 / 2
            have : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
            linarith
          · right; change (k : ℝ) + 1 / 2 < (n : ℝ)
            have : (k : ℝ) + 1 ≤ (n : ℝ) := by
              exact_mod_cast Int.add_one_le_of_lt (not_le.mp hnk)
            linarith
        have h1 : (g '' Icc (θ₁ - η) (θ₁ + η) ∩ Iio ((k : ℝ) + 1 / 2)).Nonempty :=
          ⟨g s₀, ⟨s₀, Ioo_subset_Icc_self hs₀, rfl⟩, by
            change g s₀ < (k : ℝ) + 1 / 2; rw [hs0_val]; linarith⟩
        have h2 : (g '' Icc (θ₁ - η) (θ₁ + η) ∩ Ioi ((k : ℝ) + 1 / 2)).Nonempty :=
          ⟨g s, ⟨s, hs, rfl⟩, by
            change (k : ℝ) + 1 / 2 < g s; rw [hm]
            have : (k : ℝ) + 1 ≤ (m : ℝ) := by
              exact_mod_cast Int.add_one_le_of_lt (by exact_mod_cast hgt : k < m)
            linarith⟩
        obtain ⟨y, -, hy1, hy2⟩ := hconn.2 _ _ isOpen_Iio isOpen_Ioi hdisj h1 h2
        rw [mem_Iio] at hy1; rw [mem_Ioi] at hy2; linarith
    intro s hs
    have h1 := hg_const s hs; dsimp [g] at h1
    have h2 := (div_eq_iff hpi.ne').mp h1; linarith
  have hF_closed : IsClosed (F \ {u₀}) := (hF_fin.sdiff).isClosed
  have hu₀_not : u₀ ∉ F \ {u₀} := fun h ↦ h.2 rfl
  let W_u : Set Circle := (F \ {u₀})ᶜ
  have hWu_open : IsOpen W_u := hF_closed.isOpen_compl
  have hV_open : IsOpen (Circle.exp '' Ioo (θ₁ - η) (θ₁ + η)) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo
  let O : Set Circle :=
    {v : Circle | (e v).1 ∈ W_u ×ˢ (Circle.exp '' Ioo (θ₁ - η) (θ₁ + η))}
  have hO_open : IsOpen O :=
    (hWu_open.prod hV_open).preimage (continuous_subtype_val.comp e.continuous)
  have hO_eq : O = τ '' Ioo (θ₁ - η) (θ₁ + η) := by
    ext v; constructor
    · rintro ⟨hv1, s, hs, hv2⟩
      have hv_col : (e v).1 ∈
          C ∩ ((Set.univ : Set Circle) ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))) :=
        ⟨(e v).2, ⟨mem_univ _, s, Ioo_subset_Icc_self hs, hv2⟩⟩
      have hvF : (e v).1.1 ∈ F := (hcol ▸ hv_col).1
      have hvu₀ : (e v).1.1 = u₀ := by
        by_contra hne; exact hv1 ⟨hvF, hne⟩
      refine ⟨s, hs, e.injective (Subtype.ext ?_)⟩
      rw [hτ_eq s (Ioo_subset_Icc_self hs)]; exact Prod.ext hvu₀.symm hv2
    · rintro ⟨s, hs, rfl⟩
      have h1 := hτ_eq s (Ioo_subset_Icc_self hs)
      change (e (τ s)).1 ∈ W_u ×ˢ (Circle.exp '' Ioo (θ₁ - η) (θ₁ + η))
      rw [h1]; exact ⟨hu₀_not, s, hs, rfl⟩
  exact ⟨hu₀F, O, τ, hO_open, hO_eq ▸ ⟨s₀, hs₀, hτ_s₀⟩, hτ_cont,
    fun s hs ↦ ⟨hτ_eq s hs, hτ_ψ s hs⟩, hO_eq⟩

/-- Any circle point not equal to `Circle.exp c` lies in `Circle.exp '' Ioo c (c + 2π)`. -/
theorem mem_exp_Ioo_of_ne {c : ℝ} {v : Circle} (hne : v ≠ Circle.exp c) :
    v ∈ Circle.exp '' Ioo c (c + 2 * π) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective v
  let k : ℤ := ⌊(t - c) / (2 * π)⌋
  let t' : ℝ := t - k * (2 * π)
  have hpi : 0 < 2 * π := by positivity
  have ht'_exp : Circle.exp t' = Circle.exp t := by
    dsimp [t']
    rw [show t - (k : ℝ) * (2 * π) = t + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hge : c ≤ t' := by
    have := (le_div_iff₀ hpi).mp (Int.floor_le ((t - c) / (2 * π))); dsimp [t']; linarith
  have hlt : t' < c + 2 * π := by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((t - c) / (2 * π))); dsimp [t']; linarith
  exact ⟨t', ⟨lt_of_le_of_ne hge fun hEq ↦
    hne (ht'_exp.symm.trans (hEq ▸ rfl)), hlt⟩, ht'_exp⟩

/-- A connected collar curve `τ '' J` whose `ψ`-values stay strictly above `ψ (exp c)` and
`ψ (exp d)` and which meets `Circle.exp '' Ioo c d` must lie wholly inside
`Circle.exp '' Ioo c d`. -/
theorem collar_arc_subset_openArc {J : Set ℝ} {c d : ℝ} {ψ : C(Circle, ℝ)}
    {τ : ℝ → Circle} {y₀ : ℝ}
    (hJ_conn : IsConnected J) (hτ_cont : ContinuousOn τ J)
    (hψ_gt : ∀ s ∈ J, y₀ < ψ (τ s))
    (hc_ψ : ψ (Circle.exp c) = y₀) (hd_ψ : ψ (Circle.exp d) = y₀)
    {s₁ : ℝ} (hs₁J : s₁ ∈ J) (hτs₁ : τ s₁ ∈ Circle.exp '' Ioo c d) :
    τ '' J ⊆ Circle.exp '' Ioo c d := by
  have hconn : IsConnected (τ '' J) := hJ_conn.image τ hτ_cont
  have hsub : τ '' J ⊆ Circle.exp '' Ioo c d ∪ (Circle.exp '' Icc c d)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases hmem : τ s ∈ Circle.exp '' Icc c d
    · left; obtain ⟨t, ht, hteq⟩ := hmem
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun htc ↦ ?_,
        lt_of_le_of_ne ht.2 fun htd ↦ ?_⟩, hteq⟩
      · have h1 := hψ_gt s hs; rw [← hteq, ← htc, hc_ψ] at h1; exact lt_irrefl _ h1
      · have h1 := hψ_gt s hs; rw [← hteq, htd, hd_ψ] at h1; exact lt_irrefl _ h1
    · exact Or.inr hmem
  have hopen1 : IsOpen (Circle.exp '' Ioo c d) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo
  have hopen2 : IsOpen (Circle.exp '' Icc c d)ᶜ :=
    (isCompact_Icc.image Circle.exp.continuous).isClosed.isOpen_compl
  rintro _ ⟨s, hs, rfl⟩; by_contra hnot
  have hmem2 : τ s ∈ (Circle.exp '' Icc c d)ᶜ := (hsub ⟨s, hs, rfl⟩).resolve_left hnot
  obtain ⟨v, -, hv1, hv2⟩ := hconn.2 _ _ hopen1 hopen2 hsub
    ⟨τ s₁, ⟨s₁, hs₁J, rfl⟩, hτs₁⟩ ⟨τ s, ⟨s, hs, rfl⟩, hmem2⟩
  exact hv2 (Set.image_mono Ioo_subset_Icc_self hv1)

/-- Parametrized path helper for a shifted lift `liftC (exp θ)` on `[c, d]`. -/
theorem exists_liftC_arc_path {r₀ r_hi c d : ℝ} {liftC : Circle → ℂ}
    (hlift_cont : Continuous liftC) (hlift_inj : Function.Injective liftC)
    (hcd : c < d) (hdc : d < c + 2 * π)
    (hint : ∀ θ ∈ Ioo c d,
      r₀ < ‖liftC (Circle.exp θ)‖ ∧ ‖liftC (Circle.exp θ)‖ < r_hi) :
    ∃ γ_α : Path (liftC (Circle.exp c)) (liftC (Circle.exp d)),
      liftC (Circle.exp c) ≠ liftC (Circle.exp d) ∧
      Function.Injective γ_α ∧
      Set.range γ_α = liftC '' (Circle.exp '' Icc c d) ∧
      (∀ t : I, t ≠ 0 → t ≠ 1 → r₀ < ‖γ_α t‖ ∧ ‖γ_α t‖ < r_hi) := by
  have hpi : 0 < 2 * π := by positivity
  let γ_α : Path (liftC (Circle.exp c)) (liftC (Circle.exp d)) :=
    { toFun := fun t ↦ liftC (Circle.exp ((1 - (t : ℝ)) * c + (t : ℝ) * d))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hcd_ne : Circle.exp c ≠ Circle.exp d := fun h ↦ by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · simp at hk; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  refine ⟨γ_α, fun h ↦ hcd_ne (hlift_inj h), ?_, ?_, ?_⟩
  · intro s t hst
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (hlift_inj hst)
    have hdiff : ((s : ℝ) - (t : ℝ)) * (d - c) = (k : ℝ) * (2 * π) := by linarith
    have habs_st : |(s : ℝ) - (t : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
    have hk0 : k = 0 := by
      by_contra hne_k
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne_k
      have h1' : |(k : ℝ)| * (2 * π) = |(s : ℝ) - (t : ℝ)| * |d - c| := by
        have := congrArg abs hdiff
        rw [abs_mul, abs_mul, abs_of_pos hpi] at this; exact this.symm
      rw [abs_of_pos (sub_pos.mpr hcd)] at h1'
      nlinarith
    rw [hk0, Int.cast_zero, zero_mul] at hdiff
    exact Subtype.ext (by linarith [(mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hcd.ne')])
  · ext z; constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp ((1 - (t : ℝ)) * c + (t : ℝ) * d),
        ⟨(1 - (t : ℝ)) * c + (t : ℝ) * d,
          ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
      let t : ℝ := (θ - c) / (d - c)
      refine ⟨⟨t, div_nonneg (by linarith [hθ.1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [hθ.2])⟩, ?_⟩
      have hlin : (1 - t) * c + t * d = θ := by dsimp [t]; field_simp; ring
      change liftC (Circle.exp ((1 - t) * c + t * d)) = liftC (Circle.exp θ); rw [hlin]
  · intro t ht0 ht1
    have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
    have htl : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext h))
    exact hint _ ⟨by nlinarith, by nlinarith⟩

/-- Polar-box argument: if `S_lift` is disjoint from `jordanInside (range γ_α ∪ β)`, then no
angle `θ ∈ Ioo a b` belongs to the collar crossing set `F`. -/
theorem polar_box_no_crossing_openArc {C : Set (Circle × Circle)} {θ₁ η a b : ℝ}
    {k_max : ℤ} {F : Set Circle}
    (hη : 0 < η) (hη_lt : η < π / 2)
    (hcol : C ∩ ((Set.univ : Set Circle) ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))) =
      F ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η)))
    (hba : b < a + 2 * π)
    (γ_α : Path (Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp a : ℂ))
      (Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp b : ℂ)))
    (hmeet : Set.range γ_α ∩
      ((fun θ : ℝ ↦
        Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp θ : ℂ)) '' Icc a b) =
      {Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp a : ℂ),
       Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp b : ℂ)})
    (hJ : IsJordanCurve (Set.range γ_α ∪
      (fun θ : ℝ ↦ Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp θ : ℂ)) '' Icc a b))
    (hin : jordanInside (Set.range γ_α ∪
      (fun θ : ℝ ↦
        Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp θ : ℂ)) '' Icc a b) ⊆
      openAnnulus (Real.exp (θ₁ + k_max * (2 * π)))
        (Real.exp (θ₁ + k_max * (2 * π) + 2 * π - η / 2)))
    (hdisj : Disjoint
      (openAnnulus (Real.exp (θ₁ + k_max * (2 * π) - η / 2))
        (Real.exp (θ₁ + k_max * (2 * π) + 2 * π - η / 2)) ∩ torusPlaneCover ⁻¹' C)
      (jordanInside (Set.range γ_α ∪
        (fun θ : ℝ ↦
          Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp θ : ℂ)) '' Icc a b))) :
    ∀ θ ∈ Ioo a b, Circle.exp θ ∉ F := by
  let y : ℝ := θ₁ + k_max * (2 * π)
  let r₀ : ℝ := Real.exp y
  have hr₀_pos : 0 < r₀ := Real.exp_pos y
  intro θ hθ hθF
  let w' : ℂ := r₀ • (Circle.exp θ : ℂ)
  have hw'_not_α : w' ∉ Set.range γ_α := by
    intro hwα
    have hw_pair :
        w' ∈ ({r₀ • (Circle.exp a : ℂ), r₀ • (Circle.exp b : ℂ)} : Set ℂ) := by
      rw [← hmeet]; exact ⟨hwα, ⟨θ, Ioo_subset_Icc_self hθ, rfl⟩⟩
    rcases hw_pair with h1 | h2
    · obtain ⟨k, hk⟩ :=
        Circle.exp_eq_exp.mp (Subtype.ext (smul_right_injective ℂ hr₀_pos.ne' h1))
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [hθ.1, hθ.2]
      · simp at hk; linarith [hθ.1]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith [hθ.1, hθ.2]
    · obtain ⟨k, hk⟩ :=
        Circle.exp_eq_exp.mp (Subtype.ext (smul_right_injective ℂ hr₀_pos.ne' h2))
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [hθ.1, hθ.2]
      · simp at hk; linarith [hθ.2]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith [hθ.1, hθ.2]
  have hα_closed : IsClosed (Set.range γ_α) := (isCompact_range γ_α.continuous).isClosed
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ :=
    Metric.isOpen_iff.mp hα_closed.isOpen_compl w' hw'_not_α
  have hcont_pol : Continuous (fun p : ℝ × ℝ ↦ expCyl (Circle.exp p.1, p.2)) :=
    continuous_expCyl.comp ((Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd)
  have hpol_w' : expCyl (Circle.exp θ, y) = w' := expCyl_def (Circle.exp θ, y)
  have hpre_open :
      IsOpen ((fun p : ℝ × ℝ ↦ expCyl (Circle.exp p.1, p.2)) ⁻¹' Metric.ball w' ε₁) :=
    Metric.isOpen_ball.preimage hcont_pol
  have hθy_pre : (θ, y) ∈
      (fun p : ℝ × ℝ ↦ expCyl (Circle.exp p.1, p.2)) ⁻¹' Metric.ball w' ε₁ := by
    change expCyl (Circle.exp θ, y) ∈ Metric.ball w' ε₁
    rw [hpol_w']; exact Metric.mem_ball_self hε₁_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hpre_open (θ, y) hθy_pre
  let δ : ℝ := min (δ₀ / 2) (η / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by positivity)
  have hbox_sub : ∀ p : ℝ × ℝ, p ∈ Ioo (θ - δ) (θ + δ) ×ˢ Ioo (y - δ) (y + δ) →
      expCyl (Circle.exp p.1, p.2) ∈ Metric.ball w' ε₁ := by
    intro p hp; refine hδ₀_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    have hδ_le : δ ≤ δ₀ / 2 := min_le_left _ _
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  let Box : Set ℂ :=
    expCyl '' ((Circle.exp '' Ioo (θ - δ) (θ + δ)) ×ˢ Ioo (y - δ) (y + δ))
  have hBox_open : IsOpen Box := isOpen_image_expCyl
    ((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo).prod isOpen_Ioo)
  have hw'_Box : w' ∈ Box :=
    ⟨(Circle.exp θ, y), ⟨⟨θ, ⟨by linarith, by linarith⟩, rfl⟩,
      ⟨by linarith, by linarith⟩⟩, hpol_w'⟩
  let Box_up : Set ℂ :=
    (fun p : ℝ × ℝ ↦ expCyl (Circle.exp p.1, p.2)) ''
      (Ioo (θ - δ) (θ + δ) ×ˢ Ioo y (y + δ))
  have hBox_up_conn : IsPreconnected Box_up :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hcont_pol.continuousOn
  have hBox_up_disj : Disjoint Box_up
      (Set.range γ_α ∪ (fun t : ℝ ↦ r₀ • (Circle.exp t : ℂ)) '' Icc a b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, rfl⟩ (hαm | ⟨t, -, hteq⟩)
    · exact hε₁_sub
        (hbox_sub (s₁, s₂) ⟨hs₁, ⟨by linarith [hs₂.1], hs₂.2⟩⟩) hαm
    · have h1 := congrArg norm hteq
      rw [norm_expCyl, norm_smul, Real.norm_of_nonneg hr₀_pos.le, Circle.norm_coe, mul_one] at h1
      have h2 : s₂ = y := Real.exp_injective h1.symm
      exact ne_of_gt hs₂.1 h2
  have hw'_fr :
      w' ∈ frontier (jordanInside (Set.range γ_α ∪
        (fun t : ℝ ↦ r₀ • (Circle.exp t : ℂ)) '' Icc a b)) := by
    rw [hJ.frontier_jordanInside]; exact Or.inr ⟨θ, Ioo_subset_Icc_self hθ, rfl⟩
  obtain ⟨z_in, hz_Box, hz_in⟩ := mem_closure_iff.mp hw'_fr.1 Box hBox_open hw'_Box
  obtain ⟨⟨u_z, s_z⟩, ⟨⟨t_z, ht_z, rfl⟩, hs_z⟩, rfl⟩ := hz_Box
  have hsz_gt : y < s_z := by
    have h1 := (mem_openAnnulus_iff.mp (hin hz_in)).1
    rw [norm_expCyl] at h1; exact Real.exp_lt_exp.mp h1
  have hBox_up_in : Box_up ⊆ jordanInside (Set.range γ_α ∪
      (fun t : ℝ ↦ r₀ • (Circle.exp t : ℂ)) '' Icc a b) := by
    rcases hJ.subset_jordanInside_or_jordanOutside hBox_up_conn hBox_up_disj with h1 | h2
    · exact h1
    · exact absurd (h2 ⟨(t_z, s_z), ⟨ht_z, ⟨hsz_gt, hs_z.2⟩⟩, rfl⟩)
        (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _) hz_in)
  let z_test : ℂ := expCyl (Circle.exp θ, y + δ / 2)
  have hz_test_in : z_test ∈ jordanInside (Set.range γ_α ∪
      (fun t : ℝ ↦ r₀ • (Circle.exp t : ℂ)) '' Icc a b) :=
    hBox_up_in ⟨(θ, y + δ / 2),
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
  have hz_test_S : z_test ∈
      openAnnulus (Real.exp (y - η / 2)) (Real.exp (y + 2 * π - η / 2)) ∩
        torusPlaneCover ⁻¹' C := by
    have hδ_le : δ ≤ η / 4 := min_le_right _ _
    refine ⟨?_, ?_⟩
    · rw [mem_openAnnulus_iff, norm_expCyl]
      exact ⟨Real.exp_lt_exp.mpr (by linarith),
        Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])⟩
    · change torusPlaneCover (expCyl (Circle.exp θ, y + δ / 2)) ∈ C
      rw [torusPlaneCover_expCyl, torusCover_def]
      have hexp_eq : Circle.exp (y + δ / 2) = Circle.exp (θ₁ + δ / 2) := by
        dsimp [y]
        rw [show θ₁ + (k_max : ℝ) * (2 * π) + δ / 2 =
          (θ₁ + δ / 2) + (k_max : ℝ) * (2 * π) by ring,
          Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      rw [hexp_eq]
      have h1 : (Circle.exp θ, Circle.exp (θ₁ + δ / 2)) ∈
          F ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η)) :=
        ⟨hθF, θ₁ + δ / 2, ⟨by linarith, by linarith⟩, rfl⟩
      rw [← hcol] at h1; exact h1.1
  exact Set.disjoint_left.mp hdisj hz_test_S hz_test_in

end CollarAndArcs

end TopologicalSpace

end
