module

public import PaperLib.Topology.SurfaceMappingClass.KleinBigon

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.FilledHull

/-!
# Weak Bigons and Crossing Helpers in the Beltrami–Klein Disk

This module defines weak bigons between `Γ`-translates of a transverse periodic curve `f '' L₀`
and `Γ`-translates of a hyperbolic axis `L₀ = Set.range (geodesicLine h₀)`, together with the
finiteness, topological exit-interval, initial bigon existence, and local injectivity lemmas used
for innermost-bigon extraction:

- `TauCeti.UpperHalfPlane.bigonArcPath`, `bigonBoundary`, `bigonDisk`, `bigonDiskH`,
  `IsWeakBigon`: weak bigon data in the Beltrami–Klein disk and its hyperbolic preimage.
- `TauCeti.UpperHalfPlane.bigon_jordan_and_compact`: every weak bigon bounds a Jordan curve
  whose filled hull lies in `ball (0 : ℂ) 1` and pulls back to a compact subset of `ℍ`.
- `TauCeti.UpperHalfPlane.exists_bigon_of_crossing`: any crossing between `f '' L₀` and
  `⋃ γ : Γ, γ • L₀` yields a weak bigon.
- `TauCeti.UpperHalfPlane.exists_exit_interval`, `local_re_injOn_of_transverse`,
  `not_both_pos_of_injOn_Icc`: reusable topological helpers for minimal-bigon analysis.
-/

public section

noncomputable section

open Filter Function Metric Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

/-! ### 1. Bigon Definitions and Basic Topology -/

section BigonDefs

/-- Klein-disk path tracing `γ₁ • f (geodesicLine h₀ (t * τ₀))` for `t ∈ [a, b]`. -/
@[expose] def bigonArcPath {Γ : Subgroup PSL(2, ℝ)} (h₀ : PSL(2, ℝ)) (τ₀ : ℝ) (f : ℍ ≃ₜ ℍ)
    (γ₁ : Γ) (a b : ℝ) :
    Path (kleinVal (γ₁ • f (geodesicLine h₀ (a * τ₀))))
         (kleinVal (γ₁ • f (geodesicLine h₀ (b * τ₀)))) where
  toFun s := kleinVal (γ₁ • f (geodesicLine h₀ (((1 - (s : ℝ)) * a + (s : ℝ) * b) * τ₀)))
  continuous_toFun := by
    have h1 : Continuous (fun s : I ↦ ((1 - (s : ℝ)) * a + (s : ℝ) * b) * τ₀) := by fun_prop
    exact continuous_subtype_val.comp (kleinHomeomorph.continuous.comp
      ((continuous_const_smul γ₁).comp (f.continuous.comp
        ((isometry_geodesicLine h₀).continuous.comp h1))))
  source' := by simp
  target' := by simp

/-- Unfolding lemma for `bigonArcPath`. -/
@[simp]
theorem bigonArcPath_apply {Γ : Subgroup PSL(2, ℝ)} (h₀ : PSL(2, ℝ)) (τ₀ : ℝ) (f : ℍ ≃ₜ ℍ)
    (γ₁ : Γ) (a b : ℝ) (s : I) :
    bigonArcPath h₀ τ₀ f γ₁ a b s =
      kleinVal (γ₁ • f (geodesicLine h₀ (((1 - (s : ℝ)) * a + (s : ℝ) * b) * τ₀))) := (rfl)

/-- The Jordan boundary of a bigon in the Beltrami–Klein disk. -/
@[expose] def bigonBoundary {Γ : Subgroup PSL(2, ℝ)} (h₀ : PSL(2, ℝ)) (τ₀ : ℝ) (f : ℍ ≃ₜ ℍ)
    (γ₁ : Γ) (a b : ℝ) : Set ℂ :=
  range (bigonArcPath h₀ τ₀ f γ₁ a b) ∪
    segment ℝ (kleinVal (γ₁ • f (geodesicLine h₀ (a * τ₀))))
              (kleinVal (γ₁ • f (geodesicLine h₀ (b * τ₀))))

/-- Unfolding lemma for `bigonBoundary`. -/
theorem bigonBoundary_def {Γ : Subgroup PSL(2, ℝ)} (h₀ : PSL(2, ℝ)) (τ₀ : ℝ)
    (f : ℍ ≃ₜ ℍ) (γ₁ : Γ) (a b : ℝ) :
    bigonBoundary h₀ τ₀ f γ₁ a b =
      range (bigonArcPath h₀ τ₀ f γ₁ a b) ∪
        segment ℝ (kleinVal (γ₁ • f (geodesicLine h₀ (a * τ₀))))
                  (kleinVal (γ₁ • f (geodesicLine h₀ (b * τ₀)))) := (rfl)

/-- The closed Beltrami–Klein disk bounded by `bigonBoundary`. -/
@[expose] def bigonDisk {Γ : Subgroup PSL(2, ℝ)} (h₀ : PSL(2, ℝ)) (τ₀ : ℝ) (f : ℍ ≃ₜ ℍ)
    (γ₁ : Γ) (a b : ℝ) : Set ℂ :=
  TauCeti.filledHull (bigonBoundary h₀ τ₀ f γ₁ a b)

/-- Unfolding lemma for `bigonDisk`. -/
theorem bigonDisk_def {Γ : Subgroup PSL(2, ℝ)} (h₀ : PSL(2, ℝ)) (τ₀ : ℝ)
    (f : ℍ ≃ₜ ℍ) (γ₁ : Γ) (a b : ℝ) :
    bigonDisk h₀ τ₀ f γ₁ a b =
      TauCeti.filledHull (bigonBoundary h₀ τ₀ f γ₁ a b) := (rfl)

/-- The hyperbolic preimage of `bigonDisk` in `ℍ`. -/
@[expose] def bigonDiskH {Γ : Subgroup PSL(2, ℝ)} (h₀ : PSL(2, ℝ)) (τ₀ : ℝ) (f : ℍ ≃ₜ ℍ)
    (γ₁ : Γ) (a b : ℝ) : Set ℍ :=
  {z : ℍ | kleinVal z ∈ bigonDisk h₀ τ₀ f γ₁ a b}

/-- Unfolding lemma for `bigonDiskH`. -/
@[simp]
theorem mem_bigonDiskH {Γ : Subgroup PSL(2, ℝ)} (h₀ : PSL(2, ℝ)) (τ₀ : ℝ)
    (f : ℍ ≃ₜ ℍ) (γ₁ : Γ) (a b : ℝ) (z : ℍ) :
    z ∈ bigonDiskH h₀ τ₀ f γ₁ a b ↔
      kleinVal z ∈ bigonDisk h₀ τ₀ f γ₁ a b := Iff.rfl

/-- A weak bigon between `γ₁ • (f '' L₀)` and `γ₂ • L₀` on `[a, b]`. -/
@[expose] def IsWeakBigon {Γ : Subgroup PSL(2, ℝ)} (h₀ : PSL(2, ℝ)) (τ₀ : ℝ) (f : ℍ ≃ₜ ℍ)
    (γ₁ γ₂ : Γ) (a b : ℝ) : Prop :=
  a < b ∧
  γ₁ • f (geodesicLine h₀ (a * τ₀)) ∈ γ₂ • Set.range (geodesicLine h₀) ∧
  γ₁ • f (geodesicLine h₀ (b * τ₀)) ∈ γ₂ • Set.range (geodesicLine h₀) ∧
  ∀ t ∈ Ioo a b,
    kleinVal (γ₁ • f (geodesicLine h₀ (t * τ₀))) ∉
      segment ℝ (kleinVal (γ₁ • f (geodesicLine h₀ (a * τ₀))))
                (kleinVal (γ₁ • f (geodesicLine h₀ (b * τ₀))))

/-- Unfolding lemma for `IsWeakBigon`. -/
theorem isWeakBigon_def {Γ : Subgroup PSL(2, ℝ)} (h₀ : PSL(2, ℝ)) (τ₀ : ℝ)
    (f : ℍ ≃ₜ ℍ) (γ₁ γ₂ : Γ) (a b : ℝ) :
    IsWeakBigon h₀ τ₀ f γ₁ γ₂ a b ↔
      a < b ∧
      γ₁ • f (geodesicLine h₀ (a * τ₀)) ∈ γ₂ • Set.range (geodesicLine h₀) ∧
      γ₁ • f (geodesicLine h₀ (b * τ₀)) ∈ γ₂ • Set.range (geodesicLine h₀) ∧
      ∀ t ∈ Ioo a b,
        kleinVal (γ₁ • f (geodesicLine h₀ (t * τ₀))) ∉
          segment ℝ (kleinVal (γ₁ • f (geodesicLine h₀ (a * τ₀))))
                    (kleinVal (γ₁ • f (geodesicLine h₀ (b * τ₀)))) := Iff.rfl

/-- Image of `bigonArcPath` for `a < b`. -/
theorem bigonArcPath_range {Γ : Subgroup PSL(2, ℝ)} (h₀ : PSL(2, ℝ)) (τ₀ : ℝ)
    (f : ℍ ≃ₜ ℍ) (γ₁ : Γ) {a b : ℝ} (hab : a < b) :
    range (bigonArcPath h₀ τ₀ f γ₁ a b) =
      (fun t : ℝ ↦ kleinVal (γ₁ • f (geodesicLine h₀ (t * τ₀)))) '' Icc a b := by
  ext w; simp only [mem_range, mem_image, bigonArcPath_apply]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨(1 - (s : ℝ)) * a + (s : ℝ) * b, ⟨by nlinarith [s.2.1, s.2.2],
      by nlinarith [s.2.1, s.2.2]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨(t - a) / (b - a), div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right ht.2 a)⟩, ?_⟩
    congr 4; field_simp [(sub_pos.mpr hab).ne']; ring

/-- A weak bigon has a Jordan curve boundary, filled hull inside `ball 0 1`, and compact
hyperbolic preimage `bigonDiskH`. -/
theorem bigon_jordan_and_compact {Γ : Subgroup PSL(2, ℝ)} {h₀ : PSL(2, ℝ)} {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (f : ℍ ≃ₜ ℍ) {γ₁ γ₂ : Γ} {a b : ℝ}
    (hB : IsWeakBigon h₀ τ₀ f γ₁ γ₂ a b) :
    TauCeti.IsJordanCurve (bigonBoundary h₀ τ₀ f γ₁ a b) ∧
    bigonDisk h₀ τ₀ f γ₁ a b ⊆ ball (0 : ℂ) 1 ∧
    IsCompact (bigonDiskH h₀ τ₀ f γ₁ a b) := by
  rcases hB with ⟨hab, -, -, hopen⟩
  set p := kleinVal (γ₁ • f (geodesicLine h₀ (a * τ₀)))
  set q := kleinVal (γ₁ • f (geodesicLine h₀ (b * τ₀)))
  have hα_inj : Injective (bigonArcPath h₀ τ₀ f γ₁ a b) := fun s t hst ↦ by
    have h1 := kleinHomeomorph.injective (Subtype.ext hst)
    have h2 := mul_right_cancel₀ hτ₀.ne' (geodesicLine_injective h₀
      (f.injective (MulAction.injective γ₁ h1)))
    exact Subtype.ext (by nlinarith)
  have hpq : p ≠ q := fun h ↦ by
    have h01 : (0 : I) = (1 : I) := hα_inj (by simpa [bigonArcPath_apply] using h)
    exact zero_ne_one (congrArg Subtype.val h01)
  have hβ_inj : Injective (TauCeti.complexSegmentPath p q) := fun s t hst ↦ by
    have h1 : ((s : ℝ) - (t : ℝ)) • (q - p) = 0 := by
      have h2 : (1 - (s : ℝ)) • p + (s : ℝ) • q =
          (1 - (t : ℝ)) • p + (t : ℝ) • q := by
        simpa [TauCeti.complexSegmentPath_apply] using hst
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at h2 ⊢
      linear_combination h2
    exact Subtype.ext (sub_eq_zero.mp
      ((smul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hpq.symm)))
  have hinter : range (bigonArcPath h₀ τ₀ f γ₁ a b) ∩
      range (TauCeti.complexSegmentPath p q) = {p, q} := by
    rw [bigonArcPath_range h₀ τ₀ f γ₁ hab, TauCeti.range_segmentPath]
    ext w; simp only [mem_inter_iff, mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hwS⟩
      by_cases hta : t = a
      · exact Or.inl (by rw [hta])
      · by_cases htb : t = b
        · exact Or.inr (by rw [htb])
        · exact (hopen t
            ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩ hwS).elim
    · rintro (rfl | rfl)
      · exact ⟨⟨a, left_mem_Icc.mpr hab.le, rfl⟩, left_mem_segment ℝ p q⟩
      · exact ⟨⟨b, right_mem_Icc.mpr hab.le, rfl⟩, right_mem_segment ℝ p q⟩
  have hJ : TauCeti.IsJordanCurve (bigonBoundary h₀ τ₀ f γ₁ a b) := by
    have h1 := (TauCeti.exists_homeomorph_complex_filledHull_of_two_paths
      (bigonArcPath h₀ τ₀ f γ₁ a b) (TauCeti.complexSegmentPath p q) hα_inj hβ_inj hinter).1
    rwa [TauCeti.range_segmentPath] at h1
  have hJ_ball : bigonBoundary h₀ τ₀ f γ₁ a b ⊆ ball (0 : ℂ) 1 := by
    refine union_subset ?_ ((convex_ball (0 : ℂ) 1).segment_subset
      (kleinHomeomorph _).2 (kleinHomeomorph _).2)
    rintro _ ⟨s, rfl⟩; exact (kleinHomeomorph _).2
  have hD_ball : bigonDisk h₀ τ₀ f γ₁ a b ⊆ ball (0 : ℂ) 1 :=
    filledHull_subset_ball_one hJ hJ_ball
  have hD_cpt : IsCompact (bigonDisk h₀ τ₀ f γ₁ a b) :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hJ.isClosed.isClosed_filledHull, TauCeti.isBounded_filledHull.mpr hJ.isCompact.isBounded⟩
  have hH_cpt : IsCompact (bigonDiskH h₀ τ₀ f γ₁ a b) := by
    have hsub : IsCompact
        ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' bigonDisk h₀ τ₀ f γ₁ a b) :=
      (isOpen_ball.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage_iff
        (by rwa [Subtype.range_coe])).mpr hD_cpt
    exact kleinHomeomorph.isCompact_preimage.mpr hsub
  exact ⟨hJ, hD_ball, hH_cpt⟩

end BigonDefs

/-! ### 2. Crossing Finiteness and Initial Bigon Extraction -/

section Helpers

private lemma zpow_smul_curve_param {Γ : Subgroup PSL(2, ℝ)} {h₀ : PSL(2, ℝ)} {τ₀ : ℝ}
    {g₀ : Γ} (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (k : ℤ) (t : ℝ) :
    f (geodesicLine h₀ ((t + k) * τ₀)) = (g₀ ^ k) • f (geodesicLine h₀ (t * τ₀)) := by
  rw [add_mul, ← zpow_smul_geodesicLine hg₀ k (t * τ₀), hf_eq]

/-- Only finitely many parameters in `[a, b]` cross `⋃ γ : Γ, γ • L₀`. -/
theorem finite_crossings_Icc {Γ : Subgroup PSL(2, ℝ)} {h₀ : PSL(2, ℝ)} {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (hfin : (crossingOrbits Γ g₀ h₀ (f '' Set.range (geodesicLine h₀))).Finite) (a b : ℝ) :
    {t ∈ Icc a b | ∃ γ : Γ, f (geodesicLine h₀ (t * τ₀)) ∈
      γ • Set.range (geodesicLine h₀)}.Finite := by
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  have hc_inj : Injective c := fun s t hst ↦
    mul_right_cancel₀ hτ₀.ne' (geodesicLine_injective h₀ (f.injective hst))
  let Φ : ℝ → ℤ × MulAction.orbitRel.Quotient (Subgroup.zpowers g₀) ℍ :=
    fun t ↦ (⌊t⌋, Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g₀) ℍ) (c t))
  have hS_sub :
      Φ '' {t ∈ Icc a b | ∃ γ : Γ, c t ∈ γ • Set.range (geodesicLine h₀)} ⊆
        (Icc ⌊a⌋ ⌊b⌋ : Set ℤ) ×ˢ
          crossingOrbits Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)) := by
    rintro _ ⟨t, ⟨ht, γ, hγ⟩, rfl⟩
    exact ⟨⟨Int.floor_mono ht.1, Int.floor_mono ht.2⟩,
      crossingOrbits_def _ _ _ _ ▸
        ⟨c t, curveCrossings_def _ _ _ ▸
          ⟨⟨geodesicLine h₀ (t * τ₀), ⟨t * τ₀, rfl⟩, rfl⟩, γ, hγ⟩, rfl⟩⟩
  have hΦ_inj :
      Set.InjOn Φ {t ∈ Icc a b | ∃ γ : Γ, c t ∈ γ • Set.range (geodesicLine h₀)} := by
    intro s _ t _ hst
    have hfl : ⌊s⌋ = ⌊t⌋ := congrArg Prod.fst hst
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := Quotient.exact (congrArg Prod.snd hst)
    have hst' : s = t + k := hc_inj <| by
      rw [show c (t + k) = (g₀ ^ k) • c t from zpow_smul_curve_param hg₀ f hf_eq k t]
      exact hk.symm
    have hk0 : k = 0 := by
      have h1 : ⌊s⌋ = ⌊t⌋ + k := by rw [hst', Int.floor_add_intCast]
      omega
    linarith [show (k : ℝ) = 0 by exact_mod_cast hk0]
  exact Set.Finite.of_finite_image
    (((Set.finite_Icc ⌊a⌋ ⌊b⌋).prod hfin).subset hS_sub) hΦ_inj

/-- A compact subset of `ℍ` contains only finitely many crossings between `Γ`-translates of
`f '' L₀` and `Γ`-translates of `L₀`. -/
theorem finite_allCrossings_compact {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (hfin : (crossingOrbits Γ g₀ h₀ (f '' Set.range (geodesicLine h₀))).Finite)
    {K : Set ℍ} (hK : IsCompact K) :
    {z ∈ K | ∃ γ₁ γ₂ : Γ, z ∈ γ₁ • (f '' Set.range (geodesicLine h₀)) ∧
      z ∈ γ₂ • Set.range (geodesicLine h₀)}.Finite := by
  set C := f '' Set.range (geodesicLine h₀)
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  have hc_cont : Continuous c :=
    f.continuous.comp ((isometry_geodesicLine h₀).continuous.comp
      (continuous_id.mul continuous_const))
  set P₀ : Set ℍ := c '' Icc 0 1
  have hP₀_cpt : IsCompact P₀ := isCompact_Icc.image hc_cont
  have hS_fin : {δ : Γ | (δ • P₀ ∩ K).Nonempty}.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hP₀_cpt hK).subset
      fun δ hδ ↦ by
        obtain ⟨z, ⟨w, hw, rfl⟩, hzK⟩ := hδ; exact ⟨δ • w, ⟨w, hw, rfl⟩, hzK⟩
  have hT_fin := finite_crossings_Icc hτ₀ hg₀ f hf_eq hfin 0 1
  have hsub :
      {z ∈ K | ∃ γ₁ γ₂ : Γ, z ∈ γ₁ • C ∧ z ∈ γ₂ • Set.range (geodesicLine h₀)} ⊆
      ⋃ δ ∈ {δ : Γ | (δ • P₀ ∩ K).Nonempty},
        (fun t : ℝ ↦ δ • c t) ''
          {t ∈ Icc 0 1 | ∃ γ : Γ, c t ∈ γ • Set.range (geodesicLine h₀)} := by
    rintro z ⟨hzK, γ₁, γ₂, ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩, hzL⟩
    set t := s / τ₀; set k : ℤ := ⌊t⌋; set r : ℝ := t - k
    have hr : r ∈ Icc 0 1 := ⟨sub_nonneg.mpr (Int.floor_le t),
      le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t))⟩
    have hz_eq : γ₁ • f (geodesicLine h₀ s) = (γ₁ * g₀ ^ k) • c r := by
      have h1 : s = (r + k) * τ₀ := by dsimp [r, t]; field_simp [hτ₀.ne']; ring
      rw [h1, zpow_smul_curve_param hg₀ f hf_eq k r, mul_smul]
    refine mem_iUnion₂.mpr ⟨γ₁ * g₀ ^ k,
      ⟨γ₁ • f (geodesicLine h₀ s), ⟨c r, ⟨r, hr, rfl⟩, hz_eq.symm⟩, hzK⟩,
      ⟨r, ⟨hr, (γ₁ * g₀ ^ k)⁻¹ * γ₂, ?_⟩, hz_eq.symm⟩⟩
    obtain ⟨w, hw, hwEq⟩ := hzL
    refine ⟨w, hw, ?_⟩
    have h2 : (γ₁ * g₀ ^ k) • c r = γ₂ • w := hz_eq.symm.trans hwEq.symm
    simpa [mul_smul] using congrArg ((γ₁ * g₀ ^ k)⁻¹ • ·) h2.symm
  exact (hS_fin.biUnion fun δ _ ↦ hT_fin.image _).subset hsub

/-- Exit-interval lemma: a continuous curve `g : ℝ → ℂ` entering an open set `U` at `s₀` and
lying outside `U` at `sL < s₀ < sR` admits a maximal open interval `(s_a, s_b)` around `s₀`
mapped into `U` with endpoints `g s_a, g s_b ∈ frontier U`. -/
theorem exists_exit_interval {g : ℝ → ℂ} (hg : Continuous g) {U : Set ℂ} (hU : IsOpen U)
    {s₀ sL sR : ℝ} (hsL : sL < s₀) (hsR : s₀ < sR)
    (h0 : g s₀ ∈ U) (hL : g sL ∉ U) (hR : g sR ∉ U) :
    ∃ s_a s_b : ℝ, sL ≤ s_a ∧ s_a < s₀ ∧ s₀ < s_b ∧ s_b ≤ sR ∧
      (∀ s ∈ Ioo s_a s_b, g s ∈ U) ∧ g s_a ∈ frontier U ∧ g s_b ∈ frontier U := by
  set SL := {s ∈ Icc sL s₀ | g s ∉ U}
  set SR := {s ∈ Icc s₀ sR | g s ∉ U}
  have hSL_cl : IsClosed SL := isClosed_Icc.inter (hU.isClosed_compl.preimage hg)
  have hSR_cl : IsClosed SR := isClosed_Icc.inter (hU.isClosed_compl.preimage hg)
  set s_a := sSup SL; set s_b := sInf SR
  have hsa_mem : s_a ∈ SL :=
    hSL_cl.csSup_mem ⟨sL, ⟨le_rfl, hsL.le⟩, hL⟩ ⟨s₀, fun _ h ↦ h.1.2⟩
  have hsb_mem : s_b ∈ SR :=
    hSR_cl.csInf_mem ⟨sR, ⟨hsR.le, le_rfl⟩, hR⟩ ⟨s₀, fun _ h ↦ h.1.1⟩
  have hsa_lt : s_a < s₀ := lt_of_le_of_ne hsa_mem.1.2 fun h ↦ hsa_mem.2 (h ▸ h0)
  have hsb_gt : s₀ < s_b := lt_of_le_of_ne hsb_mem.1.1 fun h ↦ hsb_mem.2 (h.symm ▸ h0)
  have hopen_in : ∀ s ∈ Ioo s_a s_b, g s ∈ U := fun s hs ↦ by
    by_contra hnot
    rcases le_total s s₀ with hle | hge
    · exact hs.1.not_ge
        (le_csSup ⟨s₀, fun _ h ↦ h.1.2⟩ ⟨⟨hsa_mem.1.1.trans hs.1.le, hle⟩, hnot⟩)
    · exact hs.2.not_ge
        (csInf_le ⟨s₀, fun _ h ↦ h.1.1⟩ ⟨⟨hge, hs.2.le.trans hsb_mem.1.2⟩, hnot⟩)
  have hsa_cl : g s_a ∈ closure U := by
    have ht : Tendsto (fun n : ℕ ↦ g (s_a + (s₀ - s_a) / (n + 2 : ℝ)))
        atTop (𝓝 (g s_a)) := by
      have h1 : Tendsto (fun n : ℕ ↦ s_a + (s₀ - s_a) / (n + 2 : ℝ))
          atTop (𝓝 (s_a + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h1; exact hg.continuousAt.tendsto.comp h1
    refine mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ hopen_in _ ⟨?_, ?_⟩)
    · have : 0 < (s₀ - s_a) / (n + 2 : ℝ) := div_pos (sub_pos.mpr hsa_lt) (by positivity)
      linarith
    · have hle : (s₀ - s_a) / (n + 2 : ℝ) ≤ (s₀ - s_a) / 2 :=
        div_le_div_of_nonneg_left (sub_pos.mpr hsa_lt).le (by norm_num) (by linarith)
      linarith
  have hsb_cl : g s_b ∈ closure U := by
    have ht : Tendsto (fun n : ℕ ↦ g (s_b - (s_b - s₀) / (n + 2 : ℝ)))
        atTop (𝓝 (g s_b)) := by
      have h1 : Tendsto (fun n : ℕ ↦ s_b - (s_b - s₀) / (n + 2 : ℝ))
          atTop (𝓝 (s_b - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [sub_zero] at h1; exact hg.continuousAt.tendsto.comp h1
    refine mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ hopen_in _ ⟨?_, ?_⟩)
    · have hle : (s_b - s₀) / (n + 2 : ℝ) ≤ (s_b - s₀) / 2 :=
        div_le_div_of_nonneg_left (sub_pos.mpr hsb_gt).le (by norm_num) (by linarith)
      linarith
    · have : 0 < (s_b - s₀) / (n + 2 : ℝ) := div_pos (sub_pos.mpr hsb_gt) (by positivity)
      linarith
  exact ⟨s_a, s_b, hsa_mem.1.1, hsa_lt, hsb_gt, hsb_mem.1.2, hopen_in,
    ⟨hsa_cl, hU.interior_eq.symm ▸ hsa_mem.2⟩,
    ⟨hsb_cl, hU.interior_eq.symm ▸ hsb_mem.2⟩⟩

/-- Existence of an initial weak bigon whenever `f '' L₀` crosses `⋃ γ : Γ, γ • L₀`. -/
theorem exists_bigon_of_crossing {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀),
        ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (hf_trans : IsTransversePeriodicCurve Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)))
    (hne : (curveCrossings Γ h₀ (f '' Set.range (geodesicLine h₀))).Nonempty) :
    ∃ (γ₀ : Γ) (a b : ℝ), IsWeakBigon h₀ τ₀ f 1 γ₀ a b := by
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  have hc_cont : Continuous c :=
    f.continuous.comp ((isometry_geodesicLine h₀).continuous.comp
      (continuous_id.mul continuous_const))
  rw [curveCrossings_def] at hne
  obtain ⟨z₀, ⟨_, ⟨s₀, rfl⟩, rfl⟩, γ₀, hγ₀⟩ := hne
  set t₀ := s₀ / τ₀
  have hct₀ : c t₀ ∈ γ₀ • Set.range (geodesicLine h₀) := by
    simpa [c, t₀, div_mul_cancel₀ _ hτ₀.ne'] using hγ₀
  obtain ⟨t_a, t_b, htab, hta, htb⟩ : ∃ t_a t_b : ℝ, t_a < t_b ∧
      c t_a ∈ γ₀ • Set.range (geodesicLine h₀) ∧
      c t_b ∈ γ₀ • Set.range (geodesicLine h₀) := by
    by_cases hmem : γ₀ ∈ Subgroup.zpowers g₀
    · obtain ⟨k, rfl⟩ := hmem
      refine ⟨t₀, t₀ + 1, by linarith, hct₀, ?_⟩
      rw [show c (t₀ + 1) = g₀ • c t₀ from by
        simpa using zpow_smul_curve_param hg₀ f hf_eq 1 t₀]
      rw [zpow_smul_range_geodesicLine hg₀ k] at hct₀ ⊢
      have h1 := zpow_smul_range_geodesicLine hg₀ 1
      rw [zpow_one] at h1; exact h1 ▸ ⟨c t₀, hct₀, rfl⟩
    · set k : PSL(2, ℝ) := (γ₀ : PSL(2, ℝ)) * h₀
      set φ : ℂ → ℝ :=
        fun u ↦ TauCeti.cross2 (chordEnd k - chordStart k) (u - chordStart k)
      have hφ_cont : Continuous φ := by simp only [φ, TauCeti.cross2_def]; fun_prop
      have hφ_eq (t : ℝ) :
          φ (kleinVal (c t)) = 0 ↔ c t ∈ γ₀ • Set.range (geodesicLine h₀) := by
        dsimp only [φ]
        rw [kleinVal_def, chordStart_def, chordEnd_def,
          ← mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero k (c t)]
        change c t ∈ Set.range (geodesicLine ((γ₀ : PSL(2, ℝ)) * h₀)) ↔ _
        rw [← smul_geodesicLine_range]; rfl
      have hct₀_C : c t₀ ∈ f '' Set.range (geodesicLine h₀) :=
        ⟨geodesicLine h₀ (t₀ * τ₀), ⟨t₀ * τ₀, rfl⟩, rfl⟩
      obtain ⟨r, hr, u, v, -, -, hcr_u, hcr_v, hloc⟩ :=
        hf_trans.local_segment γ₀ (c t₀) hct₀_C hct₀
      have hφ_c0 : φ (kleinVal (c t₀)) = 0 := (hφ_eq t₀).mpr hct₀
      have hmem_seg_c0 : kleinVal (c t₀) ∈ segment ℝ u v :=
        ((Set.ext_iff.mp hloc (kleinVal (c t₀))).mp
          ⟨mem_ball_self hr, ⟨c t₀, hct₀_C, rfl⟩⟩).2
      have hpoint_sign (w : ℂ) (hw_ne : w ≠ kleinVal (c t₀)) (hwS : w ∈ segment ℝ u v) :
          ∃ t₁ : ℝ, (0 < φ w → 0 < φ (kleinVal (c t₁))) ∧
            (φ w < 0 → φ (kleinVal (c t₁)) < 0) := by
        set d := dist w (kleinVal (c t₀))
        have hd : 0 < d := dist_pos.mpr hw_ne
        set l' : ℝ := min (1 / 2) (r / (2 * d))
        have hl' : 0 < l' := lt_min (by norm_num) (by positivity)
        have hl'1 : l' ≤ 1 := (min_le_left _ _).trans (by norm_num)
        set w' : ℂ := (1 - l') • kleinVal (c t₀) + l' • w
        have hw'_S : w' ∈ segment ℝ u v :=
          (convex_segment u v) hmem_seg_c0 hwS (sub_nonneg.mpr hl'1) hl'.le (sub_add_cancel 1 l')
        have hw'_B : w' ∈ ball (kleinVal (c t₀)) r := by
          rw [mem_ball, Complex.dist_eq,
            show w' - kleinVal (c t₀) = l' • (w - kleinVal (c t₀)) by
              simp only [w', Complex.real_smul]; push_cast; ring,
            norm_smul, Real.norm_of_nonneg hl'.le, ← Complex.dist_eq]
          have h2 := (le_div_iff₀ (by positivity)).mp (min_le_right (1 / 2) (r / (2 * d)))
          linarith
        obtain ⟨z₁, ⟨_, ⟨s₁, rfl⟩, rfl⟩, hz₁⟩ :=
          ((Set.ext_iff.mp hloc w').mpr ⟨hw'_B, hw'_S⟩).2
        have hφw' : φ w' = l' * φ w := by
          have haff : φ w' = (1 - l') * φ (kleinVal (c t₀)) + l' * φ w := by
            simp only [φ, w', TauCeti.cross2_def, Complex.add_re, Complex.add_im, Complex.sub_re,
              Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
          rw [haff, hφ_c0, mul_zero, zero_add]
        have hEq1 : kleinVal (c (s₁ / τ₀)) = w' := by
          simpa [c, kleinVal_def, div_mul_cancel₀ _ hτ₀.ne'] using hz₁
        exact ⟨s₁ / τ₀, fun hp ↦ by rw [hEq1, hφw']; positivity,
          fun hn ↦ by rw [hEq1, hφw']; exact mul_neg_of_pos_of_neg hl' hn⟩
      have hlim := tendsto_kleinVal_param (h₀ := h₀) hτ₀
        (exists_bound_dist_of_equivariant_cocompact Γ f hf_eq)
      have hcont_φc : Continuous (fun t : ℝ ↦ φ (kleinVal (c t))) :=
        hφ_cont.comp (continuous_subtype_val.comp (kleinHomeomorph.continuous.comp hc_cont))
      have hlim_top := hφ_cont.continuousAt.tendsto.comp hlim.1
      have hlim_bot := hφ_cont.continuousAt.tendsto.comp hlim.2
      rcases same_side_endpoints_of_not_mem_zpowers hτ₀ hg₀ hδ hsep hmem with
        ⟨hpos0, hpos1⟩ | ⟨hneg0, hneg1⟩
      · obtain ⟨t₁, -, hφt₁⟩ :=
          hpoint_sign u (fun h ↦ hcr_u.ne (h ▸ hφ_c0)) (left_mem_segment ℝ u v)
        have ht₁_neg : φ (kleinVal (c t₁)) < 0 := hφt₁ hcr_u
        obtain ⟨t_R, hφR, ht_R⟩ :=
          ((hlim_top.eventually (Ioi_mem_nhds hpos1)).and (eventually_gt_atTop t₁)).exists
        obtain ⟨t_L, hφL, ht_L⟩ :=
          ((hlim_bot.eventually (Ioi_mem_nhds hpos0)).and (eventually_lt_atBot t₁)).exists
        obtain ⟨ta, htaI, hφa⟩ :=
          intermediate_value_Icc' ht_L.le hcont_φc.continuousOn ⟨ht₁_neg.le, hφL.le⟩
        obtain ⟨tb, htbI, hφb⟩ :=
          intermediate_value_Icc ht_R.le hcont_φc.continuousOn ⟨ht₁_neg.le, hφR.le⟩
        exact ⟨ta, tb, (lt_of_le_of_ne htaI.2 fun h ↦ ht₁_neg.ne (h ▸ hφa)).trans
          (lt_of_le_of_ne htbI.1 fun h ↦ ht₁_neg.ne (h.symm ▸ hφb)),
          (hφ_eq ta).mp hφa, (hφ_eq tb).mp hφb⟩
      · obtain ⟨t₁, hφt₁, -⟩ :=
          hpoint_sign v (fun h ↦ hcr_v.ne' (h ▸ hφ_c0)) (right_mem_segment ℝ u v)
        have ht₁_pos : 0 < φ (kleinVal (c t₁)) := hφt₁ hcr_v
        obtain ⟨t_R, hφR, ht_R⟩ :=
          ((hlim_top.eventually (Iio_mem_nhds hneg1)).and (eventually_gt_atTop t₁)).exists
        obtain ⟨t_L, hφL, ht_L⟩ :=
          ((hlim_bot.eventually (Iio_mem_nhds hneg0)).and (eventually_lt_atBot t₁)).exists
        obtain ⟨ta, htaI, hφa⟩ :=
          intermediate_value_Icc ht_L.le hcont_φc.continuousOn ⟨hφL.le, ht₁_pos.le⟩
        obtain ⟨tb, htbI, hφb⟩ :=
          intermediate_value_Icc' ht_R.le hcont_φc.continuousOn ⟨hφR.le, ht₁_pos.le⟩
        exact ⟨ta, tb, (lt_of_le_of_ne htaI.2 fun h ↦ ht₁_pos.ne' (h ▸ hφa)).trans
          (lt_of_le_of_ne htbI.1 fun h ↦ ht₁_pos.ne' (h.symm ▸ hφb)),
          (hφ_eq ta).mp hφa, (hφ_eq tb).mp hφb⟩
  set S := {t ∈ Ioc t_a t_b | c t ∈ γ₀ • Set.range (geodesicLine h₀)}
  have hS_fin : S.Finite :=
    (finite_crossings_Icc hτ₀ hg₀ f hf_eq hf_trans.finite_orbits t_a t_b).subset
      fun t ht ↦ ⟨⟨ht.1.1.le, ht.1.2⟩, γ₀, ht.2⟩
  set b := hS_fin.toFinset.min' (hS_fin.toFinset_nonempty.mpr ⟨t_b, ⟨htab, le_rfl⟩, htb⟩)
  have hb_mem : b ∈ S := hS_fin.mem_toFinset.mp (Finset.min'_mem _ _)
  refine ⟨γ₀, t_a, b, hb_mem.1.1, by simpa using hta, by simpa using hb_mem.2,
    fun t ht hseg ↦ ?_⟩
  have htL : c t ∈ γ₀ • Set.range (geodesicLine h₀) := by
    have hconv : Convex ℝ (kleinVal '' (γ₀ • Set.range (geodesicLine h₀))) := by
      change Convex ℝ ((fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) ''
        ((γ₀ : PSL(2, ℝ)) • Set.range (geodesicLine h₀)))
      rw [smul_geodesicLine_range, image_kleinHomeomorph_range_geodesicLine]
      exact convex_openSegment _ _
    obtain ⟨w, hw, hwEq⟩ := hconv.segment_subset ⟨c t_a, hta, rfl⟩ ⟨c b, hb_mem.2, rfl⟩
      (by simpa using hseg)
    have hwc : w = c t := kleinHomeomorph.injective (Subtype.ext hwEq)
    exact hwc ▸ hw
  have hble : b ≤ t :=
    Finset.min'_le _ t (hS_fin.mem_toFinset.mpr ⟨⟨ht.1, ht.2.le.trans hb_mem.1.2⟩, htL⟩)
  linarith [ht.2]

/-- A hyperbolic translation `g₀` preserves the left half-plane of its axis `geodesicLine h₀`. -/
theorem g₀_preserves_leftHalfPlane {Γ : Subgroup PSL(2, ℝ)} {h₀ : PSL(2, ℝ)} {τ₀ : ℝ}
    {g₀ : Γ} (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹) (z : ℍ) :
    g₀ • z ∈ leftHalfPlane h₀ ↔ z ∈ leftHalfPlane h₀ := by
  obtain ⟨⟨t, r⟩, rfl⟩ := (fermiCoord h₀).surjective z
  change (g₀ : PSL(2, ℝ)) • fermiCoord h₀ (t, r) ∈ leftHalfPlane h₀ ↔ _
  rw [hg₀, ← fermiCoord_add_fst, fermiCoord_mem_leftHalfPlane_iff,
    fermiCoord_mem_leftHalfPlane_iff]

/-- Two points on opposite sides of a geodesic chord span a vector transverse to the chord. -/
theorem cross2_nonzero_of_local_segment {g : PSL(2, ℝ)} {u v : ℂ}
    (hu : TauCeti.cross2 (chordEnd g - chordStart g) (u - chordStart g) < 0)
    (hv : 0 < TauCeti.cross2 (chordEnd g - chordStart g) (v - chordStart g)) :
    TauCeti.cross2 (v - u) (chordEnd g - chordStart g) ≠ 0 := by
  have hsub : TauCeti.cross2 (chordEnd g - chordStart g) (v - u) =
      TauCeti.cross2 (chordEnd g - chordStart g) (v - chordStart g) -
      TauCeti.cross2 (chordEnd g - chordStart g) (u - chordStart g) := by
    simp only [TauCeti.cross2_def, Complex.sub_re, Complex.sub_im]; ring
  have hanti : TauCeti.cross2 (v - u) (chordEnd g - chordStart g) =
      -TauCeti.cross2 (chordEnd g - chordStart g) (v - u) := by
    simp only [TauCeti.cross2_def]; ring
  linarith

/-- A point on `segment ℝ u v` lying on the chord line while `u, v` lie on strictly opposite
sides lies in `openSegment ℝ u v`. -/
theorem mem_openSegment_of_cross2_opp {g : PSL(2, ℝ)} {p u v : ℂ}
    (hp : p ∈ segment ℝ u v)
    (hp0 : TauCeti.cross2 (chordEnd g - chordStart g) (p - chordStart g) = 0)
    (hu : TauCeti.cross2 (chordEnd g - chordStart g) (u - chordStart g) < 0)
    (hv : 0 < TauCeti.cross2 (chordEnd g - chordStart g) (v - chordStart g)) :
    p ∈ openSegment ℝ u v := by
  obtain ⟨t, ht, hpt⟩ := segment_eq_image' ℝ u v ▸ hp
  refine openSegment_eq_image' ℝ u v ▸ ⟨t, ⟨lt_of_le_of_ne ht.1 fun h0 ↦
      hu.ne (by simpa [← hpt, ← h0] using hp0),
    lt_of_le_of_ne ht.2 fun h1 ↦ hv.ne' (by simpa [← hpt, h1] using hp0)⟩, hpt⟩

/-- A continuous function `φ : ℝ → ℝ` vanishing at `t₀` and injective on `[t₀ - η, t₀ + η]`
cannot be strictly positive at both `t₀ - η` and `t₀ + η`. -/
theorem not_both_pos_of_injOn_Icc {φ : ℝ → ℝ} {t₀ η : ℝ} (hη : 0 < η)
    (hcont : Continuous φ) (hinj : Set.InjOn φ (Icc (t₀ - η) (t₀ + η))) (h0 : φ t₀ = 0)
    (hL : 0 < φ (t₀ - η)) (hR : 0 < φ (t₀ + η)) : False := by
  set y := min (φ (t₀ - η)) (φ (t₀ + η)) / 2
  have hy_pos : 0 < y := half_pos (lt_min hL hR)
  obtain ⟨s₁, hs₁, hφ₁⟩ := intermediate_value_Icc' (by linarith : t₀ - η ≤ t₀)
    hcont.continuousOn (show y ∈ Icc (φ t₀) (φ (t₀ - η)) from
      ⟨by linarith, by dsimp only [y]; linarith [min_le_left (φ (t₀ - η)) (φ (t₀ + η))]⟩)
  obtain ⟨s₂, hs₂, hφ₂⟩ := intermediate_value_Icc (by linarith : t₀ ≤ t₀ + η)
    hcont.continuousOn (show y ∈ Icc (φ t₀) (φ (t₀ + η)) from
      ⟨by linarith, by dsimp only [y]; linarith [min_le_right (φ (t₀ - η)) (φ (t₀ + η))]⟩)
  have hs₁_lt : s₁ < t₀ :=
    lt_of_le_of_ne hs₁.2 fun h ↦ hy_pos.ne' (hφ₁.symm.trans (h ▸ h0))
  have hs₂_gt : t₀ < s₂ :=
    lt_of_le_of_ne hs₂.1 fun h ↦ hy_pos.ne' (hφ₂.symm.trans (h.symm ▸ h0))
  have heq := hinj ⟨hs₁.1, hs₁.2.trans (by linarith)⟩
    ⟨(by linarith : t₀ - η ≤ t₀).trans hs₂.1, hs₂.2⟩ (hφ₁.trans hφ₂.symm)
  linarith

/-- Near a transverse crossing `γ₁ • c t₀ ∈ γ₂ • L₀`, the signed perpendicular coordinate
`t ↦ (T (kleinVal (γ₁ • c t))).re` is injective on a small interval `[t₀ - η, t₀ + η]`. -/
theorem local_re_injOn_of_transverse {Γ : Subgroup PSL(2, ℝ)} {g₀ : Γ} {h₀ : PSL(2, ℝ)}
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (f : ℍ ≃ₜ ℍ)
    (hf_trans : IsTransversePeriodicCurve Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)))
    (γ₁ γ₂ : Γ) (flip : Bool) {t₀ : ℝ}
    (ht₀ : γ₁ • f (geodesicLine h₀ (t₀ * τ₀)) ∈ γ₂ • Set.range (geodesicLine h₀)) :
    ∃ η > (0 : ℝ), Set.InjOn
      (fun t : ℝ ↦ (chordToVertical ((γ₂ : PSL(2, ℝ)) * h₀) flip
        (kleinVal (γ₁ • f (geodesicLine h₀ (t * τ₀))))).re)
      (Icc (t₀ - η) (t₀ + η)) := by
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  set k₂ : PSL(2, ℝ) := (γ₂ : PSL(2, ℝ)) * h₀
  set T : ℂ ≃ₜ ℂ := chordToVertical k₂ flip
  have hc_mem (s : ℝ) : c s ∈ f '' Set.range (geodesicLine h₀) :=
    ⟨geodesicLine h₀ (s * τ₀), ⟨s * τ₀, rfl⟩, rfl⟩
  obtain ⟨r, hr, u, v, -, -, hcr_u, hcr_v, hloc⟩ :=
    local_segment_smul hf_trans γ₁ γ₂ ⟨c t₀, hc_mem t₀, rfl⟩ ht₀
  have hcont : Continuous (fun t : ℝ ↦ kleinVal (γ₁ • c t)) :=
    continuous_subtype_val.comp (kleinHomeomorph.continuous.comp ((continuous_const_smul γ₁).comp
      (f.continuous.comp ((isometry_geodesicLine h₀).continuous.comp
        (continuous_id.mul continuous_const)))))
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt r hr
  refine ⟨η / 2, half_pos hη, fun s hs t ht hEq ↦ ?_⟩
  have hs_ball : kleinVal (γ₁ • c s) ∈ ball (kleinVal (γ₁ • c t₀)) r :=
    hη_ball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have ht_ball : kleinVal (γ₁ • c t) ∈ ball (kleinVal (γ₁ • c t₀)) r :=
    hη_ball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hs_seg : T (kleinVal (γ₁ • c s)) ∈ segment ℝ (T u) (T v) :=
    chordToVertical_image_segment k₂ flip u v ▸
      ⟨kleinVal (γ₁ • c s),
        ((Set.ext_iff.mp hloc _).mp ⟨hs_ball, ⟨γ₁ • c s, ⟨c s, hc_mem s, rfl⟩, rfl⟩⟩).2, rfl⟩
  have ht_seg : T (kleinVal (γ₁ • c t)) ∈ segment ℝ (T u) (T v) :=
    chordToVertical_image_segment k₂ flip u v ▸
      ⟨kleinVal (γ₁ • c t),
        ((Set.ext_iff.mp hloc _).mp ⟨ht_ball, ⟨γ₁ • c t, ⟨c t, hc_mem t, rfl⟩, rfl⟩⟩).2, rfl⟩
  have hre_ne : (T u).re ≠ (T v).re := by
    have hd : 0 < ‖chordEnd k₂ - chordStart k₂‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (chordStart_ne_chordEnd k₂).symm))
    rw [chordToVertical_re, chordToVertical_re]
    cases flip
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro h; have := mul_left_cancel₀ hd.ne' h; linarith
    · simp only [↓reduceIte, neg_mul]
      intro h; have := mul_left_cancel₀ hd.ne' (neg_inj.mp h); linarith
  obtain ⟨α, -, hα⟩ := segment_eq_image' ℝ (T u) (T v) ▸ hs_seg
  obtain ⟨β, -, hβ⟩ := segment_eq_image' ℝ (T u) (T v) ▸ ht_seg
  have hre_α : (T (kleinVal (γ₁ • c s))).re = (T u).re + α * ((T v).re - (T u).re) := by
    rw [← hα]; simp [Complex.real_smul]
  have hre_β : (T (kleinVal (γ₁ • c t))).re = (T u).re + β * ((T v).re - (T u).re) := by
    rw [← hβ]; simp [Complex.real_smul]
  have hαβ : α = β := mul_right_cancel₀ (sub_ne_zero.mpr hre_ne.symm) (by linarith)
  have hT_eq : T (kleinVal (γ₁ • c s)) = T (kleinVal (γ₁ • c t)) := by
    rw [← hα, ← hβ, hαβ]
  exact mul_right_cancel₀ hτ₀.ne' (geodesicLine_injective h₀ (f.injective
    (MulAction.injective γ₁ (kleinHomeomorph.injective (Subtype.ext (T.injective hT_eq))))))

end Helpers

end TauCeti.UpperHalfPlane

end
