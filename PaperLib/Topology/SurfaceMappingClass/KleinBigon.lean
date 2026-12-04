module

public import PaperLib.Topology.SurfaceMappingClass.EquivariantIsotopy
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
public import PaperLib.Topology.SurfaceMappingClass.KleinDisk
public import PaperLib.Topology.SurfaceMappingClass.PlanarBigon

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.LocalSeparation
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.FilledHull

/-!
# Klein-Disk Bigon Geometry and Innermost Bigon Extraction

This module provides the Beltrami–Klein disk geometry, embedded-disk isotopy extension, and
innermost bigon extraction for transverse periodic curves on closed hyperbolic surfaces `Γ \ ℍ`:

- `TauCeti.UpperHalfPlane.curveCrossings`, `crossingOrbits`, `crossingCount`: the crossings of a
  `g₀`-periodic curve `C ⊆ ℍ` with `⋃ γ : Γ, γ • L₀`, their `⟨g₀⟩`-orbits, and their finite count.
- `TauCeti.UpperHalfPlane.IsTransversePeriodicCurve`: invariant packaging a simple `g₀`-periodic
  curve `C ⊆ ℍ` disjoint from its non-`⟨g₀⟩` `Γ`-translates, with finitely many `⟨g₀⟩`-orbits of
  crossings, each locally a transverse Euclidean segment in the Klein disk.
- `TauCeti.UpperHalfPlane.chordToVertical`: rigid complex affine isometry rotating any Klein
  geodesic chord to `{re = 0}`.
- `TauCeti.UpperHalfPlane.extendAmbientIsotopyFromCompact`: standalone extension of a
  boundary-fixing ambient isotopy from a compact domain along an open-interior embedding into a
  `T2Space`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

/-! ### 1. Definitions and Hyperbolic / Klein-Disk Geometry Helpers -/

section Definitions

/-- The set of points on `C ⊆ ℍ` lying on some `Γ`-translate of `Set.range (geodesicLine h₀)`. -/
def curveCrossings (Γ : Subgroup PSL(2, ℝ)) (h₀ : PSL(2, ℝ)) (C : Set ℍ) : Set ℍ :=
  {z ∈ C | ∃ γ : Γ, z ∈ γ • Set.range (geodesicLine h₀)}

/-- Unfolding lemma for `curveCrossings`. -/
theorem curveCrossings_def (Γ : Subgroup PSL(2, ℝ)) (h₀ : PSL(2, ℝ)) (C : Set ℍ) :
    curveCrossings Γ h₀ C = {z ∈ C | ∃ γ : Γ, z ∈ γ • Set.range (geodesicLine h₀)} := (rfl)

/-- The set of `⟨g₀⟩`-orbits of crossings of `C` with `⋃ γ : Γ, γ • L₀`. -/
def crossingOrbits (Γ : Subgroup PSL(2, ℝ)) (g₀ : Γ) (h₀ : PSL(2, ℝ)) (C : Set ℍ) :
    Set (MulAction.orbitRel.Quotient (Subgroup.zpowers g₀) ℍ) :=
  Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g₀) ℍ) '' curveCrossings Γ h₀ C

/-- Unfolding lemma for `crossingOrbits`. -/
theorem crossingOrbits_def (Γ : Subgroup PSL(2, ℝ)) (g₀ : Γ) (h₀ : PSL(2, ℝ)) (C : Set ℍ) :
    crossingOrbits Γ g₀ h₀ C =
      Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g₀) ℍ) '' curveCrossings Γ h₀ C := (rfl)

/-- The number of `⟨g₀⟩`-orbits of crossings of `C` with `⋃ γ : Γ, γ • L₀`. -/
def crossingCount (Γ : Subgroup PSL(2, ℝ)) (g₀ : Γ) (h₀ : PSL(2, ℝ)) (C : Set ℍ) : ℕ :=
  (crossingOrbits Γ g₀ h₀ C).ncard

/-- Unfolding lemma for `crossingCount`. -/
theorem crossingCount_def (Γ : Subgroup PSL(2, ℝ)) (g₀ : Γ) (h₀ : PSL(2, ℝ)) (C : Set ℍ) :
    crossingCount Γ g₀ h₀ C = (crossingOrbits Γ g₀ h₀ C).ncard := (rfl)

/-- A simple `g₀`-periodic curve `C ⊆ ℍ` disjoint from its non-`⟨g₀⟩` `Γ`-translates, with
finitely many `⟨g₀⟩`-orbits of crossings with `⋃ γ : Γ, γ • L₀`, each locally a transverse
Euclidean straight segment in the Beltrami–Klein disk. -/
structure IsTransversePeriodicCurve (Γ : Subgroup PSL(2, ℝ)) (g₀ : Γ) (h₀ : PSL(2, ℝ))
    (C : Set ℍ) : Prop where
  /-- `C` is invariant under `g₀`. -/
  smul_eq : g₀ • C = C
  /-- `C` is disjoint from every `γ • C` with `γ ∉ ⟨g₀⟩`. -/
  disjoint_coset : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ → Disjoint (γ • C) C
  /-- `C` admits a continuous injective `g₀`-periodic parametrization `c : ℝ → ℍ`. -/
  exists_param : ∃ c : ℝ → ℍ, Continuous c ∧ Injective c ∧
    Set.range c = C ∧ ∀ t : ℝ, c (t + 1) = g₀ • c t
  /-- Only finitely many `⟨g₀⟩`-orbits of crossings occur on `C`. -/
  finite_orbits : (crossingOrbits Γ g₀ h₀ C).Finite
  /-- Every crossing `z ∈ C ∩ (γ • L₀)` is locally a transverse Klein Euclidean segment. -/
  local_segment : ∀ (γ : Γ) (z : ℍ), z ∈ C → z ∈ γ • Set.range (geodesicLine h₀) →
    ∃ r > (0 : ℝ), ∃ u v : ℂ,
      u ∈ Metric.ball (0 : ℂ) 1 ∧ v ∈ Metric.ball (0 : ℂ) 1 ∧
      TauCeti.cross2
        ((cayleyBoundary (((γ : PSL(2, ℝ)) * h₀) • (∞ : OnePoint ℝ)) : ℂ) -
          (cayleyBoundary (((γ : PSL(2, ℝ)) * h₀) • ((0 : ℝ) : OnePoint ℝ)) : ℂ))
        (u - (cayleyBoundary (((γ : PSL(2, ℝ)) * h₀) • ((0 : ℝ) : OnePoint ℝ)) : ℂ)) < 0 ∧
      0 < TauCeti.cross2
        ((cayleyBoundary (((γ : PSL(2, ℝ)) * h₀) • (∞ : OnePoint ℝ)) : ℂ) -
          (cayleyBoundary (((γ : PSL(2, ℝ)) * h₀) • ((0 : ℝ) : OnePoint ℝ)) : ℂ))
        (v - (cayleyBoundary (((γ : PSL(2, ℝ)) * h₀) • ((0 : ℝ) : OnePoint ℝ)) : ℂ)) ∧
      Metric.ball (kleinHomeomorph z : ℂ) r ∩
          ((fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) '' C) =
        Metric.ball (kleinHomeomorph z : ℂ) r ∩ segment ℝ u v

end Definitions

section KleinHelpers

/-- Complex coordinate of `z : ℍ` in the Beltrami–Klein disk `ball (0 : ℂ) 1`. -/
@[expose] def kleinVal (z : ℍ) : ℂ := (kleinHomeomorph z : ℂ)

/-- Unfolding lemma for `kleinVal`. -/
theorem kleinVal_def (z : ℍ) : kleinVal z = (kleinHomeomorph z : ℂ) := (rfl)

/-- Backward ideal endpoint of `geodesicLine g` on the unit circle. -/
@[expose] def chordStart (g : PSL(2, ℝ)) : ℂ := (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)

/-- Unfolding lemma for `chordStart`. -/
theorem chordStart_def (g : PSL(2, ℝ)) :
    chordStart g = (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ) := (rfl)

/-- Forward ideal endpoint of `geodesicLine g` on the unit circle. -/
@[expose] def chordEnd (g : PSL(2, ℝ)) : ℂ := (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ)

/-- Unfolding lemma for `chordEnd`. -/
theorem chordEnd_def (g : PSL(2, ℝ)) :
    chordEnd g = (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ) := (rfl)

/-- The two ideal endpoints of a hyperbolic geodesic chord are distinct. -/
theorem chordStart_ne_chordEnd (g : PSL(2, ℝ)) : chordStart g ≠ chordEnd g := fun h ↦
  OnePoint.coe_ne_infty (0 : ℝ) <| by
    have h1 := cayleyBoundary.injective (Circle.coe_injective h)
    simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) h1

/-- Integer power action of a hyperbolic translation `g₀` along its geodesic axis `geodesicLine h₀`.
-/
theorem zpow_smul_geodesicLine {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} {Γ : Subgroup PSL(2, ℝ)} {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹) (k : ℤ) (t : ℝ) :
    (g₀ ^ k) • geodesicLine h₀ t = geodesicLine h₀ (t + k * τ₀) := by
  have h1 : ∀ m : ℤ, ∀ s : ℝ,
      ((g₀ : PSL(2, ℝ)) ^ m) • fermiCoord h₀ (s, 0) = fermiCoord h₀ (s + m * τ₀, 0) := by
    intro m; induction m using Int.induction_on with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [zpow_add, zpow_one, mul_smul, hg₀, ← fermiCoord_add_fst, ← hg₀, ih]
      congr 1; push_cast; ring_nf
    | pred n ih =>
      intro s
      have hinv : (g₀ : PSL(2, ℝ))⁻¹ • fermiCoord h₀ (s, 0) = fermiCoord h₀ (s - τ₀, 0) := by
        have h := fermiCoord_add_fst h₀ (s - τ₀) τ₀ 0
        rw [sub_add_cancel, ← hg₀] at h
        simpa only [inv_smul_smul] using congrArg ((g₀ : PSL(2, ℝ))⁻¹ • ·) h
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, hinv, ih]
      congr 1; push_cast; ring_nf
  simpa only [fermiCoord_zero_snd, Subgroup.smul_def, Subgroup.coe_zpow] using h1 k t

/-- Translating `Set.range (geodesicLine h)` by `g` yields `Set.range (geodesicLine (g * h))`. -/
theorem smul_geodesicLine_range (g h : PSL(2, ℝ)) :
    g • Set.range (geodesicLine h) = Set.range (geodesicLine (g * h)) := by
  ext z; simp only [Set.mem_smul_set, Set.mem_range]
  exact ⟨by rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, (smul_geodesicLine g h t).symm⟩,
    by rintro ⟨t, rfl⟩; exact ⟨geodesicLine h t, ⟨t, rfl⟩, smul_geodesicLine g h t⟩⟩

/-- Any integer power of `g₀` fixes `Set.range (geodesicLine h₀)` setwise. -/
theorem zpow_smul_range_geodesicLine {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} {Γ : Subgroup PSL(2, ℝ)}
    {g₀ : Γ} (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹) (k : ℤ) :
    (g₀ ^ k) • Set.range (geodesicLine h₀) = Set.range (geodesicLine h₀) := by
  ext z; simp only [Set.mem_smul_set, Set.mem_range]
  exact ⟨by rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t + k * τ₀, (zpow_smul_geodesicLine hg₀ k t).symm⟩,
    by rintro ⟨t, rfl⟩; exact ⟨geodesicLine h₀ (t - k * τ₀), ⟨t - k * τ₀, rfl⟩, by
      rw [zpow_smul_geodesicLine hg₀, sub_add_cancel]⟩⟩

/-- A hyperbolic element with positive translation length `τ₀ > 0` is nontrivial. -/
theorem g₀_ne_one_of_pos {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {Γ : Subgroup PSL(2, ℝ)}
    {g₀ : Γ} (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹) : g₀ ≠ 1 := fun h1 ↦ by
  have h := zpow_smul_geodesicLine hg₀ 1 0
  rw [h1, one_zpow, one_smul, Int.cast_one, one_mul, zero_add] at h
  exact hτ₀.ne (geodesicLine_injective h₀ h)

/-- Uniform coset separation implies any `γ` moving `L₀` to meet `L₀` belongs to `⟨g₀⟩`. -/
theorem mem_zpowers_of_inter_axis {Γ : Subgroup PSL(2, ℝ)} {h₀ : PSL(2, ℝ)} {g₀ : Γ}
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀), ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    {γ : Γ} (hinter : (Set.range (geodesicLine h₀) ∩ γ • Set.range (geodesicLine h₀)).Nonempty) :
    γ ∈ Subgroup.zpowers g₀ := by
  by_contra hnot
  obtain ⟨z, hz1, hz2⟩ := hinter
  have := hsep γ hnot z hz1 z hz2
  rw [dist_self] at this; linarith

private lemma g₀_smul_axis_endpoints {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} {Γ : Subgroup PSL(2, ℝ)} {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹) :
    (g₀ : PSL(2, ℝ)) • (h₀ • ((0 : ℝ) : OnePoint ℝ)) = h₀ • ((0 : ℝ) : OnePoint ℝ) ∧
    (g₀ : PSL(2, ℝ)) • (h₀ • (∞ : OnePoint ℝ)) = h₀ • (∞ : OnePoint ℝ) :=
  ⟨by rw [hg₀, mul_smul, mul_smul, inv_smul_smul, dilation_smul_zero],
   by rw [hg₀, mul_smul, mul_smul, inv_smul_smul, dilation_smul_infty]⟩

private lemma fixedPoints_eq_pair_of_fix {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {ξ₁ ξ₂ : OnePoint ℝ} (hne : ξ₁ ≠ ξ₂) (h1 : g • ξ₁ = ξ₁) (h2 : g • ξ₂ = ξ₂) :
    ({repellingFixedPoint hg, attractingFixedPoint hg} : Set (OnePoint ℝ)) = {ξ₁, ξ₂} := by
  rcases (smul_eq_self_iff_of_isHyperbolic hg ξ₁).mp h1 with h1' | h1' <;>
  rcases (smul_eq_self_iff_of_isHyperbolic hg ξ₂).mp h2 with h2' | h2'
  · exact (hne (h1'.trans h2'.symm)).elim
  · rw [← h1', ← h2']
  · rw [← h1', ← h2', pair_comm]
  · exact (hne (h1'.trans h2'.symm)).elim

/-- Uniformly separated translates `L₀` and `γ • L₀` (`γ ∉ ⟨g₀⟩`) have disjoint ideal endpoints. -/
theorem disjoint_endpoints_of_not_mem_zpowers {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀), ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    {γ : Γ} (hγ : γ ∉ Subgroup.zpowers g₀) :
    Disjoint ({chordStart h₀, chordEnd h₀} : Set ℂ)
      ({chordStart ((γ : PSL(2, ℝ)) * h₀), chordEnd ((γ : PSL(2, ℝ)) * h₀)} : Set ℂ) := by
  rw [Set.disjoint_left]; intro u hu1 hu2
  have hg₀_ne : g₀ ≠ 1 := g₀_ne_one_of_pos hτ₀ hg₀
  have hconj_ne : γ * g₀ * γ⁻¹ ≠ 1 := fun h ↦ hg₀_ne <| by
    have := congrArg (fun x ↦ γ⁻¹ * x * γ) h; simpa [mul_assoc] using this
  have hfix0 := g₀_smul_axis_endpoints hg₀
  have hfixc : ∀ ξ : OnePoint ℝ, (g₀ : PSL(2, ℝ)) • ξ = ξ →
      ((γ * g₀ * γ⁻¹ : Γ) : PSL(2, ℝ)) • ((γ : PSL(2, ℝ)) • ξ) = (γ : PSL(2, ℝ)) • ξ := by
    intro ξ hξ; simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [mul_smul, mul_smul, inv_smul_smul, hξ]
  have hne0 : h₀ • ((0 : ℝ) : OnePoint ℝ) ≠ h₀ • (∞ : OnePoint ℝ) := fun h ↦
    OnePoint.coe_ne_infty 0 (by simpa using congrArg (h₀⁻¹ • ·) h)
  have hnec : ((γ : PSL(2, ℝ)) * h₀) • ((0 : ℝ) : OnePoint ℝ) ≠
      ((γ : PSL(2, ℝ)) * h₀) • (∞ : OnePoint ℝ) := fun h ↦
    hne0 (by simpa [mul_smul] using congrArg ((γ : PSL(2, ℝ))⁻¹ • ·) h)
  obtain ⟨ξ, hξ1, hξ2⟩ : ∃ ξ : OnePoint ℝ,
      (g₀ : PSL(2, ℝ)) • ξ = ξ ∧ ((γ * g₀ * γ⁻¹ : Γ) : PSL(2, ℝ)) • ξ = ξ := by
    rcases hu1 with rfl | rfl <;> rcases hu2 with h2 | h2 <;>
      have heq := cayleyBoundary.injective (Circle.coe_injective h2)
    · exact ⟨_, hfix0.1, by rw [heq, mul_smul]; exact hfixc _ hfix0.1⟩
    · exact ⟨_, hfix0.1, by rw [heq, mul_smul]; exact hfixc _ hfix0.2⟩
    · exact ⟨_, hfix0.2, by rw [heq, mul_smul]; exact hfixc _ hfix0.1⟩
    · exact ⟨_, hfix0.2, by rw [heq, mul_smul]; exact hfixc _ hfix0.2⟩
  have hpair := (commute_and_eq_fixedPoints_of_shared_fixedPoint Γ hg₀_ne hconj_ne hξ1 hξ2).2.1
  rw [fixedPoints_eq_pair_of_fix _ hne0 hfix0.1 hfix0.2,
    fixedPoints_eq_pair_of_fix _ hnec (by rw [mul_smul]; exact hfixc _ hfix0.1)
      (by rw [mul_smul]; exact hfixc _ hfix0.2)] at hpair
  have hseg_eq : kleinVal '' Set.range (geodesicLine h₀) =
      kleinVal '' (γ • Set.range (geodesicLine h₀)) := by
    change (fun z : ℍ ↦ (kleinHomeomorph z : ℂ)) '' Set.range (geodesicLine h₀) =
      (fun z : ℍ ↦ (kleinHomeomorph z : ℂ)) '' ((γ : PSL(2, ℝ)) • Set.range (geodesicLine h₀))
    rw [smul_geodesicLine_range, image_kleinHomeomorph_range_geodesicLine,
      image_kleinHomeomorph_range_geodesicLine]
    have h0mem : h₀ • ((0 : ℝ) : OnePoint ℝ) ∈
        ({((γ : PSL(2, ℝ)) * h₀) • ((0 : ℝ) : OnePoint ℝ),
          ((γ : PSL(2, ℝ)) * h₀) • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) :=
      hpair ▸ Or.inl rfl
    have himem : h₀ • (∞ : OnePoint ℝ) ∈
        ({((γ : PSL(2, ℝ)) * h₀) • ((0 : ℝ) : OnePoint ℝ),
          ((γ : PSL(2, ℝ)) * h₀) • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) :=
      hpair ▸ Or.inr rfl
    rcases h0mem with h0' | h0' <;> rcases himem with hi' | hi'
    · exact (hne0 (h0'.trans hi'.symm)).elim
    · rw [h0', hi']
    · rw [h0', hi', openSegment_symm]
    · exact (hne0 (h0'.trans hi'.symm)).elim
  have hmem : kleinVal (geodesicLine h₀ 0) ∈ kleinVal '' (γ • Set.range (geodesicLine h₀)) :=
    hseg_eq ▸ ⟨geodesicLine h₀ 0, ⟨0, rfl⟩, rfl⟩
  obtain ⟨y, hy, hEq⟩ := hmem
  have hy0 : y = geodesicLine h₀ 0 := kleinHomeomorph.injective (Subtype.ext hEq)
  exact hγ (mem_zpowers_of_inter_axis hδ hsep ⟨geodesicLine h₀ 0, ⟨0, rfl⟩, hy0 ▸ hy⟩)

private lemma cross2_ne_zero_of_three_on_sphere {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    TauCeti.cross2 (b - a) (c - a) ≠ 0 := by
  intro h0
  have hns : 0 < Complex.normSq (b - a) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hab.symm)
  set t := ((c - a).re * (b - a).re + (c - a).im * (b - a).im) / Complex.normSq (b - a)
  have hc_eq : c = a + t • (b - a) := by
    have hre : (c - a).re = t * (b - a).re := by
      dsimp [t]; rw [div_mul_eq_mul_div, eq_div_iff hns.ne', Complex.normSq_apply]
      simp only [TauCeti.cross2_def, Complex.sub_re, Complex.sub_im] at h0 ⊢
      linear_combination -(b.im - a.im) * h0
    have him : (c - a).im = t * (b - a).im := by
      dsimp [t]; rw [div_mul_eq_mul_div, eq_div_iff hns.ne', Complex.normSq_apply]
      simp only [TauCeti.cross2_def, Complex.sub_re, Complex.sub_im] at h0 ⊢
      linear_combination (b.re - a.re) * h0
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; linarith [show (c - a).re = c.re - a.re from rfl]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]; linarith [show (c - a).im = c.im - a.im from rfl]
  have ha' : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq, ha]; norm_num
  have hb' : Complex.normSq b = 1 := by rw [Complex.normSq_eq_norm_sq, hb]; norm_num
  have hc' : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc]; norm_num
  have hsq : Complex.normSq c = 1 - t * (1 - t) * Complex.normSq (b - a) := by
    rw [hc_eq]; simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] at ha' hb' ⊢
    linear_combination (1 - t) * ha' + t * hb'
  rcases mul_eq_zero.mp (by nlinarith : t * (1 - t) = 0) with ht0 | ht1
  · exact hac (by simpa [ht0] using hc_eq.symm)
  · exact hbc (by simpa [show t = 1 by linarith] using hc_eq.symm)

/-- For `γ ∉ ⟨g₀⟩`, both ideal endpoints of `L₀` lie strictly on the same side of `γ • L₀`. -/
theorem same_side_endpoints_of_not_mem_zpowers {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀), ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    {γ : Γ} (hγ : γ ∉ Subgroup.zpowers g₀) :
    let k : PSL(2, ℝ) := (γ : PSL(2, ℝ)) * h₀
    (0 < TauCeti.cross2 (chordEnd k - chordStart k) (chordStart h₀ - chordStart k) ∧
     0 < TauCeti.cross2 (chordEnd k - chordStart k) (chordEnd h₀ - chordStart k)) ∨
    (TauCeti.cross2 (chordEnd k - chordStart k) (chordStart h₀ - chordStart k) < 0 ∧
     TauCeti.cross2 (chordEnd k - chordStart k) (chordEnd h₀ - chordStart k) < 0) := by
  intro k
  set φ : ℂ → ℝ := fun u ↦ TauCeti.cross2 (chordEnd k - chordStart k) (u - chordStart k)
  have hφ_cont : Continuous φ := by simp only [φ, TauCeti.cross2_def]; fun_prop
  have hdisj := disjoint_endpoints_of_not_mem_zpowers hτ₀ hg₀ hδ hsep hγ
  have hne0 : φ (chordStart h₀) ≠ 0 := cross2_ne_zero_of_three_on_sphere (by simp [chordStart_def])
    (by simp [chordEnd_def]) (by simp [chordStart_def]) (chordStart_ne_chordEnd k)
    (fun h ↦ Set.disjoint_left.mp hdisj (Or.inl rfl) (Or.inl h.symm))
    (fun h ↦ Set.disjoint_left.mp hdisj (Or.inl rfl) (Or.inr h.symm))
  have hne1 : φ (chordEnd h₀) ≠ 0 := cross2_ne_zero_of_three_on_sphere (by simp [chordStart_def])
    (by simp [chordEnd_def]) (by simp [chordEnd_def]) (chordStart_ne_chordEnd k)
    (fun h ↦ Set.disjoint_left.mp hdisj (Or.inr rfl) (Or.inl h.symm))
    (fun h ↦ Set.disjoint_left.mp hdisj (Or.inr rfl) (Or.inr h.symm))
  have hline_ne : ∀ t : ℝ, φ (kleinVal (geodesicLine h₀ t)) ≠ 0 := fun t h0 ↦ by
    have hm := (mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero k _).mpr h0
    rw [← smul_geodesicLine_range] at hm
    have := hsep γ hγ (geodesicLine h₀ t) ⟨t, rfl⟩ (geodesicLine h₀ t) hm
    rw [dist_self] at this; linarith
  have hcont_t : Continuous (fun t : ℝ ↦ φ (kleinVal (geodesicLine h₀ t))) :=
    hφ_cont.comp (continuous_subtype_val.comp
      (kleinHomeomorph.continuous.comp (isometry_geodesicLine h₀).continuous))
  have htop := hφ_cont.continuousAt.tendsto.comp (tendsto_kleinHomeomorph_geodesicLine_atTop h₀)
  have hbot := hφ_cont.continuousAt.tendsto.comp (tendsto_kleinHomeomorph_geodesicLine_atBot h₀)
  rcases lt_or_gt_of_ne (hline_ne 0) with hneg | hpos
  · right
    have hall : ∀ t : ℝ, φ (kleinVal (geodesicLine h₀ t)) < 0 := fun t ↦ by
      by_contra hge; push Not at hge
      rcases le_total 0 t with h0t | ht0
      · obtain ⟨s, -, hs⟩ := intermediate_value_Icc h0t hcont_t.continuousOn ⟨hneg.le, hge⟩
        exact hline_ne s hs
      · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' ht0 hcont_t.continuousOn ⟨hneg.le, hge⟩
        exact hline_ne s hs
    exact ⟨lt_of_le_of_ne (le_of_tendsto hbot (Eventually.of_forall fun t ↦ (hall t).le)) hne0,
      lt_of_le_of_ne (le_of_tendsto htop (Eventually.of_forall fun t ↦ (hall t).le)) hne1⟩
  · left
    have hall : ∀ t : ℝ, 0 < φ (kleinVal (geodesicLine h₀ t)) := fun t ↦ by
      by_contra hle; push Not at hle
      rcases le_total 0 t with h0t | ht0
      · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' h0t hcont_t.continuousOn ⟨hle, hpos.le⟩
        exact hline_ne s hs
      · obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht0 hcont_t.continuousOn ⟨hle, hpos.le⟩
        exact hline_ne s hs
    exact ⟨lt_of_le_of_ne (ge_of_tendsto hbot (Eventually.of_forall fun t ↦ (hall t).le)) hne0.symm,
      lt_of_le_of_ne (ge_of_tendsto htop (Eventually.of_forall fun t ↦ (hall t).le)) hne1.symm⟩

private def chordRotFactor (g : PSL(2, ℝ)) (flip : Bool) : ℂ :=
  let d : ℂ := chordEnd g - chordStart g
  let u₀ : ℂ := -Complex.I * ((‖d‖⁻¹ : ℝ) • starRingEnd ℂ d)
  if flip then -u₀ else u₀

private lemma norm_chordRotFactor (g : PSL(2, ℝ)) (flip : Bool) :
    ‖chordRotFactor g flip‖ = 1 := by
  have hd : 0 < ‖chordEnd g - chordStart g‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (chordStart_ne_chordEnd g).symm)
  have hu : ‖-Complex.I * ((‖chordEnd g - chordStart g‖⁻¹ : ℝ) •
      starRingEnd ℂ (chordEnd g - chordStart g))‖ = 1 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le), Complex.norm_conj, inv_mul_cancel₀ hd.ne']
  cases flip
  · simpa [chordRotFactor] using hu
  · simpa [chordRotFactor, norm_neg] using hu

/-- Rigid complex affine isometry rotating the Klein chord of `geodesicLine g` onto `{re = 0}` and
mapping the `cross2 > 0` side (if `flip = false`) or `cross2 < 0` side (if `flip = true`) onto
`{re > 0}`. -/
def chordToVertical (g : PSL(2, ℝ)) (flip : Bool) : ℂ ≃ₜ ℂ :=
  (Homeomorph.subRight (chordStart g)).trans
    (Homeomorph.mulLeft₀ (chordRotFactor g flip)
      (norm_pos_iff.mp (by rw [norm_chordRotFactor]; exact zero_lt_one)))

/-- Real part formula for `chordToVertical`. -/
theorem chordToVertical_re (g : PSL(2, ℝ)) (flip : Bool) (z : ℂ) :
    (chordToVertical g flip z).re =
      (if flip then -(‖chordEnd g - chordStart g‖⁻¹) else ‖chordEnd g - chordStart g‖⁻¹) *
        TauCeti.cross2 (chordEnd g - chordStart g) (z - chordStart g) := by
  change (chordRotFactor g flip * (z - chordStart g)).re = _
  have h1 : ((-Complex.I * ((‖chordEnd g - chordStart g‖⁻¹ : ℝ) •
      starRingEnd ℂ (chordEnd g - chordStart g))) * (z - chordStart g)).re =
      ‖chordEnd g - chordStart g‖⁻¹ *
        TauCeti.cross2 (chordEnd g - chordStart g) (z - chordStart g) := by
    simp only [TauCeti.cross2_def, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
  cases flip
  · simpa [chordRotFactor] using h1
  · dsimp only [chordRotFactor]; rw [ite_eq_left rfl, neg_mul, Complex.neg_re, h1]; simp

/-- `chordToVertical` is an Euclidean isometry of `ℂ`. -/
@[simp]
theorem chordToVertical_dist (g : PSL(2, ℝ)) (flip : Bool) (z w : ℂ) :
    dist (chordToVertical g flip z) (chordToVertical g flip w) = dist z w := by
  rw [Complex.dist_eq, Complex.dist_eq]
  change ‖chordRotFactor g flip * (z - chordStart g) -
      chordRotFactor g flip * (w - chordStart g)‖ = ‖z - w‖
  rw [← mul_sub, show (z - chordStart g) - (w - chordStart g) = z - w by ring, norm_mul,
    norm_chordRotFactor, one_mul]

/-- `chordToVertical` maps Euclidean balls to Euclidean balls of the same radius. -/
theorem chordToVertical_image_ball (g : PSL(2, ℝ)) (flip : Bool) (z : ℂ) (r : ℝ) :
    chordToVertical g flip '' ball z r = ball (chordToVertical g flip z) r := by
  ext w; simp only [mem_image, mem_ball]
  exact ⟨by rintro ⟨u, hu, rfl⟩; rwa [chordToVertical_dist], fun hw ↦
    ⟨(chordToVertical g flip).symm w, by
      rwa [← chordToVertical_dist g flip, (chordToVertical g flip).apply_symm_apply],
      (chordToVertical g flip).apply_symm_apply w⟩⟩

/-- `chordToVertical` preserves Euclidean segments. -/
theorem chordToVertical_image_segment (g : PSL(2, ℝ)) (flip : Bool) (a b : ℂ) :
    chordToVertical g flip '' segment ℝ a b =
      segment ℝ (chordToVertical g flip a) (chordToVertical g flip b) := by
  have haff (t : ℝ) : chordToVertical g flip ((1 - t) • a + t • b) =
      (1 - t) • chordToVertical g flip a + t • chordToVertical g flip b := by
    change chordRotFactor g flip * (((1 - t) • a + t • b) - chordStart g) =
      (1 - t) • (chordRotFactor g flip * (a - chordStart g)) +
        t • (chordRotFactor g flip * (b - chordStart g))
    simp only [Complex.real_smul]; push_cast; ring
  ext w; simp only [mem_image, segment_eq_image]
  exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (haff t).symm⟩,
    by rintro ⟨t, ht, rfl⟩; exact ⟨(1 - t) • a + t • b, ⟨t, ht, rfl⟩, haff t⟩⟩

/-- Ideal boundary limits of `kleinVal (f (geodesicLine h₀ (t * τ₀)))` as `t → ±∞`. -/
theorem tendsto_kleinVal_param {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {f : ℍ ≃ₜ ℍ} (hf_bdd : ∃ M₀ : ℝ, ∀ z : ℍ, dist z (f z) ≤ M₀) :
    Tendsto (fun t : ℝ ↦ kleinVal (f (geodesicLine h₀ (t * τ₀)))) atTop (𝓝 (chordEnd h₀)) ∧
    Tendsto (fun t : ℝ ↦ kleinVal (f (geodesicLine h₀ (t * τ₀)))) atBot (𝓝 (chordStart h₀)) := by
  let E := kleinClosedExtension f hf_bdd
  have htop0 : Tendsto (fun t : ℝ ↦ (⟨kleinVal (geodesicLine h₀ (t * τ₀)),
      ball_subset_closedBall (kleinHomeomorph _).2⟩ : closedBall (0 : ℂ) 1))
      atTop (𝓝 ⟨chordEnd h₀, mem_closedBall_zero_iff.mpr (by simp [chordEnd_def])⟩) :=
    tendsto_subtype_rng.mpr ((tendsto_kleinHomeomorph_geodesicLine_atTop h₀).comp
      (tendsto_id.atTop_mul_const hτ₀))
  have hbot0 : Tendsto (fun t : ℝ ↦ (⟨kleinVal (geodesicLine h₀ (t * τ₀)),
      ball_subset_closedBall (kleinHomeomorph _).2⟩ : closedBall (0 : ℂ) 1))
      atBot (𝓝 ⟨chordStart h₀, mem_closedBall_zero_iff.mpr (by simp [chordStart_def])⟩) :=
    tendsto_subtype_rng.mpr ((tendsto_kleinHomeomorph_geodesicLine_atBot h₀).comp
      (tendsto_id.atBot_mul_const hτ₀))
  refine ⟨?_, ?_⟩
  · have h1 := (continuous_subtype_val.comp E.continuous).continuousAt.tendsto.comp htop0
    have hE1 : ((Subtype.val ∘ E) ⟨chordEnd h₀,
        mem_closedBall_zero_iff.mpr (by simp [chordEnd_def])⟩) = chordEnd h₀ :=
      congrArg Subtype.val (kleinClosedExtension_apply_sphere f hf_bdd
        (u := ⟨chordEnd h₀, mem_closedBall_zero_iff.mpr (by simp [chordEnd_def])⟩)
        (by simp [chordEnd_def]))
    exact (hE1 ▸ h1).congr fun t ↦ by
      simpa only [kleinVal_def, Function.comp_apply] using
        kleinClosedExtension_apply_ball f hf_bdd (geodesicLine h₀ (t * τ₀))
  · have h1 := (continuous_subtype_val.comp E.continuous).continuousAt.tendsto.comp hbot0
    have hE0 : ((Subtype.val ∘ E) ⟨chordStart h₀,
        mem_closedBall_zero_iff.mpr (by simp [chordStart_def])⟩) = chordStart h₀ :=
      congrArg Subtype.val (kleinClosedExtension_apply_sphere f hf_bdd
        (u := ⟨chordStart h₀, mem_closedBall_zero_iff.mpr (by simp [chordStart_def])⟩)
        (by simp [chordStart_def]))
    exact (hE0 ▸ h1).congr fun t ↦ by
      simpa only [kleinVal_def, Function.comp_apply] using
        kleinClosedExtension_apply_ball f hf_bdd (geodesicLine h₀ (t * τ₀))

/-- Any Jordan curve contained in `ball (0 : ℂ) 1` has its filled hull contained in `ball 0 1`. -/
theorem filledHull_subset_ball_one {J : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hJ_ball : J ⊆ ball (0 : ℂ) 1) : TauCeti.filledHull J ⊆ ball (0 : ℂ) 1 := by
  obtain ⟨w, hwJ, hmax⟩ := hJ.isCompact.exists_isMaxOn hJ.nonempty continuous_norm.continuousOn
  have hr : ‖w‖ < 1 := mem_ball_zero_iff.mp (hJ_ball hwJ)
  have hsub : J ⊆ closedBall (0 : ℂ) ‖w‖ := fun z hz ↦ mem_closedBall_zero_iff.mpr (hmax hz)
  have hsp : closedBall (0 : ℂ) ‖w‖ = TauCeti.filledHull (sphere (0 : ℂ) ‖w‖) :=
    (TauCeti.filledHull_sphere (0 : ℂ) (norm_nonneg w)).symm
  exact (hsp ▸ TauCeti.filledHull_filledHull (sphere (0 : ℂ) ‖w‖) ▸
    TauCeti.filledHull_mono (hsp ▸ hsub)).trans (closedBall_subset_ball hr)

/-- A `PSL(2, ℝ)` action conjugated to `ball (0 : ℂ) 1` preserves `filledHull` of any Jordan curve
contained in `ball (0 : ℂ) 1`. -/
theorem klein_smul_filledHull (g : PSL(2, ℝ)) {J : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hJ_ball : J ⊆ ball (0 : ℂ) 1) :
    let J' : Set ℂ := (fun z : ℍ ↦ kleinVal (g • z)) '' (kleinHomeomorph.symm ''
      ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' J))
    TauCeti.IsJordanCurve J' ∧
    (∀ z : ℍ, kleinVal z ∈ TauCeti.filledHull J ↔ kleinVal (g • z) ∈ TauCeti.filledHull J') ∧
    (∀ z : ℍ, kleinVal z ∈ TauCeti.filledHull J \ J ↔
      kleinVal (g • z) ∈ TauCeti.filledHull J' \ J') := by
  classical
  intro J'
  let φ : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 :=
    (kleinHomeomorph.symm.trans (Homeomorph.smul g)).trans kleinHomeomorph
  have hD_ball : TauCeti.filledHull J ⊆ ball (0 : ℂ) 1 := filledHull_subset_ball_one hJ hJ_ball
  let valMap : ball (0 : ℂ) 1 → ℂ := Subtype.val
  have hval_open : IsOpenEmbedding valMap := isOpen_ball.isOpenEmbedding_subtypeVal
  have hJ'_eq : J' = valMap '' (φ '' (valMap ⁻¹' J)) := by
    ext w; simp only [J', φ, valMap, mem_image, mem_preimage, Homeomorph.trans_apply,
      Homeomorph.smul_apply]
    exact ⟨by rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨φ u, ⟨u, hu, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨kleinHomeomorph.symm u, ⟨u, hu, rfl⟩, rfl⟩⟩
  have hJ'_jc : TauCeti.IsJordanCurve J' := by
    let ψ : ℂ → ℂ := fun u ↦ if hu : u ∈ ball (0 : ℂ) 1 then (φ ⟨u, hu⟩ : ℂ) else 0
    have hψ_cont : ContinuousOn ψ J := by
      refine ContinuousOn.mono ?_ hJ_ball
      have hcont : Continuous (fun u : ball (0 : ℂ) 1 ↦ (φ u : ℂ)) :=
        continuous_subtype_val.comp φ.continuous
      exact continuousOn_iff_continuous_domRestrict.mpr
        (hcont.congr fun u ↦ by simp only [domRestrict_apply, ψ, u.2, ↓reduceDIte])
    have hψ_inj : Set.InjOn ψ J := fun x hx y hy hxy ↦ by
      simp only [ψ, hJ_ball hx, hJ_ball hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (φ.injective (Subtype.ext hxy))
    have hψ_im : ψ '' J = J' := by
      rw [hJ'_eq]; ext w; simp only [mem_image, mem_preimage, valMap, ψ]
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨φ ⟨u, hJ_ball hu⟩, ⟨⟨u, hJ_ball hu⟩, hu, rfl⟩,
          by simp [hJ_ball hu]⟩,
        by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u.1, hu, by simp [u.2]⟩⟩
    exact hψ_im ▸ hJ.image hψ_cont hψ_inj
  let U : Set ℂ := valMap '' (φ '' (valMap ⁻¹' (TauCeti.filledHull J \ J)))
  have hU_open : IsOpen U := hval_open.isOpenMap _ (φ.isOpenMap _
    (hJ.isClosed.isOpen_filledHull_sdiff.preimage continuous_subtype_val))
  have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset (by rintro _ ⟨u, -, rfl⟩; exact u.2)
  have hcl_U : closure U = valMap '' (φ '' (valMap ⁻¹' TauCeti.filledHull J)) := by
    have hD_cpt_C : IsCompact (TauCeti.filledHull J) := Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hJ.isClosed.isClosed_filledHull, TauCeti.isBounded_filledHull.mpr hJ.isCompact.isBounded⟩
    have hD_cpt : IsCompact (valMap ⁻¹' TauCeti.filledHull J) :=
      (hval_open.isInducing.isCompact_preimage_iff (by rwa [Subtype.range_coe])).mpr hD_cpt_C
    have hcl_sub : closure (valMap ⁻¹' (TauCeti.filledHull J \ J)) =
        valMap ⁻¹' TauCeti.filledHull J := by
      rw [hval_open.isInducing.closure_eq_preimage_closure_image]
      have him : valMap '' (valMap ⁻¹' (TauCeti.filledHull J \ J)) = TauCeti.filledHull J \ J :=
        Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact sdiff_subset.trans hD_ball)
      rw [him, hJ.closure_filledHull_sdiff]
    refine Subset.antisymm (closure_minimal (image_mono (image_mono (preimage_mono sdiff_subset)))
      ((hD_cpt.image φ.continuous).image continuous_subtype_val).isClosed) ?_
    rw [← hcl_sub, φ.image_closure]; exact image_closure_subset_closure_image continuous_subtype_val
  have hfront : frontier U = J' := by
    rw [frontier, hcl_U, hU_open.interior_eq, hJ'_eq]
    ext w; simp only [U, Set.mem_sdiff, mem_image, mem_preimage]
    constructor
    · rintro ⟨⟨_, ⟨u, huD, rfl⟩, rfl⟩, hnot⟩
      refine ⟨φ u, ⟨u, ?_, rfl⟩, rfl⟩
      by_contra huJ; exact hnot ⟨φ u, ⟨u, ⟨huD, huJ⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, huJ, rfl⟩, rfl⟩
      refine ⟨⟨φ u, ⟨u, TauCeti.subset_filledHull huJ, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨_, ⟨u', hu', rfl⟩, hval⟩
      exact hu'.2 ((φ.injective (Subtype.ext hval)) ▸ huJ)
  have hU_eq : U = TauCeti.filledHull J' \ J' := by
    have h1 := (hfront.symm ▸ hJ'_jc).eq_filledHull_sdiff_of_isOpen_of_isBounded hU_open hU_bdd
    rwa [hfront] at h1
  have hmem_map (S : Set ℂ) (z : ℍ) :
      kleinVal z ∈ S ↔ kleinVal (g • z) ∈ valMap '' (φ '' (valMap ⁻¹' S)) := by
    simp only [mem_image, mem_preimage, valMap, kleinVal_def]
    refine ⟨fun hz ↦ ⟨φ (kleinHomeomorph z), ⟨kleinHomeomorph z, hz, rfl⟩, by simp [φ]⟩, ?_⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, hEq⟩
    have hu_eq : kleinHomeomorph z = u := φ.injective (Subtype.ext (by simpa [φ] using hEq.symm))
    exact hu_eq ▸ hu
  refine ⟨hJ'_jc, fun z ↦ ?_, fun z ↦ by rw [← hU_eq]; exact hmem_map _ z⟩
  have hJ_iff := hJ'_eq ▸ hmem_map J z
  have hint_iff : kleinVal z ∈ TauCeti.filledHull J \ J ↔
      kleinVal (g • z) ∈ TauCeti.filledHull J' \ J' := by rw [← hU_eq]; exact hmem_map _ z
  exact ⟨fun hz ↦ if h : kleinVal z ∈ J then TauCeti.subset_filledHull (hJ_iff.mp h)
      else (hint_iff.mp ⟨hz, h⟩).1,
    fun hz ↦ if h : kleinVal (g • z) ∈ J' then TauCeti.subset_filledHull (hJ_iff.mpr h)
      else (hint_iff.mpr ⟨hz, h⟩).1⟩

/-- Action by `γ₁ : Γ` preserves the local transverse segment property of `C`. -/
theorem local_segment_smul {Γ : Subgroup PSL(2, ℝ)} {g₀ : Γ} {h₀ : PSL(2, ℝ)} {C : Set ℍ}
    (hC : IsTransversePeriodicCurve Γ g₀ h₀ C) (γ₁ γ₂ : Γ) {z : ℍ}
    (hzC : z ∈ γ₁ • C) (hzL : z ∈ γ₂ • Set.range (geodesicLine h₀)) :
    ∃ r > (0 : ℝ), ∃ u v : ℂ,
      u ∈ ball (0 : ℂ) 1 ∧ v ∈ ball (0 : ℂ) 1 ∧
      TauCeti.cross2 (chordEnd ((γ₂ : PSL(2, ℝ)) * h₀) - chordStart ((γ₂ : PSL(2, ℝ)) * h₀))
        (u - chordStart ((γ₂ : PSL(2, ℝ)) * h₀)) < 0 ∧
      0 < TauCeti.cross2 (chordEnd ((γ₂ : PSL(2, ℝ)) * h₀) - chordStart ((γ₂ : PSL(2, ℝ)) * h₀))
        (v - chordStart ((γ₂ : PSL(2, ℝ)) * h₀)) ∧
      ball (kleinVal z) r ∩ (kleinVal '' (γ₁ • C)) = ball (kleinVal z) r ∩ segment ℝ u v := by
  have hzC' : γ₁⁻¹ • z ∈ C := by obtain ⟨w, hw, rfl⟩ := hzC; simpa using hw
  have hzL' : γ₁⁻¹ • z ∈ (γ₁⁻¹ * γ₂) • Set.range (geodesicLine h₀) := by
    obtain ⟨w, hw, rfl⟩ := hzL; exact ⟨w, hw, by dsimp only; rw [mul_smul]⟩
  obtain ⟨r₀, hr₀, u₀, v₀, hu₀, hv₀, hcr_u₀, hcr_v₀, hloc₀⟩ :=
    hC.local_segment (γ₁⁻¹ * γ₂) (γ₁⁻¹ • z) hzC' hzL'
  set z_u : ℍ := kleinHomeomorph.symm ⟨u₀, hu₀⟩
  set z_v : ℍ := kleinHomeomorph.symm ⟨v₀, hv₀⟩
  let φ : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 :=
    (kleinHomeomorph.symm.trans (Homeomorph.smul (γ₁ : PSL(2, ℝ)))).trans kleinHomeomorph
  have hφ_eq (w : ℍ) : (φ (kleinHomeomorph w) : ℂ) = kleinVal (γ₁ • w) := by
    simp [φ, kleinVal_def, Subgroup.smul_def]
  have hU_open : IsOpen ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ''
      (φ '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' ball (kleinVal (γ₁⁻¹ • z)) r₀))) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
      (φ.isOpenMap _ (isOpen_ball.preimage continuous_subtype_val))
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hU_open (kleinVal z)
    ⟨φ (kleinHomeomorph (γ₁⁻¹ • z)), ⟨kleinHomeomorph (γ₁⁻¹ • z), mem_ball_self hr₀, rfl⟩, by
      rw [hφ_eq, smul_inv_smul]⟩
  have hzu_right : γ₁ • z_u ∈ rightHalfPlane ((γ₂ : PSL(2, ℝ)) * h₀) := by
    have h1 : (γ₁ : PSL(2, ℝ)) • z_u ∈ (γ₁ : PSL(2, ℝ)) •
        rightHalfPlane (((γ₁⁻¹ * γ₂ : Γ) : PSL(2, ℝ)) * h₀) :=
      ⟨z_u, (mem_rightHalfPlane_iff_cross2_kleinHomeomorph_neg _ _).mpr
        (by simpa [z_u, kleinHomeomorph.apply_symm_apply] using hcr_u₀), rfl⟩
    rw [smul_rightHalfPlane, ← mul_assoc] at h1; simpa [Subgroup.smul_def, mul_assoc] using h1
  have hgzv_left : γ₁ • z_v ∈ leftHalfPlane ((γ₂ : PSL(2, ℝ)) * h₀) := by
    have h1 : (γ₁ : PSL(2, ℝ)) • z_v ∈ (γ₁ : PSL(2, ℝ)) •
        leftHalfPlane (((γ₁⁻¹ * γ₂ : Γ) : PSL(2, ℝ)) * h₀) :=
      ⟨z_v, (mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos _ _).mpr
        (by simpa [z_v, kleinHomeomorph.apply_symm_apply] using hcr_v₀), rfl⟩
    rw [smul_leftHalfPlane, ← mul_assoc] at h1; simpa [Subgroup.smul_def, mul_assoc] using h1
  have hseg_eq : segment ℝ (kleinVal (γ₁ • z_u)) (kleinVal (γ₁ • z_v)) =
      kleinVal '' (γ₁ • geodesicSegment z_u z_v) := by
    have h1 := image_kleinHomeomorph_geodesicSegment (γ₁ • z_u) (γ₁ • z_v)
    change _ = (fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) '' ((γ₁ : PSL(2, ℝ)) • geodesicSegment z_u z_v)
    rw [smul_geodesicSegment]; exact h1.symm
  have hseg0_eq : segment ℝ u₀ v₀ = kleinVal '' geodesicSegment z_u z_v := by
    have h1 := image_kleinHomeomorph_geodesicSegment z_u z_v
    simpa [z_u, z_v, kleinVal_def] using h1.symm
  have hwx_ball {x : ℍ} (hx : kleinVal x ∈ ball (kleinVal z) r) :
      kleinVal (γ₁⁻¹ • x) ∈ ball (kleinVal (γ₁⁻¹ • z)) r₀ := by
    rcases hball_sub hx with ⟨_, ⟨y, hy, rfl⟩, hEq⟩
    have hy_eq : kleinHomeomorph (γ₁⁻¹ • x) = y :=
      φ.injective (Subtype.ext (by rw [hφ_eq, smul_inv_smul, hEq]))
    rw [← hy_eq] at hy; exact hy
  refine ⟨r, hr, kleinVal (γ₁ • z_u), kleinVal (γ₁ • z_v), (kleinHomeomorph _).2,
    (kleinHomeomorph _).2, (mem_rightHalfPlane_iff_cross2_kleinHomeomorph_neg _ _).mp hzu_right,
    (mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos _ _).mp hgzv_left, ?_⟩
  ext w; simp only [mem_inter_iff]; constructor
  · rintro ⟨hwB, ⟨x, hx, rfl⟩⟩
    have hxC : γ₁⁻¹ • x ∈ C := by obtain ⟨y, hy, rfl⟩ := hx; simpa using hy
    have hmem0 := ((Set.ext_iff.mp hloc₀ (kleinVal (γ₁⁻¹ • x))).mp
      ⟨hwx_ball hwB, ⟨γ₁⁻¹ • x, hxC, rfl⟩⟩).2
    rw [hseg0_eq] at hmem0; obtain ⟨y, hy, hyEq⟩ := hmem0
    have hyx : y = γ₁⁻¹ • x := kleinHomeomorph.injective (Subtype.ext hyEq)
    exact ⟨hwB, hseg_eq ▸ ⟨x, ⟨y, hy, by dsimp only; rw [hyx, smul_inv_smul]⟩, rfl⟩⟩
  · rintro ⟨hwB, hwS⟩
    rw [hseg_eq] at hwS; obtain ⟨x, hx, rfl⟩ := hwS
    have hmem_seg : kleinVal (γ₁⁻¹ • x) ∈ segment ℝ u₀ v₀ := by
      rw [hseg0_eq]; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, by simp⟩
    obtain ⟨y, hy, hyEq⟩ := ((Set.ext_iff.mp hloc₀ (kleinVal (γ₁⁻¹ • x))).mpr
      ⟨hwx_ball hwB, hmem_seg⟩).2
    have hyx : y = γ₁⁻¹ • x := kleinHomeomorph.injective (Subtype.ext hyEq)
    exact ⟨hwB, ⟨x, ⟨y, hy, by dsimp only; rw [hyx, smul_inv_smul]⟩, rfl⟩⟩

/-- Any straight line crossing a Jordan curve `J` transversely at a point where `J` agrees locally
with a straight segment enters `filledHull J \ J`. -/
theorem exists_mem_filledHull_sdiff_of_transverse_segment {J : Set ℂ}
    (hJ : TauCeti.IsJordanCurve J) {p a b u v : ℂ} {r : ℝ} (hr : 0 < r)
    (hloc : ball p r ∩ J = ball p r ∩ segment ℝ a b)
    (hp_ab : p ∈ openSegment ℝ a b) (hp_uv : p ∈ openSegment ℝ u v)
    (hcr : TauCeti.cross2 (b - a) (v - u) ≠ 0) :
    ∃ w ∈ openSegment ℝ u v, w ∈ TauCeti.filledHull J \ J := by
  have hab : a ≠ b := fun h ↦ by subst h; simp at hcr
  have huv : u ≠ v := fun h ↦ by subst h; simp at hcr
  obtain ⟨r₁, hr₁, hline₁⟩ := TauCeti.exists_ball_openSegment_eq_line hab hp_ab
  obtain ⟨s₀, hs₀, hp_s₀⟩ := openSegment_eq_image' ℝ a b ▸ hp_ab
  have hpa : p ≠ a := fun h ↦ by
    have : s₀ • (b - a) = 0 := by simpa [h] using hp_s₀
    exact hs₀.1.ne' ((smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hab.symm))
  have hpb : p ≠ b := fun h ↦ by
    have h1 : (1 - s₀) • (b - a) = 0 := by
      have : a + s₀ • (b - a) = b := by simpa [h] using hp_s₀
      simp only [Complex.real_smul] at this ⊢; push_cast; linear_combination -this
    linarith [hs₀.2, (smul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hab.symm)]
  set r₂ := min (min r r₁) (min (dist p a) (dist p b))
  have hr₂ : 0 < r₂ := lt_min (lt_min hr hr₁) (lt_min (dist_pos.mpr hpa) (dist_pos.mpr hpb))
  have hline : ∀ z ∈ ball p r₂, z ∈ J ↔ ((b - a)⁻¹ * (z - p)).im = 0 := fun z hz ↦ by
    have hzr : z ∈ ball p r := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz
    have hzr₁ : z ∈ ball p r₁ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz
    have hza : z ≠ a := fun h ↦ lt_irrefl (dist p a) <| by
      have := mem_ball.mp (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)
      rwa [h, dist_comm] at this
    have hzb : z ≠ b := fun h ↦ lt_irrefl (dist p b) <| by
      have := mem_ball.mp (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
      rwa [h, dist_comm] at this
    rw [← hline₁ z hzr₁]
    refine ⟨fun hzJ ↦ ?_, fun hzO ↦
      ((Set.ext_iff.mp hloc z).mpr ⟨hzr, openSegment_subset_segment ℝ a b hzO⟩).2⟩
    obtain ⟨t, ht, htz⟩ := segment_eq_image' ℝ a b ▸ ((Set.ext_iff.mp hloc z).mp ⟨hzr, hzJ⟩).2
    refine openSegment_eq_image' ℝ a b ▸ ⟨t, ⟨lt_of_le_of_ne ht.1 fun h0 ↦
        hza (by simpa [← h0] using htz.symm),
      lt_of_le_of_ne ht.2 fun h1 ↦ hzb (by simpa [h1] using htz.symm)⟩, htz⟩
  obtain ⟨t₀, ht₀, hp_eq⟩ := openSegment_eq_image' ℝ u v ▸ hp_uv
  have hduv : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm)
  set η : ℝ := min (min (t₀ / 2) ((1 - t₀) / 2)) (r₂ / (2 * ‖v - u‖))
  have hη : 0 < η := lt_min (lt_min (half_pos ht₀.1) (half_pos (sub_pos.mpr ht₀.2))) (by positivity)
  have hη_bound : η * ‖v - u‖ ≤ r₂ / 2 := by
    have h1 : η ≤ r₂ / (2 * ‖v - u‖) := min_le_right _ _
    have h2 : η * (2 * ‖v - u‖) ≤ r₂ := (le_div_iff₀ (by positivity)).mp h1
    linarith
  set w₁ : ℂ := p + η • (v - u)
  set w₂ : ℂ := p + (-η) • (v - u)
  have hw₁_ball : w₁ ∈ ball p r₂ := by
    rw [mem_ball, Complex.dist_eq, show w₁ - p = η • (v - u) by simp [w₁],
      norm_smul, Real.norm_of_nonneg hη.le]; linarith
  have hw₂_ball : w₂ ∈ ball p r₂ := by
    rw [mem_ball, Complex.dist_eq, show w₂ - p = (-η) • (v - u) by simp [w₂],
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη]; linarith
  have hp_eq' : u + t₀ • (v - u) = p := hp_eq
  have hw₁_seg : w₁ ∈ openSegment ℝ u v := openSegment_eq_image' ℝ u v ▸
    ⟨t₀ + η, ⟨by linarith [ht₀.1], by
      have : η ≤ (1 - t₀) / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith [ht₀.2]⟩, by
      dsimp only [w₁]; rw [← hp_eq']; simp only [Complex.real_smul]; push_cast; ring⟩
  have hw₂_seg : w₂ ∈ openSegment ℝ u v := openSegment_eq_image' ℝ u v ▸
    ⟨t₀ - η, ⟨by
      have : η ≤ t₀ / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith [ht₀.1],
      by linarith [ht₀.2]⟩, by
      dsimp only [w₂]; rw [← hp_eq']; simp only [Complex.real_smul]; push_cast; ring⟩
  have him_ne : ((b - a)⁻¹ * (w₁ - p)).im ≠ 0 := by
    have hns : 0 < Complex.normSq (b - a) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hab.symm)
    have him : ((b - a)⁻¹ * (w₁ - p)).im =
        η * TauCeti.cross2 (b - a) (v - u) / Complex.normSq (b - a) := by
      rw [show w₁ - p = η • (v - u) by simp [w₁], Complex.inv_def, Complex.mul_im]
      simp only [TauCeti.cross2_def, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]; field_simp [hns.ne']; ring
    rw [him]; exact div_ne_zero (mul_ne_zero hη.ne' hcr) hns.ne'
  have him_neg : ((b - a)⁻¹ * (w₂ - p)).im = -((b - a)⁻¹ * (w₁ - p)).im := by
    rw [show w₂ - p = -(w₁ - p) by simp [w₁, w₂], mul_neg, Complex.neg_im]
  rcases lt_or_gt_of_ne him_ne with hlt | hgt
  · have hpos2 : 0 < ((b - a)⁻¹ * (w₂ - p)).im := by linarith
    have hiff := hJ.mem_filledHull_iff_notMem_filledHull_of_locally_eq_line hline hw₂_ball hw₁_ball
      hpos2 hlt
    by_cases hw₂_in : w₂ ∈ TauCeti.filledHull J
    · exact ⟨w₂, hw₂_seg, hw₂_in, fun h ↦ hpos2.ne' ((hline w₂ hw₂_ball).mp h)⟩
    · exact ⟨w₁, hw₁_seg, by_contra fun hn ↦ hw₂_in (hiff.mpr hn),
        fun h ↦ hlt.ne ((hline w₁ hw₁_ball).mp h)⟩
  · have hneg2 : ((b - a)⁻¹ * (w₂ - p)).im < 0 := by linarith
    have hiff := hJ.mem_filledHull_iff_notMem_filledHull_of_locally_eq_line hline hw₁_ball hw₂_ball
      hgt hneg2
    by_cases hw₁_in : w₁ ∈ TauCeti.filledHull J
    · exact ⟨w₁, hw₁_seg, hw₁_in, fun h ↦ hgt.ne' ((hline w₁ hw₁_ball).mp h)⟩
    · exact ⟨w₂, hw₂_seg, by_contra fun hn ↦ hw₁_in (hiff.mpr hn),
        fun h ↦ hneg2.ne ((hline w₂ hw₂_ball).mp h)⟩

end KleinHelpers

/-! ### 2. Standalone Embedded-Disk Ambient Isotopy Extension -/

section DiskExtension

/-- Extend an ambient isotopy `Φ` on a compact space `D` fixing `B ⊆ D` pointwise across a
continuous injection `ι : D → X` into a `T2Space X`, provided `ι '' Bᶜ` is open in `X`. -/
def extendAmbientIsotopyFromCompact {D X : Type*} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] {B : Set D} (ι : D → X) (hιc : Continuous ι)
    (hιi : Injective ι) (hopen : IsOpen (ι '' Bᶜ)) (Φ : TauCeti.AmbientIsotopy D)
    (hfix : ∀ t : I, ∀ d ∈ B, Φ.toContinuousMap (t, d) = d) : TauCeti.AmbientIsotopy X := by
  classical
  let e : D ≃ₜ range ι :=
    (hιc.subtype_mk (fun d ↦ ⟨d, rfl⟩)).homeoOfEquivCompactToT2 (f := Equiv.ofInjective ι hιi)
  have he_val (d : D) : (e d : X) = ι d := rfl
  let mkMap (Ψ : TauCeti.AmbientIsotopy D)
      (hΨfix : ∀ t : I, ∀ d ∈ B, Ψ.toContinuousMap (t, d) = d) : C(I × X, X) :=
    { toFun := fun p ↦
        if h : p.2 ∈ range ι then ι (Ψ.toContinuousMap (p.1, e.symm ⟨p.2, h⟩)) else p.2
      continuous_toFun := by
        have hcov : (univ ×ˢ range ι) ∪ (univ ×ˢ (ι '' Bᶜ)ᶜ) = (univ : Set (I × X)) := by
          ext ⟨t, x⟩; simp only [mem_union, mem_prod, mem_univ, true_and, mem_compl_iff, iff_true]
          by_cases hx : x ∈ range ι
          · exact Or.inl hx
          · exact Or.inr fun ⟨d, _, hd⟩ ↦ hx ⟨d, hd⟩
        refine continuousOn_univ.mp (hcov ▸ ContinuousOn.union_of_isClosed ?_ ?_
          (isClosed_univ.prod (isCompact_range hιc).isClosed)
          (isClosed_univ.prod hopen.isClosed_compl))
        · refine continuousOn_iff_continuous_domRestrict.mpr ?_
          have hcont : Continuous (fun q : ↥(univ ×ˢ range ι) ↦
              ι (Ψ.toContinuousMap (q.1.1, e.symm ⟨q.1.2, q.2.2⟩))) :=
            hιc.comp (Ψ.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
              (e.symm.continuous.comp (Continuous.subtype_mk
                (continuous_snd.comp continuous_subtype_val) _))))
          exact hcont.congr fun ⟨⟨t, x⟩, ⟨_, hx⟩⟩ ↦ by
            simp only [domRestrict_apply, hx, ↓reduceDIte]
        · refine continuousOn_iff_continuous_domRestrict.mpr ?_
          refine (continuous_snd.comp continuous_subtype_val).congr fun ⟨⟨t, x⟩, ⟨_, hx⟩⟩ ↦ ?_
          change x = if h : x ∈ range ι then ι (Ψ.toContinuousMap (t, e.symm ⟨x, h⟩)) else x
          split_ifs with hr
          · set d : D := e.symm ⟨x, hr⟩
            have hd_eq : ι d = x :=
              (he_val d).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hr⟩))
            have hdB : d ∈ B := by_contra fun hnB ↦ hx ⟨d, hnB, hd_eq⟩
            rw [hΨfix t d hdB, hd_eq]
          · rfl }
  have hsymm_fix : ∀ t : I, ∀ d ∈ B, Φ.symm.toContinuousMap (t, d) = d := fun t d hd ↦ by
    have h1 := Φ.symm_apply_apply_slice t d; rwa [hfix t d hd] at h1
  let F := mkMap Φ hfix
  let G := mkMap Φ.symm hsymm_fix
  have hF_in (t : I) (d : D) : F (t, ι d) = ι (Φ.toContinuousMap (t, d)) := by
    change (if h : ι d ∈ range ι then ι (Φ.toContinuousMap (t, e.symm ⟨ι d, h⟩)) else ι d) = _
    simp only [mem_range_self, ↓reduceDIte]
    exact congrArg (fun u ↦ ι (Φ.toContinuousMap (t, u)))
      (by simpa only [← he_val] using e.symm_apply_apply d)
  have hG_in (t : I) (d : D) : G (t, ι d) = ι (Φ.symm.toContinuousMap (t, d)) := by
    change (if h : ι d ∈ range ι then ι (Φ.symm.toContinuousMap (t, e.symm ⟨ι d, h⟩)) else ι d) = _
    simp only [mem_range_self, ↓reduceDIte]
    exact congrArg (fun u ↦ ι (Φ.symm.toContinuousMap (t, u)))
      (by simpa only [← he_val] using e.symm_apply_apply d)
  have hF_out (t : I) {x : X} (hx : x ∉ range ι) : F (t, x) = x := by
    change (if h : x ∈ range ι then _ else x) = x; simp only [hx, ↓reduceDIte]
  have hG_out (t : I) {x : X} (hx : x ∉ range ι) : G (t, x) = x := by
    change (if h : x ∈ range ι then _ else x) = x; simp only [hx, ↓reduceDIte]
  refine
    { toContinuousMap := F
      map_zero_left' := fun x ↦ by
        change F (0, x) = x
        by_cases hx : x ∈ range ι
        · rcases hx with ⟨d, rfl⟩; rw [hF_in, Φ.map_zero_left]
        · exact hF_out 0 hx
      isHomeomorph_total' := (Homeomorph.mk
        { toFun := fun p : I × X ↦ (p.1, F p)
          invFun := fun p : I × X ↦ (p.1, G p)
          left_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl <| by
            dsimp only
            by_cases hx : x ∈ range ι
            · rcases hx with ⟨d, rfl⟩; rw [hF_in, hG_in, Φ.symm_apply_apply_slice]
            · rw [hF_out t hx, hG_out t hx]
          right_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl <| by
            dsimp only
            by_cases hx : x ∈ range ι
            · rcases hx with ⟨d, rfl⟩; rw [hG_in, hF_in, Φ.apply_symm_apply_slice]
            · rw [hG_out t hx, hF_out t hx] }
        (continuous_fst.prodMk F.continuous) (continuous_fst.prodMk G.continuous)).isHomeomorph }

/-- On `range ι`, `extendAmbientIsotopyFromCompact` agrees with `ι ∘ Φ_t`. -/
@[simp]
theorem extendAmbientIsotopyFromCompact_apply_in {D X : Type*} [TopologicalSpace D]
    [CompactSpace D] [TopologicalSpace X] [T2Space X] {B : Set D} (ι : D → X)
    (hιc : Continuous ι) (hιi : Injective ι) (hopen : IsOpen (ι '' Bᶜ))
    (Φ : TauCeti.AmbientIsotopy D) (hfix : ∀ t : I, ∀ d ∈ B, Φ.toContinuousMap (t, d) = d)
    (t : I) (d : D) :
    (extendAmbientIsotopyFromCompact ι hιc hιi hopen Φ hfix).toContinuousMap (t, ι d) =
      ι (Φ.toContinuousMap (t, d)) := by
  classical
  let e : D ≃ₜ range ι :=
    (hιc.subtype_mk (fun d ↦ ⟨d, rfl⟩)).homeoOfEquivCompactToT2 (f := Equiv.ofInjective ι hιi)
  change (if h : ι d ∈ range ι then ι (Φ.toContinuousMap (t, e.symm ⟨ι d, h⟩)) else ι d) = _
  simp only [mem_range_self, ↓reduceDIte]
  exact congrArg (fun u ↦ ι (Φ.toContinuousMap (t, u))) (e.symm_apply_apply d)

/-- Outside `range ι`, `extendAmbientIsotopyFromCompact` is the identity. -/
theorem extendAmbientIsotopyFromCompact_apply_out {D X : Type*} [TopologicalSpace D]
    [CompactSpace D] [TopologicalSpace X] [T2Space X] {B : Set D} (ι : D → X)
    (hιc : Continuous ι) (hιi : Injective ι) (hopen : IsOpen (ι '' Bᶜ))
    (Φ : TauCeti.AmbientIsotopy D) (hfix : ∀ t : I, ∀ d ∈ B, Φ.toContinuousMap (t, d) = d)
    (t : I) {x : X} (hx : x ∉ range ι) :
    (extendAmbientIsotopyFromCompact ι hιc hιi hopen Φ hfix).toContinuousMap (t, x) = x := by
  classical
  change (if h : x ∈ range ι then _ else x) = x
  simp only [hx, ↓reduceDIte]

end DiskExtension

end TauCeti.UpperHalfPlane

end
