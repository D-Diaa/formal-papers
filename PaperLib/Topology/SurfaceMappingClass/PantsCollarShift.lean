/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.SurfaceMappingClass.PantsCuffGeometry
public import PaperLib.Topology.SurfaceMappingClass.FermiOrthogonal

/-!
# Equivariant Collar-Shift Extension of a Pair-of-Pants Universal Cover

Given a hyperbolic pants decomposition `P : PantsDecomposition Γ ι` (`[DiscreteTopology Γ]`) and
a pants index `p : ι`, this file builds the equivariant collar-shift ambient isotopy `H` and
extended pants cover `P_ext` required by
`PantsBaer.exists_equivariant_isotopy_of_two_seams_and_fundamental_disk`:

1. **Pants subgroup in `PSL(2, ℝ)`**:
   - `P.pantsGroup p := (P.pantsSubgroup p).map Γ.subtype` is the discrete subgroup of `PSL(2, ℝ)`
     stabilizing `P.pantsCover p`, with `discreteTopology_pantsGroup` and
     `isEquivariantAmbientIsotopy_pantsGroup_iff`.
2. **Boundary cuff cosets and pairwise-disjoint closed collars**:
   - `cuffAxis_inter_iff_pantsSubgroup`: two boundary cuff axes of `P.pantsCover p` meet iff they
     lie in the same coset of `P.CuffCoset p` (no partner gluing element lies in
     `P.pantsSubgroup p`).
   - When `6 * w₀ < δ` (with `P.IsCuffAxisSep δ`), the closed `2 * w₀`-collars
     `P.cuffCosetCollar p w₀ c` are pairwise disjoint and locally finite (every `w₀`-ball meets at
     most one collar), and every point in collar `c` has signed distance `> 4 * w₀` into the
     left half-plane of every other boundary cuff `c' ≠ c`.
3. **Collar-shift isotopy `P.collarShiftIsotopy` and extended cover `P.pantsExtCover`**:
   - Pasting `fermiRadialShiftIsotopy` across all boundary cuff cosets yields a
     `P.pantsGroup p`-equivariant ambient isotopy `H` keeping `(interior (P.pantsCover p))ᶜ`
     outside `interior (P.pantsCover p)` at all times and mapping `P.pantsCover p` onto
     `P_ext := H.finalHomeomorph '' P.pantsCover p`.
   - `interior_pantsExtCover_eq_iInter_shiftedLeftHalfPlane` proves
     `interior P_ext = ⋂ (g : P.pantsGroup p) (s : Fin 3), shiftedLeftHalfPlane (g * axis p s) w₀`,
     giving `interior (P.pantsCover p) ⊆ interior P_ext` and
     `Convex ℝ (kleinVal '' interior P_ext)`.
-/

public section

noncomputable section

open scoped Real MatrixGroups Topology unitInterval Pointwise
open Set Metric Topology UpperHalfPlane Filter TauCeti.UpperHalfPlane
open Matrix.SpecialLinearGroup (dilation dilation_zero dilation_add dilation_inv rotation)

namespace TauCeti.UpperHalfPlane

namespace PantsDecomposition

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ### 1. Pants Subgroup in `PSL(2, ℝ)` and Cuff-Axis Separation Predicate -/

/-- `δ` separates all distinct `Γ`-translates of cuff axes of `P`. -/
def IsCuffAxisSep (P : PantsDecomposition Γ ι) (δ : ℝ) : Prop :=
  ∀ (γ₁ γ₂ : Γ) (p₁ p₂ : ι) (s₁ s₂ : Fin 3),
    (γ₁ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₁ s₁)) ≠
      (γ₂ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₂ s₂)) →
    ∀ z₁ ∈ (γ₁ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₁ s₁)),
    ∀ z₂ ∈ (γ₂ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₂ s₂)),
      δ ≤ dist z₁ z₂

/-- Unfolding lemma for `P.IsCuffAxisSep`. -/
theorem isCuffAxisSep_def (P : PantsDecomposition Γ ι) (δ : ℝ) :
    P.IsCuffAxisSep δ ↔
      ∀ (γ₁ γ₂ : Γ) (p₁ p₂ : ι) (s₁ s₂ : Fin 3),
        (γ₁ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₁ s₁)) ≠
          (γ₂ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₂ s₂)) →
        ∀ z₁ ∈ (γ₁ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₁ s₁)),
        ∀ z₂ ∈ (γ₂ : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p₂ s₂)),
          δ ≤ dist z₁ z₂ := Iff.rfl

/-- Every discrete pants decomposition admits a positive cuff-axis separation constant. -/
theorem exists_pos_isCuffAxisSep (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] :
    ∃ δ > 0, P.IsCuffAxisSep δ := by
  obtain ⟨δ, hδpos, hδ⟩ := P.exists_pos_dist_distinct_cuff_axes
  exact ⟨δ, hδpos, fun γ₁ γ₂ p₁ p₂ s₁ s₂ hne ↦ (hδ p₁ p₂ s₁ s₂ γ₁ γ₂).resolve_left hne⟩

/-- The subgroup `G_p ≤ PSL(2, ℝ)` corresponding to `P.pantsSubgroup p ≤ Γ`. -/
def pantsGroup (P : PantsDecomposition Γ ι) (p : ι) : Subgroup PSL(2, ℝ) :=
  (P.pantsSubgroup p).map Γ.subtype

/-- Unfolding lemma for `PantsDecomposition.pantsGroup`. -/
theorem pantsGroup_def (P : PantsDecomposition Γ ι) (p : ι) :
    P.pantsGroup p = (P.pantsSubgroup p).map Γ.subtype := by rfl

/-- Membership characterization for `P.pantsGroup p`. -/
@[simp]
theorem mem_pantsGroup_iff (P : PantsDecomposition Γ ι) (p : ι) (x : PSL(2, ℝ)) :
    x ∈ P.pantsGroup p ↔ ∃ γ ∈ P.pantsSubgroup p, (γ : PSL(2, ℝ)) = x := by
  simp [pantsGroup_def]

/-- `P.pantsGroup p` inherits the discrete topology from `Γ`. -/
theorem discreteTopology_pantsGroup (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι) :
    DiscreteTopology (P.pantsGroup p) := by
  have hle : P.pantsGroup p ≤ Γ := by
    rintro x hx
    obtain ⟨γ, _, rfl⟩ := (P.mem_pantsGroup_iff p x).1 hx
    exact γ.2
  let incl : P.pantsGroup p → Γ := fun g ↦ ⟨g.1, hle g.2⟩
  have hcont : Continuous incl := continuous_subtype_val.subtype_mk _
  rw [discreteTopology_iff_isOpen_singleton]
  intro g
  have hsing : ({g} : Set (P.pantsGroup p)) = incl ⁻¹' {incl g} := by
    ext x; simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext (congrArg (fun a : Γ ↦ (a : PSL(2, ℝ))) h)⟩
  rw [hsing]
  exact (isOpen_discrete {incl g}).preimage hcont

/-- Equivalence between `P.pantsGroup p`-equivariance and `P.pantsSubgroup p`-equivariance. -/
theorem isEquivariantAmbientIsotopy_pantsGroup_iff (P : PantsDecomposition Γ ι) (p : ι)
    (Φ : TauCeti.AmbientIsotopy ℍ) :
    IsEquivariantAmbientIsotopy (P.pantsGroup p) Φ ↔
      ∀ (t : I) (g : P.pantsSubgroup p) (z : ℍ),
        Φ.toContinuousMap (t, (g.1 : PSL(2, ℝ)) • z) =
          (g.1 : PSL(2, ℝ)) • Φ.toContinuousMap (t, z) := by
  rw [isEquivariantAmbientIsotopy_def]
  constructor
  · intro h t ⟨g, hg⟩ z
    exact h t ⟨(g : PSL(2, ℝ)), (P.mem_pantsGroup_iff p _).2 ⟨g, hg, rfl⟩⟩ z
  · intro h t ⟨x, hx⟩ z
    obtain ⟨g, hg, rfl⟩ := (P.mem_pantsGroup_iff p x).1 hx
    exact h t ⟨g, hg⟩ z

/-! ### 2. Boundary Cuff Cosets and Pairwise-Disjoint Closed Collars -/

/-- Two boundary cuff axes `(g₁, s₁)` and `(g₂, s₂)` of `P.pantsCover p` meet if and only if
`s₁ = s₂` and `g₁⁻¹ * g₂ ∈ Subgroup.zpowers (P.gen p s₁)`. -/
theorem cuffAxis_inter_iff_pantsSubgroup (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (p : ι) {g₁ g₂ : P.pantsSubgroup p} {s₁ s₂ : Fin 3} :
    (((g₁.1 : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s₁))) ∩
        ((g₂.1 : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s₂)))).Nonempty ↔
      s₂ = s₁ ∧ g₁.1⁻¹ * g₂.1 ∈ Subgroup.zpowers (P.gen p s₁) := by
  constructor
  · intro hinter
    rcases P.cuff_axis_inter_dichotomy hinter with ⟨_, hs, hk⟩ | ⟨hp, hs, hk⟩
    · exact ⟨hs, hk⟩
    · exfalso
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hk
      have hglue : g₁.1⁻¹ * g₂.1 =
          P.glueElt p s₁ * (P.gen (P.partner p s₁) (P.partnerSlot p s₁)) ^ m := by
        rw [hm]; group
      have hgen_mem : P.gen (P.partner p s₁) (P.partnerSlot p s₁) ∈ P.pantsSubgroup p := by
        rw [← hp]; exact P.gen_mem_pantsSubgroup p (P.partnerSlot p s₁)
      have hglue_mem : P.glueElt p s₁ ∈ P.pantsSubgroup p := by
        have h1 : g₁.1⁻¹ * g₂.1 ∈ P.pantsSubgroup p := mul_mem (inv_mem g₁.2) g₂.2
        rw [hglue] at h1
        simpa [mul_assoc] using mul_mem h1 (inv_mem (zpow_mem hgen_mem m))
      obtain ⟨w, hw0⟩ := (P.hex (P.partner p s₁)).toConvexPolygon.nonempty_interior_carrier
      have hw : w ∈ interior (P.hex (P.partner p s₁)).carrier := by
        simpa [CompactConvexPolygon.carrier_def] using hw0
      have hw_L : w ∈ leftHalfPlane (P.axis (P.partner p s₁) (P.partnerSlot p s₁)) := by
        have hcl := P.hex_subset_closure_leftHalfPlane (P.partner p s₁) (P.partnerSlot p s₁)
          (interior_subset hw)
        rw [closure_leftHalfPlane] at hcl
        exact hcl.resolve_right fun hrg ↦
          P.tileInterior_disjoint_cuffAxis 1 (P.partner p s₁) false ⟨w, interior_subset hw⟩ hw
            1 (P.partner p s₁) (P.partnerSlot p s₁)
            (by simpa [P.sourceMap_false] using hrg)
      have hw_R : (P.glueElt p s₁ : PSL(2, ℝ)) • w ∈ rightHalfPlane (P.axis p s₁) := by
        have hmem : (P.glueElt p s₁ : PSL(2, ℝ)) • w ∈
            (P.glueElt p s₁ : PSL(2, ℝ)) •
              leftHalfPlane (P.axis (P.partner p s₁) (P.partnerSlot p s₁)) :=
          Set.smul_mem_smul_set hw_L
        rwa [smul_leftHalfPlane, P.glueElt_mul_axis_partner, leftHalfPlane_mul_dilation,
          leftHalfPlane_mul_pslS] at hmem
      have hw_cov : (P.glueElt p s₁ : PSL(2, ℝ)) • w ∈ P.pantsCover p := by
        rw [← P.smul_pantsCover_of_mem p hglue_mem]
        refine Set.smul_mem_smul_set ?_
        rw [hp]
        exact P.hex_subset_pantsCover (P.partner p s₁) (interior_subset hw)
      have hw_clL := Set.mem_iInter₂.1
        (P.pantsCover_subset_iInter_closure_leftHalfPlane p hw_cov) 1 s₁
      simp only [OneMemClass.coe_one, one_smul] at hw_clL
      exact Set.disjoint_left.1 (disjoint_rightHalfPlane_closure_leftHalfPlane _) hw_R hw_clL
  · rintro ⟨rfl, hk⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hk
    have hg2 : g₂.1 = g₁.1 * (P.gen p s₂) ^ k := by rw [hk]; group
    rw [hg2, Subgroup.coe_mul, mul_smul, P.gen_zpow_smul_range_axis]
    exact ⟨(g₁.1 : PSL(2, ℝ)) • geodesicLine (P.axis p s₂) 0,
      ⟨geodesicLine (P.axis p s₂) 0, ⟨0, rfl⟩, rfl⟩,
      ⟨geodesicLine (P.axis p s₂) 0, ⟨0, rfl⟩, rfl⟩⟩

/-- Index type of distinct boundary cuff axes of `P.pantsCover p`. -/
abbrev CuffCoset (P : PantsDecomposition Γ ι) (p : ι) :=
  Σ s : Fin 3, P.pantsSubgroup p ⧸ (Subgroup.zpowers (P.gen p s)).subgroupOf (P.pantsSubgroup p)

/-- The boundary cuff geodesic axis associated to a coset `c : P.CuffCoset p`. -/
def cuffCosetAxis (P : PantsDecomposition Γ ι) (p : ι) (c : P.CuffCoset p) : Set ℍ :=
  Quotient.liftOn' c.2
    (fun g : P.pantsSubgroup p ↦ (g.1 : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p c.1)))
    fun g₁ g₂ hrel ↦ by
      have hk : g₁.1⁻¹ * g₂.1 ∈ Subgroup.zpowers (P.gen p c.1) :=
        Subgroup.mem_subgroupOf.1 (by simpa [QuotientGroup.leftRel_apply] using hrel)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hk
      have hg2 : g₂.1 = g₁.1 * (P.gen p c.1) ^ k := by rw [hk]; group
      rw [hg2, Subgroup.coe_mul, mul_smul, P.gen_zpow_smul_range_axis]

/-- Evaluation of `P.cuffCosetAxis p` on a coset `⟨s, QuotientGroup.mk g⟩`. -/
@[simp]
theorem cuffCosetAxis_mk (P : PantsDecomposition Γ ι) (p : ι) (s : Fin 3)
    (g : P.pantsSubgroup p) :
    P.cuffCosetAxis p ⟨s, QuotientGroup.mk g⟩ =
      (g.1 : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)) := by rfl

/-- Every `P.cuffCosetAxis p c` is nonempty. -/
theorem nonempty_cuffCosetAxis (P : PantsDecomposition Γ ι) (p : ι) (c : P.CuffCoset p) :
    (P.cuffCosetAxis p c).Nonempty := by
  rcases c with ⟨s, q⟩
  obtain ⟨g, rfl⟩ := Quotient.exists_rep q
  rw [cuffCosetAxis_mk]
  exact ⟨(g.1 : PSL(2, ℝ)) • geodesicLine (P.axis p s) 0, ⟨_, ⟨0, rfl⟩, rfl⟩⟩

/-- Distinct elements of `P.CuffCoset p` have disjoint cuff axes. -/
theorem disjoint_cuffCosetAxis (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι)
    {c₁ c₂ : P.CuffCoset p} (hne : c₁ ≠ c₂) :
    Disjoint (P.cuffCosetAxis p c₁) (P.cuffCosetAxis p c₂) := by
  rcases c₁ with ⟨s₁, q₁⟩
  rcases c₂ with ⟨s₂, q₂⟩
  obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hinter
  rw [cuffCosetAxis_mk, cuffCosetAxis_mk] at hinter
  obtain ⟨rfl, hk⟩ := (P.cuffAxis_inter_iff_pantsSubgroup p).1 hinter
  apply hne
  congr 1
  exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 hk)

/-- The closed `2 * w₀`-collar around `P.cuffCosetAxis p c`. -/
def cuffCosetCollar (P : PantsDecomposition Γ ι) (p : ι) (w₀ : ℝ) (c : P.CuffCoset p) : Set ℍ :=
  {z : ℍ | Metric.infDist z (P.cuffCosetAxis p c) ≤ 2 * w₀}

/-- Unfolding lemma for `P.cuffCosetCollar`. -/
theorem cuffCosetCollar_def (P : PantsDecomposition Γ ι) (p : ι) (w₀ : ℝ) (c : P.CuffCoset p) :
    P.cuffCosetCollar p w₀ c = {z : ℍ | Metric.infDist z (P.cuffCosetAxis p c) ≤ 2 * w₀} := by
  rfl

/-- Every `P.cuffCosetCollar p w₀ c` is closed in `ℍ`. -/
theorem isClosed_cuffCosetCollar (P : PantsDecomposition Γ ι) (p : ι) (w₀ : ℝ)
    (c : P.CuffCoset p) : IsClosed (P.cuffCosetCollar p w₀ c) :=
  isClosed_le (Metric.continuous_infDist_pt (P.cuffCosetAxis p c)) continuous_const

/-- Separation distance between any two distinct boundary cuff axes of `P.pantsCover p`. -/
theorem dist_ge_of_ne_cuffCoset (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι)
    {δ : ℝ} (hδ : P.IsCuffAxisSep δ) {c₁ c₂ : P.CuffCoset p} (hne : c₁ ≠ c₂)
    {z₁ z₂ : ℍ} (hz₁ : z₁ ∈ P.cuffCosetAxis p c₁) (hz₂ : z₂ ∈ P.cuffCosetAxis p c₂) :
    δ ≤ dist z₁ z₂ := by
  rcases c₁ with ⟨s₁, q₁⟩
  rcases c₂ with ⟨s₂, q₂⟩
  obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
  rw [cuffCosetAxis_mk] at hz₁ hz₂
  have hax_ne : (g₁.1 : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s₁)) ≠
      (g₂.1 : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s₂)) := by
    intro heq
    have hdisj := P.disjoint_cuffCosetAxis p hne
    rw [cuffCosetAxis_mk, cuffCosetAxis_mk, heq] at hdisj
    exact Set.disjoint_left.1 hdisj (heq ▸ hz₁) (heq ▸ hz₁)
  exact (P.isCuffAxisSep_def δ).1 hδ g₁.1 g₂.1 p p s₁ s₂ hax_ne z₁ hz₁ z₂ hz₂

/-- When `6 * w₀ < δ`, the closed collars `P.cuffCosetCollar p w₀ c` are pairwise disjoint. -/
theorem pairwise_disjoint_cuffCosetCollar (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (p : ι) {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ) :
    Pairwise fun c₁ c₂ ↦ Disjoint (P.cuffCosetCollar p w₀ c₁) (P.cuffCosetCollar p w₀ c₂) := by
  intro c₁ c₂ hne
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [cuffCosetCollar_def, Set.mem_ofPred_eq] at hz₁ hz₂
  obtain ⟨a₁, ha₁, hda₁⟩ := (Metric.infDist_lt_iff (P.nonempty_cuffCosetAxis p c₁)).1
    (lt_of_le_of_lt hz₁ (by linarith : 2 * w₀ < 3 * w₀))
  obtain ⟨a₂, ha₂, hda₂⟩ := (Metric.infDist_lt_iff (P.nonempty_cuffCosetAxis p c₂)).1
    (lt_of_le_of_lt hz₂ (by linarith : 2 * w₀ < 3 * w₀))
  have hle := P.dist_ge_of_ne_cuffCoset p hδ hne ha₁ ha₂
  have htri : dist a₁ a₂ ≤ dist a₁ z + dist z a₂ := dist_triangle a₁ z a₂
  rw [dist_comm a₁ z] at htri
  linarith

/-- When `6 * w₀ < δ`, every `w₀`-ball meets at most one collar, so `P.cuffCosetCollar p w₀` is
locally finite. -/
theorem locallyFinite_cuffCosetCollar (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (p : ι) {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ) :
    LocallyFinite (P.cuffCosetCollar p w₀) := by
  intro z
  refine ⟨Metric.ball z w₀, Metric.ball_mem_nhds z hw₀, ?_⟩
  refine Set.Subsingleton.finite ?_
  intro c₁ hc₁ c₂ hc₂
  by_contra hne
  obtain ⟨y₁, hy₁C, hy₁B⟩ := hc₁
  obtain ⟨y₂, hy₂C, hy₂B⟩ := hc₂
  rw [cuffCosetCollar_def, Set.mem_ofPred_eq] at hy₁C hy₂C
  rw [Metric.mem_ball] at hy₁B hy₂B
  have hinf₁ : Metric.infDist z (P.cuffCosetAxis p c₁) < 3 * w₀ := by
    have htri := Metric.infDist_le_infDist_add_dist (x := z) (y := y₁) (s := P.cuffCosetAxis p c₁)
    rw [dist_comm z y₁] at htri; linarith
  have hinf₂ : Metric.infDist z (P.cuffCosetAxis p c₂) < 3 * w₀ := by
    have htri := Metric.infDist_le_infDist_add_dist (x := z) (y := y₂) (s := P.cuffCosetAxis p c₂)
    rw [dist_comm z y₂] at htri; linarith
  obtain ⟨a₁, ha₁, hda₁⟩ := (Metric.infDist_lt_iff (P.nonempty_cuffCosetAxis p c₁)).1 hinf₁
  obtain ⟨a₂, ha₂, hda₂⟩ := (Metric.infDist_lt_iff (P.nonempty_cuffCosetAxis p c₂)).1 hinf₂
  have hle := P.dist_ge_of_ne_cuffCoset p hδ hne ha₁ ha₂
  have htri : dist a₁ a₂ ≤ dist a₁ z + dist z a₂ := dist_triangle a₁ z a₂
  rw [dist_comm a₁ z] at htri
  linarith

/-- Any point in `P.cuffCosetCollar p w₀ c` lies strictly inside `leftHalfPlane` of every other
boundary cuff `(g', s')` at signed Fermi distance `> 4 * w₀`. -/
theorem mem_leftHalfPlane_and_gt_of_mem_other_collar (P : PantsDecomposition Γ ι)
    [DiscreteTopology Γ] (p : ι) {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ)
    (hδ : P.IsCuffAxisSep δ) {c : P.CuffCoset p} {g' : P.pantsSubgroup p} {s' : Fin 3}
    (hne : c ≠ ⟨s', QuotientGroup.mk g'⟩) {z : ℍ} (hz : z ∈ P.cuffCosetCollar p w₀ c) :
    4 * w₀ < ((fermiCoord ((g'.1 : PSL(2, ℝ)) * P.axis p s')).symm z).2 := by
  let l' : PSL(2, ℝ) := (g'.1 : PSL(2, ℝ)) * P.axis p s'
  rw [cuffCosetCollar_def, Set.mem_ofPred_eq] at hz
  obtain ⟨a, ha, hda⟩ := (Metric.infDist_lt_iff (P.nonempty_cuffCosetAxis p c)).1
    (lt_of_le_of_lt hz (by linarith : 2 * w₀ < 2 * w₀ + (δ - 6 * w₀) / 2))
  have hdist_a : δ ≤ Metric.infDist a (Set.range (geodesicLine l')) := by
    refine (Metric.le_infDist (Set.range_nonempty _)).2 fun b hb ↦ ?_
    have hb' : b ∈ P.cuffCosetAxis p ⟨s', QuotientGroup.mk g'⟩ := by
      rw [cuffCosetAxis_mk]; simpa [l', smul_range_geodesicLine] using hb
    exact P.dist_ge_of_ne_cuffCoset p hδ hne ha hb'
  have hdist_z : 4 * w₀ < Metric.infDist z (Set.range (geodesicLine l')) := by
    have htri := Metric.infDist_le_infDist_add_dist (x := a) (y := z)
      (s := Set.range (geodesicLine l'))
    rw [dist_comm] at htri
    linarith
  have ha_L : a ∈ leftHalfPlane l' := by
    have ha_cov : a ∈ P.pantsCover p := by
      have ha_fr : a ∈ frontier (P.pantsCover p) := by
        rw [P.frontier_pantsCover_eq_iUnion_axes p]
        rcases c with ⟨s, q⟩; obtain ⟨g, rfl⟩ := Quotient.exists_rep q
        rw [cuffCosetAxis_mk] at ha
        exact Set.mem_iUnion₂.2 ⟨g, s, ha⟩
      exact (P.isClosed_pantsCover p).closure_eq ▸ ha_fr.1
    have ha_cl := Set.mem_iInter₂.1 (P.pantsCover_subset_iInter_closure_leftHalfPlane p ha_cov)
      g' s'
    rw [smul_closure_leftHalfPlane_eq, closure_leftHalfPlane] at ha_cl
    refine ha_cl.resolve_right fun hrg ↦ ?_
    have h0 : Metric.infDist a (Set.range (geodesicLine l')) = 0 :=
      Metric.infDist_zero_of_mem hrg
    linarith
  have hz_L : z ∈ leftHalfPlane l' := by
    have hseg_disj : Disjoint (geodesicSegment a z) (Set.range (geodesicLine l')) := by
      rw [Set.disjoint_left]
      intro w hw hrg
      have hdw : dist a w ≤ dist a z := by
        rw [geodesicSegment_def] at hw
        obtain ⟨t, ht, rfl⟩ := hw
        have h0 : geodesicLine (geodesicBetween a z) 0 = a := geodesicLine_geodesicBetween_zero a z
        have hdist_eq : dist a (geodesicLine (geodesicBetween a z) t) = |0 - t| := by
          rw [← Real.dist_eq, ← (isometry_geodesicLine (geodesicBetween a z)).dist_eq 0 t, h0]
        rw [hdist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1]
        exact ht.2
      have hinf := Metric.infDist_le_dist_of_mem (x := a) hrg
      rw [dist_comm z a] at hda
      linarith
    have hseg_cov : geodesicSegment a z ⊆ leftHalfPlane l' ∪ rightHalfPlane l' := fun w hw ↦ by
      have huniv : w ∈ rightHalfPlane l' ∪ Set.range (geodesicLine l') ∪ leftHalfPlane l' := by
        rw [rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane]; trivial
      rcases huniv with (hR | hA) | hL
      · exact Or.inr hR
      · exact (Set.disjoint_left.1 hseg_disj hw hA).elim
      · exact Or.inl hL
    have hseg_conn : IsPreconnected (geodesicSegment a z) := by
      rw [geodesicSegment_def]
      exact isPreconnected_Icc.image _ (isometry_geodesicLine _).continuous.continuousOn
    by_contra hnot
    have hzR : z ∈ rightHalfPlane l' := (hseg_cov (right_mem_geodesicSegment a z)).resolve_left hnot
    obtain ⟨y, _, hyL, hyR⟩ := hseg_conn (leftHalfPlane l') (rightHalfPlane l')
      (isOpen_leftHalfPlane l') (isOpen_rightHalfPlane l') hseg_cov
      ⟨a, left_mem_geodesicSegment a z, ha_L⟩ ⟨z, right_mem_geodesicSegment a z, hzR⟩
    exact Set.disjoint_left.1 (disjoint_rightHalfPlane_leftHalfPlane l') hyR hyL
  rcases hp : (fermiCoord l').symm z with ⟨t, r⟩
  have hz_eq : fermiCoord l' (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  have hr_pos : 0 < r := (fermiCoord_mem_leftHalfPlane_iff l' t r).1 (hz_eq.symm ▸ hz_L)
  rw [← hz_eq, infDist_fermiCoord_range_geodesicLine, abs_of_pos hr_pos] at hdist_z
  exact hdist_z

/-! ### 3. Equivariant Collar-Shift Isotopy and Extended Pants Cover -/

/-- `fermiRadialShiftIsotopy` is invariant under multiplying `l` on the right by a dilation. -/
private lemma fermiRadialShiftIsotopy_mul_dilation (l : PSL(2, ℝ)) (τ : ℝ) {w₀ : ℝ}
    (hw₀ : 0 < w₀) :
    fermiRadialShiftIsotopy (l * ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ))) hw₀ =
      fermiRadialShiftIsotopy l hw₀ := by
  have heq : ∀ s z,
      (fermiRadialShiftIsotopy (l * ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ))) hw₀).toContinuousMap
        (s, z) = (fermiRadialShiftIsotopy l hw₀).toContinuousMap (s, z) := by
    intro s z
    rcases hp : (fermiCoord l).symm z with ⟨t, r⟩
    have hz_eq : fermiCoord l (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
    have hshift : ∀ r' : ℝ,
        fermiCoord (l * ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ))) (t - τ, r') =
          fermiCoord l (t, r') := fun r' ↦ by
      rw [fermiCoord_mul_dilation, sub_add_cancel]
    rw [← hz_eq]
    conv_lhs => rw [← hshift r]
    rw [fermiRadialShiftIsotopy_apply_fermiCoord, fermiRadialShiftIsotopy_apply_fermiCoord, hshift]
  cases hA : fermiRadialShiftIsotopy (l * ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ))) hw₀ with
  | mk fA hfA hzA =>
    cases hB : fermiRadialShiftIsotopy l hw₀ with
    | mk fB hfB hzB =>
      have hff : fA = fB := ContinuousMap.ext fun ⟨s, z⟩ ↦ by
        have := heq s z
        rw [hA, hB] at this
        exact this
      subst hff; rfl

/-- Conjugation formula for integer powers of `P.gen p s`. -/
private lemma gen_zpow_eq_conj_dilation (P : PantsDecomposition Γ ι) (p : ι) (s : Fin 3) (k : ℤ) :
    (((P.gen p s) ^ k : Γ) : PSL(2, ℝ)) =
      P.axis p s * ((dilation (k * translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) :
        PSL(2, ℝ)) * (P.axis p s)⁻¹ := by
  have h1 := eq_conj_dilation_translationLength (P.isHyperbolic p s)
  rw [← P.axis_def p s] at h1
  have hpow : (((P.gen p s) ^ k : Γ) : PSL(2, ℝ)) = ((P.gen p s : PSL(2, ℝ))) ^ k := by simp
  rw [hpow]
  conv_lhs => rw [h1]
  rw [conj_zpow]
  congr 2
  have hd : ∀ n : ℤ,
      (((dilation (translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) : PSL(2, ℝ))) ^ n =
        ((dilation (n * translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    intro n
    induction n with
    | zero =>
      simp only [zpow_zero, Int.cast_zero, zero_mul, dilation_zero]
      rfl
    | succ m ih =>
      rw [zpow_add_one, ih]
      change ((dilation _ * dilation _ : SL(2, ℝ)) : PSL(2, ℝ)) = _
      rw [← dilation_add]
      congr 2; push_cast; ring
    | pred m ih =>
      rw [zpow_sub_one, ih]
      have hinv : (((dilation (translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) :
          PSL(2, ℝ)))⁻¹ =
          ((dilation (-(translationLength (P.isHyperbolic p s))) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [← dilation_inv]; rfl
      rw [hinv]
      change ((dilation _ * dilation _ : SL(2, ℝ)) : PSL(2, ℝ)) = _
      rw [← dilation_add]
      congr 2; push_cast; ring
  exact hd k

/-- `fermiRadialShiftIsotopy` is invariant under right-multiplying by powers of `P.gen p s`. -/
private lemma fermiRadialShiftIsotopy_gen_zpow (P : PantsDecomposition Γ ι) (p : ι) (s : Fin 3)
    (g : Γ) (k : ℤ) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    fermiRadialShiftIsotopy (((g * (P.gen p s) ^ k : Γ) : PSL(2, ℝ)) * P.axis p s) hw₀ =
      fermiRadialShiftIsotopy ((g : PSL(2, ℝ)) * P.axis p s) hw₀ := by
  have hmul : ((g * (P.gen p s) ^ k : Γ) : PSL(2, ℝ)) * P.axis p s =
      ((g : PSL(2, ℝ)) * P.axis p s) *
        ((dilation (k * translationLength (P.isHyperbolic p s)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [Subgroup.coe_mul, mul_assoc, P.gen_zpow_eq_conj_dilation p s k]
    group
  rw [hmul, fermiRadialShiftIsotopy_mul_dilation]

/-- The local collar-shift isotopy attached to a boundary cuff coset `c : P.CuffCoset p`. -/
private def cuffCosetIsotopy (P : PantsDecomposition Γ ι) (p : ι) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (c : P.CuffCoset p) : TauCeti.AmbientIsotopy ℍ :=
  Quotient.liftOn' c.2
    (fun g : P.pantsSubgroup p ↦ fermiRadialShiftIsotopy ((g.1 : PSL(2, ℝ)) * P.axis p c.1) hw₀)
    fun g₁ g₂ hrel ↦ by
      have hk : g₁.1⁻¹ * g₂.1 ∈ Subgroup.zpowers (P.gen p c.1) :=
        Subgroup.mem_subgroupOf.1 (by simpa [QuotientGroup.leftRel_apply] using hrel)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hk
      have hg2 : g₂.1 = g₁.1 * (P.gen p c.1) ^ k := by rw [hk]; group
      rw [hg2, P.fermiRadialShiftIsotopy_gen_zpow p c.1 g₁.1 k hw₀]

private lemma cuffCosetIsotopy_mk (P : PantsDecomposition Γ ι) (p : ι) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (s : Fin 3) (g : P.pantsSubgroup p) :
    P.cuffCosetIsotopy p hw₀ ⟨s, QuotientGroup.mk g⟩ =
      fermiRadialShiftIsotopy ((g.1 : PSL(2, ℝ)) * P.axis p s) hw₀ := rfl

private lemma cuffCosetIsotopy_fix_outside (P : PantsDecomposition Γ ι) (p : ι) {w₀ : ℝ}
    (hw₀ : 0 < w₀) (c : P.CuffCoset p) (t : I) (z : ℍ)
    (hz : z ∉ P.cuffCosetCollar p w₀ c) :
    (P.cuffCosetIsotopy p hw₀ c).toContinuousMap (t, z) = z := by
  rcases c with ⟨s, q⟩
  obtain ⟨g, rfl⟩ := Quotient.exists_rep q
  rw [cuffCosetIsotopy_mk]
  rw [cuffCosetCollar_def, Set.mem_ofPred_eq, not_le, cuffCosetAxis_mk,
    smul_range_geodesicLine] at hz
  exact fermiRadialShiftIsotopy_eq_self_of_le_infDist _ hw₀ t hz.le

/-- **Global collar-shift ambient isotopy** of `P.pantsCover p`: simultaneously applies
`fermiRadialShiftIsotopy` on the pairwise-disjoint closed `2 * w₀`-collars of all boundary cuff
axes of `P.pantsCover p`. -/
def collarShiftIsotopy (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι)
    {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ) :
    TauCeti.AmbientIsotopy ℍ :=
  locallyFiniteClosedAmbientIsotopy
    (P.locallyFinite_cuffCosetCollar p hw₀ h6 hδ)
    (P.isClosed_cuffCosetCollar p w₀)
    (P.pairwise_disjoint_cuffCosetCollar p hw₀ h6 hδ)
    (P.cuffCosetIsotopy p hw₀)
    (P.cuffCosetIsotopy_fix_outside p hw₀)

/-- On any boundary cuff collar `c = ⟨s, [g]⟩`, `P.collarShiftIsotopy` equals
`fermiRadialShiftIsotopy (g * P.axis p s) hw₀`. -/
theorem collarShiftIsotopy_apply_of_mem (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι)
    {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ)
    (t : I) {s : Fin 3} {g : P.pantsSubgroup p} {z : ℍ}
    (hz : z ∈ P.cuffCosetCollar p w₀ ⟨s, QuotientGroup.mk g⟩) :
    (P.collarShiftIsotopy p hw₀ h6 hδ).toContinuousMap (t, z) =
      (fermiRadialShiftIsotopy ((g.1 : PSL(2, ℝ)) * P.axis p s) hw₀).toContinuousMap (t, z) := by
  rw [collarShiftIsotopy, locallyFiniteClosedAmbientIsotopy_apply_of_mem _ _ _ _ _ t hz,
    cuffCosetIsotopy_mk]

/-- Outside the union of all boundary cuff collars, `P.collarShiftIsotopy` is the identity. -/
theorem collarShiftIsotopy_apply_of_not_mem (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (p : ι) {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ)
    (t : I) {z : ℍ} (hz : z ∉ ⋃ c : P.CuffCoset p, P.cuffCosetCollar p w₀ c) :
    (P.collarShiftIsotopy p hw₀ h6 hδ).toContinuousMap (t, z) = z := by
  rw [collarShiftIsotopy, locallyFiniteClosedAmbientIsotopy_apply_of_not_mem _ _ _ _ _ t hz]

/-- `P.collarShiftIsotopy` is `P.pantsGroup p`-equivariant. -/
theorem isEquivariantAmbientIsotopy_collarShiftIsotopy (P : PantsDecomposition Γ ι)
    [DiscreteTopology Γ] (p : ι) {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ)
    (hδ : P.IsCuffAxisSep δ) :
    IsEquivariantAmbientIsotopy (P.pantsGroup p) (P.collarShiftIsotopy p hw₀ h6 hδ) := by
  rw [P.isEquivariantAmbientIsotopy_pantsGroup_iff p]
  intro t h z
  have hcol_smul : ∀ (s : Fin 3) (g : P.pantsSubgroup p) (w : ℍ),
      (h.1 : PSL(2, ℝ)) • w ∈ P.cuffCosetCollar p w₀ ⟨s, QuotientGroup.mk (h * g)⟩ ↔
        w ∈ P.cuffCosetCollar p w₀ ⟨s, QuotientGroup.mk g⟩ := by
    intro s g w
    simp only [cuffCosetCollar_def, cuffCosetAxis_mk, Set.mem_ofPred_eq]
    have hax : ((h * g : P.pantsSubgroup p).1 : PSL(2, ℝ)) •
        Set.range (geodesicLine (P.axis p s)) =
        (h.1 : PSL(2, ℝ)) • ((g.1 : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s))) := by
      change ((h.1 * g.1 : Γ) : PSL(2, ℝ)) • _ = _
      rw [Subgroup.coe_mul, mul_smul]
    have himg : (h.1 : PSL(2, ℝ)) • ((g.1 : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s))) =
        (fun x : ℍ ↦ (h.1 : PSL(2, ℝ)) • x) ''
          ((g.1 : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s))) := rfl
    rw [hax, himg, Metric.infDist_image (isometry_smul ℍ (h.1 : PSL(2, ℝ)))]
  by_cases hz : ∃ c : P.CuffCoset p, z ∈ P.cuffCosetCollar p w₀ c
  · obtain ⟨⟨s, q⟩, hzq⟩ := hz
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    have hhz : (h.1 : PSL(2, ℝ)) • z ∈ P.cuffCosetCollar p w₀ ⟨s, QuotientGroup.mk (h * g)⟩ :=
      (hcol_smul s g z).2 hzq
    rw [P.collarShiftIsotopy_apply_of_mem p hw₀ h6 hδ t hhz,
      P.collarShiftIsotopy_apply_of_mem p hw₀ h6 hδ t hzq]
    rcases hp : (fermiCoord ((g.1 : PSL(2, ℝ)) * P.axis p s)).symm z with ⟨u, r⟩
    have hz_eq : fermiCoord ((g.1 : PSL(2, ℝ)) * P.axis p s) (u, r) = z := by
      rw [← hp, Homeomorph.apply_symm_apply]
    have hhz_eq : fermiCoord (((h * g : P.pantsSubgroup p).1 : PSL(2, ℝ)) * P.axis p s) (u, r) =
        (h.1 : PSL(2, ℝ)) • z := by
      rw [← hz_eq, ← fermiCoord_mul_left, ← mul_assoc]; rfl
    rw [← hhz_eq, ← hz_eq, fermiRadialShiftIsotopy_apply_fermiCoord,
      fermiRadialShiftIsotopy_apply_fermiCoord, ← fermiCoord_mul_left, ← mul_assoc]
    rfl
  · have hz' : z ∉ ⋃ c : P.CuffCoset p, P.cuffCosetCollar p w₀ c :=
      fun hm ↦ hz (Set.mem_iUnion.mp hm)
    have hhz' : (h.1 : PSL(2, ℝ)) • z ∉ ⋃ c : P.CuffCoset p, P.cuffCosetCollar p w₀ c := by
      rw [Set.mem_iUnion]
      rintro ⟨⟨s, q⟩, hmem⟩
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      have hmem' : (h.1 : PSL(2, ℝ)) • z ∈
          P.cuffCosetCollar p w₀ ⟨s, QuotientGroup.mk (h * (h⁻¹ * g))⟩ := by
        simpa [mul_inv_cancel_left] using hmem
      exact hz ⟨⟨s, QuotientGroup.mk (h⁻¹ * g)⟩, (hcol_smul s (h⁻¹ * g) z).1 hmem'⟩
    rw [P.collarShiftIsotopy_apply_of_not_mem p hw₀ h6 hδ t hhz',
      P.collarShiftIsotopy_apply_of_not_mem p hw₀ h6 hδ t hz']

/-- `P.collarShiftIsotopy` keeps `(interior (P.pantsCover p))ᶜ` outside `interior (P.pantsCover p)`
at all times `t ∈ I`. -/
theorem collarShiftIsotopy_out (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι)
    {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ)
    (t : I) (z : ℍ) (hz : z ∉ interior (P.pantsCover p)) :
    (P.collarShiftIsotopy p hw₀ h6 hδ).toContinuousMap (t, z) ∉ interior (P.pantsCover p) := by
  by_cases hmem : ∃ c : P.CuffCoset p, z ∈ P.cuffCosetCollar p w₀ c
  · obtain ⟨⟨s, q⟩, hzq⟩ := hmem
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    rw [P.interior_pantsCover_eq_iInter_leftHalfPlane p] at hz ⊢
    simp only [Set.mem_iInter, not_forall] at hz
    obtain ⟨g', s', hnotL⟩ := hz
    have hsame : (⟨s, QuotientGroup.mk g⟩ : P.CuffCoset p) = ⟨s', QuotientGroup.mk g'⟩ := by
      by_contra hne
      have hgt := P.mem_leftHalfPlane_and_gt_of_mem_other_collar p hw₀ h6 hδ hne hzq
      rcases hp : (fermiCoord ((g'.1 : PSL(2, ℝ)) * P.axis p s')).symm z with ⟨u, r⟩
      have hz_eq : fermiCoord ((g'.1 : PSL(2, ℝ)) * P.axis p s') (u, r) = z := by
        rw [← hp, Homeomorph.apply_symm_apply]
      rw [hp] at hgt
      apply hnotL
      rw [smul_leftHalfPlane, ← hz_eq, fermiCoord_mem_leftHalfPlane_iff]
      linarith
    have hnotL_g : z ∉ leftHalfPlane ((g.1 : PSL(2, ℝ)) * P.axis p s) := by
      have hs_eq : s = s' := congrArg Sigma.fst hsame
      subst hs_eq
      have hq_eq : (QuotientGroup.mk g :
          P.pantsSubgroup p ⧸ (Subgroup.zpowers (P.gen p s)).subgroupOf (P.pantsSubgroup p)) =
          QuotientGroup.mk g' := eq_of_heq (Sigma.mk.inj hsame).2
      have hk : g.1⁻¹ * g'.1 ∈ Subgroup.zpowers (P.gen p s) := by
        have h1 : g⁻¹ * g' ∈ (Subgroup.zpowers (P.gen p s)).subgroupOf (P.pantsSubgroup p) := by
          simpa [QuotientGroup.leftRel_apply] using Quotient.exact hq_eq
        exact h1
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hk
      have hg' : g'.1 = g.1 * (P.gen p s) ^ k := by rw [hk]; group
      rw [smul_leftHalfPlane, hg', Subgroup.coe_mul, mul_assoc, ← smul_leftHalfPlane,
        ← smul_leftHalfPlane, P.gen_zpow_smul_leftHalfPlane, smul_leftHalfPlane] at hnotL
      exact hnotL
    rw [P.collarShiftIsotopy_apply_of_mem p hw₀ h6 hδ t hzq]
    rcases hp : (fermiCoord ((g.1 : PSL(2, ℝ)) * P.axis p s)).symm z with ⟨u, r⟩
    have hz_eq : fermiCoord ((g.1 : PSL(2, ℝ)) * P.axis p s) (u, r) = z := by
      rw [← hp, Homeomorph.apply_symm_apply]
    have hr : r ≤ 0 := by
      rw [← hz_eq, fermiCoord_mem_leftHalfPlane_iff, not_lt] at hnotL_g; exact hnotL_g
    intro h_in
    have hL := Set.mem_iInter₂.1 h_in g s
    rw [smul_leftHalfPlane, ← hz_eq, fermiRadialShiftIsotopy_apply_fermiCoord,
      fermiCoord_mem_leftHalfPlane_iff] at hL
    have hle := radialShiftFun_nonpos hw₀ t.2 hr
    nlinarith [t.2.1]
  · have hz' : z ∉ ⋃ c : P.CuffCoset p, P.cuffCosetCollar p w₀ c :=
      fun hm ↦ hmem (Set.mem_iUnion.mp hm)
    rw [P.collarShiftIsotopy_apply_of_not_mem p hw₀ h6 hδ t hz']
    exact hz

/-- The extended pants cover `P_ext := H.finalHomeomorph '' P.pantsCover p`. -/
def pantsExtCover (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι)
    {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ) : Set ℍ :=
  (P.collarShiftIsotopy p hw₀ h6 hδ).finalHomeomorph '' P.pantsCover p

/-- Unfolding lemma for `P.pantsExtCover`. -/
theorem pantsExtCover_def (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι)
    {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ) :
    P.pantsExtCover p hw₀ h6 hδ =
      (P.collarShiftIsotopy p hw₀ h6 hδ).finalHomeomorph '' P.pantsCover p := by rfl

/-- `interior (P.pantsExtCover ...)` equals `H.finalHomeomorph '' interior (P.pantsCover p)`. -/
theorem interior_pantsExtCover_eq_image (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι)
    {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ) :
    interior (P.pantsExtCover p hw₀ h6 hδ) =
      (P.collarShiftIsotopy p hw₀ h6 hδ).finalHomeomorph '' interior (P.pantsCover p) := by
  rw [pantsExtCover_def, Homeomorph.image_interior]

/-- `H.finalHomeomorph` sends `(interior (P.pantsCover p))ᶜ` into `(interior P_ext)ᶜ`. -/
theorem collarShiftIsotopy_final_out (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι)
    {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ)
    (z : ℍ) (hz : z ∉ interior (P.pantsCover p)) :
    (P.collarShiftIsotopy p hw₀ h6 hδ).finalHomeomorph z ∉
      interior (P.pantsExtCover p hw₀ h6 hδ) := by
  rw [P.interior_pantsExtCover_eq_image p hw₀ h6 hδ,
    (P.collarShiftIsotopy p hw₀ h6 hδ).finalHomeomorph.injective.mem_set_image]
  exact hz

/-- `H.finalHomeomorph` is `P.pantsGroup p`-equivariant. -/
theorem collarShiftIsotopy_finalHomeomorph_smul (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (p : ι) {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ)
    (g : P.pantsGroup p) (z : ℍ) :
    (P.collarShiftIsotopy p hw₀ h6 hδ).finalHomeomorph (g • z) =
      g • (P.collarShiftIsotopy p hw₀ h6 hδ).finalHomeomorph z := by
  have heq := (isEquivariantAmbientIsotopy_def _ _).1
    (P.isEquivariantAmbientIsotopy_collarShiftIsotopy p hw₀ h6 hδ) 1 g z
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
    heq, ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]

/-- `P.pantsExtCover` is invariant under `P.pantsGroup p`. -/
theorem smul_pantsExtCover (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι)
    {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ)
    (g : P.pantsGroup p) :
    g • P.pantsExtCover p hw₀ h6 hδ = P.pantsExtCover p hw₀ h6 hδ := by
  have hfin_eq := P.collarShiftIsotopy_finalHomeomorph_smul p hw₀ h6 hδ g
  obtain ⟨γ, hγ, hγx⟩ := (P.mem_pantsGroup_iff p g.1).1 g.2
  have hcov_inv : g • P.pantsCover p = P.pantsCover p := by
    change (g.1 : PSL(2, ℝ)) • P.pantsCover p = P.pantsCover p
    rw [← hγx]
    exact P.smul_pantsCover_of_mem p hγ
  ext w
  rw [pantsExtCover_def, Set.mem_smul_set]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨g • u, ?_, hfin_eq u⟩
    rw [← hcov_inv]; exact Set.smul_mem_smul_set hu
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(P.collarShiftIsotopy p hw₀ h6 hδ).finalHomeomorph (g⁻¹ • u),
      ⟨g⁻¹ • u, ?_, rfl⟩, ?_⟩
    · have : g • (g⁻¹ • u) ∈ g • P.pantsCover p := by rw [smul_inv_smul, hcov_inv]; exact hu
      rwa [Set.smul_mem_smul_set_iff] at this
    · rw [← hfin_eq, smul_inv_smul]

/-- **Exact half-plane intersection formula for `interior (P.pantsExtCover ...)`**:
`interior P_ext = ⋂ (g : P.pantsGroup p) (s : Fin 3), shiftedLeftHalfPlane (g * P.axis p s) w₀`. -/
theorem interior_pantsExtCover_eq_iInter_shiftedLeftHalfPlane (P : PantsDecomposition Γ ι)
    [DiscreteTopology Γ] (p : ι) {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ)
    (hδ : P.IsCuffAxisSep δ) :
    interior (P.pantsExtCover p hw₀ h6 hδ) =
      ⋂ (g : P.pantsGroup p) (s : Fin 3),
        shiftedLeftHalfPlane ((g.1 : PSL(2, ℝ)) * P.axis p s) w₀ := by
  let H := P.collarShiftIsotopy p hw₀ h6 hδ
  have hcol_pres : ∀ (c : P.CuffCoset p) (z : ℍ),
      z ∈ P.cuffCosetCollar p w₀ c → H.finalHomeomorph z ∈ P.cuffCosetCollar p w₀ c := by
    intro c z hz
    rcases c with ⟨s, q⟩
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      P.collarShiftIsotopy_apply_of_mem p hw₀ h6 hδ 1 hz]
    rcases hp : (fermiCoord ((g.1 : PSL(2, ℝ)) * P.axis p s)).symm z with ⟨u, r⟩
    have hz_eq : fermiCoord ((g.1 : PSL(2, ℝ)) * P.axis p s) (u, r) = z := by
      rw [← hp, Homeomorph.apply_symm_apply]
    rw [cuffCosetCollar_def, Set.mem_ofPred_eq, cuffCosetAxis_mk, smul_range_geodesicLine,
      ← hz_eq, infDist_fermiCoord_range_geodesicLine, abs_le] at hz
    rw [cuffCosetCollar_def, Set.mem_ofPred_eq, cuffCosetAxis_mk, smul_range_geodesicLine,
      ← hz_eq, fermiRadialShiftIsotopy_apply_fermiCoord,
      infDist_fermiCoord_range_geodesicLine, abs_le]
    change -(2 * w₀) ≤ radialShiftFun w₀ 1 r ∧ radialShiftFun w₀ 1 r ≤ 2 * w₀
    by_cases hr0 : r ≤ 0
    · rw [radialShiftFun_of_mem_neg hw₀ 1 (by linarith : -2 * w₀ ≤ r) hr0]
      constructor <;> linarith
    · push Not at hr0
      by_cases hrw : r ≤ w₀
      · rw [radialShiftFun_of_mem_pos hw₀ 1 hr0.le hrw]; constructor <;> linarith
      · push Not at hrw
        rw [radialShiftFun_of_ge hw₀ 1 hrw.le]; constructor <;> linarith
  ext w
  let z : ℍ := H.finalHomeomorph.symm w
  have hw_eq : H.finalHomeomorph z = w := H.finalHomeomorph.apply_symm_apply w
  rw [P.interior_pantsExtCover_eq_image p hw₀ h6 hδ, ← hw_eq,
    H.finalHomeomorph.injective.mem_set_image, P.interior_pantsCover_eq_iInter_leftHalfPlane p]
  simp only [Set.mem_iInter]
  have hiff_sub : (∀ (g : P.pantsGroup p) (s : Fin 3),
      H.finalHomeomorph z ∈ shiftedLeftHalfPlane ((g.1 : PSL(2, ℝ)) * P.axis p s) w₀) ↔
      (∀ (g : P.pantsSubgroup p) (s : Fin 3),
        H.finalHomeomorph z ∈ shiftedLeftHalfPlane ((g.1 : PSL(2, ℝ)) * P.axis p s) w₀) := by
    constructor
    · intro h ⟨γ, hγ⟩ s
      exact h ⟨(γ : PSL(2, ℝ)), (P.mem_pantsGroup_iff p _).2 ⟨γ, hγ, rfl⟩⟩ s
    · intro h ⟨x, hx⟩ s
      obtain ⟨γ, hγ, rfl⟩ := (P.mem_pantsGroup_iff p x).1 hx
      exact h ⟨γ, hγ⟩ s
  rw [hiff_sub]
  by_cases hmem : ∃ c : P.CuffCoset p, z ∈ P.cuffCosetCollar p w₀ c
  · obtain ⟨⟨s₀, q₀⟩, hzq⟩ := hmem
    obtain ⟨g₀, rfl⟩ := Quotient.exists_rep q₀
    have hHz_col : H.finalHomeomorph z ∈ P.cuffCosetCollar p w₀ ⟨s₀, QuotientGroup.mk g₀⟩ :=
      hcol_pres ⟨s₀, QuotientGroup.mk g₀⟩ z hzq
    have hsame_shift : ∀ (g : P.pantsSubgroup p) (s : Fin 3),
        (⟨s₀, QuotientGroup.mk g₀⟩ : P.CuffCoset p) = ⟨s, QuotientGroup.mk g⟩ →
        (z ∈ (g.1 : PSL(2, ℝ)) • leftHalfPlane (P.axis p s) ↔
          H.finalHomeomorph z ∈ shiftedLeftHalfPlane ((g.1 : PSL(2, ℝ)) * P.axis p s) w₀) := by
      intro g s hsame
      have hs_eq : s₀ = s := congrArg Sigma.fst hsame
      subst hs_eq
      have hq_eq : (QuotientGroup.mk g₀ :
          P.pantsSubgroup p ⧸ (Subgroup.zpowers (P.gen p s₀)).subgroupOf (P.pantsSubgroup p)) =
          QuotientGroup.mk g := eq_of_heq (Sigma.mk.inj hsame).2
      have hk : g₀.1⁻¹ * g.1 ∈ Subgroup.zpowers (P.gen p s₀) := by
        have h1 : g₀⁻¹ * g ∈ (Subgroup.zpowers (P.gen p s₀)).subgroupOf (P.pantsSubgroup p) := by
          simpa [QuotientGroup.leftRel_apply] using Quotient.exact hq_eq
        exact h1
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hk
      have hg_eq : g.1 = g₀.1 * (P.gen p s₀) ^ k := by rw [hk]; group
      have hL_eq : (g.1 : PSL(2, ℝ)) • leftHalfPlane (P.axis p s₀) =
          leftHalfPlane ((g₀.1 : PSL(2, ℝ)) * P.axis p s₀) := by
        rw [hg_eq, Subgroup.coe_mul, mul_smul, P.gen_zpow_smul_leftHalfPlane, smul_leftHalfPlane]
      have hS_eq : shiftedLeftHalfPlane ((g.1 : PSL(2, ℝ)) * P.axis p s₀) w₀ =
          shiftedLeftHalfPlane ((g₀.1 : PSL(2, ℝ)) * P.axis p s₀) w₀ := by
        have hmul : (g.1 : PSL(2, ℝ)) * P.axis p s₀ =
            ((g₀.1 : PSL(2, ℝ)) * P.axis p s₀) *
              ((dilation (k * translationLength (P.isHyperbolic p s₀)) : SL(2, ℝ)) :
                PSL(2, ℝ)) := by
          rw [hg_eq, Subgroup.coe_mul, mul_assoc, P.gen_zpow_eq_conj_dilation]; group
        rw [hmul, shiftedLeftHalfPlane_mul_dilation]
      rw [hL_eq, hS_eq, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
        TauCeti.AmbientIsotopy.final_apply, P.collarShiftIsotopy_apply_of_mem p hw₀ h6 hδ 1 hzq]
      rcases hp : (fermiCoord ((g₀.1 : PSL(2, ℝ)) * P.axis p s₀)).symm z with ⟨u, r⟩
      have hz_eq : fermiCoord ((g₀.1 : PSL(2, ℝ)) * P.axis p s₀) (u, r) = z := by
        rw [← hp, Homeomorph.apply_symm_apply]
      rw [← hz_eq, fermiCoord_mem_leftHalfPlane_iff, fermiRadialShiftIsotopy_apply_fermiCoord,
        mem_shiftedLeftHalfPlane_iff_fermiCoord]
      exact (radialShiftFun_one_pos_iff hw₀ r).symm
    constructor
    · intro h g s
      by_cases hsame : (⟨s₀, QuotientGroup.mk g₀⟩ : P.CuffCoset p) = ⟨s, QuotientGroup.mk g⟩
      · exact (hsame_shift g s hsame).1 (h g s)
      · have hgt := P.mem_leftHalfPlane_and_gt_of_mem_other_collar p hw₀ h6 hδ hsame hHz_col
        rw [shiftedLeftHalfPlane_def, Set.mem_ofPred_eq]; linarith
    · intro h g s
      by_cases hsame : (⟨s₀, QuotientGroup.mk g₀⟩ : P.CuffCoset p) = ⟨s, QuotientGroup.mk g⟩
      · exact (hsame_shift g s hsame).2 (h g s)
      · have hgt := P.mem_leftHalfPlane_and_gt_of_mem_other_collar p hw₀ h6 hδ hsame hzq
        rcases hp : (fermiCoord ((g.1 : PSL(2, ℝ)) * P.axis p s)).symm z with ⟨u, r⟩
        have hz_eq : fermiCoord ((g.1 : PSL(2, ℝ)) * P.axis p s) (u, r) = z := by
          rw [← hp, Homeomorph.apply_symm_apply]
        rw [hp] at hgt
        rw [smul_leftHalfPlane, ← hz_eq, fermiCoord_mem_leftHalfPlane_iff]; linarith
  · have hz' : z ∉ ⋃ c : P.CuffCoset p, P.cuffCosetCollar p w₀ c :=
      fun hm ↦ hmem (Set.mem_iUnion.mp hm)
    have hHz : H.finalHomeomorph z = z := by
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      exact P.collarShiftIsotopy_apply_of_not_mem p hw₀ h6 hδ 1 hz'
    rw [hHz]
    refine forall₂_congr fun g s ↦ ?_
    have hgt : 2 * w₀ <
        Metric.infDist z (Set.range (geodesicLine ((g.1 : PSL(2, ℝ)) * P.axis p s))) := by
      have hnot : z ∉ P.cuffCosetCollar p w₀ ⟨s, QuotientGroup.mk g⟩ :=
        fun h ↦ hz' (Set.mem_iUnion.2 ⟨_, h⟩)
      simpa [cuffCosetCollar_def, cuffCosetAxis_mk, smul_range_geodesicLine] using hnot
    rcases hp : (fermiCoord ((g.1 : PSL(2, ℝ)) * P.axis p s)).symm z with ⟨u, r⟩
    have hz_eq : fermiCoord ((g.1 : PSL(2, ℝ)) * P.axis p s) (u, r) = z := by
      rw [← hp, Homeomorph.apply_symm_apply]
    rw [← hz_eq, infDist_fermiCoord_range_geodesicLine] at hgt
    rw [smul_leftHalfPlane, ← hz_eq, fermiCoord_mem_leftHalfPlane_iff,
      mem_shiftedLeftHalfPlane_iff_fermiCoord]
    rcases lt_abs.mp hgt with hpos | hneg
    · exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    · exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `interior (P.pantsCover p) ⊆ interior (P.pantsExtCover ...)`. -/
theorem interior_pantsCover_subset_interior_pantsExtCover (P : PantsDecomposition Γ ι)
    [DiscreteTopology Γ] (p : ι) {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ)
    (hδ : P.IsCuffAxisSep δ) :
    interior (P.pantsCover p) ⊆ interior (P.pantsExtCover p hw₀ h6 hδ) := by
  intro z hz
  rw [P.interior_pantsExtCover_eq_iInter_shiftedLeftHalfPlane p hw₀ h6 hδ]
  rw [P.interior_pantsCover_eq_iInter_leftHalfPlane p] at hz
  refine Set.mem_iInter₂.2 fun ⟨x, hx⟩ s ↦ ?_
  obtain ⟨γ, hγ, rfl⟩ := (P.mem_pantsGroup_iff p x).1 hx
  have hL := Set.mem_iInter₂.1 hz ⟨γ, hγ⟩ s
  rw [smul_leftHalfPlane] at hL
  exact leftHalfPlane_subset_shiftedLeftHalfPlane _ hw₀ hL

/-- **Klein-disk convexity of `interior (P.pantsExtCover ...)`**. -/
theorem convex_kleinVal_interior_pantsExtCover (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (p : ι) {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ) :
    Convex ℝ (kleinVal '' interior (P.pantsExtCover p hw₀ h6 hδ)) := by
  rw [P.interior_pantsExtCover_eq_iInter_shiftedLeftHalfPlane p hw₀ h6 hδ]
  have hinj : Function.Injective kleinVal :=
    Subtype.val_injective.comp kleinHomeomorph.injective
  have heq :
      kleinVal '' (⋂ (g : P.pantsGroup p) (s : Fin 3),
        shiftedLeftHalfPlane ((g.1 : PSL(2, ℝ)) * P.axis p s) w₀) =
      ⋂ idx : P.pantsGroup p × Fin 3,
        kleinVal '' shiftedLeftHalfPlane ((idx.1.1 : PSL(2, ℝ)) * P.axis p idx.2) w₀ := by
    ext u
    simp only [Set.mem_image, Set.mem_iInter]
    constructor
    · rintro ⟨z, hz, rfl⟩ ⟨g, s⟩; exact ⟨z, hz g s, rfl⟩
    · intro h
      obtain ⟨z, _, rfl⟩ := h (1, 0)
      exact ⟨z, fun g s ↦ by obtain ⟨z', hz', hzz⟩ := h (g, s); exact hinj hzz ▸ hz', rfl⟩
  rw [heq]
  exact convex_iInter fun idx ↦ convex_kleinVal_shiftedLeftHalfPlane _ hw₀

end PantsDecomposition

end TauCeti.UpperHalfPlane
