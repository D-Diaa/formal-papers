module

public import PaperLib.Topology.SurfaceMappingClass.CrossCoords
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.PantsGraph
public import PaperLib.Topology.SurfaceMappingClass.GeodesicIsotopy
public import PaperLib.Topology.SurfaceMappingClass.PantsKneser
public import PaperLib.Topology.SurfaceMappingClass.PantsSurgery

import PaperLib.Topology.SurfaceMappingClass.GeodesicLift
import PaperLib.Topology.SurfaceMappingClass.HyperbolicCover
import PaperLib.Topology.SurfaceMappingClass.HyperbolicEndpoint
import PaperLib.Topology.SurfaceMappingClass.HyperbolicGeodesic

/-!
# Geodesic Representatives, Exact Intersection Numbers, and Crossing Lifts

Bridges the abstract curve-system API (`CurveSystem.lean`) on closed hyperbolic surfaces
`HyperbolicSurface g hg` (`2 ≤ g`) to canonical primitive simple closed geodesics:

1. `TopologicalSpace.GeodesicCurveRep`, `geodesicRep`, `geodesicSet`: canonical primitive simple
   closed geodesic representative of every `α : EssentialCurveClass (HyperbolicSurface g hg)`,
   characterizing `IsDisjointCurveSystem` by pairwise disjointness of geodesic representatives,
   applying the Kneser bound from `PantsKneser.lean` to show `P.card ≤ 1 + 2 * (4 * g) ^ 2`, and
   extending any disjoint curve system to a pants decomposition.
2. `TopologicalSpace.geomIntersectionNum_closedGeodesicSet_eq_encard`: proves that simple closed
   geodesics realize the exact geometric intersection number `geomIntersectionNum`.
3. `TopologicalSpace.surfaceCrossingSign_eq_true_iff_not_crossingSign`,
   `exists_crossing_lift_of_inter_eq_one`, and `exists_crossing_lifts_of_inter_eq_two_opposite`:
   connects `PantsSurgery.surfaceCrossingSign` to `CrossCoords.crossingSign` and extracts normalized
   crossing lifts for `RibbonOne` and `RibbonTwo`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Canonical Simple Closed Geodesic Representatives -/

section CanonicalGeodesicRep

/-- A primitive simple closed geodesic representative of an essential curve class `α` on
`HyperbolicSurface g hg`. -/
structure GeodesicCurveRep {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) where
  /-- Hyperbolic deck element whose invariant axis projects to the geodesic. -/
  γ : PSL(2, ℝ)
  /-- Membership of `γ` in the surface deck group. -/
  mem : γ ∈ hyperbolicSurfaceGroup g hg
  /-- Nontriviality of `γ`. -/
  ne_one : γ ≠ 1
  /-- Primitivity of `γ` in the surface deck group. -/
  prim : IsPrimitiveHyp g hg γ
  /-- Simplicity: every deck translate of the axis either coincides with or is disjoint from it. -/
  axis_disj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
    δ • hyperbolicAxis g hg γ mem ne_one = hyperbolicAxis g hg γ mem ne_one ∨
      Disjoint (δ • hyperbolicAxis g hg γ mem ne_one) (hyperbolicAxis g hg γ mem ne_one)
  /-- The projected simple closed geodesic represents `α`. -/
  mk_eq : EssentialCurveClass.mk (closedGeodesicSet hg γ mem ne_one)
    (isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint hg mem ne_one prim axis_disj) =
    α

/-- Canonical choice of primitive simple closed geodesic representative for an essential curve
class `α` on `HyperbolicSurface g hg`. -/
def geodesicRep {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) : GeodesicCurveRep hg α := by
  have hex : ∃ (γ : PSL(2, ℝ)) (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
      (hprim : IsPrimitiveHyp g hg γ)
      (hdisj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
        δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
          Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne)),
      EssentialCurveClass.mk (closedGeodesicSet hg γ hγ hne)
        (isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint hg hγ hne hprim hdisj) =
        α := by
    obtain ⟨C, hC, rfl⟩ := EssentialCurveClass.mk_surjective α
    obtain ⟨γ, hγ, hne, hprim, hdisj, hiso⟩ := exists_ambientIsotopy_to_closedGeodesic hg hC
    exact ⟨γ, hγ, hne, hprim, hdisj,
      EssentialCurveClass.mk_eq_mk_iff.mpr hiso.symm⟩
  exact
    { γ := hex.choose
      mem := hex.choose_spec.choose
      ne_one := hex.choose_spec.choose_spec.choose
      prim := hex.choose_spec.choose_spec.choose_spec.choose
      axis_disj := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
      mk_eq := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec }

/-- The canonical simple closed geodesic subset of `HyperbolicSurface g hg` representing `α`. -/
def geodesicSet {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) : Set (HyperbolicSurface g hg) :=
  closedGeodesicSet hg (geodesicRep hg α).γ (geodesicRep hg α).mem (geodesicRep hg α).ne_one

/-- Unfolding formula for `geodesicSet`. -/
theorem geodesicSet_def {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    geodesicSet hg α =
      closedGeodesicSet hg (geodesicRep hg α).γ (geodesicRep hg α).mem
        (geodesicRep hg α).ne_one := rfl

/-- `geodesicSet hg α` is an essential simple closed curve. -/
theorem geodesicSet_isEssential {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    IsEssentialSimpleClosedCurve (geodesicSet hg α) :=
  isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint hg
    (geodesicRep hg α).mem (geodesicRep hg α).ne_one
    (geodesicRep hg α).prim (geodesicRep hg α).axis_disj

/-- `geodesicSet hg α` is a simple closed geodesic in the sense of `PantsKneser`. -/
theorem geodesicSet_isSimpleClosedGeodesic {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    IsSimpleClosedGeodesic hg (geodesicSet hg α) :=
  ⟨(geodesicRep hg α).γ, (geodesicRep hg α).mem, (geodesicRep hg α).ne_one,
    (geodesicRep hg α).axis_disj, rfl⟩

/-- `geodesicSet hg α` represents the curve class `α`. -/
@[simp] theorem mk_geodesicSet {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    EssentialCurveClass.mk (geodesicSet hg α) (geodesicSet_isEssential hg α) = α :=
  (geodesicRep hg α).mk_eq

/-- Any primitive simple closed geodesic representing `α` equals `geodesicSet hg α`. -/
theorem closedGeodesicSet_eq_geodesicSet_of_mk_eq {g : ℕ} (hg : 2 ≤ g)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    (hprim : IsPrimitiveHyp g hg γ)
    (hdisj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne))
    {α : EssentialCurveClass (HyperbolicSurface g hg)}
    (hmk : EssentialCurveClass.mk (closedGeodesicSet hg γ hγ hne)
      (isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint hg hγ hne hprim hdisj) =
      α) :
    closedGeodesicSet hg γ hγ hne = geodesicSet hg α := by
  have hiso : IsAmbientlyIsotopicSet (closedGeodesicSet hg γ hγ hne) (geodesicSet hg α) :=
    EssentialCurveClass.mk_eq_mk_iff.mp (hmk.trans (mk_geodesicSet hg α).symm)
  exact closedGeodesicSet_eq_of_isAmbientlyIsotopicSet hg hγ hne
    (geodesicRep hg α).mem (geodesicRep hg α).ne_one (geodesicRep hg α).axis_disj hiso

/-- Two essential curve classes on `HyperbolicSurface g hg` have equal canonical geodesics if and
only if they are equal. -/
@[simp] theorem geodesicSet_eq_iff {g : ℕ} (hg : 2 ≤ g)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)} :
    geodesicSet hg α = geodesicSet hg β ↔ α = β := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [← mk_geodesicSet hg α, ← mk_geodesicSet hg β]
  exact EssentialCurveClass.mk_eq_mk_iff.mpr (h ▸ IsAmbientlyIsotopicSet.refl _)

/-- Injectivity of `geodesicSet hg`. -/
theorem geodesicSet_injective {g : ℕ} (hg : 2 ≤ g) :
    Function.Injective (geodesicSet hg) :=
  fun _ _ h ↦ (geodesicSet_eq_iff hg).mp h

/-- On `HyperbolicSurface g hg`, a finite set `P` of essential curve classes is a disjoint curve
system if and only if its canonical geodesic representatives are pairwise disjoint. -/
theorem isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet {g : ℕ} (hg : 2 ≤ g)
    (P : Finset (EssentialCurveClass (HyperbolicSurface g hg))) :
    IsDisjointCurveSystem P ↔
      ∀ α ∈ P, ∀ β ∈ P, α ≠ β → Disjoint (geodesicSet hg α) (geodesicSet hg β) := by
  constructor
  · rintro ⟨rep, hrep, hdisj⟩ α hα β hβ hne
    obtain ⟨hC₁, hm₁⟩ := hrep ⟨α, hα⟩
    obtain ⟨hC₂, hm₂⟩ := hrep ⟨β, hβ⟩
    have hiso₁ : IsAmbientlyIsotopicSet (rep ⟨α, hα⟩) (geodesicSet hg α) :=
      EssentialCurveClass.mk_eq_mk_iff.mp (hm₁.trans (mk_geodesicSet hg α).symm)
    have hiso₂ : IsAmbientlyIsotopicSet (rep ⟨β, hβ⟩) (geodesicSet hg β) :=
      EssentialCurveClass.mk_eq_mk_iff.mp (hm₂.trans (mk_geodesicSet hg β).symm)
    have hd : Disjoint (rep ⟨α, hα⟩) (rep ⟨β, hβ⟩) :=
      hdisj (fun h ↦ hne (congrArg Subtype.val h))
    rcases closedGeodesicSet_eq_or_disjoint_of_disjoint_curves hg hd
        (geodesicRep hg α).mem (geodesicRep hg α).ne_one
        (geodesicRep hg β).mem (geodesicRep hg β).ne_one hiso₁ hiso₂ with heq | hdg
    · exact absurd ((geodesicSet_eq_iff hg).mp heq) hne
    · exact hdg
  · intro hpair
    refine ⟨fun α ↦ geodesicSet hg α.1,
      fun α ↦ ⟨geodesicSet_isEssential hg α.1, mk_geodesicSet hg α.1⟩,
      fun α β hne ↦ hpair α.1 α.2 β.1 β.2 (fun h ↦ hne (Subtype.ext h))⟩

/-- Every disjoint curve system on `HyperbolicSurface g hg` satisfies the Kneser upper bound
`P.card ≤ 1 + 2 * (4 * g) ^ 2`. -/
theorem card_le_of_isDisjointCurveSystem_hyperbolic {g : ℕ} (hg : 2 ≤ g)
    {P : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    (hP : IsDisjointCurveSystem P) :
    P.card ≤ 1 + 2 * (4 * g) ^ 2 := by
  classical
  have hpair := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg P).mp hP
  let S : Finset (Set (HyperbolicSurface g hg)) := P.image (geodesicSet hg)
  have hcard : P.card = S.card :=
    (Finset.card_image_of_injective P (geodesicSet_injective hg)).symm
  rw [hcard]
  refine card_le_of_pairwise_disjoint_isSimpleClosedGeodesic hg S ?_ ?_
  · intro G hG
    obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hG
    exact geodesicSet_isSimpleClosedGeodesic hg α
  · intro G₁ hG₁ G₂ hG₂ hne
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG₁)
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG₂)
    exact hpair α hα β hβ fun h ↦ hne (by rw [h])

/-- Every disjoint curve system on `HyperbolicSurface g hg` extends to a pants decomposition. -/
theorem exists_pantsDecomposition_superset {g : ℕ} (hg : 2 ≤ g)
    {P : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    (hP : IsDisjointCurveSystem P) :
    ∃ Q : PantsDecomposition (HyperbolicSurface g hg), P ⊆ Q.1 := by
  classical
  let N : ℕ := 1 + 2 * (4 * g) ^ 2
  suffices h : ∀ k : ℕ, ∀ P : Finset (EssentialCurveClass (HyperbolicSurface g hg)),
      IsDisjointCurveSystem P → N - P.card ≤ k →
      ∃ Q : PantsDecomposition (HyperbolicSurface g hg), P ⊆ Q.1 from
    h (N - P.card) P hP le_rfl
  intro k
  induction k with
  | zero =>
    intro P hP hle
    have hPmax : IsPantsDecomposition P := by
      refine ⟨hP, fun Q hQ hsub ↦ (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
      have hQle : Q.card ≤ N := card_le_of_isDisjointCurveSystem_hyperbolic hg hQ
      have hPle : P.card ≤ N := card_le_of_isDisjointCurveSystem_hyperbolic hg hP
      omega
    exact ⟨⟨P, hPmax⟩, Finset.Subset.refl P⟩
  | succ k ih =>
    intro P hP hle
    by_cases hmax : IsPantsDecomposition P
    · exact ⟨⟨P, hmax⟩, Finset.Subset.refl P⟩
    · rw [isPantsDecomposition_iff] at hmax
      push Not at hmax
      obtain ⟨Q', hQ', hsub, hne⟩ := hmax hP
      have hlt : P.card < Q'.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
      have hQ'le : Q'.card ≤ N := card_le_of_isDisjointCurveSystem_hyperbolic hg hQ'
      obtain ⟨Q, hQsub⟩ := ih Q' hQ' (by omega)
      exact ⟨Q, hsub.trans hQsub⟩

/-- Every closed hyperbolic surface `HyperbolicSurface g hg` (`2 ≤ g`) admits at least one pants
decomposition. -/
theorem nonempty_pantsDecomposition_hyperbolic {g : ℕ} (hg : 2 ≤ g) :
    Nonempty (PantsDecomposition (HyperbolicSurface g hg)) := by
  obtain ⟨Q, _⟩ := exists_pantsDecomposition_superset hg isDisjointCurveSystem_empty
  exact ⟨Q⟩

/-- Characterization of maximality for a disjoint curve system `P` on `HyperbolicSurface g hg`:
`P` is a pants decomposition iff no curve outside `P` has canonical geodesic disjoint from all
geodesics of `P`. -/
theorem isPantsDecomposition_iff_forall_not_disjoint {g : ℕ} (hg : 2 ≤ g)
    {P : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    (hP : IsDisjointCurveSystem P) :
    IsPantsDecomposition P ↔
      ∀ β : EssentialCurveClass (HyperbolicSurface g hg), β ∉ P →
        ∃ α ∈ P, ¬ Disjoint (geodesicSet hg β) (geodesicSet hg α) := by
  classical
  constructor
  · intro hmax β hβ
    by_contra hall
    push Not at hall
    have hins : IsDisjointCurveSystem (insert β P) := by
      rw [isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet]
      have hPpair := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg P).mp hP
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huP
      · rcases Finset.mem_insert.mp hv with rfl | hvP
        · exact absurd rfl huv
        · exact hall v hvP
      · rcases Finset.mem_insert.mp hv with rfl | hvP
        · exact (hall u huP).symm
        · exact hPpair u huP v hvP huv
    have heq := hmax.2 (insert β P) hins (Finset.subset_insert β P)
    exact hβ (heq ▸ Finset.mem_insert_self β P)
  · intro hno
    refine ⟨hP, fun Q hQ hsub ↦ Finset.Subset.antisymm (fun β hβQ ↦ ?_) hsub⟩
    by_contra hβP
    obtain ⟨α, hαP, hnd⟩ := hno β hβP
    have hQpair := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg Q).mp hQ
    exact hnd (hQpair β hβQ α (hsub hαP) (fun h ↦ hβP (h ▸ hαP)))

end CanonicalGeodesicRep

/-! ### Section 2: Exact Geometric Intersection Number of Simple Closed Geodesics -/

section ExactIntersectionNumber

private lemma zpow_smul_equivariant_lift {g : ℕ} {hg : 2 ≤ g}
    {γ : hyperbolicSurfaceGroup g hg} {c : C(ℝ, ℍ)}
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) (n : ℤ) (t : ℝ) :
    c (t + (n : ℝ)) = (γ ^ n) • c t := by
  induction n using Int.induction_on generalizing t with
  | zero => simp
  | succ k ih =>
    specialize ih t
    push_cast at ih ⊢
    rw [← add_assoc, hper, ih, zpow_add_one, mul_smul]
    rw [← mul_smul, ← mul_smul, Commute.self_zpow γ k]
  | pred k ih =>
    have hinv : c (t - 1) = γ⁻¹ • c t := by
      have h1 := hper (t - 1)
      rw [sub_add_cancel] at h1
      rw [h1, inv_smul_smul]
    specialize ih (t - 1)
    push_cast at ih ⊢
    have hstep : t + (-(k : ℝ) - 1) = (t - 1) + (-(k : ℝ)) := by ring
    rw [hstep, ih, hinv, zpow_sub_one, mul_smul]

private lemma exists_injective_equivariant_lift_of_isotopy {g : ℕ} (hg : 2 ≤ g)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    (hprim : IsPrimitiveHyp g hg γ)
    (hdisj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne))
    {S : Set (HyperbolicSurface g hg)}
    (Φ : AmbientIsotopy (HyperbolicSurface g hg))
    (hΦ : Φ.finalHomeomorph '' closedGeodesicSet hg γ hγ hne = S) :
    ∃ (f : C(Circle, HyperbolicSurface g hg)) (c : C(ℝ, ℍ)),
      Function.Injective f ∧ Set.range f = S ∧
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : ℝ, c (t + 1) = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) • c t) := by
  let gmap : C(Circle, HyperbolicSurface g hg) := closedGeodesicMap hg γ hγ hne
  let c₀ : C(ℝ, ℍ) :=
    ⟨fun t ↦ geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
        (t * hyperbolicTranslationLength g hg γ hγ hne),
      (isometry_geodesicLine _).continuous.comp (continuous_id.mul continuous_const)⟩
  have hc₀_proj : ∀ t : ℝ,
      hyperbolicSurfaceProj g hg (c₀ t) = gmap (Circle.exp (2 * Real.pi * t)) := fun t ↦
    (closedGeodesicMap_apply_exp hg hγ hne t).symm
  have hc₀_per : ∀ t : ℝ, c₀ (t + 1) = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) • c₀ t :=
    fun t ↦ by
      change geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
          ((t + 1) * hyperbolicTranslationLength g hg γ hγ hne) =
        γ • geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
          (t * hyperbolicTranslationLength g hg γ hγ hne)
      rw [add_mul, one_mul, smul_geodesicLine_hyperbolicAxisFrame]
  let H_surf : C(I × Circle, HyperbolicSurface g hg) :=
    ⟨fun p ↦ Φ.toContinuousMap (p.1, gmap p.2),
      Φ.toContinuousMap.continuous.comp
        (continuous_fst.prodMk (gmap.continuous.comp continuous_snd))⟩
  have hz0 : hyperbolicSurfaceProj g hg (c₀ 0) = H_surf (0, 1) := by
    change hyperbolicSurfaceProj g hg (c₀ 0) = Φ.toContinuousMap (0, gmap 1)
    rw [Φ.map_zero_left]
    simpa [mul_zero] using hc₀_proj 0
  obtain ⟨Ht, γ_H, hH0, hHp, hHper⟩ := exists_equivariant_lift_homotopy hg H_surf hz0
  have hHt0 : ∀ t : ℝ, Ht (0, t) = c₀ t := fun t ↦ by
    have hcomp : hyperbolicSurfaceProj g hg ∘ (fun s ↦ Ht (0, s)) =
        hyperbolicSurfaceProj g hg ∘ c₀ := by
      ext s; simp only [Function.comp_apply, hHp, hc₀_proj]
      change Φ.toContinuousMap (0, gmap _) = _
      exact Φ.map_zero_left _
    exact congrFun ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
      (Ht.continuous.comp (continuous_const.prodMk continuous_id)) c₀.continuous hcomp 0 hH0) t
  have hγ_H : γ_H = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) := by
    have h1 : γ_H • c₀ 0 = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) • c₀ 0 := by
      rw [← hc₀_per 0, zero_add, ← hHt0 1, ← hHt0 0, ← hHper 0 0, zero_add]
    have h2 : ((⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg)⁻¹ * γ_H) • c₀ 0 = c₀ 0 := by
      rw [mul_smul, h1, inv_smul_smul]
    have h3 : (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg)⁻¹ * γ_H = 1 :=
      (Subgroup.eq_bot_iff_forall _).mp
        (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg (c₀ 0)) _ h2
    exact (inv_mul_eq_one.mp h3).symm
  let c : C(ℝ, ℍ) := ⟨fun t ↦ Ht (1, t), Ht.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f : C(Circle, HyperbolicSurface g hg) := Φ.final.comp gmap
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hu
    have hu' : Φ.finalHomeomorph (gmap u₁) = Φ.finalHomeomorph (gmap u₂) := by
      simpa [f, AmbientIsotopy.finalHomeomorph_apply] using hu
    exact closedGeodesicMap_injective_of_axis_disjoint hg hγ hne hprim hdisj
      (Φ.finalHomeomorph.injective hu')
  have hper : ∀ t : ℝ, c (t + 1) = (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) • c t := fun t ↦ by
    simpa [c, hγ_H] using hHper 1 t
  have hrg_f : Set.range f = S := by
    rw [← hΦ]; ext x
    simp only [f, Set.mem_range, ContinuousMap.comp_apply, AmbientIsotopy.finalHomeomorph_apply,
      Set.mem_image, closedGeodesicSet_eq_range, gmap]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨closedGeodesicMap hg γ hγ hne u, ⟨u, rfl⟩, hu⟩,
      fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
  exact ⟨f, c, hf_inj, hrg_f,
    fun t ↦ (hHp 1 t).trans (by simp [H_surf, f, AmbientIsotopy.final_apply]), hper⟩

/-- **Exact geometric intersection number of simple closed geodesics**: two distinct primitive
simple closed geodesics on `HyperbolicSurface g hg` realize the minimum intersection cardinality
across their ambient isotopy classes. -/
theorem geomIntersectionNum_closedGeodesicSet_eq_encard {g : ℕ} (hg : 2 ≤ g)
    {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1) (hprimA : IsPrimitiveHyp g hg γA)
    (hdisjA : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γA hγA hneA = hyperbolicAxis g hg γA hγA hneA ∨
        Disjoint (δ • hyperbolicAxis g hg γA hγA hneA) (hyperbolicAxis g hg γA hγA hneA))
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1) (hprimB : IsPrimitiveHyp g hg γB)
    (hdisjB : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γB hγB hneB = hyperbolicAxis g hg γB hγB hneB ∨
        Disjoint (δ • hyperbolicAxis g hg γB hγB hneB) (hyperbolicAxis g hg γB hγB hneB))
    (hneAB : closedGeodesicSet hg γA hγA hneA ≠ closedGeodesicSet hg γB hγB hneB) :
    geomIntersectionNum
      (EssentialCurveClass.mk (closedGeodesicSet hg γA hγA hneA)
        (isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint
          hg hγA hneA hprimA hdisjA))
      (EssentialCurveClass.mk (closedGeodesicSet hg γB hγB hneB)
        (isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint
          hg hγB hneB hprimB hdisjB)) =
      (closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB).encard := by
  classical
  set A := closedGeodesicSet hg γA hγA hneA
  set B := closedGeodesicSet hg γB hγB hneB
  set hA := hyperbolicAxisFrame g hg γA hγA hneA
  set hB := hyperbolicAxisFrame g hg γB hγB hneB
  set ℓB := hyperbolicTranslationLength g hg γB hγB hneB
  have hℓB : 0 < ℓB := hyperbolicTranslationLength_pos g hg γB hγB hneB
  have hle := geomIntersectionNum_le_encard
    (h₁ := isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint
      hg hγA hneA hprimA hdisjA)
    (h₂ := isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint
      hg hγB hneB hprimB hdisjB)
    rfl rfl
  refine le_antisymm hle ?_
  rw [geomIntersectionNum_def]
  refine le_iInf fun C₁ ↦ le_iInf fun ⟨hC₁, hm₁⟩ ↦ le_iInf fun C₂ ↦ le_iInf fun ⟨hC₂, hm₂⟩ ↦ ?_
  -- First move `(C₁, C₂)` by ambient isotopy so `C₁ = A`
  obtain ⟨Φ₁, hΦ₁⟩ := EssentialCurveClass.mk_eq_mk_iff.mp hm₁
  let C₂' : Set (HyperbolicSurface g hg) := Φ₁.finalHomeomorph '' C₂
  have hcard_eq : (C₁ ∩ C₂).encard = (A ∩ C₂').encard := by
    have himg : Φ₁.finalHomeomorph '' (C₁ ∩ C₂) = A ∩ C₂' := by
      rw [Set.image_inter Φ₁.finalHomeomorph.injective, hΦ₁]
    rw [← himg, Φ₁.finalHomeomorph.injective.encard_image]
  rw [hcard_eq]
  have hisoB : IsAmbientlyIsotopicSet B C₂' :=
    (EssentialCurveClass.mk_eq_mk_iff.mp hm₂.symm).trans ⟨Φ₁, rfl⟩
  obtain ⟨Φ₂, hΦ₂⟩ := hisoB
  obtain ⟨f, c, hf_inj, hrg_f, hproj, hper⟩ :=
    exists_injective_equivariant_lift_of_isotopy hg hγB hneB hprimB hdisjB Φ₂ hΦ₂
  -- Uniform hyperbolic distance bound `dist (c t) (geodesicLine hB (t * ℓB)) ≤ M`
  let dFun : ℝ → ℝ := fun t ↦ dist (c t) (geodesicLine hB (t * ℓB))
  have hdFun_cont : Continuous dFun :=
    c.continuous.dist
      ((isometry_geodesicLine hB).continuous.comp (continuous_id.mul continuous_const))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image hdFun_cont).bddAbove
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hdist_le : ∀ t : ℝ, dist (c t) (geodesicLine hB (t * ℓB)) ≤ M := fun t ↦ by
    set n : ℤ := ⌊t⌋
    set s : ℝ := t - (n : ℝ)
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t),
      by linarith [Int.lt_floor_add_one t]⟩
    have hts : t = s + (n : ℝ) := by dsimp [s]; ring
    have hc_eq : c t = (γB ^ n) • c s := by
      rw [hts, zpow_smul_equivariant_lift hper n s]
      rfl
    have hg_eq : geodesicLine hB (t * ℓB) = (γB ^ n) • geodesicLine hB (s * ℓB) := by
      rw [hts, add_mul, zpow_smul_geodesicLine_hyperbolicAxisFrame hg hγB hneB n (s * ℓB)]
    rw [hc_eq, hg_eq, dist_smul]
    exact (hM₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  -- `Set.range c` is closed, connected, and has the same Cayley endpoints as `geodesicLine hB`
  have hrange_closed : IsClosed (Set.range c) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    set R : ℝ := dist z (geodesicLine hB 0) + M + 1
    let K : Set ℍ := c '' Set.Icc (-(R / ℓB)) (R / ℓB)
    have hK_cl : IsClosed K := (isCompact_Icc.image c.continuous).isClosed
    suffices hcl : z ∈ closure K by
      have hzK : z ∈ K := hK_cl.closure_eq ▸ hcl
      obtain ⟨t, _, rfl⟩ := hzK
      exact ⟨t, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w, ⟨t, rfl⟩, hdw⟩ := Metric.mem_closure_iff.mp hz (min ε 1) (lt_min hε one_pos)
    have hdw1 : dist z (c t) < 1 := lt_of_lt_of_le hdw (min_le_right _ _)
    have hdt : |t * ℓB| ≤ R := by
      have h1 : |t * ℓB| = dist (geodesicLine hB (t * ℓB)) (geodesicLine hB 0) := by
        rw [(isometry_geodesicLine hB).dist_eq, Real.dist_eq, sub_zero]
      rw [h1]
      calc dist (geodesicLine hB (t * ℓB)) (geodesicLine hB 0)
          ≤ dist (geodesicLine hB (t * ℓB)) (c t) + dist (c t) z + dist z (geodesicLine hB 0) := by
            linarith [dist_triangle (geodesicLine hB (t * ℓB)) (c t) (geodesicLine hB 0),
              dist_triangle (c t) z (geodesicLine hB 0)]
        _ ≤ M + 1 + dist z (geodesicLine hB 0) := by
            rw [dist_comm (geodesicLine hB (t * ℓB)) (c t), dist_comm (c t) z]
            linarith [hdist_le t, hdw1]
        _ = R := by ring
    have ht_abs : |t| ≤ R / ℓB := by
      rw [abs_mul, abs_of_pos hℓB] at hdt
      exact (le_div_iff₀ hℓB).mpr hdt
    exact ⟨c t, ⟨t, abs_le.mp ht_abs, rfl⟩, lt_of_lt_of_le hdw (min_le_left _ _)⟩
  have hrange_conn : IsConnected (Set.range c) := isConnected_range c.continuous
  have hrange_end : closure (cayleyEmbed '' Set.range c) ∩ Metric.sphere (0 : ℂ) 1 =
      {(onePointCayleyEquiv (hB • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
       (onePointCayleyEquiv (hB • (∞ : OnePoint ℝ)) : ℂ)} := by
    refine closure_cayleyEmbed_inter_sphere_of_bounded_dist hM0 ?_ ?_ ?_
    · rintro _ ⟨t, rfl⟩; exact ⟨t * ℓB, hdist_le t⟩
    · intro R; exact ⟨c (R / ℓB), ⟨R / ℓB, rfl⟩, R, le_rfl,
        by simpa [div_mul_cancel₀ R hℓB.ne'] using hdist_le (R / ℓB)⟩
    · intro R; exact ⟨c (R / ℓB), ⟨R / ℓB, rfl⟩, R, le_rfl,
        by simpa [div_mul_cancel₀ R hℓB.ne'] using hdist_le (R / ℓB)⟩
  -- For each `x ∈ A ∩ B`, pick a lift `z_x ∈ μ_x • axA ∩ axB` and `t_x` with `c t_x ∈ μ_x • axA`
  have hchoose : ∀ x ∈ A ∩ B, ∃ (μ : hyperbolicSurfaceGroup g hg) (z : ℍ),
      hyperbolicSurfaceProj g hg z = x ∧
      z ∈ (μ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA ∧
      z ∈ hyperbolicAxis g hg γB hγB hneB ∧
      ∃ t : ℝ, c t ∈ (μ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA := by
    intro x ⟨hxA, hxB⟩
    dsimp only [A, B] at hxA hxB
    rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxA hxB
    obtain ⟨zA, hzA, hzAp⟩ := hxA
    obtain ⟨zB, hzB, hzBp⟩ := hxB
    obtain ⟨μ, hμ⟩ := (hyperbolicSurfaceProj_eq_iff g hg zB zA).mp (hzBp.trans hzAp.symm)
    have hzB_in_μA : zB ∈ (μ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA := ⟨zA, hzA, hμ⟩
    have hL_ne : Set.range (geodesicLine ((μ : PSL(2, ℝ)) * hA)) ≠ Set.range (geodesicLine hB) := by
      intro heq
      apply hneAB
      dsimp only [A, B]
      rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis]
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw' : (μ : PSL(2, ℝ)) • w ∈ Set.range (geodesicLine hB) := by
          rw [← heq, ← smul_hyperbolicAxis_eq_range_geodesicLine]
          exact ⟨w, hw, rfl⟩
        exact ⟨(μ : PSL(2, ℝ)) • w, hw', hyperbolicSurfaceProj_smul g hg μ w⟩
      · rintro ⟨w, hw, rfl⟩
        have hw' : w ∈ (μ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA := by
          rw [smul_hyperbolicAxis_eq_range_geodesicLine, heq]; exact hw
        obtain ⟨u, hu, rfl⟩ := hw'
        exact ⟨u, hu, (hyperbolicSurfaceProj_smul g hg μ u).symm⟩
    have hlink : EndpointsLink
        (onePointCayleyEquiv (((μ : PSL(2, ℝ)) * hA) • ((0 : ℝ) : OnePoint ℝ)))
        (onePointCayleyEquiv (((μ : PSL(2, ℝ)) * hA) • (∞ : OnePoint ℝ)))
        (onePointCayleyEquiv (hB • ((0 : ℝ) : OnePoint ℝ)))
        (onePointCayleyEquiv (hB • (∞ : OnePoint ℝ))) :=
      (geodesicLine_inter_nonempty_iff_endpointsLink hL_ne).mp
        ⟨zB, by rwa [← smul_hyperbolicAxis_eq_range_geodesicLine], hzB⟩
    have hinter : (Set.range (geodesicLine ((μ : PSL(2, ℝ)) * hA)) ∩ Set.range c).Nonempty :=
      nonempty_inter_of_endpointsLink_of_isClosed
        (isometry_geodesicLine _).isClosedEmbedding.isClosed_range hrange_closed
        (isConnected_range (isometry_geodesicLine _).continuous) hrange_conn
        hlink (closure_cayleyEmbed_range_geodesicLine_inter_sphere _) hrange_end
    obtain ⟨w, hwA, t, hct⟩ := hinter
    refine ⟨μ, zB, hzBp, hzB_in_μA, hzB, t, ?_⟩
    rw [smul_hyperbolicAxis_eq_range_geodesicLine, hct]; exact hwA
  -- Build an injection `A ∩ B → A ∩ C₂'` sending `x` to `proj (c t_x)`
  let gmapAB : (A ∩ B : Set (HyperbolicSurface g hg)) →
      (A ∩ C₂' : Set (HyperbolicSurface g hg)) := fun x ↦
    let h := hchoose x.1 x.2
    let μ := h.choose
    let t := h.choose_spec.choose_spec.2.2.2.choose
    ⟨hyperbolicSurfaceProj g hg (c t), by
      have hct := h.choose_spec.choose_spec.2.2.2.choose_spec
      refine ⟨?_, ?_⟩
      · dsimp only [A]
        rw [closedGeodesicSet_eq_image_hyperbolicAxis]
        obtain ⟨u, hu, hu_eq⟩ := hct
        exact ⟨u, hu, (hyperbolicSurfaceProj_smul g hg μ u).symm.trans (congrArg _ hu_eq)⟩
      · rw [hproj t, ← hrg_f]; exact ⟨_, rfl⟩⟩
  have hgmapAB_inj : Function.Injective gmapAB := by
    intro x₁ x₂ hEq
    set h₁ := hchoose x₁.1 x₁.2
    set μ₁ := h₁.choose; set z₁ := h₁.choose_spec.choose
    set t₁ := h₁.choose_spec.choose_spec.2.2.2.choose
    have hz₁p : hyperbolicSurfaceProj g hg z₁ = x₁.1 := h₁.choose_spec.choose_spec.1
    have hz₁A : z₁ ∈ (μ₁ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA :=
      h₁.choose_spec.choose_spec.2.1
    have hz₁B : z₁ ∈ hyperbolicAxis g hg γB hγB hneB := h₁.choose_spec.choose_spec.2.2.1
    have hct₁ : c t₁ ∈ (μ₁ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA :=
      h₁.choose_spec.choose_spec.2.2.2.choose_spec
    set h₂ := hchoose x₂.1 x₂.2
    set μ₂ := h₂.choose; set z₂ := h₂.choose_spec.choose
    set t₂ := h₂.choose_spec.choose_spec.2.2.2.choose
    have hz₂p : hyperbolicSurfaceProj g hg z₂ = x₂.1 := h₂.choose_spec.choose_spec.1
    have hz₂A : z₂ ∈ (μ₂ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA :=
      h₂.choose_spec.choose_spec.2.1
    have hz₂B : z₂ ∈ hyperbolicAxis g hg γB hγB hneB := h₂.choose_spec.choose_spec.2.2.1
    have hct₂ : c t₂ ∈ (μ₂ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA :=
      h₂.choose_spec.choose_spec.2.2.2.choose_spec
    have hproj_eq : hyperbolicSurfaceProj g hg (c t₁) = hyperbolicSurfaceProj g hg (c t₂) :=
      congrArg Subtype.val hEq
    rw [hproj t₁, hproj t₂] at hproj_eq
    obtain ⟨n, hn⟩ := circleExp2Pi_eq_iff.mp (hf_inj hproj_eq)
    have hct_eq : c t₁ = (γB ^ n) • c t₂ := by
      rw [hn, zpow_smul_equivariant_lift hper n t₂]; rfl
    have hct₁_in₂ : c t₁ ∈ ((⟨γB, hγB⟩ ^ n * μ₂ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) •
        hyperbolicAxis g hg γA hγA hneA := by
      obtain ⟨u, hu, hu_eq⟩ := hct₂
      dsimp only at hu_eq
      refine ⟨u, hu, ?_⟩
      change ((γB ^ n) * (μ₂ : PSL(2, ℝ))) • u = c t₁
      rw [mul_smul, hu_eq, ← hct_eq]
    have hax_eq : (μ₁ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA =
        ((⟨γB, hγB⟩ ^ n * μ₂ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) •
          hyperbolicAxis g hg γA hγA hneA := by
      set δ := (⟨γB, hγB⟩ ^ n * μ₂)⁻¹ * μ₁
      rcases hdisjA (δ : PSL(2, ℝ)) δ.2 with hst | hdj
      · calc (μ₁ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA
            = ((⟨γB, hγB⟩ ^ n * μ₂ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) •
                ((δ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA) := by
              rw [← mul_smul]
              congr 1
              simp [δ, Subgroup.coe_mul, ← mul_assoc]
          _ = _ := by rw [hst]
      · exfalso
        obtain ⟨u₁, hu₁, hu₁_eq⟩ := hct₁
        obtain ⟨u₂, hu₂, hu₂_eq⟩ := hct₁_in₂
        dsimp only at hu₁_eq hu₂_eq
        exact Set.disjoint_left.mp hdj ⟨u₁, hu₁, by
          change (δ : PSL(2, ℝ)) • u₁ = u₂
          simp only [δ, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
          rw [hu₁_eq, ← hu₂_eq, Subgroup.coe_mul, inv_smul_smul]⟩ hu₂
    have hz₁_shiftA : (γB ^ (-n)) • z₁ ∈ (μ₂ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA := by
      rw [hax_eq] at hz₁A
      obtain ⟨u, hu, hu_eq⟩ := hz₁A
      dsimp only at hu_eq
      refine ⟨u, hu, ?_⟩
      rw [← hu_eq]
      simp only [Subgroup.coe_mul, Subgroup.coe_zpow, ← mul_smul, ← mul_assoc, ← zpow_add,
        neg_add_cancel, zpow_zero, one_mul]
    have hz₁_shiftB : (γB ^ (-n)) • z₁ ∈ hyperbolicAxis g hg γB hγB hneB := by
      rw [hyperbolicAxis_def] at hz₁B ⊢
      obtain ⟨s, hs⟩ := hz₁B
      rw [← hs, zpow_smul_geodesicLine_hyperbolicAxisFrame hg hγB hneB (-n) s]
      exact ⟨_, rfl⟩
    have hL₂_ne :
        Set.range (geodesicLine ((μ₂ : PSL(2, ℝ)) * hA)) ≠ Set.range (geodesicLine hB) := by
      intro heq
      apply hneAB
      dsimp only [A, B]
      rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis]
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw' : (μ₂ : PSL(2, ℝ)) • w ∈ Set.range (geodesicLine hB) := by
          rw [← heq, ← smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨w, hw, rfl⟩
        exact ⟨(μ₂ : PSL(2, ℝ)) • w, hw', hyperbolicSurfaceProj_smul g hg μ₂ w⟩
      · rintro ⟨w, hw, rfl⟩
        have hw' : w ∈ (μ₂ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA := by
          rw [smul_hyperbolicAxis_eq_range_geodesicLine, heq]; exact hw
        obtain ⟨u, hu, rfl⟩ := hw'
        exact ⟨u, hu, (hyperbolicSurfaceProj_smul g hg μ₂ u).symm⟩
    have hzeq : (γB ^ (-n)) • z₁ = z₂ :=
      geodesicLine_inter_subsingleton hL₂_ne
        ⟨by rwa [← smul_hyperbolicAxis_eq_range_geodesicLine], hz₁_shiftB⟩
        ⟨by rwa [← smul_hyperbolicAxis_eq_range_geodesicLine], hz₂B⟩
    apply Subtype.ext
    rw [← hz₁p, ← hz₂p, ← hzeq]
    exact (hyperbolicSurfaceProj_smul g hg (⟨γB, hγB⟩ ^ (-n)) z₁).symm
  rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
  exact ENat.card_le_card_of_injective hgmapAB_inj

/-- For distinct essential curve classes `α ≠ β` on `HyperbolicSurface g hg`, their geometric
intersection number equals `(geodesicSet hg α ∩ geodesicSet hg β).encard`. -/
theorem geomIntersectionNum_eq_encard_geodesicSet {g : ℕ} (hg : 2 ≤ g)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)} (hne : α ≠ β) :
    geomIntersectionNum α β = (geodesicSet hg α ∩ geodesicSet hg β).encard := by
  have hneG : geodesicSet hg α ≠ geodesicSet hg β := fun h ↦ hne ((geodesicSet_eq_iff hg).mp h)
  have h := geomIntersectionNum_closedGeodesicSet_eq_encard hg
    (geodesicRep hg α).mem (geodesicRep hg α).ne_one (geodesicRep hg α).prim
    (geodesicRep hg α).axis_disj
    (geodesicRep hg β).mem (geodesicRep hg β).ne_one (geodesicRep hg β).prim
    (geodesicRep hg β).axis_disj hneG
  simpa only [← geodesicSet_def, mk_geodesicSet] using h

/-- For distinct essential curve classes `α ≠ β`, their canonical geodesics intersect in finitely
many points. -/
theorem finite_inter_geodesicSet {g : ℕ} (hg : 2 ≤ g)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)} (hne : α ≠ β) :
    (geodesicSet hg α ∩ geodesicSet hg β).Finite :=
  finite_inter_closedGeodesicSet hg
    (geodesicRep hg α).mem (geodesicRep hg α).ne_one
    (geodesicRep hg β).mem (geodesicRep hg β).ne_one
    (fun h ↦ hne ((geodesicSet_eq_iff hg).mp h))

/-- For distinct essential curve classes `α ≠ β`, `(geodesicSet hg α ∩ geodesicSet hg β).ncard = 0`
if and only if their canonical geodesics are disjoint. -/
theorem ncard_inter_geodesicSet_eq_zero_iff_disjoint {g : ℕ} (hg : 2 ≤ g)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)} (hne : α ≠ β) :
    (geodesicSet hg α ∩ geodesicSet hg β).ncard = 0 ↔
      Disjoint (geodesicSet hg α) (geodesicSet hg β) := by
  rw [Set.ncard_eq_zero (finite_inter_geodesicSet hg hne), Set.disjoint_iff_inter_eq_empty]

end ExactIntersectionNumber

/-! ### Section 3: Crossing-Sign Bridge and Crossing-Lift Extraction -/

section CrossingBridge

/-- For distinct intersecting geodesic lines with frames `h₁, h₂`, the forward endpoint `h₂ • ∞`
lies in `boundaryLeftHalfPlane h₁` if and only if `¬ crossingSign h₁ h₂`. -/
theorem mem_boundaryLeftHalfPlane_iff_not_crossingSign {h₁ h₂ : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine h₁) ≠ Set.range (geodesicLine h₂))
    (hint : (Set.range (geodesicLine h₁) ∩ Set.range (geodesicLine h₂)).Nonempty) :
    h₂ • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane h₁ ↔ ¬ crossingSign h₁ h₂ := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (h₁⁻¹ * h₂)
  have hα_ne : pslAlpha (h₁⁻¹ * h₂) ≠ 0 := (pslAlpha_ne_zero_and_mul_pslGamma_neg hne hint).1
  rw [← hA, pslAlpha_mk] at hα_ne
  have hc_ne : A 1 0 ≠ 0 := right_ne_zero_of_mul hα_ne
  have hsmul : (h₁⁻¹ * h₂) • (∞ : OnePoint ℝ) = ((A 0 0 / A 1 0 : ℝ) : OnePoint ℝ) := by
    rw [← hA, OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hc_ne, ↓reduceIte]
  have hmem : h₂ • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane h₁ ↔ A 0 0 / A 1 0 < 0 := by
    rw [← mul_one h₁, ← smul_boundaryLeftHalfPlane, Set.mem_smul_set_iff_inv_smul_mem,
      ← mul_smul, hsmul, coe_mem_boundaryLeftHalfPlane_iff, sideForm_one]
    rfl
  rw [hmem]
  change A 0 0 / A 1 0 < 0 ↔ ¬ (0 < pslAlpha (h₁⁻¹ * h₂))
  rw [← hA, pslAlpha_mk]
  have hdiv : A 0 0 / A 1 0 < 0 ↔ A 0 0 * A 1 0 < 0 := by
    have hsq : 0 < A 1 0 ^ 2 := sq_pos_of_ne_zero hc_ne
    have heq : A 0 0 / A 1 0 = (A 0 0 * A 1 0) / (A 1 0 ^ 2) := by field_simp
    rw [heq, div_lt_iff₀ hsq, zero_mul]
  rw [hdiv, not_lt]
  exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hα_ne⟩

/-- Bridge between `PantsSurgery.surfaceCrossingSign` and `CrossCoords.crossingSign`: for a lift
`z ∈ hyperbolicAxis γA ∩ δ • hyperbolicAxis γB` over `x`, `surfaceCrossingSign x = true` holds if
and only if `¬ crossingSign hA (δ * hB)`. -/
theorem surfaceCrossingSign_eq_true_iff_not_crossingSign {g : ℕ} (hg : 2 ≤ g)
    {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1)
    (hdisjA : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γA hγA hneA = hyperbolicAxis g hg γA hγA hneA ∨
        Disjoint (η • hyperbolicAxis g hg γA hγA hneA) (hyperbolicAxis g hg γA hγA hneA))
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1)
    (hdisjB : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γB hγB hneB = hyperbolicAxis g hg γB hγB hneB ∨
        Disjoint (η • hyperbolicAxis g hg γB hγB hneB) (hyperbolicAxis g hg γB hγB hneB))
    (hneAB : closedGeodesicSet hg γA hγA hneA ≠ closedGeodesicSet hg γB hγB hneB)
    {x : HyperbolicSurface g hg} {δ : hyperbolicSurfaceGroup g hg} {z : ℍ}
    (hzp : hyperbolicSurfaceProj g hg z = x)
    (hzA : z ∈ hyperbolicAxis g hg γA hγA hneA)
    (hzB : z ∈ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg γB hγB hneB) :
    surfaceCrossingSign hg hγA hneA hγB hneB hneAB x = true ↔
      ¬ crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
        ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γB hγB hneB) := by
  set hA := hyperbolicAxisFrame g hg γA hγA hneA
  set hB := hyperbolicAxisFrame g hg γB hγB hneB
  set w : ℍ := (δ : PSL(2, ℝ))⁻¹ • z
  have hwp : hyperbolicSurfaceProj g hg w = x :=
    (hyperbolicSurfaceProj_smul g hg δ⁻¹ z).trans hzp
  have hwA : w ∈ ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) •
      hyperbolicAxis g hg γA hγA hneA := ⟨z, hzA, rfl⟩
  have hwB : w ∈ hyperbolicAxis g hg γB hγB hneB := by
    obtain ⟨u, hu, hu_eq⟩ := hzB; dsimp only at hu_eq
    dsimp only [w]; rwa [← hu_eq, inv_smul_smul]
  rw [surfaceCrossingSign_eq_true_iff hg hγA hneA hdisjA hγB hneB hdisjB hneAB hwp hwA hwB]
  have hLne : Set.range (geodesicLine (((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) * hA)) ≠
      Set.range (geodesicLine hB) := by
    intro heq
    apply hneAB
    rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis]
    ext y; simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • u ∈
          Set.range (geodesicLine hB) := by
        rw [← heq, ← smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨u, hu, rfl⟩
      exact ⟨_, hu', hyperbolicSurfaceProj_smul g hg δ⁻¹ u⟩
    · rintro ⟨u, hu, rfl⟩
      have hu' : u ∈ ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) •
          hyperbolicAxis g hg γA hγA hneA := by
        rw [smul_hyperbolicAxis_eq_range_geodesicLine, heq]; exact hu
      obtain ⟨v, hv, rfl⟩ := hu'
      exact ⟨v, hv, (hyperbolicSurfaceProj_smul g hg δ⁻¹ v).symm⟩
  have hLint : (Set.range (geodesicLine (((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) * hA)) ∩
      Set.range (geodesicLine hB)).Nonempty :=
    ⟨w, by rwa [← smul_hyperbolicAxis_eq_range_geodesicLine], hwB⟩
  rw [mem_boundaryLeftHalfPlane_iff_not_crossingSign hLne hLint]
  have hshift := crossingSign_mul_left (δ : PSL(2, ℝ))
    (((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) * hA) hB
  simp only [Subgroup.coe_inv, ← mul_assoc, mul_inv_cancel, one_mul] at hshift
  rw [Subgroup.coe_inv, ← hshift]

private lemma exists_lift_crossing_point {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1)
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1)
    (hneAB : closedGeodesicSet hg γA hγA hneA ≠ closedGeodesicSet hg γB hγB hneB)
    {x : HyperbolicSurface g hg}
    (hx : x ∈ closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB) :
    ∃ (δ : PSL(2, ℝ)) (_ : δ ∈ hyperbolicSurfaceGroup g hg)
      (hne : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
        Set.range (geodesicLine (δ * hyperbolicAxisFrame g hg γB hγB hneB)))
      (hint : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
        Set.range (geodesicLine (δ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty),
      hyperbolicSurfaceProj g hg (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
        (δ * hyperbolicAxisFrame g hg γB hγB hneB) hne hint (0, 0)) = x := by
  set hA := hyperbolicAxisFrame g hg γA hγA hneA
  set hB := hyperbolicAxisFrame g hg γB hγB hneB
  obtain ⟨hxA, hxB⟩ := hx
  rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxA hxB
  obtain ⟨zA, hzA, hzAp⟩ := hxA
  obtain ⟨zB, hzB, hzBp⟩ := hxB
  obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg zA zB).mp (hzAp.trans hzBp.symm)
  have hzA_in_δB : zA ∈ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg γB hγB hneB := ⟨zB, hzB, hδ⟩
  have hne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine ((δ : PSL(2, ℝ)) * hB)) := by
    intro heq
    apply hneAB
    rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis]
    ext y; simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : w ∈ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg γB hγB hneB := by
        rw [smul_hyperbolicAxis_eq_range_geodesicLine, ← heq]; exact hw
      obtain ⟨u, hu, rfl⟩ := hw'
      exact ⟨u, hu, (hyperbolicSurfaceProj_smul g hg δ u).symm⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' : (δ : PSL(2, ℝ)) • w ∈ Set.range (geodesicLine hA) := by
        rw [heq, ← smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨w, hw, rfl⟩
      exact ⟨_, hw', hyperbolicSurfaceProj_smul g hg δ w⟩
  have hint : (Set.range (geodesicLine hA) ∩
      Set.range (geodesicLine ((δ : PSL(2, ℝ)) * hB))).Nonempty :=
    ⟨zA, hzA, by rwa [← smul_hyperbolicAxis_eq_range_geodesicLine]⟩
  have hzeq : crossCoordsHomeo hA ((δ : PSL(2, ℝ)) * hB) hne hint (0, 0) = zA :=
    geodesicLine_inter_subsingleton hne (crossCoordsHomeo_zero_mem hne hint)
      ⟨hzA, by rwa [← smul_hyperbolicAxis_eq_range_geodesicLine]⟩
  exact ⟨(δ : PSL(2, ℝ)), δ.2, hne, hint, hzeq.symm ▸ hzAp⟩

/-- Extracts a single crossing lift `(δ₀, hne₀, hint₀)` matching `RibbonOne` when two distinct
simple closed geodesics intersect in exactly `1` point. -/
theorem exists_crossing_lift_of_inter_eq_one {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1)
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1)
    (hneAB : closedGeodesicSet hg γA hγA hneA ≠ closedGeodesicSet hg γB hγB hneB)
    (hcard : (closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB).ncard = 1) :
    ∃ (δ₀ : PSL(2, ℝ)) (_ : δ₀ ∈ hyperbolicSurfaceGroup g hg)
      (hne₀ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
        Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB)))
      (hint₀ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
        Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty),
      closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ⊆
        {hyperbolicSurfaceProj g hg (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
          (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB) hne₀ hint₀ (0, 0))} := by
  obtain ⟨x, hx_eq⟩ := Set.ncard_eq_one.mp hcard
  have hx : x ∈ closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB :=
    hx_eq ▸ Set.mem_singleton x
  obtain ⟨δ₀, hδ₀, hne₀, hint₀, hpx⟩ := exists_lift_crossing_point hg hγA hneA hγB hneB hneAB hx
  exact ⟨δ₀, hδ₀, hne₀, hint₀, by rw [hx_eq, hpx]⟩

/-- Extracts two opposite-sign crossing lifts `(δ₁, δ₂)` matching `RibbonTwo` when two distinct
simple closed geodesics intersect in exactly `2` points of opposite `surfaceCrossingSign`. -/
theorem exists_crossing_lifts_of_inter_eq_two_opposite {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1)
    (hdisjA : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γA hγA hneA = hyperbolicAxis g hg γA hγA hneA ∨
        Disjoint (η • hyperbolicAxis g hg γA hγA hneA) (hyperbolicAxis g hg γA hγA hneA))
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1)
    (hdisjB : ∀ η ∈ hyperbolicSurfaceGroup g hg,
      η • hyperbolicAxis g hg γB hγB hneB = hyperbolicAxis g hg γB hγB hneB ∨
        Disjoint (η • hyperbolicAxis g hg γB hγB hneB) (hyperbolicAxis g hg γB hγB hneB))
    (hneAB : closedGeodesicSet hg γA hγA hneA ≠ closedGeodesicSet hg γB hγB hneB)
    (hcard : (closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB).ncard = 2)
    (hopp : ∀ x ∈ closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB,
      ∀ y ∈ closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB,
      x ≠ y → surfaceCrossingSign hg hγA hneA hγB hneB hneAB x ≠
        surfaceCrossingSign hg hγA hneA hγB hneB hneAB y) :
    ∃ (δ₁ δ₂ : PSL(2, ℝ))
      (_ : δ₁ ∈ hyperbolicSurfaceGroup g hg) (_ : δ₂ ∈ hyperbolicSurfaceGroup g hg)
      (hne₁ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
        Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB)))
      (hint₁ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
        Set.range (geodesicLine (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty)
      (hne₂ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
        Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB)))
      (hint₂ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
        Set.range (geodesicLine (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty),
      crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
        (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB) ∧
      ¬ crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
        (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB) ∧
      hyperbolicSurfaceProj g hg (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
          (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB) hne₁ hint₁ (0, 0)) ≠
        hyperbolicSurfaceProj g hg (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
          (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB) hne₂ hint₂ (0, 0)) ∧
      closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ⊆
        {hyperbolicSurfaceProj g hg (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
            (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB) hne₁ hint₁ (0, 0)),
         hyperbolicSurfaceProj g hg (crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
            (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB) hne₂ hint₂ (0, 0))} := by
  obtain ⟨u, v, huv, huv_eq⟩ := Set.ncard_eq_two.mp hcard
  have hu : u ∈ closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB :=
    huv_eq ▸ Set.mem_insert u {v}
  have hv : v ∈ closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB :=
    huv_eq ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
  have hne_sign := hopp u hu v hv huv
  -- Order `(x₁, x₂)` so `surfaceCrossingSign x₁ = false` and `surfaceCrossingSign x₂ = true`
  have hord : ∃ x₁ x₂, x₁ ∈ closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ∧
      x₂ ∈ closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ∧
      x₁ ≠ x₂ ∧
      closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB = {x₁, x₂} ∧
      surfaceCrossingSign hg hγA hneA hγB hneB hneAB x₁ = false ∧
      surfaceCrossingSign hg hγA hneA hγB hneB hneAB x₂ = true := by
    cases hsu : surfaceCrossingSign hg hγA hneA hγB hneB hneAB u <;>
      cases hsv : surfaceCrossingSign hg hγA hneA hγB hneB hneAB v
    · exact absurd (hsu.trans hsv.symm) hne_sign
    · exact ⟨u, v, hu, hv, huv, huv_eq, hsu, hsv⟩
    · exact ⟨v, u, hv, hu, huv.symm, by rw [huv_eq, Set.pair_comm], hsv, hsu⟩
    · exact absurd (hsu.trans hsv.symm) hne_sign
  obtain ⟨x₁, x₂, hx₁, hx₂, hx12, hpair, hs₁, hs₂⟩ := hord
  obtain ⟨δ₁, hδ₁, hne₁, hint₁, hpx₁⟩ := exists_lift_crossing_point hg hγA hneA hγB hneB hneAB hx₁
  obtain ⟨δ₂, hδ₂, hne₂, hint₂, hpx₂⟩ := exists_lift_crossing_point hg hγA hneA hγB hneB hneAB hx₂
  have hpos₁ : crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
      (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB) := by
    set z₁ := crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
      (δ₁ * hyperbolicAxisFrame g hg γB hγB hneB) hne₁ hint₁ (0, 0)
    have hmem₁ := crossCoordsHomeo_zero_mem hne₁ hint₁
    have hiff := surfaceCrossingSign_eq_true_iff_not_crossingSign hg hγA hneA hdisjA hγB hneB hdisjB
      hneAB (δ := ⟨δ₁, hδ₁⟩) (z := z₁) hpx₁ hmem₁.1
      (by rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact hmem₁.2)
    by_contra hnc
    have htrue := hiff.mpr hnc
    rw [hs₁] at htrue
    exact Bool.false_ne_true htrue
  have hneg₂ : ¬ crossingSign (hyperbolicAxisFrame g hg γA hγA hneA)
      (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB) := by
    set z₂ := crossCoordsHomeo (hyperbolicAxisFrame g hg γA hγA hneA)
      (δ₂ * hyperbolicAxisFrame g hg γB hγB hneB) hne₂ hint₂ (0, 0)
    have hmem₂ := crossCoordsHomeo_zero_mem hne₂ hint₂
    exact (surfaceCrossingSign_eq_true_iff_not_crossingSign hg hγA hneA hdisjA hγB hneB hdisjB
      hneAB (δ := ⟨δ₂, hδ₂⟩) (z := z₂) hpx₂ hmem₂.1
      (by rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact hmem₂.2)).mp hs₂
  exact ⟨δ₁, δ₂, hδ₁, hδ₂, hne₁, hint₁, hne₂, hint₂, hpos₁, hneg₂,
    by rw [hpx₁, hpx₂]; exact hx12, by rw [hpair, hpx₁, hpx₂]⟩

end CrossingBridge

end TopologicalSpace
