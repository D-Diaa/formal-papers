module

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicEndpoint

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment
import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Sides

/-!
# Hyperbolic Geodesic Rigidity and Regular Polygon Chords

Establishes bounded-distance uniqueness for hyperbolic geodesic lines and chord intersection
geometry in the regular hyperbolic `4g`-gon `hyperbolicCommPolygon g hg` (`g ≥ 2`):

1. `TopologicalSpace.range_geodesicLine_eq_of_cayley_endpoints_eq` and
   `TopologicalSpace.range_geodesicLine_eq_of_bounded_dist`: two geodesic lines in `ℍ` within
   uniformly bounded hyperbolic distance of one another coincide.
2. `TopologicalSpace.geodesicLine_inter_side_subsingleton`,
   `TopologicalSpace.exists_two_sides_of_geodesicLine_inter_carrier`,
   `TopologicalSpace.geodesicLine_inter_carrier_eq_image_Icc`, and
   `TopologicalSpace.chord_separation_hyperbolicCommPolygon`: Beltrami–Klein chord intersection
   and separation properties for geodesic lines avoiding the vertices of `hyperbolicCommPolygon`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Geodesic Uniqueness from Bounded Distance -/

section BoundedDistGeodesic

/-- Two hyperbolic geodesic lines in `ℍ` with identical Cayley boundary endpoint sets coincide. -/
theorem range_geodesicLine_eq_of_cayley_endpoints_eq {h₁ h₂ : PSL(2, ℝ)}
    (hend :
      ({(onePointCayleyEquiv (h₁ • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
        (onePointCayleyEquiv (h₁ • (∞ : OnePoint ℝ)) : ℂ)} : Set ℂ) =
      {(onePointCayleyEquiv (h₂ • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
       (onePointCayleyEquiv (h₂ • (∞ : OnePoint ℝ)) : ℂ)}) :
    Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂) := by
  have hinj : Function.Injective (fun p : OnePoint ℝ ↦ (onePointCayleyEquiv p : ℂ)) :=
    Subtype.val_injective.comp onePointCayleyEquiv.injective
  have hpair :
      ({h₁ • ((0 : ℝ) : OnePoint ℝ), h₁ • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) =
      {h₂ • ((0 : ℝ) : OnePoint ℝ), h₂ • (∞ : OnePoint ℝ)} := by
    ext p
    have hmem : (onePointCayleyEquiv p : ℂ) ∈
        ({(onePointCayleyEquiv (h₁ • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
          (onePointCayleyEquiv (h₁ • (∞ : OnePoint ℝ)) : ℂ)} : Set ℂ) ↔
        (onePointCayleyEquiv p : ℂ) ∈
        ({(onePointCayleyEquiv (h₂ • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
          (onePointCayleyEquiv (h₂ • (∞ : OnePoint ℝ)) : ℂ)} : Set ℂ) := by
      rw [hend]
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, hinj.eq_iff] using hmem
  have hne₂ : h₂ • ((0 : ℝ) : OnePoint ℝ) ≠ h₂ • (∞ : OnePoint ℝ) := fun h ↦
    OnePoint.coe_ne_infty 0 (MulAction.injective h₂ h)
  have h10 : h₁ • ((0 : ℝ) : OnePoint ℝ) = h₂ • ((0 : ℝ) : OnePoint ℝ) ∨
      h₁ • ((0 : ℝ) : OnePoint ℝ) = h₂ • (∞ : OnePoint ℝ) := by
    have : h₁ • ((0 : ℝ) : OnePoint ℝ) ∈
        ({h₂ • ((0 : ℝ) : OnePoint ℝ), h₂ • (∞ : OnePoint ℝ)} :
          Set (OnePoint ℝ)) :=
      hpair ▸ Set.mem_insert _ _
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have h1i : h₁ • (∞ : OnePoint ℝ) = h₂ • ((0 : ℝ) : OnePoint ℝ) ∨
      h₁ • (∞ : OnePoint ℝ) = h₂ • (∞ : OnePoint ℝ) := by
    have : h₁ • (∞ : OnePoint ℝ) ∈
        ({h₂ • ((0 : ℝ) : OnePoint ℝ), h₂ • (∞ : OnePoint ℝ)} :
          Set (OnePoint ℝ)) :=
      hpair ▸ Set.mem_insert_of_mem _ rfl
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hne₁ : h₁ • ((0 : ℝ) : OnePoint ℝ) ≠ h₁ • (∞ : OnePoint ℝ) := fun h ↦
    OnePoint.coe_ne_infty 0 (MulAction.injective h₁ h)
  rcases h10 with h0 | h0 <;> rcases h1i with hi | hi
  · exact absurd (h0.trans hi.symm) hne₁
  · obtain ⟨s, rfl⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq h0 hi
    exact (range_geodesicLine_mul_dilation h₁ s).symm
  · have h0' : (h₁ * TauCeti.pslS) • ((0 : ℝ) : OnePoint ℝ) =
        h₂ • ((0 : ℝ) : OnePoint ℝ) := by
      rw [mul_smul, pslS_smul_zero, hi]
    have hi' : (h₁ * TauCeti.pslS) • (∞ : OnePoint ℝ) = h₂ • (∞ : OnePoint ℝ) := by
      rw [mul_smul, pslS_smul_infty, h0]
    obtain ⟨s, rfl⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq h0' hi'
    rw [range_geodesicLine_mul_dilation, range_geodesicLine_mul_pslS]
  · exact absurd (h0.trans hi.symm) hne₁

/-- **Bounded-distance geodesic rigidity**: if every point of `geodesicLine h₁` lies within
hyperbolic distance `M` of `geodesicLine h₂`, then the two geodesic lines coincide. -/
theorem range_geodesicLine_eq_of_bounded_dist {h₁ h₂ : PSL(2, ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ s : ℝ, ∃ t : ℝ, dist (geodesicLine h₁ s) (geodesicLine h₂ t) ≤ M) :
    Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂) := by
  choose t ht using hbdd
  have hdist_lo : ∀ s₁ s₂ : ℝ, |s₁ - s₂| - 2 * M ≤ |t s₁ - t s₂| := by
    intro s₁ s₂
    have h1 : |s₁ - s₂| = dist (geodesicLine h₁ s₁) (geodesicLine h₁ s₂) :=
      (dist_geodesicLine h₁ s₁ s₂).symm
    have h2 : |t s₁ - t s₂| = dist (geodesicLine h₂ (t s₁)) (geodesicLine h₂ (t s₂)) :=
      (dist_geodesicLine h₂ (t s₁) (t s₂)).symm
    have htr1 := dist_triangle (geodesicLine h₁ s₁) (geodesicLine h₂ (t s₁))
      (geodesicLine h₁ s₂)
    have htr2 := dist_triangle (geodesicLine h₂ (t s₁)) (geodesicLine h₂ (t s₂))
      (geodesicLine h₁ s₂)
    rw [dist_comm (geodesicLine h₂ (t s₂)) (geodesicLine h₁ s₂)] at htr2
    linarith [ht s₁, ht s₂]
  have hdist_hi : ∀ s₁ s₂ : ℝ, |t s₁ - t s₂| ≤ |s₁ - s₂| + 2 * M := by
    intro s₁ s₂
    have h1 : |s₁ - s₂| = dist (geodesicLine h₁ s₁) (geodesicLine h₁ s₂) :=
      (dist_geodesicLine h₁ s₁ s₂).symm
    have h2 : |t s₁ - t s₂| = dist (geodesicLine h₂ (t s₁)) (geodesicLine h₂ (t s₂)) :=
      (dist_geodesicLine h₂ (t s₁) (t s₂)).symm
    have htr1 := dist_triangle (geodesicLine h₂ (t s₁)) (geodesicLine h₁ s₁)
      (geodesicLine h₂ (t s₂))
    have htr2 := dist_triangle (geodesicLine h₁ s₁) (geodesicLine h₁ s₂)
      (geodesicLine h₂ (t s₂))
    rw [dist_comm (geodesicLine h₂ (t s₁)) (geodesicLine h₁ s₁)] at htr1
    linarith [ht s₁, ht s₂]
  have htop : ∀ R : ℝ, ∃ z ∈ Set.range (geodesicLine h₁),
      ∃ u : ℝ, R ≤ u ∧ dist z (geodesicLine h₂ u) ≤ M := by
    intro R; by_contra hno; push Not at hno
    have hlt : ∀ s : ℝ, t s < R := fun s ↦ by
      by_contra hge; push Not at hge
      exact not_lt.mpr (ht s) (hno (geodesicLine h₁ s) ⟨s, rfl⟩ (t s) hge)
    set S : ℝ := max 0 (R - t 0 + 4 * M + 1)
    have hS0 : 0 ≤ S := le_max_left _ _
    have hS1 : R - t 0 + 4 * M + 1 ≤ S := le_max_right _ _
    have hp := hdist_hi S 0
    have hm := hdist_hi (-S) 0
    rw [sub_zero, abs_of_nonneg hS0] at hp
    rw [sub_zero, abs_neg, abs_of_nonneg hS0] at hm
    have hlo_p : t 0 - S - 2 * M ≤ t S := by linarith [(abs_le.mp hp).1]
    have hlo_m : t 0 - S - 2 * M ≤ t (-S) := by linarith [(abs_le.mp hm).1]
    have hgap := hdist_lo S (-S)
    rw [sub_neg_eq_add, show S + S = 2 * S by ring, abs_of_nonneg (by linarith)] at hgap
    have hdiff : |t S - t (-S)| ≤ R - (t 0 - S - 2 * M) := by
      rw [abs_le]; constructor <;> linarith [hlt S, hlt (-S)]
    linarith
  have hbot : ∀ R : ℝ, ∃ z ∈ Set.range (geodesicLine h₁),
      ∃ u : ℝ, u ≤ R ∧ dist z (geodesicLine h₂ u) ≤ M := by
    intro R; by_contra hno; push Not at hno
    have hgt : ∀ s : ℝ, R < t s := fun s ↦ by
      by_contra hle; push Not at hle
      exact not_lt.mpr (ht s) (hno (geodesicLine h₁ s) ⟨s, rfl⟩ (t s) hle)
    set S : ℝ := max 0 (t 0 - R + 4 * M + 1)
    have hS0 : 0 ≤ S := le_max_left _ _
    have hS1 : t 0 - R + 4 * M + 1 ≤ S := le_max_right _ _
    have hp := hdist_hi S 0
    have hm := hdist_hi (-S) 0
    rw [sub_zero, abs_of_nonneg hS0] at hp
    rw [sub_zero, abs_neg, abs_of_nonneg hS0] at hm
    have hhi_p : t S ≤ t 0 + S + 2 * M := by linarith [(abs_le.mp hp).2]
    have hhi_m : t (-S) ≤ t 0 + S + 2 * M := by linarith [(abs_le.mp hm).2]
    have hgap := hdist_lo S (-S)
    rw [sub_neg_eq_add, show S + S = 2 * S by ring, abs_of_nonneg (by linarith)] at hgap
    have hdiff : |t S - t (-S)| ≤ (t 0 + S + 2 * M) - R := by
      rw [abs_le]; constructor <;> linarith [hgt S, hgt (-S)]
    linarith
  have h1 := closure_cayleyEmbed_range_geodesicLine_inter_sphere h₁
  have h2 := closure_cayleyEmbed_inter_sphere_of_bounded_dist (C := Set.range (geodesicLine h₁))
    (h := h₂) hM (fun _ ⟨s, hs⟩ ↦ ⟨t s, hs ▸ ht s⟩) htop hbot
  exact range_geodesicLine_eq_of_cayley_endpoints_eq (h1.symm.trans h2)

end BoundedDistGeodesic

/-! ### Section 2: Klein-Coordinate Chord Geometry of `hyperbolicCommPolygon g hg` -/

section PolygonChords

private lemma exists_klein_affine_sideForm' (h : PSL(2, ℝ)) :
    ∃ α β γ : ℝ, ∀ z : ℍ,
      sideForm h z = (Complex.normSq (z : ℂ) + 1) *
        (α * (kleinHomeomorph z : ℂ).re + β * (kleinHomeomorph z : ℂ).im + γ) := by
  induction h using QuotientGroup.induction_on with
  | H A =>
    refine ⟨(A 0 0 * A 0 1 - A 1 0 * A 1 1) / 2, -(A 0 0 * A 1 1 + A 0 1 * A 1 0) / 2,
      -(A 1 0 * A 1 1 + A 0 0 * A 0 1) / 2, fun z ↦ ?_⟩
    rw [sideForm_mk, kleinHomeomorph_re, kleinHomeomorph_im]
    have hns : Complex.normSq (z : ℂ) + 1 ≠ 0 := by linarith [Complex.normSq_nonneg (z : ℂ)]
    simp only [UpperHalfPlane.coe_re]; field_simp; ring

private lemma affine_combo (α β γ : ℝ) (p q : ℂ) (t : ℝ) :
    let φ : ℂ → ℝ := fun w ↦ α * w.re + β * w.im + γ
    φ ((1 - t) • p + t • q) = (1 - t) * φ p + t * φ q := by
  intro φ; simp only [φ, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

private lemma regularPolyParam_affine (n : ℕ) [NeZero n] (i : Fin n) (t : I) :
    regularPolyParam n i t =
      (1 - (t : ℝ)) • regularPolyVertex n i + (t : ℝ) • regularPolyVertex n (i + 1) :=
  rfl

private lemma regularPolygon_hull (n : ℕ) :
    regularPolygon n = convexHull ℝ (Set.range (regularPolyVertex n)) :=
  rfl

/-- Every point of side `i` of `hyperbolicCommPolygon g hg` lies on the Beltrami–Klein
regular-polygon edge parametrization at some `t : I`. -/
theorem exists_klein_regularPolyParam_of_mem_side {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (i : Fin (4 * g)) {z : ℍ}
    (hz : z ∈ (hyperbolicCommPolygon g hg).side i) :
    ∃ t : I, (kleinHomeomorph z : ℂ) =
      (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t := by
  have hmem : (kleinHomeomorph z : ℂ) ∈
      (fun u : ℍ ↦ (kleinHomeomorph u : ℂ)) '' (hyperbolicCommPolygon g hg).side i :=
    ⟨z, hz, rfl⟩
  rw [hyperbolicCommPolygon_side_klein g hg i] at hmem
  obtain ⟨t, _, ht⟩ := hmem
  exact ⟨t, ht.symm⟩

private lemma side_param_mem {g : ℕ} [NeZero g] (hg : 2 ≤ g) (i : Fin (4 * g)) (t : I) :
    ∃ z ∈ (hyperbolicCommPolygon g hg).side i,
      (kleinHomeomorph z : ℂ) =
        (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t := by
  have hmem : (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t ∈
      (fun u : ℍ ↦ (kleinHomeomorph u : ℂ)) '' (hyperbolicCommPolygon g hg).side i := by
    rw [hyperbolicCommPolygon_side_klein g hg i]; exact ⟨t, Set.mem_univ t, rfl⟩
  obtain ⟨z, hz, hzk⟩ := hmem
  exact ⟨z, hz, hzk⟩

/-- The scaled Beltrami–Klein regular-polygon edge parametrization is injective on `I`. -/
theorem klein_regularPolyParam_injective {g : ℕ} [NeZero g] (hg : 2 ≤ g) (i : Fin (4 * g)) :
    Function.Injective (fun t : I ↦
      (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t) := by
  intro t₁ t₂ heq
  have hRk : (hyperbolicCommKleinRadius g : ℝ) ≠ 0 := (hyperbolicCommKleinRadius_pos hg).ne'
  have hp : regularPolyParam (4 * g) i t₁ = regularPolyParam (4 * g) i t₂ :=
    smul_right_injective ℂ hRk heq
  rw [regularPolyParam_affine, regularPolyParam_affine] at hp
  have hdiff : ((t₁ : ℝ) - (t₂ : ℝ)) •
      (regularPolyVertex (4 * g) (i + 1) - regularPolyVertex (4 * g) i) = 0 := by
    have hsub : ((1 - (t₁ : ℝ)) • regularPolyVertex (4 * g) i +
        (t₁ : ℝ) • regularPolyVertex (4 * g) (i + 1)) -
        ((1 - (t₂ : ℝ)) • regularPolyVertex (4 * g) i +
        (t₂ : ℝ) • regularPolyVertex (4 * g) (i + 1)) = 0 := sub_eq_zero.mpr hp
    rwa [show ((1 - (t₁ : ℝ)) • regularPolyVertex (4 * g) i +
        (t₁ : ℝ) • regularPolyVertex (4 * g) (i + 1)) -
        ((1 - (t₂ : ℝ)) • regularPolyVertex (4 * g) i +
        (t₂ : ℝ) • regularPolyVertex (4 * g) (i + 1)) =
        ((t₁ : ℝ) - (t₂ : ℝ)) •
          (regularPolyVertex (4 * g) (i + 1) - regularPolyVertex (4 * g) i) by
      simp only [Complex.real_smul]; push_cast; ring] at hsub
  have hne : regularPolyVertex (4 * g) (i + 1) - regularPolyVertex (4 * g) i ≠ 0 := by
    intro h0
    have hveq : regularPolyVertex (4 * g) (i + 1) = regularPolyVertex (4 * g) i := sub_eq_zero.mp h0
    have hv := congrArg ((hyperbolicCommKleinRadius g : ℝ) • ·) hveq
    rw [← coe_kleinHomeomorph_hyperbolicCommVertex g (i + 1),
      ← coe_kleinHomeomorph_hyperbolicCommVertex g i] at hv
    have hv' : hyperbolicCommVertex g (i + 1) = hyperbolicCommVertex g i :=
      kleinHomeomorph.injective (Subtype.ext hv)
    have hside := (hyperbolicCommPolygon g hg).toConvexPolygon.vertex_ne_vertex_add_one i
    simp only [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex] at hside
    exact hside (congrArg Sum.inl hv'.symm)
  exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hne))

private lemma side_param_eq_zero_iff {g : ℕ} [NeZero g] (hg : 2 ≤ g) (i : Fin (4 * g))
    {z : ℍ} {t : I}
    (ht : (kleinHomeomorph z : ℂ) =
      (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t) :
    t = 0 ↔ z = hyperbolicCommVertex g i := by
  constructor
  · rintro rfl
    apply kleinHomeomorph.injective; apply Subtype.ext
    rw [ht, regularPolyParam_zero, coe_kleinHomeomorph_hyperbolicCommVertex g i]
  · rintro rfl
    apply klein_regularPolyParam_injective hg i
    dsimp only
    rw [← ht, regularPolyParam_zero, coe_kleinHomeomorph_hyperbolicCommVertex g i]

private lemma side_param_eq_one_iff {g : ℕ} [NeZero g] (hg : 2 ≤ g) (i : Fin (4 * g))
    {z : ℍ} {t : I}
    (ht : (kleinHomeomorph z : ℂ) =
      (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t) :
    t = 1 ↔ z = hyperbolicCommVertex g (i + 1) := by
  constructor
  · rintro rfl
    apply kleinHomeomorph.injective; apply Subtype.ext
    rw [ht, regularPolyParam_one, coe_kleinHomeomorph_hyperbolicCommVertex g (i + 1)]
  · rintro rfl
    apply klein_regularPolyParam_injective hg i
    dsimp only
    rw [← ht, regularPolyParam_one, coe_kleinHomeomorph_hyperbolicCommVertex g (i + 1)]

/-- A geodesic line avoiding the vertices of `hyperbolicCommPolygon g hg` meets each side in
at most one point. -/
theorem geodesicLine_inter_side_subsingleton {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    {h : PSL(2, ℝ)}
    (hmiss : ∀ k : Fin (4 * g), hyperbolicCommVertex g k ∉ Set.range (geodesicLine h))
    (i : Fin (4 * g)) :
    (Set.range (geodesicLine h) ∩ (hyperbolicCommPolygon g hg).side i).Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  have h1s :
      z₁ ∈ Set.range
        (geodesicLine ((hyperbolicCommPolygon g hg).toConvexPolygon.sideGeodesic i)) :=
    (hyperbolicCommPolygon g hg).toConvexPolygon.side_subset_range_sideGeodesic i
      (CompactConvexPolygon.side_toConvexPolygon _ i ▸ hz₁.2)
  have h2s :
      z₂ ∈ Set.range
        (geodesicLine ((hyperbolicCommPolygon g hg).toConvexPolygon.sideGeodesic i)) :=
    (hyperbolicCommPolygon g hg).toConvexPolygon.side_subset_range_sideGeodesic i
      (CompactConvexPolygon.side_toConvexPolygon _ i ▸ hz₂.2)
  have heq := range_geodesicLine_eq_of_mem hne hz₁.1 hz₂.1 h1s h2s
  have hv : hyperbolicCommVertex g i ∈
      Set.range (geodesicLine ((hyperbolicCommPolygon g hg).toConvexPolygon.sideGeodesic i)) := by
    have hvi : hyperbolicCommVertex g i ∈ (hyperbolicCommPolygon g hg).side i := by
      rw [CompactConvexPolygon.side_def, hyperbolicCommPolygon_vertex]
      exact left_mem_geodesicSegment _ _
    exact (hyperbolicCommPolygon g hg).toConvexPolygon.side_subset_range_sideGeodesic i
      (CompactConvexPolygon.side_toConvexPolygon _ i ▸ hvi)
  exact hmiss i (heq.symm ▸ hv)

/-- A geodesic line avoiding the vertices of `hyperbolicCommPolygon g hg` and meeting its
carrier meets exactly two distinct sides. -/
theorem exists_two_sides_of_geodesicLine_inter_carrier {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    {h : PSL(2, ℝ)}
    (hmiss : ∀ k : Fin (4 * g), hyperbolicCommVertex g k ∉ Set.range (geodesicLine h))
    (hhit : (Set.range (geodesicLine h) ∩ (hyperbolicCommPolygon g hg).carrier).Nonempty) :
    ∃ i₁ i₂ : Fin (4 * g), i₁ ≠ i₂ ∧
      (Set.range (geodesicLine h) ∩ (hyperbolicCommPolygon g hg).side i₁).Nonempty ∧
      (Set.range (geodesicLine h) ∩ (hyperbolicCommPolygon g hg).side i₂).Nonempty ∧
      ∀ k : Fin (4 * g),
        (Set.range (geodesicLine h) ∩ (hyperbolicCommPolygon g hg).side k).Nonempty →
          k = i₁ ∨ k = i₂ := by
  set P := hyperbolicCommPolygon g hg
  set Rk := hyperbolicCommKleinRadius g
  obtain ⟨α, β, γ, hform⟩ := exists_klein_affine_sideForm' h
  let φ : ℂ → ℝ := fun w ↦ α * w.re + β * w.im + γ
  have hφ_zero :
      ∀ z : ℍ, z ∈ Set.range (geodesicLine h) ↔ φ (kleinHomeomorph z : ℂ) = 0 :=
    fun z ↦ by
      rw [mem_range_geodesicLine_iff_sideForm_eq_zero, hform z, mul_eq_zero]
      have hpos : (0 : ℝ) < Complex.normSq (z : ℂ) + 1 := by
        linarith [Complex.normSq_nonneg (z : ℂ)]
      exact or_iff_right hpos.ne'
  have hφ_vne : ∀ k : Fin (4 * g), φ (kleinHomeomorph (hyperbolicCommVertex g k) : ℂ) ≠ 0 :=
    fun k h0 ↦ hmiss k ((hφ_zero _).mpr h0)
  have hside_of_sign : ∀ i : Fin (4 * g),
      φ (kleinHomeomorph (hyperbolicCommVertex g i) : ℂ) *
        φ (kleinHomeomorph (hyperbolicCommVertex g (i + 1)) : ℂ) < 0 →
      (Set.range (geodesicLine h) ∩ P.side i).Nonempty := by
    intro i hmul
    set a := φ (kleinHomeomorph (hyperbolicCommVertex g i) : ℂ)
    set b := φ (kleinHomeomorph (hyperbolicCommVertex g (i + 1)) : ℂ)
    have hab : a - b ≠ 0 := by
      rcases mul_neg_iff.mp hmul with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
    set θ : ℝ := a / (a - b)
    have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := by
      rcases mul_neg_iff.mp hmul with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨div_nonneg ha.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
      · refine ⟨div_nonneg_of_nonpos ha.le (by linarith), ?_⟩
        have heq : a / (a - b) = (-a) / (b - a) := by rw [← neg_div_neg_eq, neg_sub]
        dsimp only [θ]; rw [heq]; exact (div_le_one (by linarith)).mpr (by linarith)
    obtain ⟨z, hzS, hzk⟩ := side_param_mem hg i ⟨θ, hθ⟩
    refine ⟨z, (hφ_zero z).mpr ?_, hzS⟩
    rw [hzk, regularPolyParam_affine, smul_add, smul_comm Rk (1 - θ), smul_comm Rk θ,
      ← coe_kleinHomeomorph_hyperbolicCommVertex g i,
      ← coe_kleinHomeomorph_hyperbolicCommVertex g (i + 1)]
    have haff := affine_combo α β γ (kleinHomeomorph (hyperbolicCommVertex g i) : ℂ)
      (kleinHomeomorph (hyperbolicCommVertex g (i + 1)) : ℂ) θ
    dsimp only at haff
    change φ ((1 - θ) • (kleinHomeomorph (hyperbolicCommVertex g i) : ℂ) +
      θ • (kleinHomeomorph (hyperbolicCommVertex g (i + 1)) : ℂ)) =
      (1 - θ) * φ (kleinHomeomorph (hyperbolicCommVertex g i) : ℂ) +
      θ * φ (kleinHomeomorph (hyperbolicCommVertex g (i + 1)) : ℂ) at haff
    change φ ((1 - θ) • (kleinHomeomorph (hyperbolicCommVertex g i) : ℂ) +
      θ • (kleinHomeomorph (hyperbolicCommVertex g (i + 1)) : ℂ)) = 0
    rw [haff]; change (1 - θ) * a + θ * b = 0; dsimp only [θ]; field_simp [hab]; ring
  have hconvex_pos : Convex ℝ {p : ℂ | 0 < φ p} := fun p hp q hq a b ha hb hab ↦ by
    have hlin := affine_combo α β γ p q b
    change 0 < φ p at hp; change 0 < φ q at hq; change 0 < φ (a • p + b • q)
    have ha' : a = 1 - b := by linarith
    rw [ha', show φ ((1 - b) • p + b • q) = (1 - b) * φ p + b * φ q from hlin]
    rcases eq_or_lt_of_le hb with rfl | hb'
    · simpa using hp
    · nlinarith
  have hconvex_neg : Convex ℝ {p : ℂ | φ p < 0} := fun p hp q hq a b ha hb hab ↦ by
    have hlin := affine_combo α β γ p q b
    change φ p < 0 at hp; change φ q < 0 at hq; change φ (a • p + b • q) < 0
    have ha' : a = 1 - b := by linarith
    rw [ha', show φ ((1 - b) • p + b • q) = (1 - b) * φ p + b * φ q from hlin]
    rcases eq_or_lt_of_le hb with rfl | hb'
    · simpa using hp
    · nlinarith
  obtain ⟨z₀, hz₀L, hz₀P⟩ := hhit
  have hKz₀_hull : (kleinHomeomorph z₀ : ℂ) ∈
      convexHull ℝ (Set.range fun k : Fin (4 * g) ↦
        (kleinHomeomorph (hyperbolicCommVertex g k) : ℂ)) := by
    have hmem : (kleinHomeomorph z₀ : ℂ) ∈ (Rk : ℝ) • regularPolygon (4 * g) := by
      rw [← hyperbolicCommPolygon_carrier_klein g hg]; exact ⟨z₀, hz₀P, rfl⟩
    rw [regularPolygon_hull] at hmem
    change (kleinHomeomorph z₀ : ℂ) ∈
      (LinearMap.lsmul ℝ ℂ Rk) '' convexHull ℝ (Set.range (regularPolyVertex (4 * g))) at hmem
    rw [LinearMap.image_convexHull (LinearMap.lsmul ℝ ℂ Rk)] at hmem
    have heq : ((LinearMap.lsmul ℝ ℂ Rk) '' Set.range (regularPolyVertex (4 * g))) =
        Set.range fun k : Fin (4 * g) ↦ (kleinHomeomorph (hyperbolicCommVertex g k) : ℂ) := by
      ext p; simp only [Set.mem_image, Set.mem_range, LinearMap.lsmul_apply]
      exact ⟨fun ⟨_, ⟨k, rfl⟩, hp⟩ ↦ ⟨k, by
          rw [coe_kleinHomeomorph_hyperbolicCommVertex g k]; exact hp⟩,
        fun ⟨k, hp⟩ ↦ ⟨regularPolyVertex (4 * g) k, ⟨k, rfl⟩, by
          rw [← coe_kleinHomeomorph_hyperbolicCommVertex g k]; exact hp⟩⟩
    rwa [heq] at hmem
  have hex_neg :
      ∃ k : Fin (4 * g), φ (kleinHomeomorph (hyperbolicCommVertex g k) : ℂ) < 0 := by
    by_contra hall; push Not at hall
    have hpos : ∀ k : Fin (4 * g), 0 < φ (kleinHomeomorph (hyperbolicCommVertex g k) : ℂ) :=
      fun k ↦ lt_of_le_of_ne (hall k) (hφ_vne k).symm
    have h0pos : 0 < φ (kleinHomeomorph z₀ : ℂ) :=
      convexHull_min (by rintro _ ⟨k, rfl⟩; exact hpos k) hconvex_pos hKz₀_hull
    linarith [(hφ_zero z₀).mp hz₀L]
  have hex_pos :
      ∃ k : Fin (4 * g), 0 < φ (kleinHomeomorph (hyperbolicCommVertex g k) : ℂ) := by
    by_contra hall; push Not at hall
    have hneg : ∀ k : Fin (4 * g), φ (kleinHomeomorph (hyperbolicCommVertex g k) : ℂ) < 0 :=
      fun k ↦ lt_of_le_of_ne (hall k) (hφ_vne k)
    have h0neg : φ (kleinHomeomorph z₀ : ℂ) < 0 :=
      convexHull_min (by rintro _ ⟨k, rfl⟩; exact hneg k) hconvex_neg hKz₀_hull
    linarith [(hφ_zero z₀).mp hz₀L]
  obtain ⟨k₁, hk₁⟩ := hex_neg
  obtain ⟨k₂, hk₂⟩ := hex_pos
  have hwalk : ∀ (P_pred : Fin (4 * g) → Prop) (a b : Fin (4 * g)),
      P_pred a → ¬ P_pred b → ∃ i : Fin (4 * g), P_pred i ∧ ¬ P_pred (i + 1) := by
    intro Pp a b ha hb
    have h4g : 0 < 4 * g := by omega
    let step : ℕ → Fin (4 * g) := fun n ↦ ⟨n % (4 * g), Nat.mod_lt _ h4g⟩
    have hstep0 : step 0 = 0 := Fin.ext (Nat.zero_mod _)
    have hstep_succ : ∀ m : ℕ, a + step (m + 1) = (a + step m) + 1 := fun m ↦ by
      apply Fin.ext
      change (a.val + (m + 1) % (4 * g)) % (4 * g) =
        ((a.val + m % (4 * g)) % (4 * g) + 1 % (4 * g)) % (4 * g)
      simp only [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]
    have hstep : ∀ n : ℕ, ¬ Pp (a + step n) →
        ∃ i : Fin (4 * g), Pp i ∧ ¬ Pp (i + 1) := by
      intro n; induction n with
      | zero => intro h0; rw [hstep0, add_zero] at h0; exact absurd ha h0
      | succ m ih =>
        intro hm
        rw [hstep_succ] at hm
        by_cases hPm : Pp (a + step m)
        · exact ⟨a + step m, hPm, hm⟩
        · exact ih hPm
    have hba : step (b - a).val = b - a := Fin.ext (Nat.mod_eq_of_lt (b - a).isLt)
    exact hstep (b - a).val (by rwa [hba, add_sub_cancel])
  obtain ⟨i₁, hi₁_neg, hi₁_pos⟩ := hwalk
    (fun k ↦ φ (kleinHomeomorph (hyperbolicCommVertex g k) : ℂ) < 0) k₁ k₂ hk₁
    (not_lt.mpr hk₂.le)
  obtain ⟨i₂, hi₂_pos, hi₂_neg⟩ := hwalk
    (fun k ↦ 0 < φ (kleinHomeomorph (hyperbolicCommVertex g k) : ℂ)) k₂ k₁ hk₂
    (not_lt.mpr hk₁.le)
  have hi₁_pos' : 0 < φ (kleinHomeomorph (hyperbolicCommVertex g (i₁ + 1)) : ℂ) :=
    lt_of_le_of_ne (not_lt.mp hi₁_pos) (hφ_vne _).symm
  have hi₂_neg' : φ (kleinHomeomorph (hyperbolicCommVertex g (i₂ + 1)) : ℂ) < 0 :=
    lt_of_le_of_ne (not_lt.mp hi₂_neg) (hφ_vne _)
  have hi12 : i₁ ≠ i₂ := fun heq ↦ by rw [heq] at hi₁_neg; linarith
  have hhit₁ : (Set.range (geodesicLine h) ∩ P.side i₁).Nonempty :=
    hside_of_sign i₁ (mul_neg_of_neg_of_pos hi₁_neg hi₁_pos')
  have hhit₂ : (Set.range (geodesicLine h) ∩ P.side i₂).Nonempty :=
    hside_of_sign i₂ (mul_neg_of_pos_of_neg hi₂_pos hi₂_neg')
  refine ⟨i₁, i₂, hi12, hhit₁, hhit₂, fun k hk ↦ ?_⟩
  by_contra hnot; push Not at hnot
  obtain ⟨z₁, hz₁L, hz₁S⟩ := hhit₁
  obtain ⟨z₂, hz₂L, hz₂S⟩ := hhit₂
  obtain ⟨z₃, hz₃L, hz₃S⟩ := hk
  have hnot_other : ∀ {a b : Fin (4 * g)} {z : ℍ},
      z ∈ Set.range (geodesicLine h) → z ∈ P.side a → a ≠ b →
      z ∈ leftHalfPlane (P.toConvexPolygon.sideGeodesic b) := by
    intro a b z hzL hzS hab
    have hzp : P.toConvexPolygon.vertex a ≠ .inl z := by
      rw [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex]
      intro heq; exact hmiss a ((Sum.inl.inj heq).symm ▸ hzL)
    have hzq : P.toConvexPolygon.vertex (a + 1) ≠ .inl z := by
      rw [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex]
      intro heq; exact hmiss (a + 1) ((Sum.inl.inj heq).symm ▸ hzL)
    exact P.toConvexPolygon.mem_leftHalfPlane_of_mem_side
      (CompactConvexPolygon.side_toConvexPolygon _ a ▸ hzS) hzp hzq hab.symm
  have hmid_contradict : ∀ {a b c : Fin (4 * g)} {x y w : ℍ},
      a ≠ b → c ≠ b →
      x ∈ Set.range (geodesicLine h) → y ∈ Set.range (geodesicLine h) →
      w ∈ Set.range (geodesicLine h) →
      x ∈ P.side a → y ∈ P.side b → w ∈ P.side c →
      ∀ sx sy sw : ℝ,
      geodesicLine h sx = x → geodesicLine h sy = y → geodesicLine h sw = w →
      sx < sy → sy < sw → False := by
    intro a b c x y w hab hcb hxL hyL hwL hxS hyS hwS sx sy sw hsx hsy hsw hxy hyw
    have hy_seg : y ∈ UpperHalfPlane.geodesicSegment x w := by
      rw [← hsx, ← hsw, geodesicSegment_geodesicLine]
      exact ⟨sy, Set.mem_uIcc.mpr (.inl ⟨hxy.le, hyw.le⟩), hsy⟩
    have hKy : (kleinHomeomorph y : ℂ) ∈
        segment ℝ (kleinHomeomorph x : ℂ) (kleinHomeomorph w : ℂ) := by
      rw [← kleinHomeomorph_image_geodesicSegment x w]; exact ⟨y, hy_seg, rfl⟩
    rw [segment_eq_image] at hKy
    obtain ⟨θ, hθ, hθeq⟩ := hKy
    dsimp only at hθeq
    obtain ⟨αb, βb, γb, hfb⟩ :=
      exists_klein_affine_sideForm' (P.toConvexPolygon.sideGeodesic b)
    let ψ : ℂ → ℝ := fun p ↦ αb * p.re + βb * p.im + γb
    have hψ_neg : ∀ z : ℍ, z ∈ leftHalfPlane (P.toConvexPolygon.sideGeodesic b) →
        ψ (kleinHomeomorph z : ℂ) < 0 := fun z hz ↦ by
      have hsf := (mem_leftHalfPlane_iff_sideForm_neg _ _).mp hz
      rw [hfb z] at hsf
      have hpos : (0 : ℝ) < Complex.normSq (z : ℂ) + 1 := by
        linarith [Complex.normSq_nonneg (z : ℂ)]
      exact ((mul_neg_iff.mp hsf).resolve_right fun h ↦ by linarith).2
    have hψ_zero : ψ (kleinHomeomorph y : ℂ) = 0 := by
      have hy_rg := P.toConvexPolygon.side_subset_range_sideGeodesic b
        (CompactConvexPolygon.side_toConvexPolygon _ b ▸ hyS)
      have hsf := (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp hy_rg
      rw [hfb y] at hsf
      have hpos : (0 : ℝ) < Complex.normSq (y : ℂ) + 1 := by
        linarith [Complex.normSq_nonneg (y : ℂ)]
      exact (mul_eq_zero.mp hsf).resolve_left hpos.ne'
    have hx_neg : ψ (kleinHomeomorph x : ℂ) < 0 := hψ_neg x (hnot_other hxL hxS hab)
    have hw_neg : ψ (kleinHomeomorph w : ℂ) < 0 := hψ_neg w (hnot_other hwL hwS hcb)
    have haff := affine_combo αb βb γb (kleinHomeomorph x : ℂ) (kleinHomeomorph w : ℂ) θ
    dsimp only at haff
    change ψ ((1 - θ) • (kleinHomeomorph x : ℂ) + θ • (kleinHomeomorph w : ℂ)) =
      (1 - θ) * ψ (kleinHomeomorph x : ℂ) + θ * ψ (kleinHomeomorph w : ℂ) at haff
    rw [hθeq, hψ_zero] at haff
    have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
    have h2 : 0 ≤ θ := hθ.1
    rcases eq_or_lt_of_le h2 with rfl | h2'
    · linarith
    · nlinarith
  obtain ⟨s₁, hs₁⟩ := hz₁L
  obtain ⟨s₂, hs₂⟩ := hz₂L
  obtain ⟨s₃, hs₃⟩ := hz₃L
  have hne12 : s₁ ≠ s₂ := fun heq ↦ by
    have hz : z₁ = z₂ := hs₁.symm.trans (heq ▸ hs₂)
    exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine _)
      (hnot_other ⟨s₁, hs₁⟩ hz₁S hi12)
      (hz ▸ P.toConvexPolygon.side_subset_range_sideGeodesic i₂
        (CompactConvexPolygon.side_toConvexPolygon _ i₂ ▸ hz₂S))
  have hne13 : s₁ ≠ s₃ := fun heq ↦ by
    have hz : z₁ = z₃ := hs₁.symm.trans (heq ▸ hs₃)
    exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine _)
      (hnot_other ⟨s₁, hs₁⟩ hz₁S hnot.1.symm)
      (hz ▸ P.toConvexPolygon.side_subset_range_sideGeodesic k
        (CompactConvexPolygon.side_toConvexPolygon _ k ▸ hz₃S))
  have hne23 : s₂ ≠ s₃ := fun heq ↦ by
    have hz : z₂ = z₃ := hs₂.symm.trans (heq ▸ hs₃)
    exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine _)
      (hnot_other ⟨s₂, hs₂⟩ hz₂S hnot.2.symm)
      (hz ▸ P.toConvexPolygon.side_subset_range_sideGeodesic k
        (CompactConvexPolygon.side_toConvexPolygon _ k ▸ hz₃S))
  rcases lt_or_gt_of_ne hne12 with h12 | h21
  · rcases lt_or_gt_of_ne hne13 with h13 | h31
    · rcases lt_or_gt_of_ne hne23 with h23 | h32
      · exact hmid_contradict hi12 hnot.2 ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ⟨s₃, hs₃⟩
          hz₁S hz₂S hz₃S s₁ s₂ s₃ hs₁ hs₂ hs₃ h12 h23
      · exact hmid_contradict hnot.1.symm hnot.2.symm ⟨s₁, hs₁⟩ ⟨s₃, hs₃⟩
          ⟨s₂, hs₂⟩ hz₁S hz₃S hz₂S s₁ s₃ s₂ hs₁ hs₃ hs₂ h13 h32
    · exact hmid_contradict hnot.1 hi12.symm ⟨s₃, hs₃⟩ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        hz₃S hz₁S hz₂S s₃ s₁ s₂ hs₃ hs₁ hs₂ h31 h12
  · rcases lt_or_gt_of_ne hne23 with h23 | h32
    · rcases lt_or_gt_of_ne hne13 with h13 | h31
      · exact hmid_contradict hi12.symm hnot.1 ⟨s₂, hs₂⟩ ⟨s₁, hs₁⟩
          ⟨s₃, hs₃⟩ hz₂S hz₁S hz₃S s₂ s₁ s₃ hs₂ hs₁ hs₃ h21 h13
      · exact hmid_contradict hnot.2.symm hnot.1.symm ⟨s₂, hs₂⟩ ⟨s₃, hs₃⟩
          ⟨s₁, hs₁⟩ hz₂S hz₃S hz₁S s₂ s₃ s₁ hs₂ hs₃ hs₁ h23 h31
    · exact hmid_contradict hnot.2 hi12 ⟨s₃, hs₃⟩ ⟨s₂, hs₂⟩ ⟨s₁, hs₁⟩
        hz₃S hz₂S hz₁S s₃ s₂ s₁ hs₃ hs₂ hs₁ h32 h21

/-- A geodesic line avoiding the vertices of `hyperbolicCommPolygon g hg` and meeting two
distinct sides at parameters `s₁ < s₂` intersects the polygon carrier precisely along the
closed segment `geodesicLine h '' Set.Icc s₁ s₂`. -/
theorem geodesicLine_inter_carrier_eq_image_Icc {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    {h : PSL(2, ℝ)}
    (hmiss : ∀ k : Fin (4 * g), hyperbolicCommVertex g k ∉ Set.range (geodesicLine h))
    {i₁ i₂ : Fin (4 * g)} (hi12 : i₁ ≠ i₂) {s₁ s₂ : ℝ} (hs12 : s₁ < s₂)
    (h1 : geodesicLine h s₁ ∈ (hyperbolicCommPolygon g hg).side i₁)
    (h2 : geodesicLine h s₂ ∈ (hyperbolicCommPolygon g hg).side i₂) :
    Set.range (geodesicLine h) ∩ (hyperbolicCommPolygon g hg).carrier =
      geodesicLine h '' Set.Icc s₁ s₂ := by
  set P := hyperbolicCommPolygon g hg
  ext z; constructor
  · rintro ⟨⟨s, rfl⟩, hzP⟩
    refine ⟨s, ⟨?_, ?_⟩, rfl⟩
    · by_contra hlt; push Not at hlt
      have h1_seg : geodesicLine h s₁ ∈
          UpperHalfPlane.geodesicSegment (geodesicLine h s) (geodesicLine h s₂) := by
        rw [geodesicSegment_geodesicLine]
        exact ⟨s₁, Set.mem_uIcc.mpr (.inl ⟨hlt.le, hs12.le⟩), rfl⟩
      have hK1 : (kleinHomeomorph (geodesicLine h s₁) : ℂ) ∈
          segment ℝ (kleinHomeomorph (geodesicLine h s) : ℂ)
            (kleinHomeomorph (geodesicLine h s₂) : ℂ) := by
        rw [← kleinHomeomorph_image_geodesicSegment]; exact ⟨_, h1_seg, rfl⟩
      rw [segment_eq_image] at hK1
      obtain ⟨θ, hθ, hθeq⟩ := hK1
      dsimp only at hθeq
      have hθ0 : θ ≠ 0 := by
        rintro rfl; simp only [sub_zero, one_smul, zero_smul, add_zero] at hθeq
        have := geodesicLine_injective h (kleinHomeomorph.injective (Subtype.ext hθeq))
        linarith
      obtain ⟨αb, βb, γb, hfb⟩ :=
        exists_klein_affine_sideForm' (P.toConvexPolygon.sideGeodesic i₁)
      let ψ : ℂ → ℝ := fun p ↦ αb * p.re + βb * p.im + γb
      have hψ1 : ψ (kleinHomeomorph (geodesicLine h s₁) : ℂ) = 0 := by
        have hsf := (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
          (P.toConvexPolygon.side_subset_range_sideGeodesic i₁
            (CompactConvexPolygon.side_toConvexPolygon _ i₁ ▸ h1))
        rw [hfb] at hsf
        exact (mul_eq_zero.mp hsf).resolve_left
          (by linarith [Complex.normSq_nonneg (geodesicLine h s₁ : ℂ)])
      have hψs : ψ (kleinHomeomorph (geodesicLine h s) : ℂ) ≤ 0 := by
        have hsf := (mem_closure_leftHalfPlane_iff_sideForm_nonpos _ _).mp
          (P.toConvexPolygon.carrier_subset_closure_leftHalfPlane i₁
            (CompactConvexPolygon.carrier_toConvexPolygon P ▸ hzP))
        rw [hfb] at hsf
        have hpos : (0 : ℝ) < Complex.normSq (geodesicLine h s : ℂ) + 1 := by
          linarith [Complex.normSq_nonneg (geodesicLine h s : ℂ)]
        nlinarith
      have hψ2 : ψ (kleinHomeomorph (geodesicLine h s₂) : ℂ) < 0 := by
        have hzp : P.toConvexPolygon.vertex i₂ ≠ .inl (geodesicLine h s₂) := by
          rw [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex]
          intro heq; exact hmiss i₂ ((Sum.inl.inj heq).symm ▸ ⟨s₂, rfl⟩)
        have hzq : P.toConvexPolygon.vertex (i₂ + 1) ≠ .inl (geodesicLine h s₂) := by
          rw [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex]
          intro heq; exact hmiss (i₂ + 1) ((Sum.inl.inj heq).symm ▸ ⟨s₂, rfl⟩)
        have hsf := (mem_leftHalfPlane_iff_sideForm_neg _ _).mp
          (P.toConvexPolygon.mem_leftHalfPlane_of_mem_side
            (CompactConvexPolygon.side_toConvexPolygon _ i₂ ▸ h2) hzp hzq hi12)
        rw [hfb] at hsf
        have hpos : (0 : ℝ) < Complex.normSq (geodesicLine h s₂ : ℂ) + 1 := by
          linarith [Complex.normSq_nonneg (geodesicLine h s₂ : ℂ)]
        exact ((mul_neg_iff.mp hsf).resolve_right fun h ↦ by linarith).2
      have haff := affine_combo αb βb γb (kleinHomeomorph (geodesicLine h s) : ℂ)
        (kleinHomeomorph (geodesicLine h s₂) : ℂ) θ
      dsimp only at haff
      change ψ ((1 - θ) • (kleinHomeomorph (geodesicLine h s) : ℂ) +
        θ • (kleinHomeomorph (geodesicLine h s₂) : ℂ)) =
        (1 - θ) * ψ (kleinHomeomorph (geodesicLine h s) : ℂ) +
        θ * ψ (kleinHomeomorph (geodesicLine h s₂) : ℂ) at haff
      rw [hθeq, hψ1] at haff
      have hθpos : 0 < θ := lt_of_le_of_ne hθ.1 hθ0.symm
      nlinarith [sub_nonneg.mpr hθ.2]
    · by_contra hgt; push Not at hgt
      have h2_seg : geodesicLine h s₂ ∈
          UpperHalfPlane.geodesicSegment (geodesicLine h s₁) (geodesicLine h s) := by
        rw [geodesicSegment_geodesicLine]
        exact ⟨s₂, Set.mem_uIcc.mpr (.inl ⟨hs12.le, hgt.le⟩), rfl⟩
      have hK2 : (kleinHomeomorph (geodesicLine h s₂) : ℂ) ∈
          segment ℝ (kleinHomeomorph (geodesicLine h s₁) : ℂ)
            (kleinHomeomorph (geodesicLine h s) : ℂ) := by
        rw [← kleinHomeomorph_image_geodesicSegment]; exact ⟨_, h2_seg, rfl⟩
      rw [segment_eq_image] at hK2
      obtain ⟨θ, hθ, hθeq⟩ := hK2
      dsimp only at hθeq
      have hθ1 : θ ≠ 1 := by
        rintro rfl; simp only [sub_self, zero_smul, one_smul, zero_add] at hθeq
        have := geodesicLine_injective h (kleinHomeomorph.injective (Subtype.ext hθeq))
        linarith
      obtain ⟨αb, βb, γb, hfb⟩ :=
        exists_klein_affine_sideForm' (P.toConvexPolygon.sideGeodesic i₂)
      let ψ : ℂ → ℝ := fun p ↦ αb * p.re + βb * p.im + γb
      have hψ2 : ψ (kleinHomeomorph (geodesicLine h s₂) : ℂ) = 0 := by
        have hsf := (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
          (P.toConvexPolygon.side_subset_range_sideGeodesic i₂
            (CompactConvexPolygon.side_toConvexPolygon _ i₂ ▸ h2))
        rw [hfb] at hsf
        exact (mul_eq_zero.mp hsf).resolve_left
          (by linarith [Complex.normSq_nonneg (geodesicLine h s₂ : ℂ)])
      have hψs : ψ (kleinHomeomorph (geodesicLine h s) : ℂ) ≤ 0 := by
        have hsf := (mem_closure_leftHalfPlane_iff_sideForm_nonpos _ _).mp
          (P.toConvexPolygon.carrier_subset_closure_leftHalfPlane i₂
            (CompactConvexPolygon.carrier_toConvexPolygon P ▸ hzP))
        rw [hfb] at hsf
        have hpos : (0 : ℝ) < Complex.normSq (geodesicLine h s : ℂ) + 1 := by
          linarith [Complex.normSq_nonneg (geodesicLine h s : ℂ)]
        nlinarith
      have hψ1 : ψ (kleinHomeomorph (geodesicLine h s₁) : ℂ) < 0 := by
        have hzp : P.toConvexPolygon.vertex i₁ ≠ .inl (geodesicLine h s₁) := by
          rw [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex]
          intro heq; exact hmiss i₁ ((Sum.inl.inj heq).symm ▸ ⟨s₁, rfl⟩)
        have hzq : P.toConvexPolygon.vertex (i₁ + 1) ≠ .inl (geodesicLine h s₁) := by
          rw [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex]
          intro heq; exact hmiss (i₁ + 1) ((Sum.inl.inj heq).symm ▸ ⟨s₁, rfl⟩)
        have hsf := (mem_leftHalfPlane_iff_sideForm_neg _ _).mp
          (P.toConvexPolygon.mem_leftHalfPlane_of_mem_side
            (CompactConvexPolygon.side_toConvexPolygon _ i₁ ▸ h1) hzp hzq hi12.symm)
        rw [hfb] at hsf
        have hpos : (0 : ℝ) < Complex.normSq (geodesicLine h s₁ : ℂ) + 1 := by
          linarith [Complex.normSq_nonneg (geodesicLine h s₁ : ℂ)]
        exact ((mul_neg_iff.mp hsf).resolve_right fun h ↦ by linarith).2
      have haff := affine_combo αb βb γb (kleinHomeomorph (geodesicLine h s₁) : ℂ)
        (kleinHomeomorph (geodesicLine h s) : ℂ) θ
      dsimp only at haff
      change ψ ((1 - θ) • (kleinHomeomorph (geodesicLine h s₁) : ℂ) +
        θ • (kleinHomeomorph (geodesicLine h s) : ℂ)) =
        (1 - θ) * ψ (kleinHomeomorph (geodesicLine h s₁) : ℂ) +
        θ * ψ (kleinHomeomorph (geodesicLine h s) : ℂ) at haff
      rw [hθeq, hψ2] at haff
      have h1mθ : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne hθ.2 hθ1)
      nlinarith [hθ.1]
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    refine ⟨⟨s, rfl⟩, ?_⟩
    have hs_seg : geodesicLine h s ∈
        UpperHalfPlane.geodesicSegment (geodesicLine h s₁) (geodesicLine h s₂) := by
      rw [geodesicSegment_geodesicLine]
      exact ⟨s, Set.mem_uIcc.mpr (.inl ⟨hs1, hs2⟩), rfl⟩
    have hKs : (kleinHomeomorph (geodesicLine h s) : ℂ) ∈
        (hyperbolicCommKleinRadius g : ℝ) • regularPolygon (4 * g) := by
      have hseg : (kleinHomeomorph (geodesicLine h s) : ℂ) ∈
          segment ℝ (kleinHomeomorph (geodesicLine h s₁) : ℂ)
            (kleinHomeomorph (geodesicLine h s₂) : ℂ) := by
        rw [← kleinHomeomorph_image_geodesicSegment]; exact ⟨_, hs_seg, rfl⟩
      have hconv : Convex ℝ ((hyperbolicCommKleinRadius g : ℝ) • regularPolygon (4 * g)) := by
        rw [regularPolygon_hull]
        exact (convex_convexHull ℝ _).linear_image (LinearMap.lsmul ℝ ℂ _)
      have hK1 : (kleinHomeomorph (geodesicLine h s₁) : ℂ) ∈
          (hyperbolicCommKleinRadius g : ℝ) • regularPolygon (4 * g) := by
        rw [← hyperbolicCommPolygon_carrier_klein g hg]
        exact ⟨_, (CompactConvexPolygon.carrier_toConvexPolygon P).symm ▸
          P.toConvexPolygon.side_subset_carrier i₁
            (CompactConvexPolygon.side_toConvexPolygon _ i₁ ▸ h1), rfl⟩
      have hK2 : (kleinHomeomorph (geodesicLine h s₂) : ℂ) ∈
          (hyperbolicCommKleinRadius g : ℝ) • regularPolygon (4 * g) := by
        rw [← hyperbolicCommPolygon_carrier_klein g hg]
        exact ⟨_, (CompactConvexPolygon.carrier_toConvexPolygon P).symm ▸
          P.toConvexPolygon.side_subset_carrier i₂
            (CompactConvexPolygon.side_toConvexPolygon _ i₂ ▸ h2), rfl⟩
      exact hconv.segment_subset hK1 hK2 hseg
    rw [← hyperbolicCommPolygon_carrier_klein g hg] at hKs
    obtain ⟨w, hwP, hwk⟩ := hKs
    exact (kleinHomeomorph.injective (Subtype.ext hwk)) ▸ hwP

/-- **Polygon chord separation**: if disjoint geodesic lines `L₁, L₂, L₃` avoid all vertices
of `P = hyperbolicCommPolygon g hg`, `L₁` and `L₂` both hit `side i` and `side j` (`i ≠ j`),
and `L₃` hits `side i` strictly between `L₁` and `L₂`, then `L₃` also hits `side j` strictly
between `L₁` and `L₂`. -/
theorem chord_separation_hyperbolicCommPolygon {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    {h₁ h₂ h₃ : PSL(2, ℝ)}
    (hd13 : Disjoint (Set.range (geodesicLine h₁)) (Set.range (geodesicLine h₃)))
    (hd23 : Disjoint (Set.range (geodesicLine h₂)) (Set.range (geodesicLine h₃)))
    {i j : Fin (4 * g)}
    {t₁ t₂ t₃ s₁ s₂ : I}
    {z₁ z₂ z₃ w₁ w₂ : ℍ}
    (hz₁L : z₁ ∈ Set.range (geodesicLine h₁))
    (hz₂L : z₂ ∈ Set.range (geodesicLine h₂))
    (hz₃L : z₃ ∈ Set.range (geodesicLine h₃))
    (hw₁L : w₁ ∈ Set.range (geodesicLine h₁))
    (hw₂L : w₂ ∈ Set.range (geodesicLine h₂))
    (hz₁K : (kleinHomeomorph z₁ : ℂ) =
      (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t₁)
    (hz₂K : (kleinHomeomorph z₂ : ℂ) =
      (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t₂)
    (hz₃K : (kleinHomeomorph z₃ : ℂ) =
      (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t₃)
    (hw₁K : (kleinHomeomorph w₁ : ℂ) =
      (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) j s₁)
    (hw₂K : (kleinHomeomorph w₂ : ℂ) =
      (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) j s₂)
    (hbet : min (t₁ : ℝ) (t₂ : ℝ) < (t₃ : ℝ) ∧
      (t₃ : ℝ) < max (t₁ : ℝ) (t₂ : ℝ)) :
    ∃ (s₃ : I) (w₃ : ℍ),
      w₃ ∈ Set.range (geodesicLine h₃) ∧ w₃ ∈ (hyperbolicCommPolygon g hg).side j ∧
      (kleinHomeomorph w₃ : ℂ) =
        (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) j s₃ ∧
      min (s₁ : ℝ) (s₂ : ℝ) < (s₃ : ℝ) ∧
      (s₃ : ℝ) < max (s₁ : ℝ) (s₂ : ℝ) := by
  set Rk := hyperbolicCommKleinRadius g
  obtain ⟨α, β, γ, hform⟩ := exists_klein_affine_sideForm' h₃
  let φ : ℂ → ℝ := fun p ↦ α * p.re + β * p.im + γ
  have hφ_zero :
      ∀ z : ℍ, z ∈ Set.range (geodesicLine h₃) ↔ φ (kleinHomeomorph z : ℂ) = 0 :=
    fun z ↦ by
      rw [mem_range_geodesicLine_iff_sideForm_eq_zero, hform z, mul_eq_zero]
      exact or_iff_right (by linarith [Complex.normSq_nonneg (z : ℂ)])
  have hsame_sign : ∀ (h : PSL(2, ℝ)),
      Disjoint (Set.range (geodesicLine h)) (Set.range (geodesicLine h₃)) →
      ∀ u v : ℍ, u ∈ Set.range (geodesicLine h) → v ∈ Set.range (geodesicLine h) →
      0 < φ (kleinHomeomorph u : ℂ) * φ (kleinHomeomorph v : ℂ) := by
    intro h hd u v ⟨su, hsu⟩ ⟨sv, hsv⟩
    let F : ℝ → ℝ := fun r ↦ φ (kleinHomeomorph (geodesicLine h r) : ℂ)
    have hF_cont : Continuous F := by
      have hK : Continuous (fun r : ℝ ↦ (kleinHomeomorph (geodesicLine h r) : ℂ)) :=
        continuous_subtype_val.comp
          (kleinHomeomorph.continuous.comp (isometry_geodesicLine h).continuous)
      exact ((continuous_const.mul (Complex.continuous_re.comp hK)).add
        (continuous_const.mul (Complex.continuous_im.comp hK))).add continuous_const
    have hF_ne : ∀ r : ℝ, F r ≠ 0 := fun r h0 ↦
      Set.disjoint_left.mp hd ⟨r, rfl⟩ ((hφ_zero _).mpr h0)
    have hFu : F su ≠ 0 := hF_ne su
    have hFv : F sv ≠ 0 := hF_ne sv
    by_contra hle; push Not at hle
    have hneg : F su * F sv < 0 :=
      lt_of_le_of_ne (by dsimp only [F]; rwa [hsu, hsv]) (mul_ne_zero hFu hFv)
    have h0mem : (0 : ℝ) ∈ Set.range F := by
      rcases le_total su sv with hle_s | hle_s
      · rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := intermediate_value_Icc' hle_s hF_cont.continuousOn ⟨h2.le, h1.le⟩
          exact Set.image_subset_range _ _ this
        · have := intermediate_value_Icc hle_s hF_cont.continuousOn ⟨h1.le, h2.le⟩
          exact Set.image_subset_range _ _ this
      · rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := intermediate_value_Icc hle_s hF_cont.continuousOn ⟨h2.le, h1.le⟩
          exact Set.image_subset_range _ _ this
        · have := intermediate_value_Icc' hle_s hF_cont.continuousOn ⟨h1.le, h2.le⟩
          exact Set.image_subset_range _ _ this
    obtain ⟨r, hr⟩ := h0mem
    exact hF_ne r hr
  have hlin_side : ∀ (k : Fin (4 * g)) (r : I),
      φ (Rk • regularPolyParam (4 * g) k r) =
        (1 - (r : ℝ)) * φ (Rk • regularPolyVertex (4 * g) k) +
        (r : ℝ) * φ (Rk • regularPolyVertex (4 * g) (k + 1)) := fun k r ↦ by
    rw [regularPolyParam_affine, smul_add, smul_comm Rk (1 - (r : ℝ)), smul_comm Rk (r : ℝ)]
    exact affine_combo α β γ (Rk • regularPolyVertex (4 * g) k)
      (Rk • regularPolyVertex (4 * g) (k + 1)) (r : ℝ)
  have hz₁_ne : φ (kleinHomeomorph z₁ : ℂ) ≠ 0 := fun h0 ↦
    Set.disjoint_left.mp hd13 hz₁L ((hφ_zero z₁).mpr h0)
  have hz₂_ne : φ (kleinHomeomorph z₂ : ℂ) ≠ 0 := fun h0 ↦
    Set.disjoint_left.mp hd23 hz₂L ((hφ_zero z₂).mpr h0)
  have hz₃_eq : φ (kleinHomeomorph z₃ : ℂ) = 0 := (hφ_zero z₃).mp hz₃L
  have hz_opp : φ (kleinHomeomorph z₁ : ℂ) * φ (kleinHomeomorph z₂ : ℂ) < 0 := by
    rw [hz₁K, hlin_side] at hz₁_ne ⊢
    rw [hz₂K, hlin_side] at hz₂_ne ⊢
    rw [hz₃K, hlin_side] at hz₃_eq
    set u₀ := φ (Rk • regularPolyVertex (4 * g) i)
    set u₁ := φ (Rk • regularPolyVertex (4 * g) (i + 1))
    set d := u₁ - u₀
    have hf : ∀ r : ℝ, (1 - r) * u₀ + r * u₁ = d * (r - (t₃ : ℝ)) := fun r ↦ by
      have h0 : u₀ + (t₃ : ℝ) * d = 0 := by dsimp [d]; linarith
      dsimp [d]; linarith
    rw [hf (t₁ : ℝ)] at hz₁_ne ⊢
    rw [hf (t₂ : ℝ)] at hz₂_ne ⊢
    have hd0 : d ≠ 0 := fun hd ↦ hz₁_ne (by simp [hd])
    have hprod_t : ((t₁ : ℝ) - (t₃ : ℝ)) * ((t₂ : ℝ) - (t₃ : ℝ)) < 0 := by
      rcases le_total (t₁ : ℝ) (t₂ : ℝ) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hbet
        exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      · rw [min_eq_right hle, max_eq_left hle] at hbet
        exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have hsq : 0 < d ^ 2 := sq_pos_of_ne_zero hd0
    have heq : d * ((t₁ : ℝ) - (t₃ : ℝ)) * (d * ((t₂ : ℝ) - (t₃ : ℝ))) =
        d ^ 2 * (((t₁ : ℝ) - (t₃ : ℝ)) * ((t₂ : ℝ) - (t₃ : ℝ))) := by ring
    rw [heq]; exact mul_neg_of_pos_of_neg hsq hprod_t
  have hw_opp : φ (kleinHomeomorph w₁ : ℂ) * φ (kleinHomeomorph w₂ : ℂ) < 0 := by
    have h1 := hsame_sign h₁ hd13 z₁ w₁ hz₁L hw₁L
    have h2 := hsame_sign h₂ hd23 z₂ w₂ hz₂L hw₂L
    have hprod : (φ (kleinHomeomorph z₁ : ℂ) * φ (kleinHomeomorph w₁ : ℂ)) *
        (φ (kleinHomeomorph z₂ : ℂ) * φ (kleinHomeomorph w₂ : ℂ)) > 0 := mul_pos h1 h2
    have hre : (φ (kleinHomeomorph z₁ : ℂ) * φ (kleinHomeomorph w₁ : ℂ)) *
        (φ (kleinHomeomorph z₂ : ℂ) * φ (kleinHomeomorph w₂ : ℂ)) =
        (φ (kleinHomeomorph z₁ : ℂ) * φ (kleinHomeomorph z₂ : ℂ)) *
        (φ (kleinHomeomorph w₁ : ℂ) * φ (kleinHomeomorph w₂ : ℂ)) := by ring
    rw [hre] at hprod
    nlinarith
  set a := φ (kleinHomeomorph w₁ : ℂ)
  set b := φ (kleinHomeomorph w₂ : ℂ)
  have hab : a - b ≠ 0 := by
    rcases mul_neg_iff.mp hw_opp with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
  set θ : ℝ := a / (a - b)
  have hθ0 : 0 < θ := by
    rcases mul_neg_iff.mp hw_opp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact div_pos ha (by linarith)
    · exact div_pos_of_neg_of_neg ha (by linarith)
  have hθ1 : θ < 1 := by
    rcases mul_neg_iff.mp hw_opp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact (div_lt_one (by linarith)).mpr (by linarith)
    · have heq : a / (a - b) = (-a) / (b - a) := by rw [← neg_div_neg_eq, neg_sub]
      dsimp only [θ]; rw [heq]; exact (div_lt_one (by linarith)).mpr (by linarith)
  set r₃ : ℝ := (1 - θ) * (s₁ : ℝ) + θ * (s₂ : ℝ)
  have hr₃_mem : r₃ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [s₁.2.1, s₂.2.1], by nlinarith [s₁.2.2, s₂.2.2]⟩
  let s₃ : I := ⟨r₃, hr₃_mem⟩
  obtain ⟨w₃, hw₃S, hw₃K⟩ := side_param_mem hg j s₃
  have hs12_ne : (s₁ : ℝ) ≠ (s₂ : ℝ) := fun heq ↦ by
    have hweq : w₁ = w₂ := kleinHomeomorph.injective (Subtype.ext <| by
      rw [hw₁K, hw₂K, Subtype.ext heq])
    dsimp only [a, b] at hw_opp
    rw [hweq] at hw_opp; exact not_lt.mpr (mul_self_nonneg _) hw_opp
  refine ⟨s₃, w₃, (hφ_zero w₃).mpr ?_, hw₃S, hw₃K, ?_, ?_⟩
  · rw [hw₃K, hlin_side j s₃]
    have ha' : a = (1 - (s₁ : ℝ)) * φ (Rk • regularPolyVertex (4 * g) j) +
        (s₁ : ℝ) * φ (Rk • regularPolyVertex (4 * g) (j + 1)) := by
      dsimp only [a]; rw [hw₁K, hlin_side j s₁]
    have hb' : b = (1 - (s₂ : ℝ)) * φ (Rk • regularPolyVertex (4 * g) j) +
        (s₂ : ℝ) * φ (Rk • regularPolyVertex (4 * g) (j + 1)) := by
      dsimp only [b]; rw [hw₂K, hlin_side j s₂]
    have hcomb : (1 - (s₃ : ℝ)) * φ (Rk • regularPolyVertex (4 * g) j) +
        (s₃ : ℝ) * φ (Rk • regularPolyVertex (4 * g) (j + 1)) = (1 - θ) * a + θ * b := by
      rw [ha', hb']; dsimp only [s₃, r₃]; ring
    rw [hcomb]; dsimp only [θ]; field_simp [hab]; ring
  · rcases lt_or_gt_of_ne hs12_ne with hlt | hgt
    · rw [min_eq_left hlt.le]; dsimp only [s₃, r₃]; nlinarith
    · rw [min_eq_right hgt.le]; dsimp only [s₃, r₃]; nlinarith
  · rcases lt_or_gt_of_ne hs12_ne with hlt | hgt
    · rw [max_eq_right hlt.le]; dsimp only [s₃, r₃]; nlinarith
    · rw [max_eq_left hgt.le]; dsimp only [s₃, r₃]; nlinarith

end PolygonChords

end TopologicalSpace
