module

public import PaperLib.Dynamics.Surface.GeometricOrigami.Intersection
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceBridge

import PaperLib.Topology.SurfaceMappingClass.DiskPolygon
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Product
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus

/-!
# Surface Classification and Open-Disc Vertex Decomposition of Origamis

Establishes the surface classification of connected finite origamis `O : Origami Sq` and
analyzes the complement of the horizontal/vertical core skeleton on `O.Surface hconn`:

1. **Topological classification bridges**: identifies `O.Surface hconn` with `Circle × Circle`
   (`O.genus = 1`) and `TopologicalSpace.HyperbolicSurface O.genus hg` (`2 ≤ O.genus`).
2. **Core skeleton and open-disc vertex decomposition**: defines `O.coreSkeleton hconn`,
   decomposes `(O.coreSkeleton hconn)ᶜ` into pairwise disjoint open stars
   `O.vertexOpenDisc hconn v`, constructs explicit radial-sector homeomorphisms onto
   `Metric.ball (0 : ℂ) 1` sending vertex centers to `0` (and punctured-disc homeomorphisms),
   and characterizes single-vertex complements.
-/

public section

noncomputable section

open Complex Real Set Topology
open scoped unitInterval

namespace Dynamics
namespace Origami

/-! ### 1. Surface Classification Bridges -/

section ClassificationBridges

variable {Sq : Type} [Fintype Sq]

/-- Euler characteristic of `O.Surface hconn`: `TauCeti.eulerChar (O.Surface hconn) = 2 - 2 * g`. -/
theorem eulerChar_surface_eq_two_sub_two_mul_genus [DecidableEq Sq] (O : Origami Sq)
    (hconn : O.IsConnected) :
    TauCeti.eulerChar (O.Surface hconn) = 2 - 2 * (O.genus : ℤ) := by
  have _ : Nonempty Sq := hconn.nonempty
  have hle := O.card_vertices_le_card
  have h2g := O.two_mul_genus
  rw [O.eulerChar_surface hconn]; omega

private lemma eulerChar_eq_two_of_homeo_sphere [DecidableEq Sq] (O : Origami Sq)
    (hconn : O.IsConnected)
    (hS : O.Surface hconn ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    TauCeti.eulerChar (O.Surface hconn) = 2 := by
  rw [hS.toHomotopyEquiv.eulerChar_eq]
  simpa using TauCeti.eulerChar_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
    (by rw [finrank_euclideanSpace_fin])

private lemma eulerChar_eq_zero_of_homeo_torus [DecidableEq Sq] (O : Origami Sq)
    (hconn : O.IsConnected) (hT : O.Surface hconn ≃ₜ Circle × Circle) :
    TauCeti.eulerChar (O.Surface hconn) = 0 := by
  rw [hT.toHomotopyEquiv.eulerChar_eq, TauCeti.eulerChar_prod, TauCeti.eulerChar_circle]
  norm_num

private lemma eulerChar_eq_of_homeo_hyperbolic [DecidableEq Sq] (O : Origami Sq)
    (hconn : O.IsConnected) {g : ℕ} (hg : 2 ≤ g)
    (hH : O.Surface hconn ≃ₜ TopologicalSpace.HyperbolicSurface g hg) :
    TauCeti.eulerChar (O.Surface hconn) = 2 - 2 * (g : ℤ) := by
  have _ := TopologicalSpace.finiteCWType_hyperbolicSurface g hg
  rw [hH.toHomotopyEquiv.eulerChar_eq, TopologicalSpace.eulerChar_hyperbolicSurface g hg]

/-- Every connected finite origami of genus `g ≥ 2` has equilateral surface homeomorphic to
`TopologicalSpace.HyperbolicSurface O.genus hg`. -/
theorem surfaceHomeomorphHyperbolicSurface [DecidableEq Sq] (O : Origami Sq)
    (hconn : O.IsConnected) (hg : 2 ≤ O.genus) :
    Nonempty (O.Surface hconn ≃ₜ TopologicalSpace.HyperbolicSurface O.genus hg) := by
  have hχ := O.eulerChar_surface_eq_two_sub_two_mul_genus hconn
  rcases TauCeti.equilateralSurface_classification O.toRibbonGraph
      (O.toRibbonGraph_isConnected hconn) with ⟨⟨hS⟩⟩ | ⟨⟨hT⟩⟩ | ⟨g, hg', ⟨hH⟩⟩
  · have := eulerChar_eq_two_of_homeo_sphere O hconn hS; omega
  · have := eulerChar_eq_zero_of_homeo_torus O hconn hT; omega
  · have := eulerChar_eq_of_homeo_hyperbolic O hconn hg' hH
    have hgeq : g = O.genus := by omega
    subst hgeq; exact ⟨hH⟩

/-- Every connected finite origami of genus `1` has equilateral surface homeomorphic to
`Circle × Circle`. -/
theorem surfaceHomeomorphTorus [DecidableEq Sq] (O : Origami Sq) (hconn : O.IsConnected)
    (hg : O.genus = 1) : Nonempty (O.Surface hconn ≃ₜ Circle × Circle) := by
  have hχ := O.eulerChar_surface_eq_two_sub_two_mul_genus hconn
  rcases TauCeti.equilateralSurface_classification O.toRibbonGraph
      (O.toRibbonGraph_isConnected hconn) with ⟨⟨hS⟩⟩ | hT | ⟨g, hg', ⟨hH⟩⟩
  · have := eulerChar_eq_two_of_homeo_sphere O hconn hS; omega
  · exact hT
  · have := eulerChar_eq_of_homeo_hyperbolic O hconn hg' hH; omega

/-- Any single-vertex origami on at least `3` squares has genus at least `2`. -/
lemma two_le_genus_of_singleVertex [Nonempty Sq] (O : Origami Sq)
    (hv : Fintype.card O.Vertices = 1) (hsq : 3 ≤ Fintype.card Sq) : 2 ≤ O.genus := by
  have h2g := O.two_mul_genus; omega

/-- Every connected single-vertex origami on at least `3` squares has equilateral surface
homeomorphic to `TopologicalSpace.HyperbolicSurface O.genus`. -/
theorem surfaceHomeomorphHyperbolicSurface_of_singleVertex [DecidableEq Sq] [Nonempty Sq]
    (O : Origami Sq) (hconn : O.IsConnected) (hv : Fintype.card O.Vertices = 1)
    (hsq : 3 ≤ Fintype.card Sq) :
    Nonempty (O.Surface hconn ≃ₜ
      TopologicalSpace.HyperbolicSurface O.genus (O.two_le_genus_of_singleVertex hv hsq)) :=
  O.surfaceHomeomorphHyperbolicSurface hconn (O.two_le_genus_of_singleVertex hv hsq)

end ClassificationBridges

/-! ### 2. Core Skeleton and Open-Disc Vertex Decomposition -/

section CoreSkeletonAndVertexDiscs

private def halfUnit : I := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma circle_exp_two_pi_one : Circle.exp (2 * Real.pi * ((1 : I) : ℝ)) = 1 :=
  Subtype.ext (by simp [Set.Icc.coe_one])

private lemma circle_exp_two_pi_eq_neg_one_iff (x : I) :
    Circle.exp (2 * Real.pi * (x : ℝ)) = -1 ↔ (x : ℝ) = 1 / 2 := by
  have hneg : (-1 : Circle) = Circle.exp (2 * Real.pi * (1 / 2 : ℝ)) := by
    rw [show (2 * Real.pi * (1 / 2 : ℝ)) = Real.pi by ring]
    exact (Subtype.ext Complex.exp_pi_mul_I).symm
  rw [hneg, Circle.exp_eq_exp]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hx ↦ ⟨0, by rw [hx]; ring⟩⟩
  have hmul : (x : ℝ) = 1 / 2 + (m : ℝ) :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
  have hm0 : m = 0 := by
    have : (-1 : ℤ) < m := by exact_mod_cast (by linarith [x.2.1] : (-1 : ℝ) < m)
    have : m < (1 : ℤ) := by exact_mod_cast (by linarith [x.2.2] : (m : ℝ) < 1)
    omega
  simp [hmul, hm0]

private lemma circle_exp_two_pi_eq_iff (x y : I) :
    Circle.exp (2 * Real.pi * (x : ℝ)) = Circle.exp (2 * Real.pi * (y : ℝ)) ↔
      x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  rw [Circle.exp_eq_exp]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ by
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by ring⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨1, by norm_num⟩⟩
  have hdiff : (x : ℝ) = (y : ℝ) + (m : ℝ) :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
  have hlo : (-2 : ℤ) < m := by exact_mod_cast (by linarith [x.2.1, y.2.2] : (-2 : ℝ) < m)
  have hhi : m < (2 : ℤ) := by exact_mod_cast (by linarith [x.2.2, y.2.1] : (m : ℝ) < 2)
  have hbd : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hbd with rfl | rfl | rfl <;>
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hdiff
  · exact Or.inr (Or.inl ⟨
      Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [x.2.1, y.2.2]),
      Subtype.ext (by simp only [Set.Icc.coe_one]; linarith [x.2.1, y.2.2])⟩)
  · exact Or.inl (Subtype.ext (by linarith))
  · exact Or.inr (Or.inr ⟨
      Subtype.ext (by simp only [Set.Icc.coe_one]; linarith [x.2.2, y.2.1]),
      Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [x.2.2, y.2.1])⟩)

variable {Sq : Type} [Fintype Sq] [DecidableEq Sq]

/-- The union of all horizontal and vertical cylinder core curves on `O.Surface hconn`. -/
@[expose] def coreSkeleton (O : Origami Sq) (hconn : O.IsConnected) : Set (O.Surface hconn) :=
  (⋃ s : Sq, O.horizCoreCurve hconn s) ∪ (⋃ s : Sq, O.vertCoreCurve hconn s)

/-- Definitional formula for `O.coreSkeleton hconn`. -/
lemma coreSkeleton_def (O : Origami Sq) (hconn : O.IsConnected) :
    O.coreSkeleton hconn =
      (⋃ s : Sq, O.horizCoreCurve hconn s) ∪ (⋃ s : Sq, O.vertCoreCurve hconn s) := rfl

/-- Characterization of `O.coreSkeleton hconn` as the union of the preimages of `-1` under the
horizontal and vertical circle projections. -/
theorem coreSkeleton_eq_preimage_circleProj (O : Origami Sq) (hconn : O.IsConnected) :
    O.coreSkeleton hconn =
      (O.horizCircleProj hconn ⁻¹' {(-1 : Circle)}) ∪
        (O.vertCircleProj hconn ⁻¹' {(-1 : Circle)}) := by
  ext p
  rw [coreSkeleton_def, mem_union, mem_iUnion, mem_iUnion, mem_union, mem_preimage,
    mem_preimage, mem_singleton_iff, mem_singleton_iff]
  constructor
  · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
    · right; obtain ⟨s', _, u, rfl⟩ := (O.mem_horizCoreCurve_iff hconn s p).mp hs
      rw [O.vertCircleProj_squareMap]; exact (circle_exp_two_pi_eq_neg_one_iff _).mpr rfl
    · left; obtain ⟨s', _, v, rfl⟩ := (O.mem_vertCoreCurve_iff hconn s p).mp hs
      rw [O.horizCircleProj_squareMap]; exact (circle_exp_two_pi_eq_neg_one_iff _).mpr rfl
  · rintro (hp | hp) <;> obtain ⟨s, ⟨u, v⟩, rfl⟩ := O.squareMap_surjective hconn p
    · right; rw [O.horizCircleProj_squareMap, circle_exp_two_pi_eq_neg_one_iff] at hp
      rw [show u = halfUnit from Subtype.ext hp]
      exact ⟨s, (O.mem_vertCoreCurve_iff hconn s _).mpr ⟨s, O.mem_vertStreet_self s, v, rfl⟩⟩
    · left; rw [O.vertCircleProj_squareMap, circle_exp_two_pi_eq_neg_one_iff] at hp
      rw [show v = halfUnit from Subtype.ext hp]
      exact ⟨s, (O.mem_horizCoreCurve_iff hconn s _).mpr ⟨s, O.mem_horizStreet_self s, u, rfl⟩⟩

/-- Membership characterization for `O.coreSkeleton hconn` via circle projections. -/
@[simp, grind =]
lemma mem_coreSkeleton_iff (O : Origami Sq) (hconn : O.IsConnected) (p : O.Surface hconn) :
    p ∈ O.coreSkeleton hconn ↔
      O.horizCircleProj hconn p = -1 ∨ O.vertCircleProj hconn p = -1 := by
  rw [O.coreSkeleton_eq_preimage_circleProj hconn]; rfl

/-- Curve-union membership characterization for `O.coreSkeleton hconn`. -/
lemma mem_coreSkeleton_iff_curves (O : Origami Sq) (hconn : O.IsConnected) (p : O.Surface hconn) :
    p ∈ O.coreSkeleton hconn ↔
      (∃ s : Sq, p ∈ O.horizCoreCurve hconn s) ∨ (∃ s : Sq, p ∈ O.vertCoreCurve hconn s) := by
  rw [coreSkeleton_def, mem_union, mem_iUnion, mem_iUnion]

/-- Square-coordinate characterization of `O.coreSkeleton hconn`. -/
lemma mem_coreSkeleton_iff_squareMap (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (u v : I) :
    O.squareMap hconn s (u, v) ∈ O.coreSkeleton hconn ↔ (u : ℝ) = 1 / 2 ∨ (v : ℝ) = 1 / 2 := by
  rw [mem_coreSkeleton_iff, O.horizCircleProj_squareMap, O.vertCircleProj_squareMap,
    circle_exp_two_pi_eq_neg_one_iff, circle_exp_two_pi_eq_neg_one_iff]

/-- On a single-cylinder origami, `O.coreSkeleton` equals `horizCoreCurve s₀ ∪ vertCoreCurve s₀`. -/
theorem coreSkeleton_eq_of_isCycleOn (O : Origami Sq) (hconn : O.IsConnected)
    (ha : O.σa.IsCycleOn (Set.univ : Set Sq)) (hb : O.σb.IsCycleOn (Set.univ : Set Sq))
    (s₀ : Sq) :
    O.coreSkeleton hconn = O.horizCoreCurve hconn s₀ ∪ O.vertCoreCurve hconn s₀ := by
  ext p; rw [O.mem_coreSkeleton_iff_curves, mem_union]
  refine ⟨?_, fun h ↦ h.elim (fun hp ↦ Or.inl ⟨s₀, hp⟩) (fun hp ↦ Or.inr ⟨s₀, hp⟩)⟩
  rintro (⟨s, hs⟩ | ⟨s, hs⟩)
  · left; obtain ⟨s', _, u, rfl⟩ := (O.mem_horizCoreCurve_iff hconn s p).mp hs
    exact (O.mem_horizCoreCurve_iff hconn s₀ _).mpr
      ⟨s', (O.mem_horizStreet_iff s₀ s').mpr (ha.2 (mem_univ s₀) (mem_univ s')), u, rfl⟩
  · right; obtain ⟨s', _, v, rfl⟩ := (O.mem_vertCoreCurve_iff hconn s p).mp hs
    exact (O.mem_vertCoreCurve_iff hconn s₀ _).mpr
      ⟨s', (O.mem_vertStreet_iff s₀ s').mpr (hb.2 (mem_univ s₀) (mem_univ s')), v, rfl⟩

/-- `O.coreSkeleton hconn` is closed in `O.Surface hconn`. -/
theorem isClosed_coreSkeleton (O : Origami Sq) (hconn : O.IsConnected) :
    IsClosed (O.coreSkeleton hconn) := by
  rw [O.coreSkeleton_eq_preimage_circleProj hconn]
  exact (isClosed_singleton.preimage (O.horizCircleProj hconn).continuous).union
    (isClosed_singleton.preimage (O.vertCircleProj hconn).continuous)

/-- The complement `(O.coreSkeleton hconn)ᶜ` is open in `O.Surface hconn`. -/
theorem isOpen_compl_coreSkeleton (O : Origami Sq) (hconn : O.IsConnected) :
    IsOpen (O.coreSkeleton hconn)ᶜ :=
  (O.isClosed_coreSkeleton hconn).isOpen_compl

omit [Fintype Sq] [DecidableEq Sq] in
private def quadrantVertex (O : Origami Sq) (s : Sq) (u v' : I) : O.Vertices :=
  if (1 / 2 : ℝ) < u then
    if (1 / 2 : ℝ) < v' then O.vertexMk s else O.vertexMk (O.σb⁻¹ s)
  else
    if (1 / 2 : ℝ) < v' then O.vertexMk (O.σa⁻¹ s) else O.vertexMk (O.σb⁻¹ (O.σa⁻¹ s))

omit [Fintype Sq] [DecidableEq Sq] in
private lemma quadrantVertex_one_right (O : Origami Sq) (s : Sq) (v' : I) :
    quadrantVertex O s 1 v' = quadrantVertex O (O.σa s) 0 v' := by
  dsimp only [quadrantVertex]
  have h1 : (1 / 2 : ℝ) < ((1 : I) : ℝ) := by norm_num
  have h0 : ¬ ((1 / 2 : ℝ) < ((0 : I) : ℝ)) := by norm_num
  simp only [h1, h0, ↓reduceIte]; split_ifs <;> simp [Equiv.symm_apply_apply]

omit [Fintype Sq] [DecidableEq Sq] in
private lemma quadrantVertex_top (O : Origami Sq) (s : Sq) (u : I) :
    quadrantVertex O s u 1 = quadrantVertex O (O.σb s) u 0 := by
  dsimp only [quadrantVertex]
  have h1 : (1 / 2 : ℝ) < ((1 : I) : ℝ) := by norm_num
  have h0 : ¬ ((1 / 2 : ℝ) < ((0 : I) : ℝ)) := by norm_num
  simp only [h1, h0, ↓reduceIte]; split_ifs
  · simp [Equiv.symm_apply_apply]
  · symm; rw [← O.vertexMk_cornerPerm_apply, O.cornerPerm_apply]
    change O.vertexMk (O.σa.symm (O.σb.symm (O.σa (O.σb (O.σb.symm (O.σa.symm (O.σb s))))))) = _
    simp

private lemma squareMap_boundary_dichotomy {u₁ u₂ : I}
    (hu : Circle.exp (2 * Real.pi * (u₁ : ℝ)) = Circle.exp (2 * Real.pi * (u₂ : ℝ))) :
    (0 < (u₁ : ℝ) ∧ (u₁ : ℝ) < 1 → u₁ = u₂) ∧
    ((u₁ = 0 ∨ u₁ = 1) → (u₂ = 0 ∨ u₂ = 1)) := by
  rcases (circle_exp_two_pi_eq_iff u₁ u₂).mp hu with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun _ ↦ rfl, id⟩
  · exact ⟨fun h ↦ by exfalso; norm_num at h, fun _ ↦ Or.inr rfl⟩
  · exact ⟨fun h ↦ by exfalso; norm_num at h, fun _ ↦ Or.inl rfl⟩

private lemma squareMap_eq_cases (O : Origami Sq) (hconn : O.IsConnected)
    {s₁ s₂ : Sq} {u₁ v₁ u₂ v₂ : I}
    (heq : O.squareMap hconn s₁ (u₁, v₁) = O.squareMap hconn s₂ (u₂, v₂)) :
    (0 < (u₁ : ℝ) ∧ (u₁ : ℝ) < 1 ∧ 0 < (v₁ : ℝ) ∧ (v₁ : ℝ) < 1 ∧
      s₁ = s₂ ∧ u₁ = u₂ ∧ v₁ = v₂) ∨
    ((u₁ = 0 ∨ u₁ = 1) ∧ 0 < (v₁ : ℝ) ∧ (v₁ : ℝ) < 1 ∧ (u₂ = 0 ∨ u₂ = 1) ∧ v₁ = v₂ ∧
      (if u₁ = 1 then O.σa s₁ else s₁) = (if u₂ = 1 then O.σa s₂ else s₂)) ∨
    (0 < (u₁ : ℝ) ∧ (u₁ : ℝ) < 1 ∧ (v₁ = 0 ∨ v₁ = 1) ∧ u₁ = u₂ ∧ (v₂ = 0 ∨ v₂ = 1) ∧
      (if v₁ = 1 then O.σb s₁ else s₁) = (if v₂ = 1 then O.σb s₂ else s₂)) ∨
    ((u₁ = 0 ∨ u₁ = 1) ∧ (v₁ = 0 ∨ v₁ = 1) ∧ (u₂ = 0 ∨ u₂ = 1) ∧ (v₂ = 0 ∨ v₂ = 1)) := by
  have hdu := squareMap_boundary_dichotomy
    (by simpa [O.horizCircleProj_squareMap] using congrArg (O.horizCircleProj hconn) heq)
  have hdv := squareMap_boundary_dichotomy
    (by simpa [O.vertCircleProj_squareMap] using congrArg (O.vertCircleProj hconn) heq)
  have hbnd : ∀ x : I, (0 < (x : ℝ) ∧ (x : ℝ) < 1) ∨ (x = 0 ∨ x = 1) := fun x ↦ by
    rcases eq_or_lt_of_le x.2.1 with h0 | h0
    · exact Or.inr (Or.inl (Subtype.ext h0.symm))
    · rcases eq_or_lt_of_le x.2.2 with h1 | h1
      · exact Or.inr (Or.inr (Subtype.ext h1))
      · exact Or.inl ⟨h0, h1⟩
  rcases hbnd u₁ with hu1 | hu1 <;> rcases hbnd v₁ with hv1 | hv1
  · obtain rfl := hdu.1 hu1; obtain rfl := hdv.1 hv1
    exact Or.inl ⟨hu1.1, hu1.2, hv1.1, hv1.2,
      O.squareMap_eq_of_mem_interior hconn hu1 hv1 hu1 hv1 heq⟩
  · obtain rfl := hdu.1 hu1; have hv2 := hdv.2 hv1
    have hs1 : O.squareMap hconn s₁ (u₁, v₁) =
        O.squareMap hconn (if v₁ = 1 then O.σb s₁ else s₁) (u₁, 0) := by
      rcases hv1 with rfl | rfl <;> simp [O.squareMap_top]
    have hs2 : O.squareMap hconn s₂ (u₁, v₂) =
        O.squareMap hconn (if v₂ = 1 then O.σb s₂ else s₂) (u₁, 0) := by
      rcases hv2 with rfl | rfl <;> simp [O.squareMap_top]
    exact Or.inr (Or.inr (Or.inl ⟨hu1.1, hu1.2, hv1, rfl, hv2,
      (O.squareMap_eq_of_mem_vertBand hconn hu1 ⟨le_rfl, zero_lt_one⟩
        hu1 ⟨le_rfl, zero_lt_one⟩ (hs1.symm.trans (heq.trans hs2))).1⟩))
  · obtain rfl := hdv.1 hv1; have hu2 := hdu.2 hu1
    have hs1 : O.squareMap hconn s₁ (u₁, v₁) =
        O.squareMap hconn (if u₁ = 1 then O.σa s₁ else s₁) (0, v₁) := by
      rcases hu1 with rfl | rfl <;> simp [O.squareMap_one_right]
    have hs2 : O.squareMap hconn s₂ (u₂, v₁) =
        O.squareMap hconn (if u₂ = 1 then O.σa s₂ else s₂) (0, v₁) := by
      rcases hu2 with rfl | rfl <;> simp [O.squareMap_one_right]
    exact Or.inr (Or.inl ⟨hu1, hv1.1, hv1.2, hu2, rfl,
      (O.squareMap_eq_of_mem_horizBand hconn ⟨le_rfl, zero_lt_one⟩ hv1
        ⟨le_rfl, zero_lt_one⟩ hv1 (hs1.symm.trans (heq.trans hs2))).1⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hu1, hv1, hdu.2 hu1, hdv.2 hv1⟩))

private lemma quadrantVertex_eq_of_corner (O : Origami Sq) (hconn : O.IsConnected)
    (s : Sq) {u v' : I} (hu : u = 0 ∨ u = 1) (hv : v' = 0 ∨ v' = 1) :
    O.squareMap hconn s (u, v') = O.surfaceVertexPoint hconn (quadrantVertex O s u v') := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp [quadrantVertex, O.squareMap_zero_zero, O.squareMap_zero_one,
      O.squareMap_one_zero, O.squareMap_one_one] <;> norm_num

private lemma squareMap_eq_surfaceVertexPoint_imp (O : Origami Sq) (hconn : O.IsConnected)
    (s : Sq) (u v' : I) (w : O.Vertices)
    (heq : O.squareMap hconn s (u, v') = O.surfaceVertexPoint hconn w) :
    (u = 0 ∨ u = 1) ∧ (v' = 0 ∨ v' = 1) := by
  obtain ⟨s', rfl⟩ := O.vertexMk_surjective w
  have heq' := heq.trans (O.squareMap_one_one hconn s').symm
  have hu := (circle_exp_two_pi_eq_iff u 1).mp (by
    have h1 := congrArg (O.horizCircleProj hconn) heq'
    simp only [O.horizCircleProj_squareMap] at h1
    exact h1)
  have hv := (circle_exp_two_pi_eq_iff v' 1).mp (by
    have h2 := congrArg (O.vertCircleProj hconn) heq'
    simp only [O.vertCircleProj_squareMap] at h2
    exact h2)
  exact ⟨by rcases hu with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto,
    by rcases hv with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto⟩

private lemma quadrantVertex_eq_of_squareMap_eq (O : Origami Sq) (hconn : O.IsConnected)
    {s₁ s₂ : Sq} {u₁ v₁ u₂ v₂ : I}
    (heq : O.squareMap hconn s₁ (u₁, v₁) = O.squareMap hconn s₂ (u₂, v₂)) :
    quadrantVertex O s₁ u₁ v₁ = quadrantVertex O s₂ u₂ v₂ := by
  rcases squareMap_eq_cases O hconn heq with
    ⟨_, _, _, _, rfl, rfl, rfl⟩ | ⟨hu1, _, _, hu2, rfl, hs⟩ |
    ⟨_, _, hv1, rfl, hv2, hs⟩ | ⟨hu1, hv1, hu2, hv2⟩
  · rfl
  · have h1 : quadrantVertex O s₁ u₁ v₁ =
        quadrantVertex O (if u₁ = 1 then O.σa s₁ else s₁) 0 v₁ := by
      rcases hu1 with rfl | rfl <;> simp [quadrantVertex_one_right]
    have h2 : quadrantVertex O s₂ u₂ v₁ =
        quadrantVertex O (if u₂ = 1 then O.σa s₂ else s₂) 0 v₁ := by
      rcases hu2 with rfl | rfl <;> simp [quadrantVertex_one_right]
    rw [h1, h2, hs]
  · have h1 : quadrantVertex O s₁ u₁ v₁ =
        quadrantVertex O (if v₁ = 1 then O.σb s₁ else s₁) u₁ 0 := by
      rcases hv1 with rfl | rfl <;> simp [quadrantVertex_top]
    have h2 : quadrantVertex O s₂ u₁ v₂ =
        quadrantVertex O (if v₂ = 1 then O.σb s₂ else s₂) u₁ 0 := by
      rcases hv2 with rfl | rfl <;> simp [quadrantVertex_top]
    rw [h1, h2, hs]
  · exact O.surfaceVertexPoint_injective hconn
      ((quadrantVertex_eq_of_corner O hconn s₁ hu1 hv1).symm.trans
        (heq.trans (quadrantVertex_eq_of_corner O hconn s₂ hu2 hv2)))

omit [Fintype Sq] [DecidableEq Sq] in
private lemma quadrantVertex_eq_iff (O : Origami Sq) (s : Sq) (u v' : I) (w : O.Vertices) :
    (u : ℝ) ≠ 1 / 2 ∧ (v' : ℝ) ≠ 1 / 2 ∧ quadrantVertex O s u v' = w ↔
      (1 / 2 < (u : ℝ) ∧ 1 / 2 < (v' : ℝ) ∧ O.vertexMk s = w) ∨
      ((u : ℝ) < 1 / 2 ∧ 1 / 2 < (v' : ℝ) ∧ O.vertexMk (O.σa⁻¹ s) = w) ∨
      (1 / 2 < (u : ℝ) ∧ (v' : ℝ) < 1 / 2 ∧ O.vertexMk (O.σb⁻¹ s) = w) ∨
      ((u : ℝ) < 1 / 2 ∧ (v' : ℝ) < 1 / 2 ∧ O.vertexMk (O.σb⁻¹ (O.σa⁻¹ s)) = w) := by
  dsimp only [quadrantVertex]
  constructor
  · rintro ⟨hu, hv, hw⟩
    rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv' <;>
      simp only [hu', hv', hu'.not_gt, hv'.not_gt, ↓reduceIte] at hw
    · exact Or.inr (Or.inr (Or.inr ⟨hu', hv', hw⟩))
    · exact Or.inr (Or.inl ⟨hu', hv', hw⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hu', hv', hw⟩))
    · exact Or.inl ⟨hu', hv', hw⟩
  · rintro (⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩)
    · exact ⟨hu.ne', hv.ne', by simp only [hu, hv, ↓reduceIte, hw]⟩
    · exact ⟨hu.ne, hv.ne', by simp only [hu.not_gt, hv, ↓reduceIte, hw]⟩
    · exact ⟨hu.ne', hv.ne, by simp only [hu, hv.not_gt, ↓reduceIte, hw]⟩
    · exact ⟨hu.ne, hv.ne, by simp only [hu.not_gt, hv.not_gt, ↓reduceIte, hw]⟩

/-- The open star around vertex `v : O.Vertices` inside `(O.coreSkeleton hconn)ᶜ`. -/
@[expose] def vertexOpenDisc (O : Origami Sq) (hconn : O.IsConnected) (v : O.Vertices) :
    Set (O.Surface hconn) :=
  {p | ∃ (s : Sq) (u v' : I),
    ((1 / 2 < (u : ℝ) ∧ 1 / 2 < (v' : ℝ) ∧ O.vertexMk s = v) ∨
     ((u : ℝ) < 1 / 2 ∧ 1 / 2 < (v' : ℝ) ∧ O.vertexMk (O.σa⁻¹ s) = v) ∨
     (1 / 2 < (u : ℝ) ∧ (v' : ℝ) < 1 / 2 ∧ O.vertexMk (O.σb⁻¹ s) = v) ∨
     ((u : ℝ) < 1 / 2 ∧ (v' : ℝ) < 1 / 2 ∧ O.vertexMk (O.σb⁻¹ (O.σa⁻¹ s)) = v)) ∧
    O.squareMap hconn s (u, v') = p}

/-- Definitional formula for `O.vertexOpenDisc hconn v`. -/
lemma vertexOpenDisc_def (O : Origami Sq) (hconn : O.IsConnected) (v : O.Vertices) :
    O.vertexOpenDisc hconn v =
      {p | ∃ (s : Sq) (u v' : I),
        ((1 / 2 < (u : ℝ) ∧ 1 / 2 < (v' : ℝ) ∧ O.vertexMk s = v) ∨
         ((u : ℝ) < 1 / 2 ∧ 1 / 2 < (v' : ℝ) ∧ O.vertexMk (O.σa⁻¹ s) = v) ∨
         (1 / 2 < (u : ℝ) ∧ (v' : ℝ) < 1 / 2 ∧ O.vertexMk (O.σb⁻¹ s) = v) ∨
         ((u : ℝ) < 1 / 2 ∧ (v' : ℝ) < 1 / 2 ∧ O.vertexMk (O.σb⁻¹ (O.σa⁻¹ s)) = v)) ∧
        O.squareMap hconn s (u, v') = p} := rfl

/-- Square-coordinate membership characterization for `O.vertexOpenDisc hconn v`. -/
lemma mem_vertexOpenDisc_iff_squareMap (O : Origami Sq) (hconn : O.IsConnected) (v : O.Vertices)
    (s : Sq) (u v' : I) :
    O.squareMap hconn s (u, v') ∈ O.vertexOpenDisc hconn v ↔
      (1 / 2 < (u : ℝ) ∧ 1 / 2 < (v' : ℝ) ∧ O.vertexMk s = v) ∨
      ((u : ℝ) < 1 / 2 ∧ 1 / 2 < (v' : ℝ) ∧ O.vertexMk (O.σa⁻¹ s) = v) ∨
      (1 / 2 < (u : ℝ) ∧ (v' : ℝ) < 1 / 2 ∧ O.vertexMk (O.σb⁻¹ s) = v) ∨
      ((u : ℝ) < 1 / 2 ∧ (v' : ℝ) < 1 / 2 ∧ O.vertexMk (O.σb⁻¹ (O.σa⁻¹ s)) = v) := by
  refine ⟨?_, fun hq ↦ ⟨s, u, v', hq, rfl⟩⟩
  rintro ⟨s', u', v'', hq, heq⟩
  obtain ⟨hu', hv', hv_eq⟩ := (quadrantVertex_eq_iff O s' u' v'' v).mpr hq
  have hnot : O.squareMap hconn s (u, v') ∉ O.coreSkeleton hconn := by
    rw [← heq, O.mem_coreSkeleton_iff_squareMap]; exact fun h ↦ h.elim hu' hv'
  rw [O.mem_coreSkeleton_iff_squareMap] at hnot; push Not at hnot
  exact (quadrantVertex_eq_iff O s u v' v).mp
    ⟨hnot.1, hnot.2, (quadrantVertex_eq_of_squareMap_eq O hconn heq).symm.trans hv_eq⟩

/-- Every `O.vertexOpenDisc hconn v` is open in `O.Surface hconn`. -/
theorem isOpen_vertexOpenDisc (O : Origami Sq) (hconn : O.IsConnected) (v : O.Vertices) :
    IsOpen (O.vertexOpenDisc hconn v) := by
  rw [O.isOpen_surface_iff_preimage_squareMap]
  intro s
  have hpre : O.squareMap hconn s ⁻¹' O.vertexOpenDisc hconn v =
      {p : I × I |
        (1 / 2 < (p.1 : ℝ) ∧ 1 / 2 < (p.2 : ℝ) ∧ O.vertexMk s = v) ∨
        ((p.1 : ℝ) < 1 / 2 ∧ 1 / 2 < (p.2 : ℝ) ∧ O.vertexMk (O.σa⁻¹ s) = v) ∨
        (1 / 2 < (p.1 : ℝ) ∧ (p.2 : ℝ) < 1 / 2 ∧ O.vertexMk (O.σb⁻¹ s) = v) ∨
        ((p.1 : ℝ) < 1 / 2 ∧ (p.2 : ℝ) < 1 / 2 ∧ O.vertexMk (O.σb⁻¹ (O.σa⁻¹ s)) = v)} := by
    ext ⟨u, v'⟩; exact O.mem_vertexOpenDisc_iff_squareMap hconn v s u v'
  rw [hpre]
  have cf : Continuous (fun p : I × I ↦ (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have cs : Continuous (fun p : I × I ↦ (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  have h1 : IsOpen {p : I × I | (1 / 2 : ℝ) < (p.1 : ℝ)} := isOpen_lt continuous_const cf
  have h2 : IsOpen {p : I × I | (p.1 : ℝ) < 1 / 2} := isOpen_lt cf continuous_const
  have h3 : IsOpen {p : I × I | (1 / 2 : ℝ) < (p.2 : ℝ)} := isOpen_lt continuous_const cs
  have h4 : IsOpen {p : I × I | (p.2 : ℝ) < 1 / 2} := isOpen_lt cs continuous_const
  have hc : ∀ P : Prop, IsOpen {p : I × I | P} := fun P ↦ by by_cases hP : P <;> simp [hP]
  exact (h1.inter (h3.inter (hc _))).union ((h2.inter (h3.inter (hc _))).union
    ((h1.inter (h4.inter (hc _))).union (h2.inter (h4.inter (hc _)))))

/-- The vertex open discs `O.vertexOpenDisc hconn v` (`v : O.Vertices`) are pairwise disjoint. -/
theorem pairwise_disjoint_vertexOpenDisc (O : Origami Sq) (hconn : O.IsConnected) :
    Pairwise (Function.onFun Disjoint (O.vertexOpenDisc hconn)) := by
  intro v₁ v₂ hne; rw [Function.onFun, disjoint_left]
  rintro p ⟨s, u, v', hq₁, rfl⟩ hp₂; rw [O.mem_vertexOpenDisc_iff_squareMap] at hp₂
  exact hne (((quadrantVertex_eq_iff O s u v' v₁).mpr hq₁).2.2.symm.trans
    ((quadrantVertex_eq_iff O s u v' v₂).mpr hp₂).2.2)

/-- Every vertex point `O.surfaceVertexPoint hconn v` belongs to `O.vertexOpenDisc hconn v`. -/
theorem surfaceVertexPoint_mem_vertexOpenDisc (O : Origami Sq) (hconn : O.IsConnected)
    (v : O.Vertices) : O.surfaceVertexPoint hconn v ∈ O.vertexOpenDisc hconn v := by
  obtain ⟨s, rfl⟩ := O.vertexMk_surjective v
  rw [← O.squareMap_one_one hconn s, O.mem_vertexOpenDisc_iff_squareMap]
  exact Or.inl ⟨by norm_num, by norm_num, rfl⟩

/-- The vertex open discs partition the complement `(O.coreSkeleton hconn)ᶜ`. -/
theorem iUnion_vertexOpenDisc_eq_compl (O : Origami Sq) (hconn : O.IsConnected) :
    ⋃ v : O.Vertices, O.vertexOpenDisc hconn v = (O.coreSkeleton hconn)ᶜ := by
  ext p; rw [mem_iUnion, mem_compl_iff]
  constructor
  · rintro ⟨v, s, u, v', hq, rfl⟩; rw [O.mem_coreSkeleton_iff_squareMap]
    obtain ⟨hu, hv, _⟩ := (quadrantVertex_eq_iff O s u v' v).mpr hq; exact fun h ↦ h.elim hu hv
  · intro hp; obtain ⟨s, ⟨u, v'⟩, rfl⟩ := O.squareMap_surjective hconn p
    rw [O.mem_coreSkeleton_iff_squareMap] at hp; push Not at hp
    exact ⟨quadrantVertex O s u v', s, u, v',
      (quadrantVertex_eq_iff O s u v' _).mp ⟨hp.1, hp.2, rfl⟩, rfl⟩

/-! ### 3. Radial-Sector Homeomorphisms onto the Open Unit Disc -/

omit [Fintype Sq] [DecidableEq Sq] in
private lemma nat_pow_eq_of_lt_minimalPeriod {α : Type*} (τ : Equiv.Perm α) (s : α)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < Function.minimalPeriod τ s) (hk₂ : k₂ < Function.minimalPeriod τ s)
    (heq : (τ ^ k₁) s = (τ ^ k₂) s) : k₁ = k₂ := by
  have h : (τ ^ (k₁ : ℤ)) s = (τ ^ (k₂ : ℤ)) s := by simpa using heq
  rw [τ.zpow_eq_zpow_iff_minimalPeriod_dvd] at h
  have h1 : (0 : ℤ) < Function.minimalPeriod τ s := by omega
  have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hk₁),
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hk₂)] at hmod
  omega

omit [Fintype Sq] [DecidableEq Sq] in
private lemma exists_nat_lt_minimalPeriod_of_sameCycle {α : Type*}
    (τ : Equiv.Perm α) {s s' : α} (hd : 0 < Function.minimalPeriod τ s) (h : τ.SameCycle s s') :
    ∃ k < Function.minimalPeriod τ s, (τ ^ k) s = s' := by
  obtain ⟨m, rfl⟩ := h
  set d := Function.minimalPeriod τ s
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg m (by positivity : (d : ℤ) ≠ 0))
  have hmlt : m % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos m (by positivity)
  refine ⟨k, by omega, ?_⟩
  rw [← zpow_natCast, ← hk, τ.zpow_eq_zpow_iff_minimalPeriod_dvd]
  exact ⟨-(m / (d : ℤ)), by linarith [Int.mul_ediv_add_emod m (d : ℤ)]⟩

private def clampHalf (x : ℝ) : I :=
  ⟨max 0 (min (1 / 2) x), le_max_left _ _,
    le_trans (max_le (by norm_num) (min_le_left _ _)) (by norm_num)⟩

private lemma clampHalf_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : (clampHalf x : ℝ) = x := by
  dsimp only [clampHalf]; rw [min_eq_right hx1, max_eq_right hx0]

private def symmClampHalf (x : ℝ) : I := unitInterval.symm (clampHalf x)

private lemma symmClampHalf_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (symmClampHalf x : ℝ) = 1 - x := by
  rw [symmClampHalf, unitInterval.coe_symm_eq, clampHalf_eq hx0 hx1]

omit [Fintype Sq] [DecidableEq Sq] in
private def sectorSquare (O : Origami Sq) (s₀ : Sq) (j : ℕ) : Sq :=
  let sk := (O.cornerPerm⁻¹ ^ (j / 4)) s₀
  match j % 4 with | 0 => sk | 1 => O.σa sk | 2 => O.σb (O.σa sk) | _ => O.σa⁻¹ (O.σb (O.σa sk))

private def sectorCoord (j : ℕ) (a b : ℝ) : I × I :=
  match j % 4 with
  | 0 => (symmClampHalf a, symmClampHalf b)
  | 1 => (clampHalf b, symmClampHalf a)
  | 2 => (clampHalf a, clampHalf b)
  | _ => (symmClampHalf b, clampHalf a)

private lemma continuous_sectorCoord (j : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ sectorCoord j p.1 p.2) := by
  have hc : Continuous clampHalf :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hs : Continuous symmClampHalf := unitInterval.continuous_symm.comp hc
  dsimp only [sectorCoord]; split <;> fun_prop

omit [Fintype Sq] [DecidableEq Sq] in
private lemma cornerPerm_inv_apply (O : Origami Sq) (s : Sq) :
    O.cornerPerm⁻¹ s = O.σb⁻¹ (O.σa⁻¹ (O.σb (O.σa s))) := by
  rw [O.cornerPerm_def]; simp only [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]

omit [Fintype Sq] [DecidableEq Sq] in
private lemma sectorCoord_mem_quadrantVertex (O : Origami Sq) (s₀ : Sq) (j : ℕ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 2) (hb0 : 0 ≤ b) (hb1 : b < 1 / 2) :
    ((sectorCoord j a b).1 : ℝ) ≠ 1 / 2 ∧ ((sectorCoord j a b).2 : ℝ) ≠ 1 / 2 ∧
      quadrantVertex O (sectorSquare O s₀ j) (sectorCoord j a b).1 (sectorCoord j a b).2 =
        O.vertexMk s₀ := by
  have hac := clampHalf_eq ha0 ha1.le; have hbc := clampHalf_eq hb0 hb1.le
  have has := symmClampHalf_eq ha0 ha1.le; have hbs := symmClampHalf_eq hb0 hb1.le
  set sk := (O.cornerPerm⁻¹ ^ (j / 4)) s₀
  have hinv : ∀ (k : ℕ) (x : Sq), O.vertexMk ((O.cornerPerm⁻¹ ^ k) x) = O.vertexMk x :=
    fun k x ↦ by
      rw [← zpow_natCast, inv_zpow, ← zpow_neg]
      exact O.vertexMk_cornerPerm_zpow_apply (-(k : ℤ)) x
  have hsk : O.vertexMk sk = O.vertexMk s₀ := hinv (j / 4) s₀
  have hsk1 : O.vertexMk (O.cornerPerm⁻¹ sk) = O.vertexMk s₀ := by
    calc O.vertexMk (O.cornerPerm⁻¹ sk)
        = O.vertexMk ((O.cornerPerm⁻¹ ^ 1) sk) := by rw [pow_one]
      _ = O.vertexMk sk := hinv 1 sk
      _ = O.vertexMk s₀ := hsk
  have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hm with h | h | h | h <;>
    simp only [sectorSquare, sectorCoord, quadrantVertex, h, hac, hbc, has, hbs]
  · split_ifs <;> first | exact ⟨by linarith, by linarith, hsk⟩ | linarith
  · split_ifs <;> try linarith
    change _ ∧ _ ∧ O.vertexMk (O.σa.symm (O.σa sk)) = _
    rw [Equiv.symm_apply_apply]; exact ⟨by linarith, by linarith, hsk⟩
  · split_ifs <;> try linarith
    change _ ∧ _ ∧ O.vertexMk (O.σb⁻¹ (O.σa⁻¹ (O.σb (O.σa sk)))) = _
    rw [← cornerPerm_inv_apply]; exact ⟨by linarith, by linarith, hsk1⟩
  · split_ifs <;> try linarith
    change _ ∧ _ ∧ O.vertexMk (O.σb⁻¹ (O.σa⁻¹ (O.σb (O.σa sk)))) = _
    rw [← cornerPerm_inv_apply]; exact ⟨by linarith, by linarith, hsk1⟩

private lemma sectorSquareMap_zero_eq (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    (j : ℕ) :
    O.squareMap hconn (sectorSquare O s₀ j) (sectorCoord j 0 0) =
      O.surfaceVertexPoint hconn (O.vertexMk s₀) := by
  have hq := sectorCoord_mem_quadrantVertex O s₀ j le_rfl (by norm_num) le_rfl (by norm_num)
  have h0s : symmClampHalf 0 = 1 :=
    Subtype.ext (by simp [symmClampHalf_eq le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  have h0c : clampHalf 0 = 0 :=
    Subtype.ext (by simp [clampHalf_eq le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  have hu : (sectorCoord j 0 0).1 = 0 ∨ (sectorCoord j 0 0).1 = 1 := by
    rcases hm with h | h | h | h <;> simp [sectorCoord, h, h0s, h0c]
  have hv : (sectorCoord j 0 0).2 = 0 ∨ (sectorCoord j 0 0).2 = 1 := by
    rcases hm with h | h | h | h <;> simp [sectorCoord, h, h0s, h0c]
  rw [quadrantVertex_eq_of_corner O hconn _ hu hv, hq.2.2]

private lemma sectorSquareMap_boundary_eq (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    (j : ℕ) (c : ℝ) :
    O.squareMap hconn (sectorSquare O s₀ j) (sectorCoord j 0 c) =
      O.squareMap hconn (sectorSquare O s₀ (j + 1)) (sectorCoord (j + 1) c 0) := by
  have he1 : symmClampHalf 0 = 1 :=
    Subtype.ext (by simp [symmClampHalf_eq le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  have he2 : clampHalf 0 = 0 :=
    Subtype.ext (by simp [clampHalf_eq le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · simp only [sectorSquare, sectorCoord, h, show (j + 1) % 4 = 1 by omega,
      show (j + 1) / 4 = j / 4 by omega, he1, he2, O.squareMap_one_right]
  · simp only [sectorSquare, sectorCoord, h, show (j + 1) % 4 = 2 by omega,
      show (j + 1) / 4 = j / 4 by omega, he1, he2, O.squareMap_top]
  · simp only [sectorSquare, sectorCoord, h, show (j + 1) % 4 = 3 by omega,
      show (j + 1) / 4 = j / 4 by omega, he1, he2, O.squareMap_one_right]
    exact congrArg (fun s' ↦ O.squareMap hconn s' (0, clampHalf c))
      (Equiv.apply_symm_apply O.σa _).symm
  · simp only [sectorSquare, sectorCoord, h, show (j + 1) % 4 = 0 by omega,
      show (j + 1) / 4 = j / 4 + 1 by omega, he1, he2, O.squareMap_top]
    rw [pow_succ', Equiv.Perm.mul_apply, cornerPerm_inv_apply]
    exact congrArg (fun s' ↦ O.squareMap hconn s' (symmClampHalf c, 0))
      (Equiv.apply_symm_apply O.σb _).symm

private lemma sectorSquareMap_period_eq (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    (e : ℕ) (he : (O.cornerPerm⁻¹ ^ e) s₀ = s₀) (a b : ℝ) :
    O.squareMap hconn (sectorSquare O s₀ (4 * e)) (sectorCoord (4 * e) a b) =
      O.squareMap hconn (sectorSquare O s₀ 0) (sectorCoord 0 a b) := by
  simp only [sectorSquare, sectorCoord, Nat.mul_div_right e (m := 4) (by decide),
    Nat.mul_mod_right, Nat.zero_div, Nat.zero_mod, pow_zero, Equiv.Perm.one_apply, he]

private def closedStarRaw (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    (e : ℕ) (ru : I × I) : O.Surface hconn :=
  let j := if (ru.2 : ℝ) = 1 then 4 * e - 1 else Nat.floor ((4 * e : ℝ) * ru.2)
  let t := (4 * e : ℝ) * ru.2 - j
  O.squareMap hconn (sectorSquare O s₀ j)
    (sectorCoord j ((ru.1 : ℝ) * min (1 / 2) (1 - t)) ((ru.1 : ℝ) * min (1 / 2) t))

private lemma closedStarRaw_eq_of_strip (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    {e : ℕ} (he : 0 < e) {j : ℕ} (hj : j < 4 * e) (ru : I × I)
    (hlo : (j : ℝ) ≤ (4 * e : ℝ) * ru.2) (hhi : (4 * e : ℝ) * ru.2 ≤ j + 1) :
    closedStarRaw O hconn s₀ e ru =
      O.squareMap hconn (sectorSquare O s₀ j)
        (sectorCoord j ((ru.1 : ℝ) * min (1 / 2) (1 - ((4 * e : ℝ) * ru.2 - j)))
          ((ru.1 : ℝ) * min (1 / 2) ((4 * e : ℝ) * ru.2 - j))) := by
  have hnpos : (0 : ℝ) < 4 * e := by positivity
  rcases eq_or_lt_of_le hhi with heq | hlt
  · have ht1 : (4 * e : ℝ) * ru.2 - j = 1 := by linarith
    have hc0 : (ru.1 : ℝ) * min (1 / 2) (1 - ((4 * e : ℝ) * ru.2 - j)) = 0 := by rw [ht1]; simp
    have hca : (ru.1 : ℝ) * min (1 / 2) ((4 * e : ℝ) * ru.2 - j) = (ru.1 : ℝ) * (1 / 2) := by
      rw [ht1, min_eq_left (by norm_num)]
    rw [hc0, hca, sectorSquareMap_boundary_eq O hconn s₀ j]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hjlt | hj_eq
    · have hu1 : (ru.2 : ℝ) ≠ 1 := fun h ↦ by
        rw [h, mul_one] at heq
        have hlt_real : ((j + 1 : ℕ) : ℝ) < (4 * e : ℕ) := by exact_mod_cast hjlt
        push_cast at hlt_real; linarith
      have hfl : Nat.floor ((4 * e : ℝ) * ru.2) = j + 1 := by
        rw [heq]; exact_mod_cast Nat.floor_natCast (j + 1)
      have hsub0 : (4 * (e : ℝ)) * ru.2 - ((j + 1 : ℕ) : ℝ) = 0 := by
        rw [heq]; push_cast; ring
      dsimp only [closedStarRaw]
      split_ifs with h
      · exact absurd h hu1
      · rw [hfl, hsub0]
        simp only [sub_zero, min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1),
          min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero]
    · have hu1 : (ru.2 : ℝ) = 1 := mul_left_cancel₀ hnpos.ne'
        (by linarith [show (j : ℝ) + 1 = 4 * e by exact_mod_cast hj_eq])
      dsimp only [closedStarRaw]
      simp only [hu1, ↓reduceIte, show 4 * e - 1 = j by omega, mul_one]
      have hsub : 4 * (e : ℝ) - j = 1 := by
        have h4 : (4 * (e : ℝ)) = j + 1 := by exact_mod_cast hj_eq.symm
        linarith
      rw [hsub]
      simp only [sub_self, min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero,
        min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      exact sectorSquareMap_boundary_eq O hconn s₀ j _
  · have hu1 : (ru.2 : ℝ) ≠ 1 := fun h ↦ by
      rw [h, mul_one] at hlt
      have : (j : ℝ) + 1 ≤ 4 * e := by exact_mod_cast hj
      linarith
    have hfl : Nat.floor ((4 * e : ℝ) * ru.2) = j :=
      (Nat.floor_eq_iff (mul_nonneg hnpos.le ru.2.2.1)).mpr ⟨hlo, hlt⟩
    dsimp only [closedStarRaw]; simp only [hu1, ↓reduceIte, hfl]

private lemma continuous_closedStarRaw (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    {e : ℕ} (he : 0 < e) : Continuous (closedStarRaw O hconn s₀ e) := by
  let strip : ℕ → Set (I × I) := fun j ↦
    {ru | (j : ℝ) ≤ (4 * e : ℝ) * ru.2 ∧ (4 * e : ℝ) * ru.2 ≤ j + 1}
  have hclosed : ∀ j, IsClosed (strip j) := fun j ↦
    (isClosed_le continuous_const (continuous_const.mul
      (continuous_subtype_val.comp continuous_snd))).inter
      (isClosed_le (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
        continuous_const)
  have hind : ∀ m ≤ 4 * e, ContinuousOn (closedStarRaw O hconn s₀ e)
      (⋃ j ∈ Finset.range m, strip j) := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hrew : (⋃ j ∈ Finset.range (m + 1), strip j) =
          (⋃ j ∈ Finset.range m, strip j) ∪ strip m := by
        ext p; simp only [mem_iUnion, Finset.mem_range, mem_union, Nat.lt_succ_iff_lt_or_eq]
        exact ⟨fun ⟨k, hk, hp⟩ ↦ hk.elim (fun h ↦ Or.inl ⟨k, h, hp⟩) (fun h ↦ Or.inr (h ▸ hp)),
          fun h ↦ h.elim (fun ⟨k, hk, hp⟩ ↦ ⟨k, Or.inl hk, hp⟩) (fun hp ↦ ⟨m, Or.inr rfl, hp⟩)⟩
      rw [hrew]
      have hcoord_cont : Continuous fun ru : I × I ↦
          sectorCoord m ((ru.1 : ℝ) * min (1 / 2) (1 - ((4 * e : ℝ) * ru.2 - m)))
            ((ru.1 : ℝ) * min (1 / 2) ((4 * e : ℝ) * ru.2 - m)) :=
        (continuous_sectorCoord m).comp
          (((continuous_subtype_val.comp continuous_fst).mul
            (continuous_const.min (continuous_const.sub
              ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
                continuous_const)))).prodMk
            ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_const.min ((continuous_const.mul
                (continuous_subtype_val.comp continuous_snd)).sub continuous_const))))
      have hf_cont : Continuous fun ru : I × I ↦
          O.squareMap hconn (sectorSquare O s₀ m)
            (sectorCoord m ((ru.1 : ℝ) * min (1 / 2) (1 - ((4 * e : ℝ) * ru.2 - m)))
              ((ru.1 : ℝ) * min (1 / 2) ((4 * e : ℝ) * ru.2 - m))) :=
        (O.squareMap hconn (sectorSquare O s₀ m)).continuous.comp hcoord_cont
      exact (ih (Nat.le_of_succ_le hm)).union_of_isClosed
        (hf_cont.continuousOn.congr fun ru hru ↦
          closedStarRaw_eq_of_strip O hconn s₀ he hm ru hru.1 hru.2)
        (isClosed_biUnion_finset fun _ _ ↦ hclosed _) (hclosed m)
  have huniv : (⋃ j ∈ Finset.range (4 * e), strip j) = Set.univ := by
    ext ⟨r, u⟩; simp only [mem_iUnion, Finset.mem_range, mem_univ, iff_true]
    rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
    · refine ⟨4 * e - 1, Nat.sub_lt (by omega) one_pos, ?_⟩
      have hcast : ((4 * e - 1 : ℕ) : ℝ) = 4 * e - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      exact ⟨by simp [hu1, hcast], by simp [hu1, hcast]⟩
    · have h4e : (4 * (e : ℝ)) * u < ((4 * e : ℕ) : ℝ) := by
        push_cast; nlinarith [show (0 : ℝ) < e from Nat.cast_pos.mpr he]
      exact ⟨Nat.floor ((4 * e : ℝ) * u),
        (Nat.floor_lt (mul_nonneg (by positivity) u.2.1)).mpr h4e,
        Nat.floor_le (mul_nonneg (by positivity) u.2.1), (Nat.lt_floor_add_one _).le⟩
  exact continuousOn_univ.mp (huniv ▸ hind (4 * e) le_rfl)

private lemma closedStarRaw_wellDefined (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    {e : ℕ} (he : 0 < e) (hper : (O.cornerPerm⁻¹ ^ e) s₀ = s₀) {a b : I × I}
    (heq : TopologicalSpace.diskPolarMap a = TopologicalSpace.diskPolarMap b) :
    closedStarRaw O hconn s₀ e a = closedStarRaw O hconn s₀ e b := by
  have h01 : ∀ r : I, closedStarRaw O hconn s₀ e (r, 0) = closedStarRaw O hconn s₀ e (r, 1) := by
    intro r
    rw [closedStarRaw_eq_of_strip O hconn s₀ he (by omega : 0 < 4 * e) (r, 0)
        (by norm_num) (by norm_num),
      closedStarRaw_eq_of_strip O hconn s₀ he (by omega : 4 * e - 1 < 4 * e) (r, 1)
        (by rw [Nat.cast_sub (by omega)]; simp) (by rw [Nat.cast_sub (by omega)]; simp)]
    have h4e : 4 * e - 1 + 1 = 4 * e := by omega
    have hsub : ((4 * e - 1 : ℕ) : ℝ) = 4 * (e : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero,
      Nat.cast_zero, sub_zero, mul_one, min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2),
      min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), hsub,
      show (4 * (e : ℝ)) - (4 * e - 1) = 1 by ring]
    rw [sub_self, min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero]
    rw [sectorSquareMap_boundary_eq O hconn s₀ (4 * e - 1), h4e,
      sectorSquareMap_period_eq O hconn s₀ e hper]
  rw [TopologicalSpace.diskPolarMap_eq_iff] at heq
  rcases heq with ⟨ha0, hb0⟩ | ⟨hr, hu | ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩⟩
  · have h0 : ∀ x : I × I, x.1 = 0 →
        closedStarRaw O hconn s₀ e x = O.surfaceVertexPoint hconn (O.vertexMk s₀) := fun x hx ↦ by
      simp [closedStarRaw, hx, sectorSquareMap_zero_eq]
    rw [h0 a ha0, h0 b hb0]
  · exact congrArg _ (Prod.ext hr hu)
  · rw [show a = (a.1, 0) from Prod.ext rfl ha0, show b = (a.1, 1) from Prod.ext hr.symm hb1, h01]
  · rw [show a = (a.1, 1) from Prod.ext rfl ha1, show b = (a.1, 0) from Prod.ext hr.symm hb0, h01]

private def closedStarMap (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq) {e : ℕ}
    (he : 0 < e) (hper : (O.cornerPerm⁻¹ ^ e) s₀ = s₀) :
    C(Metric.closedBall (0 : ℂ) 1, O.Surface hconn) where
  toFun z := closedStarRaw O hconn s₀ e
    (Classical.choose (TopologicalSpace.diskPolarMap_surjective z))
  continuous_toFun := by
    rw [TopologicalSpace.diskPolarMap_isQuotientMap.continuous_iff]
    refine (continuous_closedStarRaw O hconn s₀ he).congr fun ru ↦ ?_
    exact (closedStarRaw_wellDefined O hconn s₀ he hper
      (Classical.choose_spec (TopologicalSpace.diskPolarMap_surjective
        (TopologicalSpace.diskPolarMap ru)))).symm

private lemma closedStarMap_diskPolarMap (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    {e : ℕ} (he : 0 < e) (hper : (O.cornerPerm⁻¹ ^ e) s₀ = s₀) (ru : I × I) :
    closedStarMap O hconn s₀ he hper (TopologicalSpace.diskPolarMap ru) =
      closedStarRaw O hconn s₀ e ru :=
  closedStarRaw_wellDefined O hconn s₀ he hper
    (Classical.choose_spec (TopologicalSpace.diskPolarMap_surjective
      (TopologicalSpace.diskPolarMap ru)))

private lemma norm_diskPolarMap (ru : I × I) :
    ‖(TopologicalSpace.diskPolarMap ru).1‖ = (ru.1 : ℝ) := by
  rw [TopologicalSpace.diskPolarMap_val, norm_smul, Real.norm_of_nonneg ru.1.2.1,
    TopologicalSpace.norm_exp_two_pi_I_mul, mul_one]

private lemma closedStarMap_mem_vertexOpenDisc (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    {e : ℕ} (he : 0 < e) (hper : (O.cornerPerm⁻¹ ^ e) s₀ = s₀) (z : Metric.ball (0 : ℂ) 1) :
    closedStarMap O hconn s₀ he hper ⟨z.1, Metric.ball_subset_closedBall z.2⟩ ∈
      O.vertexOpenDisc hconn (O.vertexMk s₀) := by
  obtain ⟨⟨r, w⟩, hzw⟩ := TopologicalSpace.diskPolarMap_surjective
    ⟨z.1, Metric.ball_subset_closedBall z.2⟩
  have hr : (r : ℝ) < 1 := by
    have := congrArg (fun p : Metric.closedBall (0 : ℂ) 1 ↦ ‖p.1‖) hzw
    rw [norm_diskPolarMap, ← dist_zero_right z.1] at this; exact this ▸ Metric.mem_ball.mp z.2
  rw [← hzw, closedStarMap_diskPolarMap]
  let j := if (w : ℝ) = 1 then 4 * e - 1 else Nat.floor ((4 * e : ℝ) * w)
  let t := (4 * e : ℝ) * w - j
  have ht0 : 0 ≤ t := by
    dsimp only [t, j]; split_ifs with hw
    · rw [hw, mul_one, Nat.cast_sub (by omega : 1 ≤ 4 * e)]; push_cast; norm_num
    · exact sub_nonneg.mpr (Nat.floor_le (mul_nonneg (by positivity) w.2.1))
  have ht1 : t ≤ 1 := by
    dsimp only [t, j]; split_ifs with hw
    · rw [hw, mul_one, Nat.cast_sub (by omega : 1 ≤ 4 * e)]; push_cast; norm_num
    · exact (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le
  change O.squareMap hconn (sectorSquare O s₀ j) (sectorCoord j _ _) ∈ _
  rw [O.mem_vertexOpenDisc_iff_squareMap]
  exact (quadrantVertex_eq_iff O _ _ _ _).mp (sectorCoord_mem_quadrantVertex O s₀ j
    (mul_nonneg r.2.1 (le_min (by norm_num) (by linarith)))
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) r.2.1).trans_lt (by linarith))
    (mul_nonneg r.2.1 (le_min (by norm_num) ht0))
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) r.2.1).trans_lt (by linarith)))

private lemma closedStarMap_sphere_notMem (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    {e : ℕ} (he : 0 < e) (hper : (O.cornerPerm⁻¹ ^ e) s₀ = s₀) (z : Metric.closedBall (0 : ℂ) 1)
    (hz : ‖z.1‖ = 1) :
    closedStarMap O hconn s₀ he hper z ∉ O.vertexOpenDisc hconn (O.vertexMk s₀) := by
  obtain ⟨⟨r, w⟩, hzw⟩ := TopologicalSpace.diskPolarMap_surjective z
  have hr1 : (r : ℝ) = 1 := by
    have := congrArg (fun p : Metric.closedBall (0 : ℂ) 1 ↦ ‖p.1‖) hzw
    rwa [norm_diskPolarMap, hz] at this
  rw [← hzw, closedStarMap_diskPolarMap]
  intro hmem
  have hnot : closedStarRaw O hconn s₀ e (r, w) ∈ O.coreSkeleton hconn := by
    dsimp only [closedStarRaw]; rw [O.mem_coreSkeleton_iff_squareMap, hr1, one_mul, one_mul]
    set j := if (w : ℝ) = 1 then 4 * e - 1 else Nat.floor ((4 * e : ℝ) * w)
    set t := (4 * e : ℝ) * w - j
    have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases le_total t (1 / 2) with ht | ht
    · have ha : min (1 / 2) (1 - t) = 1 / 2 := min_eq_left (by linarith)
      have hs := symmClampHalf_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
      have hc := clampHalf_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
      rcases hm with h | h | h | h
      · left; simp only [sectorCoord, h, ha, hs]; norm_num
      · right; simp only [sectorCoord, h, ha, hs]; norm_num
      · left; simp only [sectorCoord, h, ha, hc]
      · right; simp only [sectorCoord, h, ha, hc]
    · have hb : min (1 / 2) t = 1 / 2 := min_eq_left ht
      have hs := symmClampHalf_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
      have hc := clampHalf_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
      rcases hm with h | h | h | h
      · right; simp only [sectorCoord, h, hb, hs]; norm_num
      · left; simp only [sectorCoord, h, hb, hc]
      · right; simp only [sectorCoord, h, hb, hc]
      · left; simp only [sectorCoord, h, hb, hs]; norm_num
  have hdisj : closedStarRaw O hconn s₀ e (r, w) ∉ O.coreSkeleton hconn := by
    change _ ∈ (O.coreSkeleton hconn)ᶜ
    rw [← O.iUnion_vertexOpenDisc_eq_compl hconn, mem_iUnion]; exact ⟨O.vertexMk s₀, hmem⟩
  exact hdisj hnot

private lemma min_half_sub_eq {t : ℝ} : min (1 / 2) t - min (1 / 2) (1 - t) = t - 1 / 2 := by
  rcases le_total t (1 / 2) with ht | ht
  · rw [min_eq_right ht, min_eq_left (by linarith)]
  · rw [min_eq_left ht, min_eq_right (by linarith)]; ring

private lemma max_min_half_eq {t : ℝ} : max (min (1 / 2) (1 - t)) (min (1 / 2) t) = 1 / 2 := by
  rcases le_total t (1 / 2) with ht | ht
  · rw [min_eq_left (by linarith : 1 / 2 ≤ 1 - t), min_eq_right ht, max_eq_left ht]
  · rw [min_eq_right (by linarith : 1 - t ≤ 1 / 2), min_eq_left ht, max_eq_right (by linarith)]

private lemma sectorCoord_not_corner (j : ℕ) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1 / 2) (hb0 : 0 ≤ b) (hb1 : b < 1 / 2) :
    ¬ (((sectorCoord j a b).1 = 0 ∨ (sectorCoord j a b).1 = 1) ∧
       ((sectorCoord j a b).2 = 0 ∨ (sectorCoord j a b).2 = 1)) := by
  rintro ⟨h1, h2⟩
  have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [sectorCoord, h, clampHalf_eq ha0.le ha1.le, clampHalf_eq hb0 hb1.le,
      symmClampHalf_eq ha0.le ha1.le, symmClampHalf_eq hb0 hb1.le, Subtype.ext_iff] at h1 h2 <;>
    linarith

private lemma sectorCoord_bd_u (j : ℕ) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (hb0 : 0 ≤ b) (hb1 : b < 1 / 2) (hu : (sectorCoord j a b).1 = 0 ∨ (sectorCoord j a b).1 = 1) :
    b = 0 ∧ ((j % 4 = 1 ∧ (sectorCoord j a b).1 = 0 ∧ ((sectorCoord j a b).2 : ℝ) = 1 - a ∧
        1 / 2 < ((sectorCoord j a b).2 : ℝ)) ∨
      (j % 4 = 3 ∧ (sectorCoord j a b).1 = 1 ∧ ((sectorCoord j a b).2 : ℝ) = a ∧
        ((sectorCoord j a b).2 : ℝ) < 1 / 2)) := by
  have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> rcases hu with h0 | h0
  all_goals simp only [sectorCoord, h, clampHalf_eq ha0.le ha1.le, clampHalf_eq hb0 hb1.le,
    symmClampHalf_eq ha0.le ha1.le, symmClampHalf_eq hb0 hb1.le, Subtype.ext_iff,
    Set.Icc.coe_zero, Set.Icc.coe_one] at h0
  all_goals try linarith
  · refine ⟨by linarith, Or.inl ⟨h, Subtype.ext ?_, ?_, ?_⟩⟩
    · simp [sectorCoord, h, h0, clampHalf_eq le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Set.Icc.coe_zero]
    · simp [sectorCoord, h, symmClampHalf_eq ha0.le ha1.le]
    · simp only [sectorCoord, h, symmClampHalf_eq ha0.le ha1.le]; linarith
  · refine ⟨by linarith, Or.inr ⟨h, Subtype.ext ?_, ?_, ?_⟩⟩
    · have hb0' : b = 0 := by linarith
      simp [sectorCoord, h, hb0', symmClampHalf_eq le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Set.Icc.coe_one]
    · simp [sectorCoord, h, clampHalf_eq ha0.le ha1.le]
    · simp only [sectorCoord, h, clampHalf_eq ha0.le ha1.le]; exact ha1

private lemma sectorCoord_bd_v (j : ℕ) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (hb0 : 0 ≤ b) (hb1 : b < 1 / 2) (hv : (sectorCoord j a b).2 = 0 ∨ (sectorCoord j a b).2 = 1) :
    b = 0 ∧ ((j % 4 = 0 ∧ (sectorCoord j a b).2 = 1 ∧ ((sectorCoord j a b).1 : ℝ) = 1 - a ∧
        1 / 2 < ((sectorCoord j a b).1 : ℝ)) ∨
      (j % 4 = 2 ∧ (sectorCoord j a b).2 = 0 ∧ ((sectorCoord j a b).1 : ℝ) = a ∧
        ((sectorCoord j a b).1 : ℝ) < 1 / 2)) := by
  have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> rcases hv with h0 | h0
  all_goals simp only [sectorCoord, h, clampHalf_eq ha0.le ha1.le, clampHalf_eq hb0 hb1.le,
    symmClampHalf_eq ha0.le ha1.le, symmClampHalf_eq hb0 hb1.le, Subtype.ext_iff,
    Set.Icc.coe_zero, Set.Icc.coe_one] at h0
  all_goals try linarith
  · refine ⟨by linarith, Or.inl ⟨h, Subtype.ext ?_, ?_, ?_⟩⟩
    · have hb0' : b = 0 := by linarith
      simp [sectorCoord, h, hb0', symmClampHalf_eq le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Set.Icc.coe_one]
    · simp [sectorCoord, h, symmClampHalf_eq ha0.le ha1.le]
    · simp only [sectorCoord, h, symmClampHalf_eq ha0.le ha1.le]; linarith
  · refine ⟨by linarith, Or.inr ⟨h, Subtype.ext ?_, ?_, ?_⟩⟩
    · simp [sectorCoord, h, h0, clampHalf_eq le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Set.Icc.coe_zero]
    · simp [sectorCoord, h, clampHalf_eq ha0.le ha1.le]
    · simp only [sectorCoord, h, clampHalf_eq ha0.le ha1.le]; exact ha1

private lemma sectorCoord_squareMap_eq_imp (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    {e : ℕ} (he : e = Function.minimalPeriod (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < 4 * e) (hj₂ : j₂ < 4 * e) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁ ∧ a₁ < 1 / 2) (hb₁ : 0 ≤ b₁ ∧ b₁ < 1 / 2)
    (ha₂ : 0 < a₂ ∧ a₂ < 1 / 2) (hb₂ : 0 ≤ b₂ ∧ b₂ < 1 / 2)
    (hsqeq : O.squareMap hconn (sectorSquare O s₀ j₁) (sectorCoord j₁ a₁ b₁) =
      O.squareMap hconn (sectorSquare O s₀ j₂) (sectorCoord j₂ a₂ b₂)) :
    j₁ = j₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have h01 : (0 : I) ≠ 1 := by simp
  rcases squareMap_eq_cases O hconn hsqeq with
    ⟨_, _, _, _, hsq, hu, hv⟩ | ⟨hu1, _, _, hu2, hv, hs⟩ |
    ⟨_, _, hv1, hu, hv2, hs⟩ | ⟨hu1, hv1, _⟩
  · have hu' := congrArg Subtype.val hu; have hv' := congrArg Subtype.val hv
    have hm₁ : j₁ % 4 = 0 ∨ j₁ % 4 = 1 ∨ j₁ % 4 = 2 ∨ j₁ % 4 = 3 := by omega
    have hm₂ : j₂ % 4 = 0 ∨ j₂ % 4 = 1 ∨ j₂ % 4 = 2 ∨ j₂ % 4 = 3 := by omega
    have hmod : j₁ % 4 = j₂ % 4 := by
      rcases hm₁ with h₁ | h₁ | h₁ | h₁ <;> rcases hm₂ with h₂ | h₂ | h₂ | h₂ <;>
        simp only [h₁, h₂, clampHalf_eq ha₁.1.le ha₁.2.le,
          clampHalf_eq hb₁.1 hb₁.2.le, clampHalf_eq ha₂.1.le ha₂.2.le,
          clampHalf_eq hb₂.1 hb₂.2.le, symmClampHalf_eq ha₁.1.le ha₁.2.le,
          symmClampHalf_eq hb₁.1 hb₁.2.le, symmClampHalf_eq ha₂.1.le ha₂.2.le,
          symmClampHalf_eq hb₂.1 hb₂.2.le] at hu' hv' <;> first | exact h₁.trans h₂.symm | linarith
    have hk : j₁ / 4 = j₂ / 4 := by
      refine nat_pow_eq_of_lt_minimalPeriod (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀
        (he ▸ by omega) (he ▸ by omega) ?_
      rcases hm₁ with h₁ | h₁ | h₁ | h₁ <;> simp only [sectorSquare, h₁, hmod ▸ h₁] at hsq
      · exact hsq
      · exact O.σa.injective hsq
      · exact O.σa.injective (O.σb.injective hsq)
      · exact O.σa.injective (O.σb.injective (O.σa⁻¹.injective hsq))
    have hj : j₁ = j₂ := by omega
    subst hj
    rcases hm₁ with h₁ | h₁ | h₁ | h₁ <;>
      simp only [h₁, clampHalf_eq ha₁.1.le ha₁.2.le, clampHalf_eq hb₁.1 hb₁.2.le,
        clampHalf_eq ha₂.1.le ha₂.2.le, clampHalf_eq hb₂.1 hb₂.2.le,
        symmClampHalf_eq ha₁.1.le ha₁.2.le, symmClampHalf_eq hb₁.1 hb₁.2.le,
        symmClampHalf_eq ha₂.1.le ha₂.2.le, symmClampHalf_eq hb₂.1 hb₂.2.le] at hu' hv'
    all_goals exact ⟨rfl, by linarith, by linarith⟩
  · obtain ⟨hb₁z, hc₁⟩ := sectorCoord_bd_u j₁ ha₁.1 ha₁.2 hb₁.1 hb₁.2 hu1
    obtain ⟨hb₂z, hc₂⟩ := sectorCoord_bd_u j₂ ha₂.1 ha₂.2 hb₂.1 hb₂.2 hu2
    have hv' := congrArg Subtype.val hv
    dsimp only [sectorCoord] at hc₁ hc₂ hs hv'
    rcases hc₁ with ⟨h₁, u1_0, ev₁, hlt₁⟩ | ⟨h₁, u1_1, ev₁, hlt₁⟩ <;>
      rcases hc₂ with ⟨h₂, u2_0, ev₂, hlt₂⟩ | ⟨h₂, u2_1, ev₂, hlt₂⟩
    · have hk : j₁ / 4 = j₂ / 4 := nat_pow_eq_of_lt_minimalPeriod
        (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀ (he ▸ by omega) (he ▸ by omega) (by
          rw [u1_0, u2_0] at hs
          simp only [sectorSquare, h₁, h₂, h01, ↓reduceIte] at hs
          exact O.σa.injective hs)
      rw [ev₁, ev₂] at hv'; exact ⟨by omega, by linarith, hb₁z.trans hb₂z.symm⟩
    · rw [hv'] at hlt₁; linarith
    · rw [hv'] at hlt₁; linarith
    · have hk : j₁ / 4 = j₂ / 4 := nat_pow_eq_of_lt_minimalPeriod
        (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀ (he ▸ by omega) (he ▸ by omega) (by
          rw [u1_1, u2_1] at hs
          simp only [sectorSquare, h₁, h₂, ↓reduceIte] at hs
          change O.σa (O.σa.symm (O.σb (O.σa _))) = O.σa (O.σa.symm (O.σb (O.σa _))) at hs
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hs
          exact O.σa.injective (O.σb.injective hs))
      rw [ev₁, ev₂] at hv'; exact ⟨by omega, by linarith, hb₁z.trans hb₂z.symm⟩
  · obtain ⟨hb₁z, hc₁⟩ := sectorCoord_bd_v j₁ ha₁.1 ha₁.2 hb₁.1 hb₁.2 hv1
    obtain ⟨hb₂z, hc₂⟩ := sectorCoord_bd_v j₂ ha₂.1 ha₂.2 hb₂.1 hb₂.2 hv2
    have hu' := congrArg Subtype.val hu
    dsimp only [sectorCoord] at hc₁ hc₂ hs hu'
    rcases hc₁ with ⟨h₁, v1_1, eu₁, hlt₁⟩ | ⟨h₁, v1_0, eu₁, hlt₁⟩ <;>
      rcases hc₂ with ⟨h₂, v2_1, eu₂, hlt₂⟩ | ⟨h₂, v2_0, eu₂, hlt₂⟩
    · have hk : j₁ / 4 = j₂ / 4 := nat_pow_eq_of_lt_minimalPeriod
        (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀ (he ▸ by omega) (he ▸ by omega) (by
          rw [v1_1, v2_1] at hs; simp only [sectorSquare, h₁, h₂, ↓reduceIte] at hs
          exact O.σb.injective hs)
      rw [eu₁, eu₂] at hu'; exact ⟨by omega, by linarith, hb₁z.trans hb₂z.symm⟩
    · rw [hu'] at hlt₁; linarith
    · rw [hu'] at hlt₁; linarith
    · have hk : j₁ / 4 = j₂ / 4 := nat_pow_eq_of_lt_minimalPeriod
        (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀ (he ▸ by omega) (he ▸ by omega) (by
          rw [v1_0, v2_0] at hs; simp only [sectorSquare, h₁, h₂, h01, ↓reduceIte] at hs
          exact O.σa.injective (O.σb.injective hs))
      rw [eu₁, eu₂] at hu'; exact ⟨by omega, by linarith, hb₁z.trans hb₂z.symm⟩
  · exact absurd ⟨hu1, hv1⟩ (sectorCoord_not_corner j₁ ha₁.1 ha₁.2 hb₁.1 hb₁.2)

private lemma closedStarMap_injOn_ball (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    {e : ℕ} (he : e = Function.minimalPeriod (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀)
    (he_pos : 0 < e) (hper : (O.cornerPerm⁻¹ ^ e) s₀ = s₀) :
    ∀ z₁ z₂ : Metric.ball (0 : ℂ) 1,
      closedStarMap O hconn s₀ he_pos hper ⟨z₁.1, Metric.ball_subset_closedBall z₁.2⟩ =
        closedStarMap O hconn s₀ he_pos hper ⟨z₂.1, Metric.ball_subset_closedBall z₂.2⟩ →
      z₁ = z₂ := by
  intro z₁ z₂ hz
  have rep : ∀ z : Metric.ball (0 : ℂ) 1, ∃ (r w : I), (r : ℝ) < 1 ∧ (w : ℝ) < 1 ∧
      TopologicalSpace.diskPolarMap (r, w) = ⟨z.1, Metric.ball_subset_closedBall z.2⟩ := fun z ↦ by
    obtain ⟨⟨r, w⟩, hzw⟩ := TopologicalSpace.diskPolarMap_surjective
      ⟨z.1, Metric.ball_subset_closedBall z.2⟩
    have hr : (r : ℝ) < 1 := by
      have := congrArg (fun p : Metric.closedBall (0 : ℂ) 1 ↦ ‖p.1‖) hzw
      rw [norm_diskPolarMap, ← dist_zero_right z.1] at this; exact this ▸ Metric.mem_ball.mp z.2
    rcases eq_or_lt_of_le w.2.2 with hw1 | hw1
    · refine ⟨r, 0, hr, by norm_num, ?_⟩
      rw [← hzw, TopologicalSpace.diskPolarMap_eq_iff]
      exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, Subtype.ext hw1⟩)⟩
    · exact ⟨r, w, hr, hw1, hzw⟩
  obtain ⟨r₁, w₁, hr₁, hw₁, hz₁⟩ := rep z₁
  obtain ⟨r₂, w₂, hr₂, hw₂, hz₂⟩ := rep z₂
  have hraw : closedStarRaw O hconn s₀ e (r₁, w₁) = closedStarRaw O hconn s₀ e (r₂, w₂) := by
    rw [← closedStarMap_diskPolarMap O hconn s₀ he_pos hper, hz₁,
      ← closedStarMap_diskPolarMap O hconn s₀ he_pos hper, hz₂]; exact hz
  suffices hpol : TopologicalSpace.diskPolarMap (r₁, w₁) = TopologicalSpace.diskPolarMap (r₂, w₂) by
    exact Subtype.ext (congrArg (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ)
      (hz₁.symm.trans (hpol.trans hz₂)))
  have hstrip : ∀ r w : I, (r : ℝ) < 1 → (w : ℝ) < 1 →
      let j := Nat.floor ((4 * e : ℝ) * w)
      let t := (4 * e : ℝ) * w - j
      j < 4 * e ∧ 0 ≤ t ∧ t < 1 ∧ closedStarRaw O hconn s₀ e (r, w) =
        O.squareMap hconn (sectorSquare O s₀ j)
          (sectorCoord j ((r : ℝ) * min (1 / 2) (1 - t)) ((r : ℝ) * min (1 / 2) t)) :=
    fun r w _ hw ↦ by
      have hnpos : (0 : ℝ) < 4 * e := by positivity
      have hlt : (4 * (e : ℝ)) * w < ((4 * e : ℕ) : ℝ) := by push_cast; nlinarith
      exact ⟨(Nat.floor_lt (mul_nonneg hnpos.le w.2.1)).mpr hlt,
        sub_nonneg.mpr (Nat.floor_le (mul_nonneg hnpos.le w.2.1)),
        sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _),
        closedStarRaw_eq_of_strip O hconn s₀ he_pos
          ((Nat.floor_lt (mul_nonneg hnpos.le w.2.1)).mpr hlt) (r, w)
          (Nat.floor_le (mul_nonneg hnpos.le w.2.1)) (Nat.lt_floor_add_one _).le⟩
  obtain ⟨hj₁, ht₁0, ht₁1, heq₁⟩ := hstrip r₁ w₁ hr₁ hw₁
  obtain ⟨hj₂, ht₂0, ht₂1, heq₂⟩ := hstrip r₂ w₂ hr₂ hw₂
  set j₁ := Nat.floor ((4 * e : ℝ) * w₁); set t₁ := (4 * e : ℝ) * w₁ - j₁
  set j₂ := Nat.floor ((4 * e : ℝ) * w₂); set t₂ := (4 * e : ℝ) * w₂ - j₂
  set a₁ := (r₁ : ℝ) * min (1 / 2) (1 - t₁); set b₁ := (r₁ : ℝ) * min (1 / 2) t₁
  set a₂ := (r₂ : ℝ) * min (1 / 2) (1 - t₂); set b₂ := (r₂ : ℝ) * min (1 / 2) t₂
  have hsqeq := heq₁.symm.trans (hraw.trans heq₂)
  have h0_eq : ∀ r w : I, (r : ℝ) = 0 →
      closedStarRaw O hconn s₀ e (r, w) = O.surfaceVertexPoint hconn (O.vertexMk s₀) := by
    intro r w hr0; simp [closedStarRaw, hr0, sectorSquareMap_zero_eq]
  by_cases hr₁0 : (r₁ : ℝ) = 0 <;> by_cases hr₂0 : (r₂ : ℝ) = 0
  · exact (TopologicalSpace.diskPolarMap_eq_iff _ _).mpr
      (Or.inl ⟨Subtype.ext hr₁0, Subtype.ext hr₂0⟩)
  · exfalso; have hpos₂ : 0 < (r₂ : ℝ) := lt_of_le_of_ne r₂.2.1 (Ne.symm hr₂0)
    have hpt : O.squareMap hconn (sectorSquare O s₀ j₂) (sectorCoord j₂ a₂ b₂) =
        O.surfaceVertexPoint hconn (O.vertexMk s₀) :=
      heq₂.symm.trans (hraw.symm.trans (h0_eq r₁ w₁ hr₁0))
    exact sectorCoord_not_corner j₂ (mul_pos hpos₂ (lt_min (by norm_num) (by linarith)))
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) r₂.2.1).trans_lt (by linarith))
      (mul_nonneg r₂.2.1 (le_min (by norm_num) ht₂0))
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) r₂.2.1).trans_lt (by linarith))
      (squareMap_eq_surfaceVertexPoint_imp O hconn _ _ _ _ hpt)
  · exfalso; have hpos₁ : 0 < (r₁ : ℝ) := lt_of_le_of_ne r₁.2.1 (Ne.symm hr₁0)
    have hpt : O.squareMap hconn (sectorSquare O s₀ j₁) (sectorCoord j₁ a₁ b₁) =
        O.surfaceVertexPoint hconn (O.vertexMk s₀) :=
      heq₁.symm.trans (hraw.trans (h0_eq r₂ w₂ hr₂0))
    exact sectorCoord_not_corner j₁ (mul_pos hpos₁ (lt_min (by norm_num) (by linarith)))
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) r₁.2.1).trans_lt (by linarith))
      (mul_nonneg r₁.2.1 (le_min (by norm_num) ht₁0))
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) r₁.2.1).trans_lt (by linarith))
      (squareMap_eq_surfaceVertexPoint_imp O hconn _ _ _ _ hpt)
  · have hpos₁ : 0 < (r₁ : ℝ) := lt_of_le_of_ne r₁.2.1 (Ne.symm hr₁0)
    have hpos₂ : 0 < (r₂ : ℝ) := lt_of_le_of_ne r₂.2.1 (Ne.symm hr₂0)
    obtain ⟨hj_eq, ha_eq, hb_eq⟩ := sectorCoord_squareMap_eq_imp O hconn s₀ he hj₁ hj₂
      ⟨mul_pos hpos₁ (lt_min (by norm_num) (by linarith)),
        (mul_le_mul_of_nonneg_left (min_le_left _ _) r₁.2.1).trans_lt (by linarith)⟩
      ⟨mul_nonneg r₁.2.1 (le_min (by norm_num) ht₁0),
        (mul_le_mul_of_nonneg_left (min_le_left _ _) r₁.2.1).trans_lt (by linarith)⟩
      ⟨mul_pos hpos₂ (lt_min (by norm_num) (by linarith)),
        (mul_le_mul_of_nonneg_left (min_le_left _ _) r₂.2.1).trans_lt (by linarith)⟩
      ⟨mul_nonneg r₂.2.1 (le_min (by norm_num) ht₂0),
        (mul_le_mul_of_nonneg_left (min_le_left _ _) r₂.2.1).trans_lt (by linarith)⟩ hsqeq
    have hmax₁ : max a₁ b₁ = (r₁ : ℝ) / 2 := by
      dsimp only [a₁, b₁]; rw [← mul_max_of_nonneg _ _ r₁.2.1, max_min_half_eq]; ring
    have hmax₂ : max a₂ b₂ = (r₂ : ℝ) / 2 := by
      dsimp only [a₂, b₂]; rw [← mul_max_of_nonneg _ _ r₂.2.1, max_min_half_eq]; ring
    change a₁ = a₂ at ha_eq; change b₁ = b₂ at hb_eq
    have hr_eq : (r₁ : ℝ) = r₂ := by rw [← ha_eq, ← hb_eq, hmax₁] at hmax₂; linarith
    have ht_eq : t₁ = t₂ := by
      have h1 : (b₁ - a₁) / (r₁ : ℝ) = t₁ - 1 / 2 := by
        dsimp only [a₁, b₁]; rw [← mul_sub, mul_div_cancel_left₀ _ hpos₁.ne', min_half_sub_eq]
      have h2 : (b₂ - a₂) / (r₂ : ℝ) = t₂ - 1 / 2 := by
        dsimp only [a₂, b₂]; rw [← mul_sub, mul_div_cancel_left₀ _ hpos₂.ne', min_half_sub_eq]
      rw [← ha_eq, ← hb_eq, ← hr_eq, h1] at h2; linarith
    have hw_eq : (w₁ : ℝ) = w₂ := mul_left_cancel₀ (by positivity : (4 * (e : ℝ)) ≠ 0) (by
      have hjc : (j₁ : ℝ) = j₂ := congrArg Nat.cast hj_eq
      dsimp only [t₁, t₂] at ht_eq; linarith)
    rw [Subtype.ext hr_eq, Subtype.ext hw_eq]

private lemma half_sub_min_eq (p q : ℝ) : max (1 / 2 - p) (1 / 2 - q) = 1 / 2 - min p q := by
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]

omit [Fintype Sq] [DecidableEq Sq] in
private lemma vertexQuadrant_lift_spec (O : Origami Sq) (s₀ : Sq) (e : ℕ)
    (he : e = Function.minimalPeriod (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀) (he_pos : 0 < e)
    {s : Sq} {u v' : I} (hu : (u : ℝ) ≠ 1 / 2) (hv : (v' : ℝ) ≠ 1 / 2)
    (hq : quadrantVertex O s u v' = O.vertexMk s₀) :
    ∃ (j : ℕ) (a b : ℝ), j < 4 * e ∧ 0 ≤ a ∧ a < 1 / 2 ∧ 0 ≤ b ∧ b < 1 / 2 ∧
      sectorSquare O s₀ j = s ∧ sectorCoord j a b = (u, v') ∧
      max a b = 1 / 2 - min |(u : ℝ) - 1 / 2| |(v' : ℝ) - 1 / 2| := by
  have find_k : ∀ target : Sq, O.vertexMk target = O.vertexMk s₀ →
      ∃ k < e, (O.cornerPerm⁻¹ ^ k) s₀ = target := fun target ht ↦ by
    have hsc : (O.cornerPerm⁻¹ : Equiv.Perm Sq).SameCycle s₀ target := by
      rw [Equiv.Perm.sameCycle_inv, Equiv.Perm.sameCycle_comm, ← O.vertexMk_eq_iff]; exact ht
    rw [he]
    exact exists_nat_lt_minimalPeriod_of_sameCycle (O.cornerPerm⁻¹ : Equiv.Perm Sq)
      (he ▸ he_pos) hsc
  rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
  · have hvt : O.vertexMk (O.cornerPerm (O.σb⁻¹ (O.σa⁻¹ s))) = O.vertexMk s₀ := by
      rw [O.vertexMk_cornerPerm_apply]
      simp only [quadrantVertex, hu'.not_gt, hv'.not_gt, ↓reduceIte] at hq; exact hq
    obtain ⟨k, hk, hkeq⟩ := find_k _ hvt
    refine ⟨4 * k + 2, u, v', by omega, u.2.1, hu', v'.2.1, hv', ?_, ?_, ?_⟩
    · simp only [sectorSquare, show (4 * k + 2) / 4 = k by omega, show (4 * k + 2) % 4 = 2 by omega,
        hkeq, O.cornerPerm_apply]
      change O.σb (O.σa (O.σa.symm (O.σb.symm (O.σa (O.σb (O.σb.symm (O.σa.symm s))))))) = s
      simp
    · simp only [sectorCoord, show (4 * k + 2) % 4 = 2 by omega]
      exact Prod.ext (Subtype.ext (clampHalf_eq u.2.1 hu'.le))
        (Subtype.ext (clampHalf_eq v'.2.1 hv'.le))
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      simpa [sub_sub_cancel] using half_sub_min_eq (1 / 2 - (u : ℝ)) (1 / 2 - (v' : ℝ))
  · have hvt : O.vertexMk (O.σa⁻¹ s) = O.vertexMk s₀ := by
      simp only [quadrantVertex, hu'.not_gt, hv', ↓reduceIte] at hq; exact hq
    obtain ⟨k, hk, hkeq⟩ := find_k _ hvt
    refine ⟨4 * k + 1, 1 - v', u, by omega, by linarith [v'.2.2], by linarith, u.2.1, hu',
      ?_, ?_, ?_⟩
    · simp only [sectorSquare, show (4 * k + 1) / 4 = k by omega, show (4 * k + 1) % 4 = 1 by omega,
        hkeq]
      exact Equiv.apply_symm_apply O.σa s
    · simp only [sectorCoord, show (4 * k + 1) % 4 = 1 by omega]
      exact Prod.ext (Subtype.ext (clampHalf_eq u.2.1 hu'.le))
        (Subtype.ext (by rw [symmClampHalf_eq (by linarith [v'.2.2]) (by linarith)]; ring))
    · rw [abs_of_neg (by linarith), abs_of_pos (by linarith), max_comm, min_comm]
      have hsub := half_sub_min_eq (1 / 2 - (u : ℝ)) ((v' : ℝ) - 1 / 2)
      rw [show 1 / 2 - (1 / 2 - (u : ℝ)) = u by ring,
        show 1 / 2 - ((v' : ℝ) - 1 / 2) = 1 - v' by ring,
        show (1 / 2 : ℝ) - u = -((u : ℝ) - 1 / 2) by ring, min_comm] at hsub
      exact hsub
  · have hvt : O.vertexMk (O.cornerPerm (O.σb⁻¹ s)) = O.vertexMk s₀ := by
      rw [O.vertexMk_cornerPerm_apply]
      simp only [quadrantVertex, hu', hv'.not_gt, ↓reduceIte] at hq; exact hq
    obtain ⟨k, hk, hkeq⟩ := find_k _ hvt
    refine ⟨4 * k + 3, v', 1 - u, by omega, v'.2.1, hv', by linarith [u.2.2], by linarith,
      ?_, ?_, ?_⟩
    · simp only [sectorSquare, show (4 * k + 3) / 4 = k by omega, show (4 * k + 3) % 4 = 3 by omega,
        hkeq, O.cornerPerm_apply]
      change O.σa.symm (O.σb (O.σa (O.σa.symm (O.σb.symm (O.σa (O.σb (O.σb.symm s))))))) = s
      simp
    · simp only [sectorCoord, show (4 * k + 3) % 4 = 3 by omega]
      exact Prod.ext
        (Subtype.ext (by rw [symmClampHalf_eq (by linarith [u.2.2]) (by linarith)]; ring))
        (Subtype.ext (clampHalf_eq v'.2.1 hv'.le))
    · rw [abs_of_pos (by linarith), abs_of_neg (by linarith), max_comm]
      have hsub := half_sub_min_eq ((u : ℝ) - 1 / 2) (1 / 2 - (v' : ℝ))
      rw [show 1 / 2 - ((u : ℝ) - 1 / 2) = 1 - u by ring,
        show 1 / 2 - (1 / 2 - (v' : ℝ)) = v' by ring,
        show (1 / 2 : ℝ) - v' = -((v' : ℝ) - 1 / 2) by ring] at hsub
      exact hsub
  · have hvt : O.vertexMk s = O.vertexMk s₀ := by
      simp only [quadrantVertex, hu', hv', ↓reduceIte] at hq; exact hq
    obtain ⟨k, hk, hkeq⟩ := find_k _ hvt
    refine ⟨4 * k, 1 - u, 1 - v', by omega, by linarith [u.2.2], by linarith,
      by linarith [v'.2.2], by linarith, ?_, ?_, ?_⟩
    · simp only [sectorSquare, Nat.mul_div_right k (m := 4) (by decide), Nat.mul_mod_right, hkeq]
    · simp only [sectorCoord, Nat.mul_mod_right]
      exact Prod.ext
        (Subtype.ext (by rw [symmClampHalf_eq (by linarith [u.2.2]) (by linarith)]; ring))
        (Subtype.ext (by rw [symmClampHalf_eq (by linarith [v'.2.2]) (by linarith)]; ring))
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      have hsub := half_sub_min_eq ((u : ℝ) - 1 / 2) ((v' : ℝ) - 1 / 2)
      rw [show 1 / 2 - ((u : ℝ) - 1 / 2) = 1 - u by ring,
        show 1 / 2 - ((v' : ℝ) - 1 / 2) = 1 - v' by ring] at hsub
      exact hsub

private lemma closedStarMap_ball_surj_square (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    {e : ℕ} (he : e = Function.minimalPeriod (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀)
    (he_pos : 0 < e) (hper : (O.cornerPerm⁻¹ ^ e) s₀ = s₀) {s : Sq} {u v' : I}
    (hp : O.squareMap hconn s (u, v') ∈ O.vertexOpenDisc hconn (O.vertexMk s₀)) :
    ∃ z : Metric.ball (0 : ℂ) 1,
      closedStarMap O hconn s₀ he_pos hper ⟨z.1, Metric.ball_subset_closedBall z.2⟩ =
        O.squareMap hconn s (u, v') ∧
      ‖z.1‖ = 1 - 2 * min |(u : ℝ) - 1 / 2| |(v' : ℝ) - 1 / 2| := by
  rw [O.mem_vertexOpenDisc_iff_squareMap] at hp
  obtain ⟨hu, hv, hq⟩ := (quadrantVertex_eq_iff O s u v' (O.vertexMk s₀)).mpr hp
  obtain ⟨j, a, b, hj, ha0, ha1, hb0, hb1, rfl, hco, hmax_eq⟩ :=
    vertexQuadrant_lift_spec O s₀ e he he_pos hu hv hq
  by_cases hm0 : max a b = 0
  · have ha : a = 0 := le_antisymm (hm0 ▸ le_max_left a b) ha0
    have hb : b = 0 := le_antisymm (hm0 ▸ le_max_right a b) hb0
    refine ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, ?_, by rw [norm_zero]; linarith [hm0, hmax_eq]⟩
    have h0 : (⟨0, Metric.mem_closedBall_self zero_le_one⟩ : Metric.closedBall (0 : ℂ) 1) =
        TopologicalSpace.diskPolarMap (0, 0) :=
      Subtype.ext (by simp [TopologicalSpace.diskPolarMap_val])
    rw [h0, closedStarMap_diskPolarMap, closedStarRaw_eq_of_strip O hconn s₀ he_pos
      (by omega : 0 < 4 * e) (0, 0) (by norm_num) (by norm_num)]
    simp [sectorSquareMap_zero_eq, ← hco, ha, hb]
  · have hmpos : 0 < max a b := lt_of_le_of_ne (le_max_of_le_left ha0) (Ne.symm hm0)
    let r : I := ⟨2 * max a b, by linarith, by linarith [max_lt ha1 hb1]⟩
    let t : ℝ := (b - a) / (2 * max a b) + 1 / 2
    have ht0 : 0 ≤ t := by
      have : -(1 / 2 : ℝ) ≤ (b - a) / (2 * max a b) := by
        rw [le_div_iff₀ (by positivity)]; linarith [le_max_left a b, le_max_right a b]
      dsimp only [t]; linarith
    have ht1 : t ≤ 1 := by
      have : (b - a) / (2 * max a b) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith [le_max_left a b, le_max_right a b]
      dsimp only [t]; linarith
    let w : I := ⟨((j : ℝ) + t) / (4 * e),
      div_nonneg (add_nonneg (Nat.cast_nonneg _) ht0) (by positivity),
      (div_le_one (by positivity)).mpr (by
        have hj' : (j : ℝ) + 1 ≤ 4 * e := by exact_mod_cast hj
        linarith)⟩
    let z_cb := TopologicalSpace.diskPolarMap (r, w)
    have hz_ball : z_cb.1 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_diskPolarMap]
      dsimp only [r]; linarith [max_lt ha1 hb1]
    refine ⟨⟨z_cb.1, hz_ball⟩, ?_, by rw [show ‖z_cb.1‖ = (r : ℝ) from norm_diskPolarMap (r, w)]
                                      dsimp only [r]; linarith [hmax_eq]⟩
    have hmul : (4 * (e : ℝ)) * w = j + t := by dsimp only [w]; field_simp
    change closedStarMap O hconn s₀ he_pos hper z_cb = _
    rw [closedStarMap_diskPolarMap,
      closedStarRaw_eq_of_strip O hconn s₀ he_pos hj (r, w) (by linarith) (by linarith)]
    have hcoord : (r : ℝ) * min (1 / 2) (1 - ((4 * e : ℝ) * w - j)) = a ∧
        (r : ℝ) * min (1 / 2) ((4 * e : ℝ) * w - j) = b := by
      rw [hmul, add_sub_cancel_left]
      rcases le_total a b with hab | hba
      · have hmax : max a b = b := max_eq_right hab
        have hbpos : b ≠ 0 := by linarith
        have ht' : t = 1 - a / (2 * b) := by dsimp only [t]; rw [hmax]; field_simp; ring
        have hd : a / (2 * b) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith [hmpos, hmax])]; linarith
        rw [show 1 - t = a / (2 * b) by linarith, ht', min_eq_right hd,
          min_eq_left (by linarith)]; dsimp only [r]; rw [hmax]
        constructor <;> field_simp
      · have hmax : max a b = a := max_eq_left hba
        have hapos : a ≠ 0 := by linarith
        have ht' : t = b / (2 * a) := by dsimp only [t]; rw [hmax]; field_simp; ring
        have hd : b / (2 * a) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith [hmpos, hmax])]; linarith
        rw [show 1 - t = 1 - b / (2 * a) by linarith, ht', min_eq_left (by linarith),
          min_eq_right hd]; dsimp only [r]; rw [hmax]
        constructor <;> field_simp
    rw [hcoord.1, hcoord.2, hco]

private def closedStarMap_open_to_homeo (O : Origami Sq) (hconn : O.IsConnected) (s₀ : Sq)
    {e : ℕ} (he : e = Function.minimalPeriod (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀)
    (he_pos : 0 < e) (hper : (O.cornerPerm⁻¹ ^ e) s₀ = s₀) :
    Metric.ball (0 : ℂ) 1 ≃ₜ O.vertexOpenDisc hconn (O.vertexMk s₀) := by
  let f := closedStarMap O hconn s₀ he_pos hper
  let g : Metric.ball (0 : ℂ) 1 → O.vertexOpenDisc hconn (O.vertexMk s₀) := fun z ↦
    ⟨f ⟨z.1, Metric.ball_subset_closedBall z.2⟩,
      closedStarMap_mem_vertexOpenDisc O hconn s₀ he_pos hper z⟩
  have hg_cont : Continuous g := Continuous.subtype_mk
    (f.continuous.comp (continuous_subtype_val.subtype_mk _)) _
  have hbij : Function.Bijective g :=
    ⟨fun z₁ z₂ h ↦ closedStarMap_injOn_ball O hconn s₀ he he_pos hper z₁ z₂
        (congrArg Subtype.val h),
      fun ⟨p, hp⟩ ↦ by
        obtain ⟨s, u, v', hq, rfl⟩ := hp
        obtain ⟨z, hz, _⟩ := closedStarMap_ball_surj_square O hconn s₀ he he_pos hper
          ((O.mem_vertexOpenDisc_iff_squareMap hconn (O.vertexMk s₀) s u v').mpr hq)
        exact ⟨z, Subtype.ext hz⟩⟩
  have hg_open : IsOpenMap g := fun V hV ↦ by
    let K : Set (Metric.closedBall (0 : ℂ) 1) := (Subtype.val ⁻¹' (Subtype.val '' V))ᶜ
    have hK_closed : IsClosed K := ((Metric.isOpen_ball.isOpenMap_subtype_val V hV).preimage
      continuous_subtype_val).isClosed_compl
    have _ : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
    have hfK_closed : IsClosed (f '' K) := f.continuous.isClosedMap K hK_closed
    have hEq : g '' V = (Subtype.val ⁻¹' (f '' K))ᶜ := by
      ext ⟨p, hp⟩; rw [mem_compl_iff, mem_preimage, mem_image]
      constructor
      · rintro ⟨z, hzV, hgz⟩ ⟨w, hwK, hfw⟩
        have hfwz : f w = f ⟨z.1, Metric.ball_subset_closedBall z.2⟩ :=
          hfw.trans (congrArg Subtype.val hgz).symm
        have hw_lt : ‖w.1‖ < 1 := lt_of_le_of_ne
          ((dist_zero_right w.1).symm.trans_le (Metric.mem_closedBall.mp w.2))
          (fun hw1 ↦ closedStarMap_sphere_notMem O hconn s₀ he_pos hper w hw1
          (hfwz ▸ closedStarMap_mem_vertexOpenDisc O hconn s₀ he_pos hper z))
        exact hwK ⟨z, hzV, congrArg Subtype.val (closedStarMap_injOn_ball O hconn s₀ he he_pos hper
          z ⟨w.1, Metric.mem_ball.mpr (by rwa [dist_zero_right])⟩ hfwz.symm)⟩
      · intro hnot; obtain ⟨z, hz⟩ := hbij.2 ⟨p, hp⟩; refine ⟨z, ?_, hz⟩
        by_contra hzV; exact hnot ⟨⟨z.1, Metric.ball_subset_closedBall z.2⟩,
          fun ⟨w, hwV, hwz⟩ ↦ hzV ((Subtype.ext hwz.symm : z = w) ▸ hwV), congrArg Subtype.val hz⟩
    rw [hEq]; exact (hfK_closed.preimage continuous_subtype_val).isOpen_compl
  exact (Equiv.ofBijective g hbij).toHomeomorphOfContinuousOpen hg_cont hg_open

/-- Radial-sector homeomorphism `O.vertexOpenDisc hconn v ≃ₜ Metric.ball (0 : ℂ) 1`. -/
def vertexOpenDiscHomeomorphBall (O : Origami Sq) (hconn : O.IsConnected) (v : O.Vertices) :
    O.vertexOpenDisc hconn v ≃ₜ Metric.ball (0 : ℂ) 1 :=
  let s₀ := Classical.choose (O.vertexMk_surjective v)
  have hs₀ : O.vertexMk s₀ = v := Classical.choose_spec (O.vertexMk_surjective v)
  have he_pos : 0 < Function.minimalPeriod (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀ :=
    Function.minimalPeriod_pos_of_mem_periodicPts (O.cornerPerm⁻¹.injective.mem_periodicPts s₀)
  (Homeomorph.setCongr (by rw [hs₀])).trans
    (closedStarMap_open_to_homeo O hconn s₀ rfl he_pos
      (Function.isPeriodicPt_minimalPeriod (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀)).symm

/-- `O.vertexOpenDiscHomeomorphBall hconn v` sends `O.surfaceVertexPoint hconn v` to `0`. -/
@[simp]
theorem vertexOpenDiscHomeomorphBall_surfaceVertexPoint (O : Origami Sq) (hconn : O.IsConnected)
    (v : O.Vertices) :
    O.vertexOpenDiscHomeomorphBall hconn v
        ⟨O.surfaceVertexPoint hconn v, O.surfaceVertexPoint_mem_vertexOpenDisc hconn v⟩ =
      ⟨0, Metric.mem_ball_self zero_lt_one⟩ := by
  let s₀ := Classical.choose (O.vertexMk_surjective v)
  have hs₀ : O.vertexMk s₀ = v := Classical.choose_spec (O.vertexMk_surjective v)
  have he_pos : 0 < Function.minimalPeriod (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀ :=
    Function.minimalPeriod_pos_of_mem_periodicPts (O.cornerPerm⁻¹.injective.mem_periodicPts s₀)
  dsimp only [vertexOpenDiscHomeomorphBall, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  rw [Homeomorph.symm_apply_eq]; apply Subtype.ext
  change O.surfaceVertexPoint hconn v =
    closedStarMap O hconn s₀ he_pos _ ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have h0 : (⟨0, Metric.mem_closedBall_self zero_le_one⟩ : Metric.closedBall (0 : ℂ) 1) =
      TopologicalSpace.diskPolarMap (0, 0) :=
    Subtype.ext (by simp [TopologicalSpace.diskPolarMap_val])
  rw [h0]; refine Eq.symm ((closedStarMap_diskPolarMap O hconn s₀ he_pos _ (0, 0)).trans ?_)
  rw [closedStarRaw_eq_of_strip O hconn s₀ he_pos (by omega : 0 < 4 * _) (0, 0)
    (by norm_num) (by norm_num)]
  simp [sectorSquareMap_zero_eq, hs₀]

/-- Exact $L^\infty$-norm formula for `O.vertexOpenDiscHomeomorphBall hconn v`. -/
theorem norm_vertexOpenDiscHomeomorphBall_squareMap (O : Origami Sq) (hconn : O.IsConnected)
    (v : O.Vertices) {s : Sq} {u v' : I}
    (hp : O.squareMap hconn s (u, v') ∈ O.vertexOpenDisc hconn v) :
    ‖((O.vertexOpenDiscHomeomorphBall hconn v ⟨O.squareMap hconn s (u, v'), hp⟩ :
        Metric.ball (0 : ℂ) 1) : ℂ)‖ =
      1 - 2 * min |(u : ℝ) - 1 / 2| |(v' : ℝ) - 1 / 2| := by
  let s₀ := Classical.choose (O.vertexMk_surjective v)
  have hs₀ : O.vertexMk s₀ = v := Classical.choose_spec (O.vertexMk_surjective v)
  have he_pos : 0 < Function.minimalPeriod (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀ :=
    Function.minimalPeriod_pos_of_mem_periodicPts (O.cornerPerm⁻¹.injective.mem_periodicPts s₀)
  obtain ⟨z, hz, hzn⟩ := closedStarMap_ball_surj_square O hconn s₀ rfl he_pos
    (Function.isPeriodicPt_minimalPeriod (O.cornerPerm⁻¹ : Equiv.Perm Sq) s₀) (hs₀ ▸ hp)
  have hsymm : O.vertexOpenDiscHomeomorphBall hconn v ⟨O.squareMap hconn s (u, v'), hp⟩ = z := by
    change (closedStarMap_open_to_homeo O hconn s₀ rfl he_pos _).symm
      ⟨O.squareMap hconn s (u, v'), hs₀ ▸ hp⟩ = z
    rw [Homeomorph.symm_apply_eq]; exact Subtype.ext hz.symm
  rw [hsymm, hzn]

/-- Punctured-disc homeomorphism obtained by removing `O.surfaceVertexPoint hconn v`. -/
def puncturedVertexOpenDiscHomeomorph (O : Origami Sq) (hconn : O.IsConnected) (v : O.Vertices) :
    {x : O.vertexOpenDisc hconn v // x.1 ≠ O.surfaceVertexPoint hconn v} ≃ₜ
      {z : Metric.ball (0 : ℂ) 1 // z.1 ≠ 0} :=
  let Φ := O.vertexOpenDiscHomeomorphBall hconn v
  { toFun := fun x ↦ ⟨Φ x.1, fun h0 ↦ x.2 <| congrArg Subtype.val <| Φ.injective
      ((Subtype.ext h0).trans (O.vertexOpenDiscHomeomorphBall_surfaceVertexPoint hconn v).symm :
        Φ x.1 = Φ ⟨O.surfaceVertexPoint hconn v,
          O.surfaceVertexPoint_mem_vertexOpenDisc hconn v⟩)⟩
    invFun := fun z ↦ ⟨Φ.symm z.1, fun hp ↦ z.2 <| by
      have h := congrArg Φ (Subtype.ext hp : Φ.symm z.1 =
        ⟨O.surfaceVertexPoint hconn v, O.surfaceVertexPoint_mem_vertexOpenDisc hconn v⟩)
      rw [Φ.apply_symm_apply, O.vertexOpenDiscHomeomorphBall_surfaceVertexPoint] at h
      exact congrArg Subtype.val h⟩
    left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.1)
    right_inv := fun z ↦ Subtype.ext (Φ.apply_symm_apply z.1)
    continuous_toFun := Continuous.subtype_mk (Φ.continuous.comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk (Φ.symm.continuous.comp continuous_subtype_val) _ }

/-- On a single-vertex origami, `(O.coreSkeleton hconn)ᶜ ≃ₜ Metric.ball (0 : ℂ) 1`. -/
def complCoreSkeletonHomeomorphBall (O : Origami Sq) (hconn : O.IsConnected)
    (hv : Fintype.card O.Vertices = 1) :
    ↥((O.coreSkeleton hconn)ᶜ) ≃ₜ Metric.ball (0 : ℂ) 1 :=
  let v₀ := Classical.choose (Fintype.card_eq_one_iff.mp hv)
  have hv₀ := Classical.choose_spec (Fintype.card_eq_one_iff.mp hv)
  (Homeomorph.setCongr (by
    rw [← O.iUnion_vertexOpenDisc_eq_compl hconn]; ext p
    exact ⟨fun hp ↦ by rcases mem_iUnion.mp hp with ⟨v, hv'⟩; rwa [hv₀ v] at hv',
      fun hp ↦ mem_iUnion.mpr ⟨v₀, hp⟩⟩)).trans
    (O.vertexOpenDiscHomeomorphBall hconn v₀)

/-- Single-vertex arithmetic equivalence (`|V| = 1 ↔ |Sq| = 2 * O.genus - 1`) and single-disc
complement homeomorphism. -/
theorem card_vertices_eq_one_iff_single_compl_disc [Nonempty Sq] (O : Origami Sq)
    (hconn : O.IsConnected) :
    (Fintype.card O.Vertices = 1 ↔ Fintype.card Sq = 2 * O.genus - 1) ∧
    (Fintype.card O.Vertices = 1 →
      Nonempty (↥((O.coreSkeleton hconn)ᶜ) ≃ₜ Metric.ball (0 : ℂ) 1)) := by
  have hle := O.card_vertices_le_card; have h2g := O.two_mul_genus
  have hg := O.one_le_genus; have hvpos : 0 < Fintype.card O.Vertices := Fintype.card_pos
  exact ⟨⟨fun h ↦ by omega, fun h ↦ by omega⟩,
    fun hv ↦ ⟨O.complCoreSkeletonHomeomorphBall hconn hv⟩⟩

end CoreSkeletonAndVertexDiscs

end Origami
end Dynamics

end
