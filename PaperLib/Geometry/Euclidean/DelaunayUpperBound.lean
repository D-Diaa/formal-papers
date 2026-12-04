module

public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.Geometry.Euclidean.CrescentConfiguration
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation

import PaperLib.Geometry.Convex.Polytope.UpperBound
import PaperLib.Geometry.Euclidean.ParaboloidLifting

/-!
# Delaunay Nerve Complexity and the Upper Bound Theorem

This module defines the Euclidean Delaunay nerve `EuclideanSpace.delaunayNerve A` of a finite
point set $A \subset \mathbb{R}^d$ as the nerve of its closed Voronoi cells, establishes empty
circum-ball and `EuclideanGeometry.Cospherical` characterizations under standard Lean axioms,
proves the Klee–Seidel–McMullen asymptotic upper bound theorem for point sets in spherical general
position via parabolic lifting (`PaperLib.Geometry.Euclidean.ParaboloidLifting`), affine-span
projection, and Seidel's polytope facet upper bound
(`PaperLib.Geometry.Convex.Polytope.UpperBound`), and provides subcomplex/filtration corollaries,
low-dimensional base cases ($d = 0$, $d = 1$, unconditional $2^{|A|}$ bound), and cocircular
exponential blowup witnesses ($d \ge 2$), all under standard Lean axioms.

## Main declarations

* `EuclideanSpace.delaunayNerve`, `EuclideanSpace.delaunayNerve_def`,
  `EuclideanSpace.mem_delaunayNerve_iff`, `EuclideanSpace.delaunayNerve_eq_nerve`:
  the Delaunay nerve of a finite set $A \subset \mathbb{R}^d$.
* `EuclideanSpace.pair_mem_delaunayNerve_iff_exists_disjoint_ball`,
  `EuclideanSpace.mem_delaunayNerve_pair_iff_isDelaunayPair`,
  `EuclideanSpace.exists_disjoint_ball_of_mem_delaunayNerve`,
  `EuclideanSpace.mem_delaunayNerve_iff_exists_disjoint_ball`,
  `EuclideanSpace.cospherical_image_of_mem_delaunayNerve`,
  `EuclideanSpace.card_le_add_one_of_mem_delaunayNerve_of_inSphericalGeneralPosition`,
  `EuclideanSpace.nat_add_one_div_two_eq_ceil`,
  `EuclideanSpace.finite_faces_delaunayNerve`:
  empty-ball duality, cosphericality, face-dimension bound under spherical general position,
  and finiteness of the face set under standard Lean axioms.
* `EuclideanSpace.delaunayNerve_card_upper_bound`: Klee–McMullen–Seidel asymptotic upper bound
  theorem bounding `(delaunayNerve A).faces.ncard` by $C_d |A|^{\lceil d/2 \rceil}$ for sets
  $A \subset \mathbb{R}^d$ satisfying `EuclideanSpace.InSphericalGeneralPosition`.
* `EuclideanSpace.delaunayNerve_faces_ncard_le_ceil`,
  `EuclideanSpace.ncard_le_of_le_delaunayNerve`,
  `EuclideanSpace.delaunayNerve_faces_ncard_mul_le_ceil`,
  `EuclideanSpace.ncard_mul_le_of_le_delaunayNerve`:
  ceiling-exponent, subcomplex, and $|A|$-weighted bounds for `delaunayNerve A`.
* `EuclideanSpace.delaunayNerve_faces_ncard_le_two_pow_sub_one`,
  `EuclideanSpace.delaunayNerve_faces_ncard_le_two_pow`,
  `EuclideanSpace.delaunayNerve_faces_ncard_dim_zero`,
  `EuclideanSpace.delaunayNerve_faces_ncard_dim_one`:
  unconditional upper bounds ($2^{|A|} - 1$, $2^{|A|}$, $d = 0$, $d = 1$).
* `EuclideanSpace.cocircularPoints`, `EuclideanSpace.cocircularPoints_def`,
  `EuclideanSpace.mem_cocircularPoints_iff`, `EuclideanSpace.card_cocircularPoints`,
  `EuclideanSpace.norm_mem_cocircularPoints`,
  `EuclideanSpace.zero_mem_voronoiCell_cocircularPoints`,
  `EuclideanSpace.delaunayNerve_cocircularPoints_eq_top`,
  `EuclideanSpace.delaunayNerve_cocircularPoints_faces_ncard`,
  `EuclideanSpace.not_inSphericalGeneralPosition_cocircularPoints`,
  `EuclideanSpace.not_polynomial_bound_delaunayNerve`:
  cocircular sharpness counterexamples for $d \ge 2$ under standard Lean axioms.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace EuclideanSpace

/-! ### 1. Delaunay Nerve, Empty-Ball Duality, and Spherical General Position -/

section DelaunayNerve

variable {d : ℕ}

/-- The **Delaunay nerve** of a finite Euclidean point set $A \subset \mathbb{R}^d$, defined as
the nerve of the family of closed Voronoi cells $\{\mathrm{voronoiCell}(A, a)\}_{a \in A}$. -/
noncomputable def delaunayNerve (A : Finset (EuclideanSpace ℝ (Fin d))) :
    AbstractSimplicialComplex A :=
  AbstractSimplicialComplex.nerve
    (fun a : A ↦ Metric.voronoiCell (A : Set (EuclideanSpace ℝ (Fin d))) a.1)
    (fun a ↦ ⟨a.1, Metric.self_mem_voronoiCell _ _⟩)

/-- Definitional unfolding of the face set of `EuclideanSpace.delaunayNerve`. -/
theorem delaunayNerve_def (A : Finset (EuclideanSpace ℝ (Fin d))) :
    (delaunayNerve A).faces =
      {σ : Finset A | σ.Nonempty ∧
        (⋂ a ∈ σ, Metric.voronoiCell (A : Set (EuclideanSpace ℝ (Fin d))) a.1).Nonempty} :=
  rfl

/-- Membership characterization for `EuclideanSpace.delaunayNerve`. -/
@[simp, grind =]
theorem mem_delaunayNerve_iff {A : Finset (EuclideanSpace ℝ (Fin d))} {σ : Finset A} :
    σ ∈ delaunayNerve A ↔
      σ.Nonempty ∧
        (⋂ a ∈ σ, Metric.voronoiCell (A : Set (EuclideanSpace ℝ (Fin d))) a.1).Nonempty :=
  Iff.rfl

/-- Identification of `EuclideanSpace.delaunayNerve` with `AbstractSimplicialComplex.nerve`. -/
theorem delaunayNerve_eq_nerve (A : Finset (EuclideanSpace ℝ (Fin d))) :
    delaunayNerve A =
      AbstractSimplicialComplex.nerve
        (fun a : A ↦ Metric.voronoiCell (A : Set (EuclideanSpace ℝ (Fin d))) a.1)
        (fun a ↦ ⟨a.1, Metric.self_mem_voronoiCell _ _⟩) :=
  rfl

/-- Empty-circum-ball characterization of $2$-element (and degenerate $1$-element) faces
$\{a, b\}$ in `EuclideanSpace.delaunayNerve A` via
`Metric.nonempty_inter_voronoiCell_iff_exists_disjoint_ball`. -/
theorem pair_mem_delaunayNerve_iff_exists_disjoint_ball
    {A : Finset (EuclideanSpace ℝ (Fin d))} (a b : A) :
    ({a, b} : Finset A) ∈ delaunayNerve A ↔
      ∃ c : EuclideanSpace ℝ (Fin d), dist c a.1 = dist c b.1 ∧
        Disjoint (A : Set (EuclideanSpace ℝ (Fin d))) (Metric.ball c (dist c a.1)) := by
  rw [mem_delaunayNerve_iff]
  have hinter :
      (⋂ x ∈ ({a, b} : Finset A),
          Metric.voronoiCell (A : Set (EuclideanSpace ℝ (Fin d))) x.1) =
        Metric.voronoiCell (A : Set (EuclideanSpace ℝ (Fin d))) a.1 ∩
          Metric.voronoiCell (A : Set (EuclideanSpace ℝ (Fin d))) b.1 := by
    ext y
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩,
      fun ⟨ha, hb⟩ x hx ↦ hx.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)⟩
  rw [hinter, and_iff_right (Finset.insert_nonempty a {b})]
  exact Metric.nonempty_inter_voronoiCell_iff_exists_disjoint_ball a.2 b.2

/-- A pair of distinct sites $\{a, b\}$ lies in `EuclideanSpace.delaunayNerve A` if and only if
their coordinates form a `Metric.IsDelaunayPair` of $A$. -/
theorem mem_delaunayNerve_pair_iff_isDelaunayPair
    {A : Finset (EuclideanSpace ℝ (Fin d))} {a b : A} (hab : a ≠ b) :
    ({a, b} : Finset A) ∈ delaunayNerve A ↔
      Metric.IsDelaunayPair (A : Set (EuclideanSpace ℝ (Fin d))) a.1 b.1 := by
  rw [pair_mem_delaunayNerve_iff_exists_disjoint_ball,
    Metric.isDelaunayPair_iff_exists_disjoint_ball]
  have hne : a.1 ≠ b.1 := Subtype.val_injective.ne hab
  exact ⟨fun h ↦ ⟨a.2, b.2, hne, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩

/-- Every simplex $\sigma$ of `EuclideanSpace.delaunayNerve A` admits an empty closed circum-ball
center $c \in \mathbb{R}^d$ and radius $r \ge 0$ equidistant from every vertex of $\sigma$ whose
open ball $B(c, r)$ is disjoint from $A$. -/
theorem exists_disjoint_ball_of_mem_delaunayNerve
    {A : Finset (EuclideanSpace ℝ (Fin d))} {σ : Finset A} (hσ : σ ∈ delaunayNerve A) :
    ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 ≤ r ∧
      (∀ a ∈ σ, dist c a.1 = r) ∧
      Disjoint (A : Set (EuclideanSpace ℝ (Fin d))) (Metric.ball c r) := by
  obtain ⟨⟨a₀, ha₀⟩, c, hc⟩ := mem_delaunayNerve_iff.mp hσ
  have hc' : ∀ a ∈ σ, c ∈ Metric.voronoiCell (A : Set (EuclideanSpace ℝ (Fin d))) a.1 :=
    Set.mem_iInter₂.mp hc
  refine ⟨c, dist c a₀.1, dist_nonneg, fun a ha ↦ ?_,
    Metric.mem_voronoiCell_iff_disjoint_ball.mp (hc' a₀ ha₀)⟩
  have hle₁ : dist c a.1 ≤ dist c a₀.1 :=
    Metric.mem_voronoiCell_iff.mp (hc' a ha) a₀.1 a₀.2
  have hle₂ : dist c a₀.1 ≤ dist c a.1 :=
    Metric.mem_voronoiCell_iff.mp (hc' a₀ ha₀) a.1 a.2
  exact le_antisymm hle₁ hle₂

/-- Full empty-circum-ball characterization of faces in `EuclideanSpace.delaunayNerve A`. -/
theorem mem_delaunayNerve_iff_exists_disjoint_ball
    {A : Finset (EuclideanSpace ℝ (Fin d))} {σ : Finset A} :
    σ ∈ delaunayNerve A ↔
      σ.Nonempty ∧ ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        (∀ a ∈ σ, dist c a.1 = r) ∧
        Disjoint (A : Set (EuclideanSpace ℝ (Fin d))) (Metric.ball c r) := by
  constructor
  · intro hσ
    obtain ⟨c, r, -, hdist, hdisj⟩ := exists_disjoint_ball_of_mem_delaunayNerve hσ
    exact ⟨(mem_delaunayNerve_iff.mp hσ).1, c, r, hdist, hdisj⟩
  · rintro ⟨hσne, c, r, hdist, hdisj⟩
    refine mem_delaunayNerve_iff.mpr ⟨hσne, c, Set.mem_iInter₂.mpr fun a ha ↦ ?_⟩
    rw [Metric.mem_voronoiCell_iff_disjoint_ball, hdist a ha]
    exact hdisj

/-- The ambient image of every face of `EuclideanSpace.delaunayNerve A` in $\mathbb{R}^d$ is
cospherical. -/
theorem cospherical_image_of_mem_delaunayNerve
    {A : Finset (EuclideanSpace ℝ (Fin d))} {σ : Finset A} (hσ : σ ∈ delaunayNerve A) :
    EuclideanGeometry.Cospherical (Subtype.val '' (σ : Set A)) := by
  obtain ⟨c, r, -, hdist, -⟩ := exists_disjoint_ball_of_mem_delaunayNerve hσ
  rw [EuclideanGeometry.cospherical_def]
  refine ⟨c, r, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  simpa only [dist_comm] using hdist a ha

/-- Under `EuclideanSpace.InSphericalGeneralPosition`, every face of
`EuclideanSpace.delaunayNerve A` has cardinality at most $d + 1$. -/
theorem card_le_add_one_of_mem_delaunayNerve_of_inSphericalGeneralPosition
    {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hA : InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))))
    {σ : Finset A} (hσ : σ ∈ delaunayNerve A) :
    σ.card ≤ d + 1 := by
  let T : Finset (EuclideanSpace ℝ (Fin d)) := σ.map ⟨Subtype.val, Subtype.val_injective⟩
  have hTA : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ (A : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_map] at hx
    rcases hx with ⟨a, -, rfl⟩
    exact a.2
  have hTcosph : EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin d))) := by
    have hcoe : (T : Set (EuclideanSpace ℝ (Fin d))) = Subtype.val '' (σ : Set A) := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk, Set.mem_image, T]
    rw [hcoe]
    exact cospherical_image_of_mem_delaunayNerve hσ
  have hcard := (inSphericalGeneralPosition_iff.mp hA) T hTA hTcosph
  simpa only [Finset.card_map, T] using hcard

/-- Integer arithmetic identity `(d + 1) / 2 = Nat.ceil ((d : ℝ) / 2)` for all `d : ℕ`. -/
theorem nat_add_one_div_two_eq_ceil (d : ℕ) : (d + 1) / 2 = Nat.ceil ((d : ℝ) / 2) := by
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    have hreal : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
    rw [hdiv, hreal, Nat.ceil_natCast]
  · have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hdiv]
    symm
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    push_cast
    constructor <;> linarith

/-- The face collection of `EuclideanSpace.delaunayNerve A` is finite for every finite site set
$A \subset \mathbb{R}^d$. -/
theorem finite_faces_delaunayNerve (A : Finset (EuclideanSpace ℝ (Fin d))) :
    (delaunayNerve A).faces.Finite := by
  classical
  exact (Finset.univ : Finset (Finset A)).finite_toSet.subset fun _ _ ↦ Finset.mem_univ _

end DelaunayNerve

/-! ### 2. Affine-Span Orthogonal Projection and Facet-Cover Helpers -/

section UpperBoundProof

private noncomputable def subspaceProjMap {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (a₀ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
  (stdOrthonormalBasis ℝ W).repr (W.orthogonalProjectionOnto (x - a₀))

private lemma subspaceProjMap_sub {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (a₀ x y : EuclideanSpace ℝ (Fin d)) :
    subspaceProjMap W a₀ x - subspaceProjMap W a₀ y =
      (stdOrthonormalBasis ℝ W).repr (W.orthogonalProjectionOnto (x - y)) := by
  dsimp only [subspaceProjMap]
  rw [← map_sub, ← map_sub, show (x - a₀) - (y - a₀) = x - y by abel]

private lemma subspaceProjMap_dist_sq {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (a₀ : EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) {z : EuclideanSpace ℝ (Fin d)} (hz : z - a₀ ∈ W) :
    dist c z ^ 2 =
      dist (subspaceProjMap W a₀ c) (subspaceProjMap W a₀ z) ^ 2 +
        ‖(c - a₀) - W.starProjection (c - a₀)‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin d) := W.starProjection (c - a₀) - (z - a₀)
  let wPerp : EuclideanSpace ℝ (Fin d) := (c - a₀) - W.starProjection (c - a₀)
  have huW : u ∈ W := by
    rw [show u = (W.orthogonalProjectionOnto (c - a₀) : EuclideanSpace ℝ (Fin d)) - (z - a₀) by
      rw [← W.starProjection_apply]]
    exact W.sub_mem (W.orthogonalProjectionOnto (c - a₀)).2 hz
  have horth : ⟪u, wPerp⟫ = 0 :=
    (Submodule.mem_orthogonal W wPerp).mp (W.sub_starProjection_mem_orthogonal (c - a₀)) u huW
  have hsplit : c - z = u + wPerp := by
    dsimp only [u, wPerp]
    abel
  have hz_proj : W.orthogonalProjectionOnto (z - a₀) = ⟨z - a₀, hz⟩ := Subtype.ext <| by
    rw [← W.starProjection_apply]
    exact W.starProjection_mem_subspace_eq_self ⟨z - a₀, hz⟩
  have hu_coe : u =
      ((W.orthogonalProjectionOnto (c - a₀) - W.orthogonalProjectionOnto (z - a₀) : W) :
        EuclideanSpace ℝ (Fin d)) := by
    dsimp only [u]
    rw [W.starProjection_apply, Submodule.coe_sub, hz_proj]
  have hu_norm : ‖u‖ = dist (subspaceProjMap W a₀ c) (subspaceProjMap W a₀ z) := by
    rw [hu_coe, Submodule.norm_coe, ← (stdOrthonormalBasis ℝ W).repr.norm_map, map_sub,
      dist_eq_norm]
    rfl
  rw [dist_eq_norm, hsplit, norm_add_sq_real, horth, mul_zero, add_zero, hu_norm]

private lemma subspaceProjMap_dist_eq {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (a₀ : EuclideanSpace ℝ (Fin d))
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x - a₀ ∈ W) (hy : y - a₀ ∈ W) :
    dist (subspaceProjMap W a₀ x) (subspaceProjMap W a₀ y) = dist x y := by
  have hxy : x - y ∈ W := by
    rw [show x - y = (x - a₀) - (y - a₀) by abel]
    exact W.sub_mem hx hy
  have hproj : W.orthogonalProjectionOnto (x - y) = ⟨x - y, hxy⟩ := Subtype.ext <| by
    rw [← W.starProjection_apply]
    exact W.starProjection_mem_subspace_eq_self ⟨x - y, hxy⟩
  rw [dist_eq_norm, subspaceProjMap_sub, hproj, (stdOrthonormalBasis ℝ W).repr.norm_map,
    ← Submodule.norm_coe, ← dist_eq_norm]

private lemma subspaceProjMap_injOn {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (a₀ : EuclideanSpace ℝ (Fin d)) :
    Set.InjOn (subspaceProjMap W a₀) {x : EuclideanSpace ℝ (Fin d) | x - a₀ ∈ W} := by
  intro x hx y hy heq
  have hd : dist x y = 0 := by
    rw [← subspaceProjMap_dist_eq W a₀ hx hy, heq, dist_self]
  exact dist_eq_zero.mp hd

private lemma cospherical_of_cospherical_image_subspaceProjMap {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (a₀ : EuclideanSpace ℝ (Fin d))
    {T : Set (EuclideanSpace ℝ (Fin d))} (hTW : ∀ x ∈ T, x - a₀ ∈ W)
    (hT : EuclideanGeometry.Cospherical (subspaceProjMap W a₀ '' T)) :
    EuclideanGeometry.Cospherical T := by
  rw [EuclideanGeometry.cospherical_def] at hT ⊢
  obtain ⟨c', r', hc'⟩ := hT
  let c : EuclideanSpace ℝ (Fin d) :=
    a₀ + ((stdOrthonormalBasis ℝ W).repr.symm c' : EuclideanSpace ℝ (Fin d))
  refine ⟨c, r', fun x hxT ↦ ?_⟩
  have hxW : x - a₀ ∈ W := hTW x hxT
  have hx_proj : W.orthogonalProjectionOnto (x - a₀) = ⟨x - a₀, hxW⟩ := Subtype.ext <| by
    rw [← W.starProjection_apply]
    exact W.starProjection_mem_subspace_eq_self ⟨x - a₀, hxW⟩
  have hdist_eq : dist x c = dist (subspaceProjMap W a₀ x) c' := by
    have hdiff : x - c =
        ((⟨x - a₀, hxW⟩ - (stdOrthonormalBasis ℝ W).repr.symm c' : W) :
          EuclideanSpace ℝ (Fin d)) := by
      dsimp only [c]
      rw [Submodule.coe_sub]
      dsimp only
      abel
    rw [dist_eq_norm, hdiff, Submodule.norm_coe, ← (stdOrthonormalBasis ℝ W).repr.norm_map,
      map_sub, LinearIsometryEquiv.apply_symm_apply]
    dsimp only [subspaceProjMap]
    rw [hx_proj, dist_eq_norm]
  rw [hdist_eq]
  exact hc' (subspaceProjMap W a₀ x) ⟨x, hxT, rfl⟩

private lemma affineSpan_image_subspaceProjMap_eq_top {d : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin d))} {a₀ : EuclideanSpace ℝ (Fin d)} (ha₀ : a₀ ∈ A) :
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      vectorSpan ℝ (A : Set (EuclideanSpace ℝ (Fin d)))
    affineSpan ℝ (subspaceProjMap W a₀ '' (A : Set (EuclideanSpace ℝ (Fin d)))) = ⊤ := by
  intro W
  let φ := subspaceProjMap W a₀
  have hne : (φ '' (A : Set (EuclideanSpace ℝ (Fin d)))).Nonempty :=
    ⟨φ a₀, a₀, ha₀, rfl⟩
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hne, eq_top_iff]
  intro y _
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
    (stdOrthonormalBasis ℝ W).repr.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap
  have hLv : L ((stdOrthonormalBasis ℝ W).repr.symm y : EuclideanSpace ℝ (Fin d)) = y := by
    dsimp only [L]
    have hp :
        W.orthogonalProjectionOnto ((stdOrthonormalBasis ℝ W).repr.symm y :
          EuclideanSpace ℝ (Fin d)) = (stdOrthonormalBasis ℝ W).repr.symm y := by
      refine Subtype.ext ?_
      rw [← W.starProjection_apply]
      exact W.starProjection_mem_subspace_eq_self _
    simp [hp]
  have hmem : ∀ u ∈ W, L u ∈ vectorSpan ℝ (φ '' (A : Set (EuclideanSpace ℝ (Fin d)))) := by
    intro u hu
    change u ∈ vectorSpan ℝ (A : Set (EuclideanSpace ℝ (Fin d))) at hu
    rw [vectorSpan_def] at hu
    refine Submodule.span_induction (p := fun u _ ↦
        L u ∈ vectorSpan ℝ (φ '' (A : Set (EuclideanSpace ℝ (Fin d))))) ?_ (by simp)
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun r u₁ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hu
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hLab : L (a -ᵥ b) = φ a -ᵥ φ b := by
      change L (a - b) = φ a - φ b
      rw [subspaceProjMap_sub]
      rfl
    rw [hLab]
    exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem φ ha) (Set.mem_image_of_mem φ hb)
  rw [← hLv]
  exact hmem _ ((stdOrthonormalBasis ℝ W).repr.symm y).2

private lemma delaunayNerve_faces_ncard_le_image_subspaceProjMap {d : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin d))} {a₀ : EuclideanSpace ℝ (Fin d)} (ha₀ : a₀ ∈ A) :
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      vectorSpan ℝ (A : Set (EuclideanSpace ℝ (Fin d)))
    (delaunayNerve A).faces.ncard ≤
      (delaunayNerve (A.image (subspaceProjMap W a₀))).faces.ncard := by
  classical
  intro W
  let φ := subspaceProjMap W a₀
  let A' : Finset (EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) := A.image φ
  let mapVert : A → A' := fun a ↦ ⟨φ a.1, Finset.mem_image_of_mem φ a.2⟩
  have hmapVert_inj : Function.Injective mapVert := by
    intro a b hab
    apply Subtype.ext
    refine subspaceProjMap_injOn W a₀ ?_ ?_ (congrArg Subtype.val hab)
    · exact vsub_mem_vectorSpan ℝ a.2 ha₀
    · exact vsub_mem_vectorSpan ℝ b.2 ha₀
  let mapFace : Finset A → Finset A' := fun σ ↦ σ.image mapVert
  have hmapFace_inj : Set.InjOn mapFace (delaunayNerve A).faces := fun σ₁ _ σ₂ _ heq ↦
    Finset.image_injective hmapVert_inj heq
  have hmapFace_maps : Set.MapsTo mapFace (delaunayNerve A).faces (delaunayNerve A').faces := by
    intro σ hσ
    obtain ⟨c, r, hr, hdist, hdisj⟩ := exists_disjoint_ball_of_mem_delaunayNerve hσ
    obtain ⟨a₁, ha₁⟩ := (mem_delaunayNerve_iff.mp hσ).1
    let c' := φ c
    let r' := dist c' (φ a₁.1)
    let wPerpSq : ℝ := ‖(c - a₀) - W.starProjection (c - a₀)‖ ^ 2
    have hpyth : ∀ z ∈ A, dist c z ^ 2 = dist c' (φ z) ^ 2 + wPerpSq := fun z hz ↦
      subspaceProjMap_dist_sq W a₀ c (vsub_mem_vectorSpan ℝ hz ha₀)
    have hr_sq : r ^ 2 = r' ^ 2 + wPerpSq := by
      have h := hpyth a₁.1 a₁.2
      rwa [hdist a₁ ha₁] at h
    refine mem_delaunayNerve_iff_exists_disjoint_ball.mpr
      ⟨(mem_delaunayNerve_iff.mp hσ).1.image mapVert, c', r', ?_, ?_⟩
    · intro b' hb'
      rcases Finset.mem_image.mp hb' with ⟨a, ha, rfl⟩
      have hsq : dist c' (φ a.1) ^ 2 = r' ^ 2 := by
        have ha_sq := hpyth a.1 a.2
        rw [hdist a ha] at ha_sq
        linarith
      have h1 : 0 ≤ dist c' (φ a.1) := dist_nonneg
      have h2 : 0 ≤ r' := dist_nonneg
      nlinarith
    · rw [Set.disjoint_left]
      intro y hyA' hyball
      rw [Finset.mem_coe, Finset.mem_image] at hyA'
      rcases hyA' with ⟨z, hzA, rfl⟩
      rw [Metric.mem_ball'] at hyball
      have hlt_sq : dist c' (φ z) ^ 2 < r' ^ 2 := by
        have h1 : 0 ≤ dist c' (φ z) := dist_nonneg
        nlinarith
      have hc_lt_sq : dist c z ^ 2 < r ^ 2 := by
        rw [hpyth z hzA, hr_sq]
        linarith
      have hc_lt : dist c z < r := by
        nlinarith [dist_nonneg (x := c) (y := z)]
      exact Set.disjoint_left.mp hdisj hzA (Metric.mem_ball'.mpr hc_lt)
  exact Set.ncard_le_ncard_of_injOn mapFace hmapFace_maps hmapFace_inj
    (finite_faces_delaunayNerve A')

private lemma delaunayNerve_faces_ncard_le_seidel_of_affineSpan_eq_top
    {k m : ℕ} {A' : Finset (EuclideanSpace ℝ (Fin k))}
    (hspan : affineSpan ℝ (A' : Set (EuclideanSpace ℝ (Fin k))) = ⊤)
    (hnot_cosph : ¬ EuclideanGeometry.Cospherical (A' : Set (EuclideanSpace ℝ (Fin k))))
    (hm : ∀ T : Finset (EuclideanSpace ℝ (Fin k)),
      (T : Set (EuclideanSpace ℝ (Fin k))) ⊆ (A' : Set (EuclideanSpace ℝ (Fin k))) →
      EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin k))) → T.card ≤ m) :
    (delaunayNerve A').faces.ncard ≤ 2 ^ m * Convex.seidelBound (k + 1) A'.card := by
  classical
  let S_lift : Finset (EuclideanSpace ℝ (Fin (k + 1))) := A'.image paraboloidLift
  let P : Set (EuclideanSpace ℝ (Fin (k + 1))) := convexHull ℝ (S_lift : Set _)
  have hP_coe : P = convexHull ℝ (paraboloidLift '' (A' : Set (EuclideanSpace ℝ (Fin k)))) := by
    dsimp only [P, S_lift]
    rw [Finset.coe_image]
  have hP_poly : Convex.IsPolytope P := ⟨S_lift, rfl⟩
  have hP_int : (interior P).Nonempty := by
    rw [hP_coe]
    exact interior_convexHull_paraboloidLift_nonempty hspan hnot_cosph
  let ℱ : Set (Set (EuclideanSpace ℝ (Fin (k + 1)))) :=
    {F | Convex.IsFacet P F ∧
      ∃ v : EuclideanSpace ℝ (Fin (k + 1)), F = Convex.supportFaceSet P v ∧ v (Fin.last k) ≠ 0}
  have hℱ_sub : ℱ ⊆ {F | Convex.IsFacet P F} := fun _ h ↦ h.1
  have hℱ_fin : ℱ.Finite := hP_poly.finite_facets.subset hℱ_sub
  have hℱ_ncard : ℱ.ncard ≤ Convex.seidelBound (k + 1) A'.card := by
    calc
      ℱ.ncard ≤ {F | Convex.IsFacet P F}.ncard :=
        Set.ncard_le_ncard hℱ_sub hP_poly.finite_facets
      _ ≤ Convex.seidelBound (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1)))) S_lift.card :=
        Convex.ncard_isFacet_convexHull_le S_lift
      _ = Convex.seidelBound (k + 1) S_lift.card := by rw [finrank_euclideanSpace_fin]
      _ ≤ Convex.seidelBound (k + 1) A'.card :=
        Convex.seidelBound_mono_right Finset.card_image_le
  let facePts (F : Set (EuclideanSpace ℝ (Fin (k + 1)))) : Finset A' :=
    Finset.univ.filter fun a : A' ↦ paraboloidLift a.1 ∈ F
  have hfacePts_card : ∀ F ∈ ℱ, (facePts F).card ≤ m := by
    intro F hF
    obtain ⟨-, v, hFv, hv_last⟩ := hF
    have hcosph_pre : EuclideanGeometry.Cospherical
        {x : EuclideanSpace ℝ (Fin k) | paraboloidLift x ∈ F} :=
      cospherical_preimage_paraboloidLift_of_lowerFacet hv_last hFv
    let T : Finset (EuclideanSpace ℝ (Fin k)) := (facePts F).image Subtype.val
    have hTA' : (T : Set (EuclideanSpace ℝ (Fin k))) ⊆ (A' : Set (EuclideanSpace ℝ (Fin k))) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨a, -, rfl⟩
      exact a.2
    have hTcosph : EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin k))) := by
      refine hcosph_pre.subset ?_
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨a, ha, rfl⟩
      exact (Finset.mem_filter.mp ha).2
    have hTcard := hm T hTA' hTcosph
    rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hTcard
  let ℱ_fin : Finset (Set (EuclideanSpace ℝ (Fin (k + 1)))) := hℱ_fin.toFinset
  let cover : Finset (Finset A') := ℱ_fin.biUnion fun F ↦ (facePts F).powerset
  have hsub : (delaunayNerve A').faces ⊆ (cover : Set (Finset A')) := by
    intro τ hτ
    obtain ⟨c, r, hr, hdist, hdisj⟩ := exists_disjoint_ball_of_mem_delaunayNerve hτ
    let u : EuclideanSpace ℝ (Fin (k + 1)) := ((2 : ℝ) • c).snocCoords (-1)
    have hu_last : u (Fin.last k) < 0 := by
      dsimp only [u]
      rw [snocCoords_last]
      linarith
    obtain ⟨F, v, hF_fac, -, -, hFv, hv_neg, hF_sup⟩ :=
      exists_lowerFacet_superset_supportFaceSet hP_poly hP_int hu_last
    have hF_mem : F ∈ ℱ_fin :=
      (Set.Finite.mem_toFinset hℱ_fin).mpr ⟨hF_fac, v, hFv, hv_neg.ne⟩
    have hτ_sub : τ ⊆ facePts F := by
      intro a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, hF_sup ⟨?_, fun y hyP ↦ ?_⟩⟩
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ a.2))
      · have ha_eq : ⟪paraboloidLift a.1, u⟫ = ‖c‖ ^ 2 - r ^ 2 := by
          dsimp only [u]
          rw [inner_paraboloidLift_two_smul_neg_one, dist_comm, hdist a ha]
        have hP_le : P ⊆ (innerSL ℝ u).supportingHalfspace (‖c‖ ^ 2 - r ^ 2) := by
          refine convexHull_min ?_ (ContinuousLinearMap.convex_supportingHalfspace _ _)
          intro w hw
          rw [Finset.mem_coe, Finset.mem_image] at hw
          rcases hw with ⟨z, hzA', rfl⟩
          rw [ContinuousLinearMap.mem_supportingHalfspace_iff, innerSL_apply_apply, real_inner_comm]
          dsimp only [u]
          rw [inner_paraboloidLift_two_smul_neg_one]
          have hz_ge : r ≤ dist z c := by
            by_contra hlt
            rw [not_le, dist_comm] at hlt
            exact Set.disjoint_left.mp hdisj hzA' (Metric.mem_ball'.mpr hlt)
          have hsq : r ^ 2 ≤ dist z c ^ 2 := by nlinarith
          linarith
        have hy_le : ⟪y, u⟫ ≤ ‖c‖ ^ 2 - r ^ 2 := by
          simpa only [ContinuousLinearMap.mem_supportingHalfspace_iff, innerSL_apply_apply,
            real_inner_comm] using hP_le hyP
        linarith
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨F, hF_mem, Finset.mem_powerset.mpr hτ_sub⟩
  have hncard_le : (delaunayNerve A').faces.ncard ≤ cover.card := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub cover.finite_toSet
  have hpow_le : ∀ F ∈ ℱ_fin, ((facePts F).powerset).card ≤ 2 ^ m := by
    intro F hF
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by omega)
      (hfacePts_card F ((Set.Finite.mem_toFinset hℱ_fin).mp hF))
  calc
    (delaunayNerve A').faces.ncard ≤ cover.card := hncard_le
    _ ≤ ∑ F ∈ ℱ_fin, ((facePts F).powerset).card := Finset.card_biUnion_le
    _ ≤ ∑ _F ∈ ℱ_fin, 2 ^ m := Finset.sum_le_sum hpow_le
    _ = ℱ_fin.card * 2 ^ m := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 ^ m * ℱ.ncard := by
      rw [mul_comm, ← Set.ncard_coe_finset ℱ_fin, Set.Finite.coe_toFinset]
    _ ≤ 2 ^ m * Convex.seidelBound (k + 1) A'.card := Nat.mul_le_mul_left _ hℱ_ncard

end UpperBoundProof

/-! ### 3. Delaunay Nerve Upper Bound Theorem and Corollaries -/

section UpperBoundPillar

/-- **Delaunay Nerve Upper Bound Theorem** (Klee 1964; McMullen 1970; Seidel 1995):
for every dimension $d \in \mathbb{N}$, there exists a constant $C > 0$ depending only on $d$ such
that for every finite point set $A \subset \mathbb{R}^d$ in spherical general position (no $d + 2$
cospherical points), the Delaunay nerve `EuclideanSpace.delaunayNerve A` has at most
$C |A|^{\lceil d / 2 \rceil}$ faces, where $\lceil d / 2 \rceil = (d + 1) / 2$. -/
theorem delaunayNerve_card_upper_bound :
    ∀ d : ℕ, ∃ C : ℕ, 0 < C ∧
      ∀ (A : Finset (EuclideanSpace ℝ (Fin d))),
        InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))) →
          (delaunayNerve A).faces.ncard ≤ C * A.card ^ ((d + 1) / 2) := by
  intro d
  let C : ℕ := 2 ^ (d + 1) * (2 * ((d + 1) / 2 + 1))
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun A hA ↦ ?_⟩
  by_cases hcard : A.card ≤ d + 1
  · classical
    rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · have hsub : (delaunayNerve A).faces ⊆
          ((Finset.univ : Finset A).powerset.erase ∅ : Finset (Finset A)) := by
        intro σ hσ
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset]
        exact ⟨(mem_delaunayNerve_iff.mp hσ).1.ne_empty, Finset.subset_univ σ⟩
      have hemp : ((Finset.univ : Finset A).powerset.erase ∅ : Finset (Finset A)).card = 0 := by
        rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
          Finset.card_powerset, Finset.card_univ, Fintype.card_coe, h0]
        norm_num
      have hzero : (delaunayNerve A).faces.ncard = 0 := Nat.le_zero.mp <| by
        simpa only [Set.ncard_coe_finset, hemp] using Set.ncard_le_ncard hsub
      rw [hzero]
      exact Nat.zero_le _
    · have hsub : (delaunayNerve A).faces ⊆ ((Finset.univ : Finset (Finset A)) : Set _) :=
        fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)
      have h2pow : (delaunayNerve A).faces.ncard ≤ 2 ^ A.card := by
        simpa only [Set.ncard_coe_finset, Finset.card_univ, Fintype.card_finset,
          Fintype.card_coe] using Set.ncard_le_ncard hsub
      have hpow_le : 2 ^ A.card ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) hcard
      have hC_ge : 2 ^ (d + 1) ≤ C := by
        dsimp only [C]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have hpowA : 1 ≤ A.card ^ ((d + 1) / 2) := Nat.one_le_pow _ _ hpos
      calc
        (delaunayNerve A).faces.ncard ≤ 2 ^ A.card := h2pow
        _ ≤ 2 ^ (d + 1) := hpow_le
        _ ≤ C := hC_ge
        _ = C * 1 := (Nat.mul_one C).symm
        _ ≤ C * A.card ^ ((d + 1) / 2) := Nat.mul_le_mul_left C hpowA
  · push Not at hcard
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀⟩ := hA_ne
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      vectorSpan ℝ (A : Set (EuclideanSpace ℝ (Fin d)))
    let k : ℕ := Module.finrank ℝ W
    let φ := subspaceProjMap W a₀
    let A' : Finset (EuclideanSpace ℝ (Fin k)) := A.image φ
    have hk_le : k ≤ d := by
      simpa only [k, finrank_euclideanSpace_fin] using Submodule.finrank_le W
    have hA'_card_eq : A'.card = A.card := Finset.card_image_of_injOn fun x hx y hy heq ↦
      subspaceProjMap_injOn W a₀ (vsub_mem_vectorSpan ℝ hx ha₀) (vsub_mem_vectorSpan ℝ hy ha₀) heq
    have hspan : affineSpan ℝ (A' : Set (EuclideanSpace ℝ (Fin k))) = ⊤ := by
      dsimp only [A']
      rw [Finset.coe_image]
      exact affineSpan_image_subspaceProjMap_eq_top ha₀
    have hm : ∀ T : Finset (EuclideanSpace ℝ (Fin k)),
        (T : Set (EuclideanSpace ℝ (Fin k))) ⊆ (A' : Set (EuclideanSpace ℝ (Fin k))) →
        EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin k))) → T.card ≤ d + 1 := by
      classical
      intro T hTA' hTcosph
      let U : Finset (EuclideanSpace ℝ (Fin d)) := A.filter fun a ↦ φ a ∈ T
      have hU_img : U.image φ = T := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, U]
        constructor
        · rintro ⟨a, ⟨_, haT⟩, rfl⟩
          exact haT
        · intro hyT
          have hyA' : y ∈ A' := Finset.mem_coe.mp (hTA' (Finset.mem_coe.mpr hyT))
          rw [Finset.mem_image] at hyA'
          rcases hyA' with ⟨a, haA, rfl⟩
          exact ⟨a, ⟨haA, hyT⟩, rfl⟩
      have hUcosph : EuclideanGeometry.Cospherical (U : Set (EuclideanSpace ℝ (Fin d))) := by
        refine cospherical_of_cospherical_image_subspaceProjMap W a₀
          (fun x hx ↦ vsub_mem_vectorSpan ℝ (Finset.mem_filter.mp hx).1 ha₀) ?_
        rwa [← Finset.coe_image, hU_img]
      have hUcard : U.card ≤ d + 1 := (inSphericalGeneralPosition_iff.mp hA) U
        (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hUcosph
      rw [← hU_img]
      exact Finset.card_image_le.trans hUcard
    have hnot_cosph : ¬ EuclideanGeometry.Cospherical (A' : Set (EuclideanSpace ℝ (Fin k))) := by
      intro hcosph
      have hle := hm A' Set.Subset.rfl hcosph
      omega
    have hseidel_le : Convex.seidelBound (k + 1) A'.card ≤ Convex.seidelBound (d + 1) A.card := by
      rw [hA'_card_eq]
      exact Convex.seidelBound_mono_left (Nat.add_le_add_right hk_le 1)
    have hseidel_pow : Convex.seidelBound (d + 1) A.card ≤
        2 * ((d + 1) / 2 + 1) * A.card ^ ((d + 1) / 2) := by
      have hmax : max 1 A.card = A.card := max_eq_right (by omega)
      simpa only [hmax] using Convex.seidelBound_le_mul_pow (d + 1) A.card
    calc
      (delaunayNerve A).faces.ncard ≤ (delaunayNerve A').faces.ncard :=
        delaunayNerve_faces_ncard_le_image_subspaceProjMap ha₀
      _ ≤ 2 ^ (d + 1) * Convex.seidelBound (k + 1) A'.card :=
        delaunayNerve_faces_ncard_le_seidel_of_affineSpan_eq_top hspan hnot_cosph hm
      _ ≤ 2 ^ (d + 1) * Convex.seidelBound (d + 1) A.card :=
        Nat.mul_le_mul_left _ hseidel_le
      _ ≤ 2 ^ (d + 1) * (2 * ((d + 1) / 2 + 1) * A.card ^ ((d + 1) / 2)) :=
        Nat.mul_le_mul_left _ hseidel_pow
      _ = C * A.card ^ ((d + 1) / 2) := by dsimp only [C]; ring

/-- Ceiling-exponent formulation of `EuclideanSpace.delaunayNerve_card_upper_bound`. -/
theorem delaunayNerve_faces_ncard_le_ceil (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (A : Finset (EuclideanSpace ℝ (Fin d))),
        InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))) →
          (delaunayNerve A).faces.ncard ≤ C * A.card ^ Nat.ceil ((d : ℝ) / 2) := by
  simpa only [← nat_add_one_div_two_eq_ceil d] using delaunayNerve_card_upper_bound d

/-- Every subcomplex $K \le \mathrm{delaunayNerve}(A)$ inherits the asymptotic upper bound
$C_d |A|^{\lceil d / 2 \rceil}$ when $A$ is in spherical general position. -/
theorem ncard_le_of_le_delaunayNerve (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (A : Finset (EuclideanSpace ℝ (Fin d))) (K : AbstractSimplicialComplex A),
        InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))) →
          K ≤ delaunayNerve A →
            K.faces.ncard ≤ C * A.card ^ Nat.ceil ((d : ℝ) / 2) := by
  obtain ⟨C, hC, hbound⟩ := delaunayNerve_faces_ncard_le_ceil d
  refine ⟨C, hC, fun A K hA hK ↦ ?_⟩
  exact (Set.ncard_le_ncard hK (finite_faces_delaunayNerve A)).trans (hbound A hA)

/-- Multiplying by $|A|$ yields the $\mathcal{O}(|A|^{\lceil d / 2 \rceil + 1})$ bound used for
multiparameter filtration size estimates of Delaunay-restricted complexes. -/
theorem delaunayNerve_faces_ncard_mul_le_ceil (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (A : Finset (EuclideanSpace ℝ (Fin d))),
        InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))) →
          (delaunayNerve A).faces.ncard * A.card ≤
            C * A.card ^ (Nat.ceil ((d : ℝ) / 2) + 1) := by
  obtain ⟨C, hC, hbound⟩ := delaunayNerve_faces_ncard_le_ceil d
  refine ⟨C, hC, fun A hA ↦ ?_⟩
  calc
    (delaunayNerve A).faces.ncard * A.card
        ≤ (C * A.card ^ Nat.ceil ((d : ℝ) / 2)) * A.card := Nat.mul_le_mul_right _ (hbound A hA)
    _ = C * (A.card ^ Nat.ceil ((d : ℝ) / 2) * A.card) := Nat.mul_assoc _ _ _
    _ = C * A.card ^ (Nat.ceil ((d : ℝ) / 2) + 1) := by rw [pow_succ]

/-- Subcomplex form of `EuclideanSpace.delaunayNerve_faces_ncard_mul_le_ceil`. -/
theorem ncard_mul_le_of_le_delaunayNerve (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (A : Finset (EuclideanSpace ℝ (Fin d))) (K : AbstractSimplicialComplex A),
        InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))) →
          K ≤ delaunayNerve A →
            K.faces.ncard * A.card ≤ C * A.card ^ (Nat.ceil ((d : ℝ) / 2) + 1) := by
  obtain ⟨C, hC, hbound⟩ := ncard_le_of_le_delaunayNerve d
  refine ⟨C, hC, fun A K hA hK ↦ ?_⟩
  calc
    K.faces.ncard * A.card
        ≤ (C * A.card ^ Nat.ceil ((d : ℝ) / 2)) * A.card :=
          Nat.mul_le_mul_right _ (hbound A K hA hK)
    _ = C * (A.card ^ Nat.ceil ((d : ℝ) / 2) * A.card) := Nat.mul_assoc _ _ _
    _ = C * A.card ^ (Nat.ceil ((d : ℝ) / 2) + 1) := by rw [pow_succ]

end UpperBoundPillar

/-! ### 4. Low-Dimensional Base Cases and Exponential Bound -/

section BaseCases

/-- Unconditional upper bound `(delaunayNerve A).faces.ncard ≤ 2 ^ A.card - 1` in any dimension
(every face is a nonempty subset of $A$). -/
theorem delaunayNerve_faces_ncard_le_two_pow_sub_one {d : ℕ}
    (A : Finset (EuclideanSpace ℝ (Fin d))) :
    (delaunayNerve A).faces.ncard ≤ 2 ^ A.card - 1 := by
  classical
  let P : Finset (Finset A) := (Finset.univ : Finset A).powerset.erase ∅
  have hsub : (delaunayNerve A).faces ⊆ (P : Set (Finset A)) := by
    intro σ hσ
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset]
    exact ⟨(mem_delaunayNerve_iff.mp hσ).1.ne_empty, Finset.subset_univ σ⟩
  have hcard : P.card = 2 ^ A.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
      Finset.card_powerset, Finset.card_univ, Fintype.card_coe]
  simpa only [Set.ncard_coe_finset, hcard] using Set.ncard_le_ncard hsub P.finite_toSet

/-- Unconditional upper bound `(delaunayNerve A).faces.ncard ≤ 2 ^ A.card` in any dimension. -/
theorem delaunayNerve_faces_ncard_le_two_pow {d : ℕ}
    (A : Finset (EuclideanSpace ℝ (Fin d))) :
    (delaunayNerve A).faces.ncard ≤ 2 ^ A.card :=
  (delaunayNerve_faces_ncard_le_two_pow_sub_one A).trans (Nat.sub_le _ _)

/-- Zero-dimensional base case under standard Lean axioms: any finite subset of $\mathbb{R}^0$
has at most $1$ Delaunay face. -/
theorem delaunayNerve_faces_ncard_dim_zero (A : Finset (EuclideanSpace ℝ (Fin 0))) :
    (delaunayNerve A).faces.ncard ≤ 1 := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := by
    refine ⟨fun x y ↦ ?_⟩
    ext i
    exact Fin.elim0 i
  have hA : A.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ ↦ Subsingleton.elim x y
  have hpow : 2 ^ A.card - 1 ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with h0 | h1
    · simp [h0]
    · simp [h1]
  exact (delaunayNerve_faces_ncard_le_two_pow_sub_one A).trans hpow

private lemma fin_one_dist_eq (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

private lemma fin_one_coord_inj :
    Function.Injective (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
  intro x y h
  ext i
  fin_cases i
  exact h

private lemma card_le_two_of_mem_delaunayNerve_dim_one
    {A : Finset (EuclideanSpace ℝ (Fin 1))} {σ : Finset A} (hσ : σ ∈ delaunayNerve A) :
    σ.card ≤ 2 := by
  classical
  obtain ⟨c, r, hr, hdist, -⟩ := exists_disjoint_ball_of_mem_delaunayNerve hσ
  have hinj : Function.Injective (fun a : A ↦ a.1 0) :=
    fin_one_coord_inj.comp Subtype.val_injective
  have hsub : σ.image (fun a : A ↦ a.1 0) ⊆ {c 0 - r, c 0 + r} := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨a, ha, rfl⟩
    have hda : |c 0 - a.1 0| = r := by simpa only [fin_one_dist_eq] using hdist a ha
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases abs_eq hr |>.mp hda with h | h
    · left; linarith
    · right; linarith
  calc
    σ.card = (σ.image (fun a : A ↦ a.1 0)).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ({c 0 - r, c 0 + r} : Finset ℝ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

private lemma no_strictly_between_of_mem_delaunayNerve_dim_one
    {A : Finset (EuclideanSpace ℝ (Fin 1))} {σ : Finset A} (hσ : σ ∈ delaunayNerve A)
    {x y : ℝ} (hx : ∃ a ∈ σ, a.1 0 = x) (hy : ∃ b ∈ σ, b.1 0 = y) (hxy : x < y) :
    ∀ w ∈ A, ¬ (x < w 0 ∧ w 0 < y) := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  obtain ⟨c, r, -, hdist, hdisj⟩ := exists_disjoint_ball_of_mem_delaunayNerve hσ
  have hda : |c 0 - x| = r := by simpa only [fin_one_dist_eq, hax] using hdist a ha
  have hdb : |c 0 - y| = r := by simpa only [fin_one_dist_eq, hby] using hdist b hb
  have hsq : (c 0 - x) ^ 2 = (c 0 - y) ^ 2 := by
    have ha2 := congrArg (fun t : ℝ ↦ t ^ 2) hda
    have hb2 := congrArg (fun t : ℝ ↦ t ^ 2) hdb
    rw [sq_abs] at ha2 hb2
    linarith
  have hprod : (y - x) * (2 * c 0 - x - y) = 0 := by linarith
  have hc0 : c 0 = (x + y) / 2 := by
    have h2 : 2 * c 0 - x - y = 0 := (mul_eq_zero.mp hprod).resolve_left (sub_pos.mpr hxy).ne'
    linarith
  have hr : r = (y - x) / 2 := by
    rw [← hda, hc0]
    have hdiff : (x + y) / 2 - x = (y - x) / 2 := by ring
    rw [hdiff, abs_of_pos (by linarith)]
  intro w hw ⟨hwx, hwy⟩
  have hlt : dist c w < r := by
    rw [fin_one_dist_eq, hc0, hr, abs_lt]
    constructor <;> linarith
  exact Set.disjoint_left.mp hdisj hw (Metric.mem_ball'.mpr hlt)

private noncomputable def minCoord1D {A : Finset (EuclideanSpace ℝ (Fin 1))}
    (σ : Finset A) : ℝ := by
  classical exact if h : σ.Nonempty then (σ.image (fun a : A ↦ a.1 0)).min' (h.image _) else 0

private lemma minCoord1D_eq {A : Finset (EuclideanSpace ℝ (Fin 1))}
    {σ : Finset A} (h : σ.Nonempty) :
    minCoord1D σ = (by classical exact (σ.image (fun a : A ↦ a.1 0)).min' (h.image _)) := by
  classical
  simp only [minCoord1D, h, ↓reduceDIte]

private lemma minCoord1D_mem {A : Finset (EuclideanSpace ℝ (Fin 1))}
    {σ : Finset A} (hσ : σ.Nonempty) :
    minCoord1D σ ∈ (by classical exact A.image fun a : EuclideanSpace ℝ (Fin 1) ↦ a 0) := by
  classical
  have hmin_mem : (σ.image (fun a : A ↦ a.1 0)).min' (hσ.image _) ∈
      σ.image (fun a : A ↦ a.1 0) := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmin_mem with ⟨a, _, ha⟩
  rw [minCoord1D_eq hσ, ← ha]
  exact Finset.mem_image_of_mem _ a.2

/-- One-dimensional base case under standard Lean axioms: for every finite subset
$A \subset \mathbb{R}^1$, the Delaunay nerve `EuclideanSpace.delaunayNerve A` has at most
$2 |A|$ faces. -/
theorem delaunayNerve_faces_ncard_dim_one (A : Finset (EuclideanSpace ℝ (Fin 1))) :
    (delaunayNerve A).faces.ncard ≤ 2 * A.card := by
  classical
  let F : Finset (Finset A) := (finite_faces_delaunayNerve A).toFinset
  let F₁ : Finset (Finset A) := F.filter fun σ ↦ σ.card = 1
  let F₂ : Finset (Finset A) := F.filter fun σ ↦ σ.card = 2
  let S : Finset ℝ := A.image fun a : EuclideanSpace ℝ (Fin 1) ↦ a 0
  have hS_card : S.card = A.card := Finset.card_image_of_injective A fin_one_coord_inj
  have hinjA : Function.Injective (fun a : A ↦ a.1 0) :=
    fin_one_coord_inj.comp Subtype.val_injective
  have hF_sub : F ⊆ F₁ ∪ F₂ := by
    intro σ hσ
    have hmem : σ ∈ delaunayNerve A := (Set.Finite.mem_toFinset _).mp hσ
    have hpos : 1 ≤ σ.card := Finset.card_pos.mpr (mem_delaunayNerve_iff.mp hmem).1
    have hle2 : σ.card ≤ 2 := card_le_two_of_mem_delaunayNerve_dim_one hmem
    simp only [Finset.mem_union, Finset.mem_filter, F₁, F₂]
    rcases (by omega : σ.card = 1 ∨ σ.card = 2) with hcard | hcard
    · exact Or.inl ⟨hσ, hcard⟩
    · exact Or.inr ⟨hσ, hcard⟩
  have hF₁_maps : ∀ σ ∈ F₁, minCoord1D σ ∈ S := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hmem : σ ∈ delaunayNerve A := (Set.Finite.mem_toFinset _).mp hσ.1
    exact minCoord1D_mem (mem_delaunayNerve_iff.mp hmem).1
  have hF₁_inj : Set.InjOn (minCoord1D (A := A)) (F₁ : Set (Finset A)) := by
    intro σ₁ h₁ σ₂ h₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    have hne₁ : σ₁.Nonempty := Finset.card_pos.mp (by omega)
    have hne₂ : σ₂.Nonempty := Finset.card_pos.mp (by omega)
    have hcard₁ : (σ₁.image (fun a : A ↦ a.1 0)).card = 1 := by
      rw [Finset.card_image_of_injective _ hinjA, h₁.2]
    have hcard₂ : (σ₂.image (fun a : A ↦ a.1 0)).card = 1 := by
      rw [Finset.card_image_of_injective _ hinjA, h₂.2]
    obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp hcard₁
    obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp hcard₂
    have hm₁ : minCoord1D σ₁ = x₁ := by
      simp only [minCoord1D_eq hne₁, hx₁, Finset.min'_singleton]
    have hm₂ : minCoord1D σ₂ = x₂ := by
      simp only [minCoord1D_eq hne₂, hx₂, Finset.min'_singleton]
    have himg : σ₁.image (fun a : A ↦ a.1 0) = σ₂.image (fun a : A ↦ a.1 0) := by
      rw [hx₁, hx₂, ← hm₁, ← hm₂, heq]
    exact Finset.image_injective hinjA himg
  have hF₁_le : F₁.card ≤ A.card := by
    rw [← hS_card]
    exact Finset.card_le_card_of_injOn minCoord1D (fun σ hσ ↦ hF₁_maps σ hσ) hF₁_inj
  have hF₂_maps : ∀ σ ∈ F₂, minCoord1D σ ∈ S := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hmem : σ ∈ delaunayNerve A := (Set.Finite.mem_toFinset _).mp hσ.1
    exact minCoord1D_mem (mem_delaunayNerve_iff.mp hmem).1
  have hF₂_inj : Set.InjOn (minCoord1D (A := A)) (F₂ : Set (Finset A)) := by
    intro σ₁ h₁ σ₂ h₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    have hm₁ : σ₁ ∈ delaunayNerve A := (Set.Finite.mem_toFinset _).mp h₁.1
    have hm₂ : σ₂ ∈ delaunayNerve A := (Set.Finite.mem_toFinset _).mp h₂.1
    have hne₁ : σ₁.Nonempty := (mem_delaunayNerve_iff.mp hm₁).1
    have hne₂ : σ₂.Nonempty := (mem_delaunayNerve_iff.mp hm₂).1
    let x := minCoord1D σ₁
    let y₁ := (σ₁.image (fun a : A ↦ a.1 0)).max' (hne₁.image _)
    let y₂ := (σ₂.image (fun a : A ↦ a.1 0)).max' (hne₂.image _)
    have hx_eq₁ : (σ₁.image (fun a : A ↦ a.1 0)).min' (hne₁.image _) = x :=
      (minCoord1D_eq hne₁).symm
    have hx_eq₂ : (σ₂.image (fun a : A ↦ a.1 0)).min' (hne₂.image _) = x := by
      rw [← minCoord1D_eq hne₂, ← heq]
    have hpair_eq : ∀ (τ : Finset A) (hne : τ.Nonempty) (hcard : τ.card = 2),
        { (τ.image (fun a : A ↦ a.1 0)).min' (hne.image _),
          (τ.image (fun a : A ↦ a.1 0)).max' (hne.image _) } =
          τ.image (fun a : A ↦ a.1 0) ∧
        (τ.image (fun a : A ↦ a.1 0)).min' (hne.image _) <
          (τ.image (fun a : A ↦ a.1 0)).max' (hne.image _) := by
      intro τ hne hcard
      have hc2 : (τ.image (fun a : A ↦ a.1 0)).card = 2 := by
        rw [Finset.card_image_of_injective _ hinjA, hcard]
      have hlt : (τ.image (fun a : A ↦ a.1 0)).min' (hne.image _) <
          (τ.image (fun a : A ↦ a.1 0)).max' (hne.image _) := by
        by_contra hle
        have hle' : (τ.image (fun a : A ↦ a.1 0)).max' (hne.image _) ≤
            (τ.image (fun a : A ↦ a.1 0)).min' (hne.image _) := not_lt.mp hle
        have h1 : (τ.image (fun a : A ↦ a.1 0)).card ≤ 1 :=
          Finset.card_le_one.mpr fun u hu v hv ↦ by
          have hu1 := Finset.min'_le _ _ hu
          have hu2 := Finset.le_max' _ _ hu
          have hv1 := Finset.min'_le _ _ hv
          have hv2 := Finset.le_max' _ _ hv
          linarith
        omega
      have hsub : { (τ.image (fun a : A ↦ a.1 0)).min' (hne.image _),
          (τ.image (fun a : A ↦ a.1 0)).max' (hne.image _) } ⊆
          τ.image (fun a : A ↦ a.1 0) := by
        intro u hu
        rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.min'_mem _ _
        · exact Finset.max'_mem _ _
      have hcard_pair : ({ (τ.image (fun a : A ↦ a.1 0)).min' (hne.image _),
          (τ.image (fun a : A ↦ a.1 0)).max' (hne.image _) } : Finset ℝ).card = 2 :=
        Finset.card_pair hlt.ne
      exact ⟨Finset.eq_of_subset_of_card_le hsub (by rw [hc2, hcard_pair]), hlt⟩
    obtain ⟨himg₁, hlt₁⟩ := hpair_eq σ₁ hne₁ h₁.2
    obtain ⟨himg₂, hlt₂⟩ := hpair_eq σ₂ hne₂ h₂.2
    change { (σ₁.image (fun a : A ↦ a.1 0)).min' (hne₁.image _), y₁ } =
        σ₁.image (fun a : A ↦ a.1 0) at himg₁
    change { (σ₂.image (fun a : A ↦ a.1 0)).min' (hne₂.image _), y₂ } =
        σ₂.image (fun a : A ↦ a.1 0) at himg₂
    change (σ₁.image (fun a : A ↦ a.1 0)).min' (hne₁.image _) < y₁ at hlt₁
    change (σ₂.image (fun a : A ↦ a.1 0)).min' (hne₂.image _) < y₂ at hlt₂
    rw [hx_eq₁] at himg₁ hlt₁
    rw [hx_eq₂] at himg₂ hlt₂
    have hy₁_mem : y₁ ∈ σ₁.image (fun a : A ↦ a.1 0) := Finset.max'_mem _ _
    have hy₂_mem : y₂ ∈ σ₂.image (fun a : A ↦ a.1 0) := Finset.max'_mem _ _
    have hx₁_mem : x ∈ σ₁.image (fun a : A ↦ a.1 0) := by
      rw [← hx_eq₁]; exact Finset.min'_mem _ _
    have hx₂_mem : x ∈ σ₂.image (fun a : A ↦ a.1 0) := by
      rw [← hx_eq₂]; exact Finset.min'_mem _ _
    rcases Finset.mem_image.mp hy₁_mem with ⟨b₁, hb₁, hby₁⟩
    rcases Finset.mem_image.mp hy₂_mem with ⟨b₂, hb₂, hby₂⟩
    rcases Finset.mem_image.mp hx₁_mem with ⟨a₁, ha₁, hax₁⟩
    rcases Finset.mem_image.mp hx₂_mem with ⟨a₂, ha₂, hax₂⟩
    have hnot₁ : ¬ y₁ < y₂ := fun hlt ↦
      no_strictly_between_of_mem_delaunayNerve_dim_one hm₂
        ⟨a₂, ha₂, hax₂⟩ ⟨b₂, hb₂, hby₂⟩ hlt₂ b₁.1 b₁.2 ⟨hby₁ ▸ hlt₁, hby₁ ▸ hlt⟩
    have hnot₂ : ¬ y₂ < y₁ := fun hlt ↦
      no_strictly_between_of_mem_delaunayNerve_dim_one hm₁
        ⟨a₁, ha₁, hax₁⟩ ⟨b₁, hb₁, hby₁⟩ hlt₁ b₂.1 b₂.2 ⟨hby₂ ▸ hlt₂, hby₂ ▸ hlt⟩
    have hy_eq : y₁ = y₂ := le_antisymm (not_lt.mp hnot₂) (not_lt.mp hnot₁)
    have himg : σ₁.image (fun a : A ↦ a.1 0) = σ₂.image (fun a : A ↦ a.1 0) := by
      rw [← himg₁, ← himg₂, hy_eq]
    exact Finset.image_injective hinjA himg
  have hF₂_le : F₂.card ≤ A.card := by
    rw [← hS_card]
    exact Finset.card_le_card_of_injOn minCoord1D (fun σ hσ ↦ hF₂_maps σ hσ) hF₂_inj
  have hF_ncard : (delaunayNerve A).faces.ncard = F.card := by
    rw [← Set.ncard_coe_finset F, Set.Finite.coe_toFinset]
  calc
    (delaunayNerve A).faces.ncard = F.card := hF_ncard
    _ ≤ (F₁ ∪ F₂).card := Finset.card_le_card hF_sub
    _ ≤ F₁.card + F₂.card := Finset.card_union_le _ _
    _ ≤ A.card + A.card := Nat.add_le_add hF₁_le hF₂_le
    _ = 2 * A.card := (two_mul _).symm

end BaseCases

/-! ### 5. Cocircular Sharpness Counterexamples for `d ≥ 2` -/

section Sharpness

/-- Finite configuration of $m$ distinct points in $\mathbb{R}^d$ ($d \ge 2$) lying on the unit
circle $S^1 \subset \mathbb{R}^2 \times \{0\}^{d-2} \subset \mathbb{R}^d$, parametrized by
$(\cos \theta_k, \sin \theta_k, 0, \dots, 0)$ with $\theta_k = \frac{k+1}{m+1}\pi \in (0, \pi)$. -/
noncomputable def cocircularPoints (d m : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (Finset.univ : Finset (Fin m)).image fun k : Fin m ↦
    WithLp.toLp 2 (fun i : Fin d ↦
      let θ : ℝ := ((k.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * Real.pi
      if i.1 = 0 then Real.cos θ else if i.1 = 1 then Real.sin θ else 0)

/-- Definitional unfolding of `EuclideanSpace.cocircularPoints`. -/
theorem cocircularPoints_def (d m : ℕ) :
    cocircularPoints d m = by
      classical
      exact (Finset.univ : Finset (Fin m)).image fun k : Fin m ↦
        WithLp.toLp 2 (fun i : Fin d ↦
          let θ : ℝ := ((k.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * Real.pi
          if i.1 = 0 then Real.cos θ else if i.1 = 1 then Real.sin θ else 0) :=
  rfl

/-- Membership characterization for `EuclideanSpace.cocircularPoints`. -/
theorem mem_cocircularPoints_iff {d m : ℕ} {a : EuclideanSpace ℝ (Fin d)} :
    a ∈ cocircularPoints d m ↔
      ∃ k : Fin m,
        WithLp.toLp 2 (fun i : Fin d ↦
          let θ : ℝ := ((k.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * Real.pi
          if i.1 = 0 then Real.cos θ else if i.1 = 1 then Real.sin θ else 0) = a := by
  classical
  simp only [cocircularPoints, Finset.mem_image, Finset.mem_univ, true_and]

/-- For $d \ge 2$, the cocircular configuration `EuclideanSpace.cocircularPoints d m` has exact
cardinality $m$. -/
theorem card_cocircularPoints {d m : ℕ} (hd : 2 ≤ d) : (cocircularPoints d m).card = m := by
  classical
  have hinj : Function.Injective (fun k : Fin m ↦
      WithLp.toLp 2 (fun i : Fin d ↦
        let θ : ℝ := ((k.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * Real.pi
        if i.1 = 0 then Real.cos θ else if i.1 = 1 then Real.sin θ else 0)) := by
    let f : Fin m → ℝ := fun k ↦ ((k.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * Real.pi
    have hf_mem : ∀ k : Fin m, f k ∈ Set.Icc (0 : ℝ) Real.pi := fun k ↦ by
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hk_pos : (0 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
      have hk_le : ((k.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hm1]
        exact_mod_cast (Nat.succ_le_of_lt k.2).trans (Nat.le_succ m)
      exact ⟨mul_nonneg hk_pos Real.pi_pos.le,
        (mul_le_mul_of_nonneg_right hk_le Real.pi_pos.le).trans_eq (one_mul _)⟩
    intro j k heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) heq
    dsimp only at h0
    simp only [↓reduceIte] at h0
    have hcos : Real.cos (f j) = Real.cos (f k) := h0
    have hfeq : f j = f k := Real.strictAntiOn_cos.injOn (hf_mem j) (hf_mem k) hcos
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnat : ((j.1 + 1 : ℕ) : ℝ) = ((k.1 + 1 : ℕ) : ℝ) := by
      have h1 : ((j.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) =
          ((k.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) :=
        mul_right_cancel₀ Real.pi_pos.ne' hfeq
      exact div_left_inj₀ hm1 |>.mp h1
    exact Fin.ext (by exact_mod_cast Nat.succ_injective (by exact_mod_cast hnat))
  simpa only [cocircularPoints, Finset.card_univ, Fintype.card_fin] using
    Finset.card_image_of_injective Finset.univ hinj

/-- For $d \ge 2$, every point of `EuclideanSpace.cocircularPoints d m` lies on the unit sphere
around the origin. -/
theorem norm_mem_cocircularPoints {d m : ℕ} (hd : 2 ≤ d)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ cocircularPoints d m) : ‖a‖ = 1 := by
  obtain ⟨k, rfl⟩ := mem_cocircularPoints_iff.mp ha
  let θ : ℝ := ((k.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * Real.pi
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp only [i₀, i₁] at hval
    omega
  have hsq : ‖WithLp.toLp 2 (fun i : Fin d ↦
      if i.1 = 0 then Real.cos θ else if i.1 = 1 then Real.sin θ else 0)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let S : Finset (Fin d) := {i₀, i₁}
    have hsum : (∑ i : Fin d, ‖(WithLp.toLp 2 (fun j : Fin d ↦
          if j.1 = 0 then Real.cos θ else if j.1 = 1 then Real.sin θ else 0)) i‖ ^ 2) =
        ∑ i ∈ S, ‖(WithLp.toLp 2 (fun j : Fin d ↦
          if j.1 = 0 then Real.cos θ else if j.1 = 1 then Real.sin θ else 0)) i‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
      have hne0 : i.1 ≠ 0 := fun h0 ↦
        hiS (Finset.mem_insert.mpr (Or.inl (Fin.ext h0)))
      have hne1 : i.1 ≠ 1 := fun h1 ↦
        hiS (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h1)))
      simp [hne0, hne1]
    rw [hsum, Finset.sum_pair hi01]
    simp only [Real.norm_eq_abs, sq_abs, i₀, i₁]
    simp only [↓reduceIte, Nat.one_ne_zero]
    exact Real.cos_sq_add_sin_sq θ
  have hnonneg : 0 ≤ ‖WithLp.toLp 2 (fun i : Fin d ↦
      if i.1 = 0 then Real.cos θ else if i.1 = 1 then Real.sin θ else 0)‖ := norm_nonneg _
  nlinarith

/-- For $d \ge 2$, the origin $0 \in \mathbb{R}^d$ belongs to the closed Voronoi cell of every site
in `EuclideanSpace.cocircularPoints d m`. -/
theorem zero_mem_voronoiCell_cocircularPoints {d m : ℕ} (hd : 2 ≤ d)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ cocircularPoints d m) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      Metric.voronoiCell (cocircularPoints d m : Set (EuclideanSpace ℝ (Fin d))) a := by
  rw [Metric.mem_voronoiCell_iff]
  intro z hz
  rw [dist_zero_left, dist_zero_left, norm_mem_cocircularPoints hd ha,
    norm_mem_cocircularPoints hd hz]

/-- For $d \ge 2$, the Delaunay nerve of `EuclideanSpace.cocircularPoints d m` is the full
abstract simplicial complex `⊤`. -/
theorem delaunayNerve_cocircularPoints_eq_top {d m : ℕ} (hd : 2 ≤ d) :
    delaunayNerve (cocircularPoints d m) = ⊤ := by
  refine le_antisymm le_top fun σ hσ ↦ ?_
  change σ ∈ (⊤ : AbstractSimplicialComplex (cocircularPoints d m)) at hσ
  rw [TauCeti.AbstractSimplicialComplex.mem_top_iff] at hσ
  change σ ∈ delaunayNerve (cocircularPoints d m)
  rw [mem_delaunayNerve_iff]
  refine ⟨hσ, 0, Set.mem_iInter₂.mpr fun a _ ↦ ?_⟩
  exact zero_mem_voronoiCell_cocircularPoints hd a.2

/-- Exact face count under standard Lean axioms: for $d \ge 2$,
`(delaunayNerve (cocircularPoints d m)).faces.ncard = 2 ^ m - 1`. -/
theorem delaunayNerve_cocircularPoints_faces_ncard {d m : ℕ} (hd : 2 ≤ d) :
    (delaunayNerve (cocircularPoints d m)).faces.ncard = 2 ^ m - 1 := by
  classical
  rw [delaunayNerve_cocircularPoints_eq_top hd]
  let P : Finset (Finset (cocircularPoints d m)) :=
    (Finset.univ : Finset (cocircularPoints d m)).powerset.erase ∅
  have hfaces : (⊤ : AbstractSimplicialComplex (cocircularPoints d m)).faces = (P : Set _) := by
    ext σ
    change σ ∈ (⊤ : AbstractSimplicialComplex (cocircularPoints d m)) ↔ σ ∈ P
    rw [TauCeti.AbstractSimplicialComplex.mem_top_iff, Finset.mem_erase, Finset.mem_powerset]
    exact ⟨fun hne ↦ ⟨hne.ne_empty, Finset.subset_univ _⟩,
      fun ⟨hne, _⟩ ↦ Finset.nonempty_iff_ne_empty.mpr hne⟩
  rw [hfaces, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
    Finset.card_powerset, Finset.card_univ, Fintype.card_coe, card_cocircularPoints hd]

/-- For $d \ge 2$ and $m \ge d + 2$, `EuclideanSpace.cocircularPoints d m` violates
`EuclideanSpace.InSphericalGeneralPosition`. -/
theorem not_inSphericalGeneralPosition_cocircularPoints {d m : ℕ} (hd : 2 ≤ d) (hm : d + 2 ≤ m) :
    ¬ InSphericalGeneralPosition
      (cocircularPoints d m : Set (EuclideanSpace ℝ (Fin d))) := by
  intro h
  have hcosph : EuclideanGeometry.Cospherical
      (cocircularPoints d m : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [EuclideanGeometry.cospherical_def]
    refine ⟨0, 1, fun p hp ↦ ?_⟩
    rw [dist_zero_right]
    exact norm_mem_cocircularPoints hd hp
  have hle := (inSphericalGeneralPosition_iff.mp h) (cocircularPoints d m) Set.Subset.rfl hcosph
  rw [card_cocircularPoints hd] at hle
  omega

private lemma sq_lt_two_pow_of_five_le : ∀ n : ℕ, 5 ≤ n → n ^ 2 < 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by norm_num
  | n + 6, _ => by
    have ih := sq_lt_two_pow_of_five_le (n + 5) (by omega)
    have h2 : 2 * (n + 5) + 1 < (n + 5) ^ 2 := by nlinarith
    calc
      (n + 6) ^ 2 = (n + 5) ^ 2 + (2 * (n + 5) + 1) := by ring
      _ < (n + 5) ^ 2 + (n + 5) ^ 2 := Nat.add_lt_add_left h2 _
      _ < 2 ^ (n + 5) + 2 ^ (n + 5) := Nat.add_lt_add ih ih
      _ = 2 ^ (n + 6) := by rw [pow_succ]; ring

/-- Hypothesis-sharpness theorem under standard Lean axioms: for every dimension $d \ge 2$,
dropping `EuclideanSpace.InSphericalGeneralPosition` breaks every polynomial face bound on
`EuclideanSpace.delaunayNerve A`. -/
theorem not_polynomial_bound_delaunayNerve {d : ℕ} (hd : 2 ≤ d) :
    ∀ C p : ℕ, ∃ A : Finset (EuclideanSpace ℝ (Fin d)),
      ¬ ((delaunayNerve A).faces.ncard ≤ C * A.card ^ p) := by
  intro C p
  let k : ℕ := C + p + 5
  have hk5 : 5 ≤ k := by omega
  have hksq : k ^ 2 < 2 ^ k := sq_lt_two_pow_of_five_le k hk5
  have hexp_lt : C + k * p + 1 < 2 ^ k := by
    have hp1 : p + 1 ≤ k := by omega
    have h1 : C + k * p + 1 ≤ k + k * p := by omega
    have h2 : k + k * p = k * (p + 1) := by ring
    have h3 : k * (p + 1) ≤ k * k := Nat.mul_le_mul_left k hp1
    have h4 : k * k = k ^ 2 := (sq k).symm
    omega
  let m : ℕ := 2 ^ k
  have hC_lt : C < 2 ^ C := Nat.lt_two_pow_self
  have hm_pow : C * m ^ p + 1 < 2 ^ m := by
    have hmul : C * m ^ p ≤ 2 ^ C * (2 ^ k) ^ p :=
      Nat.mul_le_mul_right _ hC_lt.le
    have hpow_eq : 2 ^ C * (2 ^ k) ^ p = 2 ^ (C + k * p) := by
      rw [← pow_mul, ← pow_add]
    have hadd1 : 2 ^ (C + k * p) + 1 ≤ 2 ^ (C + k * p + 1) := by
      have hpos : 1 ≤ 2 ^ (C + k * p) := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    have hpow_lt : 2 ^ (C + k * p + 1) < 2 ^ m :=
      Nat.pow_lt_pow_right (by omega) hexp_lt
    omega
  refine ⟨cocircularPoints d m, ?_⟩
  rw [delaunayNerve_cocircularPoints_faces_ncard hd, card_cocircularPoints hd]
  omega

end Sharpness

end EuclideanSpace
