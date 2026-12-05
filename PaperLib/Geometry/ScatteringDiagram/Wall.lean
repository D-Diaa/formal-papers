module

public import PaperLib.Geometry.ScatteringDiagram.BrokenLine
public import PaperLib.Geometry.ScatteringDiagram.PronilpotentGroup
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Map

import TauCeti.LinearAlgebra.AffineSpace.Transverse

/-!
# Polyhedral Walls, Scattering Diagrams, and Admissible Paths
Rational-normal codimension-one polyhedral walls in a real normed vector space carrying an integral
lattice, scattering diagrams over positively graded Lie algebras equipped with directed wall spaces,
order-`k` support and singular locus, admissible segments and polygonal paths, and wall-crossing
signs.

## Main declarations
* `TauCeti.DirectedWallSpaces.truncated`, `TauCeti.truncatedTotalWallSubmodule`,
  `TauCeti.lie_eq_zero_of_mem_truncatedTotalWallSubmodule_of_ker_eq`
* `TauCeti.ScatteringWall`, `TauCeti.ScatteringWall.ofHyperplane`,
  `TauCeti.ScatteringWall.ofHalfHyperplane`, `TauCeti.ScatteringWall.reverseCoorientation`,
  `TauCeti.ScatteringWall.merge`
* `TauCeti.ScatteringDiagram`, `TauCeti.ScatteringDiagram.activeIndices`,
  `TauCeti.ScatteringDiagram.activeIndicesAt`, `TauCeti.ScatteringDiagram.orderSupport`,
  `TauCeti.ScatteringDiagram.orderSingularLocus`,
  `TauCeti.ScatteringDiagram.IsOrderAdmissibleSegment`,
  `TauCeti.ScatteringDiagram.crossingParams`,
  `TauCeti.ScatteringDiagram.IsOrderAdmissiblePath`, `TauCeti.ScatteringDiagram.IsAdmissiblePath`
* `TauCeti.wallCrossingSign`, `TauCeti.exists_nontrivial_planar_scatteringDiagram_admissiblePath`
-/

@[expose] public section

open Set
open scoped DirectSum

namespace TauCeti

/-! ### 1. Truncated Directed Wall Spaces and Total Wall Submodules -/

section TruncatedWallSpaces
variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {Λ R L : Type*} [AddCommMonoid Λ]
  [CommRing R] [LieRing L] [LieAlgebra R L] {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L}
  [GradedLieAlgebra ℒ]
/-- Pushed-forward directed wall-space datum on the order-`k` truncation `d.truncatedLie ℒ k`. -/
noncomputable def DirectedWallSpaces.truncated (H : DirectedWallSpaces ρ ℒ)
    (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ] (k : ℕ) :
    DirectedWallSpaces ρ (d.truncatedGrading ℒ k) :=
  H.map (d.degreeIdeal ℒ k).mkQ (d.truncatedGrading ℒ k) fun n ↦ by
    rw [LieIdeal.coe_mkQ, d.truncatedGrading_eq]

/-- Definitional expansion of `DirectedWallSpaces.truncated`. -/
theorem DirectedWallSpaces.truncated_def (H : DirectedWallSpaces ρ ℒ) (d : PositiveDegrees Γ)
    [IsPositiveGrading d ℒ] (k : ℕ) :
    H.truncated d k = H.map (d.degreeIdeal ℒ k).mkQ (d.truncatedGrading ℒ k) fun n ↦ by
      rw [LieIdeal.coe_mkQ, d.truncatedGrading_eq] := rfl

/-- Wall submodule of `H.truncated d k` is the quotient image of `H.wall n m`. -/
@[simp, grind =] theorem DirectedWallSpaces.truncated_wall (H : DirectedWallSpaces ρ ℒ)
    (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ] (k : ℕ) (n : Γ) (m : Λ →+ ℤ) :
    (H.truncated d k).wall n m = (H.wall n m).map (d.degreeIdeal ℒ k).mkQ.toLinearMap := by
  rw [DirectedWallSpaces.truncated_def, H.map_wall]

/-- Membership in `(H.truncated d k).wall n m` holds iff a preimage lies in `H.wall n m`. -/
theorem DirectedWallSpaces.mem_truncated_wall_iff {H : DirectedWallSpaces ρ ℒ}
    {d : PositiveDegrees Γ} [IsPositiveGrading d ℒ] {k : ℕ} {n : Γ} {m : Λ →+ ℤ}
    {y : d.truncatedLie ℒ k} :
    y ∈ (H.truncated d k).wall n m ↔ ∃ x ∈ H.wall n m, LieSubmodule.Quotient.mk x = y := by
  rw [DirectedWallSpaces.truncated_wall, Submodule.mem_map]; rfl

/-- Total wall `R`-submodule `𝒲_{≤ k}(•, m) = ∑_{n ∈ Γ} 𝒲_{≤ k}(n, m)` in `d.truncatedLie ℒ k`. -/
noncomputable def truncatedTotalWallSubmodule (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
    (H : DirectedWallSpaces ρ ℒ) (k : ℕ) (m : Λ →+ ℤ) : Submodule R (d.truncatedLie ℒ k) :=
  ⨆ n : Γ, (H.truncated d k).wall n m

/-- Definitional expansion of `truncatedTotalWallSubmodule`. -/
theorem truncatedTotalWallSubmodule_def (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
    (H : DirectedWallSpaces ρ ℒ) (k : ℕ) (m : Λ →+ ℤ) :
    truncatedTotalWallSubmodule d H k m = ⨆ n : Γ, (H.truncated d k).wall n m := rfl

/-- Each homogeneous truncated wall space lies in `truncatedTotalWallSubmodule d H k m`. -/
theorem le_truncatedTotalWallSubmodule (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
    (H : DirectedWallSpaces ρ ℒ) (k : ℕ) (n : Γ) (m : Λ →+ ℤ) :
    (H.truncated d k).wall n m ≤ truncatedTotalWallSubmodule d H k m :=
  le_iSup (fun n' ↦ (H.truncated d k).wall n' m) n

/-- Order-`k` projection of `CompletedLie.ofLie x` (`x ∈ H.wall n m`) lies in the total wall. -/
theorem proj_ofLie_mem_truncatedTotalWallSubmodule (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
    (H : DirectedWallSpaces ρ ℒ) {n : Γ} {m : Λ →+ ℤ} {x : L} (hx : x ∈ H.wall n m) (k : ℕ) :
    (CompletedLie.ofLie (d := d) (ℒ := ℒ) x).proj k ∈ truncatedTotalWallSubmodule d H k m :=
  le_truncatedTotalWallSubmodule d H k n m
    (DirectedWallSpaces.mem_truncated_wall_iff.mpr ⟨x, hx, rfl⟩)

/-- Zero normal has trivial truncated total wall submodule `⊥`. -/
@[simp, grind =] theorem truncatedTotalWallSubmodule_zero_normal (d : PositiveDegrees Γ)
    [IsPositiveGrading d ℒ] (H : DirectedWallSpaces ρ ℒ) (k : ℕ) :
    truncatedTotalWallSubmodule d H k 0 = ⊥ :=
  iSup_eq_bot.mpr fun n ↦ (H.truncated d k).zero_normal n

/-- Nonzero integer rescaling of the normal preserves `truncatedTotalWallSubmodule`. -/
theorem truncatedTotalWallSubmodule_rescale (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
    (H : DirectedWallSpaces ρ ℒ) (k : ℕ) (m : Λ →+ ℤ) {c : ℤ} (hc : c ≠ 0) :
    truncatedTotalWallSubmodule d H k (c • m) = truncatedTotalWallSubmodule d H k m :=
  iSup_congr fun n ↦ (H.truncated d k).rescale n m c hc

/-- Negating the normal leaves `truncatedTotalWallSubmodule` unchanged. -/
@[simp, grind =] theorem truncatedTotalWallSubmodule_neg (d : PositiveDegrees Γ)
    [IsPositiveGrading d ℒ] (H : DirectedWallSpaces ρ ℒ) (k : ℕ) (m : Λ →+ ℤ) :
    truncatedTotalWallSubmodule d H k (-m) = truncatedTotalWallSubmodule d H k m := by
  rw [show -m = (-1 : ℤ) • m by simp, truncatedTotalWallSubmodule_rescale d H k m (by decide)]

/-- Truncation transitions carry `truncatedTotalWallSubmodule` at cutoff `l` into cutoff `k`. -/
theorem truncationMap_mem_truncatedTotalWallSubmodule {d : PositiveDegrees Γ}
    [IsPositiveGrading d ℒ] {H : DirectedWallSpaces ρ ℒ} {k l : ℕ} (h : k ≤ l) {m : Λ →+ ℤ}
    {x : d.truncatedLie ℒ l} (hx : x ∈ truncatedTotalWallSubmodule d H l m) :
    d.truncationMap ℒ h x ∈ truncatedTotalWallSubmodule d H k m := by
  rw [truncatedTotalWallSubmodule_def] at hx
  refine Submodule.iSup_induction _
    (motive := fun x ↦ d.truncationMap ℒ h x ∈ truncatedTotalWallSubmodule d H k m) hx
    (fun _ _ hy ↦ ?_) (by simp) (fun _ _ hy hz ↦ by rw [map_add]; exact add_mem hy hz)
  obtain ⟨w, hw, rfl⟩ := DirectedWallSpaces.mem_truncated_wall_iff.mp hy
  rw [d.truncationMap_mk ℒ h w]; exact proj_ofLie_mem_truncatedTotalWallSubmodule d H hw k

/-- Elements of `truncatedTotalWallSubmodule` sharing the same normal commute. -/
theorem lie_eq_zero_of_mem_truncatedTotalWallSubmodule_same {d : PositiveDegrees Γ}
    [IsPositiveGrading d ℒ] {H : DirectedWallSpaces ρ ℒ} {k : ℕ} {m : Λ →+ ℤ}
    {x y : d.truncatedLie ℒ k} (hx : x ∈ truncatedTotalWallSubmodule d H k m)
    (hy : y ∈ truncatedTotalWallSubmodule d H k m) : ⁅x, y⁆ = 0 := by
  rw [truncatedTotalWallSubmodule_def] at hx hy
  refine Submodule.iSup_induction _ (motive := fun x ↦ ⁅x, y⁆ = 0) hx (fun _ u hu ↦ ?_) (by simp)
    fun _ _ h₁ h₂ ↦ by rw [add_lie, h₁, h₂, add_zero]
  refine Submodule.iSup_induction _ (motive := fun y ↦ ⁅u, y⁆ = 0) hy
    (fun _ _ hv ↦ (H.truncated d k).lie_eq_zero_of_same_normal hu hv) (by simp)
    fun _ _ h₁ h₂ ↦ by rw [lie_add, h₁, h₂, add_zero]

/-- Elements of `truncatedTotalWallSubmodule` with rationally proportional normals commute. -/
theorem lie_eq_zero_of_mem_truncatedTotalWallSubmodule_of_proportional {d : PositiveDegrees Γ}
    [IsPositiveGrading d ℒ] {H : DirectedWallSpaces ρ ℒ} {k : ℕ} {m₁ m₂ : Λ →+ ℤ}
    {x y : d.truncatedLie ℒ k} (hx : x ∈ truncatedTotalWallSubmodule d H k m₁)
    (hy : y ∈ truncatedTotalWallSubmodule d H k m₂) {c e : ℤ} (hc : c ≠ 0) (he : e ≠ 0)
    (hprop : c • m₁ = e • m₂) : ⁅x, y⁆ = 0 :=
  lie_eq_zero_of_mem_truncatedTotalWallSubmodule_same (m := c • m₁)
    (by rwa [truncatedTotalWallSubmodule_rescale d H k m₁ hc])
    (by rwa [hprop, truncatedTotalWallSubmodule_rescale d H k m₂ he])
end TruncatedWallSpaces

section TruncatedWallSpacesGroup
variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {Λ R L : Type*} [AddCommGroup Λ]
  [CommRing R] [LieRing L] [LieAlgebra R L] {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L}
  [GradedLieAlgebra ℒ]
/-- Integral normals with equal kernels determine the same `truncatedTotalWallSubmodule`. -/
theorem truncatedTotalWallSubmodule_eq_of_ker_eq (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
    (H : DirectedWallSpaces ρ ℒ) (k : ℕ) {m₁ m₂ : Λ →+ ℤ} (hker : m₁.ker = m₂.ker) :
    truncatedTotalWallSubmodule d H k m₁ = truncatedTotalWallSubmodule d H k m₂ :=
  iSup_congr fun n ↦ (H.truncated d k).wall_eq_of_ker_eq n hker

/-- Elements of `truncatedTotalWallSubmodule` whose normals have the same kernel commute. -/
theorem lie_eq_zero_of_mem_truncatedTotalWallSubmodule_of_ker_eq {d : PositiveDegrees Γ}
    [IsPositiveGrading d ℒ] {H : DirectedWallSpaces ρ ℒ} {k : ℕ} {m₁ m₂ : Λ →+ ℤ}
    {x y : d.truncatedLie ℒ k} (hx : x ∈ truncatedTotalWallSubmodule d H k m₁)
    (hy : y ∈ truncatedTotalWallSubmodule d H k m₂) (hker : m₁.ker = m₂.ker) : ⁅x, y⁆ = 0 := by
  rw [truncatedTotalWallSubmodule_eq_of_ker_eq d H k hker] at hx
  exact lie_eq_zero_of_mem_truncatedTotalWallSubmodule_same hx hy
end TruncatedWallSpacesGroup

/-! ### 2. Polyhedral Walls and Constructors -/

/-- A codimension-one rational-normal polyhedral wall `𝔡 = (D, m, f)` in `V` equipped with a
nonzero integral normal `m : Λ →+ ℤ` and a completed Lie element `f ∈ CompletedLie d ℒ` whose
order-`k` projections lie in `truncatedTotalWallSubmodule d H k m`. -/
@[ext] structure ScatteringWall {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {Λ V R L : Type*}
    [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V] [CommRing R] [LieRing L]
    [LieAlgebra R L] {i : Λ →+ V} {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ]
    (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ] (hi : Toric.IsIntegralLattice i)
    (H : DirectedWallSpaces ρ ℒ) where
  /-- Underlying polyhedral wall subset `D ⊆ V`. -/
  carrier : Set V
  /-- Integral normal character `m : Λ →+ ℤ` coorienting the wall. -/
  normal : Λ →+ ℤ
  /-- Completed Lie algebra element `f ∈ CompletedLie d ℒ` carried by the wall. -/
  elem : CompletedLie d ℒ
  /-- Nonemptiness of the wall carrier `D`. -/
  nonempty_carrier : carrier.Nonempty
  /-- Rational-normal polyhedrality of `D`. -/
  polyhedron_carrier : IsRationalNormalPolyhedron hi carrier
  /-- Ambient codimension-one condition `dim_ℝ dir(aff(D)) + 1 = dim_ℝ V`. -/
  codim_one : Module.finrank ℝ (affineSpan ℝ carrier).direction + 1 = Module.finrank ℝ V
  /-- Nonvanishing of the integral normal `m`. -/
  normal_ne_zero : normal ≠ 0
  /-- Vanishing of the real extension `m_ℝ` along `dir(aff(D))`. -/
  normal_vanishes_direction : ∀ v ∈ (affineSpan ℝ carrier).direction, hi.realCharacter normal v = 0
  /-- Order-`k` wall-space membership `f_k ∈ 𝒲_{≤ k}(•, m)` for every cutoff `k`. -/
  elem_mem_wall : ∀ k : ℕ, elem.proj k ∈ truncatedTotalWallSubmodule d H k normal

namespace ScatteringWall

section Geometry
variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {Λ V R L : Type*} [AddCommGroup Λ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CommRing R] [LieRing L] [LieAlgebra R L]
  {i : Λ →+ V} {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ]
  {d : PositiveDegrees Γ} [IsPositiveGrading d ℒ] {hi : Toric.IsIntegralLattice i}
  {H : DirectedWallSpaces ρ ℒ}
/-- Every wall carrier is closed in `V`. -/
theorem isClosed_carrier (w : ScatteringWall d hi H) : IsClosed w.carrier :=
  w.polyhedron_carrier.isClosed

/-- Every wall carrier is convex over `ℝ`. -/
theorem convex_carrier (w : ScatteringWall d hi H) : Convex ℝ w.carrier :=
  w.polyhedron_carrier.convex

/-- Every wall carrier is a convex polyhedron. -/
theorem isConvexPolyhedron_carrier (w : ScatteringWall d hi H) : IsConvexPolyhedron w.carrier :=
  w.polyhedron_carrier.isConvexPolyhedron

/-- The real linear extension `m_ℝ` of a wall normal is nonzero. -/
theorem realCharacter_normal_ne_zero (w : ScatteringWall d hi H) :
    hi.realCharacter w.normal ≠ 0 := fun h0 ↦
  w.normal_ne_zero (hi.realCharacter_injective (h0.trans (map_zero _).symm))

/-- The direction of `affineSpan ℝ w.carrier` equals `LinearMap.ker (hi.realCharacter w.normal)`. -/
theorem direction_affineSpan (w : ScatteringWall d hi H) :
    (affineSpan ℝ w.carrier).direction = LinearMap.ker (hi.realCharacter w.normal) := by
  let _ := hi.finiteDimensional
  exact Submodule.eq_of_le_of_finrank_eq
    (fun v hv ↦ LinearMap.mem_ker.mpr (w.normal_vanishes_direction v hv))
    (Nat.add_right_cancel (w.codim_one.trans
      (Module.Dual.finrank_ker_add_one_of_ne_zero w.realCharacter_normal_ne_zero).symm))

/-- Direction space of `affineSpan ℝ w.carrier` equals the kernel of `hi.realCharacter w.normal`. -/
@[simp, grind =] theorem mem_direction_affineSpan_iff (w : ScatteringWall d hi H) {v : V} :
    v ∈ (affineSpan ℝ w.carrier).direction ↔ hi.realCharacter w.normal v = 0 := by
  rw [w.direction_affineSpan, LinearMap.mem_ker]

/-- The affine span of any wall carrier is a proper affine subspace of `V`. -/
theorem affineSpan_ne_top (w : ScatteringWall d hi H) : affineSpan ℝ w.carrier ≠ ⊤ :=
  (affineSpan ℝ w.carrier).ne_top_of_finrank_direction_add_one_eq w.codim_one

/-- Two walls whose affine spans have equal directions have normals with equal kernels. -/
theorem ker_normal_eq_of_direction_eq {w₁ w₂ : ScatteringWall d hi H}
    (hdir : (affineSpan ℝ w₁.carrier).direction = (affineSpan ℝ w₂.carrier).direction) :
    w₁.normal.ker = w₂.normal.ker := by
  ext n; simpa [w₁.mem_direction_affineSpan_iff, w₂.mem_direction_affineSpan_iff] using
    SetLike.ext_iff.mp hdir (i n)

/-- Reverse the coorientation of a wall `(D, m, f) ↦ (D, -m, -f)`. -/
def reverseCoorientation (w : ScatteringWall d hi H) : ScatteringWall d hi H :=
  ⟨w.carrier, -w.normal, -w.elem, w.nonempty_carrier, w.polyhedron_carrier, w.codim_one,
    neg_ne_zero.mpr w.normal_ne_zero,
    fun v hv ↦ by rw [map_neg, LinearMap.neg_apply, w.normal_vanishes_direction v hv, neg_zero],
    fun k ↦ by rw [map_neg, truncatedTotalWallSubmodule_neg]; exact neg_mem (w.elem_mem_wall k)⟩

/-- Reversing coorientation preserves the polyhedral carrier of a wall. -/
@[simp, grind =] theorem reverseCoorientation_carrier (w : ScatteringWall d hi H) :
    w.reverseCoorientation.carrier = w.carrier := rfl

/-- Reversing coorientation negates the integral normal of a wall. -/
@[simp, grind =] theorem reverseCoorientation_normal (w : ScatteringWall d hi H) :
    w.reverseCoorientation.normal = -w.normal := rfl

/-- Reversing coorientation negates the completed Lie element of a wall. -/
@[simp, grind =] theorem reverseCoorientation_elem (w : ScatteringWall d hi H) :
    w.reverseCoorientation.elem = -w.elem := rfl

/-- Merge two walls `(D, m, f₁)` and `(D, m, f₂)` sharing normal into `(D, m, f₁ + f₂)`. -/
def merge (w₁ w₂ : ScatteringWall d hi H) (hnormal : w₁.normal = w₂.normal) :
    ScatteringWall d hi H :=
  ⟨w₁.carrier, w₁.normal, w₁.elem + w₂.elem, w₁.nonempty_carrier, w₁.polyhedron_carrier,
    w₁.codim_one, w₁.normal_ne_zero, w₁.normal_vanishes_direction,
    fun k ↦ by rw [map_add]; exact add_mem (w₁.elem_mem_wall k) (hnormal ▸ w₂.elem_mem_wall k)⟩

/-- Merging two walls keeps the carrier of the first wall. -/
@[simp, grind =] theorem merge_carrier (w₁ w₂ : ScatteringWall d hi H)
    (hnormal : w₁.normal = w₂.normal) : (w₁.merge w₂ hnormal).carrier = w₁.carrier := rfl

/-- Merging two walls keeps their common integral normal. -/
@[simp, grind =] theorem merge_normal (w₁ w₂ : ScatteringWall d hi H)
    (hnormal : w₁.normal = w₂.normal) : (w₁.merge w₂ hnormal).normal = w₁.normal := rfl

/-- Merging two walls sums their completed Lie elements. -/
@[simp, grind =] theorem merge_elem (w₁ w₂ : ScatteringWall d hi H)
    (hnormal : w₁.normal = w₂.normal) : (w₁.merge w₂ hnormal).elem = w₁.elem + w₂.elem := rfl
end Geometry

section HyperplaneConstructors
variable {Λ V : Type*} [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : Λ →+ V}
/-- Every affine hyperplane `{v : V | hi.realCharacter m v = c}` is a rational-normal polyhedron. -/
theorem isRationalNormalPolyhedron_hyperplane (hi : Toric.IsIntegralLattice i)
    (m : Λ →+ ℤ) (c : ℝ) : IsRationalNormalPolyhedron hi {v : V | hi.realCharacter m v = c} := by
  let _ := hi.finiteDimensional
  let ℓ : V →L[ℝ] ℝ := (hi.realCharacter m).toContinuousLinearMap
  have hrat : Toric.IsRationalFunctional hi ℓ.toLinearMap :=
    Toric.IsRationalFunctional.realCharacter hi m.toIntLinearMap
  have heq : {v : V | hi.realCharacter m v = c} = {v : V | ℓ v ≤ c} ∩ {v : V | (-ℓ) v ≤ -c} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, neg_apply, neg_le_neg_iff, ℓ,
      LinearMap.coe_toContinuousLinearMap']; exact le_antisymm_iff
  rw [heq]; exact (isRationalNormalPolyhedron_setOf_le ℓ hrat c).inter
    (isRationalNormalPolyhedron_setOf_le (-ℓ) hrat.neg (-c))

/-- A nonzero integral character `m ≠ 0` cuts out a nonempty affine hyperplane equal to its own
affine span, with direction `LinearMap.ker (hi.realCharacter m)`. -/
theorem hyperplane_nonempty_and_affineSpan (hi : Toric.IsIntegralLattice i)
    {m : Λ →+ ℤ} (hm : m ≠ 0) (c : ℝ) :
    {v : V | hi.realCharacter m v = c}.Nonempty ∧
    (affineSpan ℝ {v : V | hi.realCharacter m v = c} : Set V) =
      {v : V | hi.realCharacter m v = c} ∧
    (affineSpan ℝ {v : V | hi.realCharacter m v = c}).direction =
      LinearMap.ker (hi.realCharacter m) := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, hi.realCharacter m v₀ ≠ 0 := by
    by_contra! hall; exact hm (hi.realCharacter_injective (LinearMap.ext fun v ↦ by simp [hall v]))
  let p₀ : V := (c / hi.realCharacter m v₀) • v₀
  have hp₀ : hi.realCharacter m p₀ = c := by simp [p₀, div_mul_cancel₀ _ hv₀]
  let A := AffineSubspace.mk' p₀ (LinearMap.ker (hi.realCharacter m))
  have hA : (A : Set V) = {v : V | hi.realCharacter m v = c} := by
    ext p; simp [A, vsub_eq_sub, sub_eq_zero, hp₀]
  refine ⟨⟨p₀, hp₀⟩, ?_⟩; rw [← hA, A.affineSpan_coe]; exact ⟨rfl, AffineSubspace.direction_mk' ..⟩

/-- A closed half-hyperplane containing a point strict on the bounding inequality has the same
affine span as the full ambient hyperplane. -/
theorem affineSpan_halfHyperplane_eq (hi : Toric.IsIntegralLattice i) {m μ : Λ →+ ℤ} {c b : ℝ}
    (hp₀ : ∃ p₀ : V, hi.realCharacter m p₀ = c ∧ hi.realCharacter μ p₀ < b) :
    affineSpan ℝ {v : V | hi.realCharacter m v = c ∧ hi.realCharacter μ v ≤ b} =
      affineSpan ℝ {v : V | hi.realCharacter m v = c} := by
  have hsub : {v : V | hi.realCharacter m v = c ∧ hi.realCharacter μ v ≤ b} ⊆
      {v : V | hi.realCharacter m v = c} := fun _ h ↦ h.1
  apply le_antisymm (affineSpan_mono ℝ hsub); rw [affineSpan_le]
  obtain ⟨p₀, hp₀m, hp₀μ⟩ := hp₀; intro q hqm; change hi.realCharacter m q = c at hqm
  let δ : ℝ := b - hi.realCharacter μ p₀; let M : ℝ := |hi.realCharacter μ (q - p₀)| + 1
  have hM : 0 < M := by positivity
  let ε : ℝ := δ / M; have hε : 0 < ε := div_pos (sub_pos.mpr hp₀μ) hM
  let pε : V := (1 - ε) • p₀ + ε • q
  have hpε_mem : pε ∈ {v : V | hi.realCharacter m v = c ∧ hi.realCharacter μ v ≤ b} := by
    dsimp only [pε]; rw [Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hp₀m, hqm]; ring
    · have hval : hi.realCharacter μ ((1 - ε) • p₀ + ε • q) =
          hi.realCharacter μ p₀ + ε * hi.realCharacter μ (q - p₀) := by
        rw [map_add, map_smul, map_smul, map_sub, smul_eq_mul, smul_eq_mul]; ring
      have hbd : ε * hi.realCharacter μ (q - p₀) ≤ δ :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) hε.le).trans
          ((mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) hε.le).trans
            (div_mul_cancel₀ δ hM.ne').le)
      rw [hval]; dsimp only [δ] at hbd; linarith
  have hline : AffineMap.lineMap p₀ pε ε⁻¹ = q := by
    dsimp only [pε]; rw [AffineMap.lineMap_apply_module']
    match_scalars
    · field_simp; ring
    · exact inv_mul_cancel₀ hε.ne'
  rw [← hline]
  exact AffineMap.lineMap_mem ε⁻¹ (subset_affineSpan ℝ _ ⟨hp₀m, hp₀μ.le⟩)
    (subset_affineSpan ℝ _ hpε_mem)
variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {R L : Type*} [CommRing R] [LieRing L]
  [LieAlgebra R L] {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ]
  {d : PositiveDegrees Γ} [IsPositiveGrading d ℒ] {hi : Toric.IsIntegralLattice i}
  {H : DirectedWallSpaces ρ ℒ}
variable (d hi H) in
/-- Construct a `ScatteringWall` on the full hyperplane `{v : V | hi.realCharacter m v = c}`. -/
noncomputable def ofHyperplane (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ) (f : CompletedLie d ℒ)
    (hf : ∀ k : ℕ, f.proj k ∈ truncatedTotalWallSubmodule d H k m) : ScatteringWall d hi H :=
  ⟨{v : V | hi.realCharacter m v = c}, m, f, (hyperplane_nonempty_and_affineSpan hi hm c).1,
    isRationalNormalPolyhedron_hyperplane hi m c,
    by let _ := hi.finiteDimensional; rw [(hyperplane_nonempty_and_affineSpan hi hm c).2.2]
       exact Module.Dual.finrank_ker_add_one_of_ne_zero fun h0 ↦
         hm (hi.realCharacter_injective (h0.trans (map_zero _).symm)),
    hm, fun v hv ↦ by
      rwa [(hyperplane_nonempty_and_affineSpan hi hm c).2.2, LinearMap.mem_ker] at hv, hf⟩

/-- Carrier of `ScatteringWall.ofHyperplane` is `{v | hi.realCharacter m v = c}`. -/
@[simp, grind =] theorem ofHyperplane_carrier (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ)
    (f : CompletedLie d ℒ) (hf : ∀ k : ℕ, f.proj k ∈ truncatedTotalWallSubmodule d H k m) :
    (ofHyperplane d hi H m hm c f hf).carrier = {v : V | hi.realCharacter m v = c} := rfl

/-- Integral normal of `ScatteringWall.ofHyperplane` is `m`. -/
@[simp, grind =] theorem ofHyperplane_normal (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ)
    (f : CompletedLie d ℒ) (hf : ∀ k : ℕ, f.proj k ∈ truncatedTotalWallSubmodule d H k m) :
    (ofHyperplane d hi H m hm c f hf).normal = m := rfl

/-- Completed Lie element of `ScatteringWall.ofHyperplane` is `f`. -/
@[simp, grind =] theorem ofHyperplane_elem (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ)
    (f : CompletedLie d ℒ) (hf : ∀ k : ℕ, f.proj k ∈ truncatedTotalWallSubmodule d H k m) :
    (ofHyperplane d hi H m hm c f hf).elem = f := rfl

/-- Every full affine hyperplane `{v : V | hi.realCharacter m v = c}` (`m ≠ 0`) has empty
relative boundary. -/
@[simp] theorem intrinsicFrontier_hyperplane (hi : Toric.IsIntegralLattice i)
    {m : Λ →+ ℤ} (hm : m ≠ 0) (c : ℝ) :
    intrinsicFrontier ℝ {v : V | hi.realCharacter m v = c} = ∅ := by
  obtain ⟨_, hspan_coe, _⟩ := hyperplane_nonempty_and_affineSpan hi hm c
  have hpre : ((↑) ⁻¹' {v : V | hi.realCharacter m v = c} :
      Set (affineSpan ℝ {v : V | hi.realCharacter m v = c})) = Set.univ := by
    ext y; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hy : (y : V) ∈ (affineSpan ℝ {v : V | hi.realCharacter m v = c} : Set V) := y.2
    rwa [hspan_coe] at hy
  rw [intrinsicFrontier, hpre, frontier_univ, Set.image_empty]

/-- Every full hyperplane wall `ScatteringWall.ofHyperplane` has empty `intrinsicFrontier`. -/
@[grind =] theorem intrinsicFrontier_ofHyperplane (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ)
    (f : CompletedLie d ℒ) (hf : ∀ k : ℕ, f.proj k ∈ truncatedTotalWallSubmodule d H k m) :
    intrinsicFrontier ℝ (ofHyperplane d hi H m hm c f hf).carrier = ∅ :=
  intrinsicFrontier_hyperplane hi hm c

variable (d hi H) in
/-- Construct a `ScatteringWall` on `{v : V | hi.realCharacter m v = c ∧ hi.realCharacter μ v ≤ b}`
given a strict interior point `p₀` with `hi.realCharacter m p₀ = c` and
`hi.realCharacter μ p₀ < b`. -/
noncomputable def ofHalfHyperplane (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ) (μ : Λ →+ ℤ) (b : ℝ)
    (hp₀ : ∃ p₀ : V, hi.realCharacter m p₀ = c ∧ hi.realCharacter μ p₀ < b)
    (f : CompletedLie d ℒ) (hf : ∀ k : ℕ, f.proj k ∈ truncatedTotalWallSubmodule d H k m) :
    ScatteringWall d hi H :=
  ⟨{v : V | hi.realCharacter m v = c ∧ hi.realCharacter μ v ≤ b}, m, f,
    let ⟨p₀, h1, h2⟩ := hp₀; ⟨p₀, h1, h2.le⟩,
    by let _ := hi.finiteDimensional
       exact (isRationalNormalPolyhedron_hyperplane hi m c).inter
         (isRationalNormalPolyhedron_setOf_le (hi.realCharacter μ).toContinuousLinearMap
           (Toric.IsRationalFunctional.realCharacter hi μ.toIntLinearMap) b),
    by let _ := hi.finiteDimensional
       rw [affineSpan_halfHyperplane_eq hi hp₀, (hyperplane_nonempty_and_affineSpan hi hm c).2.2]
       exact Module.Dual.finrank_ker_add_one_of_ne_zero fun h0 ↦
         hm (hi.realCharacter_injective (h0.trans (map_zero _).symm)),
    hm, fun v hv ↦ by
      rwa [affineSpan_halfHyperplane_eq hi hp₀,
        (hyperplane_nonempty_and_affineSpan hi hm c).2.2, LinearMap.mem_ker] at hv, hf⟩

/-- Carrier of `ScatteringWall.ofHalfHyperplane` is the half-hyperplane `{m = c ∧ μ ≤ b}`. -/
@[simp, grind =] theorem ofHalfHyperplane_carrier (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ)
    (μ : Λ →+ ℤ) (b : ℝ) (hp₀ : ∃ p₀ : V, hi.realCharacter m p₀ = c ∧ hi.realCharacter μ p₀ < b)
    (f : CompletedLie d ℒ) (hf : ∀ k : ℕ, f.proj k ∈ truncatedTotalWallSubmodule d H k m) :
    (ofHalfHyperplane d hi H m hm c μ b hp₀ f hf).carrier =
      {v : V | hi.realCharacter m v = c ∧ hi.realCharacter μ v ≤ b} := rfl

/-- Integral normal of `ScatteringWall.ofHalfHyperplane` is `m`. -/
@[simp, grind =] theorem ofHalfHyperplane_normal (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ)
    (μ : Λ →+ ℤ) (b : ℝ) (hp₀ : ∃ p₀ : V, hi.realCharacter m p₀ = c ∧ hi.realCharacter μ p₀ < b)
    (f : CompletedLie d ℒ) (hf : ∀ k : ℕ, f.proj k ∈ truncatedTotalWallSubmodule d H k m) :
    (ofHalfHyperplane d hi H m hm c μ b hp₀ f hf).normal = m := rfl

/-- Completed Lie element of `ScatteringWall.ofHalfHyperplane` is `f`. -/
@[simp, grind =] theorem ofHalfHyperplane_elem (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ)
    (μ : Λ →+ ℤ) (b : ℝ) (hp₀ : ∃ p₀ : V, hi.realCharacter m p₀ = c ∧ hi.realCharacter μ p₀ < b)
    (f : CompletedLie d ℒ) (hf : ∀ k : ℕ, f.proj k ∈ truncatedTotalWallSubmodule d H k m) :
    (ofHalfHyperplane d hi H m hm c μ b hp₀ f hf).elem = f := rfl
end HyperplaneConstructors

end ScatteringWall

/-! ### 3. Scattering Diagrams, Support, Singular Locus, and Admissible Paths -/

/-- A scattering diagram `𝔇 = (𝔡_j)_{j ∈ J}` indexed by `J`, such that at every truncation order
`k : ℕ` only finitely many walls have nonzero order-`k` Lie projection. -/
@[ext] structure ScatteringDiagram (J : Type*) {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ]
    {Λ V R L : Type*} [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V] [CommRing R]
    [LieRing L] [LieAlgebra R L] {i : Λ →+ V} {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L}
    [GradedLieAlgebra ℒ] (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
    (hi : Toric.IsIntegralLattice i) (H : DirectedWallSpaces ρ ℒ) where
  /-- Indexed family of polyhedral walls `j ↦ 𝔡_j`. -/
  wall : J → ScatteringWall d hi H
  /-- Finiteness of the active wall index set `{j | ((wall j).elem).proj k ≠ 0}` at cutoff `k`. -/
  finite_active : ∀ k : ℕ, {j : J | ((wall j).elem).proj k ≠ 0}.Finite

namespace ScatteringDiagram

section Basic
variable {J J₁ J₂ : Type*} {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {Λ V R L : Type*}
  [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V] [CommRing R] [LieRing L]
  [LieAlgebra R L] {i : Λ →+ V} {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ]
  {d : PositiveDegrees Γ} [IsPositiveGrading d ℒ] {hi : Toric.IsIntegralLattice i}
  {H : DirectedWallSpaces ρ ℒ}
/-- Any wall family indexed by a `Finite` type forms a `ScatteringDiagram`. -/
def ofFinite [Finite J] (w : J → ScatteringWall d hi H) : ScatteringDiagram J d hi H :=
  ⟨w, fun _ ↦ Set.toFinite _⟩

/-- Wall lookup on `ScatteringDiagram.ofFinite w` returns `w j`. -/
@[simp, grind =] theorem ofFinite_wall [Finite J] (w : J → ScatteringWall d hi H) (j : J) :
    (ofFinite w).wall j = w j := rfl

variable (d hi H) in
/-- The empty scattering diagram indexed by `PEmpty`. -/
def empty : ScatteringDiagram PEmpty d hi H := ofFinite PEmpty.elim

/-- Single-wall scattering diagram indexed by `Unit`. -/
def single (w : ScatteringWall d hi H) : ScatteringDiagram Unit d hi H := ofFinite fun _ ↦ w

/-- Unique wall of `ScatteringDiagram.single w` is `w`. -/
@[simp, grind =] theorem single_wall (w : ScatteringWall d hi H) (u : Unit) :
    (single w).wall u = w := rfl

/-- Reindex a scattering diagram along an equivalence `e : J₁ ≃ J₂`. -/
def reindex (e : J₁ ≃ J₂) (D : ScatteringDiagram J₂ d hi H) : ScatteringDiagram J₁ d hi H :=
  ⟨fun j ↦ D.wall (e j), fun k ↦ (D.finite_active k).preimage e.injective.injOn⟩

/-- Wall lookup on `D.reindex e` evaluates `D.wall (e j)`. -/
@[simp, grind =] theorem reindex_wall (e : J₁ ≃ J₂) (D : ScatteringDiagram J₂ d hi H) (j : J₁) :
    (D.reindex e).wall j = D.wall (e j) := rfl

/-- Disjoint union `D₁ ⊕ D₂` of two scattering diagrams indexed by `J₁ ⊕ J₂`. -/
def sum (D₁ : ScatteringDiagram J₁ d hi H) (D₂ : ScatteringDiagram J₂ d hi H) :
    ScatteringDiagram (J₁ ⊕ J₂) d hi H :=
  ⟨Sum.elim D₁.wall D₂.wall, fun k ↦
    (((D₁.finite_active k).image Sum.inl).union ((D₂.finite_active k).image Sum.inr)).subset
      fun j hj ↦ match j with | .inl j₁ => .inl ⟨j₁, hj, rfl⟩ | .inr j₂ => .inr ⟨j₂, hj, rfl⟩⟩

/-- Left-summand wall of `D₁.sum D₂` is `D₁.wall j`. -/
@[simp, grind =] theorem sum_wall_inl (D₁ : ScatteringDiagram J₁ d hi H)
    (D₂ : ScatteringDiagram J₂ d hi H) (j : J₁) : (D₁.sum D₂).wall (Sum.inl j) = D₁.wall j := rfl

/-- Right-summand wall of `D₁.sum D₂` is `D₂.wall j`. -/
@[simp, grind =] theorem sum_wall_inr (D₁ : ScatteringDiagram J₁ d hi H)
    (D₂ : ScatteringDiagram J₂ d hi H) (j : J₂) : (D₁.sum D₂).wall (Sum.inr j) = D₂.wall j := rfl

/-- Finite set `J_{≤ k}(𝔇)` of wall indices active at truncation order `k`. -/
noncomputable def activeIndices (D : ScatteringDiagram J d hi H) (k : ℕ) : Finset J :=
  (D.finite_active k).toFinset

/-- Definitional expansion of `ScatteringDiagram.activeIndices`. -/
theorem activeIndices_def (D : ScatteringDiagram J d hi H) (k : ℕ) :
    D.activeIndices k = (D.finite_active k).toFinset := rfl

/-- Index `j` is active at order `k` iff `((D.wall j).elem).proj k ≠ 0`. -/
@[simp, grind =] theorem mem_activeIndices_iff {D : ScatteringDiagram J d hi H} {k : ℕ} {j : J} :
    j ∈ D.activeIndices k ↔ ((D.wall j).elem).proj k ≠ 0 := (D.finite_active k).mem_toFinset

/-- No walls are active at truncation order `0`. -/
@[simp, grind =] theorem activeIndices_zero (D : ScatteringDiagram J d hi H) :
    D.activeIndices 0 = ∅ := by ext j; simp [Subsingleton.elim (((D.wall j).elem).proj 0) 0]

/-- Monotonicity of `activeIndices` in the truncation order. -/
theorem activeIndices_mono (D : ScatteringDiagram J d hi H) {k l : ℕ} (h : k ≤ l) :
    D.activeIndices k ⊆ D.activeIndices l := fun j hj ↦ by
  rw [mem_activeIndices_iff] at hj ⊢
  exact fun hl ↦ hj (by rw [← CompletedLie.truncationMap_proj h, hl, map_zero])

/-- Finiteness of active wall indices at cutoff `k` whose carrier contains `p`. -/
theorem finite_active_inter_carrier (D : ScatteringDiagram J d hi H) (k : ℕ) (p : V) :
    {j : J | ((D.wall j).elem).proj k ≠ 0 ∧ p ∈ (D.wall j).carrier}.Finite :=
  Set.Finite.subset (D.finite_active k) fun _ (hj : _ ∧ _) ↦ hj.1

/-- Finite set of active wall indices at cutoff `k` whose carrier contains `p`. -/
noncomputable def activeIndicesAt (D : ScatteringDiagram J d hi H) (k : ℕ) (p : V) : Finset J :=
  (D.finite_active_inter_carrier k p).toFinset

/-- Definitional expansion of `ScatteringDiagram.activeIndicesAt`. -/
theorem activeIndicesAt_def (D : ScatteringDiagram J d hi H) (k : ℕ) (p : V) :
    D.activeIndicesAt k p = (D.finite_active_inter_carrier k p).toFinset := rfl

/-- Index `j` lies in `D.activeIndicesAt k p` iff `j` is active at order `k` and `p` lies on it. -/
@[simp, grind =] theorem mem_activeIndicesAt_iff {D : ScatteringDiagram J d hi H} {k : ℕ} {p : V}
    {j : J} : j ∈ D.activeIndicesAt k p ↔ j ∈ D.activeIndices k ∧ p ∈ (D.wall j).carrier := by
  rw [activeIndicesAt_def, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_activeIndices_iff]

/-- `D.activeIndicesAt k p` is contained in `D.activeIndices k`. -/
theorem activeIndicesAt_subset_activeIndices (D : ScatteringDiagram J d hi H) (k : ℕ) (p : V) :
    D.activeIndicesAt k p ⊆ D.activeIndices k := fun _ hj ↦ (mem_activeIndicesAt_iff.mp hj).1

/-- Monotonicity of `D.activeIndicesAt k p` in the truncation cutoff `k ≤ l`. -/
theorem activeIndicesAt_mono (D : ScatteringDiagram J d hi H) {k l : ℕ} (h : k ≤ l) (p : V) :
    D.activeIndicesAt k p ⊆ D.activeIndicesAt l p := fun _ hj ↦
  mem_activeIndicesAt_iff.mpr
    ⟨D.activeIndices_mono h (mem_activeIndicesAt_iff.mp hj).1, (mem_activeIndicesAt_iff.mp hj).2⟩

/-- Order-`k` support `Supp_{≤ k}(𝔇) = ⋃_{j ∈ J_{≤ k}(𝔇)} D_j`. -/
noncomputable def orderSupport (D : ScatteringDiagram J d hi H) (k : ℕ) : Set V :=
  activeWallSupport (D.activeIndices k) fun j ↦ (D.wall j).carrier

/-- Definitional expansion of `ScatteringDiagram.orderSupport`. -/
theorem orderSupport_def (D : ScatteringDiagram J d hi H) (k : ℕ) :
    D.orderSupport k = activeWallSupport (D.activeIndices k) fun j ↦ (D.wall j).carrier := rfl

/-- Point `p` lies in `D.orderSupport k` iff it belongs to some order-`k` active wall. -/
@[simp, grind =] theorem mem_orderSupport_iff {D : ScatteringDiagram J d hi H} {k : ℕ} {p : V} :
    p ∈ D.orderSupport k ↔ ∃ j ∈ D.activeIndices k, p ∈ (D.wall j).carrier := by
  rw [orderSupport_def, mem_activeWallSupport]

/-- `D.activeIndicesAt k p = ∅` if and only if `p ∉ D.orderSupport k`. -/
theorem activeIndicesAt_eq_empty_iff {D : ScatteringDiagram J d hi H} {k : ℕ} {p : V} :
    D.activeIndicesAt k p = ∅ ↔ p ∉ D.orderSupport k := by simp [Finset.eq_empty_iff_forall_notMem]

/-- The order-`0` support of any scattering diagram is empty. -/
@[simp, grind =] theorem orderSupport_zero (D : ScatteringDiagram J d hi H) :
    D.orderSupport 0 = ∅ := by rw [orderSupport_def, activeIndices_zero, activeWallSupport_empty]

/-- Monotonicity of `D.orderSupport k` in the truncation cutoff `k ≤ l`. -/
theorem orderSupport_mono (D : ScatteringDiagram J d hi H) {k l : ℕ} (h : k ≤ l) :
    D.orderSupport k ⊆ D.orderSupport l := fun _ hp ↦
  let ⟨j, hj, hpj⟩ := mem_orderSupport_iff.mp hp
  mem_orderSupport_iff.mpr ⟨j, D.activeIndices_mono h hj, hpj⟩

/-- Order-`k` singular locus `Sing_{≤ k}(𝔇) = Sing((D_j)_{j ∈ J_{≤ k}(𝔇)})`. -/
noncomputable def orderSingularLocus (D : ScatteringDiagram J d hi H) (k : ℕ) : Set V :=
  activeSingularSupport (D.activeIndices k) fun j ↦ (D.wall j).carrier

/-- Definitional expansion of `ScatteringDiagram.orderSingularLocus`. -/
theorem orderSingularLocus_def (D : ScatteringDiagram J d hi H) (k : ℕ) :
    D.orderSingularLocus k =
      activeSingularSupport (D.activeIndices k) fun j ↦ (D.wall j).carrier := rfl

/-- Pointwise characterization of membership in `D.orderSingularLocus k`. -/
@[grind =] theorem mem_orderSingularLocus_iff {D : ScatteringDiagram J d hi H} {k : ℕ} {p : V} :
    p ∈ D.orderSingularLocus k ↔
      (∃ j : D.activeIndices k, p ∈ intrinsicFrontier ℝ (D.wall j.1).carrier) ∨
        ∃ j₁ j₂ : D.activeIndices k,
          (affineSpan ℝ (D.wall j₁.1).carrier).direction ≠
            (affineSpan ℝ (D.wall j₂.1).carrier).direction ∧
          p ∈ (D.wall j₁.1).carrier ∧ p ∈ (D.wall j₂.1).carrier := by
  rw [orderSingularLocus_def, mem_activeSingularSupport]

/-- The order-`0` singular locus of any scattering diagram is empty. -/
@[simp, grind =] theorem orderSingularLocus_zero (D : ScatteringDiagram J d hi H) :
    D.orderSingularLocus 0 = ∅ := by
  rw [orderSingularLocus_def, activeIndices_zero, activeSingularSupport_empty]

/-- Because every wall carrier is closed, `orderSingularLocus` is contained in `orderSupport`. -/
theorem orderSingularLocus_subset_orderSupport (D : ScatteringDiagram J d hi H) (k : ℕ) :
    D.orderSingularLocus k ⊆ D.orderSupport k := fun p hp ↦ by
  rw [orderSingularLocus_def, activeSingularSupport_def] at hp
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp
    (singularSupport_subset_iUnion (fun j : D.activeIndices k ↦ (D.wall j.1).carrier)
      (fun j ↦ (D.wall j.1).isClosed_carrier) hp)
  exact mem_orderSupport_iff.mpr ⟨j.1, j.2, hj⟩

/-- Monotonicity of `D.orderSingularLocus k` in the truncation cutoff `k ≤ l`. -/
theorem orderSingularLocus_mono (D : ScatteringDiagram J d hi H) {k l : ℕ} (h : k ≤ l) :
    D.orderSingularLocus k ⊆ D.orderSingularLocus l := by
  rw [orderSingularLocus_def, orderSingularLocus_def, activeSingularSupport_def,
    activeSingularSupport_def]
  exact singularSupport_comp_subset (fun j : D.activeIndices l ↦ (D.wall j.1).carrier)
    fun j : D.activeIndices k ↦ ⟨j.1, D.activeIndices_mono h j.2⟩

/-- Coincident active walls through `p ∉ D.orderSingularLocus k` share the same affine span. -/
theorem affineSpan_carrier_eq_of_notMem_orderSingularLocus {D : ScatteringDiagram J d hi H}
    {k : ℕ} {i_idx j_idx : J} (hi_idx : i_idx ∈ D.activeIndices k)
    (hj_idx : j_idx ∈ D.activeIndices k) {p : V} (hp : p ∉ D.orderSingularLocus k)
    (hpi : p ∈ (D.wall i_idx).carrier) (hpj : p ∈ (D.wall j_idx).carrier) :
    affineSpan ℝ (D.wall i_idx).carrier = affineSpan ℝ (D.wall j_idx).carrier :=
  affineSpan_eq_of_notMem_activeSingularSupport (D := fun j : J ↦ (D.wall j).carrier)
    hi_idx hj_idx hp hpi hpj

/-- An active wall containing `p ∉ D.orderSingularLocus k` contains `p` in its relative interior. -/
theorem mem_intrinsicInterior_of_notMem_orderSingularLocus {D : ScatteringDiagram J d hi H}
    {k : ℕ} {j : J} (hj : j ∈ D.activeIndices k) {p : V} (hpj : p ∈ (D.wall j).carrier)
    (hp : p ∉ D.orderSingularLocus k) : p ∈ intrinsicInterior ℝ (D.wall j).carrier := by
  rw [orderSingularLocus_def, activeSingularSupport_def] at hp
  exact mem_intrinsicInterior_of_notMem_singularSupport
    (W := fun u : D.activeIndices k ↦ (D.wall u.1).carrier) (i := ⟨j, hj⟩) hpj hp

/-- Coincident active walls through `p ∉ D.orderSingularLocus k` have normals with equal kernels. -/
theorem ker_normal_eq_of_notMem_orderSingularLocus {D : ScatteringDiagram J d hi H}
    {k : ℕ} {i_idx j_idx : J} (hi_idx : i_idx ∈ D.activeIndices k)
    (hj_idx : j_idx ∈ D.activeIndices k) {p : V} (hp : p ∉ D.orderSingularLocus k)
    (hpi : p ∈ (D.wall i_idx).carrier) (hpj : p ∈ (D.wall j_idx).carrier) :
    (D.wall i_idx).normal.ker = (D.wall j_idx).normal.ker :=
  ScatteringWall.ker_normal_eq_of_direction_eq
    (congrArg AffineSubspace.direction
      (D.affineSpan_carrier_eq_of_notMem_orderSingularLocus hi_idx hj_idx hp hpi hpj))

/-- Coincident active walls through `p ∉ D.orderSingularLocus k` have commuting projections. -/
theorem lie_proj_eq_zero_of_notMem_orderSingularLocus {D : ScatteringDiagram J d hi H}
    {k : ℕ} {i_idx j_idx : J} (hi_idx : i_idx ∈ D.activeIndices k)
    (hj_idx : j_idx ∈ D.activeIndices k) {p : V} (hp : p ∉ D.orderSingularLocus k)
    (hpi : p ∈ (D.wall i_idx).carrier) (hpj : p ∈ (D.wall j_idx).carrier) :
    ⁅((D.wall i_idx).elem).proj k, ((D.wall j_idx).elem).proj k⁆ = 0 :=
  lie_eq_zero_of_mem_truncatedTotalWallSubmodule_of_ker_eq
    ((D.wall i_idx).elem_mem_wall k) ((D.wall j_idx).elem_mem_wall k)
    (D.ker_normal_eq_of_notMem_orderSingularLocus hi_idx hj_idx hp hpi hpj)

/-- Order-`k` admissibility of the affine segment `(x, y)`. -/
def IsOrderAdmissibleSegment (D : ScatteringDiagram J d hi H) (k : ℕ) (x y : V) : Prop :=
  x ∉ D.orderSupport k ∧ y ∉ D.orderSupport k ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∉ D.orderSingularLocus k) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ∈ D.activeIndices k,
      AffineMap.lineMap x y t ∈ (D.wall j).carrier → hi.realCharacter (D.wall j).normal (y - x) ≠ 0

/-- Definitional unfolding of `ScatteringDiagram.IsOrderAdmissibleSegment`. -/
theorem isOrderAdmissibleSegment_def (D : ScatteringDiagram J d hi H) (k : ℕ) (x y : V) :
    D.IsOrderAdmissibleSegment k x y ↔
      x ∉ D.orderSupport k ∧ y ∉ D.orderSupport k ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∉ D.orderSingularLocus k) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ∈ D.activeIndices k,
          AffineMap.lineMap x y t ∈ (D.wall j).carrier →
            hi.realCharacter (D.wall j).normal (y - x) ≠ 0 := Iff.rfl

/-- A degenerate segment `(x, x)` is order-`k` admissible iff `x ∉ D.orderSupport k`. -/
theorem isOrderAdmissibleSegment_self {D : ScatteringDiagram J d hi H} {k : ℕ} {x : V} :
    D.IsOrderAdmissibleSegment k x x ↔ x ∉ D.orderSupport k :=
  ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hx, fun t _ ↦ by
      rw [AffineMap.lineMap_same_apply]
      exact fun hs ↦ hx (D.orderSingularLocus_subset_orderSupport k hs),
    fun t _ j hj hm ↦ by
      rw [AffineMap.lineMap_same_apply] at hm
      exact (hx (mem_orderSupport_iff.mpr ⟨j, hj, hm⟩)).elim⟩⟩

/-- Admissibility at cutoff `l` implies admissibility at any lower cutoff `k ≤ l`. -/
theorem IsOrderAdmissibleSegment.of_le {D : ScatteringDiagram J d hi H} {k l : ℕ} (h : k ≤ l)
    {x y : V} (hxy : D.IsOrderAdmissibleSegment l x y) : D.IsOrderAdmissibleSegment k x y :=
  ⟨fun hx ↦ hxy.1 (D.orderSupport_mono h hx), fun hy ↦ hxy.2.1 (D.orderSupport_mono h hy),
   fun t ht hsing ↦ hxy.2.2.1 t ht (D.orderSingularLocus_mono h hsing),
   fun t ht j hj hmem ↦ hxy.2.2.2 t ht j (D.activeIndices_mono h hj) hmem⟩

/-- Reversing an order-`k` admissible segment preserves order-`k` admissibility. -/
theorem IsOrderAdmissibleSegment.symm {D : ScatteringDiagram J d hi H} {k : ℕ} {x y : V}
    (hxy : D.IsOrderAdmissibleSegment k x y) : D.IsOrderAdmissibleSegment k y x :=
  ⟨hxy.2.1, hxy.1,
   fun t ht ↦ by
     rw [← AffineMap.lineMap_apply_one_sub]
     exact hxy.2.2.1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
   fun t ht j hj hmem ↦ by
     rw [← AffineMap.lineMap_apply_one_sub] at hmem
     have hne := hxy.2.2.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ j hj hmem
     rwa [show x - y = -(y - x) by abel, map_neg, neg_ne_zero]⟩

/-- Any active-wall contact along an order-`k` admissible segment occurs strictly in `(0, 1)`. -/
theorem mem_Ioo_of_admissible_contact {D : ScatteringDiagram J d hi H} {k : ℕ} {x y : V}
    (hxy : D.IsOrderAdmissibleSegment k x y) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {j : J}
    (hj : j ∈ D.activeIndices k) (hmem : AffineMap.lineMap x y t ∈ (D.wall j).carrier) :
    t ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_of_le_of_ne ht.1 fun ht0 ↦ by
      subst ht0; rw [AffineMap.lineMap_apply_zero] at hmem
      exact hxy.1 (mem_orderSupport_iff.mpr ⟨j, hj, hmem⟩),
   lt_of_le_of_ne ht.2 fun ht1 ↦ by
      subst ht1; rw [AffineMap.lineMap_apply_one] at hmem
      exact hxy.2.1 (mem_orderSupport_iff.mpr ⟨j, hj, hmem⟩)⟩

/-- Along an order-`k` admissible segment, each active wall meets `[0, 1]` in at most one point. -/
theorem subsingleton_crossing_wall_of_admissible {D : ScatteringDiagram J d hi H} {k : ℕ}
    {x y : V} (hxy : D.IsOrderAdmissibleSegment k x y) {j : J} (hj : j ∈ D.activeIndices k) :
    {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ AffineMap.lineMap x y t ∈ (D.wall j).carrier}.Subsingleton :=
  fun _ ⟨ht₁, hm₁⟩ _ ⟨_, hm₂⟩ ↦
    (affineSpan ℝ (D.wall j).carrier).subsingleton_preimage_lineMap
      (by rw [vsub_eq_sub, (D.wall j).mem_direction_affineSpan_iff]; exact hxy.2.2.2 _ ht₁ j hj hm₁)
      (subset_affineSpan ℝ _ hm₁) (subset_affineSpan ℝ _ hm₂)

/-- Finiteness of the set `T_{≤ k}(𝔇; x, y)` of interior wall-crossing parameters. -/
theorem finite_crossingParams {D : ScatteringDiagram J d hi H} {k : ℕ} {x y : V}
    (hxy : D.IsOrderAdmissibleSegment k x y) :
    {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ j ∈ D.activeIndices k, AffineMap.lineMap x y t ∈ (D.wall j).carrier}.Finite :=
  ((D.activeIndices k).finite_toSet.biUnion fun _ hj ↦
    (D.subsingleton_crossing_wall_of_admissible hxy hj).finite).subset
    fun _ ⟨ht, _, hj, hmem⟩ ↦ Set.mem_biUnion hj ⟨Set.Ioo_subset_Icc_self ht, hmem⟩

/-- Finite set `T_{≤ k}(𝔇; x, y)` of crossing parameters `t ∈ (0, 1)` along `(x, y)`. -/
noncomputable def crossingParams (D : ScatteringDiagram J d hi H) {k : ℕ} {x y : V}
    (hxy : D.IsOrderAdmissibleSegment k x y) : Finset ℝ := (D.finite_crossingParams hxy).toFinset

/-- Definitional expansion of `ScatteringDiagram.crossingParams`. -/
theorem crossingParams_def (D : ScatteringDiagram J d hi H) {k : ℕ} {x y : V}
    (hxy : D.IsOrderAdmissibleSegment k x y) :
    D.crossingParams hxy = (D.finite_crossingParams hxy).toFinset := rfl

/-- Parameter `t` belongs to `D.crossingParams hxy` iff `t ∈ (0, 1)` hits an active wall. -/
@[simp, grind =] theorem mem_crossingParams_iff {D : ScatteringDiagram J d hi H} {k : ℕ} {x y : V}
    {hxy : D.IsOrderAdmissibleSegment k x y} {t : ℝ} :
    t ∈ D.crossingParams hxy ↔ t ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ j ∈ D.activeIndices k, AffineMap.lineMap x y t ∈ (D.wall j).carrier :=
  (D.finite_crossingParams hxy).mem_toFinset

/-- Crossing parameters along `(x, y)` coincide with `[0, 1]` contacts with `D.orderSupport k`. -/
theorem mem_crossingParams_iff_mem_orderSupport {D : ScatteringDiagram J d hi H} {k : ℕ}
    {x y : V} {hxy : D.IsOrderAdmissibleSegment k x y} {t : ℝ} :
    t ∈ D.crossingParams hxy ↔
      t ∈ Set.Icc (0 : ℝ) 1 ∧ AffineMap.lineMap x y t ∈ D.orderSupport k := by
  rw [mem_crossingParams_iff, mem_orderSupport_iff]
  exact ⟨fun ⟨ht, hmem⟩ ↦ ⟨Set.Ioo_subset_Icc_self ht, hmem⟩,
    fun ⟨ht, j, hj, hmem⟩ ↦ ⟨D.mem_Ioo_of_admissible_contact hxy ht hj hmem, j, hj, hmem⟩⟩

/-- Left subsegment admissibility at `s ∈ (0, 1)` outside `D.orderSupport k`. -/
theorem IsOrderAdmissibleSegment.subdivide_left {D : ScatteringDiagram J d hi H} {k : ℕ}
    {x y : V} (hxy : D.IsOrderAdmissibleSegment k x y) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hz : AffineMap.lineMap x y s ∉ D.orderSupport k) :
    D.IsOrderAdmissibleSegment k x (AffineMap.lineMap x y s) := by
  have hl (u : ℝ) : AffineMap.lineMap x (AffineMap.lineMap x y s) u =
      AffineMap.lineMap x y (u * s) := by
    simp only [AffineMap.lineMap_apply_module']; match_scalars <;> ring
  have hd : AffineMap.lineMap x y s - x = s • (y - x) := by
    rw [AffineMap.lineMap_apply_module', smul_sub]; match_scalars <;> ring
  refine ⟨hxy.1, hz, fun u hu ↦ ?_, fun u hu j hj hmem ↦ ?_⟩
  · rw [hl]
    exact hxy.2.2.1 _ ⟨mul_nonneg hu.1 hs.1.le, (mul_le_of_le_one_left hs.1.le hu.2).trans hs.2.le⟩
  · rw [hl] at hmem; rw [hd, map_smul, smul_eq_mul]
    exact mul_ne_zero hs.1.ne' (hxy.2.2.2 _
      ⟨mul_nonneg hu.1 hs.1.le, (mul_le_of_le_one_left hs.1.le hu.2).trans hs.2.le⟩ j hj hmem)

/-- Right subsegment admissibility at `s ∈ (0, 1)` outside `D.orderSupport k`. -/
theorem IsOrderAdmissibleSegment.subdivide_right {D : ScatteringDiagram J d hi H} {k : ℕ}
    {x y : V} (hxy : D.IsOrderAdmissibleSegment k x y) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hz : AffineMap.lineMap x y s ∉ D.orderSupport k) :
    D.IsOrderAdmissibleSegment k (AffineMap.lineMap x y s) y := by
  have hr (u : ℝ) : AffineMap.lineMap (AffineMap.lineMap x y s) y u =
      AffineMap.lineMap x y (s + u * (1 - s)) := by
    simp only [AffineMap.lineMap_apply_module']; match_scalars <;> ring
  have hd : y - AffineMap.lineMap x y s = (1 - s) • (y - x) := by
    rw [AffineMap.lineMap_apply_module', smul_sub]; match_scalars <;> ring
  refine ⟨hz, hxy.2.1, fun u hu ↦ ?_, fun u hu j hj hmem ↦ ?_⟩
  · rw [hr]; exact hxy.2.2.1 _ ⟨by nlinarith [hu.1, hs.1, hs.2], by nlinarith [hu.2, hs.2]⟩
  · rw [hr] at hmem; rw [hd, map_smul, smul_eq_mul]
    exact mul_ne_zero (sub_pos.mpr hs.2).ne'
      (hxy.2.2.2 _ ⟨by nlinarith [hu.1, hs.1, hs.2], by nlinarith [hu.2, hs.2]⟩ j hj hmem)

/-- Order-`k` admissibility of a finite nonempty vertex list `γ : List V`. -/
def IsOrderAdmissiblePath (D : ScatteringDiagram J d hi H) (k : ℕ) (γ : List V) : Prop :=
  γ ≠ [] ∧ (∀ p ∈ γ, p ∉ D.orderSupport k) ∧ γ.IsChain (D.IsOrderAdmissibleSegment k)

/-- Definitional unfolding of `ScatteringDiagram.IsOrderAdmissiblePath`. -/
theorem isOrderAdmissiblePath_def (D : ScatteringDiagram J d hi H) (k : ℕ) (γ : List V) :
    D.IsOrderAdmissiblePath k γ ↔
      γ ≠ [] ∧ (∀ p ∈ γ, p ∉ D.orderSupport k) ∧ γ.IsChain (D.IsOrderAdmissibleSegment k) :=
  Iff.rfl

/-- The empty vertex list `[]` is never an order-`k` admissible polygonal path. -/
@[simp] theorem not_isOrderAdmissiblePath_nil (D : ScatteringDiagram J d hi H) (k : ℕ) :
    ¬ D.IsOrderAdmissiblePath k [] := fun h ↦ h.1 rfl

/-- A singleton path `[p]` is order-`k` admissible iff `p ∉ D.orderSupport k`. -/
@[simp, grind =] theorem isOrderAdmissiblePath_singleton {D : ScatteringDiagram J d hi H} {k : ℕ}
    {p : V} : D.IsOrderAdmissiblePath k [p] ↔ p ∉ D.orderSupport k := by
  simp [IsOrderAdmissiblePath]

/-- Recursive characterization of `IsOrderAdmissiblePath` on `p :: q :: rest`. -/
@[simp, grind =] theorem isOrderAdmissiblePath_cons_cons {D : ScatteringDiagram J d hi H} {k : ℕ}
    {p q : V} {rest : List V} :
    D.IsOrderAdmissiblePath k (p :: q :: rest) ↔
      D.IsOrderAdmissibleSegment k p q ∧ D.IsOrderAdmissiblePath k (q :: rest) := by
  simp only [isOrderAdmissiblePath_def, List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons]
  exact ⟨fun ⟨_, ⟨_, hq, hrest⟩, hseg, hch⟩ ↦ ⟨hseg, List.cons_ne_nil _ _, ⟨hq, hrest⟩, hch⟩,
    fun ⟨hseg, _, ⟨hq, hrest⟩, hch⟩ ↦ ⟨List.cons_ne_nil _ _, ⟨hseg.1, hq, hrest⟩, hseg, hch⟩⟩

/-- Exact equivalence with the `r = 0` / `r ≥ 1` piecewise formulation of admissible paths. -/
theorem isOrderAdmissiblePath_iff_singleton_or_chain {D : ScatteringDiagram J d hi H} {k : ℕ}
    {γ : List V} :
    D.IsOrderAdmissiblePath k γ ↔
      (∃ p₀ : V, γ = [p₀] ∧ p₀ ∉ D.orderSupport k) ∨
        (2 ≤ γ.length ∧ γ.IsChain (D.IsOrderAdmissibleSegment k)) := by
  induction γ with
  | nil => simp
  | cons p rest ih =>
    cases rest with
    | nil => simp
    | cons q tail =>
      rw [isOrderAdmissiblePath_cons_cons, ih, List.isChain_cons_cons]
      refine ⟨fun ⟨hseg, hrest⟩ ↦ Or.inr ⟨by simp, hseg, ?_⟩, ?_⟩
      · rcases hrest with ⟨_, hq, -⟩ | ⟨_, hch⟩
        · injection hq with _ hq2; subst hq2; simp
        · exact hch
      · rintro (⟨_, heq, -⟩ | ⟨_, hseg, hch⟩)
        · injection heq with _ hnil; cases hnil
        · exact ⟨hseg, match tail with
            | [] => Or.inl ⟨q, rfl, hseg.2.1⟩ | _ :: _ => Or.inr ⟨by simp, hch⟩⟩

/-- Every order-`k` admissible polygonal path is nonempty. -/
theorem IsOrderAdmissiblePath.ne_nil {D : ScatteringDiagram J d hi H} {k : ℕ} {γ : List V}
    (hγ : D.IsOrderAdmissiblePath k γ) : γ ≠ [] := hγ.1

/-- Path admissibility at cutoff `l` implies admissibility at any lower cutoff `k ≤ l`. -/
theorem IsOrderAdmissiblePath.of_le {D : ScatteringDiagram J d hi H} {k l : ℕ} (h : k ≤ l)
    {γ : List V} (hγ : D.IsOrderAdmissiblePath l γ) : D.IsOrderAdmissiblePath k γ :=
  ⟨hγ.1, fun p hp hmem ↦ hγ.2.1 p hp (D.orderSupport_mono h hmem),
   hγ.2.2.imp fun _ _ hseg ↦ hseg.of_le h⟩

/-- Concatenating two order-`k` admissible paths sharing a common endpoint `p` is admissible. -/
theorem IsOrderAdmissiblePath.append {D : ScatteringDiagram J d hi H} {k : ℕ}
    {γ₁ γ₂ : List V} {p : V} (h₁ : D.IsOrderAdmissiblePath k (γ₁ ++ [p]))
    (h₂ : D.IsOrderAdmissiblePath k (p :: γ₂)) : D.IsOrderAdmissiblePath k (γ₁ ++ p :: γ₂) := by
  induction γ₁ with
  | nil => exact h₂
  | cons q rest ih =>
    cases rest with
    | nil =>
      rw [List.singleton_append] at h₁ ⊢
      exact isOrderAdmissiblePath_cons_cons.mpr ⟨(isOrderAdmissiblePath_cons_cons.mp h₁).1, h₂⟩
    | cons r tail =>
      simp only [List.cons_append, isOrderAdmissiblePath_cons_cons] at h₁ ⊢
      exact ⟨h₁.1, ih h₁.2⟩

/-- Reversing an order-`k` admissible polygonal path preserves order-`k` admissibility. -/
theorem IsOrderAdmissiblePath.reverse {D : ScatteringDiagram J d hi H} {k : ℕ} {γ : List V}
    (hγ : D.IsOrderAdmissiblePath k γ) : D.IsOrderAdmissiblePath k γ.reverse := by
  induction γ with
  | nil => exact (hγ.ne_nil rfl).elim
  | cons p rest ih =>
    cases rest with
    | nil => simpa using hγ
    | cons q tail =>
      rw [isOrderAdmissiblePath_cons_cons] at hγ
      rw [show (p :: q :: tail).reverse = tail.reverse ++ q :: [p] by
        simp [List.reverse_cons, List.append_assoc]]
      exact (by simpa [List.reverse_cons] using ih hγ.2 :
        D.IsOrderAdmissiblePath k (tail.reverse ++ [q])).append
        (isOrderAdmissiblePath_cons_cons.mpr
          ⟨hγ.1.symm, isOrderAdmissiblePath_singleton.mpr hγ.1.1⟩)

/-- Full `𝔇`-admissibility of a polygonal path `γ`: order-`k` admissible at every cutoff `k`. -/
def IsAdmissiblePath (D : ScatteringDiagram J d hi H) (γ : List V) : Prop :=
  ∀ k : ℕ, D.IsOrderAdmissiblePath k γ

/-- Definitional characterization of `ScatteringDiagram.IsAdmissiblePath`. -/
@[simp, grind =] theorem isAdmissiblePath_iff {D : ScatteringDiagram J d hi H} {γ : List V} :
    D.IsAdmissiblePath γ ↔ ∀ k : ℕ, D.IsOrderAdmissiblePath k γ := Iff.rfl

/-- A `𝔇`-admissible polygonal path is order-`k` admissible at every cutoff `k`. -/
theorem IsAdmissiblePath.orderAdmissible {D : ScatteringDiagram J d hi H} {γ : List V}
    (hγ : D.IsAdmissiblePath γ) (k : ℕ) : D.IsOrderAdmissiblePath k γ := hγ k

/-- Reversing a `𝔇`-admissible polygonal path preserves `𝔇`-admissibility. -/
theorem IsAdmissiblePath.reverse {D : ScatteringDiagram J d hi H} {γ : List V}
    (hγ : D.IsAdmissiblePath γ) : D.IsAdmissiblePath γ.reverse := fun k ↦ (hγ k).reverse
end Basic

end ScatteringDiagram

/-! ### 4. Wall-Crossing Signs and Planar Wall Witness -/

section CrossingSign
variable {Λ V : Type*} [AddCommGroup Λ] [AddCommGroup V] [Module ℝ V] {i : Λ →+ V}
/-- Wall-crossing sign `ε_m(v) = -sgn(m_ℝ(v)) ∈ {-1, 0, +1}`. -/
noncomputable def wallCrossingSign (hi : Toric.IsIntegralLattice i) (m : Λ →+ ℤ) (v : V) : ℤ :=
  -(SignType.sign (hi.realCharacter m v) : ℤ)

/-- Definitional expansion of `wallCrossingSign`. -/
theorem wallCrossingSign_def (hi : Toric.IsIntegralLattice i) (m : Λ →+ ℤ) (v : V) :
    wallCrossingSign hi m v = -(SignType.sign (hi.realCharacter m v) : ℤ) := rfl

/-- When `0 < hi.realCharacter m v`, `wallCrossingSign hi m v = -1`. -/
theorem wallCrossingSign_of_pos {hi : Toric.IsIntegralLattice i} {m : Λ →+ ℤ} {v : V}
    (hv : 0 < hi.realCharacter m v) : wallCrossingSign hi m v = -1 := by
  rw [wallCrossingSign_def, _root_.sign_pos hv, SignType.coe_one]

/-- When `hi.realCharacter m v < 0`, `wallCrossingSign hi m v = 1`. -/
theorem wallCrossingSign_of_neg {hi : Toric.IsIntegralLattice i} {m : Λ →+ ℤ} {v : V}
    (hv : hi.realCharacter m v < 0) : wallCrossingSign hi m v = 1 := by
  rw [wallCrossingSign_def, _root_.sign_neg hv, SignType.coe_neg, SignType.coe_one, neg_neg]

/-- When `hi.realCharacter m v = 0`, `wallCrossingSign hi m v = 0`. -/
theorem wallCrossingSign_of_eq_zero {hi : Toric.IsIntegralLattice i} {m : Λ →+ ℤ} {v : V}
    (hv : hi.realCharacter m v = 0) : wallCrossingSign hi m v = 0 := by
  rw [wallCrossingSign_def, hv, sign_zero, SignType.coe_zero, neg_zero]

/-- Wall-crossing sign vanishes when the integral normal is `0`. -/
@[simp, grind =] theorem wallCrossingSign_zero_left (hi : Toric.IsIntegralLattice i) (v : V) :
    wallCrossingSign hi 0 v = 0 := wallCrossingSign_of_eq_zero (by simp)

/-- Wall-crossing sign vanishes when the velocity vector is `0`. -/
@[simp, grind =] theorem wallCrossingSign_zero_right (hi : Toric.IsIntegralLattice i)
    (m : Λ →+ ℤ) : wallCrossingSign hi m 0 = 0 := wallCrossingSign_of_eq_zero (map_zero _)

/-- Negating the integral normal negates `wallCrossingSign`. -/
@[simp, grind =] theorem wallCrossingSign_neg_left (hi : Toric.IsIntegralLattice i) (m : Λ →+ ℤ)
    (v : V) : wallCrossingSign hi (-m) v = -wallCrossingSign hi m v := by
  rw [wallCrossingSign_def, wallCrossingSign_def, map_neg, LinearMap.neg_apply, Left.sign_neg,
    SignType.coe_neg, neg_neg]

/-- Negating the velocity vector negates `wallCrossingSign`. -/
@[simp, grind =] theorem wallCrossingSign_neg_right (hi : Toric.IsIntegralLattice i) (m : Λ →+ ℤ)
    (v : V) : wallCrossingSign hi m (-v) = -wallCrossingSign hi m v := by
  rw [wallCrossingSign_def, wallCrossingSign_def, map_neg, Left.sign_neg, SignType.coe_neg, neg_neg]

/-- Positive real rescaling of the direction `v` preserves `wallCrossingSign hi m v`. -/
theorem wallCrossingSign_smul_pos (hi : Toric.IsIntegralLattice i) (m : Λ →+ ℤ) {c : ℝ}
    (hc : 0 < c) (v : V) : wallCrossingSign hi m (c • v) = wallCrossingSign hi m v := by
  rcases lt_trichotomy (hi.realCharacter m v) 0 with hlt | heq | hgt
  · rw [wallCrossingSign_of_neg hlt, wallCrossingSign_of_neg]
    rw [map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg hc hlt
  · rw [wallCrossingSign_of_eq_zero heq, wallCrossingSign_of_eq_zero]
    rw [map_smul, smul_eq_mul, heq, mul_zero]
  · rw [wallCrossingSign_of_pos hgt, wallCrossingSign_of_pos]
    rw [map_smul, smul_eq_mul]; exact mul_pos hc hgt

/-- `wallCrossingSign hi m v` takes values in `{-1, 0, 1}`. -/
theorem wallCrossingSign_mem (hi : Toric.IsIntegralLattice i) (m : Λ →+ ℤ) (v : V) :
    wallCrossingSign hi m v ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases lt_trichotomy (hi.realCharacter m v) 0 with hlt | heq | hgt
  · simp [wallCrossingSign_of_neg hlt]
  · simp [wallCrossingSign_of_eq_zero heq]
  · simp [wallCrossingSign_of_pos hgt]
end CrossingSign

section PlanarWitness
private def planarWallIntCast : ℤ × ℤ →+ ℝ × ℝ := (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)

private lemma isIntegralLattice_planarWallIntCast : Toric.IsIntegralLattice planarWallIntCast :=
  let h1 := Toric.isIntegralLattice_of_basis (.singleton Unit ℤ) (.singleton Unit ℝ) (by simp)
  h1.prod h1

private lemma realCharacter_planarWallFstNormal :
    isIntegralLattice_planarWallIntCast.realCharacter rankTwoFstNormal = LinearMap.snd ℝ ℝ ℝ :=
  (isIntegralLattice_planarWallIntCast.eq_realCharacter fun _ ↦ by simp [planarWallIntCast]).symm

/-- Nonvanishing of the cutoff-`1` projection of `rankTwoFstWallGen` in `CompletedLie`. -/
theorem rankTwoFstWallGen_proj_one_ne_zero :
    (CompletedLie.ofLie (d := nonnegQuadrantPositiveDegrees)
      (ℒ := tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant) rankTwoFstWallGen).proj 1 ≠ 0 := by
  intro h0
  have hmem := (nonnegQuadrantPositiveDegrees.mem_degreeIdeal_iff _).mp
    ((LieSubmodule.Quotient.mk_eq_zero _).mp h0) (1, 0) (by simp)
  have hgrade : rankTwoFstWallGen ∈ tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant (1, 0) :=
    ofHomogeneous_mem_tropicalVertexGrade (1, 0) (by simp) (by decide) _ (by simp)
  rw [DirectSum.decompose_of_mem_same _ hgrade] at hmem
  simpa using DFunLike.congr_fun (TropicalVertexLie.ofHomogeneous_eq_zero_iff.mp hmem) (0, 1)

/-- Domain-authentic planar witness (`ℝ × ℝ`, `ℤ × ℤ`, `TropicalVertexLie ℚ`) exhibiting both an
admissible transverse crossing path with nonempty `crossingParams` and a non-admissible path on
the wall support. -/
theorem exists_nontrivial_planar_scatteringDiagram_admissiblePath :
    ∃ (i : ℤ × ℤ →+ ℝ × ℝ) (hi : Toric.IsIntegralLattice i)
      (D : ScatteringDiagram Unit nonnegQuadrantPositiveDegrees hi
        (tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant))
      (hseg : D.IsOrderAdmissibleSegment 1 (0, -1) (0, 1)),
      D.IsAdmissiblePath [(0, -1), (0, 1)] ∧ (1 / 2 : ℝ) ∈ D.crossingParams hseg ∧
        ¬ D.IsOrderAdmissiblePath 1 [(0, 0)] := by
  let hi := isIntegralLattice_planarWallIntCast; let d := nonnegQuadrantPositiveDegrees
  let H := tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant
  have hm : rankTwoFstNormal ≠ 0 := fun h0 ↦ by simpa using DFunLike.congr_fun h0 (0, 1)
  let w : ScatteringWall d hi H := ScatteringWall.ofHyperplane d hi H rankTwoFstNormal hm 0
    (CompletedLie.ofLie rankTwoFstWallGen)
    (proj_ofLie_mem_truncatedTotalWallSubmodule d H rankTwoFstWallGen_mem_wall)
  let D : ScatteringDiagram Unit d hi H := ScatteringDiagram.single w
  have hnot_supp : ∀ p : ℝ × ℝ, p.2 ≠ 0 → ∀ k : ℕ, p ∉ D.orderSupport k := fun p hp2 k hsupp ↦ by
    obtain ⟨_, _, hmem⟩ := D.mem_orderSupport_iff.mp hsupp
    exact hp2 (by simpa [D, w, realCharacter_planarWallFstNormal] using hmem)
  have hadm : D.IsAdmissiblePath [(0, -1), (0, 1)] := fun k ↦ by
    refine D.isOrderAdmissiblePath_cons_cons.mpr
      ⟨⟨hnot_supp _ (by norm_num) k, hnot_supp _ (by norm_num) k, fun t _ hsing ↦ ?_,
        fun _ _ _ _ _ ↦ by simp [D, w, realCharacter_planarWallFstNormal]⟩,
       D.isOrderAdmissiblePath_singleton.mpr (hnot_supp _ (by norm_num) k)⟩
    rcases D.mem_orderSingularLocus_iff.mp hsing with ⟨⟨u, _⟩, hfr⟩ | ⟨⟨_, _⟩, ⟨_, _⟩, hne, _⟩
    · rw [ScatteringDiagram.single_wall w u, ScatteringWall.intrinsicFrontier_ofHyperplane] at hfr
      exact Set.notMem_empty _ hfr
    · exact hne rfl
  let hseg := (D.isOrderAdmissiblePath_cons_cons.mp (hadm.orderAdmissible 1)).1
  refine ⟨planarWallIntCast, hi, D, hseg, hadm, D.mem_crossingParams_iff.mpr
    ⟨⟨by norm_num, by norm_num⟩, (), D.mem_activeIndices_iff.mpr rankTwoFstWallGen_proj_one_ne_zero,
      by rw [ScatteringDiagram.single_wall, ScatteringWall.ofHyperplane_carrier, Set.mem_ofPred_eq,
           realCharacter_planarWallFstNormal, AffineMap.lineMap_apply_module']; norm_num⟩,
    fun hbad ↦ D.isOrderAdmissiblePath_singleton.mp hbad (D.mem_orderSupport_iff.mpr
      ⟨(), D.mem_activeIndices_iff.mpr rankTwoFstWallGen_proj_one_ne_zero,
        by simp [D, w, realCharacter_planarWallFstNormal]⟩)⟩
end PlanarWitness

end TauCeti
