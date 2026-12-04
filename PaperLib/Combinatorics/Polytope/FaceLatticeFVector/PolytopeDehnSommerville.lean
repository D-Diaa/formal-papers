module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
import PaperLib.Analysis.PolyhedralBanach.FacePoly

/-!
# Minkowski-Weyl Equivalence, Graded Face Lattice, Diamond Property, and Dehn-Sommerville

This module develops four foundational pillars of convex polytope combinatorics over standard Lean
axioms:

1. **V-polytopes, H-polyhedra, Fourier-Motzkin elimination, and Minkowski-Weyl equivalence**:
   we define V-polytopes (`IsVPolytope`) and H-polyhedra (`IsHPolyhedron`), prove exact
   one-variable Fourier-Motzkin elimination (`fourierMotzkin_elim_one`) together with closure of
   H-polyhedra under coordinate projection (`IsHPolyhedron.snd_image`), and establish the
   Minkowski-Weyl equivalence (`vPolytope_iff_bounded_hPolytope`): in any finite-dimensional real
   normed space, a set is a V-polytope if and only if it is a bounded H-polyhedron.
2. **Exposed faces, face rank, grading, and the diamond property**:
   we define exposed faces (`IsExposedFace`) and face lattice rank (`faceRank`), prove chain
   grading (`exists_face_between_of_faceRank_lt`), and prove the diamond property of the face
   lattice of a convex polytope (`faceLattice_graded_diamondProperty`): every rank-two interval
   `[F, G]` in the face lattice of a polytope contains exactly two intermediate faces.
3. **Simplicial f/h-vectors and Dehn-Sommerville symmetry**:
   we define the simplicial `h`-vector (`simplicialHVector`), record its polynomial and binomial
   identities, prove Dehn-Sommerville symmetry (`dehnSommerville_hVector_symm`) for Eulerian
   spheres, and derive the equivalent alternating-sum `f`-vector Dehn-Sommerville equations
   (`dehnSommerville_fVector_relation`).
4. **Non-degenerate positive and negative witnesses**:
   we exhibit explicit polytope, exposed-face, diamond-property, and Eulerian-sphere witnesses
   together with counterexamples showing the necessity of boundedness, extremality, and the
   Eulerian sphere condition.

## Main Definitions

* `Combinatorics.PolytopeRigidity.IsVPolytope`: convex hull of a finite set of points.
* `Combinatorics.PolytopeRigidity.IsHPolyhedron`: finite intersection of closed half-spaces.
* `Combinatorics.PolytopeRigidity.IsExposedFace`: face cut out by a supporting hyperplane.
* `Combinatorics.PolytopeRigidity.faceRank`: lattice rank (`0` for `∅`, `affineDim F + 1` else).
* `Combinatorics.PolytopeRigidity.simplicialHVector`: the `h`-vector of a simplicial complex.

## Main Theorems

* `Combinatorics.PolytopeRigidity.fourierMotzkin_elim_one`
* `Combinatorics.PolytopeRigidity.IsHPolyhedron.snd_image`
* `Combinatorics.PolytopeRigidity.vPolytope_iff_bounded_hPolytope`
* `Combinatorics.PolytopeRigidity.exists_face_between_of_faceRank_lt`
* `Combinatorics.PolytopeRigidity.faceLattice_graded_diamondProperty`
* `Combinatorics.PolytopeRigidity.dehnSommerville_hVector_symm`
* `Combinatorics.PolytopeRigidity.dehnSommerville_fVector_relation`
-/

namespace Combinatorics.PolytopeRigidity

open Set Filter
open scoped Polynomial

public section

/-! ### Section 1: V-Polytopes, H-Polyhedra, Fourier-Motzkin Elimination & Minkowski-Weyl -/

/-- A subset `P` of a real vector space is a V-polytope if it is the convex hull of a finite set
of points. -/
def IsVPolytope {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) : Prop :=
  Convex.IsPolytope P

/-- Definitional unfolding of `IsVPolytope`. -/
theorem isVPolytope_def {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) :
    IsVPolytope P = Convex.IsPolytope P := by rfl

/-- Characterization of a V-polytope as the convex hull of a finite set. -/
@[simp]
theorem isVPolytope_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} :
    IsVPolytope P ↔ ∃ S : Finset E, convexHull ℝ (S : Set E) = P :=
  Convex.isPolytope_iff

/-- The empty set is a V-polytope. -/
theorem isVPolytope_empty {E : Type*} [AddCommGroup E] [Module ℝ E] :
    IsVPolytope (∅ : Set E) :=
  Convex.isPolytope_empty

/-- Every singleton is a V-polytope. -/
theorem isVPolytope_singleton {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    IsVPolytope ({x} : Set E) :=
  Convex.isPolytope_singleton x

/-- Every closed line segment is a V-polytope. -/
theorem isVPolytope_segment {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    IsVPolytope (segment ℝ x y) :=
  Convex.isPolytope_segment x y

/-- Every V-polytope is convex. -/
theorem IsVPolytope.convex {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}
    (hP : IsVPolytope P) : Convex ℝ P :=
  Convex.IsPolytope.convex hP

/-- Every V-polytope in a real normed space is compact. -/
theorem IsVPolytope.isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hP : IsVPolytope P) : IsCompact P :=
  Convex.IsPolytope.isCompact hP

/-- Every V-polytope in a real normed space is bounded. -/
theorem IsVPolytope.isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hP : IsVPolytope P) : Bornology.IsBounded P :=
  Convex.IsPolytope.isBounded hP

/-- The image of a V-polytope under a linear map is a V-polytope. -/
theorem IsVPolytope.image_linearMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {P : Set E} (hP : IsVPolytope P) (f : E →ₗ[ℝ] F) :
    IsVPolytope (f '' P) :=
  Convex.IsPolytope.image_linearMap hP f

/-- A subset `P` of a real normed space is an H-polyhedron if it is the intersection of finitely
many closed half-spaces `{x | a_i x ≤ b_i}` determined by continuous linear functionals. -/
def IsHPolyhedron {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) : Prop :=
  ∃ (m : ℕ) (a : Fin m → StrongDual ℝ E) (b : Fin m → ℝ), P = ⋂ i, {x : E | a i x ≤ b i}

/-- Definitional unfolding of `IsHPolyhedron`. -/
theorem isHPolyhedron_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) :
    IsHPolyhedron P =
      (∃ (m : ℕ) (a : Fin m → StrongDual ℝ E) (b : Fin m → ℝ),
        P = ⋂ i, {x : E | a i x ≤ b i}) := by rfl

/-- Characterization of an H-polyhedron by finitely many closed linear inequalities. -/
theorem isHPolyhedron_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} :
    IsHPolyhedron P ↔
      ∃ (m : ℕ) (a : Fin m → StrongDual ℝ E) (b : Fin m → ℝ),
        P = ⋂ i, {x : E | a i x ≤ b i} := Iff.rfl

/-- An H-polyhedron is equivalent to a `TauCeti.IsConvexPolyhedron`. -/
theorem isHPolyhedron_iff_isConvexPolyhedron {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} :
    IsHPolyhedron P ↔ TauCeti.IsConvexPolyhedron P := by
  rw [isHPolyhedron_iff, TauCeti.isConvexPolyhedron_iff]
  constructor
  · rintro ⟨m, a, b, rfl⟩
    refine ⟨m, fun i ↦ (a i).toContinuousAffineMap - ContinuousAffineMap.const ℝ E (b i), ?_⟩
    ext x
    simp
  · rintro ⟨n, g, rfl⟩
    refine ⟨n, fun i ↦ (g i).contLinear, fun i ↦ -(g i 0), ?_⟩
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    refine forall_congr' fun i ↦ ?_
    have hdecomp : g i x = (g i).contLinear x + g i 0 := by
      have h := (g i).map_vadd (0 : E) x
      simpa using h
    rw [hdecomp]
    constructor <;> intro h <;> linarith

/-- The empty set is an H-polyhedron. -/
theorem isHPolyhedron_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsHPolyhedron (∅ : Set E) :=
  ⟨1, fun _ ↦ 0, fun _ ↦ -1, by ext x; simp⟩

/-- The whole space is an H-polyhedron. -/
theorem isHPolyhedron_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsHPolyhedron (Set.univ : Set E) :=
  isHPolyhedron_iff_isConvexPolyhedron.mpr TauCeti.isConvexPolyhedron_univ

/-- Every H-polyhedron is closed. -/
theorem IsHPolyhedron.isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hP : IsHPolyhedron P) : IsClosed P :=
  (isHPolyhedron_iff_isConvexPolyhedron.mp hP).isClosed

/-- Every H-polyhedron is convex. -/
theorem IsHPolyhedron.convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hP : IsHPolyhedron P) : Convex ℝ P :=
  (isHPolyhedron_iff_isConvexPolyhedron.mp hP).convex

/-- The intersection of two H-polyhedra is an H-polyhedron. -/
theorem IsHPolyhedron.inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P Q : Set E}
    (hP : IsHPolyhedron P) (hQ : IsHPolyhedron Q) : IsHPolyhedron (P ∩ Q) :=
  isHPolyhedron_iff_isConvexPolyhedron.mpr
    ((isHPolyhedron_iff_isConvexPolyhedron.mp hP).inter
      (isHPolyhedron_iff_isConvexPolyhedron.mp hQ))

/-- Exact one-variable Fourier-Motzkin elimination for a finite system of real linear
inequalities `c i * t ≤ r i`. -/
theorem fourierMotzkin_elim_one {m : ℕ} (c r : Fin m → ℝ) :
    (∃ t : ℝ, ∀ i, c i * t ≤ r i) ↔
      (∀ i, c i = 0 → 0 ≤ r i) ∧
      (∀ i j, 0 < c i → c j < 0 → 0 ≤ (-c j) * r i + c i * r j) := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun i hi ↦ by simpa [hi] using ht i, fun i j hi hj ↦ ?_⟩
    have hi' := ht i
    have hj' := ht j
    nlinarith
  · rintro ⟨hzero, hpair⟩
    let q : Fin m → ℝ := fun i ↦ r i / c i
    let P : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < c i)
    let N : Finset (Fin m) := Finset.univ.filter (fun j ↦ c j < 0)
    have hlow_le_up : ∀ i ∈ P, ∀ j ∈ N, q j ≤ q i := by
      intro i hi j hj
      have hci : 0 < c i := (Finset.mem_filter.mp hi).2
      have hcj : c j < 0 := (Finset.mem_filter.mp hj).2
      have hneg : 0 < -c j := neg_pos.mpr hcj
      have hcond := hpair i j hci hcj
      have hmul : q j * (c i * (-c j)) ≤ q i * (c i * (-c j)) := by
        have h1 : q j * (c i * (-c j)) = -(c i * r j) := by
          dsimp [q]; field_simp [ne_of_lt hcj]
        have h2 : q i * (c i * (-c j)) = (-c j) * r i := by
          dsimp [q]; field_simp [ne_of_gt hci]
        linarith
      exact le_of_mul_le_mul_right hmul (mul_pos hci hneg)
    by_cases hP : P.Nonempty
    · let U : ℝ := (P.image q).min' (hP.image q)
      refine ⟨U, fun i ↦ ?_⟩
      rcases lt_trichotomy (c i) 0 with hci | hci | hci
      · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
        have hleU : q i ≤ U := Finset.le_min' (P.image q) (hP.image q) (q i) fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨k, hkP, rfl⟩
          exact hlow_le_up k hkP i hiN
        have hmul := mul_le_mul_of_nonpos_left hleU (le_of_lt hci)
        simpa [q, mul_div_cancel₀ _ (ne_of_lt hci)] using hmul
      · simpa [hci] using hzero i hci
      · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
        have hUle : U ≤ q i := Finset.min'_le (P.image q) (q i) (Finset.mem_image_of_mem q hiP)
        have hmul := mul_le_mul_of_nonneg_left hUle (le_of_lt hci)
        simpa [q, mul_div_cancel₀ _ (ne_of_gt hci)] using hmul
    · by_cases hN : N.Nonempty
      · let L : ℝ := (N.image q).max' (hN.image q)
        refine ⟨L, fun i ↦ ?_⟩
        rcases lt_trichotomy (c i) 0 with hci | hci | hci
        · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
          have hleL : q i ≤ L := Finset.le_max' (N.image q) (q i) (Finset.mem_image_of_mem q hiN)
          have hmul := mul_le_mul_of_nonpos_left hleL (le_of_lt hci)
          simpa [q, mul_div_cancel₀ _ (ne_of_lt hci)] using hmul
        · simpa [hci] using hzero i hci
        · exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩ hP
      · refine ⟨0, fun i ↦ ?_⟩
        rcases lt_trichotomy (c i) 0 with hci | hci | hci
        · exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩ hN
        · simpa [hci] using hzero i hci
        · exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩ hP

/-- Coordinate projection of an H-polyhedron in `ℝ × E` onto `E` is an H-polyhedron (via
Fourier-Motzkin elimination). -/
theorem IsHPolyhedron.snd_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set (ℝ × E)} (hP : IsHPolyhedron P) : IsHPolyhedron (Prod.snd '' P) := by
  rcases hP with ⟨m, a, b, rfl⟩
  let c : Fin m → ℝ := fun i ↦ a i (1, 0)
  let a' : Fin m → StrongDual ℝ E := fun i ↦ (a i).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hsplit : ∀ (i : Fin m) (t : ℝ) (x : E), a i (t, x) = c i * t + a' i x := by
    intro i t x
    have hpair : (t, x) = t • ((1 : ℝ), (0 : E)) + (0, x) := by ext <;> simp
    conv_lhs => rw [hpair]
    rw [map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hset :
      Prod.snd '' (⋂ i, {p : ℝ × E | a i p ≤ b i}) =
        {x : E | ∀ i : {i : Fin m // c i = 0},
          ((a' i.1).toContinuousAffineMap - ContinuousAffineMap.const ℝ E (b i.1)) x ≤ 0} ∩
        {x : E | ∀ p : {p : Fin m × Fin m // 0 < c p.1 ∧ c p.2 < 0},
          ((((-c p.1.2) • a' p.1.1 + c p.1.1 • a' p.1.2).toContinuousAffineMap -
            ContinuousAffineMap.const ℝ E
              ((-c p.1.2) * b p.1.1 + c p.1.1 * b p.1.2))) x ≤ 0} := by
    ext x
    constructor
    · rintro ⟨⟨t, y⟩, hp, rfl⟩
      have ht : ∀ i, c i * t ≤ b i - a' i y := fun i ↦ by
        have hi : a i (t, y) ≤ b i := (mem_iInter.mp hp) i
        rw [hsplit] at hi
        linarith
      have hfm := (fourierMotzkin_elim_one c (fun i ↦ b i - a' i y)).mp ⟨t, ht⟩
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨⟨i, j⟩, hi, hj⟩ ↦ ?_⟩
      · simp only [ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
          ContinuousAffineMap.coe_const, Function.const_apply]
        linarith [hfm.1 i hi]
      · simp only [ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
          add_apply, smul_apply, smul_eq_mul, ContinuousAffineMap.coe_const, Function.const_apply]
        linarith [hfm.2 i j hi hj]
    · rintro ⟨h1, h2⟩
      have hcond1 : ∀ i, c i = 0 → 0 ≤ b i - a' i x := fun i hi ↦ by
        have h := h1 ⟨i, hi⟩
        simp only [ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
          ContinuousAffineMap.coe_const, Function.const_apply] at h
        linarith
      have hcond2 : ∀ i j, 0 < c i → c j < 0 →
          0 ≤ (-c j) * (b i - a' i x) + c i * (b j - a' j x) := fun i j hi hj ↦ by
        have h := h2 ⟨(i, j), hi, hj⟩
        simp only [ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
          add_apply, smul_apply, smul_eq_mul, ContinuousAffineMap.coe_const,
          Function.const_apply] at h
        linarith
      rcases (fourierMotzkin_elim_one c (fun i ↦ b i - a' i x)).mpr ⟨hcond1, hcond2⟩ with ⟨t, ht⟩
      refine ⟨(t, x), mem_iInter.mpr fun i ↦ ?_, rfl⟩
      rw [mem_ofPred_eq, hsplit]
      linarith [ht i]
  rw [hset, isHPolyhedron_iff_isConvexPolyhedron]
  exact (TauCeti.isConvexPolyhedron_setOf_forall _).inter
    (TauCeti.isConvexPolyhedron_setOf_forall _)

/-- **Minkowski-Weyl Theorem (Polytope Equivalence)**: in a finite-dimensional real normed space,
a set is a V-polytope if and only if it is a bounded H-polyhedron. -/
theorem vPolytope_iff_bounded_hPolytope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} :
    IsVPolytope P ↔ IsHPolyhedron P ∧ Bornology.IsBounded P := by
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · exact ⟨fun _ ↦ ⟨isHPolyhedron_empty, Bornology.isBounded_empty⟩, fun _ ↦ isVPolytope_empty⟩
  · constructor
    · intro hP
      have hC : Convex.IsCompactPolyhedron P :=
        Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hPne, hP⟩
      exact ⟨isHPolyhedron_iff_isConvexPolyhedron.mpr hC.isConvexPolyhedron, hP.isBounded⟩
    · rintro ⟨hH, hB⟩
      have hComp : IsCompact P := Metric.isCompact_of_isClosed_isBounded hH.isClosed hB
      have hC : Convex.IsCompactPolyhedron P :=
        Convex.isCompactPolyhedron_iff.mpr
          ⟨hPne, hComp, isHPolyhedron_iff_isConvexPolyhedron.mp hH⟩
      exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hC).2

/-- Specialization of the Minkowski-Weyl equivalence to `EuclideanSpace ℝ (Fin d)`. -/
theorem vPolytope_iff_bounded_hPolytope_euclidean {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} :
    IsVPolytope P ↔ IsHPolyhedron P ∧ Bornology.IsBounded P :=
  vPolytope_iff_bounded_hPolytope

/-! ### Section 2: Exposed Faces, Face Rank, Grading & the Diamond Property -/

/-- A subset `F` of `P` is an exposed face of `P` if there exist a continuous linear functional
`l` and a scalar `c` such that `P ⊆ {x | l x ≤ c}` and `F = {x ∈ P | l x = c}`. -/
def IsExposedFace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P F : Set E) : Prop :=
  ∃ (l : StrongDual ℝ E) (c : ℝ), P ⊆ {x | l x ≤ c} ∧ F = {x ∈ P | l x = c}

/-- Definitional unfolding of `IsExposedFace`. -/
theorem isExposedFace_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P F : Set E) :
    IsExposedFace P F =
      (∃ (l : StrongDual ℝ E) (c : ℝ), P ⊆ {x | l x ≤ c} ∧ F = {x ∈ P | l x = c}) := by rfl

/-- Characterization of an exposed face by a supporting continuous linear functional. -/
theorem isExposedFace_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F : Set E} :
    IsExposedFace P F ↔
      ∃ (l : StrongDual ℝ E) (c : ℝ), P ⊆ {x | l x ≤ c} ∧ F = {x ∈ P | l x = c} := Iff.rfl

/-- `IsExposedFace P F` is equivalent to Mathlib's `IsExposed ℝ P F`. -/
theorem isExposedFace_iff_isExposed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P F : Set E} :
    IsExposedFace P F ↔ IsExposed ℝ P F := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact ⟨fun _ ↦ isExposed_empty, fun _ ↦ ⟨0, 1, fun _ _ ↦ by simp, by ext x; simp⟩⟩
  · constructor
    · rintro ⟨l, c, hPc, rfl⟩ _
      rcases hFne with ⟨x₀, hx₀P, hx₀c⟩
      refine ⟨l, ?_⟩
      ext x
      simp only [mem_ofPred_eq]
      exact ⟨fun ⟨hxP, hxc⟩ ↦ ⟨hxP, fun y hyP ↦ (hPc hyP).trans_eq hxc.symm⟩,
        fun ⟨hxP, hmax⟩ ↦ ⟨hxP, le_antisymm (hPc hxP) (hx₀c ▸ hmax x₀ hx₀P)⟩⟩
    · intro hExp
      rcases hExp hFne with ⟨l, rfl⟩
      rcases hFne with ⟨x₀, hx₀P, hx₀max⟩
      refine ⟨l, l x₀, fun y hyP ↦ hx₀max y hyP, ?_⟩
      ext x
      simp only [mem_ofPred_eq]
      exact ⟨fun ⟨hxP, hmax⟩ ↦ ⟨hxP, le_antisymm (hx₀max x hxP) (hmax x₀ hx₀P)⟩,
        fun ⟨hxP, hxc⟩ ↦ ⟨hxP, fun y hyP ↦ (hx₀max y hyP).trans_eq hxc.symm⟩⟩

/-- `IsExposedFace P F` coincides with `Convex.IsFace P F`. -/
theorem isExposedFace_iff_isFace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P F : Set E} :
    IsExposedFace P F ↔ Convex.IsFace P F :=
  isExposedFace_iff_isExposed.trans Convex.isFace_iff.symm

/-- The empty set is an exposed face of every set. -/
theorem isExposedFace_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) :
    IsExposedFace P ∅ :=
  isExposedFace_iff_isExposed.mpr isExposed_empty

/-- Every set is an exposed face of itself. -/
theorem isExposedFace_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) :
    IsExposedFace P P :=
  ⟨0, 0, fun _ _ ↦ by simp, by ext x; simp⟩

/-- An exposed face of `P` is a subset of `P`. -/
theorem IsExposedFace.subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F : Set E}
    (hF : IsExposedFace P F) : F ⊆ P := by
  rcases hF with ⟨_, _, _, rfl⟩
  exact sep_subset _ _

/-- The intersection of two exposed faces is an exposed face. -/
theorem IsExposedFace.inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P F G : Set E} (hF : IsExposedFace P F) (hG : IsExposedFace P G) :
    IsExposedFace P (F ∩ G) :=
  isExposedFace_iff_isFace.mpr
    ((isExposedFace_iff_isFace.mp hF).inter (isExposedFace_iff_isFace.mp hG))

/-- Transitivity of exposed faces for a polytope in a finite-dimensional real normed space. -/
theorem IsExposedFace.trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P F G : Set E} (hP : IsVPolytope P)
    (hG : IsExposedFace P G) (hFG : IsExposedFace G F) :
    IsExposedFace P F :=
  isExposedFace_iff_isFace.mpr
    ((isExposedFace_iff_isFace.mp hG).trans hP (isExposedFace_iff_isFace.mp hFG))

/-- For a subset `F` of an exposed face `G` of a polytope `P`, `F` is an exposed face of `P` if
and only if `F` is an exposed face of `G`. -/
theorem isExposedFace_of_subset_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P F G : Set E} (hP : IsVPolytope P)
    (hG : IsExposedFace P G) (hFG : F ⊆ G) :
    IsExposedFace P F ↔ IsExposedFace G F := by
  constructor
  · rintro ⟨l, c, hPc, hF⟩
    refine ⟨l, c, hG.subset.trans hPc, ?_⟩
    ext x
    exact ⟨fun hxF ↦ ⟨hFG hxF, (hF ▸ hxF).2⟩, fun ⟨hxG, hxc⟩ ↦ hF ▸ ⟨hG.subset hxG, hxc⟩⟩
  · exact hG.trans hP

/-- The lattice rank of a face `F`: `0` when `F` is empty, and `affineDim F + 1` when `F` is
nonempty. -/
noncomputable def faceRank {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E) : ℕ :=
  @ite ℕ F.Nonempty (Classical.propDecidable _) (Convex.affineDim F + 1) 0

/-- Definitional unfolding of `faceRank`. -/
theorem faceRank_def {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E)
    [Decidable F.Nonempty] :
    faceRank F = if F.Nonempty then Convex.affineDim F + 1 else 0 := by
  change @ite ℕ F.Nonempty (Classical.propDecidable _) (Convex.affineDim F + 1) 0 = _
  split_ifs <;> rfl

/-- The face rank of the empty set is `0`. -/
@[simp]
theorem faceRank_empty {E : Type*} [AddCommGroup E] [Module ℝ E] :
    faceRank (∅ : Set E) = 0 := by
  classical
  simp [faceRank_def]

/-- The face rank of a singleton is `1`. -/
@[simp]
theorem faceRank_singleton {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    faceRank ({x} : Set E) = 1 := by
  classical
  simp [faceRank_def]

/-- The face rank of a nonempty set `F` is `Convex.affineDim F + 1`. -/
theorem faceRank_of_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Set E}
    (hF : F.Nonempty) : faceRank F = Convex.affineDim F + 1 := by
  classical
  rw [faceRank_def, ite_eq_left_iff]
  exact fun h ↦ absurd hF h

/-- A set has face rank `0` if and only if it is empty. -/
theorem faceRank_eq_zero_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Set E} :
    faceRank F = 0 ↔ F = ∅ := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · rw [faceRank_of_nonempty hF]
    exact ⟨fun h ↦ absurd h (Nat.succ_ne_zero _), fun h ↦ absurd h hF.ne_empty⟩

/-- In a finite-dimensional real vector space, a set has face rank `1` if and only if it is a
singleton. -/
theorem faceRank_eq_one_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {F : Set E} :
    faceRank F = 1 ↔ ∃ x : E, F = {x} := by
  constructor
  · intro h
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simp at h
    · rw [faceRank_of_nonempty hF] at h
      have hsub := Convex.affineDim_eq_zero_iff_subsingleton.mp (Nat.succ.inj h)
      rcases hF with ⟨x, hx⟩
      exact ⟨x, hsub.eq_singleton_of_mem hx⟩
  · rintro ⟨x, rfl⟩
    exact faceRank_singleton x

/-- Face rank is monotone with respect to inclusion in finite-dimensional real vector spaces. -/
theorem faceRank_mono {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {F G : Set E} (hFG : F ⊆ G) : faceRank F ≤ faceRank G := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · rw [faceRank_of_nonempty hF, faceRank_of_nonempty (hF.mono hFG)]
    exact Nat.add_le_add_right (Convex.affineDim_mono hFG) 1

/-- Strict inclusion between exposed faces of a polytope strictly increases face rank. -/
theorem faceRank_lt_of_ssubset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P F G : Set E} (hP : IsVPolytope P)
    (hF : IsExposedFace P F) (hG : IsExposedFace P G) (hFG : F ⊂ G) :
    faceRank F < faceRank G := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rw [faceRank_empty, faceRank_of_nonempty (nonempty_iff_ne_empty.mpr hFG.ne.symm)]
    exact Nat.succ_pos _
  · have hGF : Convex.IsFace G F :=
      isExposedFace_iff_isFace.mp ((isExposedFace_of_subset_iff hP hG hFG.1).mp hF)
    have hGconv : Convex ℝ G :=
      (Convex.IsPolytope.of_isFace hP (isExposedFace_iff_isFace.mp hG)).convex
    rw [faceRank_of_nonempty hFne, faceRank_of_nonempty (hFne.mono hFG.1)]
    exact Nat.add_lt_add_right (Convex.affineDim_lt_of_isFace_ne hGconv hGF hFne hFG.ne) 1

/-- Face rank is invariant under affine equivalences. -/
theorem faceRank_image_affineEquiv {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] (e : E ≃ᵃ[ℝ] E') (F : Set E) :
    faceRank (e '' F) = faceRank F := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · rw [faceRank_of_nonempty (hF.image e), faceRank_of_nonempty hF,
      Convex.affineDim_image_affineEquiv]

/-- **Chain Grading**: whenever `F ⊆ G` are exposed faces of a polytope `P` with
`faceRank F + 1 < faceRank G`, there exists an exposed face `H` strictly between `F` and `G` of
rank `faceRank F + 1`. -/
theorem exists_face_between_of_faceRank_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P F G : Set E} (hP : IsVPolytope P)
    (hF : IsExposedFace P F) (hG : IsExposedFace P G) (hFG : F ⊆ G)
    (hrank : faceRank F + 1 < faceRank G) :
    ∃ H : Set E, IsExposedFace P H ∧ F ⊂ H ∧ H ⊂ G ∧ faceRank H = faceRank F + 1 := by
  have hGpoly : Convex.IsPolytope G :=
    Convex.IsPolytope.of_isFace hP (isExposedFace_iff_isFace.mp hG)
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rw [faceRank_empty] at hrank
    have hGne : G.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h; subst h; simp at hrank
    have hExtNe : (G.extremePoints ℝ).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      exact hGne.ne_empty (by rw [hGpoly.convexHull_extremePoints, h, convexHull_empty])
    rcases hExtNe with ⟨x, hxExt⟩
    have hxG : x ∈ G := extremePoints_subset hxExt
    have hxFaceG : IsExposedFace G {x} := by
      rw [isExposedFace_iff_isFace, ← (Convex.minimalFace_eq_singleton_iff hGpoly hxG).mpr hxExt]
      exact Convex.isFace_minimalFace hGpoly hxG
    refine ⟨{x}, hG.trans hP hxFaceG, empty_ssubset.mpr (singleton_nonempty x),
      ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hxG, fun heq ↦ ?_⟩, by simp⟩
    rw [← heq, faceRank_singleton] at hrank; omega
  · have hGne : G.Nonempty := hFne.mono hFG
    rw [faceRank_of_nonempty hFne, faceRank_of_nonempty hGne] at hrank
    have hGF : Convex.IsFace G F :=
      isExposedFace_iff_isFace.mp ((isExposedFace_of_subset_iff hP hG hFG).mp hF)
    have hFk : Convex.IsKFace G (Convex.affineDim F) F := Convex.isKFace_iff.mpr ⟨hGF, hFne, rfl⟩
    rcases Convex.exists_isKFace_succ_of_isKFace hGpoly hFk (by omega) with ⟨H, hFH, hHk⟩
    rcases Convex.isKFace_iff.mp hHk with ⟨hGH, hHne, hHdim⟩
    have hHrank : faceRank H = faceRank F + 1 := by
      rw [faceRank_of_nonempty hHne, faceRank_of_nonempty hFne, hHdim]
    refine ⟨H, hG.trans hP (isExposedFace_iff_isFace.mpr hGH),
      ssubset_iff_subset_ne.mpr ⟨hFH, fun heq ↦ by rw [heq] at hHrank; omega⟩,
      ssubset_iff_subset_ne.mpr ⟨(isExposedFace_iff_isFace.mpr hGH).subset, fun heq ↦ ?_⟩, hHrank⟩
    rw [heq, faceRank_of_nonempty hGne, faceRank_of_nonempty hFne] at hHrank; omega

private theorem exists_strongDual_vanish_apply_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {W : Submodule ℝ E} {u : E} (hu : u ∉ W) :
    ∃ ℓ : StrongDual ℝ E, (∀ w ∈ W, ℓ w = 0) ∧ ℓ u = 1 := by
  have hune : u ≠ 0 := fun h ↦ hu (h ▸ W.zero_mem)
  obtain ⟨D, hWD⟩ := Submodule.exists_isCompl (W ⊔ Submodule.span ℝ {u})
  let M : Submodule ℝ E := W ⊔ D
  have hcompl : IsCompl (Submodule.span ℝ {u}) M := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxS hxM
      rcases Submodule.mem_span_singleton.mp hxS with ⟨t, rfl⟩
      rcases Submodule.mem_sup.mp hxM with ⟨w, hwW, d, hdD, hwd⟩
      have hd0 : d = 0 := hWD.disjoint.le_bot
        ⟨by
          have : d = t • u - w := eq_sub_of_add_eq' hwd
          rw [this]
          exact Submodule.sub_mem _
            (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩))
            (Submodule.mem_sup_left hwW), hdD⟩
      rw [hd0, add_zero] at hwd
      by_cases ht : t = 0
      · simp [ht]
      · exfalso
        have : u ∈ W := by
          have := W.smul_mem t⁻¹ (hwd ▸ hwW)
          rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
        exact hu this
    · rw [codisjoint_iff, sup_comm]
      calc
        M ⊔ Submodule.span ℝ {u} = (W ⊔ Submodule.span ℝ {u}) ⊔ D := by dsimp [M]; ac_rfl
        _ = ⊤ := hWD.codisjoint.eq_top
  let spanEquiv : ℝ ≃ₗ[ℝ] Submodule.span ℝ {u} :=
    LinearEquiv.ofBijective
      (LinearMap.codRestrict (Submodule.span ℝ {u}) (LinearMap.toSpanSingleton ℝ E u)
        (fun t ↦ Submodule.mem_span_singleton.mpr ⟨t, rfl⟩))
      ⟨fun t₁ t₂ h ↦ smul_left_injective ℝ hune (congrArg Subtype.val h),
        fun ⟨_, hy⟩ ↦ by rcases Submodule.mem_span_singleton.mp hy with ⟨t, rfl⟩; exact ⟨t, rfl⟩⟩
  let ℓ_lin : E →ₗ[ℝ] ℝ :=
    spanEquiv.symm.toLinearMap.comp (Submodule.projectionOnto _ _ hcompl)
  refine ⟨ℓ_lin.toContinuousLinearMap, fun w hw ↦ ?_, ?_⟩
  · have hwM : w ∈ M := Submodule.mem_sup_left hw
    change spanEquiv.symm (Submodule.projectionOnto _ _ hcompl (⟨w, hwM⟩ : M)) = 0
    rw [Submodule.projectionOnto_apply_right hcompl ⟨w, hwM⟩, map_zero]
  · have huS : u ∈ Submodule.span ℝ {u} := Submodule.mem_span_singleton_self u
    change spanEquiv.symm (Submodule.projectionOnto _ _ hcompl (⟨u, huS⟩ : Submodule.span ℝ {u})) =
      1
    rw [Submodule.projectionOnto_apply_left hcompl ⟨u, huS⟩]
    apply spanEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    ext
    change u = (1 : ℝ) • u
    simp

private theorem vectorSpan_le_ker_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {l : StrongDual ℝ E} (h : ∀ x ∈ S, l x = 0) :
    vectorSpan ℝ S ≤ LinearMap.ker l.toLinearMap := by
  rw [vectorSpan_def ℝ S, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub, map_sub]
  rw [h x hx, h y hy, sub_self]

private theorem diamond_empty_base {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsVPolytope P) (hrank : faceRank P = 2) :
    ∃ H₁ H₂ : Set E, H₁ ≠ H₂ ∧ faceRank H₁ = 1 ∧ faceRank H₂ = 1 ∧
      ∀ H : Set E, (IsExposedFace P H ∧ ∅ ⊂ H ∧ H ⊂ P) ↔ H = H₁ ∨ H = H₂ := by
  have hPne : P.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; subst h; simp at hrank
  have hdim : Convex.affineDim P = 1 := by rw [faceRank_of_nonempty hPne] at hrank; omega
  rcases hPne with ⟨x₀, hx₀P⟩
  let V : Submodule ℝ E := vectorSpan ℝ P
  have hVne : V ≠ ⊥ := fun hbot ↦ by
    have h1 : Module.finrank ℝ V = 1 := hdim
    rw [hbot, finrank_bot] at h1
    omega
  obtain ⟨v₀, hv₀V, hv₀ne⟩ : ∃ v₀ ∈ V, v₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hVne (by ext x; exact ⟨fun hx ↦ h x hx, fun hx ↦ hx ▸ V.zero_mem⟩)
  have hVeq : V = Submodule.span ℝ {v₀} :=
    (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₀V)
      (by rw [finrank_span_singleton hv₀ne]; exact hdim.symm)).symm
  obtain ⟨ℓ, _, hℓv₀⟩ := exists_strongDual_vanish_apply_one
    (W := (⊥ : Submodule ℝ E)) (u := v₀) (by rw [Submodule.mem_bot]; exact hv₀ne)
  have hparam : ∀ x ∈ P, x = x₀ + ℓ (x - x₀) • v₀ := fun x hxP ↦ by
    have hxV : x - x₀ ∈ V := vsub_mem_vectorSpan ℝ hxP hx₀P
    rcases Submodule.mem_span_singleton.mp (hVeq ▸ hxV) with ⟨t, ht⟩
    have ht' : ℓ (x - x₀) = t := by rw [← ht, map_smul, hℓv₀, smul_eq_mul, mul_one]
    rw [ht', ht]; abel
  have hcont : ContinuousOn (fun x : E ↦ ℓ (x - x₀)) P :=
    (ℓ.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨x_a, hx_aP, hmin⟩ := hP.isCompact.exists_isMinOn ⟨x₀, hx₀P⟩ hcont
  obtain ⟨x_b, hx_bP, hmax⟩ := hP.isCompact.exists_isMaxOn ⟨x₀, hx₀P⟩ hcont
  let a : ℝ := ℓ (x_a - x₀)
  let b : ℝ := ℓ (x_b - x₀)
  have hab : a < b := lt_of_le_of_ne (hmin hx_bP) fun heq ↦ by
    have hsub : P.Subsingleton := fun x hxP y hyP ↦ by
      have hx : ℓ (x - x₀) = a := le_antisymm ((hmax hxP).trans_eq heq.symm) (hmin hxP)
      have hy : ℓ (y - x₀) = a := le_antisymm ((hmax hyP).trans_eq heq.symm) (hmin hyP)
      rw [hparam x hxP, hparam y hyP, hx, hy]
    have h0 := Convex.affineDim_eq_zero_iff_subsingleton.mpr hsub
    omega
  have hxab_ne : x_a ≠ x_b := fun heq ↦ by
    have : a = b := congrArg (fun x ↦ ℓ (x - x₀)) heq
    linarith
  have hFa : IsExposedFace P {x_a} := by
    refine ⟨-ℓ, -ℓ x_a, fun x hxP ↦ ?_, ?_⟩
    · simp only [mem_ofPred_eq, neg_apply, neg_le_neg_iff]
      have hle : ℓ (x_a - x₀) ≤ ℓ (x - x₀) := hmin hxP
      have h1 : ℓ (x_a - x₀) = ℓ x_a - ℓ x₀ := map_sub ℓ x_a x₀
      have h2 : ℓ (x - x₀) = ℓ x - ℓ x₀ := map_sub ℓ x x₀
      linarith
    · ext x
      simp only [mem_singleton_iff, mem_ofPred_eq, neg_apply, neg_inj]
      exact ⟨by rintro rfl; exact ⟨hx_aP, rfl⟩, fun ⟨hxP, hxeq⟩ ↦ by
        rw [hparam x hxP, hparam x_a hx_aP, map_sub, hxeq, ← map_sub]⟩
  have hFb : IsExposedFace P {x_b} := by
    refine ⟨ℓ, ℓ x_b, fun x hxP ↦ ?_, ?_⟩
    · simp only [mem_ofPred_eq]
      have hle : ℓ (x - x₀) ≤ ℓ (x_b - x₀) := hmax hxP
      have h1 : ℓ (x_b - x₀) = ℓ x_b - ℓ x₀ := map_sub ℓ x_b x₀
      have h2 : ℓ (x - x₀) = ℓ x - ℓ x₀ := map_sub ℓ x x₀
      linarith
    · ext x
      simp only [mem_singleton_iff, mem_ofPred_eq]
      exact ⟨by rintro rfl; exact ⟨hx_bP, rfl⟩, fun ⟨hxP, hxeq⟩ ↦ by
        rw [hparam x hxP, hparam x_b hx_bP, map_sub, hxeq, ← map_sub]⟩
  refine ⟨{x_a}, {x_b}, fun h ↦ hxab_ne (singleton_injective h),
    faceRank_singleton x_a, faceRank_singleton x_b, fun H ↦ ?_⟩
  constructor
  · rintro ⟨hH, hHempty, hHP⟩
    have hHne : H.Nonempty := nonempty_iff_ne_empty.mpr hHempty.ne.symm
    have hHrank_lt : faceRank H < 2 :=
      hrank ▸ faceRank_lt_of_ssubset hP hH (isExposedFace_self P) hHP
    have hHrank_pos : 0 < faceRank H := by rw [faceRank_of_nonempty hHne]; exact Nat.succ_pos _
    rcases faceRank_eq_one_iff.mp (by omega : faceRank H = 1) with ⟨x, rfl⟩
    have hxP : x ∈ P := hH.subset (mem_singleton x)
    let t : ℝ := ℓ (x - x₀)
    by_cases h1 : t = a
    · left; congr 1; rw [hparam x hxP, hparam x_a hx_aP]; exact congrArg (x₀ + · • v₀) h1
    · by_cases h2 : t = b
      · right; congr 1; rw [hparam x hxP, hparam x_b hx_bP]; exact congrArg (x₀ + · • v₀) h2
      · exfalso
        have hta' : a < t := lt_of_le_of_ne (hmin hxP) (Ne.symm h1)
        have htb' : t < b := lt_of_le_of_ne (hmax hxP) h2
        let s : ℝ := (t - a) / (b - a)
        have hs : s ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos (sub_pos.mpr hta') (sub_pos.mpr hab),
            (div_lt_one (sub_pos.mpr hab)).mpr (by linarith)⟩
        have hcombo : (1 - s) • x_a + s • x_b = x := by
          rw [hparam x hxP, hparam x_a hx_aP, hparam x_b hx_bP]
          have hcoeff : (1 - s) * a + s * b = t := by
            dsimp only [s]; field_simp [ne_of_gt (sub_pos.mpr hab)]; ring
          calc
            (1 - s) • (x₀ + a • v₀) + s • (x₀ + b • v₀)
                = ((1 - s) + s) • x₀ + ((1 - s) * a + s * b) • v₀ := by
                  rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul]; abel
            _ = x₀ + t • v₀ := by rw [sub_add_cancel, one_smul, hcoeff]
        have hxa_eq : x_a = x := mem_singleton_iff.mp
          ((isExposedFace_iff_isFace.mp hH).mem_left_of_open_combo hx_aP hx_bP hs
            (hcombo.symm ▸ mem_singleton x))
        exact h1 (congrArg (fun z ↦ ℓ (z - x₀)) hxa_eq.symm)
  · rintro (rfl | rfl)
    · exact ⟨hFa, empty_ssubset.mpr (singleton_nonempty x_a),
        ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hx_aP, fun heq ↦
          hxab_ne (mem_singleton_iff.mp (heq ▸ hx_bP)).symm⟩⟩
    · exact ⟨hFb, empty_ssubset.mpr (singleton_nonempty x_b),
        ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hx_bP, fun heq ↦
          hxab_ne (mem_singleton_iff.mp (heq ▸ hx_aP))⟩⟩

private theorem diamond_origin_face {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P F : Set E} (hP : IsVPolytope P) (hF : IsExposedFace P F)
    (h0F : (0 : E) ∈ F) (hrank : faceRank P = faceRank F + 2) :
    ∃ H₁ H₂ : Set E, H₁ ≠ H₂ ∧
      faceRank H₁ = faceRank F + 1 ∧ faceRank H₂ = faceRank F + 1 ∧
      ∀ H : Set E, (IsExposedFace P H ∧ F ⊂ H ∧ H ⊂ P) ↔ H = H₁ ∨ H = H₂ := by
  classical
  have hFsub : F ⊆ P := hF.subset
  have hFne : F.Nonempty := ⟨0, h0F⟩
  have h0P : (0 : E) ∈ P := hFsub h0F
  have hdim : Convex.affineDim P = Convex.affineDim F + 2 := by
    rw [faceRank_of_nonempty ⟨0, h0P⟩, faceRank_of_nonempty hFne] at hrank; omega
  rcases hF with ⟨l₀, c₀, hPl₀, hFeq⟩
  have hc₀ : c₀ = 0 := by
    have h0 : l₀ 0 = c₀ := (hFeq ▸ h0F).2
    simpa using h0.symm
  subst hc₀
  have hF_iff : ∀ x ∈ P, x ∈ F ↔ l₀ x = 0 := fun x hx ↦ by
    rw [hFeq]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
  let W : Submodule ℝ E := vectorSpan ℝ F
  let V : Submodule ℝ E := vectorSpan ℝ P
  have hF_sub_W : ∀ x ∈ F, x ∈ W := fun x hx ↦ by simpa using vsub_mem_vectorSpan ℝ hx h0F
  have hP_sub_V : ∀ x ∈ P, x ∈ V := fun x hx ↦ by simpa using vsub_mem_vectorSpan ℝ hx h0P
  have hW_ker : W ≤ LinearMap.ker l₀.toLinearMap :=
    vectorSpan_le_ker_of_eq_zero fun x hx ↦ (hF_iff x (hFsub hx)).mp hx
  let K : Submodule ℝ E := V ⊓ LinearMap.ker l₀.toLinearMap
  have hWK : W ≤ K := le_inf (vectorSpan_mono ℝ hFsub) hW_ker
  have hV_not_ker : ¬ V ≤ LinearMap.ker l₀.toLinearMap := fun hle ↦ by
    have hFP : F = P := Subset.antisymm hFsub fun x hxP ↦
      (hF_iff x hxP).mpr (hle (hP_sub_V x hxP))
    rw [hFP] at hdim; omega
  obtain ⟨v₂, hv₂V, hv₂ne⟩ : ∃ v₂ ∈ V, l₀ v₂ ≠ 0 := by
    by_contra h; push Not at h; exact hV_not_ker fun x hx ↦ h x hx
  obtain ⟨u₂, hu₂V, hl₀u₂⟩ : ∃ u₂ ∈ V, l₀ u₂ = -1 :=
    ⟨(-(l₀ v₂)⁻¹) • v₂, V.smul_mem _ hv₂V, by
      rw [map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hv₂ne]⟩
  have hKdim : Module.finrank ℝ K = Module.finrank ℝ W + 1 := by
    let f : V →ₗ[ℝ] ℝ := l₀.toLinearMap.domRestrict V
    have hrange : LinearMap.range f = ⊤ := eq_top_iff.mpr fun r _ ↦
      ⟨⟨(-r) • u₂, V.smul_mem _ hu₂V⟩, by
        change l₀ ((-r) • u₂) = r; rw [map_smul, hl₀u₂, smul_eq_mul]; ring⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_self] at hrn
    let e : LinearMap.ker f ≃ₗ[ℝ] K :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq] at hrn
    have hVdim : Module.finrank ℝ V = Module.finrank ℝ W + 2 := hdim
    omega
  obtain ⟨u₁, hu₁K, hu₁W⟩ : ∃ u₁ ∈ K, u₁ ∉ W :=
    IsConcreteLE.exists_of_lt (lt_of_le_of_ne hWK fun heq ↦ by rw [heq] at hKdim; omega)
  have hu₁ne : u₁ ≠ 0 := fun h ↦ hu₁W (h ▸ W.zero_mem)
  have hK_eq : W ⊔ Submodule.span ℝ {u₁} = K := by
    apply Submodule.eq_of_le_of_finrank_eq
      (sup_le hWK ((Submodule.span_singleton_le_iff_mem _ _).mpr hu₁K))
    have hinf : W ⊓ Submodule.span ℝ {u₁} = ⊥ := eq_bot_iff.mpr fun x ⟨hxW, hxS⟩ ↦ by
      rcases Submodule.mem_span_singleton.mp hxS with ⟨t, rfl⟩
      by_cases ht : t = 0
      · simp [ht]
      · exfalso
        have : u₁ ∈ W := by
          have := W.smul_mem t⁻¹ hxW
          rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
        exact hu₁W this
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {u₁})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hu₁ne] at hsum
    omega
  obtain ⟨ℓ₁, hℓ₁_W, hℓ₁_u₁⟩ := exists_strongDual_vanish_apply_one hu₁W
  let ℓ₂ : StrongDual ℝ E := -l₀
  have hℓ₂_W : ∀ w ∈ W, ℓ₂ w = 0 := fun w hw ↦ by
    have h0 : l₀ w = 0 := hW_ker hw
    change -l₀ w = 0; rw [h0, neg_zero]
  have hℓ₂_u₁ : ℓ₂ u₁ = 0 := by
    have h0 : l₀ u₁ = 0 := hu₁K.2
    change -l₀ u₁ = 0; rw [h0, neg_zero]
  have hℓ₂_u₂ : ℓ₂ u₂ = 1 := by change -l₀ u₂ = 1; rw [hl₀u₂, neg_neg]
  have hker_pair : ∀ v ∈ V, ℓ₁ v = 0 → ℓ₂ v = 0 → v ∈ W := fun v hvV h1 h2 ↦ by
    have hvK : v ∈ K := ⟨hvV, by change l₀ v = 0; change -l₀ v = 0 at h2; linarith⟩
    rcases Submodule.mem_sup.mp (hK_eq.symm ▸ hvK) with ⟨w, hwW, y, hyS, rfl⟩
    rcases Submodule.mem_span_singleton.mp hyS with ⟨t, rfl⟩
    have ht : t = 0 := by
      rw [map_add, hℓ₁_W w hwW, zero_add, map_smul, hℓ₁_u₁, smul_eq_mul, mul_one] at h1
      exact h1
    simpa [ht] using hwW
  have hfactor : ∀ (l : StrongDual ℝ E), (∀ w ∈ W, l w = 0) →
      ∃ α β : ℝ, ∀ v ∈ V, l v = α * ℓ₁ v + β * ℓ₂ v := fun l hlW ↦ by
    refine ⟨l u₁, l u₂ - l u₁ * ℓ₁ u₂, fun v hvV ↦ ?_⟩
    let w : E := v - (ℓ₂ v) • u₂ - (ℓ₁ v - ℓ₂ v * ℓ₁ u₂) • u₁
    have hwV : w ∈ V :=
      V.sub_mem (V.sub_mem hvV (V.smul_mem _ hu₂V)) (V.smul_mem _ hu₁K.1)
    have hw1 : ℓ₁ w = 0 := by
      dsimp only [w]
      rw [map_sub, map_sub, map_smul, map_smul, hℓ₁_u₁, smul_eq_mul, smul_eq_mul]; ring
    have hw2 : ℓ₂ w = 0 := by
      dsimp only [w]
      rw [map_sub, map_sub, map_smul, map_smul, hℓ₂_u₂, hℓ₂_u₁, smul_eq_mul, smul_eq_mul]; ring
    have hlw : l w = 0 := hlW w (hker_pair w hwV hw1 hw2)
    dsimp only [w] at hlw
    rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hlw
    linarith
  rcases isVPolytope_iff.mp hP with ⟨S, hSP⟩
  have hSP' : ∀ s ∈ S, s ∈ P := fun s hs ↦ hSP ▸ subset_convexHull ℝ (S : Set E) hs
  have hℓ₂_nonneg : ∀ x ∈ P, 0 ≤ ℓ₂ x := fun x hx ↦ by
    change 0 ≤ -l₀ x; linarith [show l₀ x ≤ 0 from hPl₀ hx]
  have hF_iff_ℓ₂ : ∀ x ∈ P, x ∈ F ↔ ℓ₂ x = 0 := fun x hx ↦ by
    rw [hF_iff x hx]; change l₀ x = 0 ↔ -l₀ x = 0; constructor <;> intro h <;> linarith
  let Spos : Finset E := S.filter (fun s ↦ 0 < ℓ₂ s)
  have hSpos_ne : Spos.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hSF : (S : Set E) ⊆ F := fun s hs ↦ by
      have hsP := hSP' s hs
      have h0 : ¬ 0 < ℓ₂ s := fun hpos ↦ by
        have : s ∈ Spos := Finset.mem_filter.mpr ⟨hs, hpos⟩
        rw [h] at this; exact Finset.notMem_empty s this
      exact (hF_iff_ℓ₂ s hsP).mpr (le_antisymm (not_lt.mp h0) (hℓ₂_nonneg s hsP))
    have hFconv : Convex ℝ F :=
      (Convex.IsPolytope.of_isFace hP (isExposedFace_iff_isFace.mp ⟨l₀, 0, hPl₀, hFeq⟩)).convex
    have hFP : F = P := Subset.antisymm hFsub (hSP ▸ convexHull_min hSF hFconv)
    rw [hFP] at hdim; omega
  let slope : E → ℝ := fun x ↦ ℓ₁ x / ℓ₂ x
  let m : ℝ := (Spos.image slope).min' (hSpos_ne.image slope)
  let M : ℝ := (Spos.image slope).max' (hSpos_ne.image slope)
  obtain ⟨s₁, hs₁_mem, hs₁_slope⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hSpos_ne.image slope))
  obtain ⟨s₂, hs₂_mem, hs₂_slope⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hSpos_ne.image slope))
  have hs₁P : s₁ ∈ P := hSP' s₁ (Finset.mem_filter.mp hs₁_mem).1
  have hs₂P : s₂ ∈ P := hSP' s₂ (Finset.mem_filter.mp hs₂_mem).1
  have hs₁pos : 0 < ℓ₂ s₁ := (Finset.mem_filter.mp hs₁_mem).2
  have hs₂pos : 0 < ℓ₂ s₂ := (Finset.mem_filter.mp hs₂_mem).2
  have hs₁_eq : ℓ₁ s₁ = m * ℓ₂ s₁ := (div_eq_iff (ne_of_gt hs₁pos)).mp hs₁_slope
  have hs₂_eq : ℓ₁ s₂ = M * ℓ₂ s₂ := (div_eq_iff (ne_of_gt hs₂pos)).mp hs₂_slope
  let φ₁ : StrongDual ℝ E := m • ℓ₂ - ℓ₁
  let φ₂ : StrongDual ℝ E := ℓ₁ - M • ℓ₂
  have hPφ₁ : ∀ x ∈ P, φ₁ x ≤ 0 := fun x hx ↦ by
    rw [← hSP] at hx
    refine convexHull_min (fun s hs ↦ ?_) (convex_halfSpace_le φ₁.isLinear 0) hx
    have hsP := hSP' s hs
    change m * ℓ₂ s - ℓ₁ s ≤ 0
    rcases eq_or_lt_of_le (hℓ₂_nonneg s hsP) with h0 | hpos
    · rw [hℓ₁_W s (hF_sub_W s ((hF_iff_ℓ₂ s hsP).mpr h0.symm)), ← h0]; simp
    · have hmle : m ≤ ℓ₁ s / ℓ₂ s :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem slope (Finset.mem_filter.mpr ⟨hs, hpos⟩))
      linarith [(le_div_iff₀ hpos).mp hmle]
  have hPφ₂ : ∀ x ∈ P, φ₂ x ≤ 0 := fun x hx ↦ by
    rw [← hSP] at hx
    refine convexHull_min (fun s hs ↦ ?_) (convex_halfSpace_le φ₂.isLinear 0) hx
    have hsP := hSP' s hs
    change ℓ₁ s - M * ℓ₂ s ≤ 0
    rcases eq_or_lt_of_le (hℓ₂_nonneg s hsP) with h0 | hpos
    · rw [hℓ₁_W s (hF_sub_W s ((hF_iff_ℓ₂ s hsP).mpr h0.symm)), ← h0]; simp
    · have hleM : ℓ₁ s / ℓ₂ s ≤ M :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem slope (Finset.mem_filter.mpr ⟨hs, hpos⟩))
      linarith [(div_le_iff₀ hpos).mp hleM]
  have hmM : m < M :=
    lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ (hSpos_ne.image slope))) fun heq ↦ by
      have hvanV : V ≤ LinearMap.ker (ℓ₁ - m • ℓ₂).toLinearMap :=
        vectorSpan_le_ker_of_eq_zero fun x hx ↦ by
          have h1 : m * ℓ₂ x - ℓ₁ x ≤ 0 := hPφ₁ x hx
          have h2 : ℓ₁ x - M * ℓ₂ x ≤ 0 := hPφ₂ x hx
          rw [← heq] at h2
          change ℓ₁ x - m * ℓ₂ x = 0; linarith
      have hu₁0 : (ℓ₁ - m • ℓ₂) u₁ = 0 := hvanV hu₁K.1
      change ℓ₁ u₁ - m * ℓ₂ u₁ = 0 at hu₁0
      rw [hℓ₁_u₁, hℓ₂_u₁] at hu₁0; linarith
  let H₁ : Set E := {x ∈ P | φ₁ x = 0}
  let H₂ : Set E := {x ∈ P | φ₂ x = 0}
  have hH₁_face : IsExposedFace P H₁ := ⟨φ₁, 0, hPφ₁, rfl⟩
  have hH₂_face : IsExposedFace P H₂ := ⟨φ₂, 0, hPφ₂, rfl⟩
  have hs₁_H₁ : s₁ ∈ H₁ := ⟨hs₁P, by change m * ℓ₂ s₁ - ℓ₁ s₁ = 0; linarith [hs₁_eq]⟩
  have hs₂_H₂ : s₂ ∈ H₂ := ⟨hs₂P, by change ℓ₁ s₂ - M * ℓ₂ s₂ = 0; linarith [hs₂_eq]⟩
  have hs₁_nH₂ : s₁ ∉ H₂ := fun ⟨_, h0⟩ ↦ by
    change ℓ₁ s₁ - M * ℓ₂ s₁ = 0 at h0; rw [hs₁_eq] at h0; nlinarith
  have hs₂_nH₁ : s₂ ∉ H₁ := fun ⟨_, h0⟩ ↦ by
    change m * ℓ₂ s₂ - ℓ₁ s₂ = 0 at h0; rw [hs₂_eq] at h0; nlinarith
  have hFH₁ : F ⊂ H₁ := ssubset_iff_subset_ne.mpr
    ⟨fun x hxF ↦ ⟨hFsub hxF, by
      change m * ℓ₂ x - ℓ₁ x = 0
      rw [hℓ₁_W x (hF_sub_W x hxF), hℓ₂_W x (hF_sub_W x hxF)]; ring⟩,
      fun h ↦ ne_of_gt hs₁pos ((hF_iff_ℓ₂ s₁ hs₁P).mp (h ▸ hs₁_H₁))⟩
  have hFH₂ : F ⊂ H₂ := ssubset_iff_subset_ne.mpr
    ⟨fun x hxF ↦ ⟨hFsub hxF, by
      change ℓ₁ x - M * ℓ₂ x = 0
      rw [hℓ₁_W x (hF_sub_W x hxF), hℓ₂_W x (hF_sub_W x hxF)]; ring⟩,
      fun h ↦ ne_of_gt hs₂pos ((hF_iff_ℓ₂ s₂ hs₂P).mp (h ▸ hs₂_H₂))⟩
  have hH₁P : H₁ ⊂ P := ssubset_iff_subset_ne.mpr ⟨hH₁_face.subset, fun h ↦ hs₂_nH₁ (h ▸ hs₂P)⟩
  have hH₂P : H₂ ⊂ P := ssubset_iff_subset_ne.mpr ⟨hH₂_face.subset, fun h ↦ hs₁_nH₂ (h ▸ hs₁P)⟩
  have hH₁_rank : faceRank H₁ = faceRank F + 1 := by
    have h1 := faceRank_lt_of_ssubset hP ⟨l₀, 0, hPl₀, hFeq⟩ hH₁_face hFH₁
    have h2 := faceRank_lt_of_ssubset hP hH₁_face (isExposedFace_self P) hH₁P
    omega
  have hH₂_rank : faceRank H₂ = faceRank F + 1 := by
    have h1 := faceRank_lt_of_ssubset hP ⟨l₀, 0, hPl₀, hFeq⟩ hH₂_face hFH₂
    have h2 := faceRank_lt_of_ssubset hP hH₂_face (isExposedFace_self P) hH₂P
    omega
  refine ⟨H₁, H₂, fun h ↦ hs₁_nH₂ (h ▸ hs₁_H₁), hH₁_rank, hH₂_rank, fun H ↦ ?_⟩
  constructor
  · rintro ⟨⟨l, c, hPl, rfl⟩, hFH, hHP⟩
    have hc : c = 0 := by
      have h0 : l 0 = c := (hFH.1 h0F).2
      simpa using h0.symm
    subst hc
    have hlW : ∀ w ∈ W, l w = 0 := fun w hw ↦
      vectorSpan_le_ker_of_eq_zero (fun x hx ↦ (hFH.1 hx).2) hw
    rcases hfactor l hlW with ⟨α, β, hlab⟩
    obtain ⟨x₀, hx₀H, hx₀F⟩ := exists_of_ssubset hFH
    have hx₀P : x₀ ∈ P := hx₀H.1
    have hx₀pos : 0 < ℓ₂ x₀ :=
      lt_of_le_of_ne (hℓ₂_nonneg x₀ hx₀P) fun h ↦ hx₀F ((hF_iff_ℓ₂ x₀ hx₀P).mpr h.symm)
    let μ : ℝ := ℓ₁ x₀ / ℓ₂ x₀
    have hμ_ge : m ≤ μ := (le_div_iff₀ hx₀pos).mpr (by
      have : m * ℓ₂ x₀ - ℓ₁ x₀ ≤ 0 := hPφ₁ x₀ hx₀P; linarith)
    have hμ_le : μ ≤ M := (div_le_iff₀ hx₀pos).mpr (by
      have : ℓ₁ x₀ - M * ℓ₂ x₀ ≤ 0 := hPφ₂ x₀ hx₀P; linarith)
    have hβ : β = -α * μ := by
      have h0 : α * ℓ₁ x₀ + β * ℓ₂ x₀ = 0 := (hlab x₀ (hP_sub_V x₀ hx₀P)).symm.trans hx₀H.2
      have hℓ₁x₀ : ℓ₁ x₀ = μ * ℓ₂ x₀ := (div_eq_iff (ne_of_gt hx₀pos)).mp rfl
      rw [hℓ₁x₀] at h0
      have hsum := (mul_eq_zero.mp (by linarith : (α * μ + β) * ℓ₂ x₀ = 0)).resolve_right
        (ne_of_gt hx₀pos)
      linarith
    have hl_eq : ∀ x ∈ P, l x = α * (ℓ₁ x - μ * ℓ₂ x) := fun x hx ↦ by
      rw [hlab x (hP_sub_V x hx), hβ]; ring
    have hα_ne : α ≠ 0 := fun hα0 ↦ hHP.ne <| Subset.antisymm (sep_subset _ _) fun x hx ↦
      ⟨hx, by rw [hl_eq x hx, hα0, zero_mul]⟩
    rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
    · left
      have hμ_eq : μ = m := by
        have hs₁_le : l s₁ ≤ 0 := hPl hs₁P
        rw [hl_eq s₁ hs₁P, hs₁_eq] at hs₁_le
        have h1 : 0 ≤ (m - μ) * ℓ₂ s₁ :=
          nonneg_of_mul_nonpos_right (by linarith : α * ((m - μ) * ℓ₂ s₁) ≤ 0) hα_neg
        have h2 : 0 ≤ m - μ := nonneg_of_mul_nonneg_left h1 hs₁pos
        linarith
      ext x
      exact ⟨fun ⟨hxP, hlx⟩ ↦ ⟨hxP, by
          rw [hl_eq x hxP, hμ_eq] at hlx
          have h0 := (mul_eq_zero.mp hlx).resolve_left hα_ne
          change m * ℓ₂ x - ℓ₁ x = 0; linarith⟩,
        fun ⟨hxP, hφx⟩ ↦ ⟨hxP, by
          rw [hl_eq x hxP, hμ_eq]
          change m * ℓ₂ x - ℓ₁ x = 0 at hφx
          have : ℓ₁ x - m * ℓ₂ x = 0 := by linarith
          rw [this, mul_zero]⟩⟩
    · right
      have hμ_eq : μ = M := by
        have hs₂_le : l s₂ ≤ 0 := hPl hs₂P
        rw [hl_eq s₂ hs₂P, hs₂_eq] at hs₂_le
        have h1 : (M - μ) * ℓ₂ s₂ ≤ 0 :=
          nonpos_of_mul_nonpos_right (by linarith : α * ((M - μ) * ℓ₂ s₂) ≤ 0) hα_pos
        have h2 : M - μ ≤ 0 := nonpos_of_mul_nonpos_left h1 hs₂pos
        linarith
      ext x
      exact ⟨fun ⟨hxP, hlx⟩ ↦ ⟨hxP, by
          rw [hl_eq x hxP, hμ_eq] at hlx
          exact (mul_eq_zero.mp hlx).resolve_left hα_ne⟩,
        fun ⟨hxP, hφx⟩ ↦ ⟨hxP, by
          rw [hl_eq x hxP, hμ_eq]
          change ℓ₁ x - M * ℓ₂ x = 0 at hφx
          rw [hφx, mul_zero]⟩⟩
  · rintro (rfl | rfl)
    · exact ⟨hH₁_face, hFH₁, hH₁P⟩
    · exact ⟨hH₂_face, hFH₂, hH₂P⟩

/-- **Diamond Property of the Graded Face Lattice**: in a finite-dimensional real normed space,
for any V-polytope `P` and exposed faces `F ⊆ G` with `faceRank G = faceRank F + 2`, there exist
exactly two distinct exposed faces `H₁, H₂` strictly between `F` and `G`, each of rank
`faceRank F + 1`. -/
theorem faceLattice_graded_diamondProperty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P F G : Set E} (hP : IsVPolytope P)
    (hF : IsExposedFace P F) (hG : IsExposedFace P G) (hFG : F ⊆ G)
    (hrank : faceRank G = faceRank F + 2) :
    ∃ H₁ H₂ : Set E, H₁ ≠ H₂ ∧
      faceRank H₁ = faceRank F + 1 ∧ faceRank H₂ = faceRank F + 1 ∧
      ∀ H : Set E, (IsExposedFace P H ∧ F ⊂ H ∧ H ⊂ G) ↔ H = H₁ ∨ H = H₂ := by
  have hGpoly : IsVPolytope G := Convex.IsPolytope.of_isFace hP (isExposedFace_iff_isFace.mp hG)
  have hGF : IsExposedFace G F := (isExposedFace_of_subset_iff hP hG hFG).mp hF
  suffices hred : ∃ H₁ H₂ : Set E, H₁ ≠ H₂ ∧
      faceRank H₁ = faceRank F + 1 ∧ faceRank H₂ = faceRank F + 1 ∧
      ∀ H : Set E, (IsExposedFace G H ∧ F ⊂ H ∧ H ⊂ G) ↔ H = H₁ ∨ H = H₂ by
    rcases hred with ⟨H₁, H₂, hne, hr₁, hr₂, hall⟩
    refine ⟨H₁, H₂, hne, hr₁, hr₂, fun H ↦ ?_⟩
    rw [← hall H]
    exact ⟨fun ⟨hHP, hFH, hHG⟩ ↦ ⟨(isExposedFace_of_subset_iff hP hG hHG.1).mp hHP, hFH, hHG⟩,
      fun ⟨hHG', hFH, hHG⟩ ↦ ⟨hG.trans hP hHG', hFH, hHG⟩⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀F⟩
  · rw [faceRank_empty, zero_add] at hrank ⊢
    exact diamond_empty_base hGpoly hrank
  · let e : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E (-p₀)
    have hGe : IsVPolytope (e '' G) := Convex.IsPolytope.image_affineEquiv hGpoly e
    have hFe : IsExposedFace (e '' G) (e '' F) :=
      isExposedFace_iff_isFace.mpr ((isExposedFace_iff_isFace.mp hGF).image_affineEquiv e)
    have h0Fe : (0 : E) ∈ e '' F := ⟨p₀, hp₀F, by simp [e]⟩
    have hrank_e : faceRank (e '' G) = faceRank (e '' F) + 2 := by
      rw [faceRank_image_affineEquiv, faceRank_image_affineEquiv, hrank]
    rcases diamond_origin_face hGe hFe h0Fe hrank_e with ⟨K₁, K₂, hKne, hKr₁, hKr₂, hKall⟩
    refine ⟨e.symm '' K₁, e.symm '' K₂, fun heq ↦ hKne ?_, ?_, ?_, fun H ↦ ?_⟩
    · calc
        K₁ = e '' (e.symm '' K₁) := by rw [← image_comp]; simp
        _ = e '' (e.symm '' K₂) := by rw [heq]
        _ = K₂ := by rw [← image_comp]; simp
    · rw [faceRank_image_affineEquiv, hKr₁, faceRank_image_affineEquiv]
    · rw [faceRank_image_affineEquiv, hKr₂, faceRank_image_affineEquiv]
    · have hface_iff : IsExposedFace (e '' G) (e '' H) ↔ IsExposedFace G H := by
        rw [isExposedFace_iff_isFace, isExposedFace_iff_isFace]
        exact Convex.isFace_image_affineEquiv_iff e G H
      have hssub : ∀ A B : Set E, e '' A ⊂ e '' B ↔ A ⊂ B := fun A B ↦
        ⟨fun h ↦ ssubset_iff_subset_ne.mpr
            ⟨(image_subset_image_iff e.injective).mp h.1, fun heq ↦ h.ne (by rw [heq])⟩,
          fun h ↦ ssubset_iff_subset_ne.mpr
            ⟨image_mono h.1, fun heq ↦ h.ne (e.injective.image_injective heq)⟩⟩
      have heq_img : ∀ K : Set E, e '' H = K ↔ H = e.symm '' K := fun K ↦
        ⟨fun h ↦ by rw [← h, ← image_comp]; simp, fun h ↦ by rw [h, ← image_comp]; simp⟩
      rw [← hface_iff, ← hssub F H, ← hssub H G, hKall (e '' H), heq_img K₁, heq_img K₂]

/-! ### Section 3: Simplicial f/h-Vectors & Dehn-Sommerville Symmetry -/

/-- The `k`-th entry of the simplicial `h`-vector of a `PreAbstractSimplicialComplex` `K` of
combinatorial dimension at most `d - 1`. -/
noncomputable def simplicialHVector {ι : Type*} (K : PreAbstractSimplicialComplex ι)
    (d k : ℕ) : ℤ :=
  K.hNumber d k

/-- Definitional unfolding of `simplicialHVector`. -/
theorem simplicialHVector_def {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d k : ℕ) :
    simplicialHVector K d k = K.hNumber d k := by rfl

/-- Explicit binomial formula expressing `simplicialHVector K d k` in terms of the augmented
face counts `K.augFaceCount`. -/
theorem simplicialHVector_eq_sum {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d k : ℕ}
    (hk : k ≤ d) :
    simplicialHVector K d k =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - i) * ((d - i).choose (k - i) : ℤ) * (K.augFaceCount i : ℤ) :=
  K.hNumber_eq_sum hk

/-- The zeroth `h`-vector entry is always `1`. -/
@[simp]
theorem simplicialHVector_zero {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    simplicialHVector K d 0 = 1 :=
  K.hNumber_zero d

/-- For `1 ≤ d`, the first `h`-vector entry is `f_0 - d`. -/
theorem simplicialHVector_one {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) :
    simplicialHVector K d 1 = (K.faceCount 0 : ℤ) - d :=
  K.hNumber_one hd

/-- Entries of the `h`-vector above degree `d` vanish. -/
theorem simplicialHVector_eq_zero_of_gt {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {d k : ℕ} (hk : d < k) :
    simplicialHVector K d k = 0 :=
  K.hNumber_eq_zero_of_lt hk

/-- For `1 ≤ d`, the sum of the `h`-vector entries equals the top face count `f_{d - 1}`. -/
theorem sum_simplicialHVector {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range (d + 1), simplicialHVector K d k = (K.faceCount (d - 1) : ℤ) :=
  K.sum_hNumber hd

/-- The top `h`-vector entry equals `(-1)^(d + 1)` times the reduced Euler characteristic. -/
theorem simplicialHVector_self {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    simplicialHVector K d d = (-1 : ℤ) ^ (d + 1) * K.reducedEulerChar :=
  K.hNumber_self hK hd

/-- The `f`-polynomial expressed as a linear combination of `X^k (1 + X)^{d - k}` weighted by the
`h`-vector. -/
theorem fPolynomial_eq_sum_simplicialHVector {ι : Type*} (K : PreAbstractSimplicialComplex ι)
    (d : ℕ) :
    K.fPolynomial d =
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (simplicialHVector K d k) * Polynomial.X ^ k *
          (1 + Polynomial.X) ^ (d - k) :=
  K.fPolynomial_eq_sum_hNumber d

/-- Each augmented face count `f_{j - 1}` is a nonnegative binomial combination of the `h`-vector
entries. -/
theorem augFaceCount_eq_sum_simplicialHVector {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {d j : ℕ} (hj : j ≤ d) :
    (K.augFaceCount j : ℤ) =
      ∑ k ∈ Finset.range (j + 1),
        ((d - k).choose (j - k) : ℤ) * simplicialHVector K d k :=
  K.augFaceCount_eq_sum_hNumber hj

/-- **Dehn-Sommerville Symmetry**: the `h`-vector of any Eulerian sphere is palindromic,
`h_i = h_{d - i}` for all `i ≤ d`. -/
theorem dehnSommerville_hVector_symm {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d i : ℕ}
    (hK : K.IsEulerianSphere d) (hi : i ≤ d) :
    simplicialHVector K d i = simplicialHVector K d (d - i) :=
  (hK.hNumber_sub_eq hi).symm

/-- **Dehn-Sommerville `f`-Vector Equations**: for an Eulerian sphere `K` of combinatorial
dimension `d - 1` and every `k ≤ d`, the alternating binomial sum of augmented face counts
recovers `K.augFaceCount k`. -/
theorem dehnSommerville_fVector_relation {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d k : ℕ}
    (hK : K.IsEulerianSphere d) (hk : k ≤ d) :
    ∑ j ∈ Finset.Icc k d,
        (-1 : ℤ) ^ (d - j) * (j.choose k : ℤ) * (K.augFaceCount j : ℤ) =
      (K.augFaceCount k : ℤ) := by
  have hpoly : (K.fPolynomial d).comp (-1 - Polynomial.X) =
      Polynomial.C ((-1 : ℤ) ^ d) * K.fPolynomial d := by
    conv_lhs => rw [fPolynomial_eq_sum_simplicialHVector K d]
    rw [Polynomial.sum_comp]
    have hterm : ∀ r ∈ Finset.range (d + 1),
        (Polynomial.C (simplicialHVector K d r) * Polynomial.X ^ r *
          (1 + Polynomial.X) ^ (d - r)).comp (-1 - Polynomial.X) =
        Polynomial.C ((-1 : ℤ) ^ d) *
          (Polynomial.C (simplicialHVector K d (d - r)) * Polynomial.X ^ (d - r) *
            (1 + Polynomial.X) ^ r) := fun r hr ↦ by
      have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.add_comp, Polynomial.one_comp,
        Polynomial.X_comp]
      have h2 : (1 + (-1 - Polynomial.X) : ℤ[X]) = (-1 : ℤ[X]) * Polynomial.X := by ring
      have h1 : (-1 - Polynomial.X : ℤ[X]) = (-1 : ℤ[X]) * (1 + Polynomial.X) := by ring
      rw [h2, h1, mul_pow, mul_pow, dehnSommerville_hVector_symm hK hrle]
      have hsign : (-1 : ℤ[X]) ^ r * (-1 : ℤ[X]) ^ (d - r) = Polynomial.C ((-1 : ℤ) ^ d) := by
        rw [← pow_add, Nat.add_sub_of_le hrle]; simp
      calc
        Polynomial.C (simplicialHVector K d (d - r)) *
            ((-1 : ℤ[X]) ^ r * (1 + Polynomial.X) ^ r) *
            ((-1 : ℤ[X]) ^ (d - r) * Polynomial.X ^ (d - r))
            = ((-1 : ℤ[X]) ^ r * (-1 : ℤ[X]) ^ (d - r)) *
                (Polynomial.C (simplicialHVector K d (d - r)) * Polynomial.X ^ (d - r) *
                  (1 + Polynomial.X) ^ r) := by ring
        _ = Polynomial.C ((-1 : ℤ) ^ d) *
              (Polynomial.C (simplicialHVector K d (d - r)) * Polynomial.X ^ (d - r) *
                (1 + Polynomial.X) ^ r) := by rw [hsign]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    rw [fPolynomial_eq_sum_simplicialHVector K d]
    refine Finset.sum_bij (fun r _ ↦ d - r)
      (fun r _ ↦ Finset.mem_range.mpr (by omega))
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega)
      (fun s hs ↦ ⟨d - s, Finset.mem_range.mpr (by omega),
        Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))⟩)
      (fun r hr ↦ by rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))])
  have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff k) hpoly
  rw [Polynomial.coeff_C_mul, K.coeff_fPolynomial d k,
    ite_eq_left_iff.mpr (fun h ↦ absurd hk h)] at hcoeff
  rw [K.fPolynomial_def d, Polynomial.sum_comp] at hcoeff
  change (Polynomial.lcoeff ℤ k) _ = _ at hcoeff
  rw [map_sum] at hcoeff
  have hterm_coeff : ∀ j ∈ Finset.range (d + 1),
      (Polynomial.lcoeff ℤ k)
          ((Polynomial.C (K.augFaceCount j : ℤ) * Polynomial.X ^ j).comp (-1 - Polynomial.X)) =
        (-1 : ℤ) ^ j * (j.choose k : ℤ) * (K.augFaceCount j : ℤ) := fun j _ ↦ by
    change ((Polynomial.C (K.augFaceCount j : ℤ) * Polynomial.X ^ j).comp
      (-1 - Polynomial.X)).coeff k = _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    have h1 : (-1 - Polynomial.X : ℤ[X]) = (-1 : ℤ[X]) * (Polynomial.X + 1) := by ring
    rw [h1, mul_pow, Polynomial.coeff_C_mul]
    have hneg : ((-1 : ℤ[X]) ^ j) = Polynomial.C ((-1 : ℤ) ^ j) := by simp
    rw [hneg, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow]
    ring
  rw [Finset.sum_congr rfl hterm_coeff] at hcoeff
  have hmul : (-1 : ℤ) ^ d *
      (∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (j.choose k : ℤ) * (K.augFaceCount j : ℤ)) =
      (K.augFaceCount k : ℤ) := by
    rw [hcoeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  rw [Finset.mul_sum] at hmul
  rw [← hmul]
  refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
    (Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_Icc.mp hj).2; omega)) fun j hj hnot ↦ ?_)
  · have hjle : j ≤ d := (Finset.mem_Icc.mp hj).2
    have hpow : (-1 : ℤ) ^ d * (-1 : ℤ) ^ j = (-1 : ℤ) ^ (d - j) := by
      have : d + j = (d - j) + 2 * j := by omega
      rw [← pow_add, this, pow_add, pow_mul]; norm_num
    calc
      (-1 : ℤ) ^ (d - j) * (j.choose k : ℤ) * (K.augFaceCount j : ℤ)
          = ((-1 : ℤ) ^ d * (-1 : ℤ) ^ j) * (j.choose k : ℤ) * (K.augFaceCount j : ℤ) := by
            rw [hpow]
      _ = (-1 : ℤ) ^ d * ((-1 : ℤ) ^ j * (j.choose k : ℤ) * (K.augFaceCount j : ℤ)) := by ring
  · have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk : j < k := by
      by_contra h; exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp h, hjle⟩)
    rw [Nat.choose_eq_zero_of_lt hjk]; simp

/-! ### Section 4: Non-Degenerate Positive & Negative Witnesses -/

/-- Non-degenerate positive witness in `Fin 2 → ℝ`: the unit segment `[0, e₁]` is a V-polytope
and bounded H-polyhedron of face rank `2` whose rank-two interval `[∅, S]` satisfies the diamond
property with exact intermediate faces `{0}` and `{![1, 0]}`. -/
theorem exists_unitSegment_diamond_witness_fin_two :
    ∃ (S H₁ H₂ : Set (Fin 2 → ℝ)),
      IsVPolytope S ∧ IsHPolyhedron S ∧ Bornology.IsBounded S ∧
      faceRank S = 2 ∧ H₁ ≠ H₂ ∧ faceRank H₁ = 1 ∧ faceRank H₂ = 1 ∧
      ∀ H : Set (Fin 2 → ℝ), (IsExposedFace S H ∧ ∅ ⊂ H ∧ H ⊂ S) ↔ H = H₁ ∨ H = H₂ := by
  let e₁ : Fin 2 → ℝ := ![1, 0]
  let S : Set (Fin 2 → ℝ) := segment ℝ (0 : Fin 2 → ℝ) e₁
  have hSV : IsVPolytope S := isVPolytope_segment 0 e₁
  have hSHB : IsHPolyhedron S ∧ Bornology.IsBounded S := vPolytope_iff_bounded_hPolytope.mp hSV
  have hSne : S.Nonempty := ⟨0, left_mem_segment ℝ 0 e₁⟩
  have hSdim : Convex.affineDim S = 1 := by
    have hVeq : vectorSpan ℝ S = Submodule.span ℝ {e₁} := by
      apply le_antisymm
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        rcases hx with ⟨a₁, b₁, _, _, _, rfl⟩
        rcases hy with ⟨a₂, b₂, _, _, _, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_span_singleton]
        refine ⟨b₁ - b₂, ?_⟩
        simp [sub_smul]
      · rw [Submodule.span_singleton_le_iff_mem]
        simpa using vsub_mem_vectorSpan ℝ (right_mem_segment ℝ 0 e₁) (left_mem_segment ℝ 0 e₁)
    have hne : e₁ ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [e₁] at this
    rw [Convex.affineDim_def, hVeq, finrank_span_singleton hne]
  have hSrank : faceRank S = 2 := by rw [faceRank_of_nonempty hSne, hSdim]
  rcases faceLattice_graded_diamondProperty hSV (isExposedFace_empty S) (isExposedFace_self S)
      (empty_subset S) (by rw [faceRank_empty, hSrank]) with ⟨H₁, H₂, hne, hr₁, hr₂, hall⟩
  exact ⟨S, H₁, H₂, hSV, hSHB.1, hSHB.2, hSrank, hne, by simpa using hr₁, by simpa using hr₂, hall⟩

/-- Non-degenerate positive witness in `Fin 2 → ℝ` with nonempty lower face: the unit triangle
`T = conv {0, e₁, e₂}` has face rank `3`, `{0}` is an exposed face of rank `1`, and the rank-two
interval `[{0}, T]` contains exactly two distinct edges of rank `2`. -/
theorem exists_unitTriangle_diamond_witness_fin_two :
    ∃ (T F H₁ H₂ : Set (Fin 2 → ℝ)),
      IsVPolytope T ∧ IsExposedFace T F ∧ F.Nonempty ∧ F ⊆ T ∧
      faceRank T = 3 ∧ faceRank F = 1 ∧
      H₁ ≠ H₂ ∧ faceRank H₁ = 2 ∧ faceRank H₂ = 2 ∧
      ∀ H : Set (Fin 2 → ℝ), (IsExposedFace T H ∧ F ⊂ H ∧ H ⊂ T) ↔ H = H₁ ∨ H = H₂ := by
  let e₁ : Fin 2 → ℝ := ![1, 0]
  let e₂ : Fin 2 → ℝ := ![0, 1]
  let S : Set (Fin 2 → ℝ) := Convex.pyramid {(0 : Fin 2 → ℝ)} e₁
  let T : Set (Fin 2 → ℝ) := Convex.pyramid S e₂
  have hS_poly : Convex.IsPolytope S := Convex.isPolytope_pyramid (Convex.isPolytope_singleton 0) e₁
  have hT_poly : IsVPolytope T := Convex.isPolytope_pyramid hS_poly e₂
  have h10_not : e₁ ∉ affineSpan ℝ ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := fun hmem ↦ by
    have hv : e₁ - (0 : Fin 2 → ℝ) ∈ vectorSpan ℝ ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) :=
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hmem
        (subset_affineSpan ℝ _ (mem_singleton 0))
    rw [vectorSpan_singleton, Submodule.mem_bot, sub_zero] at hv
    have := congrFun hv 0
    norm_num [e₁] at this
  have hS_dim : Convex.affineDim S = 1 := by
    rw [Convex.affineDim_pyramid (singleton_nonempty 0) h10_not, Convex.affineDim_singleton]
  have h01_not : e₂ ∉ affineSpan ℝ S := fun hmem ↦ by
    have hSsub : S ⊆ {x : Fin 2 → ℝ | x 1 = 0} := by
      dsimp only [S]
      rw [Convex.pyramid_def]
      refine convexHull_min (by rintro x (rfl | rfl) <;> simp [e₁]) fun x hx y hy a b _ _ _ ↦ by
        simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
        rw [hx, hy]; ring
    have hA_le : affineSpan ℝ S ≤
        AffineSubspace.mk' (0 : Fin 2 → ℝ) (LinearMap.ker (LinearMap.proj (1 : Fin 2))) := by
      rw [affineSpan_le]
      intro x hx
      change x ∈ AffineSubspace.mk' (0 : Fin 2 → ℝ) (LinearMap.ker (LinearMap.proj (1 : Fin 2)))
      rw [AffineSubspace.mem_mk']
      simpa using hSsub hx
    have h01' := hA_le hmem
    rw [AffineSubspace.mem_mk'] at h01'
    simp [e₂] at h01'
  have hSne : S.Nonempty := ⟨0, Convex.subset_pyramid _ _ (mem_singleton 0)⟩
  have hT_dim : Convex.affineDim T = 2 := by rw [Convex.affineDim_pyramid hSne h01_not, hS_dim]
  have hT_rank : faceRank T = 3 := by
    rw [faceRank_of_nonempty (hSne.mono (Convex.subset_pyramid _ _)), hT_dim]
  have h0_face_S : Convex.IsFace S {(0 : Fin 2 → ℝ)} :=
    Convex.isFace_of_isFace_base_pyramid (convex_singleton 0) (singleton_nonempty 0) h10_not
      (Convex.isFace_self _)
  have h0_face_T : IsExposedFace T {(0 : Fin 2 → ℝ)} :=
    isExposedFace_iff_isFace.mpr
      (Convex.isFace_of_isFace_base_pyramid hS_poly.convex hSne h01_not h0_face_S)
  rcases faceLattice_graded_diamondProperty hT_poly h0_face_T (isExposedFace_self T)
      h0_face_T.subset (by rw [hT_rank, faceRank_singleton]) with ⟨H₁, H₂, hne, hr₁, hr₂, hall⟩
  exact ⟨T, {0}, H₁, H₂, hT_poly, h0_face_T, singleton_nonempty 0, h0_face_T.subset,
    hT_rank, faceRank_singleton 0, hne, by simpa using hr₁, by simpa using hr₂, hall⟩

/-- Negative witness for boundedness in Minkowski-Weyl: the whole plane `Fin 2 → ℝ` is an
H-polyhedron that is not a V-polytope. -/
theorem exists_hPolyhedron_not_vPolytope_fin_two :
    ∃ P : Set (Fin 2 → ℝ), IsHPolyhedron P ∧ ¬ IsVPolytope P := by
  refine ⟨Set.univ, isHPolyhedron_univ, fun hV ↦ ?_⟩
  rcases (Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)).mp hV.isBounded with ⟨R, hR⟩
  let v : Fin 2 → ℝ := ![|R| + 1, 0]
  have hmem : v ∈ Metric.closedBall (0 : Fin 2 → ℝ) R := hR (mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have h0 : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v 0
  have h1 : ‖v 0‖ = |R| + 1 := by
    simp [v, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |R| + 1)]
  linarith [le_abs_self R]

/-- Negative witness for exposed faces: the midpoint of the unit segment in `Fin 2 → ℝ` is not an
exposed face of the unit segment. -/
theorem exists_not_isExposedFace_segment_midpoint_fin_two :
    ∃ (S F : Set (Fin 2 → ℝ)), IsVPolytope S ∧ F ⊆ S ∧ ¬ IsExposedFace S F := by
  let e₁ : Fin 2 → ℝ := ![1, 0]
  let S : Set (Fin 2 → ℝ) := segment ℝ (0 : Fin 2 → ℝ) e₁
  let m : Fin 2 → ℝ := ![(1 / 2 : ℝ), 0]
  have hmS : m ∈ S := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    ext i; fin_cases i <;> simp [m, e₁]⟩
  refine ⟨S, {m}, isVPolytope_segment 0 e₁, singleton_subset_iff.mpr hmS, fun hExp ↦ ?_⟩
  have hcombo : (1 - (1 / 2 : ℝ)) • (0 : Fin 2 → ℝ) + (1 / 2 : ℝ) • e₁ = m := by
    ext i; fin_cases i <;> simp [m, e₁]
  have h0m : (0 : Fin 2 → ℝ) ∈ ({m} : Set (Fin 2 → ℝ)) :=
    (isExposedFace_iff_isFace.mp hExp).mem_left_of_open_combo
      (left_mem_segment ℝ 0 e₁) (right_mem_segment ℝ 0 e₁)
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) (hcombo.symm ▸ mem_singleton m)
  have heq := congrFun (mem_singleton_iff.mp h0m) 0
  norm_num [m] at heq

/-- Positive witness for Dehn-Sommerville symmetry: the boundary of the 2-simplex on `Fin 3` is
an Eulerian sphere of dimension `1` with constant symmetric `h`-vector `(1, 1, 1)`. -/
theorem exists_dehnSommerville_positive_witness :
    ∃ K : PreAbstractSimplicialComplex (Fin 3),
      K.IsEulerianSphere 2 ∧
      (∀ i ≤ 2, simplicialHVector K 2 i = 1) ∧
      (∀ i ≤ 2, simplicialHVector K 2 i = simplicialHVector K 2 (2 - i)) := by
  let K := PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 3))
  have hcard : (Finset.univ : Finset (Fin 3)).card = 2 + 1 := by decide
  have hK : K.IsEulerianSphere 2 :=
    PreAbstractSimplicialComplex.isEulerianSphere_simplexBoundary hcard
  exact ⟨K, hK, fun i hi ↦ PreAbstractSimplicialComplex.hNumber_simplexBoundary hcard hi,
    fun i hi ↦ dehnSommerville_hVector_symm hK hi⟩

/-- Negative witness for Dehn-Sommerville symmetry: the two-edge path on `Fin 3` is not an
Eulerian sphere and its `h`-vector fails palindromic symmetry (`h_0 ≠ h_2`). -/
theorem exists_dehnSommerville_negative_witness :
    ∃ K : PreAbstractSimplicialComplex (Fin 3),
      ¬ K.IsEulerianSphere 2 ∧ simplicialHVector K 2 0 ≠ simplicialHVector K 2 2 := by
  refine ⟨PreAbstractSimplicialComplex.twoEdgePath,
    PreAbstractSimplicialComplex.not_isEulerianSphere_twoEdgePath, ?_⟩
  rw [simplicialHVector_def, simplicialHVector_def,
    PreAbstractSimplicialComplex.hNumber_twoEdgePath_zero,
    PreAbstractSimplicialComplex.hNumber_twoEdgePath_two]
  norm_num

end

end Combinatorics.PolytopeRigidity
