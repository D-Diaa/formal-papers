/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Toric.NewtonPolyhedron.DualFan
public import TauCeti.Geometry.Toric.Analytic.Cone.Orbit.Basic

import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness

/-!
# Newton Polyhedron Dual Fan and Affine Cone Orbit Stratification Bridge

Bridges the real Newton polyhedron dual-fan theory (`PaperLib.Geometry.Toric.NewtonPolyhedron`)
with the complex analytic affine toric cone orbit theory (`TauCeti.Toric`), proved entirely under
standard Lean axioms:

- **Support-function superadditivity and minimizing-face additivity**: `dualSupportMin` is
  superadditive (equivalently, `-dualSupportMin` is sublinear) and positively homogeneous on
  `orthant n`, antitone in the exponent support `B`, and additive on a pair `(v, w)` if and only if
  their minimizing faces intersect, in which case `newtonFaceOfVector P (v + w)` equals the
  intersection.
- **Exposed-face and dual-cone Galois order isomorphism**:
  `PaperLib.Geometry.ToricNewtonFanInterop.exposedFaceOfCone` and `newtonDualCone` form an
  order-reversing bijection `PaperLib.Geometry.ToricNewtonFanInterop.newtonExposedFaceOrderIsoCone`
  between nonempty exposed faces of `Γ(B)` (ordered by reverse inclusion) and cones of
  `newtonDualFan hB`.
- **Exact tangent-normal orthogonality and complementary dimensions**: for every nonempty exposed
  face `F` of `Γ(B)`, the tangent direction subspace equals the dot-product orthogonal complement
  of `newtonDualCone Γ F`, giving `dim(F) + dim(newtonDualCone Γ F) = n`; in particular, every
  vertex normal cone is full-dimensional (`finrank = n`) and contains every exposing vector in its
  topological interior.
- **Affine cone orbit codimension and Newton face dimension match**: for any regular cone `σ` of an
  integral lattice `i : N →+ V` and face `F : σ.Face`, the complex dimension of the orbit model
  space and the real span dimension of `F` sum to `finrank ℤ N`, linking directly to
  `affineConeOrbitHomeomorph` and `affineConeOrbitAmbient`. When `σ ∈ (newtonDualFan hB).cones` is
  regular, the complex orbit dimension equals the real dimension of `exposedFaceOfCone Γ F`.
- **Order-preserving orbit stratification by Newton faces**: for a regular cone
  `σ ∈ (newtonDualFan hB).cones`, `PaperLib.Geometry.ToricNewtonFanInterop.newtonFaceToConeFace`
  identifies exposed faces of `Γ(B)` containing `exposedFaceOfCone Γ σ` (with reverse inclusion)
  with `σ.Face`, yielding a pairwise disjoint torus-orbit stratification of the affine toric chart
  whose closure order agrees with face inclusion (`O(E₁) ⊆ closure (O(E₂)) ↔ E₁ ⊆ E₂`).

## Main definitions

- `PaperLib.Geometry.ToricNewtonFanInterop.exposedFaceOfCone`: exposed face of `P ⊆ ℝⁿ` cut out by
  a pointed cone `σ`.
- `PaperLib.Geometry.ToricNewtonFanInterop.newtonExposedFaceOrderIsoCone`: order isomorphism
  between nonempty exposed faces of `Γ(B)` (with reverse inclusion) and cones of `newtonDualFan hB`.
- `PaperLib.Geometry.ToricNewtonFanInterop.newtonFaceToConeFace`: order isomorphism between
  exposed faces of `Γ(B)` containing `exposedFaceOfCone Γ σ` (with reverse inclusion) and
  `σ.Face`.

## Main results

- `PaperLib.Geometry.ToricNewtonFanInterop.dualSupportMin_sublinear_add`,
  `PaperLib.Geometry.ToricNewtonFanInterop.dualSupportMin_zero`,
  `PaperLib.Geometry.ToricNewtonFanInterop.dualSupportMin_smul`,
  `PaperLib.Geometry.ToricNewtonFanInterop.dualSupportMin_mono_subset`,
  `PaperLib.Geometry.ToricNewtonFanInterop.dualSupportMin_add_eq_iff`,
  `PaperLib.Geometry.ToricNewtonFanInterop.dualSupportMin_add_eq_of_mem_dualConeOfPoint`,
  `PaperLib.Geometry.ToricNewtonFanInterop.newtonFaceOfVector_add_eq_inter_of_nonempty`:
  support-function superadditivity, homogeneity, monotonicity, and face-sum identities.
- `PaperLib.Geometry.ToricNewtonFanInterop.exposedFace_orderReversing_dualCone`,
  `PaperLib.Geometry.ToricNewtonFanInterop.exposedFaceOfCone_newtonDualCone`,
  `PaperLib.Geometry.ToricNewtonFanInterop.newtonDualCone_exposedFaceOfCone`,
  `PaperLib.Geometry.ToricNewtonFanInterop.isExposedFace_exposedFaceOfCone`,
  `PaperLib.Geometry.ToricNewtonFanInterop.exposedFace_eq_iff_newtonDualCone_eq`: Galois inversion
  and order-reversing correspondence between exposed faces and dual cones.
- `PaperLib.Geometry.ToricNewtonFanInterop.exposedFace_tangentSpan_eq_dualCone_orth`,
  `PaperLib.Geometry.ToricNewtonFanInterop.exposedFace_dim_add_dualCone_dim`,
  `PaperLib.Geometry.ToricNewtonFanInterop.vertexNormalCone_mem_interior`,
  `PaperLib.Geometry.ToricNewtonFanInterop.vertexNormalCone_span_eq_top`,
  `PaperLib.Geometry.ToricNewtonFanInterop.vertexNormalCone_fullDimensional`: exact tangent-normal
  orthogonality, complementary dimensions, and full-dimensional vertex normal cones.
- `PaperLib.Geometry.ToricNewtonFanInterop.affineConeOrbit_dim_add_faceSpanDim`,
  `PaperLib.Geometry.ToricNewtonFanInterop.affineConeOrbit_codim_eq_coneSpanDim`,
  `PaperLib.Geometry.ToricNewtonFanInterop.affineConeOrbitAmbient_isOpenEmbedding_and_codim`,
  `PaperLib.Geometry.ToricNewtonFanInterop.affineConeOrbit_dim_eq_newtonFace_dim`,
  `PaperLib.Geometry.ToricNewtonFanInterop.newtonDualFan_coneOrbit_stratification`: regular affine
  cone orbit codimension, Newton face dimension match, and orbit stratification.
- `PaperLib.Geometry.ToricNewtonFanInterop.dualSupportMin_trinomialWitness_strict_superadd`,
  `PaperLib.Geometry.ToricNewtonFanInterop.vertexNormalCone_fullDimensional_trinomialWitness_11`,
  `PaperLib.Geometry.ToricNewtonFanInterop.exposedFace_orderReversing_trinomialWitness_11_12`,
  `PaperLib.Geometry.ToricNewtonFanInterop.orthantWitness_affineConeOrbit_codim_and_stratification`:
  planar trinomial and regular 2D orthant non-vacuity theorems.

## References

- W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies **131**,
  Princeton University Press, Princeton, NJ, 1993, §§1.2, 1.5, and 3.1, ISBN 0-691-00049-2.
- D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics
  **124**, American Mathematical Society, Providence, RI, 2011, §§1.2, 2.3, and 3.2 (Thm. 3.2.6),
  ISBN 978-0-8218-4819-7.
- [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014], 2nd expanded ed.,
  Encyclopedia of Mathematics and its Applications **151**, Cambridge University Press, Cambridge,
  2014, Chapters 1–2, doi:10.1017/CBO9781139003858, ISBN 978-1-107-60101-7, Zbl 1287.52001.

## Tags

Newton polyhedron, dual fan, exposed face, toric geometry, affine cone, torus orbit, stratification
-/

public section

noncomputable section

open Set Function Topology
open scoped Matrix

namespace PaperLib.Geometry.ToricNewtonFanInterop

open NewtonPolyhedron TauCeti TauCeti.Toric

/-! ### 1. Support-function superadditivity and minimizing-face additivity -/

section SupportFunction

/-- Superadditivity (equivalently, concavity; `-dualSupportMin` is sublinear) of `dualSupportMin`
on `orthant n`. -/
theorem dualSupportMin_sublinear_add {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {v w : Fin n → ℝ} (hv : v ∈ orthant n) (hw : w ∈ orthant n) :
    dualSupportMin hB hv + dualSupportMin hB hw ≤
      dualSupportMin hB (add_mem_orthant hv hw) := by
  obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_dualSupportMin hB (add_mem_orthant hv hw)
  have hvx := le_dotProduct_of_mem hB hv hx
  have hwx := le_dotProduct_of_mem hB hw hx
  rw [← hxeq, add_dotProduct]
  linarith

/-- The support minimum vanishes at the zero weight vector. -/
@[simp]
theorem dualSupportMin_zero {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty) :
    dualSupportMin hB (zero_mem_orthant n) = 0 := by
  obtain ⟨x, -, hxeq⟩ := exists_mem_eq_dualSupportMin hB (zero_mem_orthant n)
  simpa using hxeq.symm

/-- Positive homogeneity of `dualSupportMin` under nonnegative scalar multiplication on
`orthant n`. -/
theorem dualSupportMin_smul {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) {v : Fin n → ℝ} (hv : v ∈ orthant n) :
    dualSupportMin hB (smul_mem_orthant hr hv) = r * dualSupportMin hB hv := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_dualSupportMin hB hv
    calc dualSupportMin hB (smul_mem_orthant hr hv)
        ≤ (r • v) ⬝ᵥ x := le_dotProduct_of_mem hB (smul_mem_orthant hr hv) hx
      _ = r * (v ⬝ᵥ x) := by rw [smul_dotProduct, smul_eq_mul]
      _ = r * dualSupportMin hB hv := by rw [hxeq]
  · obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_dualSupportMin hB (smul_mem_orthant hr hv)
    calc r * dualSupportMin hB hv
        ≤ r * (v ⬝ᵥ x) := mul_le_mul_of_nonneg_left (le_dotProduct_of_mem hB hv hx) hr
      _ = (r • v) ⬝ᵥ x := by rw [smul_dotProduct, smul_eq_mul]
      _ = dualSupportMin hB (smul_mem_orthant hr hv) := hxeq

/-- Enlarging the exponent support `B` weakly decreases `dualSupportMin`. -/
theorem dualSupportMin_mono_subset {n : ℕ} {B₁ B₂ : Set (Fin n → ℕ)}
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hsub : B₁ ⊆ B₂)
    {v : Fin n → ℝ} (hv : v ∈ orthant n) :
    dualSupportMin hB₂ hv ≤ dualSupportMin hB₁ hv := by
  obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_dualSupportMin hB₁ hv
  have hx₂ : x ∈ realNewtonPolyhedron n (natToRealVec '' B₂) :=
    realNewtonPolyhedron_mono (Set.image_mono hsub) hx
  rw [← hxeq]
  exact le_dotProduct_of_mem hB₂ hv hx₂

/-- `dualSupportMin` is additive on `(v, w)` if and only if the minimizing faces of `v` and `w`
have nonempty intersection. -/
theorem dualSupportMin_add_eq_iff {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {v w : Fin n → ℝ} (hv : v ∈ orthant n) (hw : w ∈ orthant n) :
    dualSupportMin hB (add_mem_orthant hv hw) =
        dualSupportMin hB hv + dualSupportMin hB hw ↔
      (newtonFaceOfVector (realNewtonPolyhedron n (natToRealVec '' B)) v ∩
        newtonFaceOfVector (realNewtonPolyhedron n (natToRealVec '' B)) w).Nonempty := by
  constructor
  · intro hadd
    obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_dualSupportMin hB (add_mem_orthant hv hw)
    have hvx := le_dotProduct_of_mem hB hv hx
    have hwx := le_dotProduct_of_mem hB hw hx
    rw [add_dotProduct, hadd] at hxeq
    have hv_eq : v ⬝ᵥ x = dualSupportMin hB hv := by linarith
    have hw_eq : w ⬝ᵥ x = dualSupportMin hB hw := by linarith
    exact ⟨x,
      (mem_newtonFaceOfVector_iff_dotProduct_eq_dualSupportMin hB hv).2 ⟨hx, hv_eq⟩,
      (mem_newtonFaceOfVector_iff_dotProduct_eq_dualSupportMin hB hw).2 ⟨hx, hw_eq⟩⟩
  · rintro ⟨x, hxv, hxw⟩
    obtain ⟨hx, hv_eq⟩ := (mem_newtonFaceOfVector_iff_dotProduct_eq_dualSupportMin hB hv).1 hxv
    obtain ⟨-, hw_eq⟩ := (mem_newtonFaceOfVector_iff_dotProduct_eq_dualSupportMin hB hw).1 hxw
    refine le_antisymm ?_ (dualSupportMin_sublinear_add hB hv hw)
    calc dualSupportMin hB (add_mem_orthant hv hw)
        ≤ (v + w) ⬝ᵥ x := le_dotProduct_of_mem hB (add_mem_orthant hv hw) hx
      _ = v ⬝ᵥ x + w ⬝ᵥ x := add_dotProduct v w x
      _ = dualSupportMin hB hv + dualSupportMin hB hw := by rw [hv_eq, hw_eq]

/-- `dualSupportMin` is additive on any pair of vectors lying in a common inward normal cone
`dualConeOfPoint Γ x` with `x ∈ Γ`. -/
theorem dualSupportMin_add_eq_of_mem_dualConeOfPoint {n : ℕ} {B : Set (Fin n → ℕ)}
    (hB : B.Nonempty) {x v w : Fin n → ℝ}
    (hx : x ∈ realNewtonPolyhedron n (natToRealVec '' B))
    (hv : v ∈ dualConeOfPoint (realNewtonPolyhedron n (natToRealVec '' B)) x)
    (hw : w ∈ dualConeOfPoint (realNewtonPolyhedron n (natToRealVec '' B)) x) :
    dualSupportMin hB
        (add_mem_orthant (mem_dualConeOfPoint.1 hv).1 (mem_dualConeOfPoint.1 hw).1) =
      dualSupportMin hB (mem_dualConeOfPoint.1 hv).1 +
        dualSupportMin hB (mem_dualConeOfPoint.1 hw).1 :=
  (dualSupportMin_add_eq_iff hB (mem_dualConeOfPoint.1 hv).1 (mem_dualConeOfPoint.1 hw).1).2
    ⟨x, mem_newtonFaceOfVector.2 ⟨hx, (mem_dualConeOfPoint.1 hv).2⟩,
      mem_newtonFaceOfVector.2 ⟨hx, (mem_dualConeOfPoint.1 hw).2⟩⟩

/-- Whenever the minimizing faces of `v` and `w` on `P` intersect, the minimizing face of `v + w`
equals their intersection. -/
theorem newtonFaceOfVector_add_eq_inter_of_nonempty {n : ℕ} {P : Set (Fin n → ℝ)}
    {v w : Fin n → ℝ}
    (hne : (newtonFaceOfVector P v ∩ newtonFaceOfVector P w).Nonempty) :
    newtonFaceOfVector P (v + w) = newtonFaceOfVector P v ∩ newtonFaceOfVector P w := by
  obtain ⟨x₀, hx₀v, hx₀w⟩ := hne
  obtain ⟨hx₀P, hx₀vmin⟩ := mem_newtonFaceOfVector.1 hx₀v
  obtain ⟨-, hx₀wmin⟩ := mem_newtonFaceOfVector.1 hx₀w
  ext x
  simp only [mem_inter_iff, mem_newtonFaceOfVector]
  constructor
  · rintro ⟨hxP, hmin⟩
    have hle := hmin x₀ hx₀P
    rw [add_dotProduct, add_dotProduct] at hle
    have hv0 : v ⬝ᵥ x₀ ≤ v ⬝ᵥ x := hx₀vmin x hxP
    have hw0 : w ⬝ᵥ x₀ ≤ w ⬝ᵥ x := hx₀wmin x hxP
    have hveq : v ⬝ᵥ x = v ⬝ᵥ x₀ := by linarith
    have hweq : w ⬝ᵥ x = w ⬝ᵥ x₀ := by linarith
    exact ⟨⟨hxP, fun y hy ↦ hveq.symm ▸ hx₀vmin y hy⟩,
      ⟨hxP, fun y hy ↦ hweq.symm ▸ hx₀wmin y hy⟩⟩
  · rintro ⟨⟨hxP, hminv⟩, ⟨-, hminw⟩⟩
    refine ⟨hxP, fun y hy ↦ ?_⟩
    rw [add_dotProduct, add_dotProduct]
    exact add_le_add (hminv y hy) (hminw y hy)

end SupportFunction

/-! ### 2. Exposed-face and dual-cone Galois correspondence -/

section FaceConeGalois

/-- On nonempty exposed faces of `P`, `newtonDualCone P` reverses inclusion. -/
theorem exposedFace_orderReversing_dualCone {n : ℕ} {P F₁ F₂ : Set (Fin n → ℝ)}
    (hF₁ : IsExposedFace P F₁) (hF₂ : IsExposedFace P F₂) :
    F₁ ⊆ F₂ ↔ newtonDualCone P F₂ ≤ newtonDualCone P F₁ := by
  refine ⟨newtonDualCone_antitone P, fun hle y hy ↦ ?_⟩
  rw [newtonFaceOfVector_newtonDualCone_eq hF₁] at hy
  rw [newtonFaceOfVector_newtonDualCone_eq hF₂]
  exact ⟨hy.1, fun w hw z hz ↦ hy.2 w (hle hw) z hz⟩

/-- The exposed face of `P : Set (Fin n → ℝ)` simultaneously minimizing every vector in the
pointed cone `σ`. -/
def exposedFaceOfCone {n : ℕ} (P : Set (Fin n → ℝ)) (σ : PointedCone ℝ (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  {y ∈ P | ∀ w ∈ σ, ∀ z ∈ P, w ⬝ᵥ y ≤ w ⬝ᵥ z}

/-- Unfolding equation for `exposedFaceOfCone`. -/
theorem exposedFaceOfCone_def {n : ℕ} (P : Set (Fin n → ℝ)) (σ : PointedCone ℝ (Fin n → ℝ)) :
    exposedFaceOfCone P σ = {y ∈ P | ∀ w ∈ σ, ∀ z ∈ P, w ⬝ᵥ y ≤ w ⬝ᵥ z} := (rfl)

/-- Membership criterion for `exposedFaceOfCone`. -/
@[simp, grind =]
theorem mem_exposedFaceOfCone {n : ℕ} {P : Set (Fin n → ℝ)} {σ : PointedCone ℝ (Fin n → ℝ)}
    {y : Fin n → ℝ} :
    y ∈ exposedFaceOfCone P σ ↔ y ∈ P ∧ ∀ w ∈ σ, ∀ z ∈ P, w ⬝ᵥ y ≤ w ⬝ᵥ z := Iff.rfl

/-- `exposedFaceOfCone P` reverses cone inclusion. -/
theorem exposedFaceOfCone_antitone {n : ℕ} (P : Set (Fin n → ℝ))
    {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)} (h : σ₁ ≤ σ₂) :
    exposedFaceOfCone P σ₂ ⊆ exposedFaceOfCone P σ₁ :=
  fun _ hy ↦ ⟨hy.1, fun w hw z hz ↦ hy.2 w (h hw) z hz⟩

/-- Taking the exposed face of the dual cone of an exposed face recovers the face. -/
theorem exposedFaceOfCone_newtonDualCone {n : ℕ} {P F : Set (Fin n → ℝ)}
    (hF : IsExposedFace P F) :
    exposedFaceOfCone P (newtonDualCone P F) = F :=
  (newtonFaceOfVector_newtonDualCone_eq hF).symm

/-- For every cone `σ` of `newtonDualFan hB`, `exposedFaceOfCone Γ σ` is a nonempty exposed face
of `Γ`. -/
theorem isExposedFace_exposedFaceOfCone {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {σ : PointedCone ℝ (Fin n → ℝ)} (hσ : σ ∈ (newtonDualFan hB).cones) :
    IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B))
      (exposedFaceOfCone (realNewtonPolyhedron n (natToRealVec '' B)) σ) := by
  obtain ⟨F, hF, rfl⟩ := (mem_newtonDualFan_cones_iff_exists_isExposedFace hB).1 hσ
  rwa [exposedFaceOfCone_newtonDualCone hF]

/-- Taking the dual cone of `exposedFaceOfCone Γ σ` recovers every cone `σ` of
`newtonDualFan hB`. -/
theorem newtonDualCone_exposedFaceOfCone {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {σ : PointedCone ℝ (Fin n → ℝ)} (hσ : σ ∈ (newtonDualFan hB).cones) :
    newtonDualCone (realNewtonPolyhedron n (natToRealVec '' B))
      (exposedFaceOfCone (realNewtonPolyhedron n (natToRealVec '' B)) σ) = σ := by
  obtain ⟨F, hF, rfl⟩ := (mem_newtonDualFan_cones_iff_exists_isExposedFace hB).1 hσ
  rw [exposedFaceOfCone_newtonDualCone hF]

/-- Two nonempty exposed faces of `P` are equal if and only if they have the same dual cone. -/
theorem exposedFace_eq_iff_newtonDualCone_eq {n : ℕ} {P F₁ F₂ : Set (Fin n → ℝ)}
    (hF₁ : IsExposedFace P F₁) (hF₂ : IsExposedFace P F₂) :
    F₁ = F₂ ↔ newtonDualCone P F₁ = newtonDualCone P F₂ := by
  constructor
  · rintro rfl; rfl
  · intro h
    rw [← exposedFaceOfCone_newtonDualCone hF₁, ← exposedFaceOfCone_newtonDualCone hF₂, h]

/-- Order isomorphism between nonempty exposed faces of `Γ(B)` (with reverse inclusion) and cones
of `newtonDualFan hB` (with inclusion). -/
def newtonExposedFaceOrderIsoCone {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty) :
    {F : Set (Fin n → ℝ) //
        IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B)) F}ᵒᵈ ≃o
      (newtonDualFan hB).cones where
  toFun F :=
    ⟨newtonDualCone (realNewtonPolyhedron n (natToRealVec '' B)) (OrderDual.ofDual F).1,
      newtonDualCone_mem_newtonDualFan_cones hB (OrderDual.ofDual F).2.nonempty
        (OrderDual.ofDual F).2.subset⟩
  invFun σ :=
    OrderDual.toDual
      ⟨exposedFaceOfCone (realNewtonPolyhedron n (natToRealVec '' B)) σ.1,
        isExposedFace_exposedFaceOfCone hB σ.2⟩
  left_inv F := by
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    exact exposedFaceOfCone_newtonDualCone (OrderDual.ofDual F).2
  right_inv σ := by
    apply Subtype.ext
    exact newtonDualCone_exposedFaceOfCone hB σ.2
  map_rel_iff' {F₁ F₂} := by
    change newtonDualCone _ (OrderDual.ofDual F₁).1 ≤ newtonDualCone _ (OrderDual.ofDual F₂).1 ↔
      (OrderDual.ofDual F₂).1 ⊆ (OrderDual.ofDual F₁).1
    exact (exposedFace_orderReversing_dualCone (OrderDual.ofDual F₂).2
      (OrderDual.ofDual F₁).2).symm

/-- Value of `newtonExposedFaceOrderIsoCone` on an exposed face. -/
@[simp]
theorem newtonExposedFaceOrderIsoCone_apply {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    (F : {F : Set (Fin n → ℝ) //
      IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B)) F}ᵒᵈ) :
    ((newtonExposedFaceOrderIsoCone hB F : (newtonDualFan hB).cones) :
        PointedCone ℝ (Fin n → ℝ)) =
      newtonDualCone (realNewtonPolyhedron n (natToRealVec '' B)) (OrderDual.ofDual F).1 := (rfl)

/-- Value of `(newtonExposedFaceOrderIsoCone hB).symm` on a cone of `newtonDualFan hB`. -/
@[simp]
theorem newtonExposedFaceOrderIsoCone_symm_apply {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    (σ : (newtonDualFan hB).cones) :
    (OrderDual.ofDual ((newtonExposedFaceOrderIsoCone hB).symm σ)).1 =
      exposedFaceOfCone (realNewtonPolyhedron n (natToRealVec '' B)) σ.1 := (rfl)

end FaceConeGalois

/-! ### 3. Exact tangent-normal orthogonality, complementary dimensions, and vertex normal cones -/

section OrthogonalityAndDimension

private def dotOrthSubmodule {n : ℕ} (S : Set (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {w : Fin n → ℝ | ∀ v ∈ S, v ⬝ᵥ w = 0}
  zero_mem' v _ := dotProduct_zero v
  add_mem' ha hb v hv := by rw [dotProduct_add, ha v hv, hb v hv, add_zero]
  smul_mem' r _ ha v hv := by rw [dotProduct_smul, ha v hv, smul_zero]

private lemma mem_dotOrthSubmodule_span_iff {n : ℕ} (S : Set (Fin n → ℝ)) {w : Fin n → ℝ} :
    (∀ v ∈ Submodule.span ℝ S, v ⬝ᵥ w = 0) ↔ ∀ v ∈ S, v ⬝ᵥ w = 0 := by
  refine ⟨fun h v hv ↦ h v (Submodule.subset_span hv), fun h v hv ↦ ?_⟩
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact zero_dotProduct w
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul r x _ hx => rw [smul_dotProduct, hx, smul_zero]

private lemma finrank_dotOrth_add_finrank_span {n : ℕ} (S : Set (Fin n → ℝ)) :
    Module.finrank ℝ (dotOrthSubmodule S) + Module.finrank ℝ (Submodule.span ℝ S) = n := by
  let W := Submodule.span ℝ S
  let φ : (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun w ↦
        { toFun := fun v ↦ v.1 ⬝ᵥ w
          map_add' := fun v₁ v₂ ↦ add_dotProduct v₁.1 v₂.1 w
          map_smul' := fun r v ↦ by simp [smul_dotProduct] }
      map_add' := fun w₁ w₂ ↦ by ext v; exact dotProduct_add v.1 w₁ w₂
      map_smul' := fun r w ↦ by ext v; simp [dotProduct_smul] }
  have hker : LinearMap.ker φ = dotOrthSubmodule S := by
    ext w
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, Subtype.forall, dotOrthSubmodule,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, mem_ofPred_eq]
    exact mem_dotOrthSubmodule_span_iff S
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro f _
    obtain ⟨g, hg⟩ := f.exists_extend
    refine ⟨fun j ↦ g (Pi.single j 1), ?_⟩
    ext v
    change v.1 ⬝ᵥ (fun j ↦ g (Pi.single j 1)) = f v
    have hv_sum : v.1 = ∑ j : Fin n, v.1 j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    calc v.1 ⬝ᵥ (fun j ↦ g (Pi.single j 1))
        = ∑ j : Fin n, v.1 j * g (Pi.single j 1) := rfl
      _ = g (∑ j : Fin n, v.1 j • Pi.single j (1 : ℝ)) := by simp [map_sum, map_smul]
      _ = g v.1 := by rw [← hv_sum]
      _ = f v := by simpa using LinearMap.congr_fun hg v
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hker, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrn
  dsimp only [W] at hrn
  omega

private lemma exists_pos_smul_mem_facetSet {n : ℕ} {ι : Type*} [Finite ι]
    (u : ι → Fin n → ℤ) (c : ι → ℝ) {x₀ w : Fin n → ℝ}
    (hx₀ : ∀ k, c k ≤ ∑ j, (u k j : ℝ) * x₀ j)
    (hw_zero : ∀ k, (∑ j, (u k j : ℝ) * x₀ j = c k) → ∑ j, (u k j : ℝ) * w j = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ k, c k ≤ ∑ j, (u k j : ℝ) * (x₀ + t • w) j := by
  classical
  let _ := Fintype.ofFinite ι
  let f (k : ι) (x : Fin n → ℝ) : ℝ := ∑ j, (u k j : ℝ) * x j
  let T : Finset ι := Finset.univ.filter fun k ↦ f k x₀ ≠ c k
  have hf_gt : ∀ k ∈ T, c k < f k x₀ := fun k hkT ↦
    lt_of_le_of_ne (hx₀ k) (Finset.mem_filter.1 hkT).2.symm
  let D : ℝ := ∑ k ∈ T, |f k w| / (f k x₀ - c k)
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun k hkT ↦
    div_nonneg (abs_nonneg _) (sub_pos.2 (hf_gt k hkT)).le
  let t : ℝ := (1 + D)⁻¹
  have ht_pos : 0 < t := inv_pos.2 (by linarith)
  refine ⟨t, ht_pos, fun k ↦ ?_⟩
  have hfy : f k (x₀ + t • w) = f k x₀ + t * f k w := by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change c k ≤ f k (x₀ + t • w)
  rw [hfy]
  by_cases heq : f k x₀ = c k
  · have hfw : f k w = 0 := hw_zero k heq
    rw [heq, hfw, mul_zero, add_zero]
  · have hkT : k ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ k, heq⟩
    have hpos : 0 < f k x₀ - c k := sub_pos.2 (hf_gt k hkT)
    have hleD : |f k w| / (f k x₀ - c k) ≤ D := Finset.single_le_sum
      (f := fun m ↦ |f m w| / (f m x₀ - c m))
      (fun m hm ↦ div_nonneg (abs_nonneg _) (sub_pos.2 (hf_gt m hm)).le) hkT
    rw [div_le_iff₀ hpos] at hleD
    have htbound : t * |f k w| ≤ f k x₀ - c k := by
      dsimp only [t]
      rw [inv_mul_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg (f k w)]
    linarith [neg_abs_le (f k w),
      show -(t * |f k w|) ≤ t * f k w by nlinarith [neg_abs_le (f k w), ht_pos]]

/-- **Exact tangent-normal orthogonality.** For every nonempty exposed face `F` of a Newton
polyhedron `Γ(B)`, the tangent direction subspace spanned by differences of points of `F` equals
the dot-product orthogonal complement of `newtonDualCone Γ F`. -/
theorem exposedFace_tangentSpan_eq_dualCone_orth {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {F : Set (Fin n → ℝ)}
    (hF : IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B)) F) :
    (Submodule.span ℝ {w : Fin n → ℝ | ∃ x ∈ F, ∃ y ∈ F, w = y - x} : Set (Fin n → ℝ)) =
      {w : Fin n → ℝ |
        ∀ v ∈ newtonDualCone (realNewtonPolyhedron n (natToRealVec '' B)) F, v ⬝ᵥ w = 0} := by
  let Γ := realNewtonPolyhedron n (natToRealVec '' B)
  -- Step 1: every difference `y - x` with `x, y ∈ F` annihilates `newtonDualCone Γ F`.
  have hle : Submodule.span ℝ {w : Fin n → ℝ | ∃ x ∈ F, ∃ y ∈ F, w = y - x} ≤
      dotOrthSubmodule (newtonDualCone Γ F : Set (Fin n → ℝ)) := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨x, hxF, y, hyF, rfl⟩ v hv
    have h1 := (mem_newtonDualCone.1 hv).2 x hxF y (hF.subset hyF)
    have h2 := (mem_newtonDualCone.1 hv).2 y hyF x (hF.subset hxF)
    rw [dotProduct_sub]
    linarith
  -- Step 2: represent `newtonDualCone Γ F` via active facet normals at an interior point `x₀ ∈ F`.
  have hge : dotOrthSubmodule (newtonDualCone Γ F : Set (Fin n → ℝ)) ≤
      Submodule.span ℝ {w : Fin n → ℝ | ∃ x ∈ F, ∃ y ∈ F, w = y - x} := by
    intro w hw
    obtain ⟨x₀, hx₀F, hx₀cone⟩ := exists_dualConeOfPoint_eq_newtonDualCone_of_convex hB
      hF.nonempty hF.subset (hF.convex (convex_realNewtonPolyhedron n _))
    obtain ⟨ι, hιfin, u, c, -, hset_eq, hfacet_eq, -⟩ :=
      exists_facetPolyhedron_eq_realNewtonPolyhedron hB
    let _ := Fintype.ofFinite ι
    let i := (Int.castAddHom ℝ).compLeft (Fin n)
    have hact_eq : newtonDualCone Γ F = activeNormalCone i u c (vecDualEquiv n x₀) := by
      rw [hx₀cone]
      exact dualConeOfPoint_eq_activeNormalCone (realNewtonPolyhedron_add_orthant n _).le
        hfacet_eq (hF.subset hx₀F)
    have hx₀Γ : ∀ k, c k ≤ ∑ j, (u k j : ℝ) * x₀ j := by
      have hmem := hF.subset hx₀F
      rwa [hset_eq] at hmem
    have hfw_zero : ∀ k, (∑ j, (u k j : ℝ) * x₀ j = c k) → ∑ j, (u k j : ℝ) * w j = 0 := by
      intro k heq
      have hk_act : k ∈ activeSet (facetPairing i u) c (vecDualEquiv n x₀) := by
        simpa [i, dotProduct, AddMonoidHom.compLeft_apply, mem_activeSet, facetPairing_apply,
          vecDualEquiv_apply_intCast] using heq
      have hmem_cone : i (u k) ∈ newtonDualCone Γ F := by
        rw [hact_eq, activeNormalCone_def, facetNormalCone_def]
        exact PointedCone.subset_hull ⟨k, hk_act, rfl⟩
      simpa [i, dotProduct, AddMonoidHom.compLeft_apply] using hw (i (u k)) hmem_cone
    -- Step 3: perturb `x₀` along `w` inside `Γ` and hence inside `F`, then rescale by `t⁻¹`.
    obtain ⟨t, ht_pos, hy_ineq⟩ := exists_pos_smul_mem_facetSet u c hx₀Γ hfw_zero
    let y : Fin n → ℝ := x₀ + t • w
    have hyΓ : y ∈ Γ := by
      change y ∈ realNewtonPolyhedron n (natToRealVec '' B)
      rw [hset_eq]
      exact hy_ineq
    have hyF : y ∈ F := by
      rw [newtonFaceOfVector_newtonDualCone_eq hF]
      refine ⟨hyΓ, fun v hv z hz ↦ ?_⟩
      have hvw : v ⬝ᵥ w = 0 := hw v hv
      have hvy : v ⬝ᵥ y = v ⬝ᵥ x₀ := by simp [y, dotProduct_add, dotProduct_smul, hvw]
      rw [hvy]
      exact (mem_newtonDualCone.1 hv).2 x₀ hx₀F z hz
    have htw : t • w ∈ Submodule.span ℝ {w' : Fin n → ℝ | ∃ a ∈ F, ∃ b ∈ F, w' = b - a} :=
      Submodule.subset_span ⟨x₀, hx₀F, y, hyF, by simp [y]⟩
    have hw_eq : w = t⁻¹ • (t • w) := by rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    rw [hw_eq]
    exact Submodule.smul_mem _ t⁻¹ htw
  exact congrArg SetLike.coe (le_antisymm hle hge)

/-- **Complementary dimensions of exposed faces and dual cones.** For any nonempty exposed face `F`
of a Newton polyhedron `Γ(B)`, the dimension of its tangent space plus the dimension of the linear
span of `newtonDualCone Γ F` equals the ambient dimension `n`. -/
theorem exposedFace_dim_add_dualCone_dim {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {F : Set (Fin n → ℝ)}
    (hF : IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B)) F) :
    Module.finrank ℝ (Submodule.span ℝ {w : Fin n → ℝ | ∃ x ∈ F, ∃ y ∈ F, w = y - x}) +
        Module.finrank ℝ
          (Submodule.span ℝ
            (newtonDualCone (realNewtonPolyhedron n (natToRealVec '' B)) F : Set (Fin n → ℝ))) =
      n := by
  have heq : Submodule.span ℝ {w : Fin n → ℝ | ∃ x ∈ F, ∃ y ∈ F, w = y - x} =
      dotOrthSubmodule
        (newtonDualCone (realNewtonPolyhedron n (natToRealVec '' B)) F : Set (Fin n → ℝ)) :=
    SetLike.coe_injective (exposedFace_tangentSpan_eq_dualCone_orth hB hF)
  rw [heq]
  exact finrank_dotOrth_add_finrank_span _

/-- Any weight vector `v ∈ orthant n` whose minimizing face on `Γ(B)` is a singleton vertex `{x}`
has strictly positive coordinates and lies in the topological interior of `dualConeOfPoint Γ x`. -/
theorem vertexNormalCone_mem_interior {n : ℕ} {B : Set (Fin n → ℕ)}
    {v x : Fin n → ℝ} (hv : v ∈ orthant n)
    (hx : newtonFaceOfVector (realNewtonPolyhedron n (natToRealVec '' B)) v = {x}) :
    (∀ j, 0 < v j) ∧
      v ∈ interior
        (dualConeOfPoint (realNewtonPolyhedron n (natToRealVec '' B)) x : Set (Fin n → ℝ)) := by
  classical
  let Γ := realNewtonPolyhedron n (natToRealVec '' B)
  have hx_mem : x ∈ newtonFaceOfVector Γ v := by rw [hx]; exact mem_singleton x
  obtain ⟨hxΓ, hx_min⟩ := mem_newtonFaceOfVector.1 hx_mem
  -- Step 1: `v j > 0` for all `j` (if `v j = 0`, then `x + e_j ∈ newtonFaceOfVector Γ v`).
  have hvpos : ∀ j : Fin n, 0 < v j := by
    intro j
    refine lt_of_le_of_ne (mem_orthant.1 hv j) ?_
    intro h0
    have he : Pi.single j (1 : ℝ) ∈ orthant n := mem_orthant.2 fun k ↦ by
      simp only [Pi.single_apply]; split_ifs <;> norm_num
    have hyΓ : x + Pi.single j (1 : ℝ) ∈ Γ := add_orthant_subset_realNewtonPolyhedron hxΓ he
    have hydot : v ⬝ᵥ (x + Pi.single j (1 : ℝ)) = v ⬝ᵥ x := by
      simp [dotProduct_add, dotProduct_single, h0.symm]
    have hy_in : x + Pi.single j (1 : ℝ) ∈ newtonFaceOfVector Γ v :=
      mem_newtonFaceOfVector.2 ⟨hyΓ, fun z hz ↦ hydot.symm ▸ hx_min z hz⟩
    rw [hx, mem_singleton_iff] at hy_in
    have h1 : (1 : ℝ) = 0 := by simpa using congrFun hy_in j
    exact one_ne_zero h1
  refine ⟨hvpos, ?_⟩
  -- Step 2: construct a finite-intersection open neighborhood `U₁ ∩ U₂` of `v`.
  obtain ⟨B₀, hB₀sub, hNP⟩ := exists_finite_subset_realNewtonPolyhedron_eq B
  let B₀' : Finset (Fin n → ℕ) := B₀.filter fun I ↦ natToRealVec I ≠ x
  let U₁ : Set (Fin n → ℝ) := ⋂ j : Fin n, {w : Fin n → ℝ | 0 < w j}
  let U₂ : Set (Fin n → ℝ) :=
    ⋂ I ∈ B₀', {w : Fin n → ℝ | w ⬝ᵥ x < w ⬝ᵥ natToRealVec I}
  have hU₁_open : IsOpen U₁ := isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (continuous_apply j)
  have hU₂_open : IsOpen U₂ := B₀'.finite_toSet.isOpen_biInter fun I _ ↦
    isOpen_lt
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const)
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const)
  have hvU₁ : v ∈ U₁ := mem_iInter.2 hvpos
  have hvU₂ : v ∈ U₂ := by
    simp only [U₂, mem_iInter, mem_ofPred_eq]
    intro I hI
    have hIB : I ∈ B := hB₀sub (Finset.mem_filter.1 hI).1
    have hIne : natToRealVec I ≠ x := (Finset.mem_filter.1 hI).2
    have hIΓ : natToRealVec I ∈ Γ := subset_realNewtonPolyhedron _ ⟨I, hIB, rfl⟩
    have hle : v ⬝ᵥ x ≤ v ⬝ᵥ natToRealVec I := hx_min _ hIΓ
    refine lt_of_le_of_ne hle fun heq ↦ hIne ?_
    have hIface : natToRealVec I ∈ newtonFaceOfVector Γ v :=
      mem_newtonFaceOfVector.2 ⟨hIΓ, fun z hz ↦ heq.symm ▸ hx_min z hz⟩
    rw [hx, mem_singleton_iff] at hIface
    exact hIface
  -- Step 3: verify `U₁ ∩ U₂ ⊆ dualConeOfPoint Γ x` via the finite Minkowski decomposition of `Γ`.
  have hU_sub : U₁ ∩ U₂ ⊆ (dualConeOfPoint Γ x : Set (Fin n → ℝ)) := by
    intro w ⟨hw₁, hw₂⟩
    have hw_orth : w ∈ orthant n := mem_orthant.2 fun j ↦ (mem_iInter.1 hw₁ j).le
    have hw_B₀ : ∀ I ∈ B₀, w ⬝ᵥ x ≤ w ⬝ᵥ natToRealVec I := by
      intro I hI
      by_cases hIx : natToRealVec I = x
      · rw [hIx]
      · have hI' : I ∈ B₀' := Finset.mem_filter.2 ⟨hI, hIx⟩
        exact ((mem_iInter₂.1 hw₂) I hI').le
    refine mem_dualConeOfPoint.2 ⟨hw_orth, fun y hy ↦ ?_⟩
    change y ∈ realNewtonPolyhedron n (natToRealVec '' B) at hy
    rw [hNP, realNewtonPolyhedron_eq_convexHull_add_orthant] at hy
    obtain ⟨a, ha, u, hu, rfl⟩ := hy
    rw [mem_convexHull_iff_exists_fintype] at ha
    obtain ⟨κ, _, c, p, hc0, hc1, hp, rfl⟩ := ha
    have hwu : 0 ≤ w ⬝ᵥ u := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mem_orthant.1 hw_orth j) (mem_orthant.1 hu j)
    have hwp : ∀ k, w ⬝ᵥ x ≤ w ⬝ᵥ p k := fun k ↦
      let ⟨I, hIB₀, hIp⟩ := hp k; hIp ▸ hw_B₀ I hIB₀
    have hwa : w ⬝ᵥ x ≤ w ⬝ᵥ ∑ k, c k • p k := by
      calc w ⬝ᵥ x = (∑ k, c k) * (w ⬝ᵥ x) := by rw [hc1, one_mul]
        _ = ∑ k, c k * (w ⬝ᵥ x) := Finset.sum_mul _ _ _
        _ ≤ ∑ k, c k * (w ⬝ᵥ p k) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hwp k) (hc0 k)
        _ = w ⬝ᵥ ∑ k, c k • p k := by simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_add]
    linarith
  exact mem_interior.2 ⟨U₁ ∩ U₂, hU_sub, hU₁_open.inter hU₂_open, ⟨hvU₁, hvU₂⟩⟩

/-- **Full-dimensionality of vertex normal cones.** At any exposed vertex `{x}` of a Newton
polyhedron `Γ(B)`, the linear span of `dualConeOfPoint Γ x` has dimension `n`. -/
theorem vertexNormalCone_fullDimensional {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {x : Fin n → ℝ}
    (hx : IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B)) {x}) :
    Module.finrank ℝ
        (Submodule.span ℝ
          (dualConeOfPoint (realNewtonPolyhedron n (natToRealVec '' B)) x : Set (Fin n → ℝ))) =
      n := by
  have hdim := exposedFace_dim_add_dualCone_dim hB hx
  have hdiff : {w : Fin n → ℝ | ∃ a ∈ ({x} : Set (Fin n → ℝ)),
      ∃ b ∈ ({x} : Set (Fin n → ℝ)), w = b - a} = {0} := by
    ext w
    simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨by rintro ⟨a, ha, b, hb, rfl⟩; rw [ha, hb, sub_self],
      fun h ↦ ⟨x, rfl, x, rfl, by simp [h]⟩⟩
  rw [hdiff, Submodule.span_zero_singleton, finrank_bot, zero_add,
    newtonDualCone_singleton] at hdim
  exact hdim

/-- At any exposed vertex `{x}` of a Newton polyhedron `Γ(B)`, the linear span of
`dualConeOfPoint Γ x` is the entire ambient space `⊤`. -/
theorem vertexNormalCone_span_eq_top {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {x : Fin n → ℝ}
    (hx : IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B)) {x}) :
    Submodule.span ℝ
        (dualConeOfPoint (realNewtonPolyhedron n (natToRealVec '' B)) x : Set (Fin n → ℝ)) =
      ⊤ :=
  Submodule.eq_top_of_finrank_eq
    ((vertexNormalCone_fullDimensional hB hx).trans (Module.finrank_fin_fun ℝ).symm)

end OrthogonalityAndDimension

/-! ### 4. Affine cone orbit dimension, codimension, and Newton face dimension bridge -/

section OrbitCodimension

/-- **Orbit dimension plus face span dimension equals lattice rank.** For any regular cone `σ` of
an integral lattice `i : N →+ V`, extending basis `b : Module.Basis (ToricRay σ ⊕ ι) ℤ N`, and
face `F : σ.Face`, the complex dimension of the orbit ambient model space plus the real span
dimension of `F` equals `Module.finrank ℤ N`. -/
theorem affineConeOrbit_dim_add_faceSpanDim {N V ι : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {σ : PointedCone ℝ V}
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    (b : Module.Basis (ToricRay σ ⊕ ι) ℤ N) (F : σ.Face) :
    Module.finrank ℂ
        (({ρ : ToricRay σ // ρ ∉ hσ.faceOrderIso hi F} → ℂ) × (ι → ℂ)) +
      Module.finrank ℝ (Submodule.span ℝ (F.toPointedCone : Set V)) =
      Module.finrank ℤ N := by
  classical
  have _ : Module.Finite ℤ N := hi.finite
  have _ : Finite (ToricRay σ ⊕ ι) := Module.Finite.finite_basis b
  have _ : Finite (ToricRay σ) := Finite.sum_left ι
  have _ : Finite ι := Finite.sum_right (ToricRay σ)
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  let _ : Fintype ι := Fintype.ofFinite ι
  have hface : Module.finrank ℝ (Submodule.span ℝ (F.toPointedCone : Set V)) =
      Fintype.card {ρ : ToricRay σ // ρ ∈ hσ.faceOrderIso hi F} := by
    rw [hσ.finrank_span_face_eq_card_rays hi F, Nat.card_eq_fintype_card]
  have horb : Module.finrank ℂ
      (({ρ : ToricRay σ // ρ ∉ hσ.faceOrderIso hi F} → ℂ) × (ι → ℂ)) =
      Fintype.card {ρ : ToricRay σ // ρ ∉ hσ.faceOrderIso hi F} + Fintype.card ι := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi]
  have hN : Module.finrank ℤ N = Fintype.card (ToricRay σ) + Fintype.card ι := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_sum]
  have hcomp : Fintype.card {ρ : ToricRay σ // ρ ∉ hσ.faceOrderIso hi F} +
      Fintype.card {ρ : ToricRay σ // ρ ∈ hσ.faceOrderIso hi F} = Fintype.card (ToricRay σ) := by
    rw [add_comm, Fintype.card_subtype_compl]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
  rw [horb, hface, hN]
  omega

/-- **Affine cone orbit codimension equals face span dimension.** For a regular cone `σ`, the
complex codimension of the orbit of `F : σ.Face` in the ambient toric chart equals the real
dimension of the linear span of `F`. -/
theorem affineConeOrbit_codim_eq_coneSpanDim {N V ι : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {σ : PointedCone ℝ V}
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    (b : Module.Basis (ToricRay σ ⊕ ι) ℤ N) (F : σ.Face) :
    Module.finrank ℤ N -
        Module.finrank ℂ
          (({ρ : ToricRay σ // ρ ∉ hσ.faceOrderIso hi F} → ℂ) × (ι → ℂ)) =
      Module.finrank ℝ (Submodule.span ℝ (F.toPointedCone : Set V)) := by
  have h := affineConeOrbit_dim_add_faceSpanDim hi hσ b F
  omega

/-- Explicit bridge connecting `affineConeOrbitHomeomorph` and `affineConeOrbitAmbient` to the
orbit codimension identity for a regular cone with extending basis `b`. -/
theorem affineConeOrbitAmbient_isOpenEmbedding_and_codim {N V ι : Type*} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} {σ : PointedCone ℝ V}
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    {b : Module.Basis (ToricRay σ ⊕ ι) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ)))
    (F : σ.Face) {s : ℕ} (g : AddGeneratingFamily (dualSemigroup hi σ) s) :
    let _ := affinePointTopology g
    IsOpenEmbedding (affineConeOrbitAmbient hi hσ hb F) ∧
      Nonempty ((affineConeOrbit hi F) ≃ₜ
        (({ρ : ToricRay σ // ρ ∉ hσ.faceOrderIso hi F} → {z : ℂ // z ≠ 0}) × (ι → ℂˣ))) ∧
      Module.finrank ℤ N -
          Module.finrank ℂ
            (({ρ : ToricRay σ // ρ ∉ hσ.faceOrderIso hi F} → ℂ) × (ι → ℂ)) =
        Module.finrank ℝ (Submodule.span ℝ (F.toPointedCone : Set V)) :=
  ⟨isOpenEmbedding_affineConeOrbitAmbient hi hσ hb F g,
    ⟨affineConeOrbitHomeomorph hi hσ hb F g⟩,
    affineConeOrbit_codim_eq_coneSpanDim hi hσ b F⟩

/-- **Complex orbit dimension equals real Newton face dimension.** When
`σ ∈ (newtonDualFan hB).cones` is regular and `F : σ.Face`, the complex dimension of the orbit
model space attached to `F` equals the real dimension of `exposedFaceOfCone Γ F`. -/
theorem affineConeOrbit_dim_eq_newtonFace_dim {n : ℕ} {ι : Type*} {B : Set (Fin n → ℕ)}
    (hB : B.Nonempty) {σ : PointedCone ℝ (Fin n → ℝ)}
    (hσ_mem : σ ∈ (newtonDualFan hB).cones)
    (hσ : IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin n)) σ)
    (b : Module.Basis (ToricRay σ ⊕ ι) ℤ (Fin n → ℤ)) (F : σ.Face) :
    Module.finrank ℂ
        (({ρ : ToricRay σ // ρ ∉ hσ.faceOrderIso (isIntegralLattice_intCast n) F} → ℂ) ×
          (ι → ℂ)) =
      Module.finrank ℝ
        (Submodule.span ℝ
          {w : Fin n → ℝ |
            ∃ x ∈ exposedFaceOfCone (realNewtonPolyhedron n (natToRealVec '' B)) F.toPointedCone,
            ∃ y ∈ exposedFaceOfCone (realNewtonPolyhedron n (natToRealVec '' B)) F.toPointedCone,
              w = y - x}) := by
  have hF_mem : F.toPointedCone ∈ (newtonDualFan hB).cones :=
    (newtonDualFan hB).mem_of_isFaceOf hσ_mem F.isFaceOf
  have hE_exp := isExposedFace_exposedFaceOfCone hB hF_mem
  have hdual_eq := newtonDualCone_exposedFaceOfCone hB hF_mem
  have hdim_newton := exposedFace_dim_add_dualCone_dim hB hE_exp
  rw [hdual_eq] at hdim_newton
  have hdim_orb := affineConeOrbit_dim_add_faceSpanDim (isIntegralLattice_intCast n) hσ b F
  have hrank : Module.finrank ℤ (Fin n → ℤ) = n := Module.finrank_fin_fun ℤ
  rw [hrank] at hdim_orb
  omega

end OrbitCodimension

/-! ### 5. Newton dual fan and affine cone orbit stratification -/

section ConeOrbitStratification

/-- Order isomorphism identifying exposed faces of `Γ(B)` containing `exposedFaceOfCone Γ σ`
(ordered by reverse inclusion) with faces `F : σ.Face` of a cone `σ ∈ (newtonDualFan hB).cones`. -/
def newtonFaceToConeFace {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {σ : PointedCone ℝ (Fin n → ℝ)} (hσ_mem : σ ∈ (newtonDualFan hB).cones) :
    {E : Set (Fin n → ℝ) //
        IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B)) E ∧
          exposedFaceOfCone (realNewtonPolyhedron n (natToRealVec '' B)) σ ⊆ E}ᵒᵈ ≃o
      σ.Face where
  toFun E :=
    let Γ := realNewtonPolyhedron n (natToRealVec '' B)
    let τ := newtonDualCone Γ (OrderDual.ofDual E).1
    have hτ_mem : τ ∈ (newtonDualFan hB).cones :=
      newtonDualCone_mem_newtonDualFan_cones hB (OrderDual.ofDual E).2.1.nonempty
        (OrderDual.ofDual E).2.1.subset
    have hτ_le : τ ≤ σ := by
      have h := newtonDualCone_antitone Γ (OrderDual.ofDual E).2.2
      rwa [newtonDualCone_exposedFaceOfCone hB hσ_mem] at h
    have hface : τ.IsFaceOf σ := (newtonDualFan hB).isFaceOf_of_le hσ_mem hτ_mem hτ_le
    ⟨τ, hface⟩
  invFun F :=
    let Γ := realNewtonPolyhedron n (natToRealVec '' B)
    have hF_mem : F.toPointedCone ∈ (newtonDualFan hB).cones :=
      (newtonDualFan hB).mem_of_isFaceOf hσ_mem F.isFaceOf
    OrderDual.toDual
      ⟨exposedFaceOfCone Γ F.toPointedCone,
        isExposedFace_exposedFaceOfCone hB hF_mem,
        exposedFaceOfCone_antitone Γ F.isFaceOf.le⟩
  left_inv E := by
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    exact exposedFaceOfCone_newtonDualCone (OrderDual.ofDual E).2.1
  right_inv F := by
    have hF_mem : F.toPointedCone ∈ (newtonDualFan hB).cones :=
      (newtonDualFan hB).mem_of_isFaceOf hσ_mem F.isFaceOf
    have hcone := newtonDualCone_exposedFaceOfCone hB hF_mem
    ext v
    change v ∈ newtonDualCone _ (exposedFaceOfCone _ F.toPointedCone) ↔ v ∈ F.toPointedCone
    rw [hcone]
  map_rel_iff' {E₁ E₂} := by
    change newtonDualCone _ (OrderDual.ofDual E₁).1 ≤ newtonDualCone _ (OrderDual.ofDual E₂).1 ↔
      (OrderDual.ofDual E₂).1 ⊆ (OrderDual.ofDual E₁).1
    exact (exposedFace_orderReversing_dualCone (OrderDual.ofDual E₂).2.1
      (OrderDual.ofDual E₁).2.1).symm

/-- The underlying pointed cone of `newtonFaceToConeFace hB hσ_mem E` is `newtonDualCone Γ E`. -/
@[simp]
theorem newtonFaceToConeFace_apply_toPointedCone {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {σ : PointedCone ℝ (Fin n → ℝ)} (hσ_mem : σ ∈ (newtonDualFan hB).cones)
    (E : {E : Set (Fin n → ℝ) //
      IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B)) E ∧
        exposedFaceOfCone (realNewtonPolyhedron n (natToRealVec '' B)) σ ⊆ E}ᵒᵈ) :
    (newtonFaceToConeFace hB hσ_mem E).toPointedCone =
      newtonDualCone (realNewtonPolyhedron n (natToRealVec '' B)) (OrderDual.ofDual E).1 := (rfl)

/-- The exposed face attached to `F : σ.Face` by `(newtonFaceToConeFace hB hσ_mem).symm` is
`exposedFaceOfCone Γ F.toPointedCone`. -/
@[simp]
theorem newtonFaceToConeFace_symm_apply {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {σ : PointedCone ℝ (Fin n → ℝ)} (hσ_mem : σ ∈ (newtonDualFan hB).cones) (F : σ.Face) :
    (OrderDual.ofDual ((newtonFaceToConeFace hB hσ_mem).symm F)).1 =
      exposedFaceOfCone (realNewtonPolyhedron n (natToRealVec '' B)) F.toPointedCone := (rfl)

/-- **Newton dual fan – cone orbit stratification.** For a regular cone `σ` of `newtonDualFan hB`,
indexing the torus orbits of the affine chart by exposed faces `E` of `Γ(B)` containing
`exposedFaceOfCone Γ σ` via `newtonFaceToConeFace` yields a pairwise disjoint cover by nonempty
`ComplexTorus`-orbits whose closure order matches exposed-face inclusion (`O(E₁) ⊆ closure O(E₂)`
iff `E₁ ⊆ E₂`). -/
theorem newtonDualFan_coneOrbit_stratification {n s : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {σ : PointedCone ℝ (Fin n → ℝ)} (hσ_mem : σ ∈ (newtonDualFan hB).cones)
    (hσ : IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin n)) σ)
    (g : AddGeneratingFamily (dualSemigroup (isIntegralLattice_intCast n) σ) s) :
    let _ := affinePointTopology g
    let O : {E : Set (Fin n → ℝ) //
          IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B)) E ∧
            exposedFaceOfCone (realNewtonPolyhedron n (natToRealVec '' B)) σ ⊆ E} →
        Set (AffineSemigroupComplexPoint (dualSemigroup (isIntegralLattice_intCast n) σ)) :=
      fun E ↦ affineConeOrbit (isIntegralLattice_intCast n)
        (newtonFaceToConeFace hB hσ_mem (OrderDual.toDual E))
    (∀ E, (O E).Nonempty ∧
      O E = MulAction.orbit (ComplexTorus (Fin n → ℤ))
        (distinguishedPoint (isIntegralLattice_intCast n)
          (newtonFaceToConeFace hB hσ_mem (OrderDual.toDual E)))) ∧
    (⋃ E, O E) = Set.univ ∧
    Pairwise (Disjoint on O) ∧
    (∀ E₁ E₂, O E₁ ⊆ closure (O E₂) ↔ E₁.1 ⊆ E₂.1) := by
  let _ := affinePointTopology g
  let hi := isIntegralLattice_intCast n
  let Φ := newtonFaceToConeFace hB hσ_mem
  refine ⟨fun E ↦ ⟨nonempty_affineConeOrbit hi (Φ (OrderDual.toDual E)),
      affineConeOrbit_eq_orbit hi hσ (Φ (OrderDual.toDual E))⟩,
    ?_, ?_, ?_⟩
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨F, hxF, -⟩ := existsUnique_face_mem_affineConeOrbit hi hσ x
    refine ⟨OrderDual.ofDual (Φ.symm F), ?_⟩
    simpa [Φ] using hxF
  · intro E₁ E₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have hFeq : Φ (OrderDual.toDual E₁) = Φ (OrderDual.toDual E₂) :=
      (existsUnique_face_mem_affineConeOrbit hi hσ x).unique hx₁ hx₂
    exact hne (OrderDual.toDual.injective (Φ.injective hFeq))
  · intro E₁ E₂
    have hcl := affineConeOrbit_subset_closure_iff hi hσ
      (Φ (OrderDual.toDual E₂)) (Φ (OrderDual.toDual E₁)) g
    dsimp only at hcl
    rw [hcl, Φ.le_iff_le]
    rfl

end ConeOrbitStratification

/-! ### 6. Concrete non-vacuity witnesses -/

section Witnesses

/-- Strict superadditivity witness on `trinomialWitnessSet`:
`dualSupportMin (1, 0) + dualSupportMin (0, 1) = 0 + 0 < 2 = dualSupportMin (1, 1)`. -/
theorem dualSupportMin_trinomialWitness_strict_superadd :
    ∃ (hv : (![1, 0] : Fin 2 → ℝ) ∈ orthant 2) (hw : (![0, 1] : Fin 2 → ℝ) ∈ orthant 2),
      dualSupportMin trinomialWitnessSet_nonempty hv = 0 ∧
      dualSupportMin trinomialWitnessSet_nonempty hw = 0 ∧
      dualSupportMin trinomialWitnessSet_nonempty (add_mem_orthant hv hw) = 2 ∧
      dualSupportMin trinomialWitnessSet_nonempty hv +
        dualSupportMin trinomialWitnessSet_nonempty hw <
        dualSupportMin trinomialWitnessSet_nonempty (add_mem_orthant hv hw) := by
  have hv : (![1, 0] : Fin 2 → ℝ) ∈ orthant 2 :=
    mem_orthant.2 fun j ↦ by fin_cases j <;> norm_num
  have hw : (![0, 1] : Fin 2 → ℝ) ∈ orthant 2 :=
    mem_orthant.2 fun j ↦ by fin_cases j <;> norm_num
  have hmin_v : dualSupportMin trinomialWitnessSet_nonempty hv = 0 := by
    refine le_antisymm ?_ (dualSupportMin_nonneg trinomialWitnessSet_nonempty hv)
    have h03 : (![0, 3] : Fin 2 → ℝ) ∈
        realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet) :=
      (mem_realNewtonPolyhedron_trinomialWitness_iff (x := ![0, 3])).2 (by norm_num)
    have hle := le_dotProduct_of_mem trinomialWitnessSet_nonempty hv h03
    norm_num [dotProduct, Fin.sum_univ_two] at hle
    exact hle
  have hmin_w : dualSupportMin trinomialWitnessSet_nonempty hw = 0 := by
    refine le_antisymm ?_ (dualSupportMin_nonneg trinomialWitnessSet_nonempty hw)
    have h30 : (![3, 0] : Fin 2 → ℝ) ∈
        realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet) :=
      (mem_realNewtonPolyhedron_trinomialWitness_iff (x := ![3, 0])).2 (by norm_num)
    have hle := le_dotProduct_of_mem trinomialWitnessSet_nonempty hw h30
    norm_num [dotProduct, Fin.sum_univ_two] at hle
    exact hle
  have hsum_eq : (![1, 0] : Fin 2 → ℝ) + ![0, 1] = ![1, 1] := by
    ext i; fin_cases i <;> norm_num
  have hmin_sum : dualSupportMin trinomialWitnessSet_nonempty (add_mem_orthant hv hw) = 2 := by
    have h11 : (![1, 1] : Fin 2 → ℝ) ∈ orthant 2 :=
      mem_orthant.2 fun j ↦ by fin_cases j <;> norm_num
    simpa [hsum_eq] using dualSupportMin_trinomialWitness_11 h11
  exact ⟨hv, hw, hmin_v, hmin_w, hmin_sum, by linarith⟩

/-- Full-dimensional vertex normal cone and interior exposing vector witness at `(1, 1)` on
`trinomialWitnessSet`. -/
theorem vertexNormalCone_fullDimensional_trinomialWitness_11 :
    Module.finrank ℝ
        (Submodule.span ℝ
          (dualConeOfPoint (realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet)) ![1, 1] :
            Set (Fin 2 → ℝ))) = 2 ∧
      (![1, 1] : Fin 2 → ℝ) ∈
        interior
          (dualConeOfPoint (realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet)) ![1, 1] :
            Set (Fin 2 → ℝ)) := by
  have hv : (![1, 1] : Fin 2 → ℝ) ∈ orthant 2 :=
    mem_orthant.2 fun j ↦ by fin_cases j <;> norm_num
  have hexp : IsExposedFace (realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet))
      {![1, 1]} := by
    rw [← newtonFaceOfVector_trinomialWitness_11]
    exact isExposedFace_newtonFaceOfVector trinomialWitnessSet_nonempty hv
  exact ⟨vertexNormalCone_fullDimensional trinomialWitnessSet_nonempty hexp,
    (vertexNormalCone_mem_interior hv newtonFaceOfVector_trinomialWitness_11).2⟩

/-- Order-reversing face-cone witness on `trinomialWitnessSet`:
`{(1, 1)} ⊆ [(3, 0), (1, 1)]` reverses to `newtonDualCone Γ [(3, 0), (1, 1)] ≤
  dualConeOfPoint Γ (1, 1)`. -/
theorem exposedFace_orderReversing_trinomialWitness_11_12 :
    ({![1, 1]} : Set (Fin 2 → ℝ)) ⊆ segment ℝ ![3, 0] ![1, 1] ∧
      newtonDualCone (realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet))
        (segment ℝ ![3, 0] ![1, 1]) ≤
      newtonDualCone (realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet)) {![1, 1]} := by
  have h11 : (![1, 1] : Fin 2 → ℝ) ∈ orthant 2 :=
    mem_orthant.2 fun j ↦ by fin_cases j <;> norm_num
  have h12 : (![1, 2] : Fin 2 → ℝ) ∈ orthant 2 :=
    mem_orthant.2 fun j ↦ by fin_cases j <;> norm_num
  have hF₁ : IsExposedFace (realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet))
      {![1, 1]} := by
    rw [← newtonFaceOfVector_trinomialWitness_11]
    exact isExposedFace_newtonFaceOfVector trinomialWitnessSet_nonempty h11
  have hF₂ : IsExposedFace (realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet))
      (segment ℝ ![3, 0] ![1, 1]) := by
    rw [← newtonFaceOfVector_trinomialWitness_12]
    exact isExposedFace_newtonFaceOfVector trinomialWitnessSet_nonempty h12
  have hsub : ({![1, 1]} : Set (Fin 2 → ℝ)) ⊆ segment ℝ ![3, 0] ![1, 1] :=
    singleton_subset_iff.2 (right_mem_segment ℝ ![3, 0] ![1, 1])
  exact ⟨hsub, (exposedFace_orderReversing_dualCone hF₁ hF₂).1 hsub⟩

/-- Concrete regular 2D orthant witness (`B = {![0, 0]}`): the dual cone at the origin is a regular
cone of `newtonDualFan hB` admitting an extending basis and generating family that instantiate
`affineConeOrbit_codim_eq_coneSpanDim`, `affineConeOrbit_dim_eq_newtonFace_dim`, and
`newtonDualFan_coneOrbit_stratification`. -/
theorem orthantWitness_affineConeOrbit_codim_and_stratification :
    let B : Set (Fin 2 → ℕ) := {![0, 0]}
    have hB : B.Nonempty := singleton_nonempty _
    let Γ := realNewtonPolyhedron 2 (natToRealVec '' B)
    let σ := dualConeOfPoint Γ ![0, 0]
    ∃ (hσ_mem : σ ∈ (newtonDualFan hB).cones)
      (hσ : IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin 2)) σ)
      (l : ℕ) (b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ (Fin 2 → ℤ))
      (hb : ∀ ρ, IsPrimitiveGenerator ((Int.castAddHom ℝ).compLeft (Fin 2)) ρ (b (Sum.inl ρ)))
      (s : ℕ) (g : AddGeneratingFamily (dualSemigroup (isIntegralLattice_intCast 2) σ) s),
      (let _ := affinePointTopology g
        ∀ F : σ.Face,
          IsOpenEmbedding (affineConeOrbitAmbient (isIntegralLattice_intCast 2) hσ hb F) ∧
          Module.finrank ℤ (Fin 2 → ℤ) -
            Module.finrank ℂ
              (({ρ : ToricRay σ // ρ ∉ hσ.faceOrderIso (isIntegralLattice_intCast 2) F} → ℂ) ×
                (Fin l → ℂ)) =
            Module.finrank ℝ (Submodule.span ℝ (F.toPointedCone : Set (Fin 2 → ℝ)))) ∧
      (let _ := affinePointTopology g
        let O : {E : Set (Fin 2 → ℝ) // IsExposedFace Γ E ∧ exposedFaceOfCone Γ σ ⊆ E} →
            Set (AffineSemigroupComplexPoint (dualSemigroup (isIntegralLattice_intCast 2) σ)) :=
          fun E ↦ affineConeOrbit (isIntegralLattice_intCast 2)
            (newtonFaceToConeFace hB hσ_mem (OrderDual.toDual E))
        (⋃ E, O E) = Set.univ ∧ Pairwise (Disjoint on O) ∧
          (∀ E₁ E₂, O E₁ ⊆ closure (O E₂) ↔ E₁.1 ⊆ E₂.1)) := by
  intro B hB Γ σ
  -- Step 1: identify `Γ` and `σ = dualConeOfPoint Γ ![0, 0]` with `orthant 2`.
  have hzero_vec : natToRealVec (![0, 0] : Fin 2 → ℕ) = (0 : Fin 2 → ℝ) := by
    ext j; fin_cases j <;> simp [natToRealVec_apply]
  have h00_eq : (![0, 0] : Fin 2 → ℝ) = 0 := by ext j; fin_cases j <;> rfl
  have hΓ_eq : Γ = orthant 2 := by
    change realNewtonPolyhedron 2 (natToRealVec '' {![0, 0]}) = orthant 2
    rw [image_singleton, hzero_vec, realNewtonPolyhedron_eq_convexHull_add_orthant,
      convexHull_singleton, singleton_add]
    simp only [zero_add, image_id']
  have h0Γ : (![0, 0] : Fin 2 → ℝ) ∈ Γ := by
    rw [hΓ_eq, h00_eq]; exact zero_mem_orthant 2
  have hσ_mem : σ ∈ (newtonDualFan hB).cones :=
    (mem_newtonDualFan_cones hB).2 ⟨![0, 0], h0Γ, rfl⟩
  -- Step 2: recognize `σ` as the cone generated by the standard basis of `ℤ²`, hence regular.
  have hσ_eq : σ = PointedCone.hull ℝ
      (((Int.castAddHom ℝ).compLeft (Fin 2)) '' (Pi.basisFun ℤ (Fin 2) '' Set.univ)) := by
    have hbasis : ((Int.castAddHom ℝ).compLeft (Fin 2)) ''
        (Pi.basisFun ℤ (Fin 2) '' Set.univ) =
        Set.range (fun j : Fin 2 ↦ Pi.single j (1 : ℝ)) := by
      ext v
      simp only [image_univ, mem_image, mem_range]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        refine ⟨j, ?_⟩
        ext k; simp [Pi.basisFun_apply, Pi.single_apply, AddMonoidHom.compLeft_apply, apply_ite]
      · rintro ⟨j, rfl⟩
        refine ⟨Pi.basisFun ℤ (Fin 2) j, ⟨j, rfl⟩, ?_⟩
        ext k; simp [Pi.basisFun_apply, Pi.single_apply, AddMonoidHom.compLeft_apply, apply_ite]
    rw [hbasis]
    apply SetLike.coe_injective
    rw [← orthant_eq_hull_range_single]
    ext v
    change v ∈ dualConeOfPoint Γ ![0, 0] ↔ v ∈ orthant 2
    rw [mem_dualConeOfPoint, hΓ_eq, h00_eq]
    refine ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, fun y hy ↦ ?_⟩⟩
    rw [dotProduct_zero]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (mem_orthant.1 hv j) (mem_orthant.1 hy j)
  have hσ_reg : IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin 2)) σ := by
    rw [hσ_eq]
    exact isRegularCone_hull_image_basis (isIntegralLattice_intCast 2)
      (Pi.basisFun ℤ (Fin 2)) Set.univ
  -- Step 3: extract extending basis and generating family and instantiate orbit stratification.
  obtain ⟨l, b, hb⟩ := hσ_reg.exists_basis_sum
  have _ : AddMonoid.FG (dualSemigroup (isIntegralLattice_intCast 2) σ) :=
    hσ_reg.toIsToricCone.fg_dualSemigroup (isIntegralLattice_intCast 2)
  obtain ⟨s, ⟨g⟩⟩ := exists_addGeneratingFamily (dualSemigroup (isIntegralLattice_intCast 2) σ)
  have hstrat := newtonDualFan_coneOrbit_stratification hB hσ_mem hσ_reg g
  exact ⟨hσ_mem, hσ_reg, l, b, hb, s, g,
    fun F ↦ ⟨isOpenEmbedding_affineConeOrbitAmbient (isIntegralLattice_intCast 2) hσ_reg hb F g,
      affineConeOrbit_codim_eq_coneSpanDim (isIntegralLattice_intCast 2) hσ_reg b F⟩,
    hstrat.2.1, hstrat.2.2.1, hstrat.2.2.2⟩

end Witnesses

end PaperLib.Geometry.ToricNewtonFanInterop
