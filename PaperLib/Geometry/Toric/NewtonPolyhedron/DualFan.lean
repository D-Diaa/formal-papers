module

public import PaperLib.Geometry.Toric.NewtonPolyhedron.Basic
public import Mathlib.Analysis.Convex.Exposed
public import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Dual Fans, Support Minima, and Face Correspondence for Newton Polyhedra

Inward normal cones, the dual fan supported on the positive orthant as a subdivision of the
standard affine-space fan, support minima, exposed and polyhedron faces, common minimizing loci
along vectors in a dual cone, and the planar trinomial witness for Newton polyhedra, proved under
standard Lean axioms:

- **Inward normal cones and dual fan**: `dualConeOfPoint`, `dualConeOfPoint_eq_activeNormalCone`,
  `newtonDualFan hB`, `support_newtonDualFan`, `not_isComplete_newtonDualFan`, and
  `newtonDualFan_isSubdivision_affineSpace`.
- **Support minima and minimizing faces**: `dualSupportMin`, `dualSupportMin_eq_iInf`,
  `le_dotProduct_of_mem`, `exists_mem_eq_dualSupportMin`, `newtonFaceOfVector`, `IsExposedFace`,
  `IsPolyhedronFace`, `isPolyhedronFace_iff_isExposedFace`, `newtonDualCone`,
  `mem_newtonDualFan_cones_iff_exists_isExposedFace`, `newtonFaceOfVector_newtonDualCone_eq`, and
  common minimizing face intersections `setOf_forall_mem_newtonFaceOfVector_eq`.
- **Planar trinomial witness**: explicit facets, vertex normal cones, minimizing faces, and
  non-completeness for `B = {(3, 0), (1, 1), (0, 3)}`.

## Main declarations

- `NewtonPolyhedron.dualConeOfPoint`, `NewtonPolyhedron.dualConeOfPoint_eq_activeNormalCone`,
  `NewtonPolyhedron.newtonDualFan`, `NewtonPolyhedron.support_newtonDualFan`,
  `NewtonPolyhedron.not_isComplete_newtonDualFan`,
  `NewtonPolyhedron.newtonDualFan_isSubdivision_affineSpace`.
- `NewtonPolyhedron.dualSupportMin`, `NewtonPolyhedron.dualSupportMin_eq_iInf`,
  `NewtonPolyhedron.le_dotProduct_of_mem`, `NewtonPolyhedron.exists_mem_eq_dualSupportMin`,
  `NewtonPolyhedron.newtonFaceOfVector`, `NewtonPolyhedron.IsExposedFace`,
  `NewtonPolyhedron.IsPolyhedronFace`, `NewtonPolyhedron.isPolyhedronFace_iff_isExposedFace`,
  `NewtonPolyhedron.newtonDualCone`,
  `NewtonPolyhedron.mem_newtonDualFan_cones_iff_exists_isExposedFace`,
  `NewtonPolyhedron.newtonFaceOfVector_newtonDualCone_eq`,
  `NewtonPolyhedron.setOf_forall_mem_newtonFaceOfVector_eq`,
  `NewtonPolyhedron.isExposedFace_setOf_forall_mem_newtonFaceOfVector`,
  `NewtonPolyhedron.isPolyhedronFace_setOf_forall_mem_newtonFaceOfVector`,
  `NewtonPolyhedron.setOf_forall_mem_newtonFaceOfVector_univ_eq`.
- `NewtonPolyhedron.trinomialWitnessSet`,
  `NewtonPolyhedron.mem_realNewtonPolyhedron_trinomialWitness_iff`,
  `NewtonPolyhedron.dualConeOfPoint_trinomialWitness_30`,
  `NewtonPolyhedron.dualConeOfPoint_trinomialWitness_11`,
  `NewtonPolyhedron.dualConeOfPoint_trinomialWitness_03`,
  `NewtonPolyhedron.dualSupportMin_trinomialWitness_11`,
  `NewtonPolyhedron.newtonFaceOfVector_trinomialWitness_11`,
  `NewtonPolyhedron.newtonFaceOfVector_trinomialWitness_12`,
  `NewtonPolyhedron.not_isComplete_newtonDualFan_trinomialWitness`.
-/

public section

noncomputable section

open Set Pointwise
open scoped Matrix

namespace NewtonPolyhedron

open TauCeti TauCeti.Toric

/-! ### 4. Inward normal cones, support minima, exposed faces, and the dual fan -/

section DualFan

private lemma nonneg_smul_real (r : Nonneg ℝ) (a : ℝ) : r • a = (r : ℝ) * a := rfl

/-- The inward normal cone at `x : Fin n → ℝ` relative to `P : Set (Fin n → ℝ)`. -/
def dualConeOfPoint {n : ℕ} (P : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    PointedCone ℝ (Fin n → ℝ) where
  carrier := {v ∈ orthant n | ∀ y ∈ P, v ⬝ᵥ x ≤ v ⬝ᵥ y}
  zero_mem' := ⟨zero_mem_orthant n, fun _ _ ↦ by simp⟩
  add_mem' hv hw := ⟨add_mem_orthant hv.1 hw.1, fun y hy ↦ by
    simpa only [add_dotProduct] using add_le_add (hv.2 y hy) (hw.2 y hy)⟩
  smul_mem' r _ hv := ⟨smul_mem_orthant r.2 hv.1, fun y hy ↦ by
    simp only [smul_dotProduct, nonneg_smul_real]
    exact mul_le_mul_of_nonneg_left (hv.2 y hy) r.2⟩

/-- Unfolding equation for `dualConeOfPoint` as a subset of `Fin n → ℝ`. -/
theorem dualConeOfPoint_def {n : ℕ} (P : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    (dualConeOfPoint P x : Set (Fin n → ℝ)) = {v ∈ orthant n | ∀ y ∈ P, v ⬝ᵥ x ≤ v ⬝ᵥ y} :=
  (rfl)

/-- Membership criterion for `dualConeOfPoint`. -/
@[simp, grind =]
theorem mem_dualConeOfPoint {n : ℕ} {P : Set (Fin n → ℝ)} {x v : Fin n → ℝ} :
    v ∈ dualConeOfPoint P x ↔ v ∈ orthant n ∧ ∀ y ∈ P, v ⬝ᵥ x ≤ v ⬝ᵥ y := Iff.rfl

/-- For an orthant-closed set `P` and `x ∈ P`, minimizing `v ⬝ᵥ ·` over `P` at `x` forces
`v ∈ orthant n`. -/
theorem mem_dualConeOfPoint_iff_forall_le {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : P + orthant n ⊆ P) {x : Fin n → ℝ} (hx : x ∈ P) {v : Fin n → ℝ} :
    v ∈ dualConeOfPoint P x ↔ ∀ y ∈ P, v ⬝ᵥ x ≤ v ⬝ᵥ y := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨mem_orthant.2 fun j ↦ ?_, h⟩⟩
  have he : Pi.single j (1 : ℝ) ∈ orthant n := mem_orthant.2 fun k ↦ by
    simp only [Pi.single_apply]; split_ifs <;> norm_num
  have hle := h _ (hP ⟨x, hx, Pi.single j 1, he, rfl⟩)
  have hdot : v ⬝ᵥ (x + Pi.single j 1) = v ⬝ᵥ x + v j := by simp [dotProduct_add, dotProduct_single]
  linarith

/-- Whenever `vecDualEquiv n` identifies an orthant-closed set `P` with `facetPolyhedron i u c`,
`dualConeOfPoint P x` equals `activeNormalCone i u c (vecDualEquiv n x)`. -/
theorem dualConeOfPoint_eq_activeNormalCone {n : ℕ} {ι : Type*} [Finite ι]
    {u : ι → Fin n → ℤ} {c : ι → ℝ} {P : Set (Fin n → ℝ)} (hP : P + orthant n ⊆ P)
    (hfacet : (vecDualEquiv n) '' P =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n)) u c)
    {x : Fin n → ℝ} (hx : x ∈ P) :
    dualConeOfPoint P x =
      activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin n)) u c (vecDualEquiv n x) := by
  ext v
  have hxv : vecDualEquiv n x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n)) u c :=
    hfacet ▸ mem_image_of_mem _ hx
  rw [mem_dualConeOfPoint_iff_forall_le hP hx, mem_activeNormalCone_iff_forall_le hxv]
  refine ⟨fun h y' hy' ↦ ?_, fun h y hyP ↦ ?_⟩
  · rw [← hfacet] at hy'; obtain ⟨y, hyP, rfl⟩ := hy'
    simpa only [vecDualEquiv_apply] using h y hyP
  · simpa only [vecDualEquiv_apply] using h (vecDualEquiv n y) (hfacet ▸ mem_image_of_mem _ hyP)

/-- The inward normal cone at the midpoint `(1 / 2) • x₁ + (1 / 2) • x₂` is the intersection
of the inward normal cones at `x₁` and `x₂`. -/
theorem dualConeOfPoint_midpoint {n : ℕ} {P : Set (Fin n → ℝ)} {x₁ x₂ : Fin n → ℝ}
    (hx₁ : x₁ ∈ P) (hx₂ : x₂ ∈ P) :
    dualConeOfPoint P ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) =
      dualConeOfPoint P x₁ ⊓ dualConeOfPoint P x₂ := by
  ext v; simp only [mem_dualConeOfPoint, Submodule.mem_inf, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  refine ⟨fun ⟨hv, hmin⟩ ↦ ?_, fun ⟨⟨hv, h1⟩, ⟨_, h2⟩⟩ ↦
    ⟨hv, fun y hy ↦ by linarith [h1 y hy, h2 y hy]⟩⟩
  have h1 := hmin x₁ hx₁; have h2 := hmin x₂ hx₂
  exact ⟨⟨hv, fun y hy ↦ by linarith [hmin y hy]⟩, ⟨hv, fun y hy ↦ by linarith [hmin y hy]⟩⟩

/-- The **dual fan** of a nonempty Newton polyhedron
`Γ = realNewtonPolyhedron n (natToRealVec '' B)`. -/
def newtonDualFan {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty) :
    Fan ((Int.castAddHom ℝ).compLeft (Fin n)) :=
  let hspec := exists_facetPolyhedron_eq_realNewtonPolyhedron hB
  let u := hspec.choose_spec.choose_spec.choose
  let c := hspec.choose_spec.choose_spec.choose_spec.choose
  let hdata := hspec.choose_spec.choose_spec.choose_spec.choose_spec
  let _ : Finite hspec.choose := hspec.choose_spec.choose
  let i := (Int.castAddHom ℝ).compLeft (Fin n)
  let Γ := realNewtonPolyhedron n (natToRealVec '' B)
  have hP : Γ + orthant n ⊆ Γ := (realNewtonPolyhedron_add_orthant n _).le
  have hfacet : (vecDualEquiv n) '' Γ = facetPolyhedron i u c := hdata.2.2.1
  have himg : dualConeOfPoint Γ '' Γ = activeNormalCone i u c '' facetPolyhedron i u c := by
    rw [← hfacet, image_image]; ext σ; simp only [mem_image]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h ▸ (dualConeOfPoint_eq_activeNormalCone hP hfacet hx).symm⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h ▸ dualConeOfPoint_eq_activeNormalCone hP hfacet hx⟩⟩
  have hint : ∃ y₀ ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c y₀ = ∅ := by
    obtain ⟨x₀, hx₀, hx₀s⟩ := hdata.2.2.2.2
    refine ⟨vecDualEquiv n x₀, hfacet ▸ mem_image_of_mem _ hx₀, ?_⟩
    ext k; simp only [mem_empty_iff_false, iff_false, mem_activeSet, facetPairing_apply]
    rw [vecDualEquiv_apply_intCast]; exact (hx₀s k).ne'
  { lattice := isIntegralLattice_intCast n
    cones := dualConeOfPoint Γ '' Γ
    finite_cones := by
      rw [himg]; have : Finite (Set hspec.choose) := inferInstance
      refine (Set.finite_range (facetNormalCone i u)).subset ?_; rintro _ ⟨y, -, rfl⟩
      exact ⟨activeSet (facetPairing i u) c y, (activeNormalCone_def i u c y).symm⟩
    isToricCone := by
      rw [himg]; rintro _ ⟨y, -, rfl⟩
      exact isToricCone_activeNormalCone_of_exists_activeSet_eq_empty hint y
    mem_of_isFaceOf := by
      rw [himg]; rintro _ τ ⟨y, hy, rfl⟩ hτ
      obtain ⟨z, hz, rfl⟩ := exists_mem_facetPolyhedron_activeNormalCone_eq_of_isFaceOf hy hτ
      exact ⟨z, hz, rfl⟩
    inf_isFaceOf_left := by
      rw [himg]; rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact isFaceOf_activeNormalCone_inf_left hy₁ hy₂ }

/-- Unfolding identity for the set of cones of `newtonDualFan hB`. -/
theorem newtonDualFan_cones {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty) :
    (newtonDualFan hB).cones = dualConeOfPoint (realNewtonPolyhedron n (natToRealVec '' B)) ''
      realNewtonPolyhedron n (natToRealVec '' B) := (rfl)

/-- A pointed cone belongs to `newtonDualFan hB` iff it is `dualConeOfPoint Γ x` for some
`x ∈ Γ`. -/
@[simp, grind =]
theorem mem_newtonDualFan_cones {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {σ : PointedCone ℝ (Fin n → ℝ)} :
    σ ∈ (newtonDualFan hB).cones ↔
      ∃ x ∈ realNewtonPolyhedron n (natToRealVec '' B),
        σ = dualConeOfPoint (realNewtonPolyhedron n (natToRealVec '' B)) x := by
  simp only [newtonDualFan_cones, mem_image, eq_comm]

/-- The **support minimum** `inf_{y ∈ Γ} ⟨v, y⟩` of `v ∈ orthant n` on `Γ`. -/
def dualSupportMin {n : ℕ} {B : Set (Fin n → ℕ)} (_hB : B.Nonempty) {v : Fin n → ℝ}
    (_hv : v ∈ orthant n) : ℝ :=
  sInf ((fun y ↦ v ⬝ᵥ y) '' realNewtonPolyhedron n (natToRealVec '' B))

/-- Unfolding equation for `dualSupportMin`. -/
theorem dualSupportMin_def {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty) {v : Fin n → ℝ}
    (hv : v ∈ orthant n) :
    dualSupportMin hB hv =
      sInf ((fun y ↦ v ⬝ᵥ y) '' realNewtonPolyhedron n (natToRealVec '' B)) := (rfl)

/-- `dualSupportMin hB hv` equals the subtype infimum `⨅ y : Γ, v ⬝ᵥ y`. -/
theorem dualSupportMin_eq_iInf {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty) {v : Fin n → ℝ}
    (hv : v ∈ orthant n) :
    dualSupportMin hB hv = ⨅ y : realNewtonPolyhedron n (natToRealVec '' B), v ⬝ᵥ y.1 := by
  rw [dualSupportMin_def, sInf_image']

private lemma bddBelow_dotProduct_image {n : ℕ} (B : Set (Fin n → ℕ)) {v : Fin n → ℝ}
    (hv : v ∈ orthant n) :
    BddBelow ((fun y ↦ v ⬝ᵥ y) '' realNewtonPolyhedron n (natToRealVec '' B)) := by
  refine ⟨0, ?_⟩; rintro _ ⟨y, hy, rfl⟩
  have hy_orth : y ∈ orthant n := realNewtonPolyhedron_subset_orthant
    (by rintro _ ⟨I, _, rfl⟩; exact natToRealVec_mem_orthant I) hy
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (mem_orthant.1 hv j) (mem_orthant.1 hy_orth j)

private lemma exists_min_natToRealVec_of_orthant {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {v : Fin n → ℝ} (hv : v ∈ orthant n) :
    ∃ I ∈ B, ∀ y ∈ realNewtonPolyhedron n (natToRealVec '' B), v ⬝ᵥ natToRealVec I ≤ v ⬝ᵥ y := by
  obtain ⟨B₀, hB₀sub, hNP⟩ := exists_finite_subset_realNewtonPolyhedron_eq B
  obtain ⟨I₀, hI₀B⟩ := hB
  have hB₀ne : B₀.Nonempty := by
    by_contra hB₀empty
    rw [Finset.not_nonempty_iff_eq_empty.1 hB₀empty, Finset.coe_empty, image_empty,
      realNewtonPolyhedron_empty] at hNP
    have hmem : natToRealVec I₀ ∈ realNewtonPolyhedron n (natToRealVec '' B) :=
      subset_realNewtonPolyhedron _ ⟨I₀, hI₀B, rfl⟩
    rw [hNP] at hmem; exact hmem
  obtain ⟨I, hIB₀, hImin⟩ := B₀.exists_min_image (fun J ↦ v ⬝ᵥ natToRealVec J) hB₀ne
  refine ⟨I, hB₀sub hIB₀, fun y hy ↦ ?_⟩
  rw [hNP, realNewtonPolyhedron_eq_convexHull_add_orthant] at hy
  obtain ⟨a, ha, w, hw, rfl⟩ := hy; rw [mem_convexHull_iff_exists_fintype] at ha
  obtain ⟨κ, _, c, p, hc0, hc1, hp, rfl⟩ := ha
  have hvw : 0 ≤ v ⬝ᵥ w :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mem_orthant.1 hv j) (mem_orthant.1 hw j)
  have hvp : ∀ k, v ⬝ᵥ natToRealVec I ≤ v ⬝ᵥ p k := fun k ↦
    let ⟨J, hJB₀, hJp⟩ := hp k; hJp ▸ hImin J hJB₀
  have hva : v ⬝ᵥ natToRealVec I ≤ v ⬝ᵥ ∑ k, c k • p k := by
    calc v ⬝ᵥ natToRealVec I = (∑ k, c k) * (v ⬝ᵥ natToRealVec I) := by rw [hc1, one_mul]
      _ = ∑ k, c k * (v ⬝ᵥ natToRealVec I) := Finset.sum_mul _ _ _
      _ ≤ ∑ k, c k * (v ⬝ᵥ p k) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hvp k) (hc0 k)
      _ = v ⬝ᵥ ∑ k, c k • p k := by simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_add]; linarith

/-- Every point `y` of the Newton polyhedron satisfies `dualSupportMin hB hv ≤ v ⬝ᵥ y`. -/
theorem le_dotProduct_of_mem {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty) {v : Fin n → ℝ}
    (hv : v ∈ orthant n) {y : Fin n → ℝ} (hy : y ∈ realNewtonPolyhedron n (natToRealVec '' B)) :
    dualSupportMin hB hv ≤ v ⬝ᵥ y := csInf_le (bddBelow_dotProduct_image B hv) ⟨y, hy, rfl⟩

/-- The support minimum `dualSupportMin hB hv` is nonnegative. -/
theorem dualSupportMin_nonneg {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty) {v : Fin n → ℝ}
    (hv : v ∈ orthant n) : 0 ≤ dualSupportMin hB hv := by
  obtain ⟨I, hIB, hmin⟩ := exists_min_natToRealVec_of_orthant hB hv
  have h0 : (0 : ℝ) ≤ v ⬝ᵥ natToRealVec I := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mem_orthant.1 hv j) (mem_orthant.1 (natToRealVec_mem_orthant I) j)
  exact le_csInf ⟨_, ⟨natToRealVec I, subset_realNewtonPolyhedron _ ⟨I, hIB, rfl⟩, rfl⟩⟩
    fun _ ⟨_, hy, h⟩ ↦ h ▸ h0.trans (hmin _ hy)

/-- The support minimum `dualSupportMin hB hv` is attained at an exponent vector `I ∈ B`. -/
theorem exists_mem_natToRealVec_eq_dualSupportMin {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {v : Fin n → ℝ} (hv : v ∈ orthant n) :
    ∃ I ∈ B, v ⬝ᵥ natToRealVec I = dualSupportMin hB hv := by
  obtain ⟨I, hIB, hmin⟩ := exists_min_natToRealVec_of_orthant hB hv
  refine ⟨I, hIB, le_antisymm ?_
    (le_dotProduct_of_mem hB hv (subset_realNewtonPolyhedron _ ⟨I, hIB, rfl⟩))⟩
  exact le_csInf ⟨_, ⟨natToRealVec I, subset_realNewtonPolyhedron _ ⟨I, hIB, rfl⟩, rfl⟩⟩
    fun _ ⟨_, hy, h⟩ ↦ h ▸ hmin _ hy

/-- The support minimum `dualSupportMin hB hv` is attained at some point of the Newton
polyhedron. -/
theorem exists_mem_eq_dualSupportMin {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty) {v : Fin n → ℝ}
    (hv : v ∈ orthant n) :
    ∃ x ∈ realNewtonPolyhedron n (natToRealVec '' B), v ⬝ᵥ x = dualSupportMin hB hv :=
  let ⟨I, hIB, hIeq⟩ := exists_mem_natToRealVec_eq_dualSupportMin hB hv
  ⟨natToRealVec I, subset_realNewtonPolyhedron _ ⟨I, hIB, rfl⟩, hIeq⟩

/-- **Support of the dual fan.** The union of all cones of `newtonDualFan hB` equals `orthant n`. -/
theorem support_newtonDualFan {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty) :
    (newtonDualFan hB).support = orthant n := by
  refine Subset.antisymm ?_ ?_
  · intro v hv; obtain ⟨σ, hσ, hvσ⟩ := (newtonDualFan hB).mem_support.1 hv
    obtain ⟨x, -, rfl⟩ := (mem_newtonDualFan_cones hB).1 hσ; exact (mem_dualConeOfPoint.1 hvσ).1
  · intro v hv; obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_dualSupportMin hB hv
    refine (newtonDualFan hB).mem_support.2 ⟨dualConeOfPoint _ x,
      (mem_newtonDualFan_cones hB).2 ⟨x, hx, rfl⟩, mem_dualConeOfPoint.2 ⟨hv, fun y hy ↦ ?_⟩⟩
    rw [hxeq]; exact le_dotProduct_of_mem hB hv hy

/-- For `n ≥ 1`, the dual fan of a Newton polyhedron is never complete. -/
theorem not_isComplete_newtonDualFan {n : ℕ} (hn : 0 < n) {B : Set (Fin n → ℕ)}
    (hB : B.Nonempty) : ¬ (newtonDualFan hB).IsComplete := by
  intro hcomp
  obtain ⟨σ, hσ, hmem⟩ := (Fan.isComplete_iff _).1 hcomp (fun _ : Fin n ↦ (-1 : ℝ))
  have hsup : (fun _ : Fin n ↦ (-1 : ℝ)) ∈ (newtonDualFan hB).support :=
    (newtonDualFan hB).mem_support.2 ⟨σ, hσ, hmem⟩
  rw [support_newtonDualFan hB, mem_orthant] at hsup
  have h0 := hsup ⟨0, hn⟩; norm_num at h0

/-- The face of `P : Set (Fin n → ℝ)` cut out by minimizing the pairing with `v : Fin n → ℝ`. -/
def newtonFaceOfVector {n : ℕ} (P : Set (Fin n → ℝ)) (v : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ P | ∀ y ∈ P, v ⬝ᵥ x ≤ v ⬝ᵥ y}

/-- Unfolding equation for `newtonFaceOfVector`. -/
theorem newtonFaceOfVector_def {n : ℕ} (P : Set (Fin n → ℝ)) (v : Fin n → ℝ) :
    newtonFaceOfVector P v = {x ∈ P | ∀ y ∈ P, v ⬝ᵥ x ≤ v ⬝ᵥ y} := (rfl)

/-- Membership criterion for `newtonFaceOfVector`. -/
@[simp, grind =]
theorem mem_newtonFaceOfVector {n : ℕ} {P : Set (Fin n → ℝ)} {v x : Fin n → ℝ} :
    x ∈ newtonFaceOfVector P v ↔ x ∈ P ∧ ∀ y ∈ P, v ⬝ᵥ x ≤ v ⬝ᵥ y := Iff.rfl

/-- Every minimizing face `newtonFaceOfVector P v` is contained in `P`. -/
theorem newtonFaceOfVector_subset {n : ℕ} (P : Set (Fin n → ℝ)) (v : Fin n → ℝ) :
    newtonFaceOfVector P v ⊆ P := fun _ hx ↦ hx.1

/-- On `Γ = realNewtonPolyhedron n (natToRealVec '' B)` with `v ∈ orthant n`, `x` belongs to
`newtonFaceOfVector Γ v` iff `x ∈ Γ` and `v ⬝ᵥ x = dualSupportMin hB hv`. -/
theorem mem_newtonFaceOfVector_iff_dotProduct_eq_dualSupportMin {n : ℕ} {B : Set (Fin n → ℕ)}
    (hB : B.Nonempty) {v : Fin n → ℝ} (hv : v ∈ orthant n) {x : Fin n → ℝ} :
    x ∈ newtonFaceOfVector (realNewtonPolyhedron n (natToRealVec '' B)) v ↔
      x ∈ realNewtonPolyhedron n (natToRealVec '' B) ∧ v ⬝ᵥ x = dualSupportMin hB hv := by
  refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, le_antisymm ?_ (le_dotProduct_of_mem hB hv hx)⟩,
    fun ⟨hx, heq⟩ ↦ ⟨hx, fun y hy ↦ heq ▸ le_dotProduct_of_mem hB hv hy⟩⟩
  obtain ⟨z, hz, hzeq⟩ := exists_mem_eq_dualSupportMin hB hv; exact hzeq ▸ hmin z hz

/-- For any `v ∈ orthant n`, `newtonFaceOfVector Γ v` is nonempty. -/
theorem newtonFaceOfVector_nonempty {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {v : Fin n → ℝ} (hv : v ∈ orthant n) :
    (newtonFaceOfVector (realNewtonPolyhedron n (natToRealVec '' B)) v).Nonempty :=
  let ⟨x, hx, hxeq⟩ := exists_mem_eq_dualSupportMin hB hv
  ⟨x, (mem_newtonFaceOfVector_iff_dotProduct_eq_dualSupportMin hB hv).2 ⟨hx, hxeq⟩⟩

/-- When `P` is convex, `newtonFaceOfVector P v` is convex. -/
theorem convex_newtonFaceOfVector {n : ℕ} {P : Set (Fin n → ℝ)} (hP : Convex ℝ P)
    (v : Fin n → ℝ) : Convex ℝ (newtonFaceOfVector P v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hP hx.1 hy.1 ha hb hab, fun z hz ↦ ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  calc a * (v ⬝ᵥ x) + b * (v ⬝ᵥ y)
      ≤ a * (v ⬝ᵥ z) + b * (v ⬝ᵥ z) := add_le_add (mul_le_mul_of_nonneg_left (hx.2 z hz) ha)
        (mul_le_mul_of_nonneg_left (hy.2 z hz) hb)
    _ = v ⬝ᵥ z := by rw [← add_mul, hab, one_mul]

/-- When `P` is closed, `newtonFaceOfVector P v` is closed. -/
theorem isClosed_newtonFaceOfVector {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsClosed P)
    (v : Fin n → ℝ) : IsClosed (newtonFaceOfVector P v) := by
  have heq : newtonFaceOfVector P v = P ∩ ⋂ y ∈ P, {x : Fin n → ℝ | v ⬝ᵥ x ≤ v ⬝ᵥ y} := by
    ext x; simp
  rw [heq]; exact hP.inter (isClosed_biInter fun y _ ↦ isClosed_le
    (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)) continuous_const)

/-- Every minimizing face `newtonFaceOfVector P v` is an extreme subset of `P`. -/
theorem isExtreme_newtonFaceOfVector {n : ℕ} (P : Set (Fin n → ℝ)) (v : Fin n → ℝ) :
    IsExtreme ℝ P (newtonFaceOfVector P v) := by
  refine ⟨newtonFaceOfVector_subset P v, fun x₁ hx₁ x₂ hx₂ x hxF ⟨a, b, ha, hb, hab, hxeq⟩ ↦ ?_⟩
  subst hxeq; have h1 := hxF.2 x₁ hx₁; have h2 := hxF.2 x₂ hx₂
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1 h2
  have hle1 : v ⬝ᵥ x₂ ≤ v ⬝ᵥ x₁ := le_of_not_gt fun hlt ↦ by
    have hm := add_lt_add_left (mul_lt_mul_of_pos_left hlt hb) (a * (v ⬝ᵥ x₁))
    have hsum : a * (v ⬝ᵥ x₁) + b * (v ⬝ᵥ x₁) = v ⬝ᵥ x₁ := by rw [← add_mul, hab, one_mul]
    linarith
  have hle2 : v ⬝ᵥ x₁ ≤ v ⬝ᵥ x₂ := le_of_not_gt fun hlt ↦ by
    have hm := add_lt_add_right (mul_lt_mul_of_pos_left hlt ha) (b * (v ⬝ᵥ x₂))
    have hsum : a * (v ⬝ᵥ x₂) + b * (v ⬝ᵥ x₂) = v ⬝ᵥ x₂ := by rw [← add_mul, hab, one_mul]
    linarith
  have heq : v ⬝ᵥ x₁ = v ⬝ᵥ x₂ := le_antisymm hle2 hle1
  refine ⟨hx₁, fun y hy ↦ ?_⟩
  have h := hxF.2 y hy; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h
  calc v ⬝ᵥ x₁ = (a + b) * (v ⬝ᵥ x₁) := by rw [hab, one_mul]
    _ = a * (v ⬝ᵥ x₁) + b * (v ⬝ᵥ x₂) := by rw [heq]; ring
    _ ≤ v ⬝ᵥ y := h

/-- Every minimizing face `newtonFaceOfVector P v` is exposed in `P`. -/
theorem isExposed_newtonFaceOfVector {n : ℕ} (P : Set (Fin n → ℝ)) (v : Fin n → ℝ) :
    IsExposed ℝ P (newtonFaceOfVector P v) := fun _ ↦ ⟨-(vecDualEquiv n v), by
  ext x; simp only [mem_newtonFaceOfVector, mem_ofPred_eq, neg_apply, vecDualEquiv_apply,
    neg_le_neg_iff]
  simp only [dotProduct_comm]⟩

/-- A subset `F` of `P : Set (Fin n → ℝ)` is a nonempty **exposed face** when `F` is nonempty and
equals `newtonFaceOfVector P v` for some `v ∈ orthant n`. -/
def IsExposedFace {n : ℕ} (P F : Set (Fin n → ℝ)) : Prop :=
  F.Nonempty ∧ ∃ v ∈ orthant n, F = newtonFaceOfVector P v

/-- Unfolding equation for `IsExposedFace`. -/
theorem isExposedFace_def {n : ℕ} (P F : Set (Fin n → ℝ)) :
    IsExposedFace P F = (F.Nonempty ∧ ∃ v ∈ orthant n, F = newtonFaceOfVector P v) := (rfl)

/-- For an orthant-closed set `P`, `IsExposedFace P F` coincides with
`F.Nonempty ∧ IsExposed ℝ P F`. -/
theorem isExposedFace_iff_nonempty_isExposed {n : ℕ} {P F : Set (Fin n → ℝ)}
    (hP : P + orthant n ⊆ P) : IsExposedFace P F ↔ F.Nonempty ∧ IsExposed ℝ P F := by
  constructor
  · rintro ⟨hFne, v, -, rfl⟩; exact ⟨hFne, isExposed_newtonFaceOfVector P v⟩
  · rintro ⟨hFne, hFexp⟩; obtain ⟨l, hl⟩ := hFexp hFne
    let v : Fin n → ℝ := -(vecDualEquiv n).symm l
    have hl_eq (y : Fin n → ℝ) : l y = -(v ⬝ᵥ y) := by
      have hv : vecDualEquiv n (-v) = l := by simp [v, (vecDualEquiv n).apply_symm_apply l]
      rw [← hv, vecDualEquiv_apply, dotProduct_neg, dotProduct_comm]
    have hF_eq : F = newtonFaceOfVector P v := by
      ext x; rw [hl]; simp only [mem_ofPred_eq, mem_newtonFaceOfVector, hl_eq, neg_le_neg_iff]
    refine ⟨hFne, v, mem_orthant.2 fun j ↦ ?_, hF_eq⟩
    obtain ⟨x, hxF⟩ := hFne; rw [hF_eq] at hxF
    have he : Pi.single j (1 : ℝ) ∈ orthant n := mem_orthant.2 fun k ↦ by
      simp only [Pi.single_apply]; split_ifs <;> norm_num
    have hle := hxF.2 _ (hP ⟨x, hxF.1, Pi.single j 1, he, rfl⟩)
    have hdot : v ⬝ᵥ (x + Pi.single j 1) = v ⬝ᵥ x + v j := by
      simp [dotProduct_add, dotProduct_single]
    linarith

/-- For `v ∈ orthant n`, `newtonFaceOfVector Γ v` is an exposed face of `Γ`. -/
theorem isExposedFace_newtonFaceOfVector {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {v : Fin n → ℝ} (hv : v ∈ orthant n) :
    IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B))
      (newtonFaceOfVector (realNewtonPolyhedron n (natToRealVec '' B)) v) :=
  ⟨newtonFaceOfVector_nonempty hB hv, v, hv, rfl⟩

/-- An exposed face is nonempty. -/
theorem IsExposedFace.nonempty {n : ℕ} {P F : Set (Fin n → ℝ)} (hF : IsExposedFace P F) :
    F.Nonempty := hF.1

/-- An exposed face of `P` is contained in `P`. -/
theorem IsExposedFace.subset {n : ℕ} {P F : Set (Fin n → ℝ)} (hF : IsExposedFace P F) : F ⊆ P :=
  let ⟨_, _, _, h⟩ := hF; h ▸ newtonFaceOfVector_subset P _

/-- An exposed face of `P` is an extreme subset of `P`. -/
theorem IsExposedFace.isExtreme {n : ℕ} {P F : Set (Fin n → ℝ)} (hF : IsExposedFace P F) :
    IsExtreme ℝ P F := let ⟨_, _, _, h⟩ := hF; h ▸ isExtreme_newtonFaceOfVector P _

/-- An exposed face of a convex set `P` is convex. -/
theorem IsExposedFace.convex {n : ℕ} {P F : Set (Fin n → ℝ)} (hF : IsExposedFace P F)
    (hP : Convex ℝ P) : Convex ℝ F := let ⟨_, _, _, h⟩ := hF; h ▸ convex_newtonFaceOfVector hP _

/-- An exposed face of a closed set `P` is closed. -/
theorem IsExposedFace.isClosed {n : ℕ} {P F : Set (Fin n → ℝ)} (hF : IsExposedFace P F)
    (hP : IsClosed P) : IsClosed F := let ⟨_, _, _, h⟩ := hF; h ▸ isClosed_newtonFaceOfVector hP _

/-- A subset `F` of `P : Set (Fin n → ℝ)` is a **polyhedron face** if it is convex and extreme. -/
def IsPolyhedronFace {n : ℕ} (P F : Set (Fin n → ℝ)) : Prop := Convex ℝ F ∧ IsExtreme ℝ P F

/-- Unfolding equation for `IsPolyhedronFace`. -/
theorem isPolyhedronFace_def {n : ℕ} (P F : Set (Fin n → ℝ)) :
    IsPolyhedronFace P F = (Convex ℝ F ∧ IsExtreme ℝ P F) := (rfl)

/-- Every nonempty polyhedron face of a Newton polyhedron is an exposed face, and conversely. -/
theorem isPolyhedronFace_iff_isExposedFace {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {F : Set (Fin n → ℝ)} (hFne : F.Nonempty) :
    IsPolyhedronFace (realNewtonPolyhedron n (natToRealVec '' B)) F ↔
      IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B)) F := by
  classical
  refine ⟨?_, fun hF ↦ ⟨hF.convex (convex_realNewtonPolyhedron n _), hF.isExtreme⟩⟩
  rintro ⟨hFconv, hFext⟩
  obtain ⟨ι, _, u, c, hu_nonneg, hset_eq, -, -⟩ := exists_facetPolyhedron_eq_realNewtonPolyhedron hB
  let _ := Fintype.ofFinite ι
  let f (k : ι) (x : Fin n → ℝ) : ℝ := ∑ j, (u k j : ℝ) * x j
  let S : Finset ι := Finset.univ.filter fun k ↦ ∀ x ∈ F, f k x = c k
  let T : Finset ι := Finset.univ.filter fun k ↦ k ∉ S
  have hFsub : F ⊆ realNewtonPolyhedron n (natToRealVec '' B) := hFext.1
  have hT_wit : ∀ k ∈ T, ∃ x ∈ F, c k < f k x := fun k hk ↦ by
    have hnot : ¬ ∀ x ∈ F, f k x = c k :=
      fun h ↦ (Finset.mem_filter.1 hk).2 (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)
    push Not at hnot; obtain ⟨x, hxF, hxne⟩ := hnot
    have hxΓ := hFsub hxF; rw [hset_eq] at hxΓ
    exact ⟨x, hxF, lt_of_le_of_ne (hxΓ k) (Ne.symm hxne)⟩
  have hx₀_ex : ∃ x₀ ∈ F, ∀ k, (k ∈ S → f k x₀ = c k) ∧ (k ∈ T → c k < f k x₀) := by
    by_cases hTe : T = ∅
    · obtain ⟨x₀, hx₀F⟩ := hFne
      exact ⟨x₀, hx₀F, fun k ↦ ⟨fun hkS ↦ (Finset.mem_filter.1 hkS).2 x₀ hx₀F,
        fun hkT ↦ absurd (hTe ▸ hkT) (Finset.notMem_empty k)⟩⟩
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hTe
      choose xw hxwF hxwc using hT_wit
      let xk : ι → Fin n → ℝ := fun k ↦ if hk : k ∈ T then xw k hk else hFne.some
      have hxkF : ∀ k ∈ T, xk k ∈ F := fun k hk ↦ by
        dsimp only [xk]; rw [dite_eq_left hk]; exact hxwF k hk
      let x₀ : Fin n → ℝ := ((T.card : ℝ)⁻¹) • ∑ k ∈ T, xk k
      have hcardpos : (0 : ℝ) < T.card := Nat.cast_pos.2 hTne.card_pos
      have hx₀F : x₀ ∈ F := by
        dsimp only [x₀]; rw [Finset.smul_sum]
        exact hFconv.sum_mem (fun _ _ ↦ by positivity)
          (by simp [Finset.sum_const, nsmul_eq_mul, hcardpos.ne']) hxkF
      have hf_lin (k : ι) : f k x₀ = (T.card : ℝ)⁻¹ * ∑ m ∈ T, f k (xk m) := by
        simp only [f, x₀, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      refine ⟨x₀, hx₀F, fun k ↦ ⟨fun hkS ↦ (Finset.mem_filter.1 hkS).2 x₀ hx₀F, fun hkT ↦ ?_⟩⟩
      rw [hf_lin, lt_inv_mul_iff₀ hcardpos]
      have hlt : ∑ _m ∈ T, c k < ∑ m ∈ T, f k (xk m) := Finset.sum_lt_sum (fun m hm ↦ by
        have hmΓ := hFsub (hxkF m hm); rw [hset_eq] at hmΓ; exact hmΓ k)
        ⟨k, hkT, by dsimp only [xk]; rw [dite_eq_left hkT]; exact hxwc k hkT⟩
      simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  obtain ⟨x₀, hx₀F, hx₀spec⟩ := hx₀_ex
  let v : Fin n → ℝ := ∑ k ∈ S, fun j ↦ (u k j : ℝ)
  have hv_orth : v ∈ orthant n := mem_orthant.2 fun j ↦ by
    simp only [v, Finset.sum_apply]
    exact Finset.sum_nonneg fun k _ ↦ by exact_mod_cast hu_nonneg k j
  have hv_dot (y : Fin n → ℝ) : v ⬝ᵥ y = ∑ k ∈ S, f k y := by
    simp only [v, f, dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
  refine ⟨hFne, v, hv_orth, ?_⟩; ext y; simp only [mem_newtonFaceOfVector]
  constructor
  · intro hyF; refine ⟨hFsub hyF, fun z hzΓ ↦ ?_⟩
    rw [hset_eq] at hzΓ; rw [hv_dot, hv_dot]
    exact Finset.sum_le_sum fun k hkS ↦ by rw [(Finset.mem_filter.1 hkS).2 y hyF]; exact hzΓ k
  · rintro ⟨hyΓ, hymin⟩; have hyΓ' := hyΓ; rw [hset_eq] at hyΓ'
    have hmin_eq : v ⬝ᵥ y = v ⬝ᵥ x₀ := le_antisymm (hymin x₀ (hFsub hx₀F)) (by
      rw [hv_dot, hv_dot]
      exact Finset.sum_le_sum fun k hkS ↦ by rw [(hx₀spec k).1 hkS]; exact hyΓ' k)
    have hS_eq : ∀ k ∈ S, f k y = c k := by
      have hsum : ∑ k ∈ S, (f k y - c k) = 0 := by
        rw [Finset.sum_sub_distrib, ← hv_dot, hmin_eq, hv_dot]
        have hfx0 : ∑ k ∈ S, f k x₀ = ∑ k ∈ S, c k :=
          Finset.sum_congr rfl fun k hkS ↦ (hx₀spec k).1 hkS
        linarith
      exact fun k hkS ↦ sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
        sub_nonneg.2 (hyΓ' m)).1 hsum k hkS)
    let D : ℝ := ∑ k ∈ T, |f k (x₀ - y)| / (f k x₀ - c k)
    have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun k hkT ↦
      div_nonneg (abs_nonneg _) (sub_pos.2 ((hx₀spec k).2 hkT)).le
    let t : ℝ := (1 + D)⁻¹; have ht_pos : 0 < t := inv_pos.2 (by linarith)
    let z : Fin n → ℝ := x₀ + t • (x₀ - y)
    have hf_sub (k : ι) : f k (x₀ - y) = f k x₀ - f k y := by
      simp only [f, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hf_z (k : ι) : f k z = f k x₀ + t * f k (x₀ - y) := by
      simp only [f, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hzΓ : z ∈ realNewtonPolyhedron n (natToRealVec '' B) := by
      rw [hset_eq]; intro k; change c k ≤ f k z
      by_cases hkS : k ∈ S
      · rw [hf_z, hf_sub, (hx₀spec k).1 hkS, hS_eq k hkS, sub_self, mul_zero, add_zero]
      · have hkT : k ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ k, hkS⟩
        have hpos : 0 < f k x₀ - c k := sub_pos.2 ((hx₀spec k).2 hkT)
        have hle : |f k (x₀ - y)| / (f k x₀ - c k) ≤ D := Finset.single_le_sum
          (f := fun m ↦ |f m (x₀ - y)| / (f m x₀ - c m))
          (fun m hm ↦ div_nonneg (abs_nonneg _) (sub_pos.2 ((hx₀spec m).2 hm)).le) hkT
        rw [div_le_iff₀ hpos] at hle
        have htbound : t * |f k (x₀ - y)| ≤ f k x₀ - c k := by
          dsimp only [t]; rw [inv_mul_le_iff₀ (by linarith)]; nlinarith [abs_nonneg (f k (x₀ - y))]
        rw [hf_z]; linarith [neg_abs_le (f k (x₀ - y)),
          show -(t * |f k (x₀ - y)|) ≤ t * f k (x₀ - y) by
            nlinarith [neg_abs_le (f k (x₀ - y)), ht_pos]]
    have hseg : x₀ ∈ openSegment ℝ z y := by
      refine ⟨1 / (1 + t), t / (1 + t), by positivity, by positivity, by field_simp, ?_⟩
      ext j; simp only [z, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; field_simp; ring
    exact hFext.right_mem_of_mem_openSegment hzΓ hyΓ hx₀F hseg

/-- The **dual cone** `newtonDualCone P F` of `F ⊆ P` relative to `P`. -/
def newtonDualCone {n : ℕ} (P F : Set (Fin n → ℝ)) : PointedCone ℝ (Fin n → ℝ) where
  carrier := {v ∈ orthant n | ∀ x ∈ F, ∀ y ∈ P, v ⬝ᵥ x ≤ v ⬝ᵥ y}
  zero_mem' := ⟨zero_mem_orthant n, fun _ _ _ _ ↦ by simp⟩
  add_mem' hv hw := ⟨add_mem_orthant hv.1 hw.1, fun x hx y hy ↦ by
    simpa only [add_dotProduct] using add_le_add (hv.2 x hx y hy) (hw.2 x hx y hy)⟩
  smul_mem' r _ hv := ⟨smul_mem_orthant r.2 hv.1, fun x hx y hy ↦ by
    simp only [smul_dotProduct, nonneg_smul_real]
    exact mul_le_mul_of_nonneg_left (hv.2 x hx y hy) r.2⟩

/-- Unfolding equation for `newtonDualCone`. -/
theorem newtonDualCone_def {n : ℕ} (P F : Set (Fin n → ℝ)) :
    (newtonDualCone P F : Set (Fin n → ℝ)) =
      {v ∈ orthant n | ∀ x ∈ F, ∀ y ∈ P, v ⬝ᵥ x ≤ v ⬝ᵥ y} := (rfl)

/-- Membership criterion for `newtonDualCone`. -/
@[simp, grind =]
theorem mem_newtonDualCone {n : ℕ} {P F : Set (Fin n → ℝ)} {v : Fin n → ℝ} :
    v ∈ newtonDualCone P F ↔ v ∈ orthant n ∧ ∀ x ∈ F, ∀ y ∈ P, v ⬝ᵥ x ≤ v ⬝ᵥ y := Iff.rfl

/-- At a singleton `{x}`, `newtonDualCone P {x}` reduces to `dualConeOfPoint P x`. -/
@[simp]
theorem newtonDualCone_singleton {n : ℕ} (P : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    newtonDualCone P {x} = dualConeOfPoint P x := by ext v; simp

/-- `newtonDualCone P` reverses inclusion in `F`. -/
theorem newtonDualCone_antitone {n : ℕ} (P : Set (Fin n → ℝ)) {F₁ F₂ : Set (Fin n → ℝ)}
    (h : F₁ ⊆ F₂) : newtonDualCone P F₂ ≤ newtonDualCone P F₁ :=
  fun _ hv ↦ ⟨hv.1, fun x hx y hy ↦ hv.2 x (h hx) y hy⟩

private lemma exists_dualCone_finset_of_subset {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {F : Set (Fin n → ℝ)} (hFne : F.Nonempty)
    (hFsub : F ⊆ realNewtonPolyhedron n (natToRealVec '' B)) :
    ∃ S : Finset (PointedCone ℝ (Fin n → ℝ)), S.Nonempty ∧
      (∀ σ ∈ S, σ ∈ (newtonDualFan hB).cones ∧
        ∃ x ∈ F, dualConeOfPoint (realNewtonPolyhedron n (natToRealVec '' B)) x = σ) ∧
      (∀ x ∈ F, dualConeOfPoint (realNewtonPolyhedron n (natToRealVec '' B)) x ∈ S) := by
  classical
  let Γ := realNewtonPolyhedron n (natToRealVec '' B)
  have hSfin : {σ ∈ (newtonDualFan hB).cones | ∃ x ∈ F, dualConeOfPoint Γ x = σ}.Finite :=
    (newtonDualFan hB).finite_cones.subset fun _ h ↦ h.1
  obtain ⟨a, haF⟩ := hFne
  exact ⟨hSfin.toFinset, ⟨dualConeOfPoint Γ a, hSfin.mem_toFinset.2
    ⟨(mem_newtonDualFan_cones hB).2 ⟨a, hFsub haF, rfl⟩, a, haF, rfl⟩⟩,
    fun _ hσ ↦ hSfin.mem_toFinset.1 hσ, fun x hxF ↦ hSfin.mem_toFinset.2
      ⟨(mem_newtonDualFan_cones hB).2 ⟨x, hFsub hxF, rfl⟩, x, hxF, rfl⟩⟩

/-- For any nonempty convex subset `F ⊆ Γ`, `newtonDualCone Γ F = dualConeOfPoint Γ x₀` for some
`x₀ ∈ F`. -/
theorem exists_dualConeOfPoint_eq_newtonDualCone_of_convex {n : ℕ} {B : Set (Fin n → ℕ)}
    (hB : B.Nonempty) {F : Set (Fin n → ℝ)} (hFne : F.Nonempty)
    (hFsub : F ⊆ realNewtonPolyhedron n (natToRealVec '' B)) (hFconv : Convex ℝ F) :
    ∃ x₀ ∈ F, newtonDualCone (realNewtonPolyhedron n (natToRealVec '' B)) F =
      dualConeOfPoint (realNewtonPolyhedron n (natToRealVec '' B)) x₀ := by
  classical
  obtain ⟨S, hSne, hSmem, hSall⟩ := exists_dualCone_finset_of_subset hB hFne hFsub
  let Γ := realNewtonPolyhedron n (natToRealVec '' B)
  have hrec : ∀ (T : Finset (PointedCone ℝ (Fin n → ℝ))),
      T.Nonempty → T ⊆ S → ∃ x₀ ∈ F, ∀ σ ∈ T, dualConeOfPoint Γ x₀ ≤ σ := by
    intro T hTne hTS
    induction hTne using Finset.Nonempty.cons_induction with
    | singleton σ =>
      obtain ⟨-, x, hxF, rfl⟩ := hSmem σ (hTS (Finset.mem_singleton_self σ))
      exact ⟨x, hxF, fun τ hτ ↦ by rw [Finset.mem_singleton.1 hτ]⟩
    | @cons σ T hσT hTne' ih =>
      obtain ⟨-, x₁, hx₁F, rfl⟩ := hSmem σ (hTS (Finset.mem_cons_self σ T))
      obtain ⟨x₂, hx₂F, hx₂le⟩ := ih (fun τ hτ ↦ hTS (Finset.mem_cons_of_mem hτ))
      refine ⟨(1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂,
        hFconv hx₁F hx₂F (by norm_num) (by norm_num) (by norm_num), fun τ hτ ↦ ?_⟩
      rw [dualConeOfPoint_midpoint (hFsub hx₁F) (hFsub hx₂F)]
      rcases Finset.mem_cons.1 hτ with rfl | hτT
      · exact inf_le_left
      · exact inf_le_right.trans (hx₂le τ hτT)
  obtain ⟨x₀, hx₀F, hx₀le⟩ := hrec S hSne Subset.rfl
  exact ⟨x₀, hx₀F, le_antisymm (fun v hv ↦ mem_dualConeOfPoint.2 ⟨hv.1, hv.2 x₀ hx₀F⟩)
    fun v hv ↦ mem_newtonDualCone.2 ⟨(mem_dualConeOfPoint.1 hv).1,
      fun x hxF ↦ (mem_dualConeOfPoint.1 (hx₀le _ (hSall x hxF) hv)).2⟩⟩

/-- For any nonempty subset `F ⊆ Γ`, `newtonDualCone Γ F` belongs to `(newtonDualFan hB).cones`. -/
theorem newtonDualCone_mem_newtonDualFan_cones {n : ℕ} {B : Set (Fin n → ℕ)} (hB : B.Nonempty)
    {F : Set (Fin n → ℝ)} (hFne : F.Nonempty)
    (hFsub : F ⊆ realNewtonPolyhedron n (natToRealVec '' B)) :
    newtonDualCone (realNewtonPolyhedron n (natToRealVec '' B)) F ∈ (newtonDualFan hB).cones := by
  classical
  obtain ⟨S, hSne, hSmem, hSall⟩ := exists_dualCone_finset_of_subset hB hFne hFsub
  obtain ⟨a, haF⟩ := hFne
  have hrec : ∀ (T : Finset (PointedCone ℝ (Fin n → ℝ))), T.Nonempty → T ⊆ S →
      ∃ τ ∈ (newtonDualFan hB).cones, ∀ v, v ∈ τ ↔ ∀ σ ∈ T, v ∈ σ := by
    intro T hT hTS
    induction hT using Finset.Nonempty.cons_induction with
    | singleton σ => exact ⟨σ, (hSmem σ (hTS (Finset.mem_singleton_self σ))).1, fun v ↦ by simp⟩
    | @cons σ T hσT hTne ih =>
      obtain ⟨τ, h2, hτ⟩ := ih (fun ρ hρ ↦ hTS (Finset.mem_cons_of_mem hρ))
      exact ⟨σ ⊓ τ, (newtonDualFan hB).inf_mem (hSmem σ (hTS (Finset.mem_cons_self σ T))).1 h2,
        fun v ↦ by simp only [Submodule.mem_inf, hτ, Finset.mem_cons, forall_eq_or_imp]⟩
  obtain ⟨τ, hτcone, hτ⟩ := hrec S hSne Subset.rfl
  have heq : newtonDualCone (realNewtonPolyhedron n (natToRealVec '' B)) F = τ := by
    ext v; rw [hτ, mem_newtonDualCone]
    refine ⟨fun ⟨hvorth, hv⟩ σ hσS ↦ ?_, fun h ↦
      ⟨(mem_dualConeOfPoint.1 (h _ (hSall a haF))).1,
        fun x hxF ↦ (mem_dualConeOfPoint.1 (h _ (hSall x hxF))).2⟩⟩
    obtain ⟨-, x, hxF, rfl⟩ := hSmem σ hσS; exact mem_dualConeOfPoint.2 ⟨hvorth, hv x hxF⟩
  rwa [heq]

/-- **Dual fan cone – exposed face bijection.** A cone `σ` belongs to `(newtonDualFan hB).cones`
iff `σ = newtonDualCone Γ F` for a nonempty exposed face `F` of `Γ`. -/
theorem mem_newtonDualFan_cones_iff_exists_isExposedFace {n : ℕ} {B : Set (Fin n → ℕ)}
    (hB : B.Nonempty) {σ : PointedCone ℝ (Fin n → ℝ)} :
    σ ∈ (newtonDualFan hB).cones ↔
      ∃ F, IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B)) F ∧
        σ = newtonDualCone (realNewtonPolyhedron n (natToRealVec '' B)) F := by
  classical
  refine ⟨fun hσ ↦ ?_, fun ⟨F, hFexp, hσ⟩ ↦
    hσ ▸ newtonDualCone_mem_newtonDualFan_cones hB hFexp.nonempty hFexp.subset⟩
  obtain ⟨x, hxΓ, rfl⟩ := (mem_newtonDualFan_cones hB).1 hσ
  obtain ⟨ι, _, u, c, hu_nonneg, hset_eq, hfacet_eq, -⟩ :=
    exists_facetPolyhedron_eq_realNewtonPolyhedron hB
  let _ := Fintype.ofFinite ι
  let i := (Int.castAddHom ℝ).compLeft (Fin n)
  let S : Finset ι :=
    Finset.univ.filter fun k ↦ k ∈ activeSet (facetPairing i u) c (vecDualEquiv n x)
  let v₀ : Fin n → ℝ := ∑ k ∈ S, fun j ↦ (u k j : ℝ)
  have hv₀_orth : v₀ ∈ orthant n := mem_orthant.2 fun j ↦ by
    simp only [v₀, Finset.sum_apply]
    exact Finset.sum_nonneg fun k _ ↦ by exact_mod_cast hu_nonneg k j
  have hk_act_x : ∀ k ∈ S, ∑ j, (u k j : ℝ) * x j = c k := fun k hkS ↦ by
    simpa [i, dotProduct, mem_activeSet, facetPairing_apply, vecDualEquiv_apply_intCast] using
      (Finset.mem_filter.1 hkS).2
  let F := newtonFaceOfVector (realNewtonPolyhedron n (natToRealVec '' B)) v₀
  have hx_in_F : x ∈ F := ⟨hxΓ, fun y hyΓ ↦ by
    rw [hset_eq] at hyΓ; simp only [v₀, dotProduct, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    exact Finset.sum_le_sum fun k hkS ↦ by simpa only [hk_act_x k hkS] using hyΓ k⟩
  have hact_F : ∀ y ∈ F, ∀ k ∈ S, ∑ j, (u k j : ℝ) * y j = c k := fun y hyF ↦ by
    have hyΓ := hyF.1; rw [hset_eq] at hyΓ
    have hdot : v₀ ⬝ᵥ y = v₀ ⬝ᵥ x := le_antisymm (hyF.2 x hxΓ) (hx_in_F.2 y hyF.1)
    have hsum0 : ∑ k ∈ S, (∑ j, (u k j : ℝ) * y j - c k) = 0 := by
      have hsum (z : Fin n → ℝ) : ∑ k ∈ S, ∑ j, (u k j : ℝ) * z j = v₀ ⬝ᵥ z := by
        simp only [v₀, dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm.symm
      have hsum_c : ∑ k ∈ S, ∑ j, (u k j : ℝ) * x j = ∑ k ∈ S, c k :=
        Finset.sum_congr rfl fun k hkS ↦ hk_act_x k hkS
      rw [Finset.sum_sub_distrib, hsum y, hdot, ← hsum x, hsum_c, sub_self]
    exact fun k hkS ↦ sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      sub_nonneg.2 (hyΓ m)).1 hsum0 k hkS)
  have hsub_cone : dualConeOfPoint (realNewtonPolyhedron n (natToRealVec '' B)) x ≤
      newtonDualCone (realNewtonPolyhedron n (natToRealVec '' B)) F := by
    intro w hw
    have hw_act : w ∈ activeNormalCone i u c (vecDualEquiv n x) := by
      rwa [← dualConeOfPoint_eq_activeNormalCone (realNewtonPolyhedron_add_orthant n _).le
        hfacet_eq hxΓ]
    rw [activeNormalCone_def, facetNormalCone_def] at hw_act
    refine mem_newtonDualCone.2 ⟨(mem_dualConeOfPoint.1 hw).1, fun y hyF z hzΓ ↦ ?_⟩
    have hkey : ∀ u_vec ∈ PointedCone.hull ℝ
        ((fun k ↦ i (u k)) '' activeSet (facetPairing i u) c (vecDualEquiv n x)),
        u_vec ⬝ᵥ y ≤ u_vec ⬝ᵥ z := fun u_vec hu_vec ↦ by
      induction hu_vec using Submodule.span_induction with
      | mem _ hg =>
        obtain ⟨k, hk, rfl⟩ := hg
        have hyk := hact_F y hyF k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
        rw [hset_eq] at hzΓ
        simpa only [dotProduct, i, AddMonoidHom.compLeft_apply, Function.comp_apply,
          Int.coe_castAddHom, hyk] using hzΓ k
      | zero => simp
      | add a b _ _ ha hb => simpa only [add_dotProduct] using add_le_add ha hb
      | smul r a _ ha =>
        simp only [smul_dotProduct, nonneg_smul_real]; exact mul_le_mul_of_nonneg_left ha r.2
    exact hkey w hw_act
  refine ⟨F, isExposedFace_newtonFaceOfVector hB hv₀_orth, le_antisymm hsub_cone fun w hw ↦
    mem_dualConeOfPoint.2 ⟨(mem_newtonDualCone.1 hw).1, (mem_newtonDualCone.1 hw).2 x hx_in_F⟩⟩

/-- A nonempty exposed face `F` of `P` is uniquely recovered from `newtonDualCone P F`. -/
theorem newtonFaceOfVector_newtonDualCone_eq {n : ℕ} {P F : Set (Fin n → ℝ)}
    (hF : IsExposedFace P F) :
    F = {y ∈ P | ∀ w ∈ newtonDualCone P F, ∀ z ∈ P, w ⬝ᵥ y ≤ w ⬝ᵥ z} := by
  obtain ⟨-, v, hvorth, rfl⟩ := hF; ext y; simp only [mem_newtonFaceOfVector, mem_ofPred_eq]
  exact ⟨fun hy ↦ ⟨hy.1, fun w hw z hz ↦ (mem_newtonDualCone.1 hw).2 y hy z hz⟩,
    fun ⟨hyP, hyw⟩ ↦ ⟨hyP, hyw v (mem_newtonDualCone.2 ⟨hvorth, fun x hx z hz ↦ hx.2 z hz⟩)⟩⟩

/-- **Subdivision of the standard orthant fan.** The dual fan `newtonDualFan hB` refines the
standard affine-space fan on `ℤⁿ ↪ ℝⁿ` generated by `Pi.basisFun ℤ (Fin n)`. -/
theorem newtonDualFan_isSubdivision_affineSpace {n : ℕ} {B : Set (Fin n → ℕ)}
    (hB : B.Nonempty) :
    (newtonDualFan hB).IsSubdivision
      (Fan.affineSpace (Pi.basisFun ℤ (Fin n)) (isIntegralLattice_intCast n)) := by
  have hbasis : (fun j : Fin n ↦
      ((Int.castAddHom ℝ).compLeft (Fin n)) (Pi.basisFun ℤ (Fin n) j)) =
      fun j : Fin n ↦ Pi.single j (1 : ℝ) := by
    ext j k
    simp [Pi.basisFun_apply, Pi.single_apply, AddMonoidHom.compLeft_apply, apply_ite]
  let τ : PointedCone ℝ (Fin n → ℝ) := PointedCone.hull ℝ
    (range fun j : Fin n ↦ ((Int.castAddHom ℝ).compLeft (Fin n)) (Pi.basisFun ℤ (Fin n) j))
  have hτ_mem : τ ∈ (Fan.affineSpace (Pi.basisFun ℤ (Fin n))
      (isIntegralLattice_intCast n)).cones :=
    (Fan.mem_affineSpace_cones (Pi.basisFun ℤ (Fin n)) (isIntegralLattice_intCast n)).2 (.refl _)
  have hτ_coe : (τ : Set (Fin n → ℝ)) = orthant n := by
    dsimp only [τ]; rw [hbasis, ← orthant_eq_hull_range_single]
  refine ⟨fun σ hσ ↦ ⟨τ, hτ_mem, fun v hv ↦ ?_⟩, ?_⟩
  · obtain ⟨x, -, rfl⟩ := (mem_newtonDualFan_cones hB).1 hσ
    change v ∈ (τ : Set (Fin n → ℝ))
    rw [hτ_coe]
    exact (mem_dualConeOfPoint.1 hv).1
  · rw [support_newtonDualFan hB, Fan.support_affineSpace, hbasis, orthant_eq_hull_range_single]

/-- **Minimizing face intersection along vectors in a dual cone.** Given a cone
`σ ∈ (newtonDualFan hB).cones` and a finite family of vectors `v k ∈ σ` (`k ∈ S`), the points of
the Newton polyhedron minimizing `v k ⬝ᵥ ·` simultaneously for all `k ∈ S` form the single
minimizing face cut out by `∑ k ∈ S, v k`. -/
theorem setOf_forall_mem_newtonFaceOfVector_eq {n : ℕ} {B : Set (Fin n → ℕ)}
    (hB : B.Nonempty) {σ : PointedCone ℝ (Fin n → ℝ)} (hσ : σ ∈ (newtonDualFan hB).cones)
    {κ : Type*} (S : Finset κ) {v : κ → Fin n → ℝ} (hv : ∀ k ∈ S, v k ∈ σ) :
    {y ∈ realNewtonPolyhedron n (natToRealVec '' B) |
      ∀ k ∈ S, y ∈ newtonFaceOfVector (realNewtonPolyhedron n (natToRealVec '' B)) (v k)} =
      newtonFaceOfVector (realNewtonPolyhedron n (natToRealVec '' B)) (∑ k ∈ S, v k) := by
  obtain ⟨x₀, hx₀Γ, rfl⟩ := (mem_newtonDualFan_cones hB).1 hσ
  ext y
  simp only [mem_ofPred_eq, mem_newtonFaceOfVector]
  constructor
  · rintro ⟨hyΓ, hy⟩
    refine ⟨hyΓ, fun z hzΓ ↦ ?_⟩
    simp only [sum_dotProduct]
    exact Finset.sum_le_sum fun k hk ↦ (hy k hk).2 z hzΓ
  · rintro ⟨hyΓ, hymin⟩
    have hsum_le : ∑ k ∈ S, v k ⬝ᵥ y ≤ ∑ k ∈ S, v k ⬝ᵥ x₀ := by
      simpa only [sum_dotProduct] using hymin x₀ hx₀Γ
    have hterm_ge : ∀ k ∈ S, v k ⬝ᵥ x₀ ≤ v k ⬝ᵥ y := fun k hk ↦
      (mem_dualConeOfPoint.1 (hv k hk)).2 y hyΓ
    have hsum_zero : ∑ k ∈ S, (v k ⬝ᵥ y - v k ⬝ᵥ x₀) = 0 :=
      le_antisymm (by rw [Finset.sum_sub_distrib]; linarith)
        (Finset.sum_nonneg fun k hk ↦ sub_nonneg.2 (hterm_ge k hk))
    have heq : ∀ k ∈ S, v k ⬝ᵥ y = v k ⬝ᵥ x₀ := fun k hk ↦
      sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦
        sub_nonneg.2 (hterm_ge m hm)).1 hsum_zero k hk)
    refine ⟨hyΓ, fun k hk ↦ ⟨hyΓ, fun z hzΓ ↦ ?_⟩⟩
    rw [heq k hk]
    exact (mem_dualConeOfPoint.1 (hv k hk)).2 z hzΓ

/-- For `σ ∈ (newtonDualFan hB).cones` and `v k ∈ σ` (`k ∈ S`), the common minimizing locus of
`{v k | k ∈ S}` on the Newton polyhedron is a nonempty exposed face. -/
theorem isExposedFace_setOf_forall_mem_newtonFaceOfVector {n : ℕ} {B : Set (Fin n → ℕ)}
    (hB : B.Nonempty) {σ : PointedCone ℝ (Fin n → ℝ)} (hσ : σ ∈ (newtonDualFan hB).cones)
    {κ : Type*} (S : Finset κ) {v : κ → Fin n → ℝ} (hv : ∀ k ∈ S, v k ∈ σ) :
    IsExposedFace (realNewtonPolyhedron n (natToRealVec '' B))
      {y ∈ realNewtonPolyhedron n (natToRealVec '' B) |
        ∀ k ∈ S, y ∈ newtonFaceOfVector (realNewtonPolyhedron n (natToRealVec '' B)) (v k)} := by
  rw [setOf_forall_mem_newtonFaceOfVector_eq hB hσ S hv]
  obtain ⟨x₀, -, rfl⟩ := (mem_newtonDualFan_cones hB).1 hσ
  exact isExposedFace_newtonFaceOfVector hB
    (mem_dualConeOfPoint.1 (Submodule.sum_mem _ hv)).1

/-- For `σ ∈ (newtonDualFan hB).cones` and `v k ∈ σ` (`k ∈ S`), the common minimizing locus of
`{v k | k ∈ S}` on the Newton polyhedron is a nonempty polyhedron face. -/
theorem isPolyhedronFace_setOf_forall_mem_newtonFaceOfVector {n : ℕ} {B : Set (Fin n → ℕ)}
    (hB : B.Nonempty) {σ : PointedCone ℝ (Fin n → ℝ)} (hσ : σ ∈ (newtonDualFan hB).cones)
    {κ : Type*} (S : Finset κ) {v : κ → Fin n → ℝ} (hv : ∀ k ∈ S, v k ∈ σ) :
    IsPolyhedronFace (realNewtonPolyhedron n (natToRealVec '' B))
      {y ∈ realNewtonPolyhedron n (natToRealVec '' B) |
        ∀ k ∈ S, y ∈ newtonFaceOfVector (realNewtonPolyhedron n (natToRealVec '' B)) (v k)} := by
  have hexp := isExposedFace_setOf_forall_mem_newtonFaceOfVector hB hσ S hv
  exact (isPolyhedronFace_iff_isExposedFace hB hexp.nonempty).2 hexp

/-- Finite-type specialization of `setOf_forall_mem_newtonFaceOfVector_eq`: for `[Fintype κ]`
and `∀ k, v k ∈ σ`, the common minimizing locus equals `newtonFaceOfVector Γ (∑ k, v k)`. -/
theorem setOf_forall_mem_newtonFaceOfVector_univ_eq {n : ℕ} {B : Set (Fin n → ℕ)}
    (hB : B.Nonempty) {σ : PointedCone ℝ (Fin n → ℝ)} (hσ : σ ∈ (newtonDualFan hB).cones)
    {κ : Type*} [Fintype κ] {v : κ → Fin n → ℝ} (hv : ∀ k, v k ∈ σ) :
    {y ∈ realNewtonPolyhedron n (natToRealVec '' B) |
      ∀ k, y ∈ newtonFaceOfVector (realNewtonPolyhedron n (natToRealVec '' B)) (v k)} =
      newtonFaceOfVector (realNewtonPolyhedron n (natToRealVec '' B)) (∑ k, v k) := by
  simpa using setOf_forall_mem_newtonFaceOfVector_eq hB hσ Finset.univ (fun k _ ↦ hv k)

end DualFan

/-! ### 5. Planar trinomial witness -/

section Witness

/-- Planar trinomial exponent support `{(3, 0), (1, 1), (0, 3)}` in `ℕ²`. -/
def trinomialWitnessSet : Set (Fin 2 → ℕ) := {![3, 0], ![1, 1], ![0, 3]}

/-- Unfolding equation for `trinomialWitnessSet`. -/
theorem trinomialWitnessSet_def : trinomialWitnessSet = {![3, 0], ![1, 1], ![0, 3]} := (rfl)

/-- `trinomialWitnessSet` is nonempty. -/
theorem trinomialWitnessSet_nonempty : trinomialWitnessSet.Nonempty :=
  ⟨![1, 1], by simp [trinomialWitnessSet]⟩

/-- Explicit half-space characterization of
`realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet)`. -/
theorem mem_realNewtonPolyhedron_trinomialWitness_iff {x : Fin 2 → ℝ} :
    x ∈ realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet) ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 3 ≤ x 0 + 2 * x 1 ∧ 3 ≤ 2 * x 0 + x 1 := by
  have hge {I : Fin 2 → ℕ} (hI : I ∈ trinomialWitnessSet) (h0 : (I 0 : ℝ) ≤ x 0)
      (h1 : (I 1 : ℝ) ≤ x 1) : x ∈ realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet) :=
    mem_realNewtonPolyhedron_iff.2 ⟨natToRealVec I, subset_convexHull ℝ _ ⟨I, hI, rfl⟩,
      fun j ↦ by rw [natToRealVec_apply]; fin_cases j <;> [exact h0; exact h1]⟩
  have hseg {I : Fin 2 → ℕ} (hI : I ∈ trinomialWitnessSet) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
      (h0 : (t • natToRealVec I + (1 - t) • natToRealVec ![1, 1]) 0 ≤ x 0)
      (h1 : (t • natToRealVec I + (1 - t) • natToRealVec ![1, 1]) 1 ≤ x 1) :
      x ∈ realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet) :=
    mem_realNewtonPolyhedron_iff.2 ⟨_, (convex_convexHull ℝ (natToRealVec '' trinomialWitnessSet))
      (subset_convexHull ℝ (natToRealVec '' trinomialWitnessSet) ⟨I, hI, rfl⟩)
      (subset_convexHull ℝ (natToRealVec '' trinomialWitnessSet)
        ⟨![1, 1], by simp [trinomialWitnessSet], rfl⟩)
      ht0 (sub_nonneg.2 ht1) (add_sub_cancel t 1), fun j ↦ by fin_cases j <;> assumption⟩
  constructor
  · intro hx
    have hsub : natToRealVec '' trinomialWitnessSet ⊆
        {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 3 ≤ y 0 + 2 * y 1 ∧ 3 ≤ 2 * y 0 + y 1} := by
      rintro _ ⟨I, hI, rfl⟩; rcases hI with rfl | rfl | rfl <;> norm_num [natToRealVec_apply]
    have hconv : Convex ℝ
        {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 3 ≤ y 0 + 2 * y 1 ∧ 3 ≤ 2 * y 0 + y 1} := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      refine ⟨add_nonneg (mul_nonneg ha hy₁.1) (mul_nonneg hb hy₂.1),
        add_nonneg (mul_nonneg ha hy₁.2.1) (mul_nonneg hb hy₂.2.1), ?_, ?_⟩
      · calc 3 = a * 3 + b * 3 := by linear_combination 3 * hab.symm
          _ ≤ a * (y₁ 0 + 2 * y₁ 1) + b * (y₂ 0 + 2 * y₂ 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hy₁.2.2.1 ha)
              (mul_le_mul_of_nonneg_left hy₂.2.2.1 hb)
          _ = (a • y₁ + b • y₂) 0 + 2 * (a • y₁ + b • y₂) 1 := by simp; ring
      · calc 3 = a * 3 + b * 3 := by linear_combination 3 * hab.symm
          _ ≤ a * (2 * y₁ 0 + y₁ 1) + b * (2 * y₂ 0 + y₂ 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hy₁.2.2.2 ha)
              (mul_le_mul_of_nonneg_left hy₂.2.2.2 hb)
          _ = 2 * (a • y₁ + b • y₂) 0 + (a • y₁ + b • y₂) 1 := by simp; ring
    obtain ⟨a, ha, hax⟩ := mem_realNewtonPolyhedron_iff.1 hx
    have ha' := convexHull_min hsub hconv ha
    exact ⟨ha'.1.trans (hax 0), ha'.2.1.trans (hax 1), by linarith [ha'.2.2.1, hax 0, hax 1],
      by linarith [ha'.2.2.2, hax 0, hax 1]⟩
  · rintro ⟨hx0, hx1, hl1, hl2⟩
    by_cases h30 : 3 ≤ x 0
    · exact hge (I := ![3, 0]) (by simp [trinomialWitnessSet]) (by simpa) (by simpa)
    · by_cases h03 : 3 ≤ x 1
      · exact hge (I := ![0, 3]) (by simp [trinomialWitnessSet]) (by simpa) (by simpa)
      · by_cases h11 : 1 ≤ x 0 ∧ 1 ≤ x 1
        · exact hge (I := ![1, 1]) (by simp [trinomialWitnessSet])
            (by simpa using h11.1) (by simpa using h11.2)
        · by_cases hx1_lt1 : x 1 < 1
          · exact hseg (I := ![3, 0]) (by simp [trinomialWitnessSet]) (t := 1 - x 1)
              (by linarith) (by linarith)
              (by simp [natToRealVec_apply]; linarith) (by simp [natToRealVec_apply])
          · have hx0_lt1 : x 0 < 1 := by by_contra h; exact h11 ⟨not_lt.1 h, not_lt.1 hx1_lt1⟩
            exact hseg (I := ![0, 3]) (by simp [trinomialWitnessSet]) (t := 1 - x 0)
              (by linarith) (by linarith)
              (by simp [natToRealVec_apply]) (by simp [natToRealVec_apply]; linarith)

private lemma dualConeOfPoint_trinomial_aux (v x : Fin 2 → ℝ)
    (hx : ∀ y ∈ realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet), v ⬝ᵥ x ≤ v ⬝ᵥ y) :
    v ⬝ᵥ x ≤ v ⬝ᵥ ![3, 0] ∧ v ⬝ᵥ x ≤ v ⬝ᵥ ![1, 1] ∧ v ⬝ᵥ x ≤ v ⬝ᵥ ![0, 3] :=
  ⟨hx _ ((mem_realNewtonPolyhedron_trinomialWitness_iff (x := ![3, 0])).2 (by norm_num)),
   hx _ ((mem_realNewtonPolyhedron_trinomialWitness_iff (x := ![1, 1])).2 (by norm_num)),
   hx _ ((mem_realNewtonPolyhedron_trinomialWitness_iff (x := ![0, 3])).2 (by norm_num))⟩

private lemma hull_pair_induction {a b : Fin 2 → ℝ} (P : (Fin 2 → ℝ) → Prop) (ha : P a) (hb : P b)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : ℝ), 0 ≤ r → ∀ x, P x → P (r • x))
    {v : Fin 2 → ℝ} (hv : v ∈ PointedCone.hull ℝ ({a, b} : Set (Fin 2 → ℝ))) : P v := by
  induction hv using Submodule.span_induction with
  | mem _ hw => rcases hw with rfl | rfl <;> assumption
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx => exact hsmul r.1 r.2 x hx

/-- At `(3, 0)`, the inward normal cone of `Γ(B₂)` is `Cone((0, 1), (1, 2))`. -/
theorem dualConeOfPoint_trinomialWitness_30 :
    dualConeOfPoint (realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet)) ![3, 0] =
      PointedCone.hull ℝ ({![0, 1], ![1, 2]} : Set (Fin 2 → ℝ)) := by
  ext v; rw [mem_dualConeOfPoint]; constructor
  · rintro ⟨hv, hmin⟩
    obtain ⟨_, h11, _⟩ := dualConeOfPoint_trinomial_aux v ![3, 0] hmin
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h11
    have hcoeff : v = (v 1 - 2 * v 0) • (![0, 1] : Fin 2 → ℝ) + (v 0) • ![1, 2] := by
      ext i; fin_cases i <;> (dsimp; ring)
    rw [hcoeff]; exact Submodule.add_mem _ (PointedCone.smul_mem _ (by linarith)
      (PointedCone.subset_hull (by simp))) (PointedCone.smul_mem _ (mem_orthant.1 hv 0)
        (PointedCone.subset_hull (by simp)))
  · intro hv
    have hv' := hull_pair_induction (fun w ↦ 0 ≤ w 0 ∧ 2 * w 0 ≤ w 1) (by norm_num) (by norm_num)
      (by norm_num)
      (fun _ _ h1 h2 ↦ by simp only [Pi.add_apply]; exact ⟨add_nonneg h1.1 h2.1, by linarith⟩)
      (fun r hr _ h1 ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; exact ⟨mul_nonneg hr h1.1, by nlinarith⟩) hv
    refine ⟨mem_orthant.2 fun j ↦ ?_, fun y hy ↦ ?_⟩
    · fin_cases j
      · exact hv'.1
      · change 0 ≤ v 1; linarith [hv'.1, hv'.2]
    · obtain ⟨_, _, hl1, -⟩ := mem_realNewtonPolyhedron_trinomialWitness_iff.1 hy
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hv'.1, hv'.2]

/-- At `(1, 1)`, the inward normal cone of `Γ(B₂)` is `Cone((1, 2), (2, 1))`. -/
theorem dualConeOfPoint_trinomialWitness_11 :
    dualConeOfPoint (realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet)) ![1, 1] =
      PointedCone.hull ℝ ({![1, 2], ![2, 1]} : Set (Fin 2 → ℝ)) := by
  ext v; rw [mem_dualConeOfPoint]; constructor
  · rintro ⟨_, hmin⟩
    obtain ⟨h30, _, h03⟩ := dualConeOfPoint_trinomial_aux v ![1, 1] hmin
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h30 h03
    have hcoeff : v = ((2 * v 1 - v 0) / 3) • (![1, 2] : Fin 2 → ℝ) +
        ((2 * v 0 - v 1) / 3) • ![2, 1] := by ext i; fin_cases i <;> (dsimp; ring)
    rw [hcoeff]; exact Submodule.add_mem _ (PointedCone.smul_mem _ (by linarith)
      (PointedCone.subset_hull (by simp))) (PointedCone.smul_mem _ (by linarith)
        (PointedCone.subset_hull (by simp)))
  · intro hv
    have hv' := hull_pair_induction
      (fun w ↦ 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 1 ≤ 2 * w 0 ∧ w 0 ≤ 2 * w 1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ h1 h2 ↦ by
        simp only [Pi.add_apply]
        exact ⟨add_nonneg h1.1 h2.1, add_nonneg h1.2.1 h2.2.1, by linarith, by linarith⟩)
      (fun r hr _ h1 ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        exact ⟨mul_nonneg hr h1.1, mul_nonneg hr h1.2.1, by nlinarith, by nlinarith⟩) hv
    refine ⟨mem_orthant.2 fun j ↦ ?_, fun y hy ↦ ?_⟩
    · fin_cases j
      · exact hv'.1
      · exact hv'.2.1
    · obtain ⟨_, _, hl1, hl2⟩ := mem_realNewtonPolyhedron_trinomialWitness_iff.1 hy
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hlin : (2 * v 1 - v 0) * (y 0 + 2 * y 1 - 3) +
          (2 * v 0 - v 1) * (2 * y 0 + y 1 - 3) =
          3 * (v 0 * y 0 + v 1 * y 1 - (v 0 * 1 + v 1 * 1)) := by ring
      nlinarith [hv'.2.2.1, hv'.2.2.2]

/-- At `(0, 3)`, the inward normal cone of `Γ(B₂)` is `Cone((2, 1), (1, 0))`. -/
theorem dualConeOfPoint_trinomialWitness_03 :
    dualConeOfPoint (realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet)) ![0, 3] =
      PointedCone.hull ℝ ({![2, 1], ![1, 0]} : Set (Fin 2 → ℝ)) := by
  ext v; rw [mem_dualConeOfPoint]; constructor
  · rintro ⟨hv, hmin⟩
    obtain ⟨_, h11, _⟩ := dualConeOfPoint_trinomial_aux v ![0, 3] hmin
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h11
    have hcoeff : v = (v 1) • (![2, 1] : Fin 2 → ℝ) + (v 0 - 2 * v 1) • ![1, 0] := by
      ext i; fin_cases i <;> (dsimp; ring)
    rw [hcoeff]; exact Submodule.add_mem _ (PointedCone.smul_mem _ (mem_orthant.1 hv 1)
      (PointedCone.subset_hull (by simp))) (PointedCone.smul_mem _ (by linarith)
        (PointedCone.subset_hull (by simp)))
  · intro hv
    have hv' := hull_pair_induction (fun w ↦ 0 ≤ w 1 ∧ 2 * w 1 ≤ w 0) (by norm_num) (by norm_num)
      (by norm_num)
      (fun _ _ h1 h2 ↦ by simp only [Pi.add_apply]; exact ⟨add_nonneg h1.1 h2.1, by linarith⟩)
      (fun r hr _ h1 ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; exact ⟨mul_nonneg hr h1.1, by nlinarith⟩) hv
    refine ⟨mem_orthant.2 fun j ↦ ?_, fun y hy ↦ ?_⟩
    · fin_cases j
      · change 0 ≤ v 0; linarith [hv'.1, hv'.2]
      · exact hv'.1
    · obtain ⟨_, _, -, hl2⟩ := mem_realNewtonPolyhedron_trinomialWitness_iff.1 hy
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hv'.1, hv'.2]

/-- For `v = (1, 1)`, `dualSupportMin` on `Γ(B₂)` equals `2`. -/
theorem dualSupportMin_trinomialWitness_11 (hv : (![1, 1] : Fin 2 → ℝ) ∈ orthant 2) :
    dualSupportMin trinomialWitnessSet_nonempty hv = 2 := by
  refine le_antisymm ?_ ?_
  · have := le_dotProduct_of_mem trinomialWitnessSet_nonempty hv
      ((mem_realNewtonPolyhedron_trinomialWitness_iff (x := ![1, 1])).2 (by norm_num))
    norm_num [dotProduct, Fin.sum_univ_two] at this; exact this
  · obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_dualSupportMin trinomialWitnessSet_nonempty hv
    obtain ⟨_, _, hl1, hl2⟩ := mem_realNewtonPolyhedron_trinomialWitness_iff.1 hx
    rw [← hxeq]; simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- For `v = (1, 1)`, the minimizing face of `Γ(B₂)` is `{(1, 1)}`. -/
theorem newtonFaceOfVector_trinomialWitness_11 :
    newtonFaceOfVector (realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet)) ![1, 1] =
      {![1, 1]} := by
  have hv : (![1, 1] : Fin 2 → ℝ) ∈ orthant 2 :=
    mem_orthant.2 fun j ↦ by fin_cases j <;> norm_num
  ext x
  rw [mem_newtonFaceOfVector_iff_dotProduct_eq_dualSupportMin trinomialWitnessSet_nonempty hv,
    dualSupportMin_trinomialWitness_11 hv, mem_realNewtonPolyhedron_trinomialWitness_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, _, hl1, hl2⟩, hdot⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hdot
    ext i; fin_cases i <;> dsimp <;> linarith
  · rintro rfl; exact ⟨by norm_num, by norm_num [dotProduct, Fin.sum_univ_two]⟩

/-- For `v = (1, 2)`, the minimizing face of `Γ(B₂)` is the closed edge `[(3, 0), (1, 1)]`. -/
theorem newtonFaceOfVector_trinomialWitness_12 :
    newtonFaceOfVector (realNewtonPolyhedron 2 (natToRealVec '' trinomialWitnessSet)) ![1, 2] =
      segment ℝ ![3, 0] ![1, 1] := by
  have hv : (![1, 2] : Fin 2 → ℝ) ∈ orthant 2 :=
    mem_orthant.2 fun j ↦ by fin_cases j <;> norm_num
  have hmin : dualSupportMin trinomialWitnessSet_nonempty hv = 3 := by
    refine le_antisymm ?_ ?_
    · have := le_dotProduct_of_mem trinomialWitnessSet_nonempty hv
        ((mem_realNewtonPolyhedron_trinomialWitness_iff (x := ![3, 0])).2 (by norm_num))
      norm_num [dotProduct, Fin.sum_univ_two] at this; exact this
    · obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_dualSupportMin trinomialWitnessSet_nonempty hv
      obtain ⟨_, _, hl1, _⟩ := mem_realNewtonPolyhedron_trinomialWitness_iff.1 hx
      rw [← hxeq]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  ext x
  rw [mem_newtonFaceOfVector_iff_dotProduct_eq_dualSupportMin trinomialWitnessSet_nonempty hv, hmin,
    mem_realNewtonPolyhedron_trinomialWitness_iff, segment_eq_image]
  constructor
  · rintro ⟨⟨_, hx1, hl1, _⟩, hdot⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hdot
    refine ⟨x 1, ⟨hx1, by linarith⟩, ?_⟩
    ext i; fin_cases i
    · simp; linarith
    · simp
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The dual fan of `trinomialWitnessSet` is not complete. -/
theorem not_isComplete_newtonDualFan_trinomialWitness :
    ¬ (newtonDualFan trinomialWitnessSet_nonempty).IsComplete :=
  not_isComplete_newtonDualFan (by decide) trinomialWitnessSet_nonempty

end Witness

end NewtonPolyhedron
