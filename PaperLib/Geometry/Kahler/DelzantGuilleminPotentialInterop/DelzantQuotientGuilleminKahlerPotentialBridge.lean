module

public import PaperLib.Geometry.Toric.SymplecticPotentials
public import TauCeti.Geometry.Toric.Delzant.Quotient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Geometry.Toric.Delzant.Basic
import TauCeti.Geometry.Toric.Delzant.Level

/-!
# Delzant Quotient and Guillemin–Abreu Kähler Potential Bridge

Higher-dimensional interoperability bridge connecting the `TauCeti.Toric` Delzant polytope and
reduced-quotient API (`facetPairing`, `facetPolyhedron`, `activeSet`, `IsSmoothVertex`,
`IsDelzant`, `DelzantQuotient`, `reducedMomentMap`) with the `ToricSymplectic` Guillemin
potential, Legendre–Kähler duality, and `PaperLib.Geometry.Complex` action-angle Kähler
block algebra.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

All declarations live in `namespace Geometry.DelzantGuilleminPotentialInterop`:
- **Facet slack, interior, and Guillemin potential**: `facetSlack`, `delzantInterior`,
  `guilleminPotential`, `facetPairing_toricFacetPotential_eq`,
  `delzantInterior_eq_interior_facetPolyhedron`,
  `reducedMomentMap_mem_delzantInterior_iff_forall_ne_zero`,
  `vadd_eq_self_iff_of_reducedMomentMap_mem_delzantInterior`.
- **Fréchet calculus, Hessian positive-definiteness, Abreu block Kähler identities, and strict
  convexity**: `guilleminGrad`, `hasFDerivAt_guilleminPotential`, `guilleminHessianForm`,
  `hasFDerivAt_guilleminGrad`, `guilleminHessianMatrix`, `delzantInterior_guilleminHessian_posDef`,
  `delzantInterior_toricBlockKahler_identities`, `strictConvexOn_toricFacetPotential`,
  `strictConvexOn_guilleminPotential`.
- **1D shifted-interval specialization and Legendre–Kähler complex coordinate identification**:
  `guilleminPotential_shifted_interval`, `guilleminIntervalLegendreInv`,
  `guilleminInterval_legendreDual_complexCoord`, `hasDerivAt_guilleminIntervalLegendreDual`,
  `hasDerivAt_deriv_guilleminIntervalLegendreDual`.
- **Smooth vertex ray decomposition and boundary logarithmic asymptotics**:
  `guilleminSmoothVertexRemainder`, `smoothVertex_guilleminRay_decomposition`,
  `contDiffAt_guilleminSmoothVertexRemainder`, `tendsto_guilleminPotential_smoothVertex_ray`,
  `tendsto_mul_guilleminHessianForm_smoothVertex_ray`.
- **Non-vacuity witnesses**: `unitInterval_delzantGuillemin_witness`,
  `fubiniStudy_legendreDual_witness`.
-/

public section

noncomputable section

open Filter Matrix Set TauCeti TauCeti.Toric ToricSymplectic PaperLib.Geometry.Complex
open scoped ContDiff Pointwise Topology

namespace Geometry.DelzantGuilleminPotentialInterop

/-! ### Section 1: Facet Slack, Delzant Interior, and Guillemin Symplectic Potential -/

section FacetSlackAndInterior

variable {ι N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (i : N →+ V) (u : ι → N) (c : ι → ℝ)

/-- The affine slack `⟨x, u j⟩ - c j` of a covector `x ∈ V*` relative to the `j`-th facet
half-space `{y | c j ≤ ⟨y, u j⟩}`. -/
def facetSlack (j : ι) (x : StrongDual ℝ V) : ℝ :=
  x (i (u j)) - c j

/-- Unfolding identity for `facetSlack`. -/
theorem facetSlack_def (j : ι) (x : StrongDual ℝ V) :
    facetSlack i u c j x = facetPairing i u j x - c j := by rw [facetPairing_apply]; rfl

/-- Pointwise evaluation formula for `facetSlack`. -/
@[simp, grind =]
theorem facetSlack_apply (j : ι) (x : StrongDual ℝ V) :
    facetSlack i u c j x = x (i (u j)) - c j := (rfl)

variable {i u c}

/-- Translating both the covector `x` and the support constants `c` by `y ∈ V*` leaves every
facet slack unchanged. -/
theorem facetSlack_add_shift (y : StrongDual ℝ V) (j : ι) (x : StrongDual ℝ V) :
    facetSlack i u (fun k ↦ c k + y (i (u k))) j (y + x) = facetSlack i u c j x := by
  simp only [facetSlack_apply, add_apply]; ring

/-- A covector lies in the facet polyhedron if and only if every facet slack is nonnegative. -/
theorem mem_facetPolyhedron_iff_facetSlack_nonneg {x : StrongDual ℝ V} :
    x ∈ facetPolyhedron i u c ↔ ∀ j, 0 ≤ facetSlack i u c j x := by
  simp only [mem_facetPolyhedron, facetSlack_apply, sub_nonneg]

/-- A facet constraint is active at `x` if and only if its facet slack vanishes at `x`. -/
theorem mem_activeSet_iff_facetSlack_eq_zero {x : StrongDual ℝ V} {j : ι} :
    j ∈ activeSet (facetPairing i u) c x ↔ facetSlack i u c j x = 0 := by
  simp only [mem_activeSet, facetPairing_apply, facetSlack_apply, sub_eq_zero]

/-- At any point of the facet polyhedron, a facet slack is strictly positive if and only if the
facet is inactive there. -/
theorem facetSlack_pos_iff_of_mem_facetPolyhedron {x : StrongDual ℝ V}
    (hx : x ∈ facetPolyhedron i u c) {j : ι} :
    0 < facetSlack i u c j x ↔ j ∉ activeSet (facetPairing i u) c x := by
  have hnn : 0 ≤ facetSlack i u c j x := mem_facetPolyhedron_iff_facetSlack_nonneg.mp hx j
  rw [mem_activeSet_iff_facetSlack_eq_zero]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne hnn (Ne.symm h)⟩

/-- On the Delzant quotient, the `j`-th facet slack at the reduced moment value of `[z]` equals
the half squared modulus `(|q_j|² + |p_j|²) / 2`. -/
theorem facetSlack_reducedMomentMap_mk [Fintype ι] [FiniteDimensional ℝ V]
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (x : delzantLevel i u c) (j : ι) :
    facetSlack i u c j (DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk x)) =
      ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
        (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 := by
  rw [facetSlack_apply, DelzantQuotient.reducedMomentMap_mk_apply]; ring

/-- Every facet slack composed with the reduced moment map is invariant under the residual torus
action on the Delzant quotient. -/
theorem facetSlack_reducedMomentMap_vadd [Fintype ι] [FiniteDimensional ℝ V]
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (θ : (ι → AddCircle (2 * Real.pi)) ⧸ (facetTorusHom i u (2 * Real.pi)).ker)
    (q : DelzantQuotient i u c) (j : ι) :
    facetSlack i u c j (DelzantQuotient.reducedMomentMap hβ (θ +ᵥ q)) =
      facetSlack i u c j (DelzantQuotient.reducedMomentMap hβ q) := by
  rw [DelzantQuotient.reducedMomentMap_vadd]

variable (i u c) in
/-- The open polytope interior `{x ∈ V* | ∀ j, 0 < facetSlack i u c j x}` where every facet
inequality is strict. -/
def delzantInterior : Set (StrongDual ℝ V) :=
  {x | ∀ j, 0 < facetSlack i u c j x}

/-- Unfolding identity for `delzantInterior`. -/
theorem delzantInterior_def (i : N →+ V) (u : ι → N) (c : ι → ℝ) :
    delzantInterior i u c = {x | ∀ j, 0 < facetSlack i u c j x} := (rfl)

/-- Membership in `delzantInterior` means every facet constraint is strictly satisfied. -/
@[simp]
theorem mem_delzantInterior_iff {x : StrongDual ℝ V} :
    x ∈ delzantInterior i u c ↔ ∀ j, c j < x (i (u j)) := by
  simp only [delzantInterior_def, mem_ofPred_eq, facetSlack_apply, sub_pos]

/-- Every point of `delzantInterior` lies in `facetPolyhedron`. -/
theorem delzantInterior_subset_facetPolyhedron :
    delzantInterior i u c ⊆ facetPolyhedron i u c := fun _ hx ↦
  mem_facetPolyhedron.2 fun j ↦ (mem_delzantInterior_iff.1 hx j).le

/-- No facet constraint is active at any point of `delzantInterior`. -/
theorem activeSet_eq_empty_of_mem_delzantInterior {x : StrongDual ℝ V}
    (hx : x ∈ delzantInterior i u c) :
    activeSet (facetPairing i u) c x = ∅ :=
  eq_empty_of_forall_notMem fun j hj ↦
    (mem_delzantInterior_iff.1 hx j).ne'
      (by simpa only [facetPairing_apply] using mem_activeSet.1 hj)

/-- A point lies in `delzantInterior` if and only if it belongs to `facetPolyhedron` with empty
active facet set. -/
theorem mem_delzantInterior_iff_activeSet_eq_empty {x : StrongDual ℝ V} :
    x ∈ delzantInterior i u c ↔
      x ∈ facetPolyhedron i u c ∧ activeSet (facetPairing i u) c x = ∅ := by
  refine ⟨fun hx ↦ ⟨delzantInterior_subset_facetPolyhedron hx,
    activeSet_eq_empty_of_mem_delzantInterior hx⟩, ?_⟩
  rintro ⟨hx, hact⟩
  rw [mem_delzantInterior_iff]
  intro j
  refine lt_of_le_of_ne (mem_facetPolyhedron.1 hx j) fun h ↦ ?_
  have hj : j ∈ activeSet (facetPairing i u) c x :=
    mem_activeSet.2 (by simpa only [facetPairing_apply] using h.symm)
  rw [hact] at hj
  exact notMem_empty j hj

/-- For finitely many facets, `delzantInterior` is an open subset of `V*`. -/
theorem isOpen_delzantInterior [Finite ι] : IsOpen (delzantInterior i u c) := by
  have hEq : delzantInterior i u c = ⋂ j, {x : StrongDual ℝ V | c j < x (i (u j))} := by
    ext x
    simp only [mem_delzantInterior_iff, mem_iInter, mem_ofPred_eq]
  rw [hEq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (ContinuousLinearMap.apply ℝ ℝ (i (u j))).continuous

/-- The strict interior `delzantInterior` is convex. -/
theorem convex_delzantInterior : Convex ℝ (delzantInterior i u c) := by
  intro x hx y hy a b ha hb hab
  rw [mem_delzantInterior_iff] at hx hy ⊢
  intro j
  have h1 : a * c j ≤ a * x (i (u j)) := mul_le_mul_of_nonneg_left (hx j).le ha
  have h2 : b * c j ≤ b * y (i (u j)) := mul_le_mul_of_nonneg_left (hy j).le hb
  have hstrict : a * c j + b * c j < a * x (i (u j)) + b * y (i (u j)) := by
    rcases ha.eq_or_lt with rfl | ha'
    · have hb' : 0 < b := by linarith
      exact add_lt_add_of_le_of_lt h1 (mul_lt_mul_of_pos_left (hy j) hb')
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx j) ha') h2
  calc
    c j = a * c j + b * c j := by rw [← add_mul, hab, one_mul]
    _ < a * x (i (u j)) + b * y (i (u j)) := hstrict
    _ = (a • x + b • y) (i (u j)) := by simp

/-- Translating the support constants by `y ∈ V*` translates `delzantInterior` by `y`. -/
theorem delzantInterior_add_shift (y : StrongDual ℝ V) :
    delzantInterior i u (fun j ↦ c j + y (i (u j))) = y +ᵥ delzantInterior i u c := by
  ext x
  simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_delzantInterior_iff,
    add_apply, neg_apply]
  exact ⟨fun h j ↦ by linarith [h j], fun h j ↦ by linarith [h j]⟩

/-- Every Delzant polytope for an injective lattice map has nonempty strict interior. -/
theorem nonempty_delzantInterior_of_isDelzant [Finite ι] [FiniteDimensional ℝ V]
    (hΔ : IsDelzant i u c) (hi : Function.Injective i) :
    (delzantInterior i u c).Nonempty := by
  obtain ⟨x, hx, hact⟩ := hΔ.exists_activeSet_eq_empty hi
  exact ⟨x, mem_delzantInterior_iff_activeSet_eq_empty.2 ⟨hx, hact⟩⟩

/-- When every real facet normal `i (u j)` is nonzero and `ι` is finite, `delzantInterior`
coincides with the topological interior of `facetPolyhedron`. -/
theorem delzantInterior_eq_interior_facetPolyhedron [Finite ι] (hu : ∀ j, i (u j) ≠ 0) :
    delzantInterior i u c = interior (facetPolyhedron i u c) := by
  refine Subset.antisymm
    (interior_maximal delzantInterior_subset_facetPolyhedron isOpen_delzantInterior) ?_
  intro x hx
  rw [mem_delzantInterior_iff]
  intro j
  obtain ⟨w, hw⟩ := SeparatingDual.exists_eq_one (R := ℝ) (hu j)
  have hcont : ContinuousAt (fun t : ℝ ↦ x - t • w) 0 :=
    (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
  have hmem : facetPolyhedron i u c ∈ 𝓝 (x - (0 : ℝ) • w) := by
    simpa using mem_interior_iff_mem_nhds.1 hx
  have hev : ∀ᶠ t : ℝ in 𝓝 0, x - t • w ∈ facetPolyhedron i u c :=
    hcont.preimage_mem_nhds hmem
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have ht_pos : 0 < ε / 2 := half_pos hε
  have ht_mem : x - (ε / 2) • w ∈ facetPolyhedron i u c := by
    refine hball (y := ε / 2) ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    linarith
  have hineq := mem_facetPolyhedron.1 ht_mem j
  simp only [sub_apply, smul_apply, smul_eq_mul, hw, mul_one] at hineq
  linarith

/-- A point `[z]` of the Delzant quotient maps into `delzantInterior` if and only if every
complex coordinate `z_j = q_j + i p_j` is nonzero. -/
theorem reducedMomentMap_mem_delzantInterior_iff_forall_ne_zero [Fintype ι] [FiniteDimensional ℝ V]
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (x : delzantLevel i u c) :
    DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk x) ∈ delzantInterior i u c ↔
      ∀ j, (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ≠ 0 ∨
        (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ≠ 0 := by
  rw [delzantInterior_def, mem_ofPred_eq]
  refine forall_congr' fun j ↦ ?_
  rw [facetSlack_reducedMomentMap_mk hβ x j]
  set q := (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j
  set p := (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j
  constructor
  · intro h
    by_contra h0
    push Not at h0
    rw [h0.1, h0.2] at h
    norm_num at h
  · rintro (hq | hp)
    · have h1 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
      linarith [sq_nonneg p]
    · have h2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
      linarith [sq_nonneg q]

/-- The residual torus acts freely on every point of the Delzant quotient lying over
`delzantInterior`. -/
theorem vadd_eq_self_iff_of_reducedMomentMap_mem_delzantInterior [Fintype ι] [FiniteDimensional ℝ V]
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    {q : DelzantQuotient i u c}
    (hq : DelzantQuotient.reducedMomentMap hβ q ∈ delzantInterior i u c)
    {θ : (ι → AddCircle (2 * Real.pi)) ⧸ (facetTorusHom i u (2 * Real.pi)).ker} :
    θ +ᵥ q = q ↔ θ = 0 :=
  DelzantQuotient.vadd_eq_self_iff_of_activeSet_eq_empty hβ
    (activeSet_eq_empty_of_mem_delzantInterior hq)

variable [Fintype ι] (i u c) in
/-- The canonical Guillemin symplectic potential
`g_Δ(x) = ∑_j (1 / 2) * (⟨x, u_j⟩ - c_j) * log (⟨x, u_j⟩ - c_j)` associated to a finite facet
presentation `(i, u, c)`. -/
def guilleminPotential (x : StrongDual ℝ V) : ℝ :=
  ∑ j, toricFacetPotential (facetSlack i u c j x)

/-- Unfolding identity for `guilleminPotential`. -/
theorem guilleminPotential_def [Fintype ι] (i : N →+ V) (u : ι → N) (c : ι → ℝ)
    (x : StrongDual ℝ V) :
    guilleminPotential i u c x = ∑ j, toricFacetPotential (facetSlack i u c j x) := (rfl)

/-- Explicit facet-pairing expansion of the Guillemin symplectic potential. -/
theorem facetPairing_toricFacetPotential_eq [Fintype ι] (i : N →+ V) (u : ι → N) (c : ι → ℝ)
    (x : StrongDual ℝ V) :
    guilleminPotential i u c x =
      ∑ j, (1 / 2 : ℝ) * (facetPairing i u j x - c j) *
        Real.log (facetPairing i u j x - c j) := by
  simp only [guilleminPotential_def, toricFacetPotential_def, facetSlack_def]

/-- The Guillemin symplectic potential is globally continuous on `V*`. -/
theorem continuous_guilleminPotential [Fintype ι] :
    Continuous (guilleminPotential i u c) := by
  have hfun : guilleminPotential i u c =
      fun x ↦ ∑ j, toricFacetPotential (x (i (u j)) - c j) := by
    funext x
    simp only [guilleminPotential_def, facetSlack_apply]
  rw [hfun]
  exact continuous_finsetSum _ fun j _ ↦
    continuous_toricFacetPotential.comp
      ((ContinuousLinearMap.apply ℝ ℝ (i (u j))).continuous.sub continuous_const)

/-- Translating both the covector and the support constants by `y ∈ V*` leaves `guilleminPotential`
invariant. -/
theorem guilleminPotential_add_shift [Fintype ι] (y x : StrongDual ℝ V) :
    guilleminPotential i u (fun j ↦ c j + y (i (u j))) (y + x) =
      guilleminPotential i u c x := by
  simp only [guilleminPotential_def, facetSlack_add_shift]

/-- Pulling back `guilleminPotential` along the reduced moment map expresses it directly in terms
of the half squared moduli of a level-set representative. -/
theorem guilleminPotential_reducedMomentMap_mk [Fintype ι] [FiniteDimensional ℝ V]
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (x : delzantLevel i u c) :
    guilleminPotential i u c (DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk x)) =
      ∑ j, toricFacetPotential
        (((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
          (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2) := by
  simp only [guilleminPotential_def, facetSlack_reducedMomentMap_mk]

/-- The pullback of `guilleminPotential` to the Delzant quotient is invariant under the residual
torus action. -/
theorem guilleminPotential_reducedMomentMap_vadd [Fintype ι] [FiniteDimensional ℝ V]
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (θ : (ι → AddCircle (2 * Real.pi)) ⧸ (facetTorusHom i u (2 * Real.pi)).ker)
    (q : DelzantQuotient i u c) :
    guilleminPotential i u c (DelzantQuotient.reducedMomentMap hβ (θ +ᵥ q)) =
      guilleminPotential i u c (DelzantQuotient.reducedMomentMap hβ q) := by
  rw [DelzantQuotient.reducedMomentMap_vadd]

end FacetSlackAndInterior

/-! ### Section 2: Fréchet Gradient, Hessian, Positive-Definiteness, and Strict Convexity -/

section FrechetCalculusAndHessian

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (i : N →+ V) (u : ι → N) (c : ι → ℝ)

/-- The Fréchet gradient of the Guillemin symplectic potential on `delzantInterior`, given by
`∑_j (1 / 2) * (log (⟨x, u_j⟩ - c_j) + 1) • ev_{i (u_j)}`. -/
def guilleminGrad (x : StrongDual ℝ V) : StrongDual ℝ V →L[ℝ] ℝ :=
  ∑ j, ((1 / 2 : ℝ) * (Real.log (facetSlack i u c j x) + 1)) •
    ContinuousLinearMap.apply ℝ ℝ (i (u j))

/-- Unfolding identity for `guilleminGrad`. -/
theorem guilleminGrad_def (x : StrongDual ℝ V) :
    guilleminGrad i u c x =
      ∑ j, ((1 / 2 : ℝ) * (Real.log (facetSlack i u c j x) + 1)) •
        ContinuousLinearMap.apply ℝ ℝ (i (u j)) := (rfl)

/-- Pointwise evaluation formula for `guilleminGrad`. -/
@[simp, grind =]
theorem guilleminGrad_apply (x w : StrongDual ℝ V) :
    guilleminGrad i u c x w =
      ∑ j, (1 / 2 : ℝ) * (Real.log (x (i (u j)) - c j) + 1) * w (i (u j)) := by
  simp only [guilleminGrad_def, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.apply_apply, facetSlack_apply, smul_eq_mul]

variable {i u c}

/-- At every interior point `x ∈ delzantInterior`, `guilleminPotential` is Fréchet differentiable
with derivative `guilleminGrad i u c x`. -/
theorem hasFDerivAt_guilleminPotential {x : StrongDual ℝ V} (hx : x ∈ delzantInterior i u c) :
    HasFDerivAt (guilleminPotential i u c) (guilleminGrad i u c x) x := by
  have hfun : guilleminPotential i u c =
      fun y ↦ ∑ j, toricFacetPotential (facetSlack i u c j y) := rfl
  rw [hfun, guilleminGrad_def]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hpos : 0 < facetSlack i u c j x := sub_pos.2 (mem_delzantInterior_iff.1 hx j)
  have hlin : HasFDerivAt (fun y : StrongDual ℝ V ↦ facetSlack i u c j y)
      (ContinuousLinearMap.apply ℝ ℝ (i (u j))) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (i (u j))).hasFDerivAt).sub_const (c j)
  exact (hasDerivAt_toricFacetPotential hpos).comp_hasFDerivAt x hlin

/-- Explicit Fréchet derivative formula for `guilleminPotential` on `delzantInterior`. -/
theorem fderiv_guilleminPotential {x : StrongDual ℝ V} (hx : x ∈ delzantInterior i u c) :
    fderiv ℝ (guilleminPotential i u c) x = guilleminGrad i u c x :=
  (hasFDerivAt_guilleminPotential hx).fderiv

variable (i u c)

/-- The Hessian bilinear form of `guilleminPotential` at `x`, represented as a continuous linear
map `V* →L[ℝ] (V* →L[ℝ] ℝ)`. -/
def guilleminHessianForm (x : StrongDual ℝ V) :
    StrongDual ℝ V →L[ℝ] (StrongDual ℝ V →L[ℝ] ℝ) :=
  ∑ j, (2 * facetSlack i u c j x)⁻¹ •
    (ContinuousLinearMap.apply ℝ ℝ (i (u j))).smulRight
      (ContinuousLinearMap.apply ℝ ℝ (i (u j)))

/-- Unfolding identity for `guilleminHessianForm`. -/
theorem guilleminHessianForm_def (x : StrongDual ℝ V) :
    guilleminHessianForm i u c x =
      ∑ j, (2 * facetSlack i u c j x)⁻¹ •
        (ContinuousLinearMap.apply ℝ ℝ (i (u j))).smulRight
          (ContinuousLinearMap.apply ℝ ℝ (i (u j))) := (rfl)

/-- Pointwise evaluation formula for `guilleminHessianForm`. -/
@[simp, grind =]
theorem guilleminHessianForm_apply (x v w : StrongDual ℝ V) :
    guilleminHessianForm i u c x v w =
      ∑ j, (2 * (x (i (u j)) - c j))⁻¹ * (v (i (u j)) * w (i (u j))) := by
  simp only [guilleminHessianForm_def, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.apply_apply, facetSlack_apply,
    smul_eq_mul]

variable {i u c}

/-- Symmetry of the Guillemin Hessian bilinear form. -/
theorem guilleminHessianForm_symm (x v w : StrongDual ℝ V) :
    guilleminHessianForm i u c x v w = guilleminHessianForm i u c x w v := by
  simp only [guilleminHessianForm_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semi-definiteness of `guilleminHessianForm` at every interior point. -/
theorem guilleminHessianForm_self_nonneg {x : StrongDual ℝ V} (hx : x ∈ delzantInterior i u c)
    (w : StrongDual ℝ V) :
    0 ≤ guilleminHessianForm i u c x w w := by
  rw [guilleminHessianForm_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hpos : 0 < x (i (u j)) - c j := sub_pos.2 (mem_delzantInterior_iff.1 hx j)
  exact mul_nonneg (inv_nonneg.2 (by linarith)) (mul_self_nonneg _)

/-- When the real facet normals span `V`, `guilleminHessianForm` is strictly positive on every
nonzero direction `w ∈ V*` at every interior point `x ∈ delzantInterior`. -/
theorem guilleminHessianForm_self_pos
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    {x : StrongDual ℝ V} (hx : x ∈ delzantInterior i u c)
    {w : StrongDual ℝ V} (hw : w ≠ 0) :
    0 < guilleminHessianForm i u c x w w := by
  have hex : ∃ j : ι, w (i (u j)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hw
    ext v
    obtain ⟨t, rfl⟩ := hβ v
    simp [Fintype.linearCombination_apply, hall]
  obtain ⟨j₀, hj₀⟩ := hex
  rw [guilleminHessianForm_apply]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · have hpos : 0 < x (i (u j)) - c j := sub_pos.2 (mem_delzantInterior_iff.1 hx j)
    exact mul_nonneg (inv_nonneg.2 (by linarith)) (mul_self_nonneg _)
  · have hpos : 0 < x (i (u j₀)) - c j₀ := sub_pos.2 (mem_delzantInterior_iff.1 hx j₀)
    exact mul_pos (inv_pos.2 (by linarith)) (mul_self_pos.2 hj₀)

/-- At every interior point `x ∈ delzantInterior`, `guilleminGrad` is Fréchet differentiable with
derivative `guilleminHessianForm i u c x`. -/
theorem hasFDerivAt_guilleminGrad {x : StrongDual ℝ V} (hx : x ∈ delzantInterior i u c) :
    HasFDerivAt (guilleminGrad i u c) (guilleminHessianForm i u c x) x := by
  have hfun : guilleminGrad i u c =
      fun y ↦ ∑ j, ((1 / 2 : ℝ) * (Real.log (facetSlack i u c j y) + 1)) •
        ContinuousLinearMap.apply ℝ ℝ (i (u j)) := rfl
  rw [hfun, guilleminHessianForm_def]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hpos : 0 < facetSlack i u c j x := sub_pos.2 (mem_delzantInterior_iff.1 hx j)
  have hlin : HasFDerivAt (fun y : StrongDual ℝ V ↦ facetSlack i u c j y)
      (ContinuousLinearMap.apply ℝ ℝ (i (u j))) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (i (u j))).hasFDerivAt).sub_const (c j)
  have houter : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.log t + 1))
      (2 * facetSlack i u c j x)⁻¹ (facetSlack i u c j x) := by
    have hd := ((Real.hasDerivAt_log hpos.ne').add_const (1 : ℝ)).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    field_simp [hpos.ne']
  have hcoeff := houter.comp_hasFDerivAt x hlin
  have hsmul := hcoeff.smul_const (ContinuousLinearMap.apply ℝ ℝ (i (u j)))
  refine hsmul.congr_fderiv ?_
  ext v w
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.apply_apply,
    facetSlack_apply, smul_eq_mul]
  ring

/-- The Hessian matrix of `guilleminPotential` at `x` with respect to a basis `b` of `V*`. -/
def guilleminHessianMatrix {κ : Type*} (b : Module.Basis κ ℝ (StrongDual ℝ V))
    (i : N →+ V) (u : ι → N) (c : ι → ℝ) (x : StrongDual ℝ V) : Matrix κ κ ℝ :=
  Matrix.of fun p q ↦ guilleminHessianForm i u c x (b p) (b q)

/-- Unfolding identity for `guilleminHessianMatrix`. -/
theorem guilleminHessianMatrix_def {κ : Type*} (b : Module.Basis κ ℝ (StrongDual ℝ V))
    (i : N →+ V) (u : ι → N) (c : ι → ℝ) (x : StrongDual ℝ V) :
    guilleminHessianMatrix b i u c x =
      Matrix.of fun p q ↦ guilleminHessianForm i u c x (b p) (b q) := (rfl)

/-- Entrywise evaluation formula for `guilleminHessianMatrix`. -/
@[simp, grind =]
theorem guilleminHessianMatrix_apply {κ : Type*} (b : Module.Basis κ ℝ (StrongDual ℝ V))
    (i : N →+ V) (u : ι → N) (c : ι → ℝ) (x : StrongDual ℝ V) (p q : κ) :
    guilleminHessianMatrix b i u c x p q = guilleminHessianForm i u c x (b p) (b q) := (rfl)

/-- **Positive definiteness of the Guillemin Hessian on any Delzant polytope interior.**
For a Delzant polytope `(i, u, c)` with integral lattice `i` and any finite basis `b` of `V*`,
the Hessian matrix `guilleminHessianMatrix b i u c x` is symmetric positive definite at every
`x ∈ delzantInterior i u c`. -/
theorem delzantInterior_guilleminHessian_posDef {κ : Type*}
    (b : Module.Basis κ ℝ (StrongDual ℝ V)) (hΔ : IsDelzant i u c)
    (hi : IsIntegralLattice i) {x : StrongDual ℝ V} (hx : x ∈ delzantInterior i u c) :
    (guilleminHessianMatrix b i u c x).PosDef := by
  have := hi.finiteDimensional
  have : Finite κ := Module.Finite.finite_basis b
  have := Fintype.ofFinite κ
  have hβ := surjective_linearCombination_real hi.span_range_eq_top hΔ.surjective_linearCombination
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial, guilleminHessianMatrix_apply]
    exact guilleminHessianForm_symm x (b q) (b p)
  · set w : StrongDual ℝ V := ∑ p, v p • b p
    have hw : w ≠ 0 := fun hw0 ↦ hv <| funext fun p ↦
      Fintype.linearIndependent_iff.1 b.linearIndependent v hw0 p
    have hquad : star v ⬝ᵥ (guilleminHessianMatrix b i u c x) *ᵥ v =
        guilleminHessianForm i u c x w w := by
      simp only [w, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, smul_eq_mul, dotProduct, mulVec, star_trivial,
        guilleminHessianMatrix_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [guilleminHessianForm_symm x (b q) (b p)]
      ring
    rw [hquad]
    exact guilleminHessianForm_self_pos hβ hx hw

/-- **Abreu action-angle block Kähler identities on the interior of any Delzant polytope.**
Evaluating the action-angle block metric and almost complex structure at the Guillemin Hessian
matrix yields a positive-definite unimodular metric compatible with the canonical block
symplectic form. -/
theorem delzantInterior_toricBlockKahler_identities {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (StrongDual ℝ V)) (hΔ : IsDelzant i u c)
    (hi : IsIntegralLattice i) {x : StrongDual ℝ V} (hx : x ∈ delzantInterior i u c) :
    (toricBlockMetric (guilleminHessianMatrix b i u c x)).PosDef ∧
      (toricBlockMetric (guilleminHessianMatrix b i u c x)).det = 1 ∧
      toricBlockAlmostComplex (guilleminHessianMatrix b i u c x) ^ 2 = -1 ∧
      (toricBlockAlmostComplex (guilleminHessianMatrix b i u c x))ᵀ *
          toricBlockMetric (guilleminHessianMatrix b i u c x) *
          toricBlockAlmostComplex (guilleminHessianMatrix b i u c x) =
        toricBlockMetric (guilleminHessianMatrix b i u c x) ∧
      toricBlockMetric (guilleminHessianMatrix b i u c x) *
          toricBlockAlmostComplex (guilleminHessianMatrix b i u c x) =
        toricBlockSymplectic := by
  have hG := delzantInterior_guilleminHessian_posDef b hΔ hi hx
  have hdet : IsUnit (guilleminHessianMatrix b i u c x).det :=
    isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  exact ⟨toricBlockMetric_posDef hG, toricBlockMetric_det hdet, toricBlockAlmostComplex_sq hdet,
    toricBlockAlmostComplex_orthogonal hG, toricBlockMetric_mul_almostComplex hdet⟩

/-- The single-facet Guillemin entropy potential `l ↦ (1 / 2) * l * log l` is strictly convex on
`(0, ∞)`. -/
theorem strictConvexOn_toricFacetPotential :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) toricFacetPotential :=
  strictConvexOn_of_deriv2_pos' (convex_Ioi 0) continuous_toricFacetPotential.continuousOn
    fun _ hl ↦ deriv_deriv_toricFacetPotential_pos hl

/-- **Strict convexity of the Guillemin potential on any Delzant polytope interior.** -/
theorem strictConvexOn_guilleminPotential (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i) :
    StrictConvexOn ℝ (delzantInterior i u c) (guilleminPotential i u c) := by
  have := hi.finiteDimensional
  have hβ := surjective_linearCombination_real hi.span_range_eq_top hΔ.surjective_linearCombination
  refine ⟨convex_delzantInterior, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hdiff : ∃ j₀ : ι, facetSlack i u c j₀ x ≠ facetSlack i u c j₀ y := by
    by_contra hall
    push Not at hall
    apply hxy
    ext v
    obtain ⟨t, rfl⟩ := hβ v
    have hpt : ∀ j, x (i (u j)) = y (i (u j)) := fun j ↦ by
      have hj := hall j
      simp only [facetSlack_apply] at hj
      linarith
    simp [Fintype.linearCombination_apply, hpt]
  obtain ⟨j₀, hj₀⟩ := hdiff
  have hlin (j : ι) :
      facetSlack i u c j (a • x + b • y) =
        a * facetSlack i u c j x + b * facetSlack i u c j y := by
    simp only [facetSlack_apply, add_apply, smul_apply, smul_eq_mul]
    linear_combination c j * hab
  have hconv := strictConvexOn_toricFacetPotential.convexOn
  have hle : ∀ j ∈ (Finset.univ : Finset ι),
      toricFacetPotential (facetSlack i u c j (a • x + b • y)) ≤
        a * toricFacetPotential (facetSlack i u c j x) +
          b * toricFacetPotential (facetSlack i u c j y) := fun j _ ↦ by
    rw [hlin j]
    simpa only [smul_eq_mul, facetSlack_apply] using
      hconv.2 (sub_pos.2 (mem_delzantInterior_iff.1 hx j))
        (sub_pos.2 (mem_delzantInterior_iff.1 hy j)) ha.le hb.le hab
  have hlt : toricFacetPotential (facetSlack i u c j₀ (a • x + b • y)) <
      a * toricFacetPotential (facetSlack i u c j₀ x) +
        b * toricFacetPotential (facetSlack i u c j₀ y) := by
    rw [hlin j₀]
    simpa only [smul_eq_mul, facetSlack_apply] using
      strictConvexOn_toricFacetPotential.2
        (sub_pos.2 (mem_delzantInterior_iff.1 hx j₀))
        (sub_pos.2 (mem_delzantInterior_iff.1 hy j₀)) hj₀ ha hb hab
  have hsum := Finset.sum_lt_sum hle ⟨j₀, Finset.mem_univ j₀, hlt⟩
  simpa only [guilleminPotential_def, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]
    using hsum

end FrechetCalculusAndHessian

/-! ### Section 3: 1D Shifted-Interval Specialization and Complex Legendre–Kähler Duality -/

section IntervalLegendreComplexCoord

/-- On the 1D shifted Delzant interval `[a, b]` with inward normals `![1, -1]` and support
constants `![a, -b]`, `guilleminPotential` specializes to `guilleminIntervalPotential a b`. -/
theorem guilleminPotential_shifted_interval (a b : ℝ) (x : StrongDual ℝ ℝ) :
    guilleminPotential (Int.castAddHom ℝ) ![1, -1] ![a, -b] x =
      guilleminIntervalPotential a b (x 1) := by
  rw [guilleminPotential_def, Fin.sum_univ_two, guilleminIntervalPotential_def]
  simp only [facetSlack_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.coe_castAddHom,
    Int.cast_one, map_neg, sub_neg_eq_add]
  ring_nf

/-- Membership in `delzantInterior` for the 1D shifted interval presentation is `x 1 ∈ (a, b)`. -/
theorem mem_delzantInterior_shifted_interval_iff {a b : ℝ} {x : StrongDual ℝ ℝ} :
    x ∈ delzantInterior (Int.castAddHom ℝ) ![1, -1] ![a, -b] ↔ x 1 ∈ Set.Ioo a b := by
  simp only [mem_delzantInterior_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.coe_castAddHom, Int.cast_one, Int.cast_neg, map_neg, Set.mem_Ioo]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, by linarith⟩⟩

/-- Explicit inverse Legendre map `y ↦ (a + b * exp (2 * y)) / (1 + exp (2 * y))` mapping
logarithmic radial coordinates `ℝ` onto the open moment interval `(a, b)`. -/
def guilleminIntervalLegendreInv (a b y : ℝ) : ℝ :=
  (a + b * Real.exp (2 * y)) / (1 + Real.exp (2 * y))

/-- Unfolding identity for `guilleminIntervalLegendreInv`. -/
theorem guilleminIntervalLegendreInv_def (a b y : ℝ) :
    guilleminIntervalLegendreInv a b y =
      (a + b * Real.exp (2 * y)) / (1 + Real.exp (2 * y)) := (rfl)

/-- At logarithmic radius `y = 0`, `guilleminIntervalLegendreInv` hits the midpoint
`(a + b) / 2`. -/
@[simp, grind =]
theorem guilleminIntervalLegendreInv_zero (a b : ℝ) :
    guilleminIntervalLegendreInv a b 0 = (a + b) / 2 := by
  simp only [guilleminIntervalLegendreInv_def, mul_zero, Real.exp_zero, mul_one]; ring

/-- For `a < b`, `guilleminIntervalLegendreInv a b y` always lies in the open interval `(a, b)`. -/
theorem guilleminIntervalLegendreInv_mem_Ioo {a b : ℝ} (hab : a < b) (y : ℝ) :
    guilleminIntervalLegendreInv a b y ∈ Set.Ioo a b := by
  have he : 0 < Real.exp (2 * y) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (2 * y) := by linarith
  rw [guilleminIntervalLegendreInv_def, Set.mem_Ioo]
  exact ⟨(lt_div_iff₀ hden).2 (by nlinarith), (div_lt_iff₀ hden).2 (by nlinarith)⟩

/-- Right-inverse identity: composing `toricLogRadius (guilleminIntervalPotential a b)` with
`guilleminIntervalLegendreInv a b` recovers the logarithmic radius `y`. -/
theorem toricLogRadius_guilleminIntervalLegendreInv {a b : ℝ} (hab : a < b) (y : ℝ) :
    toricLogRadius (guilleminIntervalPotential a b) (guilleminIntervalLegendreInv a b y) = y := by
  have hx := guilleminIntervalLegendreInv_mem_Ioo hab y
  rw [toricLogRadius_def, deriv_guilleminIntervalPotential hx, guilleminIntervalLegendreInv_def]
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hden : 1 + Real.exp (2 * y) ≠ 0 :=
    (by linarith [Real.exp_pos (2 * y)] : 0 < 1 + Real.exp (2 * y)).ne'
  have hxa : (a + b * Real.exp (2 * y)) / (1 + Real.exp (2 * y)) - a =
      (b - a) * Real.exp (2 * y) / (1 + Real.exp (2 * y)) := by field_simp [hden]; ring
  have hbx : b - (a + b * Real.exp (2 * y)) / (1 + Real.exp (2 * y)) =
      (b - a) / (1 + Real.exp (2 * y)) := by field_simp [hden]; ring
  have hratio : ((a + b * Real.exp (2 * y)) / (1 + Real.exp (2 * y)) - a) /
      (b - (a + b * Real.exp (2 * y)) / (1 + Real.exp (2 * y))) = Real.exp (2 * y) := by
    rw [hxa, hbx]; field_simp [hden, hba]
  rw [hratio, Real.log_exp]; ring

/-- Left-inverse identity: `guilleminIntervalLegendreInv a b` inverts `toricLogRadius` on
`(a, b)`. -/
theorem guilleminIntervalLegendreInv_toricLogRadius {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    guilleminIntervalLegendreInv a b (toricLogRadius (guilleminIntervalPotential a b) x) = x := by
  have hxa : 0 < x - a := sub_pos.2 hx.1
  have hbx : 0 < b - x := sub_pos.2 hx.2
  have hba : b - a ≠ 0 := (sub_pos.2 (hx.1.trans hx.2)).ne'
  rw [guilleminIntervalLegendreInv_def, toricLogRadius_def, deriv_guilleminIntervalPotential hx]
  have hmul : 2 * ((1 / 2 : ℝ) * Real.log ((x - a) / (b - x))) =
      Real.log ((x - a) / (b - x)) := by ring
  rw [hmul, Real.exp_log (div_pos hxa hbx)]; field_simp [hbx.ne', hba]; ring

private theorem guilleminInterval_legendreDual_formula {a b : ℝ} (hab : a < b) (y : ℝ) :
    toricKahlerConjugate (guilleminIntervalPotential a b) (guilleminIntervalLegendreInv a b y) =
      ((b - a) / 2) * Real.log (1 + Real.exp (2 * y)) + a * y -
        ((b - a) / 2) * Real.log (b - a) := by
  set x := guilleminIntervalLegendreInv a b y
  have hx := guilleminIntervalLegendreInv_mem_Ioo hab y
  have hba : 0 < b - a := sub_pos.2 hab
  have he : 0 < Real.exp (2 * y) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (2 * y) := by linarith
  have hxa : x - a = (b - a) * Real.exp (2 * y) / (1 + Real.exp (2 * y)) := by
    simp only [x, guilleminIntervalLegendreInv_def]; field_simp [hden.ne']; ring
  have hbx : b - x = (b - a) / (1 + Real.exp (2 * y)) := by
    simp only [x, guilleminIntervalLegendreInv_def]; field_simp [hden.ne']; ring
  have hlog₁ : Real.log (x - a) =
      Real.log (b - a) + 2 * y - Real.log (1 + Real.exp (2 * y)) := by
    rw [hxa, Real.log_div (mul_pos hba he).ne' hden.ne',
      Real.log_mul hba.ne' he.ne', Real.log_exp]
  have hlog₂ : Real.log (b - x) = Real.log (b - a) - Real.log (1 + Real.exp (2 * y)) := by
    rw [hbx, Real.log_div hba.ne' hden.ne']
  rw [toricKahlerConjugate_def, (hasDerivAt_guilleminIntervalPotential hx).deriv,
    guilleminIntervalPotential_def, toricFacetPotential_def, toricFacetPotential_def, hlog₁, hlog₂]
  ring

/-- **Legendre–Kähler complex coordinate identification on a 1D Delzant interval.**
For `a < b` and any nonzero complex coordinate `w ∈ ℂˣ`, the Legendre–Kähler conjugate of
`guilleminIntervalPotential a b` evaluated at logarithmic radius `y = log ‖w‖` equals the
scaled Fubini–Study Kähler potential
`((b - a) / 2) * log (1 + ‖w‖²) + a * log ‖w‖ - ((b - a) / 2) * log (b - a)`. -/
theorem guilleminInterval_legendreDual_complexCoord {a b : ℝ} (hab : a < b)
    {w : ℂ} (hw : w ≠ 0) :
    toricKahlerConjugate (guilleminIntervalPotential a b)
        (guilleminIntervalLegendreInv a b (Real.log ‖w‖)) =
      ((b - a) / 2) * Real.log (1 + ‖w‖ ^ 2) + a * Real.log ‖w‖ -
        ((b - a) / 2) * Real.log (b - a) := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hexp : Real.exp (2 * Real.log ‖w‖) = ‖w‖ ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hr]
  rw [guilleminInterval_legendreDual_formula hab (Real.log ‖w‖), hexp]

private theorem continuous_guilleminIntervalLegendreInv (a b : ℝ) :
    Continuous (guilleminIntervalLegendreInv a b) := by
  have hfun : guilleminIntervalLegendreInv a b =
      fun y ↦ (a + b * Real.exp (2 * y)) / (1 + Real.exp (2 * y)) := rfl
  rw [hfun]
  refine Continuous.div
    (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))))
    (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    fun y ↦ (by linarith [Real.exp_pos (2 * y)] : 0 < 1 + Real.exp (2 * y)).ne'

/-- First derivative of the Legendre–Kähler dual potential in logarithmic coordinates equals the
moment-polytope coordinate `guilleminIntervalLegendreInv a b y`. -/
theorem hasDerivAt_guilleminIntervalLegendreDual {a b : ℝ} (hab : a < b) (y : ℝ) :
    HasDerivAt
      (fun t ↦ toricKahlerConjugate (guilleminIntervalPotential a b)
        (guilleminIntervalLegendreInv a b t))
      (guilleminIntervalLegendreInv a b y) y := by
  have hx := guilleminIntervalLegendreInv_mem_Ioo hab y
  have hba : 0 < b - a := sub_pos.2 hab
  have hxa : 0 < guilleminIntervalLegendreInv a b y - a := sub_pos.2 hx.1
  have hbx : 0 < b - guilleminIntervalLegendreInv a b y := sub_pos.2 hx.2
  have hg₂_ne : (b - a) / (2 * (guilleminIntervalLegendreInv a b y - a) *
      (b - guilleminIntervalLegendreInv a b y)) ≠ 0 := by positivity
  exact hasDerivAt_toricKahlerConjugate_comp_inv
    (continuous_guilleminIntervalLegendreInv a b).continuousAt
    (hasDerivAt_guilleminIntervalPotential hx).differentiableAt
    (hasDerivAt_deriv_guilleminIntervalPotential hx)
    hg₂_ne
    (Filter.Eventually.of_forall fun t ↦ toricLogRadius_guilleminIntervalLegendreInv hab t)

/-- Second derivative of the Legendre–Kähler dual potential in logarithmic coordinates recovers
the 1D Abreu inverse metric `(g''(x))⁻¹` at `x = guilleminIntervalLegendreInv a b y`. -/
theorem hasDerivAt_deriv_guilleminIntervalLegendreDual {a b : ℝ} (hab : a < b) (y : ℝ) :
    HasDerivAt
      (deriv fun t ↦ toricKahlerConjugate (guilleminIntervalPotential a b)
        (guilleminIntervalLegendreInv a b t))
      (abreuInverseMetric (guilleminIntervalPotential a b)
        (guilleminIntervalLegendreInv a b y)) y := by
  rw [abreuInverseMetric_def]
  refine hasDerivAt_deriv_toricKahlerConjugate_comp_inv (Filter.Eventually.of_forall fun t ↦ ?_)
  have hx := guilleminIntervalLegendreInv_mem_Ioo hab t
  have hba : 0 < b - a := sub_pos.2 hab
  have hxa : 0 < guilleminIntervalLegendreInv a b t - a := sub_pos.2 hx.1
  have hbx : 0 < b - guilleminIntervalLegendreInv a b t := sub_pos.2 hx.2
  refine ⟨(continuous_guilleminIntervalLegendreInv a b).continuousAt,
    (hasDerivAt_guilleminIntervalPotential hx).differentiableAt,
    (hasDerivAt_deriv_guilleminIntervalPotential hx).differentiableAt, ?_,
    toricLogRadius_guilleminIntervalLegendreInv hab t⟩
  rw [deriv_deriv_guilleminIntervalPotential hx]
  positivity

end IntervalLegendreComplexCoord

/-! ### Section 4: Smooth Vertex Ray Decomposition and Boundary Logarithmic Asymptotics -/

section SmoothVertexAndBoundaryAsymptotics

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (i : N →+ V) (u : ι → N) (c : ι → ℝ)

/-- The smooth remainder of `guilleminPotential` at a point `v ∈ V*`, obtained by summing the
facet entropy terms over all facets inactive at `v`. -/
def guilleminSmoothVertexRemainder (v x : StrongDual ℝ V) : ℝ :=
  let _ := Classical.decPred (fun j ↦ j ∈ activeSet (facetPairing i u) c v)
  ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ activeSet (facetPairing i u) c v),
    toricFacetPotential (facetSlack i u c j x)

/-- Unfolding identity for `guilleminSmoothVertexRemainder`. -/
theorem guilleminSmoothVertexRemainder_def (v x : StrongDual ℝ V) :
    let _ := Classical.decPred (fun j ↦ j ∈ activeSet (facetPairing i u) c v)
    guilleminSmoothVertexRemainder i u c v x =
      ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ activeSet (facetPairing i u) c v),
        toricFacetPotential (facetSlack i u c j x) := (rfl)

variable {i u c}

/-- When no facet is active at `v`, `guilleminSmoothVertexRemainder` coincides with the full
`guilleminPotential`. -/
@[simp]
theorem guilleminSmoothVertexRemainder_of_activeSet_eq_empty {v : StrongDual ℝ V}
    (hv : activeSet (facetPairing i u) c v = ∅) (x : StrongDual ℝ V) :
    guilleminSmoothVertexRemainder i u c v x = guilleminPotential i u c x := by
  classical
  simp [guilleminSmoothVertexRemainder_def, guilleminPotential_def, hv]

/-- **Smooth vertex ray decomposition of the Guillemin potential.**
At any smooth vertex `v` of a facet presentation `(i, u, c)`, the active facet normals form a
`ℤ`-basis `b` of `N` with `b j = u j` such that `guilleminPotential i u c x` splits globally as
the sum of canonical `0`-anchored ray potentials along the local vertex coordinates
`(x - v) (i (b j))` plus `guilleminSmoothVertexRemainder i u c v x`. -/
theorem smoothVertex_guilleminRay_decomposition {v : StrongDual ℝ V}
    (hv : IsSmoothVertex i u c v) :
    let _ := Classical.decPred (fun j ↦ j ∈ activeSet (facetPairing i u) c v)
    ∃ b : Module.Basis (activeSet (facetPairing i u) c v) ℤ N, (∀ j, b j = u j) ∧
      ∀ x : StrongDual ℝ V,
        guilleminPotential i u c x =
          (∑ j : activeSet (facetPairing i u) c v,
            guilleminRayPotential 0 ((x - v) (i (b j)))) +
            guilleminSmoothVertexRemainder i u c v x := by
  let _ := Classical.decPred (fun j ↦ j ∈ activeSet (facetPairing i u) c v)
  obtain ⟨b, hb⟩ := isSmoothVertex_def.1 hv
  refine ⟨b, hb, fun x ↦ ?_⟩
  rw [guilleminPotential_def, guilleminSmoothVertexRemainder_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j ↦ j ∈ activeSet (facetPairing i u) c v)]
  congr 1
  rw [Finset.sum_subtype (p := fun j ↦ j ∈ activeSet (facetPairing i u) c v)
    (Finset.univ.filter (fun j ↦ j ∈ activeSet (facetPairing i u) c v))
    (fun j ↦ by simp) (fun j ↦ toricFacetPotential (facetSlack i u c j x))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : v (i (u j)) = c j := by simpa only [facetPairing_apply] using mem_activeSet.1 j.2
  rw [guilleminRayPotential_def, hb j, sub_zero, sub_apply, hj, facetSlack_apply]

/-- For every point `v ∈ facetPolyhedron i u c`, the inactive-facet remainder
`guilleminSmoothVertexRemainder i u c v` is `C^∞` smooth at `v`. -/
theorem contDiffAt_guilleminSmoothVertexRemainder {v : StrongDual ℝ V}
    (hv : v ∈ facetPolyhedron i u c) :
    ContDiffAt ℝ ∞ (guilleminSmoothVertexRemainder i u c v) v := by
  let _ := Classical.decPred (fun j ↦ j ∈ activeSet (facetPairing i u) c v)
  have hfun : guilleminSmoothVertexRemainder i u c v =
      fun x ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ activeSet (facetPairing i u) c v),
        toricFacetPotential (facetSlack i u c j x) := rfl
  rw [hfun]
  refine ContDiffAt.sum fun j hj ↦ ?_
  have hj_not : j ∉ activeSet (facetPairing i u) c v := (Finset.mem_filter.1 hj).2
  have hpos : 0 < facetSlack i u c j v :=
    (facetSlack_pos_iff_of_mem_facetPolyhedron hv).2 hj_not
  have hlin : ContDiffAt ℝ ∞ (fun x : StrongDual ℝ V ↦ facetSlack i u c j x) v :=
    (ContinuousLinearMap.apply ℝ ℝ (i (u j))).contDiff.contDiffAt.sub contDiffAt_const
  have hfac : ContDiffAt ℝ ∞ toricFacetPotential (facetSlack i u c j v) := by
    have hEq : toricFacetPotential = fun l : ℝ ↦ (1 / 2 : ℝ) * l * Real.log l :=
      funext toricFacetPotential_def
    rw [hEq]
    exact (contDiffAt_const.mul contDiffAt_id).mul (Real.contDiffAt_log.2 hpos.ne')
  exact hfac.comp v hlin

/-- Along any inward ray `t ↦ v + t • w`, `guilleminPotential` converges continuously to its
boundary value `guilleminPotential i u c v` as `t → 0⁺`. -/
theorem tendsto_guilleminPotential_smoothVertex_ray (v w : StrongDual ℝ V) :
    Tendsto (fun t : ℝ ↦ guilleminPotential i u c (v + t • w)) (𝓝[>] 0)
      (𝓝 (guilleminPotential i u c v)) := by
  have hcont : Continuous (fun t : ℝ ↦ guilleminPotential i u c (v + t • w)) :=
    continuous_guilleminPotential.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have ht : Tendsto (fun t : ℝ ↦ guilleminPotential i u c (v + t • w)) (𝓝[>] 0)
      (𝓝 (guilleminPotential i u c (v + (0 : ℝ) • w))) :=
    (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simpa only [zero_smul, add_zero] using ht

/-- **Exact `1 / t` metric blow-up along an inward ray from a boundary point.**
At `v ∈ facetPolyhedron i u c`, for any direction `w ∈ V*` pointing strictly inward across all
facets active at `v`, the rescaled Guillemin Hessian `t * H_{v + t w}(w, w)` converges as
`t → 0⁺` to `(1 / 2) * ∑_{j ∈ active(v)} ⟨w, u_j⟩`. -/
theorem tendsto_mul_guilleminHessianForm_smoothVertex_ray {v w : StrongDual ℝ V}
    (hv : v ∈ facetPolyhedron i u c)
    (hw : ∀ j ∈ activeSet (facetPairing i u) c v, 0 < w (i (u j))) :
    let _ := Classical.decPred (fun j ↦ j ∈ activeSet (facetPairing i u) c v)
    Tendsto (fun t : ℝ ↦ t * guilleminHessianForm i u c (v + t • w) w w) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) *
        ∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ activeSet (facetPairing i u) c v),
          w (i (u j)))) := by
  let _ := Classical.decPred (fun j ↦ j ∈ activeSet (facetPairing i u) c v)
  have hexpand : ∀ t : ℝ,
      t * guilleminHessianForm i u c (v + t • w) w w =
        (∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ activeSet (facetPairing i u) c v),
          t * ((2 * ((v + t • w) (i (u j)) - c j))⁻¹ * (w (i (u j)) * w (i (u j))))) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ activeSet (facetPairing i u) c v),
          t * ((2 * ((v + t • w) (i (u j)) - c j))⁻¹ * (w (i (u j)) * w (i (u j))))) := by
    intro t
    rw [guilleminHessianForm_apply, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j ↦ j ∈ activeSet (facetPairing i u) c v)]
  simp_rw [hexpand]
  have hact : Tendsto
      (fun t : ℝ ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ activeSet (facetPairing i u) c v),
        t * ((2 * ((v + t • w) (i (u j)) - c j))⁻¹ * (w (i (u j)) * w (i (u j)))))
      (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) *
        ∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ activeSet (facetPairing i u) c v),
          w (i (u j)))) := by
    rw [Finset.mul_sum]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem : j ∈ activeSet (facetPairing i u) c v := (Finset.mem_filter.1 hj).2
    have hvj : v (i (u j)) = c j := by simpa only [facetPairing_apply] using mem_activeSet.1 hj_mem
    have hwj : w (i (u j)) ≠ 0 := (hw j hj_mem).ne'
    simp only [add_apply, smul_apply, smul_eq_mul, hvj]
    have hsub : c j + t * w (i (u j)) - c j = t * w (i (u j)) := by ring
    rw [hsub]
    field_simp [ht_pos.ne', hwj]
  have hinact : Tendsto
      (fun t : ℝ ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ activeSet (facetPairing i u) c v),
        t * ((2 * ((v + t • w) (i (u j)) - c j))⁻¹ * (w (i (u j)) * w (i (u j)))))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto
        (fun t : ℝ ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ activeSet (facetPairing i u) c v),
          t * ((2 * ((v + t • w) (i (u j)) - c j))⁻¹ * (w (i (u j)) * w (i (u j)))))
        (𝓝[>] 0)
        (𝓝 (∑ _j ∈ Finset.univ.filter (fun j ↦ j ∉ activeSet (facetPairing i u) c v),
          (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun j hj ↦ ?_
      have hj_not : j ∉ activeSet (facetPairing i u) c v := (Finset.mem_filter.1 hj).2
      have hpos : 0 < v (i (u j)) - c j := by
        simpa only [facetSlack_apply] using (facetSlack_pos_iff_of_mem_facetPolyhedron hv).2 hj_not
      have hden_lim : Tendsto (fun t : ℝ ↦ 2 * ((v + t • w) (i (u j)) - c j)) (𝓝[>] 0)
          (𝓝 (2 * (v (i (u j)) - c j))) := by
        have hcont : Continuous (fun t : ℝ ↦ 2 * ((v + t • w) (i (u j)) - c j)) := by
          simp only [add_apply, smul_apply, smul_eq_mul]
          exact continuous_const.mul
            ((continuous_const.add (continuous_id.mul continuous_const)).sub continuous_const)
        have ht : Tendsto (fun t : ℝ ↦ 2 * ((v + t • w) (i (u j)) - c j)) (𝓝[>] 0)
            (𝓝 (2 * ((v + (0 : ℝ) • w) (i (u j)) - c j))) :=
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa only [zero_smul, add_zero] using ht
      have hinv_lim := hden_lim.inv₀ (by linarith : 2 * (v (i (u j)) - c j) ≠ 0)
      have hprod := (tendsto_id.mono_left nhdsWithin_le_nhds).mul
        (hinv_lim.mul_const (w (i (u j)) * w (i (u j))))
      simpa only [id_eq, zero_mul] using hprod
    simpa only [Finset.sum_const_zero] using hsum
  simpa only [add_zero] using hact.add hinact

end SmoothVertexAndBoundaryAsymptotics

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

private theorem isIntegralLattice_intCast_real : IsIntegralLattice (Int.castAddHom ℝ) :=
  isIntegralLattice_of_basis (Module.Basis.singleton Unit ℤ) (Module.Basis.singleton Unit ℝ)
    fun _ ↦ by simp

private def realDualStdBasis : Module.Basis (Fin 1) ℝ (StrongDual ℝ ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun f _ ↦ f 1
      map_add' := fun f g ↦ by ext _; simp
      map_smul' := fun r f ↦ by ext _; simp
      invFun := fun v ↦ v 0 • ContinuousLinearMap.id ℝ ℝ
      left_inv := fun f ↦ by
        ext
        simp
      right_inv := fun v ↦ by
        ext j
        fin_cases j
        simp }

private theorem realDualStdBasis_zero :
    realDualStdBasis 0 = ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp [realDualStdBasis]

/-- Concrete Delzant–Guillemin witness on the unit interval `[0, 1]` (`a = 0, b = 1`):
the interval presentation is Delzant over the integral lattice `ℤ ⊂ ℝ`, the midpoint
`x₀ = (1 / 2) • id` lies in `delzantInterior` with positive-definite `1 × 1` Guillemin Hessian
matrix of entry `2`, `guilleminPotential` is strictly convex on the interior, and `0` is a smooth
vertex admitting the ray decomposition. -/
theorem unitInterval_delzantGuillemin_witness :
    let _ := Classical.decPred
      (fun j ↦ j ∈ activeSet (facetPairing (Int.castAddHom ℝ) ![1, -1]) ![0, -1] 0)
    IsDelzant (Int.castAddHom ℝ) ![1, -1] ![0, -1] ∧
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∈
        delzantInterior (Int.castAddHom ℝ) ![1, -1] ![0, -1] ∧
      (∃ b : Module.Basis (Fin 1) ℝ (StrongDual ℝ ℝ),
        b 0 = ContinuousLinearMap.id ℝ ℝ ∧
        (guilleminHessianMatrix b (Int.castAddHom ℝ) ![1, -1] ![0, -1]
          ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).PosDef ∧
        guilleminHessianMatrix b (Int.castAddHom ℝ) ![1, -1] ![0, -1]
          ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 0 = 2) ∧
      StrictConvexOn ℝ (delzantInterior (Int.castAddHom ℝ) ![1, -1] ![0, -1])
        (guilleminPotential (Int.castAddHom ℝ) ![1, -1] ![0, -1]) ∧
      ∃ b : Module.Basis
          (activeSet (facetPairing (Int.castAddHom ℝ) ![1, -1]) ![0, -1] 0) ℤ ℤ,
        (∀ j, b j = (![1, -1] : Fin 2 → ℤ) j) ∧
        ∀ x : StrongDual ℝ ℝ,
          guilleminPotential (Int.castAddHom ℝ) ![1, -1] ![0, -1] x =
            (∑ j : activeSet (facetPairing (Int.castAddHom ℝ) ![1, -1]) ![0, -1] 0,
              guilleminRayPotential 0 ((x - 0) ((Int.castAddHom ℝ) (b j)))) +
              guilleminSmoothVertexRemainder (Int.castAddHom ℝ) ![1, -1] ![0, -1] 0 x := by
  have hi : IsIntegralLattice (Int.castAddHom ℝ) := isIntegralLattice_intCast_real
  have hΔ : IsDelzant (Int.castAddHom ℝ) ![1, -1] ![0, -1] := isDelzant_interval zero_lt_one
  have hx₀ : ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∈
      delzantInterior (Int.castAddHom ℝ) ![1, -1] ![0, -1] := by
    rw [mem_delzantInterior_shifted_interval_iff]
    norm_num
  have hpos := delzantInterior_guilleminHessian_posDef realDualStdBasis hΔ hi hx₀
  have hval : guilleminHessianMatrix realDualStdBasis (Int.castAddHom ℝ) ![1, -1] ![0, -1]
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 0 = 2 := by
    rw [guilleminHessianMatrix_apply, realDualStdBasis_zero, guilleminHessianForm_apply,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.coe_castAddHom, Int.cast_one,
      Int.cast_neg, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    norm_num
  have hconv := strictConvexOn_guilleminPotential hΔ hi
  have h0_ext : (0 : StrongDual ℝ ℝ) ∈
      (facetPolyhedron (Int.castAddHom ℝ) ![1, -1] ![0, -1]).extremePoints ℝ := by
    rw [mem_extremePoints_facetPolyhedron_iff]
    refine ⟨mem_facetPolyhedron_interval_iff.2 ⟨le_rfl, zero_le_one⟩, fun w hw ↦ ?_⟩
    have h0_act : (0 : Fin 2) ∈
        activeSet (facetPairing (Int.castAddHom ℝ) ![1, -1]) ![0, -1] 0 := by
      simp
    have hw1 : w 1 = 0 := by
      simpa using hw 0 h0_act
    ext
    simp [hw1]
  have hsmooth : IsSmoothVertex (Int.castAddHom ℝ) ![1, -1] ![0, -1] 0 :=
    hΔ.isSmoothVertex 0 h0_ext
  exact ⟨hΔ, hx₀, ⟨realDualStdBasis, realDualStdBasis_zero, hpos, hval⟩, hconv,
    smoothVertex_guilleminRay_decomposition hsmooth⟩

/-- Concrete Fubini–Study Kähler potential witness on `[0, 1]` (`a = 0, b = 1`): for every
`w ∈ ℂˣ`, the Legendre–Kähler conjugate equals `(1 / 2) * log (1 + ‖w‖²)`, and at `w = 1 : ℂ`
the inverse moment coordinate is `1 / 2` with Kähler potential `(1 / 2) * log 2`. -/
theorem fubiniStudy_legendreDual_witness :
    (∀ w : ℂ, w ≠ 0 →
      toricKahlerConjugate (guilleminIntervalPotential 0 1)
          (guilleminIntervalLegendreInv 0 1 (Real.log ‖w‖)) =
        (1 / 2 : ℝ) * Real.log (1 + ‖w‖ ^ 2)) ∧
      guilleminIntervalLegendreInv 0 1 (Real.log ‖(1 : ℂ)‖) = 1 / 2 ∧
      toricKahlerConjugate (guilleminIntervalPotential 0 1)
          (guilleminIntervalLegendreInv 0 1 (Real.log ‖(1 : ℂ)‖)) =
        (1 / 2 : ℝ) * Real.log 2 := by
  have hgen : ∀ w : ℂ, w ≠ 0 →
      toricKahlerConjugate (guilleminIntervalPotential 0 1)
          (guilleminIntervalLegendreInv 0 1 (Real.log ‖w‖)) =
        (1 / 2 : ℝ) * Real.log (1 + ‖w‖ ^ 2) := fun w hw ↦ by
    rw [guilleminInterval_legendreDual_complexCoord zero_lt_one hw]
    simp
  refine ⟨hgen, ?_, ?_⟩
  · simp [guilleminIntervalLegendreInv_zero]
  · rw [hgen 1 one_ne_zero]
    norm_num

end Witnesses

end Geometry.DelzantGuilleminPotentialInterop
