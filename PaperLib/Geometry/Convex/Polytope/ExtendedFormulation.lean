module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Optimization.IntegerProgramming.RealPolyhedra
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Extended Formulations, Extension Complexity, and the Kaibel–Weltge Lower Bound

This module develops the theory of polyhedral extended formulations and extension complexity for
subsets and convex polytopes in real vector spaces, together with permanence properties, exact
low-dimensional evaluations, non-polyhedral obstructions, and the Kaibel–Weltge exponential lower
bound for correlation polytopes:

- **Extension complexity** (`Convex.extensionComplexity`): the infimum over all finite-dimensional
  affine half-space presentations `π '' A.halfspacePolyhedron b = P` of the number of linear
  inequalities `m`, valued in `ℕ∞`, together with finiteness for every `Convex.IsPolytope` (via
  the standard simplex in arbitrary real vector spaces) and every `Convex.IsCompactPolyhedron` (via
  `Module.finBasis`).
- **Permanence**: monotonicity under affine maps (`Convex.extensionComplexity_image_affineMap_le`),
  invariance under affine equivalences (`Convex.extensionComplexity_image_affineEquiv`), and
  non-increase on nonempty exposed faces (`Convex.extensionComplexity_exposed_le`,
  `Convex.IsFace.extensionComplexity_le`) proved via `Matrix.farkas_affine` and affine subspace
  restriction.
- **Exact evaluations & obstructions**: singletons (`0`), the empty set (`1`), coordinate spaces
  (`0`), compact intervals `[a, b]` with `a < b` (`2`), nonemptiness sharpness on faces, polyhedral
  realizability and closedness of finite-complexity subsets of `Fin d → ℝ`, and `⊤` lower bounds for
  open intervals `(a, b)` and the Euclidean unit disk in `EuclideanSpace ℝ (Fin 2)`.
- **Correlation polytopes and Kaibel–Weltge (2015) lower bound**: `Convex.corrVert`,
  `Convex.correlationPolytope`, `Convex.isPolytope_correlationPolytope`, the combinatorial
  disjoint-rectangle bound `Convex.card_filter_disjoint_le_two_pow`, the exponential lower bound
  `Convex.kaibelWeltge_correlationPolytope_lower_bound`, its real-valued presentation form, and
  superpolynomial growth `Convex.kaibelWeltge_superpolynomial`.

## Main declarations

- `Convex.extensionComplexity`, `Convex.extensionComplexity_def`,
  `Convex.extensionComplexity_le_of_presentation`, `Convex.le_extensionComplexity_iff`,
  `Convex.exists_presentation_of_extensionComplexity_lt`,
  `Convex.exists_presentation_of_extensionComplexity_ne_top`,
  `Convex.extensionComplexity_convexHull_finset_le_add_two`,
  `Convex.extensionComplexity_ne_top_of_isPolytope`,
  `Convex.extensionComplexity_iInter_supportingHalfspace_le`,
  `Convex.IsCompactPolyhedron.extensionComplexity_ne_top`.
- `Convex.extensionComplexity_image_affineMap_le`, `Convex.extensionComplexity_image_affineEquiv`,
  `Convex.extensionComplexity_exposed_le`, `Convex.IsFace.extensionComplexity_le`,
  `Convex.isFace_setOf_eq_of_le`.
- `Convex.extensionComplexity_singleton`, `Convex.extensionComplexity_empty`,
  `Convex.extensionComplexity_univ_fin`, `Convex.exists_isFace_empty_extensionComplexity_lt`,
  `Convex.extensionComplexity_Icc_zero_one`, `Convex.extensionComplexity_Icc`,
  `Convex.isHalfspacePolyhedron_of_extensionComplexity_ne_top`,
  `Convex.isClosed_of_extensionComplexity_ne_top`, `Convex.extensionComplexity_Ioo_eq_top`,
  `Convex.extensionComplexity_closedBall_euclidean_fin_two`.
- `Convex.corrVert`, `Convex.corrVert_def`, `Convex.corrVert_apply`,
  `Convex.correlationPolytope`, `Convex.correlationPolytope_def`,
  `Convex.corrVert_mem_correlationPolytope`, `Convex.correlationPolytope_nonempty`,
  `Convex.convex_correlationPolytope`, `Convex.isPolytope_correlationPolytope`,
  `Convex.extensionComplexity_correlationPolytope_zero`,
  `Convex.extensionComplexity_correlationPolytope_one`, `Convex.card_filter_disjoint_le_two_pow`,
  `Convex.kaibelWeltge_le_of_presentation`, `Convex.kaibelWeltge_real_le_of_presentation`,
  `Convex.kaibelWeltge_correlationPolytope_lower_bound`,
  `Convex.kaibelWeltge_correlationPolytope_real_lower_bound`, `Convex.kaibelWeltge_superpolynomial`.
-/

@[expose] public section

open Set Finset Filter Topology
open scoped Matrix

namespace Convex

/-! ### 1. Extension complexity and finiteness for polytopes -/

section Definition

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **extension complexity** of a subset `P` of a real vector space `E`, valued in `ℕ∞`:
the infimum over all `r m : ℕ` and all affine extended formulations
`π '' A.halfspacePolyhedron b = P` (`A : Matrix (Fin m) (Fin r) ℝ`, `b : Fin m → ℝ`) of the
number of linear inequalities `m`. Equals `⊤` when no finite extended formulation exists. -/
noncomputable def extensionComplexity (P : Set E) : ℕ∞ :=
  ⨅ (r : ℕ) (m : ℕ) (A : Matrix (Fin m) (Fin r) ℝ) (b : Fin m → ℝ)
    (π : (Fin r → ℝ) →ᵃ[ℝ] E) (_ : π '' A.halfspacePolyhedron b = P), (m : ℕ∞)

/-- Definitional unfolding of `Convex.extensionComplexity`. -/
theorem extensionComplexity_def (P : Set E) :
    extensionComplexity P =
      ⨅ (r : ℕ) (m : ℕ) (A : Matrix (Fin m) (Fin r) ℝ) (b : Fin m → ℝ)
        (π : (Fin r → ℝ) →ᵃ[ℝ] E) (_ : π '' A.halfspacePolyhedron b = P), (m : ℕ∞) :=
  rfl

/-- An explicit `m`-inequality affine extended formulation of `P` bounds
`extensionComplexity P ≤ m`. -/
theorem extensionComplexity_le_of_presentation {P : Set E} {r m : ℕ}
    {A : Matrix (Fin m) (Fin r) ℝ} {b : Fin m → ℝ} {π : (Fin r → ℝ) →ᵃ[ℝ] E}
    (h : π '' A.halfspacePolyhedron b = P) :
    extensionComplexity P ≤ m :=
  iInf_le_of_le r (iInf_le_of_le m (iInf_le_of_le A (iInf_le_of_le b
    (iInf_le_of_le π (iInf_le _ h)))))

/-- Lower-bound characterization of `Convex.extensionComplexity`. -/
theorem le_extensionComplexity_iff {P : Set E} {k : ℕ∞} :
    k ≤ extensionComplexity P ↔
      ∀ (r m : ℕ) (A : Matrix (Fin m) (Fin r) ℝ) (b : Fin m → ℝ) (π : (Fin r → ℝ) →ᵃ[ℝ] E),
        π '' A.halfspacePolyhedron b = P → k ≤ (m : ℕ∞) := by
  simp only [extensionComplexity_def, le_iInf_iff]

/-- Strict upper bound `extensionComplexity P < k` yields an extended formulation with fewer than
`k` inequalities. -/
theorem exists_presentation_of_extensionComplexity_lt {P : Set E} {k : ℕ∞}
    (hk : extensionComplexity P < k) :
    ∃ (r m : ℕ) (A : Matrix (Fin m) (Fin r) ℝ) (b : Fin m → ℝ) (π : (Fin r → ℝ) →ᵃ[ℝ] E),
      π '' A.halfspacePolyhedron b = P ∧ (m : ℕ∞) < k := by
  by_contra hnone
  push Not at hnone
  exact not_le_of_gt hk (le_extensionComplexity_iff.mpr hnone)

/-- Whenever `extensionComplexity P ≠ ⊤`, its exact value `m = (extensionComplexity P).toNat` is
attained by an `m`-inequality extended formulation. -/
theorem exists_presentation_of_extensionComplexity_ne_top {P : Set E}
    (hfin : extensionComplexity P ≠ ⊤) :
    ∃ (r : ℕ) (A : Matrix (Fin (extensionComplexity P).toNat) (Fin r) ℝ)
      (b : Fin (extensionComplexity P).toNat → ℝ) (π : (Fin r → ℝ) →ᵃ[ℝ] E),
      π '' A.halfspacePolyhedron b = P := by
  set m := (extensionComplexity P).toNat
  have hm : (m : ℕ∞) = extensionComplexity P := ENat.natCast_toNat hfin
  have hlt : extensionComplexity P < ((m + 1 : ℕ) : ℕ∞) := by
    rw [← hm]; exact_mod_cast Nat.lt_succ_self m
  obtain ⟨r, m', A, b, π, hπ, hm'_lt⟩ := exists_presentation_of_extensionComplexity_lt hlt
  have hm'_le : m' ≤ m := Nat.lt_succ_iff.mp (by exact_mod_cast hm'_lt)
  have hm_le : m ≤ m' := by
    have hle : (m : ℕ∞) ≤ (m' : ℕ∞) := hm.symm ▸ extensionComplexity_le_of_presentation hπ
    exact_mod_cast hle
  obtain rfl : m' = m := le_antisymm hm'_le hm_le
  exact ⟨r, A, b, π, hπ⟩

/-- The convex hull of a finite set `S : Finset E` in any real vector space admits an extended
formulation of size at most `S.card + 2` via the standard probability simplex. -/
theorem extensionComplexity_convexHull_finset_le_add_two (S : Finset E) :
    extensionComplexity (convexHull ℝ (S : Set E)) ≤ S.card + 2 := by
  classical
  let k : ℕ := S.card
  let e : Fin k ≃ S := S.equivFin.symm
  let σ : Fin (k + 2) ≃ Fin k ⊕ Fin 2 := finSumFinEquiv.symm
  let A : Matrix (Fin (k + 2)) (Fin k) ℝ := Matrix.of fun i j ↦
    match σ i with
    | Sum.inl i₀ => if i₀ = j then -1 else 0
    | Sum.inr 0 => 1
    | Sum.inr 1 => -1
  let b : Fin (k + 2) → ℝ := fun i ↦
    match σ i with
    | Sum.inl _ => 0
    | Sum.inr 0 => 1
    | Sum.inr 1 => -1
  let L : (Fin k → ℝ) →ₗ[ℝ] E :=
    { toFun := fun z ↦ ∑ j : Fin k, z j • (e j : E)
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [smul_sum, smul_smul] }
  let π : (Fin k → ℝ) →ᵃ[ℝ] E := L.toAffineMap
  have hmem (z : Fin k → ℝ) :
      z ∈ A.halfspacePolyhedron b ↔ (∀ j : Fin k, 0 ≤ z j) ∧ ∑ j : Fin k, z j = 1 := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    constructor
    · intro hz
      have hnn : ∀ j : Fin k, 0 ≤ z j := fun j ↦ by
        simpa [A, b, Matrix.mulVec, dotProduct, σ] using hz (σ.symm (Sum.inl j))
      have hle1 : ∑ j : Fin k, z j ≤ 1 := by
        simpa [A, b, Matrix.mulVec, dotProduct, σ] using hz (σ.symm (Sum.inr 0))
      have hge1 : 1 ≤ ∑ j : Fin k, z j := by
        simpa [A, b, Matrix.mulVec, dotProduct, σ] using hz (σ.symm (Sum.inr 1))
      exact ⟨hnn, le_antisymm hle1 hge1⟩
    · rintro ⟨hnn, hsum⟩ i
      rcases hσ : σ i with j | idx
      · have h0 : (A *ᵥ z) i = -z j := by
          simp [A, Matrix.mulVec, dotProduct, hσ]
        have hb0 : b i = 0 := by simp [b, hσ]
        rw [h0, hb0]; exact neg_nonpos.mpr (hnn j)
      · fin_cases idx
        · have h0 : (A *ᵥ z) i = ∑ j : Fin k, z j := by
            simp [A, Matrix.mulVec, dotProduct, hσ]
          have hb0 : b i = 1 := by simp [b, hσ]
          rw [h0, hb0, hsum]
        · have h0 : (A *ᵥ z) i = -∑ j : Fin k, z j := by
            simp [A, Matrix.mulVec, dotProduct, hσ]
          have hb0 : b i = -1 := by simp [b, hσ]
          rw [h0, hb0, hsum]
  refine extensionComplexity_le_of_presentation (r := k) (m := k + 2) (A := A) (b := b) (π := π) ?_
  ext x
  simp only [Set.mem_image, hmem]
  constructor
  · rintro ⟨z, ⟨hnn, hsum⟩, rfl⟩
    exact (convex_convexHull ℝ (S : Set E)).sum_mem (fun j _ ↦ hnn j) hsum
      fun j _ ↦ subset_convexHull ℝ (S : Set E) (e j).2
  · intro hx
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hx
    refine ⟨fun j ↦ w (e j : E), ⟨fun j ↦ hw_nn _ (e j).2, ?_⟩, ?_⟩
    · calc ∑ j : Fin k, w (e j : E)
          = ∑ s : S, w s := Fintype.sum_equiv e _ _ fun _ ↦ rfl
        _ = ∑ s ∈ S, w s := Finset.sum_coe_sort S w
        _ = 1 := hw_sum
    · calc π (fun j ↦ w (e j : E))
          = ∑ j : Fin k, w (e j : E) • (e j : E) := rfl
        _ = ∑ s : S, w s • (s : E) := Fintype.sum_equiv e _ _ fun _ ↦ rfl
        _ = ∑ s ∈ S, w s • s := Finset.sum_coe_sort S (fun s ↦ w s • s)
        _ = x := hw_eq

/-- Every convex polytope in any real vector space has finite extension complexity. -/
theorem extensionComplexity_ne_top_of_isPolytope {P : Set E} (hP : IsPolytope P) :
    extensionComplexity P ≠ ⊤ := by
  obtain ⟨S, rfl⟩ := hP
  exact ne_top_of_le_ne_top (by simp) (extensionComplexity_convexHull_finset_le_add_two S)

end Definition

section FiniteDimHalfspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, the intersection of `m` closed supporting
half-spaces has extension complexity at most `m`. -/
theorem extensionComplexity_iInter_supportingHalfspace_le {m : ℕ}
    (l : Fin m → StrongDual ℝ E) (c : Fin m → ℝ) :
    extensionComplexity (⋂ i, (l i).supportingHalfspace (c i)) ≤ m := by
  let B := Module.finBasis ℝ E
  let d : ℕ := Module.finrank ℝ E
  let A : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i j ↦ l i (B j)
  let π : (Fin d → ℝ) →ᵃ[ℝ] E := B.equivFun.symm.toLinearMap.toAffineMap
  have hmul (z : Fin d → ℝ) (i : Fin m) : (A *ᵥ z) i = l i (π z) := by
    have hπ : π z = ∑ j : Fin d, z j • B j := B.equivFun_symm_apply z
    rw [hπ, map_sum]
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  refine extensionComplexity_le_of_presentation (r := d) (m := m) (A := A) (b := c) (π := π) ?_
  ext x
  simp only [Set.mem_image, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, hmul,
    Set.mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩ i; exact hz i
  · intro hx
    refine ⟨B.equivFun x, ?_, ?_⟩
    · intro i
      have hself : π (B.equivFun x) = x := B.equivFun.symm_apply_apply x
      rw [hself]; exact hx i
    · exact B.equivFun.symm_apply_apply x

/-- Every compact convex polyhedron in a finite-dimensional real normed space has finite
extension complexity. -/
theorem IsCompactPolyhedron.extensionComplexity_ne_top {P : Set E} (hP : IsCompactPolyhedron P) :
    extensionComplexity P ≠ ⊤ := by
  obtain ⟨_, _, m, l, c, rfl⟩ := isCompactPolyhedron_iff_exists_halfspace.mp hP
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top m)
    (extensionComplexity_iInter_supportingHalfspace_le l c)

end FiniteDimHalfspace

/-! ### 2. Permanence under affine maps and faces -/

section Permanence

/-- Extension complexity is non-increasing under arbitrary affine maps `f : E →ᵃ[ℝ] F`. -/
theorem extensionComplexity_image_affineMap_le {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (P : Set E) (f : E →ᵃ[ℝ] F) :
    extensionComplexity (f '' P) ≤ extensionComplexity P := by
  rw [le_extensionComplexity_iff]
  intro r m A b π hπ
  refine extensionComplexity_le_of_presentation (r := r) (m := m) (A := A) (b := b)
    (π := f.comp π) ?_
  rw [← hπ, ← Set.image_comp]
  rfl

/-- Extension complexity is invariant under affine equivalences `e : E ≃ᵃ[ℝ] F`. -/
@[simp]
theorem extensionComplexity_image_affineEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (P : Set E) (e : E ≃ᵃ[ℝ] F) :
    extensionComplexity (e '' P) = extensionComplexity P := by
  refine le_antisymm (extensionComplexity_image_affineMap_le P e.toAffineMap) ?_
  have hback : e.symm.toAffineMap '' (e '' P) = P := by
    ext x; simp
  calc extensionComplexity P
      = extensionComplexity (e.symm.toAffineMap '' (e '' P)) := by rw [hback]
    _ ≤ extensionComplexity (e '' P) :=
        extensionComplexity_image_affineMap_le (e '' P) e.symm.toAffineMap

/-- Extension complexity is non-increasing on nonempty exposed slices `{x ∈ P | φ x = c}` where
`φ : E →ₗ[ℝ] ℝ` attains its maximum `c` on `P`. -/
theorem extensionComplexity_exposed_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (φ : E →ₗ[ℝ] ℝ) (c : ℝ) (hle : ∀ x ∈ P, φ x ≤ c)
    (hne : {x ∈ P | φ x = c}.Nonempty) :
    extensionComplexity {x ∈ P | φ x = c} ≤ extensionComplexity P := by
  classical
  rw [le_extensionComplexity_iff]
  intro r m A b π hπ
  obtain ⟨y₀, hy₀P, hy₀eq⟩ := hne
  have hy₀_img : y₀ ∈ π '' A.halfspacePolyhedron b := hπ ▸ hy₀P
  obtain ⟨z₀, hz₀Q, hz₀_eq⟩ := hy₀_img
  have hQne : (A.halfspacePolyhedron b).Nonempty := ⟨z₀, hz₀Q⟩
  let g : Fin r → ℝ := fun j ↦ φ (π.linear (Pi.single j 1))
  have hφπ (z : Fin r → ℝ) : φ (π z) = g ⬝ᵥ z + φ (π 0) := by
    have hπz : π z = π.linear z + π 0 := by
      simpa using π.map_vadd 0 z
    have hzsum : z = ∑ j : Fin r, z j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hπz, map_add]
    congr 1
    conv_lhs => rw [hzsum]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, g]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hbound : ∀ z : Fin r → ℝ, A *ᵥ z ≤ b → g ⬝ᵥ z ≤ c - φ (π 0) := by
    intro z hz
    have hp : π z ∈ P := hπ ▸ ⟨z, hz, rfl⟩
    linarith [hle (π z) hp, hφπ z]
  obtain ⟨u, hu_nn, hu_eq, hu_dot⟩ :=
    (A.farkas_affine hQne g (c - φ (π 0))).mp hbound
  have hadj (z : Fin r → ℝ) : u ⬝ᵥ (A *ᵥ z) = g ⬝ᵥ z := by
    rw [← hu_eq]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hz₀_dot : u ⬝ᵥ (A *ᵥ z₀) = c - φ (π 0) := by
    have h := hφπ z₀
    rw [hz₀_eq, hy₀eq] at h
    rw [hadj z₀]
    linarith
  have hz₀_le : u ⬝ᵥ (A *ᵥ z₀) ≤ u ⬝ᵥ b :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hz₀Q i) (hu_nn i)
  have hub_eq : u ⬝ᵥ b = c - φ (π 0) := le_antisymm hu_dot (by linarith)
  have hz₀_act : ∀ i : Fin m, u i ≠ 0 → (A *ᵥ z₀) i = b i := by
    have hsum0 : ∑ i : Fin m, u i * (b i - (A *ᵥ z₀) i) = 0 := by
      have : ∑ i : Fin m, u i * (b i - (A *ᵥ z₀) i) = u ⬝ᵥ b - u ⬝ᵥ (A *ᵥ z₀) := by
        simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
      linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hu_nn i) (sub_nonneg.mpr (hz₀Q i))).mp hsum0
    intro i hui
    rcases mul_eq_zero.mp (hterm i (Finset.mem_univ i)) with h0 | h0
    · exact False.elim (hui h0)
    · linarith
  have hmem_face (z : Fin r → ℝ) (hz : z ∈ A.halfspacePolyhedron b) :
      φ (π z) = c ↔ ∀ i : Fin m, u i ≠ 0 → (A *ᵥ z) i = b i := by
    rw [hφπ z, ← hadj z]
    constructor
    · intro h
      have hsum0 : ∑ i : Fin m, u i * (b i - (A *ᵥ z) i) = 0 := by
        have : ∑ i : Fin m, u i * (b i - (A *ᵥ z) i) = u ⬝ᵥ b - u ⬝ᵥ (A *ᵥ z) := by
          simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
        linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hu_nn i) (sub_nonneg.mpr (hz i))).mp hsum0
      intro i hui
      rcases mul_eq_zero.mp (hterm i (Finset.mem_univ i)) with h0 | h0
      · exact False.elim (hui h0)
      · linarith
    · intro hact
      have hsum : u ⬝ᵥ (A *ᵥ z) = u ⬝ᵥ b := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hui : u i = 0
        · simp [hui]
        · rw [hact i hui]
      linarith
  let V : Submodule ℝ (Fin r → ℝ) :=
    { carrier := {v | ∀ i : Fin m, u i ≠ 0 → (A *ᵥ v) i = 0}
      zero_mem' := fun i _ ↦ by simp
      add_mem' := fun hx hy i hi ↦ by simp [Matrix.mulVec_add, hx i hi, hy i hi]
      smul_mem' := fun t x hx i hi ↦ by simp [Matrix.mulVec_smul, hx i hi] }
  let r' : ℕ := Module.finrank ℝ V
  let B : Module.Basis (Fin r') ℝ V := Module.finBasis ℝ V
  let ι : (Fin r' → ℝ) →ᵃ[ℝ] (Fin r → ℝ) :=
    (V.subtype.comp B.equivFun.symm.toLinearMap).toAffineMap +
      AffineMap.const ℝ (Fin r' → ℝ) z₀
  let J : Finset (Fin m) := Finset.univ.filter (fun i ↦ u i = 0)
  let m' : ℕ := J.card
  let e : Fin m' ≃ J := J.equivFin.symm
  let A' : Matrix (Fin m') (Fin r') ℝ := Matrix.of fun k l ↦ (A *ᵥ (B l : Fin r → ℝ)) (e k).1
  let b' : Fin m' → ℝ := fun k ↦ b (e k).1 - (A *ᵥ z₀) (e k).1
  have hm'_le : m' ≤ m := by
    calc m' = J.card := rfl
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ J
      _ = m := Fintype.card_fin m
  have hι_memV (w : Fin r' → ℝ) : ι w - z₀ ∈ V := by
    have hdiff : ι w - z₀ = (B.equivFun.symm w : Fin r → ℝ) := by
      simp [ι]
    rw [hdiff]
    exact (B.equivFun.symm w).2
  have hι_act (w : Fin r' → ℝ) (i : Fin m) (hi : u i ≠ 0) : (A *ᵥ (ι w)) i = b i := by
    have hv : (A *ᵥ (ι w - z₀)) i = 0 := hι_memV w i hi
    have hsub : (A *ᵥ (ι w - z₀)) i = (A *ᵥ (ι w)) i - (A *ᵥ z₀) i := by
      simp [Matrix.mulVec_sub]
    linarith [hz₀_act i hi]
  have hA'w (w : Fin r' → ℝ) (k : Fin m') :
      (A' *ᵥ w) k = (A *ᵥ (ι w)) (e k).1 - (A *ᵥ z₀) (e k).1 := by
    have hlin : (B.equivFun.symm w : Fin r → ℝ) = ∑ l : Fin r', w l • (B l : Fin r → ℝ) := by
      have h := congrArg V.subtype (B.equivFun_symm_apply w)
      simpa only [Submodule.coe_subtype, map_sum, map_smul] using h
    have hιw : ι w = (B.equivFun.symm w : Fin r → ℝ) + z₀ := rfl
    have hA'mul : (A' *ᵥ w) k = ∑ l : Fin r', (A *ᵥ (B l : Fin r → ℝ)) (e k).1 * w l := rfl
    rw [hιw, Matrix.mulVec_add, Pi.add_apply, add_sub_cancel_right, hlin, Matrix.mulVec_sum,
      Finset.sum_apply, hA'mul]
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hw_iff (w : Fin r' → ℝ) :
      w ∈ A'.halfspacePolyhedron b' ↔ ι w ∈ A.halfspacePolyhedron b := by
    simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, hA'w, b', sub_le_sub_iff_right]
    constructor
    · intro hk i
      by_cases hi : u i = 0
      · obtain ⟨k, hk_eq⟩ := e.surjective ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        simpa [congrArg Subtype.val hk_eq] using hk k
      · exact (hι_act w i hi).le
    · intro hi k; exact hi (e k).1
  have hF_eq : (π.comp ι) '' A'.halfspacePolyhedron b' = {x ∈ P | φ x = c} := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hιQ : ι w ∈ A.halfspacePolyhedron b := (hw_iff w).mp hw
      refine ⟨hπ ▸ ⟨ι w, hιQ, rfl⟩, ?_⟩
      exact (hmem_face (ι w) hιQ).mpr (hι_act w)
    · rintro ⟨hyP, hyeq⟩
      obtain ⟨z, hzQ, rfl⟩ := hπ ▸ hyP
      have hz_act : ∀ i : Fin m, u i ≠ 0 → (A *ᵥ z) i = b i :=
        (hmem_face z hzQ).mp hyeq
      have hzV : z - z₀ ∈ V := fun i hi ↦ by
        simp only [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero]
        rw [hz_act i hi, hz₀_act i hi]
      let w : Fin r' → ℝ := B.equivFun ⟨z - z₀, hzV⟩
      have hιw : ι w = z := by
        have hcoe : (B.equivFun.symm w : Fin r → ℝ) = z - z₀ :=
          congrArg Subtype.val (B.equivFun.symm_apply_apply ⟨z - z₀, hzV⟩)
        change (B.equivFun.symm w : Fin r → ℝ) + z₀ = z
        rw [hcoe, sub_add_cancel]
      refine ⟨w, (hw_iff w).mpr (hιw ▸ hzQ), ?_⟩
      simp [hιw]
  calc extensionComplexity {x ∈ P | φ x = c}
      ≤ (m' : ℕ∞) := extensionComplexity_le_of_presentation hF_eq
    _ ≤ (m : ℕ∞) := by exact_mod_cast hm'_le

/-- Extension complexity is non-increasing on nonempty faces (`Convex.IsFace`). -/
theorem IsFace.extensionComplexity_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P F : Set E} (hF : IsFace P F) (hFne : F.Nonempty) :
    extensionComplexity F ≤ extensionComplexity P := by
  obtain ⟨l, rfl⟩ := hF hFne
  obtain ⟨x₀, hx₀P, hx₀max⟩ := hFne
  have heq : {x ∈ P | l.toLinearMap x = l x₀} = {x ∈ P | ∀ y ∈ P, l y ≤ l x} := by
    ext x
    exact and_congr_right fun hxP ↦
      ⟨fun h y hy ↦ (hx₀max y hy).trans h.ge,
       fun hmax ↦ le_antisymm (hx₀max x hxP) (hmax x₀ hx₀P)⟩
  rw [← heq]
  exact extensionComplexity_exposed_le l.toLinearMap (l x₀) (fun y hy ↦ hx₀max y hy)
    ⟨x₀, hx₀P, rfl⟩

/-- In a Hausdorff finite-dimensional real topological vector space, any slice `{x ∈ P | φ x = c}`
where `φ : E →ₗ[ℝ] ℝ` is bounded above by `c` on `P` is a face (`Convex.IsFace`) of `P`. -/
theorem isFace_setOf_eq_of_le {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    {P : Set E} (φ : E →ₗ[ℝ] ℝ) (c : ℝ) (hle : ∀ x ∈ P, φ x ≤ c) :
    IsFace P {x ∈ P | φ x = c} := by
  rintro ⟨x₀, hx₀P, hx₀eq⟩
  refine ⟨φ.toContinuousLinearMap, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, LinearMap.coe_toContinuousLinearMap']
  exact and_congr_right fun hxP ↦
    ⟨fun h y hy ↦ (hle y hy).trans h.ge,
     fun hmax ↦ le_antisymm (hle x hxP) (hx₀eq ▸ hmax x₀ hx₀P)⟩

end Permanence

/-! ### 3. Exact evaluations, non-polyhedral obstructions, and sharpness witnesses -/

section Witnesses

/-- Every singleton `{x}` in any real vector space has extension complexity `0`. -/
@[simp]
theorem extensionComplexity_singleton {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    extensionComplexity ({x} : Set E) = 0 := by
  refine le_antisymm ?_ zero_le
  refine extensionComplexity_le_of_presentation (r := 0) (m := 0)
    (A := (0 : Matrix (Fin 0) (Fin 0) ℝ)) (b := (0 : Fin 0 → ℝ))
    (π := AffineMap.const ℝ (Fin 0 → ℝ) x) ?_
  ext y
  simp [Matrix.mem_halfspacePolyhedron_iff, eq_comm]

/-- The empty set `∅` in any real vector space has extension complexity `1`. -/
@[simp]
theorem extensionComplexity_empty {E : Type*} [AddCommGroup E] [Module ℝ E] :
    extensionComplexity (∅ : Set E) = 1 := by
  refine le_antisymm ?_ ?_
  · refine extensionComplexity_le_of_presentation (r := 0) (m := 1)
      (A := (0 : Matrix (Fin 1) (Fin 0) ℝ)) (b := fun _ ↦ -1)
      (π := AffineMap.const ℝ (Fin 0 → ℝ) 0) ?_
    ext y
    simp only [Set.mem_image, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
      Matrix.zero_mulVec, Pi.zero_apply, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro _ h _
    have h0 : (0 : ℝ) ≤ -1 := h 0
    norm_num at h0
  · rw [le_extensionComplexity_iff]
    intro r m A b π hπ
    by_contra hm
    have hm0 : m = 0 := by
      have : (m : ℕ∞) < 1 := not_le.mp hm
      exact Nat.lt_one_iff.mp (by exact_mod_cast this)
    subst hm0
    have h0 : (0 : Fin r → ℝ) ∈ A.halfspacePolyhedron b := fun i ↦ i.elim0
    have himg : π 0 ∈ (∅ : Set E) := hπ ▸ ⟨0, h0, rfl⟩
    exact Set.notMem_empty _ himg

/-- Every coordinate space `Set.univ : Set (Fin r → ℝ)` has extension complexity `0`. -/
@[simp]
theorem extensionComplexity_univ_fin (r : ℕ) :
    extensionComplexity (Set.univ : Set (Fin r → ℝ)) = 0 := by
  refine le_antisymm ?_ zero_le
  refine extensionComplexity_le_of_presentation (r := r) (m := 0)
    (A := (0 : Matrix (Fin 0) (Fin r) ℝ)) (b := (0 : Fin 0 → ℝ))
    (π := AffineMap.id ℝ (Fin r → ℝ)) ?_
  ext x
  simp [Matrix.mem_halfspacePolyhedron_iff]

/-- Sharpness witness for `IsFace.extensionComplexity_le` and `extensionComplexity_exposed_le`:
the empty set is a face of any singleton `{x}`, yet has strictly larger extension complexity
(`0 < 1`), showing the nonemptiness hypothesis cannot be dropped. -/
theorem exists_isFace_empty_extensionComplexity_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (x : E) :
    IsFace ({x} : Set E) ∅ ∧ extensionComplexity ({x} : Set E) < extensionComplexity (∅ : Set E) :=
  ⟨isFace_empty {x}, by simp⟩

/-- The closed unit interval `[0, 1] ⊆ ℝ` has extension complexity `2`. -/
theorem extensionComplexity_Icc_zero_one :
    extensionComplexity (Set.Icc (0 : ℝ) 1) = 2 := by
  refine le_antisymm ?_ ?_
  · let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let π : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj (0 : Fin 1)).toAffineMap
    refine extensionComplexity_le_of_presentation (r := 1) (m := 2) (A := A) (b := b) (π := π) ?_
    ext y
    simp only [Set.mem_image, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Fin.forall_fin_two,
      Set.mem_Icc]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    constructor
    · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, Fin.default_eq_zero,
        Matrix.of_apply, A, b] at hz0 hz1
      have hz0' : z 0 ≤ 1 := by simpa using hz0
      have hz1' : 0 ≤ z 0 := by
        simp only [h10, ↓reduceIte, neg_mul, one_mul, neg_nonpos] at hz1
        exact hz1
      exact ⟨hz1', hz0'⟩
    · rintro ⟨hy0, hy1⟩
      refine ⟨fun _ ↦ y, ⟨?_, ?_⟩, rfl⟩
      · simpa [Matrix.mulVec, dotProduct, A, b] using hy1
      · simpa [Matrix.mulVec, dotProduct, A, b, h10] using hy0
  · rw [le_extensionComplexity_iff]
    intro r m A b π hπ
    by_contra hm_lt
    have hm2 : m < 2 := by exact_mod_cast not_le.mp hm_lt
    have hz0 : ∃ z₀ ∈ A.halfspacePolyhedron b, π z₀ = 0 := by
      rw [← Set.mem_image, hπ]; exact ⟨le_rfl, zero_le_one⟩
    have hz1 : ∃ z₁ ∈ A.halfspacePolyhedron b, π z₁ = 1 := by
      rw [← Set.mem_image, hπ]; exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨z₀, hz₀Q, hπ₀⟩ := hz0
    obtain ⟨z₁, hz₁Q, hπ₁⟩ := hz1
    have hline_eval (t : ℝ) : π (AffineMap.lineMap z₀ z₁ t) = t := by
      rw [AffineMap.apply_lineMap, hπ₀, hπ₁, AffineMap.lineMap_apply_module, smul_zero, zero_add,
        smul_eq_mul, mul_one]
    rcases Nat.lt_succ_iff.mp hm2 with hm_le
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with rfl | rfl
    · have h2Q : AffineMap.lineMap z₀ z₁ (2 : ℝ) ∈ A.halfspacePolyhedron b := fun i ↦ i.elim0
      have h2I : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hline_eval 2]
        exact hπ ▸ ⟨_, h2Q, rfl⟩
      norm_num at h2I
    · have h0 := hz₀Q 0
      have h1 := hz₁Q 0
      by_cases hcmp : (A *ᵥ z₁) 0 ≤ (A *ᵥ z₀) 0
      · have h2Q : AffineMap.lineMap z₀ z₁ (2 : ℝ) ∈ A.halfspacePolyhedron b := fun i ↦ by
          rw [Subsingleton.elim i 0]
          have hlin : (A *ᵥ AffineMap.lineMap z₀ z₁ (2 : ℝ)) 0 =
              2 * (A *ᵥ z₁) 0 - (A *ᵥ z₀) 0 := by
            rw [AffineMap.lineMap_apply_module, Matrix.mulVec_add, Matrix.mulVec_smul,
              Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
              smul_eq_mul]
            ring
          rw [hlin]; linarith
        have h2I : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          rw [← hline_eval 2]
          exact hπ ▸ ⟨_, h2Q, rfl⟩
        norm_num at h2I
      · have hm1Q : AffineMap.lineMap z₀ z₁ (-1 : ℝ) ∈ A.halfspacePolyhedron b := fun i ↦ by
          rw [Subsingleton.elim i 0]
          have hlin : (A *ᵥ AffineMap.lineMap z₀ z₁ (-1 : ℝ)) 0 =
              2 * (A *ᵥ z₀) 0 - (A *ᵥ z₁) 0 := by
            rw [AffineMap.lineMap_apply_module, Matrix.mulVec_add, Matrix.mulVec_smul,
              Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
              smul_eq_mul]
            ring
          rw [hlin]; linarith [not_le.mp hcmp]
        have hm1I : (-1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          rw [← hline_eval (-1)]
          exact hπ ▸ ⟨_, hm1Q, rfl⟩
        norm_num at hm1I

/-- Every nondegenerate compact real interval `[a, b]` (`a < b`) has extension complexity `2`. -/
theorem extensionComplexity_Icc {a b : ℝ} (hab : a < b) :
    extensionComplexity (Set.Icc a b) = 2 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  let L : ℝ ≃ₗ[ℝ] ℝ :=
    { toFun := fun t ↦ (b - a) * t
      invFun := fun y ↦ y / (b - a)
      map_add' := fun x y ↦ mul_add (b - a) x y
      map_smul' := fun c x ↦ by simp [smul_eq_mul]; ring
      left_inv := fun t ↦ mul_div_cancel_left₀ t hne
      right_inv := fun y ↦ mul_div_cancel₀ y hne }
  let e : ℝ ≃ᵃ[ℝ] ℝ := L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ a)
  have he_apply (t : ℝ) : e t = a + (b - a) * t := by
    change (b - a) * t +ᵥ a = a + (b - a) * t
    rw [vadd_eq_add, add_comm]
  have himg : e '' Set.Icc (0 : ℝ) 1 = Set.Icc a b := by
    ext y
    simp only [Set.mem_image, Set.mem_Icc, he_apply]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hya, hyb⟩
      refine ⟨(y - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hya) (sub_pos.mpr hab).le,
        (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hyb a)⟩, ?_⟩
      field_simp
      ring
  rw [← himg, extensionComplexity_image_affineEquiv, extensionComplexity_Icc_zero_one]

/-- Every subset `P : Set (Fin d → ℝ)` of finite extension complexity is a half-space polyhedron
`M.halfspacePolyhedron v`. -/
theorem isHalfspacePolyhedron_of_extensionComplexity_ne_top {d : ℕ} {P : Set (Fin d → ℝ)}
    (hfin : extensionComplexity P ≠ ⊤) :
    ∃ (k : ℕ) (M : Matrix (Fin k) (Fin d) ℝ) (v : Fin k → ℝ),
      P = M.halfspacePolyhedron v := by
  obtain ⟨r, A, b, π, hπ⟩ := exists_presentation_of_extensionComplexity_ne_top hfin
  obtain ⟨k, M, v, hMv⟩ :=
    Optimization.exists_halfspacePolyhedron_image_linearMap A b π.linear
  refine ⟨k, M, v + M *ᵥ π 0, ?_⟩
  rw [← hπ]
  ext x
  have himg : (π '' A.halfspacePolyhedron b) =
      (fun y : Fin d → ℝ ↦ y + π 0) '' (π.linear '' A.halfspacePolyhedron b) := by
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨π.linear w, ⟨w, hw, rfl⟩, ?_⟩
      simpa using (π.map_vadd 0 w).symm
    · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, by simpa using π.map_vadd 0 w⟩
  rw [himg, hMv]
  simp only [Set.mem_image, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
    linarith [hy i]
  · intro hx
    refine ⟨x - π 0, fun i ↦ ?_, sub_add_cancel x (π 0)⟩
    have hi := hx i
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    rw [Pi.add_apply] at hi
    linarith

/-- Every subset `P : Set (Fin d → ℝ)` of finite extension complexity is topologically closed. -/
theorem isClosed_of_extensionComplexity_ne_top {d : ℕ} {P : Set (Fin d → ℝ)}
    (hfin : extensionComplexity P ≠ ⊤) :
    IsClosed P := by
  obtain ⟨k, M, v, rfl⟩ := isHalfspacePolyhedron_of_extensionComplexity_ne_top hfin
  exact M.isClosed_halfspacePolyhedron v

/-- Every nonempty open interval `(a, b) ⊆ ℝ` has infinite extension complexity `⊤`. -/
theorem extensionComplexity_Ioo_eq_top {a b : ℝ} (hab : a < b) :
    extensionComplexity (Set.Ioo a b) = ⊤ := by
  by_contra hne
  let e : ℝ ≃ᵃ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toAffineEquiv
  have hfin : extensionComplexity (e '' Set.Ioo a b) ≠ ⊤ := by
    simpa [extensionComplexity_image_affineEquiv] using hne
  have hclosed : IsClosed (e '' Set.Ioo a b) := isClosed_of_extensionComplexity_ne_top hfin
  have hcont : Continuous e :=
    continuous_pi fun _ ↦ continuous_id
  have hclosed_Ioo : IsClosed (Set.Ioo a b) := by
    have hpre : e ⁻¹' (e '' Set.Ioo a b) = Set.Ioo a b :=
      e.injective.preimage_image (Set.Ioo a b)
    rw [← hpre]
    exact hclosed.preimage hcont
  have ha_mem : a ∈ Set.Ioo a b := by
    rw [← hclosed_Ioo.closure_eq, closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩
  exact lt_irrefl a ha_mem.1

/-- The Euclidean closed unit disk in `EuclideanSpace ℝ (Fin 2)` has infinite extension
complexity `⊤`. -/
theorem extensionComplexity_closedBall_euclidean_fin_two :
    extensionComplexity (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = ⊤ := by
  by_contra hfin
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] (Fin 2 → ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.toAffineEquiv
  let P : Set (Fin 2 → ℝ) := e '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hPfin : extensionComplexity P ≠ ⊤ := by
    simpa [P, extensionComplexity_image_affineEquiv] using hfin
  obtain ⟨k, M, v, hPeq⟩ := isHalfspacePolyhedron_of_extensionComplexity_ne_top hPfin
  have hPne : P.Nonempty := ⟨e 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  rw [hPeq] at hPne
  obtain ⟨V, _, hV_sub, hV⟩ :=
    Optimization.exists_finset_isLeast_dotProduct_of_halfspacePolyhedron M v hPne
  rw [← hPeq] at hV_sub hV
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
      fun i ↦ if i = 0 then ((n : ℝ) ^ 2 - 1) / ((n : ℝ) ^ 2 + 1)
        else (2 * (n : ℝ)) / ((n : ℝ) ^ 2 + 1)
  have hu_norm (n : ℕ) : ‖u n‖ = 1 := by
    have hden : (n : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    have hsq : ∑ i : Fin 2, (u n i) ^ 2 = 1 := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.sum_univ_two, u, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
        Fin.isValue, ↓reduceIte, h10]
      change (((n : ℝ) ^ 2 - 1) / ((n : ℝ) ^ 2 + 1)) ^ 2 +
        ((2 * (n : ℝ)) / ((n : ℝ) ^ 2 + 1)) ^ 2 = 1
      field_simp
      ring
    have hmem : u n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
      simpa [one_pow] using hsq
    simpa [Metric.mem_sphere, dist_zero_right] using hmem
  have hu_inj : Function.Injective (fun n : ℕ ↦ e (-(u n))) := by
    intro n₁ n₂ heq
    have hneg : -(u n₁) = -(u n₂) := e.injective heq
    have hu_eq : u n₁ = u n₂ := neg_inj.mp hneg
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hu_eq
    simp only [u, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply, ↓reduceIte] at h0
    change ((n₁ : ℝ) ^ 2 - 1) / ((n₁ : ℝ) ^ 2 + 1) =
      ((n₂ : ℝ) ^ 2 - 1) / ((n₂ : ℝ) ^ 2 + 1) at h0
    have hd₁ : (n₁ : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    have hd₂ : (n₂ : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    rw [div_eq_div_iff hd₁ hd₂] at h0
    have hsq : (n₁ : ℝ) ^ 2 = (n₂ : ℝ) ^ 2 := by linarith
    have hnat : n₁ ^ 2 = n₂ ^ 2 := by exact_mod_cast hsq
    nlinarith
  have hmem_V (n : ℕ) : e (-(u n)) ∈ V := by
    let c : Fin 2 → ℝ := fun j ↦ u n j
    have hdot_eq (x : EuclideanSpace ℝ (Fin 2)) : c ⬝ᵥ e x = @inner ℝ _ _ (u n) x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [c, e, dotProduct, star_trivial, Fin.sum_univ_two, mul_comm]
    have hbdd : BddBelow ((c ⬝ᵥ ·) '' P) := by
      refine ⟨-1, ?_⟩
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      dsimp only
      rw [hdot_eq x]
      have hcs : |@inner ℝ _ _ (u n) x| ≤ ‖u n‖ * ‖x‖ := abs_real_inner_le_norm (u n) x
      have hxnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      rw [hu_norm n, one_mul] at hcs
      linarith [(abs_le.mp hcs).1]
    obtain ⟨v, hvV, hv_min⟩ := hV c hbdd
    obtain ⟨x, hx, rfl⟩ := hV_sub hvV
    have hneg_mem : -(u n) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, hu_norm n]
    have hle_neg : c ⬝ᵥ e x ≤ c ⬝ᵥ e (-(u n)) :=
      hv_min.2 ⟨e (-(u n)), ⟨-(u n), hneg_mem, rfl⟩, rfl⟩
    rw [hdot_eq x, hdot_eq (-(u n)), inner_neg_right, real_inner_self_eq_norm_sq, hu_norm n,
      real_inner_comm] at hle_neg
    have hxnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hsq_sum : ‖x + u n‖ ^ 2 ≤ 0 := by
      rw [norm_add_sq_real, hu_norm n, one_pow]
      norm_num at hle_neg
      linarith
    have hzero : x + u n = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_sum (sq_nonneg _)))
    have hxeq : x = -(u n) := eq_neg_of_add_eq_zero_left hzero
    rwa [← hxeq]
  exact Set.infinite_range_of_injective hu_inj
    (V.finite_toSet.subset (Set.range_subset_iff.mpr hmem_V))

end Witnesses

/-! ### 4. Correlation polytope and Kaibel–Weltge exponential lower bound -/

section CorrelationPolytope

/-- Characteristic `0/1` rank-1 indicator matrix vertex `S × S` in `Fin m × Fin m → ℝ`
corresponding to a subset `S : Finset (Fin m)`. -/
def corrVert (m : ℕ) (S : Finset (Fin m)) : Fin m × Fin m → ℝ :=
  fun p ↦ if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0

/-- Definitional unfolding of `Convex.corrVert`. -/
theorem corrVert_def (m : ℕ) (S : Finset (Fin m)) :
    corrVert m S = fun p ↦ if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0 :=
  rfl

/-- Coordinate evaluation of `Convex.corrVert`. -/
@[simp, grind =]
theorem corrVert_apply (m : ℕ) (S : Finset (Fin m)) (p : Fin m × Fin m) :
    corrVert m S p = if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0 :=
  rfl

/-- The **correlation polytope** `CORR(m) ⊆ ℝ^(m × m)`, defined as the convex hull of all
rank-1 `0/1` symmetric matrices `corrVert m S` for `S ⊆ Fin m`. -/
def correlationPolytope (m : ℕ) : Set (Fin m × Fin m → ℝ) :=
  convexHull ℝ (Set.range (corrVert m))

/-- Definitional unfolding of `Convex.correlationPolytope`. -/
theorem correlationPolytope_def (m : ℕ) :
    correlationPolytope m = convexHull ℝ (Set.range (corrVert m)) :=
  rfl

/-- Every vertex `corrVert m S` belongs to `correlationPolytope m`. -/
theorem corrVert_mem_correlationPolytope (m : ℕ) (S : Finset (Fin m)) :
    corrVert m S ∈ correlationPolytope m :=
  subset_convexHull ℝ (Set.range (corrVert m)) ⟨S, rfl⟩

/-- Every correlation polytope is nonempty. -/
theorem correlationPolytope_nonempty (m : ℕ) : (correlationPolytope m).Nonempty :=
  ⟨corrVert m ∅, corrVert_mem_correlationPolytope m ∅⟩

/-- Every correlation polytope is convex. -/
theorem convex_correlationPolytope (m : ℕ) : Convex ℝ (correlationPolytope m) :=
  convex_convexHull ℝ _

/-- Every correlation polytope `correlationPolytope m` is a convex polytope. -/
theorem isPolytope_correlationPolytope (m : ℕ) : IsPolytope (correlationPolytope m) := by
  classical
  refine ⟨Finset.univ.image (corrVert m), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rfl

/-- For `m = 0`, `correlationPolytope 0` is a singleton and has extension complexity `0`. -/
@[simp]
theorem extensionComplexity_correlationPolytope_zero :
    extensionComplexity (correlationPolytope 0) = 0 := by
  have hsub : Subsingleton (Fin 0 × Fin 0 → ℝ) := inferInstance
  have heq : correlationPolytope 0 = {(0 : Fin 0 × Fin 0 → ℝ)} := by
    have hrange : Set.range (corrVert 0) = {(0 : Fin 0 × Fin 0 → ℝ)} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨S, rfl⟩; exact Subsingleton.elim _ _
      · intro hx; exact ⟨∅, Subsingleton.elim _ _⟩
    rw [correlationPolytope_def, hrange, convexHull_singleton]
  rw [heq, extensionComplexity_singleton]

/-- For `m = 1`, `correlationPolytope 1` is affinely equivalent to `[0, 1]` and has extension
complexity `2`. -/
@[simp]
theorem extensionComplexity_correlationPolytope_one :
    extensionComplexity (correlationPolytope 1) = 2 := by
  let L : (Fin 1 × Fin 1 → ℝ) ≃ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x (0, 0)
      invFun := fun t _ ↦ t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by ext ⟨i, j⟩; fin_cases i; fin_cases j; rfl
      right_inv := fun _ ↦ rfl }
  let e : (Fin 1 × Fin 1 → ℝ) ≃ᵃ[ℝ] ℝ := L.toAffineEquiv
  have himg_range : e '' Set.range (corrVert 1) = {(0 : ℝ), 1} := by
    ext t
    simp only [Set.mem_image, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨S, rfl⟩, rfl⟩
      by_cases h0 : (0 : Fin 1) ∈ S
      · right; simp [e, L, h0]
      · left; simp [e, L, h0]
    · rintro (rfl | rfl)
      · exact ⟨corrVert 1 ∅, ⟨∅, rfl⟩, by simp [e, L]⟩
      · exact ⟨corrVert 1 {0}, ⟨{0}, rfl⟩, by simp [e, L]⟩
  have himg : e '' correlationPolytope 1 = Set.Icc (0 : ℝ) 1 := by
    rw [correlationPolytope_def]
    change e.toAffineMap '' convexHull ℝ (Set.range (corrVert 1)) = Set.Icc (0 : ℝ) 1
    rw [AffineMap.image_convexHull]
    change convexHull ℝ (e '' Set.range (corrVert 1)) = Set.Icc (0 : ℝ) 1
    rw [himg_range, convexHull_pair, segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [← extensionComplexity_image_affineEquiv (correlationPolytope 1) e, himg,
    extensionComplexity_Icc_zero_one]

/-- **Kaibel–Weltge disjoint rectangle lemma**: if `A, B ⊆ 𝒫(Fin m)` satisfy `|S ∩ T| ≠ 1` for
all `S ∈ A` and `T ∈ B`, then there are at most `2 ^ m` disjoint pairs `(S, T) ∈ A × B`. -/
theorem card_filter_disjoint_le_two_pow :
    ∀ (m : ℕ) (A B : Finset (Finset (Fin m))),
      (∀ S ∈ A, ∀ T ∈ B, (S ∩ T).card ≠ 1) →
      ((A ×ˢ B).filter fun p ↦ Disjoint p.1 p.2).card ≤ 2 ^ m
  | 0, A, B, _ => by
    have hcard : ∀ C : Finset (Finset (Fin 0)), C.card ≤ 1 := fun C ↦
      Finset.card_le_one.mpr fun S _ T _ ↦ by ext i; exact i.elim0
    calc ((A ×ˢ B).filter fun p ↦ Disjoint p.1 p.2).card
        ≤ (A ×ˢ B).card := Finset.card_filter_le _ _
      _ = A.card * B.card := Finset.card_product A B
      _ ≤ 1 * 1 := Nat.mul_le_mul (hcard A) (hcard B)
      _ = 2 ^ 0 := by norm_num
  | m + 1, A, B, h => by
    classical
    let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective (n := m)⟩
    let drop (S : Finset (Fin (m + 1))) : Finset (Fin m) :=
      Finset.univ.filter fun j ↦ j.succ ∈ S
    have hdrop_mem (S : Finset (Fin (m + 1))) (j : Fin m) : j ∈ drop S ↔ j.succ ∈ S := by
      simp [drop]
    have hdrop_inter (S T : Finset (Fin (m + 1))) : drop (S ∩ T) = drop S ∩ drop T := by
      ext j; simp [hdrop_mem]
    have hdrop_disj {S T : Finset (Fin (m + 1))} (hST : Disjoint S T) :
        Disjoint (drop S) (drop T) :=
      Finset.disjoint_left.mpr fun j hjS hjT ↦
        Finset.disjoint_left.mp hST ((hdrop_mem S j).mp hjS) ((hdrop_mem T j).mp hjT)
    have hmap_of_notMem {U : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∉ U) :
        (drop U).map emb = U := by
      ext x
      refine Fin.cases ?_ (fun j ↦ ?_) x
      · simp [h0, emb]
      · simp only [Finset.mem_map, hdrop_mem, emb, Function.Embedding.coeFn_mk, Fin.succ_inj,
          exists_eq_right]
    have hcard_drop_of_notMem {U : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∉ U) :
        (drop U).card = U.card := by
      rw [← Finset.card_map emb, hmap_of_notMem h0]
    have hdrop_inj_notMem {S₁ S₂ : Finset (Fin (m + 1))} (h1 : (0 : Fin (m + 1)) ∉ S₁)
        (h2 : (0 : Fin (m + 1)) ∉ S₂) (heq : drop S₁ = drop S₂) : S₁ = S₂ := by
      rw [← hmap_of_notMem h1, ← hmap_of_notMem h2, heq]
    have hdrop_inj_mem {S₁ S₂ : Finset (Fin (m + 1))} (h1 : (0 : Fin (m + 1)) ∈ S₁)
        (h2 : (0 : Fin (m + 1)) ∈ S₂) (heq : drop S₁ = drop S₂) : S₁ = S₂ := by
      ext x
      refine Fin.cases (by simp [h1, h2]) (fun j ↦ ?_) x
      simpa only [← hdrop_mem] using Finset.ext_iff.mp heq j
    let A₀ : Finset (Finset (Fin m)) := (A.filter fun S ↦ (0 : Fin (m + 1)) ∉ S).image drop
    let A₁ : Finset (Finset (Fin m)) := (A.filter fun S ↦ (0 : Fin (m + 1)) ∈ S).image drop
    let B₀ : Finset (Finset (Fin m)) := (B.filter fun T ↦ (0 : Fin (m + 1)) ∉ T).image drop
    let B₁ : Finset (Finset (Fin m)) := (B.filter fun T ↦ (0 : Fin (m + 1)) ∈ T).image drop
    have hP₁_hyp : ∀ S' ∈ A₀ ∪ A₁, ∀ T' ∈ B₀, (S' ∩ T').card ≠ 1 := by
      intro S' hS' T' hT'
      have hS_ex : ∃ S ∈ A, drop S = S' := by
        rcases Finset.mem_union.mp hS' with hS' | hS'
        · obtain ⟨S, hSA, rfl⟩ := Finset.mem_image.mp hS'
          exact ⟨S, (Finset.mem_filter.mp hSA).1, rfl⟩
        · obtain ⟨S, hSA, rfl⟩ := Finset.mem_image.mp hS'
          exact ⟨S, (Finset.mem_filter.mp hSA).1, rfl⟩
      obtain ⟨S, hSA, rfl⟩ := hS_ex
      obtain ⟨T, hTB, rfl⟩ := Finset.mem_image.mp hT'
      obtain ⟨hTB_mem, hT0⟩ := Finset.mem_filter.mp hTB
      have h0ST : (0 : Fin (m + 1)) ∉ S ∩ T := fun hm ↦ hT0 (Finset.mem_inter.mp hm).2
      rw [← hdrop_inter, hcard_drop_of_notMem h0ST]
      exact h S hSA T hTB_mem
    have hP₂_hyp : ∀ S' ∈ A₀, ∀ T' ∈ B₀ ∪ B₁, (S' ∩ T').card ≠ 1 := by
      intro S' hS' T' hT'
      obtain ⟨S, hSA, rfl⟩ := Finset.mem_image.mp hS'
      obtain ⟨hSA_mem, hS0⟩ := Finset.mem_filter.mp hSA
      have hT_ex : ∃ T ∈ B, drop T = T' := by
        rcases Finset.mem_union.mp hT' with hT' | hT'
        · obtain ⟨T, hTB, rfl⟩ := Finset.mem_image.mp hT'
          exact ⟨T, (Finset.mem_filter.mp hTB).1, rfl⟩
        · obtain ⟨T, hTB, rfl⟩ := Finset.mem_image.mp hT'
          exact ⟨T, (Finset.mem_filter.mp hTB).1, rfl⟩
      obtain ⟨T, hTB, rfl⟩ := hT_ex
      have h0ST : (0 : Fin (m + 1)) ∉ S ∩ T := fun hm ↦ hS0 (Finset.mem_inter.mp hm).1
      rw [← hdrop_inter, hcard_drop_of_notMem h0ST]
      exact h S hSA_mem T hTB
    have hno_both : ∀ {S' T' : Finset (Fin m)}, S' ∈ A₁ → T' ∈ B₁ → ¬ Disjoint S' T' := by
      intro S' T' hS' hT' hdisj
      obtain ⟨S, hSA, rfl⟩ := Finset.mem_image.mp hS'
      obtain ⟨hSA_mem, hS0⟩ := Finset.mem_filter.mp hSA
      obtain ⟨T, hTB, rfl⟩ := Finset.mem_image.mp hT'
      obtain ⟨hTB_mem, hT0⟩ := Finset.mem_filter.mp hTB
      have hinter : S ∩ T = {0} := by
        ext x
        refine Fin.cases (by simp [hS0, hT0]) (fun j ↦ ?_) x
        simp only [Finset.mem_inter, Finset.mem_singleton, Fin.succ_ne_zero, iff_false, not_and]
        intro hjS hjT
        exact Finset.disjoint_left.mp hdisj ((hdrop_mem S j).mpr hjS) ((hdrop_mem T j).mpr hjT)
      have hcard1 : (S ∩ T).card = 1 := by rw [hinter, Finset.card_singleton]
      exact h S hSA_mem T hTB_mem hcard1
    let D := (A ×ˢ B).filter fun p ↦ Disjoint p.1 p.2
    let P₁ := ((A₀ ∪ A₁) ×ˢ B₀).filter fun p ↦ Disjoint p.1 p.2
    let P₂ := (A₀ ×ˢ (B₀ ∪ B₁)).filter fun p ↦ Disjoint p.1 p.2
    let Q := P₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ P₂.map ⟨Sum.inr, Sum.inr_injective⟩
    let φ : Finset (Fin (m + 1)) × Finset (Fin (m + 1)) →
        (Finset (Fin m) × Finset (Fin m)) ⊕ (Finset (Fin m) × Finset (Fin m)) :=
      fun p ↦
        if (0 : Fin (m + 1)) ∈ p.1 then Sum.inl (drop p.1, drop p.2)
        else if (0 : Fin (m + 1)) ∈ p.2 then Sum.inr (drop p.1, drop p.2)
        else if drop p.1 ∈ A₁ then Sum.inr (drop p.1, drop p.2)
        else Sum.inl (drop p.1, drop p.2)
    have hD_le_Q : D.card ≤ Q.card := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro p hp
        obtain ⟨hpAB, hdisj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hpAB
        by_cases h01 : (0 : Fin (m + 1)) ∈ p.1
        · have h02 : (0 : Fin (m + 1)) ∉ p.2 :=
            fun h2 ↦ Finset.disjoint_left.mp hdisj h01 h2
          have hφ : φ p = Sum.inl (drop p.1, drop p.2) := by
            simp only [φ, h01, ↓reduceIte]
          rw [hφ]
          refine Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ?_))
          refine ⟨(drop p.1, drop p.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
            hdrop_disj hdisj⟩, rfl⟩
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨hpA, h01⟩))
          · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpB, h02⟩)
        · by_cases h02 : (0 : Fin (m + 1)) ∈ p.2
          · have hφ : φ p = Sum.inr (drop p.1, drop p.2) := by
              simp only [φ, h01, h02, ↓reduceIte]
            rw [hφ]
            refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_map.mpr ?_))
            refine ⟨(drop p.1, drop p.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
              hdrop_disj hdisj⟩, rfl⟩
            · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpA, h01⟩)
            · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
                (Finset.mem_filter.mpr ⟨hpB, h02⟩))
          · have hA0 : drop p.1 ∈ A₀ :=
              Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpA, h01⟩)
            have hB0 : drop p.2 ∈ B₀ :=
              Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpB, h02⟩)
            by_cases hA1 : drop p.1 ∈ A₁
            · have hφ : φ p = Sum.inr (drop p.1, drop p.2) := by
                simp only [φ, h01, h02, hA1, ↓reduceIte]
              rw [hφ]
              refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_map.mpr ?_))
              exact ⟨(drop p.1, drop p.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨hA0, Finset.mem_union_left _ hB0⟩, hdrop_disj hdisj⟩, rfl⟩
            · have hφ : φ p = Sum.inl (drop p.1, drop p.2) := by
                simp only [φ, h01, h02, hA1, ↓reduceIte]
              rw [hφ]
              refine Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ?_))
              exact ⟨(drop p.1, drop p.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_union_left _ hA0, hB0⟩, hdrop_disj hdisj⟩, rfl⟩
      · intro p hp q hq heq
        obtain ⟨hpAB, hp_disj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hpAB
        obtain ⟨hqAB, hq_disj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        obtain ⟨hqA, hqB⟩ := Finset.mem_product.mp hqAB
        have hdrop_eq : drop p.1 = drop q.1 ∧ drop p.2 = drop q.2 := by
          dsimp only [φ] at heq
          split_ifs at heq <;>
            simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at heq <;>
            exact heq
        obtain ⟨h1, h2⟩ := hdrop_eq
        have h01_iff : (0 : Fin (m + 1)) ∈ p.1 ↔ (0 : Fin (m + 1)) ∈ q.1 := by
          constructor
          · intro hp1
            by_contra hq1
            have hpA1 : drop p.1 ∈ A₁ :=
              Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpA, hp1⟩)
            have hqA1 : drop q.1 ∈ A₁ := h1 ▸ hpA1
            dsimp only [φ] at heq
            simp only [hp1, hq1, hqA1, ↓reduceIte] at heq
            by_cases hq2 : (0 : Fin (m + 1)) ∈ q.2 <;>
              simp only [hq2, ↓reduceIte] at heq <;> cases heq
          · intro hq1
            by_contra hp1
            have hqA1 : drop q.1 ∈ A₁ :=
              Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hqA, hq1⟩)
            have hpA1 : drop p.1 ∈ A₁ := h1.symm ▸ hqA1
            dsimp only [φ] at heq
            simp only [hp1, hq1, hpA1, ↓reduceIte] at heq
            by_cases hp2 : (0 : Fin (m + 1)) ∈ p.2 <;>
              simp only [hp2, ↓reduceIte] at heq <;> cases heq
        have h02_iff : (0 : Fin (m + 1)) ∈ p.2 ↔ (0 : Fin (m + 1)) ∈ q.2 := by
          constructor
          · intro hp2
            by_contra hq2
            have hp1 : (0 : Fin (m + 1)) ∉ p.1 := fun h ↦ Finset.disjoint_left.mp hp_disj h hp2
            have hq1 : (0 : Fin (m + 1)) ∉ q.1 := mt h01_iff.mpr hp1
            have hpB1 : drop p.2 ∈ B₁ :=
              Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpB, hp2⟩)
            have hqB1 : drop q.2 ∈ B₁ := h2 ▸ hpB1
            dsimp only [φ] at heq
            simp only [hp1, hp2, hq1, hq2, ↓reduceIte] at heq
            by_cases hqA1 : drop q.1 ∈ A₁
            · exact hno_both hqA1 hqB1 (hdrop_disj hq_disj)
            · simp only [hqA1, ↓reduceIte] at heq
              cases heq
          · intro hq2
            by_contra hp2
            have hq1 : (0 : Fin (m + 1)) ∉ q.1 := fun h ↦ Finset.disjoint_left.mp hq_disj h hq2
            have hp1 : (0 : Fin (m + 1)) ∉ p.1 := mt h01_iff.mp hq1
            have hqB1 : drop q.2 ∈ B₁ :=
              Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hqB, hq2⟩)
            have hpB1 : drop p.2 ∈ B₁ := h2.symm ▸ hqB1
            dsimp only [φ] at heq
            simp only [hp1, hp2, hq1, hq2, ↓reduceIte] at heq
            by_cases hpA1 : drop p.1 ∈ A₁
            · exact hno_both hpA1 hpB1 (hdrop_disj hp_disj)
            · simp only [hpA1, ↓reduceIte] at heq
              cases heq
        have hp1_eq : p.1 = q.1 := by
          by_cases hp1 : (0 : Fin (m + 1)) ∈ p.1
          · exact hdrop_inj_mem hp1 (h01_iff.mp hp1) h1
          · exact hdrop_inj_notMem hp1 (mt h01_iff.mpr hp1) h1
        have hp2_eq : p.2 = q.2 := by
          by_cases hp2 : (0 : Fin (m + 1)) ∈ p.2
          · exact hdrop_inj_mem hp2 (h02_iff.mp hp2) h2
          · exact hdrop_inj_notMem hp2 (mt h02_iff.mpr hp2) h2
        exact Prod.ext hp1_eq hp2_eq
    have hIH₁ : P₁.card ≤ 2 ^ m := card_filter_disjoint_le_two_pow m (A₀ ∪ A₁) B₀ hP₁_hyp
    have hIH₂ : P₂.card ≤ 2 ^ m := card_filter_disjoint_le_two_pow m A₀ (B₀ ∪ B₁) hP₂_hyp
    calc D.card ≤ Q.card := hD_le_Q
      _ ≤ (P₁.map ⟨Sum.inl, Sum.inl_injective⟩).card +
          (P₂.map ⟨Sum.inr, Sum.inr_injective⟩).card := Finset.card_union_le _ _
      _ = P₁.card + P₂.card := by simp
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add hIH₁ hIH₂
      _ = 2 ^ (m + 1) := by ring

private lemma card_filter_disjoint_univ (m : ℕ) :
    ((Finset.univ ×ˢ Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
      fun p ↦ Disjoint p.1 p.2).card = 3 ^ m := by
  classical
  let D : Finset (Finset (Fin m) × Finset (Fin m)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ Disjoint p.1 p.2
  let e : (Fin m → Fin 3) ≃ D :=
    { toFun := fun f ↦
        ⟨(Finset.univ.filter fun i ↦ f i = 0, Finset.univ.filter fun i ↦ f i = 1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Finset.disjoint_left.mpr fun i hi0 hi1 ↦ by
              have h0 := (Finset.mem_filter.mp hi0).2
              have h1 := (Finset.mem_filter.mp hi1).2
              simp [h0] at h1⟩⟩
      invFun := fun ⟨p, _⟩ i ↦ if i ∈ p.1 then 0 else if i ∈ p.2 then 1 else 2
      left_inv := fun f ↦ by
        funext i
        dsimp only
        split_ifs with h0 h1
        · exact ((Finset.mem_filter.mp h0).2).symm
        · exact ((Finset.mem_filter.mp h1).2).symm
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
          have hlt := (f i).isLt
          apply Fin.ext
          change (2 : ℕ) = (f i).val
          omega
      right_inv := fun ⟨⟨S, T⟩, hp⟩ ↦ by
        have hdisj : Disjoint S T := (Finset.mem_filter.mp hp).2
        ext i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hS : i ∈ S
          · have hT : i ∉ T := fun ht ↦ Finset.disjoint_left.mp hdisj hS ht
            simp [hS, hT]
          · by_cases hT : i ∈ T <;> simp [hS, hT] }
  rw [← Fintype.card_coe D, ← Fintype.card_congr e]
  simp

/-- **Kaibel–Weltge lower bound** for any `n`-inequality extended formulation of
`correlationPolytope m`: `3 ^ m ≤ (n + 1) * 2 ^ m`. -/
theorem kaibelWeltge_le_of_presentation {m r n : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    {b : Fin n → ℝ} {π : (Fin r → ℝ) →ᵃ[ℝ] (Fin m × Fin m → ℝ)}
    (hπ : π '' A.halfspacePolyhedron b = correlationPolytope m) :
    3 ^ m ≤ (n + 1) * 2 ^ m := by
  classical
  let L : Finset (Fin m) → ((Fin m × Fin m → ℝ) →ₗ[ℝ] ℝ) := fun T ↦
    { toFun := fun x ↦ 2 * (∑ i ∈ T, x (i, i)) - ∑ i ∈ T, ∑ j ∈ T, x (i, j)
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        ring }
  have hL_vert (T S : Finset (Fin m)) :
      L T (corrVert m S) = 1 - (1 - ((S ∩ T).card : ℝ)) ^ 2 := by
    have hdiag : ∑ i ∈ T, corrVert m S (i, i) = ((S ∩ T).card : ℝ) := by
      have hsum : ∑ i ∈ T, corrVert m S (i, i) = ∑ i ∈ T, (if i ∈ S then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [corrVert_apply]
      rw [hsum, Finset.sum_ite_mem, Finset.inter_comm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsq : ∑ i ∈ T, ∑ j ∈ T, corrVert m S (i, j) = ((S ∩ T).card : ℝ) ^ 2 := by
      have hinner (i : Fin m) :
          ∑ j ∈ T, corrVert m S (i, j) =
            if i ∈ S then ((S ∩ T).card : ℝ) else 0 := by
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, corrVert_apply, true_and]
          rw [Finset.sum_ite_mem, Finset.inter_comm, Finset.sum_const, nsmul_eq_mul, mul_one]
        · simp [hi, corrVert_apply]
      calc ∑ i ∈ T, ∑ j ∈ T, corrVert m S (i, j)
          = ∑ i ∈ T, (if i ∈ S then ((S ∩ T).card : ℝ) else 0) :=
              Finset.sum_congr rfl fun i _ ↦ hinner i
        _ = ((S ∩ T).card : ℝ) * ((S ∩ T).card : ℝ) := by
              rw [Finset.sum_ite_mem, Finset.inter_comm, Finset.sum_const, nsmul_eq_mul]
        _ = ((S ∩ T).card : ℝ) ^ 2 := (sq _).symm
    change 2 * (∑ i ∈ T, corrVert m S (i, i)) - ∑ i ∈ T, ∑ j ∈ T, corrVert m S (i, j) = _
    rw [hdiag, hsq]
    ring
  have hL_le (T : Finset (Fin m)) : ∀ x ∈ correlationPolytope m, L T x ≤ 1 := by
    have hconv : Convex ℝ {x : Fin m × Fin m → ℝ | L T x ≤ 1} :=
      (convex_Iic 1).linear_preimage (L T)
    refine convexHull_min ?_ hconv
    rintro _ ⟨S, rfl⟩
    rw [Set.mem_ofPred_eq, hL_vert T S]
    nlinarith [sq_nonneg (1 - ((S ∩ T).card : ℝ))]
  choose z hzQ hzπ using fun S : Finset (Fin m) ↦
    (hπ ▸ corrVert_mem_correlationPolytope m S :
      corrVert m S ∈ π '' A.halfspacePolyhedron b)
  have hQne : (A.halfspacePolyhedron b).Nonempty := ⟨z ∅, hzQ ∅⟩
  let g : Finset (Fin m) → (Fin r → ℝ) := fun T k ↦ L T (π.linear (Pi.single k 1))
  have hLπ (T : Finset (Fin m)) (w : Fin r → ℝ) : L T (π w) = g T ⬝ᵥ w + L T (π 0) := by
    have hπw : π w = π.linear w + π 0 := by simpa using π.map_vadd 0 w
    have hwsum : w = ∑ k : Fin r, w k • Pi.single k (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hπw, map_add]
    congr 1
    conv_lhs => rw [hwsum]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, g]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hdual : ∀ T : Finset (Fin m),
      ∃ u : Fin n → ℝ, 0 ≤ u ∧ Aᵀ *ᵥ u = g T ∧ u ⬝ᵥ b ≤ 1 - L T (π 0) := by
    intro T
    refine (A.farkas_affine hQne (g T) (1 - L T (π 0))).mp fun w hw ↦ ?_
    have hp : π w ∈ correlationPolytope m := hπ ▸ ⟨w, hw, rfl⟩
    linarith [hL_le T (π w) hp, hLπ T w]
  choose u hu_nn hu_eq hu_dot using hdual
  let δ : Finset (Fin m) → ℝ := fun T ↦ 1 - L T (π 0) - u T ⬝ᵥ b
  have hδ_nn (T : Finset (Fin m)) : 0 ≤ δ T := sub_nonneg.mpr (hu_dot T)
  let M : Finset (Fin m) → Option (Fin n) → ℝ := fun S i ↦
    match i with
    | none => 1
    | some k => b k - (A *ᵥ z S) k
  let N : Finset (Fin m) → Option (Fin n) → ℝ := fun T i ↦
    match i with
    | none => δ T
    | some k => u T k
  have hM_nn (S : Finset (Fin m)) (i : Option (Fin n)) : 0 ≤ M S i := by
    cases i with
    | none => exact zero_le_one
    | some k => exact sub_nonneg.mpr (hzQ S k)
  have hN_nn (T : Finset (Fin m)) (i : Option (Fin n)) : 0 ≤ N T i := by
    cases i with
    | none => exact hδ_nn T
    | some k => exact hu_nn T k
  have hfact (S T : Finset (Fin m)) :
      ∑ i : Option (Fin n), M S i * N T i = (1 - ((S ∩ T).card : ℝ)) ^ 2 := by
    have hadj : (u T) ⬝ᵥ (A *ᵥ z S) = g T ⬝ᵥ z S := by
      rw [← hu_eq T]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hLval : L T (corrVert m S) = g T ⬝ᵥ z S + L T (π 0) := by
      rw [← hzπ S]; exact hLπ T (z S)
    rw [Fintype.sum_option]
    have hsum_some :
        ∑ k : Fin n, M S (some k) * N T (some k) = u T ⬝ᵥ b - u T ⬝ᵥ (A *ᵥ z S) := by
      simp only [M, N, dotProduct, sub_mul, Finset.sum_sub_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum_some]
    dsimp only [M, N, δ]
    linarith [hL_vert T S, hLval, hadj]
  let Arec (i : Option (Fin n)) : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun S ↦ 0 < M S i
  let Brec (i : Option (Fin n)) : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun T ↦ 0 < N T i
  have hrect (i : Option (Fin n)) :
      ((Arec i ×ˢ Brec i).filter fun p ↦ Disjoint p.1 p.2).card ≤ 2 ^ m := by
    refine card_filter_disjoint_le_two_pow m (Arec i) (Brec i) fun S hS T hT hcard1 ↦ ?_
    have hMpos : 0 < M S i := (Finset.mem_filter.mp hS).2
    have hNpos : 0 < N T i := (Finset.mem_filter.mp hT).2
    have hprod_pos : 0 < M S i * N T i := mul_pos hMpos hNpos
    have hle_sum : M S i * N T i ≤ ∑ j : Option (Fin n), M S j * N T j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hM_nn S j) (hN_nn T j)) (Finset.mem_univ i)
    have h0 : (1 - ((S ∩ T).card : ℝ)) ^ 2 = 0 := by rw [hcard1]; norm_num
    linarith [hfact S T]
  let D : Finset (Finset (Fin m) × Finset (Fin m)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ Disjoint p.1 p.2
  have hcover :
      D ⊆ Finset.univ.biUnion fun i : Option (Fin n) ↦
        (Arec i ×ˢ Brec i).filter fun p ↦ Disjoint p.1 p.2 := by
    intro ⟨S, T⟩ hp
    have hdisj : Disjoint S T := (Finset.mem_filter.mp hp).2
    have hinter0 : S ∩ T = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
    have hsum1 : ∑ i : Option (Fin n), M S i * N T i = 1 := by
      rw [hfact S T, hinter0, Finset.card_empty]; norm_num
    have hex : ∃ i ∈ (Finset.univ : Finset (Option (Fin n))), 0 < M S i * N T i := by
      by_contra hnone
      push Not at hnone
      have hle0 : ∑ i : Option (Fin n), M S i * N T i ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ hnone i (Finset.mem_univ i)
      linarith
    obtain ⟨i, _, hpos⟩ := hex
    have hMpos : 0 < M S i := by
      by_contra hle; push Not at hle
      have h0 : M S i * N T i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (hN_nn T i)
      linarith
    have hNpos : 0 < N T i := by
      by_contra hle; push Not at hle
      have h0 : M S i * N T i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hM_nn S i) hle
      linarith
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ S, hMpos⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ T, hNpos⟩⟩, hdisj⟩⟩
  calc 3 ^ m = D.card := (card_filter_disjoint_univ m).symm
    _ ≤ (Finset.univ.biUnion fun i : Option (Fin n) ↦
          (Arec i ×ˢ Brec i).filter fun p ↦ Disjoint p.1 p.2).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ i : Option (Fin n), ((Arec i ×ˢ Brec i).filter fun p ↦ Disjoint p.1 p.2).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Option (Fin n), 2 ^ m := Finset.sum_le_sum fun i _ ↦ hrect i
    _ = (n + 1) * 2 ^ m := by simp [Fintype.card_option]

/-- Real-valued **Kaibel–Weltge lower bound** for any `n`-inequality extended formulation of
`correlationPolytope m`: `(3 / 2 : ℝ) ^ m - 1 ≤ n`. -/
theorem kaibelWeltge_real_le_of_presentation {m r n : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    {b : Fin n → ℝ} {π : (Fin r → ℝ) →ᵃ[ℝ] (Fin m × Fin m → ℝ)}
    (hπ : π '' A.halfspacePolyhedron b = correlationPolytope m) :
    (3 / 2 : ℝ) ^ m - 1 ≤ (n : ℝ) := by
  have hnat : (3 ^ m : ℝ) ≤ ((n : ℝ) + 1) * (2 ^ m : ℝ) := by
    exact_mod_cast kaibelWeltge_le_of_presentation hπ
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  have hdiv : (3 / 2 : ℝ) ^ m ≤ (n : ℝ) + 1 := by
    rw [div_pow, div_le_iff₀ hpow_pos]
    exact hnat
  linarith

/-- **Kaibel–Weltge exponential lower bound** on `extensionComplexity (correlationPolytope m)`:
`(3 ^ m : ℕ∞) ≤ (extensionComplexity (correlationPolytope m) + 1) * (2 ^ m : ℕ∞)`. -/
theorem kaibelWeltge_correlationPolytope_lower_bound (m : ℕ) :
    (3 ^ m : ℕ∞) ≤ (extensionComplexity (correlationPolytope m) + 1) * (2 ^ m : ℕ∞) := by
  have hfin : extensionComplexity (correlationPolytope m) ≠ ⊤ :=
    extensionComplexity_ne_top_of_isPolytope (isPolytope_correlationPolytope m)
  obtain ⟨r, A, b, π, hπ⟩ := exists_presentation_of_extensionComplexity_ne_top hfin
  have hm_eq : ((extensionComplexity (correlationPolytope m)).toNat : ℕ∞) =
      extensionComplexity (correlationPolytope m) := ENat.natCast_toNat hfin
  have hnat : 3 ^ m ≤ ((extensionComplexity (correlationPolytope m)).toNat + 1) * 2 ^ m :=
    kaibelWeltge_le_of_presentation hπ
  rw [← hm_eq]
  exact_mod_cast hnat

/-- Real-valued **Kaibel–Weltge lower bound** on `extensionComplexity (correlationPolytope m)`:
`(3 / 2 : ℝ) ^ m - 1 ≤ (extensionComplexity (correlationPolytope m)).toNat`. -/
theorem kaibelWeltge_correlationPolytope_real_lower_bound (m : ℕ) :
    (3 / 2 : ℝ) ^ m - 1 ≤ ((extensionComplexity (correlationPolytope m)).toNat : ℝ) := by
  have hfin : extensionComplexity (correlationPolytope m) ≠ ⊤ :=
    extensionComplexity_ne_top_of_isPolytope (isPolytope_correlationPolytope m)
  obtain ⟨r, A, b, π, hπ⟩ := exists_presentation_of_extensionComplexity_ne_top hfin
  exact kaibelWeltge_real_le_of_presentation hπ

/-- **Superpolynomiality of the correlation polytope**: for every polynomial `p : Polynomial ℕ`,
there exists `M : ℕ` such that `((p.eval m : ℕ) : ℕ∞) < extensionComplexity (correlationPolytope m)`
for all `m ≥ M`. -/
theorem kaibelWeltge_superpolynomial (p : Polynomial ℕ) :
    ∃ M : ℕ, ∀ m ≥ M,
      ((p.eval m : ℕ) : ℕ∞) < extensionComplexity (correlationPolytope m) := by
  let C : ℝ := ((∑ i ∈ p.support, p.coeff i : ℕ) : ℝ) + 1
  have hC : 0 < C := by positivity
  have htend_deg : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ p.natDegree * (2 / 3 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one p.natDegree (by norm_num) (by norm_num)
  have htend_const : Tendsto (fun m : ℕ ↦ (2 / 3 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 0 (by norm_num) (by norm_num)
  have htend :
      Tendsto (fun m : ℕ ↦ C * ((m : ℝ) ^ p.natDegree * (2 / 3 : ℝ) ^ m) + (2 / 3 : ℝ) ^ m)
        atTop (𝓝 0) := by
    simpa using (htend_deg.const_mul C).add htend_const
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max M₀ 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right M₀ 1) hm
  have hm0 : M₀ ≤ m := le_trans (le_max_left M₀ 1) hm
  have hlt1 := hM₀ m hm0
  have heval_le : p.eval m ≤ (∑ i ∈ p.support, p.coeff i) * m ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hm1 (Polynomial.le_natDegree_of_mem_supp i hi))
  have hr_eval : ((p.eval m : ℕ) : ℝ) + 1 ≤ C * (m : ℝ) ^ p.natDegree := by
    have h1 :
        ((p.eval m : ℕ) : ℝ) ≤
          ((∑ i ∈ p.support, p.coeff i : ℕ) : ℝ) * (m : ℝ) ^ p.natDegree := by
      exact_mod_cast heval_le
    have hm_pow_ge : (1 : ℝ) ≤ (m : ℝ) ^ p.natDegree := by
      have : 1 ≤ m ^ p.natDegree := Nat.one_le_pow _ _ hm1
      exact_mod_cast this
    dsimp only [C]
    nlinarith
  have hpow23_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ m := pow_pos (by norm_num) m
  have hmul_lt : (((p.eval m : ℕ) : ℝ) + 1) * (2 / 3 : ℝ) ^ m < 1 := by
    calc (((p.eval m : ℕ) : ℝ) + 1) * (2 / 3 : ℝ) ^ m
        ≤ (C * (m : ℝ) ^ p.natDegree) * (2 / 3 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hr_eval hpow23_pos.le
      _ = C * ((m : ℝ) ^ p.natDegree * (2 / 3 : ℝ) ^ m) := by ring
      _ ≤ C * ((m : ℝ) ^ p.natDegree * (2 / 3 : ℝ) ^ m) + (2 / 3 : ℝ) ^ m :=
          le_add_of_nonneg_right hpow23_pos.le
      _ < 1 := hlt1
  have hfin : extensionComplexity (correlationPolytope m) ≠ ⊤ :=
    extensionComplexity_ne_top_of_isPolytope (isPolytope_correlationPolytope m)
  have hm_eq : ((extensionComplexity (correlationPolytope m)).toNat : ℕ∞) =
      extensionComplexity (correlationPolytope m) := ENat.natCast_toNat hfin
  have hlb := kaibelWeltge_correlationPolytope_real_lower_bound m
  have h32_gt : (((p.eval m : ℕ) : ℝ) + 1) < (3 / 2 : ℝ) ^ m := by
    calc (((p.eval m : ℕ) : ℝ) + 1)
        = ((((p.eval m : ℕ) : ℝ) + 1) * (2 / 3 : ℝ) ^ m) * (3 / 2 : ℝ) ^ m := by
            rw [mul_assoc, ← mul_pow]; norm_num
      _ < 1 * (3 / 2 : ℝ) ^ m :=
            mul_lt_mul_of_pos_right hmul_lt (pow_pos (by norm_num) m)
      _ = (3 / 2 : ℝ) ^ m := one_mul _
  have hlt_real :
      ((p.eval m : ℕ) : ℝ) < ((extensionComplexity (correlationPolytope m)).toNat : ℝ) := by
    linarith
  have hlt_nat : p.eval m < (extensionComplexity (correlationPolytope m)).toNat := by
    exact_mod_cast hlt_real
  rw [← hm_eq]
  exact_mod_cast hlt_nat

end CorrelationPolytope

end Convex
