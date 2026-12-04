module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.Sphere.PointedMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-!
# Standard Simplex Boundary Degree and Low-Dimensional Sphere Extensions

This module develops the equivariant radial homeomorphism between the boundary of the standard
simplex and the Euclidean sphere, the integer degree of maps `StdSimplexBdry (d + 3) → StdSphere
(d + 2)` (`d : ℕ`), and low-dimensional sphere extension:

1. **Standard simplex, boundary, face embeddings, and equivariant radial homeomorphism**:
   `StdSimplexFun k`, `StdSimplexBdry k`, `StdSphere n`, `stdBarycenter n`, `permStdSimplexBdry ρ`,
   `faceEmbed r`, and `stdSimplexBdryHomeomorphStdSphere n : StdSimplexBdry (n + 1) ≃ₜ StdSphere n`.
2. **Sphere self-map degree and simplex-boundary degree**:
   `sphereSelfDeg d`, `simplexBoundaryDeg d`, vanishing under extension
   (`simplexBoundaryDeg_eq_zero_of_extends`), extendability when degree is zero
   (`exists_extension_of_simplexBoundaryDeg_eq_zero`), and alternating sign transformation under
   vertex permutations (`simplexBoundaryDeg_comp_perm`).
3. **Low-dimensional sphere extension**:
   For `k < n`, every continuous map `StdSimplexBdry (k + 1) → StdSphere n` extends to
   `StdSimplexFun (k + 1)` (`exists_extension_stdSimplex_of_lt`).

## Main declarations

- `PaperLib.StdSimplexFun`, `PaperLib.StdSimplexBdry`, `PaperLib.StdSphere`
- `PaperLib.stdBarycenter`, `PaperLib.permStdSimplexBdry`, `PaperLib.faceEmbed`
- `PaperLib.stdSimplexBdryHomeomorphStdSphere`
- `PaperLib.sphereSelfDeg`, `PaperLib.simplexBoundaryDeg`
- `PaperLib.simplexBoundaryDeg_eq_zero_of_extends`
- `PaperLib.exists_extension_of_simplexBoundaryDeg_eq_zero`
- `PaperLib.simplexBoundaryDeg_comp_perm`
- `PaperLib.exists_extension_stdSimplex_of_lt`

## References

- Hatcher (2002), *Algebraic Topology*, Sections 2.2 and 4.2, Cambridge University Press.
- Spanier (1966), *Algebraic Topology*, Chapter 8, McGraw-Hill.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Set Topology TauCeti
open scoped RealInnerProductSpace Topology.Homotopy

namespace PaperLib

/-! ### 1. Standard Simplex, Boundary, and Equivariant Radial Homeomorphism -/

/-- The standard `k`-simplex as barycentric weight functions on `Fin (k + 1)`. -/
abbrev StdSimplexFun (k : ℕ) : Type :=
  {x : Fin (k + 1) → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The boundary of the standard `k`-simplex: points with at least one vanishing coordinate. -/
abbrev StdSimplexBdry (k : ℕ) : Type :=
  {x : StdSimplexFun k // ∃ i, x.1 i = 0}

/-- The standard `n`-sphere as the unit sphere in `EuclideanSpace ℝ (Fin (n + 1))`. -/
abbrev StdSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Coercion of a homeomorphism to a bundled continuous map. -/
def homeomorphToCMap {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) : C(α, β) :=
  ⟨e, e.continuous⟩

/-- Barycenter of `StdSimplexFun (n + 1)`. -/
def stdBarycenter (n : ℕ) : StdSimplexFun (n + 1) :=
  ⟨fun _ ↦ ((n + 2 : ℝ))⁻¹, fun _ ↦ inv_nonneg.mpr (by positivity), by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (n + 2 : ℝ) ≠ 0 := by positivity
    rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring]
    exact mul_inv_cancel₀ hpos⟩

/-- The permutation action on `StdSimplexBdry k` given by precomposing coordinates with `ρ`. -/
def permStdSimplexBdry {k : ℕ} (ρ : Equiv.Perm (Fin (k + 1))) :
    C(StdSimplexBdry k, StdSimplexBdry k) where
  toFun x :=
    ⟨⟨fun i ↦ x.1.1 (ρ i), fun i ↦ x.1.2.1 (ρ i),
      (Equiv.sum_comp ρ (fun i ↦ x.1.1 i)).trans x.1.2.2⟩,
      let ⟨i, hi⟩ := x.2
      ⟨ρ.symm i, by simp [hi]⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_pi fun i ↦ (continuous_apply (ρ i)).comp
      (continuous_subtype_val.comp continuous_subtype_val)

/-- Embedding of the standard `k`-simplex as the `r`-th face (`x_r = 0`) of
`StdSimplexBdry (k + 1)`. -/
def faceEmbed {k : ℕ} (r : Fin (k + 2)) : C(StdSimplexFun k, StdSimplexBdry (k + 1)) where
  toFun x :=
    ⟨⟨Fin.insertNth (α := fun _ ↦ ℝ) r 0 x.1, fun i ↦ by
      by_cases hir : i = r
      · subst hir; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir
        simp [x.2.1 j],
      by simp [Fin.sum_univ_succAbove _ r, x.2.2]⟩,
      ⟨r, by simp⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _) _
    by_cases hir : i = r
    · subst hir; simpa using continuous_const
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir
      exact ((continuous_apply j).comp continuous_subtype_val).congr fun x ↦ by simp

@[simp] theorem homeomorphToCMap_apply {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) (x : α) : homeomorphToCMap e x = e x := by rfl

@[simp] theorem stdBarycenter_apply (n : ℕ) (i : Fin (n + 2)) :
    (stdBarycenter n).1 i = ((n + 2 : ℝ))⁻¹ := by rfl

@[simp] theorem permStdSimplexBdry_apply {k : ℕ} (ρ : Equiv.Perm (Fin (k + 1)))
    (x : StdSimplexBdry k) (i : Fin (k + 1)) :
    (permStdSimplexBdry ρ x).1.1 i = x.1.1 (ρ i) := by rfl

@[simp] theorem faceEmbed_apply {k : ℕ} (r : Fin (k + 2)) (x : StdSimplexFun k)
    (i : Fin (k + 2)) :
    (faceEmbed r x).1.1 i = Fin.insertNth (α := fun _ ↦ ℝ) r 0 x.1 i := by rfl

/-- The constant-ones vector in `EuclideanSpace ℝ (Fin (n + 2))`. -/
private def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  (WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm (fun _ ↦ 1)

/-- The `(n + 1)`-dimensional hyperplane `{v | ∑ i, v i = 0}` in
`EuclideanSpace ℝ (Fin (n + 2))`. -/
private abbrev SimplexHyperplane (n : ℕ) : Type :=
  (Submodule.span ℝ ({onesVec n} : Set (EuclideanSpace ℝ (Fin (n + 2)))))ᗮ

private lemma onesVec_ne_zero (n : ℕ) : onesVec n ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 2)) ↦ v.ofLp 0) h
  simp [onesVec] at h0

private lemma mem_simplexHyperplane_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 2))) :
    v ∈ (Submodule.span ℝ ({onesVec n} : Set (EuclideanSpace ℝ (Fin (n + 2)))))ᗮ ↔
      ∑ i : Fin (n + 2), v.ofLp i = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, onesVec,
    WithLp.equiv_symm_apply]
  simp

private lemma finrank_simplexHyperplane (n : ℕ) :
    Module.finrank ℝ (SimplexHyperplane n) = n + 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ({onesVec n} : Set (EuclideanSpace ℝ (Fin (n + 2)))))
  have h1 : Module.finrank ℝ
      (Submodule.span ℝ ({onesVec n} : Set (EuclideanSpace ℝ (Fin (n + 2))))) = 1 :=
    finrank_span_singleton (onesVec_ne_zero n)
  have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = n + 2 :=
    finrank_euclideanSpace_fin
  rw [h1, htot] at hsum
  change Module.finrank ℝ
    ((Submodule.span ℝ ({onesVec n} : Set (EuclideanSpace ℝ (Fin (n + 2)))))ᗮ) = n + 1
  omega

/-- Coordinate permutation as a linear isometry equivalence of `EuclideanSpace ℝ (Fin (n + 2))`. -/
private def permEuclideanIsometry (n : ℕ) (ρ : Equiv.Perm (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) where
  toFun v := (WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm (fun i ↦ v.ofLp (ρ i))
  invFun v := (WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm (fun i ↦ v.ofLp (ρ.symm i))
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, WithLp.equiv_symm_apply]
    congr 1
    exact Equiv.sum_comp ρ (fun i ↦ |v.ofLp i| ^ 2)

/-- Restriction of coordinate permutation to `SimplexHyperplane n`. -/
private def permHyperplaneIsometry (n : ℕ) (ρ : Equiv.Perm (Fin (n + 2))) :
    SimplexHyperplane n ≃ₗᵢ[ℝ] SimplexHyperplane n where
  toFun v := ⟨permEuclideanIsometry n ρ v.1, (mem_simplexHyperplane_iff _).mpr (by
    change ∑ i, v.1.ofLp (ρ i) = 0
    exact (Equiv.sum_comp ρ (fun i ↦ v.1.ofLp i)).trans
      ((mem_simplexHyperplane_iff v.1).mp v.2))⟩
  invFun v := ⟨(permEuclideanIsometry n ρ).symm v.1, (mem_simplexHyperplane_iff _).mpr (by
    change ∑ i, v.1.ofLp (ρ.symm i) = 0
    exact (Equiv.sum_comp ρ.symm (fun i ↦ v.1.ofLp i)).trans
      ((mem_simplexHyperplane_iff v.1).mp v.2))⟩
  left_inv v := Subtype.ext ((permEuclideanIsometry n ρ).left_inv v.1)
  right_inv v := Subtype.ext ((permEuclideanIsometry n ρ).right_inv v.1)
  map_add' u v := Subtype.ext ((permEuclideanIsometry n ρ).map_add u.1 v.1)
  map_smul' c v := Subtype.ext ((permEuclideanIsometry n ρ).map_smul c v.1)
  norm_map' v := (permEuclideanIsometry n ρ).norm_map v.1

private lemma det_permEuclideanIsometry (n : ℕ) (ρ : Equiv.Perm (Fin (n + 2))) :
    LinearMap.det (permEuclideanIsometry n ρ).toLinearMap = (Equiv.Perm.sign ρ : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis (permEuclideanIsometry n ρ).toLinearMap =
      Equiv.Perm.permMatrix ℝ ρ := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change ((permEuclideanIsometry n ρ) (b j)).ofLp i = Equiv.Perm.permMatrix ℝ ρ i j
    have hbj : (b j).ofLp (ρ i) = if ρ i = j then (1 : ℝ) else 0 := by
      simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
    change (b j).ofLp (ρ i) = _
    rw [hbj]
    simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
      Option.mem_def, Option.some.injEq]
  rw [hmat, Matrix.det_permutation]

private lemma det_permHyperplaneIsometry (n : ℕ) (ρ : Equiv.Perm (Fin (n + 2))) :
    LinearMap.det (permHyperplaneIsometry n ρ).toLinearMap = (Equiv.Perm.sign ρ : ℝ) := by
  let L := Submodule.span ℝ ({onesVec n} : Set (EuclideanSpace ℝ (Fin (n + 2))))
  let e : (L × SimplexHyperplane n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
    Submodule.prodEquivOfIsCompl L Lᗮ L.isCompl_orthogonal
  have hconj : e.symm.conj (permEuclideanIsometry n ρ).toLinearMap =
      LinearMap.prodMap LinearMap.id (permHyperplaneIsometry n ρ).toLinearMap := by
    apply LinearMap.ext
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    apply e.injective
    have hu' : permEuclideanIsometry n ρ u = u := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      ext i; simp [permEuclideanIsometry, onesVec]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply,
      LinearMap.id_apply]
    change (permEuclideanIsometry n ρ) (u + v) = u + (permHyperplaneIsometry n ρ ⟨v, hv⟩).1
    rw [(permEuclideanIsometry n ρ).map_add, hu']
    rfl
  have hdet := LinearMap.det_conj (permEuclideanIsometry n ρ).toLinearMap e.symm
  have hprod : LinearMap.det (LinearMap.prodMap (LinearMap.id : L →ₗ[ℝ] L)
      (permHyperplaneIsometry n ρ).toLinearMap) =
      LinearMap.det (permHyperplaneIsometry n ρ).toLinearMap := by
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  rw [← hprod, ← hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc, hdet]
  exact det_permEuclideanIsometry n ρ

/-- Radial projection from `StdSimplexBdry (n + 1)` to the unit sphere of `SimplexHyperplane n`. -/
private def bdryToHyperSphere (n : ℕ) (x : StdSimplexBdry (n + 1)) :
    Metric.sphere (0 : SimplexHyperplane n) 1 := by
  let d : SimplexHyperplane n :=
    ⟨(WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm (fun i ↦ x.1.1 i - ((n + 2 : ℝ))⁻¹),
      (mem_simplexHyperplane_iff _).mpr (by
        simp only [WithLp.equiv_symm_apply, Finset.sum_sub_distrib,
          x.1.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpos : (n + 2 : ℝ) ≠ 0 := by positivity
        rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring, mul_inv_cancel₀ hpos,
          sub_self])⟩
  have hdne : d ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := x.2
    have hval := congrArg (fun v : SimplexHyperplane n ↦ v.1.ofLp i) h0
    simp only [d, WithLp.equiv_symm_apply, hi, zero_sub,
      ZeroMemClass.coe_zero, PiLp.zero_apply, neg_eq_zero, inv_eq_zero] at hval
    linarith
  exact ⟨(‖d‖)⁻¹ • d, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdne)]⟩

/-- Inverse radial projection from the unit sphere of `SimplexHyperplane n` to
`StdSimplexBdry (n + 1)`. -/
private def hyperSphereToBdry (n : ℕ) (u : Metric.sphere (0 : SimplexHyperplane n) 1) :
    StdSimplexBdry (n + 1) := by
  have hu_sum : ∑ i : Fin (n + 2), u.1.1.ofLp i = 0 :=
    (mem_simplexHyperplane_iff u.1.1).mp u.1.2
  have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hneg_ex : ∃ i : Fin (n + 2), u.1.1.ofLp i < 0 := by
    by_contra h
    push Not at h
    have hall : ∀ i, u.1.1.ofLp i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h j).mp hu_sum i (Finset.mem_univ i)
    have h0 : u.1 = 0 := Subtype.ext (by ext i; exact hall i)
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u.1.1.ofLp i)
  have hm_lt : m < 0 := by
    obtain ⟨i, hi⟩ := hneg_ex
    exact (Finset.inf'_le (fun j ↦ u.1.1.ofLp j) (Finset.mem_univ i)).trans_lt hi
  have hm_ne : m ≠ 0 := ne_of_lt hm_lt
  let t : ℝ := -(((n + 2 : ℝ))⁻¹ / m)
  have ht_pos : 0 < t := by
    have h1 : 0 < ((n + 2 : ℝ))⁻¹ := inv_pos.mpr (by positivity)
    exact neg_pos.mpr (div_neg_of_pos_of_neg h1 hm_lt)
  refine ⟨⟨fun i ↦ ((n + 2 : ℝ))⁻¹ + t * u.1.1.ofLp i, fun i ↦ ?_, ?_⟩, ?_⟩
  · have hle : m ≤ u.1.1.ofLp i := Finset.inf'_le _ (Finset.mem_univ i)
    have hmul : t * m ≤ t * u.1.1.ofLp i := mul_le_mul_of_nonneg_left hle ht_pos.le
    have htm : t * m = -((n + 2 : ℝ))⁻¹ := by
      simp only [t, neg_mul, div_mul_cancel₀ _ hm_ne]
    linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hu_sum, mul_zero, add_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (n + 2 : ℝ) ≠ 0 := by positivity
    rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring]
    exact mul_inv_cancel₀ hpos
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin (n + 2) ↦ u.1.1.ofLp i)
    refine ⟨i₀, ?_⟩
    have hm_eq : u.1.1.ofLp i₀ = m := hi₀.symm
    change ((n + 2 : ℝ))⁻¹ + t * u.1.1.ofLp i₀ = 0
    rw [hm_eq]
    simp only [t, neg_mul, div_mul_cancel₀ _ hm_ne, add_neg_cancel]

/-- Equivariant radial homeomorphism `StdSimplexBdry (n + 1) ≃ₜ sphere (0 : SimplexHyperplane n) 1`.
-/
private def stdSimplexBdryHomeomorphHyperSphere (n : ℕ) :
    StdSimplexBdry (n + 1) ≃ₜ Metric.sphere (0 : SimplexHyperplane n) 1 where
  toFun := bdryToHyperSphere n
  invFun := hyperSphereToBdry n
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; ext i
    simp only [bdryToHyperSphere, hyperSphereToBdry]
    let d : SimplexHyperplane n :=
      ⟨(WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm (fun j ↦ x.1.1 j - ((n + 2 : ℝ))⁻¹),
        (mem_simplexHyperplane_iff _).mpr (by
          simp only [WithLp.equiv_symm_apply, Finset.sum_sub_distrib,
            x.1.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hpos : (n + 2 : ℝ) ≠ 0 := by positivity
          rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring, mul_inv_cancel₀ hpos,
            sub_self])⟩
    have hdne : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (by
      intro h0
      obtain ⟨j, hj⟩ := x.2
      have hv := congrArg (fun v : SimplexHyperplane n ↦ v.1.ofLp j) h0
      simp only [d, WithLp.equiv_symm_apply, hj, zero_sub,
        ZeroMemClass.coe_zero, PiLp.zero_apply, neg_eq_zero, inv_eq_zero] at hv
      linarith)
    have hinf : Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin (n + 2) ↦ ‖d‖⁻¹ * (x.1.1 j - ((n + 2 : ℝ))⁻¹)) =
        -(‖d‖⁻¹ * ((n + 2 : ℝ))⁻¹) := by
      apply le_antisymm
      · obtain ⟨j₀, hj₀⟩ := x.2
        calc Finset.univ.inf' Finset.univ_nonempty
              (fun j ↦ ‖d‖⁻¹ * (x.1.1 j - ((n + 2 : ℝ))⁻¹))
            ≤ ‖d‖⁻¹ * (x.1.1 j₀ - ((n + 2 : ℝ))⁻¹) :=
              Finset.inf'_le _ (Finset.mem_univ j₀)
          _ = -(‖d‖⁻¹ * ((n + 2 : ℝ))⁻¹) := by rw [hj₀]; ring
      · apply Finset.le_inf'
        intro j _
        have hpos : 0 ≤ ‖d‖⁻¹ := inv_nonneg.mpr (norm_nonneg d)
        have hx : 0 ≤ x.1.1 j := x.1.2.1 j
        nlinarith
    have hnorm_pos : (n + 2 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    change ((n + 2 : ℝ))⁻¹ + -(((n + 2 : ℝ))⁻¹ / Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ ‖d‖⁻¹ * (x.1.1 j - ((n + 2 : ℝ))⁻¹))) * (‖d‖⁻¹ * (x.1.1 i - ((n + 2 : ℝ))⁻¹)) =
      x.1.1 i
    rw [hinf]
    field_simp [hdne, hnorm_pos]
    ring
  right_inv u := by
    apply Subtype.ext; apply Subtype.ext; ext i
    simp only [bdryToHyperSphere, hyperSphereToBdry]
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u.1.1.ofLp j)
    have hu_sum : ∑ j : Fin (n + 2), u.1.1.ofLp j = 0 :=
      (mem_simplexHyperplane_iff u.1.1).mp u.1.2
    have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hm_lt : m < 0 := by
      by_contra h
      push Not at h
      have hge : ∀ j, 0 ≤ u.1.1.ofLp j := fun j ↦ h.trans (Finset.inf'_le _ (Finset.mem_univ j))
      have hall : ∀ j, u.1.1.ofLp j = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hge k).mp hu_sum j (Finset.mem_univ j)
      have h0 : u.1 = 0 := Subtype.ext (by ext j; exact hall j)
      rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    let t : ℝ := -(((n + 2 : ℝ))⁻¹ / m)
    have ht_pos : 0 < t := neg_pos.mpr (div_neg_of_pos_of_neg (inv_pos.mpr (by positivity)) hm_lt)
    have hd_eq : (⟨(WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm
        (fun j ↦ ((n + 2 : ℝ))⁻¹ + t * u.1.1.ofLp j - ((n + 2 : ℝ))⁻¹),
        (mem_simplexHyperplane_iff _).mpr (by
          simp only [WithLp.equiv_symm_apply, add_sub_cancel_left,
            ← Finset.mul_sum, hu_sum, mul_zero])⟩ : SimplexHyperplane n) = t • u.1 := by
      apply Subtype.ext; ext j; simp
    have hnorm_d : ‖t • u.1‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu_norm, mul_one]
    change ‖(⟨(WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm
      (fun j ↦ ((n + 2 : ℝ))⁻¹ + t * u.1.1.ofLp j - ((n + 2 : ℝ))⁻¹), _⟩ :
      SimplexHyperplane n)‖⁻¹ *
      (((n + 2 : ℝ))⁻¹ + t * u.1.1.ofLp i - ((n + 2 : ℝ))⁻¹) = u.1.1.ofLp i
    rw [hd_eq, hnorm_d, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
  continuous_toFun := by
    let d : StdSimplexBdry (n + 1) → SimplexHyperplane n := fun x ↦
      ⟨(WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm (fun i ↦ x.1.1 i - ((n + 2 : ℝ))⁻¹),
        (mem_simplexHyperplane_iff _).mpr (by
          simp only [WithLp.equiv_symm_apply, Finset.sum_sub_distrib,
            x.1.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hpos : (n + 2 : ℝ) ≠ 0 := by positivity
          rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring, mul_inv_cancel₀ hpos,
            sub_self])⟩
    have hd_cont : Continuous d := Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) ↦ ℝ)).comp
        (continuous_pi fun i ↦ ((continuous_apply i).comp
          (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const)) _
    have hd_ne : ∀ x, ‖d x‖ ≠ 0 := fun x ↦ norm_ne_zero_iff.mpr (by
      intro h0
      obtain ⟨i, hi⟩ := x.2
      have hv := congrArg (fun v : SimplexHyperplane n ↦ v.1.ofLp i) h0
      simp only [d, WithLp.equiv_symm_apply, hi, zero_sub,
        ZeroMemClass.coe_zero, PiLp.zero_apply, neg_eq_zero, inv_eq_zero] at hv
      linarith)
    exact Continuous.subtype_mk ((hd_cont.norm.inv₀ hd_ne).smul hd_cont) _
  continuous_invFun := by
    let m : Metric.sphere (0 : SimplexHyperplane n) 1 → ℝ := fun u ↦
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u.1.1.ofLp i)
    have hcoord : ∀ i : Fin (n + 2),
        Continuous (fun u : Metric.sphere (0 : SimplexHyperplane n) 1 ↦ u.1.1.ofLp i) := fun i ↦
      (continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin (n + 2) ↦ ℝ)).comp
        (continuous_subtype_val.comp continuous_subtype_val))
    have hm_cont : Continuous m := by
      have haux : ∀ (s : Finset (Fin (n + 2))) (hs : s.Nonempty),
          Continuous (fun u : Metric.sphere (0 : SimplexHyperplane n) 1 ↦
            s.inf' hs (fun i ↦ u.1.1.ofLp i)) := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton i => simpa using hcoord i
        | cons i s hi hs ih =>
          have hfun : (fun u : Metric.sphere (0 : SimplexHyperplane n) 1 ↦
              (Finset.cons i s hi).inf' (Finset.cons_nonempty _) (fun j ↦ u.1.1.ofLp j)) =
              fun u ↦ min (u.1.1.ofLp i) (s.inf' hs (fun j ↦ u.1.1.ofLp j)) :=
            funext fun u ↦ Finset.inf'_cons hs (fun j ↦ u.1.1.ofLp j)
          rw [hfun]
          exact (hcoord i).min ih
      exact haux Finset.univ Finset.univ_nonempty
    have hm_ne : ∀ u, m u ≠ 0 := fun u ↦ by
      have hu_sum : ∑ i : Fin (n + 2), u.1.1.ofLp i = 0 :=
        (mem_simplexHyperplane_iff u.1.1).mp u.1.2
      have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      apply ne_of_lt
      by_contra h; push Not at h
      have hge : ∀ i, 0 ≤ u.1.1.ofLp i := fun i ↦ h.trans (Finset.inf'_le _ (Finset.mem_univ i))
      have hall : ∀ i, u.1.1.ofLp i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hge j).mp hu_sum i (Finset.mem_univ i)
      have h0 : u.1 = 0 := Subtype.ext (by ext i; exact hall i)
      rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have ht_cont : Continuous (fun u : Metric.sphere (0 : SimplexHyperplane n) 1 ↦
        -(((n + 2 : ℝ))⁻¹ / m u)) :=
      (continuous_const.div hm_cont hm_ne).neg
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _) _
    exact continuous_const.add (ht_cont.mul (hcoord i))

private lemma stdSimplexBdryHomeomorphHyperSphere_perm (n : ℕ) (ρ : Equiv.Perm (Fin (n + 2)))
    (x : StdSimplexBdry (n + 1)) :
    stdSimplexBdryHomeomorphHyperSphere n (permStdSimplexBdry ρ x) =
      (permHyperplaneIsometry n ρ).toLinearIsometry.unitSphereMap
        (stdSimplexBdryHomeomorphHyperSphere n x) := by
  apply Subtype.ext
  let d : SimplexHyperplane n :=
    ⟨(WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm (fun j ↦ x.1.1 j - ((n + 2 : ℝ))⁻¹),
      (mem_simplexHyperplane_iff _).mpr (by
        simp only [WithLp.equiv_symm_apply, Finset.sum_sub_distrib,
          x.1.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpos : (n + 2 : ℝ) ≠ 0 := by positivity
        rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring, mul_inv_cancel₀ hpos,
          sub_self])⟩
  have hd'_mem : ((WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm
      (fun j ↦ x.1.1 (ρ j) - ((n + 2 : ℝ))⁻¹)) ∈
      (Submodule.span ℝ ({onesVec n} : Set (EuclideanSpace ℝ (Fin (n + 2)))))ᗮ :=
    (mem_simplexHyperplane_iff _).mpr (by
      simp only [WithLp.equiv_symm_apply, Finset.sum_sub_distrib,
        Equiv.sum_comp ρ (fun j ↦ x.1.1 j), x.1.2.2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hpos : (n + 2 : ℝ) ≠ 0 := by positivity
      rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring, mul_inv_cancel₀ hpos, sub_self])
  let d' : SimplexHyperplane n :=
    ⟨(WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm (fun j ↦ x.1.1 (ρ j) - ((n + 2 : ℝ))⁻¹), hd'_mem⟩
  have hmap : d' = permHyperplaneIsometry n ρ d := by
    apply Subtype.ext; ext j; simp [d, d', permHyperplaneIsometry, permEuclideanIsometry]
  have hnorm : ‖d'‖ = ‖d‖ := by rw [hmap]; exact (permHyperplaneIsometry n ρ).norm_map d
  rw [LinearIsometry.coe_unitSphereMap_apply]
  change ‖d'‖⁻¹ • d' = (permHyperplaneIsometry n ρ).toLinearIsometry (‖d‖⁻¹ • d)
  rw [map_smul, LinearIsometryEquiv.coe_toLinearIsometry, ← hmap, hnorm]

/-- Canonical linear isometry equivalence
`SimplexHyperplane n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))`. -/
private def hyperplaneToEuclidean (n : ℕ) :
    SimplexHyperplane n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (stdOrthonormalBasis ℝ (SimplexHyperplane n)).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (finrank_simplexHyperplane n)))

/-- Canonical homeomorphism `StdSimplexBdry (n + 1) ≃ₜ StdSphere n`. -/
def stdSimplexBdryHomeomorphStdSphere (n : ℕ) : StdSimplexBdry (n + 1) ≃ₜ StdSphere n :=
  (stdSimplexBdryHomeomorphHyperSphere n).trans
    (hyperplaneToEuclidean n).unitSphereIsometryEquiv.toHomeomorph

/-! ### 2. Sphere Self-Map Degree and Simplex-Boundary Degree -/

/-- The canonical isomorphism `H_{d + 2}(StdSphere (d + 2); ℤ) ≅ ℤ`. -/
def stdSphereHomologyIso (d : ℕ) :
    (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).obj
      (TopCat.of (StdSphere (d + 2))) ≅ ModuleCat.of ℤ ℤ :=
  reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
    (EuclideanSpace.basisFun (Fin (d + 3)) ℝ)

/-- Degree of a continuous self-map `f : C(StdSphere (d + 2), StdSphere (d + 2))`. -/
def sphereSelfDeg (d : ℕ) (f : C(StdSphere (d + 2), StdSphere (d + 2))) : ℤ :=
  ((stdSphereHomologyIso d).inv ≫
    (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).map (TopCat.ofHom f) ≫
    (stdSphereHomologyIso d).hom).hom (1 : ℤ)

theorem sphereSelfDeg_spec (d : ℕ) (f : C(StdSphere (d + 2), StdSphere (d + 2))) :
    (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).map (TopCat.ofHom f) =
      sphereSelfDeg d f • 𝟙 _ := by
  let I := stdSphereHomologyIso d
  let φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
    I.inv ≫ (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).map (TopCat.ofHom f) ≫
      I.hom
  have hφ : φ = sphereSelfDeg d f • 𝟙 (ModuleCat.of ℤ ℤ) := by
    apply ModuleCat.hom_ext
    ext
    simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, mul_one]
    rfl
  calc (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).map (TopCat.ofHom f)
      = I.hom ≫ φ ≫ I.inv := by simp [φ]
    _ = I.hom ≫ (sphereSelfDeg d f • 𝟙 _) ≫ I.inv := by rw [hφ]
    _ = sphereSelfDeg d f • 𝟙 _ := by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Iso.hom_inv_id]

theorem sphereSelfDeg_eq_of_map_eq (d : ℕ) (f : C(StdSphere (d + 2), StdSphere (d + 2)))
    (k : ℤ) (hf : (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).map
      (TopCat.ofHom f) = k • 𝟙 _) : sphereSelfDeg d f = k := by
  simp only [sphereSelfDeg, hf, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Iso.inv_hom_id]
  simp

theorem sphereSelfDeg_comp (d : ℕ) (f g : C(StdSphere (d + 2), StdSphere (d + 2))) :
    sphereSelfDeg d (f.comp g) = sphereSelfDeg d f * sphereSelfDeg d g := by
  have hmap : TopCat.ofHom (f.comp g) = TopCat.ofHom g ≫ TopCat.ofHom f := rfl
  simp only [sphereSelfDeg, hmap, Functor.map_comp]
  rw [sphereSelfDeg_spec d g, sphereSelfDeg_spec d f]
  simp [mul_comm]

theorem sphereSelfDeg_id (d : ℕ) :
    sphereSelfDeg d (ContinuousMap.id (StdSphere (d + 2))) = 1 := by
  have hid : TopCat.ofHom (ContinuousMap.id (StdSphere (d + 2))) = 𝟙 _ := rfl
  simp [sphereSelfDeg, hid]

theorem sphereSelfDeg_eq_of_homotopic (d : ℕ)
    {f g : C(StdSphere (d + 2), StdSphere (d + 2))} (h : f.Homotopic g) :
    sphereSelfDeg d f = sphereSelfDeg d g := by
  have hred : (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).map (TopCat.ofHom f) =
      (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).map (TopCat.ofHom g) := by
    have hnat := (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (d + 1)).hom.naturality
      (TopCat.ofHom f)
    have hnat' := (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (d + 1)).hom.naturality
      (TopCat.ofHom g)
    have hsing : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 2)).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f) =
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 2)).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g) := by
      apply ModuleCat.hom_ext
      exact ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ (d + 2) h
    rw [hsing] at hnat
    exact (cancel_mono ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (d + 1)).hom.app _)).mp
      (hnat.trans hnat'.symm)
  simp only [sphereSelfDeg, hred]

theorem sphereSelfDeg_const (d : ℕ) (y : StdSphere (d + 2)) :
    sphereSelfDeg d (ContinuousMap.const (StdSphere (d + 2)) y) = 0 := by
  have hfac : TopCat.ofHom (ContinuousMap.const (StdSphere (d + 2)) y) =
      TopCat.ofHom (ContinuousMap.const (StdSphere (d + 2)) PUnit.unit) ≫
        TopCat.ofHom (ContinuousMap.const PUnit y) := rfl
  have hzero : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).obj
      (TopCat.of PUnit)) := by
    have hiso := (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (d + 1)).app (TopCat.of PUnit)
    exact (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ)
      (TopCat.of PUnit.{1}) (Nat.succ_ne_zero _)).of_iso hiso
  have hmap0 : (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).map
      (TopCat.ofHom (ContinuousMap.const (StdSphere (d + 2)) y)) = 0 := by
    rw [hfac, Functor.map_comp,
      hzero.eq_of_tgt ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).map
        (TopCat.ofHom (ContinuousMap.const (StdSphere (d + 2)) PUnit.unit))) 0,
      zero_comp]
  simp [sphereSelfDeg, hmap0]

theorem sphereSelfDeg_unitSphereMap (d : ℕ)
    (u : EuclideanSpace ℝ (Fin (d + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 3))) :
    sphereSelfDeg d ⟨u.toLinearIsometry.unitSphereMap,
      u.toLinearIsometry.continuous_unitSphereMap⟩ =
      (SignType.sign (LinearMap.det u.toLinearMap) : ℤ) := by
  have hdet := reducedSingularHomologyFunctor_map_unitSphereMap (ModuleCat.of ℤ ℤ)
    (n := d + 2) (by simp) u.toLinearIsometry
  simp only [sphereSelfDeg, hdet, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Iso.inv_hom_id, ModuleCat.hom_smul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
  rfl

/-- The integer degree of a continuous map `h : C(StdSimplexBdry (d + 3), StdSphere (d + 2))`. -/
def simplexBoundaryDeg (d : ℕ) (h : C(StdSimplexBdry (d + 3), StdSphere (d + 2))) : ℤ :=
  sphereSelfDeg d (h.comp (homeomorphToCMap (stdSimplexBdryHomeomorphStdSphere (d + 2)).symm))

theorem simplexBoundaryDeg_eq (d : ℕ) (h : C(StdSimplexBdry (d + 3), StdSphere (d + 2))) :
    simplexBoundaryDeg d h =
      sphereSelfDeg d
        (h.comp (homeomorphToCMap (stdSimplexBdryHomeomorphStdSphere (d + 2)).symm)) := by
  rfl

/-- If `h : StdSimplexBdry (d + 3) → StdSphere (d + 2)` extends continuously to
`StdSimplexFun (d + 3)`, then its degree is `0`. -/
theorem simplexBoundaryDeg_eq_zero_of_extends (d : ℕ)
    (h : C(StdSimplexBdry (d + 3), StdSphere (d + 2)))
    (hext : ∃ F : C(StdSimplexFun (d + 3), StdSphere (d + 2)), ∀ x, F x.1 = h x) :
    simplexBoundaryDeg d h = 0 := by
  obtain ⟨F, hF⟩ := hext
  let e := stdSimplexBdryHomeomorphStdSphere (d + 2)
  have hhom : (h.comp (homeomorphToCMap e.symm)).Homotopic
      (ContinuousMap.const _ (F (stdBarycenter (d + 2)))) := by
    refine ⟨{
      toFun := fun p ↦ F ⟨fun i ↦ (1 - (p.1 : ℝ)) * (e.symm p.2).1.1 i +
          (p.1 : ℝ) * (stdBarycenter (d + 2)).1 i,
        fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) ((e.symm p.2).1.2.1 i))
          (mul_nonneg p.1.2.1 ((stdBarycenter (d + 2)).2.1 i)),
        by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            (e.symm p.2).1.2.2, (stdBarycenter (d + 2)).2.2]
          ring⟩
      continuous_toFun := F.continuous.comp (Continuous.subtype_mk (continuous_pi fun i ↦
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
            (e.symm.continuous.comp continuous_snd))))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)) _)
      map_zero_left := fun y ↦ by
        simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
        exact hF (e.symm y)
      map_one_left := fun y ↦ by
        simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
        rfl }⟩
  exact (sphereSelfDeg_eq_of_homotopic d hhom).trans (sphereSelfDeg_const d _)

/-- Radial cone extension: if `h : StdSimplexBdry (k + 1) → X` is homotopic to a constant map, then
it extends continuously to `StdSimplexFun (k + 1)`. -/
private lemma exists_extension_of_homotopic_const {X : Type*} [TopologicalSpace X] {k : ℕ}
    (h : C(StdSimplexBdry (k + 1), X)) (y₀ : X)
    (hhom : h.Homotopic (ContinuousMap.const _ y₀)) :
    ∃ F : C(StdSimplexFun (k + 1), X), ∀ x : StdSimplexBdry (k + 1), F x.1 = h x := by
  obtain ⟨H⟩ := hhom
  let m : StdSimplexFun (k + 1) → ℝ := fun x ↦
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x.1 i)
  have hcoord : ∀ i : Fin (k + 2), Continuous (fun x : StdSimplexFun (k + 1) ↦ x.1 i) := fun i ↦
    (continuous_apply i).comp continuous_subtype_val
  have hm_cont : Continuous m := by
    have haux : ∀ (s : Finset (Fin (k + 2))) (hs : s.Nonempty),
        Continuous (fun x : StdSimplexFun (k + 1) ↦ s.inf' hs (fun i ↦ x.1 i)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton i => simpa using hcoord i
      | cons i s hi hs ih =>
        have hfun : (fun x : StdSimplexFun (k + 1) ↦
            (Finset.cons i s hi).inf' (Finset.cons_nonempty _) (fun j ↦ x.1 j)) =
            fun x ↦ min (x.1 i) (s.inf' hs (fun j ↦ x.1 j)) :=
          funext fun x ↦ Finset.inf'_cons hs (fun j ↦ x.1 j)
        rw [hfun]
        exact (hcoord i).min ih
    exact haux Finset.univ Finset.univ_nonempty
  have hm_bounds : ∀ x : StdSimplexFun (k + 1), 0 ≤ m x ∧ m x ≤ ((k + 2 : ℝ))⁻¹ := fun x ↦ by
    constructor
    · exact Finset.le_inf' _ _ fun i _ ↦ x.2.1 i
    · have hsum : ((k : ℝ) + 2) * m x ≤ 1 := by
        calc ((k : ℝ) + 2) * m x
            = ∑ _i : Fin (k + 2), m x := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [show ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 by push_cast; ring]
          _ ≤ ∑ i : Fin (k + 2), x.1 i :=
              Finset.sum_le_sum fun i _ ↦ Finset.inf'_le _ (Finset.mem_univ i)
          _ = 1 := x.2.2
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [← one_div, le_div_iff₀' hpos]
      exact hsum
  let t : StdSimplexFun (k + 1) → unitInterval := fun x ↦
    ⟨((k : ℝ) + 2) * m x, mul_nonneg (by positivity) (hm_bounds x).1, by
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      calc ((k : ℝ) + 2) * m x ≤ ((k : ℝ) + 2) * ((k : ℝ) + 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (hm_bounds x).2 hpos.le
        _ = 1 := mul_inv_cancel₀ hpos.ne'⟩
  have ht_cont : Continuous t :=
    Continuous.subtype_mk (continuous_const.mul hm_cont) _
  let proj : ∀ x : StdSimplexFun (k + 1), (t x : ℝ) < 1 → StdSimplexBdry (k + 1) :=
    fun x hlt ↦ by
      have hden : 0 < 1 - (t x : ℝ) := sub_pos.mpr hlt
      refine ⟨⟨fun i ↦ (x.1 i - m x) / (1 - (t x : ℝ)), fun i ↦
        div_nonneg (sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))) hden.le, ?_⟩, ?_⟩
      · rw [← Finset.sum_div, Finset.sum_sub_distrib, x.2.2]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, t]
        have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        exact div_self hden.ne'
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ x.1 i)
        refine ⟨i₀, ?_⟩
        have hm_eq : x.1 i₀ = m x := hi₀.symm
        change (x.1 i₀ - m x) / (1 - (t x : ℝ)) = 0
        rw [hm_eq, sub_self, zero_div]
  let Ffun : StdSimplexFun (k + 1) → X := fun x ↦
    if hlt : (t x : ℝ) < 1 then H (t x, proj x hlt) else y₀
  have hF_cont : Continuous Ffun := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hlt : (t x : ℝ) < 1
    · have hopen : IsOpen {z : StdSimplexFun (k + 1) | (t z : ℝ) < 1} :=
        isOpen_lt (continuous_subtype_val.comp ht_cont) continuous_const
      let U : Type := {z : StdSimplexFun (k + 1) // (t z : ℝ) < 1}
      have hcU : Continuous (fun z : U ↦ H (t z.1, proj z.1 z.2)) := by
        refine H.continuous.comp ((ht_cont.comp continuous_subtype_val).prodMk ?_)
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _) _
        exact (((hcoord i).comp continuous_subtype_val).sub
          (hm_cont.comp continuous_subtype_val)).div
          (continuous_const.sub (continuous_subtype_val.comp (ht_cont.comp continuous_subtype_val)))
          (fun z ↦ (sub_pos.mpr z.2).ne')
      have hproj_cont : ContinuousOn Ffun {z | (t z : ℝ) < 1} := by
        rw [continuousOn_iff_continuous_domRestrict]
        convert hcU using 1
        ext ⟨z, hz⟩
        change (if h' : (t z : ℝ) < 1 then H (t z, proj z h') else y₀) = H (t z, proj z hz)
        split_ifs with h'
        · rfl
        · exact absurd hz h'
      exact hproj_cont.continuousAt (hopen.mem_nhds hlt)
    · have htx1 : t x = 1 := Subtype.ext (le_antisymm (t x).2.2 (not_lt.mp hlt))
      have hFx : Ffun x = y₀ := dite_eq_right_iff.mpr fun h ↦ absurd h hlt
      rw [ContinuousAt, hFx, Filter.tendsto_def]
      intro V hV
      have hB_comp : IsCompact (univ : Set (StdSimplexBdry (k + 1))) := by
        have hsub : IsCompact {x : Fin (k + 2) → ℝ |
            (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧ ∃ i, x i = 0} := by
          refine (isCompact_univ_pi fun _ : Fin (k + 2) ↦
            isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
          · have hsum_cont : Continuous (fun x : Fin (k + 2) → ℝ ↦ ∑ i, x i) := by fun_prop
            have hcl : IsClosed ((⋂ i : Fin (k + 2), {x : Fin (k + 2) → ℝ | 0 ≤ x i}) ∩
                ({x : Fin (k + 2) → ℝ | ∑ i, x i = 1} ∩
                  ⋃ i : Fin (k + 2), {x : Fin (k + 2) → ℝ | x i = 0})) :=
              (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
                ((isClosed_eq hsum_cont continuous_const).inter
                  (isClosed_iUnion_of_finite fun i ↦
                    isClosed_eq (continuous_apply i) continuous_const))
            convert hcl using 1
            ext v; simp
          · intro v ⟨h0, hsum, _⟩ i _
            refine ⟨h0 i, ?_⟩
            have hle : v i ≤ ∑ j, v j :=
              Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)
            linarith
        let emb : StdSimplexBdry (k + 1) ≃ₜ
            {x : Fin (k + 2) → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧ ∃ i, x i = 0} :=
          { toFun := fun z ↦ ⟨z.1.1, z.1.2.1, z.1.2.2, z.2⟩
            invFun := fun z ↦ ⟨⟨z.1, z.2.1, z.2.2.1⟩, z.2.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            continuous_toFun := Continuous.subtype_mk
              (continuous_subtype_val.comp continuous_subtype_val) _
            continuous_invFun := Continuous.subtype_mk
              (Continuous.subtype_mk continuous_subtype_val _) _ }
        exact (isCompact_iff_isCompact_univ.mp hsub).image emb.symm.continuous
          |>.of_isClosed_subset isClosed_univ
            (fun z _ ↦ ⟨emb z, mem_univ _, emb.symm_apply_apply z⟩)
      obtain ⟨W, hWV, hWo, hyW⟩ := mem_nhds_iff.mp hV
      have hpreW : {1} ×ˢ (univ : Set (StdSimplexBdry (k + 1))) ⊆ H ⁻¹' W := by
        rintro ⟨s, b⟩ ⟨hs, _⟩
        have hs1 : s = 1 := mem_singleton_iff.mp hs
        simpa [hs1, H.map_one_left] using hyW
      obtain ⟨U, V', hUo, _, h1U, hUV', hsub⟩ :=
        generalized_tube_lemma isCompact_singleton hB_comp
          (H.continuous.isOpen_preimage W hWo) hpreW
      have htxU : t x ∈ U := htx1 ▸ h1U (mem_singleton 1)
      refine Filter.mem_of_superset (ht_cont.continuousAt (hUo.mem_nhds htxU)) fun z hz ↦ ?_
      change Ffun z ∈ V
      by_cases hltz : (t z : ℝ) < 1
      · simp only [Ffun, hltz, ↓reduceDIte]
        exact hWV (hsub ⟨hz, hUV' (mem_univ _)⟩)
      · simp only [Ffun, hltz, ↓reduceDIte]
        exact hWV hyW
  refine ⟨⟨Ffun, hF_cont⟩, fun x ↦ ?_⟩
  have hmx : m x.1 = 0 := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := x.2
      exact (Finset.inf'_le (fun j ↦ x.1.1 j) (Finset.mem_univ i)).trans_eq hi
    · exact (hm_bounds x.1).1
  have htx : t x.1 = 0 := Subtype.ext (by simp [t, hmx])
  have hlt : (t x.1 : ℝ) < 1 := by simp [htx]
  have hproj : proj x.1 hlt = x := by
    apply Subtype.ext; apply Subtype.ext; ext i
    simp [proj, hmx, htx]
  change (if h' : (t x.1 : ℝ) < 1 then H (t x.1, proj x.1 h') else y₀) = h x
  rw [dite_eq_left_of_eq_true (eq_true hlt), hproj, htx]
  exact H.map_zero_left x

/-- **Degree-zero extendability**: for `d : ℕ` (`n = d + 2 ≥ 2`), if
`h : C(StdSimplexBdry (d + 3), StdSphere (d + 2))` has degree `0`, then `h` extends continuously
to `StdSimplexFun (d + 3)`. -/
theorem exists_extension_of_simplexBoundaryDeg_eq_zero (d : ℕ)
    (h : C(StdSimplexBdry (d + 3), StdSphere (d + 2)))
    (hdeg : simplexBoundaryDeg d h = 0) :
    ∃ F : C(StdSimplexFun (d + 3), StdSphere (d + 2)), ∀ x, F x.1 = h x := by
  let e := stdSimplexBdryHomeomorphStdSphere (d + 2)
  let f : C(StdSphere (d + 2), StdSphere (d + 2)) := h.comp (homeomorphToCMap e.symm)
  let y₀ : StdSphere (d + 2) := f (sphereNorthPole (d + 2))
  have hsing : ContinuousMap.singularHomologyMap ℤ (d + 2) f =
      ContinuousMap.singularHomologyMap ℤ (d + 2)
        (ContinuousMap.const (StdSphere (d + 2)) y₀) := by
    have hred_f : (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).map
        (TopCat.ofHom f) = 0 := by
      rw [sphereSelfDeg_spec d f, show sphereSelfDeg d f = 0 from hdeg, zero_zsmul]
    have hred_c : (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).map
        (TopCat.ofHom (ContinuousMap.const (StdSphere (d + 2)) y₀)) = 0 := by
      rw [sphereSelfDeg_spec d _, sphereSelfDeg_const d y₀, zero_zsmul]
    have hnat_f := (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (d + 1)).hom.naturality
      (TopCat.ofHom f)
    have hnat_c := (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (d + 1)).hom.naturality
      (TopCat.ofHom (ContinuousMap.const (StdSphere (d + 2)) y₀))
    rw [hred_f, zero_comp] at hnat_f
    rw [hred_c, zero_comp] at hnat_c
    have heq := (cancel_epi ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (d + 1)).hom.app
      (TopCat.of (StdSphere (d + 2))))).mp (hnat_f.symm.trans hnat_c)
    exact congrArg ModuleCat.Hom.hom heq
  have hrel := ContinuousMap.homotopicRel_of_singularHomologyMap_eq
    (f := f) (g := ContinuousMap.const (StdSphere (d + 2)) y₀)
    (fun k hk ↦ subsingleton_homotopyGroup_sphere_of_lt (n := d + 2)
      (by simp) (by simpa using hk) y₀)
    rfl rfl hsing
  obtain ⟨H⟩ := hrel.homotopic
  have hhom : h.Homotopic (ContinuousMap.const _ y₀) :=
    ⟨{ toFun := fun p ↦ H (p.1, e p.2)
       continuous_toFun :=
         H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
       map_zero_left := fun x ↦
         (H.map_zero_left (e x)).trans (by simp [f, homeomorphToCMap])
       map_one_left := fun x ↦ H.map_one_left (e x) }⟩
  exact exists_extension_of_homotopic_const h y₀ hhom

/-- Permuting the vertices of `StdSimplexBdry (d + 3)` multiplies the degree by the sign of the
permutation. -/
theorem simplexBoundaryDeg_comp_perm (d : ℕ)
    (h : C(StdSimplexBdry (d + 3), StdSphere (d + 2)))
    (ρ : Equiv.Perm (Fin (d + 4))) :
    simplexBoundaryDeg d (h.comp (permStdSimplexBdry ρ)) =
      (Equiv.Perm.sign ρ : ℤ) * simplexBoundaryDeg d h := by
  let e₀ := stdSimplexBdryHomeomorphHyperSphere (d + 2)
  let L := hyperplaneToEuclidean (d + 2)
  let u : EuclideanSpace ℝ (Fin (d + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 3)) :=
    L.symm.trans ((permHyperplaneIsometry (d + 2) ρ).trans L)
  let uMap : C(StdSphere (d + 2), StdSphere (d + 2)) :=
    ⟨u.toLinearIsometry.unitSphereMap, u.toLinearIsometry.continuous_unitSphereMap⟩
  have hcomm : (h.comp (permStdSimplexBdry ρ)).comp
      (homeomorphToCMap (stdSimplexBdryHomeomorphStdSphere (d + 2)).symm) =
      (h.comp (homeomorphToCMap (stdSimplexBdryHomeomorphStdSphere (d + 2)).symm)).comp uMap := by
    apply ContinuousMap.ext; intro y
    change h (permStdSimplexBdry ρ (e₀.symm (L.unitSphereIsometryEquiv.symm y))) =
      h (e₀.symm (L.unitSphereIsometryEquiv.symm (uMap y)))
    congr 1
    apply e₀.injective
    rw [stdSimplexBdryHomeomorphHyperSphere_perm, e₀.apply_symm_apply, e₀.apply_symm_apply]
    apply Subtype.ext
    dsimp [LinearIsometry.unitSphereMap, LinearIsometryEquiv.unitSphereIsometryEquiv, uMap, u]
    simp
  have hdet : LinearMap.det u.toLinearMap = (Equiv.Perm.sign ρ : ℝ) := by
    have hconj := LinearMap.det_conj (permHyperplaneIsometry (d + 2) ρ).toLinearMap L.toLinearEquiv
    have hu : u.toLinearMap =
        L.toLinearEquiv.conj (permHyperplaneIsometry (d + 2) ρ).toLinearMap := rfl
    rw [hu, LinearEquiv.conj_apply, LinearMap.comp_assoc, hconj, det_permHyperplaneIsometry]
  have hsign : (SignType.sign (LinearMap.det u.toLinearMap) : ℤ) = (Equiv.Perm.sign ρ : ℤ) := by
    rw [hdet]
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h1 | h1
    · rw [h1]; norm_num
    · rw [h1]; norm_num
  rw [simplexBoundaryDeg, hcomm, sphereSelfDeg_comp, sphereSelfDeg_unitSphereMap, hsign, mul_comm]
  rfl

/-! ### 3. Low-Dimensional Sphere Extension -/

/-- **Low-dimensional simplex extension**: for `k < n`, every continuous map
`h : C(StdSimplexBdry (k + 1), StdSphere n)` extends continuously to `StdSimplexFun (k + 1)`. -/
theorem exists_extension_stdSimplex_of_lt {k n : ℕ} (hkn : k < n)
    (h : C(StdSimplexBdry (k + 1), StdSphere n)) :
    ∃ F : C(StdSimplexFun (k + 1), StdSphere n), ∀ x, F x.1 = h x := by
  cases k with
  | zero =>
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 :=
      finrank_euclideanSpace_fin
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
      rw [← Module.finrank_eq_rank, hfin]
      exact_mod_cast (show 1 < n + 1 by omega)
    have hpc : IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      isPathConnected_sphere hrank 0 zero_le_one
    let v0 : StdSimplexBdry 1 := ⟨⟨fun i ↦ if i = 0 then 1 else 0,
      fun i ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩, ⟨1, by simp⟩⟩
    let v1 : StdSimplexBdry 1 := ⟨⟨fun i ↦ if i = 1 then 1 else 0,
      fun i ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩, ⟨0, by simp⟩⟩
    obtain ⟨γ, hγ⟩ := hpc.joinedIn (h v0).1 (h v0).2 (h v1).1 (h v1).2
    let γS : C(unitInterval, StdSphere n) :=
      ⟨fun t ↦ ⟨γ t, hγ t⟩, Continuous.subtype_mk γ.continuous _⟩
    refine ⟨⟨fun x ↦ γS ⟨x.1 1, x.2.1 1, by
        have hsum := x.2.2
        rw [Fin.sum_univ_two] at hsum
        linarith [x.2.1 0]⟩,
      γS.continuous.comp (Continuous.subtype_mk
        ((continuous_apply 1).comp continuous_subtype_val) _)⟩, fun x ↦ ?_⟩
    obtain ⟨i, hi⟩ := x.2
    have hsum := x.1.2.2
    rw [Fin.sum_univ_two] at hsum
    fin_cases i
    · have hx0 : x.1.1 0 = 0 := hi
      have hx1 : x.1.1 1 = 1 := by linarith
      have hxv : x = v1 := by
        apply Subtype.ext; apply Subtype.ext; ext j
        fin_cases j <;> simp [v1, hx0, hx1]
      subst hxv
      apply Subtype.ext
      change γ 1 = (h v1).1
      exact γ.target
    · have hx1 : x.1.1 1 = 0 := hi
      have hx0 : x.1.1 0 = 1 := by linarith
      have hxv : x = v0 := by
        apply Subtype.ext; apply Subtype.ext; ext j
        fin_cases j <;> simp [v0, hx0, hx1]
      subst hxv
      apply Subtype.ext
      change γ 0 = (h v0).1
      exact γ.source
  | succ m =>
    let e := stdSimplexBdryHomeomorphStdSphere (m + 1)
    let f : C(StdSphere (m + 1), StdSphere n) := h.comp (homeomorphToCMap e.symm)
    let y₀ : StdSphere n := f (sphereNorthPole (m + 1))
    let p : Ω^ (Fin (m + 1)) (StdSphere n) y₀ :=
      (GenLoop.sphereEquiv (m + 1) (StdSphere n) y₀).symm ⟨f, rfl⟩
    have hp_toSphere : GenLoop.toSphere p = f :=
      (GenLoop.coe_sphereEquiv_apply _).symm.trans
        (congrArg Subtype.val ((GenLoop.sphereEquiv (m + 1) (StdSphere n) y₀).apply_symm_apply _))
    have hsub : Subsingleton (HomotopyGroup (Fin (m + 1)) (StdSphere n) y₀) :=
      subsingleton_homotopyGroup_sphere_of_lt (n := n)
        (by simp) (by simpa using hkn) y₀
    have h1 : (⟦p⟧ : HomotopyGroup (Fin (m + 1)) (StdSphere n) y₀) =
        (1 : HomotopyGroup (Fin (m + 1)) (StdSphere n) y₀) := by
      rw [HomotopyGroup.one_def]
      exact @Subsingleton.elim (HomotopyGroup (Fin (m + 1)) (StdSphere n) y₀) hsub _ _
    obtain ⟨y₁, ⟨H⟩⟩ := (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).mp h1
    rw [hp_toSphere] at H
    have hhom : h.Homotopic (ContinuousMap.const _ y₁) :=
      ⟨{ toFun := fun q ↦ H (q.1, e q.2)
         continuous_toFun :=
           H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
         map_zero_left := fun x ↦
           (H.map_zero_left (e x)).trans (by simp [f, homeomorphToCMap])
         map_one_left := fun x ↦ H.map_one_left (e x) }⟩
    exact exists_extension_of_homotopic_const h y₁ hhom

end PaperLib
