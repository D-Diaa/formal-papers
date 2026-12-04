module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BoundaryGeometry
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame.Orthonormal
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.Separation

/-!
# Smooth Unit Tangent Sphere Bundle on a Manifold with Boundary

Constructs the compact smooth $(2n + 1)$-dimensional manifold with boundary
`Microlocal.UnitTangentBundle n X` (the unit sphere bundle of $TX$ with respect to a smooth
Riemannian metric on a compact smooth $(n + 1)$-dimensional manifold with boundary $X$), together
with:

1. **Half-space product coordinates**: `halfSpaceProdLinearEquiv` and `halfSpaceProdHomeomorph`,
   identifying $\mathbb{R}_+^{n+1} \times \mathbb{R}^n \simeq \mathbb{R}_+^{2n+1}$ while
   preserving the boundary-defining zeroth coordinate.
2. **Smooth manifold with boundary structure**: `UnitTangentBundle n X` equipped with Hausdorff,
   second-countable, compact, and $C^\infty$ $(2n + 1)$-manifold-with-boundary instances via
   orthonormal local frames and stereographic charts.
3. **Bundle projection and boundary correspondence**: the smooth surjective projection `baseProj`,
   the boundary identification $\partial(S(TX)) = \pi^{-1}(\partial X)$, and density of the
   interior preimage $\pi^{-1}(\mathrm{int}\,X)$.
4. **Smooth normalization and homogeneous extensions**: smooth inclusion `toTangent`, smooth
   radial normalization `normalizeTangent` on $TX \setminus 0$, and smooth homogeneous degree-$m$
   extensions `homogExt` of cosphere symbols to $TX \setminus 0$.

## Main declarations

- `Microlocal.halfSpaceProdLinearEquiv`, `Microlocal.halfSpaceProdHomeomorph`: zeroth-coordinate
  preserving identifications $\mathbb{R}^{n+1} \times \mathbb{R}^n \simeq \mathbb{R}^{2n+1}$ and
  $\mathbb{R}_+^{n+1} \times \mathbb{R}^n \simeq \mathbb{R}_+^{2n+1}$.
- `Microlocal.UnitTangentBundle`: unit tangent sphere bundle of a Riemannian manifold with
  boundary.
- `Microlocal.UnitTangentBundle.baseProj`, `Microlocal.UnitTangentBundle.baseProj_surjective`,
  `Microlocal.UnitTangentBundle.isBoundaryPoint_baseProj_iff`,
  `Microlocal.UnitTangentBundle.dense_baseProj_preimage_interior`: smooth projection and boundary
  correspondence.
- `Microlocal.UnitTangentBundle.contMDiff_toTangent`,
  `Microlocal.UnitTangentBundle.normalizeTangent`,
  `Microlocal.UnitTangentBundle.contMDiffOn_normalizeTangent`,
  `Microlocal.UnitTangentBundle.homogExt`, `Microlocal.UnitTangentBundle.contMDiffOn_homogExt`:
  radial normalization and homogeneous extensions on $TX \setminus 0$.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: smooth cosphere-bundle
  manifold infrastructure supporting the proof of `Microlocal.melrose_bCalculus_exists`.
-/

public section

noncomputable section

open Set Topology Filter Bundle Function
open scoped Manifold ContDiff RealInnerProductSpace

namespace Microlocal

universe u

/-! ### Section 1: Half-Space Product Coordinate Identification -/

section HalfSpaceProduct

/-- Continuous linear equivalence identifying
`EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n)` with
`EuclideanSpace ℝ (Fin (2 * n + 1))`, preserving the zeroth coordinate. -/
@[expose] def halfSpaceProdLinearEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ (WithLp.equiv 2 (Fin (2 * n + 1) → ℝ)).symm fun i ↦
        if hi : i.1 < n + 1 then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - (n + 1), by omega⟩
      invFun := fun z ↦
        ((WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm fun i ↦ z ⟨i.1, by omega⟩,
         (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦ z ⟨n + 1 + j.1, by omega⟩)
      map_add' := fun p q ↦ by
        ext i
        change (if hi : i.1 < n + 1 then (p.1 + q.1) ⟨i.1, hi⟩
            else (p.2 + q.2) ⟨i.1 - (n + 1), by omega⟩) =
          (if hi : i.1 < n + 1 then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - (n + 1), by omega⟩) +
          (if hi : i.1 < n + 1 then q.1 ⟨i.1, hi⟩ else q.2 ⟨i.1 - (n + 1), by omega⟩)
        split_ifs <;> rfl
      map_smul' := fun c p ↦ by
        ext i
        change (if hi : i.1 < n + 1 then (c • p.1) ⟨i.1, hi⟩
            else (c • p.2) ⟨i.1 - (n + 1), by omega⟩) =
          c * (if hi : i.1 < n + 1 then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - (n + 1), by omega⟩)
        split_ifs <;> rfl
      left_inv := fun p ↦ by
        ext i
        · change (if hi : i.1 < n + 1 then p.1 ⟨i.1, hi⟩
              else p.2 ⟨i.1 - (n + 1), by omega⟩) = p.1 i
          split_ifs with hi
          · rfl
          · exact absurd i.2 hi
        · change (if hi : n + 1 + i.1 < n + 1 then p.1 ⟨n + 1 + i.1, hi⟩
              else p.2 ⟨n + 1 + i.1 - (n + 1), by omega⟩) = p.2 i
          split_ifs with hi
          · omega
          · exact congrArg (p.2 ·) (Fin.ext (by dsimp; omega))
      right_inv := fun z ↦ by
        ext i
        change (if hi : i.1 < n + 1 then z ⟨i.1, by omega⟩
            else z ⟨n + 1 + (i.1 - (n + 1)), by omega⟩) = z i
        split_ifs with hi
        · rfl
        · exact congrArg (z ·) (Fin.ext (by dsimp; omega)) }

@[simp] lemma halfSpaceProdLinearEquiv_apply_zero (n : ℕ)
    (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n)) :
    halfSpaceProdLinearEquiv n p 0 = p.1 0 := by
  simp [halfSpaceProdLinearEquiv]

@[simp] lemma halfSpaceProdLinearEquiv_symm_fst_zero (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    ((halfSpaceProdLinearEquiv n).symm z).1 0 = z 0 := by
  simp [halfSpaceProdLinearEquiv]

/-- Homeomorphism identifying `EuclideanHalfSpace (n + 1) × EuclideanSpace ℝ (Fin n)` with
`EuclideanHalfSpace (2 * n + 1)`, preserving the boundary-defining zeroth coordinate. -/
@[expose] def halfSpaceProdHomeomorph (n : ℕ) :
    EuclideanHalfSpace (n + 1) × EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanHalfSpace (2 * n + 1) where
  toFun p := ⟨halfSpaceProdLinearEquiv n (p.1.1, p.2), by simpa using p.1.2⟩
  invFun z :=
    (⟨((halfSpaceProdLinearEquiv n).symm z.1).1, by simpa using z.2⟩,
     ((halfSpaceProdLinearEquiv n).symm z.1).2)
  left_inv p := by
    rcases p with ⟨⟨x, hx⟩, y⟩
    have h := (halfSpaceProdLinearEquiv n).symm_apply_apply (x, y)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h1) h2
  right_inv z := by
    apply Subtype.ext
    exact (halfSpaceProdLinearEquiv n).apply_symm_apply z.1
  continuous_toFun :=
    ((halfSpaceProdLinearEquiv n).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  continuous_invFun :=
    ((continuous_fst.comp ((halfSpaceProdLinearEquiv n).symm.continuous.comp
        continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_snd.comp ((halfSpaceProdLinearEquiv n).symm.continuous.comp
        continuous_subtype_val))

@[simp] lemma halfSpaceProdHomeomorph_apply_coe (n : ℕ)
    (p : EuclideanHalfSpace (n + 1) × EuclideanSpace ℝ (Fin n)) :
    (halfSpaceProdHomeomorph n p).1 = halfSpaceProdLinearEquiv n (p.1.1, p.2) := rfl

lemma halfSpaceProdHomeomorph_apply_zero (n : ℕ)
    (p : EuclideanHalfSpace (n + 1) × EuclideanSpace ℝ (Fin n)) :
    (halfSpaceProdHomeomorph n p).1 0 = p.1.1 0 := by
  simp [halfSpaceProdHomeomorph]

lemma modelWithCorners_halfSpaceProdHomeomorph (n : ℕ)
    (p : EuclideanHalfSpace (n + 1) × EuclideanSpace ℝ (Fin n)) :
    (𝓡∂ (2 * n + 1)) (halfSpaceProdHomeomorph n p) =
      halfSpaceProdLinearEquiv n ((𝓡∂ (n + 1)) p.1, p.2) := rfl

lemma halfSpaceProdLinearEquiv_symm_fst_mem_range {n : ℕ}
    {z : EuclideanSpace ℝ (Fin (2 * n + 1))} (hz : z ∈ range (𝓡∂ (2 * n + 1))) :
    ((halfSpaceProdLinearEquiv n).symm z).1 ∈ range (𝓡∂ (n + 1)) := by
  rw [range_modelWithCornersEuclideanHalfSpace] at hz ⊢
  simpa using hz

lemma halfSpaceProdHomeomorph_symm_modelWithCorners_symm {n : ℕ}
    {z : EuclideanSpace ℝ (Fin (2 * n + 1))} (hz : z ∈ range (𝓡∂ (2 * n + 1))) :
    let q := (halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)
    ((𝓡∂ (n + 1)) q.1, q.2) = (halfSpaceProdLinearEquiv n).symm z := by
  have hz0 : 0 ≤ z 0 := by simpa [range_modelWithCornersEuclideanHalfSpace] using hz
  have hsymm : ((𝓡∂ (2 * n + 1)).symm z).1 = z := by
    simpa [modelWithCornersEuclideanHalfSpace_toFun] using
      (𝓡∂ (2 * n + 1)).right_inv hz
  ext i <;> simp [halfSpaceProdHomeomorph, hsymm]

lemma halfSpaceProdHomeomorph_symm_fst_eq {n : ℕ}
    {z : EuclideanSpace ℝ (Fin (2 * n + 1))} (hz : z ∈ range (𝓡∂ (2 * n + 1))) :
    ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)).1 =
      (𝓡∂ (n + 1)).symm ((halfSpaceProdLinearEquiv n).symm z).1 := by
  have h := congrArg Prod.fst (halfSpaceProdHomeomorph_symm_modelWithCorners_symm hz)
  dsimp only at h
  have h1 := (𝓡∂ (n + 1)).left_inv ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)).1
  rw [← h1, h]

lemma halfSpaceProdHomeomorph_symm_snd_eq {n : ℕ}
    {z : EuclideanSpace ℝ (Fin (2 * n + 1))} (hz : z ∈ range (𝓡∂ (2 * n + 1))) :
    ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)).2 =
      ((halfSpaceProdLinearEquiv n).symm z).2 :=
  congrArg Prod.snd (halfSpaceProdHomeomorph_symm_modelWithCorners_symm hz)

end HalfSpaceProduct

/-! ### Section 2: Unit Tangent Sphere Bundle and Point-Set Topology -/

/-- The unit tangent sphere bundle $S(TX) = \{(x, v) \in TX \mid \|v\|_g = 1\}$ of an
$(n + 1)$-dimensional manifold with boundary $X$ equipped with a Riemannian metric on $TX$. -/
structure UnitTangentBundle (n : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
    [RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) (M := X))] : Type u where
  /-- The underlying tangent vector in $TX$. -/
  toTangent : TangentBundle (𝓡∂ (n + 1)) X
  /-- Unit-norm condition $\|v\|_g = 1$. -/
  norm_eq_one : ‖toTangent.2‖ = 1

namespace UnitTangentBundle

section Topology

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  [RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) (M := X))]

@[ext] lemma ext {q₁ q₂ : UnitTangentBundle n X} (h : q₁.toTangent = q₂.toTangent) : q₁ = q₂ := by
  cases q₁; cases q₂; simp only [mk.injEq]; exact h

lemma toTangent_injective : Function.Injective (toTangent (n := n) (X := X)) :=
  fun _ _ h ↦ ext h

/-- Base-point projection $S(TX) \to X$. -/
abbrev proj (q : UnitTangentBundle n X) : X := q.toTangent.1

/-- Canonical unit tangent vector over any base point `x : X`. -/
@[expose] def unitTangentAt (x : X) : UnitTangentBundle n X :=
  let v₀ : TangentSpace (𝓡∂ (n + 1)) x :=
    EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have h1 : ‖(EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
    have h2 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (n + 1))) = 0 := h
    rw [h2, norm_zero] at h1
    norm_num at h1
  ⟨⟨x, ‖v₀‖⁻¹ • v₀⟩, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩

@[simp] lemma proj_unitTangentAt (x : X) : (unitTangentAt (n := n) x).proj = x := rfl

lemma proj_surjective : Function.Surjective (proj (n := n) (X := X)) :=
  fun x ↦ ⟨unitTangentAt x, rfl⟩

/-- Radial normalization $TX \setminus 0 \to S(TX)$ sending $(x, v)$ to $(x, v / \|v\|_g)$ for
$v \neq 0$, and to `unitTangentAt x` for $v = 0$. -/
def normalizeTangent (p : TangentBundle (𝓡∂ (n + 1)) X) : UnitTangentBundle n X :=
  @dite _ (p.2 = 0) (Classical.propDecidable _)
    (fun _ ↦ unitTangentAt p.1)
    (fun hp ↦ ⟨⟨p.1, ‖p.2‖⁻¹ • p.2⟩, by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]⟩)

@[simp] lemma normalizeTangent_proj (p : TangentBundle (𝓡∂ (n + 1)) X) :
    (normalizeTangent p).proj = p.1 := by
  classical
  dsimp only [normalizeTangent, proj]
  split_ifs <;> rfl

lemma normalizeTangent_toTangent_of_ne {p : TangentBundle (𝓡∂ (n + 1)) X} (hp : p.2 ≠ 0) :
    (normalizeTangent p).toTangent =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) p.1 (‖p.2‖⁻¹ • p.2) := by
  classical
  dsimp only [normalizeTangent]
  split_ifs with h
  · exact absurd h hp
  · rfl

@[simp] lemma normalizeTangent_toTangent (q : UnitTangentBundle n X) :
    normalizeTangent q.toTangent = q := by
  have hne : q.toTangent.2 ≠ 0 := by
    intro h
    have h0 : (0 : ℝ) = 1 := by simpa [h] using q.norm_eq_one
    norm_num at h0
  apply ext
  rw [normalizeTangent_toTangent_of_ne hne, q.norm_eq_one, inv_one, one_smul]

lemma normalizeTangent_smul_pos {p : TangentBundle (𝓡∂ (n + 1)) X} (hp : p.2 ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    normalizeTangent (TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) p.1 (t • p.2)) =
      normalizeTangent p := by
  have hne : t • p.2 ≠ 0 := smul_ne_zero ht.ne' hp
  apply ext
  rw [normalizeTangent_toTangent_of_ne hne, normalizeTangent_toTangent_of_ne hp]
  dsimp only
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]
  congr 1
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

private lemma inner_unitTangent_eq_of_eq {q : UnitTangentBundle n X}
    {p : TangentBundle (𝓡∂ (n + 1)) X} (h : q.toTangent = p)
    (v : ∀ x : X, TangentSpace (𝓡∂ (n + 1)) x) :
    ⟪v q.proj, q.toTangent.2⟫ = ⟪v p.1, p.2⟫ := by
  rcases q with ⟨t, _⟩
  subst h
  rfl

variable [IsManifold (𝓡∂ (n + 1)) 1 X]

instance : TopologicalSpace (UnitTangentBundle n X) :=
  TopologicalSpace.induced toTangent inferInstance

lemma isInducing_toTangent : IsInducing (toTangent (n := n) (X := X)) := ⟨rfl⟩

lemma isEmbedding_toTangent : IsEmbedding (toTangent (n := n) (X := X)) :=
  ⟨isInducing_toTangent, toTangent_injective⟩

lemma continuous_toTangent : Continuous (toTangent (n := n) (X := X)) :=
  isInducing_toTangent.continuous

lemma continuous_proj : Continuous (proj (n := n) (X := X)) :=
  (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin (n + 1)))
    (TangentSpace (𝓡∂ (n + 1)) (M := X))).comp continuous_toTangent

instance [T2Space X] : T2Space (UnitTangentBundle n X) :=
  isEmbedding_toTangent.t2Space

instance [SecondCountableTopology X] : SecondCountableTopology (UnitTangentBundle n X) :=
  isEmbedding_toTangent.secondCountableTopology

end Topology

/-! ### Section 3: Orthonormal Frame Trivializations, Compactness, and Smooth Atlas -/

section SmoothStructure

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) (M := X))]

private abbrev StdBasis (n : ℕ) :
    OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  EuclideanSpace.basisFun (Fin (n + 1)) ℝ

private lemma norm_sum_smul_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {v : ι → E} (hv : Orthonormal ℝ v)
    (w : EuclideanSpace ℝ ι) :
    ‖∑ i : ι, w i • v i‖ = ‖w‖ := by
  have hsq : ‖∑ i : ι, w i • v i‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv.inner_sum (l₁ := fun i ↦ w i) (l₂ := fun i ↦ w i),
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Trivialization of `UnitTangentBundle n X` over an open set `U` carrying a smooth orthonormal
local frame `u` of `TX`. -/
def frameSphereTriv {U : Set X} (hU : IsOpen U)
    {u : Fin (n + 1) → ∀ x : X, TangentSpace (𝓡∂ (n + 1)) x}
    (hfr : IsLocalFrameOn (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ u U)
    (hortho : ∀ x ∈ U, Orthonormal ℝ (u · x)) :
    OpenPartialHomeomorph (UnitTangentBundle n X)
      (X × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  let triv := hfr.trivialization hU (StdBasis n).toBasis
  have hbase : ∀ {x : X}, x ∈ U → x ∈ triv.baseSet := fun hx ↦ by
    rwa [IsLocalFrameOn.baseSet_trivialization]
  have hnorm_symm : ∀ {x : X}, x ∈ U → ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      ‖triv.symm x w‖ = ‖w‖ := fun {x} hx w ↦ by
    rw [IsLocalFrameOn.trivialization_symm_apply hfr hU (StdBasis n).toBasis hx w]
    simpa [StdBasis] using norm_sum_smul_orthonormal (hortho x hx) w
  have hnorm_toFun : ∀ {x : X}, x ∈ U → ∀ v : TangentSpace (𝓡∂ (n + 1)) x,
      ‖(triv ⟨x, v⟩).2‖ = ‖v‖ := fun {x} hx v ↦ by
    have hsymm : triv.symm x (triv ⟨x, v⟩).2 = v := triv.symm_apply_apply_mk (hbase hx) v
    rw [← hnorm_symm hx (triv ⟨x, v⟩).2, hsymm]
  have hstd0 : (StdBasis n 0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    simp
  { toFun := fun q ↦
      (q.proj, @dite _ (q.proj ∈ U) (Classical.propDecidable _)
        (fun hq ↦ ⟨(triv q.toTangent).2, by
          rw [Metric.mem_sphere, dist_zero_right]
          change ‖(triv ⟨q.toTangent.1, q.toTangent.2⟩).2‖ = 1
          rw [hnorm_toFun (x := q.toTangent.1) hq q.toTangent.2, q.norm_eq_one]⟩)
        (fun _ ↦ ⟨StdBasis n 0, hstd0⟩))
    invFun := fun p ↦
      @dite _ (p.1 ∈ U) (Classical.propDecidable _)
        (fun hp ↦ ⟨⟨p.1, triv.symm p.1 p.2.1⟩, by
          rw [hnorm_symm hp p.2.1]
          have h2 := p.2.2
          simp only [Metric.mem_sphere, dist_zero_right] at h2
          exact h2⟩)
        (fun _ ↦ unitTangentAt p.1)
    source := proj ⁻¹' U
    target := U ×ˢ Set.univ
    map_source' := fun q hq ↦ ⟨hq, mem_univ _⟩
    map_target' := fun p hp ↦ by
      classical
      split_ifs with hp'
      · exact hp.1
      · exact absurd hp.1 hp'
    left_inv' := fun q hq ↦ by
      classical
      rcases q with ⟨⟨x, v⟩, hv⟩
      apply ext
      dsimp only
      split_ifs with h1
      · exact TotalSpace.ext rfl (heq_of_eq (triv.symm_apply_apply_mk (hbase hq) v))
      · exact absurd hq h1
    right_inv' := fun p hp ↦ by
      rw [dite_eq_left hp.1]
      apply Prod.ext
      · rfl
      · dsimp only
        rw [dite_eq_left hp.1]
        apply Subtype.ext
        exact congrArg Prod.snd (triv.apply_mk_symm (hbase hp.1) p.2.1)
    open_source := hU.preimage continuous_proj
    open_target := hU.prod isOpen_univ
    continuousOn_toFun := by
      classical
      refine continuous_proj.continuousOn.prodMk ?_
      have htriv : ContinuousOn (fun q : UnitTangentBundle n X ↦ (triv q.toTangent).2)
          (proj ⁻¹' U) :=
        continuous_snd.comp_continuousOn
          (triv.continuousOn.comp continuous_toTangent.continuousOn fun q hq ↦
            triv.mem_source.mpr (hbase hq))
      have htriv' : ContinuousOn
          (fun q : UnitTangentBundle n X ↦
            ((@dite _ (q.proj ∈ U) (Classical.propDecidable _)
              (fun hq ↦ ⟨(triv q.toTangent).2, by
                rw [Metric.mem_sphere, dist_zero_right]
                change ‖(triv ⟨q.toTangent.1, q.toTangent.2⟩).2‖ = 1
                rw [hnorm_toFun (x := q.toTangent.1) hq q.toTangent.2, q.norm_eq_one]⟩)
              (fun _ ↦ ⟨StdBasis n 0, hstd0⟩) :
              Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
              EuclideanSpace ℝ (Fin (n + 1))))
          (proj ⁻¹' U) :=
        htriv.congr fun q hq ↦ by
          dsimp only
          split_ifs with hq'
          · rfl
          · exact absurd hq hq'
      exact continuousOn_iff_continuous_domRestrict.mpr
        ((continuousOn_iff_continuous_domRestrict.mp htriv').subtype_mk _)
    continuousOn_invFun := by
      classical
      rw [isInducing_toTangent.continuousOn_iff]
      have htriv_inv : ContinuousOn
          (fun p : X × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
            TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) p.1 (triv.symm p.1 p.2.1))
          (U ×ˢ Set.univ) :=
        triv.continuousOn_symm.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
          fun p (hp : p ∈ U ×ˢ Set.univ) ↦ ⟨hbase hp.1, mem_univ _⟩
      refine htriv_inv.congr fun p (hp : p ∈ U ×ˢ Set.univ) ↦ ?_
      dsimp only [Function.comp_apply]
      split_ifs with hp'
      · rfl
      · exact absurd hp.1 hp' }

private lemma frameSphereTriv_fst {U : Set X} (hU : IsOpen U)
    {u : Fin (n + 1) → ∀ x : X, TangentSpace (𝓡∂ (n + 1)) x}
    (hfr : IsLocalFrameOn (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ u U)
    (hortho : ∀ x ∈ U, Orthonormal ℝ (u · x)) (q : UnitTangentBundle n X) :
    (frameSphereTriv hU hfr hortho q).1 = q.proj := rfl

private lemma frameSphereTriv_source {U : Set X} (hU : IsOpen U)
    {u : Fin (n + 1) → ∀ x : X, TangentSpace (𝓡∂ (n + 1)) x}
    (hfr : IsLocalFrameOn (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ u U)
    (hortho : ∀ x ∈ U, Orthonormal ℝ (u · x)) :
    (frameSphereTriv hU hfr hortho).source = proj ⁻¹' U := rfl

private lemma frameSphereTriv_target {U : Set X} (hU : IsOpen U)
    {u : Fin (n + 1) → ∀ x : X, TangentSpace (𝓡∂ (n + 1)) x}
    (hfr : IsLocalFrameOn (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ u U)
    (hortho : ∀ x ∈ U, Orthonormal ℝ (u · x)) :
    (frameSphereTriv hU hfr hortho).target = U ×ˢ Set.univ := rfl

private lemma frameSphereTriv_snd_eq {U : Set X} (hU : IsOpen U)
    {u : Fin (n + 1) → ∀ x : X, TangentSpace (𝓡∂ (n + 1)) x}
    (hfr : IsLocalFrameOn (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ u U)
    (hortho : ∀ x ∈ U, Orthonormal ℝ (u · x)) {q : UnitTangentBundle n X} (hq : q.proj ∈ U) :
    ((frameSphereTriv hU hfr hortho q).2 : EuclideanSpace ℝ (Fin (n + 1))) =
      (hfr.trivialization hU (StdBasis n).toBasis q.toTangent).2 := by
  simp [frameSphereTriv, hq]

private lemma frameSphereTriv_snd_apply {U : Set X} (hU : IsOpen U)
    {u : Fin (n + 1) → ∀ x : X, TangentSpace (𝓡∂ (n + 1)) x}
    (hfr : IsLocalFrameOn (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ u U)
    (hortho : ∀ x ∈ U, Orthonormal ℝ (u · x)) {q : UnitTangentBundle n X} (hq : q.proj ∈ U)
    (i : Fin (n + 1)) :
    ((frameSphereTriv hU hfr hortho q).2 : EuclideanSpace ℝ (Fin (n + 1))) i =
      ⟪u i q.proj, q.toTangent.2⟫ := by
  rcases q with ⟨⟨x, v⟩, hv⟩
  change ((frameSphereTriv hU hfr hortho ⟨⟨x, v⟩, hv⟩).2 : EuclideanSpace ℝ (Fin (n + 1))) i =
    ⟪u i x, v⟫
  have hx : x ∈ U := hq
  rw [frameSphereTriv_snd_eq hU hfr hortho (q := ⟨⟨x, v⟩, hv⟩) hx]
  have htriv :
      ((hfr.trivialization hU (StdBasis n).toBasis ⟨x, v⟩).2 :
        EuclideanSpace ℝ (Fin (n + 1))) =
      (hfr.toBasisAt hx).equiv (StdBasis n).toBasis (Equiv.refl _) v :=
    congrArg Prod.snd (hfr.trivialization_apply hU (StdBasis n).toBasis hx v)
  rw [htriv]
  have hcoord :
      ((hfr.toBasisAt hx).equiv (StdBasis n).toBasis (Equiv.refl _) v) i =
        (hfr.toBasisAt hx).repr v i := by
    have hrep :
        (StdBasis n).toBasis.repr ((hfr.toBasisAt hx).equiv (StdBasis n).toBasis (Equiv.refl _) v) =
          (hfr.toBasisAt hx).repr v := by
      simp only [Module.Basis.equiv, LinearEquiv.trans_apply, Equiv.refl_symm,
        Module.Basis.reindex_refl, LinearEquiv.apply_symm_apply]
    simpa [StdBasis, EuclideanSpace.basisFun_toBasis] using
      congrArg (fun f : Fin (n + 1) →₀ ℝ ↦ f i) hrep
  rw [hcoord, ← IsLocalFrameOn.coeff_eq_inner hfr hx (hortho x hx) i v]
  simp [IsLocalFrameOn.coeff, hx]

private lemma frameSphereTriv_symm_toTangent {U : Set X} (hU : IsOpen U)
    {u : Fin (n + 1) → ∀ x : X, TangentSpace (𝓡∂ (n + 1)) x}
    (hfr : IsLocalFrameOn (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ u U)
    (hortho : ∀ x ∈ U, Orthonormal ℝ (u · x))
    {p : X × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hp : p.1 ∈ U) :
    ((frameSphereTriv hU hfr hortho).symm p).toTangent =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) p.1
        (∑ j : Fin (n + 1), (p.2 : EuclideanSpace ℝ (Fin (n + 1))) j • u j p.1) := by
  have hsymm : ((frameSphereTriv hU hfr hortho).symm p).toTangent =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) p.1
        ((hfr.trivialization hU (StdBasis n).toBasis).symm p.1 p.2.1) := by
    simp [frameSphereTriv, hp]
  rw [hsymm]
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  simpa [StdBasis] using
    hfr.trivialization_symm_apply hU (StdBasis n).toBasis hp (p.2 : EuclideanSpace ℝ (Fin (n + 1)))

/-- Existence of a smooth orthonormal local frame of $TX$ around any point `x₀ : X`. -/
lemma exists_orthonormalFrame_at
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1)) (M := X))] (x₀ : X) :
    ∃ (U : Set X) (_ : IsOpen U) (_ : x₀ ∈ U)
      (u : Fin (n + 1) → ∀ x : X, TangentSpace (𝓡∂ (n + 1)) x),
      IsLocalFrameOn (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ u U ∧
        ∀ x ∈ U, Orthonormal ℝ (u · x) := by
  obtain ⟨U, hU, hx₀, u', hfr', hortho'⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := 𝓡∂ (n + 1)) (n := ∞)
      (F := EuclideanSpace ℝ (Fin (n + 1)))
      (V := TangentSpace (𝓡∂ (n + 1)) (M := X)) x₀
  let e : Fin (n + 1) ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :=
    finCongr finrank_euclideanSpace_fin.symm
  refine ⟨U, hU, hx₀, fun i x ↦ u' (e i) x, ?_, fun x hx ↦ (hortho' x hx).comp e e.injective⟩
  refine ⟨fun hx ↦ (hfr'.linearIndependent hx).comp e e.injective, fun {x} hx ↦ ?_,
    fun i ↦ hfr'.contMDiffOn (e i)⟩
  have hrange : range (fun i ↦ u' (e i) x) = range (fun j ↦ u' j x) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨e i, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, by simp⟩
  rw [hrange]
  exact hfr'.generating hx

instance [T2Space X] [CompactSpace X]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1)) (M := X))] :
    CompactSpace (UnitTangentBundle n X) := by
  have hcov : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      IsCompact (proj (n := n) ⁻¹' closure V) := fun x ↦ by
    obtain ⟨U, hU, hxU, u, hfr, hortho⟩ := exists_orthonormalFrame_at (n := n) x
    have hU_nhds : U ∈ 𝓝ˢ ({x} : Set X) := by
      simpa [nhdsSet_singleton] using hU.mem_nhds hxU
    obtain ⟨V, hVopen, hKV, hVsub⟩ := isCompact_singleton.exists_isOpen_closure_subset hU_nhds
    refine ⟨V, hVopen, hKV (mem_singleton x), ?_⟩
    let Φ := frameSphereTriv hU hfr hortho
    have hK : IsCompact ((closure V) ×ˢ
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) :=
      isClosed_closure.isCompact.prod isCompact_univ
    have hsub : (closure V) ×ˢ Set.univ ⊆ Φ.target := by
      intro p hp; exact ⟨hVsub hp.1, mem_univ _⟩
    have himg : Φ.symm '' ((closure V) ×ˢ Set.univ) = proj ⁻¹' closure V := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp' : p ∈ Φ.target := hsub hp
        have hfst : (Φ (Φ.symm p)).1 = p.1 := congrArg Prod.fst (Φ.right_inv hp')
        rw [frameSphereTriv_fst] at hfst
        exact mem_preimage.mpr (hfst.symm ▸ hp.1)
      · intro hq
        have hqU : q ∈ Φ.source := hVsub hq
        exact ⟨Φ q, ⟨hq, mem_univ _⟩, Φ.left_inv hqU⟩
    rw [← himg]
    exact hK.image_of_continuousOn (Φ.continuousOn_symm.mono hsub)
  choose V hVopen hxV hVcomp using hcov
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVopen fun x _ ↦
    mem_iUnion.mpr ⟨x, hxV x⟩
  refine isCompact_univ_iff.mp ?_
  have huniv : (Set.univ : Set (UnitTangentBundle n X)) =
      ⋃ x ∈ t, proj (n := n) ⁻¹' closure (V x) := by
    ext q
    simp only [mem_univ, mem_iUnion, mem_preimage, true_iff]
    obtain ⟨x, hxt, hqx⟩ := mem_iUnion₂.mp (ht (mem_univ q.proj))
    exact ⟨x, hxt, subset_closure hqx⟩
  rw [huniv]
  exact t.isCompact_biUnion fun x _ ↦ hVcomp x

/-- A chart on `UnitTangentBundle n X` constructed from a smooth orthonormal local frame on `U`,
a base chart `e` of `X`, and a stereographic pole `v` on the unit sphere $S^n$. -/
def unitTangentChart {U : Set X} (hU : IsOpen U)
    {u : Fin (n + 1) → ∀ x : X, TangentSpace (𝓡∂ (n + 1)) x}
    (hfr : IsLocalFrameOn (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ u U)
    (hortho : ∀ x ∈ U, Orthonormal ℝ (u · x))
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace (n + 1)))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    OpenPartialHomeomorph (UnitTangentBundle n X) (EuclideanHalfSpace (2 * n + 1)) :=
  (frameSphereTriv hU hfr hortho) ≫ₕ
    (e.prod (@stereographic' _ _ _ n ⟨finrank_euclideanSpace_fin⟩ v)) ≫ₕ
    (halfSpaceProdHomeomorph n).toOpenPartialHomeomorph

private lemma unitTangentChart_apply_zero {U : Set X} (hU : IsOpen U)
    {u : Fin (n + 1) → ∀ x : X, TangentSpace (𝓡∂ (n + 1)) x}
    (hfr : IsLocalFrameOn (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ u U)
    (hortho : ∀ x ∈ U, Orthonormal ℝ (u · x))
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace (n + 1)))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (q : UnitTangentBundle n X) :
    (unitTangentChart hU hfr hortho e v q).1 0 = (e q.proj).1 0 := by
  simp [unitTangentChart, frameSphereTriv_fst]

section Atlas

variable [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
  (TangentSpace (𝓡∂ (n + 1)) (M := X))]

private lemma contDiffOn_unitTangentChart_transition
    {U₁ U₂ : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {u₁ u₂ : Fin (n + 1) → ∀ x : X, TangentSpace (𝓡∂ (n + 1)) x}
    (hfr₁ : IsLocalFrameOn (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ u₁ U₁)
    (hfr₂ : IsLocalFrameOn (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ u₂ U₂)
    (hortho₁ : ∀ x ∈ U₁, Orthonormal ℝ (u₁ · x))
    (hortho₂ : ∀ x ∈ U₂, Orthonormal ℝ (u₂ · x))
    {e₁ e₂ : OpenPartialHomeomorph X (EuclideanHalfSpace (n + 1))}
    (he₁ : e₁ ∈ atlas (EuclideanHalfSpace (n + 1)) X)
    (he₂ : e₂ ∈ atlas (EuclideanHalfSpace (n + 1)) X)
    (v₁ v₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let c₁ := unitTangentChart hU₁ hfr₁ hortho₁ e₁ v₁
    let c₂ := unitTangentChart hU₂ hfr₂ hortho₂ e₂ v₂
    ContDiffOn ℝ ∞ ((𝓡∂ (2 * n + 1)) ∘ (c₁.symm ≫ₕ c₂) ∘ (𝓡∂ (2 * n + 1)).symm)
      ((𝓡∂ (2 * n + 1)).symm ⁻¹' (c₁.symm ≫ₕ c₂).source ∩ range (𝓡∂ (2 * n + 1))) := by
  intro c₁ c₂
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set S := (𝓡∂ (2 * n + 1)).symm ⁻¹' (c₁.symm ≫ₕ c₂).source ∩ range (𝓡∂ (2 * n + 1))
  let Φ₁ := frameSphereTriv hU₁ hfr₁ hortho₁
  let Φ₂ := frameSphereTriv hU₂ hfr₂ hortho₂
  let σ₁ := stereographic' n v₁
  let σ₂ := stereographic' n v₂
  let split := (halfSpaceProdLinearEquiv n).symm
  let U₁lin : (ℝ ∙ (v₁ : EuclideanSpace ℝ (Fin (n + 1))))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v₁)).repr
  let U₂lin : (ℝ ∙ (v₂ : EuclideanSpace ℝ (Fin (n + 1))))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v₂)).repr
  -- Smooth vector-valued map giving the fiber coordinates of `q(z)` in frame `u₂`.
  let ξfun : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun b ↦ stereoInvFunAux (v₁ : EuclideanSpace ℝ (Fin (n + 1))) (U₁lin.symm b : _)
  let ηfun : EuclideanSpace ℝ (Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z ↦ (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm fun i ↦
      ∑ j : Fin (n + 1),
        ⟪u₂ i ((e₁.extend (𝓡∂ (n + 1))).symm (split z).1),
          u₁ j ((e₁.extend (𝓡∂ (n + 1))).symm (split z).1)⟫ * ξfun (split z).2 j
  have hS_props : ∀ z ∈ S,
      let a := (split z).1
      let b := (split z).2
      a ∈ range (𝓡∂ (n + 1)) ∧
      (𝓡∂ (n + 1)).symm a ∈ e₁.target ∧
      (e₁.extend (𝓡∂ (n + 1))).symm a ∈ U₁ ∩ U₂ ∩ e₁.source ∩ e₂.source ∧
      (e₁.extend (𝓡∂ (n + 1))).symm a = e₁.symm ((𝓡∂ (n + 1)).symm a) ∧
      ((Φ₂ (Φ₁.symm (e₁.symm ((𝓡∂ (n + 1)).symm a), σ₁.symm b))).2 :
        EuclideanSpace ℝ (Fin (n + 1))) = ηfun z ∧
      innerSL ℝ (v₂ : EuclideanSpace ℝ (Fin (n + 1))) (ηfun z) ≠ (1 : ℝ) := by
    intro z hz
    have hz_src : (𝓡∂ (2 * n + 1)).symm z ∈ (c₁.symm ≫ₕ c₂).source := hz.1
    have hz_rng : z ∈ range (𝓡∂ (2 * n + 1)) := hz.2
    have ha_rng : (split z).1 ∈ range (𝓡∂ (n + 1)) :=
      halfSpaceProdLinearEquiv_symm_fst_mem_range hz_rng
    have hp1 : ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)).1 =
        (𝓡∂ (n + 1)).symm (split z).1 :=
      halfSpaceProdHomeomorph_symm_fst_eq hz_rng
    have hp2 : ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)).2 = (split z).2 :=
      halfSpaceProdHomeomorph_symm_snd_eq hz_rng
    have hc1_tgt : (𝓡∂ (2 * n + 1)).symm z ∈ c₁.target := hz_src.1
    have hc2_src : c₁.symm ((𝓡∂ (2 * n + 1)).symm z) ∈ c₂.source := hz_src.2
    have ha_tgt : (𝓡∂ (n + 1)).symm (split z).1 ∈ e₁.target := by
      simpa [c₁, unitTangentChart, hp1] using hc1_tgt.1
    have hx_eq : (e₁.extend (𝓡∂ (n + 1))).symm (split z).1 =
        e₁.symm ((𝓡∂ (n + 1)).symm (split z).1) := rfl
    have hx_e1 : e₁.symm ((𝓡∂ (n + 1)).symm (split z).1) ∈ e₁.source := e₁.map_target ha_tgt
    have hc1_symm_eq : c₁.symm ((𝓡∂ (2 * n + 1)).symm z) =
        Φ₁.symm (e₁.symm ((𝓡∂ (n + 1)).symm (split z).1), σ₁.symm (split z).2) := by
      simp [c₁, unitTangentChart, Φ₁, σ₁, hp1, hp2]
    have hx_U1 : e₁.symm ((𝓡∂ (n + 1)).symm (split z).1) ∈ U₁ := by
      have h2 : (e₁.prod σ₁).symm ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)) ∈
          Φ₁.target := by
        simpa [c₁, unitTangentChart, Φ₁, σ₁] using hc1_tgt.2
      rw [OpenPartialHomeomorph.prod_symm_apply, hp1, frameSphereTriv_target] at h2
      exact h2.1
    have hq_Φ2 : Φ₁.symm (e₁.symm ((𝓡∂ (n + 1)).symm (split z).1), σ₁.symm (split z).2) ∈
        Φ₂.source := by
      rw [← hc1_symm_eq]
      exact hc2_src.1
    have hq_proj :
        (Φ₁.symm (e₁.symm ((𝓡∂ (n + 1)).symm (split z).1), σ₁.symm (split z).2)).proj =
          e₁.symm ((𝓡∂ (n + 1)).symm (split z).1) := by
      have htan := frameSphereTriv_symm_toTangent hU₁ hfr₁ hortho₁
        (p := (e₁.symm ((𝓡∂ (n + 1)).symm (split z).1), σ₁.symm (split z).2)) hx_U1
      exact congrArg TotalSpace.proj htan
    have hx_U2 : e₁.symm ((𝓡∂ (n + 1)).symm (split z).1) ∈ U₂ := by
      rw [frameSphereTriv_source] at hq_Φ2
      change (Φ₁.symm _).proj ∈ U₂ at hq_Φ2
      rwa [hq_proj] at hq_Φ2
    have hq_e2σ2 : Φ₂ (Φ₁.symm (e₁.symm ((𝓡∂ (n + 1)).symm (split z).1), σ₁.symm (split z).2)) ∈
        (e₂.prod σ₂).source := by
      rw [← hc1_symm_eq]
      exact hc2_src.2.1
    have hx_e2 : e₁.symm ((𝓡∂ (n + 1)).symm (split z).1) ∈ e₂.source := by
      have h := hq_e2σ2.1
      rwa [frameSphereTriv_fst, hq_proj] at h
    have hη_eq :
        ((Φ₂ (Φ₁.symm (e₁.symm ((𝓡∂ (n + 1)).symm (split z).1), σ₁.symm (split z).2))).2 :
          EuclideanSpace ℝ (Fin (n + 1))) = ηfun z := by
      ext i
      rw [frameSphereTriv_snd_apply hU₂ hfr₂ hortho₂ (hq_proj.symm ▸ hx_U2) i]
      have htan := frameSphereTriv_symm_toTangent hU₁ hfr₁ hortho₁
        (p := (e₁.symm ((𝓡∂ (n + 1)).symm (split z).1), σ₁.symm (split z).2)) hx_U1
      have hvec := inner_unitTangent_eq_of_eq htan (u₂ i)
      rw [hvec, inner_sum]
      change _ = ∑ j : Fin (n + 1),
        ⟪u₂ i ((e₁.extend (𝓡∂ (n + 1))).symm (split z).1),
          u₁ j ((e₁.extend (𝓡∂ (n + 1))).symm (split z).1)⟫ * ξfun (split z).2 j
      rw [hx_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, mul_comm]
      congr 1
    have hη_ne : innerSL ℝ (v₂ : EuclideanSpace ℝ (Fin (n + 1))) (ηfun z) ≠ (1 : ℝ) := by
      have hmem : (Φ₂ (Φ₁.symm (e₁.symm ((𝓡∂ (n + 1)).symm (split z).1),
          σ₁.symm (split z).2))).2 ∈ σ₂.source := hq_e2σ2.2
      rw [stereographic'_source] at hmem
      intro h1
      apply hmem
      rw [mem_singleton_iff, sphere_ext_iff, real_inner_comm]
      simpa [hη_eq, innerSL_apply_apply] using h1
    exact ⟨ha_rng, ha_tgt, ⟨⟨⟨hx_U1, hx_U2⟩, hx_e1⟩, hx_e2⟩, hx_eq, hη_eq, hη_ne⟩
  -- Smoothness of the base coordinate change.
  have hbase_diff : ContDiffOn ℝ ∞
      (fun z ↦ ((𝓡∂ (n + 1)) ∘ (e₁.symm ≫ₕ e₂) ∘ (𝓡∂ (n + 1)).symm) (split z).1) S := by
    have hcomp := (StructureGroupoid.compatible_of_mem_maximalAtlas
      (G := contDiffGroupoid ∞ (𝓡∂ (n + 1)))
      (IsManifold.subset_maximalAtlas he₁) (IsManifold.subset_maximalAtlas he₂)).1
    refine hcomp.comp
      ((ContinuousLinearMap.fst ℝ _ _).comp split.toContinuousLinearMap).contDiff.contDiffOn ?_
    intro z hz
    obtain ⟨ha_rng, ha_tgt, ⟨⟨_, _⟩, hx_e2⟩, _, _, _⟩ := hS_props z hz
    refine ⟨?_, ha_rng⟩
    exact ⟨ha_tgt, hx_e2⟩
  -- Smoothness of `ηfun` on `S`.
  have hη_diff : ContDiffOn ℝ ∞ ηfun S := by
    have hξ : ContDiff ℝ ∞ ξfun :=
      (contDiff_stereoInvFunAux (m := ∞) (v := (v₁ : EuclideanSpace ℝ (Fin (n + 1))))).comp
        ((ℝ ∙ (v₁ : EuclideanSpace ℝ (Fin (n + 1))))ᗮ.subtypeL.contDiff.comp U₁lin.symm.contDiff)
    have he1_symm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1)) ∞
        (e₁.extend (𝓡∂ (n + 1))).symm ((𝓡∂ (n + 1)) '' e₁.target) :=
      contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas he₁)
    have hcoord_diff : ∀ i j : Fin (n + 1), ContDiffOn ℝ ∞
        (fun z ↦ ⟪u₂ i ((e₁.extend (𝓡∂ (n + 1))).symm (split z).1),
          u₁ j ((e₁.extend (𝓡∂ (n + 1))).symm (split z).1)⟫) S := by
      intro i j
      have hinner : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun x ↦ ⟪u₂ i x, u₁ j x⟫) (U₁ ∩ U₂) :=
        ((hfr₂.contMDiffOn i).mono inter_subset_right).inner_bundle
          ((hfr₁.contMDiffOn j).mono inter_subset_left)
      have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) (𝓡∂ (n + 1)) ∞
          (fun z ↦ (e₁.extend (𝓡∂ (n + 1))).symm (split z).1) S := by
        refine he1_symm.comp
          (((ContinuousLinearMap.fst ℝ _ _).comp
            split.toContinuousLinearMap).contDiff.contMDiff.contMDiffOn) ?_
        intro z hz
        obtain ⟨ha_rng, ha_tgt, _, _, _, _⟩ := hS_props z hz
        refine ⟨(𝓡∂ (n + 1)).symm (split z).1, ha_tgt, (𝓡∂ (n + 1)).right_inv ha_rng⟩
      exact (hinner.comp h1 fun z hz ↦ (hS_props z hz).2.2.1.1.1).contDiffOn
    have hpi : ContDiffOn ℝ ∞ (fun z (i : Fin (n + 1)) ↦
        ∑ j : Fin (n + 1),
          ⟪u₂ i ((e₁.extend (𝓡∂ (n + 1))).symm (split z).1),
            u₁ j ((e₁.extend (𝓡∂ (n + 1))).symm (split z).1)⟫ * ξfun (split z).2 j) S := by
      rw [contDiffOn_pi]
      intro i
      refine ContDiffOn.sum fun j _ ↦ (hcoord_diff i j).mul ?_
      exact ((EuclideanSpace.proj j).contDiff.comp
        (hξ.comp ((ContinuousLinearMap.snd ℝ _ _).comp
          split.toContinuousLinearMap).contDiff)).contDiffOn
    exact (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn hpi
  -- Smoothness of the stereographic transition on `S`.
  have hstereo_diff : ContDiffOn ℝ ∞
      (fun z ↦ U₂lin (stereoToFun (v₂ : EuclideanSpace ℝ (Fin (n + 1))) (ηfun z))) S := by
    have hst : ContDiffOn ℝ ∞ (fun w ↦ U₂lin (stereoToFun (v₂ : EuclideanSpace ℝ (Fin (n + 1))) w))
        {w | innerSL ℝ (v₂ : EuclideanSpace ℝ (Fin (n + 1))) w ≠ (1 : ℝ)} :=
      U₂lin.contDiff.comp_contDiffOn (contDiffOn_stereoToFun (n := ∞))
    exact hst.comp hη_diff fun z hz ↦ (hS_props z hz).2.2.2.2.2
  -- Combine both components via `halfSpaceProdLinearEquiv n` and identify with the transition map.
  have hcomb : ContDiffOn ℝ ∞
      (fun z ↦ halfSpaceProdLinearEquiv n
        (((𝓡∂ (n + 1)) ∘ (e₁.symm ≫ₕ e₂) ∘ (𝓡∂ (n + 1)).symm) (split z).1,
          U₂lin (stereoToFun (v₂ : EuclideanSpace ℝ (Fin (n + 1))) (ηfun z)))) S :=
    (halfSpaceProdLinearEquiv n).contDiff.comp_contDiffOn (hbase_diff.prodMk hstereo_diff)
  refine hcomb.congr fun z hz ↦ ?_
  obtain ⟨_, _, _, _, hη_eq, _⟩ := hS_props z hz
  have hp1 : ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)).1 =
      (𝓡∂ (n + 1)).symm (split z).1 :=
    halfSpaceProdHomeomorph_symm_fst_eq hz.2
  have hp2 : ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)).2 = (split z).2 :=
    halfSpaceProdHomeomorph_symm_snd_eq hz.2
  have hx_U1 : e₁.symm ((𝓡∂ (n + 1)).symm (split z).1) ∈ U₁ := (hS_props z hz).2.2.1.1.1.1
  have hq_proj :
      (Φ₁.symm (e₁.symm ((𝓡∂ (n + 1)).symm (split z).1), σ₁.symm (split z).2)).proj =
        e₁.symm ((𝓡∂ (n + 1)).symm (split z).1) :=
    congrArg TotalSpace.proj (frameSphereTriv_symm_toTangent hU₁ hfr₁ hortho₁ hx_U1)
  change (𝓡∂ (2 * n + 1)) (c₂ (c₁.symm ((𝓡∂ (2 * n + 1)).symm z))) = _
  simp only [c₁, c₂, unitTangentChart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
    Homeomorph.toOpenPartialHomeomorph_symm_apply, OpenPartialHomeomorph.prod_apply,
    OpenPartialHomeomorph.prod_symm_apply, modelWithCorners_halfSpaceProdHomeomorph]
  rw [hp1, hp2]
  congr 1
  apply Prod.ext
  · change (𝓡∂ (n + 1)) (e₂ (Φ₂ (Φ₁.symm (e₁.symm ((𝓡∂ (n + 1)).symm (split z).1),
        σ₁.symm (split z).2))).1) = _
    rw [frameSphereTriv_fst, hq_proj]
    rfl
  · change σ₂ (Φ₂ (Φ₁.symm (e₁.symm ((𝓡∂ (n + 1)).symm (split z).1),
        σ₁.symm (split z).2))).2 = _
    simpa [σ₂, stereographic', stereographic, U₂lin] using congrArg
      (fun w ↦ U₂lin (stereoToFun (v₂ : EuclideanSpace ℝ (Fin (n + 1))) w)) hη_eq

instance : ChartedSpace (EuclideanHalfSpace (2 * n + 1)) (UnitTangentBundle n X) where
  atlas :=
    {c | ∃ (U : Set X) (hU : IsOpen U)
      (u : Fin (n + 1) → ∀ x : X, TangentSpace (𝓡∂ (n + 1)) x)
      (hfr : IsLocalFrameOn (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) ∞ u U)
      (hortho : ∀ x ∈ U, Orthonormal ℝ (u · x))
      (e : OpenPartialHomeomorph X (EuclideanHalfSpace (n + 1))),
      e ∈ atlas (EuclideanHalfSpace (n + 1)) X ∧
      ∃ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        c = unitTangentChart hU hfr hortho e v}
  chartAt q :=
    let h := exists_orthonormalFrame_at (n := n) q.proj
    let U := Classical.choose h
    let h1 := Classical.choose_spec h
    let hU : IsOpen U := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let _ : q.proj ∈ U := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let u := Classical.choose h3
    let h4 := Classical.choose_spec h3
    let w := (frameSphereTriv hU h4.1 h4.2 q).2
    unitTangentChart hU h4.1 h4.2 (chartAt (EuclideanHalfSpace (n + 1)) q.proj) (-w)
  mem_chart_source q := by
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let h := exists_orthonormalFrame_at (n := n) q.proj
    let U := Classical.choose h
    let h1 := Classical.choose_spec h
    let hU : IsOpen U := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let hqU : q.proj ∈ U := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let u := Classical.choose h3
    let h4 := Classical.choose_spec h3
    let w := (frameSphereTriv hU h4.1 h4.2 q).2
    change q ∈ (unitTangentChart hU h4.1 h4.2
      (chartAt (EuclideanHalfSpace (n + 1)) q.proj) (-w)).source
    refine ⟨hqU, ⟨?_, ?_⟩, mem_univ _⟩
    · change (frameSphereTriv hU h4.1 h4.2 q).1 ∈
        (chartAt (EuclideanHalfSpace (n + 1)) q.proj).source
      rw [frameSphereTriv_fst]
      exact mem_chart_source (EuclideanHalfSpace (n + 1)) q.proj
    · change w ∈ (stereographic' n (-w)).source
      rw [stereographic'_source]
      simpa using ne_neg_of_mem_unit_sphere ℝ w
  chart_mem_atlas q := by
    let h := exists_orthonormalFrame_at (n := n) q.proj
    let U := Classical.choose h
    let h1 := Classical.choose_spec h
    let hU : IsOpen U := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let _ : q.proj ∈ U := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let u := Classical.choose h3
    let h4 := Classical.choose_spec h3
    let w := (frameSphereTriv hU h4.1 h4.2 q).2
    exact ⟨U, hU, u, h4.1, h4.2, chartAt (EuclideanHalfSpace (n + 1)) q.proj,
      chart_mem_atlas _ _, -w, rfl⟩

instance : IsManifold (𝓡∂ (2 * n + 1)) ∞ (UnitTangentBundle n X) :=
  isManifold_of_contDiffOn (𝓡∂ (2 * n + 1)) ∞ (UnitTangentBundle n X) fun _ _ hc₁ hc₂ ↦ by
    rcases hc₁ with ⟨U₁, hU₁, u₁, hfr₁, hortho₁, e₁, he₁, v₁, rfl⟩
    rcases hc₂ with ⟨U₂, hU₂, u₂, hfr₂, hortho₂, e₂, he₂, v₂, rfl⟩
    exact contDiffOn_unitTangentChart_transition hU₁ hU₂ hfr₁ hfr₂ hortho₁ hortho₂ he₁ he₂ v₁ v₂

/-! ### Section 4: Smooth Projection, Boundary Correspondence, and Interior Density -/

lemma contMDiff_proj :
    ContMDiff (𝓡∂ (2 * n + 1)) (𝓡∂ (n + 1)) ∞ (proj (n := n) (X := X)) := by
  intro q
  rw [contMDiffAt_iff]
  refine ⟨continuous_proj.continuousAt, ?_⟩
  let h := exists_orthonormalFrame_at (n := n) q.proj
  let U := Classical.choose h
  let h1 := Classical.choose_spec h
  let hU : IsOpen U := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let hqU : q.proj ∈ U := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let u := Classical.choose h3
  let h4 := Classical.choose_spec h3
  let w := (frameSphereTriv hU h4.1 h4.2 q).2
  let e := chartAt (EuclideanHalfSpace (n + 1)) q.proj
  let c := unitTangentChart hU h4.1 h4.2 e (-w)
  let L : EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (halfSpaceProdLinearEquiv n).symm.toContinuousLinearMap
  refine (L.contDiff.contDiffWithinAt (s := range (𝓡∂ (2 * n + 1)))).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (2 * n + 1)) q] with z hz
    have hz_rng : z ∈ range (𝓡∂ (2 * n + 1)) :=
      (extChartAt_target_subset_range (I := 𝓡∂ (2 * n + 1)) q) hz
    have hz_tgt : (𝓡∂ (2 * n + 1)).symm z ∈ c.target := by
      have hmem := (extChartAt_target (I := 𝓡∂ (2 * n + 1)) q) ▸ hz
      exact hmem.1
    have hp1 : ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)).1 =
        (𝓡∂ (n + 1)).symm ((halfSpaceProdLinearEquiv n).symm z).1 :=
      halfSpaceProdHomeomorph_symm_fst_eq hz_rng
    have ha_tgt : (𝓡∂ (n + 1)).symm ((halfSpaceProdLinearEquiv n).symm z).1 ∈ e.target := by
      simpa [c, unitTangentChart, hp1] using hz_tgt.1
    have hx_U : e.symm ((𝓡∂ (n + 1)).symm ((halfSpaceProdLinearEquiv n).symm z).1) ∈ U := by
      have h2 : (e.prod (@stereographic' _ _ _ n ⟨finrank_euclideanSpace_fin⟩ (-w))).symm
          ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)) ∈
          (frameSphereTriv hU h4.1 h4.2).target := by
        simpa [c, unitTangentChart] using hz_tgt.2
      rw [OpenPartialHomeomorph.prod_symm_apply, hp1, frameSphereTriv_target] at h2
      exact h2.1
    have hc_symm_proj : (c.symm ((𝓡∂ (2 * n + 1)).symm z)).proj =
        e.symm ((𝓡∂ (n + 1)).symm ((halfSpaceProdLinearEquiv n).symm z).1) := by
      simp only [c, unitTangentChart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply,
        OpenPartialHomeomorph.prod_symm_apply, hp1]
      exact congrArg TotalSpace.proj (frameSphereTriv_symm_toTangent hU h4.1 h4.2
        (p := (e.symm ((𝓡∂ (n + 1)).symm ((halfSpaceProdLinearEquiv n).symm z).1),
          (@stereographic' _ _ _ n ⟨finrank_euclideanSpace_fin⟩ (-w)).symm
            ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)).2)) hx_U)
    change (extChartAt (𝓡∂ (n + 1)) q.proj) (proj (c.symm ((𝓡∂ (2 * n + 1)).symm z))) = L z
    change (𝓡∂ (n + 1)) (e (c.symm ((𝓡∂ (2 * n + 1)).symm z)).proj) = L z
    rw [hc_symm_proj, e.right_inv ha_tgt,
      (𝓡∂ (n + 1)).right_inv (halfSpaceProdLinearEquiv_symm_fst_mem_range hz_rng)]
    rfl
  · change (extChartAt (𝓡∂ (n + 1)) q.proj) (proj ((extChartAt (𝓡∂ (2 * n + 1)) q).symm
        (extChartAt (𝓡∂ (2 * n + 1)) q q))) = L (extChartAt (𝓡∂ (2 * n + 1)) q q)
    rw [(extChartAt (𝓡∂ (2 * n + 1)) q).left_inv (mem_extChartAt_source _)]
    change (𝓡∂ (n + 1)) (e q.proj) = L ((𝓡∂ (2 * n + 1)) (c q))
    simp only [c, unitTangentChart, OpenPartialHomeomorph.trans_apply,
      Homeomorph.toOpenPartialHomeomorph_apply, OpenPartialHomeomorph.prod_apply,
      frameSphereTriv_fst, modelWithCorners_halfSpaceProdHomeomorph, L,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl

/-- Smooth bundle projection $\pi : S(TX) \to X$. -/
@[expose] def baseProj : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓡∂ (n + 1), X⟯ :=
  ⟨proj, contMDiff_proj⟩

@[simp] lemma baseProj_apply (q : UnitTangentBundle n X) : baseProj q = q.proj := rfl

lemma baseProj_surjective : Function.Surjective (baseProj (n := n) (X := X)) :=
  proj_surjective

lemma isBoundaryPoint_baseProj_iff (q : UnitTangentBundle n X) :
    (𝓡∂ (n + 1)).IsBoundaryPoint (baseProj q) ↔ (𝓡∂ (2 * n + 1)).IsBoundaryPoint q := by
  have h1 : (𝓡∂ (n + 1)).IsBoundaryPoint q.proj ↔
      (chartAt (EuclideanHalfSpace (n + 1)) q.proj q.proj).1 0 = 0 :=
    TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (mem_chart_source _ _)
  have h2 : (𝓡∂ (2 * n + 1)).IsBoundaryPoint q ↔
      (chartAt (EuclideanHalfSpace (2 * n + 1)) q q).1 0 = 0 :=
    TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (mem_chart_source _ _)
  rw [baseProj_apply, h1, h2]
  have h0 : (chartAt (EuclideanHalfSpace (2 * n + 1)) q q).1 0 =
      (chartAt (EuclideanHalfSpace (n + 1)) q.proj q.proj).1 0 :=
    unitTangentChart_apply_zero _ _ _ _ _ q
  rw [h0]

lemma dense_baseProj_preimage_interior :
    Dense (baseProj (n := n) (X := X) ⁻¹' ((𝓡∂ (n + 1)).boundary X)ᶜ) := by
  have hpre : baseProj (n := n) (X := X) ⁻¹' ((𝓡∂ (n + 1)).boundary X)ᶜ =
      ((𝓡∂ (2 * n + 1)).boundary (UnitTangentBundle n X))ᶜ := by
    ext q
    simpa [ModelWithCorners.boundary] using
      not_congr (isBoundaryPoint_baseProj_iff (n := n) (X := X) q)
  rw [hpre]
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin (2 * n + 1))) := borel _
  have _ : BorelSpace (EuclideanSpace ℝ (Fin (2 * n + 1))) := ⟨rfl⟩
  exact (TauCeti.isNullSet_boundary (I := 𝓡∂ (2 * n + 1))
    (M := UnitTangentBundle n X)).dense_compl

/-! ### Section 5: Smooth Inclusion, Radial Normalization, and Homogeneous Extensions -/

lemma contMDiff_toTangent :
    ContMDiff (𝓡∂ (2 * n + 1)) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) ∞
      (toTangent (n := n) (X := X)) := by
  intro q
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let h := exists_orthonormalFrame_at (n := n) q.proj
  let U := Classical.choose h
  let h1 := Classical.choose_spec h
  let hU : IsOpen U := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let hqU : q.proj ∈ U := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let u := Classical.choose h3
  let h4 := Classical.choose_spec h3
  let triv := h4.1.trivialization hU (StdBasis n).toBasis
  have hbase : ∀ {x : X}, x ∈ U → x ∈ triv.baseSet := fun hx ↦ by
    rwa [IsLocalFrameOn.baseSet_trivialization]
  have hmem_max : triv.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear X (EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1)) ∞).maximalAtlas
        (TangentBundle (𝓡∂ (n + 1)) X) :=
    h4.1.trivialization_mem_maximalAtlas hU (StdBasis n).toBasis
  have htriv_iff :=
    Trivialization.contMDiffAt_iff_of_mem_maximalAtlas (IB := 𝓡∂ (n + 1)) (IM := 𝓡∂ (2 * n + 1))
      (n := ∞) (f := toTangent (n := n) (X := X)) (x₀ := q) hmem_max
      (triv.mem_source.mpr (hbase hqU))
  rw [htriv_iff]
  refine ⟨contMDiff_proj q, ?_⟩
  let w := (frameSphereTriv hU h4.1 h4.2 q).2
  let v₀ : EuclideanSpace ℝ (Fin (n + 1)) :=
    (-w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).1
  let e := chartAt (EuclideanHalfSpace (n + 1)) q.proj
  let c := unitTangentChart hU h4.1 h4.2 e (-w)
  let Ulin : (ℝ ∙ v₀)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere (-w))).repr
  let g : EuclideanSpace ℝ (Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z ↦ stereoInvFunAux v₀ (Ulin.symm ((halfSpaceProdLinearEquiv n).symm z).2 : _)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_stereoInvFunAux (m := ∞)).comp
      ((ℝ ∙ v₀)ᗮ.subtypeL.contDiff.comp (Ulin.symm.contDiff.comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          (halfSpaceProdLinearEquiv n).symm.toContinuousLinearMap).contDiff))
  rw [contMDiffAt_iff_source]
  refine (hg.contDiffWithinAt (s := range (𝓡∂ (2 * n + 1)))).contMDiffWithinAt
    |>.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (2 * n + 1)) q] with z hz
    have hz_rng : z ∈ range (𝓡∂ (2 * n + 1)) :=
      (extChartAt_target_subset_range (I := 𝓡∂ (2 * n + 1)) q) hz
    have hz_tgt : (𝓡∂ (2 * n + 1)).symm z ∈ c.target :=
      ((extChartAt_target (I := 𝓡∂ (2 * n + 1)) q) ▸ hz).1
    have hp1 : ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)).1 =
        (𝓡∂ (n + 1)).symm ((halfSpaceProdLinearEquiv n).symm z).1 :=
      halfSpaceProdHomeomorph_symm_fst_eq hz_rng
    have hp2 : ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)).2 =
        ((halfSpaceProdLinearEquiv n).symm z).2 :=
      halfSpaceProdHomeomorph_symm_snd_eq hz_rng
    have hx_U : e.symm ((𝓡∂ (n + 1)).symm ((halfSpaceProdLinearEquiv n).symm z).1) ∈ U := by
      have h2 : (e.prod (stereographic' n (-w))).symm
          ((halfSpaceProdHomeomorph n).symm ((𝓡∂ (2 * n + 1)).symm z)) ∈
          (frameSphereTriv hU h4.1 h4.2).target := by
        simpa [c, unitTangentChart] using hz_tgt.2
      rw [OpenPartialHomeomorph.prod_symm_apply, hp1, frameSphereTriv_target] at h2
      exact h2.1
    have hq_eq : (c.extend (𝓡∂ (2 * n + 1))).symm z =
        (frameSphereTriv hU h4.1 h4.2).symm
          (e.symm ((𝓡∂ (n + 1)).symm ((halfSpaceProdLinearEquiv n).symm z).1),
           (stereographic' n (-w)).symm ((halfSpaceProdLinearEquiv n).symm z).2) := by
      simp [c, unitTangentChart, hp1, hp2]
    change (triv ((c.extend (𝓡∂ (2 * n + 1))).symm z).toTangent).2 = g z
    rw [hq_eq]
    have htan := frameSphereTriv_symm_toTangent hU h4.1 h4.2 (p := (
      e.symm ((𝓡∂ (n + 1)).symm ((halfSpaceProdLinearEquiv n).symm z).1),
      (stereographic' n (-w)).symm ((halfSpaceProdLinearEquiv n).symm z).2)) hx_U
    rw [htan]
    have hs : triv.symm (e.symm ((𝓡∂ (n + 1)).symm ((halfSpaceProdLinearEquiv n).symm z).1))
        ((stereographic' n (-w)).symm ((halfSpaceProdLinearEquiv n).symm z).2 :
          EuclideanSpace ℝ (Fin (n + 1))) =
        ∑ j : Fin (n + 1), ((stereographic' n (-w)).symm
          ((halfSpaceProdLinearEquiv n).symm z).2 : EuclideanSpace ℝ (Fin (n + 1))) j •
          u j (e.symm ((𝓡∂ (n + 1)).symm ((halfSpaceProdLinearEquiv n).symm z).1)) := by
      simpa [triv, StdBasis] using h4.1.trivialization_symm_apply hU (StdBasis n).toBasis hx_U
        ((stereographic' n (-w)).symm ((halfSpaceProdLinearEquiv n).symm z).2 :
          EuclideanSpace ℝ (Fin (n + 1)))
    have ha := triv.apply_mk_symm (hbase hx_U) ((stereographic' n (-w)).symm
      ((halfSpaceProdLinearEquiv n).symm z).2 : EuclideanSpace ℝ (Fin (n + 1)))
    rw [← hs]
    exact congrArg Prod.snd ha
  · change (triv ((extChartAt (𝓡∂ (2 * n + 1)) q).symm
        (extChartAt (𝓡∂ (2 * n + 1)) q q)).toTangent).2 =
      g (extChartAt (𝓡∂ (2 * n + 1)) q q)
    rw [(extChartAt (𝓡∂ (2 * n + 1)) q).left_inv (mem_extChartAt_source _)]
    have h1 : ((halfSpaceProdLinearEquiv n).symm (extChartAt (𝓡∂ (2 * n + 1)) q q)).2 =
        stereographic' n (-w) w := by
      change ((halfSpaceProdLinearEquiv n).symm ((𝓡∂ (2 * n + 1)) (c q))).2 = _
      simp [c, unitTangentChart, w, frameSphereTriv_fst]
    change (triv q.toTangent).2 =
      stereoInvFunAux v₀ (Ulin.symm ((halfSpaceProdLinearEquiv n).symm
        (extChartAt (𝓡∂ (2 * n + 1)) q q)).2 : _)
    rw [h1]
    change (triv q.toTangent).2 =
      ((stereographic' n (-w)).symm (stereographic' n (-w) w) : EuclideanSpace ℝ (Fin (n + 1)))
    have hw_src : w ∈ (stereographic' n (-w)).source := by
      rw [stereographic'_source]
      simpa using ne_neg_of_mem_unit_sphere ℝ w
    rw [(stereographic' n (-w)).left_inv hw_src]
    exact (frameSphereTriv_snd_eq hU h4.1 h4.2 hqU).symm

lemma contMDiffOn_normalizeTangent :
    ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (𝓡∂ (2 * n + 1)) ∞
      (normalizeTangent (n := n) (X := X))
      {p : TangentBundle (𝓡∂ (n + 1)) X | p.2 ≠ 0} := by
  intro p₀ hp₀
  have hinner_all : ContMDiff ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) 𝓘(ℝ) ∞
      (fun p : TangentBundle (𝓡∂ (n + 1)) X ↦ ⟪p.2, p.2⟫) :=
    (contMDiff_id (I := (𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))).inner_bundle
      contMDiff_id
  have hopen : IsOpen {p : TangentBundle (𝓡∂ (n + 1)) X | p.2 ≠ 0} := by
    have heq : {p : TangentBundle (𝓡∂ (n + 1)) X | p.2 ≠ 0} =
        (fun p : TangentBundle (𝓡∂ (n + 1)) X ↦ ⟪p.2, p.2⟫) ⁻¹' {0}ᶜ := by
      ext p
      simp
    rw [heq]
    exact isOpen_compl_singleton.preimage hinner_all.continuous
  refine ContMDiffAt.contMDiffWithinAt ?_
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨U, hU, hx₀, u, hfr, hortho⟩ := exists_orthonormalFrame_at (n := n) p₀.1
  let triv := hfr.trivialization hU (StdBasis n).toBasis
  have hbase : ∀ {x : X}, x ∈ U → x ∈ triv.baseSet := fun hx ↦ by
    rwa [IsLocalFrameOn.baseSet_trivialization]
  have hmem_max : triv.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear X (EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1)) ∞).maximalAtlas
        (TangentBundle (𝓡∂ (n + 1)) X) :=
    hfr.trivialization_mem_maximalAtlas hU (StdBasis n).toBasis
  have htriv_snd : ContMDiffAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (fun p : TangentBundle (𝓡∂ (n + 1)) X ↦ (triv p).2) p₀ :=
    ((Trivialization.contMDiffAt_iff_of_mem_maximalAtlas (IB := 𝓡∂ (n + 1))
      (IM := (𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (n := ∞)
      (f := id) (x₀ := p₀) hmem_max (triv.mem_source.mpr (hbase hx₀))).mp contMDiffAt_id).2
  let q₀ := normalizeTangent p₀
  let Φ := frameSphereTriv hU hfr hortho
  let w₀ := (Φ q₀).2
  let v₀ : EuclideanSpace ℝ (Fin (n + 1)) :=
    (-w₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).1
  let e := chartAt (EuclideanHalfSpace (n + 1)) p₀.1
  let c := unitTangentChart hU hfr hortho e (-w₀)
  have hc_mem : c ∈ IsManifold.maximalAtlas (𝓡∂ (2 * n + 1)) ∞ (UnitTangentBundle n X) :=
    IsManifold.subset_maximalAtlas ⟨U, hU, u, hfr, hortho, e, chart_mem_atlas _ _, -w₀, rfl⟩
  let Ulin : (ℝ ∙ v₀)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere (-w₀))).repr
  let rad : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun w ↦ ‖w‖⁻¹ • w
  have hw₀_val : (triv p₀).2 ≠ 0 := by
    intro hzero
    have hv := triv.symm_apply_apply_mk (hbase hx₀) p₀.2
    rw [hzero] at hv
    have hs : triv.symm p₀.1 0 = 0 := by
      simpa [StdBasis] using hfr.trivialization_symm_apply hU (StdBasis n).toBasis hx₀ 0
    exact hp₀ (hs ▸ hv).symm
  have hrad_at : ContDiffAt ℝ ∞ rad (triv p₀).2 :=
    (((contDiffAt_id : ContDiffAt ℝ ∞ id (triv p₀).2).norm ℝ hw₀_val).inv
      (norm_ne_zero_iff.mpr hw₀_val)).smul contDiffAt_id
  have hnorm_on : ∀ {p : TangentBundle (𝓡∂ (n + 1)) X}, p.1 ∈ U → ‖(triv p).2‖ = ‖p.2‖ := by
    intro p hpU
    have hs := hfr.trivialization_symm_apply hU (StdBasis n).toBasis hpU (triv p).2
    have hv := triv.symm_apply_apply_mk (hbase hpU) p.2
    rw [← hv, hs]
    simpa [StdBasis] using (norm_sum_smul_orthonormal (hortho p.1 hpU) (triv p).2).symm
  have hq_triv_on : ∀ {p : TangentBundle (𝓡∂ (n + 1)) X}, p.2 ≠ 0 → p.1 ∈ U →
      ((Φ (normalizeTangent p)).2 : EuclideanSpace ℝ (Fin (n + 1))) = rad (triv p).2 := by
    intro p hp hpU
    have htriv_eq : (triv (normalizeTangent p).toTangent).2 = rad (triv p).2 := by
      rw [normalizeTangent_toTangent_of_ne hp,
        ← triv.continuousLinearMapAt_apply_of_mem (R := ℝ) (hbase hpU), map_smul,
        triv.continuousLinearMapAt_apply_of_mem (R := ℝ) (hbase hpU)]
      simp [rad, hnorm_on hpU]
    rw [frameSphereTriv_snd_eq hU hfr hortho (by simpa using hpU), htriv_eq]
  have hv₀_ne : innerSL ℝ v₀ (rad (triv p₀).2) ≠ (1 : ℝ) := by
    rw [← hq_triv_on hp₀ hx₀]
    change inner ℝ (-(w₀ : EuclideanSpace ℝ (Fin (n + 1))))
      (w₀ : EuclideanSpace ℝ (Fin (n + 1))) ≠ 1
    rw [inner_neg_left, real_inner_self_eq_norm_sq,
      show ‖(w₀ : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 from by
        have h2 := w₀.2
        simp only [Metric.mem_sphere, dist_zero_right] at h2
        exact h2]
    norm_num
  have hstereo_at : ContDiffAt ℝ ∞ (fun w ↦ Ulin (stereoToFun v₀ w)) (rad (triv p₀).2) := by
    refine (Ulin.contDiff.comp_contDiffOn (contDiffOn_stereoToFun (n := ∞))).contDiffAt ?_
    exact (isOpen_ne_fun (innerSL ℝ v₀).continuous continuous_const).mem_nhds hv₀_ne
  have hbase_at : ContMDiffAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (fun p : TangentBundle (𝓡∂ (n + 1)) X ↦ extChartAt (𝓡∂ (n + 1)) p₀.1 p.1) p₀ :=
    (contMDiffAt_extChartAt (I := 𝓡∂ (n + 1)) (x := p₀.1)).comp p₀
      (contMDiffAt_proj (TangentSpace (𝓡∂ (n + 1)) (M := X)))
  have hfib_at : ContMDiffAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun p : TangentBundle (𝓡∂ (n + 1)) X ↦ Ulin (stereoToFun v₀ (rad (triv p).2))) p₀ :=
    ContMDiffAt.comp (g := (fun w ↦ Ulin (stereoToFun v₀ w)) ∘ rad)
      (f := fun p : TangentBundle (𝓡∂ (n + 1)) X ↦ (triv p).2) p₀
      (hstereo_at.comp (triv p₀).2 hrad_at).contMDiffAt htriv_snd
  let comp_fn : TangentBundle (𝓡∂ (n + 1)) X → EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    fun p ↦ halfSpaceProdLinearEquiv n
      (extChartAt (𝓡∂ (n + 1)) p₀.1 p.1, Ulin (stereoToFun v₀ (rad (triv p).2)))
  have hcomp_at : ContMDiffAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) ∞ comp_fn p₀ :=
    (halfSpaceProdLinearEquiv n).contDiff.contMDiff.contMDiffAt.comp p₀
      (hbase_at.prodMk_space hfib_at)
  let N : Set (TangentBundle (𝓡∂ (n + 1)) X) :=
    {p | p.2 ≠ 0 ∧ p.1 ∈ U ∧ p.1 ∈ e.source ∧ innerSL ℝ v₀ (rad (triv p).2) ≠ (1 : ℝ)}
  have hN_mem : N ∈ 𝓝 p₀ := by
    have h1 : {p : TangentBundle (𝓡∂ (n + 1)) X | p.2 ≠ 0} ∈ 𝓝 p₀ := hopen.mem_nhds hp₀
    have h2 : {p : TangentBundle (𝓡∂ (n + 1)) X | p.1 ∈ U} ∈ 𝓝 p₀ :=
      (FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds (hU.mem_nhds hx₀)
    have h3 : {p : TangentBundle (𝓡∂ (n + 1)) X | p.1 ∈ e.source} ∈ 𝓝 p₀ :=
      (FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (mem_chart_source _ _))
    have h4 : {p : TangentBundle (𝓡∂ (n + 1)) X |
        innerSL ℝ v₀ (rad (triv p).2) ≠ (1 : ℝ)} ∈ 𝓝 p₀ :=
      (ContinuousAt.comp (g := rad) (f := fun p : TangentBundle (𝓡∂ (n + 1)) X ↦ (triv p).2)
        hrad_at.continuousAt htriv_snd.continuousAt).preimage_mem_nhds
        ((isOpen_ne_fun (innerSL ℝ v₀).continuous continuous_const).mem_nhds hv₀_ne)
    exact Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 h4))
  have hN_props : ∀ p ∈ N, normalizeTangent p ∈ c.source ∧
      (c.extend (𝓡∂ (2 * n + 1))) (normalizeTangent p) = comp_fn p := by
    intro p ⟨hp, hpU, hpe, hpne⟩
    have hq_triv := hq_triv_on hp hpU
    have hsrc : normalizeTangent p ∈ c.source := by
      refine ⟨by simpa [frameSphereTriv_source] using hpU, ⟨?_, ?_⟩, mem_univ _⟩
      · change (Φ (normalizeTangent p)).1 ∈ e.source
        rw [frameSphereTriv_fst, normalizeTangent_proj]
        exact hpe
      · change (Φ (normalizeTangent p)).2 ∈ (stereographic' n (-w₀)).source
        rw [stereographic'_source]
        intro hmem
        rw [mem_singleton_iff] at hmem
        apply hpne
        rw [← hq_triv, hmem]
        change inner ℝ v₀ v₀ = 1
        rw [real_inner_self_eq_norm_sq, show ‖v₀‖ = 1 from by
          have h2 := (-w₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).2
          simp only [Metric.mem_sphere, dist_zero_right] at h2
          exact h2]
        norm_num
    refine ⟨hsrc, ?_⟩
    change (𝓡∂ (2 * n + 1)) (c (normalizeTangent p)) = comp_fn p
    simp only [c, unitTangentChart, OpenPartialHomeomorph.trans_apply,
      Homeomorph.toOpenPartialHomeomorph_apply, OpenPartialHomeomorph.prod_apply,
      frameSphereTriv_fst, normalizeTangent_proj, modelWithCorners_halfSpaceProdHomeomorph, comp_fn]
    congr 1
    apply Prod.ext
    · rfl
    · change Ulin (stereoToFun v₀ ((Φ (normalizeTangent p)).2 : EuclideanSpace ℝ (Fin (n + 1)))) = _
      rw [hq_triv]
  have hmaps : MapsTo comp_fn N ((𝓡∂ (2 * n + 1)) '' c.target) := by
    intro p hpN
    obtain ⟨hsrc, heq⟩ := hN_props p hpN
    exact ⟨c (normalizeTangent p), c.map_source hsrc, heq⟩
  have hp₀_N : p₀ ∈ N := ⟨hp₀, hx₀, mem_chart_source _ _, hv₀_ne⟩
  have hcomp_symm : ContMDiffWithinAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
      (𝓡∂ (2 * n + 1)) ∞ ((c.extend (𝓡∂ (2 * n + 1))).symm ∘ comp_fn) N p₀ :=
    (contMDiffOn_extend_symm hc_mem (comp_fn p₀) (hmaps hp₀_N)).comp p₀
      hcomp_at.contMDiffWithinAt hmaps
  have hnorm_within : ContMDiffWithinAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
      (𝓡∂ (2 * n + 1)) ∞ (normalizeTangent (n := n) (X := X)) N p₀ := by
    refine hcomp_symm.congr (fun p hpN ↦ ?_) ?_
    · obtain ⟨hsrc, heq⟩ := hN_props p hpN
      simp only [Function.comp_apply, ← heq]
      exact ((c.extend (𝓡∂ (2 * n + 1))).left_inv
        (by simpa [OpenPartialHomeomorph.extend_source] using hsrc)).symm
    · obtain ⟨hsrc, heq⟩ := hN_props p₀ hp₀_N
      simp only [Function.comp_apply, ← heq]
      exact ((c.extend (𝓡∂ (2 * n + 1))).left_inv
        (by simpa [OpenPartialHomeomorph.extend_source] using hsrc)).symm
  exact hnorm_within.contMDiffAt hN_mem

lemma contMDiffOn_norm_tangent :
    ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) 𝓘(ℝ) ∞
      (fun p : TangentBundle (𝓡∂ (n + 1)) X ↦ ‖p.2‖)
      {p : TangentBundle (𝓡∂ (n + 1)) X | p.2 ≠ 0} := by
  intro p hp
  have hinner : ContMDiffAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) 𝓘(ℝ) ∞
      (fun q : TangentBundle (𝓡∂ (n + 1)) X ↦ ⟪q.2, q.2⟫) p :=
    (contMDiffAt_id (I := (𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))).inner_bundle
      contMDiffAt_id
  have hsqrt : ContDiffAt ℝ ∞ Real.sqrt ⟪p.2, p.2⟫ :=
    Real.contDiffAt_sqrt (inner_self_ne_zero.mpr hp)
  refine ((hsqrt.contMDiffAt.comp p hinner).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦
      (norm_eq_sqrt_real_inner q.2).symm)).contMDiffWithinAt

/-- Homogeneous degree-$m$ extension of a smooth cosphere function
$f \in C^\infty(S(TX); \mathbb{C})$ to the tangent bundle $TX$:
$F_m(x, v) = \|v\|_g^m f(x, v / \|v\|_g)$ for $v \neq 0$. -/
@[expose] def homogExt (m : ℝ) (f : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    (p : TangentBundle (𝓡∂ (n + 1)) X) : ℂ :=
  ((‖p.2‖ ^ m : ℝ) : ℂ) * f (normalizeTangent p)

@[simp] lemma homogExt_toTangent (m : ℝ)
    (f : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    (q : UnitTangentBundle n X) :
    homogExt m f q.toTangent = f q := by
  simp [homogExt, q.norm_eq_one]

lemma homogExt_smul_pos (m : ℝ)
    (f : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯)
    {p : TangentBundle (𝓡∂ (n + 1)) X} (hp : p.2 ≠ 0) {t : ℝ} (ht : 0 < t) :
    homogExt m f (TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) p.1 (t • p.2)) =
      ((t ^ m : ℝ) : ℂ) * homogExt m f p := by
  dsimp only [homogExt]
  rw [normalizeTangent_smul_pos hp ht, norm_smul, Real.norm_of_nonneg ht.le,
    Real.mul_rpow ht.le (norm_nonneg p.2), Complex.ofReal_mul, mul_assoc]

lemma contMDiffOn_homogExt (m : ℝ)
    (f : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) 𝓘(ℝ, ℂ) ∞
      (homogExt m f) {p : TangentBundle (𝓡∂ (n + 1)) X | p.2 ≠ 0} := by
  have hrpow : ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle (𝓡∂ (n + 1)) X ↦ ((‖p.2‖ ^ m : ℝ) : ℂ))
      {p : TangentBundle (𝓡∂ (n + 1)) X | p.2 ≠ 0} := by
    intro p hp
    have hpow : ContDiffAt ℝ ∞ (fun r : ℝ ↦ r ^ m) ‖p.2‖ :=
      Real.contDiffAt_rpow_const_of_ne (p := m) (norm_ne_zero_iff.mpr hp)
    have hcomp : ContMDiffWithinAt
        ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) 𝓘(ℝ) ∞
        (fun q : TangentBundle (𝓡∂ (n + 1)) X ↦ ‖q.2‖ ^ m)
        {q : TangentBundle (𝓡∂ (n + 1)) X | q.2 ≠ 0} p :=
      hpow.contMDiffAt.comp_contMDiffWithinAt p (contMDiffOn_norm_tangent p hp)
    exact Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt p hcomp
  exact hrpow.mul (f.contMDiff.comp_contMDiffOn contMDiffOn_normalizeTangent)

end Atlas

end SmoothStructure

end UnitTangentBundle

end Microlocal
