module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Combinatorics.OrientedMatroid.Chirotope

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Polytope Gale Duality

Polytope Gale duality linking faces and facets of a Gale polytope `galePolytope B` in
`EuclideanSpace ℝ (Fin (d + 1))` (sitting on the affine hyperplane `{x | x 0 = 1}`) with
nonnegative kernel vectors, relative-interior containment `0 ∈ ri conv(A_I)`, and positive
circuits of a Gale transform `A : Matrix (Fin r) (Fin m) ℝ`.

## Main declarations

- `Convex.affineDim_add_one_le_ncard_extremePoints`,
  `Convex.affineDim_le_ncard_extremePoints_facet`:
  general extreme-point cardinality lower bounds for nonempty polytopes and their facets.
- `OrientedMatroid.galeColPoint`, `OrientedMatroid.galeColPoint_apply`,
  `OrientedMatroid.galePolytope`, `OrientedMatroid.isPolytope_galePolytope`,
  `OrientedMatroid.galePolytope_subset_hyperplane`, `OrientedMatroid.affineDim_galePolytope`:
  Gale column points, Gale polytopes, hyperplane containment, and exact affine dimension.
- `OrientedMatroid.mulVecCLE`, `OrientedMatroid.galePolytope_mul_left`,
  `OrientedMatroid.affineDim_galePolytope_mul_left`,
  `OrientedMatroid.isFace_galePolytope_mul_left_iff`,
  `OrientedMatroid.isFacet_galePolytope_mul_left_iff`,
  `OrientedMatroid.IsGaleTransform.exists_continuousLinearEquiv_galePolytope`:
  `GL_n(ℝ)`-equivariance of Gale polytopes, preserving faces, facets, and affine dimension.
- `OrientedMatroid.IsCircuit`, `OrientedMatroid.IsPosCircuit`,
  `OrientedMatroid.IsCocircuit`, `OrientedMatroid.IsPosCocircuit`,
  `OrientedMatroid.isCircuit_iff_minimal_nonneg`,
  `OrientedMatroid.IsGaleTransform.isCocircuit_iff_isCircuit`,
  `OrientedMatroid.IsGaleTransform.isPosCocircuit_iff_isPosCircuit`:
  circuits, positive circuits, cocircuits, minimality equivalence for nonnegative kernel vectors,
  and circuit–cocircuit duality under `IsGaleTransform`.
- `OrientedMatroid.exists_nonneg_ker_eq_supp_iff_exists_isFace`,
  `OrientedMatroid.exists_nonneg_ker_eq_supp_iff_zero_mem_intrinsicInterior`,
  `OrientedMatroid.zero_mem_intrinsicInterior_iff_exists_isFace`,
  `OrientedMatroid.exists_isPosCircuit_supp_iff_exists_isFacet`:
  the Polytope Gale Duality Theorem for faces and facets.
- `OrientedMatroid.exists_isFacet_convexHull_compl_not_ker_support`,
  `OrientedMatroid.octaA`, `OrientedMatroid.octaB`, `OrientedMatroid.octaCircuit`,
  `OrientedMatroid.isGaleTransform_octa`, `OrientedMatroid.isPosCircuit_octaCircuit`,
  `OrientedMatroid.exists_isFacet_octa`:
  repeated-column counterexample justifying the exact `i ∈ I ↔ galeColPoint B i ∉ F` condition,
  and the concrete 3-dimensional regular octahedron positive circuit / facet witness.
-/

@[expose] public section

/-! ### 1. General Polytope Extreme-Point Cardinality Lower Bounds -/

namespace Convex

section ExtremeLowerBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any nonempty convex polytope `P` has at least `Convex.affineDim P + 1` extreme points. -/
theorem affineDim_add_one_le_ncard_extremePoints {P : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) : affineDim P + 1 ≤ (P.extremePoints ℝ).ncard := by
  classical
  have hfin := hP.extremePoints_finite
  have hne : (P.extremePoints ℝ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hPne.ne_empty (by rw [hP.convexHull_extremePoints, h, convexHull_empty])
  have hfin_ne : hfin.toFinset.Nonempty := by rwa [← Finset.coe_nonempty, hfin.coe_toFinset]
  have hle := finrank_vectorSpan_image_finset_le ℝ (id : E → E) hfin.toFinset
    (Nat.sub_add_cancel hfin_ne.card_pos).symm
  have hvec : vectorSpan ℝ (P.extremePoints ℝ) = vectorSpan ℝ P := by
    nth_rw 2 [hP.convexHull_extremePoints]
    rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]
  rw [Finset.coe_image, Set.image_id, hfin.coe_toFinset, hvec, ← affineDim_def] at hle
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact Nat.le_of_pred_lt (Nat.lt_of_le_of_lt hle (Nat.pred_lt hfin_ne.card_pos.ne'))

/-- Every facet `F` of a convex polytope `P` has at least `Convex.affineDim P` extreme points. -/
theorem affineDim_le_ncard_extremePoints_facet {P F : Set E} (hP : IsPolytope P)
    (hF : IsFacet P F) : affineDim P ≤ (F.extremePoints ℝ).ncard := by
  have hge := affineDim_add_one_le_ncard_extremePoints (hP.of_isFace hF.1) hF.2.1
  have hadd := hF.2.2.2
  omega

end ExtremeLowerBounds

end Convex

namespace OrientedMatroid

open scoped Matrix RealInnerProductSpace

/-! ### 2. Gale Column Points, Gale Polytopes, and `GL_n(ℝ)`-Invariance -/

section GalePolytope

/-- The `i`-th column of `B : Matrix (Fin n) (Fin m) ℝ` viewed as a point in
`EuclideanSpace ℝ (Fin n)`. -/
def galeColPoint {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (B.col i)

theorem galeColPoint_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    galeColPoint B i = WithLp.toLp 2 (B.col i) := rfl

@[simp, grind =]
theorem galeColPoint_apply {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (j : Fin n) :
    galeColPoint B i j = B j i := rfl

/-- The **Gale polytope** of `B : Matrix (Fin n) (Fin m) ℝ`: the convex hull of its column points
`galeColPoint B i` in `EuclideanSpace ℝ (Fin n)`. -/
def galePolytope {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (Set.range (galeColPoint B))

theorem galePolytope_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    galePolytope B = convexHull ℝ (Set.range (galeColPoint B)) := rfl

theorem galeColPoint_mem_galePolytope {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    galeColPoint B i ∈ galePolytope B :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

/-- Every Gale polytope is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_galePolytope {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    Convex.IsPolytope (galePolytope B) :=
  ⟨Finset.univ.image (galeColPoint B), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, galePolytope_def]⟩

theorem extremePoints_galePolytope_subset {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    (galePolytope B).extremePoints ℝ ⊆ Set.range (galeColPoint B) :=
  extremePoints_convexHull_subset

theorem galePolytope_nonempty {n m : ℕ} (hm : 0 < m) (B : Matrix (Fin n) (Fin m) ℝ) :
    (galePolytope B).Nonempty :=
  ⟨galeColPoint B ⟨0, hm⟩, galeColPoint_mem_galePolytope B ⟨0, hm⟩⟩

/-- When the `0`-th row of `B : Matrix (Fin (d + 1)) (Fin m) ℝ` is identically `1`, the Gale
polytope `galePolytope B` lies in the affine hyperplane `{x | x 0 = 1}`. -/
theorem galePolytope_subset_hyperplane {d m : ℕ} (B : Matrix (Fin (d + 1)) (Fin m) ℝ)
    (hB0 : ∀ i : Fin m, B 0 i = 1) :
    galePolytope B ⊆ {x : EuclideanSpace ℝ (Fin (d + 1)) | x 0 = 1} := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact hB0 i
  · intro x hx y hy a b _ _ hab
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    rw [hx, hy, mul_one, mul_one, hab]

/-- When `0 < m`, `B : Matrix (Fin (d + 1)) (Fin m) ℝ` has full row rank `d + 1`, and its `0`-th
row is identically `1`, the Gale polytope `galePolytope B` has affine dimension `d`. -/
theorem affineDim_galePolytope {d m : ℕ} (hm : 0 < m) (B : Matrix (Fin (d + 1)) (Fin m) ℝ)
    (hBrank : B.rank = d + 1) (hB0 : ∀ i : Fin m, B 0 i = 1) :
    Convex.affineDim (galePolytope B) = d := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let W : Submodule ℝ E := vectorSpan ℝ (galePolytope B)
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range (galeColPoint B))
  let i₀ : Fin m := ⟨0, hm⟩
  let v₀ : E := galeColPoint B i₀
  have hW_hull : W = vectorSpan ℝ (Set.range (galeColPoint B)) := by
    dsimp [W]
    rw [← direction_affineSpan, galePolytope_def, affineSpan_convexHull, direction_affineSpan]
  have hS_top : S = ⊤ := by
    let e : E ≃ₗ[ℝ] (Fin (d + 1) → ℝ) := WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)
    have hmap : S.map e.toLinearMap = Submodule.span ℝ (Set.range B.col) := by
      rw [Submodule.map_span]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨galeColPoint B i, ⟨i, rfl⟩, hi⟩⟩
    have hfinS : Module.finrank ℝ S = d + 1 := by
      rw [← e.finrank_map_eq S, hmap, ← B.rank_eq_finrank_span_cols, hBrank]
    exact Submodule.eq_top_of_finrank_eq (by rw [hfinS, finrank_euclideanSpace_fin])
  have hv₀_not : v₀ ∉ W := by
    intro hv₀W
    have hzero : ∀ w ∈ W, w 0 = 0 := by
      dsimp [W]
      rw [vectorSpan_def]
      intro w hw
      refine Submodule.span_induction ?_ rfl
        (fun a b _ _ ha hb ↦ by rw [PiLp.add_apply, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [PiLp.smul_apply, smul_eq_mul, ha, mul_zero]) hw
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hx0 : x 0 = 1 := galePolytope_subset_hyperplane B hB0 hx
      have hy0 : y 0 = 1 := galePolytope_subset_hyperplane B hB0 hy
      change (x - y).ofLp 0 = 0
      rw [PiLp.sub_apply, hx0, hy0, sub_self]
    have hv₀0 : v₀ 0 = 1 := hB0 i₀
    linarith [hzero v₀ hv₀W]
  have hsup : W ⊔ Submodule.span ℝ {v₀} = ⊤ := by
    rw [← hS_top]
    refine le_antisymm (sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span ⟨i₀, rfl⟩)))) ?_
    · rw [hW_hull, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hdecomp : galeColPoint B i = (galeColPoint B i - v₀) + v₀ := by abel
      rw [hdecomp]
      refine Submodule.add_mem _ (Submodule.mem_sup_left ?_)
        (Submodule.mem_sup_right (Submodule.subset_span rfl))
      exact vsub_mem_vectorSpan ℝ (galeColPoint_mem_galePolytope B i)
        (galeColPoint_mem_galePolytope B i₀)
  have hdisj : W ⊓ Submodule.span ℝ {v₀} = ⊥ :=
    (Submodule.disjoint_span_singleton.mpr (fun h ↦ False.elim (hv₀_not h))).eq_bot
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
    have h0 : v₀ 0 = 1 := hB0 i₀
    rw [h] at h0
    simp at h0
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {v₀})
  rw [hsup, hdisj, finrank_top, finrank_bot, add_zero, finrank_span_singleton hv₀_ne,
    finrank_euclideanSpace_fin] at hsum
  change Module.finrank ℝ W = d
  omega

/-- Continuous linear equivalence on `EuclideanSpace ℝ (Fin n)` induced by left multiplication by
`M : Matrix.GeneralLinearGroup (Fin n) ℝ`. -/
noncomputable def mulVecCLE {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x ↦ M.val *ᵥ x
      invFun := fun x ↦ M⁻¹.val *ᵥ x
      left_inv := fun x ↦ by
        simp only [Matrix.mulVec_mulVec]
        change (M⁻¹ * M).val *ᵥ x = x
        simp
      right_inv := fun x ↦ by
        simp only [Matrix.mulVec_mulVec]
        change (M * M⁻¹).val *ᵥ x = x
        simp
      map_add' := Matrix.mulVec_add M.val
      map_smul' := Matrix.mulVec_smul M.val }
  ((e.trans L).trans e.symm).toContinuousLinearEquiv

@[simp, grind =]
theorem mulVecCLE_apply {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mulVecCLE M x = WithLp.toLp 2 (M.val *ᵥ WithLp.ofLp x) := rfl

@[simp, grind =]
theorem mulVecCLE_symm_apply {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (mulVecCLE M).symm x = WithLp.toLp 2 (M⁻¹.val *ᵥ WithLp.ofLp x) := rfl

theorem mulVecCLE_galeColPoint {n m : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    mulVecCLE M (galeColPoint B i) = galeColPoint (M.val * B) i := by
  ext j
  simp [galeColPoint, Matrix.mulVec, Matrix.mul_apply, dotProduct]

/-- Left multiplication of `B` by `M : GL_n(ℝ)` transforms `galePolytope B` by the continuous linear
equivalence `mulVecCLE M`. -/
theorem galePolytope_mul_left {n m : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    galePolytope (M.val * B) = mulVecCLE M '' galePolytope B := by
  rw [galePolytope_def, galePolytope_def,
    show (mulVecCLE M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      (mulVecCLE M).toLinearMap from rfl,
    LinearMap.image_convexHull, ← Set.range_comp]
  rw [show ((mulVecCLE M).toLinearMap ∘ galeColPoint B) = galeColPoint (M.val * B) from
    funext fun i ↦ mulVecCLE_galeColPoint M B i]

/-- `GL_n(ℝ)` left multiplication preserves `Convex.affineDim (galePolytope B)`. -/
theorem affineDim_galePolytope_mul_left {n m : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    Convex.affineDim (galePolytope (M.val * B)) = Convex.affineDim (galePolytope B) := by
  rw [galePolytope_mul_left]
  exact Convex.affineDim_image_affineEquiv (mulVecCLE M).toLinearEquiv.toAffineEquiv
    (galePolytope B)

/-- `GL_n(ℝ)` left multiplication preserves and reflects faces of `galePolytope B`. -/
theorem isFace_galePolytope_mul_left_iff {n m : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (F : Set (EuclideanSpace ℝ (Fin n))) :
    Convex.IsFace (galePolytope (M.val * B)) (mulVecCLE M '' F) ↔
      Convex.IsFace (galePolytope B) F := by
  rw [galePolytope_mul_left]
  exact Convex.isFace_image_affineEquiv_iff (mulVecCLE M).toLinearEquiv.toAffineEquiv
    (galePolytope B) F

/-- `GL_n(ℝ)` left multiplication preserves and reflects facets of `galePolytope B`. -/
theorem isFacet_galePolytope_mul_left_iff {n m : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (F : Set (EuclideanSpace ℝ (Fin n))) :
    Convex.IsFacet (galePolytope (M.val * B)) (mulVecCLE M '' F) ↔
      Convex.IsFacet (galePolytope B) F := by
  rw [galePolytope_mul_left]
  exact Convex.isFacet_image_affineEquiv_iff (mulVecCLE M).toLinearEquiv.toAffineEquiv
    (galePolytope B) F

/-- Any two Gale transforms `B, B'` of the same matrix `A` (`r + n = m`) have linearly equivalent
Gale polytopes via a `GL_n(ℝ)` continuous linear equivalence. -/
theorem IsGaleTransform.exists_continuousLinearEquiv_galePolytope {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) ℝ} {B B' : Matrix (Fin n) (Fin m) ℝ}
    (hAB : IsGaleTransform A B) (hAB' : IsGaleTransform A B') :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ i, e (galeColPoint B i) = galeColPoint B' i) ∧
      galePolytope B' = e '' galePolytope B ∧
      Convex.affineDim (galePolytope B') = Convex.affineDim (galePolytope B) ∧
      (∀ F, Convex.IsFace (galePolytope B') (e '' F) ↔ Convex.IsFace (galePolytope B) F) ∧
      (∀ F, Convex.IsFacet (galePolytope B') (e '' F) ↔ Convex.IsFacet (galePolytope B) F) := by
  obtain ⟨M, rfl⟩ := hAB.exists_mul_eq hm hAB'
  refine ⟨mulVecCLE M, fun i ↦ mulVecCLE_galeColPoint M B i, galePolytope_mul_left M B,
    affineDim_galePolytope_mul_left M B, isFace_galePolytope_mul_left_iff M B,
    isFacet_galePolytope_mul_left_iff M B⟩

end GalePolytope

/-! ### 3. Circuits, Cocircuits, and Positive Circuit–Cocircuit Duality -/

section Circuits

/-- A **circuit** of `A : Matrix (Fin r) (Fin m) K` is a nonzero vector `c : Fin m → K` in
`ker A.mulVecLin` of minimal support among all nonzero vectors in `ker A.mulVecLin`. -/
def IsCircuit {K : Type*} [Semiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (c : Fin m → K) : Prop :=
  c ≠ 0 ∧ A *ᵥ c = 0 ∧
    ∀ c' : Fin m → K, c' ≠ 0 → A *ᵥ c' = 0 →
      Function.support c' ⊆ Function.support c → Function.support c' = Function.support c

theorem isCircuit_def {K : Type*} [Semiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (c : Fin m → K) :
    IsCircuit A c ↔ c ≠ 0 ∧ A *ᵥ c = 0 ∧
      ∀ c' : Fin m → K, c' ≠ 0 → A *ᵥ c' = 0 →
        Function.support c' ⊆ Function.support c → Function.support c' = Function.support c :=
  Iff.rfl

theorem IsCircuit.ne_zero {K : Type*} [Semiring K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {c : Fin m → K} (hc : IsCircuit A c) : c ≠ 0 := hc.1

theorem IsCircuit.mulVec_eq_zero {K : Type*} [Semiring K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {c : Fin m → K} (hc : IsCircuit A c) : A *ᵥ c = 0 := hc.2.1

theorem IsCircuit.minimal_support {K : Type*} [Semiring K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {c : Fin m → K} (hc : IsCircuit A c)
    {c' : Fin m → K} (hc'0 : c' ≠ 0) (hc'ker : A *ᵥ c' = 0)
    (hsub : Function.support c' ⊆ Function.support c) :
    Function.support c' = Function.support c :=
  hc.2.2 c' hc'0 hc'ker hsub

/-- A **positive circuit** of `A : Matrix (Fin r) (Fin m) K` is a circuit `c` with `0 ≤ c i` for
every `i`. -/
def IsPosCircuit {K : Type*} [Semiring K] [PartialOrder K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (c : Fin m → K) : Prop :=
  (∀ i, 0 ≤ c i) ∧ IsCircuit A c

theorem isPosCircuit_def {K : Type*} [Semiring K] [PartialOrder K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (c : Fin m → K) :
    IsPosCircuit A c = ((∀ i, 0 ≤ c i) ∧ IsCircuit A c) := rfl

@[simp, grind =]
theorem isPosCircuit_iff {K : Type*} [Semiring K] [PartialOrder K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {c : Fin m → K} :
    IsPosCircuit A c ↔ (∀ i, 0 ≤ c i) ∧ IsCircuit A c := Iff.rfl

theorem IsPosCircuit.nonneg {K : Type*} [Semiring K] [PartialOrder K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {c : Fin m → K} (hc : IsPosCircuit A c) (i : Fin m) :
    0 ≤ c i := hc.1 i

theorem IsPosCircuit.isCircuit {K : Type*} [Semiring K] [PartialOrder K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {c : Fin m → K} (hc : IsPosCircuit A c) :
    IsCircuit A c := hc.2

/-- A **cocircuit** of `A : Matrix (Fin r) (Fin m) K` is a nonzero vector in the row space
`Submodule.span K (Set.range A.row)` of minimal support among all nonzero vectors in the row space.
-/
def IsCocircuit {K : Type*} [Semiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (v : Fin m → K) : Prop :=
  v ≠ 0 ∧ v ∈ Submodule.span K (Set.range A.row) ∧
    ∀ v' : Fin m → K, v' ≠ 0 → v' ∈ Submodule.span K (Set.range A.row) →
      Function.support v' ⊆ Function.support v → Function.support v' = Function.support v

theorem isCocircuit_def {K : Type*} [Semiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (v : Fin m → K) :
    IsCocircuit A v ↔ v ≠ 0 ∧ v ∈ Submodule.span K (Set.range A.row) ∧
      ∀ v' : Fin m → K, v' ≠ 0 → v' ∈ Submodule.span K (Set.range A.row) →
        Function.support v' ⊆ Function.support v → Function.support v' = Function.support v :=
  Iff.rfl

theorem IsCocircuit.ne_zero {K : Type*} [Semiring K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {v : Fin m → K} (hv : IsCocircuit A v) : v ≠ 0 := hv.1

theorem IsCocircuit.mem_span_row {K : Type*} [Semiring K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {v : Fin m → K} (hv : IsCocircuit A v) :
    v ∈ Submodule.span K (Set.range A.row) := hv.2.1

theorem IsCocircuit.minimal_support {K : Type*} [Semiring K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {v : Fin m → K} (hv : IsCocircuit A v)
    {v' : Fin m → K} (hv'0 : v' ≠ 0) (hv'row : v' ∈ Submodule.span K (Set.range A.row))
    (hsub : Function.support v' ⊆ Function.support v) :
    Function.support v' = Function.support v :=
  hv.2.2 v' hv'0 hv'row hsub

/-- A **positive cocircuit** of `A : Matrix (Fin r) (Fin m) K` is a cocircuit `v` with `0 ≤ v i`
for every `i`. -/
def IsPosCocircuit {K : Type*} [Semiring K] [PartialOrder K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (v : Fin m → K) : Prop :=
  (∀ i, 0 ≤ v i) ∧ IsCocircuit A v

theorem isPosCocircuit_def {K : Type*} [Semiring K] [PartialOrder K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (v : Fin m → K) :
    IsPosCocircuit A v = ((∀ i, 0 ≤ v i) ∧ IsCocircuit A v) := rfl

@[simp, grind =]
theorem isPosCocircuit_iff {K : Type*} [Semiring K] [PartialOrder K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {v : Fin m → K} :
    IsPosCocircuit A v ↔ (∀ i, 0 ≤ v i) ∧ IsCocircuit A v := Iff.rfl

theorem IsPosCocircuit.nonneg {K : Type*} [Semiring K] [PartialOrder K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {v : Fin m → K} (hv : IsPosCocircuit A v) (i : Fin m) :
    0 ≤ v i := hv.1 i

theorem IsPosCocircuit.isCocircuit {K : Type*} [Semiring K] [PartialOrder K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {v : Fin m → K} (hv : IsPosCocircuit A v) :
    IsCocircuit A v := hv.2

/-- Over a commutative semiring, the row space `Submodule.span K (Set.range A.row)` equals the
image of `Aᵀ.mulVec`. -/
theorem mem_span_row_iff_exists_transpose_mulVec {K : Type*} [CommSemiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (v : Fin m → K) :
    v ∈ Submodule.span K (Set.range A.row) ↔ ∃ y : Fin r → K, Aᵀ *ᵥ y = v := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    ext j
    simp [Matrix.mulVec, dotProduct, mul_comm]
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    ext j
    simp [Matrix.mulVec, dotProduct, mul_comm]

/-- For a nonnegative nonzero kernel vector `c` of `A` over a linearly ordered field, minimality of
support among all nonzero kernel vectors is equivalent to minimality among nonnegative nonzero
kernel vectors. -/
theorem isCircuit_iff_minimal_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) K} {c : Fin m → K}
    (hc_nn : ∀ i, 0 ≤ c i) (hc0 : c ≠ 0) (hAc : A *ᵥ c = 0) :
    IsCircuit A c ↔
      ∀ c' : Fin m → K, (∀ i, 0 ≤ c' i) → c' ≠ 0 → A *ᵥ c' = 0 →
        Function.support c' ⊆ Function.support c → Function.support c' = Function.support c := by
  classical
  refine ⟨fun hc c' _ hc'0 hc'ker hsub ↦ hc.minimal_support hc'0 hc'ker hsub, fun hmin ↦ ?_⟩
  refine ⟨hc0, hAc, fun c' hc'0 hc'ker hsub ↦ ?_⟩
  have hpos_of_some_pos : ∀ u : Fin m → K, (∃ j, 0 < u j) → A *ᵥ u = 0 →
      Function.support u ⊆ Function.support c → Function.support u = Function.support c := by
    intro u ⟨j, hj⟩ hu_ker hu_sub
    let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < u i)
    have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨i₀, hi₀S, hi₀min⟩ := S.exists_min_image (fun i ↦ c i / u i) hSne
    have hui₀ : 0 < u i₀ := (Finset.mem_filter.mp hi₀S).2
    have hci₀_ne : c i₀ ≠ 0 := hu_sub hui₀.ne'
    have hci₀ : 0 < c i₀ := lt_of_le_of_ne (hc_nn i₀) hci₀_ne.symm
    let t : K := c i₀ / u i₀
    have ht_pos : 0 < t := div_pos hci₀ hui₀
    let d : Fin m → K := c - t • u
    have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by
      simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
      by_cases hi : 0 < u i
      · have hle := hi₀min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        exact (le_div_iff₀ hi).mp hle
      · have hui_le : u i ≤ 0 := not_lt.mp hi
        exact (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hui_le).trans (hc_nn i)
    have hd_ker : A *ᵥ d = 0 := by
      simp only [d, Matrix.mulVec_sub, Matrix.mulVec_smul, hAc, hu_ker, smul_zero, sub_zero]
    have hd_sub : Function.support d ⊆ Function.support c := fun i hi ↦ by
      by_contra hic
      have hci0 : c i = 0 := Function.notMem_support.mp hic
      have hui0 : u i = 0 := Function.notMem_support.mp fun hiu ↦ hic (hu_sub hiu)
      exact hi (by simp [d, hci0, hui0])
    by_cases hd0 : d = 0
    · have hcu : c = t • u := sub_eq_zero.mp hd0
      ext i
      simp only [Function.mem_support, hcu, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff,
        ht_pos.ne', ne_eq, not_false_eq_true, true_and, iff_self]
    · have hdeq : Function.support d = Function.support c := hmin d hd_nn hd0 hd_ker hd_sub
      have hdi₀ : d i₀ = 0 := by
        simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
        rw [div_mul_cancel₀ _ hui₀.ne', sub_self]
      have hci₀_mem : i₀ ∈ Function.support c := hci₀.ne'
      rw [← hdeq] at hci₀_mem
      exact False.elim (hci₀_mem hdi₀)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc'0
  rcases lt_or_gt_of_ne hj with hj_neg | hj_pos
  · have hneg : Function.support (-c') = Function.support c :=
      hpos_of_some_pos (-c') ⟨j, by simpa using neg_pos.mpr hj_neg⟩
        (by rw [Matrix.mulVec_neg, hc'ker, neg_zero])
        (by simpa [Function.support_neg] using hsub)
    simpa [Function.support_neg] using hneg
  · exact hpos_of_some_pos c' ⟨j, hj_pos⟩ hc'ker hsub

/-- Minimality characterization of `IsPosCircuit` among nonnegative nonzero kernel vectors. -/
theorem isPosCircuit_iff_minimal_nonneg {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r m : ℕ} {A : Matrix (Fin r) (Fin m) K} {c : Fin m → K} :
    IsPosCircuit A c ↔
      (∀ i, 0 ≤ c i) ∧ c ≠ 0 ∧ A *ᵥ c = 0 ∧
        ∀ c' : Fin m → K, (∀ i, 0 ≤ c' i) → c' ≠ 0 → A *ᵥ c' = 0 →
          Function.support c' ⊆ Function.support c → Function.support c' = Function.support c := by
  refine ⟨fun ⟨hnn, hc⟩ ↦ ⟨hnn, hc.ne_zero, hc.mulVec_eq_zero,
      fun c' _ hc'0 hc'ker hsub ↦ hc.minimal_support hc'0 hc'ker hsub⟩,
    fun ⟨hnn, hc0, hker, hmin⟩ ↦ ⟨hnn, (isCircuit_iff_minimal_nonneg hnn hc0 hker).mpr hmin⟩⟩

/-- Every nonnegative nonzero vector in `ker A.mulVecLin` has support containing the support of some
positive circuit of `A`. -/
theorem exists_isPosCircuit_support_subset {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r m : ℕ} {A : Matrix (Fin r) (Fin m) K} {c : Fin m → K}
    (hc_nn : ∀ i, 0 ≤ c i) (hc0 : c ≠ 0) (hAc : A *ᵥ c = 0) :
    ∃ c' : Fin m → K, IsPosCircuit A c' ∧ Function.support c' ⊆ Function.support c := by
  classical
  let P : (Fin m → K) → Prop := fun u ↦
    (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧ A *ᵥ u = 0 ∧ Function.support u ⊆ Function.support c
  let S : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun J ↦ ∃ u : Fin m → K, P u ∧ Function.support u = (J : Set (Fin m))
  have hS_ne : S.Nonempty := by
    refine ⟨Finset.univ.filter (fun i ↦ c i ≠ 0), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, c, ⟨hc_nn, hc0, hAc, Set.Subset.rfl⟩, by ext; simp⟩⟩
  obtain ⟨J₀, hJ₀S, hJ₀min⟩ := S.exists_min_image Finset.card hS_ne
  obtain ⟨c', ⟨hc'_nn, hc'0, hc'ker, hc'sub⟩, hc'supp⟩ := (Finset.mem_filter.mp hJ₀S).2
  refine ⟨c', isPosCircuit_iff_minimal_nonneg.mpr ⟨hc'_nn, hc'0, hc'ker,
      fun d hd_nn hd0 hd_ker hd_sub ↦ ?_⟩, hc'sub⟩
  let Jd : Finset (Fin m) := Finset.univ.filter (fun i ↦ d i ≠ 0)
  have hJd_supp : Function.support d = (Jd : Set (Fin m)) := by ext; simp [Jd]
  have hJdS : Jd ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ Jd, d, ⟨hd_nn, hd0, hd_ker, hd_sub.trans hc'sub⟩, hJd_supp⟩
  have hJd_sub : Jd ⊆ J₀ := by
    intro i hi
    have hi' : i ∈ Function.support d := hJd_supp ▸ hi
    exact Finset.mem_coe.mp (hc'supp ▸ hd_sub hi')
  have hcard : J₀.card ≤ Jd.card := hJ₀min Jd hJdS
  have hJd_eq : Jd = J₀ := Finset.eq_of_subset_of_card_le hJd_sub hcard
  rw [hJd_supp, hc'supp, hJd_eq]

/-- Under `IsGaleTransform A B` (`r + n = m`), cocircuits of `A` are precisely circuits of `B`. -/
theorem IsGaleTransform.isCocircuit_iff_isCircuit {K : Type*} [Field K] {r n m : ℕ}
    (hm : r + n = m) {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : IsGaleTransform A B) (v : Fin m → K) :
    IsCocircuit A v ↔ IsCircuit B v := by
  have hspan : Submodule.span K (Set.range A.row) = LinearMap.ker B.mulVecLin :=
    (isGaleTransform_iff_span_row_eq_ker (by omega : n + r = m) hAB.symm.1 A).mp hAB.symm |>.2
  simp only [isCocircuit_def, isCircuit_def, hspan, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Under `IsGaleTransform A B` (`r + n = m`), circuits of `A` are precisely cocircuits of `B`. -/
theorem IsGaleTransform.isCircuit_iff_isCocircuit {K : Type*} [Field K] {r n m : ℕ}
    (hm : r + n = m) {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : IsGaleTransform A B) (c : Fin m → K) :
    IsCircuit A c ↔ IsCocircuit B c :=
  (hAB.symm.isCocircuit_iff_isCircuit (by omega : n + r = m) c).symm

/-- Under `IsGaleTransform A B` (`r + n = m`), positive cocircuits of `A` are precisely positive
circuits of `B`. -/
theorem IsGaleTransform.isPosCocircuit_iff_isPosCircuit {K : Type*} [Field K] [PartialOrder K]
    {r n m : ℕ} (hm : r + n = m) {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : IsGaleTransform A B) (v : Fin m → K) :
    IsPosCocircuit A v ↔ IsPosCircuit B v := by
  simp only [isPosCocircuit_iff, isPosCircuit_iff, hAB.isCocircuit_iff_isCircuit hm]

/-- Under `IsGaleTransform A B` (`r + n = m`), positive circuits of `A` are precisely positive
cocircuits of `B`. -/
theorem IsGaleTransform.isPosCircuit_iff_isPosCocircuit {K : Type*} [Field K] [PartialOrder K]
    {r n m : ℕ} (hm : r + n = m) {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : IsGaleTransform A B) (c : Fin m → K) :
    IsPosCircuit A c ↔ IsPosCocircuit B c :=
  (hAB.symm.isPosCocircuit_iff_isPosCircuit (by omega : n + r = m) c).symm

end Circuits

/-! ### 4. The Polytope Gale Duality Theorem -/

section PolytopeGaleDuality

private lemma sum_smul_galeColPoint_eq_mulVec {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ)
    (c : Fin m → ℝ) :
    (∑ i : Fin m, c i • galeColPoint A i) = WithLp.toLp 2 (A *ᵥ c) := by
  ext j
  simp [galeColPoint, Matrix.mulVec, dotProduct, mul_comm]

private lemma inner_galeColPoint_eq {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ⟪galeColPoint B i, u⟫ = (Bᵀ *ᵥ WithLp.ofLp u) i := by
  rw [PiLp.inner_apply]
  simp [galeColPoint, Matrix.mulVec, dotProduct, mul_comm]

private lemma exists_convex_weights_on_finset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} {v : Fin m → E} {I : Finset (Fin m)} {x : E}
    (hx : x ∈ convexHull ℝ (v '' (I : Set (Fin m)))) :
    ∃ b : Fin m → ℝ, (∀ i, 0 ≤ b i) ∧ (∀ i ∉ I, b i = 0) ∧ (∑ i ∈ I, b i = 1) ∧
      ∑ i ∈ I, b i • v i = x := by
  classical
  rw [show v '' (I : Set (Fin m)) = ((I.image v : Finset E) : Set E) by simp] at hx
  obtain ⟨w, hw_nn, hw_sum, hwx⟩ := Finset.mem_convexHull'.mp hx
  let cnt : E → ℕ := fun y ↦ (I.filter (fun j ↦ v j = y)).card
  let b : Fin m → ℝ := fun i ↦ if i ∈ I then w (v i) / (cnt (v i) : ℝ) else 0
  have hcnt_pos : ∀ i ∈ I, (0 : ℝ) < cnt (v i) := fun i hi ↦
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩)
  refine ⟨b, fun i ↦ ?_, fun i hi ↦ by simp [b, hi], ?_, ?_⟩
  · by_cases hi : i ∈ I
    · simp only [b, hi, ↓reduceIte]
      exact div_nonneg (hw_nn (v i) (Finset.mem_image_of_mem v hi)) (hcnt_pos i hi).le
    · simp [b, hi]
  · calc
      ∑ i ∈ I, b i = ∑ y ∈ I.image v, ∑ i ∈ I with v i = y, b i :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem v hi) b).symm
      _ = ∑ y ∈ I.image v, w y := Finset.sum_congr rfl fun y hy ↦ by
        obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hy
        have hconst : ∀ i ∈ I.filter (fun j ↦ v j = v i₀),
            b i = w (v i₀) / (cnt (v i₀) : ℝ) := fun i hi ↦ by
          obtain ⟨hiI, hvi⟩ := Finset.mem_filter.mp hi
          simp [b, hiI, hvi]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        change (cnt (v i₀) : ℝ) * (w (v i₀) / (cnt (v i₀) : ℝ)) = w (v i₀)
        exact mul_div_cancel₀ _ (hcnt_pos i₀ hi₀).ne'
      _ = 1 := hw_sum
  · calc
      ∑ i ∈ I, b i • v i = ∑ y ∈ I.image v, ∑ i ∈ I with v i = y, b i • v i :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem v hi)
          (fun i ↦ b i • v i)).symm
      _ = ∑ y ∈ I.image v, w y • y := Finset.sum_congr rfl fun y hy ↦ by
        obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hy
        have hconst : ∀ i ∈ I.filter (fun j ↦ v j = v i₀),
            b i • v i = (w (v i₀) / (cnt (v i₀) : ℝ)) • v i₀ := fun i hi ↦ by
          obtain ⟨hiI, hvi⟩ := Finset.mem_filter.mp hi
          simp [b, hiI, hvi]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        change ((cnt (v i₀) : ℝ) * (w (v i₀) / (cnt (v i₀) : ℝ))) • v i₀ = w (v i₀) • v i₀
        rw [mul_div_cancel₀ _ (hcnt_pos i₀ hi₀).ne']
      _ = x := hwx

/-- In a finite-dimensional real normed space `E`, for a finite family `v : Fin m → E` and
`I : Finset (Fin m)`, there exists a nonnegative nonzero linear dependence `∑ i, c i • v i = 0`
supported on `I` if and only if `I` is nonempty and
`0 ∈ intrinsicInterior ℝ (convexHull ℝ (v '' I))`. -/
theorem exists_nonneg_linear_eq_zero_supp_iff_zero_mem_intrinsicInterior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (v : Fin m → E) (I : Finset (Fin m)) :
    (∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ c ≠ 0 ∧ Function.support c = (I : Set (Fin m)) ∧
        ∑ i : Fin m, c i • v i = 0) ↔
      I.Nonempty ∧ (0 : E) ∈ intrinsicInterior ℝ (convexHull ℝ (v '' (I : Set (Fin m)))) := by
  classical
  constructor
  · rintro ⟨c, hc_nn, hc0, hsupp, hsum⟩
    have hIne : I.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
      exact ⟨i, Finset.mem_coe.mp (hsupp ▸ hi)⟩
    have hci_pos : ∀ i ∈ I, 0 < c i := fun i hi ↦
      lt_of_le_of_ne (hc_nn i)
        (Ne.symm (Function.mem_support.mp (hsupp.symm ▸ Finset.mem_coe.mpr hi)))
    let S : ℝ := ∑ i ∈ I, c i
    have hS_pos : 0 < S := Finset.sum_pos hci_pos hIne
    let w : Fin m → ℝ := fun i ↦ if i ∈ I then c i / S else 0
    have hw_pos : ∀ i ∈ I, 0 < w i := fun i hi ↦ by
      simp only [w, hi, ↓reduceIte]; exact div_pos (hci_pos i hi) hS_pos
    have hw_sum : ∑ i ∈ I, w i = 1 := by
      calc
        ∑ i ∈ I, w i = ∑ i ∈ I, c i / S := Finset.sum_congr rfl fun i hi ↦ by simp [w, hi]
        _ = (∑ i ∈ I, c i) / S := (Finset.sum_div I c S).symm
        _ = 1 := div_self hS_pos.ne'
    have hw_vec : ∑ i ∈ I, w i • v i = 0 := by
      have hsub : ∑ i ∈ I, c i • v i = ∑ i : Fin m, c i • v i :=
        Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ by
          have hci0 : c i = 0 := Function.notMem_support.mp (by rw [hsupp]; exact hiI)
          simp [hci0]
      calc
        ∑ i ∈ I, w i • v i = ∑ i ∈ I, (c i / S) • v i :=
          Finset.sum_congr rfl fun i hi ↦ by simp [w, hi]
        _ = S⁻¹ • ∑ i ∈ I, c i • v i := by
          simp only [div_eq_inv_mul, ← smul_smul, ← Finset.smul_sum]
        _ = 0 := by rw [hsub, hsum, smul_zero]
    let C : Set E := convexHull ℝ (v '' (I : Set (Fin m)))
    have h0C : (0 : E) ∈ C := by
      rw [← hw_vec]
      exact (convex_convexHull ℝ _).sum_mem (fun i hi ↦ (hw_pos i hi).le) hw_sum
        (fun i hi ↦ subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
    refine ⟨hIne, TauCeti.mem_intrinsicInterior_iff_eventually.mpr
      ⟨subset_affineSpan ℝ C h0C, ?_⟩⟩
    let V : Submodule ℝ E := vectorSpan ℝ C
    have hV_eq : V = vectorSpan ℝ (v '' (I : Set (Fin m))) := by
      dsimp [V, C]
      rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    let H : Submodule ℝ (I → ℝ) :=
      { carrier := {α | ∑ i : I, α i = 0}
        add_mem' := fun {α β} hα hβ ↦ by
          simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hα hβ ⊢
          linarith
        zero_mem' := by simp
        smul_mem' := fun r {α} hα ↦ by
          simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hα ⊢
          rw [hα, mul_zero] }
    let L : (I → ℝ) →ₗ[ℝ] E :=
      { toFun := fun α ↦ ∑ i : I, α i • v i.1
        map_add' := fun α β ↦ by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r α ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, RingHom.id_apply] }
    obtain ⟨i₀, hi₀⟩ := hIne
    have hLV : ∀ α ∈ H, L α ∈ V := fun α hα ↦ by
      have h0sum : (∑ i : I, α i) = 0 := hα
      have hrew : L α = ∑ i : I, α i • (v i.1 - v i₀) := by
        change (∑ i : I, α i • v i.1) = ∑ i : I, α i • (v i.1 - v i₀)
        simp only [smul_sub, Finset.sum_sub_distrib]
        have hsum0 : (∑ i : I, α i • v i₀) = 0 := by
          rw [← Finset.sum_smul, h0sum, zero_smul]
        rw [hsum0, sub_zero]
      rw [hrew]
      refine V.sum_mem fun i _ ↦ V.smul_mem _ ?_
      exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ ⟨i.1, i.2, rfl⟩)
        (subset_convexHull ℝ _ ⟨i₀, hi₀, rfl⟩)
    let LHV : H →ₗ[ℝ] V := (L.domRestrict H).codRestrict V fun α ↦ hLV α.1 α.2
    have hLHV_surj : Function.Surjective LHV := by
      rw [← LinearMap.range_eq_top, eq_top_iff]
      rintro ⟨z, hzV⟩ -
      have hz_span : z ∈ vectorSpan ℝ (v '' (I : Set (Fin m))) := hV_eq ▸ hzV
      rw [vectorSpan_def] at hz_span
      have hz_img : z ∈ (L.domRestrict H).range := by
        refine Submodule.span_induction (p := fun y _ ↦ y ∈ (L.domRestrict H).range)
          ?_ (Submodule.zero_mem _)
          (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
          (fun r _ _ ha ↦ Submodule.smul_mem _ r ha) hz_span
        rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        let α : I → ℝ := Pi.single (⟨a, ha⟩ : I) 1 - Pi.single (⟨b, hb⟩ : I) 1
        have hαH : α ∈ H := by
          change (∑ i : I, α i) = 0
          simp [α, Finset.sum_sub_distrib]
        exact ⟨⟨α, hαH⟩, by
          change (∑ i : I, α i • v i.1) = v a -ᵥ v b
          simp [α, Pi.single_apply, sub_smul, Finset.sum_sub_distrib, vsub_eq_sub]⟩
      obtain ⟨α, hα⟩ := hz_img
      exact ⟨α, Subtype.ext hα⟩
    obtain ⟨σ_lin, hσ_lin⟩ := LinearMap.exists_rightInverse_of_surjective LHV
      (LinearMap.range_eq_top.mpr hLHV_surj)
    obtain ⟨Wcomp, hWcomp⟩ := Submodule.exists_isCompl V
    let π : E →ₗ[ℝ] V := V.projectionOnto Wcomp hWcomp
    let g : E →L[ℝ] (I → ℝ) :=
      (H.subtype.comp σ_lin).toContinuousLinearMap.comp π.toContinuousLinearMap
    have hg0 : g 0 = 0 := map_zero g
    have hev : ∀ᶠ y in nhds (0 : E), ∀ i : I, 0 ≤ w i.1 + g y i := by
      rw [Filter.eventually_all]
      intro i
      have hcont : Continuous (fun y : E ↦ w i.1 + g y i) :=
        continuous_const.add ((continuous_apply i).comp g.continuous)
      have hval0 : (0 : ℝ) < w i.1 + g 0 i := by simp [hg0, hw_pos i.1 i.2]
      exact (hcont.continuousAt.eventually (lt_mem_nhds hval0)).mono fun _ h ↦ h.le
    refine hev.mono fun y hy_nn hy_aff ↦ ?_
    have hyV : y ∈ V := by
      have hdir : y -ᵥ 0 ∈ (affineSpan ℝ C).direction :=
        AffineSubspace.vsub_mem_direction hy_aff (subset_affineSpan ℝ C h0C)
      rw [vsub_eq_sub, sub_zero, direction_affineSpan] at hdir
      exact hdir
    have hπy : π y = ⟨y, hyV⟩ := V.projectionOnto_apply_left hWcomp ⟨y, hyV⟩
    have hLgy : L (g y) = y := by
      have h1 : LHV (σ_lin ⟨y, hyV⟩) = ⟨y, hyV⟩ := LinearMap.congr_fun hσ_lin ⟨y, hyV⟩
      have h2 : L ((σ_lin ⟨y, hyV⟩ : H) : I → ℝ) = y := congr_arg Subtype.val h1
      simpa [g, hπy] using h2
    have hsum_gy : ∑ i : I, g y i = 0 := (σ_lin (π y)).2
    have hy_comb : y = ∑ i : I, (w i.1 + g y i) • v i.1 := by
      have hw_coe : ∑ i : I, w i.1 • v i.1 = 0 := by
        simpa [← Finset.sum_coe_sort I (fun i ↦ w i • v i)] using hw_vec
      calc
        y = 0 + L (g y) := by rw [hLgy, zero_add]
        _ = (∑ i : I, w i.1 • v i.1) + ∑ i : I, g y i • v i.1 := by rw [hw_coe]; rfl
        _ = ∑ i : I, (w i.1 + g y i) • v i.1 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (add_smul _ _ _).symm
    have hw_coe_sum : ∑ i : I, w i.1 = 1 := by
      simpa [← Finset.sum_coe_sort I w] using hw_sum
    have hsum_tot : ∑ i : I, (w i.1 + g y i) = 1 := by
      rw [Finset.sum_add_distrib, hw_coe_sum, hsum_gy, add_zero]
    rw [hy_comb]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hy_nn i) hsum_tot
      fun i _ ↦ subset_convexHull ℝ _ ⟨i.1, i.2, rfl⟩
  · rintro ⟨hIne, h0int⟩
    let C : Set E := convexHull ℝ (v '' (I : Set (Fin m)))
    have h0C : (0 : E) ∈ C := intrinsicInterior_subset h0int
    have hstep : ∀ j ∈ I, ∃ ε : ℝ, 0 < ε ∧ -(ε • v j) ∈ C := fun j hj ↦ by
      have hvj_dir : -v j ∈ (affineSpan ℝ C).direction := by
        rw [direction_affineSpan]
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ h0C (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
      have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior h0int hvj_dir
      obtain ⟨ε, hε_mem, hε_pos⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      exact ⟨ε, hε_pos, by simpa [smul_neg] using hε_mem⟩
    choose ε hε_pos hε_mem using hstep
    have hcoeff : ∀ (j : Fin m) (hj : j ∈ I),
        ∃ b : Fin m → ℝ, (∀ i, 0 ≤ b i) ∧ (∀ i ∉ I, b i = 0) ∧
          ∑ i ∈ I, b i • v i = -(ε j hj • v j) := fun j hj ↦ by
      obtain ⟨b, hb_nn, hb_supp, _, hb_sum⟩ := exists_convex_weights_on_finset (hε_mem j hj)
      exact ⟨b, hb_nn, hb_supp, hb_sum⟩
    choose b hb_nn hb_supp hb_eq using hcoeff
    let c : Fin m → ℝ := fun i ↦
      if hi : i ∈ I then ε i hi + ∑ j : I, b j.1 j.2 i else 0
    have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ by
      by_cases hi : i ∈ I
      · simp only [c, hi, ↓reduceDIte]
        exact add_nonneg (hε_pos i hi).le (Finset.sum_nonneg fun j _ ↦ hb_nn j.1 j.2 i)
      · simp [c, hi]
    have hsupp : Function.support c = (I : Set (Fin m)) := by
      ext i
      simp only [Function.mem_support, ne_eq, Finset.mem_coe, c]
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceDIte, iff_true]
        have hpos : 0 < ε i hi + ∑ j : I, b j.1 j.2 i :=
          add_pos_of_pos_of_nonneg (hε_pos i hi) (Finset.sum_nonneg fun j _ ↦ hb_nn j.1 j.2 i)
        exact hpos.ne'
      · simp [hi]
    have hc0 : c ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hIne
      exact Function.ne_iff.mpr ⟨i₀, by simpa [← Function.mem_support, hsupp] using hi₀⟩
    have hsum : ∑ i : Fin m, c i • v i = 0 := by
      have hsplit : ∑ i : Fin m, c i • v i = ∑ i ∈ I, c i • v i :=
        (Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ by simp [c, hiI]).symm
      rw [hsplit, ← Finset.sum_coe_sort I (fun i ↦ c i • v i)]
      have h1 : ∀ i : I, c i.1 • v i.1 =
          ε i.1 i.2 • v i.1 + ∑ j : I, b j.1 j.2 i.1 • v i.1 := fun i ↦ by
        simp only [c, i.2, ↓reduceDIte, add_smul, Finset.sum_smul]
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib, Finset.sum_comm]
      have hinner_zero : ∑ j : I, (ε j.1 j.2 • v j.1 + ∑ i : I, b j.1 j.2 i.1 • v i.1) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hsub := Finset.sum_coe_sort I (fun i ↦ b j.1 j.2 i • v i)
          rw [hsub, hb_eq j.1 j.2, add_neg_cancel]
      rw [← Finset.sum_add_distrib]
      exact hinner_zero
    exact ⟨c, hc_nn, hc0, hsupp, hsum⟩

/-- Specialization of `exists_nonneg_linear_eq_zero_supp_iff_zero_mem_intrinsicInterior` to the
columns `galeColPoint A` of `A : Matrix (Fin r) (Fin m) ℝ`. -/
theorem exists_nonneg_ker_eq_supp_iff_zero_mem_intrinsicInterior {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) (I : Finset (Fin m)) :
    (∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ c ≠ 0 ∧ Function.support c = (I : Set (Fin m)) ∧
        A *ᵥ c = 0) ↔
      I.Nonempty ∧
        (0 : EuclideanSpace ℝ (Fin r)) ∈
          intrinsicInterior ℝ (convexHull ℝ (galeColPoint A '' (I : Set (Fin m)))) := by
  have hconv : ∀ c : Fin m → ℝ,
      (∑ i : Fin m, c i • galeColPoint A i = 0) ↔ A *ᵥ c = 0 := fun c ↦ by
    rw [sum_smul_galeColPoint_eq_mulVec]
    exact ⟨fun h ↦ by ext j; simpa using congr_arg (fun x : EuclideanSpace ℝ (Fin r) ↦ x j) h,
      fun h ↦ by ext j; simp [h]⟩
  simpa only [hconv] using
    exists_nonneg_linear_eq_zero_supp_iff_zero_mem_intrinsicInterior (galeColPoint A) I

/-- **Polytope Gale Duality (Faces ↔ Nonnegative Kernel Vectors)**: let
`B : Matrix (Fin (d + 1)) (Fin m) ℝ` be a Gale transform of `A : Matrix (Fin r) (Fin m) ℝ`
(`r + (d + 1) = m`, `0 < m`, `∀ i, B 0 i = 1`). Then a subset `I : Finset (Fin m)` is the support
of a nonnegative nonzero vector in `ker A.mulVecLin` if and only if `I` is nonempty and there exists
a face `F` of `galePolytope B` missing precisely the column points indexed by `I`. -/
theorem exists_nonneg_ker_eq_supp_iff_exists_isFace {r d m : ℕ} (hm : r + (d + 1) = m)
    {A : Matrix (Fin r) (Fin m) ℝ} {B : Matrix (Fin (d + 1)) (Fin m) ℝ}
    (hAB : IsGaleTransform A B) (hm_pos : 0 < m) (hB0 : ∀ i : Fin m, B 0 i = 1)
    (I : Finset (Fin m)) :
    (∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ c ≠ 0 ∧ Function.support c = (I : Set (Fin m)) ∧
        A *ᵥ c = 0) ↔
      I.Nonempty ∧ ∃ F : Set (EuclideanSpace ℝ (Fin (d + 1))),
        Convex.IsFace (galePolytope B) F ∧ ∀ i, i ∈ I ↔ galeColPoint B i ∉ F := by
  have hspan_eq : Submodule.span ℝ (Set.range B.row) = LinearMap.ker A.mulVecLin :=
    ((isGaleTransform_iff_span_row_eq_ker hm hAB.1 B).mp hAB).2
  constructor
  · rintro ⟨c, hc_nn, hc0, hsupp, hAc⟩
    have hIne : I.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
      exact ⟨i, Finset.mem_coe.mp (hsupp ▸ hi)⟩
    refine ⟨hIne, ?_⟩
    by_cases hIuniv : I = Finset.univ
    · exact ⟨∅, Convex.isFace_empty _, fun i ↦ by simp [hIuniv]⟩
    · have hI_ne_univ : ∃ i₀ : Fin m, i₀ ∉ I := by
        by_contra hnone
        push Not at hnone
        exact hIuniv (Finset.eq_univ_iff_forall.mpr hnone)
      obtain ⟨i₀, hi₀⟩ := hI_ne_univ
      have hc_row : c ∈ Submodule.span ℝ (Set.range B.row) := by
        rw [hspan_eq]; exact hAc
      obtain ⟨y, hy⟩ := (mem_span_row_iff_exists_transpose_mulVec B c).mp hc_row
      let u : EuclideanSpace ℝ (Fin (d + 1)) := -WithLp.toLp 2 y
      let F : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
        {x ∈ galePolytope B | ∀ z ∈ galePolytope B, ⟪z, u⟫ ≤ ⟪x, u⟫}
      have hu_inner : ∀ i : Fin m, ⟪galeColPoint B i, u⟫ = -c i := fun i ↦ by
        simp only [u, inner_neg_right, inner_galeColPoint_eq]
        have := congr_fun hy i
        simpa [WithLp.ofLp] using congrArg Neg.neg this
      have hle_zero : ∀ x ∈ galePolytope B, ⟪x, u⟫ ≤ 0 := fun x hx ↦ by
        have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin (d + 1)) | ⟪z, u⟫ ≤ 0} := by
          convert (convex_Iic (0 : ℝ)).linear_preimage (innerSL ℝ u).toLinearMap using 1
          ext z; simp [real_inner_comm]
        refine convexHull_min ?_ hconv hx
        rintro _ ⟨i, rfl⟩
        simp only [Set.mem_ofPred_eq, hu_inner i, Left.neg_nonpos_iff]
        exact hc_nn i
      have hi₀_zero : ⟪galeColPoint B i₀, u⟫ = 0 := by
        have hci₀ : c i₀ = 0 := Function.notMem_support.mp (by rw [hsupp]; exact hi₀)
        rw [hu_inner i₀, hci₀, neg_zero]
      have hF_face : Convex.IsFace (galePolytope B) F := fun _ ↦
        ⟨innerSL ℝ u, by
          ext x
          simp only [F, Set.mem_ofPred_eq, innerSL_apply_apply, real_inner_comm u]⟩
      refine ⟨F, hF_face, fun i ↦ ?_⟩
      have hmemF : galeColPoint B i ∈ F ↔ c i = 0 := by
        simp only [F, Set.mem_ofPred_eq, galeColPoint_mem_galePolytope, true_and]
        refine ⟨fun hmax ↦ ?_, fun hci0 x hx ↦ ?_⟩
        · have h0 := hmax (galeColPoint B i₀) (galeColPoint_mem_galePolytope B i₀)
          rw [hi₀_zero, hu_inner i] at h0
          linarith [hc_nn i]
        · rw [hu_inner i, hci0, neg_zero]
          exact hle_zero x hx
      have hci_iff : i ∈ I ↔ c i ≠ 0 := by
        simp [← Finset.mem_coe, ← hsupp]
      rw [hmemF]
      exact hci_iff
  · rintro ⟨hIne, F, hF, hI⟩
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · have hIuniv : I = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ (hI i).mpr (by simp)
      refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, by ext; simp [hIuniv], ?_⟩
      · exact Function.ne_iff.mpr ⟨⟨0, hm_pos⟩, one_ne_zero⟩
      · have hrow0 : (fun _ : Fin m ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range B.row) := by
          have hrow_eq : B.row 0 = fun _ ↦ (1 : ℝ) := funext hB0
          rw [← hrow_eq]
          exact Submodule.subset_span ⟨0, rfl⟩
        rw [hspan_eq] at hrow0
        exact hrow0
    · obtain ⟨l, hl⟩ := hF hFne
      let u : EuclideanSpace ℝ (Fin (d + 1)) := (InnerProductSpace.toDual ℝ _).symm l
      have hu_eq : ∀ z, ⟪z, u⟫ = l z := fun z ↦ by
        rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
      have hu : F = {x ∈ galePolytope B | ∀ z ∈ galePolytope B, ⟪z, u⟫ ≤ ⟪x, u⟫} := by
        rw [hl]; ext x; simp only [Set.mem_ofPred_eq, hu_eq]
      obtain ⟨x₀, hx₀F⟩ := hFne
      let M : ℝ := ⟪x₀, u⟫
      let y : Fin (d + 1) → ℝ := Pi.single 0 M - WithLp.ofLp u
      let c : Fin m → ℝ := Bᵀ *ᵥ y
      have hc_ker : A *ᵥ c = 0 := by
        have hmem : c ∈ Submodule.span ℝ (Set.range B.row) :=
          (mem_span_row_iff_exists_transpose_mulVec B c).mpr ⟨y, rfl⟩
        rw [hspan_eq] at hmem
        exact hmem
      have hc_val : ∀ i : Fin m, c i = M - ⟪galeColPoint B i, u⟫ := fun i ↦ by
        simp only [c, y, Matrix.mulVec_sub]
        have h1 : (Bᵀ *ᵥ Pi.single 0 M) i = M := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply, hB0 i]
        have h2 : (Bᵀ *ᵥ WithLp.ofLp u) i = ⟪galeColPoint B i, u⟫ :=
          (inner_galeColPoint_eq B u i).symm
        change (Bᵀ *ᵥ Pi.single 0 M) i - (Bᵀ *ᵥ WithLp.ofLp u) i = _
        rw [h1, h2]
      have hx₀_max : ∀ z ∈ galePolytope B, ⟪z, u⟫ ≤ M := fun z hz ↦
        (Set.mem_ofPred_eq ▸ hu ▸ hx₀F).2 z hz
      have hF_char : ∀ z ∈ galePolytope B, z ∈ F ↔ ⟪z, u⟫ = M := fun z hz ↦ by
        rw [hu, Set.mem_ofPred_eq]
        refine ⟨fun ⟨_, hmax⟩ ↦ le_antisymm (hx₀_max z hz) (hmax x₀ (hF.subset hx₀F)),
          fun heq ↦ ⟨hz, fun w hw ↦ heq ▸ hx₀_max w hw⟩⟩
      have hc_nn : ∀ i : Fin m, 0 ≤ c i := fun i ↦ by
        rw [hc_val i, sub_nonneg]
        exact hx₀_max _ (galeColPoint_mem_galePolytope B i)
      have hsupp : Function.support c = (I : Set (Fin m)) := by
        ext i
        rw [Function.mem_support, Finset.mem_coe, hI i, hc_val i, sub_ne_zero, ne_comm]
        exact not_congr (hF_char _ (galeColPoint_mem_galePolytope B i)).symm
      have hc0 : c ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := hIne
        exact Function.ne_iff.mpr ⟨i₀, by simpa [← Function.mem_support, hsupp] using hi₀⟩
      exact ⟨c, hc_nn, hc0, hsupp, hc_ker⟩

/-- **Polytope Gale Duality (Relative-Interior Form)**: under `IsGaleTransform A B`
(`r + (d + 1) = m`, `0 < m`, `∀ i, B 0 i = 1`),
`0 ∈ intrinsicInterior ℝ (convexHull ℝ (galeColPoint A '' I))` (with `I.Nonempty`) if and only if
there exists a face `F` of `galePolytope B` missing precisely the column points indexed by `I`. -/
theorem zero_mem_intrinsicInterior_iff_exists_isFace {r d m : ℕ} (hm : r + (d + 1) = m)
    {A : Matrix (Fin r) (Fin m) ℝ} {B : Matrix (Fin (d + 1)) (Fin m) ℝ}
    (hAB : IsGaleTransform A B) (hm_pos : 0 < m) (hB0 : ∀ i : Fin m, B 0 i = 1)
    (I : Finset (Fin m)) :
    (I.Nonempty ∧
        (0 : EuclideanSpace ℝ (Fin r)) ∈
          intrinsicInterior ℝ (convexHull ℝ (galeColPoint A '' (I : Set (Fin m))))) ↔
      I.Nonempty ∧ ∃ F : Set (EuclideanSpace ℝ (Fin (d + 1))),
        Convex.IsFace (galePolytope B) F ∧ ∀ i, i ∈ I ↔ galeColPoint B i ∉ F :=
  (exists_nonneg_ker_eq_supp_iff_zero_mem_intrinsicInterior A I).symm.trans
    (exists_nonneg_ker_eq_supp_iff_exists_isFace hm hAB hm_pos hB0 I)

private lemma isFace_galePolytope_eq_convexHull_compl {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : Convex.IsFace (galePolytope B) F)
    {I : Finset (Fin m)} (hI : ∀ i, i ∈ I ↔ galeColPoint B i ∉ F) :
    F = convexHull ℝ (galeColPoint B '' (Iᶜ : Set (Fin m))) := by
  have hP := isPolytope_galePolytope B
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (hF.convex hP.convex))
  · rw [Convex.IsFace.eq_convexHull_extremePoints hP hF]
    refine convexHull_mono ?_
    rintro x ⟨hx_ext, hxF⟩
    obtain ⟨i, rfl⟩ := extremePoints_galePolytope_subset B hx_ext
    refine ⟨i, ?_, rfl⟩
    rw [Set.mem_compl_iff, Finset.mem_coe, hI i, not_not]
    exact hxF
  · rintro _ ⟨i, hi, rfl⟩
    rw [Set.mem_compl_iff, Finset.mem_coe, hI i, not_not] at hi
    exact hi

private lemma exists_not_mem_of_face_ne {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : Convex.IsFace (galePolytope B) F)
    (hFneP : F ≠ galePolytope B) :
    ∃ i : Fin m, galeColPoint B i ∉ F := by
  by_contra hnone
  push Not at hnone
  have hPsubF : galePolytope B ⊆ F := convexHull_min
    (by rintro _ ⟨i, rfl⟩; exact hnone i)
    (hF.convex (isPolytope_galePolytope B).convex)
  exact hFneP (Set.Subset.antisymm hF.subset hPsubF)

/-- **Polytope Gale Duality (Facets ↔ Positive Circuits)**: when `1 ≤ d`, `r + (d + 1) = m`,
`IsGaleTransform A B`, and `∀ i, B 0 i = 1`, a subset `I : Finset (Fin m)` is the support of a
positive circuit of `A` if and only if there exists a facet `F` of `galePolytope B` missing
precisely the column points indexed by `I`. -/
theorem exists_isPosCircuit_supp_iff_exists_isFacet {r d m : ℕ} (hm : r + (d + 1) = m)
    {A : Matrix (Fin r) (Fin m) ℝ} {B : Matrix (Fin (d + 1)) (Fin m) ℝ}
    (hAB : IsGaleTransform A B) (hB0 : ∀ i : Fin m, B 0 i = 1) (hd : 1 ≤ d)
    (I : Finset (Fin m)) :
    (∃ c : Fin m → ℝ, IsPosCircuit A c ∧ Function.support c = (I : Set (Fin m))) ↔
      ∃ F : Set (EuclideanSpace ℝ (Fin (d + 1))),
        Convex.IsFacet (galePolytope B) F ∧ ∀ i, i ∈ I ↔ galeColPoint B i ∉ F := by
  classical
  have hm_pos : 0 < m := by omega
  have hP := isPolytope_galePolytope B
  have hdimP : Convex.affineDim (galePolytope B) = d :=
    affineDim_galePolytope hm_pos B hAB.2.1 hB0
  constructor
  · rintro ⟨c, hc_pos, hsupp⟩
    obtain ⟨hIne, F, hF, hI⟩ :=
      (exists_nonneg_ker_eq_supp_iff_exists_isFace hm hAB hm_pos hB0 I).mp
        ⟨c, hc_pos.nonneg, hc_pos.isCircuit.ne_zero, hsupp, hc_pos.isCircuit.mulVec_eq_zero⟩
    have hFne : F.Nonempty := by
      by_contra hFempty
      rw [Set.not_nonempty_iff_eq_empty] at hFempty
      subst hFempty
      have hIuniv : I = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ (hI i).mpr (by simp)
      obtain ⟨v, hv⟩ : ((galePolytope B).extremePoints ℝ).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hPempty : galePolytope B = ∅ := by
          rw [hP.convexHull_extremePoints, hemp, convexHull_empty]
        exact (galePolytope_nonempty hm_pos B).ne_empty hPempty
      have hv_face : Convex.IsFace (galePolytope B) {v} :=
        (hP.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv)
      have hv_ne : ({v} : Set (EuclideanSpace ℝ (Fin (d + 1)))) ≠ galePolytope B := fun heq ↦ by
        have hdim0 : Convex.affineDim ({v} : Set (EuclideanSpace ℝ (Fin (d + 1)))) = 0 :=
          Convex.affineDim_singleton v
        rw [heq, hdimP] at hdim0
        omega
      obtain ⟨H, hH, -⟩ :=
        Convex.exists_isFacet_superset hP hv_face (Set.singleton_nonempty v) hv_ne
      let J : Finset (Fin m) := Finset.univ.filter (fun i ↦ galeColPoint B i ∉ H)
      have hJ_iff : ∀ i, i ∈ J ↔ galeColPoint B i ∉ H := fun i ↦ by simp [J]
      have hJne : J.Nonempty := by
        obtain ⟨i, hi⟩ := exists_not_mem_of_face_ne B hH.1 hH.2.2.1
        exact ⟨i, (hJ_iff i).mpr hi⟩
      obtain ⟨c', hc'_nn, hc'0, hc'supp, hc'ker⟩ :=
        (exists_nonneg_ker_eq_supp_iff_exists_isFace hm hAB hm_pos hB0 J).mpr
          ⟨hJne, H, hH.1, hJ_iff⟩
      have hc'sub : Function.support c' ⊆ Function.support c := by
        rw [hc'supp, hsupp, hIuniv]
        simp
      have hc'eq := hc_pos.isCircuit.minimal_support hc'0 hc'ker hc'sub
      rw [hc'supp, hsupp, hIuniv] at hc'eq
      obtain ⟨w, hw_ext, hwH⟩ : ∃ w ∈ (galePolytope B).extremePoints ℝ, w ∈ H := by
        by_contra hnone
        push Not at hnone
        have hHempty : H = ∅ := by
          rw [Convex.IsFace.eq_convexHull_extremePoints hP hH.1]
          have : (galePolytope B).extremePoints ℝ ∩ H = ∅ := by
            ext z; exact ⟨fun ⟨hz1, hz2⟩ ↦ hnone z hz1 hz2, False.elim⟩
          rw [this, convexHull_empty]
        exact hH.2.1.ne_empty hHempty
      obtain ⟨i₀, rfl⟩ := extremePoints_galePolytope_subset B hw_ext
      have hi₀J : i₀ ∉ J := by rw [hJ_iff]; exact not_not.mpr hwH
      have hi₀_mem : (i₀ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i₀
      have hi₀_coe : (i₀ : Fin m) ∈ ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := hi₀_mem
      rw [← hc'eq] at hi₀_coe
      exact hi₀J hi₀_coe
    have hFneP : F ≠ galePolytope B := fun heq ↦ by
      obtain ⟨i₀, hi₀⟩ := hIne
      exact ((hI i₀).mp hi₀) (heq ▸ galeColPoint_mem_galePolytope B i₀)
    obtain ⟨H, hH, hFH⟩ := Convex.exists_isFacet_superset hP hF hFne hFneP
    let J : Finset (Fin m) := Finset.univ.filter (fun i ↦ galeColPoint B i ∉ H)
    have hJ_iff : ∀ i, i ∈ J ↔ galeColPoint B i ∉ H := fun i ↦ by simp [J]
    have hJne : J.Nonempty := by
      obtain ⟨i, hi⟩ := exists_not_mem_of_face_ne B hH.1 hH.2.2.1
      exact ⟨i, (hJ_iff i).mpr hi⟩
    obtain ⟨c', hc'_nn, hc'0, hc'supp, hc'ker⟩ :=
      (exists_nonneg_ker_eq_supp_iff_exists_isFace hm hAB hm_pos hB0 J).mpr ⟨hJne, H, hH.1, hJ_iff⟩
    have hc'sub : Function.support c' ⊆ Function.support c := by
      rw [hc'supp, hsupp]
      intro i hi
      rw [Finset.mem_coe, hI i]
      rw [Finset.mem_coe, hJ_iff i] at hi
      exact fun hmem ↦ hi (hFH hmem)
    have hc'eq := hc_pos.isCircuit.minimal_support hc'0 hc'ker hc'sub
    have hJI : J = I := Finset.coe_injective (hc'supp ▸ hsupp ▸ hc'eq)
    have hHF : H = F := by
      rw [isFace_galePolytope_eq_convexHull_compl B hH.1 hJ_iff,
        isFace_galePolytope_eq_convexHull_compl B hF hI, hJI]
    exact ⟨F, hHF ▸ hH, hI⟩
  · rintro ⟨F, hF, hI⟩
    have hIne : I.Nonempty := by
      obtain ⟨i, hi⟩ := exists_not_mem_of_face_ne B hF.1 hF.2.2.1
      exact ⟨i, (hI i).mpr hi⟩
    obtain ⟨c, hc_nn, hc0, hsupp, hc_ker⟩ :=
      (exists_nonneg_ker_eq_supp_iff_exists_isFace hm hAB hm_pos hB0 I).mpr ⟨hIne, F, hF.1, hI⟩
    refine ⟨c, isPosCircuit_iff_minimal_nonneg.mpr ⟨hc_nn, hc0, hc_ker, ?_⟩, hsupp⟩
    intro c' hc'_nn hc'0 hc'ker hc'sub
    let J : Finset (Fin m) := Finset.univ.filter (fun i ↦ c' i ≠ 0)
    have hJsupp : Function.support c' = (J : Set (Fin m)) := by ext; simp [J]
    obtain ⟨-, G, hG, hJ⟩ :=
      (exists_nonneg_ker_eq_supp_iff_exists_isFace hm hAB hm_pos hB0 J).mp
        ⟨c', hc'_nn, hc'0, hJsupp, hc'ker⟩
    have hJI : J ⊆ I := by
      intro i hi
      exact Finset.mem_coe.mp (hsupp ▸ hc'sub (hJsupp ▸ Finset.mem_coe.mpr hi))
    have hFG : F ⊆ G := by
      rw [isFace_galePolytope_eq_convexHull_compl B hF.1 hI,
        isFace_galePolytope_eq_convexHull_compl B hG hJ]
      exact convexHull_mono (Set.image_mono fun i hi ↦ by
        simp only [Set.mem_compl_iff, Finset.mem_coe] at hi ⊢
        exact fun hiJ ↦ hi (hJI hiJ))
    have hGneP : G ≠ galePolytope B := fun heq ↦ by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc'0
      have hi₀J : i₀ ∈ J := Finset.mem_coe.mp (hJsupp ▸ hi₀)
      exact ((hJ i₀).mp hi₀J) (heq ▸ galeColPoint_mem_galePolytope B i₀)
    have hGne : G.Nonempty := hF.2.1.mono hFG
    have hGlt : Convex.affineDim G < Convex.affineDim (galePolytope B) :=
      Convex.affineDim_lt_of_isFace_ne hP.convex hG hGne hGneP
    have hFG_eq : F = G := by
      by_contra hFG_ne
      have hFfaceG : Convex.IsFace G F := hF.1.mono hG.subset hFG
      have hFlt : Convex.affineDim F < Convex.affineDim G :=
        Convex.affineDim_lt_of_isFace_ne (hG.convex hP.convex) hFfaceG hF.2.1 hFG_ne
      have := hF.2.2.2
      omega
    have hIJ_eq : I = J := Finset.ext fun i ↦ by rw [hI i, hJ i, hFG_eq]
    rw [hJsupp, hsupp, hIJ_eq]

/-- Under `IsGaleTransform A B` (`r + (d + 1) = m`, `∀ i, B 0 i = 1`, `1 ≤ d`), every positive
circuit `c` of `A` has support cardinality at most `r + 1` (equivalently `d ≤ (Iᶜ).card`). -/
theorem IsGaleTransform.card_compl_ge_of_isPosCircuit {r d m : ℕ} (hm : r + (d + 1) = m)
    {A : Matrix (Fin r) (Fin m) ℝ} {B : Matrix (Fin (d + 1)) (Fin m) ℝ}
    (hAB : IsGaleTransform A B) (hB0 : ∀ i : Fin m, B 0 i = 1) (hd : 1 ≤ d)
    {c : Fin m → ℝ} {I : Finset (Fin m)} (hc : IsPosCircuit A c)
    (hsupp : Function.support c = (I : Set (Fin m))) :
    d ≤ Iᶜ.card ∧ I.card ≤ r + 1 := by
  obtain ⟨F, hF, hI⟩ :=
    (exists_isPosCircuit_supp_iff_exists_isFacet hm hAB hB0 hd I).mp ⟨c, hc, hsupp⟩
  have hm_pos : 0 < m := by omega
  have hP := isPolytope_galePolytope B
  have hdimP : Convex.affineDim (galePolytope B) = d :=
    affineDim_galePolytope hm_pos B hAB.2.1 hB0
  have hge := Convex.affineDim_le_ncard_extremePoints_facet hP hF
  have hsub : F.extremePoints ℝ ⊆ galeColPoint B '' ((Iᶜ : Finset (Fin m)) : Set (Fin m)) := by
    intro x hx
    rw [hF.1.extremePoints_eq] at hx
    obtain ⟨i, rfl⟩ := extremePoints_galePolytope_subset B hx.1
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_compl, hI i, not_not]
    exact hx.2
  have hle : (F.extremePoints ℝ).ncard ≤ Iᶜ.card := by
    calc
      (F.extremePoints ℝ).ncard ≤
          (galeColPoint B '' ((Iᶜ : Finset (Fin m)) : Set (Fin m))).ncard :=
        Set.ncard_le_ncard hsub
      _ ≤ ((Iᶜ : Finset (Fin m)) : Set (Fin m)).ncard := Set.ncard_image_le
      _ = Iᶜ.card := Set.ncard_coe_finset Iᶜ
  have hcompl := Finset.card_compl_add_card I
  rw [Fintype.card_fin] at hcompl
  omega

end PolytopeGaleDuality

/-! ### 5. Repeated-Column Counterexample and Concrete Octahedron Witnesses -/

section Witnesses

private lemma rank_eq_of_submatrix_det_ne_zero {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ)
    (f : Fin r → Fin m) (hdet : (A.submatrix id f).det ≠ 0) : A.rank = r :=
  le_antisymm (Matrix.rank_le_height A)
    ((Fintype.card_fin r ▸ Matrix.rank_of_det_ne_zero hdet).symm.trans_le
      (Matrix.rank_submatrix_le A id f))

/-- **Repeated-column counterexample**: with `A = ![1, -1, 0]` and `B = ![![1, 1, 1], ![0, 0, 1]]`
(`IsGaleTransform A B`, `B 0 = 1`, `d = 1 ≥ 1`), the singleton
`F = convexHull ℝ (galeColPoint B '' Iᶜ)` for `I = {0, 2}` is a facet of `galePolytope B`, yet `I`
does NOT support any nonzero vector in `ker A.mulVecLin` (justifying the exact
`i ∈ I ↔ galeColPoint B i ∉ F` condition in `exists_isPosCircuit_supp_iff_exists_isFacet`). -/
theorem exists_isFacet_convexHull_compl_not_ker_support :
    ∃ (A : Matrix (Fin 1) (Fin 3) ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ) (I : Finset (Fin 3)),
      IsGaleTransform A B ∧ (∀ i, B 0 i = 1) ∧
      Convex.IsFacet (galePolytope B) (convexHull ℝ (galeColPoint B '' (Iᶜ : Set (Fin 3)))) ∧
      (¬ ∃ c : Fin 3 → ℝ, A *ᵥ c = 0 ∧ Function.support c = (I : Set (Fin 3))) := by
  let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, -1, 0]]
  let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![0, 0, 1]]
  let I : Finset (Fin 3) := {0, 2}
  have hArank : A.rank = 1 :=
    rank_eq_of_submatrix_det_ne_zero A ![0] (by norm_num [A, Matrix.det_fin_one])
  have hBrank : B.rank = 2 :=
    rank_eq_of_submatrix_det_ne_zero B ![0, 2] (by norm_num [B, Matrix.det_fin_two])
  have hABt : A * Bᵀ = 0 := by
    ext i j
    fin_cases i; fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
  have hAB : IsGaleTransform A B := ⟨hArank, hBrank, hABt⟩
  have hB0 : ∀ i : Fin 3, B 0 i = 1 := fun i ↦ by fin_cases i <;> simp [B]
  let F : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (galeColPoint B '' (Iᶜ : Set (Fin 3)))
  have hIc : (Iᶜ : Finset (Fin 3)) = {1} := by decide
  have hFeq : F = {galeColPoint B 1} := by
    have himg : galeColPoint B '' ((I : Set (Fin 3))ᶜ) = {galeColPoint B 1} := by
      rw [← Finset.coe_compl, hIc, Finset.coe_singleton, Set.image_singleton]
    simp [F, himg]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  have hFsupp : F = {x ∈ galePolytope B | ∀ y ∈ galePolytope B, ⟪y, u⟫ ≤ ⟪x, u⟫} := by
    rw [hFeq]
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      refine ⟨galeColPoint_mem_galePolytope B 1, fun y hy ↦ ?_⟩
      have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | ⟪z, u⟫ ≤ ⟪galeColPoint B 1, u⟫} := by
        convert (convex_Iic ⟪galeColPoint B 1, u⟫).linear_preimage (innerSL ℝ u).toLinearMap
          using 1
        ext z; simp [real_inner_comm]
      refine convexHull_min ?_ hconv hy
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [u, PiLp.inner_apply, galeColPoint, B]
    · rintro ⟨hxP, hmax⟩
      have h1 := hmax (galeColPoint B 1) (galeColPoint_mem_galePolytope B 1)
      have h0le : ⟪x, u⟫ ≤ 0 := by
        have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | ⟪z, u⟫ ≤ 0} := by
          convert (convex_Iic (0 : ℝ)).linear_preimage (innerSL ℝ u).toLinearMap using 1
          ext z; simp [real_inner_comm]
        exact convexHull_min (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [u, PiLp.inner_apply, B])
          hconv hxP
      have h1val : ⟪galeColPoint B 1, u⟫ = 0 := by simp [u, PiLp.inner_apply, B]
      have hx0 : x 0 = 1 := galePolytope_subset_hyperplane B hB0 hxP
      have hx_nn : 0 ≤ x 1 := by
        have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} := by
          intro a ha b hb s t _ _ _
          simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
          nlinarith
        exact convexHull_min (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [B]) hconv hxP
      have hx1_inner : ⟪x, u⟫ = -x 1 := by simp [u, PiLp.inner_apply]
      have hx1 : x 1 = 0 := by linarith
      ext j; fin_cases j <;> simp [B, hx0, hx1]
  have hFface : Convex.IsFace (galePolytope B) F := fun _ ↦
    ⟨innerSL ℝ u, by rw [hFsupp]; ext x; simp [innerSL_apply_apply, real_inner_comm u]⟩
  have hdimP : Convex.affineDim (galePolytope B) = 1 :=
    affineDim_galePolytope (by norm_num) B hBrank hB0
  have hdimF : Convex.affineDim F = 0 := by
    rw [hFeq]; exact Convex.affineDim_singleton _
  have hFneP : F ≠ galePolytope B := fun heq ↦ by
    have := congrArg Convex.affineDim heq
    rw [hdimF, hdimP] at this
    omega
  have hFfacet : Convex.IsFacet (galePolytope B) F :=
    ⟨hFface, ⟨galeColPoint B 1, hFeq ▸ Set.mem_singleton _⟩, hFneP, by omega⟩
  refine ⟨A, B, I, hAB, hB0, hFfacet, fun ⟨c, hc_ker, hsupp⟩ ↦ ?_⟩
  have hrow0 : (A *ᵥ c) 0 = 0 := congr_fun hc_ker 0
  simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, neg_mul, zero_mul,
    add_zero] at hrow0
  have hc0 : c 0 ≠ 0 := by
    have : (0 : Fin 3) ∈ (I : Set (Fin 3)) := by simp [I]
    rwa [← hsupp, Function.mem_support] at this
  have hc1 : c 1 = 0 := by
    have : (1 : Fin 3) ∉ (I : Set (Fin 3)) := by decide
    rwa [← hsupp, Function.notMem_support] at this
  exact hc0 (by linarith)

/-- Gale matrix `octaA : Matrix (Fin 2) (Fin 6) ℝ` of the 3-dimensional regular octahedron. -/
def octaA : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of ![![1, 1, -1, -1, 0, 0], ![0, 0, 1, 1, -1, -1]]

/-- Homogeneous vertex matrix `octaB : Matrix (Fin 4) (Fin 6) ℝ` of the 3-dimensional regular
octahedron (`±e₁, ±e₂, ±e₃` lifted to `x 0 = 1`). -/
def octaB : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of
    ![ ![1, 1, 1, 1, 1, 1]
     , ![1, -1, 0, 0, 0, 0]
     , ![0, 0, 1, -1, 0, 0]
     , ![0, 0, 0, 0, 1, -1] ]

/-- Positive circuit `![1, 0, 1, 0, 1, 0]` of `octaA`, complementary to the triangular facet
`conv {-e₁, -e₂, -e₃}` of the regular octahedron. -/
def octaCircuit : Fin 6 → ℝ := ![1, 0, 1, 0, 1, 0]

/-- The `0`-th row of `octaB` is identically `1`. -/
theorem octaB_row_zero (i : Fin 6) : octaB 0 i = 1 := by
  fin_cases i <;> simp [octaB]

/-- `(octaA, octaB)` is a Gale transform pair (`2 + 4 = 6`). -/
theorem isGaleTransform_octa : IsGaleTransform octaA octaB := by
  have hArank : octaA.rank = 2 :=
    rank_eq_of_submatrix_det_ne_zero octaA ![0, 2] (by norm_num [octaA, Matrix.det_fin_two])
  have hBrank : octaB.rank = 4 := by
    refine rank_eq_of_submatrix_det_ne_zero octaB ![0, 1, 2, 4] ?_
    have hdet : (octaB.submatrix id ![0, 1, 2, 4]).det = -2 := by
      rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three, octaB]
      norm_num
    linarith
  have hABt : octaA * octaBᵀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [octaA, octaB, Matrix.mul_apply, Fin.sum_univ_six]
  exact ⟨hArank, hBrank, hABt⟩

/-- `octaCircuit` is a positive circuit of `octaA`. -/
theorem isPosCircuit_octaCircuit : IsPosCircuit octaA octaCircuit := by
  have hc_nn : ∀ i, 0 ≤ octaCircuit i := fun i ↦ by fin_cases i <;> norm_num [octaCircuit]
  have hc0 : octaCircuit ≠ 0 := fun h ↦ by
    have := congr_fun h 0; norm_num [octaCircuit] at this
  have hc_ker : octaA *ᵥ octaCircuit = 0 := by
    ext i; fin_cases i <;> simp [octaA, octaCircuit, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  refine isPosCircuit_iff_minimal_nonneg.mpr
    ⟨hc_nn, hc0, hc_ker, fun c' hc'_nn hc'0 hc'ker hsub ↦ ?_⟩
  have hsupp_octa : Function.support octaCircuit = ({0, 2, 4} : Finset (Fin 6)) := by
    ext i; fin_cases i <;> simp [octaCircuit]
  have hc'1 : c' 1 = 0 := by
    by_contra h
    have : (1 : Fin 6) ∈ ({0, 2, 4} : Finset (Fin 6)) :=
      Finset.mem_coe.mp (hsupp_octa ▸ hsub h)
    revert this; decide
  have hc'3 : c' 3 = 0 := by
    by_contra h
    have : (3 : Fin 6) ∈ ({0, 2, 4} : Finset (Fin 6)) :=
      Finset.mem_coe.mp (hsupp_octa ▸ hsub h)
    revert this; decide
  have hc'5 : c' 5 = 0 := by
    by_contra h
    have : (5 : Fin 6) ∈ ({0, 2, 4} : Finset (Fin 6)) :=
      Finset.mem_coe.mp (hsupp_octa ▸ hsub h)
    revert this; decide
  have hrow0 := congr_fun hc'ker 0
  have hrow1 := congr_fun hc'ker 1
  simp only [octaA, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
    hc'1, hc'3, hc'5] at hrow0 hrow1
  have hc'02 : c' 0 = c' 2 := by linarith
  have hc'24 : c' 2 = c' 4 := by linarith
  have hpos : c' 0 ≠ 0 := by
    intro h0
    have h2 : c' 2 = 0 := by linarith
    have h4 : c' 4 = 0 := by linarith
    exact hc'0 (funext fun i ↦ by fin_cases i <;> assumption)
  rw [hsupp_octa]
  ext i
  fin_cases i <;> simp [hc'1, hc'3, hc'5, hpos, ← hc'02, ← hc'24]

/-- Negative witness: `(1, 1, 1, 1, 1, 1)` is a strictly positive vector in `ker octaA.mulVecLin`,
yet is NOT a circuit of `octaA`. -/
theorem not_isCircuit_ones_octaA : ¬ IsCircuit octaA (fun _ : Fin 6 ↦ 1) := by
  intro hc
  have hker : octaA *ᵥ octaCircuit = 0 := isPosCircuit_octaCircuit.isCircuit.mulVec_eq_zero
  have hne0 : octaCircuit ≠ 0 := isPosCircuit_octaCircuit.isCircuit.ne_zero
  have heq := hc.minimal_support hne0 hker (fun _ _ ↦ by simp)
  have h1 : (1 : Fin 6) ∈ Function.support (fun _ : Fin 6 ↦ (1 : ℝ)) := by simp
  rw [← heq, Function.mem_support] at h1
  norm_num [octaCircuit] at h1

/-- Dual positive cocircuit witness on `octaB` via circuit–cocircuit duality. -/
theorem isPosCocircuit_octaCircuit_dual : IsPosCocircuit octaB octaCircuit :=
  (isGaleTransform_octa.isPosCircuit_iff_isPosCocircuit (by norm_num) octaCircuit).mp
    isPosCircuit_octaCircuit

/-- Concrete octahedron facet witness: the complementary set `{1, 3, 5}` of `octaCircuit` spans a
facet of the 3-dimensional regular octahedron `galePolytope octaB`. -/
theorem exists_isFacet_octa :
    ∃ F : Set (EuclideanSpace ℝ (Fin 4)),
      Convex.IsFacet (galePolytope octaB) F ∧
        ∀ i : Fin 6, i ∈ ({0, 2, 4} : Finset (Fin 6)) ↔ galeColPoint octaB i ∉ F := by
  have hsupp : Function.support octaCircuit = ({0, 2, 4} : Finset (Fin 6)) := by
    ext i; fin_cases i <;> simp [octaCircuit]
  exact (exists_isPosCircuit_supp_iff_exists_isFacet (by norm_num : 2 + (3 + 1) = 6)
    isGaleTransform_octa octaB_row_zero (by norm_num : 1 ≤ 3) {0, 2, 4}).mp
    ⟨octaCircuit, isPosCircuit_octaCircuit, hsupp⟩

end Witnesses

end OrientedMatroid

