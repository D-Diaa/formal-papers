module

public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Convex.FanDissection

import PaperLib.Analysis.PolyhedralBanach.Polytope
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import PaperLib.Geometry.Polygon.InteriorSector

/-!
# Origin-Symmetric Planar Polygons, Antipodal Ear Deletion, and Polytope Realization

Combinatorial and convex geometry of origin-symmetric planar $2n$-gons, antipodal vertex-pair
deletion, and polytope realization in oriented two-dimensional real inner product spaces:

* **Antipodal index involution & origin-symmetric $2n$-gons** (`PaperLib.Polygon.antipode`,
  `PaperLib.Polygon.IsOriginSymmetric`): fixed-point-free involution $\tau_n \colon \mathrm{Fin}(2n)
  \simeq \mathrm{Fin}(2n)$ commuting with `finRotate (2 * n)`, origin-symmetric $2n$-gons
  $P(\tau_n(i)) = -P(i)$, central symmetry of `vertexSet` and `hull ℝ`, and vanishing centroid.
* **Antipodal vertex-pair deletion** (`PaperLib.Polygon.eraseAntipodalEmb`,
  `PaperLib.Polygon.eraseAntipodal`): order embedding $\mathrm{Fin}(2n) \hookrightarrow_o
  \mathrm{Fin}(2(n+1))$ omitting $\{k, \tau_{n+1}(k)\}$, preserving origin symmetry, strict
  positive convexity ($n \ge 2$), and yielding exact two-ear hull area decrement
  $\omega_{\mathfrak{o}}(p_k - p_{k^-}, p_{k^+} - p_k)$.
* **Planar polytope realization**
  (`PaperLib.ConvexBody.exists_isStrictlyPosConvex_isOriginSymmetric_polygon`): every
  origin-symmetric convex polytope $K \subseteq E$ with $0 \in \mathrm{int}(K)$ is `P.hull ℝ` for a
  strictly positively convex origin-symmetric $2n$-gon ($n \ge 2$) with
  `P.vertexSet = K.extremePoints ℝ`.

## Main declarations

* `PaperLib.Polygon.antipode`, `PaperLib.Polygon.IsOriginSymmetric`,
  `PaperLib.Polygon.eraseAntipodalEmb`, `PaperLib.Polygon.eraseAntipodal`,
  `PaperLib.Polygon.hullBody`, `PaperLib.Polygon.IsStrictlyPosConvex.hullBody`.
* `PaperLib.Polygon.two_le_of_isStrictlyPosConvex_even`,
  `PaperLib.Polygon.IsStrictlyPosConvex.zero_mem_interior_hull_of_isOriginSymmetric`,
  `PaperLib.Polygon.IsStrictlyPosConvex.areaForm_pos_of_lt_half`,
  `PaperLib.Polygon.IsStrictlyPosConvex.areaForm_iterate_rotate_pos_of_lt_half`,
  `PaperLib.Polygon.IsStrictlyPosConvex.isStrictlyPosConvex_eraseAntipodal`,
  `PaperLib.Polygon.IsOriginSymmetric.signedArea_sub_signedArea_eraseAntipodal`,
  `PaperLib.Polygon.IsStrictlyPosConvex.euclideanHausdorffMeasure_real_hull_sub_eraseAntipodal`,
  `PaperLib.Polygon.IsStrictlyPosConvex.measureReal_hull_sub_eraseAntipodal`.
* `PaperLib.ConvexBody.exists_isStrictlyPosConvex_isOriginSymmetric_polygon`,
  `PaperLib.ConvexBody.exists_isStrictlyPosConvex_isOriginSymmetric_polygon_euclidean`.
* `PaperLib.Polygon.planarSymmSquare`, `PaperLib.Polygon.planarSymmHexagon`.
-/

public section

open EuclideanGeometry MeasureTheory Module Set
open scoped ENNReal EuclideanGeometry Pointwise Real RealInnerProductSpace

namespace PaperLib.Polygon

open _root_.Polygon

/-! ### 1. Antipodal index involution -/

section Antipode

private def antipodeFun (n : ℕ) (i : Fin (2 * n)) : Fin (2 * n) :=
  if h : i.val < n then ⟨i.val + n, by omega⟩ else ⟨i.val - n, by omega⟩

private lemma antipodeFun_involutive (n : ℕ) : Function.Involutive (antipodeFun n) := fun i ↦ by
  dsimp [antipodeFun]; split_ifs with h₁ h₂ h₃ <;>
    [dsimp at h₂; (ext; dsimp); (ext; dsimp); (have := i.isLt; dsimp at h₃)] <;> omega

/-- The **antipodal index involution** $\tau_n \colon \mathrm{Fin}(2n) \simeq \mathrm{Fin}(2n)$
mapping $i \mapsto i + n$ if $i < n$ and $i \mapsto i - n$ if $n \le i$. -/
def antipode (n : ℕ) : Fin (2 * n) ≃ Fin (2 * n) where
  toFun := antipodeFun n
  invFun := antipodeFun n
  left_inv := antipodeFun_involutive n
  right_inv := antipodeFun_involutive n

/-- Definitional unfolding of `PaperLib.Polygon.antipode` on `i : Fin (2 * n)`. -/
theorem antipode_def (n : ℕ) (i : Fin (2 * n)) :
    antipode n i = if h : i.val < n then ⟨i.val + n, by omega⟩ else ⟨i.val - n, by omega⟩ := by
  rfl

/-- `PaperLib.Polygon.antipode n` equals its own inverse equivalence. -/
@[simp, grind =] theorem antipode_symm (n : ℕ) : (antipode n).symm = antipode n := by rfl

/-- Applying `PaperLib.Polygon.antipode n` twice returns `i`. -/
@[simp, grind =] theorem antipode_antipode (n : ℕ) (i : Fin (2 * n)) :
    antipode n (antipode n i) = i := (antipode n).left_inv i

/-- `PaperLib.Polygon.antipode n` is involutive. -/
theorem antipode_involutive (n : ℕ) : Function.Involutive (antipode n) := antipode_antipode n

/-- Value of `antipode n i` when `i.val < n`. -/
@[simp, grind =] theorem antipode_val_of_lt {n : ℕ} {i : Fin (2 * n)} (hi : i.val < n) :
    (antipode n i).val = i.val + n := by rw [antipode_def, dite_eq_left hi]

/-- Value of `antipode n i` when `n ≤ i.val`. -/
@[simp, grind =] theorem antipode_val_of_le {n : ℕ} {i : Fin (2 * n)} (hi : n ≤ i.val) :
    (antipode n i).val = i.val - n := by rw [antipode_def, dite_eq_right (not_lt.mpr hi)]

/-- Value of `antipode n i` modulo `2 * n`: `(antipode n i).val = (i.val + n) % (2 * n)`. -/
theorem antipode_val_eq_mod (n : ℕ) (i : Fin (2 * n)) :
    (antipode n i).val = (i.val + n) % (2 * n) := by
  rcases lt_or_ge i.val n with hi | hi
  · rw [antipode_val_of_lt hi, Nat.mod_eq_of_lt (by omega)]
  · rw [antipode_val_of_le hi, show i.val + n = (i.val - n) + 2 * n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by have := i.isLt; omega)]

/-- `PaperLib.Polygon.antipode n` has no fixed points. -/
@[simp] theorem antipode_ne_self (n : ℕ) (i : Fin (2 * n)) : antipode n i ≠ i := by
  intro h; have hv := congrArg Fin.val h
  rcases lt_or_ge i.val n with hi | hi
  · rw [antipode_val_of_lt hi] at hv; omega
  · rw [antipode_val_of_le hi] at hv; omega

/-- `PaperLib.Polygon.antipode n` commutes with `finRotate (2 * n)`. -/
@[grind =] theorem antipode_finRotate (n : ℕ) (i : Fin (2 * n)) :
    antipode n (finRotate (2 * n) i) = finRotate (2 * n) (antipode n i) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hrot (j : Fin (2 * (m + 1))) :
        (finRotate (2 * (m + 1)) j).val = (j.val + 1) % (2 * (m + 1)) := by
      have : NeZero (2 * (m + 1)) := ⟨by omega⟩
      rw [finRotate_apply, Fin.val_add]; simp [Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) by omega)]
    ext; rw [antipode_val_eq_mod, hrot, hrot, antipode_val_eq_mod]
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact congrArg (· % (2 * (m + 1))) (by omega)

/-- `PaperLib.Polygon.antipode n` commutes with `(finRotate (2 * n)).symm`. -/
@[grind =] theorem antipode_finRotate_symm (n : ℕ) (i : Fin (2 * n)) :
    antipode n ((finRotate (2 * n)).symm i) = (finRotate (2 * n)).symm (antipode n i) :=
  (finRotate (2 * n)).injective (by
    rw [Equiv.apply_symm_apply, ← antipode_finRotate, Equiv.apply_symm_apply])

end Antipode

/-! ### 2. Origin-symmetric $2n$-gons -/

section OriginSymmetric

/-- A $2n$-gon `P : Polygon E (2 * n)` is **origin-symmetric** if `P (antipode n i) = -P i` for all
`i : Fin (2 * n)`. -/
def IsOriginSymmetric {E : Type*} [Neg E] {n : ℕ} (P : Polygon E (2 * n)) : Prop :=
  ∀ i : Fin (2 * n), P (antipode n i) = -P i

/-- Definitional unfolding of `PaperLib.Polygon.IsOriginSymmetric`. -/
theorem isOriginSymmetric_def {E : Type*} [Neg E] {n : ℕ} (P : Polygon E (2 * n)) :
    IsOriginSymmetric P = ∀ i : Fin (2 * n), P (antipode n i) = -P i := by rfl

/-- Characterization of `PaperLib.Polygon.IsOriginSymmetric` via antipodal vertex negation. -/
@[grind =] theorem isOriginSymmetric_iff {E : Type*} [Neg E] {n : ℕ} {P : Polygon E (2 * n)} :
    IsOriginSymmetric P ↔ ∀ i : Fin (2 * n), P (antipode n i) = -P i := Iff.rfl

/-- For an origin-symmetric $2n$-gon, `P (antipode n i) = -P i`. -/
theorem IsOriginSymmetric.apply_antipode {E : Type*} [Neg E] {n : ℕ} {P : Polygon E (2 * n)}
    (hP : IsOriginSymmetric P) (i : Fin (2 * n)) : P (antipode n i) = -P i := hP i

/-- Cyclic vertex rotation preserves and reflects `PaperLib.Polygon.IsOriginSymmetric`. -/
@[grind =] theorem isOriginSymmetric_rotate_iff {E : Type*} [Neg E] {n : ℕ}
    (P : Polygon E (2 * n)) : IsOriginSymmetric P.rotate ↔ IsOriginSymmetric P := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h ((finRotate (2 * n)).symm i)
    rwa [rotate_apply, rotate_apply, ← antipode_finRotate, Equiv.apply_symm_apply] at hi
  · rw [rotate_apply, rotate_apply, ← antipode_finRotate]; exact h (finRotate (2 * n) i)

/-- Iterated cyclic rotation preserves `PaperLib.Polygon.IsOriginSymmetric`. -/
theorem IsOriginSymmetric.iterate_rotate {E : Type*} [Neg E] {n : ℕ} {P : Polygon E (2 * n)}
    (hP : IsOriginSymmetric P) (r : ℕ) : IsOriginSymmetric (Polygon.rotate^[r] P) := by
  induction r generalizing P with
  | zero => exact hP
  | succ r ih =>
    rw [Function.iterate_succ_apply]; exact ih ((isOriginSymmetric_rotate_iff P).mpr hP)

/-- Mapping an origin-symmetric $2n$-gon by a linear map preserves origin symmetry. -/
theorem IsOriginSymmetric.map_linearMap {R E F : Type*} [Semiring R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F] {n : ℕ} {P : Polygon E (2 * n)} (hP : IsOriginSymmetric P)
    (f : E →ₗ[R] F) : IsOriginSymmetric (P.map f) := fun i ↦ by
  rw [map_apply, map_apply, hP.apply_antipode, map_neg]

/-- Mapping an origin-symmetric $2n$-gon by a continuous linear map preserves origin symmetry. -/
theorem IsOriginSymmetric.map_continuousLinearMap {R E F : Type*} [Semiring R]
    [TopologicalSpace E] [AddCommGroup E] [Module R E]
    [TopologicalSpace F] [AddCommGroup F] [Module R F] {n : ℕ} {P : Polygon E (2 * n)}
    (hP : IsOriginSymmetric P) (f : E →L[R] F) : IsOriginSymmetric (P.map f) :=
  hP.map_linearMap f.toLinearMap

/-- Mapping an origin-symmetric $2n$-gon by a continuous linear equivalence preserves origin
symmetry. -/
theorem IsOriginSymmetric.map_continuousLinearEquiv {R E F : Type*} [Semiring R]
    [TopologicalSpace E] [AddCommGroup E] [Module R E]
    [TopologicalSpace F] [AddCommGroup F] [Module R F] {n : ℕ} {P : Polygon E (2 * n)}
    (hP : IsOriginSymmetric P) (f : E ≃L[R] F) : IsOriginSymmetric (P.map f) :=
  hP.map_continuousLinearMap f.toContinuousLinearMap

/-- The vertex set of an origin-symmetric $2n$-gon is closed under negation. -/
theorem IsOriginSymmetric.neg_mem_vertexSet {E : Type*} [Neg E] {n : ℕ} {P : Polygon E (2 * n)}
    (hP : IsOriginSymmetric P) {x : E} (hx : x ∈ P.vertexSet) : -x ∈ P.vertexSet := by
  obtain ⟨i, rfl⟩ := hx; exact ⟨antipode n i, hP.apply_antipode i⟩

/-- In a real vector space, `P.hull ℝ` of an origin-symmetric $2n$-gon is closed under negation. -/
theorem IsOriginSymmetric.neg_mem_hull {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {P : Polygon E (2 * n)} (hP : IsOriginSymmetric P) {x : E} (hx : x ∈ P.hull ℝ) :
    -x ∈ P.hull ℝ := by
  have hconv : Convex ℝ {z : E | -z ∈ P.hull ℝ} := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    change -(a • z₁ + b • z₂) ∈ P.hull ℝ
    rw [neg_add, ← smul_neg, ← smul_neg]; exact (P.convex_hull ℝ) hz₁ hz₂ ha hb hab
  exact convexHull_min
    (fun y hy ↦ show -y ∈ P.hull ℝ from P.vertexSet_subset_hull ℝ (hP.neg_mem_vertexSet hy))
    hconv hx

/-- In an additive commutative group, the vertex sum of an origin-symmetric $2n$-gon vanishes. -/
@[grind =] theorem IsOriginSymmetric.sum_vertices_eq_zero {E : Type*} [AddCommGroup E] {n : ℕ}
    {P : Polygon E (2 * n)} (hP : IsOriginSymmetric P) : ∑ i : Fin (2 * n), P i = 0 := by
  let S₁ : Finset (Fin (2 * n)) := Finset.univ.filter (fun i ↦ i.val < n)
  let S₂ : Finset (Fin (2 * n)) := Finset.univ.filter (fun i ↦ ¬ i.val < n)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * n) ↦ i.val < n)]
  change (∑ i ∈ S₁, P i) + (∑ j ∈ S₂, P j) = 0
  have hbij : ∑ j ∈ S₂, P j = ∑ i ∈ S₁, -P i := by
    refine (Finset.sum_nbij (antipode n) (fun i hi ↦ ?_) (antipode n).injective.injOn
      (fun j hj ↦ ?_) (fun i _ ↦ (hP.apply_antipode i).symm)).symm
    · simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [antipode_val_of_lt hi]; omega
    · simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      refine ⟨antipode n j, ?_, antipode_antipode n j⟩
      simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        antipode_val_of_le hj]; have := j.isLt; omega
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- For `1 ≤ n`, the vertex centroid of an origin-symmetric $2n$-gon is `0`. -/
@[grind =] theorem IsOriginSymmetric.centroid_eq_zero {E : Type*} [AddCommGroup E]
    [Module ℝ E] {n : ℕ} (hn : 1 ≤ n) {P : Polygon E (2 * n)} (hP : IsOriginSymmetric P) :
    (Finset.univ : Finset (Fin (2 * n))).centroid ℝ P = 0 := by
  have hne : (Finset.univ : Finset (Fin (2 * n))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [Finset.univ.centroid_eq_centerMass hne, Finset.centerMass_eq_of_sum_1 _ _
    (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ hne)]
  simp only [Finset.centroidWeights_apply, Finset.card_fin, ← Finset.smul_sum,
    hP.sum_vertices_eq_zero, smul_zero]

/-- Antipodal directed edges of an origin-symmetric $2n$-gon are opposite. -/
@[grind =] theorem IsOriginSymmetric.edgeVec_antipode {E : Type*} [AddCommGroup E] {n : ℕ}
    {P : Polygon E (2 * n)} (hP : IsOriginSymmetric P) (i : Fin (2 * n)) :
    P.edgeVec (antipode n i) = -P.edgeVec i := by
  rw [edgeVec_def, edgeVec_def, ← antipode_finRotate, hP.apply_antipode, hP.apply_antipode,
    vsub_eq_sub, vsub_eq_sub, neg_sub_neg, neg_sub]

end OriginSymmetric

/-! ### 3. Antipodal vertex-pair deletion -/

section EraseAntipodal

private lemma min_antipode_lt {n : ℕ} (k : Fin (2 * (n + 1))) :
    (min k (antipode (n + 1) k)).val < n + 1 := by
  rcases lt_or_ge k.val (n + 1) with hk | hk
  · exact (Fin.val_le_of_le (min_le_left _ _)).trans_lt hk
  · refine (Fin.val_le_of_le (min_le_right _ _)).trans_lt ?_
    rw [antipode_val_of_le hk]; have := k.isLt; omega

private lemma max_antipode_val {n : ℕ} (k : Fin (2 * (n + 1))) :
    (max k (antipode (n + 1) k)).val = (min k (antipode (n + 1) k)).val + (n + 1) := by
  rcases lt_or_ge k.val (n + 1) with hk | hk
  · have hlt : k ≤ antipode (n + 1) k := Fin.le_def.mpr (by rw [antipode_val_of_lt hk]; omega)
    rw [min_eq_left hlt, max_eq_right hlt, antipode_val_of_lt hk]
  · have hge : antipode (n + 1) k ≤ k := Fin.le_def.mpr (by rw [antipode_val_of_le hk]; omega)
    rw [min_eq_right hge, max_eq_left hge, antipode_val_of_le hk]; omega

private def eraseAntipodalFun {n : ℕ} (k : Fin (2 * (n + 1))) (j : Fin (2 * n)) :
    Fin (2 * (n + 1)) :=
  have ha : (min k (antipode (n + 1) k)).val < n + 1 := min_antipode_lt k
  if _ : j.val < (min k (antipode (n + 1) k)).val then ⟨j.val, by omega⟩
  else if _ : j.val < (min k (antipode (n + 1) k)).val + n then ⟨j.val + 1, by omega⟩
  else ⟨j.val + 2, by omega⟩

private lemma eraseAntipodalFun_val {n : ℕ} (k : Fin (2 * (n + 1))) (j : Fin (2 * n)) :
    (eraseAntipodalFun k j).val =
      if j.val < (min k (antipode (n + 1) k)).val then j.val
      else if j.val < (min k (antipode (n + 1) k)).val + n then j.val + 1
      else j.val + 2 := by simp only [eraseAntipodalFun]; split_ifs <;> rfl

/-- Strictly increasing order embedding `Fin (2 * n) ↪o Fin (2 * (n + 1))` omitting
`{k, antipode (n + 1) k}`. -/
def eraseAntipodalEmb {n : ℕ} (k : Fin (2 * (n + 1))) : Fin (2 * n) ↪o Fin (2 * (n + 1)) :=
  OrderEmbedding.ofStrictMono (eraseAntipodalFun k) fun i j hij ↦ by
    rw [Fin.lt_def] at hij ⊢; rw [eraseAntipodalFun_val, eraseAntipodalFun_val]; split_ifs <;> omega

/-- Explicit index value of `PaperLib.Polygon.eraseAntipodalEmb k j`. -/
theorem eraseAntipodalEmb_val {n : ℕ} (k : Fin (2 * (n + 1))) (j : Fin (2 * n)) :
    (eraseAntipodalEmb k j).val =
      if j.val < (min k (antipode (n + 1) k)).val then j.val
      else if j.val < (min k (antipode (n + 1) k)).val + n then j.val + 1
      else j.val + 2 := eraseAntipodalFun_val k j

/-- `PaperLib.Polygon.eraseAntipodalEmb` is invariant under replacing `k` by
`antipode (n + 1) k`. -/
@[simp, grind =] theorem eraseAntipodalEmb_antipode {n : ℕ} (k : Fin (2 * (n + 1))) :
    eraseAntipodalEmb (antipode (n + 1) k) = eraseAntipodalEmb k := by
  ext j; simp only [eraseAntipodalEmb_val, antipode_antipode, min_comm]

/-- `eraseAntipodalEmb k` never hits `k`. -/
theorem eraseAntipodalEmb_ne_self {n : ℕ} (k : Fin (2 * (n + 1))) (j : Fin (2 * n)) :
    eraseAntipodalEmb k j ≠ k := by
  intro heq; have hv := (eraseAntipodalEmb_val k j).symm.trans (congrArg Fin.val heq)
  have _ha := min_antipode_lt k
  have hkv : k.val = (min k (antipode (n + 1) k)).val ∨
      k.val = (min k (antipode (n + 1) k)).val + (n + 1) := by
    rcases le_total k (antipode (n + 1) k) with h | h
    · exact Or.inl (congrArg Fin.val (min_eq_left h)).symm
    · exact Or.inr ((congrArg Fin.val (max_eq_left h)).symm.trans (max_antipode_val k))
  split_ifs at hv <;> rcases hkv with hkv | hkv <;> omega

/-- `eraseAntipodalEmb k` never hits `antipode (n + 1) k`. -/
theorem eraseAntipodalEmb_ne_antipode {n : ℕ} (k : Fin (2 * (n + 1))) (j : Fin (2 * n)) :
    eraseAntipodalEmb k j ≠ antipode (n + 1) k := by
  rw [← eraseAntipodalEmb_antipode k]; exact eraseAntipodalEmb_ne_self (antipode (n + 1) k) j

/-- Every index outside `{k, antipode (n + 1) k}` lies in the range of `eraseAntipodalEmb k`. -/
theorem exists_eraseAntipodalEmb_eq {n : ℕ} {k i : Fin (2 * (n + 1))} (hik : i ≠ k)
    (hia : i ≠ antipode (n + 1) k) : ∃ j : Fin (2 * n), eraseAntipodalEmb k j = i := by
  have ha : (min k (antipode (n + 1) k)).val < n + 1 := min_antipode_lt k
  have hne_a : i.val ≠ (min k (antipode (n + 1) k)).val := fun h ↦ by
    rcases min_choice k (antipode (n + 1) k) with hm | hm
    · exact hik (Fin.ext (h.trans (congrArg Fin.val hm)))
    · exact hia (Fin.ext (h.trans (congrArg Fin.val hm)))
  have hne_b : i.val ≠ (min k (antipode (n + 1) k)).val + (n + 1) := fun h ↦ by
    have hmax := max_antipode_val k
    rcases max_choice k (antipode (n + 1) k) with hm | hm
    · exact hik (Fin.ext (h.trans (hmax.symm.trans (congrArg Fin.val hm))))
    · exact hia (Fin.ext (h.trans (hmax.symm.trans (congrArg Fin.val hm))))
  rcases lt_or_gt_of_ne hne_a with hlt_a | hgt_a
  · refine ⟨⟨i.val, by omega⟩, Fin.ext ?_⟩
    rw [eraseAntipodalEmb_val]; dsimp only; split_ifs <;> omega
  · rcases lt_or_gt_of_ne hne_b with hlt_b | hgt_b
    · refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
      rw [eraseAntipodalEmb_val]; dsimp only; split_ifs <;> omega
    · refine ⟨⟨i.val - 2, by have := i.isLt; omega⟩, Fin.ext ?_⟩
      rw [eraseAntipodalEmb_val]; dsimp only; split_ifs <;> omega

/-- `eraseAntipodalEmb k` intertwines `antipode n` and `antipode (n + 1)`. -/
@[simp, grind =] theorem eraseAntipodalEmb_comp_antipode {n : ℕ} (k : Fin (2 * (n + 1)))
    (j : Fin (2 * n)) :
    eraseAntipodalEmb k (antipode n j) = antipode (n + 1) (eraseAntipodalEmb k j) := by
  suffices hhalf : ∀ m : Fin (2 * n), m.val < n →
      eraseAntipodalEmb k (antipode n m) = antipode (n + 1) (eraseAntipodalEmb k m) by
    rcases lt_or_ge j.val n with hj | hj
    · exact hhalf j hj
    · have hj' : (antipode n j).val < n := by rw [antipode_val_of_le hj]; have := j.isLt; omega
      have h := hhalf (antipode n j) hj'; rw [antipode_antipode] at h
      exact (antipode (n + 1)).injective (by rw [antipode_antipode, ← h])
  intro m hm
  have ha : (min k (antipode (n + 1) k)).val < n + 1 := min_antipode_lt k
  have hem_lt : (eraseAntipodalEmb k m).val < n + 1 := by
    rw [eraseAntipodalEmb_val]; split_ifs <;> omega
  ext; rw [eraseAntipodalEmb_val, antipode_val_of_lt hm, antipode_val_of_lt hem_lt,
    eraseAntipodalEmb_val]; split_ifs <;> omega

/-- The **antipodal vertex-pair deletion** `eraseAntipodal P k : Polygon P_type (2 * n)` omitting
`{k, antipode (n + 1) k}` in cyclic order. -/
def eraseAntipodal {P_type : Type*} {n : ℕ} (P : Polygon P_type (2 * (n + 1)))
    (k : Fin (2 * (n + 1))) : Polygon P_type (2 * n) :=
  ⟨P.vertices ∘ eraseAntipodalEmb k⟩

/-- Definitional unfolding of `PaperLib.Polygon.eraseAntipodal`. -/
theorem eraseAntipodal_def {P_type : Type*} {n : ℕ} (P : Polygon P_type (2 * (n + 1)))
    (k : Fin (2 * (n + 1))) : eraseAntipodal P k = ⟨P.vertices ∘ eraseAntipodalEmb k⟩ := by rfl

/-- Evaluation of `PaperLib.Polygon.eraseAntipodal` at `j : Fin (2 * n)`. -/
@[simp, grind =] theorem eraseAntipodal_apply {P_type : Type*} {n : ℕ}
    (P : Polygon P_type (2 * (n + 1))) (k : Fin (2 * (n + 1))) (j : Fin (2 * n)) :
    eraseAntipodal P k j = P (eraseAntipodalEmb k j) := by rfl

/-- Deleting `antipode (n + 1) k` produces the same `2 * n`-gon as deleting `k`. -/
@[simp, grind =] theorem eraseAntipodal_antipode {P_type : Type*} {n : ℕ}
    (P : Polygon P_type (2 * (n + 1))) (k : Fin (2 * (n + 1))) :
    eraseAntipodal P (antipode (n + 1) k) = eraseAntipodal P k := by ext j; simp

/-- The vertex set of `eraseAntipodal P k` is `P '' (Set.univ \ {k, antipode (n + 1) k})`. -/
theorem vertexSet_eraseAntipodal {P_type : Type*} {n : ℕ} (P : Polygon P_type (2 * (n + 1)))
    (k : Fin (2 * (n + 1))) :
    (eraseAntipodal P k).vertexSet = P '' (Set.univ \ {k, antipode (n + 1) k}) := by
  ext x
  simp only [mem_vertexSet_iff, eraseAntipodal_apply, mem_image, mem_sdiff, mem_univ,
    mem_insert_iff, mem_singleton_iff, true_and, not_or]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨eraseAntipodalEmb k j,
    ⟨eraseAntipodalEmb_ne_self k j, eraseAntipodalEmb_ne_antipode k j⟩, hj⟩, ?_⟩
  rintro ⟨i, ⟨hik, hia⟩, rfl⟩
  obtain ⟨j, rfl⟩ := exists_eraseAntipodalEmb_eq hik hia; exact ⟨j, rfl⟩

/-- When `P` is vertex-injective, `(eraseAntipodal P k).vertexSet` omits `{P k, P (antipode k)}`.
-/
theorem vertexSet_eraseAntipodal_of_injective {P_type : Type*} {n : ℕ}
    {P : Polygon P_type (2 * (n + 1))} (hinj : Function.Injective P) (k : Fin (2 * (n + 1))) :
    (eraseAntipodal P k).vertexSet = P.vertexSet \ {P k, P (antipode (n + 1) k)} := by
  rw [vertexSet_eraseAntipodal, Set.image_sdiff hinj, image_univ, ← vertexSet_def]; simp

/-- `PaperLib.Polygon.eraseAntipodal` commutes with `Polygon.map`. -/
@[simp, grind =] theorem eraseAntipodal_map {P_type Q_type : Type*} {n : ℕ} (f : P_type → Q_type)
    (P : Polygon P_type (2 * (n + 1))) (k : Fin (2 * (n + 1))) :
    eraseAntipodal (P.map f) k = (eraseAntipodal P k).map f := by ext j; simp

/-- The vertex set of `eraseAntipodal P k` is contained in `P.vertexSet`. -/
theorem vertexSet_eraseAntipodal_subset {P_type : Type*} {n : ℕ}
    (P : Polygon P_type (2 * (n + 1))) (k : Fin (2 * (n + 1))) :
    (eraseAntipodal P k).vertexSet ⊆ P.vertexSet := by
  rintro _ ⟨j, rfl⟩; exact P.apply_mem_vertexSet (eraseAntipodalEmb k j)

/-- Deleting an antipodal vertex pair shrinks the polygonal convex hull. -/
theorem hull_eraseAntipodal_subset (R : Type*) {E : Type*} [Semiring R] [PartialOrder R]
    [AddCommMonoid E] [Module R E] {n : ℕ} (P : Polygon E (2 * (n + 1)))
    (k : Fin (2 * (n + 1))) : (eraseAntipodal P k).hull R ⊆ P.hull R :=
  convexHull_mono (vertexSet_eraseAntipodal_subset P k)

/-- Origin symmetry is preserved under `PaperLib.Polygon.eraseAntipodal`. -/
theorem IsOriginSymmetric.eraseAntipodal {E : Type*} [Neg E] {n : ℕ}
    {P : Polygon E (2 * (n + 1))} (hP : IsOriginSymmetric P) (k : Fin (2 * (n + 1))) :
    IsOriginSymmetric (eraseAntipodal P k) := fun j ↦ by
  rw [eraseAntipodal_apply, eraseAntipodal_apply, eraseAntipodalEmb_comp_antipode,
    hP.apply_antipode]

end EraseAntipodal

/-! ### 4. Polygonal `ConvexBody` bridge, half-cycle positivity, and antipodal ear deletion -/

section HullBody

/-- Every polygon in a real vector space has a polytopal convex hull (`Convex.IsPolytope`). -/
theorem isPolytope_hull {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ} (P : Polygon E m) :
    Convex.IsPolytope (P.hull ℝ) := by
  classical
  exact ⟨Finset.univ.image P, by
    rw [Finset.coe_image, Finset.coe_univ, image_univ, ← vertexSet_def, ← hull_def]⟩

section TopologicalHullBody

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- The `ConvexBody E` formed by `P.hull ℝ` of a nonempty (`[NeZero m]`) polygon. -/
def hullBody {m : ℕ} [NeZero m] (P : Polygon E m) : ConvexBody E :=
  ⟨P.hull ℝ, P.convex_hull ℝ, P.isCompact_hull, ⟨P 0, P.apply_mem_hull ℝ 0⟩⟩

/-- Definitional unfolding of `PaperLib.Polygon.hullBody`. -/
theorem hullBody_def {m : ℕ} [NeZero m] (P : Polygon E m) :
    hullBody P = ⟨P.hull ℝ, P.convex_hull ℝ, P.isCompact_hull, ⟨P 0, P.apply_mem_hull ℝ 0⟩⟩ := by
  rfl

/-- Carrier set of `hullBody P`. -/
@[simp, grind =] theorem coe_hullBody {m : ℕ} [NeZero m] (P : Polygon E m) :
    (hullBody P : Set E) = P.hull ℝ := by rfl

/-- Membership in `hullBody P` coincides with membership in `P.hull ℝ`. -/
@[simp, grind =] theorem mem_hullBody {m : ℕ} [NeZero m] {P : Polygon E m} {x : E} :
    x ∈ hullBody P ↔ x ∈ P.hull ℝ := Iff.rfl

/-- If `P : Polygon E (2 * n)` is origin-symmetric and `NeZero (2 * n)`, `hullBody P` is
origin-symmetric. -/
theorem IsOriginSymmetric.isOriginSymmetric_hullBody {n : ℕ} [NeZero (2 * n)]
    {P : Polygon E (2 * n)} (hP : IsOriginSymmetric P) : (hullBody P).IsOriginSymmetric :=
  ConvexBody.isOriginSymmetric_iff.mpr fun _ hx ↦ hP.neg_mem_hull hx

end TopologicalHullBody

end HullBody

section ConvexSymmetric2D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Any strictly positively convex $2n$-gon has `2 ≤ n` (at least `4` vertices). -/
theorem two_le_of_isStrictlyPosConvex_even {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {P : Polygon E (2 * n)} (hconv : P.IsStrictlyPosConvex o) : 2 ≤ n := by
  have h3 := hconv.three_le; omega

/-- Every vertex of a strictly positively convex origin-symmetric $2n$-gon is nonzero. -/
theorem IsStrictlyPosConvex.apply_ne_zero_of_isOriginSymmetric {o : Orientation ℝ E (Fin 2)}
    {n : ℕ} {P : Polygon E (2 * n)} (hconv : P.IsStrictlyPosConvex o)
    (hsym : IsOriginSymmetric P) (i : Fin (2 * n)) : P i ≠ 0 := fun h0 ↦
  antipode_ne_self n i (hconv.injective (by rw [hsym.apply_antipode, h0, neg_zero]))

/-- The origin `0` lies in `interior (P.hull ℝ)` for every strictly positively convex
origin-symmetric $2n$-gon `P`. -/
theorem IsStrictlyPosConvex.zero_mem_interior_hull_of_isOriginSymmetric
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {P : Polygon E (2 * n)}
    (hconv : P.IsStrictlyPosConvex o) (hsym : IsOriginSymmetric P) :
    (0 : E) ∈ interior (P.hull ℝ) := by
  have hn1 : 1 ≤ n := by have := two_le_of_isStrictlyPosConvex_even hconv; omega
  simpa [hsym.centroid_eq_zero hn1] using hconv.centroid_mem_interior_hull

/-- `0 ∈ interior (hullBody P : Set E)` when `P` is strictly positively convex and
origin-symmetric. -/
theorem zero_mem_interior_hullBody {o : Orientation ℝ E (Fin 2)} {n : ℕ} [NeZero (2 * n)]
    {P : Polygon E (2 * n)} (hconv : P.IsStrictlyPosConvex o) (hsym : IsOriginSymmetric P) :
    (0 : E) ∈ interior (hullBody P : Set E) :=
  IsStrictlyPosConvex.zero_mem_interior_hull_of_isOriginSymmetric hconv hsym

/-- Canonical `ConvexBody E` associated to any strictly positively convex polygon `P`. -/
def IsStrictlyPosConvex.hullBody {o : Orientation ℝ E (Fin 2)} {m : ℕ} {P : Polygon E m}
    (hconv : P.IsStrictlyPosConvex o) : ConvexBody E :=
  have : NeZero m := ⟨by have := hconv.three_le; omega⟩
  PaperLib.Polygon.hullBody P

/-- Carrier set of `IsStrictlyPosConvex.hullBody hconv`. -/
@[simp, grind =] theorem IsStrictlyPosConvex.coe_hullBody {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {P : Polygon E m} (hconv : P.IsStrictlyPosConvex o) :
    (IsStrictlyPosConvex.hullBody hconv : Set E) = P.hull ℝ := by rfl

/-- `IsStrictlyPosConvex.hullBody hconv` is origin-symmetric when `P` is an origin-symmetric
$2n$-gon. -/
theorem IsStrictlyPosConvex.isOriginSymmetric_hullBody {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {P : Polygon E (2 * n)} (hconv : P.IsStrictlyPosConvex o) (hsym : IsOriginSymmetric P) :
    (IsStrictlyPosConvex.hullBody hconv).IsOriginSymmetric :=
  ConvexBody.isOriginSymmetric_iff.mpr fun _ hx ↦ hsym.neg_mem_hull hx

/-- `0` lies in the interior of `IsStrictlyPosConvex.hullBody hconv` when `P` is an
origin-symmetric $2n$-gon. -/
theorem IsStrictlyPosConvex.zero_mem_interior_hullBody {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {P : Polygon E (2 * n)} (hconv : P.IsStrictlyPosConvex o) (hsym : IsOriginSymmetric P) :
    (0 : E) ∈ interior (IsStrictlyPosConvex.hullBody hconv : Set E) :=
  IsStrictlyPosConvex.zero_mem_interior_hull_of_isOriginSymmetric hconv hsym

/-- Extreme points of `IsStrictlyPosConvex.hullBody hconv` coincide with `P.vertexSet`. -/
@[grind =] theorem IsStrictlyPosConvex.extremePoints_hullBody {o : Orientation ℝ E (Fin 2)}
    {m : ℕ} {P : Polygon E m} (hconv : P.IsStrictlyPosConvex o) :
    (IsStrictlyPosConvex.hullBody hconv : Set E).extremePoints ℝ = P.vertexSet :=
  hconv.extremePoints_hull

private lemma rotate_iterate_apply {α : Type*} {m : ℕ} (P : Polygon α m) (r : ℕ) (i : Fin m) :
    (Polygon.rotate^[r] P) i = P ((finRotate m)^[r] i) := by
  induction r generalizing P i with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, rotate_apply]
    exact congrArg P (Function.iterate_succ_apply' (finRotate m) r i).symm

private lemma isStrictlyPosConvex_iterate_rotate {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {P : Polygon E m} (hconv : P.IsStrictlyPosConvex o) (r : ℕ) :
    (Polygon.rotate^[r] P).IsStrictlyPosConvex o := by
  induction r generalizing P with
  | zero => exact hconv
  | succ r ih =>
    rw [Function.iterate_succ_apply]; exact ih ((isStrictlyPosConvex_rotate_iff o P).mpr hconv)

private lemma val_iterate_finRotate {N : ℕ} (t : ℕ) (j : Fin N) :
    ((finRotate N)^[t] j).val = (j.val + t) % N := by
  have hpow : (finRotate N)^[t] j = (finRotate N ^ t) j := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ih]
  rw [hpow, Fin.coe_finRotate_pow]

private lemma areaForm_vsub_zero_pos_of_neZero {o : Orientation ℝ E (Fin 2)} {N : ℕ} [NeZero N]
    {P : Polygon E N} (hconv : P.IsStrictlyPosConvex o) {a b : Fin N} (ha : 0 < a.val)
    (hab : a < b) : 0 < o.areaForm (P a -ᵥ P 0) (P b -ᵥ P 0) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, N = M + 3 := ⟨N - 3, by have := hconv.three_le; omega⟩
  subst hM; exact hconv.areaForm_vsub_zero_pos ha hab

/-- Consecutive-edge area-form positivity for a strictly positively convex origin-symmetric
$2n$-gon `P`: `0 < o.areaForm (P i) (P (finRotate (2 * n) i))`. -/
theorem IsStrictlyPosConvex.areaForm_finRotate_pos_of_isOriginSymmetric
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {P : Polygon E (2 * n)}
    (hconv : P.IsStrictlyPosConvex o) (hsym : IsOriginSymmetric P) (i : Fin (2 * n)) :
    0 < o.areaForm (P i) (P (finRotate (2 * n) i)) := by
  have h0_int := IsStrictlyPosConvex.zero_mem_interior_hull_of_isOriginSymmetric hconv hsym
  rw [hconv.interior_hull_eq_iInter_openEdgeHalfPlane] at h0_int
  have hi := mem_openEdgeHalfPlane_iff.mp (mem_iInter.mp h0_int i)
  rw [edgeVec_def, vsub_eq_sub, vsub_eq_sub, zero_sub, map_sub, LinearMap.sub_apply, map_neg,
    map_neg, o.areaForm_apply_self, neg_zero, sub_zero,
    o.areaForm_swap (P (finRotate (2 * n) i)) (P i), neg_neg] at hi
  exact hi

/-- **Half-cycle area-form positivity from any starting vertex**: for every `i₀ : Fin (2 * n)` and
all `0 ≤ r < s < n`,
`0 < o.areaForm (P ((finRotate (2 * n))^[r] i₀)) (P ((finRotate (2 * n))^[s] i₀))`. -/
theorem IsStrictlyPosConvex.areaForm_iterate_rotate_pos_of_lt_half
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {P : Polygon E (2 * n)}
    (hconv : P.IsStrictlyPosConvex o) (hsym : IsOriginSymmetric P) (i₀ : Fin (2 * n))
    {r s : ℕ} (hrs : r < s) (hsn : s < n) :
    0 < o.areaForm (P ((finRotate (2 * n))^[r] i₀)) (P ((finRotate (2 * n))^[s] i₀)) := by
  have hn2 : 2 ≤ n := two_le_of_isStrictlyPosConvex_even hconv
  have : NeZero (2 * n) := ⟨by omega⟩
  let Q : Polygon E (2 * n) := Polygon.rotate^[i₀.val + r] P
  have hQ_conv := isStrictlyPosConvex_iterate_rotate hconv (i₀.val + r)
  have hQ_sym := hsym.iterate_rotate (i₀.val + r)
  let d : ℕ := s - r; let idxd : Fin (2 * n) := ⟨d, by omega⟩
  have hQ0 : Q 0 = P ((finRotate (2 * n))^[r] i₀) := by
    dsimp [Q]; rw [rotate_iterate_apply]; congr 1; ext
    rw [val_iterate_finRotate, val_iterate_finRotate, Fin.val_zero, zero_add]
  have hQd : Q idxd = P ((finRotate (2 * n))^[s] i₀) := by
    dsimp [Q]; rw [rotate_iterate_apply]; congr 1; ext
    rw [val_iterate_finRotate, val_iterate_finRotate]
    exact congrArg (· % (2 * n)) (by dsimp [idxd, d]; omega)
  rw [← hQ0, ← hQd]
  rcases eq_or_lt_of_le (show 1 ≤ d by omega) with hd1 | hd2
  · rw [show idxd = finRotate (2 * n) 0 from Fin.ext (by
      rw [Fin.coe_finRotate_of_add_one_lt (by simp; omega), Fin.val_zero]; dsimp [idxd]; omega)]
    exact IsStrictlyPosConvex.areaForm_finRotate_pos_of_isOriginSymmetric hQ_conv hQ_sym 0
  · let b : Fin (2 * n) := ⟨n, by omega⟩
    have hb_eq : b = antipode n 0 :=
      Fin.ext (by rw [antipode_val_of_lt (by simp; omega), Fin.val_zero, zero_add])
    have hfan := areaForm_vsub_zero_pos_of_neZero hQ_conv (a := idxd) (b := b)
      (by dsimp [idxd]; omega) (Fin.lt_def.mpr (by dsimp [idxd, b]; omega))
    rw [hb_eq, hQ_sym.apply_antipode, vsub_eq_sub, vsub_eq_sub,
      show -Q 0 - Q 0 = (-2 : ℝ) • Q 0 by module, map_sub, LinearMap.sub_apply, map_smul, map_smul,
      o.areaForm_apply_self, smul_zero, sub_zero, smul_eq_mul, o.areaForm_swap (Q idxd) (Q 0)]
      at hfan
    linarith

/-- **Half-cycle area-form positivity**: for `r s : Fin (2 * n)` with `r < s` and `s.val < n`,
`0 < o.areaForm (P r) (P s)`. -/
theorem IsStrictlyPosConvex.areaForm_pos_of_lt_half {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {P : Polygon E (2 * n)} (hconv : P.IsStrictlyPosConvex o) (hsym : IsOriginSymmetric P)
    {r s : Fin (2 * n)} (hrs : r < s) (hsn : s.val < n) : 0 < o.areaForm (P r) (P s) := by
  have hn2 : 2 ≤ n := two_le_of_isStrictlyPosConvex_even hconv
  have : NeZero (2 * n) := ⟨by omega⟩
  have hiter (t : Fin (2 * n)) : (finRotate (2 * n))^[t.val] 0 = t :=
    Fin.ext (by rw [val_iterate_finRotate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt t.isLt])
  simpa only [hiter r, hiter s] using
    IsStrictlyPosConvex.areaForm_iterate_rotate_pos_of_lt_half hconv hsym 0
      (r := r.val) (s := s.val) hrs hsn

/-! ### Antipodal ear deletion for $2(m + 1)$-gons ($2 \le m$) -/

private lemma val_finRotate_ite {N : ℕ} [NeZero N] (x : Fin N) :
    (finRotate N x).val = if x.val + 1 < N then x.val + 1 else 0 := by
  rcases N with _ | N'
  · exact (NeZero.ne 0 rfl).elim
  · split_ifs with hx
    · exact Fin.coe_finRotate_of_add_one_lt hx
    · have hlast : x = Fin.last N' := Fin.ext (by have := x.isLt; simp; omega)
      rw [hlast, finRotate_last, Fin.val_zero]

private lemma eraseAntipodalEmb_finRotate_dichotomy {m : ℕ} (hm : 2 ≤ m)
    (k : Fin (2 * (m + 1))) (j : Fin (2 * m)) :
    eraseAntipodalEmb k (finRotate (2 * m) j) =
        finRotate (2 * (m + 1)) (eraseAntipodalEmb k j) ∨
      ((finRotate (2 * (m + 1)) (eraseAntipodalEmb k j) = k ∨
          finRotate (2 * (m + 1)) (eraseAntipodalEmb k j) = antipode (m + 1) k) ∧
        eraseAntipodalEmb k (finRotate (2 * m) j) =
          finRotate (2 * (m + 1)) (finRotate (2 * (m + 1)) (eraseAntipodalEmb k j))) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have : NeZero (2 * (m + 1)) := ⟨by omega⟩
  have ha : (min k (antipode (m + 1) k)).val < m + 1 := min_antipode_lt k
  have hk_or : ∀ r : Fin (2 * (m + 1)),
      (r.val = (min k (antipode (m + 1) k)).val ∨
        r.val = (min k (antipode (m + 1) k)).val + (m + 1)) →
      r = k ∨ r = antipode (m + 1) k := fun r hr ↦ by
    have hmax := max_antipode_val k
    rcases hr with hr | hr
    · rcases min_choice k (antipode (m + 1) k) with hmin | hmin
      · exact Or.inl (Fin.ext (hr.trans (congrArg Fin.val hmin)))
      · exact Or.inr (Fin.ext (hr.trans (congrArg Fin.val hmin)))
    · rcases max_choice k (antipode (m + 1) k) with hmx | hmx
      · exact Or.inl (Fin.ext (hr.trans (hmax.symm.trans (congrArg Fin.val hmx))))
      · exact Or.inr (Fin.ext (hr.trans (hmax.symm.trans (congrArg Fin.val hmx))))
  set u := eraseAntipodalEmb k j; set v := eraseAntipodalEmb k (finRotate (2 * m) j)
  set r₁ := finRotate (2 * (m + 1)) u; set r₂ := finRotate (2 * (m + 1)) r₁
  suffices hval : v.val = r₁.val ∨
      ((r₁.val = (min k (antipode (m + 1) k)).val ∨
        r₁.val = (min k (antipode (m + 1) k)).val + (m + 1)) ∧ v.val = r₂.val) by
    exact hval.imp Fin.ext fun ⟨h2, h3⟩ ↦ ⟨hk_or r₁ h2, Fin.ext h3⟩
  have hu := eraseAntipodalEmb_val k j; have hv := eraseAntipodalEmb_val k (finRotate (2 * m) j)
  have hjr := val_finRotate_ite j; have hr1 := val_finRotate_ite u; have hr2 := val_finRotate_ite r₁
  rw [hjr] at hv; rw [hu] at hr1; rw [hr1] at hr2; rw [hv, hr1, hr2]; split_ifs at * <;> omega

/-- **Preservation of strict positive convexity under antipodal vertex-pair deletion**: if
`P : Polygon E (2 * (m + 1))` is strictly positively convex with `2 ≤ m`, then
`eraseAntipodal P k` is strictly positively convex. -/
theorem IsStrictlyPosConvex.isStrictlyPosConvex_eraseAntipodal {o : Orientation ℝ E (Fin 2)}
    {m : ℕ} (hm : 2 ≤ m) {P : Polygon E (2 * (m + 1))} (hconv : P.IsStrictlyPosConvex o)
    (k : Fin (2 * (m + 1))) : (eraseAntipodal P k).IsStrictlyPosConvex o := by
  have : NeZero (2 * (m + 1)) := ⟨by omega⟩
  refine ⟨by omega, fun j idx hj_ne hj_rot ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, eraseAntipodal_apply, eraseAntipodal_apply,
    eraseAntipodal_apply]
  have hwu : eraseAntipodalEmb k idx ≠ eraseAntipodalEmb k j :=
    (eraseAntipodalEmb k).injective.ne hj_ne
  have hwv : eraseAntipodalEmb k idx ≠ eraseAntipodalEmb k (finRotate (2 * m) j) :=
    (eraseAntipodalEmb k).injective.ne hj_rot
  rcases eraseAntipodalEmb_finRotate_dichotomy hm k j with hv_eq | ⟨hu_hit, hv_eq⟩
  · rw [hv_eq, ← edgeVec_def]
    exact mem_openEdgeHalfPlane_iff.mp (hconv.vertex_mem_openEdgeHalfPlane _ _ hwu (hv_eq ▸ hwv))
  · let u := eraseAntipodalEmb k j; let w := eraseAntipodalEmb k idx
    rw [hv_eq]
    have hw_not_rot : w ≠ finRotate (2 * (m + 1)) u := by
      rcases hu_hit with h_eq | h_eq
      · rw [h_eq]; exact eraseAntipodalEmb_ne_self k idx
      · rw [h_eq]; exact eraseAntipodalEmb_ne_antipode k idx
    let Q : Polygon E (2 * (m + 1)) := Polygon.rotate^[u.val] P
    have hQ_conv : Q.IsStrictlyPosConvex o := isStrictlyPosConvex_iterate_rotate hconv u.val
    let d : ℕ := if u.val ≤ w.val then w.val - u.val else w.val + 2 * (m + 1) - u.val
    have hd_lt : d < 2 * (m + 1) := by dsimp [d]; split_ifs <;> [have := w.isLt; skip] <;> omega
    have hrot1_val := val_finRotate_ite u
    have hrot2_val := val_finRotate_ite (finRotate (2 * (m + 1)) u)
    have hd_ge3 : 3 ≤ d := by
      have hu_lt := u.isLt; have hw_lt := w.isLt
      have hne0 : d ≠ 0 := fun h0 ↦ hwu (Fin.ext (by dsimp [d] at h0; split_ifs at h0 <;> omega))
      have hne1 : d ≠ 1 := fun h1 ↦ hw_not_rot (Fin.ext (by
        rw [hrot1_val]; dsimp [d] at h1; split_ifs at h1 ⊢ <;> omega))
      have hne2 : d ≠ 2 := fun h2 ↦ (hv_eq ▸ hwv) (Fin.ext (by
        rw [hrot2_val, hrot1_val]; dsimp [d] at h2; split_ifs at h2 ⊢ <;> omega))
      omega
    let a : Fin (2 * (m + 1)) := ⟨2, by omega⟩; let b : Fin (2 * (m + 1)) := ⟨d, hd_lt⟩
    have hfan := areaForm_vsub_zero_pos_of_neZero hQ_conv (a := a) (b := b)
      (by dsimp [a]; omega) (Fin.lt_def.mpr (by dsimp [a, b]; omega))
    have hQ0 : Q 0 = P u := by
      dsimp [Q]; rw [rotate_iterate_apply]; congr 1; apply Fin.ext
      rw [val_iterate_finRotate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt u.isLt]
    have hQa : Q a = P (finRotate (2 * (m + 1)) (finRotate (2 * (m + 1)) u)) := by
      dsimp [Q]; rw [rotate_iterate_apply]; congr 1; apply Fin.ext
      rw [val_iterate_finRotate, hrot2_val, hrot1_val]; dsimp [a]
      by_cases hlt : u.val + 2 < 2 * (m + 1)
      · rw [Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
      · rw [show 2 + u.val = (u.val + 2 - 2 * (m + 1)) + 2 * (m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by have := u.isLt; omega)]
        have := u.isLt; split_ifs <;> omega
    have hQb : Q b = P w := by
      dsimp [Q]; rw [rotate_iterate_apply]; congr 1; apply Fin.ext
      rw [val_iterate_finRotate]; dsimp [b, d]
      split_ifs with hle
      · rw [Nat.sub_add_cancel hle, Nat.mod_eq_of_lt w.isLt]
      · rw [show w.val + 2 * (m + 1) - u.val + u.val = w.val + 2 * (m + 1) by
          have := u.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
    rwa [hQ0, hQa, hQb] at hfan

/-- Deleting an antipodal vertex pair from a strictly positively convex origin-symmetric
`2 * (m + 1)`-gon (`2 ≤ m`) preserves `0 ∈ interior (hull ℝ)`. -/
theorem IsStrictlyPosConvex.zero_mem_interior_hull_eraseAntipodal {o : Orientation ℝ E (Fin 2)}
    {m : ℕ} (hm : 2 ≤ m) {P : Polygon E (2 * (m + 1))} (hconv : P.IsStrictlyPosConvex o)
    (hsym : IsOriginSymmetric P) (k : Fin (2 * (m + 1))) :
    (0 : E) ∈ interior ((eraseAntipodal P k).hull ℝ) :=
  IsStrictlyPosConvex.zero_mem_interior_hull_of_isOriginSymmetric
    (IsStrictlyPosConvex.isStrictlyPosConvex_eraseAntipodal hm hconv k) (hsym.eraseAntipodal k)

private lemma signedArea_eq_half_sum_areaForm {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    (P : Polygon E n) :
    P.signedArea o = 2⁻¹ * ∑ i : Fin n, o.areaForm (P i) (P (finRotate n i)) := by
  rw [P.signedArea_eq_shoelaceAt o 0, shoelaceAt_def]; simp

/-- **Exact two-ear signed-area decrement under antipodal deletion** (sum-and-chord form). -/
theorem IsOriginSymmetric.signedArea_sub_signedArea_eraseAntipodal_eq_add_sub
    (o : Orientation ℝ E (Fin 2)) {m : ℕ} (hm : 2 ≤ m) {P : Polygon E (2 * (m + 1))}
    (hsym : IsOriginSymmetric P) (k : Fin (2 * (m + 1))) :
    P.signedArea o - (PaperLib.Polygon.eraseAntipodal P k).signedArea o =
      o.areaForm (P ((finRotate (2 * (m + 1))).symm k)) (P k) +
        o.areaForm (P k) (P (finRotate (2 * (m + 1)) k)) -
        o.areaForm (P ((finRotate (2 * (m + 1))).symm k)) (P (finRotate (2 * (m + 1)) k)) := by
  classical
  have : NeZero (2 * m) := ⟨by omega⟩
  have : NeZero (2 * (m + 1)) := ⟨by omega⟩
  let σ := finRotate (2 * (m + 1)); let τ := antipode (m + 1); let ι := eraseAntipodalEmb k
  let f : Fin (2 * (m + 1)) → ℝ := fun i ↦ o.areaForm (P i) (P (σ i))
  let g : Fin (2 * m) → ℝ := fun j ↦ o.areaForm (P (ι j)) (P (ι (finRotate (2 * m) j)))
  have hf_ant : ∀ i : Fin (2 * (m + 1)), f (τ i) = f i := fun i ↦ by
    dsimp [f, τ, σ]; rw [← antipode_finRotate, hsym.apply_antipode, hsym.apply_antipode]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  let kPrev := σ.symm k; let kNext := σ k
  have hk_ne_τk : k ≠ τ k := (antipode_ne_self (m + 1) k).symm
  have hkPrev_ne_k : kPrev ≠ k := fun h ↦ by
    have h1 : k = σ k := (Equiv.apply_symm_apply σ k).symm.trans (congrArg σ h)
    exact TauCeti.add_one_ne_self (by omega) k (by rw [← finRotate_apply]; exact h1.symm)
  have hkPrev_ne_τk : kPrev ≠ τ k := fun h ↦ by
    have h1 : k.val = (σ (τ k)).val :=
      congrArg Fin.val ((Equiv.apply_symm_apply σ k).symm.trans (congrArg σ h))
    rw [val_finRotate_ite (τ k)] at h1
    rcases lt_or_ge k.val (m + 1) with hk | hk
    · rw [antipode_val_of_lt hk] at h1; split_ifs at h1 <;> omega
    · rw [antipode_val_of_le hk] at h1; have := k.isLt; split_ifs at h1 <;> omega
  obtain ⟨j₀, hj₀⟩ := exists_eraseAntipodalEmb_eq hkPrev_ne_k hkPrev_ne_τk
  have hj₀_ant : ι (antipode m j₀) = τ kPrev := by rw [eraseAntipodalEmb_comp_antipode, hj₀]
  have hj₀_ne : j₀ ≠ antipode m j₀ := (antipode_ne_self m j₀).symm
  have hrot_j₀ : ι (finRotate (2 * m) j₀) = kNext := by
    rcases eraseAntipodalEmb_finRotate_dichotomy hm k j₀ with hv | ⟨_, hv⟩
    · exfalso; dsimp [kPrev, σ] at hj₀; rw [hj₀, Equiv.apply_symm_apply] at hv
      exact eraseAntipodalEmb_ne_self k (finRotate (2 * m) j₀) hv
    · dsimp [kPrev, kNext, σ, ι] at hj₀ ⊢; rwa [hj₀, Equiv.apply_symm_apply] at hv
  have hrot_ant_j₀ : ι (finRotate (2 * m) (antipode m j₀)) = σ (τ k) := by
    dsimp [ι, σ, τ]
    rw [← antipode_finRotate, eraseAntipodalEmb_comp_antipode, hrot_j₀, antipode_finRotate]
  have hother : ∀ j : Fin (2 * m), j ≠ j₀ → j ≠ antipode m j₀ →
      ι (finRotate (2 * m) j) = σ (ι j) := fun j hj1 hj2 ↦ by
    rcases eraseAntipodalEmb_finRotate_dichotomy hm k j with hv | ⟨hhit, _⟩
    · exact hv
    · exfalso; rcases hhit with h_eq | h_eq
      · exact hj1 (ι.injective (σ.injective (by
          dsimp [ι, σ, kPrev] at hj₀ ⊢; rwa [hj₀, Equiv.apply_symm_apply])))
      · exact hj2 (ι.injective (σ.injective (by
          dsimp [ι, σ, τ, kPrev] at hj₀_ant ⊢
          rw [hj₀_ant, ← antipode_finRotate, Equiv.apply_symm_apply]; exact h_eq)))
  let S_bad : Finset (Fin (2 * (m + 1))) := {kPrev, k, τ kPrev, τ k}
  have hk_ne_τkPrev : k ≠ τ kPrev := fun h ↦
    hkPrev_ne_τk ((antipode_antipode (m + 1) kPrev).symm.trans (congrArg τ h.symm))
  have hkPrev_ne_τkPrev : kPrev ≠ τ kPrev := (antipode_ne_self (m + 1) kPrev).symm
  have hτkPrev_ne_τk : τ kPrev ≠ τ k := τ.injective.ne hkPrev_ne_k
  have hsum_bad : ∑ i ∈ S_bad, f i = 2 * (f kPrev + f k) := by
    dsimp only [S_bad]
    rw [Finset.sum_insert (by simp [hkPrev_ne_k, hkPrev_ne_τkPrev, hkPrev_ne_τk]),
      Finset.sum_insert (by simp [hk_ne_τkPrev, hk_ne_τk]),
      Finset.sum_insert (by simp [hτkPrev_ne_τk]), Finset.sum_singleton, hf_ant, hf_ant]; ring
  let J_bad : Finset (Fin (2 * m)) := {j₀, antipode m j₀}
  have hg_ant : g (antipode m j₀) = g j₀ := by
    dsimp [g]; rw [hj₀_ant, hrot_ant_j₀, hj₀, hrot_j₀]; dsimp [σ, τ, kNext]
    rw [← antipode_finRotate, hsym.apply_antipode, hsym.apply_antipode]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have hsum_Jbad : ∑ j ∈ J_bad, g j = 2 * o.areaForm (P kPrev) (P kNext) := by
    dsimp only [J_bad]; rw [Finset.sum_pair hj₀_ne, hg_ant]; dsimp [g]; rw [hj₀, hrot_j₀]; ring
  have hbij_rest : ∑ j ∈ Finset.univ \ J_bad, g j = ∑ i ∈ Finset.univ \ S_bad, f i := by
    refine Finset.sum_bij (fun j _ ↦ ι j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ ι.injective h)
      (fun i hi ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_sdiff, Finset.mem_univ, J_bad, S_bad, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or] at hj ⊢
      exact ⟨fun h ↦ hj.1 (ι.injective (h.trans hj₀.symm)), eraseAntipodalEmb_ne_self k j,
        fun h ↦ hj.2 (ι.injective (h.trans hj₀_ant.symm)), eraseAntipodalEmb_ne_antipode k j⟩
    · simp only [Finset.mem_sdiff, Finset.mem_univ, S_bad, J_bad, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or] at hi ⊢
      obtain ⟨j, rfl⟩ := exists_eraseAntipodalEmb_eq hi.2.1 hi.2.2.2
      exact ⟨j, ⟨fun h ↦ hi.1 (h ▸ hj₀), fun h ↦ hi.2.2.1 (h ▸ hj₀_ant)⟩, rfl⟩
    · simp only [Finset.mem_sdiff, Finset.mem_univ, J_bad, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or] at hj; dsimp [g, f]; rw [hother j hj.1 hj.2]
  have hsplit_N : ∑ i, f i = (∑ i ∈ S_bad, f i) + ∑ i ∈ Finset.univ \ S_bad, f i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S_bad), add_comm]
  have hsplit_M : ∑ j, g j = (∑ j ∈ J_bad, g j) + ∑ j ∈ Finset.univ \ J_bad, g j := by
    rw [← Finset.sum_sdiff (Finset.subset_univ J_bad), add_comm]
  rw [signedArea_eq_half_sum_areaForm, signedArea_eq_half_sum_areaForm]
  simp only [eraseAntipodal_apply]; change 2⁻¹ * ∑ i, f i - 2⁻¹ * ∑ j, g j = _
  rw [hsplit_N, hsplit_M, ← hbij_rest, hsum_bad, hsum_Jbad]
  dsimp [f, kPrev, kNext, σ]; rw [Equiv.apply_symm_apply]; ring

/-- **Exact two-ear signed-area decrement** (consecutive-edge wedge form). -/
theorem IsOriginSymmetric.signedArea_sub_signedArea_eraseAntipodal
    (o : Orientation ℝ E (Fin 2)) {m : ℕ} (hm : 2 ≤ m) {P : Polygon E (2 * (m + 1))}
    (hsym : IsOriginSymmetric P) (k : Fin (2 * (m + 1))) :
    P.signedArea o - (PaperLib.Polygon.eraseAntipodal P k).signedArea o =
      o.areaForm (P k - P ((finRotate (2 * (m + 1))).symm k))
        (P (finRotate (2 * (m + 1)) k) - P k) := by
  rw [IsOriginSymmetric.signedArea_sub_signedArea_eraseAntipodal_eq_add_sub o hm hsym k]
  set pPrev := P ((finRotate (2 * (m + 1))).symm k)
  simp only [map_sub, LinearMap.sub_apply, o.areaForm_apply_self, o.areaForm_swap pPrev (P k)]
  ring

/-- Deleting an antipodal vertex pair from a strictly positively convex origin-symmetric
`2 * (m + 1)`-gon (`2 ≤ m`) strictly decreases `signedArea`. -/
theorem IsStrictlyPosConvex.signedArea_eraseAntipodal_lt {o : Orientation ℝ E (Fin 2)}
    {m : ℕ} (hm : 2 ≤ m) {P : Polygon E (2 * (m + 1))} (hconv : P.IsStrictlyPosConvex o)
    (hsym : IsOriginSymmetric P) (k : Fin (2 * (m + 1))) :
    (eraseAntipodal P k).signedArea o < P.signedArea o := by
  rw [← sub_pos, IsOriginSymmetric.signedArea_sub_signedArea_eraseAntipodal o hm hsym k]
  set kPrev := (finRotate (2 * (m + 1))).symm k
  have hrot : finRotate (2 * (m + 1)) kPrev = k := Equiv.apply_symm_apply _ k
  have he1 : P k - P kPrev = P.edgeVec kPrev := by rw [edgeVec_def, hrot]; rfl
  have he2 : P (finRotate (2 * (m + 1)) k) - P k = P.edgeVec (finRotate (2 * (m + 1)) kPrev) := by
    rw [hrot, edgeVec_def]; rfl
  rw [he1, he2]; exact hconv.areaForm_edgeVec_pos kPrev

/-- **Euclidean Hausdorff hull area decrement under antipodal ear deletion**. -/
theorem IsStrictlyPosConvex.euclideanHausdorffMeasure_real_hull_sub_eraseAntipodal
    [MeasurableSpace E] [BorelSpace E] {o : Orientation ℝ E (Fin 2)} {m : ℕ} (hm : 2 ≤ m)
    {P : Polygon E (2 * (m + 1))} (hconv : P.IsStrictlyPosConvex o)
    (hsym : IsOriginSymmetric P) (k : Fin (2 * (m + 1))) :
    μHE[2].real (P.hull ℝ) - μHE[2].real ((eraseAntipodal P k).hull ℝ) =
      o.areaForm (P k - P ((finRotate (2 * (m + 1))).symm k))
        (P (finRotate (2 * (m + 1)) k) - P k) := by
  have hconv' := IsStrictlyPosConvex.isStrictlyPosConvex_eraseAntipodal hm hconv k
  rw [hconv.euclideanHausdorffMeasure_real_hull_eq_signedArea,
    hconv'.euclideanHausdorffMeasure_real_hull_eq_signedArea,
    IsOriginSymmetric.signedArea_sub_signedArea_eraseAntipodal o hm hsym k]

/-- **Lebesgue hull area decrement in `EuclideanSpace ℝ (Fin 2)` under antipodal ear deletion**. -/
theorem IsStrictlyPosConvex.measureReal_hull_sub_eraseAntipodal {m : ℕ} (hm : 2 ≤ m)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * (m + 1))}
    (hconv : P.IsStrictlyPosConvex stdPlaneOrientation) (hsym : IsOriginSymmetric P)
    (k : Fin (2 * (m + 1))) :
    volume.real (P.hull ℝ) - volume.real ((eraseAntipodal P k).hull ℝ) =
      stdPlaneOrientation.areaForm (P k - P ((finRotate (2 * (m + 1))).symm k))
        (P (finRotate (2 * (m + 1)) k) - P k) := by
  have hconv' := IsStrictlyPosConvex.isStrictlyPosConvex_eraseAntipodal hm hconv k
  rw [hconv.measureReal_hull_eq_signedArea, hconv'.measureReal_hull_eq_signedArea,
    IsOriginSymmetric.signedArea_sub_signedArea_eraseAntipodal stdPlaneOrientation hm hsym k]

end ConvexSymmetric2D

end PaperLib.Polygon

/-! ### 5. Realization of 2D origin-symmetric convex polytopes as $2n$-gons -/

namespace PaperLib.ConvexBody

open _root_.ConvexBody

section PolytopeRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

private noncomputable def polarCoordComplex (o : Orientation ℝ E (Fin 2)) : E ≃ₗᵢ[ℝ] ℂ :=
  (o.finOrthonormalBasis Nat.two_pos Fact.out).repr.trans
    Complex.orthonormalBasisOneI.repr.symm

private lemma areaForm_eq_im_conj_mul (o : Orientation ℝ E (Fin 2)) (x y : E) :
    o.areaForm x y = (starRingEnd ℂ (polarCoordComplex o x) * polarCoordComplex o y).im := by
  let b := o.finOrthonormalBasis Nat.two_pos Fact.out
  have hb : o.volumeForm = b.toBasis.det :=
    o.volumeForm_robust b (o.finOrthonormalBasis_orientation Nat.two_pos Fact.out)
  rw [o.areaForm_to_volumeForm, hb, Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, polarCoordComplex, LinearIsometryEquiv.trans_apply]
  have hrepr : ∀ z : E, (Complex.orthonormalBasisOneI.repr.symm (b.repr z)).re = b.repr z 0 ∧
      (Complex.orthonormalBasisOneI.repr.symm (b.repr z)).im = b.repr z 1 := fun z ↦ by
    have hz : b.repr z = !₂[b.repr z 0, b.repr z 1] := by ext i; fin_cases i <;> rfl
    rw [hz]
    have hsymm : Complex.orthonormalBasisOneI.repr.symm !₂[b.repr z 0, b.repr z 1] =
        (b.repr z 0 : ℂ) + (b.repr z 1 : ℂ) * Complex.I := by
      apply Complex.orthonormalBasisOneI.repr.injective
      rw [LinearIsometryEquiv.apply_symm_apply]; ext i; fin_cases i <;> simp
    rw [hsymm]; simp
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, (hrepr x).1, (hrepr x).2,
    (hrepr y).1, (hrepr y).2]; ring

private noncomputable def polarAngle (o : Orientation ℝ E (Fin 2)) (x : E) : ℝ :=
  Polygon.ccwAngle 1 (polarCoordComplex o x)

private lemma polarAngle_mem_Ico (o : Orientation ℝ E (Fin 2)) (x : E) :
    polarAngle o x ∈ Ico (0 : ℝ) (2 * π) :=
  ⟨Polygon.ccwAngle_nonneg _ _, Polygon.ccwAngle_lt_two_pi _ _⟩

private lemma polarAngle_smul_pos (o : Orientation ℝ E (Fin 2)) {r : ℝ} (hr : 0 < r) (x : E) :
    polarAngle o (r • x) = polarAngle o x := by
  dsimp [polarAngle]
  rw [map_smul, ← one_smul ℝ (1 : ℂ), Polygon.ccwAngle_smul zero_lt_one hr, one_smul]

private lemma polarAngle_neg_of_lt_pi (o : Orientation ℝ E (Fin 2)) {x : E} (hx : x ≠ 0)
    (hlt : polarAngle o x < π) : polarAngle o (-x) = polarAngle o x + π := by
  have hzx := (map_ne_zero_iff (polarCoordComplex o) (polarCoordComplex o).injective).mpr hx
  dsimp [polarAngle] at hlt ⊢; rw [map_neg]
  have hpi := Polygon.ccwAngle_neg_right hzx
  have hpi' : Polygon.ccwAngle (-polarCoordComplex o x) (polarCoordComplex o x) = π := by
    simpa using Polygon.ccwAngle_neg_right (neg_ne_zero.mpr hzx)
  by_cases hle : Polygon.ccwAngle 1 (polarCoordComplex o x) ≤
      Polygon.ccwAngle 1 (-polarCoordComplex o x)
  · linarith [Polygon.ccwAngle_add_ccwAngle one_ne_zero (neg_ne_zero.mpr hzx) hzx hle]
  · exfalso
    linarith [Polygon.ccwAngle_add_ccwAngle one_ne_zero hzx (neg_ne_zero.mpr hzx)
      (not_le.mp hle).le, Polygon.ccwAngle_nonneg 1 (-polarCoordComplex o x)]

private lemma polarAngle_neg_of_pi_le (o : Orientation ℝ E (Fin 2)) {x : E} (hx : x ≠ 0)
    (hge : π ≤ polarAngle o x) : polarAngle o (-x) = polarAngle o x - π := by
  have hx' : polarAngle o (-x) < π := by
    rcases eq_or_lt_of_le hge with heq | hgt
    · dsimp [polarAngle] at heq
      obtain ⟨r, hr, hrx⟩ := (Polygon.ccwAngle_eq_pi_iff one_ne_zero).mp heq.symm
      have hneg : polarAngle o (-x) = 0 := by
        dsimp [polarAngle]; rw [map_neg, hrx, neg_neg, ← one_smul ℝ (1 : ℂ),
          Polygon.ccwAngle_smul zero_lt_one hr, one_smul, Polygon.ccwAngle_self]
      linarith [Real.pi_pos]
    · dsimp [polarAngle] at hgt ⊢
      have him1 : (polarCoordComplex o x / 1).im < 0 := (Polygon.pi_lt_ccwAngle_iff 1 _).mp hgt
      rw [div_one] at him1; rw [map_neg]
      exact ((Polygon.ccwAngle_mem_Ioo_pi_iff 1 (-polarCoordComplex o x)).mpr (by simp [him1])).2
  have h := polarAngle_neg_of_lt_pi o (neg_ne_zero.mpr hx) hx'
  rw [neg_neg] at h; linarith

private lemma areaForm_pos_of_polarAngle_diff_mem_Ioo (o : Orientation ℝ E (Fin 2))
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (h0 : polarAngle o u < polarAngle o v) (hpi : polarAngle o v - polarAngle o u < π) :
    0 < o.areaForm u v := by
  have hzu := (map_ne_zero_iff (polarCoordComplex o) (polarCoordComplex o).injective).mpr hu
  have hzv := (map_ne_zero_iff (polarCoordComplex o) (polarCoordComplex o).injective).mpr hv
  have hadd := Polygon.ccwAngle_add_ccwAngle one_ne_zero hzv hzu h0.le
  change polarAngle o u + _ = polarAngle o v at hadd
  have him_div : 0 < (polarCoordComplex o v / polarCoordComplex o u).im :=
    (Polygon.ccwAngle_mem_Ioo_pi_iff _ _).mp ⟨by linarith, by linarith⟩
  rw [Complex.div_im, ← sub_div] at him_div
  have hnum := (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hzu)).mp him_div
  rw [areaForm_eq_im_conj_mul, Complex.mul_im, Complex.conj_re, Complex.conj_im]; linarith

private lemma polarAngle_mem_Ioo_of_pos_comb (o : Orientation ℝ E (Fin 2))
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (h0 : polarAngle o u < polarAngle o v) (hpi : polarAngle o v - polarAngle o u < π)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    polarAngle o u < polarAngle o (a • u + b • v) ∧
      polarAngle o (a • u + b • v) < polarAngle o v := by
  set w := a • u + b • v
  have huv_pos : 0 < o.areaForm u v := areaForm_pos_of_polarAngle_diff_mem_Ioo o hu hv h0 hpi
  have huw_pos : 0 < o.areaForm u w := by
    dsimp [w]; rw [map_add, map_smul, map_smul, o.areaForm_apply_self, smul_zero, zero_add,
      smul_eq_mul]; exact mul_pos hb huv_pos
  have hwv_pos : 0 < o.areaForm w v := by
    dsimp [w]; rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
      LinearMap.smul_apply, o.areaForm_apply_self, smul_zero, add_zero, smul_eq_mul]
    exact mul_pos ha huv_pos
  have hw : w ≠ 0 := fun h0w ↦ by rw [h0w, map_zero] at huw_pos; exact lt_irrefl 0 huw_pos
  have hzu := (map_ne_zero_iff (polarCoordComplex o) (polarCoordComplex o).injective).mpr hu
  have hzv := (map_ne_zero_iff (polarCoordComplex o) (polarCoordComplex o).injective).mpr hv
  have hzw := (map_ne_zero_iff (polarCoordComplex o) (polarCoordComplex o).injective).mpr hw
  have him_pos : ∀ {x y : E}, x ≠ 0 → 0 < o.areaForm x y →
      0 < (polarCoordComplex o y / polarCoordComplex o x).im := fun {x y} hx hxy ↦ by
    have hzx := (map_ne_zero_iff (polarCoordComplex o) (polarCoordComplex o).injective).mpr hx
    rw [areaForm_eq_im_conj_mul, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hxy
    rw [Complex.div_im, ← sub_div]; exact div_pos (by linarith) (Complex.normSq_pos.mpr hzx)
  have hccw_uw := (Polygon.ccwAngle_mem_Ioo_pi_iff _ _).mpr (him_pos hu huw_pos)
  have hccw_wv := (Polygon.ccwAngle_mem_Ioo_pi_iff _ _).mpr (him_pos hw hwv_pos)
  have hccw_uv : polarAngle o u + Polygon.ccwAngle (polarCoordComplex o u) (polarCoordComplex o v) =
      polarAngle o v := Polygon.ccwAngle_add_ccwAngle one_ne_zero hzv hzu h0.le
  have hsum_uv : Polygon.ccwAngle (polarCoordComplex o u) (polarCoordComplex o w) +
      Polygon.ccwAngle (polarCoordComplex o w) (polarCoordComplex o v) =
      Polygon.ccwAngle (polarCoordComplex o u) (polarCoordComplex o v) := by
    by_cases hle : Polygon.ccwAngle (polarCoordComplex o u) (polarCoordComplex o w) ≤
        Polygon.ccwAngle (polarCoordComplex o u) (polarCoordComplex o v)
    · exact Polygon.ccwAngle_add_ccwAngle hzu hzv hzw hle
    · exfalso
      have h1 := Polygon.ccwAngle_add_ccwAngle hzu hzw hzv (not_le.mp hle).le
      have hvw_ne : Polygon.ccwAngle (polarCoordComplex o v) (polarCoordComplex o w) ≠ 0 :=
        fun h0vw ↦ by rw [h0vw, add_zero] at h1; linarith [not_le.mp hle]
      linarith [Polygon.ccwAngle_add_symm hzv hzw hvw_ne]
  have hu_add_uw : polarAngle o w =
      polarAngle o u + Polygon.ccwAngle (polarCoordComplex o u) (polarCoordComplex o w) := by
    have hlt_2pi : Polygon.ccwAngle 1 (polarCoordComplex o u) +
        Polygon.ccwAngle (polarCoordComplex o u) (polarCoordComplex o w) < 2 * π := by
      change polarAngle o u + _ < 2 * π; linarith [(polarAngle_mem_Ico o v).2]
    by_cases hle : polarAngle o u ≤ polarAngle o w
    · exact (Polygon.ccwAngle_add_ccwAngle one_ne_zero hzw hzu hle).symm
    · exfalso; dsimp [polarAngle] at hle
      have h1 := Polygon.ccwAngle_add_ccwAngle one_ne_zero hzu hzw (not_le.mp hle).le
      have hwu_ne : Polygon.ccwAngle (polarCoordComplex o w) (polarCoordComplex o u) ≠ 0 :=
        fun h0wu ↦ by
          obtain ⟨r, hr, hru⟩ := (Polygon.ccwAngle_eq_zero_iff hzw hzu).mp h0wu
          have _h0' : Polygon.ccwAngle (polarCoordComplex o u) (polarCoordComplex o w) = 0 :=
            (Polygon.ccwAngle_eq_zero_iff hzu hzw).mpr
              ⟨r⁻¹, inv_pos.mpr hr, by rw [hru, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
          linarith [hccw_uw.1]
      linarith [Polygon.ccwAngle_add_symm hzw hzu hwu_ne,
        Polygon.ccwAngle_nonneg 1 (polarCoordComplex o w)]
  exact ⟨by linarith [hccw_uw.1], by linarith [hccw_wv.1]⟩

private lemma extremePoints_originSymmetric_props (o : Orientation ℝ E (Fin 2)) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (hsym : K.IsOriginSymmetric) :
    let V := (K : Set E).extremePoints ℝ
    (∀ v ∈ V, -v ∈ V) ∧ (∀ v ∈ V, v ≠ 0) ∧ Set.InjOn (polarAngle o) V := by
  let V := (K : Set E).extremePoints ℝ
  have h0_mem : (0 : E) ∈ (K : Set E) := interior_subset h0
  have hV_sub : V ⊆ (K : Set E) := extremePoints_subset
  have hV_neg : ∀ v ∈ V, -v ∈ V := fun v hv ↦ by
    rw [mem_extremePoints_iff_left] at hv ⊢
    refine ⟨hsym.neg_mem hv.1, fun x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    exact neg_eq_iff_eq_neg.mp (hv.2 (-x) (hsym.neg_mem hx) (-y) (hsym.neg_mem hy)
      ⟨a, b, ha, hb, hab, by rw [smul_neg, smul_neg, ← neg_add, hcomb, neg_neg]⟩)
  have h0_not_V : (0 : E) ∉ V := fun h0V ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    let e₀ : E := o.finOrthonormalBasis Nat.two_pos Fact.out 0
    have he₀_norm : ‖e₀‖ = 1 := (o.finOrthonormalBasis Nat.two_pos Fact.out).norm_eq_one 0
    have hp_mem : r • e₀ ∈ (K : Set E) := hr_sub (by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le,
        he₀_norm, mul_one])
    have hex := (mem_extremePoints_iff_left.mp h0V).2 (r • e₀) hp_mem (-(r • e₀))
      (hsym.neg_mem hp_mem) ⟨2⁻¹, 2⁻¹, by positivity, by positivity, by norm_num, by simp⟩
    exact smul_ne_zero hr_pos.ne' (norm_ne_zero_iff.mp (he₀_norm ▸ one_ne_zero)) hex
  have hV_ne0 : ∀ v ∈ V, v ≠ 0 := fun v hv h ↦ h0_not_V (h ▸ hv)
  refine ⟨hV_neg, hV_ne0, fun u hu w hw hθ ↦ ?_⟩
  have hzu := (map_ne_zero_iff (polarCoordComplex o) (polarCoordComplex o).injective).mpr
    (hV_ne0 u hu)
  have hzw := (map_ne_zero_iff (polarCoordComplex o) (polarCoordComplex o).injective).mpr
    (hV_ne0 w hw)
  have hccw0 : Polygon.ccwAngle (polarCoordComplex o u) (polarCoordComplex o w) = 0 := by
    have h := Polygon.ccwAngle_add_ccwAngle one_ne_zero hzw hzu hθ.le
    dsimp [polarAngle] at hθ; linarith
  obtain ⟨r, hr_pos, hrw⟩ := (Polygon.ccwAngle_eq_zero_iff hzu hzw).mp hccw0
  have hw_eq : w = r • u := (polarCoordComplex o).injective (by rw [map_smul, hrw])
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · exfalso
    have hext := (mem_extremePoints_iff_left.mp hw).2 0 h0_mem u (hV_sub hu)
      ⟨1 - r, r, sub_pos.mpr hlt, hr_pos, by ring, by simp [hw_eq]⟩
    exact (hV_ne0 w hw) hext.symm
  · exact (hw_eq.trans (one_smul ℝ u)).symm
  · exfalso
    have hu_eq : u = r⁻¹ • w := by rw [hw_eq, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    have hext := (mem_extremePoints_iff_left.mp hu).2 0 h0_mem w (hV_sub hw)
      ⟨1 - r⁻¹, r⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt), inv_pos.mpr hr_pos, by ring,
        by rw [smul_zero, zero_add, hu_eq]⟩
    exact (hV_ne0 u hu) hext.symm

private lemma isStrictlyPosConvex_of_sorted_extremePoints (o : Orientation ℝ E (Fin 2))
    (K : ConvexBody E) (h0_mem : (0 : E) ∈ (K : Set E)) {n : ℕ} (hn2 : 2 ≤ n)
    {P : Polygon E (2 * n)} (hp_in_V : ∀ i, P i ∈ (K : Set E).extremePoints ℝ)
    (hθ_strict : StrictMono (fun i : Fin (2 * n) ↦ polarAngle o (P i)))
    (hconsec_pos : ∀ i : Fin (2 * n), 0 < o.areaForm (P i) (P (finRotate (2 * n) i)))
    (hno_pos_comb : ∀ (i m : Fin (2 * n)), m ≠ i → m ≠ finRotate (2 * n) i →
      ∀ {t a b : ℝ}, 0 < t → 0 < a → 0 < b →
      t • P m ≠ a • P i + b • P (finRotate (2 * n) i)) : P.IsStrictlyPosConvex o := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hp_inj : Function.Injective P := fun _ _ h ↦
    hθ_strict.injective (congrArg (polarAngle o) h)
  refine ⟨by omega, fun i m hmi hmr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  set u := P i; set v := P (finRotate (2 * n) i); set q := P m
  let ℓ : E → ℝ := fun x ↦ o.areaForm (v - u) (x - u)
  have hℓ0 : 0 < ℓ 0 := by
    dsimp [ℓ]; rw [zero_sub, map_sub, LinearMap.sub_apply, map_neg, map_neg, o.areaForm_apply_self,
      neg_zero, sub_zero, o.areaForm_swap v u, neg_neg]; exact hconsec_pos i
  by_contra hnot_pos; have _hℓq : ℓ q ≤ 0 := not_lt.mp hnot_pos
  let t : ℝ := ℓ 0 / (ℓ 0 - ℓ q)
  have ht_pos : 0 < t := div_pos hℓ0 (by linarith)
  have ht_le1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  set w := t • q
  have hw_mem_K : w ∈ (K : Set E) := by
    rw [show w = (1 - t) • (0 : E) + t • q by simp [w]]
    exact K.convex h0_mem (extremePoints_subset (hp_in_V m)) (sub_nonneg.mpr ht_le1) ht_pos.le
      (by ring)
  have hℓw : ℓ w = 0 := by
    have hsub : t • q - u = (1 - t) • (0 - u) + t • (q - u) := by module
    dsimp [ℓ, w]; rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change (1 - t) * ℓ 0 + t * ℓ q = 0; dsimp [t]; have : ℓ 0 - ℓ q ≠ 0 := by linarith
    field_simp; ring
  have huv_ne : v - u ≠ 0 := sub_ne_zero.mpr <| hp_inj.ne fun hrot_eq ↦
    TauCeti.add_one_ne_self (by omega) i (by rwa [← finRotate_apply])
  obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, w = (1 - s) • u + s • v := by
    have hdep := Fintype.not_linearIndependent_iff.mp
      (o.areaForm_ne_zero_iff_linearIndependent.not.mp (not_not.mpr hℓw))
    obtain ⟨c, hc_sum, hc_ne⟩ := hdep; rw [Fin.sum_univ_two] at hc_sum
    have hc1_ne : c 1 ≠ 0 := fun hc1 ↦ by
      rw [hc1, zero_smul, add_zero] at hc_sum
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hc_sum).resolve_right huv_ne
      obtain ⟨j, hj⟩ := hc_ne; fin_cases j <;> contradiction
    have hw_sub : w - u = (-c 0 / c 1) • (v - u) := smul_right_injective E hc1_ne (by
      dsimp only; rw [smul_smul, mul_div_cancel₀ _ hc1_ne, neg_smul]
      exact eq_neg_of_add_eq_zero_right hc_sum)
    exact ⟨-c 0 / c 1, by rw [← add_sub_cancel u w, hw_sub]; module⟩
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · have hne : 1 - s ≠ 0 := by linarith
    have hu_comb : (1 - s)⁻¹ • w + (-s / (1 - s)) • v = u := by
      rw [hs_eq, show (1 - s)⁻¹ • ((1 - s) • u + s • v) + (-s / (1 - s)) • v =
        ((1 - s)⁻¹ * (1 - s)) • u + ((1 - s)⁻¹ * s + (-s / (1 - s))) • v by module,
        inv_mul_cancel₀ hne, one_smul, show (1 - s)⁻¹ * s + -s / (1 - s) = 0 by field_simp; ring,
        zero_smul, add_zero]
    have hu_ext := (mem_extremePoints_iff_left.mp (hp_in_V i)).2 w hw_mem_K v
      (extremePoints_subset (hp_in_V _))
      ⟨(1 - s)⁻¹, -s / (1 - s), inv_pos.mpr (by linarith), div_pos (by linarith) (by linarith),
        by rw [inv_eq_one_div]; field_simp; ring, hu_comb⟩
    rw [hu_ext] at hs_eq
    have hzero : s • (v - u) = 0 := by
      rw [show s • (v - u) = ((1 - s) • u + s • v) - u by module, sub_eq_zero.mpr hs_eq.symm]
    exact huv_ne ((smul_eq_zero.mp hzero).resolve_left hs_neg.ne)
  · simp only [sub_zero, one_smul, zero_smul, add_zero] at hs_eq
    exact hmi (hθ_strict.injective ((polarAngle_smul_pos o ht_pos q).symm.trans
      (congrArg (polarAngle o) hs_eq)))
  · rcases lt_trichotomy s 1 with hs_lt1 | rfl | hs_gt1
    · exact hno_pos_comb i m hmi hmr ht_pos (sub_pos.mpr hs_lt1) hs_pos hs_eq
    · simp only [sub_self, zero_smul, one_smul, zero_add] at hs_eq
      exact hmr (hθ_strict.injective ((polarAngle_smul_pos o ht_pos q).symm.trans
        (congrArg (polarAngle o) hs_eq)))
    · have hne : s ≠ 0 := hs_pos.ne'
      have hv_comb : ((s - 1) / s) • u + s⁻¹ • w = v := by
        rw [hs_eq, show ((s - 1) / s) • u + s⁻¹ • ((1 - s) • u + s • v) =
          ((s - 1) / s + s⁻¹ * (1 - s)) • u + (s⁻¹ * s) • v by module,
          inv_mul_cancel₀ hne, one_smul, show (s - 1) / s + s⁻¹ * (1 - s) = 0 by field_simp; ring,
          zero_smul, zero_add]
      have hv_ext := (mem_extremePoints_iff_left.mp (hp_in_V (finRotate (2 * n) i))).2 u
        (extremePoints_subset (hp_in_V i)) w hw_mem_K
        ⟨(s - 1) / s, s⁻¹, div_pos (by linarith) hs_pos, inv_pos.mpr hs_pos,
          by rw [inv_eq_one_div]; field_simp; ring, hv_comb⟩
      exact huv_ne (sub_eq_zero.mpr hv_ext.symm)

/-- **Realization of Origin-Symmetric Planar Polytopes as Strictly Positively Convex $2n$-Gons**:
for every origin-symmetric convex polytope `K : ConvexBody E` with `0 ∈ interior K` in an oriented
`2`-dimensional real inner product space `(E, o)`, there exist `n ≥ 2` and a strictly positively
convex origin-symmetric $2n$-gon `P : Polygon E (2 * n)` such that `P.hull ℝ = K` and
`P.vertexSet = (K : Set E).extremePoints ℝ`. -/
theorem exists_isStrictlyPosConvex_isOriginSymmetric_polygon
    (o : Orientation ℝ E (Fin 2)) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (hsym : K.IsOriginSymmetric)
    (hpoly : Convex.IsPolytope (K : Set E)) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ P : Polygon E (2 * n),
      P.IsStrictlyPosConvex o ∧
      PaperLib.Polygon.IsOriginSymmetric P ∧
      P.hull ℝ = (K : Set E) ∧
      P.vertexSet = (K : Set E).extremePoints ℝ := by
  classical
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  let V : Set E := (K : Set E).extremePoints ℝ
  have hV_fin : V.Finite := hpoly.extremePoints_finite
  have hK_eq : (K : Set E) = convexHull ℝ V := hpoly.convexHull_extremePoints
  have h0_mem : (0 : E) ∈ (K : Set E) := interior_subset h0
  obtain ⟨hV_neg, hV_ne0, hθ_inj⟩ := extremePoints_originSymmetric_props o K h0 hsym
  let Vlo : Finset E := hV_fin.toFinset.filter (fun v ↦ polarAngle o v < π)
  let n : ℕ := Vlo.card
  have hn_def : Vlo.card = n := rfl
  have hV_decomp : ∀ v ∈ V, v ∈ Vlo ∨ -v ∈ Vlo := fun v hv ↦ by
    rcases lt_or_ge (polarAngle o v) π with hlt | hge
    · exact Or.inl (Finset.mem_filter.mpr ⟨hV_fin.mem_toFinset.mpr hv, hlt⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨hV_fin.mem_toFinset.mpr (hV_neg v hv), ?_⟩)
      rw [polarAngle_neg_of_pi_le o (hV_ne0 v hv) hge]; linarith [(polarAngle_mem_Ico o v).2]
  have hn2 : 2 ≤ n := by
    by_contra hlt2; interval_cases n
    · have hVlo_emp : Vlo = ∅ := Finset.card_eq_zero.mp hn_def
      have hV_emp : V = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        rcases hV_decomp v hv with h | h <;> (rw [hVlo_emp] at h; exact Finset.notMem_empty _ h)
      rw [hV_emp, convexHull_empty] at hK_eq; exact Set.notMem_empty 0 (hK_eq ▸ h0_mem)
    · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hn_def
      have hsub_span : (K : Set E) ⊆ (Submodule.span ℝ ({v₀} : Set E) : Set E) := by
        rw [hK_eq]
        refine convexHull_min (fun v hv ↦ ?_) (Submodule.span ℝ ({v₀} : Set E)).convex
        rcases hV_decomp v hv with h | h
        · rw [hv₀, Finset.mem_singleton] at h; subst h
          exact Submodule.subset_span (Set.mem_singleton v)
        · rw [hv₀, Finset.mem_singleton] at h; rw [← neg_neg v, h]
          exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton v₀))
      have htop : Submodule.span ℝ ({v₀} : Set E) = ⊤ :=
        (Submodule.span ℝ ({v₀} : Set E)).eq_top_of_nonempty_interior'
          ⟨0, interior_mono hsub_span h0⟩
      have hdim : finrank ℝ (Submodule.span ℝ ({v₀} : Set E)) ≤ 1 := finrank_span_le_card {v₀}
      rw [htop, finrank_top, (Fact.out : finrank ℝ E = 2)] at hdim; omega
  let θLo : Finset ℝ := Vlo.image (polarAngle o)
  have hθLo_card : θLo.card = n :=
    (Finset.card_image_of_injOn fun x hx y hy hxy ↦
      hθ_inj (hV_fin.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
        (hV_fin.mem_toFinset.mp (Finset.mem_filter.mp hy).1) hxy).trans hn_def
  let θLoEmb : Fin n ↪o ℝ := θLo.orderEmbOfFin hθLo_card
  choose pLo hpLo_mem hpLo_θ using fun j : Fin n ↦
    Finset.mem_image.mp (θLo.orderEmbOfFin_mem hθLo_card j)
  have hpLo_V : ∀ j : Fin n, pLo j ∈ V := fun j ↦
    hV_fin.mem_toFinset.mp (Finset.mem_filter.mp (hpLo_mem j)).1
  have hpLo_lt_pi : ∀ j : Fin n, polarAngle o (pLo j) < π := fun j ↦
    (Finset.mem_filter.mp (hpLo_mem j)).2
  let P : Polygon E (2 * n) :=
    ⟨fun i ↦ if h : i.val < n then pLo ⟨i.val, h⟩ else -pLo ⟨i.val - n, by omega⟩⟩
  have hP_lo : ∀ (i : Fin (2 * n)) (hi : i.val < n), P i = pLo ⟨i.val, hi⟩ :=
    fun _ hi ↦ dite_eq_left hi
  have hP_hi : ∀ (i : Fin (2 * n)) (hi : n ≤ i.val), P i = -pLo ⟨i.val - n, by omega⟩ :=
    fun _ hi ↦ dite_eq_right (not_lt.mpr hi)
  have hp_in_V : ∀ i : Fin (2 * n), P i ∈ V := fun i ↦ by
    rcases lt_or_ge i.val n with hi | hi
    · rw [hP_lo i hi]; exact hpLo_V _
    · rw [hP_hi i hi]; exact hV_neg _ (hpLo_V _)
  have hPsym : PaperLib.Polygon.IsOriginSymmetric P := fun i ↦ by
    rcases lt_or_ge i.val n with hi | hi
    · have ha : n ≤ (PaperLib.Polygon.antipode n i).val := by
        rw [PaperLib.Polygon.antipode_val_of_lt hi]; omega
      rw [hP_lo i hi, hP_hi _ ha]; apply congrArg (-pLo ·); apply Fin.ext; dsimp only
      rw [PaperLib.Polygon.antipode_val_of_lt hi]; omega
    · have ha : (PaperLib.Polygon.antipode n i).val < n := by
        rw [PaperLib.Polygon.antipode_val_of_le hi]; have := i.isLt; omega
      rw [hP_hi i hi, hP_lo _ ha, neg_neg]; apply congrArg pLo; apply Fin.ext; dsimp only
      rw [PaperLib.Polygon.antipode_val_of_le hi]
  have hVert : P.vertexSet = V := by
    refine Subset.antisymm (by rintro _ ⟨i, rfl⟩; exact hp_in_V i) fun v hv ↦ ?_
    have hex_lo (u : E) (hu : u ∈ Vlo) : ∃ j : Fin n, pLo j = u := by
      obtain ⟨j, hj⟩ : polarAngle o u ∈ Set.range θLoEmb := by
        rw [θLo.range_orderEmbOfFin hθLo_card]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu)
      exact ⟨j, hθ_inj (hpLo_V j) (hV_fin.mem_toFinset.mp (Finset.mem_filter.mp hu).1)
        ((hpLo_θ j).trans hj)⟩
    rcases hV_decomp v hv with hv_lo | hnv_lo
    · obtain ⟨j, rfl⟩ := hex_lo v hv_lo; exact ⟨⟨j.val, by omega⟩, hP_lo ⟨j.val, by omega⟩ j.isLt⟩
    · obtain ⟨j, hj⟩ := hex_lo (-v) hnv_lo
      refine ⟨⟨j.val + n, by omega⟩, ?_⟩
      rw [hP_hi ⟨j.val + n, by omega⟩ (by dsimp; omega),
        show (⟨j.val + n - n, by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega), hj, neg_neg]
  have hθ_strict : StrictMono (fun i : Fin (2 * n) ↦ polarAngle o (P i)) := fun i₁ i₂ hij ↦ by
    dsimp only
    have hθ_hi : ∀ (i : Fin (2 * n)) (hi : n ≤ i.val),
        polarAngle o (P i) = θLoEmb ⟨i.val - n, by omega⟩ + π := fun i hi ↦ by
      rw [hP_hi i hi, polarAngle_neg_of_lt_pi o (hV_ne0 _ (hpLo_V _)) (hpLo_lt_pi _), hpLo_θ]
    rcases lt_or_ge i₁.val n with h1 | h1 <;> rcases lt_or_ge i₂.val n with h2 | h2
    · rw [hP_lo i₁ h1, hP_lo i₂ h2, hpLo_θ, hpLo_θ]; exact θLoEmb.strictMono hij
    · rw [hP_lo i₁ h1, hθ_hi i₂ h2]
      have h0_le : 0 ≤ θLoEmb ⟨i₂.val - n, by omega⟩ := by
        rw [← hpLo_θ]; exact (polarAngle_mem_Ico o _).1
      linarith [hpLo_lt_pi ⟨i₁.val, h1⟩]
    · exfalso; rw [Fin.lt_def] at hij; omega
    · rw [hθ_hi i₁ h1, hθ_hi i₂ h2]
      have hlt : (⟨i₁.val - n, by omega⟩ : Fin n) < ⟨i₂.val - n, by omega⟩ :=
        Fin.lt_def.mpr (by rw [Fin.lt_def] at hij; dsimp; omega)
      linarith [θLoEmb.strictMono hlt]
  have : NeZero (2 * n) := ⟨by omega⟩
  have hlo_step : ∀ (i : Fin (2 * n)), i.val < n →
      polarAngle o (P i) < polarAngle o (P (finRotate (2 * n) i)) ∧
        polarAngle o (P (finRotate (2 * n) i)) - polarAngle o (P i) < π := fun i hi ↦ by
    have hrot_i : finRotate (2 * n) i = ⟨i.val + 1, by omega⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (by omega))
    rw [hrot_i]; refine ⟨hθ_strict (Fin.lt_def.mpr (by dsimp; omega)), ?_⟩
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hi_lt | hi_eq
    · rw [hP_lo _ hi_lt]; linarith [hpLo_lt_pi ⟨i.val + 1, hi_lt⟩, (polarAngle_mem_Ico o (P i)).1]
    · have h0_lt_i : (0 : Fin (2 * n)) < i := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
      have hn_eq : (⟨i.val + 1, by omega⟩ : Fin (2 * n)) = PaperLib.Polygon.antipode n 0 :=
        Fin.ext (by
          dsimp only
          rw [PaperLib.Polygon.antipode_val_of_lt (by rw [Fin.val_zero]; omega), Fin.val_zero]
          omega)
      have hθn : polarAngle o (P ⟨i.val + 1, by omega⟩) = polarAngle o (P 0) + π := by
        rw [hn_eq, hPsym.apply_antipode, polarAngle_neg_of_lt_pi o (hV_ne0 _ (hp_in_V 0))]
        rw [hP_lo 0 (by rw [Fin.val_zero]; omega)]; exact hpLo_lt_pi _
      linarith [hθ_strict h0_lt_i]
  have hconsec_pos : ∀ i : Fin (2 * n), 0 < o.areaForm (P i) (P (finRotate (2 * n) i)) := by
    intro i; rcases lt_or_ge i.val n with hi | hi
    · exact areaForm_pos_of_polarAngle_diff_mem_Ioo o (hV_ne0 _ (hp_in_V i))
        (hV_ne0 _ (hp_in_V _)) (hlo_step i hi).1 (hlo_step i hi).2
    · have hi' : (PaperLib.Polygon.antipode n i).val < n := by
        rw [PaperLib.Polygon.antipode_val_of_le hi]; have := i.isLt; omega
      have h := areaForm_pos_of_polarAngle_diff_mem_Ioo o (hV_ne0 _ (hp_in_V _))
        (hV_ne0 _ (hp_in_V _)) (hlo_step _ hi').1 (hlo_step _ hi').2
      rw [← PaperLib.Polygon.antipode_finRotate, hPsym.apply_antipode, hPsym.apply_antipode] at h
      simpa only [map_neg, LinearMap.neg_apply, neg_neg] using h
  have hno_pos_comb : ∀ (i m : Fin (2 * n)), m ≠ i → m ≠ finRotate (2 * n) i →
      ∀ {t a b : ℝ}, 0 < t → 0 < a → 0 < b → t • P m ≠ a • P i + b • P (finRotate (2 * n) i) := by
    suffices hlo : ∀ (i : Fin (2 * n)), i.val < n → ∀ m : Fin (2 * n),
        m ≠ i → m ≠ finRotate (2 * n) i →
        ∀ {t a b : ℝ}, 0 < t → 0 < a → 0 < b →
        t • P m ≠ a • P i + b • P (finRotate (2 * n) i) by
      intro i m hmi hmr t a b ht ha hb heq
      rcases lt_or_ge i.val n with hi | hi
      · exact hlo i hi m hmi hmr ht ha hb heq
      · have hi' : (PaperLib.Polygon.antipode n i).val < n := by
          rw [PaperLib.Polygon.antipode_val_of_le hi]; have := i.isLt; omega
        refine hlo (PaperLib.Polygon.antipode n i) hi' (PaperLib.Polygon.antipode n m)
          ((PaperLib.Polygon.antipode n).injective.ne hmi)
          (by
            rw [← PaperLib.Polygon.antipode_finRotate]
            exact (PaperLib.Polygon.antipode n).injective.ne hmr)
          ht ha hb ?_
        rw [← PaperLib.Polygon.antipode_finRotate, hPsym.apply_antipode, hPsym.apply_antipode,
          hPsym.apply_antipode, smul_neg, smul_neg, smul_neg, ← neg_add, heq]
    intro i hi m _hmi _hmr t a b ht ha hb heq
    have hrot_i : finRotate (2 * n) i = ⟨i.val + 1, by omega⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (by omega))
    have hioo := polarAngle_mem_Ioo_of_pos_comb o (hV_ne0 _ (hp_in_V i))
      (hV_ne0 _ (hp_in_V _)) (hlo_step i hi).1 (hlo_step i hi).2 ha hb
    rw [← heq, polarAngle_smul_pos o ht] at hioo
    have hlt1 : i < m := hθ_strict.lt_iff_lt.mp hioo.1
    have hlt2 : m < finRotate (2 * n) i := hθ_strict.lt_iff_lt.mp hioo.2
    rw [hrot_i] at hlt2; rw [Fin.lt_def] at hlt1 hlt2; dsimp at hlt2; omega
  exact ⟨n, hn2, P,
    isStrictlyPosConvex_of_sorted_extremePoints o K h0_mem hn2 hp_in_V hθ_strict hconsec_pos
      hno_pos_comb,
    hPsym, by rw [Polygon.hull_def, hVert, hK_eq], hVert⟩

/-- Specialization of
`PaperLib.ConvexBody.exists_isStrictlyPosConvex_isOriginSymmetric_polygon` to
`EuclideanSpace ℝ (Fin 2)` equipped with `EuclideanGeometry.stdPlaneOrientation`. -/
theorem exists_isStrictlyPosConvex_isOriginSymmetric_polygon_euclidean
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hsym : K.IsOriginSymmetric)
    (hpoly : Convex.IsPolytope (K : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ P : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * n),
      P.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∧
      PaperLib.Polygon.IsOriginSymmetric P ∧
      P.hull ℝ = (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      P.vertexSet = (K : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ :=
  exists_isStrictlyPosConvex_isOriginSymmetric_polygon EuclideanGeometry.stdPlaneOrientation
    K h0 hsym hpoly

end PolytopeRealization

end PaperLib.ConvexBody

/-! ### 6. Concrete planar $4$-gon and $6$-gon benchmarks in `EuclideanSpace ℝ (Fin 2)` -/

namespace PaperLib.Polygon

open _root_.Polygon

section PlanarBenchmarks

/-- `[0, 1]²` (`unitSquarePolygon`) is strictly positively convex but not origin-symmetric. -/
theorem not_isOriginSymmetric_unitSquarePolygon :
    ¬ IsOriginSymmetric (n := 2) unitSquarePolygon := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (h 0)
  rw [show antipode 2 (0 : Fin 4) = 2 by decide] at h0; simp at h0

/-- Origin-symmetric square `((1, -1), (1, 1), (-1, 1), (-1, -1))` in
`EuclideanSpace ℝ (Fin 2)` (`[-1, 1]²`, hull area `4`). -/
noncomputable def planarSymmSquare : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * 2) :=
  ⟨![!₂[1, -1], !₂[1, 1], !₂[-1, 1], !₂[-1, -1]]⟩

/-- Definitional unfolding of `PaperLib.Polygon.planarSymmSquare`. -/
theorem planarSymmSquare_def :
    planarSymmSquare = ⟨![!₂[1, -1], !₂[1, 1], !₂[-1, 1], !₂[-1, -1]]⟩ := by rfl

/-- Vertex lookup for `PaperLib.Polygon.planarSymmSquare`. -/
@[simp, grind =] theorem planarSymmSquare_apply (i : Fin (2 * 2)) :
    planarSymmSquare i = ![!₂[1, -1], !₂[1, 1], !₂[-1, 1], !₂[-1, -1]] i := by rfl

/-- `PaperLib.Polygon.planarSymmSquare` is origin-symmetric. -/
theorem isOriginSymmetric_planarSymmSquare : IsOriginSymmetric planarSymmSquare := by
  intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    [rw [show antipode 2 (0 : Fin 4) = 2 by decide]; rw [show antipode 2 (1 : Fin 4) = 3 by decide];
     rw [show antipode 2 (2 : Fin 4) = 0 by decide];
     rw [show antipode 2 (3 : Fin 4) = 1 by decide]] <;> (ext c; fin_cases c <;> simp)

/-- `PaperLib.Polygon.planarSymmSquare` is strictly positively convex under
`stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_planarSymmSquare :
    planarSymmSquare.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals first | exact (hki rfl).elim | exact (hkr (by decide)).elim |
    (simp only [finRotate_apply, Fin.reduceAdd, planarSymmSquare_apply, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; norm_num)

/-- `PaperLib.Polygon.planarSymmSquare` has Lebesgue hull area `4`. -/
@[simp, grind =] theorem measureReal_hull_planarSymmSquare :
    volume.real (planarSymmSquare.hull ℝ) = 4 := by
  rw [isStrictlyPosConvex_planarSymmSquare.measureReal_hull_eq_signedArea, signedArea_four_eq_diag]
  simp; norm_num

/-- `Polygon.planarRhombus` is also an origin-symmetric `2 * 2`-gon. -/
theorem isOriginSymmetric_planarRhombus : IsOriginSymmetric (n := 2) planarRhombus := by
  intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    [rw [show antipode 2 (0 : Fin 4) = 2 by decide]; rw [show antipode 2 (1 : Fin 4) = 3 by decide];
     rw [show antipode 2 (2 : Fin 4) = 0 by decide];
     rw [show antipode 2 (3 : Fin 4) = 1 by decide]] <;> (ext c; fin_cases c <;> simp)

/-- Concrete origin-symmetric hexagon `((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))` in
`EuclideanSpace ℝ (Fin 2)` (hull area `3`, deleting `{1, 4}` yields a parallelogram of area `2`). -/
noncomputable def planarSymmHexagon : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * 3) :=
  ⟨![!₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[-1, 0], !₂[-1, -1], !₂[0, -1]]⟩

/-- Definitional unfolding of `PaperLib.Polygon.planarSymmHexagon`. -/
theorem planarSymmHexagon_def : planarSymmHexagon =
    ⟨![!₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[-1, 0], !₂[-1, -1], !₂[0, -1]]⟩ := by rfl

/-- Vertex lookup for `PaperLib.Polygon.planarSymmHexagon`. -/
@[simp, grind =] theorem planarSymmHexagon_apply (i : Fin (2 * 3)) : planarSymmHexagon i =
    ![!₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[-1, 0], !₂[-1, -1], !₂[0, -1]] i := by rfl

/-- `PaperLib.Polygon.planarSymmHexagon` is origin-symmetric. -/
theorem isOriginSymmetric_planarSymmHexagon : IsOriginSymmetric planarSymmHexagon := by
  intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    [rw [show antipode 3 (0 : Fin 6) = 3 by decide]; rw [show antipode 3 (1 : Fin 6) = 4 by decide];
     rw [show antipode 3 (2 : Fin 6) = 5 by decide]; rw [show antipode 3 (3 : Fin 6) = 0 by decide];
     rw [show antipode 3 (4 : Fin 6) = 1 by decide];
     rw [show antipode 3 (5 : Fin 6) = 2 by decide]] <;> (ext c; fin_cases c <;> simp)

/-- `PaperLib.Polygon.planarSymmHexagon` is strictly positively convex under
`stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_planarSymmHexagon :
    planarSymmHexagon.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals first | exact (hki rfl).elim | exact (hkr (by decide)).elim |
    (simp only [finRotate_apply, Fin.reduceAdd, planarSymmHexagon_apply, PiLp.sub_apply,
      stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; norm_num)

/-- `PaperLib.Polygon.planarSymmHexagon` has Lebesgue hull area `3`. -/
@[simp, grind =] theorem measureReal_hull_planarSymmHexagon :
    volume.real (planarSymmHexagon.hull ℝ) = 3 := by
  rw [isStrictlyPosConvex_planarSymmHexagon.measureReal_hull_eq_signedArea,
    signedArea_stdPlaneOrientation_eq_sum_det, Fin.sum_univ_six]; simp [finRotate_apply]; norm_num

/-- Deleting `{1, 4}` from `PaperLib.Polygon.planarSymmHexagon` yields a strictly positively convex
origin-symmetric parallelogram of Lebesgue hull area `2` (area decrement `1`). -/
theorem measureReal_hull_eraseAntipodal_planarSymmHexagon :
    (eraseAntipodal planarSymmHexagon 1).IsStrictlyPosConvex stdPlaneOrientation ∧
      IsOriginSymmetric (eraseAntipodal planarSymmHexagon 1) ∧
      volume.real ((eraseAntipodal planarSymmHexagon 1).hull ℝ) = 2 := by
  refine ⟨IsStrictlyPosConvex.isStrictlyPosConvex_eraseAntipodal
      le_rfl isStrictlyPosConvex_planarSymmHexagon 1,
    isOriginSymmetric_planarSymmHexagon.eraseAntipodal 1, ?_⟩
  have hdec := IsStrictlyPosConvex.measureReal_hull_sub_eraseAntipodal
    le_rfl isStrictlyPosConvex_planarSymmHexagon isOriginSymmetric_planarSymmHexagon 1
  rw [measureReal_hull_planarSymmHexagon] at hdec
  change 3 - volume.real ((eraseAntipodal planarSymmHexagon 1).hull ℝ) =
    stdPlaneOrientation.areaForm (planarSymmHexagon 1 - planarSymmHexagon ((finRotate 6).symm 1))
      (planarSymmHexagon (finRotate 6 1) - planarSymmHexagon 1) at hdec
  rw [show (finRotate 6).symm (1 : Fin 6) = 0 by decide, show finRotate 6 (1 : Fin 6) = 2 by decide]
    at hdec
  simp [planarSymmHexagon_apply, stdPlaneOrientation_areaForm_apply] at hdec; linarith

end PlanarBenchmarks

end PaperLib.Polygon
