/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.QuadraticForm.Real

import PaperLib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Pseudo-Euclidean Distance Matrices, Gower Centering, and Main-Angle Inertia

This module develops pseudo-Euclidean distance configurations, Gower's doubly centered dissimilarity
matrices, and symmetric-matrix main-angle inertia formulas over finite index sets.

## Main declarations

* `PaperLib.PseudoEuclidean.signatureInner`, `PaperLib.PseudoEuclidean.indefiniteDistances`,
  `PaperLib.PseudoEuclidean.IsIndefiniteDistanceSet`, `PaperLib.PseudoEuclidean.distMatrix`,
  `PaperLib.PseudoEuclidean.IsDissimilarityRep`, `PaperLib.PseudoEuclidean.IsRepresentableIn`,
  `PaperLib.PseudoEuclidean.dissimilarityDim`.
* `PaperLib.Matrix.gowerMatrix`, `PaperLib.Matrix.gowerMatrix_distMatrix`,
  `PaperLib.Matrix.inertiaPair`,
  `PaperLib.Matrix.zeroSumHyperplane`, `PaperLib.Matrix.inertiaPair_gowerMatrix_eq_restrict`,
  `PaperLib.Matrix.inertiaPair_gowerMatrix_congr`.
* `PaperLib.PseudoEuclidean.exists_isDissimilarityRep_rank_eq_add_inertiaPair`,
  `PaperLib.PseudoEuclidean.le_and_rank_ge_of_isDissimilarityRep`,
  `PaperLib.PseudoEuclidean.isRepresentableIn_iff_inertiaPair_le`,
  `PaperLib.PseudoEuclidean.dissimilarityDim_eq_add_inertiaPair`,
  `PaperLib.PseudoEuclidean.sInf_ambient_dim_eq_dissimilarityDim`.
* `PaperLib.Matrix.symmEigenspace`, `PaperLib.Matrix.symmSpectralProj`, `PaperLib.Matrix.mainAngle`,
  `PaperLib.Matrix.IsSymmMainEigenvalue`, `PaperLib.Matrix.symmMainEigenvalues`,
  `PaperLib.Matrix.sum_mainAngle_sq`,
  `PaperLib.Matrix.isLeast_dotProduct_self_of_isSymmMainEigenvalue`,
  `PaperLib.Matrix.inertiaPair_gowerMatrix_of_mainAngles`.
-/

public section

open scoped Matrix InnerProductSpace

/-! ### 1. Pseudo-Euclidean Bilinear Pairing, Indefinite-Distance Sets, and Dissimilarity -/

namespace PaperLib.PseudoEuclidean

/-- The standard real bilinear pairing of signature `(p, q)` on `Fin p ⊕ Fin q → ℝ`, given by
`(∑ i, x (.inl i) * y (.inl i)) - ∑ j, x (.inr j) * y (.inr j)`. -/
def signatureInner (p q : ℕ) (x y : Fin p ⊕ Fin q → ℝ) : ℝ :=
  (∑ i : Fin p, x (Sum.inl i) * y (Sum.inl i)) - ∑ j : Fin q, x (Sum.inr j) * y (Sum.inr j)
theorem signatureInner_def (p q : ℕ) : signatureInner p q = fun x y ↦
    (∑ i : Fin p, x (Sum.inl i) * y (Sum.inl i)) - ∑ j : Fin q, x (Sum.inr j) * y (Sum.inr j) := by
  rfl
@[grind =] theorem signatureInner_apply (p q : ℕ) (x y : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q x y = (∑ i : Fin p, x (Sum.inl i) * y (Sum.inl i)) -
      ∑ j : Fin q, x (Sum.inr j) * y (Sum.inr j) := by rfl

/-- Symmetry of the signature-`(p, q)` bilinear pairing. -/
theorem signatureInner_comm (p q : ℕ) (x y : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q x y = signatureInner p q y x := by simp only [signatureInner_apply, mul_comm]
/-- Left additivity of `signatureInner`. -/
theorem signatureInner_add_left (p q : ℕ) (x y z : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q (x + y) z = signatureInner p q x z + signatureInner p q y z := by
  simp only [signatureInner_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
/-- Right additivity of `signatureInner`. -/
theorem signatureInner_add_right (p q : ℕ) (x y z : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q x (y + z) = signatureInner p q x y + signatureInner p q x z := by
  rw [signatureInner_comm, signatureInner_add_left, signatureInner_comm p q y,
    signatureInner_comm p q z]
/-- Left scalar linearity of `signatureInner`. -/
theorem signatureInner_smul_left (p q : ℕ) (c : ℝ) (x y : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q (c • x) y = c * signatureInner p q x y := by
  simp only [signatureInner_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
/-- Right scalar linearity of `signatureInner`. -/
theorem signatureInner_smul_right (p q : ℕ) (c : ℝ) (x y : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q x (c • y) = c * signatureInner p q x y := by
  rw [signatureInner_comm, signatureInner_smul_left, signatureInner_comm]
@[simp] theorem signatureInner_zero_left (p q : ℕ) (y : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q 0 y = 0 := by simp [signatureInner_apply]
@[simp] theorem signatureInner_zero_right (p q : ℕ) (x : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q x 0 = 0 := by simp [signatureInner_apply]
@[simp] theorem signatureInner_neg_left (p q : ℕ) (x y : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q (-x) y = -signatureInner p q x y := by
  simpa using signatureInner_smul_left p q (-1) x y
@[simp] theorem signatureInner_neg_right (p q : ℕ) (x y : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q x (-y) = -signatureInner p q x y := by
  simpa using signatureInner_smul_right p q (-1) x y
/-- Left subtraction linearity of `signatureInner`. -/
theorem signatureInner_sub_left (p q : ℕ) (x y z : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q (x - y) z = signatureInner p q x z - signatureInner p q y z := by
  rw [sub_eq_add_neg, signatureInner_add_left, signatureInner_neg_left, ← sub_eq_add_neg]
/-- Right subtraction linearity of `signatureInner`. -/
theorem signatureInner_sub_right (p q : ℕ) (x y z : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q x (y - z) = signatureInner p q x y - signatureInner p q x z := by
  rw [sub_eq_add_neg, signatureInner_add_right, signatureInner_neg_right, ← sub_eq_add_neg]
/-- Left finite-sum linearity of `signatureInner`. -/
theorem signatureInner_sum_left {ι : Type*} (p q : ℕ) (s : Finset ι) (f : ι → Fin p ⊕ Fin q → ℝ)
    (y : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q (∑ i ∈ s, f i) y = ∑ i ∈ s, signatureInner p q (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, signatureInner_add_left, ih, Finset.sum_insert ha]
/-- Right finite-sum linearity of `signatureInner`. -/
theorem signatureInner_sum_right {ι : Type*} (p q : ℕ) (x : Fin p ⊕ Fin q → ℝ) (s : Finset ι)
    (f : ι → Fin p ⊕ Fin q → ℝ) :
    signatureInner p q x (∑ i ∈ s, f i) = ∑ i ∈ s, signatureInner p q x (f i) := by
  rw [signatureInner_comm, signatureInner_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ signatureInner_comm p q (f i) x
/-- Evaluating `signatureInner p q` on a repeated argument recovers
`QuadraticForm.realSignatureForm p q`. -/
@[simp] theorem signatureInner_self (p q : ℕ) (x : Fin p ⊕ Fin q → ℝ) :
    signatureInner p q x x = QuadraticForm.realSignatureForm p q x := by
  simp [signatureInner_apply, QuadraticForm.realSignatureForm_apply, sq]
/-- Quadratic expansion of `QuadraticForm.realSignatureForm p q (x + y)` via `signatureInner`. -/
theorem realSignatureForm_add (p q : ℕ) (x y : Fin p ⊕ Fin q → ℝ) :
    QuadraticForm.realSignatureForm p q (x + y) = QuadraticForm.realSignatureForm p q x +
      QuadraticForm.realSignatureForm p q y + 2 * signatureInner p q x y := by
  rw [← signatureInner_self, signatureInner_add_left, signatureInner_add_right,
    signatureInner_add_right, signatureInner_comm p q y x, signatureInner_self, signatureInner_self]
  ring
/-- Quadratic expansion of `QuadraticForm.realSignatureForm p q (x - y)` via `signatureInner`. -/
theorem realSignatureForm_sub (p q : ℕ) (x y : Fin p ⊕ Fin q → ℝ) :
    QuadraticForm.realSignatureForm p q (x - y) = QuadraticForm.realSignatureForm p q x +
      QuadraticForm.realSignatureForm p q y - 2 * signatureInner p q x y := by
  rw [← signatureInner_self, signatureInner_sub_left, signatureInner_sub_right,
    signatureInner_sub_right, signatureInner_comm p q y x, signatureInner_self, signatureInner_self]
  ring
/-- The polar form of `QuadraticForm.realSignatureForm p q` equals `2 * signatureInner p q`. -/
theorem polar_realSignatureForm (p q : ℕ) (x y : Fin p ⊕ Fin q → ℝ) :
    QuadraticMap.polar (QuadraticForm.realSignatureForm p q) x y = 2 * signatureInner p q x y := by
  rw [QuadraticMap.polar, realSignatureForm_add]; ring

/-- The set of pairwise pseudo-Euclidean separations `Q_{p,q}(x - y)` between distinct points of
`X ⊆ ℝ^{p,q}`. -/
def indefiniteDistances (p q : ℕ) (X : Set (Fin p ⊕ Fin q → ℝ)) : Set ℝ :=
  {d | ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ QuadraticForm.realSignatureForm p q (x - y) = d}
theorem indefiniteDistances_def (p q : ℕ) (X : Set (Fin p ⊕ Fin q → ℝ)) :
    indefiniteDistances p q X =
      {d | ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ QuadraticForm.realSignatureForm p q (x - y) = d} := by rfl
theorem mem_indefiniteDistances_iff {p q : ℕ} {X : Set (Fin p ⊕ Fin q → ℝ)}
    {d : ℝ} : d ∈ indefiniteDistances p q X ↔
      ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ QuadraticForm.realSignatureForm p q (x - y) = d := by rfl

/-- A subset `X ⊆ ℝ^{p,q}` is an `s`-indefinite-distance set if `X` is finite and determines
exactly `s` distinct pairwise pseudo-Euclidean separations among distinct points. -/
def IsIndefiniteDistanceSet (p q s : ℕ) (X : Set (Fin p ⊕ Fin q → ℝ)) : Prop :=
  X.Finite ∧ (indefiniteDistances p q X).ncard = s
theorem isIndefiniteDistanceSet_def (p q s : ℕ) (X : Set (Fin p ⊕ Fin q → ℝ)) :
    IsIndefiniteDistanceSet p q s X ↔ X.Finite ∧ (indefiniteDistances p q X).ncard = s := by rfl
@[grind =] theorem isIndefiniteDistanceSet_iff {p q s : ℕ} {X : Set (Fin p ⊕ Fin q → ℝ)} :
    IsIndefiniteDistanceSet p q s X ↔ X.Finite ∧ (indefiniteDistances p q X).ncard = s := by rfl
/-- Any finite subset of `ℝ^{p,q}` determines finitely many pairwise separations. -/
theorem finite_indefiniteDistances {p q : ℕ} {X : Set (Fin p ⊕ Fin q → ℝ)} (hX : X.Finite) :
    (indefiniteDistances p q X).Finite := by
  refine ((hX.prod hX).image fun xy ↦ QuadraticForm.realSignatureForm p q (xy.1 - xy.2)).subset ?_
  rintro d ⟨x, hx, y, hy, -, rfl⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
/-- Translation invariance of `indefiniteDistances` under right addition by any vector `v`. -/
theorem indefiniteDistances_image_add_right (p q : ℕ) (X : Set (Fin p ⊕ Fin q → ℝ))
    (v : Fin p ⊕ Fin q → ℝ) :
    indefiniteDistances p q ((· + v) '' X) = indefiniteDistances p q X := by
  ext d; simp only [mem_indefiniteDistances_iff, Set.mem_image, exists_exists_and_eq_and]
  refine ⟨fun ⟨x, hx, y, hy, hne, hd⟩ ↦ ⟨x, hx, y, hy, fun h ↦ hne (congrArg (· + v) h), ?_⟩,
    fun ⟨x, hx, y, hy, hne, hd⟩ ↦ ⟨x, hx, y, hy, fun h ↦ hne (add_right_cancel h), ?_⟩⟩ <;>
    simpa [add_sub_add_right_eq_sub] using hd
/-- Translation invariance of `IsIndefiniteDistanceSet`. -/
theorem isIndefiniteDistanceSet_image_add_right (p q s : ℕ) (X : Set (Fin p ⊕ Fin q → ℝ))
    (v : Fin p ⊕ Fin q → ℝ) :
    IsIndefiniteDistanceSet p q s ((· + v) '' X) ↔ IsIndefiniteDistanceSet p q s X := by
  rw [isIndefiniteDistanceSet_iff, isIndefiniteDistanceSet_iff,
    indefiniteDistances_image_add_right, Set.finite_image_iff (add_left_injective v).injOn]
/-- For `q = 0`, `QuadraticForm.realSignatureForm p 0` reduces to the Euclidean sum of squares on
the `Fin p` coordinates. -/
theorem realSignatureForm_zero_right (p : ℕ) (x : Fin p ⊕ Fin 0 → ℝ) :
    QuadraticForm.realSignatureForm p 0 x = ∑ i : Fin p, x (Sum.inl i) ^ 2 := by
  simp [QuadraticForm.realSignatureForm_apply]

/-- In signature `(p, 0)`, every separation between distinct points is strictly positive. -/
theorem pos_of_mem_indefiniteDistances_zero_right {p : ℕ} {X : Set (Fin p ⊕ Fin 0 → ℝ)} {d : ℝ}
    (hd : d ∈ indefiniteDistances p 0 X) : 0 < d := by
  obtain ⟨x, -, y, -, hne, rfl⟩ := hd
  have ⟨i, hi⟩ : ∃ i : Fin p, x (Sum.inl i) ≠ y (Sum.inl i) := by
    by_contra! h; apply hne; ext z; rcases z with i | j; exacts [h i, Fin.elim0 j]
  rw [realSignatureForm_zero_right]
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

/-- Embedding `EuclideanSpace ℝ (Fin p)` into `Fin p ⊕ Fin 0 → ℝ` identifies `indefiniteDistances`
with the set of Euclidean squared distances `‖u - w‖ ^ 2` between distinct points. -/
theorem indefiniteDistances_zero_right_image (p : ℕ) (Y : Set (EuclideanSpace ℝ (Fin p))) :
    indefiniteDistances p 0 ((fun u : EuclideanSpace ℝ (Fin p) ↦ Sum.elim u.ofLp Fin.elim0) '' Y) =
      {d | ∃ u ∈ Y, ∃ w ∈ Y, u ≠ w ∧ ‖u - w‖ ^ 2 = d} := by
  let ι : EuclideanSpace ℝ (Fin p) → Fin p ⊕ Fin 0 → ℝ := fun u ↦ Sum.elim u.ofLp Fin.elim0
  have hι : Function.Injective ι := fun u w h ↦ by ext i; exact congrFun h (Sum.inl i)
  ext d; simp only [mem_indefiniteDistances_iff, Set.mem_image, exists_exists_and_eq_and,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨u, hu, w, hw, hne, hd⟩ ↦ ⟨u, hu, w, hw, fun h ↦ hne (congrArg ι h), ?_⟩,
    fun ⟨u, hu, w, hw, hne, hd⟩ ↦ ⟨u, hu, w, hw, hι.ne hne, ?_⟩⟩
  · rw [EuclideanSpace.norm_sq_eq]
    simpa [ι, realSignatureForm_zero_right, Real.norm_eq_abs, sq_abs] using hd
  · rw [EuclideanSpace.norm_sq_eq] at hd
    simpa [ι, realSignatureForm_zero_right, Real.norm_eq_abs, sq_abs] using hd

section Dissimilarity
variable {V : Type*}
/-- The `V × V` matrix of pairwise pseudo-Euclidean separations `Q_{p,q}(φ u - φ v)` of a point
configuration `φ : V → ℝ^{p,q}`. -/
def distMatrix (p q : ℕ) (φ : V → Fin p ⊕ Fin q → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ QuadraticForm.realSignatureForm p q (φ u - φ v)
theorem distMatrix_def (p q : ℕ) (φ : V → Fin p ⊕ Fin q → ℝ) :
    distMatrix p q φ = Matrix.of fun u v ↦ QuadraticForm.realSignatureForm p q (φ u - φ v) := by
  rfl
@[simp, grind =] theorem distMatrix_apply (p q : ℕ) (φ : V → Fin p ⊕ Fin q → ℝ) (u v : V) :
    distMatrix p q φ u v = QuadraticForm.realSignatureForm p q (φ u - φ v) := by rfl
theorem distMatrix_apply_self (p q : ℕ) (φ : V → Fin p ⊕ Fin q → ℝ) (u : V) :
    distMatrix p q φ u u = 0 := by simp
/-- Every pseudo-Euclidean distance matrix is symmetric. -/
theorem isSymm_distMatrix (p q : ℕ) (φ : V → Fin p ⊕ Fin q → ℝ) : (distMatrix p q φ).IsSymm := by
  ext u v; rw [Matrix.transpose_apply, distMatrix_apply, distMatrix_apply, ← neg_sub (φ u) (φ v),
    QuadraticMap.map_neg]
/-- `φ : V → ℝ^{p,q}` is a dissimilarity representation of `D` in `ℝ^{p,q}` if its pairwise
pseudo-Euclidean separation matrix equals `D`. -/
def IsDissimilarityRep (D : Matrix V V ℝ) (p q : ℕ) (φ : V → Fin p ⊕ Fin q → ℝ) : Prop :=
  distMatrix p q φ = D
theorem isDissimilarityRep_def (D : Matrix V V ℝ) (p q : ℕ) (φ : V → Fin p ⊕ Fin q → ℝ) :
    IsDissimilarityRep D p q φ ↔ distMatrix p q φ = D := by rfl
theorem isDissimilarityRep_iff {D : Matrix V V ℝ} {p q : ℕ}
    {φ : V → Fin p ⊕ Fin q → ℝ} : IsDissimilarityRep D p q φ ↔
      ∀ u v : V, QuadraticForm.realSignatureForm p q (φ u - φ v) = D u v := by
  rw [isDissimilarityRep_def, ← Matrix.ext_iff]; simp [distMatrix_apply]
theorem IsDissimilarityRep.apply {D : Matrix V V ℝ} {p q : ℕ} {φ : V → Fin p ⊕ Fin q → ℝ}
    (h : IsDissimilarityRep D p q φ) (u v : V) :
    QuadraticForm.realSignatureForm p q (φ u - φ v) = D u v := isDissimilarityRep_iff.mp h u v
/-- Any matrix admitting a dissimilarity representation is symmetric. -/
theorem IsDissimilarityRep.isSymm {D : Matrix V V ℝ} {p q : ℕ} {φ : V → Fin p ⊕ Fin q → ℝ}
    (h : IsDissimilarityRep D p q φ) : D.IsSymm := h ▸ isSymm_distMatrix p q φ
/-- Any matrix admitting a dissimilarity representation has zero diagonal. -/
theorem IsDissimilarityRep.diag_eq_zero {D : Matrix V V ℝ} {p q : ℕ} {φ : V → Fin p ⊕ Fin q → ℝ}
    (h : IsDissimilarityRep D p q φ) (u : V) : D u u = 0 := h ▸ distMatrix_apply_self p q φ u
/-- Translating all points of a dissimilarity representation by a constant vector preserves the
representation. -/
theorem IsDissimilarityRep.add_const {D : Matrix V V ℝ} {p q : ℕ} {φ : V → Fin p ⊕ Fin q → ℝ}
    (h : IsDissimilarityRep D p q φ) (a : Fin p ⊕ Fin q → ℝ) :
    IsDissimilarityRep D p q (fun u ↦ φ u + a) :=
  isDissimilarityRep_iff.mpr fun u v ↦ by simpa [add_sub_add_right_eq_sub] using h.apply u v
/-- A dissimilarity matrix `D` is representable in `ℝ^{p,q}` if there exists a configuration
`φ : V → ℝ^{p,q}` with `distMatrix p q φ = D`. -/
def IsRepresentableIn (D : Matrix V V ℝ) (p q : ℕ) : Prop := ∃ φ, IsDissimilarityRep D p q φ
theorem isRepresentableIn_def (D : Matrix V V ℝ) (p q : ℕ) :
    IsRepresentableIn D p q ↔ ∃ φ, IsDissimilarityRep D p q φ := by rfl
theorem isRepresentableIn_iff {D : Matrix V V ℝ} {p q : ℕ} :
    IsRepresentableIn D p q ↔ ∃ φ, IsDissimilarityRep D p q φ := by rfl
/-- Any matrix representable in `ℝ^{p,q}` is symmetric. -/
theorem IsRepresentableIn.isSymm {D : Matrix V V ℝ} {p q : ℕ} (h : IsRepresentableIn D p q) :
    D.IsSymm := let ⟨_, hφ⟩ := h; hφ.isSymm
/-- Any matrix representable in `ℝ^{p,q}` has zero diagonal. -/
theorem IsRepresentableIn.diag_eq_zero {D : Matrix V V ℝ} {p q : ℕ} (h : IsRepresentableIn D p q)
    (u : V) : D u u = 0 := let ⟨_, hφ⟩ := h; hφ.diag_eq_zero u
private def padSignatureVec {p q p' q' : ℕ} (_hp : p ≤ p') (_hq : q ≤ q')
    (x : Fin p ⊕ Fin q → ℝ) : Fin p' ⊕ Fin q' → ℝ
  | Sum.inl i => if h : i.val < p then x (Sum.inl ⟨i.val, h⟩) else 0
  | Sum.inr j => if h : j.val < q then x (Sum.inr ⟨j.val, h⟩) else 0
private lemma sum_pad_sq_eq {m m' : ℕ} (hm : m ≤ m') (f : Fin m → ℝ) :
    (∑ i' : Fin m', (if h : i'.val < m then f ⟨i'.val, h⟩ else 0) ^ 2) = ∑ i : Fin m, f i ^ 2 := by
  have hmap : (∑ i : Fin m, f i ^ 2) = ∑ i' ∈ Finset.univ.map (Fin.castLEEmb hm),
      (if h : i'.val < m then f ⟨i'.val, h⟩ else 0) ^ 2 := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [hmap]; refine (Finset.sum_subset (Finset.subset_univ _) fun i' _ hnot ↦ ?_).symm
  have hge : ¬ i'.val < m := fun hlt ↦
    hnot (Finset.mem_map.mpr ⟨⟨i'.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simp [hge]
/-- Monotonicity of pseudo-Euclidean representability in both signature indices. -/
theorem IsRepresentableIn.mono {D : Matrix V V ℝ} {p q p' q' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (h : IsRepresentableIn D p q) : IsRepresentableIn D p' q' := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun u ↦ padSignatureVec hp hq (φ u), isDissimilarityRep_iff.mpr fun u v ↦ ?_⟩
  have hsub : padSignatureVec hp hq (φ u) - padSignatureVec hp hq (φ v) =
      padSignatureVec hp hq (φ u - φ v) := by
    ext idx; rcases idx with i | j <;> simp [padSignatureVec] <;> split_ifs <;> simp
  rw [hsub, ← hφ.apply u v]; simp only [QuadraticForm.realSignatureForm_apply, padSignatureVec]
  rw [sum_pad_sq_eq hp (fun i ↦ (φ u - φ v) (Sum.inl i)),
    sum_pad_sq_eq hq (fun j ↦ (φ u - φ v) (Sum.inr j))]
end Dissimilarity
/-- Gower's **dissimilarity dimension** of a matrix `D`: the minimum rank of the coordinate matrix
`X_φ` over all pseudo-Euclidean dissimilarity representations `φ : V → ℝ^{s,t}` of `D`. -/
noncomputable def dissimilarityDim {V : Type*} (D : Matrix V V ℝ) : ℕ :=
  sInf {r : ℕ | ∃ (s t : ℕ) (φ : V → Fin s ⊕ Fin t → ℝ),
    IsDissimilarityRep D s t φ ∧ Matrix.rank (Matrix.of fun u i ↦ φ u i) = r}
theorem dissimilarityDim_def {V : Type*} (D : Matrix V V ℝ) :
    dissimilarityDim D = sInf {r : ℕ | ∃ (s t : ℕ) (φ : V → Fin s ⊕ Fin t → ℝ),
      IsDissimilarityRep D s t φ ∧ Matrix.rank (Matrix.of fun u i ↦ φ u i) = r} := by rfl
end PaperLib.PseudoEuclidean

/-! ### 2. Gower Centering, Matrix Inertia Pairs, and Gower's Theorem -/

namespace PaperLib.Matrix

section GowerCentering
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Gower's doubly centered matrix `-(I - 1 ℓᵀ) * M * (I - ℓ 1ᵀ)` associated to a square matrix `M`
and a weight vector `ℓ : V → ℝ`. -/
def gowerMatrix (M : Matrix V V ℝ) (ℓ : V → ℝ) : Matrix V V ℝ :=
  -((1 : Matrix V V ℝ) - Matrix.of fun _ v ↦ ℓ v) * M *
    ((1 : Matrix V V ℝ) - Matrix.of fun u _ ↦ ℓ u)
theorem gowerMatrix_def (M : Matrix V V ℝ) (ℓ : V → ℝ) : gowerMatrix M ℓ =
    -((1 : Matrix V V ℝ) - Matrix.of fun _ v ↦ ℓ v) * M *
      ((1 : Matrix V V ℝ) - Matrix.of fun u _ ↦ ℓ u) := by rfl

/-- Explicit entrywise expansion of `PaperLib.Matrix.gowerMatrix M ℓ`. -/
theorem gowerMatrix_apply (M : Matrix V V ℝ) (ℓ : V → ℝ) (u v : V) :
    gowerMatrix M ℓ u v = -M u v + (∑ x : V, ℓ x * M x v) + (∑ y : V, M u y * ℓ y) -
      ∑ x : V, ∑ y : V, ℓ x * M x y * ℓ y := by
  let C₁ : Matrix V V ℝ := (1 : Matrix V V ℝ) - Matrix.of fun _ x ↦ ℓ x
  let C₂ : Matrix V V ℝ := (1 : Matrix V V ℝ) - Matrix.of fun y _ ↦ ℓ y
  have hL (w y : V) : (C₁ * M) w y = M w y - ∑ x : V, ℓ x * M x y := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]; simp
  have hg : gowerMatrix M ℓ = -(C₁ * M * C₂) := by
    rw [gowerMatrix_def, Matrix.neg_mul, Matrix.neg_mul]
  rw [hg, Matrix.neg_apply, Matrix.mul_apply]
  simp only [hL, C₂, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, mul_sub, sub_mul,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_mul]
  rw [Finset.sum_comm]; ring
/-- Gower centering preserves matrix symmetry. -/
theorem isSymm_gowerMatrix {M : Matrix V V ℝ} (hM : M.IsSymm) (ℓ : V → ℝ) :
    (gowerMatrix M ℓ).IsSymm := by
  ext u v; rw [Matrix.transpose_apply, gowerMatrix_apply, gowerMatrix_apply, hM.apply v u]
  have h1 : (∑ x : V, ℓ x * M x u) = ∑ y : V, M u y * ℓ y :=
    Finset.sum_congr rfl fun x _ ↦ by rw [hM.apply x u, mul_comm]
  have h2 : (∑ y : V, M v y * ℓ y) = ∑ x : V, ℓ x * M x v :=
    Finset.sum_congr rfl fun y _ ↦ by rw [hM.apply v y, mul_comm]
  have h3 : (∑ x : V, ∑ y : V, ℓ x * M x y * ℓ y) = ∑ y : V, ∑ x : V, ℓ y * M y x * ℓ x := by
    rw [Finset.sum_comm]
  rw [h1, h2, h3]; ring
/-- Scalar linearity of `PaperLib.Matrix.gowerMatrix` in the matrix argument. -/
@[simp] theorem gowerMatrix_smul (c : ℝ) (M : Matrix V V ℝ) (ℓ : V → ℝ) :
    gowerMatrix (c • M) ℓ = c • gowerMatrix M ℓ := by
  rw [gowerMatrix_def, gowerMatrix_def, Matrix.mul_smul, Matrix.smul_mul]
/-- Negation linearity of `PaperLib.Matrix.gowerMatrix` in the matrix argument. -/
@[simp] theorem gowerMatrix_neg (M : Matrix V V ℝ) (ℓ : V → ℝ) :
    gowerMatrix (-M) ℓ = -gowerMatrix M ℓ := by simpa using gowerMatrix_smul (-1 : ℝ) M ℓ
/-- Subtracting a scalar multiple of the all-ones matrix leaves `PaperLib.Matrix.gowerMatrix`
unchanged whenever `∑ x, ℓ x = 1`. -/
theorem gowerMatrix_sub_const (M : Matrix V V ℝ) {ℓ : V → ℝ} (hℓ : ∑ x : V, ℓ x = 1) (c : ℝ) :
    gowerMatrix (M - c • Matrix.of fun _ _ ↦ (1 : ℝ)) ℓ = gowerMatrix M ℓ := by
  let C₁ : Matrix V V ℝ := (1 : Matrix V V ℝ) - Matrix.of fun _ v ↦ ℓ v
  let C₂ : Matrix V V ℝ := (1 : Matrix V V ℝ) - Matrix.of fun u _ ↦ ℓ u
  let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hJ : C₁ * J = 0 := by
    ext u y; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]; simp [J, hℓ]
  have hg (A : Matrix V V ℝ) : gowerMatrix A ℓ = -(C₁ * A * C₂) := by
    rw [gowerMatrix_def, Matrix.neg_mul, Matrix.neg_mul]
  have hsub : C₁ * (M - c • J) = C₁ * M := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hJ, smul_zero, sub_zero]
  rw [hg, hg, hsub]
/-- **Gower's centered Gram identity**: for any point configuration `φ : V → ℝ^{p,q}` and weight
vector `ℓ` with `∑ x, ℓ x = 1`, the `(u, v)` entry of `gowerMatrix (distMatrix p q φ) ℓ` equals
twice the signature inner product of the `ℓ`-centered points. -/
theorem gowerMatrix_distMatrix (p q : ℕ) (φ : V → Fin p ⊕ Fin q → ℝ) {ℓ : V → ℝ}
    (hℓ : ∑ x : V, ℓ x = 1) (u v : V) :
    gowerMatrix (PaperLib.PseudoEuclidean.distMatrix p q φ) ℓ u v =
      2 * PaperLib.PseudoEuclidean.signatureInner p q
      (φ u - ∑ x : V, ℓ x • φ x) (φ v - ∑ x : V, ℓ x • φ x) := by
  set m : Fin p ⊕ Fin q → ℝ := ∑ x : V, ℓ x • φ x
  set α : ℝ := ∑ x : V, ℓ x * QuadraticForm.realSignatureForm p q (φ x)
  have hsum1 (w : V) : ∑ x : V, ℓ x * PaperLib.PseudoEuclidean.distMatrix p q φ x w =
      α + QuadraticForm.realSignatureForm p q (φ w) -
        2 * PaperLib.PseudoEuclidean.signatureInner p q m (φ w) := by
    simp only [PaperLib.PseudoEuclidean.distMatrix_apply,
      PaperLib.PseudoEuclidean.realSignatureForm_sub,
      mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [show ∑ x : V, ℓ x * QuadraticForm.realSignatureForm p q (φ w) =
      QuadraticForm.realSignatureForm p q (φ w) by rw [← Finset.sum_mul, hℓ, one_mul]]
    congr 1; rw [PaperLib.PseudoEuclidean.signatureInner_sum_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [PaperLib.PseudoEuclidean.signatureInner_smul_left]; ring
  have hsum2 (w : V) : ∑ y : V, PaperLib.PseudoEuclidean.distMatrix p q φ w y * ℓ y =
      QuadraticForm.realSignatureForm p q (φ w) + α -
        2 * PaperLib.PseudoEuclidean.signatureInner p q (φ w) m := by
    have hsym := PaperLib.PseudoEuclidean.isSymm_distMatrix p q φ
    rw [show (∑ y : V, PaperLib.PseudoEuclidean.distMatrix p q φ w y * ℓ y) =
      ∑ y : V, ℓ y * PaperLib.PseudoEuclidean.distMatrix p q φ y w from
        Finset.sum_congr rfl fun y _ ↦ by rw [hsym.apply w y, mul_comm],
      hsum1 w, PaperLib.PseudoEuclidean.signatureInner_comm p q m (φ w)]; ring
  have hsum3 : ∑ x : V, ∑ y : V, ℓ x * PaperLib.PseudoEuclidean.distMatrix p q φ x y * ℓ y =
      2 * α - 2 * PaperLib.PseudoEuclidean.signatureInner p q m m := by
    rw [show (∑ x : V, ∑ y : V, ℓ x * PaperLib.PseudoEuclidean.distMatrix p q φ x y * ℓ y) =
      ∑ x : V, ℓ x * (∑ y : V, PaperLib.PseudoEuclidean.distMatrix p q φ x y * ℓ y) from
        Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring]
    simp only [hsum2, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [show ∑ x : V, ℓ x * α = α by rw [← Finset.sum_mul, hℓ, one_mul],
      show ∑ x : V, ℓ x * (2 * PaperLib.PseudoEuclidean.signatureInner p q (φ x) m) =
        2 * PaperLib.PseudoEuclidean.signatureInner p q m m by
        rw [PaperLib.PseudoEuclidean.signatureInner_sum_left, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [PaperLib.PseudoEuclidean.signatureInner_smul_left]; ring]
    ring
  rw [gowerMatrix_apply, hsum1 v, hsum2 u, hsum3, PaperLib.PseudoEuclidean.distMatrix_apply,
    PaperLib.PseudoEuclidean.realSignatureForm_sub,
    PaperLib.PseudoEuclidean.signatureInner_sub_left,
    PaperLib.PseudoEuclidean.signatureInner_sub_right,
    PaperLib.PseudoEuclidean.signatureInner_sub_right]
  ring
end GowerCentering

/-- The inertia pair `(sigPos, sigNeg)` of the real coordinate quadratic form `x ↦ x ⬝ᵥ (M *ᵥ x)`
of a square matrix `M`. -/
noncomputable def inertiaPair {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℕ × ℕ :=
  let _ := Classical.decEq V
  (_root_.sigPos M.toQuadraticForm', _root_.sigNeg M.toQuadraticForm')
theorem inertiaPair_def {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    inertiaPair M = (_root_.sigPos M.toQuadraticForm', _root_.sigNeg M.toQuadraticForm') := by
  rw [inertiaPair, Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›]
/-- Scaling a matrix by a positive real scalar preserves its `inertiaPair`. -/
@[simp] theorem inertiaPair_smul_of_pos {V : Type*} [Fintype V] {c : ℝ} (hc : 0 < c)
    (M : Matrix V V ℝ) : inertiaPair (c • M) = inertiaPair M := by
  classical rw [inertiaPair_def, inertiaPair_def, Matrix.toQuadraticForm'_smul,
    QuadraticForm.sigPos_smul_of_pos _ hc, QuadraticForm.sigNeg_smul_of_pos _ hc]
/-- Scaling a matrix by a negative real scalar swaps the components of its `inertiaPair`. -/
@[simp] theorem inertiaPair_smul_of_neg {V : Type*} [Fintype V] {c : ℝ} (hc : c < 0)
    (M : Matrix V V ℝ) : inertiaPair (c • M) = ((inertiaPair M).2, (inertiaPair M).1) := by
  classical rw [inertiaPair_def, inertiaPair_def, Matrix.toQuadraticForm'_smul,
    QuadraticForm.sigPos_smul_of_neg _ hc, QuadraticForm.sigNeg_smul_of_neg _ hc]
/-- Negating a matrix swaps the components of its `inertiaPair`. -/
@[simp] theorem inertiaPair_neg {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    inertiaPair (-M) = ((inertiaPair M).2, (inertiaPair M).1) := by
  simpa using inertiaPair_smul_of_neg (c := (-1 : ℝ)) neg_one_lt_zero M
/-- Congruence `P * M * Pᵀ` by an invertible matrix `P` preserves `PaperLib.Matrix.inertiaPair`. -/
theorem inertiaPair_congr {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hP : IsUnit P.det) (M : Matrix V V ℝ) : inertiaPair (P * M * Pᵀ) = inertiaPair M := by
  have heq : (P * M * Pᵀ).toQuadraticForm'.Equivalent M.toQuadraticForm' :=
    ⟨Matrix.isometryEquivCongr hP M⟩
  rw [inertiaPair_def, inertiaPair_def, heq.sigPos_eq, heq.sigNeg_eq]
/-- The zero-sum hyperplane `{x : V → ℝ | ∑ v, x v = 0}` in coordinate space `V → ℝ`. -/
def zeroSumHyperplane (V : Type*) [Fintype V] : Submodule ℝ (V → ℝ) where
  carrier := {x : V → ℝ | ∑ v : V, x v = 0}
  add_mem' {x y} hx hy := by
    change ∑ v : V, (x + y) v = 0
    simp only [Pi.add_apply, Finset.sum_add_distrib]; rw [hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change ∑ v : V, (c • x) v = 0
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; rw [hx, mul_zero]
@[simp, grind =] theorem mem_zeroSumHyperplane_iff {V : Type*} [Fintype V] {x : V → ℝ} :
    x ∈ zeroSumHyperplane V ↔ ∑ v : V, x v = 0 := by rfl
private lemma sigPos_and_sigNeg_comp_of_surjective {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [FiniteDimensional ℝ M₁] [AddCommGroup M₂] [Module ℝ M₂]
    (Q : QuadraticForm ℝ M₂) {f : M₁ →ₗ[ℝ] M₂} (hf : Function.Surjective f) :
    _root_.sigPos (Q.comp f) = _root_.sigPos Q ∧ _root_.sigNeg (Q.comp f) = _root_.sigNeg Q := by
  have hker : LinearMap.ker f ≤ (Q.comp f).radical := fun z hz ↦ by
    rw [LinearMap.mem_ker] at hz
    exact QuadraticMap.mem_radical_iff'.mpr ⟨by simp [hz], fun y ↦ by simp [map_add, hz]⟩
  have hequiv : ((Q.comp f).lift (LinearMap.ker f) hker).Equivalent Q :=
    ⟨{ toLinearEquiv := f.quotKerEquivOfSurjective hf
       map_app' := fun x ↦ Submodule.Quotient.induction_on _ x fun m ↦ by
         simp [LinearMap.quotKerEquivOfSurjective_apply_mk] }⟩
  exact ⟨by rw [← QuadraticForm.sigPos_lift (Q.comp f) (LinearMap.ker f) hker, hequiv.sigPos_eq],
    by rw [← QuadraticForm.sigNeg_lift (Q.comp f) (LinearMap.ker f) hker, hequiv.sigNeg_eq]⟩
/-- Quadratic-form identity for Gower centering: `(gowerMatrix M ℓ).toQuadraticForm' w` equals
`(-M).toQuadraticForm' (w - (∑ v, w v) • ℓ)`. -/
theorem toQuadraticForm'_gowerMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (ℓ w : V → ℝ) :
    (gowerMatrix M ℓ).toQuadraticForm' w = (-M).toQuadraticForm' (w - (∑ v : V, w v) • ℓ) := by
  let C₁ : Matrix V V ℝ := (1 : Matrix V V ℝ) - Matrix.of fun _ v ↦ ℓ v
  let C₂ : Matrix V V ℝ := (1 : Matrix V V ℝ) - Matrix.of fun u _ ↦ ℓ u
  have hC₁T : C₁ᵀ = C₂ := by ext u v; simp [C₁, C₂, Matrix.one_apply, eq_comm]
  have hC₂w : C₂ *ᵥ w = w - (∑ v : V, w v) • ℓ := by
    ext u; rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct, mul_comm, ← Finset.mul_sum]
  have hg : gowerMatrix M ℓ = -(C₁ * M * C₂) := by
    rw [gowerMatrix_def, Matrix.neg_mul, Matrix.neg_mul]
  rw [hg, Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply, Matrix.neg_mulVec,
    Matrix.neg_mulVec, dotProduct_neg, dotProduct_neg, neg_inj, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC₁T,
    ← Matrix.mulVec_mulVec, hC₂w]
/-- **Gower inertia hyperplane restriction**: for any normalized weight vector `ℓ` (`∑ x, ℓ x = 1`),
the inertia pair of `gowerMatrix M ℓ` equals `(sigNeg, sigPos)` of `M.toQuadraticForm'` restricted
to the zero-sum hyperplane `zeroSumHyperplane V`. -/
theorem inertiaPair_gowerMatrix_eq_restrict {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) {ℓ : V → ℝ} (hℓ : ∑ x : V, ℓ x = 1) :
    inertiaPair (gowerMatrix M ℓ) =
      (_root_.sigNeg (M.toQuadraticForm'.restrict (zeroSumHyperplane V)),
        _root_.sigPos (M.toQuadraticForm'.restrict (zeroSumHyperplane V))) := by
  let P₀ : (V → ℝ) →ₗ[ℝ] (V → ℝ) := LinearMap.id - (∑ v : V, LinearMap.proj v).smulRight ℓ
  have hmem (w : V → ℝ) : P₀ w ∈ zeroSumHyperplane V := by
    rw [mem_zeroSumHyperplane_iff]
    simp only [P₀, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.sum_apply, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hℓ, mul_one, sub_self]
  let P : (V → ℝ) →ₗ[ℝ] zeroSumHyperplane V := P₀.codRestrict (zeroSumHyperplane V) hmem
  have hPsurj : Function.Surjective P := fun ⟨w, hw⟩ ↦
    ⟨w, Subtype.ext (by rw [mem_zeroSumHyperplane_iff] at hw; ext u; simp [P, P₀, hw])⟩
  have hcomp : (gowerMatrix M ℓ).toQuadraticForm' =
      ((-M).toQuadraticForm'.restrict (zeroSumHyperplane V)).comp P := by
    ext w; rw [toQuadraticForm'_gowerMatrix_apply]; simp [P, P₀]
  obtain ⟨hpos, hneg⟩ := sigPos_and_sigNeg_comp_of_surjective
    ((-M).toQuadraticForm'.restrict (zeroSumHyperplane V)) hPsurj
  have hnegQ : (-M).toQuadraticForm'.restrict (zeroSumHyperplane V) =
      -(M.toQuadraticForm'.restrict (zeroSumHyperplane V)) := by
    ext w; simp [Matrix.toQuadraticForm'_neg]
  rw [inertiaPair_def, hcomp, hpos, hneg, hnegQ, sigPos_neg, sigNeg_neg]
/-- **Gower inertia invariance**: for any two weight vectors `ℓ₁, ℓ₂` summing to `1`, the Gower
matrices `gowerMatrix M ℓ₁` and `gowerMatrix M ℓ₂` have the same `inertiaPair`. -/
theorem inertiaPair_gowerMatrix_congr {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) {ℓ₁ ℓ₂ : V → ℝ} (hℓ₁ : ∑ x : V, ℓ₁ x = 1) (hℓ₂ : ∑ x : V, ℓ₂ x = 1) :
    inertiaPair (gowerMatrix M ℓ₁) = inertiaPair (gowerMatrix M ℓ₂) := by
  rw [inertiaPair_gowerMatrix_eq_restrict M hℓ₁, inertiaPair_gowerMatrix_eq_restrict M hℓ₂]
end PaperLib.Matrix

namespace PaperLib.PseudoEuclidean

/-- **Gower's Theorem (existence part)**: every symmetric hollow matrix `D` and weight vector `ℓ`
admit a dissimilarity representation in `ℝ^{p,q}`, where
`(p, q) = PaperLib.Matrix.inertiaPair (PaperLib.Matrix.gowerMatrix D ℓ)`,
whose coordinate matrix has full column rank `p + q`. -/
theorem exists_isDissimilarityRep_rank_eq_add_inertiaPair {V : Type*} [Fintype V] [DecidableEq V]
    {D : Matrix V V ℝ} (hSymm : D.IsSymm) (hDiag : ∀ u : V, D u u = 0) (ℓ : V → ℝ) :
    let pq := PaperLib.Matrix.inertiaPair (PaperLib.Matrix.gowerMatrix D ℓ)
    ∃ φ : V → Fin pq.1 ⊕ Fin pq.2 → ℝ, IsDissimilarityRep D pq.1 pq.2 φ ∧
      Matrix.rank (Matrix.of fun u i ↦ φ u i) = pq.1 + pq.2 := by
  intro pq
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  set G : Matrix V V ℝ := (1 / 2 : ℝ) • PaperLib.Matrix.gowerMatrix D ℓ
  set Q : QuadraticForm ℝ (V → ℝ) := G.toQuadraticForm'
  have hpq : (_root_.sigPos Q, _root_.sigNeg Q) = pq := by
    rw [← PaperLib.Matrix.inertiaPair_def G,
      PaperLib.Matrix.inertiaPair_smul_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hequiv : (Q.lift Q.radical le_rfl).Equivalent
      (QuadraticForm.realSignatureForm pq.1 pq.2) := by
    rw [QuadraticForm.equivalent_realSignatureForm_iff_sigPos_eq_and_sigNeg_eq
      (QuadraticMap.nondegenerate_lift_radical Q)]
    exact ⟨(QuadraticForm.sigPos_lift_radical Q).trans (congrArg Prod.fst hpq),
      (QuadraticForm.sigNeg_lift_radical Q).trans (congrArg Prod.snd hpq)⟩
  obtain ⟨e⟩ := hequiv
  let L : (V → ℝ) →ₗ[ℝ] (Fin pq.1 ⊕ Fin pq.2 → ℝ) := e.toLinearMap.comp Q.radical.mkQ
  have hLsurj : Function.Surjective L := e.surjective.comp (Submodule.mkQ_surjective Q.radical)
  have hLQ (w : V → ℝ) : QuadraticForm.realSignatureForm pq.1 pq.2 (L w) = Q w := by
    change QuadraticForm.realSignatureForm pq.1 pq.2 (e (Q.radical.mkQ w)) = Q w
    rw [e.map_app, Submodule.mkQ_apply, QuadraticMap.lift_mk]
  let φ : V → Fin pq.1 ⊕ Fin pq.2 → ℝ := fun u ↦ L (Pi.single u 1)
  refine ⟨φ, isDissimilarityRep_iff.mpr fun u v ↦ ?_, ?_⟩
  · rw [show φ u - φ v = L (Pi.single u 1 - Pi.single v 1) from (map_sub L _ _).symm, hLQ]
    set z : V → ℝ := Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)
    have hzsum : ∑ x : V, z x = 0 := by simp [z]
    have hQz : Q z = (1 / 2 : ℝ) * (-D).toQuadraticForm' z := by
      change G.toQuadraticForm' z = (1 / 2 : ℝ) * (-D).toQuadraticForm' z
      rw [Matrix.toQuadraticForm'_smul, smul_apply, smul_eq_mul,
        PaperLib.Matrix.toQuadraticForm'_gowerMatrix_apply, hzsum, zero_smul, sub_zero]
    have hDz : z ⬝ᵥ (D *ᵥ z) = -2 * D u v := by
      simp only [z, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, Matrix.mulVec_single_one]
      simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.col_apply, hDiag u, hDiag v, hSymm.apply v u]; ring
    rw [hQz, Matrix.toQuadraticForm'_apply, Matrix.neg_mulVec, dotProduct_neg, hDz]; ring
  · rw [Matrix.rank_eq_finrank_span_row]
    have htop : Submodule.span ℝ (Set.range fun u : V ↦ Pi.single u (1 : ℝ)) = ⊤ := by
      rw [eq_top_iff]; intro w _; rw [← Finset.univ_sum_single w]
      refine sum_mem fun u _ ↦ ?_
      rw [show Pi.single u (w u) = w u • Pi.single u (1 : ℝ) by ext x; simp [Pi.single_apply]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
    have hspan : Submodule.span ℝ (Set.range φ) = ⊤ := by
      rw [show Submodule.span ℝ (Set.range φ) = LinearMap.range L by
        rw [← Submodule.map_top L, ← htop, Submodule.map_span, ← Set.range_comp]; rfl,
        LinearMap.range_eq_top.mpr hLsurj]
    change Module.finrank ℝ (Submodule.span ℝ (Set.range φ)) = pq.1 + pq.2
    rw [hspan, finrank_top]; simp

/-- **Gower's Theorem (lower-bound part)**: for any dissimilarity representation
`φ : V → ℝ^{s,t}` of `D` and any normalized weight vector `ℓ`, the inertia pair `(p, q)` of
`PaperLib.Matrix.gowerMatrix D ℓ` satisfies `p ≤ s`, `q ≤ t`, and `p + q ≤ rank(X_φ)`. -/
theorem le_and_rank_ge_of_isDissimilarityRep {V : Type*} [Fintype V] [DecidableEq V]
    {D : Matrix V V ℝ} {s t : ℕ} {φ : V → Fin s ⊕ Fin t → ℝ} {ℓ : V → ℝ}
    (hℓ : ∑ x : V, ℓ x = 1) (hφ : IsDissimilarityRep D s t φ) :
    let pq := PaperLib.Matrix.inertiaPair (PaperLib.Matrix.gowerMatrix D ℓ)
    pq.1 ≤ s ∧ pq.2 ≤ t ∧ pq.1 + pq.2 ≤ Matrix.rank (Matrix.of fun u i ↦ φ u i) := by
  intro pq; subst hφ
  set m : Fin s ⊕ Fin t → ℝ := ∑ x : V, ℓ x • φ x
  let ψ : V → Fin s ⊕ Fin t → ℝ := fun u ↦ φ u - m
  let U : Submodule ℝ (Fin s ⊕ Fin t → ℝ) := Submodule.span ℝ (Set.range φ)
  let W : Submodule ℝ (Fin s ⊕ Fin t → ℝ) := Submodule.span ℝ (Set.range ψ)
  have hmU : m ∈ U := sum_mem fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  have hWU : W ≤ U := by
    rw [Submodule.span_le]; rintro _ ⟨u, rfl⟩
    exact sub_mem (Submodule.subset_span (s := Set.range φ) ⟨u, rfl⟩) hmU
  let F₀ : (V → ℝ) →ₗ[ℝ] (Fin s ⊕ Fin t → ℝ) := ∑ u : V, (LinearMap.proj u).smulRight (ψ u)
  have hF₀mem (c : V → ℝ) : F₀ c ∈ W := by
    simp only [F₀, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    exact sum_mem fun u _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  let F : (V → ℝ) →ₗ[ℝ] W := F₀.codRestrict W hF₀mem
  have hFsurj : Function.Surjective F := fun ⟨y, hy⟩ ↦ by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
    exact ⟨c, Subtype.ext (by simp [F, F₀])⟩
  set G : Matrix V V ℝ := (1 / 2 : ℝ) • PaperLib.Matrix.gowerMatrix (distMatrix s t φ) ℓ
  have hcomp : G.toQuadraticForm' =
      ((QuadraticForm.realSignatureForm s t).restrict W).comp F := by
    ext c
    simp only [QuadraticMap.comp_apply, QuadraticMap.restrict_apply, F, F₀,
      LinearMap.codRestrict_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, ← signatureInner_self, signatureInner_sum_left,
      signatureInner_sum_right, signatureInner_smul_left, signatureInner_smul_right]
    rw [Matrix.toQuadraticForm'_apply, dotProduct]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hg := PaperLib.Matrix.gowerMatrix_distMatrix s t φ hℓ u v
    simp only [G, Matrix.smul_apply, smul_eq_mul, ψ, m] at hg ⊢
    rw [hg, signatureInner_comm s t (φ v - ∑ x, ℓ x • φ x) (φ u - ∑ x, ℓ x • φ x)]; ring
  obtain ⟨hposG, hnegG⟩ := PaperLib.Matrix.sigPos_and_sigNeg_comp_of_surjective
    ((QuadraticForm.realSignatureForm s t).restrict W) hFsurj
  rw [← hcomp] at hposG hnegG
  have hpqG : (_root_.sigPos G.toQuadraticForm', _root_.sigNeg G.toQuadraticForm') = pq := by
    rw [← PaperLib.Matrix.inertiaPair_def G,
      PaperLib.Matrix.inertiaPair_smul_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hp : pq.1 = _root_.sigPos ((QuadraticForm.realSignatureForm s t).restrict W) :=
    (congrArg Prod.fst hpqG).symm.trans hposG
  have hq : pq.2 = _root_.sigNeg ((QuadraticForm.realSignatureForm s t).restrict W) :=
    (congrArg Prod.snd hpqG).symm.trans hnegG
  have hs : pq.1 ≤ s := hp.trans_le ((QuadraticForm.sigPos_restrict_le _ W).trans_eq
    (QuadraticForm.sigPos_realSignatureForm s t))
  have ht : pq.2 ≤ t := hq.trans_le ((QuadraticForm.sigNeg_restrict_le _ W).trans_eq
    (QuadraticForm.sigNeg_realSignatureForm s t))
  have hsumW := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := (QuadraticForm.realSignatureForm s t).restrict W)
  have hrank : Matrix.rank (Matrix.of fun u i ↦ φ u i) = Module.finrank ℝ U := by
    rw [Matrix.rank_eq_finrank_span_row]; rfl
  have hWU_dim : Module.finrank ℝ W ≤ Module.finrank ℝ U := Submodule.finrank_mono hWU
  refine ⟨hs, ht, ?_⟩; rw [hp, hq, hrank]; omega

/-- **Gower's Embeddability Criterion (Gower 1985, Theorem 8)**: a symmetric hollow matrix `D` is
representable in `ℝ^{s,t}` if and only if
`(PaperLib.Matrix.inertiaPair (PaperLib.Matrix.gowerMatrix D ℓ)).1 ≤ s` and
`(PaperLib.Matrix.inertiaPair (PaperLib.Matrix.gowerMatrix D ℓ)).2 ≤ t`
for a normalized weight vector `ℓ`. -/
theorem isRepresentableIn_iff_inertiaPair_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Matrix V V ℝ} (hSymm : D.IsSymm) (hDiag : ∀ u : V, D u u = 0) {ℓ : V → ℝ}
    (hℓ : ∑ x : V, ℓ x = 1) (s t : ℕ) :
    IsRepresentableIn D s t ↔
      (PaperLib.Matrix.inertiaPair (PaperLib.Matrix.gowerMatrix D ℓ)).1 ≤ s ∧
        (PaperLib.Matrix.inertiaPair (PaperLib.Matrix.gowerMatrix D ℓ)).2 ≤ t := by
  refine ⟨fun ⟨_, hφ⟩ ↦ ?_, fun ⟨hs, ht⟩ ↦ ?_⟩
  · obtain ⟨h1, h2, -⟩ := le_and_rank_ge_of_isDissimilarityRep hℓ hφ; exact ⟨h1, h2⟩
  · obtain ⟨φ₀, hφ₀, -⟩ := exists_isDissimilarityRep_rank_eq_add_inertiaPair hSymm hDiag ℓ
    exact IsRepresentableIn.mono hs ht ⟨φ₀, hφ₀⟩

/-- **Gower's Dimensionality Theorem (Gower 1985, Theorem 9)**: for any symmetric hollow matrix `D`
and normalized weight vector `ℓ`, the dissimilarity dimension `dissimilarityDim D` equals the sum
of the positive and negative inertia indices of `PaperLib.Matrix.gowerMatrix D ℓ`. -/
theorem dissimilarityDim_eq_add_inertiaPair {V : Type*} [Fintype V] [DecidableEq V]
    {D : Matrix V V ℝ} (hSymm : D.IsSymm) (hDiag : ∀ u : V, D u u = 0) {ℓ : V → ℝ}
    (hℓ : ∑ x : V, ℓ x = 1) :
    dissimilarityDim D =
      (PaperLib.Matrix.inertiaPair (PaperLib.Matrix.gowerMatrix D ℓ)).1 +
        (PaperLib.Matrix.inertiaPair (PaperLib.Matrix.gowerMatrix D ℓ)).2 := by
  let pq := PaperLib.Matrix.inertiaPair (PaperLib.Matrix.gowerMatrix D ℓ)
  refine IsLeast.csInf_eq ⟨?_, fun r ⟨s, t, φ, hφ, hr⟩ ↦ hr ▸
    (le_and_rank_ge_of_isDissimilarityRep hℓ hφ).2.2⟩
  obtain ⟨φ₀, hφ₀, hrank₀⟩ := exists_isDissimilarityRep_rank_eq_add_inertiaPair hSymm hDiag ℓ
  exact ⟨pq.1, pq.2, φ₀, hφ₀, hrank₀⟩

/-- For any symmetric hollow matrix `D` on a finite set `V`, the minimum ambient pseudo-Euclidean
dimension `s + t` over all `(s, t)` representing `D` equals Gower's rank-based
`dissimilarityDim D`. -/
theorem sInf_ambient_dim_eq_dissimilarityDim {V : Type*} [Finite V] {D : Matrix V V ℝ}
    (hSymm : D.IsSymm) (hDiag : ∀ u : V, D u u = 0) :
    sInf {d : ℕ | ∃ s t : ℕ, s + t = d ∧ IsRepresentableIn D s t} = dissimilarityDim D := by
  let _ : Fintype V := Fintype.ofFinite V; classical
  rcases isEmpty_or_nonempty V with hEmpty | hne
  · let φ₀ : V → Fin 0 ⊕ Fin 0 → ℝ := hEmpty.elim
    have hrep : IsDissimilarityRep D 0 0 φ₀ := Matrix.ext fun u ↦ hEmpty.elim u
    have h1 : IsLeast {d : ℕ | ∃ s t : ℕ, s + t = d ∧ IsRepresentableIn D s t} 0 :=
      ⟨⟨0, 0, rfl, φ₀, hrep⟩, fun _ _ ↦ Nat.zero_le _⟩
    have h2 : IsLeast {r : ℕ | ∃ (s t : ℕ) (φ : V → Fin s ⊕ Fin t → ℝ),
        IsDissimilarityRep D s t φ ∧ Matrix.rank (Matrix.of fun u i ↦ φ u i) = r} 0 := by
      refine ⟨⟨0, 0, φ₀, hrep, ?_⟩, fun _ _ ↦ Nat.zero_le _⟩
      simpa using Matrix.rank_le_card_width (Matrix.of fun u i ↦ φ₀ u i)
    rw [dissimilarityDim_def, h1.csInf_eq, h2.csInf_eq]
  · obtain ⟨u₀⟩ := hne
    let ℓ : V → ℝ := Pi.single u₀ 1
    have hℓ : ∑ x : V, ℓ x = 1 := by simp [ℓ]
    rw [dissimilarityDim_eq_add_inertiaPair hSymm hDiag hℓ]
    let pq := PaperLib.Matrix.inertiaPair (PaperLib.Matrix.gowerMatrix D ℓ)
    refine IsLeast.csInf_eq ⟨⟨pq.1, pq.2, rfl,
      (isRepresentableIn_iff_inertiaPair_le hSymm hDiag hℓ pq.1 pq.2).mpr ⟨le_rfl, le_rfl⟩⟩, ?_⟩
    rintro d ⟨s, t, rfl, hst⟩
    obtain ⟨hs, ht⟩ := (isRepresentableIn_iff_inertiaPair_le hSymm hDiag hℓ s t).mp hst; omega
end PaperLib.PseudoEuclidean

/-! ### 3. Symmetric-Matrix Main Angles and the Nozaki–Shinohara–Suda Inertia Theorem -/

namespace PaperLib.Matrix

private lemma isHermitian_of_isSymm {V : Type*} {M : Matrix V V ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq]

private lemma norm_sq_toLp {V : Type*} [Fintype V] (v : V → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

section MainAngles
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real Euclidean `τ`-eigenspace of a square matrix `M`, defined as the kernel of
`Matrix.toEuclideanLin M - τ • LinearMap.id`. -/
noncomputable def symmEigenspace (M : Matrix V V ℝ) (τ : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ V) := LinearMap.ker (Matrix.toEuclideanLin M - τ • LinearMap.id)
theorem symmEigenspace_def (M : Matrix V V ℝ) (τ : ℝ) :
    symmEigenspace M τ = LinearMap.ker (Matrix.toEuclideanLin M - τ • LinearMap.id) := by rfl
@[simp, grind =] theorem mem_symmEigenspace_iff (M : Matrix V V ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ V) : x ∈ symmEigenspace M τ ↔ M *ᵥ x.ofLp = τ • x.ofLp := by
  rw [symmEigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, Matrix.toLpLin_apply]
  exact ⟨fun h ↦ by simpa using congrArg WithLp.ofLp h,
    fun h ↦ by ext v; simpa using congrFun h v⟩
/-- The real orthogonal projection matrix onto `symmEigenspace M τ` in the standard basis of
`EuclideanSpace ℝ V`. -/
noncomputable def symmSpectralProj (M : Matrix V V ℝ) (τ : ℝ) : Matrix V V ℝ :=
  Matrix.toEuclideanLin.symm (symmEigenspace M τ).starProjection.toLinearMap
theorem symmSpectralProj_def (M : Matrix V V ℝ) (τ : ℝ) : symmSpectralProj M τ =
    Matrix.toEuclideanLin.symm (symmEigenspace M τ).starProjection.toLinearMap := by rfl
@[simp] theorem toEuclideanLin_symmSpectralProj (M : Matrix V V ℝ) (τ : ℝ) :
    Matrix.toEuclideanLin (symmSpectralProj M τ) =
      (symmEigenspace M τ).starProjection.toLinearMap := by
  rw [symmSpectralProj_def]; exact Matrix.toEuclideanLin.apply_symm_apply _
/-- Action of `symmSpectralProj M τ` on coordinate vectors via `Submodule.starProjection`. -/
theorem toLp_symmSpectralProj_mulVec (M : Matrix V V ℝ) (τ : ℝ) (v : V → ℝ) :
    WithLp.toLp 2 (symmSpectralProj M τ *ᵥ v) =
      (symmEigenspace M τ).starProjection (WithLp.toLp 2 v) := by
  simpa only [Matrix.toLpLin_apply, ContinuousLinearMap.coe_coe] using
    LinearMap.congr_fun (toEuclideanLin_symmSpectralProj M τ) (WithLp.toLp 2 v)
/-- Every spectral projection matrix `symmSpectralProj M τ` is symmetric. -/
theorem isSymm_symmSpectralProj (M : Matrix V V ℝ) (τ : ℝ) : (symmSpectralProj M τ).IsSymm := by
  have hH : (symmSpectralProj M τ).IsHermitian := by
    rw [← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_symmSpectralProj M]
    exact (symmEigenspace M τ).starProjection_isSymmetric
  simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
@[simp] theorem symmSpectralProj_transpose (M : Matrix V V ℝ) (τ : ℝ) :
    (symmSpectralProj M τ)ᵀ = symmSpectralProj M τ := isSymm_symmSpectralProj M τ
/-- Every spectral projection matrix `symmSpectralProj M τ` is idempotent. -/
@[simp] theorem symmSpectralProj_mul_self (M : Matrix V V ℝ) (τ : ℝ) :
    symmSpectralProj M τ * symmSpectralProj M τ = symmSpectralProj M τ := by
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  have hmul : Matrix.toEuclideanLin (symmSpectralProj M τ * symmSpectralProj M τ) x =
      Matrix.toEuclideanLin (symmSpectralProj M τ)
        (Matrix.toEuclideanLin (symmSpectralProj M τ) x) := by simp
  rw [hmul, toEuclideanLin_symmSpectralProj M]
  exact (symmEigenspace M τ).starProjection_eq_self_iff.mpr
    ((symmEigenspace M τ).starProjection_apply_mem x)
/-- Left multiplication by `M` scales `symmSpectralProj M τ` by `τ`. -/
@[simp] theorem mul_symmSpectralProj (M : Matrix V V ℝ) (τ : ℝ) :
    M * symmSpectralProj M τ = τ • symmSpectralProj M τ := by
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  have hmul : Matrix.toEuclideanLin (M * symmSpectralProj M τ) x =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin (symmSpectralProj M τ) x) := by simp
  have hmem := (symmEigenspace M τ).starProjection_apply_mem x
  rw [hmul, map_smul, toEuclideanLin_symmSpectralProj M]; ext u
  simpa [Matrix.toLpLin_apply] using congrFun ((mem_symmEigenspace_iff M τ _).mp hmem) u
/-- The **main angle** `β_M(τ)` of a real square matrix `M` at `τ`, equal to the normalized
Euclidean norm `(1 / √|V|) * ‖P_{E_M(τ)}(1)‖` of the orthogonal projection of the all-ones vector
onto `symmEigenspace M τ`. -/
noncomputable def mainAngle (M : Matrix V V ℝ) (τ : ℝ) : ℝ :=
  (1 / Real.sqrt (Fintype.card V : ℝ)) *
    ‖(symmEigenspace M τ).starProjection (WithLp.toLp 2 fun _ : V ↦ (1 : ℝ))‖
theorem mainAngle_def (M : Matrix V V ℝ) (τ : ℝ) : mainAngle M τ =
    (1 / Real.sqrt (Fintype.card V : ℝ)) *
      ‖(symmEigenspace M τ).starProjection (WithLp.toLp 2 fun _ : V ↦ (1 : ℝ))‖ := by rfl
/-- Bridge expressing `(mainAngle M τ) ^ 2` via `symmSpectralProj M τ *ᵥ (fun _ ↦ 1)`. -/
@[simp] theorem mainAngle_sq (M : Matrix V V ℝ) (τ : ℝ) :
    (mainAngle M τ) ^ 2 = (1 / (Fintype.card V : ℝ)) *
      ((symmSpectralProj M τ *ᵥ fun _ : V ↦ (1 : ℝ)) ⬝ᵥ
        (symmSpectralProj M τ *ᵥ fun _ : V ↦ (1 : ℝ))) := by
  rw [mainAngle_def, mul_pow, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    ← toLp_symmSpectralProj_mulVec M, norm_sq_toLp]
/-- Unnormalized squared main-angle identity `|V| * β_M(τ)^2 = ‖E_M(τ) 1‖^2`. -/
theorem card_mul_mainAngle_sq (M : Matrix V V ℝ) (τ : ℝ) :
    (Fintype.card V : ℝ) * (mainAngle M τ) ^ 2 =
      (symmSpectralProj M τ *ᵥ fun _ : V ↦ (1 : ℝ)) ⬝ᵥ
        (symmSpectralProj M τ *ᵥ fun _ : V ↦ (1 : ℝ)) := by
  rcases isEmpty_or_nonempty V with hEmpty | _
  · simp [Fintype.card_eq_zero]
  · rw [mainAngle_sq, ← mul_assoc,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
/-- Every main angle `mainAngle M τ` is nonnegative. -/
theorem mainAngle_nonneg (M : Matrix V V ℝ) (τ : ℝ) : 0 ≤ mainAngle M τ :=
  mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)
/-- Every main angle `mainAngle M τ` is at most `1`. -/
theorem mainAngle_le_one (M : Matrix V V ℝ) (τ : ℝ) : mainAngle M τ ≤ 1 := by
  rcases isEmpty_or_nonempty V with hEmpty | _
  · simp [mainAngle_def, Fintype.card_eq_zero]
  · rw [mainAngle_def]
    let j : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)
    have hj : ‖j‖ = Real.sqrt (Fintype.card V : ℝ) := by rw [EuclideanSpace.norm_eq]; simp [j]
    have hproj : ‖(symmEigenspace M τ).starProjection j‖ ≤ Real.sqrt (Fintype.card V : ℝ) :=
      ((symmEigenspace M τ).norm_starProjection_apply_le j).trans_eq hj
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card V : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    exact (mul_le_mul_of_nonneg_left hproj (one_div_nonneg.mpr hsqrt_pos.le)).trans_eq
      (one_div_mul_cancel hsqrt_pos.ne')
/-- `mainAngle M τ = 0` if and only if every `τ`-eigenvector in `symmEigenspace M τ` has coordinate
sum `0`. -/
theorem mainAngle_eq_zero_iff (M : Matrix V V ℝ) (τ : ℝ) :
    mainAngle M τ = 0 ↔ ∀ v ∈ symmEigenspace M τ, ∑ x : V, v.ofLp x = 0 := by
  rcases isEmpty_or_nonempty V with hEmpty | _
  · simp [mainAngle_def, Fintype.card_eq_zero]
  · have hsqrt : (1 / Real.sqrt (Fintype.card V : ℝ)) ≠ 0 :=
      one_div_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    rw [mainAngle_def, mul_eq_zero, or_iff_right hsqrt, norm_eq_zero,
      Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
/-- A real scalar `τ` is a **main eigenvalue** of `M` if `mainAngle M τ ≠ 0`. -/
def IsSymmMainEigenvalue (M : Matrix V V ℝ) (τ : ℝ) : Prop := mainAngle M τ ≠ 0
theorem isSymmMainEigenvalue_def (M : Matrix V V ℝ) (τ : ℝ) :
    IsSymmMainEigenvalue M τ ↔ mainAngle M τ ≠ 0 := by rfl
/-- `τ` is a main eigenvalue of `M` if and only if `M` admits a real `τ`-eigenvector with nonzero
coordinate sum. -/
theorem isSymmMainEigenvalue_iff_exists_eigenvector (M : Matrix V V ℝ) (τ : ℝ) :
    IsSymmMainEigenvalue M τ ↔ ∃ v : V → ℝ, M *ᵥ v = τ • v ∧ ∑ x : V, v x ≠ 0 := by
  rw [isSymmMainEigenvalue_def, ne_eq, mainAngle_eq_zero_iff]; push Not
  exact ⟨fun ⟨v, hv, hsum⟩ ↦ ⟨v.ofLp, (mem_symmEigenspace_iff M τ v).mp hv, hsum⟩,
    fun ⟨v, hv, hsum⟩ ↦ ⟨WithLp.toLp 2 v, (mem_symmEigenspace_iff M τ _).mpr hv, hsum⟩⟩

private lemma starProjection_symmEigenspace_eq_sum {M : Matrix V V ℝ} (hM : M.IsSymm) (τ : ℝ)
    (x : EuclideanSpace ℝ V) :
    (symmEigenspace M τ).starProjection x =
      ∑ k ∈ Finset.univ.filter (fun k : V ↦ (isHermitian_of_isSymm hM).eigenvalues k = τ),
        ⟪(isHermitian_of_isSymm hM).eigenvectorBasis k, x⟫_ℝ •
          (isHermitian_of_isSymm hM).eigenvectorBasis k := by
  let hH := isHermitian_of_isSymm hM; let b := hH.eigenvectorBasis; let lam := hH.eigenvalues
  let p : EuclideanSpace ℝ V := ∑ k ∈ Finset.univ.filter (fun k : V ↦ lam k = τ), ⟪b k, x⟫_ℝ • b k
  have hp_mem : p ∈ symmEigenspace M τ := sum_mem fun k hk ↦ Submodule.smul_mem _ _ <| by
    rw [Finset.mem_filter] at hk; rw [mem_symmEigenspace_iff]
    simpa [b, lam, hk.2] using hH.mulVec_eigenvectorBasis k
  have hcoeff_zero (y : EuclideanSpace ℝ V) (hy : y ∈ symmEigenspace M τ) (k : V)
      (hne : lam k ≠ τ) : ⟪b k, y⟫_ℝ = 0 := by
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) (b k) y
    have hy' : M.toEuclideanLin y = τ • y := by
      ext u; simpa [Matrix.toLpLin_apply] using congrFun ((mem_symmEigenspace_iff M τ y).mp hy) u
    rw [hH.toEuclideanLin_eigenvectorBasis k, hy', RCLike.ofReal_real_eq_id, id_eq,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
    exact (mul_eq_zero.mp (by dsimp [b, lam] at hsym ⊢; linarith :
      (lam k - τ) * ⟪b k, y⟫_ℝ = 0)).resolve_left (sub_ne_zero.mpr hne)
  refine (symmEigenspace M τ).eq_starProjection_of_mem_of_inner_eq_zero hp_mem fun y hy ↦ ?_
  have hx : x - p = ∑ k ∈ Finset.univ.filter (fun k : V ↦ ¬ lam k = τ), ⟪b k, x⟫_ℝ • b k := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : V ↦ lam k = τ)
      (fun k ↦ ⟪b k, x⟫_ℝ • b k)
    rw [b.sum_repr' x] at hsplit; exact (eq_sub_of_add_eq' hsplit).symm
  rw [hx, sum_inner]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  rw [inner_smul_left, RCLike.conj_to_real, hcoeff_zero y hy k hk.2, mul_zero]

private lemma card_mul_mainAngle_sq_eq_sum_eigenbasis {M : Matrix V V ℝ} (hM : M.IsSymm) (τ : ℝ) :
    (Fintype.card V : ℝ) * (mainAngle M τ) ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : V ↦ (isHermitian_of_isSymm hM).eigenvalues k = τ),
        ⟪(isHermitian_of_isSymm hM).eigenvectorBasis k,
          WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))⟫_ℝ ^ 2 := by
  let b := (isHermitian_of_isSymm hM).eigenvectorBasis
  let j : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)
  rw [card_mul_mainAngle_sq, ← norm_sq_toLp, toLp_symmSpectralProj_mulVec M,
    starProjection_symmEigenspace_eq_sum hM τ j, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inner_sum, Finset.sum_eq_single k]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, b.inner_eq_one k]; ring
  · intro m _ hmk; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      b.orthonormal.2 (Ne.symm hmk), mul_zero, mul_zero]
  · exact fun hknot ↦ False.elim (hknot hk)

/-- The finite set of real main eigenvalues of `M`, defined as the characteristic roots of `M`
whose main angle is nonzero. -/
noncomputable def symmMainEigenvalues (M : Matrix V V ℝ) : Finset ℝ :=
  M.charpoly.roots.toFinset.filter fun τ ↦ mainAngle M τ ≠ 0
theorem symmMainEigenvalues_def (M : Matrix V V ℝ) :
    symmMainEigenvalues M = M.charpoly.roots.toFinset.filter fun τ ↦ mainAngle M τ ≠ 0 := by rfl

/-- For a symmetric matrix `M`, `τ ∈ symmMainEigenvalues M` if and only if `τ` is a main eigenvalue
of `M`. -/
@[simp] theorem mem_symmMainEigenvalues_iff {M : Matrix V V ℝ} (hM : M.IsSymm) (τ : ℝ) :
    τ ∈ symmMainEigenvalues M ↔ IsSymmMainEigenvalue M τ := by
  rw [symmMainEigenvalues_def, Finset.mem_filter, isSymmMainEigenvalue_def, and_iff_right_iff_imp]
  intro hne
  have hcard : Fintype.card V ≠ 0 := fun h0 ↦ hne (by simp [mainAngle_def, h0])
  have hsq : (Fintype.card V : ℝ) * (mainAngle M τ) ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hcard) (pow_ne_zero 2 hne)
  rw [card_mul_mainAngle_sq_eq_sum_eigenbasis hM τ] at hsq
  obtain ⟨k, hk, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsq; rw [Finset.mem_filter] at hk
  rw [Multiset.mem_toFinset, (isHermitian_of_isSymm hM).roots_charpoly_eq_eigenvalues]
  simpa using ⟨k, hk.2⟩

private lemma sum_symmMainEigenvalues_eq_image {M : Matrix V V ℝ} (hM : M.IsSymm) (g : ℝ → ℝ)
    (hg : ∀ τ, mainAngle M τ = 0 → g τ = 0) :
    ∑ τ ∈ symmMainEigenvalues M, g τ =
      ∑ τ ∈ Finset.univ.image (isHermitian_of_isSymm hM).eigenvalues, g τ := by
  let hH := isHermitian_of_isSymm hM
  refine Finset.sum_subset (fun τ hτ ↦ ?_) fun τ _ hnot ↦ hg τ (by
    by_contra hne; exact hnot ((mem_symmMainEigenvalues_iff hM τ).mpr hne))
  rw [symmMainEigenvalues_def, Finset.mem_filter, Multiset.mem_toFinset,
    hH.roots_charpoly_eq_eigenvalues] at hτ
  obtain ⟨k, hk⟩ := by simpa using hτ.1
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩

/-- **Parseval's identity for main angles**: for any real symmetric matrix `M` on a nonempty finite
index type `V`, the squares of the main angles over `symmMainEigenvalues M` sum to `1`. -/
theorem sum_mainAngle_sq [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsSymm) :
    ∑ τ ∈ symmMainEigenvalues M, (mainAngle M τ) ^ 2 = 1 := by
  let hH := isHermitian_of_isSymm hM; let b := hH.eigenvectorBasis; let lam := hH.eigenvalues
  let j : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)
  rw [sum_symmMainEigenvalues_eq_image hM (fun τ ↦ (mainAngle M τ) ^ 2) (fun _ h ↦ by simp [h])]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card V : ℝ) ≠ 0)
  rw [mul_one, Finset.mul_sum]; simp_rw [card_mul_mainAngle_sq_eq_sum_eigenbasis hM]
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image lam) (g := lam)
    (fun k _ ↦ Finset.mem_image_of_mem lam (Finset.mem_univ k)) (fun k ↦ ⟪b k, j⟫_ℝ ^ 2)]
  have hparseval : ∑ k : V, ⟪b k, j⟫_ℝ ^ 2 = ‖j‖ ^ 2 := by
    have hinner := b.orthonormal.inner_sum (l₁ := fun k ↦ ⟪b k, j⟫_ℝ) (l₂ := fun k ↦ ⟪b k, j⟫_ℝ)
      Finset.univ
    rw [Finset.univ.sum_congr rfl (fun _ _ ↦ rfl), b.sum_repr' j,
      real_inner_self_eq_norm_sq] at hinner
    simpa [sq] using hinner.symm
  rw [hparseval, norm_sq_toLp]; simp [dotProduct]

/-- **Variational characterization of `(mainAngle M τ) ^ 2`**: when `τ` is a main eigenvalue of
`M`, the minimum Euclidean squared norm `v ⬝ᵥ v` over `{v : V → ℝ | M *ᵥ v = τ • v ∧ ∑ x, v x = 1}`
is `1 / (|V| * (mainAngle M τ) ^ 2)`. -/
theorem isLeast_dotProduct_self_of_isSymmMainEigenvalue {M : Matrix V V ℝ} {τ : ℝ}
    (hτ : IsSymmMainEigenvalue M τ) :
    IsLeast ((fun v : V → ℝ ↦ v ⬝ᵥ v) '' {v : V → ℝ | M *ᵥ v = τ • v ∧ ∑ x : V, v x = 1})
      (1 / ((Fintype.card V : ℝ) * (mainAngle M τ) ^ 2)) := by
  let j : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)
  set u : EuclideanSpace ℝ V := (symmEigenspace M τ).starProjection j
  have hcard_ne : Fintype.card V ≠ 0 := fun h0 ↦ hτ (by simp [mainAngle_def, h0])
  have hu_norm_sq : ‖u‖ ^ 2 = (Fintype.card V : ℝ) * (mainAngle M τ) ^ 2 := by
    rw [card_mul_mainAngle_sq, ← norm_sq_toLp, toLp_symmSpectralProj_mulVec M]
  have hu_pos : 0 < ‖u‖ ^ 2 :=
    hu_norm_sq ▸ mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard_ne)) (sq_pos_of_ne_zero hτ)
  have hu_j : ⟪u, j⟫_ℝ = ‖u‖ ^ 2 := by
    have horth := (symmEigenspace M τ).starProjection_inner_eq_zero j u
      ((symmEigenspace M τ).starProjection_apply_mem j)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at horth; rwa [real_inner_comm]
  refine ⟨?_, ?_⟩
  · let v₀ : EuclideanSpace ℝ V := (1 / ‖u‖ ^ 2) • u
    refine ⟨v₀.ofLp, ⟨(mem_symmEigenspace_iff M τ v₀).mp
      (Submodule.smul_mem _ _ ((symmEigenspace M τ).starProjection_apply_mem j)), ?_⟩, ?_⟩
    · have hsum : ∑ x : V, v₀.ofLp x = ⟪v₀, j⟫_ℝ := by
        simp [j, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      rw [hsum, inner_smul_left, RCLike.conj_to_real, hu_j, one_div_mul_cancel hu_pos.ne']
    · dsimp only; rw [← norm_sq_toLp, WithLp.toLp_ofLp, norm_smul,
        Real.norm_of_nonneg (one_div_nonneg.mpr hu_pos.le), mul_pow, ← hu_norm_sq]
      field_simp [hu_pos.ne']
  · rintro r ⟨v, ⟨hmul, hsum⟩, rfl⟩; dsimp only
    let vE : EuclideanSpace ℝ V := WithLp.toLp 2 v
    have horth := (symmEigenspace M τ).starProjection_inner_eq_zero j vE
      ((mem_symmEigenspace_iff M τ vE).mpr hmul)
    rw [inner_sub_left, sub_eq_zero] at horth
    have hvj : ⟪j, vE⟫_ℝ = 1 := by
      simpa [j, vE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hsum
    have hcs : (1 : ℝ) ≤ ‖u‖ * ‖vE‖ := (hvj.symm.trans horth) ▸ real_inner_le_norm u vE
    rw [← hu_norm_sq, div_le_iff₀' hu_pos, ← norm_sq_toLp]
    nlinarith [mul_self_le_mul_self zero_le_one hcs]

/-! #### Helpers for the Nozaki–Shinohara–Suda Inertia Theorem -/
private noncomputable def euclideanBilin (M : Matrix V V ℝ) :
    LinearMap.BilinForm ℝ (EuclideanSpace ℝ V) :=
  LinearMap.mk₂ ℝ (fun x y ↦ ⟪x, M.toEuclideanLin y⟫_ℝ) (fun x₁ x₂ _ ↦ inner_add_left x₁ x₂ _)
    (fun _ _ _ ↦ by rw [inner_smul_left, RCLike.conj_to_real, smul_eq_mul])
    (fun _ y₁ y₂ ↦ by rw [map_add, inner_add_right])
    (fun _ _ _ ↦ by rw [map_smul, inner_smul_right, smul_eq_mul])
private lemma isSymm_euclideanBilin {M : Matrix V V ℝ} (hM : M.IsSymm) :
    (euclideanBilin M).IsSymm := ⟨fun x y ↦ (real_inner_comm _ _).trans
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_of_isSymm hM)) y x)⟩
private lemma sigPos_and_sigNeg_euclideanBilin (M : Matrix V V ℝ) :
    (_root_.sigPos (euclideanBilin M).toQuadraticMap,
      _root_.sigNeg (euclideanBilin M).toQuadraticMap) = inertiaPair M := by
  have heq : (euclideanBilin M).toQuadraticMap.Equivalent M.toQuadraticForm' :=
    ⟨{ toLinearEquiv := WithLp.linearEquiv 2 ℝ (V → ℝ)
       map_app' := fun x ↦ by
         rw [Matrix.toQuadraticForm'_apply, LinearMap.BilinMap.toQuadraticMap_apply]
         change x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = ⟪x, M.toEuclideanLin x⟫_ℝ
         simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm] }⟩
  rw [inertiaPair_def, heq.sigPos_eq, heq.sigNeg_eq]
private lemma inertiaPair_gowerMatrix_eq_euclideanBilin_restrict (M : Matrix V V ℝ) {ℓ : V → ℝ}
    (hℓ : ∑ x : V, ℓ x = 1) :
    let H : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ (WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)))ᗮ
    inertiaPair (gowerMatrix M ℓ) = (_root_.sigNeg ((euclideanBilin M).restrict H).toQuadraticMap,
      _root_.sigPos ((euclideanBilin M).restrict H).toQuadraticMap) := by
  intro H; let j : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)
  have hmem (x : H) : x.1.ofLp ∈ zeroSumHyperplane V := by
    simpa [j, mem_zeroSumHyperplane_iff, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.2
  have hmem' (y : zeroSumHyperplane V) : WithLp.toLp 2 y.1 ∈ H := by
    have hy : ∑ v : V, y.1 v = 0 := mem_zeroSumHyperplane_iff.mp y.2
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (by simpa [j, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using hy)
  let e : H ≃ₗ[ℝ] zeroSumHyperplane V :=
    { toFun := fun x ↦ ⟨x.1.ofLp, hmem x⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun y ↦ ⟨WithLp.toLp 2 y.1, hmem' y⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl }
  have heq : ((euclideanBilin M).restrict H).toQuadraticMap.Equivalent
      (M.toQuadraticForm'.restrict (zeroSumHyperplane V)) :=
    ⟨{ toLinearEquiv := e, map_app' := fun x ↦ by
         rw [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
           LinearMap.BilinForm.restrict_apply, Matrix.toQuadraticForm'_apply]
         change x.1.ofLp ⬝ᵥ (M *ᵥ x.1.ofLp) = ⟪x.1, M.toEuclideanLin x.1⟫_ℝ
         simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm] }⟩
  rw [inertiaPair_gowerMatrix_eq_restrict M hℓ, heq.sigPos_eq, heq.sigNeg_eq]
private lemma sigPos_and_sigNeg_span_singleton_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : LinearMap.BilinForm ℝ E} {w : E} (hpos : 0 < B w w) :
    _root_.sigPos (B.restrict (ℝ ∙ w)).toQuadraticMap = 1 ∧
      _root_.sigNeg (B.restrict (ℝ ∙ w)).toQuadraticMap = 0 := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hpos
  have hpd : (B.restrict (ℝ ∙ w)).toQuadraticMap.PosDef := fun x hx0 ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hc0 : c ≠ 0 := fun h ↦ hx0 (Subtype.ext (by simp [← hc, h]))
    change B x.1 x.1 > 0
    rw [show B x.1 x.1 = c ^ 2 * B w w by
      simp only [← hc, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring]
    exact mul_pos (sq_pos_of_ne_zero hc0) hpos
  have hneg0 := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpd |>.1
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := (B.restrict (ℝ ∙ w)).toQuadraticMap)
  rw [hpd.anisotropic.radical_eq_bot, finrank_bot, hneg0, finrank_span_singleton hw0] at hsum
  exact ⟨by omega, hneg0⟩
private lemma sigPos_and_sigNeg_span_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : LinearMap.BilinForm ℝ E} {w : E} :
    (0 < B w w → _root_.sigPos (B.restrict (ℝ ∙ w)).toQuadraticMap = 1 ∧
      _root_.sigNeg (B.restrict (ℝ ∙ w)).toQuadraticMap = 0) ∧
    (B w w < 0 → _root_.sigPos (B.restrict (ℝ ∙ w)).toQuadraticMap = 0 ∧
      _root_.sigNeg (B.restrict (ℝ ∙ w)).toQuadraticMap = 1) ∧
    (B w w = 0 → _root_.sigPos (B.restrict (ℝ ∙ w)).toQuadraticMap = 0 ∧
      _root_.sigNeg (B.restrict (ℝ ∙ w)).toQuadraticMap = 0) := by
  refine ⟨sigPos_and_sigNeg_span_singleton_pos, fun hneg ↦ ?_, fun hzero ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := sigPos_and_sigNeg_span_singleton_pos (B := -B) (w := w) (by simpa using hneg)
    have hnegQ : ((-B).restrict (ℝ ∙ w)).toQuadraticMap = -(B.restrict (ℝ ∙ w)).toQuadraticMap :=
      by ext x; rfl
    rw [hnegQ, sigPos_neg] at h1; rw [hnegQ, sigNeg_neg] at h2; exact ⟨h2, h1⟩
  · have hall (x : ℝ ∙ w) : (B.restrict (ℝ ∙ w)).toQuadraticMap x = 0 := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2; change B x.1 x.1 = 0
      simp [← hc, map_smul, LinearMap.smul_apply, hzero]
    exact ⟨(QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).mp fun x ↦ (hall x).le,
      (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mp fun x ↦ (hall x).ge⟩
private lemma sigPos_and_sigNeg_sup_orthogonal {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {B : LinearMap.BilinForm ℝ E} (hBs : B.IsSymm)
    {S T : Submodule ℝ E} (hdisj : Disjoint S T) (horth : ∀ x ∈ S, ∀ y ∈ T, B x y = 0) :
    _root_.sigPos (B.restrict (S ⊔ T)).toQuadraticMap =
        _root_.sigPos (B.restrict S).toQuadraticMap + _root_.sigPos (B.restrict T).toQuadraticMap ∧
      _root_.sigNeg (B.restrict (S ⊔ T)).toQuadraticMap =
        _root_.sigNeg (B.restrict S).toQuadraticMap +
          _root_.sigNeg (B.restrict T).toQuadraticMap := by
  let S' : Submodule ℝ (S ⊔ T : Submodule ℝ E) := S.comap (S ⊔ T).subtype
  let T' : Submodule ℝ (S ⊔ T : Submodule ℝ E) := T.comap (S ⊔ T).subtype
  have hcompl : IsCompl S' T' := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun ⟨x, _⟩ ⟨hxS, hxT⟩ ↦ Subtype.ext ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨x, hxST⟩ _ ↦ ?_)⟩
    · exact (Submodule.mem_bot ℝ).mp (disjoint_iff.mp hdisj ▸ ⟨hxS, hxT⟩)
    · obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hxST
      exact Submodule.mem_sup.mpr ⟨⟨s, Submodule.mem_sup_left hs⟩, hs,
        ⟨t, Submodule.mem_sup_right ht⟩, ht, Subtype.ext rfl⟩
  have horth' : ∀ x ∈ S', ∀ y ∈ T', (B.restrict (S ⊔ T)) x y = 0 := fun x hx y hy ↦
    horth x.1 hx y.1 hy
  let eS : S' ≃ₗ[ℝ] S :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun y ↦ ⟨⟨y.1, Submodule.mem_sup_left y.2⟩, y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eT : T' ≃ₗ[ℝ] T :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun y ↦ ⟨⟨y.1, Submodule.mem_sup_right y.2⟩, y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hS : ((B.restrict (S ⊔ T)).restrict S').toQuadraticMap.Equivalent
      (B.restrict S).toQuadraticMap := ⟨{ toLinearEquiv := eS, map_app' := fun _ ↦ rfl }⟩
  have hT : ((B.restrict (S ⊔ T)).restrict T').toQuadraticMap.Equivalent
      (B.restrict T).toQuadraticMap := ⟨{ toLinearEquiv := eT, map_app' := fun _ ↦ rfl }⟩
  exact ⟨by rw [LinearMap.BilinForm.sigPos_of_isCompl_orthogonal (hBs.restrict _) hcompl horth',
      hS.sigPos_eq, hT.sigPos_eq],
    by rw [LinearMap.BilinForm.sigNeg_of_isCompl_orthogonal (hBs.restrict _) hcompl horth',
      hS.sigNeg_eq, hT.sigNeg_eq]⟩
/-- Hyperbolic-plane splitting lemma for Case 1 (`B w₀ w₀ = 0`, `B x w₀ = ⟪x, j⟫_ℝ`). -/
private lemma inertia_restrict_hyperbolic_case {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {B : LinearMap.BilinForm ℝ E} (hBs : B.IsSymm)
    {j w₀ : E} {n : ℝ} (hn_pos : 0 < n) (hjj : ⟪j, j⟫_ℝ = n) (hBw₀ : ∀ x, B x w₀ = ⟪x, j⟫_ℝ)
    (hBw00 : B w₀ w₀ = 0) :
    let H : Submodule ℝ E := (ℝ ∙ j)ᗮ
    _root_.sigPos (B.restrict H).toQuadraticMap + 1 = _root_.sigPos B.toQuadraticMap ∧
      _root_.sigNeg (B.restrict H).toQuadraticMap + 1 = _root_.sigNeg B.toQuadraticMap := by
  intro H; have hn_ne : n ≠ 0 := hn_pos.ne'
  have hmem_H (x : E) : x ∈ H ↔ ⟪x, j⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left
  set α : ℝ := B j j
  have hBjw₀ : B j w₀ = n := by rw [hBw₀, hjj]
  have hBw₀j : B w₀ j = n := by rw [hBs.eq, hBjw₀]
  let c₁ : ℝ := (n - α) / (2 * n)
  let c₂ : ℝ := -(n + α) / (2 * n)
  let e₁ : E := j + c₁ • w₀
  let e₂ : E := j + c₂ • w₀
  have hB_lin (a d : ℝ) : B (j + a • w₀) (j + d • w₀) = α + (a + d) * n := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hBjw₀, hBw₀j, hBw00]; dsimp [α]; ring
  have hBe₁e₁ : B e₁ e₁ = n := by rw [hB_lin c₁ c₁]; dsimp [c₁]; field_simp [hn_ne]; ring
  have hBe₂e₂ : B e₂ e₂ = -n := by rw [hB_lin c₂ c₂]; dsimp [c₂]; field_simp [hn_ne]; ring
  have hBe₁e₂ : B e₁ e₂ = 0 := by rw [hB_lin c₁ c₂]; dsimp [c₁, c₂]; field_simp [hn_ne]; ring
  have he₁_sub_e₂ : e₁ - e₂ = w₀ := by
    dsimp [e₁, e₂]; rw [add_sub_add_left_eq_sub, ← sub_smul]
    rw [show c₁ - c₂ = 1 by dsimp [c₁, c₂]; field_simp [hn_ne]; ring, one_smul]
  let U : Submodule ℝ E := LinearMap.ker (B.flip e₁) ⊓ LinearMap.ker (B.flip e₂)
  have hmem_U (u : E) : u ∈ U ↔ B u e₁ = 0 ∧ B u e₂ = 0 := Iff.rfl
  have hU_w₀ (u : E) (hu : u ∈ U) : B u w₀ = 0 := by
    obtain ⟨h1, h2⟩ := (hmem_U u).mp hu; rw [← he₁_sub_e₂, map_sub, h1, h2, sub_self]
  have hU_j (u : E) (hu : u ∈ U) : B u j = 0 := by
    obtain ⟨h1, _⟩ := (hmem_U u).mp hu
    rw [show j = e₁ - c₁ • w₀ by simp [e₁], map_sub, map_smul, h1, hU_w₀ u hu, smul_zero, sub_zero]
  let P₂ : Submodule ℝ E := (ℝ ∙ e₁) ⊔ (ℝ ∙ e₂)
  have hUP₂ : IsCompl U P₂ := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun u ⟨huU, huP⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp huP
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
      obtain ⟨h1, h2⟩ := (hmem_U _).mp huU
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hBe₁e₁, hBe₂e₂, hBe₁e₂, hBs.eq e₂ e₁] at h1 h2
      have ha : a = 0 := by nlinarith [hn_pos]
      have hd : d = 0 := by nlinarith [hn_pos]
      simp [ha, hd]
    · let a : ℝ := B x e₁ / n; let d : ℝ := -B x e₂ / n
      have hxU : x - (a • e₁ + d • e₂) ∈ U := by
        rw [hmem_U]; simp only [map_sub, map_add, map_smul, LinearMap.sub_apply,
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hBe₁e₁, hBe₁e₂, hBs.eq e₂ e₁, hBe₁e₂, hBe₂e₂]
        dsimp [a, d]; constructor <;> (field_simp [hn_ne]; ring)
      have hpP : a • e₁ + d • e₂ ∈ P₂ := add_mem
        (Submodule.mem_sup_left (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)))
      simpa using add_mem (Submodule.mem_sup_left hxU) (Submodule.mem_sup_right hpP)
  have horth_UP₂ : ∀ u ∈ U, ∀ p ∈ P₂, B u p = 0 := fun u hu p hp ↦ by
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hp
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
    obtain ⟨h1, h2⟩ := (hmem_U u).mp hu; simp [map_add, map_smul, h1, h2]
  have hdisj_e₁e₂ : Disjoint (ℝ ∙ e₁) (ℝ ∙ e₂) :=
    disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx1
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hx2
      have h0 := congrArg (fun v ↦ B v e₁) hd.symm
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hBe₁e₁, hBs.eq e₂ e₁,
        hBe₁e₂, mul_zero] at h0
      simp [(mul_eq_zero.mp h0).resolve_right hn_ne])
  have horth_e₁e₂ : ∀ x ∈ (ℝ ∙ e₁), ∀ y ∈ (ℝ ∙ e₂), B x y = 0 := fun x hx y hy ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [map_smul, LinearMap.smul_apply, hBe₁e₂]
  obtain ⟨hP₂_pos, hP₂_neg⟩ := sigPos_and_sigNeg_sup_orthogonal hBs hdisj_e₁e₂ horth_e₁e₂
  obtain ⟨he₁_pos, he₁_neg⟩ :=
    (sigPos_and_sigNeg_span_singleton (B := B) (w := e₁)).1 (hBe₁e₁ ▸ hn_pos)
  obtain ⟨he₂_pos, he₂_neg⟩ :=
    (sigPos_and_sigNeg_span_singleton (B := B) (w := e₂)).2.1 (by rw [hBe₂e₂]; linarith)
  have hB_pos := LinearMap.BilinForm.sigPos_of_isCompl_orthogonal hBs hUP₂ horth_UP₂
  have hB_neg := LinearMap.BilinForm.sigNeg_of_isCompl_orthogonal hBs hUP₂ horth_UP₂
  dsimp [P₂] at hB_pos hB_neg
  have hH_eq : H = U ⊔ (ℝ ∙ w₀) := le_antisymm
    (fun x hxH ↦ by
      obtain ⟨u, huU, p, hpP, rfl⟩ :=
        Submodule.mem_sup.mp (hUP₂.sup_eq_top ▸ Submodule.mem_top (x := x))
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hpP
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
      have had : a + d = 0 := by
        have hw0 : B (u + (a • e₁ + d • e₂)) w₀ = 0 := (hBw₀ _).trans ((hmem_H _).mp hxH)
        have he₁w₀ : B e₁ w₀ = n := by rw [← he₁_sub_e₂, map_sub, hBe₁e₁, hBe₁e₂, sub_zero]
        have he₂w₀ : B e₂ w₀ = n := by
          rw [← he₁_sub_e₂, map_sub, hBs.eq e₂ e₁, hBe₁e₂, hBe₂e₂, zero_sub, neg_neg]
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hU_w₀ u huU, he₁w₀, he₂w₀] at hw0
        nlinarith [hn_pos]
      rw [show a • e₁ + d • e₂ = a • w₀ by
        rw [show d = -a by linarith, neg_smul, ← sub_eq_add_neg, ← smul_sub, he₁_sub_e₂]]
      have ha_mem : a • w₀ ∈ (ℝ ∙ w₀) :=
        Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)
      exact add_mem (Submodule.mem_sup_left huU) (Submodule.mem_sup_right ha_mem))
    (sup_le (fun u hu ↦ (hmem_H u).mpr ((hBw₀ u).symm.trans (hU_w₀ u hu)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ((hmem_H w₀).mpr (by rw [← hBw₀, hBw00])))))
  have hdisj_Uw₀ : Disjoint U (ℝ ∙ w₀) :=
    disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxU, hxw₀⟩ ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxw₀
      have h0 : c * n = 0 := by
        simpa [map_smul, LinearMap.smul_apply, smul_eq_mul, hBw₀j] using hU_j _ hxU
      simp [(mul_eq_zero.mp h0).resolve_right hn_ne])
  have horth_Uw₀ : ∀ u ∈ U, ∀ y ∈ (ℝ ∙ w₀), B u y = 0 := fun u hu y hy ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy; rw [map_smul, hU_w₀ u hu, smul_zero]
  obtain ⟨hH_pos, hH_neg⟩ := sigPos_and_sigNeg_sup_orthogonal hBs hdisj_Uw₀ horth_Uw₀
  obtain ⟨hw₀_pos, hw₀_neg⟩ := (sigPos_and_sigNeg_span_singleton (B := B) (w := w₀)).2.2 hBw00
  rw [← hH_eq] at hH_pos hH_neg
  exact ⟨by omega, by omega⟩

/-- **Nozaki–Shinohara–Suda Gower Inertia Theorem**: for any real symmetric matrix `M` on a
nonempty finite index set `V` and any normalized weight vector `ℓ` (`∑ x, ℓ x = 1`), let
`pq := inertiaPair M` and `S := ∑ τ ∈ symmMainEigenvalues M, (mainAngle M τ) ^ 2 / τ`. Then:
1. If `∀ v, M *ᵥ v = 0 → ∑ x, v x = 0` and `S = 0`, then
   `inertiaPair (gowerMatrix M ℓ) = (pq.2 - 1, pq.1 - 1) ∧ 1 ≤ pq.1 ∧ 1 ≤ pq.2`.
2. If `∀ v, M *ᵥ v = 0 → ∑ x, v x = 0` and `0 < S`, then
   `inertiaPair (gowerMatrix M ℓ) = (pq.2, pq.1 - 1) ∧ 1 ≤ pq.1`.
3. If `∀ v, M *ᵥ v = 0 → ∑ x, v x = 0` and `S < 0`, then
   `inertiaPair (gowerMatrix M ℓ) = (pq.2 - 1, pq.1) ∧ 1 ≤ pq.2`.
4. If `∃ v, M *ᵥ v = 0 ∧ ∑ x, v x ≠ 0`, then `inertiaPair (gowerMatrix M ℓ) = (pq.2, pq.1)`. -/
theorem inertiaPair_gowerMatrix_of_mainAngles [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsSymm)
    {ℓ : V → ℝ} (hℓ : ∑ x : V, ℓ x = 1) :
    let pq := inertiaPair M
    let S := ∑ τ ∈ symmMainEigenvalues M, (mainAngle M τ) ^ 2 / τ
    ((∀ v : V → ℝ, M *ᵥ v = 0 → ∑ x : V, v x = 0) → S = 0 →
      inertiaPair (gowerMatrix M ℓ) = (pq.2 - 1, pq.1 - 1) ∧ 1 ≤ pq.1 ∧ 1 ≤ pq.2) ∧
    ((∀ v : V → ℝ, M *ᵥ v = 0 → ∑ x : V, v x = 0) → 0 < S →
      inertiaPair (gowerMatrix M ℓ) = (pq.2, pq.1 - 1) ∧ 1 ≤ pq.1) ∧
    ((∀ v : V → ℝ, M *ᵥ v = 0 → ∑ x : V, v x = 0) → S < 0 →
      inertiaPair (gowerMatrix M ℓ) = (pq.2 - 1, pq.1) ∧ 1 ≤ pq.2) ∧
    ((∃ v : V → ℝ, M *ᵥ v = 0 ∧ ∑ x : V, v x ≠ 0) →
      inertiaPair (gowerMatrix M ℓ) = (pq.2, pq.1)) := by
  intro pq S
  let B := euclideanBilin M
  have hBs : B.IsSymm := isSymm_euclideanBilin hM
  let j : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)
  let H : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ j)ᗮ
  have hmem_H (x : EuclideanSpace ℝ V) : x ∈ H ↔ ⟪x, j⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left
  have hj_sum (x : EuclideanSpace ℝ V) : ⟪x, j⟫_ℝ = ∑ v : V, x.ofLp v := by
    simp [j, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hjj : ⟪j, j⟫_ℝ = n := by rw [hj_sum]; simp [j, n]
  have hpqB := sigPos_and_sigNeg_euclideanBilin M
  have hpB : _root_.sigPos B.toQuadraticMap = pq.1 := congrArg Prod.fst hpqB
  have hqB : _root_.sigNeg B.toQuadraticMap = pq.2 := congrArg Prod.snd hpqB
  have hgowerH : inertiaPair (gowerMatrix M ℓ) =
      (_root_.sigNeg (B.restrict H).toQuadraticMap,
        _root_.sigPos (B.restrict H).toQuadraticMap) :=
    inertiaPair_gowerMatrix_eq_euclideanBilin_restrict M hℓ
  have hcompl_H_of_ne {z : EuclideanSpace ℝ V} (hzj : ⟪z, j⟫_ℝ ≠ 0) : IsCompl H (ℝ ∙ z) := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxH, hxz⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxz
      have hc : c * ⟪z, j⟫_ℝ = 0 := by
        simpa [inner_smul_left, RCLike.conj_to_real] using (hmem_H _).mp hxH
      simp [(mul_eq_zero.mp hc).resolve_right hzj]
    · let c : ℝ := ⟪x, j⟫_ℝ / ⟪z, j⟫_ℝ
      have hsub : x - c • z ∈ H := by
        rw [hmem_H, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        dsimp [c]; field_simp [hzj]; ring
      simpa using add_mem (Submodule.mem_sup_left hsub)
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self z)))
  have hcase4 : (∃ v : V → ℝ, M *ᵥ v = 0 ∧ ∑ x : V, v x ≠ 0) →
      inertiaPair (gowerMatrix M ℓ) = (pq.2, pq.1) := by
    rintro ⟨v, hv0, hvsum⟩
    let z : EuclideanSpace ℝ V := WithLp.toLp 2 v
    have hzj : ⟪z, j⟫_ℝ ≠ 0 := by rwa [hj_sum]
    have hBz (x : EuclideanSpace ℝ V) : B x z = 0 := by
      have hMz : M.toEuclideanLin z = 0 := by
        ext u; simpa [z, Matrix.toLpLin_apply] using congrFun hv0 u
      change ⟪x, M.toEuclideanLin z⟫_ℝ = 0; rw [hMz, inner_zero_right]
    have horth : ∀ x ∈ H, ∀ y ∈ (ℝ ∙ z), B x y = 0 := fun x _ y hy ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy; simp [map_smul, hBz]
    obtain ⟨hz_pos, hz_neg⟩ := (sigPos_and_sigNeg_span_singleton (B := B) (w := z)).2.2 (hBz z)
    have hs1 := LinearMap.BilinForm.sigPos_of_isCompl_orthogonal hBs (hcompl_H_of_ne hzj) horth
    have hs2 := LinearMap.BilinForm.sigNeg_of_isCompl_orthogonal hBs (hcompl_H_of_ne hzj) horth
    rw [hpB, hz_pos, add_zero] at hs1; rw [hqB, hz_neg, add_zero] at hs2
    rw [hgowerH, ← hs2, ← hs1]
  have hcases123 (hker : ∀ v : V → ℝ, M *ᵥ v = 0 → ∑ x : V, v x = 0) :
      (S = 0 → inertiaPair (gowerMatrix M ℓ) = (pq.2 - 1, pq.1 - 1) ∧ 1 ≤ pq.1 ∧ 1 ≤ pq.2) ∧
      (0 < S → inertiaPair (gowerMatrix M ℓ) = (pq.2, pq.1 - 1) ∧ 1 ≤ pq.1) ∧
      (S < 0 → inertiaPair (gowerMatrix M ℓ) = (pq.2 - 1, pq.1) ∧ 1 ≤ pq.2) := by
    let hH_mat := isHermitian_of_isSymm hM
    let b := hH_mat.eigenvectorBasis; let lam := hH_mat.eigenvalues
    let w₀ : EuclideanSpace ℝ V := ∑ i : V, ((lam i)⁻¹ * ⟪b i, j⟫_ℝ) • b i
    have hbij_zero (i : V) (hi : lam i = 0) : ⟪b i, j⟫_ℝ = 0 := by
      rw [hj_sum]
      exact hker (b i).ofLp (by simpa [b, lam, hi] using hH_mat.mulVec_eigenvectorBasis i)
    have hMw₀ : M.toEuclideanLin w₀ = j := by
      rw [map_sum]; conv_rhs => rw [← b.sum_repr' j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hH_mat.toEuclideanLin_eigenvectorBasis i, RCLike.ofReal_real_eq_id, id_eq,
        smul_smul]
      by_cases hi : lam i = 0
      · simp [lam, hi, hbij_zero i hi]
      · congr 1; change ((lam i)⁻¹ * ⟪b i, j⟫_ℝ) * lam i = ⟪b i, j⟫_ℝ; field_simp [hi]
    have hBw₀ (x : EuclideanSpace ℝ V) : B x w₀ = ⟪x, j⟫_ℝ := by
      change ⟪x, M.toEuclideanLin w₀⟫_ℝ = ⟪x, j⟫_ℝ; rw [hMw₀]
    have hBw₀w₀ : B w₀ w₀ = n * S := by
      rw [hBw₀ w₀]
      have h1 : ⟪w₀, j⟫_ℝ = ∑ i : V, (lam i)⁻¹ * ⟪b i, j⟫_ℝ ^ 2 := by
        rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real, sq]; ring
      have hS_img : S = ∑ τ ∈ Finset.univ.image lam, (mainAngle M τ) ^ 2 / τ :=
        sum_symmMainEigenvalues_eq_image hM (fun τ ↦ (mainAngle M τ) ^ 2 / τ)
          (fun _ h ↦ by simp [h])
      rw [h1, hS_img, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.univ.image lam) (g := lam)
        (fun i _ ↦ Finset.mem_image_of_mem lam (Finset.mem_univ i))
        (fun i ↦ (lam i)⁻¹ * ⟪b i, j⟫_ℝ ^ 2)]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hpull : (∑ x ∈ Finset.univ.filter (fun x ↦ lam x = τ), (lam x)⁻¹ * ⟪b x, j⟫_ℝ ^ 2) =
          τ⁻¹ * ∑ x ∈ Finset.univ.filter (fun x ↦ lam x = τ), ⟪b x, j⟫_ℝ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [hpull, ← card_mul_mainAngle_sq_eq_sum_eigenbasis hM τ, div_eq_mul_inv]; dsimp [n]; ring
    have horth_Hw₀ : ∀ x ∈ H, ∀ y ∈ (ℝ ∙ w₀), B x y = 0 := fun x hx y hy ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul, hBw₀, (hmem_H x).mp hx, smul_zero]
    refine ⟨fun hS0 ↦ ?_, fun hSpos ↦ ?_, fun hSneg ↦ ?_⟩
    · have hBw00 : B w₀ w₀ = 0 := by rw [hBw₀w₀, hS0, mul_zero]
      obtain ⟨hpos1, hneg1⟩ := inertia_restrict_hyperbolic_case hBs hn_pos hjj hBw₀ hBw00
      rw [hpB] at hpos1; rw [hqB] at hneg1; rw [hgowerH]; dsimp [H]
      exact ⟨Prod.ext (by omega) (by omega), by omega, by omega⟩
    · have hBw0_pos : 0 < B w₀ w₀ := hBw₀w₀ ▸ mul_pos hn_pos hSpos
      have hcompl := hcompl_H_of_ne (hBw₀ w₀ ▸ hBw0_pos.ne')
      obtain ⟨hw0_pos, hw0_neg⟩ := (sigPos_and_sigNeg_span_singleton (B := B) (w := w₀)).1 hBw0_pos
      have hs1 := LinearMap.BilinForm.sigPos_of_isCompl_orthogonal hBs hcompl horth_Hw₀
      have hs2 := LinearMap.BilinForm.sigNeg_of_isCompl_orthogonal hBs hcompl horth_Hw₀
      rw [hpB, hw0_pos] at hs1; rw [hqB, hw0_neg, add_zero] at hs2
      rw [hgowerH, ← hs2]; exact ⟨Prod.ext rfl (by omega), by omega⟩
    · have hBw0_neg : B w₀ w₀ < 0 := hBw₀w₀ ▸ mul_neg_of_pos_of_neg hn_pos hSneg
      have hcompl := hcompl_H_of_ne (hBw₀ w₀ ▸ hBw0_neg.ne)
      obtain ⟨hw0_pos, hw0_neg⟩ :=
        (sigPos_and_sigNeg_span_singleton (B := B) (w := w₀)).2.1 hBw0_neg
      have hs1 := LinearMap.BilinForm.sigPos_of_isCompl_orthogonal hBs hcompl horth_Hw₀
      have hs2 := LinearMap.BilinForm.sigNeg_of_isCompl_orthogonal hBs hcompl horth_Hw₀
      rw [hpB, hw0_pos, add_zero] at hs1; rw [hqB, hw0_neg] at hs2
      rw [hgowerH, ← hs1]; exact ⟨Prod.ext (by omega) rfl, by omega⟩
  exact ⟨fun hker h0 ↦ (hcases123 hker).1 h0,
    fun hker hpos ↦ (hcases123 hker).2.1 hpos,
    fun hker hneg ↦ (hcases123 hker).2.2 hneg, hcase4⟩

end MainAngles

/-! ### 4. Explicit Low-Dimensional Benchmark Witnesses -/
section Witnesses
private lemma inertiaPair_diagonal_fin_two (a b : ℝ) :
    inertiaPair (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then a else b) =
      ((if 0 < a then 1 else 0) + (if 0 < b then 1 else 0),
        (if a < 0 then 1 else 0) + (if b < 0 then 0 + 1 else 0)) := by
  rw [inertiaPair_def, Matrix.toQuadraticForm'_diagonal,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter,
    Fin.sum_univ_two, Fin.sum_univ_two, zero_add]; rfl
private lemma ker_diagonal_fin_two_sum_eq_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (v : Fin 2 → ℝ) (hv : (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then a else b) *ᵥ v = 0) :
    ∑ x : Fin 2, v x = 0 := by
  have h0 :=
    (mul_eq_zero.mp (by simpa [Matrix.mulVec_diagonal] using congrFun hv 0)).resolve_left ha
  have h1 :=
    (mul_eq_zero.mp (by simpa [Matrix.mulVec_diagonal] using congrFun hv 1)).resolve_left hb
  simp [Fin.sum_univ_two, h0, h1]

-- Concrete `Fin 2` witness for Case 1 (`ker M ≤ 1^⊥`, `S = 0`): `M = diag(1, -1)`.
example :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else -1
    let ℓ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    M.IsSymm ∧ (∑ x : Fin 2, ℓ x = 1) ∧ (∀ v : Fin 2 → ℝ, M *ᵥ v = 0 → ∑ x : Fin 2, v x = 0) ∧
      inertiaPair M = (1, 1) ∧ inertiaPair (gowerMatrix M ℓ) = (0, 0) ∧
      (∑ τ ∈ symmMainEigenvalues M, (mainAngle M τ) ^ 2 / τ) = 0 := by
  intro M ℓ; have hM : M.IsSymm := Matrix.isSymm_diagonal _
  have hℓ : ∑ x : Fin 2, ℓ x = 1 := by simp [ℓ]
  have hker := ker_diagonal_fin_two_sum_eq_zero (a := 1) (b := -1) one_ne_zero (by norm_num)
  have hin : inertiaPair M = (1, 1) := by rw [inertiaPair_diagonal_fin_two]; norm_num
  have hg_zero : gowerMatrix M ℓ = 0 := by
    ext u v; fin_cases u <;> fin_cases v <;>
      simp [M, ℓ, gowerMatrix_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;> norm_num
  have hgin : inertiaPair (gowerMatrix M ℓ) = (0, 0) := by
    rw [hg_zero]; simpa using inertiaPair_diagonal_fin_two 0 0
  obtain ⟨_, hpos, hneg, _⟩ := inertiaPair_gowerMatrix_of_mainAngles hM hℓ
  refine ⟨hM, hℓ, hker, hin, hgin, ?_⟩
  rcases lt_trichotomy (∑ τ ∈ symmMainEigenvalues M, (mainAngle M τ) ^ 2 / τ) 0 with h | h | h
  · have hc := (hneg hker h).1; rw [hin, hgin] at hc; simp at hc
  · exact h
  · have hc := (hpos hker h).1; rw [hin, hgin] at hc; simp at hc
-- Concrete `Fin 2` witness for Case 2 (`ker M ≤ 1^⊥`, `0 < S`): `M = diag(1, 1)`.
example :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 1
    let ℓ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    M.IsSymm ∧ (∑ x : Fin 2, ℓ x = 1) ∧ (∀ v : Fin 2 → ℝ, M *ᵥ v = 0 → ∑ x : Fin 2, v x = 0) ∧
      inertiaPair M = (2, 0) ∧ 0 < (∑ τ ∈ symmMainEigenvalues M, (mainAngle M τ) ^ 2 / τ) ∧
      inertiaPair (gowerMatrix M ℓ) = (0, 1) := by
  intro M ℓ; have hM : M.IsSymm := Matrix.isSymm_diagonal _
  have hℓ : ∑ x : Fin 2, ℓ x = 1 := by simp [ℓ]
  have hker := ker_diagonal_fin_two_sum_eq_zero (a := 1) (b := 1) one_ne_zero one_ne_zero
  have hin : inertiaPair M = (2, 0) := by rw [inertiaPair_diagonal_fin_two]; norm_num
  obtain ⟨h0, hpos, hneg, _⟩ := inertiaPair_gowerMatrix_of_mainAngles hM hℓ
  have hS : 0 < (∑ τ ∈ symmMainEigenvalues M, (mainAngle M τ) ^ 2 / τ) := by
    rcases lt_trichotomy (∑ τ ∈ symmMainEigenvalues M, (mainAngle M τ) ^ 2 / τ) 0 with h | h | h
    · have hc := (hneg hker h).2; rw [hin] at hc; omega
    · have hc := (h0 hker h).2.2; rw [hin] at hc; omega
    · exact h
  exact ⟨hM, hℓ, hker, hin, hS, by simpa [hin] using (hpos hker hS).1⟩
-- Concrete `Fin 2` witness for Case 3 (`ker M ≤ 1^⊥`, `S < 0`): `M = diag(-1, -1)`.
example :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then -1 else -1
    let ℓ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    M.IsSymm ∧ (∑ x : Fin 2, ℓ x = 1) ∧ (∀ v : Fin 2 → ℝ, M *ᵥ v = 0 → ∑ x : Fin 2, v x = 0) ∧
      inertiaPair M = (0, 2) ∧ (∑ τ ∈ symmMainEigenvalues M, (mainAngle M τ) ^ 2 / τ) < 0 ∧
      inertiaPair (gowerMatrix M ℓ) = (1, 0) := by
  intro M ℓ; have hM : M.IsSymm := Matrix.isSymm_diagonal _
  have hℓ : ∑ x : Fin 2, ℓ x = 1 := by simp [ℓ]
  have hker := ker_diagonal_fin_two_sum_eq_zero (a := -1) (b := -1) (by norm_num) (by norm_num)
  have hin : inertiaPair M = (0, 2) := by rw [inertiaPair_diagonal_fin_two]; norm_num
  obtain ⟨h0, hpos, hneg, _⟩ := inertiaPair_gowerMatrix_of_mainAngles hM hℓ
  have hS : (∑ τ ∈ symmMainEigenvalues M, (mainAngle M τ) ^ 2 / τ) < 0 := by
    rcases lt_trichotomy (∑ τ ∈ symmMainEigenvalues M, (mainAngle M τ) ^ 2 / τ) 0 with h | h | h
    · exact h
    · have hc := (h0 hker h).2.1; rw [hin] at hc; omega
    · have hc := (hpos hker h).2; rw [hin] at hc; omega
  exact ⟨hM, hℓ, hker, hin, hS, by simpa [hin] using (hneg hker hS).1⟩
-- Concrete `Fin 2` witness for Case 4 (`∃ v ∈ ker M, ∑ x, v x ≠ 0`): `M = diag(0, 1)`.
example :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 0 else 1
    let ℓ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    M.IsSymm ∧ (∑ x : Fin 2, ℓ x = 1) ∧ (∃ v : Fin 2 → ℝ, M *ᵥ v = 0 ∧ ∑ x : Fin 2, v x ≠ 0) ∧
      inertiaPair M = (1, 0) ∧ inertiaPair (gowerMatrix M ℓ) = (0, 1) := by
  intro M ℓ; have hM : M.IsSymm := Matrix.isSymm_diagonal _
  have hℓ : ∑ x : Fin 2, ℓ x = 1 := by simp [ℓ]
  have hex : ∃ v : Fin 2 → ℝ, M *ᵥ v = 0 ∧ ∑ x : Fin 2, v x ≠ 0 :=
    ⟨Pi.single 0 1, by ext i; fin_cases i <;> simp [M, Matrix.mulVec_diagonal], by simp⟩
  have hin : inertiaPair M = (1, 0) := by rw [inertiaPair_diagonal_fin_two]; norm_num
  exact ⟨hM, hℓ, hex, hin,
    by simpa [hin] using (inertiaPair_gowerMatrix_of_mainAngles hM hℓ).2.2.2 hex⟩
end Witnesses
end PaperLib.Matrix

namespace PaperLib.PseudoEuclidean
-- Concrete `Fin 3` witness of a genuinely indefinite symmetric hollow matrix `D` with positive,
-- negative, and zero off-diagonal entries (`1`, `-1`, `0`), representable in `ℝ^{1,1}` with
-- `dissimilarityDim D = 2` and representable neither in `ℝ^{s,0}` nor in `ℝ^{0,t}`.
example :
    let φ : Fin 3 → Fin 1 ⊕ Fin 1 → ℝ := fun u ↦
      if u = 0 then 0 else if u = 1 then Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
      else Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    let D : Matrix (Fin 3) (Fin 3) ℝ := distMatrix 1 1 φ
    D 0 1 = 1 ∧ D 0 2 = -1 ∧ D 1 2 = 0 ∧ IsRepresentableIn D 1 1 ∧ dissimilarityDim D = 2 ∧
      (∀ s : ℕ, ¬ IsRepresentableIn D s 0) ∧ (∀ t : ℕ, ¬ IsRepresentableIn D 0 t) := by
  intro φ D
  have h01 : D 0 1 = 1 := by simp [D, φ, QuadraticForm.realSignatureForm_apply]
  have h02 : D 0 2 = -1 := by simp [D, φ, QuadraticForm.realSignatureForm_apply]
  have h12 : D 1 2 = 0 := by simp [D, φ, QuadraticForm.realSignatureForm_apply]
  have hrep11 : IsRepresentableIn D 1 1 := ⟨φ, rfl⟩
  have hnot_s0 (s : ℕ) : ¬ IsRepresentableIn D s 0 := by
    rintro ⟨ψ, hψ⟩; have hneg := hψ.apply 0 2
    rw [h02, realSignatureForm_zero_right] at hneg; simp only [Pi.sub_apply] at hneg
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg (ψ 0 (Sum.inl i) - ψ 2 (Sum.inl i))]
  have hnot_0t (t : ℕ) : ¬ IsRepresentableIn D 0 t := by
    rintro ⟨ψ, hψ⟩; have hpos := hψ.apply 0 1
    rw [h01, QuadraticForm.realSignatureForm_apply] at hpos
    simp only [Fintype.sum_empty, zero_sub, Pi.sub_apply] at hpos
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      sq_nonneg (ψ 0 (Sum.inr j) - ψ 1 (Sum.inr j))]
  have hSymm : D.IsSymm := isSymm_distMatrix 1 1 φ
  have hDiag : ∀ u : Fin 3, D u u = 0 := distMatrix_apply_self 1 1 φ
  let ℓ : Fin 3 → ℝ := Pi.single 0 1; have hℓ : ∑ x : Fin 3, ℓ x = 1 := by simp [ℓ]
  obtain ⟨hp1, hq1⟩ := (isRepresentableIn_iff_inertiaPair_le hSymm hDiag hℓ 1 1).mp hrep11
  have hp_pos : 1 ≤ (PaperLib.Matrix.inertiaPair (PaperLib.Matrix.gowerMatrix D ℓ)).1 := by
    by_contra! hp0
    exact hnot_0t 1 ((isRepresentableIn_iff_inertiaPair_le hSymm hDiag hℓ 0 1).mpr ⟨by omega, hq1⟩)
  have hq_pos : 1 ≤ (PaperLib.Matrix.inertiaPair (PaperLib.Matrix.gowerMatrix D ℓ)).2 := by
    by_contra! hq0
    exact hnot_s0 1 ((isRepresentableIn_iff_inertiaPair_le hSymm hDiag hℓ 1 0).mpr ⟨hp1, by omega⟩)
  have hddim : dissimilarityDim D = 2 := by
    rw [dissimilarityDim_eq_add_inertiaPair hSymm hDiag hℓ]; omega
  exact ⟨h01, h02, h12, hrep11, hddim, hnot_s0, hnot_0t⟩
end PaperLib.PseudoEuclidean
