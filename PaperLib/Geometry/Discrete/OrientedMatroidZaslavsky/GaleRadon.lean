module

public import PaperLib.Combinatorics.OrientedMatroid.GaleFan
public import PaperLib.Geometry.Discrete.OrientedMatroidZaslavsky.GaleDuality
public import PaperLib.LinearAlgebra.AffineSpace.RadonHellyCaratheodory.RadonHellyTverberg

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Affine Radon Partitions, Positive-Circuit Gale Duality, and Witnesses

This module develops affine Radon–Gale duality over linearly ordered fields under standard Lean
axioms on canonical `Mathlib` and `PaperLib` carriers:
(1) homogeneous affine lifting (`affineLiftMatrix`), affine and strict Radon partitions
(`LinearAlgebra.RadonPluckerIngleton.IsRadonPartition`, `IsStrictRadonPartition`), Gordan–Stiemke
positive-circuit/acyclic Gale duality (`isMatrixPosCircuit_iff_not_isAcyclicConfig`,
`galeTransform_posCircuit_iff_dual_acyclic`), affine Radon ↔ Gale linear separation
(`isRadonPartition_iff_galeTransform_sep`, `isStrictRadonPartition_iff_galeTransform_sep`),
Radon existence (`exists_isRadonPartition_of_not_affineIndependent`,
`exists_isRadonPartition_of_add_two_le`), and the flagship `galeTransform_positiveCircuit_radon`;
(2) concrete positive and negative sharpness witnesses on `Fin 3` and `Fin 4` over `ℝ`.
-/

public section

namespace Combinatorics.ZaslavskyWhitneyEdmonds

open Matrix

/-! ### 1. Affine Lifting, Positive Circuits, and Radon–Gale Separation -/

section AffineRadonGale

/-- Homogeneous affine lift of `v : Fin m → (Fin d → K)` to a `(d + 1) × m` matrix. -/
def affineLiftMatrix {K : Type*} [One K] {d m : ℕ}
    (v : Fin m → (Fin d → K)) : Matrix (Fin (d + 1)) (Fin m) K :=
  Matrix.of fun k i ↦ Fin.cases (1 : K) (fun j ↦ v i j) k

theorem affineLiftMatrix_def {K : Type*} [One K] {d m : ℕ} (v : Fin m → (Fin d → K)) :
    affineLiftMatrix v = Matrix.of fun k i ↦ Fin.cases (1 : K) (fun j ↦ v i j) k := by rfl

@[simp] theorem affineLiftMatrix_zero {K : Type*} [One K] {d m : ℕ}
    (v : Fin m → (Fin d → K)) (i : Fin m) : affineLiftMatrix v 0 i = 1 := by rfl

@[simp] theorem affineLiftMatrix_succ {K : Type*} [One K] {d m : ℕ}
    (v : Fin m → (Fin d → K)) (j : Fin d) (i : Fin m) :
    affineLiftMatrix v j.succ i = v i j := by rfl

/-- Kernel characterization of `affineLiftMatrix v`. -/
theorem affineLiftMatrix_mulVec_eq_zero_iff {K : Type*} [CommSemiring K] {d m : ℕ}
    (v : Fin m → (Fin d → K)) (c : Fin m → K) :
    affineLiftMatrix v *ᵥ c = 0 ↔ (∑ i : Fin m, c i = 0) ∧ (∑ i : Fin m, c i • v i = 0) := by
  constructor
  · intro h
    refine ⟨by simpa [Matrix.mulVec, dotProduct] using congr_fun h 0, funext fun j ↦ ?_⟩
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      congr_fun h j.succ
  · rintro ⟨hsum, hvsum⟩; ext k
    refine Fin.cases (by simpa [Matrix.mulVec, dotProduct] using hsum) (fun j ↦ ?_) k
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      congr_fun hvsum j

/-- Every `affineLiftMatrix v` is acyclic (`IsAcyclicConfig`), witnessed by `Pi.single 0 1`. -/
theorem isAcyclicConfig_affineLiftMatrix {K : Type*} [Semiring K] [PartialOrder K]
    [IsStrictOrderedRing K] {d m : ℕ} (v : Fin m → (Fin d → K)) :
    OrientedMatroid.IsAcyclicConfig (affineLiftMatrix v) :=
  ⟨Pi.single 0 1, fun j ↦ by simp [dotProduct, Matrix.col_apply, Pi.single_apply]⟩

/-- A pair `(P, N)` is a **strict Radon partition** of `v : Fin m → E` over `K` if `P` and `N`
are disjoint, nonempty, and admit strictly positive convex combinations with equal barycenters. -/
def IsStrictRadonPartition {K E : Type*} [Semiring K] [PartialOrder K]
    [AddCommGroup E] [Module K E] {m : ℕ} (v : Fin m → E) (P N : Finset (Fin m)) : Prop :=
  Disjoint P N ∧ P.Nonempty ∧ N.Nonempty ∧
    ∃ wP wN : Fin m → K, (∀ i ∈ P, 0 < wP i) ∧ ∑ i ∈ P, wP i = 1 ∧
      (∀ i ∈ N, 0 < wN i) ∧ ∑ i ∈ N, wN i = 1 ∧ ∑ i ∈ P, wP i • v i = ∑ i ∈ N, wN i • v i

theorem isStrictRadonPartition_def {K E : Type*} [Semiring K] [PartialOrder K]
    [AddCommGroup E] [Module K E] {m : ℕ} (v : Fin m → E) (P N : Finset (Fin m)) :
    IsStrictRadonPartition (K := K) v P N = (Disjoint P N ∧ P.Nonempty ∧ N.Nonempty ∧
      ∃ wP wN : Fin m → K, (∀ i ∈ P, 0 < wP i) ∧ ∑ i ∈ P, wP i = 1 ∧
        (∀ i ∈ N, 0 < wN i) ∧ ∑ i ∈ N, wN i = 1 ∧
        ∑ i ∈ P, wP i • v i = ∑ i ∈ N, wN i • v i) := by rfl

theorem isStrictRadonPartition_iff {K E : Type*} [Semiring K] [PartialOrder K]
    [AddCommGroup E] [Module K E] {m : ℕ} (v : Fin m → E) (P N : Finset (Fin m)) :
    IsStrictRadonPartition (K := K) v P N ↔ Disjoint P N ∧ P.Nonempty ∧ N.Nonempty ∧
      ∃ wP wN : Fin m → K, (∀ i ∈ P, 0 < wP i) ∧ ∑ i ∈ P, wP i = 1 ∧
        (∀ i ∈ N, 0 < wN i) ∧ ∑ i ∈ N, wN i = 1 ∧
        ∑ i ∈ P, wP i • v i = ∑ i ∈ N, wN i • v i := by rfl

/-- Every strict Radon partition is a Radon partition. -/
theorem IsStrictRadonPartition.isRadonPartition {K E : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup E] [Module K E] {m : ℕ} {v : Fin m → E}
    {P N : Finset (Fin m)} (h : IsStrictRadonPartition (K := K) v P N) :
    LinearAlgebra.RadonPluckerIngleton.IsRadonPartition K v P N := by
  obtain ⟨hdisj, hPne, hNne, wP, wN, hwP_pos, hwP_sum, hwN_pos, hwN_sum, heq⟩ := h
  exact LinearAlgebra.RadonPluckerIngleton.isRadonPartition_iff.mpr
    ⟨hdisj, hPne, hNne, ⟨∑ i ∈ P, wP i • v i,
      (convex_convexHull K _).sum_mem (fun i hi ↦ (hwP_pos i hi).le) hwP_sum
        (fun i hi ↦ subset_convexHull K _ ⟨i, hi, rfl⟩),
      heq ▸ (convex_convexHull K _).sum_mem (fun i hi ↦ (hwN_pos i hi).le) hwN_sum
        (fun i hi ↦ subset_convexHull K _ ⟨i, hi, rfl⟩)⟩⟩

private lemma exists_weights_of_mem_convexHull_image {K E : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup E] [Module K E] {m : ℕ} {v : Fin m → E}
    {S : Finset (Fin m)} {x : E} (hx : x ∈ convexHull K (v '' (S : Set (Fin m)))) :
    ∃ w : Fin m → K, (∀ i ∈ S, 0 ≤ w i) ∧ ∑ i ∈ S, w i = 1 ∧ ∑ i ∈ S, w i • v i = x := by
  classical
  have himg : v '' (S : Set (Fin m)) = ((S.image v : Finset E) : Set E) := by
    simp [Finset.coe_image]
  rw [himg, Finset.mem_convexHull'] at hx; obtain ⟨w', hw'_nn, hw'_sum, hw'_x⟩ := hx
  let cnt : Fin m → ℕ := fun i ↦ (S.filter (fun j ↦ v j = v i)).card
  let w : Fin m → K := fun i ↦ w' (v i) / (cnt i : K)
  have hcnt_pos : ∀ i ∈ S, 0 < (cnt i : K) := fun i hi ↦
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩)
  refine ⟨w, fun i hi ↦ div_nonneg (hw'_nn _ (Finset.mem_image_of_mem v hi))
      (hcnt_pos i hi).le, ?_, ?_⟩
  · rw [← Finset.sum_fiberwise_of_maps_to (g := v) (fun i hi ↦ Finset.mem_image_of_mem v hi),
      ← hw'_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hy
    calc ∑ i ∈ S with v i = v i₀, w i
        = ∑ _i ∈ S.filter (fun j ↦ v j = v i₀),
            w' (v i₀) / ((S.filter (fun j ↦ v j = v i₀)).card : K) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [w, cnt, (Finset.mem_filter.mp hi).2]
      _ = w' (v i₀) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (hcnt_pos i₀ hi₀).ne']
  · rw [← Finset.sum_fiberwise_of_maps_to (g := v) (fun i hi ↦ Finset.mem_image_of_mem v hi),
      ← hw'_x]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hy
    calc ∑ i ∈ S with v i = v i₀, w i • v i
        = ∑ _i ∈ S.filter (fun j ↦ v j = v i₀),
            (w' (v i₀) / ((S.filter (fun j ↦ v j = v i₀)).card : K)) • v i₀ :=
          Finset.sum_congr rfl fun i hi ↦ by simp [w, cnt, (Finset.mem_filter.mp hi).2]
      _ = w' (v i₀) • v i₀ := by
          rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, smul_smul,
            mul_div_cancel₀ _ (hcnt_pos i₀ hi₀).ne']

/-- Every Radon partition `(P, N)` contains a strict Radon sub-partition `(P', N')`. -/
theorem isRadonPartition_exists_subset_isStrict {K E : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup E] [Module K E] {m : ℕ}
    {v : Fin m → E} {P N : Finset (Fin m)}
    (h : LinearAlgebra.RadonPluckerIngleton.IsRadonPartition K v P N) :
    ∃ P' ⊆ P, ∃ N' ⊆ N, IsStrictRadonPartition (K := K) v P' N' := by
  classical
  obtain ⟨hdisj, -, -, x, hxP, hxN⟩ :=
    LinearAlgebra.RadonPluckerIngleton.isRadonPartition_iff.mp h
  obtain ⟨wP, hwP_nn, hwP_sum, hwP_x⟩ := exists_weights_of_mem_convexHull_image hxP
  obtain ⟨wN, hwN_nn, hwN_sum, hwN_x⟩ := exists_weights_of_mem_convexHull_image hxN
  have trim : ∀ (S : Finset (Fin m)) (w : Fin m → K),
      (∀ i ∈ S, 0 ≤ w i) → ∑ i ∈ S, w i = 1 → ∑ i ∈ S, w i • v i = x →
      let S' := S.filter fun i ↦ 0 < w i
      S'.Nonempty ∧ ∑ i ∈ S', w i = 1 ∧ ∑ i ∈ S', w i • v i = x := fun S w hnn hsum hx' ↦ by
    dsimp only; set S' := S.filter fun i ↦ 0 < w i
    have h0 : ∀ i ∈ S, i ∉ S' → w i = 0 := fun i hi hi' ↦
      le_antisymm (not_lt.mp fun hlt ↦ hi' (Finset.mem_filter.mpr ⟨hi, hlt⟩)) (hnn i hi)
    have hsum' : ∑ i ∈ S', w i = 1 :=
      (Finset.sum_subset (Finset.filter_subset _ S) h0).trans hsum
    exact ⟨by_contra fun hmt ↦
        zero_ne_one (by
          rw [Finset.not_nonempty_iff_eq_empty.mp hmt, Finset.sum_empty] at hsum'
          exact hsum'),
      hsum',
      (Finset.sum_subset (Finset.filter_subset _ S) fun i hi hi' ↦ by simp [h0 i hi hi']).trans hx'⟩
  obtain ⟨hP'ne, hP'sum, hP'x⟩ := trim P wP hwP_nn hwP_sum hwP_x
  obtain ⟨hN'ne, hN'sum, hN'x⟩ := trim N wN hwN_nn hwN_sum hwN_x
  exact ⟨_, Finset.filter_subset _ P, _, Finset.filter_subset _ N,
    hdisj.mono (Finset.filter_subset _ P) (Finset.filter_subset _ N),
    hP'ne, hN'ne, wP, wN, fun _ hi ↦ (Finset.mem_filter.mp hi).2, hP'sum,
    fun _ hi ↦ (Finset.mem_filter.mp hi).2, hN'sum, hP'x.trans hN'x.symm⟩

/-- `IsAcyclicConfig B` expressed in terms of `Bᵀ *ᵥ y`. -/
theorem isAcyclicConfig_iff_exists_transpose_mulVec_pos {K : Type*} [CommSemiring K]
    [PartialOrder K] {n m : ℕ} (B : Matrix (Fin n) (Fin m) K) :
    OrientedMatroid.IsAcyclicConfig B ↔ ∃ y : Fin n → K, ∀ j : Fin m, 0 < (Bᵀ *ᵥ y) j := by
  rw [OrientedMatroid.isAcyclicConfig_def]
  exact exists_congr fun y ↦ forall_congr' fun j ↦ by
    rw [show (Bᵀ *ᵥ y) j =
      y ⬝ᵥ B.col j by simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]]

/-- **Gordan's Positive-Circuit / Acyclic Dichotomy**: over any linearly ordered field `K`,
`A : Matrix (Fin r) (Fin m) K` admits a positive circuit iff `¬ IsAcyclicConfig A`. -/
theorem isMatrixPosCircuit_iff_not_isAcyclicConfig {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) :
    (∃ c : Fin m → K, IsMatrixPosCircuit A c) ↔ ¬ OrientedMatroid.IsAcyclicConfig A := by
  constructor
  · rintro ⟨c, hpc⟩ ⟨y, hy⟩
    rw [isMatrixPosCircuit_iff, isMatrixCircuit_iff] at hpc
    rcases hpc with ⟨hcnn, hc0, hAc, _⟩
    have hsum : ∑ j : Fin m, c j * (y ⬝ᵥ A.col j) = 0 := by
      calc ∑ j : Fin m, c j * (y ⬝ᵥ A.col j)
          = ∑ j : Fin m, y ⬝ᵥ (c j • A.col j) :=
            Finset.sum_congr rfl fun j _ ↦ by simp [dotProduct, Finset.mul_sum, mul_left_comm]
        _ = y ⬝ᵥ (A *ᵥ c) := by
            rw [← dotProduct_sum]; congr 1; ext i
            simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        _ = 0 := by rw [hAc, dotProduct_zero]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc0
    exact (Finset.sum_pos' (fun j _ ↦ mul_nonneg (hcnn j) (hy j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos (lt_of_le_of_ne (hcnn j₀) hj₀.symm) (hy j₀)⟩).ne' hsum
  · intro hnot; by_contra hnoc
    let M := OrientedMatroid.vectorSignedMatroid K A.col Set.univ Set.finite_univ
    have hy_for : ∀ j : Fin m,
        ∃ yj : Fin r → K, (∀ i : Fin m, 0 ≤ (Aᵀ *ᵥ yj) i) ∧ 0 < (Aᵀ *ᵥ yj) j := fun j ↦ by
      rcases (signedMatroid_minty_farkas_dichotomy M
          (OrientedMatroid.vectorSignedMatroid_ground K A.col Set.univ _) j).1 with
        ⟨C, hC, hjC, hCneg⟩ | ⟨D, hD, hjD, hDneg⟩
      · exfalso; rw [OrientedMatroid.vectorSignedMatroid_isCircuit_iff] at hC
        obtain ⟨c, hAc, _, hpos, _, hzero⟩ := sign_mulVec_of_isVectorSignedCircuit hC
        have hcnn : ∀ i, 0 ≤ c i := fun i ↦ by
          by_cases hip : i ∈ C.pos
          · exact (hpos i hip).le
          · exact (hzero i (fun h ↦ h.elim hip (by rw [hCneg]; exact Set.notMem_empty i))).ge
        obtain ⟨c', hc', -⟩ := exists_isMatrixPosCircuit_support_subset hcnn
          (fun h0 ↦ (hpos j hjC).ne' (congr_fun h0 j)) hAc
        exact hnoc ⟨c', hc'⟩
      · obtain ⟨v, hv_coc, hDeq⟩ := (isSignedCocircuit_vectorSignedMatroid_iff A D).mp hD
        rw [isMatrixCocircuit_iff] at hv_coc
        obtain ⟨yj, hyj⟩ := (mem_rowSpanSubspace_iff_exists_transpose_mulVec A v).mp hv_coc.2.1
        refine ⟨yj, fun i ↦ ?_, ?_⟩
        · rw [hyj]; by_contra hlt
          have hiD : i ∈ D.neg := by
            rw [hDeq, ofSignVec_neg, Set.mem_ofPred_eq]; exact sign_neg (not_le.mp hlt)
          rw [hDneg] at hiD; exact hiD
        · rw [hyj]; rw [hDeq, ofSignVec_pos] at hjD; exact sign_eq_one_iff.mp hjD
    choose yj hyj_nn hyj_pos using hy_for
    refine hnot ((isAcyclicConfig_iff_exists_transpose_mulVec_pos A).mpr
      ⟨∑ j : Fin m, yj j, fun i ↦ ?_⟩)
    rw [Matrix.mulVec_sum]; simp only [Finset.sum_apply]
    exact Finset.sum_pos' (fun j _ ↦ hyj_nn j i) ⟨i, Finset.mem_univ i, hyj_pos i⟩

/-- **Positive-Circuit / Acyclic Gale Duality** under `IsGaleTransform A B`. -/
theorem galeTransform_posCircuit_iff_dual_acyclic {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform A B) :
    ((∃ c : Fin m → K, IsMatrixPosCircuit A c) ↔ ¬ OrientedMatroid.IsAcyclicConfig A) ∧
      ((∃ c : Fin m → K, IsMatrixPosCircuit A c) ↔
        ¬ OrientedMatroid.IsTotallyCyclicConfig B) ∧
      (OrientedMatroid.IsTotallyCyclicConfig A ↔ OrientedMatroid.IsAcyclicConfig B) ∧
      (OrientedMatroid.IsAcyclicConfig B ↔
        ¬ ∃ c : Fin m → K, IsMatrixPosCircuit B c) ∧
      (0 < m → OrientedMatroid.IsAcyclicConfig B →
        ∃ c : Fin m → K, IsMatrixPosCircuit A c) := by
  have hG1 := isMatrixPosCircuit_iff_not_isAcyclicConfig A
  have hG2 := isMatrixPosCircuit_iff_not_isAcyclicConfig B
  have hTC_AB := hAB.isTotallyCyclicConfig_iff_isAcyclicConfig hm
  have hTC_BA := hAB.symm.isTotallyCyclicConfig_iff_isAcyclicConfig (by omega : n + r = m)
  refine ⟨hG1, hG1.trans (not_congr hTC_BA.symm), hTC_AB, by rw [hG2, not_not], fun hm_pos hB ↦ ?_⟩
  obtain ⟨c, hc_pos, hc_ker⟩ :=
    (OrientedMatroid.isTotallyCyclicConfig_iff_exists_pos_mulVec_eq_zero A).mp (hTC_AB.mpr hB)
  obtain ⟨c', hc', _⟩ := exists_isMatrixPosCircuit_support_subset (fun j ↦ (hc_pos j).le)
    (fun h0 ↦ (hc_pos ⟨0, hm_pos⟩).ne' (congr_fun h0 ⟨0, hm_pos⟩)) hc_ker
  exact ⟨c', hc'⟩

private lemma galeTransform_transpose_mulVec_injective {K : Type*} [Field K] {r n m : ℕ}
    (hm : r + n = m) {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform A B) :
    Function.Injective (Bᵀ *ᵥ · : (Fin n → K) → (Fin m → K)) := by
  have hli := ((OrientedMatroid.isGaleTransform_iff_span_row_eq_ker hm hAB.1 B).mp hAB).1
  intro y₁ y₂ heq; dsimp only at heq
  have h0 : Bᵀ *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
  have hsum : ∑ i : Fin n, (y₁ i - y₂ i) • B.row i = 0 := by
    ext j
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply,
      smul_eq_mul, mul_comm] using congr_fun h0 j
  ext i
  exact sub_eq_zero.mp (linearIndependent_iff'.mp hli Finset.univ _ hsum i (Finset.mem_univ i))

private lemma sum_univ_eq_add_of_disjoint {m : ℕ} {M : Type*} [AddCommMonoid M]
    {P N : Finset (Fin m)} (hdisj : Disjoint P N) (f : Fin m → M)
    (hf : ∀ i ∉ P ∪ N, f i = 0) :
    ∑ i : Fin m, f i = ∑ i ∈ P, f i + ∑ i ∈ N, f i := by
  rw [← Finset.sum_union hdisj]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hf i hi).symm

private lemma exists_gale_sep_of_barycenter_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d n m : ℕ} (hm : (d + 1) + n = m)
    {v : Fin m → (Fin d → K)} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform (affineLiftMatrix v) B)
    {P N : Finset (Fin m)} (hdisj : Disjoint P N) {wP wN : Fin m → K}
    (hwP_sum : ∑ i ∈ P, wP i = 1) (hwN_sum : ∑ i ∈ N, wN i = 1)
    (heq : ∑ i ∈ P, wP i • v i = ∑ i ∈ N, wN i • v i) :
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ i ∈ P, (Bᵀ *ᵥ y) i = wP i) ∧
      (∀ i ∈ N, (Bᵀ *ᵥ y) i = -wN i) ∧ (∀ i ∉ P ∪ N, (Bᵀ *ᵥ y) i = 0) := by
  classical
  let c : Fin m → K := fun i ↦ if i ∈ P then wP i else if i ∈ N then -wN i else 0
  have hc_out : ∀ i ∉ P ∪ N, c i = 0 := fun i hi ↦ by
    have h' : i ∉ P ∧ i ∉ N := by simpa [Finset.mem_union] using hi
    simp [c, h'.1, h'.2]
  have hc_ker : c ∈ kerSubspace (affineLiftMatrix v) := by
    rw [mem_kerSubspace_iff, affineLiftMatrix_mulVec_eq_zero_iff]
    refine ⟨?_, ?_⟩
    · rw [sum_univ_eq_add_of_disjoint hdisj c hc_out,
        show ∑ i ∈ P, c i = ∑ i ∈ P, wP i from Finset.sum_congr rfl fun i hi ↦ by simp [c, hi],
        show ∑ i ∈ N, c i = -∑ i ∈ N, wN i from by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i hi ↦ by
            simp [c, Finset.disjoint_right.mp hdisj hi, hi],
        hwP_sum, hwN_sum, add_neg_cancel]
    · rw [sum_univ_eq_add_of_disjoint hdisj (fun i ↦ c i • v i)
          (fun i hi ↦ by simp [hc_out i hi]),
        show ∑ i ∈ P, c i • v i = ∑ i ∈ P, wP i • v i from
          Finset.sum_congr rfl fun i hi ↦ by simp [c, hi],
        show ∑ i ∈ N, c i • v i = -∑ i ∈ N, wN i • v i from by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i hi ↦ by
            simp [c, Finset.disjoint_right.mp hdisj hi, hi, neg_smul],
        heq, add_neg_cancel]
  obtain ⟨y, hy⟩ := (mem_rowSpanSubspace_iff_exists_transpose_mulVec B c).mp
    (IsGaleTransform.rowSpanSubspace_eq_kerSubspace hm hAB ▸ hc_ker)
  have hc_ne : c ≠ 0 := fun h0 ↦ zero_ne_one <| (Finset.sum_eq_zero fun i hi ↦ by
    simpa [c, hi] using congr_fun h0 i).symm.trans hwP_sum
  exact ⟨y, fun h0 ↦ hc_ne (by rw [← hy, h0, Matrix.mulVec_zero]),
    fun i hi ↦ by rw [hy]; simp [c, hi],
    fun i hi ↦ by rw [hy]; simp [c, Finset.disjoint_right.mp hdisj hi, hi],
    fun i hi ↦ by rw [hy]; exact hc_out i hi⟩

private lemma exists_radon_of_gale_sep {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d n m : ℕ} (hm : (d + 1) + n = m)
    {v : Fin m → (Fin d → K)} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform (affineLiftMatrix v) B)
    {P N : Finset (Fin m)} (hdisj : Disjoint P N) {y : Fin n → K} (hy0 : y ≠ 0)
    (hP : ∀ i ∈ P, 0 ≤ (Bᵀ *ᵥ y) i) (hN : ∀ i ∈ N, (Bᵀ *ᵥ y) i ≤ 0)
    (hout : ∀ i ∉ P ∪ N, (Bᵀ *ᵥ y) i = 0) :
    let c := Bᵀ *ᵥ y
    IsStrictRadonPartition (K := K) v (P.filter fun i ↦ 0 < c i) (N.filter fun i ↦ c i < 0) ∧
      LinearAlgebra.RadonPluckerIngleton.IsRadonPartition K v P N := by
  classical
  dsimp only; set c := Bᵀ *ᵥ y
  have hc0 : c ≠ 0 := fun h0 ↦ hy0
    (galeTransform_transpose_mulVec_injective hm hAB (h0.trans (Matrix.mulVec_zero _).symm))
  have hAc : affineLiftMatrix v *ᵥ c = 0 := by
    have hmem : c ∈ rowSpanSubspace B :=
      (mem_rowSpanSubspace_iff_exists_transpose_mulVec B c).mpr ⟨y, rfl⟩
    rwa [IsGaleTransform.rowSpanSubspace_eq_kerSubspace hm hAB, mem_kerSubspace_iff] at hmem
  obtain ⟨hcsum, hvsum⟩ := (affineLiftMatrix_mulVec_eq_zero_iff v c).mp hAc
  set P' := P.filter (fun i ↦ 0 < c i); set N' := N.filter (fun i ↦ c i < 0)
  have hP0 : ∀ i ∈ P, i ∉ P' → c i = 0 := fun i hi hi' ↦
    le_antisymm (not_lt.mp fun h ↦ hi' (Finset.mem_filter.mpr ⟨hi, h⟩)) (hP i hi)
  have hN0 : ∀ i ∈ N, i ∉ N' → c i = 0 := fun i hi hi' ↦
    le_antisymm (hN i hi) (not_lt.mp fun h ↦ hi' (Finset.mem_filter.mpr ⟨hi, h⟩))
  have hsum_PN : ∑ i ∈ P, c i + ∑ i ∈ N, c i = 0 := by
    rw [← Finset.sum_union hdisj, ← hcsum]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hout i hi
  have hs_eq : ∑ i ∈ P', c i = ∑ i ∈ N', (-c i) := by
    have h1 := (Finset.sum_subset (Finset.filter_subset _ P) hP0).symm
    have h2 : ∑ i ∈ N, (-c i) = ∑ i ∈ N', (-c i) :=
      (Finset.sum_subset (Finset.filter_subset _ N) fun i hi hi' ↦ by simp [hN0 i hi hi']).symm
    rw [← h1, ← h2, Finset.sum_neg_distrib]; linarith [hsum_PN]
  set s : K := ∑ i ∈ P', c i
  have hs_pos : 0 < s := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i hi ↦ (Finset.mem_filter.mp hi).2.le) fun hs0 ↦ ?_
    apply hc0; ext i
    by_cases hiP : i ∈ P
    · by_cases hp : 0 < c i
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
          (Finset.mem_filter.mp hj).2.le).mp hs0.symm i (Finset.mem_filter.mpr ⟨hiP, hp⟩)
      · exact le_antisymm (not_lt.mp hp) (hP i hiP)
    · by_cases hiN : i ∈ N
      · by_cases hn : c i < 0
        · exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
            neg_nonneg.mpr (Finset.mem_filter.mp hj).2.le).mp (hs_eq.symm.trans hs0.symm) i
            (Finset.mem_filter.mpr ⟨hiN, hn⟩))
        · exact le_antisymm (hN i hiN) (not_lt.mp hn)
      · exact hout i (by simp [Finset.mem_union, hiP, hiN])
  have hP'_ne : P'.Nonempty := by_contra fun h0 ↦
    hs_pos.ne' (by dsimp only [s]; rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.sum_empty])
  have hN'_ne : N'.Nonempty := by_contra fun h0 ↦
    hs_pos.ne' (by rw [hs_eq, Finset.not_nonempty_iff_eq_empty.mp h0, Finset.sum_empty])
  have hv_PN : ∑ i ∈ P', c i • v i + ∑ i ∈ N', c i • v i = 0 := by
    rw [Finset.sum_subset (Finset.filter_subset _ P) (fun i hi hi' ↦ by simp [hP0 i hi hi']),
      Finset.sum_subset (Finset.filter_subset _ N) (fun i hi hi' ↦ by simp [hN0 i hi hi']),
      ← Finset.sum_union hdisj, ← hvsum]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [hout i hi]
  have hw_eq : ∑ i ∈ P', (c i / s) • v i = ∑ i ∈ N', (-c i / s) • v i := by
    have hsc : ∀ (S : Finset (Fin m)) (f : Fin m → K),
        ∑ i ∈ S, (f i / s) • v i = s⁻¹ • ∑ i ∈ S, f i • v i := fun S f ↦ by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [div_eq_inv_mul, mul_smul]
    rw [hsc P' c, hsc N' (fun i ↦ -c i)]; congr 1
    rw [show ∑ i ∈ N', (-c i) • v i = -∑ i ∈ N', c i • v i from by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp [neg_smul]]
    exact eq_neg_of_add_eq_zero_left hv_PN
  have hStrict : IsStrictRadonPartition (K := K) v P' N' :=
    ⟨hdisj.mono (Finset.filter_subset _ P) (Finset.filter_subset _ N), hP'_ne, hN'_ne,
      fun i ↦ c i / s, fun i ↦ (-c i) / s,
      fun _ hi ↦ div_pos (Finset.mem_filter.mp hi).2 hs_pos,
      by simp only [← Finset.sum_div]; exact div_self hs_pos.ne',
      fun _ hi ↦ div_pos (neg_pos.mpr (Finset.mem_filter.mp hi).2) hs_pos,
      by simp only [← Finset.sum_div, ← hs_eq]; exact div_self hs_pos.ne', hw_eq⟩
  exact ⟨hStrict, hStrict.isRadonPartition.mono
    (Finset.filter_subset _ P) (Finset.filter_subset _ N) hdisj⟩

/-- **Affine Radon ↔ Gale Linear Separation Theorem**:
`(P, N)` is a Radon partition of `v` iff `P` and `N` are disjoint and there exists `y ≠ 0` such
that `Bᵀ *ᵥ y` is nonnegative on `P`, nonpositive on `N`, and zero outside `P ∪ N`. -/
theorem isRadonPartition_iff_galeTransform_sep {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d n m : ℕ} (hm : (d + 1) + n = m)
    {v : Fin m → (Fin d → K)} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform (affineLiftMatrix v) B)
    (P N : Finset (Fin m)) :
    LinearAlgebra.RadonPluckerIngleton.IsRadonPartition K v P N ↔
      Disjoint P N ∧ ∃ y : Fin n → K, y ≠ 0 ∧ (∀ i ∈ P, 0 ≤ (Bᵀ *ᵥ y) i) ∧
        (∀ i ∈ N, (Bᵀ *ᵥ y) i ≤ 0) ∧ (∀ i ∉ P ∪ N, (Bᵀ *ᵥ y) i = 0) := by
  constructor
  · intro hRad
    obtain ⟨hdisj, -, -, x, hxP, hxN⟩ :=
      LinearAlgebra.RadonPluckerIngleton.isRadonPartition_iff.mp hRad
    obtain ⟨wP, hwP_nn, hwP_sum, hwP_x⟩ := exists_weights_of_mem_convexHull_image hxP
    obtain ⟨wN, hwN_nn, hwN_sum, hwN_x⟩ := exists_weights_of_mem_convexHull_image hxN
    obtain ⟨y, hy0, hP, hN, hout⟩ :=
      exists_gale_sep_of_barycenter_eq hm hAB hdisj hwP_sum hwN_sum (hwP_x.trans hwN_x.symm)
    exact ⟨hdisj, y, hy0, fun i hi ↦ (hP i hi).symm ▸ hwP_nn i hi,
      fun i hi ↦ (hN i hi).symm ▸ neg_nonpos.mpr (hwN_nn i hi), hout⟩
  · rintro ⟨hdisj, y, hy0, hP, hN, hout⟩
    exact (exists_radon_of_gale_sep hm hAB hdisj hy0 hP hN hout).2

/-- **Strict Affine Radon ↔ Gale Linear Separation Theorem**:
`(P, N)` is a strict Radon partition of `v` iff there exists `y ≠ 0` such that `Bᵀ *ᵥ y` is
strictly positive on `P`, strictly negative on `N`, and zero outside `P ∪ N`. -/
theorem isStrictRadonPartition_iff_galeTransform_sep {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d n m : ℕ} (hm : (d + 1) + n = m)
    {v : Fin m → (Fin d → K)} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform (affineLiftMatrix v) B)
    (P N : Finset (Fin m)) :
    IsStrictRadonPartition (K := K) v P N ↔
      ∃ y : Fin n → K, y ≠ 0 ∧ (∀ i ∈ P, 0 < (Bᵀ *ᵥ y) i) ∧
        (∀ i ∈ N, (Bᵀ *ᵥ y) i < 0) ∧ (∀ i ∉ P ∪ N, (Bᵀ *ᵥ y) i = 0) := by
  classical
  constructor
  · rintro ⟨hdisj, -, -, wP, wN, hwP_pos, hwP_sum, hwN_pos, hwN_sum, heq⟩
    obtain ⟨y, hy0, hP, hN, hout⟩ :=
      exists_gale_sep_of_barycenter_eq hm hAB hdisj hwP_sum hwN_sum heq
    exact ⟨y, hy0, fun i hi ↦ (hP i hi).symm ▸ hwP_pos i hi,
      fun i hi ↦ (hN i hi).symm ▸ neg_lt_zero.mpr (hwN_pos i hi), hout⟩
  · rintro ⟨y, hy0, hP, hN, hout⟩
    have hdisj : Disjoint P N := Finset.disjoint_left.mpr fun i hiP hiN ↦
      (hP i hiP).not_gt (hN i hiN)
    have hStrict := (exists_radon_of_gale_sep hm hAB hdisj hy0
      (fun i hi ↦ (hP i hi).le) (fun i hi ↦ (hN i hi).le) hout).1
    have hPeq : P.filter (fun i ↦ 0 < (Bᵀ *ᵥ y) i) = P := by
      ext i; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hP i h⟩⟩
    have hNeq : N.filter (fun i ↦ (Bᵀ *ᵥ y) i < 0) = N := by
      ext i; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hN i h⟩⟩
    rwa [hPeq, hNeq] at hStrict

/-- Every affinely dependent finite family `v : Fin m → E` admits a Radon partition `(P, N)`
(reusing `LinearAlgebra.RadonPluckerIngleton.radonTheorem_affineDependent_partition`). -/
theorem exists_isRadonPartition_of_not_affineIndependent {K E : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup E] [Module K E] {m : ℕ} {v : Fin m → E}
    (hdep : ¬ AffineIndependent K v) :
    ∃ P N : Finset (Fin m), LinearAlgebra.RadonPluckerIngleton.IsRadonPartition K v P N :=
  LinearAlgebra.RadonPluckerIngleton.radonTheorem_affineDependent_partition hdep

/-- Any `m ≥ d + 2` points in `Fin d → K` admit a Radon partition `(P, N)`
(reusing `LinearAlgebra.RadonPluckerIngleton.radonTheorem_card_dAddTwo_partition`). -/
theorem exists_isRadonPartition_of_add_two_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d m : ℕ} (v : Fin m → (Fin d → K)) (hd : d + 2 ≤ m) :
    ∃ P N : Finset (Fin m), LinearAlgebra.RadonPluckerIngleton.IsRadonPartition K v P N :=
  LinearAlgebra.RadonPluckerIngleton.radonTheorem_card_dAddTwo_partition
    (by simpa [Module.finrank_fin_fun, Fintype.card_fin] using hd) v

/-- **Flagship Gale Duality and Affine Radon Theorem**:
combines oriented-matroid covector systems, rank complementarity, Gordan–Stiemke positive-circuit
Gale duality, weak/strict Radon ↔ Gale linear separation, and existence of a Gale-realized strict
Radon partition for `d + 2 ≤ m`. -/
theorem galeTransform_positiveCircuit_radon {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d n m : ℕ} (hm : (d + 1) + n = m)
    {v : Fin m → (Fin d → K)} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform (affineLiftMatrix v) B) :
    (IsOrientedMatroidCovectorSystem
        (subspaceCovectors (rowSpanSubspace (affineLiftMatrix v))) ∧
      IsOrientedMatroidCovectorSystem (subspaceCovectors (rowSpanSubspace B)) ∧
      Module.finrank K (rowSpanSubspace (affineLiftMatrix v)) +
        Module.finrank K (rowSpanSubspace B) = m) ∧
    (∀ {r₀ n₀ m₀ : ℕ}, r₀ + n₀ = m₀ →
      ∀ (A₀ : Matrix (Fin r₀) (Fin m₀) K) (B₀ : Matrix (Fin n₀) (Fin m₀) K),
        OrientedMatroid.IsGaleTransform A₀ B₀ →
        ((∃ c : Fin m₀ → K, IsMatrixPosCircuit A₀ c) ↔
          ¬ OrientedMatroid.IsAcyclicConfig A₀) ∧
        ((∃ c : Fin m₀ → K, IsMatrixPosCircuit A₀ c) ↔
          ¬ OrientedMatroid.IsTotallyCyclicConfig B₀) ∧
        (OrientedMatroid.IsTotallyCyclicConfig A₀ ↔ OrientedMatroid.IsAcyclicConfig B₀) ∧
        (0 < m₀ → OrientedMatroid.IsAcyclicConfig B₀ →
          ∃ c : Fin m₀ → K, IsMatrixPosCircuit A₀ c)) ∧
    ((∀ P N : Finset (Fin m), LinearAlgebra.RadonPluckerIngleton.IsRadonPartition K v P N ↔
        Disjoint P N ∧ ∃ y : Fin n → K, y ≠ 0 ∧
          (∀ i ∈ P, 0 ≤ (Bᵀ *ᵥ y) i) ∧
          (∀ i ∈ N, (Bᵀ *ᵥ y) i ≤ 0) ∧
          (∀ i ∉ P ∪ N, (Bᵀ *ᵥ y) i = 0)) ∧
      (∀ P N : Finset (Fin m), IsStrictRadonPartition (K := K) v P N ↔
        ∃ y : Fin n → K, y ≠ 0 ∧
          (∀ i ∈ P, 0 < (Bᵀ *ᵥ y) i) ∧
          (∀ i ∈ N, (Bᵀ *ᵥ y) i < 0) ∧
          (∀ i ∉ P ∪ N, (Bᵀ *ᵥ y) i = 0))) ∧
    (d + 2 ≤ m → 1 ≤ n ∧
      ∃ (P N : Finset (Fin m)) (y : Fin n → K), y ≠ 0 ∧
        IsStrictRadonPartition (K := K) v P N ∧
        LinearAlgebra.RadonPluckerIngleton.IsRadonPartition K v P N ∧
        (∀ i ∈ P, 0 < (Bᵀ *ᵥ y) i) ∧
        (∀ i ∈ N, (Bᵀ *ᵥ y) i < 0) ∧
        (∀ i ∉ P ∪ N, (Bᵀ *ᵥ y) i = 0)) := by
  refine ⟨⟨subspaceCovectors_isOrientedMatroidCovectorSystem _,
      subspaceCovectors_isOrientedMatroidCovectorSystem _,
      IsGaleTransform.finrank_rowSpanSubspace_add hm hAB⟩,
    fun hm₀ A₀ B₀ hAB₀ ↦ let h := galeTransform_posCircuit_iff_dual_acyclic hm₀ hAB₀
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩,
    ⟨isRadonPartition_iff_galeTransform_sep hm hAB,
      isStrictRadonPartition_iff_galeTransform_sep hm hAB⟩, fun hd ↦ ?_⟩
  obtain ⟨P₀, N₀, hRad₀⟩ := exists_isRadonPartition_of_add_two_le v hd
  obtain ⟨P, -, N, -, hStrict⟩ := isRadonPartition_exists_subset_isStrict hRad₀
  obtain ⟨y, hy0, hP, hN, hout⟩ :=
    (isStrictRadonPartition_iff_galeTransform_sep hm hAB P N).mp hStrict
  exact ⟨by omega, P, N, y, hy0, hStrict, hStrict.isRadonPartition, hP, hN, hout⟩

end AffineRadonGale

/-! ### 2. Positive and Negative Sharpness Witnesses -/

section Witnesses

private lemma rank_eq_of_submatrix_det_ne_zero {K : Type*} [Field K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (f : Fin r → Fin m)
    (hdet : (A.submatrix id f).det ≠ 0) : A.rank = r :=
  le_antisymm (Matrix.rank_le_height _)
    (((Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_fin r)).symm.trans_le
      (Matrix.rank_submatrix_le A id f))

private lemma affineLiftMatrix_one {K : Type*} [One K] {d m : ℕ}
    (v : Fin m → (Fin (d + 1) → K)) (i : Fin m) : affineLiftMatrix v 1 i = v i 0 := by rfl

private lemma affineLiftMatrix_two {K : Type*} [One K] {d m : ℕ}
    (v : Fin m → (Fin (d + 2) → K)) (i : Fin m) : affineLiftMatrix v 2 i = v i 1 := by rfl

/-- **Positive Radon Witness in `ℝ²`** (`m = 4, d = 2, n = 1`): vertices of `[0, 2]²` with Gale
transform `![![1, -1, -1, 1]]` and strict Radon partition `P = {0, 3}`, `N = {1, 2}`. -/
theorem exists_square_radonPartition_gale_finFour :
    let v : Fin 4 → (Fin 2 → ℝ) := ![![0, 0], ![2, 0], ![0, 2], ![2, 2]]
    let B : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, -1, -1, 1]]
    let P : Finset (Fin 4) := {0, 3}
    let N : Finset (Fin 4) := {1, 2}
    let y : Fin 1 → ℝ := ![1]
    OrientedMatroid.IsGaleTransform (affineLiftMatrix v) B ∧
      IsStrictRadonPartition (K := ℝ) v P N ∧
      LinearAlgebra.RadonPluckerIngleton.IsRadonPartition ℝ v P N ∧
      (∀ i ∈ P, 0 < (Bᵀ *ᵥ y) i) ∧ (∀ i ∈ N, (Bᵀ *ᵥ y) i < 0) ∧
      (∀ i ∉ P ∪ N, (Bᵀ *ᵥ y) i = 0) ∧
      ![(1 : ℝ), 1] ∈ convexHull ℝ (v '' (P : Set (Fin 4))) ∩
        convexHull ℝ (v '' (N : Set (Fin 4))) := by
  let v : Fin 4 → (Fin 2 → ℝ) := ![![0, 0], ![2, 0], ![0, 2], ![2, 2]]
  let B : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, -1, -1, 1]]
  let P : Finset (Fin 4) := {0, 3}; let N : Finset (Fin 4) := {1, 2}; let y : Fin 1 → ℝ := ![1]
  have hAB : OrientedMatroid.IsGaleTransform (affineLiftMatrix v) B :=
    ⟨rank_eq_of_submatrix_det_ne_zero _ ![0, 1, 2]
        (by rw [Matrix.det_fin_three]
            simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Fin.isValue]
            norm_num [affineLiftMatrix_zero, affineLiftMatrix_one, affineLiftMatrix_two, v]),
      rank_eq_of_submatrix_det_ne_zero B (fun _ ↦ 0) (by norm_num [B]),
      by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_four, affineLiftMatrix_zero,
          affineLiftMatrix_one, affineLiftMatrix_two, v, B]⟩
  have hP : ∀ i ∈ P, 0 < (Bᵀ *ᵥ y) i := fun i hi ↦ by
    rcases (by simpa [P] using hi : i = 0 ∨ i = 3) with rfl | rfl <;>
      norm_num [B, y, Matrix.mulVec, dotProduct]
  have hN : ∀ i ∈ N, (Bᵀ *ᵥ y) i < 0 := fun i hi ↦ by
    rcases (by simpa [N] using hi : i = 1 ∨ i = 2) with rfl | rfl <;>
      norm_num [B, y, Matrix.mulVec, dotProduct]
  have hout : ∀ i ∉ P ∪ N, (Bᵀ *ᵥ y) i = 0 := fun i hi ↦ by fin_cases i <;> simp [P, N] at hi
  have hStrict : IsStrictRadonPartition (K := ℝ) v P N :=
    (isStrictRadonPartition_iff_galeTransform_sep (by norm_num) hAB P N).mpr
      ⟨y, fun h0 ↦ by have := congr_fun h0 0; norm_num [y] at this, hP, hN, hout⟩
  have hmid : ∀ (S : Finset (Fin 4)) (a b : Fin 4), a ≠ b → S = {a, b} →
      (1 / 2 : ℝ) • v a + (1 / 2 : ℝ) • v b = ![1, 1] →
      ![(1 : ℝ), 1] ∈ convexHull ℝ (v '' (S : Set (Fin 4))) := fun S a b hab hS hcomb ↦ by
    rw [show ![(1 : ℝ), 1] = ∑ i ∈ S, (1 / 2 : ℝ) • v i by rw [hS, Finset.sum_pair hab, hcomb]]
    exact (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by norm_num)
      (by rw [hS, Finset.sum_pair hab]; norm_num) (fun i hi ↦ subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
  exact ⟨hAB, hStrict, hStrict.isRadonPartition, hP, hN, hout,
    hmid P 0 3 (by decide) rfl (by ext k; fin_cases k <;> norm_num [v]),
    hmid N 1 2 (by decide) rfl (by ext k; fin_cases k <;> norm_num [v])⟩

/-- **Positive Circuit vs. Acyclic Gale Witness** (`r = 2, m = 3, n = 1`). -/
theorem exists_posCircuit_acyclic_gale_finThree :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, -1], ![0, 1, -1]]
    let B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 1]]
    let c : Fin 3 → ℝ := ![1, 1, 1]
    OrientedMatroid.IsGaleTransform A B ∧ IsMatrixPosCircuit A c ∧
      OrientedMatroid.IsAcyclicConfig B ∧ ¬ OrientedMatroid.IsAcyclicConfig A ∧
      ¬ OrientedMatroid.IsTotallyCyclicConfig B := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, -1], ![0, 1, -1]]
  let B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 1]]; let c : Fin 3 → ℝ := ![1, 1, 1]
  have hAB : OrientedMatroid.IsGaleTransform A B :=
    ⟨rank_eq_of_submatrix_det_ne_zero A ![0, 1] (by rw [Matrix.det_fin_two]; norm_num [A]),
      rank_eq_of_submatrix_det_ne_zero B (fun _ ↦ 0) (by norm_num [B]),
      by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three]⟩
  have hpc : IsMatrixPosCircuit A c := by
    rw [isMatrixPosCircuit_iff, isMatrixCircuit_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [c],
      fun h0 ↦ by have := congr_fun h0 0; norm_num [c] at this,
      by ext i; fin_cases i <;> norm_num [A, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three], ?_⟩
    intro c' hc'0 hc'ker _
    have hr0 := congr_fun hc'ker 0; have hr1 := congr_fun hc'ker 1
    norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hr0 hr1
    have h02 : c' 0 = c' 2 := sub_eq_zero.mp hr0; have h12 : c' 1 = c' 2 := sub_eq_zero.mp hr1
    have hc2 : c' 2 ≠ 0 := fun h2 ↦ hc'0 <| by ext i; fin_cases i <;> simp [h02, h12, h2]
    ext i; fin_cases i <;> simp [Function.mem_support, c, h02, h12, hc2]
  have hG := galeTransform_posCircuit_iff_dual_acyclic (by norm_num) hAB
  exact ⟨hAB, hpc, ⟨![1], fun j ↦ by fin_cases j <;> norm_num [B, dotProduct, Matrix.col_apply]⟩,
    hG.1.mp ⟨c, hpc⟩, hG.2.1.mp ⟨c, hpc⟩⟩

/-- **Sharpness Witness for Gordan vs. Stiemke Gale Duality** (`r = 2, m = 3, n = 1`):
`A` has positive circuit `![1, 1, 0]`, yet `B` is NOT acyclic (`B.col 2 = 0`). -/
theorem exists_galeTransform_posCircuit_not_dual_acyclic_finThree :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, -1, 0], ![0, 0, 1]]
    let B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 0]]
    let c : Fin 3 → ℝ := ![1, 1, 0]
    OrientedMatroid.IsGaleTransform A B ∧ IsMatrixPosCircuit A c ∧
      ¬ OrientedMatroid.IsAcyclicConfig A ∧ ¬ OrientedMatroid.IsTotallyCyclicConfig B ∧
      ¬ OrientedMatroid.IsAcyclicConfig B := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, -1, 0], ![0, 0, 1]]
  let B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 0]]; let c : Fin 3 → ℝ := ![1, 1, 0]
  have hAB : OrientedMatroid.IsGaleTransform A B :=
    ⟨rank_eq_of_submatrix_det_ne_zero A ![0, 2] (by rw [Matrix.det_fin_two]; norm_num [A]),
      rank_eq_of_submatrix_det_ne_zero B (fun _ ↦ 0) (by norm_num [B]),
      by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three]⟩
  have hpc : IsMatrixPosCircuit A c := by
    rw [isMatrixPosCircuit_iff, isMatrixCircuit_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [c],
      fun h0 ↦ by have := congr_fun h0 0; norm_num [c] at this,
      by ext i; fin_cases i <;> norm_num [A, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three], ?_⟩
    intro c' hc'0 hc'ker hc'sub
    have hc'2 : c' 2 = 0 := by_contra fun h2 ↦ by
      have hmem : (2 : Fin 3) ∈ Function.support c := hc'sub h2; norm_num [c] at hmem
    have hr0 := congr_fun hc'ker 0
    norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hr0
    have h01 : c' 0 = c' 1 := sub_eq_zero.mp hr0
    have hc0 : c' 0 ≠ 0 := fun h0 ↦ hc'0 <| by ext i; fin_cases i <;> simp [h0, h01.symm, hc'2]
    ext i; fin_cases i <;> simp [Function.mem_support, c, h01.symm, hc0, hc'2]
  have hG := galeTransform_posCircuit_iff_dual_acyclic (by norm_num) hAB
  exact ⟨hAB, hpc, hG.1.mp ⟨c, hpc⟩, hG.2.1.mp ⟨c, hpc⟩,
    fun ⟨y, hy⟩ ↦ by have h2 := hy 2; norm_num [B, dotProduct, Matrix.col_apply] at h2⟩

/-- **Negative Sharpness Witness for Radon's Theorem** (`m = 3, d = 2, r = 3, n = 0`):
three affinely independent points in `ℝ²` admit no Radon partition. -/
theorem exists_affineIndependent_no_radonPartition_finThree :
    let v : Fin 3 → (Fin 2 → ℝ) := ![![0, 0], ![1, 0], ![0, 1]]
    let B : Matrix (Fin 0) (Fin 3) ℝ := 0
    AffineIndependent ℝ v ∧ OrientedMatroid.IsGaleTransform (affineLiftMatrix v) B ∧
      ∀ P N : Finset (Fin 3),
        ¬ LinearAlgebra.RadonPluckerIngleton.IsRadonPartition ℝ v P N := by
  let v : Fin 3 → (Fin 2 → ℝ) := ![![0, 0], ![1, 0], ![0, 1]]
  let B : Matrix (Fin 0) (Fin 3) ℝ := 0
  have hAB : OrientedMatroid.IsGaleTransform (affineLiftMatrix v) B :=
    ⟨rank_eq_of_submatrix_det_ne_zero _ id
        (by rw [Matrix.det_fin_three]; simp only [Matrix.submatrix_apply, id_eq, Fin.isValue]
            norm_num [affineLiftMatrix_zero, affineLiftMatrix_one, affineLiftMatrix_two, v]),
      Nat.eq_zero_of_le_zero (Matrix.rank_le_height B), by ext i j; exact Fin.elim0 j⟩
  have hno : ∀ P N : Finset (Fin 3),
      ¬ LinearAlgebra.RadonPluckerIngleton.IsRadonPartition ℝ v P N := fun P N hRad ↦ by
    obtain ⟨-, y, hy0, -⟩ := (isRadonPartition_iff_galeTransform_sep (by norm_num) hAB P N).mp hRad
    exact hy0 (Subsingleton.elim y 0)
  have haff : AffineIndependent ℝ v := by_contra fun hdep ↦ by
    obtain ⟨P, N, hRad⟩ := exists_isRadonPartition_of_not_affineIndependent hdep
    exact hno P N hRad
  exact ⟨haff, hAB, hno⟩

/-- **Sharpness Witness Separating `IsRadonPartition` and `IsStrictRadonPartition`**
(`m = 3, d = 1, r = 2, n = 1`). -/
theorem exists_radonPartition_not_strict_finThree :
    let v : Fin 3 → (Fin 1 → ℝ) := ![![0], ![0], ![1]]
    let B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, -1, 0]]
    let P : Finset (Fin 3) := {0, 2}
    let N : Finset (Fin 3) := {1}
    OrientedMatroid.IsGaleTransform (affineLiftMatrix v) B ∧
      LinearAlgebra.RadonPluckerIngleton.IsRadonPartition ℝ v P N ∧
      ¬ IsStrictRadonPartition (K := ℝ) v P N := by
  let v : Fin 3 → (Fin 1 → ℝ) := ![![0], ![0], ![1]]
  let B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, -1, 0]]
  let P : Finset (Fin 3) := {0, 2}; let N : Finset (Fin 3) := {1}
  have hAB : OrientedMatroid.IsGaleTransform (affineLiftMatrix v) B :=
    ⟨rank_eq_of_submatrix_det_ne_zero _ ![0, 2]
        (by rw [Matrix.det_fin_two]
            simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
              Fin.isValue]
            norm_num [affineLiftMatrix_zero, affineLiftMatrix_one, v]),
      rank_eq_of_submatrix_det_ne_zero B (fun _ ↦ 0) (by norm_num [B]),
      by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_three, affineLiftMatrix_zero,
          affineLiftMatrix_one, v, B]⟩
  exact ⟨hAB, LinearAlgebra.RadonPluckerIngleton.isRadonPartition_iff.mpr
      ⟨by decide, ⟨0, by simp⟩, ⟨1, by simp⟩,
        ⟨![0], subset_convexHull ℝ _ ⟨0, by simp, rfl⟩,
          subset_convexHull ℝ _ ⟨1, by simp, rfl⟩⟩⟩,
    fun hS ↦ by
      obtain ⟨y, -, hP, -⟩ :=
        (isStrictRadonPartition_iff_galeTransform_sep (by norm_num) hAB P N).mp hS
      have h2 := hP 2 (by simp [P]); norm_num [B, Matrix.mulVec, dotProduct] at h2⟩

end Witnesses

end Combinatorics.ZaslavskyWhitneyEdmonds
