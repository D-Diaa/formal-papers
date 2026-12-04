/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.FirstOrder.HardThresholding.LeastSquares
public import PaperLib.Optimization.FirstOrder.HardThresholding.Proximal
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# $\ell_0$-Regularized Least Squares, Moore–Penrose Pseudoinverses, and Iterative Hard Thresholding

This module develops finite-support coordinate restriction and isometric zero extension, column
submatrices and Euclidean column pairings, the geometric kernel-complement characterization and
minimum-norm least-squares optimality of `LinearMap.moorePenroseInverse`, unconditional
global-minimizer existence for weighted and uniform $\ell_0$-regularized least squares, the
iterative hard-thresholding (IHT) fixed-point stationarity equivalence, local optimality and
Nikolova full-column-rank strict local optimality, sharp column-norm-scaled necessary conditions and
rescaled fixed-point stationarity for global minimizers, spectral Gram-step contraction bounds via
`LinearMap.singularValues`, and concrete two-dimensional sharpness benchmarks, all proved under
standard Lean axioms.

## Main definitions

- `PaperLib.EuclideanSpace.restrictSupport`, `PaperLib.EuclideanSpace.extendSupport`: support
  restriction and isometric zero extension on `EuclideanSpace`.
- `PaperLib.LinearMap.kerOrthEquivRange`: canonical isomorphism
  $(\ker T)^\perp \simeq_{\mathbb{R}} \mathrm{range}(T)$.
- `PaperLib.Matrix.colSubmatrix`, `PaperLib.Matrix.moorePenroseInverse`: active column submatrix
  and Euclidean matrix Moore–Penrose pseudoinverse.
- `PaperLib.Optimization.weightedL0LeastSquaresObj`, `PaperLib.Optimization.l0LeastSquaresObj`,
  `PaperLib.Optimization.ihtGradStep`, `PaperLib.Optimization.ihtStep`,
  `PaperLib.Optimization.IsSupportLeastSquares`, `PaperLib.Optimization.IsIhtStationary`:
  $\ell_0$ least-squares objectives, IHT operators, support-LS optimality, and IHT stationarity.

## Main results

- `PaperLib.Matrix.transpose_toEuclideanLin_apply_eq_inner_colEuclidean`,
  `PaperLib.Matrix.transpose_toEuclideanLin_eq_adjoint`,
  `PaperLib.Matrix.norm_colEuclidean_le_singularValues_zero`: adjoint pairing and column bound.
- `PaperLib.LinearMap.moorePenroseInverse_eq_kerOrthEquivRange`,
  `PaperLib.LinearMap.forall_norm_sub_le_iff_adjoint_sub_eq_zero`,
  `PaperLib.LinearMap.norm_apply_moorePenroseInverse_sub_le`,
  `PaperLib.LinearMap.norm_moorePenroseInverse_apply_le_of_forall_norm_sub_le`,
  `PaperLib.LinearMap.eq_moorePenroseInverse_of_forall_norm_sub_le_of_injective`,
  `PaperLib.Matrix.toEuclideanLin_moorePenroseInverse`: Penrose and minimum-norm LS theory.
- `PaperLib.Optimization.exists_forall_weightedL0LeastSquaresObj_le`,
  `PaperLib.Optimization.exists_forall_l0LeastSquaresObj_le`: global minimizer existence.
- `PaperLib.Optimization.isSupportLeastSquares_iff_matrix_isSupportLeastSquares`,
  `PaperLib.Optimization.isSupportLeastSquares_iff_grad_eq_zero_on_support`,
  `PaperLib.Optimization.ihtStep_eq_self_iff`,
  `PaperLib.Optimization.ihtStep_one_eq_self_iff_isIhtStationary`,
  `PaperLib.Optimization.IsSupportLeastSquares.isLocalMin_l0LeastSquaresObj`,
  `PaperLib.Optimization.IsSupportLeastSquares.isStrictLocalMin_l0LeastSquaresObj`: bridge to
  `PaperLib.Matrix.IsSupportLeastSquares`, IHT fixed-point equivalence, and Nikolova local min.
- `PaperLib.Optimization.isSupportLeastSquares_of_forall_l0LeastSquaresObj_le`,
  `PaperLib.Optimization.abs_grad_le_mul_norm_colEuclidean_of_forall_l0LeastSquaresObj_le`,
  `PaperLib.Optimization.le_norm_colEuclidean_mul_abs_of_forall_l0LeastSquaresObj_le`,
  `PaperLib.Optimization.norm_grad_le_of_forall_l0LeastSquaresObj_le`,
  `PaperLib.Optimization.isIhtStationary_of_unique_globalMin_of_norm_colEuclidean_le_one`,
  `PaperLib.Optimization.ihtStep_sqrt_eq_self_of_forall_l0LeastSquaresObj_le`: global-min
  necessity and rescaled fixed-point identity.
- `PaperLib.Matrix.norm_toEuclideanLin_le_singularValues_zero`,
  `PaperLib.Matrix.singularValues_sub_one_mul_le_norm_toEuclideanLin`,
  `PaperLib.Matrix.norm_sub_smul_gram_le`,
  `PaperLib.Optimization.exists_fin_two_diag_two_not_isIhtStationary`,
  `PaperLib.Optimization.exists_fin_two_subsupport_l0LeastSquaresObj_lt`: singular-value bounds,
  Gram contraction, and `Fin 2` sharpness counterexamples.

## References

- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2012, `doi:10.56021/9781421407944`.
- T. Blumensath and M. E. Davies, *Iterative hard thresholding for compressed sensing*, Appl.
  Comput. Harmon. Anal. **27** (2009), no. 3, 265–274, `doi:10.1016/j.acha.2009.04.002`.
- T. Blumensath and M. E. Davies, *Normalized iterative hard thresholding: guaranteed stability
  and performance*, IEEE J. Sel. Top. Signal Process. **4** (2010), no. 2, 298–309,
  `doi:10.1109/jstsp.2010.2042411`.
- M. Nikolova, *Description of the minimizers of least squares regularized with $\ell_0$-norm.
  Uniqueness of the global minimizer*, SIAM J. Imaging Sci. **6** (2013), no. 2, 904–937,
  `doi:10.1137/11085476X`.

## Tags

hard thresholding, l0 regularization, least squares, Moore-Penrose pseudoinverse, IHT
-/

public section

open Filter Module
open scoped InnerProductSpace Topology

/-! ### 1. Support restriction and isometric zero extension on `EuclideanSpace` -/

section EuclideanSpaceAPI

open EuclideanSpace

namespace PaperLib.EuclideanSpace

section SupportRestriction

variable {n : Type*}

/-- Coordinate restriction $R_S : \mathbb{R}^n \to \mathbb{R}^S$ onto $S \subseteq n$. -/
@[expose] noncomputable def restrictSupport (S : Finset n) (w : _root_.EuclideanSpace ℝ n) :
    _root_.EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun j : S ↦ w j.1

/-- Definitional equality for `PaperLib.EuclideanSpace.restrictSupport`. -/
lemma restrictSupport_def (S : Finset n) (w : _root_.EuclideanSpace ℝ n) :
    restrictSupport S w = WithLp.toLp 2 fun j : S ↦ w j.1 := rfl

/-- Coordinate evaluation of `PaperLib.EuclideanSpace.restrictSupport`. -/
@[simp, grind =] lemma restrictSupport_apply (S : Finset n) (w : _root_.EuclideanSpace ℝ n)
    (j : S) : (restrictSupport S w) j = w j.1 := rfl

/-- Zero extension $E_S : \mathbb{R}^S \to \mathbb{R}^n$ of a vector on $S$ by $0$ outside $S$. -/
@[expose] noncomputable def extendSupport (S : Finset n) (z : _root_.EuclideanSpace ℝ S) :
    _root_.EuclideanSpace ℝ n := by
  classical exact WithLp.toLp 2 fun j : n ↦ if hj : j ∈ S then z ⟨j, hj⟩ else 0

/-- Definitional equality for `PaperLib.EuclideanSpace.extendSupport`. -/
lemma extendSupport_def (S : Finset n) (z : _root_.EuclideanSpace ℝ S) : extendSupport S z =
    by classical exact WithLp.toLp 2 fun j : n ↦ if hj : j ∈ S then z ⟨j, hj⟩ else 0 := rfl

/-- Evaluation of `PaperLib.EuclideanSpace.extendSupport` inside $S$. -/
@[simp, grind =] lemma extendSupport_apply_mem (S : Finset n) (z : _root_.EuclideanSpace ℝ S)
    {j : n} (hj : j ∈ S) : (extendSupport S z) j = z ⟨j, hj⟩ := by
  classical simp [extendSupport_def, hj]

/-- Evaluation of `PaperLib.EuclideanSpace.extendSupport` outside $S$. -/
@[simp, grind =] lemma extendSupport_apply_notMem (S : Finset n) (z : _root_.EuclideanSpace ℝ S)
    {j : n} (hj : j ∉ S) : (extendSupport S z) j = 0 := by
  classical simp [extendSupport_def, hj]

/-- Restricting a zero-extended vector to $S$ recovers the original vector on $S$. -/
@[simp, grind =] theorem restrictSupport_extendSupport (S : Finset n)
    (z : _root_.EuclideanSpace ℝ S) : restrictSupport S (extendSupport S z) = z := by
  ext ⟨j, hj⟩; simp [hj]

end SupportRestriction

section SupportRestrictionFinite

variable {n : Type*} [Fintype n]

/-- Zero-extending the restriction of $w$ to any $S \supseteq \mathrm{supp}(w)$ recovers $w$. -/
theorem extendSupport_restrictSupport_of_subset {S : Finset n} {w : _root_.EuclideanSpace ℝ n}
    (hsupp : vecSupport w ⊆ S) : extendSupport S (restrictSupport S w) = w := by
  ext j; by_cases hj : j ∈ S
  · simp [hj]
  · rw [extendSupport_apply_notMem S _ hj]
    have hnot : j ∉ vecSupport w := fun hw ↦ hj (hsupp hw)
    have hw0 : w j = 0 := by simpa [mem_vecSupport_iff] using hnot
    exact hw0.symm

/-- Zero-extending the restriction of $w$ to its own support recovers $w$. -/
@[simp, grind =] theorem extendSupport_restrictSupport_vecSupport
    (w : _root_.EuclideanSpace ℝ n) :
    extendSupport (vecSupport w) (restrictSupport (vecSupport w) w) = w :=
  extendSupport_restrictSupport_of_subset Finset.Subset.rfl

/-- The support of `extendSupport S z` is contained in $S$. -/
theorem vecSupport_extendSupport_subset (S : Finset n) (z : _root_.EuclideanSpace ℝ S) :
    vecSupport (extendSupport S z) ⊆ S := by
  intro j hj; by_contra hnot
  rw [mem_vecSupport_iff, extendSupport_apply_notMem S z hnot] at hj; exact hj rfl

/-- The $\ell_0$ support cardinality of `extendSupport S z` is at most $|S|$. -/
theorem l0Norm_extendSupport_le (S : Finset n) (z : _root_.EuclideanSpace ℝ S) :
    l0Norm (extendSupport S z) ≤ S.card := by
  rw [← card_vecSupport_eq_l0Norm]; exact Finset.card_le_card (vecSupport_extendSupport_subset S z)

/-- `PaperLib.EuclideanSpace.extendSupport` preserves Euclidean inner products. -/
@[simp, grind =] theorem inner_extendSupport (S : Finset n)
    (z₁ z₂ : _root_.EuclideanSpace ℝ S) :
    ⟪extendSupport S z₁, extendSupport S z₂⟫_ℝ = ⟪z₁, z₂⟫_ℝ := by
  classical
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsub : (∑ j : n, ⟪(extendSupport S z₁) j, (extendSupport S z₂) j⟫_ℝ) =
      ∑ j ∈ S, ⟪(extendSupport S z₁) j, (extendSupport S z₂) j⟫_ℝ := by
    symm; refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
    simp [extendSupport_apply_notMem S _ hj]
  rw [hsub, ← Finset.sum_attach S]
  refine Finset.sum_bij (fun (j : {x // x ∈ S}) _ ↦ j) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ h) (fun j _ ↦ ⟨j, Finset.mem_attach S j, rfl⟩) fun ⟨j, hj⟩ _ ↦ ?_
  simp [hj]

/-- `PaperLib.EuclideanSpace.extendSupport` is an isometry for the Euclidean $\ell_2$ norm. -/
@[simp, grind =] theorem norm_extendSupport (S : Finset n) (z : _root_.EuclideanSpace ℝ S) :
    ‖extendSupport S z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_extendSupport]

end SupportRestrictionFinite

end PaperLib.EuclideanSpace

end EuclideanSpaceAPI

/-! ### 2. Moore–Penrose pseudoinverse, normal equations, and minimum-norm least squares -/

section LinearMapAPI

open LinearMap

namespace PaperLib.LinearMap

section KerOrth

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Canonical linear isomorphism $(\ker T)^\perp \simeq_{\mathbb{R}} \mathrm{range}(T)$ induced by
restricting $T : E \toₗ[ℝ] F$ to $(\ker T)^\perp$. -/
noncomputable def kerOrthEquivRange (T : E →ₗ[ℝ] F) :
    (_root_.LinearMap.ker T)ᗮ ≃ₗ[ℝ] _root_.LinearMap.range T :=
  LinearEquiv.ofBijective (T.rangeRestrict.comp (_root_.LinearMap.ker T)ᗮ.subtype)
    ⟨fun x y hxy ↦ by
      have hker : (x - y : E) ∈ _root_.LinearMap.ker T := by
        rw [_root_.LinearMap.mem_ker, map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
      have hzero : (x - y : E) = 0 :=
        (Submodule.mem_bot ℝ).mp
          ((_root_.LinearMap.ker T).orthogonal_disjoint.le_bot ⟨hker, (x - y).2⟩)
      exact Subtype.ext (sub_eq_zero.mp hzero), by
      rintro ⟨y, x, rfl⟩
      set p : (_root_.LinearMap.ker T)ᗮ := (_root_.LinearMap.ker T)ᗮ.orthogonalProjectionOnto x
      refine ⟨p, Subtype.ext ?_⟩
      have hm : x - (p : E) ∈ _root_.LinearMap.ker T := by
        have h1 := (_root_.LinearMap.ker T)ᗮ.sub_starProjection_mem_orthogonal x
        rwa [Submodule.orthogonal_orthogonal] at h1
      have h0 : T x - T p = 0 := by rw [← map_sub]; exact _root_.LinearMap.mem_ker.mp hm
      exact (sub_eq_zero.mp h0).symm⟩

/-- Evaluation of `PaperLib.LinearMap.kerOrthEquivRange` agrees with $T$. -/
@[simp, grind =] lemma kerOrthEquivRange_apply (T : E →ₗ[ℝ] F) (x : (_root_.LinearMap.ker T)ᗮ) :
    (kerOrthEquivRange T x : F) = T x := by
  simp [kerOrthEquivRange]

private lemma comp_kerOrthEquivRange_symm_eq (T : E →ₗ[ℝ] F) :
    T ∘ₗ ((_root_.LinearMap.ker T)ᗮ.subtype ∘ₗ (kerOrthEquivRange T).symm.toLinearMap ∘ₗ
        (_root_.LinearMap.range T).orthogonalProjectionOnto.toLinearMap) =
      (_root_.LinearMap.range T).starProjection.toLinearMap := by
  ext y
  change T ((kerOrthEquivRange T).symm ((_root_.LinearMap.range T).orthogonalProjectionOnto y)) =
    (_root_.LinearMap.range T).starProjection y
  rw [← kerOrthEquivRange_apply, LinearEquiv.apply_symm_apply]; rfl

private lemma kerOrthEquivRange_symm_comp_eq (T : E →ₗ[ℝ] F) :
    ((_root_.LinearMap.ker T)ᗮ.subtype ∘ₗ (kerOrthEquivRange T).symm.toLinearMap ∘ₗ
        (_root_.LinearMap.range T).orthogonalProjectionOnto.toLinearMap) ∘ₗ T =
      (_root_.LinearMap.ker T)ᗮ.starProjection.toLinearMap := by
  ext x
  set p : (_root_.LinearMap.ker T)ᗮ := (_root_.LinearMap.ker T)ᗮ.orthogonalProjectionOnto x
  have hp_ker : x - (p : E) ∈ _root_.LinearMap.ker T := by
    have hm := (_root_.LinearMap.ker T)ᗮ.sub_starProjection_mem_orthogonal x
    rwa [Submodule.orthogonal_orthogonal] at hm
  have hTp : T p = T x := (sub_eq_zero.mp (by rw [← map_sub]; exact mem_ker.mp hp_ker)).symm
  have hproj : (_root_.LinearMap.range T).orthogonalProjectionOnto (T x) =
      kerOrthEquivRange T p := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply, kerOrthEquivRange_apply, hTp,
      Submodule.starProjection_eq_self_iff.mpr (T.mem_range_self x)]
  change (((kerOrthEquivRange T).symm
    ((_root_.LinearMap.range T).orthogonalProjectionOnto (T x)) : (_root_.LinearMap.ker T)ᗮ) :
    E) = (p : E)
  rw [hproj, LinearEquiv.symm_apply_apply]

end KerOrth

section MoorePenrose

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Geometric kernel-complement factorization of `LinearMap.moorePenroseInverse`:
$T^+ = \iota_{(\ker T)^\perp} \circ \widetilde{T}^{-1} \circ \pi_{\mathrm{range}(T)}$. -/
theorem moorePenroseInverse_eq_kerOrthEquivRange (T : E →ₗ[ℝ] F) :
    T.moorePenroseInverse =
      (_root_.LinearMap.ker T)ᗮ.subtype ∘ₗ (kerOrthEquivRange T).symm.toLinearMap ∘ₗ
        (_root_.LinearMap.range T).orthogonalProjectionOnto.toLinearMap := by
  symm
  have hTB := comp_kerOrthEquivRange_symm_eq T
  have hBT := kerOrthEquivRange_symm_comp_eq T
  refine (isMoorePenroseInverse_iff_eq_moorePenroseInverse T).mp
    ⟨?_, ?_, hTB ▸ (_root_.LinearMap.range T).starProjection_isSymmetric,
      hBT ▸ (_root_.LinearMap.ker T)ᗮ.starProjection_isSymmetric⟩
  · rw [← comp_assoc, hTB]; ext x
    exact (_root_.LinearMap.range T).starProjection_eq_self_iff.mpr (T.mem_range_self x)
  · rw [← comp_assoc, hBT]; ext y
    exact (_root_.LinearMap.ker T)ᗮ.starProjection_eq_self_iff.mpr (SetLike.coe_mem _)

/-- First Penrose identity: $T \circ T^+ \circ T = T$. -/
theorem comp_moorePenroseInverse_comp (T : E →ₗ[ℝ] F) : T ∘ₗ T.moorePenroseInverse ∘ₗ T = T :=
  T.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self

/-- Second Penrose identity: $T^+ \circ T \circ T^+ = T^+$. -/
theorem moorePenroseInverse_comp_moorePenroseInverse (T : E →ₗ[ℝ] F) :
    T.moorePenroseInverse ∘ₗ T ∘ₗ T.moorePenroseInverse = T.moorePenroseInverse :=
  T.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self'

/-- Orthogonal-projection identity onto the range: $T \circ T^+ = P_{\mathrm{range}(T)}$. -/
theorem comp_moorePenroseInverse_eq_starProjection (T : E →ₗ[ℝ] F) :
    T ∘ₗ T.moorePenroseInverse = (_root_.LinearMap.range T).starProjection.toLinearMap := by
  rw [moorePenroseInverse_eq_kerOrthEquivRange]; exact comp_kerOrthEquivRange_symm_eq T

/-- Orthogonal-projection identity onto $(\ker T)^\perp$: $T^+ \circ T = P_{(\ker T)^\perp}$. -/
theorem moorePenroseInverse_comp_eq_starProjection (T : E →ₗ[ℝ] F) :
    T.moorePenroseInverse ∘ₗ T = (_root_.LinearMap.ker T)ᗮ.starProjection.toLinearMap := by
  rw [moorePenroseInverse_eq_kerOrthEquivRange]; exact kerOrthEquivRange_symm_comp_eq T

/-- Third Penrose identity (symmetry of $T \circ T^+$). -/
theorem isSymmetric_comp_moorePenroseInverse (T : E →ₗ[ℝ] F) :
    (T ∘ₗ T.moorePenroseInverse).IsSymmetric :=
  T.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp

/-- Fourth Penrose identity (symmetry of $T^+ \circ T$). -/
theorem isSymmetric_moorePenroseInverse_comp (T : E →ₗ[ℝ] F) :
    (T.moorePenroseInverse ∘ₗ T).IsSymmetric :=
  T.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'

/-- Self-adjointness of $T \circ T^+$. -/
theorem adjoint_comp_moorePenroseInverse (T : E →ₗ[ℝ] F) :
    _root_.LinearMap.adjoint (T ∘ₗ T.moorePenroseInverse) = T ∘ₗ T.moorePenroseInverse :=
  (isSymmetric_comp_moorePenroseInverse T).adjoint_eq

/-- Self-adjointness of $T^+ \circ T$. -/
theorem adjoint_moorePenroseInverse_comp (T : E →ₗ[ℝ] F) :
    _root_.LinearMap.adjoint (T.moorePenroseInverse ∘ₗ T) = T.moorePenroseInverse ∘ₗ T :=
  (isSymmetric_moorePenroseInverse_comp T).adjoint_eq

/-- Normal-equation characterization of squared-norm linear least squares:
$(\forall z, \|T x - b\|_2^2 \le \|T z - b\|_2^2) \iff T^*(T x - b) = 0$. -/
theorem forall_norm_sq_sub_le_iff_adjoint_sub_eq_zero (T : E →ₗ[ℝ] F) (x : E) (b : F) :
    (∀ z : E, ‖T x - b‖ ^ 2 ≤ ‖T z - b‖ ^ 2) ↔ _root_.LinearMap.adjoint T (T x - b) = 0 := by
  constructor
  · intro hmin; refine ext_inner_left ℝ fun v ↦ ?_
    rw [inner_zero_right, adjoint_inner_right]
    by_cases hTv : T v = 0
    · simp [hTv]
    · have hnorm_pos : 0 < ‖T v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hTv)
      set s : ℝ := ⟪T x - b, T v⟫_ℝ
      set t : ℝ := s / ‖T v‖ ^ 2
      have hineq := hmin (x - t • v)
      have hexp : ‖T (x - t • v) - b‖ ^ 2 = ‖T x - b‖ ^ 2 - 2 * t * s + t ^ 2 * ‖T v‖ ^ 2 := by
        rw [show T (x - t • v) - b = (T x - b) - t • T v by rw [map_sub, map_smul]; abel,
          norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hid : -2 * t * s + t ^ 2 * ‖T v‖ ^ 2 = -(s ^ 2 / ‖T v‖ ^ 2) := by
        dsimp [t]; field_simp [hnorm_pos.ne']; ring
      have hnonpos : s ^ 2 / ‖T v‖ ^ 2 ≤ 0 := by linarith
      have hs2 : s ^ 2 ≤ 0 := by simpa using (div_le_iff₀ hnorm_pos).mp hnonpos
      have hs0 : s = 0 := sq_eq_zero_iff.mp (le_antisymm hs2 (sq_nonneg s))
      rwa [real_inner_comm]
  · intro hadj z
    have horth : ⟪T (z - x), T x - b⟫_ℝ = 0 := by
      rw [← adjoint_inner_right, hadj, inner_zero_right]
    rw [show T z - b = T (z - x) + (T x - b) by rw [map_sub]; abel, norm_add_sq_real, horth]
    nlinarith [sq_nonneg ‖T (z - x)‖]

/-- Normal-equation characterization of linear least squares:
$(\forall z, \|T x - b\|_2 \le \|T z - b\|_2) \iff T^*(T x - b) = 0$. -/
theorem forall_norm_sub_le_iff_adjoint_sub_eq_zero (T : E →ₗ[ℝ] F) (x : E) (b : F) :
    (∀ z : E, ‖T x - b‖ ≤ ‖T z - b‖) ↔ _root_.LinearMap.adjoint T (T x - b) = 0 := by
  rw [← forall_norm_sq_sub_le_iff_adjoint_sub_eq_zero]
  exact forall_congr' fun z ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

/-- Every Moore–Penrose pseudoinverse value $T^+ b$ lies in $(\ker T)^\perp$. -/
theorem moorePenroseInverse_apply_mem_orthogonal_ker (T : E →ₗ[ℝ] F) (b : F) :
    T.moorePenroseInverse b ∈ (_root_.LinearMap.ker T)ᗮ := by
  have h := _root_.LinearMap.congr_fun (moorePenroseInverse_comp_moorePenroseInverse T) b
  rw [← comp_assoc] at h
  have hproj := _root_.LinearMap.congr_fun (moorePenroseInverse_comp_eq_starProjection T)
    (T.moorePenroseInverse b)
  rw [← h, comp_apply, hproj]
  exact SetLike.coe_mem
    ((_root_.LinearMap.ker T)ᗮ.orthogonalProjectionOnto (T.moorePenroseInverse b))

/-- `T.moorePenroseInverse b` is a global least-squares minimizer of $z \mapsto \|T z - b\|_2$. -/
theorem norm_apply_moorePenroseInverse_sub_le (T : E →ₗ[ℝ] F) (b : F) (z : E) :
    ‖T (T.moorePenroseInverse b) - b‖ ≤ ‖T z - b‖ := by
  refine (forall_norm_sub_le_iff_adjoint_sub_eq_zero T (T.moorePenroseInverse b) b).mpr ?_ z
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [inner_zero_right, adjoint_inner_right]
  have hproj := _root_.LinearMap.congr_fun (comp_moorePenroseInverse_eq_starProjection T) b
  rw [comp_apply] at hproj; rw [hproj]
  change ⟪T v, (_root_.LinearMap.range T).starProjection b - b⟫_ℝ = 0
  have horth := (Submodule.mem_orthogonal _ _).mp
    ((_root_.LinearMap.range T).sub_starProjection_mem_orthogonal b) (T v) (T.mem_range_self v)
  rw [inner_sub_right] at horth ⊢; linarith

private lemma sub_moorePenroseInverse_mem_ker_of_forall_norm_sub_le {T : E →ₗ[ℝ] F} {x : E}
    {b : F} (h : ∀ z : E, ‖T x - b‖ ≤ ‖T z - b‖) :
    x - T.moorePenroseInverse b ∈ _root_.LinearMap.ker T := by
  have hx := (forall_norm_sub_le_iff_adjoint_sub_eq_zero T x b).mp h
  have hx0 := (forall_norm_sub_le_iff_adjoint_sub_eq_zero T (T.moorePenroseInverse b) b).mp
    (norm_apply_moorePenroseInverse_sub_le T b)
  have hdiff : _root_.LinearMap.adjoint T (T (x - T.moorePenroseInverse b)) = 0 := by
    rw [show T (x - T.moorePenroseInverse b) = (T x - b) - (T (T.moorePenroseInverse b) - b) by
      rw [map_sub]; abel, map_sub, hx, hx0, sub_self]
  have hsq : ‖T (x - T.moorePenroseInverse b)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_right, hdiff, inner_zero_right]
  exact mem_ker.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma norm_sq_eq_moorePenroseInverse_sq_add_sub_sq {T : E →ₗ[ℝ] F} {x : E} {b : F}
    (h : ∀ z : E, ‖T x - b‖ ≤ ‖T z - b‖) :
    ‖x‖ ^ 2 = ‖T.moorePenroseInverse b‖ ^ 2 + ‖x - T.moorePenroseInverse b‖ ^ 2 := by
  set x₀ := T.moorePenroseInverse b
  have horth : ⟪x₀, x - x₀⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp (moorePenroseInverse_apply_mem_orthogonal_ker T b)
      (x - x₀) (sub_moorePenroseInverse_mem_ker_of_forall_norm_sub_le h)
  conv_lhs => rw [show x = x₀ + (x - x₀) by abel]
  rw [norm_add_sq_real, horth]; ring

/-- Minimum-norm property of `LinearMap.moorePenroseInverse`: every least-squares minimizer $x$
satisfies $\|T^+ b\|_2 \le \|x\|_2$. -/
theorem norm_moorePenroseInverse_apply_le_of_forall_norm_sub_le {T : E →ₗ[ℝ] F} {x : E} {b : F}
    (h : ∀ z : E, ‖T x - b‖ ≤ ‖T z - b‖) : ‖T.moorePenroseInverse b‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mp
    (by linarith [norm_sq_eq_moorePenroseInverse_sq_add_sub_sq h,
      sq_nonneg ‖x - T.moorePenroseInverse b‖])

/-- Uniqueness of the minimum-norm least-squares solution: among least-squares minimizers $x$,
$\|T^+ b\|_2 = \|x\|_2$ iff $x = T^+ b$. -/
theorem norm_moorePenroseInverse_apply_eq_iff_of_forall_norm_sub_le {T : E →ₗ[ℝ] F} {x : E}
    {b : F} (h : ∀ z : E, ‖T x - b‖ ≤ ‖T z - b‖) :
    ‖T.moorePenroseInverse b‖ = ‖x‖ ↔ x = T.moorePenroseInverse b := by
  refine ⟨fun heq ↦ ?_, fun h' ↦ h' ▸ rfl⟩
  have hpyth := norm_sq_eq_moorePenroseInverse_sq_add_sub_sq h
  rw [heq] at hpyth
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- When $T$ is injective, $x$ minimizes $z \mapsto \|T z - b\|_2$ iff $x = T^+ b$. -/
theorem forall_norm_sub_le_iff_eq_moorePenroseInverse_of_injective {T : E →ₗ[ℝ] F}
    (hT : Function.Injective T) (x : E) (b : F) :
    (∀ z : E, ‖T x - b‖ ≤ ‖T z - b‖) ↔ x = T.moorePenroseInverse b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ norm_apply_moorePenroseInverse_sub_le T b⟩
  have hker := sub_moorePenroseInverse_mem_ker_of_forall_norm_sub_le h
  exact sub_eq_zero.mp (hT (by rw [mem_ker.mp hker, map_zero]))

/-- When $T$ is injective, $T^+ b$ is the unique least-squares minimizer. -/
theorem eq_moorePenroseInverse_of_forall_norm_sub_le_of_injective {T : E →ₗ[ℝ] F}
    (hT : Function.Injective T) {x : E} {b : F} (h : ∀ z : E, ‖T x - b‖ ≤ ‖T z - b‖) :
    x = T.moorePenroseInverse b :=
  (forall_norm_sub_le_iff_eq_moorePenroseInverse_of_injective hT x b).mp h

/-- Largest singular value operator-norm bound: $\|T v\|_2 \le \sigma_0(T) \|v\|_2$. -/
theorem norm_apply_le_singularValues_zero_mul_norm (T : E →ₗ[ℝ] F) (v : E) :
    ‖T v‖ ≤ T.singularValues 0 * ‖v‖ := by
  refine T.norm_apply_le_singularValues_mul_norm ?_
  rw [OrthonormalBasis.mem_spanIndices_iff]
  intro i hi; exact False.elim (hi (Nat.zero_le _))

end MoorePenrose

end PaperLib.LinearMap

end LinearMapAPI

/-! ### 3. Column submatrices, Euclidean columns, matrix pseudoinverses, and Gram contraction -/

section MatrixAPI

open Matrix

namespace PaperLib.Matrix

section SubmatrixAndCol

variable {m n : Type*}

/-- Column submatrix $G_S \in \mathbb{R}^{m \times S}$ restricted to columns $S \subseteq n$. -/
@[expose] def colSubmatrix (G : _root_.Matrix m n ℝ) (S : Finset n) : _root_.Matrix m S ℝ :=
  G.submatrix id Subtype.val

/-- Definitional equality for `PaperLib.Matrix.colSubmatrix`. -/
lemma colSubmatrix_def (G : _root_.Matrix m n ℝ) (S : Finset n) :
    colSubmatrix G S = G.submatrix id Subtype.val := rfl

/-- Entry evaluation of `PaperLib.Matrix.colSubmatrix`. -/
@[simp, grind =] lemma colSubmatrix_apply (G : _root_.Matrix m n ℝ) (S : Finset n) (i : m)
    (j : S) : colSubmatrix G S i j = G i j.1 := rfl

end SubmatrixAndCol

section SubmatrixLin

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- Applying `(colSubmatrix G S).toEuclideanLin` equals applying `G.toEuclideanLin` to
`extendSupport S z`. -/
theorem toEuclideanLin_colSubmatrix_apply (G : _root_.Matrix m n ℝ) (S : Finset n)
    (z : _root_.EuclideanSpace ℝ S) :
    (colSubmatrix G S).toEuclideanLin z =
      G.toEuclideanLin (PaperLib.EuclideanSpace.extendSupport S z) := by
  ext i; simp only [toLpLin_apply, mulVec, dotProduct, colSubmatrix_apply]
  have hsub : (∑ j : n, G i j * (PaperLib.EuclideanSpace.extendSupport S z) j) =
      ∑ j ∈ S, G i j * (PaperLib.EuclideanSpace.extendSupport S z) j := by
    symm; refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
    rw [PaperLib.EuclideanSpace.extendSupport_apply_notMem S z hj, mul_zero]
  rw [hsub, ← Finset.sum_attach S]; symm
  refine Finset.sum_bij (fun (j : {x // x ∈ S}) _ ↦ j) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ h) (fun j _ ↦ ⟨j, Finset.mem_attach S j, rfl⟩) fun ⟨j, hj⟩ _ ↦ ?_
  rw [PaperLib.EuclideanSpace.extendSupport_apply_mem S z hj]

/-- Whenever $\mathrm{supp}(w) \subseteq S$, `G.toEuclideanLin w` factors through
`colSubmatrix G S` and `restrictSupport S w`. -/
theorem toEuclideanLin_apply_eq_colSubmatrix (G : _root_.Matrix m n ℝ) {S : Finset n}
    {w : _root_.EuclideanSpace ℝ n} (hsupp : PaperLib.EuclideanSpace.vecSupport w ⊆ S) :
    G.toEuclideanLin w =
      (colSubmatrix G S).toEuclideanLin (PaperLib.EuclideanSpace.restrictSupport S w) := by
  rw [toEuclideanLin_colSubmatrix_apply,
    PaperLib.EuclideanSpace.extendSupport_restrictSupport_of_subset hsupp]

/-- Canonical factorization of `G.toEuclideanLin w` over `vecSupport w`. -/
theorem toEuclideanLin_apply_eq_colSubmatrix_vecSupport (G : _root_.Matrix m n ℝ)
    (w : _root_.EuclideanSpace ℝ n) :
    G.toEuclideanLin w =
      (colSubmatrix G (PaperLib.EuclideanSpace.vecSupport w)).toEuclideanLin
        (PaperLib.EuclideanSpace.restrictSupport (PaperLib.EuclideanSpace.vecSupport w) w) :=
  toEuclideanLin_apply_eq_colSubmatrix G Finset.Subset.rfl

end SubmatrixLin

section AdjointAndPseudoInverse

/-- Coordinate $j$ of `G.transpose.toEuclideanLin r` equals $\langle g_j, r \rangle$. -/
theorem transpose_toEuclideanLin_apply_eq_inner_colEuclidean {m n : Type*} [Fintype m]
    [DecidableEq m] (G : _root_.Matrix m n ℝ) (r : _root_.EuclideanSpace ℝ m) (j : n) :
    (G.transpose.toEuclideanLin r) j = ⟪G.colEuclidean j, r⟫_ℝ := by
  simp [toLpLin_apply, mulVec, dotProduct, PiLp.inner_apply, mul_comm]

/-- The Euclidean linear map of $G^\top$ equals the Hilbert-space adjoint of `G.toEuclideanLin`. -/
theorem transpose_toEuclideanLin_eq_adjoint {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (G : _root_.Matrix m n ℝ) :
    G.transpose.toEuclideanLin = _root_.LinearMap.adjoint G.toEuclideanLin := by
  refine _root_.LinearMap.ext fun r ↦ ext_inner_left ℝ fun w ↦ ?_
  rw [_root_.LinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  simp only [toLpLin_apply, mulVec, dotProduct, transpose_apply, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Spectral norm upper bound: $\|G v\|_2 \le \sigma_0(G) \|v\|_2$. -/
theorem norm_toEuclideanLin_le_singularValues_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (G : _root_.Matrix m n ℝ) (v : _root_.EuclideanSpace ℝ n) :
    ‖G.toEuclideanLin v‖ ≤ (G.toEuclideanLin).singularValues 0 * ‖v‖ :=
  PaperLib.LinearMap.norm_apply_le_singularValues_zero_mul_norm G.toEuclideanLin v

/-- Every Euclidean column vector of $G$ has norm at most the top singular value $\sigma_0(G)$. -/
theorem norm_colEuclidean_le_singularValues_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (G : _root_.Matrix m n ℝ) (j : n) :
    ‖G.colEuclidean j‖ ≤ (G.toEuclideanLin).singularValues 0 := by
  have hcol : G.colEuclidean j = G.toEuclideanLin (_root_.EuclideanSpace.single j (1 : ℝ)) := by
    ext i; simp [toLpLin_apply, mulVec_single]
  rw [hcol]
  simpa using norm_toEuclideanLin_le_singularValues_zero G (_root_.EuclideanSpace.single j 1)

/-- Moore–Penrose pseudoinverse $G^+ \in \mathbb{R}^{n \times m}$ of
$G \in \mathbb{R}^{m \times n}$. -/
@[expose] noncomputable def moorePenroseInverse {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (G : _root_.Matrix m n ℝ) : _root_.Matrix n m ℝ :=
  _root_.Matrix.toEuclideanLin.symm (G.toEuclideanLin).moorePenroseInverse

/-- Definitional equality for `PaperLib.Matrix.moorePenroseInverse`. -/
lemma moorePenroseInverse_def {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (G : _root_.Matrix m n ℝ) :
    moorePenroseInverse G =
      _root_.Matrix.toEuclideanLin.symm (G.toEuclideanLin).moorePenroseInverse :=
  rfl

/-- The Euclidean linear map of `moorePenroseInverse G` equals the Moore–Penrose pseudoinverse of
`G.toEuclideanLin`. -/
theorem toEuclideanLin_moorePenroseInverse {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (G : _root_.Matrix m n ℝ) :
    (moorePenroseInverse G).toEuclideanLin = (G.toEuclideanLin).moorePenroseInverse :=
  _root_.Matrix.toEuclideanLin.apply_symm_apply _

end AdjointAndPseudoInverse

section SpectralContraction

/-- Smallest singular-value lower bound on $\mathbb{R}^n$:
$\sigma_{n - 1}(G) \|v\|_2 \le \|G v\|_2$. -/
theorem singularValues_sub_one_mul_le_norm_toEuclideanLin {m : Type*} [Fintype m] {n : ℕ}
    (G : _root_.Matrix m (Fin n) ℝ) (v : _root_.EuclideanSpace ℝ (Fin n)) :
    (G.toEuclideanLin).singularValues (n - 1) * ‖v‖ ≤ ‖G.toEuclideanLin v‖ := by
  refine (G.toEuclideanLin).singularValues_mul_norm_le_norm_apply ?_
  have hfin : finrank ℝ (_root_.EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [OrthonormalBasis.mem_spanIndices_iff]
  intro i hi
  have hi_lt : (i : ℕ) < n := by omega
  exact False.elim (hi (Nat.le_sub_one_of_lt hi_lt))

/-- Linear Gram-step contraction bound on $\mathbb{R}^n$: for every stepsize $\alpha \in \mathbb{R}$
and $v \in \mathbb{R}^n$,
$\|v - \alpha G^\top G v\|_2 \le
\max(|1 - \alpha \sigma_0(G)^2|, |1 - \alpha \sigma_{n - 1}(G)^2|) \|v\|_2$. -/
theorem norm_sub_smul_gram_le {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (G : _root_.Matrix m (Fin n) ℝ) (alpha : ℝ) (v : _root_.EuclideanSpace ℝ (Fin n)) :
    ‖v - alpha • G.transpose.toEuclideanLin (G.toEuclideanLin v)‖ ≤
      max |1 - alpha * ((G.toEuclideanLin).singularValues 0) ^ 2|
        |1 - alpha * ((G.toEuclideanLin).singularValues (n - 1)) ^ 2| * ‖v‖ := by
  set A := G.toEuclideanLin
  set e := A.rightSingularBasis
  set C := max |1 - alpha * (A.singularValues 0) ^ 2| |1 - alpha * (A.singularValues (n - 1)) ^ 2|
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  let M : _root_.EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _root_.EuclideanSpace ℝ (Fin n) :=
    _root_.LinearMap.id - alpha • (_root_.LinearMap.adjoint A ∘ₗ A)
  have hMv : v - alpha • G.transpose.toEuclideanLin (G.toEuclideanLin v) = M v := by
    rw [transpose_toEuclideanLin_eq_adjoint]; rfl
  rw [hMv, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg v)), mul_pow,
    ← e.repr.norm_map (M v), ← e.repr.norm_map v, _root_.EuclideanSpace.real_norm_sq_eq,
    _root_.EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have hfin : finrank ℝ (_root_.EuclideanSpace ℝ (Fin n)) = n := by simp
  have hMe : ∀ i : Fin (finrank ℝ (_root_.EuclideanSpace ℝ (Fin n))),
      (e.repr (M v)) i = (1 - alpha * (A.singularValues i) ^ 2) * (e.repr v) i := fun i ↦ by
    rw [e.repr_apply_apply, e.repr_apply_apply]
    have hself : M (e i) = (1 - alpha * (A.singularValues i) ^ 2) • e i := by
      change e i - alpha • (_root_.LinearMap.adjoint A ∘ₗ A) (e i) = _
      rw [A.adjoint_comp_self_rightSingularBasis i, RCLike.ofReal_real_eq_id, id_eq, smul_smul,
        sub_smul, one_smul]
    have hsymm : M.IsSymmetric :=
      _root_.LinearMap.IsSymmetric.id.sub (A.isSymmetric_adjoint_comp_self.smul (by simp))
    rw [← hsymm (e i) v, hself, real_inner_smul_left]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hMe i, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hi_lt : (i : ℕ) < n := by omega
  have hσ_low : (A.singularValues (n - 1)) ^ 2 ≤ (A.singularValues i) ^ 2 :=
    A.sq_singularValues_antitone (Nat.le_sub_one_of_lt hi_lt)
  have hσ_high : (A.singularValues i) ^ 2 ≤ (A.singularValues 0) ^ 2 :=
    A.sq_singularValues_antitone (Nat.zero_le _)
  have habs_le : |1 - alpha * (A.singularValues i) ^ 2| ≤ C := by
    rw [abs_le]
    have h0 := (le_abs_self _).trans (le_max_left
      |1 - alpha * (A.singularValues 0) ^ 2| |1 - alpha * (A.singularValues (n - 1)) ^ 2|)
    have h0' := (neg_le_abs _).trans (le_max_left
      |1 - alpha * (A.singularValues 0) ^ 2| |1 - alpha * (A.singularValues (n - 1)) ^ 2|)
    have hn1 := (le_abs_self _).trans (le_max_right
      |1 - alpha * (A.singularValues 0) ^ 2| |1 - alpha * (A.singularValues (n - 1)) ^ 2|)
    have hn1' := (neg_le_abs _).trans (le_max_right
      |1 - alpha * (A.singularValues 0) ^ 2| |1 - alpha * (A.singularValues (n - 1)) ^ 2|)
    rcases le_or_gt 0 alpha with hα | hα <;>
      exact ⟨by nlinarith [h0', hn1'], by nlinarith [h0, hn1]⟩
  rw [← sq_abs (1 - alpha * (A.singularValues i) ^ 2)]
  exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2

end SpectralContraction

end PaperLib.Matrix

end MatrixAPI

/-! ### 4. $\ell_0$-regularized least squares, IHT stationarity, and global-minimizer necessity -/

namespace PaperLib.Optimization

section ObjectivesAndExistence

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Weighted $\ell_0$-regularized least-squares objective
$\mathcal{J}_\Lambda(w) = \frac{1}{2}\|G w - b\|_2^2 + \frac{1}{2}\mathcal{P}_\Lambda(w)$. -/
@[expose] noncomputable def weightedL0LeastSquaresObj (G : _root_.Matrix m n ℝ)
    (b : _root_.EuclideanSpace ℝ m) (lam w : _root_.EuclideanSpace ℝ n) : ℝ :=
  (1 / 2 : ℝ) * ‖G.toEuclideanLin w - b‖ ^ 2 +
    (1 / 2 : ℝ) * PaperLib.EuclideanSpace.weightedL0Penalty lam w

/-- Definitional equality for `PaperLib.Optimization.weightedL0LeastSquaresObj`. -/
lemma weightedL0LeastSquaresObj_def (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m)
    (lam w : _root_.EuclideanSpace ℝ n) : weightedL0LeastSquaresObj G b lam w =
    (1 / 2 : ℝ) * ‖G.toEuclideanLin w - b‖ ^ 2 +
      (1 / 2 : ℝ) * PaperLib.EuclideanSpace.weightedL0Penalty lam w := rfl

/-- Uniform $\ell_0$-regularized least-squares objective
$\mathcal{J}_\lambda(w) = \frac{1}{2}\|G w - b\|_2^2 + \frac{1}{2}\lambda^2 \|w\|_0$. -/
@[expose] noncomputable def l0LeastSquaresObj (G : _root_.Matrix m n ℝ)
    (b : _root_.EuclideanSpace ℝ m) (lam : ℝ) (w : _root_.EuclideanSpace ℝ n) : ℝ :=
  (1 / 2 : ℝ) * ‖G.toEuclideanLin w - b‖ ^ 2 +
    (1 / 2 : ℝ) * lam ^ 2 * (_root_.EuclideanSpace.l0Norm w : ℝ)

/-- Definitional equality for `PaperLib.Optimization.l0LeastSquaresObj`. -/
lemma l0LeastSquaresObj_def (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m)
    (lam : ℝ) (w : _root_.EuclideanSpace ℝ n) : l0LeastSquaresObj G b lam w =
    (1 / 2 : ℝ) * ‖G.toEuclideanLin w - b‖ ^ 2 +
      (1 / 2 : ℝ) * lam ^ 2 * (_root_.EuclideanSpace.l0Norm w : ℝ) := rfl

/-- Constant-weight reduction of `weightedL0LeastSquaresObj` to `l0LeastSquaresObj`. -/
theorem l0LeastSquaresObj_eq_weightedL0LeastSquaresObj_const (G : _root_.Matrix m n ℝ)
    (b : _root_.EuclideanSpace ℝ m) (lam : ℝ) (w : _root_.EuclideanSpace ℝ n) :
    l0LeastSquaresObj G b lam w =
      weightedL0LeastSquaresObj G b (WithLp.toLp 2 fun _ : n ↦ lam) w := by
  rw [l0LeastSquaresObj_def, weightedL0LeastSquaresObj_def,
    PaperLib.EuclideanSpace.weightedL0Penalty_const]
  ring

/-- Unconditional existence of a global minimizer of
`PaperLib.Optimization.weightedL0LeastSquaresObj` via reduction to subset Moore–Penrose
candidates over the finite power set of `n`. -/
theorem exists_forall_weightedL0LeastSquaresObj_le (G : _root_.Matrix m n ℝ)
    (b : _root_.EuclideanSpace ℝ m) (lam : _root_.EuclideanSpace ℝ n) :
    ∃ wStar : _root_.EuclideanSpace ℝ n, ∀ w : _root_.EuclideanSpace ℝ n,
      weightedL0LeastSquaresObj G b lam wStar ≤ weightedL0LeastSquaresObj G b lam w := by
  let cand : Finset n → _root_.EuclideanSpace ℝ n := fun S ↦
    PaperLib.EuclideanSpace.extendSupport S
      (((PaperLib.Matrix.colSubmatrix G S).toEuclideanLin).moorePenroseInverse b)
  obtain ⟨SStar, _, hSStar⟩ := Finset.exists_min_image (Finset.univ : Finset n).powerset
    (fun S ↦ weightedL0LeastSquaresObj G b lam (cand S)) (Finset.univ : Finset n).powerset_nonempty
  refine ⟨cand SStar, fun w ↦ (hSStar (PaperLib.EuclideanSpace.vecSupport w)
    (Finset.mem_powerset.mpr (Finset.subset_univ _))).trans ?_⟩
  set S := PaperLib.EuclideanSpace.vecSupport w
  rw [weightedL0LeastSquaresObj_def, weightedL0LeastSquaresObj_def]
  have hfit : ‖G.toEuclideanLin (cand S) - b‖ ^ 2 ≤ ‖G.toEuclideanLin w - b‖ ^ 2 := by
    rw [← PaperLib.Matrix.toEuclideanLin_colSubmatrix_apply G S,
      PaperLib.Matrix.toEuclideanLin_apply_eq_colSubmatrix_vecSupport G w]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (PaperLib.LinearMap.norm_apply_moorePenroseInverse_sub_le
        (PaperLib.Matrix.colSubmatrix G S).toEuclideanLin b _)
  have hpen : PaperLib.EuclideanSpace.weightedL0Penalty lam (cand S) ≤
      PaperLib.EuclideanSpace.weightedL0Penalty lam w :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (PaperLib.EuclideanSpace.vecSupport_extendSupport_subset S _)
      fun i _ _ ↦ sq_nonneg (lam i)
  linarith

/-- Unconditional existence of a global minimizer of
`PaperLib.Optimization.l0LeastSquaresObj`. -/
theorem exists_forall_l0LeastSquaresObj_le (G : _root_.Matrix m n ℝ)
    (b : _root_.EuclideanSpace ℝ m) (lam : ℝ) :
    ∃ wStar : _root_.EuclideanSpace ℝ n, ∀ w : _root_.EuclideanSpace ℝ n,
      l0LeastSquaresObj G b lam wStar ≤ l0LeastSquaresObj G b lam w := by
  obtain ⟨wStar, hwStar⟩ := exists_forall_weightedL0LeastSquaresObj_le G b
    (WithLp.toLp 2 fun _ : n ↦ lam)
  exact ⟨wStar, fun w ↦ by
    simpa only [← l0LeastSquaresObj_eq_weightedL0LeastSquaresObj_const] using hwStar w⟩

/-- Support-wise least-squares optimality of $w$: $R_{\mathrm{supp}(w)}(w)$ minimizes
$z \mapsto \|G_{\mathrm{supp}(w)} z - b\|_2^2$ over $\mathbb{R}^{\mathrm{supp}(w)}$. -/
@[expose] def IsSupportLeastSquares (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m)
    (w : _root_.EuclideanSpace ℝ n) : Prop :=
  ∀ z : _root_.EuclideanSpace ℝ (PaperLib.EuclideanSpace.vecSupport w),
    ‖(PaperLib.Matrix.colSubmatrix G (PaperLib.EuclideanSpace.vecSupport w)).toEuclideanLin
        (PaperLib.EuclideanSpace.restrictSupport
          (PaperLib.EuclideanSpace.vecSupport w) w) - b‖ ^ 2 ≤
      ‖(PaperLib.Matrix.colSubmatrix G (PaperLib.EuclideanSpace.vecSupport w)).toEuclideanLin
          z - b‖ ^ 2

/-- Definitional equality for `PaperLib.Optimization.IsSupportLeastSquares`. -/
lemma isSupportLeastSquares_def (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m)
    (w : _root_.EuclideanSpace ℝ n) : IsSupportLeastSquares G b w =
    (∀ z : _root_.EuclideanSpace ℝ (PaperLib.EuclideanSpace.vecSupport w),
      ‖(PaperLib.Matrix.colSubmatrix G (PaperLib.EuclideanSpace.vecSupport w)).toEuclideanLin
          (PaperLib.EuclideanSpace.restrictSupport
            (PaperLib.EuclideanSpace.vecSupport w) w) - b‖ ^ 2 ≤
        ‖(PaperLib.Matrix.colSubmatrix G (PaperLib.EuclideanSpace.vecSupport w)).toEuclideanLin
            z - b‖ ^ 2) := rfl

/-- Unifying bridge between `PaperLib.Optimization.IsSupportLeastSquares` on `EuclideanSpace` and
`PaperLib.Matrix.IsSupportLeastSquares` on raw coordinate vectors over `vecSupport w`. -/
theorem isSupportLeastSquares_iff_matrix_isSupportLeastSquares
    (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m) (w : _root_.EuclideanSpace ℝ n) :
    IsSupportLeastSquares G b w ↔
      PaperLib.Matrix.IsSupportLeastSquares G b.ofLp
        (PaperLib.EuclideanSpace.vecSupport w) w.ofLp := by
  rw [PaperLib.Matrix.isSupportLeastSquares_iff_isLeastSquaresSol_submatrix,
    _root_.Matrix.isLeastSquaresSol_iff, isSupportLeastSquares_def]
  have hzero : ∀ j, j ∉ PaperLib.EuclideanSpace.vecSupport w → w.ofLp j = 0 := fun j hj ↦ by
    simpa [PaperLib.EuclideanSpace.mem_vecSupport_iff] using hj
  rw [and_iff_right hzero]
  exact forall_congr' fun z ↦ sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- Nikolova support formula: when $w$ is support-wise least-squares optimal and
$G_{\mathrm{supp}(w)}$ is injective, $R_{\mathrm{supp}(w)}(w) = G_{\mathrm{supp}(w)}^+ b$. -/
theorem restrictSupport_eq_moorePenroseInverse {G : _root_.Matrix m n ℝ}
    {b : _root_.EuclideanSpace ℝ m} {w : _root_.EuclideanSpace ℝ n}
    (hw : IsSupportLeastSquares G b w)
    (hinj : Function.Injective
      (PaperLib.Matrix.colSubmatrix G (PaperLib.EuclideanSpace.vecSupport w)).toEuclideanLin) :
    PaperLib.EuclideanSpace.restrictSupport (PaperLib.EuclideanSpace.vecSupport w) w =
      ((PaperLib.Matrix.colSubmatrix G
        (PaperLib.EuclideanSpace.vecSupport w)).toEuclideanLin).moorePenroseInverse b :=
  PaperLib.LinearMap.eq_moorePenroseInverse_of_forall_norm_sub_le_of_injective hinj fun z ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hw z)

/-- Strict data-fidelity increase on sub-supports: if $w$ is support-wise least-squares optimal,
$G_{\mathrm{supp}(w)}$ is injective, $\mathrm{supp}(u) \subseteq \mathrm{supp}(w)$, and $u \ne w$,
then $\|G w - b\|_2^2 < \|G u - b\|_2^2$. -/
theorem lt_norm_toEuclideanLin_sub_sq_of_vecSupport_subset {G : _root_.Matrix m n ℝ}
    {b : _root_.EuclideanSpace ℝ m} {w u : _root_.EuclideanSpace ℝ n}
    (hw : IsSupportLeastSquares G b w)
    (hinj : Function.Injective
      (PaperLib.Matrix.colSubmatrix G (PaperLib.EuclideanSpace.vecSupport w)).toEuclideanLin)
    (hsupp : PaperLib.EuclideanSpace.vecSupport u ⊆ PaperLib.EuclideanSpace.vecSupport w)
    (hne : u ≠ w) :
    ‖G.toEuclideanLin w - b‖ ^ 2 < ‖G.toEuclideanLin u - b‖ ^ 2 := by
  set S := PaperLib.EuclideanSpace.vecSupport w
  set A_S := (PaperLib.Matrix.colSubmatrix G S).toEuclideanLin
  set w_S := PaperLib.EuclideanSpace.restrictSupport S w
  set u_S := PaperLib.EuclideanSpace.restrictSupport S u
  have hadj : _root_.LinearMap.adjoint A_S (A_S w_S - b) = 0 :=
    (PaperLib.LinearMap.forall_norm_sq_sub_le_iff_adjoint_sub_eq_zero A_S w_S b).mp hw
  have horth : ⟪A_S (u_S - w_S), A_S w_S - b⟫_ℝ = 0 := by
    rw [← _root_.LinearMap.adjoint_inner_right, hadj, inner_zero_right]
  have huw_ne : u_S ≠ w_S := fun heq ↦ hne <| by
    have hext := congrArg (PaperLib.EuclideanSpace.extendSupport S) heq
    rwa [PaperLib.EuclideanSpace.extendSupport_restrictSupport_of_subset hsupp,
      PaperLib.EuclideanSpace.extendSupport_restrictSupport_vecSupport w] at hext
  have hpos : 0 < ‖A_S (u_S - w_S)‖ ^ 2 := sq_pos_of_pos <| norm_pos_iff.mpr fun h0 ↦
    huw_ne (sub_eq_zero.mp (hinj (h0.trans (map_zero A_S).symm)))
  rw [PaperLib.Matrix.toEuclideanLin_apply_eq_colSubmatrix_vecSupport G w,
    PaperLib.Matrix.toEuclideanLin_apply_eq_colSubmatrix G hsupp,
    show A_S u_S - b = A_S (u_S - w_S) + (A_S w_S - b) by rw [map_sub]; abel,
    norm_add_sq_real, horth]
  linarith

/-- Nikolova equal-support objective uniqueness: if $w$ is support-wise least-squares optimal,
$G_{\mathrm{supp}(w)}$ is injective, $\mathrm{supp}(u) = \mathrm{supp}(w)$, and $u \ne w$, then
$\mathcal{J}_\lambda(w) < \mathcal{J}_\lambda(u)$. -/
theorem lt_l0LeastSquaresObj_of_vecSupport_eq {G : _root_.Matrix m n ℝ}
    {b : _root_.EuclideanSpace ℝ m} (lam : ℝ) {w u : _root_.EuclideanSpace ℝ n}
    (hw : IsSupportLeastSquares G b w)
    (hinj : Function.Injective
      (PaperLib.Matrix.colSubmatrix G (PaperLib.EuclideanSpace.vecSupport w)).toEuclideanLin)
    (hsupp : PaperLib.EuclideanSpace.vecSupport u = PaperLib.EuclideanSpace.vecSupport w)
    (hne : u ≠ w) :
    l0LeastSquaresObj G b lam w < l0LeastSquaresObj G b lam u := by
  have hlt := lt_norm_toEuclideanLin_sub_sq_of_vecSupport_subset hw hinj hsupp.le hne
  have hl0 : _root_.EuclideanSpace.l0Norm u = _root_.EuclideanSpace.l0Norm w := by
    rw [← PaperLib.EuclideanSpace.card_vecSupport_eq_l0Norm,
      ← PaperLib.EuclideanSpace.card_vecSupport_eq_l0Norm, hsupp]
  rw [l0LeastSquaresObj_def, l0LeastSquaresObj_def, hl0]; linarith

private lemma eventually_vecSupport_subset_and_fit_gt (G : _root_.Matrix m n ℝ)
    (b : _root_.EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 < lam) (w : _root_.EuclideanSpace ℝ n) :
    ∀ᶠ u : _root_.EuclideanSpace ℝ n in 𝓝 w,
      PaperLib.EuclideanSpace.vecSupport w ⊆ PaperLib.EuclideanSpace.vecSupport u ∧
        (1 / 2 : ℝ) * ‖G.toEuclideanLin w - b‖ ^ 2 - (1 / 4 : ℝ) * lam ^ 2 <
          (1 / 2 : ℝ) * ‖G.toEuclideanLin u - b‖ ^ 2 := by
  have hsupp_ev : ∀ᶠ u : _root_.EuclideanSpace ℝ n in 𝓝 w,
      ∀ i ∈ PaperLib.EuclideanSpace.vecSupport w, u i ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact (PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i).continuousAt.eventually_ne
      (PaperLib.EuclideanSpace.mem_vecSupport_iff.mp hi)
  let f : _root_.EuclideanSpace ℝ n → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖G.toEuclideanLin u - b‖ ^ 2
  have hf_cont : Continuous f := by
    have hlin : Continuous G.toEuclideanLin := G.toEuclideanLin.continuous_of_finiteDimensional
    fun_prop
  have hlt_self : f w - (1 / 4 : ℝ) * lam ^ 2 < f w := by
    have : 0 < lam ^ 2 := sq_pos_of_pos hlam
    linarith
  have hfit_ev : ∀ᶠ u : _root_.EuclideanSpace ℝ n in 𝓝 w, f w - (1 / 4 : ℝ) * lam ^ 2 < f u :=
    hf_cont.continuousAt.preimage_mem_nhds
      ((isOpen_lt continuous_const continuous_id).mem_nhds hlt_self)
  filter_upwards [hsupp_ev, hfit_ev] with u hu1 hu2
  exact ⟨fun i hi ↦ PaperLib.EuclideanSpace.mem_vecSupport_iff.mpr (hu1 i hi), hu2⟩

private lemma l0LeastSquaresObj_lt_of_vecSupport_ssubset {G : _root_.Matrix m n ℝ}
    {b : _root_.EuclideanSpace ℝ m} {lam : ℝ} {w u : _root_.EuclideanSpace ℝ n}
    (hssub : PaperLib.EuclideanSpace.vecSupport w ⊂ PaperLib.EuclideanSpace.vecSupport u)
    (hfit : (1 / 2 : ℝ) * ‖G.toEuclideanLin w - b‖ ^ 2 - (1 / 4 : ℝ) * lam ^ 2 <
      (1 / 2 : ℝ) * ‖G.toEuclideanLin u - b‖ ^ 2) :
    l0LeastSquaresObj G b lam w < l0LeastSquaresObj G b lam u := by
  have hcast : (_root_.EuclideanSpace.l0Norm w : ℝ) + 1 ≤
      (_root_.EuclideanSpace.l0Norm u : ℝ) := by
    exact_mod_cast (by
      rw [← PaperLib.EuclideanSpace.card_vecSupport_eq_l0Norm,
        ← PaperLib.EuclideanSpace.card_vecSupport_eq_l0Norm]
      exact Finset.card_lt_card hssub :
        _root_.EuclideanSpace.l0Norm w + 1 ≤ _root_.EuclideanSpace.l0Norm u)
  rw [l0LeastSquaresObj_def, l0LeastSquaresObj_def]; nlinarith [sq_nonneg lam]

/-- Every support-wise least-squares point is a local minimizer of `l0LeastSquaresObj` whenever
$0 < \lambda$. -/
theorem IsSupportLeastSquares.isLocalMin_l0LeastSquaresObj {G : _root_.Matrix m n ℝ}
    {b : _root_.EuclideanSpace ℝ m} {lam : ℝ} (hlam : 0 < lam) {w : _root_.EuclideanSpace ℝ n}
    (hw : IsSupportLeastSquares G b w) : IsLocalMin (l0LeastSquaresObj G b lam) w := by
  filter_upwards [eventually_vecSupport_subset_and_fit_gt G b hlam w] with u ⟨hsub, hfit⟩
  by_cases heq : PaperLib.EuclideanSpace.vecSupport u = PaperLib.EuclideanSpace.vecSupport w
  · have hl0 : _root_.EuclideanSpace.l0Norm u = _root_.EuclideanSpace.l0Norm w := by
      rw [← PaperLib.EuclideanSpace.card_vecSupport_eq_l0Norm,
        ← PaperLib.EuclideanSpace.card_vecSupport_eq_l0Norm, heq]
    have hle := hw
      (PaperLib.EuclideanSpace.restrictSupport (PaperLib.EuclideanSpace.vecSupport w) u)
    rw [← PaperLib.Matrix.toEuclideanLin_apply_eq_colSubmatrix_vecSupport G w,
      ← PaperLib.Matrix.toEuclideanLin_apply_eq_colSubmatrix G heq.le] at hle
    rw [l0LeastSquaresObj_def, l0LeastSquaresObj_def, hl0]; linarith
  · exact (l0LeastSquaresObj_lt_of_vecSupport_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm heq⟩) hfit).le

/-- Nikolova strict local optimality: if $0 < \lambda$, $w$ is support-wise least-squares optimal,
and $G_{\mathrm{supp}(w)}$ is injective, then $w$ is a strict local minimizer of
`l0LeastSquaresObj` on a punctured neighborhood `𝓝[≠] w`. -/
theorem IsSupportLeastSquares.isStrictLocalMin_l0LeastSquaresObj {G : _root_.Matrix m n ℝ}
    {b : _root_.EuclideanSpace ℝ m} {lam : ℝ} (hlam : 0 < lam) {w : _root_.EuclideanSpace ℝ n}
    (hw : IsSupportLeastSquares G b w)
    (hinj : Function.Injective
      (PaperLib.Matrix.colSubmatrix G (PaperLib.EuclideanSpace.vecSupport w)).toEuclideanLin) :
    IsLocalMin (l0LeastSquaresObj G b lam) w ∧
      ∀ᶠ u in 𝓝[≠] w, l0LeastSquaresObj G b lam w < l0LeastSquaresObj G b lam u := by
  refine ⟨hw.isLocalMin_l0LeastSquaresObj hlam, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [eventually_vecSupport_subset_and_fit_gt G b hlam w] with u ⟨hsub, hfit⟩ hne
  by_cases heq : PaperLib.EuclideanSpace.vecSupport u = PaperLib.EuclideanSpace.vecSupport w
  · exact lt_l0LeastSquaresObj_of_vecSupport_eq lam hw hinj heq hne
  · exact l0LeastSquaresObj_lt_of_vecSupport_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm heq⟩) hfit

/-- Every global minimizer of `l0LeastSquaresObj` is support-wise least-squares optimal. -/
theorem isSupportLeastSquares_of_forall_l0LeastSquaresObj_le {G : _root_.Matrix m n ℝ}
    {b : _root_.EuclideanSpace ℝ m} {lam : ℝ} {w : _root_.EuclideanSpace ℝ n}
    (hmin : ∀ u : _root_.EuclideanSpace ℝ n,
      l0LeastSquaresObj G b lam w ≤ l0LeastSquaresObj G b lam u) :
    IsSupportLeastSquares G b w := by
  intro z
  let u := PaperLib.EuclideanSpace.extendSupport (PaperLib.EuclideanSpace.vecSupport w) z
  have hu_le := hmin u
  rw [l0LeastSquaresObj_def, l0LeastSquaresObj_def,
    PaperLib.Matrix.toEuclideanLin_apply_eq_colSubmatrix_vecSupport G w,
    ← PaperLib.Matrix.toEuclideanLin_colSubmatrix_apply G
      (PaperLib.EuclideanSpace.vecSupport w) z] at hu_le
  have hl0 : (_root_.EuclideanSpace.l0Norm u : ℝ) ≤ (_root_.EuclideanSpace.l0Norm w : ℝ) := by
    exact_mod_cast (PaperLib.EuclideanSpace.l0Norm_extendSupport_le _ z).trans_eq
      (PaperLib.EuclideanSpace.card_vecSupport_eq_l0Norm w)
  nlinarith [sq_nonneg lam]

end ObjectivesAndExistence

section IhtAndGlobalNecessity

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Forward gradient step $\mathcal{G}_\alpha(w) = w - \alpha G^\top(G w - b)$. -/
@[expose] noncomputable def ihtGradStep (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m)
    (alpha : ℝ) (w : _root_.EuclideanSpace ℝ n) : _root_.EuclideanSpace ℝ n :=
  w - alpha • G.transpose.toEuclideanLin (G.toEuclideanLin w - b)

/-- Definitional equality for `PaperLib.Optimization.ihtGradStep`. -/
lemma ihtGradStep_def (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m) (alpha : ℝ)
    (w : _root_.EuclideanSpace ℝ n) :
    ihtGradStep G b alpha w = w - alpha • G.transpose.toEuclideanLin (G.toEuclideanLin w - b) := rfl

/-- Coordinate evaluation of `PaperLib.Optimization.ihtGradStep`. -/
@[simp, grind =] lemma ihtGradStep_apply (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m)
    (alpha : ℝ) (w : _root_.EuclideanSpace ℝ n) (i : n) : (ihtGradStep G b alpha w) i =
    w i - alpha * G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i := rfl

/-- Iterative hard-thresholding (IHT) operator
$\mathcal{T}_{\alpha, \tau}(w) = \mathcal{H}_\tau(w - \alpha G^\top(G w - b))$. -/
@[expose] noncomputable def ihtStep (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m)
    (alpha tau : ℝ) (w : _root_.EuclideanSpace ℝ n) : _root_.EuclideanSpace ℝ n :=
  PaperLib.EuclideanSpace.uniformHardThreshold tau (ihtGradStep G b alpha w)

/-- Definitional equality for `PaperLib.Optimization.ihtStep`. -/
lemma ihtStep_def (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m) (alpha tau : ℝ)
    (w : _root_.EuclideanSpace ℝ n) :
    ihtStep G b alpha tau w =
      PaperLib.EuclideanSpace.uniformHardThreshold tau (ihtGradStep G b alpha w) :=
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.ihtStep`. -/
@[simp, grind =] lemma ihtStep_apply (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m)
    (alpha tau : ℝ) (w : _root_.EuclideanSpace ℝ n) (i : n) : (ihtStep G b alpha tau w) i =
    PaperLib.Real.closedHardThreshold tau
      (w i - alpha * G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i) :=
  rfl

/-- Equivalence between support-wise least-squares optimality and vanishing of the gradient
$G^\top(G w - b)$ on `vecSupport w`. -/
theorem isSupportLeastSquares_iff_grad_eq_zero_on_support (G : _root_.Matrix m n ℝ)
    (b : _root_.EuclideanSpace ℝ m) (w : _root_.EuclideanSpace ℝ n) :
    IsSupportLeastSquares G b w ↔
      ∀ i ∈ PaperLib.EuclideanSpace.vecSupport w,
        G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i = 0 := by
  set S := PaperLib.EuclideanSpace.vecSupport w
  rw [isSupportLeastSquares_def, PaperLib.LinearMap.forall_norm_sq_sub_le_iff_adjoint_sub_eq_zero,
    ← PaperLib.Matrix.transpose_toEuclideanLin_eq_adjoint,
    ← PaperLib.Matrix.toEuclideanLin_apply_eq_colSubmatrix_vecSupport G w, PiLp.ext_iff]
  have hcol_eq : ∀ i (hi : i ∈ S),
      (PaperLib.Matrix.colSubmatrix G S).colEuclidean ⟨i, hi⟩ = G.colEuclidean i :=
    fun _ _ ↦ rfl
  constructor
  · intro h i hi
    have hj := h ⟨i, hi⟩
    rw [PiLp.zero_apply, PaperLib.Matrix.transpose_toEuclideanLin_apply_eq_inner_colEuclidean,
      hcol_eq i hi] at hj
    rwa [PaperLib.Matrix.transpose_toEuclideanLin_apply_eq_inner_colEuclidean]
  · intro h ⟨i, hi⟩
    rw [PiLp.zero_apply, PaperLib.Matrix.transpose_toEuclideanLin_apply_eq_inner_colEuclidean,
      hcol_eq i hi, ← PaperLib.Matrix.transpose_toEuclideanLin_apply_eq_inner_colEuclidean]
    exact h i hi

/-- First-order and threshold IHT stationarity of $w$ at parameter $\lambda$. -/
@[expose] def IsIhtStationary (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m) (lam : ℝ)
    (w : _root_.EuclideanSpace ℝ n) : Prop :=
  IsSupportLeastSquares G b w ∧
    (∀ i, i ∉ PaperLib.EuclideanSpace.vecSupport w →
      |G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i| < lam) ∧
    (∀ i ∈ PaperLib.EuclideanSpace.vecSupport w, lam ≤ |w i|)

/-- Definitional equality for `PaperLib.Optimization.IsIhtStationary`. -/
lemma isIhtStationary_def (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m) (lam : ℝ)
    (w : _root_.EuclideanSpace ℝ n) : IsIhtStationary G b lam w =
    (IsSupportLeastSquares G b w ∧
      (∀ i, i ∉ PaperLib.EuclideanSpace.vecSupport w →
        |G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i| < lam) ∧
      (∀ i ∈ PaperLib.EuclideanSpace.vecSupport w, lam ≤ |w i|)) := rfl

/-- Unfolding equivalence for `PaperLib.Optimization.IsIhtStationary`. -/
@[grind =] lemma isIhtStationary_iff (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m)
    (lam : ℝ) (w : _root_.EuclideanSpace ℝ n) :
    IsIhtStationary G b lam w ↔
      IsSupportLeastSquares G b w ∧
        (∀ i, i ∉ PaperLib.EuclideanSpace.vecSupport w →
          |G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i| < lam) ∧
        (∀ i ∈ PaperLib.EuclideanSpace.vecSupport w, lam ≤ |w i|) := Iff.rfl

/-- General stepsize fixed-point characterization of `PaperLib.Optimization.ihtStep`
($0 < \alpha, \lambda$). -/
theorem ihtStep_eq_self_iff (G : _root_.Matrix m n ℝ) (b : _root_.EuclideanSpace ℝ m)
    {alpha lam : ℝ} (halpha : 0 < alpha) (hlam : 0 < lam) (w : _root_.EuclideanSpace ℝ n) :
    ihtStep G b alpha lam w = w ↔
      IsSupportLeastSquares G b w ∧
        (∀ i, i ∉ PaperLib.EuclideanSpace.vecSupport w →
          |G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i| < lam / alpha) ∧
        (∀ i ∈ PaperLib.EuclideanSpace.vecSupport w, lam ≤ |w i|) := by
  rw [PiLp.ext_iff, isSupportLeastSquares_iff_grad_eq_zero_on_support]
  set g := G.transpose.toEuclideanLin (G.toEuclideanLin w - b)
  constructor
  · intro hfp; refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi' := hfp i; rw [ihtStep_apply] at hi'
      have hw0 : w i ≠ 0 := PaperLib.EuclideanSpace.mem_vecSupport_iff.mp hi
      have hle : lam ≤ |w i - alpha * g i| :=
        (PaperLib.Real.closedHardThreshold_ne_zero_iff hlam).mp (hi'.symm ▸ hw0)
      rw [PaperLib.Real.closedHardThreshold_of_le hle] at hi'
      exact (mul_eq_zero.mp (by linarith)).resolve_left halpha.ne'
    · have hi' := hfp i
      have hw0 : w i = 0 := by simpa [PaperLib.EuclideanSpace.mem_vecSupport_iff] using hi
      rw [ihtStep_apply, hw0, zero_sub] at hi'
      have hlt : |-(alpha * g i)| < lam :=
        (PaperLib.Real.closedHardThreshold_eq_zero_iff hlam).mp hi'
      rw [abs_neg, abs_mul, abs_of_pos halpha] at hlt
      exact (lt_div_iff₀ halpha).mpr (by linarith)
    · have hi' := hfp i; rw [ihtStep_apply] at hi'
      have hw0 : w i ≠ 0 := PaperLib.EuclideanSpace.mem_vecSupport_iff.mp hi
      have hle : lam ≤ |w i - alpha * g i| :=
        (PaperLib.Real.closedHardThreshold_ne_zero_iff hlam).mp (hi'.symm ▸ hw0)
      rw [PaperLib.Real.closedHardThreshold_of_le hle] at hi'; rwa [hi'] at hle
  · rintro ⟨hon, hoff, hmag⟩ i; rw [ihtStep_apply]
    by_cases hi : i ∈ PaperLib.EuclideanSpace.vecSupport w
    · rw [hon i hi, mul_zero, sub_zero, PaperLib.Real.closedHardThreshold_of_le (hmag i hi)]
    · have hw0 : w i = 0 := by simpa [PaperLib.EuclideanSpace.mem_vecSupport_iff] using hi
      have hlt : |0 - alpha * g i| < lam := by
        rw [zero_sub, abs_neg, abs_mul, abs_of_pos halpha]
        linarith [(lt_div_iff₀ halpha).mp (hoff i hi)]
      rw [hw0, PaperLib.Real.closedHardThreshold_of_lt hlt]

/-- Unit-stepsize IHT fixed-point equivalence ($0 < \lambda$). -/
theorem ihtStep_one_eq_self_iff_isIhtStationary (G : _root_.Matrix m n ℝ)
    (b : _root_.EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 < lam) (w : _root_.EuclideanSpace ℝ n) :
    ihtStep G b 1 lam w = w ↔ IsIhtStationary G b lam w := by
  simpa only [div_one, isIhtStationary_iff] using ihtStep_eq_self_iff G b zero_lt_one hlam w

/-- Every IHT-stationary point ($0 < \lambda$) is a local minimizer of `l0LeastSquaresObj`. -/
theorem IsIhtStationary.isLocalMin_l0LeastSquaresObj {G : _root_.Matrix m n ℝ}
    {b : _root_.EuclideanSpace ℝ m} {lam : ℝ} (hlam : 0 < lam) {w : _root_.EuclideanSpace ℝ n}
    (hw : IsIhtStationary G b lam w) : IsLocalMin (l0LeastSquaresObj G b lam) w :=
  hw.1.isLocalMin_l0LeastSquaresObj hlam

private lemma l0LeastSquaresObj_add_single_notMem (G : _root_.Matrix m n ℝ)
    (b : _root_.EuclideanSpace ℝ m) (lam : ℝ) {w : _root_.EuclideanSpace ℝ n} {i : n}
    (hi : i ∉ PaperLib.EuclideanSpace.vecSupport w) {t : ℝ} (ht : t ≠ 0) :
    l0LeastSquaresObj G b lam (w + t • _root_.EuclideanSpace.single i (1 : ℝ)) =
      l0LeastSquaresObj G b lam w +
        t * G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i +
        (1 / 2 : ℝ) * t ^ 2 * ‖G.colEuclidean i‖ ^ 2 + (1 / 2 : ℝ) * lam ^ 2 := by
  have hw0 : w i = 0 := by simpa [PaperLib.EuclideanSpace.mem_vecSupport_iff] using hi
  have hsupp :
      PaperLib.EuclideanSpace.vecSupport (w + t • _root_.EuclideanSpace.single i (1 : ℝ)) =
        insert i (PaperLib.EuclideanSpace.vecSupport w) := by
    ext j
    rw [PaperLib.EuclideanSpace.mem_vecSupport_iff, Finset.mem_insert,
      PaperLib.EuclideanSpace.mem_vecSupport_iff]
    by_cases hji : j = i
    · subst hji; simp [hw0, ht]
    · simp [hji]
  have hl0 : _root_.EuclideanSpace.l0Norm (w + t • _root_.EuclideanSpace.single i (1 : ℝ)) =
      _root_.EuclideanSpace.l0Norm w + 1 := by
    rw [← PaperLib.EuclideanSpace.card_vecSupport_eq_l0Norm,
      ← PaperLib.EuclideanSpace.card_vecSupport_eq_l0Norm, hsupp, Finset.card_insert_of_notMem hi]
  have hcol : G.toEuclideanLin (_root_.EuclideanSpace.single i (1 : ℝ)) = G.colEuclidean i := by
    ext k; simp [_root_.Matrix.toLpLin_apply, _root_.Matrix.mulVec_single]
  have hres : G.toEuclideanLin (w + t • _root_.EuclideanSpace.single i (1 : ℝ)) - b =
      (G.toEuclideanLin w - b) + t • G.colEuclidean i := by rw [map_add, map_smul, hcol]; abel
  rw [l0LeastSquaresObj_def, l0LeastSquaresObj_def, hl0, Nat.cast_add, Nat.cast_one, hres,
    norm_add_sq_real, real_inner_smul_right, real_inner_comm,
    ← PaperLib.Matrix.transpose_toEuclideanLin_apply_eq_inner_colEuclidean, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]; ring

private lemma l0LeastSquaresObj_add_opt_single_notMem (G : _root_.Matrix m n ℝ)
    (b : _root_.EuclideanSpace ℝ m) (lam : ℝ) {w : _root_.EuclideanSpace ℝ n} {i : n}
    (hi : i ∉ PaperLib.EuclideanSpace.vecSupport w)
    (hγ : G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i ≠ 0) :
    let t := -(G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i) / ‖G.colEuclidean i‖ ^ 2
    w + t • _root_.EuclideanSpace.single i (1 : ℝ) ≠ w ∧
      l0LeastSquaresObj G b lam (w + t • _root_.EuclideanSpace.single i (1 : ℝ)) =
        l0LeastSquaresObj G b lam w -
          (1 / 2 : ℝ) * ((G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i) ^ 2 /
            ‖G.colEuclidean i‖ ^ 2) + (1 / 2 : ℝ) * lam ^ 2 ∧
      0 < ‖G.colEuclidean i‖ ^ 2 := by
  set γ := G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i
  have hcol_ne : G.colEuclidean i ≠ 0 := fun h0 ↦ hγ <| by
    change (G.transpose.toEuclideanLin (G.toEuclideanLin w - b)) i = 0
    rw [PaperLib.Matrix.transpose_toEuclideanLin_apply_eq_inner_colEuclidean, h0, inner_zero_left]
  have hc_pos : 0 < ‖G.colEuclidean i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hcol_ne)
  set t : ℝ := -γ / ‖G.colEuclidean i‖ ^ 2
  have ht_ne : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hγ) hc_pos.ne'
  refine ⟨fun heq ↦ ?_, ?_, hc_pos⟩
  · have hci := congrArg (fun v : _root_.EuclideanSpace ℝ n ↦ v i) heq; simp [ht_ne] at hci
  · rw [l0LeastSquaresObj_add_single_notMem G b lam hi ht_ne]
    have hquad : t * γ + (1 / 2 : ℝ) * t ^ 2 * ‖G.colEuclidean i‖ ^ 2 =
        -(1 / 2 : ℝ) * (γ ^ 2 / ‖G.colEuclidean i‖ ^ 2) := by
      dsimp [t]; field_simp [hc_pos.ne']; ring
    dsimp only [γ]; linarith

/-- Off-support gradient bound for global minimizers: if $0 \le \lambda$ and $w$ minimizes
`l0LeastSquaresObj G b lam`, then $|(G^\top(G w - b))_i| \le \lambda \|g_i\|_2$ for
$i \notin \mathrm{supp}(w)$. -/
theorem abs_grad_le_mul_norm_colEuclidean_of_forall_l0LeastSquaresObj_le
    {G : _root_.Matrix m n ℝ} {b : _root_.EuclideanSpace ℝ m} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : _root_.EuclideanSpace ℝ n}
    (hmin : ∀ u : _root_.EuclideanSpace ℝ n,
      l0LeastSquaresObj G b lam w ≤ l0LeastSquaresObj G b lam u)
    {i : n} (hi : i ∉ PaperLib.EuclideanSpace.vecSupport w) :
    |G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i| ≤ lam * ‖G.colEuclidean i‖ := by
  set γ := G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i
  by_cases hγ : γ = 0
  · rw [hγ, abs_zero]; exact mul_nonneg hlam (norm_nonneg _)
  · obtain ⟨_, heq, hc_pos⟩ := l0LeastSquaresObj_add_opt_single_notMem G b lam hi hγ
    have hineq := (hmin _).trans_eq heq
    have hdiv : γ ^ 2 / ‖G.colEuclidean i‖ ^ 2 ≤ lam ^ 2 := by linarith
    have hsq : |γ| ^ 2 ≤ (lam * ‖G.colEuclidean i‖) ^ 2 := by
      rw [sq_abs]; have := (div_le_iff₀ hc_pos).mp hdiv
      linarith [show lam ^ 2 * ‖G.colEuclidean i‖ ^ 2 = (lam * ‖G.colEuclidean i‖) ^ 2 by ring]
    exact (sq_le_sq₀ (abs_nonneg γ) (mul_nonneg hlam (norm_nonneg _))).mp hsq

omit [DecidableEq m] in
/-- Active-support coordinate lower bound for global minimizers: if $0 \le \lambda$ and $w$
minimizes `l0LeastSquaresObj G b lam`, then $\lambda \le \|g_i\|_2 |w_i|$ for
$i \in \mathrm{supp}(w)$. -/
theorem le_norm_colEuclidean_mul_abs_of_forall_l0LeastSquaresObj_le {G : _root_.Matrix m n ℝ}
    {b : _root_.EuclideanSpace ℝ m} {lam : ℝ} (hlam : 0 ≤ lam) {w : _root_.EuclideanSpace ℝ n}
    (hmin : ∀ u : _root_.EuclideanSpace ℝ n,
      l0LeastSquaresObj G b lam w ≤ l0LeastSquaresObj G b lam u)
    {i : n} (hi : i ∈ PaperLib.EuclideanSpace.vecSupport w) :
    lam ≤ ‖G.colEuclidean i‖ * |w i| := by
  classical
  have hw_ls := isSupportLeastSquares_of_forall_l0LeastSquaresObj_le hmin
  have hgrad0 : G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i = 0 :=
    (isSupportLeastSquares_iff_grad_eq_zero_on_support G b w).mp hw_ls i hi
  let u : _root_.EuclideanSpace ℝ n := w - (w i) • _root_.EuclideanSpace.single i (1 : ℝ)
  have hui : u i = 0 := by simp [u]
  have hsupp_eq : PaperLib.EuclideanSpace.vecSupport w =
      insert i (PaperLib.EuclideanSpace.vecSupport u) := by
    ext j
    rw [Finset.mem_insert, PaperLib.EuclideanSpace.mem_vecSupport_iff,
      PaperLib.EuclideanSpace.mem_vecSupport_iff]
    by_cases hji : j = i
    · subst hji
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ PaperLib.EuclideanSpace.mem_vecSupport_iff.mp hi⟩
    · simp [u, hji]
  have hi_not_u : i ∉ PaperLib.EuclideanSpace.vecSupport u := by
    rw [PaperLib.EuclideanSpace.mem_vecSupport_iff, hui]; exact not_not.mpr rfl
  have hl0 : _root_.EuclideanSpace.l0Norm w = _root_.EuclideanSpace.l0Norm u + 1 := by
    rw [← PaperLib.EuclideanSpace.card_vecSupport_eq_l0Norm,
      ← PaperLib.EuclideanSpace.card_vecSupport_eq_l0Norm, hsupp_eq,
      Finset.card_insert_of_notMem hi_not_u]
  have hcol : G.toEuclideanLin (_root_.EuclideanSpace.single i (1 : ℝ)) = G.colEuclidean i := by
    ext k; simp [_root_.Matrix.toLpLin_apply, _root_.Matrix.mulVec_single]
  have horth : ⟪G.toEuclideanLin w - b, G.colEuclidean i⟫_ℝ = 0 := by
    rw [real_inner_comm,
      ← PaperLib.Matrix.transpose_toEuclideanLin_apply_eq_inner_colEuclidean, hgrad0]
  have hres_norm : ‖G.toEuclideanLin u - b‖ ^ 2 =
      ‖G.toEuclideanLin w - b‖ ^ 2 + |w i| ^ 2 * ‖G.colEuclidean i‖ ^ 2 := by
    have hres : G.toEuclideanLin u - b = (G.toEuclideanLin w - b) - (w i) • G.colEuclidean i := by
      dsimp [u]; rw [map_sub, map_smul, hcol]; abel
    rw [hres, norm_sub_sq_real, real_inner_smul_right, horth, norm_smul, Real.norm_eq_abs, mul_pow]
    ring
  have hineq := hmin u
  rw [l0LeastSquaresObj_def, l0LeastSquaresObj_def, hl0, Nat.cast_add, Nat.cast_one,
    hres_norm] at hineq
  have hsq : lam ^ 2 ≤ (‖G.colEuclidean i‖ * |w i|) ^ 2 := by
    have : lam ^ 2 ≤ |w i| ^ 2 * ‖G.colEuclidean i‖ ^ 2 := by linarith
    linarith [show |w i| ^ 2 * ‖G.colEuclidean i‖ ^ 2 = (‖G.colEuclidean i‖ * |w i|) ^ 2 by ring]
  exact (sq_le_sq₀ hlam (mul_nonneg (norm_nonneg _) (abs_nonneg _))).mp hsq

/-- Euclidean gradient norm bound for global minimizers: for $0 \le \lambda$,
$\|G^\top(G w - b)\|_2 \le \lambda \sigma_0(G) \sqrt{|n| - |\mathrm{supp}(w)|}$. -/
theorem norm_grad_le_of_forall_l0LeastSquaresObj_le {G : _root_.Matrix m n ℝ}
    {b : _root_.EuclideanSpace ℝ m} {lam : ℝ} (hlam : 0 ≤ lam) {w : _root_.EuclideanSpace ℝ n}
    (hmin : ∀ u : _root_.EuclideanSpace ℝ n,
      l0LeastSquaresObj G b lam w ≤ l0LeastSquaresObj G b lam u) :
    ‖G.transpose.toEuclideanLin (G.toEuclideanLin w - b)‖ ≤
      lam * (G.toEuclideanLin).singularValues 0 *
        Real.sqrt ((Fintype.card n - (PaperLib.EuclideanSpace.vecSupport w).card : ℕ) : ℝ) := by
  set S := PaperLib.EuclideanSpace.vecSupport w
  set g := G.transpose.toEuclideanLin (G.toEuclideanLin w - b)
  set C := lam * (G.toEuclideanLin).singularValues 0
  have hC_nn : 0 ≤ C := mul_nonneg hlam ((G.toEuclideanLin).singularValues_nonneg 0)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn (Real.sqrt_nonneg _)),
    _root_.EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsplit := (Finset.sum_add_sum_compl S (fun i : n ↦ (g i) ^ 2)).symm
  have hS0 : ∑ i ∈ S, (g i) ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have h0 := (isSupportLeastSquares_iff_grad_eq_zero_on_support G b w).mp
      (isSupportLeastSquares_of_forall_l0LeastSquaresObj_le hmin) i hi
    rw [h0, zero_pow two_ne_zero]
  rw [hsplit, hS0, zero_add]
  calc ∑ i ∈ Sᶜ, (g i) ^ 2
      ≤ ∑ _i ∈ Sᶜ, C ^ 2 := Finset.sum_le_sum fun i hi ↦ by
        rw [Finset.mem_compl] at hi
        have h1 := abs_grad_le_mul_norm_colEuclidean_of_forall_l0LeastSquaresObj_le hlam hmin hi
        have h2 := mul_le_mul_of_nonneg_left
          (PaperLib.Matrix.norm_colEuclidean_le_singularValues_zero G i) hlam
        rw [← sq_abs (g i)]; exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
    _ = C ^ 2 * ((Fintype.card n - S.card : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_compl, nsmul_eq_mul, mul_comm]

/-- Under unit-norm-bounded columns ($\|g_i\|_2 \le 1$) and $0 < \lambda$, any unique global
minimizer of `l0LeastSquaresObj G b lam` satisfies `IsIhtStationary G b lam w`. -/
theorem isIhtStationary_of_unique_globalMin_of_norm_colEuclidean_le_one {G : _root_.Matrix m n ℝ}
    {b : _root_.EuclideanSpace ℝ m} {lam : ℝ} (hlam : 0 < lam)
    (hcol : ∀ i : n, ‖G.colEuclidean i‖ ≤ 1) {w : _root_.EuclideanSpace ℝ n}
    (huniq : ∀ u : _root_.EuclideanSpace ℝ n, u ≠ w →
      l0LeastSquaresObj G b lam w < l0LeastSquaresObj G b lam u) :
    IsIhtStationary G b lam w := by
  have hmin : ∀ u : _root_.EuclideanSpace ℝ n,
      l0LeastSquaresObj G b lam w ≤ l0LeastSquaresObj G b lam u := fun u ↦ by
    rcases eq_or_ne u w with rfl | hne <;> [exact le_rfl; exact (huniq u hne).le]
  refine ⟨isSupportLeastSquares_of_forall_l0LeastSquaresObj_le hmin, fun i hi ↦ ?_,
    fun i hi ↦ ?_⟩
  · set γ := G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i
    by_cases hγ : γ = 0
    · simpa [hγ] using hlam
    · obtain ⟨hu_ne, heq, hc_pos⟩ := l0LeastSquaresObj_add_opt_single_notMem G b lam hi hγ
      have hlt := (huniq _ hu_ne).trans_eq heq
      have hdiv : γ ^ 2 / ‖G.colEuclidean i‖ ^ 2 < lam ^ 2 := by linarith
      have hsq : |γ| ^ 2 < lam ^ 2 := by
        rw [sq_abs]
        have h1 := (div_lt_iff₀ hc_pos).mp hdiv
        have hc_le1 : ‖G.colEuclidean i‖ ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (hcol i) 2
        nlinarith [sq_pos_of_pos hlam]
      exact lt_of_pow_lt_pow_left₀ 2 hlam.le hsq
  · exact (le_norm_colEuclidean_mul_abs_of_forall_l0LeastSquaresObj_le hlam.le hmin hi).trans
      (mul_le_of_le_one_left (abs_nonneg _) (hcol i))

/-- Rescaled IHT fixed-point stationarity of global minimizers: whenever $0 < \lambda$,
$0 < \alpha$, and $\alpha \sigma_0(G)^2 < 1$, every global minimizer $w$ of
`l0LeastSquaresObj G b lam` satisfies `ihtStep G b alpha (Real.sqrt alpha * lam) w = w`. -/
theorem ihtStep_sqrt_eq_self_of_forall_l0LeastSquaresObj_le {G : _root_.Matrix m n ℝ}
    {b : _root_.EuclideanSpace ℝ m} {lam alpha : ℝ} (hlam : 0 < lam) (halpha : 0 < alpha)
    (hstep : alpha * ((G.toEuclideanLin).singularValues 0) ^ 2 < 1) {w : _root_.EuclideanSpace ℝ n}
    (hmin : ∀ u : _root_.EuclideanSpace ℝ n,
      l0LeastSquaresObj G b lam w ≤ l0LeastSquaresObj G b lam u) :
    ihtStep G b alpha (Real.sqrt alpha * lam) w = w := by
  have hsqrt_pos : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr halpha
  have htau_pos : 0 < Real.sqrt alpha * lam := mul_pos hsqrt_pos hlam
  set σ₀ := (G.toEuclideanLin).singularValues 0
  have hprod_lt : Real.sqrt alpha * σ₀ < 1 := by
    have hsq : (Real.sqrt alpha * σ₀) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt halpha.le]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
  rw [ihtStep_eq_self_iff G b halpha htau_pos]
  refine ⟨isSupportLeastSquares_of_forall_l0LeastSquaresObj_le hmin, fun i hi ↦ ?_,
    fun i hi ↦ ?_⟩
  · have h1 := abs_grad_le_mul_norm_colEuclidean_of_forall_l0LeastSquaresObj_le hlam.le hmin hi
    have h2 := mul_le_mul_of_nonneg_left
      (PaperLib.Matrix.norm_colEuclidean_le_singularValues_zero G i) hlam.le
    have hdiv_eq : Real.sqrt alpha * lam / alpha = lam / Real.sqrt alpha :=
      calc Real.sqrt alpha * lam / alpha
          = Real.sqrt alpha * lam / (Real.sqrt alpha * Real.sqrt alpha) :=
            congrArg (Real.sqrt alpha * lam / ·) (Real.mul_self_sqrt halpha.le).symm
        _ = lam / Real.sqrt alpha := mul_div_mul_left lam (Real.sqrt alpha) hsqrt_pos.ne'
    rw [hdiv_eq, lt_div_iff₀ hsqrt_pos]
    calc |G.transpose.toEuclideanLin (G.toEuclideanLin w - b) i| * Real.sqrt alpha
        ≤ (lam * σ₀) * Real.sqrt alpha := mul_le_mul_of_nonneg_right (h1.trans h2) hsqrt_pos.le
      _ = lam * (Real.sqrt alpha * σ₀) := by ring
      _ < lam * 1 := mul_lt_mul_of_pos_left hprod_lt hlam
      _ = lam := mul_one lam
  · have h1 := le_norm_colEuclidean_mul_abs_of_forall_l0LeastSquaresObj_le hlam.le hmin hi
    have h2 := mul_le_mul_of_nonneg_right
      (PaperLib.Matrix.norm_colEuclidean_le_singularValues_zero G i) (abs_nonneg (w i))
    calc Real.sqrt alpha * lam
        ≤ Real.sqrt alpha * (σ₀ * |w i|) := mul_le_mul_of_nonneg_left (h1.trans h2) hsqrt_pos.le
      _ = (Real.sqrt alpha * σ₀) * |w i| := by ring
      _ ≤ 1 * |w i| := mul_le_mul_of_nonneg_right hprod_lt.le (abs_nonneg _)
      _ = |w i| := one_mul _

end IhtAndGlobalNecessity

/-! ### 5. Concrete two-dimensional positive and sharpness benchmarks -/

section FinTwoBenchmarks

/-- Positive unit-column witness on `EuclideanSpace ℝ (Fin 2)`: for $G = I_2$, $b = (2, 1 / 2)$,
and $\lambda = 1$, every column has unit norm and $w^* = (2, 0)$ is the unique global minimizer of
`l0LeastSquaresObj 1 b 1` and satisfies `IsIhtStationary 1 b 1 w*`. -/
private theorem exists_fin_two_unit_col_ihtStationary_witness :
    ∃ (G : _root_.Matrix (Fin 2) (Fin 2) ℝ) (b wStar : _root_.EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, ‖G.colEuclidean i‖ = 1) ∧ wStar ≠ 0 ∧
      (∀ u : _root_.EuclideanSpace ℝ (Fin 2), u ≠ wStar →
        l0LeastSquaresObj G b 1 wStar < l0LeastSquaresObj G b 1 u) ∧
      IsIhtStationary G b 1 wStar ∧ ihtStep G b 1 1 wStar = wStar := by
  let G : _root_.Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : _root_.EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, (1 / 2 : ℝ)]
  let wStar : _root_.EuclideanSpace ℝ (Fin 2) :=
    PaperLib.EuclideanSpace.uniformHardThreshold 1 b
  have hobj_eq : ∀ u : _root_.EuclideanSpace ℝ (Fin 2),
      l0LeastSquaresObj G b 1 u = PaperLib.EuclideanSpace.uniformL0ProxObj 1 b u := fun u ↦ by
    rw [l0LeastSquaresObj_def, PaperLib.EuclideanSpace.uniformL0ProxObj_def]
    have hGu : G.toEuclideanLin u = u := by simp [G]
    rw [hGu]
  have hb_ne : ∀ i : Fin 2, |b i| ≠ 1 := fun i ↦ by fin_cases i <;> simp [b]
  have huniq : ∀ u : _root_.EuclideanSpace ℝ (Fin 2), u ≠ wStar →
      l0LeastSquaresObj G b 1 wStar < l0LeastSquaresObj G b 1 u := fun u hne ↦ by
    rw [hobj_eq, hobj_eq]
    refine lt_of_le_of_ne (PaperLib.EuclideanSpace.uniformL0ProxObj_uniformHardThreshold_le
      zero_le_one b u) fun heq ↦ hne <|
        PaperLib.EuclideanSpace.eq_uniformHardThreshold_of_forall_uniformL0ProxObj_le zero_lt_one
          hb_ne fun w ↦
            heq ▸ PaperLib.EuclideanSpace.uniformL0ProxObj_uniformHardThreshold_le zero_le_one b w
  have hcol : ∀ i : Fin 2, ‖G.colEuclidean i‖ = 1 := fun i ↦ by
    have hci : G.colEuclidean i = _root_.EuclideanSpace.single i (1 : ℝ) := by
      ext j; fin_cases i <;> fin_cases j <;> simp [G]
    rw [hci]; simp
  have hw_ne : wStar ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun v : _root_.EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [wStar, b] at h00
  have hstat : IsIhtStationary G b 1 wStar :=
    isIhtStationary_of_unique_globalMin_of_norm_colEuclidean_le_one zero_lt_one
      (fun i ↦ (hcol i).le) huniq
  exact ⟨G, b, wStar, hcol, hw_ne, huniq, hstat,
    (ihtStep_one_eq_self_iff_isIhtStationary G b zero_lt_one wStar).mpr hstat⟩

/-- Unnormalized column counterexample on `EuclideanSpace ℝ (Fin 2)`: for $G = \mathrm{diag}(2, 2)$,
$b = (3 / 2, 0)$, and $\lambda = 1$, $w^* = (3 / 4, 0)$ is the unique global minimizer of
`l0LeastSquaresObj G b 1`, yet $0 \in \mathrm{supp}(w^*)$ has $|w^*_0| = 3 / 4 < 1$, so $w^*$
violates unscaled `IsIhtStationary G b 1 w*` while satisfying rescaled fixed-point stationarity. -/
theorem exists_fin_two_diag_two_not_isIhtStationary :
    ∃ (G : _root_.Matrix (Fin 2) (Fin 2) ℝ) (b wStar : _root_.EuclideanSpace ℝ (Fin 2)),
      (∀ u : _root_.EuclideanSpace ℝ (Fin 2), u ≠ wStar →
        l0LeastSquaresObj G b 1 wStar < l0LeastSquaresObj G b 1 u) ∧
      (0 : Fin 2) ∈ PaperLib.EuclideanSpace.vecSupport wStar ∧ |wStar 0| < 1 ∧
      ¬ IsIhtStationary G b 1 wStar ∧
      ihtStep G b (1 / 5 : ℝ) (Real.sqrt (1 / 5 : ℝ) * 1) wStar = wStar := by
  let G : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.diagonal fun _ ↦ (2 : ℝ)
  let b : _root_.EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 2 : ℝ), 0]
  let wStar : _root_.EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 4 : ℝ), 0]
  have hGu : ∀ u : _root_.EuclideanSpace ℝ (Fin 2), G.toEuclideanLin u = (2 : ℝ) • u := fun u ↦ by
    ext i; fin_cases i <;> simp [G, _root_.Matrix.toLpLin_apply]
  have hw_supp : PaperLib.EuclideanSpace.vecSupport wStar = {0} := by
    ext i; fin_cases i <;> simp [wStar]
  have hw_l0 : _root_.EuclideanSpace.l0Norm wStar = 1 := by
    rw [← PaperLib.EuclideanSpace.card_vecSupport_eq_l0Norm, hw_supp]; rfl
  have hw_res : G.toEuclideanLin wStar - b = 0 := by
    rw [hGu]; ext i; fin_cases i <;> [simp [wStar, b]; simp [wStar, b]]; ring
  have hw_obj : l0LeastSquaresObj G b 1 wStar = 1 / 2 := by
    rw [l0LeastSquaresObj_def, hw_res, norm_zero, hw_l0]; norm_num
  have huniq : ∀ u : _root_.EuclideanSpace ℝ (Fin 2), u ≠ wStar →
      l0LeastSquaresObj G b 1 wStar < l0LeastSquaresObj G b 1 u := fun u hne ↦ by
    rw [hw_obj, l0LeastSquaresObj_def, hGu]
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [smul_zero, zero_sub, norm_neg, _root_.EuclideanSpace.l0Norm_zero,
        _root_.EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [b]; norm_num
    · have hl0_pos : (1 : ℝ) ≤ (_root_.EuclideanSpace.l0Norm u : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (_root_.EuclideanSpace.l0Norm_pos_of_ne_zero hu0)
      have hres_ne : (2 : ℝ) • u - b ≠ 0 := fun h0 ↦ hne <| by
        have hbw : (2 : ℝ) • wStar = b := by rw [← hGu]; exact sub_eq_zero.mp hw_res
        exact smul_right_injective _ two_ne_zero ((sub_eq_zero.mp h0).trans hbw.symm)
      have hres_pos : 0 < ‖(2 : ℝ) • u - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hres_ne)
      nlinarith
  have h0_mem : (0 : Fin 2) ∈ PaperLib.EuclideanSpace.vecSupport wStar := by rw [hw_supp]; simp
  have habs_lt : |wStar 0| < 1 := by simp [wStar]; norm_num
  have hnot_stat : ¬ IsIhtStationary G b 1 wStar := fun hstat ↦
    not_lt_of_ge (hstat.2.2 0 h0_mem) habs_lt
  have hσ0_le : (G.toEuclideanLin).singularValues 0 ≤ 2 :=
    (G.toEuclideanLin).singularValues_le_of_norm_apply_le (by norm_num)
      (fun x ↦ by rw [hGu, norm_smul, Real.norm_eq_abs]; norm_num) 0
  have hstep : (1 / 5 : ℝ) * ((G.toEuclideanLin).singularValues 0) ^ 2 < 1 := by
    nlinarith [(G.toEuclideanLin).singularValues_nonneg 0, hσ0_le]
  have hmin : ∀ u : _root_.EuclideanSpace ℝ (Fin 2),
      l0LeastSquaresObj G b 1 wStar ≤ l0LeastSquaresObj G b 1 u := fun u ↦ by
    rcases eq_or_ne u wStar with rfl | hne <;> [exact le_rfl; exact (huniq u hne).le]
  exact ⟨G, b, wStar, huniq, h0_mem, habs_lt, hnot_stat,
    ihtStep_sqrt_eq_self_of_forall_l0LeastSquaresObj_le zero_lt_one (by norm_num) hstep hmin⟩

/-- Sub-support sharpness on `EuclideanSpace ℝ (Fin 2)`: a support-wise least-squares point $w$
with injective $G_{\mathrm{supp}(w)}$ can have strictly larger `l0LeastSquaresObj` than a strict
sub-support vector $u$ ($\mathrm{supp}(u) \subsetneq \mathrm{supp}(w)$) when $0 < \lambda$. -/
theorem exists_fin_two_subsupport_l0LeastSquaresObj_lt :
    ∃ (G : _root_.Matrix (Fin 2) (Fin 2) ℝ) (b w u : _root_.EuclideanSpace ℝ (Fin 2)),
      IsSupportLeastSquares G b w ∧
      Function.Injective
        (PaperLib.Matrix.colSubmatrix G (PaperLib.EuclideanSpace.vecSupport w)).toEuclideanLin ∧
      PaperLib.EuclideanSpace.vecSupport u ⊆ PaperLib.EuclideanSpace.vecSupport w ∧ u ≠ w ∧
      l0LeastSquaresObj G b 2 u < l0LeastSquaresObj G b 2 w := by
  let G : _root_.Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : _root_.EuclideanSpace ℝ (Fin 2) := _root_.EuclideanSpace.single 0 (1 : ℝ)
  let w : _root_.EuclideanSpace ℝ (Fin 2) := _root_.EuclideanSpace.single 0 (1 : ℝ)
  let u : _root_.EuclideanSpace ℝ (Fin 2) := 0
  have hw_res : G.toEuclideanLin w - b = 0 := by simp [G, w, b]
  have hw_ls : IsSupportLeastSquares G b w := by
    rw [isSupportLeastSquares_iff_grad_eq_zero_on_support, hw_res, map_zero]; intro _ _; rfl
  have hinj : Function.Injective
      (PaperLib.Matrix.colSubmatrix G (PaperLib.EuclideanSpace.vecSupport w)).toEuclideanLin := by
    intro z₁ z₂ hz; ext ⟨j, hj⟩
    have hj_eq := congrArg (fun v : _root_.EuclideanSpace ℝ (Fin 2) ↦ v j) hz
    rw [PaperLib.Matrix.toEuclideanLin_colSubmatrix_apply,
      PaperLib.Matrix.toEuclideanLin_colSubmatrix_apply] at hj_eq
    simpa [G, hj] using hj_eq
  have hne : u ≠ w := fun h ↦ by
    have h0 := congrArg (fun v : _root_.EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [u, w] at h0
  have hlt : l0LeastSquaresObj G b 2 u < l0LeastSquaresObj G b 2 w := by
    have hw_l0 : _root_.EuclideanSpace.l0Norm w = 1 :=
      _root_.EuclideanSpace.l0Norm_single_of_ne_zero 0 one_ne_zero
    rw [l0LeastSquaresObj_def, l0LeastSquaresObj_def, hw_res, norm_zero, hw_l0,
      show G.toEuclideanLin u - b = -b by simp [G, u], norm_neg,
      _root_.EuclideanSpace.l0Norm_zero]
    have hb_norm : ‖b‖ = 1 := by simp [b]
    rw [hb_norm]; norm_num
  exact ⟨G, b, w, u, hw_ls, hinj, by simp [u], hne, hlt⟩

end FinTwoBenchmarks

end PaperLib.Optimization
