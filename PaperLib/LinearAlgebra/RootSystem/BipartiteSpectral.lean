/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.RootSystem.Subsystem
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Inversions.Length

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Reflection Spectral Geometry and Lexicographic Coweight Filtrations

This module develops two general, reusable root-system and reflection-group constructions:

1. **Bipartite Reflection Spectral Geometry** (`RootPairing.BipartiteSpace`):
   Given a real vector space `E`, a symmetric bilinear form `B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ`, and a linearly
   independent family `v : ι₁ ⊕ ι₂ → E` of `B`-unit vectors (`B (v k) (v k) = 1`) that is
   pairwise `B`-orthogonal on `ι₁` and on `ι₂` and `B`-positive-definite on `span ℝ (range v)`:
   * The block Gram matrix `M = d.gramMatrix` (`M_{pq} = B (v p) (v q)`) is symmetric with
     positive quadratic form `u ⬝ᵥ (M *ᵥ u) > 0` for `u ≠ 0` and nonzero determinant;
   * The dual basis `f̂_p = d.dualVec p ∈ span ℝ (range v)` satisfies `B (f̂_p) (v_q) = δ_{pq}` and
     `B (f̂_p) (f̂_q) = M⁻¹_{pq}`;
   * The commuting block involutions `s₁ = d.involution₁` and `s₂ = d.involution₂` preserve `B`,
     negate `v (.inl i)` (resp. `v (.inr j)`), fix `f̂ (.inr j)` (resp. `f̂ (.inl i)`), and their
     product `s = s₁ ∘ₗ s₂` has fixed-point locus `{x ∈ span ℝ (range v) | s x = x} = ⊥`;
   * Every eigenvalue `λ` of `1 - M` satisfies `-1 < λ ∧ λ < 1` (`±1` excluded), with sign-flipped
     partner `d.flipSign u` of eigenvalue `-λ`;
   * For eigenvectors `u` of `1 - M` with eigenvalue `λ` and components
     `a_u = d.aVec u`, `b_u = d.bVec u`:
     - `b_u - λ • a_u = ∑ j, u (.inr j) • v (.inr j)` and
       `a_u - λ • b_u = ∑ i, u (.inl i) • v (.inl i)`;
     - `s₂ a_u = a_u`, `s₁ b_u = b_u`, `s₂ b_u = (2 * λ) • a_u - b_u`, and
       `s₁ a_u = (2 * λ) • b_u - a_u` (so `span ℝ {a_u, b_u}` is `(s₁, s₂)`-invariant and `s` acts
       as rotation by `2 * arccos λ` for `0 < λ < 1`);
     - For `λ ≠ 0`, `B a_{u₁} a_{u₂} = B b_{u₁} b_{u₂} = (u₁ ⬝ᵥ u₂) / (2 * (1 - λ ^ 2))` and
       `B a_{u₁} b_{u₂} = λ * B a_{u₁} a_{u₂}`; planes for distinct positive eigenvalues or
       orthogonal eigenvectors at the same `λ` are mutually `B`-orthogonal;
     - At `λ = 0`, `ker (1 - M)` splits orthogonally across `ι₁` and `ι₂`, yielding an orthonormal
       basis whose nonzero `a_{u^k}, b_{u^k}` are mutually `B`-orthogonal and span
       `{x ∈ span ℝ (range v) | s x = -x}`;
     - Acute-cone positivity: for `0 < λ < 1` and `h = c₁ • a_u + c₂ • b_u` (`c₁, c₂ > 0`), a
       strictly positive linear combination of `s₁ h` and `s₂ h` equals a positive multiple of `h`.
2. **Lexicographic Coweight Filtrations and Rescaled Regular Bases**:
   Given a finite crystallographic reduced root pairing `P : RootPairing ι R M N` over a linearly
   ordered field `R` (or `ℝ`) and a tuple of coweights `h : Fin (K + 1) → N`:
   * Regular-coweight base existence (`exists_base_of_regular_coweight`): every coweight `h̄ : N`
     with `∀ i, P.root' i h̄ ≠ 0` cuts out a canonical base `b : P.Base` satisfying
     `∀ i, b.IsPos i ↔ 0 < P.root' i h̄`;
   * Lexicographic strata `coweightLayer P h r` and Levi sublevels `coweightSublevel P h r`,
     positive rescaling existence (`exists_pos_rescaling_coweight_domination`) achieving strict
     tail domination `|∑_{l ≤ j < r} (h' j)(α)| < |(h' r)(α)|`, and standard Levi theorem
     (`isStandardLevi_coweightSublevel`): `coweightSublevel P h r = P.leviSet (b.support ∩
     coweightSublevel P h r)`.

## Main declarations

* `RootPairing.BipartiteSpace`, `RootPairing.BipartiteSpace.gramMatrix`,
  `RootPairing.BipartiteSpace.det_gramMatrix_ne_zero`, `RootPairing.BipartiteSpace.dualVec`,
  `RootPairing.BipartiteSpace.form_dualVec_vec`, `RootPairing.BipartiteSpace.form_dualVec_dualVec`.
* `RootPairing.BipartiteSpace.involution₁`, `RootPairing.BipartiteSpace.involution₂`,
  `RootPairing.BipartiteSpace.prodOp`, `RootPairing.BipartiteSpace.flipSign`,
  `RootPairing.BipartiteSpace.aVec`, `RootPairing.BipartiteSpace.bVec`,
  `RootPairing.BipartiteSpace.eigenvalue_abs_lt_one`,
  `RootPairing.BipartiteSpace.form_aVec_bVec_identities`,
  `RootPairing.BipartiteSpace.involution_aVec_bVec`,
  `RootPairing.BipartiteSpace.orthogonal_planes_of_pos_ne`,
  `RootPairing.BipartiteSpace.exists_zero_eigenspace_orthonormal_basis`,
  `RootPairing.BipartiteSpace.acute_cone_linear_combination`.
* `RootPairing.exists_base_of_regular_coweight`, `RootPairing.coweightLayer`,
  `RootPairing.coweightSublevel`, `RootPairing.exists_pos_rescaling_coweight_domination`,
  `RootPairing.Base.isStandardLevi_coweightSublevel`.
-/

public noncomputable section

open Function Matrix Set Submodule Pointwise

namespace RootPairing

/-! ### 1. Bipartite reflection spectral geometry -/

/-- A bipartite unit-vector reflection datum in a real vector space `E` equipped with a symmetric
bilinear form `B` that is positive-definite on `span ℝ (range v)`. -/
structure BipartiteSpace (ι₁ ι₂ E : Type*) [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [AddCommGroup E] [Module ℝ E] where
  /-- Ambient symmetric bilinear form on `E`. -/
  form : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  /-- Symmetry of `form`. -/
  form_symm : ∀ x y : E, form x y = form y x
  /-- Bipartite family of vectors indexed by `ι₁ ⊕ ι₂`. -/
  vec : ι₁ ⊕ ι₂ → E
  /-- Linear independence of `vec`. -/
  linearIndependent_vec : LinearIndependent ℝ vec
  /-- Unit-length normalization `form (vec k) (vec k) = 1`. -/
  form_vec_self : ∀ k : ι₁ ⊕ ι₂, form (vec k) (vec k) = 1
  /-- Pairwise orthogonality within the first block `ι₁`. -/
  orth₁ : Pairwise fun i j : ι₁ ↦ form (vec (.inl i)) (vec (.inl j)) = 0
  /-- Pairwise orthogonality within the second block `ι₂`. -/
  orth₂ : Pairwise fun i j : ι₂ ↦ form (vec (.inr i)) (vec (.inr j)) = 0
  /-- Strict positivity of `form` on nonzero vectors in `span ℝ (range vec)`. -/
  form_pos_on_span : ∀ x ∈ span ℝ (range vec), x ≠ 0 → 0 < form x x

namespace BipartiteSpace

variable {ι₁ ι₂ E : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  [AddCommGroup E] [Module ℝ E] (d : BipartiteSpace ι₁ ι₂ E)

/-- The subspace `V = span ℝ (range d.vec)` spanned by all bipartite vectors. -/
def spanSubmodule : Submodule ℝ E :=
  span ℝ (range d.vec)

theorem spanSubmodule_def : d.spanSubmodule = span ℝ (range d.vec) := by
  rw [spanSubmodule]

/-- The Gram matrix `M_{pq} = d.form (d.vec p) (d.vec q)` on `ι₁ ⊕ ι₂`. -/
def gramMatrix : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ :=
  Matrix.of fun p q ↦ d.form (d.vec p) (d.vec q)

@[simp]
theorem gramMatrix_apply (p q : ι₁ ⊕ ι₂) :
    d.gramMatrix p q = d.form (d.vec p) (d.vec q) := by
  rw [gramMatrix]
  rfl

theorem isSymm_gramMatrix : d.gramMatrix.IsSymm := by
  ext p q
  simp [gramMatrix_apply, d.form_symm]

theorem isSymm_one_sub_gramMatrix : (1 - d.gramMatrix).IsSymm := by
  ext p q
  simp [Matrix.sub_apply, Matrix.one_apply, eq_comm, d.form_symm]

theorem isHermitian_one_sub_gramMatrix : (1 - d.gramMatrix).IsHermitian :=
  d.isSymm_one_sub_gramMatrix

theorem gramMatrix_inl_inl (i j : ι₁) :
    d.gramMatrix (.inl i) (.inl j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [d.form_vec_self]
  · simp [hij, d.orth₁ hij]

theorem gramMatrix_inr_inr (i j : ι₂) :
    d.gramMatrix (.inr i) (.inr j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [d.form_vec_self]
  · simp [hij, d.orth₂ hij]

theorem one_sub_gramMatrix_inl_inl (i j : ι₁) :
    (1 - d.gramMatrix) (.inl i) (.inl j) = 0 := by
  rw [Matrix.sub_apply, Matrix.one_apply, d.gramMatrix_inl_inl]
  simp

theorem one_sub_gramMatrix_inr_inr (i j : ι₂) :
    (1 - d.gramMatrix) (.inr i) (.inr j) = 0 := by
  rw [Matrix.sub_apply, Matrix.one_apply, d.gramMatrix_inr_inr]
  simp

/-- Quadratic-form identity `u ⬝ᵥ (M *ᵥ u) = d.form (∑ k, u k • d.vec k) (∑ k, u k • d.vec k)`. -/
theorem dotProduct_gramMatrix_mulVec (u : ι₁ ⊕ ι₂ → ℝ) :
    dotProduct u (d.gramMatrix *ᵥ u) =
      d.form (∑ k, u k • d.vec k) (∑ k, u k • d.vec k) := by
  simp only [dotProduct, mulVec, gramMatrix_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [d.form_symm (d.vec q) (d.vec p)]
  ring

/-- Strict positivity `0 < u ⬝ᵥ (M *ᵥ u)` for every nonzero `u : ι₁ ⊕ ι₂ → ℝ`. -/
theorem dotProduct_gramMatrix_mulVec_pos {u : ι₁ ⊕ ι₂ → ℝ} (hu : u ≠ 0) :
    0 < dotProduct u (d.gramMatrix *ᵥ u) := by
  rw [d.dotProduct_gramMatrix_mulVec]
  apply d.form_pos_on_span
  · exact sum_mem fun k _ ↦ smul_mem _ _ (subset_span ⟨k, rfl⟩)
  · intro hzero
    exact hu (funext (Fintype.linearIndependent_iff.mp d.linearIndependent_vec u hzero))

/-- The Gram matrix `d.gramMatrix` has nonzero determinant, hence is invertible. -/
theorem det_gramMatrix_ne_zero : d.gramMatrix.det ≠ 0 := by
  intro hdet
  obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := d.dotProduct_gramMatrix_mulVec_pos hu_ne
  rw [hu_zero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

theorem isUnit_det_gramMatrix : IsUnit d.gramMatrix.det :=
  isUnit_iff_ne_zero.mpr d.det_gramMatrix_ne_zero

theorem nonsing_inv_mul_gramMatrix : d.gramMatrix⁻¹ * d.gramMatrix = 1 :=
  Matrix.nonsing_inv_mul _ d.isUnit_det_gramMatrix

theorem gramMatrix_mul_nonsing_inv : d.gramMatrix * d.gramMatrix⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ d.isUnit_det_gramMatrix

theorem isSymm_gramMatrix_inv : d.gramMatrix⁻¹.IsSymm := by
  have h1 : d.gramMatrix⁻¹ᵀ * d.gramMatrix = 1 := by
    calc d.gramMatrix⁻¹ᵀ * d.gramMatrix
        = d.gramMatrix⁻¹ᵀ * d.gramMatrixᵀ := by rw [d.isSymm_gramMatrix.eq]
      _ = (d.gramMatrix * d.gramMatrix⁻¹)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [d.gramMatrix_mul_nonsing_inv, Matrix.transpose_one]
  calc d.gramMatrix⁻¹ᵀ
      = (d.gramMatrix⁻¹ᵀ * d.gramMatrix) * d.gramMatrix⁻¹ := by
        rw [Matrix.mul_assoc, d.gramMatrix_mul_nonsing_inv, Matrix.mul_one]
    _ = d.gramMatrix⁻¹ := by rw [h1, Matrix.one_mul]

/-- The dual vector `f̂_p = ∑ k, M⁻¹_{pk} • d.vec k` in `d.spanSubmodule`. -/
def dualVec (p : ι₁ ⊕ ι₂) : E :=
  ∑ k : ι₁ ⊕ ι₂, d.gramMatrix⁻¹ p k • d.vec k

theorem dualVec_def (p : ι₁ ⊕ ι₂) :
    d.dualVec p = ∑ k : ι₁ ⊕ ι₂, d.gramMatrix⁻¹ p k • d.vec k := by
  rw [dualVec]

theorem dualVec_mem_span (p : ι₁ ⊕ ι₂) : d.dualVec p ∈ d.spanSubmodule := by
  rw [dualVec_def, spanSubmodule_def]
  exact sum_mem fun k _ ↦ smul_mem _ _ (subset_span ⟨k, rfl⟩)

/-- Duality pairing `B (f̂_p) (v_q) = δ_{pq}`. -/
@[simp]
theorem form_dualVec_vec (p q : ι₁ ⊕ ι₂) :
    d.form (d.dualVec p) (d.vec q) = if p = q then 1 else 0 := by
  rw [dualVec_def]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ← gramMatrix_apply]
  change (d.gramMatrix⁻¹ * d.gramMatrix) p q = _
  rw [d.nonsing_inv_mul_gramMatrix, Matrix.one_apply]

@[simp]
theorem form_vec_dualVec (p q : ι₁ ⊕ ι₂) :
    d.form (d.vec p) (d.dualVec q) = if p = q then 1 else 0 := by
  rw [d.form_symm, d.form_dualVec_vec]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq, Ne.symm hpq]

/-- Inverse Gram identity `B (f̂_p) (f̂_q) = M⁻¹_{pq}` on the dual basis. -/
@[simp]
theorem form_dualVec_dualVec (p q : ι₁ ⊕ ι₂) :
    d.form (d.dualVec p) (d.dualVec q) = d.gramMatrix⁻¹ p q := by
  nth_rw 2 [dualVec_def]
  simp only [map_sum, map_smul, smul_eq_mul, d.form_dualVec_vec, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact congrFun (congrFun d.isSymm_gramMatrix_inv.eq p) q

/-- Reconstruction of any vector `x ∈ d.spanSubmodule` in the dual basis `d.dualVec`. -/
theorem eq_sum_form_vec_smul_dualVec {x : E} (hx : x ∈ d.spanSubmodule) :
    x = ∑ k : ι₁ ⊕ ι₂, d.form (d.vec k) x • d.dualVec k := by
  rw [spanSubmodule_def] at hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  set z : E := ∑ k, c k • d.vec k - ∑ k, d.form (d.vec k) (∑ p, c p • d.vec p) • d.dualVec k
  have hdiff : z = 0 := by
    by_contra hne
    have hmem : z ∈ span ℝ (range d.vec) :=
      sub_mem (sum_mem fun k _ ↦ smul_mem _ _ (subset_span ⟨k, rfl⟩))
        (sum_mem fun k _ ↦ smul_mem _ _ (d.spanSubmodule_def ▸ d.dualVec_mem_span k))
    have hzero_vec : ∀ q : ι₁ ⊕ ι₂, d.form (d.vec q) z = 0 := fun q ↦ by
      simp only [z, map_sub, map_sum, map_smul, d.form_vec_dualVec, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
    have hform0 : d.form z z = 0 :=
      Submodule.span_induction (p := fun y _ ↦ d.form y z = 0)
        (by rintro _ ⟨q, rfl⟩; exact hzero_vec q) (by simp)
        (fun _ _ _ _ hy hz ↦ by rw [map_add, LinearMap.add_apply, hy, hz, add_zero])
        (fun r _ _ hy ↦ by rw [map_smul, LinearMap.smul_apply, hy, smul_zero]) hmem
    exact (d.form_pos_on_span z hmem hne).ne' hform0
  exact sub_eq_zero.mp hdiff

/-- First commuting-reflection involution `s₁(x) = x - ∑_{i ∈ ι₁} 2 B(v_i, x) v_i`. -/
def involution₁ : E →ₗ[ℝ] E where
  toFun x := x - ∑ i : ι₁, (2 * d.form (d.vec (.inl i)) x) • d.vec (.inl i)
  map_add' x y := by
    simp only [map_add, mul_add, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_smul]
    congr 1
    ring

/-- Second commuting-reflection involution `s₂(x) = x - ∑_{j ∈ ι₂} 2 B(v_j, x) v_j`. -/
def involution₂ : E →ₗ[ℝ] E where
  toFun x := x - ∑ j : ι₂, (2 * d.form (d.vec (.inr j)) x) • d.vec (.inr j)
  map_add' x y := by
    simp only [map_add, mul_add, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_smul]
    congr 1
    ring

/-- The composite operator `s = s₁ ∘ₗ s₂`. -/
def prodOp : E →ₗ[ℝ] E :=
  d.involution₁.comp d.involution₂

theorem involution₁_apply (x : E) :
    d.involution₁ x = x - ∑ i : ι₁, (2 * d.form (d.vec (.inl i)) x) • d.vec (.inl i) := by
  rw [involution₁]; rfl

theorem involution₂_apply (x : E) :
    d.involution₂ x = x - ∑ j : ι₂, (2 * d.form (d.vec (.inr j)) x) • d.vec (.inr j) := by
  rw [involution₂]; rfl

theorem prodOp_apply (x : E) :
    d.prodOp x = d.involution₁ (d.involution₂ x) := by
  rw [prodOp]; rfl

@[simp]
theorem involution₁_vec_inl (i : ι₁) :
    d.involution₁ (d.vec (.inl i)) = -d.vec (.inl i) := by
  rw [involution₁_apply]
  have hsum : ∑ k : ι₁, (2 * d.form (d.vec (.inl k)) (d.vec (.inl i))) • d.vec (.inl k) =
      (2 : ℝ) • d.vec (.inl i) := by
    rw [Finset.sum_eq_single i]
    · simp [d.form_vec_self]
    · intro k _ hki; simp [d.orth₁ hki]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  rw [hsum, two_smul]
  abel

@[simp]
theorem involution₂_vec_inr (j : ι₂) :
    d.involution₂ (d.vec (.inr j)) = -d.vec (.inr j) := by
  rw [involution₂_apply]
  have hsum : ∑ k : ι₂, (2 * d.form (d.vec (.inr k)) (d.vec (.inr j))) • d.vec (.inr k) =
      (2 : ℝ) • d.vec (.inr j) := by
    rw [Finset.sum_eq_single j]
    · simp [d.form_vec_self]
    · intro k _ hkj; simp [d.orth₂ hkj]
    · exact fun h ↦ (h (Finset.mem_univ j)).elim
  rw [hsum, two_smul]
  abel

@[simp]
theorem involution₁_involutive (x : E) : d.involution₁ (d.involution₁ x) = x := by
  nth_rw 2 [involution₁_apply]
  rw [map_sub, map_sum]
  simp only [map_smul, d.involution₁_vec_inl, smul_neg, Finset.sum_neg_distrib]
  rw [involution₁_apply]
  abel

@[simp]
theorem involution₂_involutive (x : E) : d.involution₂ (d.involution₂ x) = x := by
  nth_rw 2 [involution₂_apply]
  rw [map_sub, map_sum]
  simp only [map_smul, d.involution₂_vec_inr, smul_neg, Finset.sum_neg_distrib]
  rw [involution₂_apply]
  abel

theorem form_involution₁_left (x y : E) :
    d.form (d.involution₁ x) y = d.form x (d.involution₁ y) := by
  rw [involution₁_apply, involution₁_apply]
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [d.form_symm (d.vec (.inl i)) x, d.form_symm x (d.vec (.inl i))]
  ring

theorem form_involution₂_left (x y : E) :
    d.form (d.involution₂ x) y = d.form x (d.involution₂ y) := by
  rw [involution₂_apply, involution₂_apply]
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [d.form_symm (d.vec (.inr j)) x, d.form_symm x (d.vec (.inr j))]
  ring

@[simp]
theorem form_involution₁_involution₁ (x y : E) :
    d.form (d.involution₁ x) (d.involution₁ y) = d.form x y := by
  rw [d.form_involution₁_left, d.involution₁_involutive]

@[simp]
theorem form_involution₂_involution₂ (x y : E) :
    d.form (d.involution₂ x) (d.involution₂ y) = d.form x y := by
  rw [d.form_involution₂_left, d.involution₂_involutive]

@[simp]
theorem form_prodOp_prodOp (x y : E) :
    d.form (d.prodOp x) (d.prodOp y) = d.form x y := by
  rw [prodOp_apply, prodOp_apply, d.form_involution₁_involution₁, d.form_involution₂_involution₂]

@[simp]
theorem involution₁_dualVec_inr (j : ι₂) :
    d.involution₁ (d.dualVec (.inr j)) = d.dualVec (.inr j) := by
  rw [involution₁_apply]
  simp [d.form_vec_dualVec]

@[simp]
theorem involution₂_dualVec_inl (i : ι₁) :
    d.involution₂ (d.dualVec (.inl i)) = d.dualVec (.inl i) := by
  rw [involution₂_apply]
  simp [d.form_vec_dualVec]

end BipartiteSpace

namespace BipartiteSpace

section FlipSign

/-- Sign-flip involution `(u_1, u_2) ↦ (-u_1, u_2)` on `ι₁ ⊕ ι₂ → ℝ`. -/
def flipSign {ι₁ ι₂ : Type*} (u : ι₁ ⊕ ι₂ → ℝ) : ι₁ ⊕ ι₂ → ℝ
  | .inl i => -u (.inl i)
  | .inr j => u (.inr j)

@[simp] theorem flipSign_inl {ι₁ ι₂ : Type*} (u : ι₁ ⊕ ι₂ → ℝ) (i : ι₁) :
    flipSign u (.inl i) = -u (.inl i) := by
  rw [flipSign]

@[simp] theorem flipSign_inr {ι₁ ι₂ : Type*} (u : ι₁ ⊕ ι₂ → ℝ) (j : ι₂) :
    flipSign u (.inr j) = u (.inr j) := by
  rw [flipSign]

@[simp] theorem flipSign_flipSign {ι₁ ι₂ : Type*} (u : ι₁ ⊕ ι₂ → ℝ) :
    flipSign (flipSign u) = u := by
  ext (_ | _) <;> simp

@[simp] theorem dotProduct_flipSign_flipSign {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u w : ι₁ ⊕ ι₂ → ℝ) :
    dotProduct (flipSign u) (flipSign w) = dotProduct u w := by
  simp [dotProduct, Fintype.sum_sum_type]

theorem flipSign_eq_zero_iff {ι₁ ι₂ : Type*} (u : ι₁ ⊕ ι₂ → ℝ) :
    flipSign u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by rw [← flipSign_flipSign u, h]; ext (_ | _) <;> simp,
   fun h ↦ by subst h; ext (_ | _) <;> simp⟩

end FlipSign

variable {ι₁ ι₂ E : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  [AddCommGroup E] [Module ℝ E] (d : BipartiteSpace ι₁ ι₂ E)

/-- Spectral symmetry: `(1 - M) *ᵥ u = λ • u` implies
`(1 - M) *ᵥ flipSign u = (-λ) • flipSign u`. -/
theorem mulVec_one_sub_gramMatrix_flipSign {u : ι₁ ⊕ ι₂ → ℝ} {μ : ℝ}
    (hu : (1 - d.gramMatrix) *ᵥ u = μ • u) :
    (1 - d.gramMatrix) *ᵥ flipSign u = (-μ) • flipSign u := by
  ext p
  have hp := congrFun hu p
  cases p with
  | inl i =>
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, d.one_sub_gramMatrix_inl_inl, zero_mul,
      Finset.sum_const_zero, zero_add, flipSign_inr, flipSign_inl, Pi.smul_apply,
      smul_eq_mul] at hp ⊢
    linarith
  | inr j =>
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, d.one_sub_gramMatrix_inr_inr, zero_mul,
      Finset.sum_const_zero, add_zero, flipSign_inr, flipSign_inl, Pi.smul_apply, smul_eq_mul,
      mul_neg, Finset.sum_neg_distrib] at hp ⊢
    linarith

/-- **Exclusion of `±1` and spectral bound `|λ| < 1`**:
every nonzero eigenvector of `1 - d.gramMatrix` has eigenvalue strictly in `(-1, 1)`. -/
theorem eigenvalue_abs_lt_one {u : ι₁ ⊕ ι₂ → ℝ} {μ : ℝ} (hu_ne : u ≠ 0)
    (hu : (1 - d.gramMatrix) *ᵥ u = μ • u) :
    -1 < μ ∧ μ < 1 := by
  have hMu : d.gramMatrix *ᵥ u = (1 - μ) • u := by
    have hsub : u - d.gramMatrix *ᵥ u = μ • u := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hu
    ext k; have hk := congrFun hsub k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  have hnorm_pos : 0 < dotProduct u u := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hu_ne
    exact Finset.sum_pos' (fun p _ ↦ mul_self_nonneg (u p))
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  have hlt1 : μ < 1 := by
    have hpos := d.dotProduct_gramMatrix_mulVec_pos hu_ne
    rw [hMu, dotProduct_smul, smul_eq_mul] at hpos
    nlinarith
  have hflip_ne : flipSign u ≠ 0 := (flipSign_eq_zero_iff u).not.mpr hu_ne
  have hflip_eig := d.mulVec_one_sub_gramMatrix_flipSign hu
  have hMflip : d.gramMatrix *ᵥ flipSign u = (1 + μ) • flipSign u := by
    have hsub : flipSign u - d.gramMatrix *ᵥ flipSign u = (-μ) • flipSign u := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hflip_eig
    ext k; have hk := congrFun hsub k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  have hgt_neg1 : -1 < μ := by
    have hpos := d.dotProduct_gramMatrix_mulVec_pos hflip_ne
    rw [hMflip, dotProduct_smul, smul_eq_mul, dotProduct_flipSign_flipSign] at hpos
    nlinarith
  exact ⟨hgt_neg1, hlt1⟩

/-- First dual-basis combination `a_u = ∑_{i ∈ ι₁} u_i f̂_i`. -/
def aVec (u : ι₁ ⊕ ι₂ → ℝ) : E :=
  ∑ i : ι₁, u (.inl i) • d.dualVec (.inl i)

/-- Second dual-basis combination `b_u = ∑_{j ∈ ι₂} u_j f̂_j`. -/
def bVec (u : ι₁ ⊕ ι₂ → ℝ) : E :=
  ∑ j : ι₂, u (.inr j) • d.dualVec (.inr j)

theorem aVec_def (u : ι₁ ⊕ ι₂ → ℝ) :
    d.aVec u = ∑ i : ι₁, u (.inl i) • d.dualVec (.inl i) := by
  rw [aVec]

theorem bVec_def (u : ι₁ ⊕ ι₂ → ℝ) :
    d.bVec u = ∑ j : ι₂, u (.inr j) • d.dualVec (.inr j) := by
  rw [bVec]

theorem aVec_add_bVec (u : ι₁ ⊕ ι₂ → ℝ) :
    d.aVec u + d.bVec u = ∑ k : ι₁ ⊕ ι₂, u k • d.dualVec k := by
  rw [aVec_def, bVec_def, Fintype.sum_sum_type]

theorem neg_aVec_add_bVec (u : ι₁ ⊕ ι₂ → ℝ) :
    -d.aVec u + d.bVec u = ∑ k : ι₁ ⊕ ι₂, flipSign u k • d.dualVec k := by
  rw [aVec_def, bVec_def, Fintype.sum_sum_type, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (neg_smul (u (.inl i)) _).symm

/-- Exact expansion `b_u - λ • a_u = ∑_{j ∈ ι₂} u_j v_j` for `(1 - M) *ᵥ u = λ • u`. -/
theorem bVec_sub_smul_aVec {u : ι₁ ⊕ ι₂ → ℝ} {μ : ℝ}
    (hu : (1 - d.gramMatrix) *ᵥ u = μ • u) :
    d.bVec u - μ • d.aVec u = ∑ j : ι₂, u (.inr j) • d.vec (.inr j) := by
  have hmem : ∑ j : ι₂, u (.inr j) • d.vec (.inr j) ∈ d.spanSubmodule := by
    rw [spanSubmodule_def]
    exact sum_mem fun j _ ↦ smul_mem _ _ (subset_span ⟨.inr j, rfl⟩)
  rw [d.eq_sum_form_vec_smul_dualVec hmem, Fintype.sum_sum_type, aVec_def, bVec_def,
    Finset.smul_sum, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← neg_smul, ← mul_smul]
    congr 1
    have hi := congrFun hu (.inl i)
    rw [mulVec, dotProduct, Fintype.sum_sum_type] at hi
    simp only [d.one_sub_gramMatrix_inl_inl, zero_mul, Finset.sum_const_zero, zero_add,
      Pi.smul_apply, smul_eq_mul] at hi
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, zero_sub, neg_mul,
      Finset.sum_neg_distrib, gramMatrix_apply] at hi
    simp only [map_sum, map_smul, smul_eq_mul]
    have hsum_comm : ∑ x : ι₂, u (.inr x) * d.form (d.vec (.inl i)) (d.vec (.inr x)) =
        ∑ x : ι₂, d.form (d.vec (.inl i)) (d.vec (.inr x)) * u (.inr x) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum_comm]
    linarith
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have h_inr : ∀ k : ι₂, d.form (d.vec (.inr j)) (d.vec (.inr k)) = if j = k then 1 else 0 :=
      fun k ↦ by rw [← gramMatrix_apply, d.gramMatrix_inr_inr]
    simp [map_sum, map_smul, h_inr]

/-- Symmetrical expansion `a_u - λ • b_u = ∑_{i ∈ ι₁} u_i v_i` for `(1 - M) *ᵥ u = λ • u`. -/
theorem aVec_sub_smul_bVec {u : ι₁ ⊕ ι₂ → ℝ} {μ : ℝ}
    (hu : (1 - d.gramMatrix) *ᵥ u = μ • u) :
    d.aVec u - μ • d.bVec u = ∑ i : ι₁, u (.inl i) • d.vec (.inl i) := by
  have hmem : ∑ i : ι₁, u (.inl i) • d.vec (.inl i) ∈ d.spanSubmodule := by
    rw [spanSubmodule_def]
    exact sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨.inl i, rfl⟩)
  rw [d.eq_sum_form_vec_smul_dualVec hmem, Fintype.sum_sum_type, aVec_def, bVec_def,
    Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have h_inl : ∀ k : ι₁, d.form (d.vec (.inl i)) (d.vec (.inl k)) = if i = k then 1 else 0 :=
      fun k ↦ by rw [← gramMatrix_apply, d.gramMatrix_inl_inl]
    simp [map_sum, map_smul, h_inl]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← neg_smul, ← mul_smul]
    congr 1
    have hj := congrFun hu (.inr j)
    rw [mulVec, dotProduct, Fintype.sum_sum_type] at hj
    simp only [d.one_sub_gramMatrix_inr_inr, zero_mul, Finset.sum_const_zero, add_zero,
      Pi.smul_apply, smul_eq_mul] at hj
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, zero_sub, neg_mul,
      Finset.sum_neg_distrib, gramMatrix_apply] at hj
    simp only [map_sum, map_smul, smul_eq_mul]
    have hsum_comm : ∑ x : ι₁, u (.inl x) * d.form (d.vec (.inr j)) (d.vec (.inl x)) =
        ∑ x : ι₁, d.form (d.vec (.inr j)) (d.vec (.inl x)) * u (.inl x) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum_comm]
    linarith

/-- Reflection and rotation formulas on two-dimensional invariant planes: for
`(1 - M) *ᵥ u = λ • u`, `s₂ a_u = a_u`, `s₁ b_u = b_u`, `s₂ b_u = (2 * λ) • a_u - b_u`,
`s₁ a_u = (2 * λ) • b_u - a_u`, `s a_u = (2 * λ) • b_u - a_u`, and
`s b_u = (4 * λ ^ 2 - 1) • b_u - (2 * λ) • a_u`. -/
theorem involution_aVec_bVec {u : ι₁ ⊕ ι₂ → ℝ} {μ : ℝ}
    (hu : (1 - d.gramMatrix) *ᵥ u = μ • u) :
    d.involution₂ (d.aVec u) = d.aVec u ∧
    d.involution₁ (d.bVec u) = d.bVec u ∧
    d.involution₂ (d.bVec u) = (2 * μ) • d.aVec u - d.bVec u ∧
    d.involution₁ (d.aVec u) = (2 * μ) • d.bVec u - d.aVec u ∧
    d.prodOp (d.aVec u) = (2 * μ) • d.bVec u - d.aVec u ∧
    d.prodOp (d.bVec u) = (4 * μ ^ 2 - 1) • d.bVec u - (2 * μ) • d.aVec u := by
  have hs₂a : d.involution₂ (d.aVec u) = d.aVec u := by
    rw [aVec_def, map_sum]; simp [d.involution₂_dualVec_inl]
  have hs₁b : d.involution₁ (d.bVec u) = d.bVec u := by
    rw [bVec_def, map_sum]; simp [d.involution₁_dualVec_inr]
  have hs₂b : d.involution₂ (d.bVec u) = (2 * μ) • d.aVec u - d.bVec u := by
    have h1 := congrArg d.involution₂ (d.bVec_sub_smul_aVec hu)
    rw [map_sub, map_smul, hs₂a, map_sum] at h1
    simp only [map_smul, d.involution₂_vec_inr, smul_neg, Finset.sum_neg_distrib,
      ← d.bVec_sub_smul_aVec hu] at h1
    have h2 : d.involution₂ (d.bVec u) - ((2 * μ) • d.aVec u - d.bVec u) = 0 := by
      calc d.involution₂ (d.bVec u) - ((2 * μ) • d.aVec u - d.bVec u)
          = (d.involution₂ (d.bVec u) - μ • d.aVec u) + (d.bVec u - μ • d.aVec u) := by
            rw [two_mul, add_smul]; abel
        _ = 0 := by rw [h1, neg_add_cancel]
    exact sub_eq_zero.mp h2
  have hs₁a : d.involution₁ (d.aVec u) = (2 * μ) • d.bVec u - d.aVec u := by
    have h1 := congrArg d.involution₁ (d.aVec_sub_smul_bVec hu)
    rw [map_sub, map_smul, hs₁b, map_sum] at h1
    simp only [map_smul, d.involution₁_vec_inl, smul_neg, Finset.sum_neg_distrib,
      ← d.aVec_sub_smul_bVec hu] at h1
    have h2 : d.involution₁ (d.aVec u) - ((2 * μ) • d.bVec u - d.aVec u) = 0 := by
      calc d.involution₁ (d.aVec u) - ((2 * μ) • d.bVec u - d.aVec u)
          = (d.involution₁ (d.aVec u) - μ • d.bVec u) + (d.aVec u - μ • d.bVec u) := by
            rw [two_mul, add_smul]; abel
        _ = 0 := by rw [h1, neg_add_cancel]
    exact sub_eq_zero.mp h2
  have hsa : d.prodOp (d.aVec u) = (2 * μ) • d.bVec u - d.aVec u := by
    rw [prodOp_apply, hs₂a, hs₁a]
  have hsb : d.prodOp (d.bVec u) = (4 * μ ^ 2 - 1) • d.bVec u - (2 * μ) • d.aVec u := by
    rw [prodOp_apply, hs₂b, map_sub, map_smul, hs₁a, hs₁b, smul_sub, smul_smul]
    have h4 : (2 * μ) * (2 * μ) = 4 * μ ^ 2 := by ring
    rw [h4, sub_smul, one_smul]
    abel
  exact ⟨hs₂a, hs₁b, hs₂b, hs₁a, hsa, hsb⟩

private lemma form_sum_dualVec {u w : ι₁ ⊕ ι₂ → ℝ} {μ : ℝ} (hμ_ne : μ ≠ 1)
    (hw : (1 - d.gramMatrix) *ᵥ w = μ • w) :
    d.form (∑ p, u p • d.dualVec p) (∑ q, w q • d.dualVec q) =
      (1 - μ)⁻¹ * dotProduct u w := by
  have hMw : d.gramMatrix *ᵥ w = (1 - μ) • w := by
    have hsub : w - d.gramMatrix *ᵥ w = μ • w := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hw
    ext k; have hk := congrFun hsub k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  have hMinv_w : d.gramMatrix⁻¹ *ᵥ w = (1 - μ)⁻¹ • w := by
    have h1 := congrArg (d.gramMatrix⁻¹ *ᵥ ·) hMw
    rw [Matrix.mulVec_mulVec, d.nonsing_inv_mul_gramMatrix, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h1
    have hne0 : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ_ne.symm
    calc d.gramMatrix⁻¹ *ᵥ w
        = (1 - μ)⁻¹ • ((1 - μ) • (d.gramMatrix⁻¹ *ᵥ w)) := by rw [inv_smul_smul₀ hne0]
      _ = (1 - μ)⁻¹ • w := by rw [← h1]
  have hpair : d.form (∑ p, u p • d.dualVec p) (∑ q, w q • d.dualVec q) =
      dotProduct u (d.gramMatrix⁻¹ *ᵥ w) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      d.form_dualVec_dualVec, dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hpair, hMinv_w, dotProduct_smul, smul_eq_mul]

/-- **Bilinear form identities on nonzero-eigenvalue planes**: for eigenvectors `u₁, u₂` of
`1 - M` with eigenvalue `λ ≠ 0, ±1`:
`B a_{u₁} a_{u₂} = B b_{u₁} b_{u₂} = (u₁ ⬝ᵥ u₂) / (2 * (1 - λ ^ 2))` and
`B a_{u₁} b_{u₂} = B b_{u₁} a_{u₂} = λ * B a_{u₁} a_{u₂}`. -/
theorem form_aVec_bVec_identities {u₁ u₂ : ι₁ ⊕ ι₂ → ℝ} {μ : ℝ}
    (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (hμ_neg1 : μ ≠ -1)
    (hu₁ : (1 - d.gramMatrix) *ᵥ u₁ = μ • u₁)
    (hu₂ : (1 - d.gramMatrix) *ᵥ u₂ = μ • u₂) :
    d.form (d.aVec u₁) (d.aVec u₂) = dotProduct u₁ u₂ / (2 * (1 - μ ^ 2)) ∧
    d.form (d.bVec u₁) (d.bVec u₂) = d.form (d.aVec u₁) (d.aVec u₂) ∧
    d.form (d.aVec u₁) (d.bVec u₂) = μ * d.form (d.aVec u₁) (d.aVec u₂) ∧
    d.form (d.bVec u₁) (d.aVec u₂) = μ * d.form (d.aVec u₁) (d.aVec u₂) := by
  have hneg_ne1 : -μ ≠ 1 := fun h ↦ hμ_neg1 (by linarith)
  have horth_flip₁ : dotProduct (flipSign u₁) u₂ = 0 := by
    have h1 : dotProduct ((1 - d.gramMatrix) *ᵥ flipSign u₁) u₂ =
        dotProduct (flipSign u₁) ((1 - d.gramMatrix) *ᵥ u₂) := by
      calc dotProduct ((1 - d.gramMatrix) *ᵥ flipSign u₁) u₂
          = dotProduct u₂ ((1 - d.gramMatrix) *ᵥ flipSign u₁) := dotProduct_comm _ _
        _ = dotProduct (u₂ ᵥ* (1 - d.gramMatrix)) (flipSign u₁) :=
            Matrix.dotProduct_mulVec u₂ _ _
        _ = dotProduct ((1 - d.gramMatrix)ᵀ *ᵥ u₂) (flipSign u₁) := by
            rw [Matrix.mulVec_transpose]
        _ = dotProduct (flipSign u₁) ((1 - d.gramMatrix) *ᵥ u₂) := by
            rw [d.isSymm_one_sub_gramMatrix.eq, dotProduct_comm]
    rw [d.mulVec_one_sub_gramMatrix_flipSign hu₁, hu₂, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at h1
    have h2 : (2 * μ) * dotProduct (flipSign u₁) u₂ = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hμ0)
  have horth_flip₂ : dotProduct u₁ (flipSign u₂) = 0 := by
    rw [← dotProduct_flipSign_flipSign u₁ (flipSign u₂), flipSign_flipSign]
    exact horth_flip₁
  have eq_pp : d.form (d.aVec u₁ + d.bVec u₁) (d.aVec u₂ + d.bVec u₂) =
      (1 - μ)⁻¹ * dotProduct u₁ u₂ := by
    rw [d.aVec_add_bVec, d.aVec_add_bVec]
    exact d.form_sum_dualVec hμ1 hu₂
  have eq_nn : d.form (-d.aVec u₁ + d.bVec u₁) (-d.aVec u₂ + d.bVec u₂) =
      (1 + μ)⁻¹ * dotProduct u₁ u₂ := by
    rw [d.neg_aVec_add_bVec, d.neg_aVec_add_bVec]
    have h := d.form_sum_dualVec (u := flipSign u₁) hneg_ne1
      (d.mulVec_one_sub_gramMatrix_flipSign hu₂)
    rw [sub_neg_eq_add, dotProduct_flipSign_flipSign] at h
    exact h
  have eq_np : d.form (-d.aVec u₁ + d.bVec u₁) (d.aVec u₂ + d.bVec u₂) = 0 := by
    rw [d.neg_aVec_add_bVec, d.aVec_add_bVec, d.form_sum_dualVec hμ1 hu₂, horth_flip₁, mul_zero]
  have eq_pn : d.form (d.aVec u₁ + d.bVec u₁) (-d.aVec u₂ + d.bVec u₂) = 0 := by
    rw [d.aVec_add_bVec, d.neg_aVec_add_bVec]
    have h := d.form_sum_dualVec (u := u₁) hneg_ne1 (d.mulVec_one_sub_gramMatrix_flipSign hu₂)
    rw [sub_neg_eq_add, horth_flip₂, mul_zero] at h
    exact h
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply] at eq_pp eq_nn eq_np eq_pn
  have h1m : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.symm
  have h1p : 1 + μ ≠ 0 := fun h ↦ hμ_neg1 (by linarith)
  have h1m2' : 1 - μ ^ 2 ≠ 0 := by
    have : 1 - μ ^ 2 = (1 - μ) * (1 + μ) := by ring
    rw [this]; exact mul_ne_zero h1m h1p
  have hsum_frac : (1 - μ)⁻¹ + (1 + μ)⁻¹ = 2 / (1 - μ ^ 2) := by
    field_simp [h1m, h1p, h1m2']; ring
  have hdiff_frac : (1 - μ)⁻¹ - (1 + μ)⁻¹ = (2 * μ) / (1 - μ ^ 2) := by
    field_simp [h1m, h1p, h1m2']; ring
  have hab_eq : d.form (d.bVec u₁) (d.bVec u₂) = d.form (d.aVec u₁) (d.aVec u₂) := by linarith
  have hcross_eq : d.form (d.bVec u₁) (d.aVec u₂) = d.form (d.aVec u₁) (d.bVec u₂) := by linarith
  have haa : d.form (d.aVec u₁) (d.aVec u₂) = dotProduct u₁ u₂ / (2 * (1 - μ ^ 2)) := by
    have h4 : 4 * d.form (d.aVec u₁) (d.aVec u₂) =
        ((1 - μ)⁻¹ + (1 + μ)⁻¹) * dotProduct u₁ u₂ := by linarith
    rw [hsum_frac] at h4
    field_simp [h1m2'] at h4 ⊢
    linarith
  have hab : d.form (d.aVec u₁) (d.bVec u₂) = μ * d.form (d.aVec u₁) (d.aVec u₂) := by
    have h4 : 4 * d.form (d.aVec u₁) (d.bVec u₂) =
        ((1 - μ)⁻¹ - (1 + μ)⁻¹) * dotProduct u₁ u₂ := by linarith
    rw [hdiff_frac] at h4
    rw [haa]
    field_simp [h1m2'] at h4 ⊢
    linarith
  exact ⟨haa, hab_eq, hab, hcross_eq.trans hab⟩

/-- **Orthogonality of planes for distinct positive eigenvalues**:
if `0 < λ`, `0 < μ`, and `λ ≠ μ`, the planes `span ℝ {a_u, b_u}` and `span ℝ {a_w, b_w}` are
mutually `B`-orthogonal. -/
theorem orthogonal_planes_of_pos_ne {u w : ι₁ ⊕ ι₂ → ℝ} {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hne : μ₁ ≠ μ₂) (hμ₂_ne1 : μ₂ ≠ 1) (hμ₂_neneg1 : μ₂ ≠ -1)
    (hu : (1 - d.gramMatrix) *ᵥ u = μ₁ • u)
    (hw : (1 - d.gramMatrix) *ᵥ w = μ₂ • w) :
    d.form (d.aVec u) (d.aVec w) = 0 ∧
    d.form (d.bVec u) (d.bVec w) = 0 ∧
    d.form (d.aVec u) (d.bVec w) = 0 ∧
    d.form (d.bVec u) (d.aVec w) = 0 := by
  have horth_eig : ∀ (v₁ v₂ : ι₁ ⊕ ι₂ → ℝ) (t₁ t₂ : ℝ),
      t₁ ≠ t₂ → (1 - d.gramMatrix) *ᵥ v₁ = t₁ • v₁ →
      (1 - d.gramMatrix) *ᵥ v₂ = t₂ • v₂ → dotProduct v₁ v₂ = 0 := by
    intro v₁ v₂ t₁ t₂ ht hv₁ hv₂
    have h1 : dotProduct ((1 - d.gramMatrix) *ᵥ v₁) v₂ =
        dotProduct v₁ ((1 - d.gramMatrix) *ᵥ v₂) := by
      calc dotProduct ((1 - d.gramMatrix) *ᵥ v₁) v₂
          = dotProduct v₂ ((1 - d.gramMatrix) *ᵥ v₁) := dotProduct_comm _ _
        _ = dotProduct (v₂ ᵥ* (1 - d.gramMatrix)) v₁ := Matrix.dotProduct_mulVec v₂ _ v₁
        _ = dotProduct ((1 - d.gramMatrix)ᵀ *ᵥ v₂) v₁ := by rw [Matrix.mulVec_transpose]
        _ = dotProduct v₁ ((1 - d.gramMatrix) *ᵥ v₂) := by
            rw [d.isSymm_one_sub_gramMatrix.eq, dotProduct_comm]
    rw [hv₁, hv₂, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have h2 : (t₁ - t₂) * dotProduct v₁ v₂ = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ht)
  have hd_uw : dotProduct u w = 0 := horth_eig u w μ₁ μ₂ hne hu hw
  have hd_fuw : dotProduct (flipSign u) w = 0 :=
    horth_eig (flipSign u) w (-μ₁) μ₂ (by linarith) (d.mulVec_one_sub_gramMatrix_flipSign hu) hw
  have hd_ufw : dotProduct u (flipSign w) = 0 :=
    horth_eig u (flipSign w) μ₁ (-μ₂) (by linarith) hu (d.mulVec_one_sub_gramMatrix_flipSign hw)
  have hd_fufw : dotProduct (flipSign u) (flipSign w) = 0 := by
    rw [dotProduct_flipSign_flipSign]; exact hd_uw
  have hneg₂_ne1 : -μ₂ ≠ 1 := fun h ↦ hμ₂_neneg1 (by linarith)
  have e1 : d.form (d.aVec u + d.bVec u) (d.aVec w + d.bVec w) = 0 := by
    rw [d.aVec_add_bVec, d.aVec_add_bVec, d.form_sum_dualVec hμ₂_ne1 hw, hd_uw, mul_zero]
  have e2 : d.form (-d.aVec u + d.bVec u) (d.aVec w + d.bVec w) = 0 := by
    rw [d.neg_aVec_add_bVec, d.aVec_add_bVec, d.form_sum_dualVec hμ₂_ne1 hw, hd_fuw, mul_zero]
  have e3 : d.form (d.aVec u + d.bVec u) (-d.aVec w + d.bVec w) = 0 := by
    rw [d.aVec_add_bVec, d.neg_aVec_add_bVec,
      d.form_sum_dualVec hneg₂_ne1 (d.mulVec_one_sub_gramMatrix_flipSign hw), hd_ufw, mul_zero]
  have e4 : d.form (-d.aVec u + d.bVec u) (-d.aVec w + d.bVec w) = 0 := by
    rw [d.neg_aVec_add_bVec, d.neg_aVec_add_bVec,
      d.form_sum_dualVec hneg₂_ne1 (d.mulVec_one_sub_gramMatrix_flipSign hw), hd_fufw, mul_zero]
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply] at e1 e2 e3 e4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `d.prodOp` acts without nonzero fixed points on `d.spanSubmodule`. -/
theorem prodOp_eq_self_iff_zero_on_span {x : E} (hx : x ∈ d.spanSubmodule) :
    d.prodOp x = x ↔ x = 0 := by
  refine ⟨fun hfix ↦ ?_, fun h0 ↦ by subst h0; simp⟩
  have hs₁₂ : d.involution₂ x = d.involution₁ x := by
    have h1 := congrArg d.involution₁ hfix; rwa [prodOp_apply, d.involution₁_involutive] at h1
  set u : ι₁ ⊕ ι₂ → ℝ := fun k ↦ d.form (d.vec k) x
  have hu_eig : (1 - d.gramMatrix) *ᵥ u = (-1 : ℝ) • u := by
    ext k; cases k with
    | inl i =>
      have hi := congrArg (d.form (d.vec (.inl i))) hs₁₂
      rw [d.involution₂_apply, ← d.form_involution₁_left, d.involution₁_vec_inl] at hi
      simp only [map_sub, map_sum, map_smul, map_neg, LinearMap.neg_apply, smul_eq_mul] at hi
      have hcomm : (∑ j : ι₂, 2 * d.form (d.vec (.inr j)) x *
          d.form (d.vec (.inl i)) (d.vec (.inr j))) =
          2 * ∑ j : ι₂, d.form (d.vec (.inl i)) (d.vec (.inr j)) * u (.inr j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [u]; ring
      rw [mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [d.one_sub_gramMatrix_inl_inl, zero_mul, Finset.sum_const_zero, zero_add,
        Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, zero_sub, neg_mul,
        Finset.sum_neg_distrib, gramMatrix_apply]
      simp only [u] at hcomm ⊢; linarith
    | inr j =>
      have hj := (congrArg (d.form (d.vec (.inr j))) hs₁₂).symm
      rw [d.involution₁_apply, ← d.form_involution₂_left, d.involution₂_vec_inr] at hj
      simp only [map_sub, map_sum, map_smul, map_neg, LinearMap.neg_apply, smul_eq_mul] at hj
      have hcomm : (∑ i : ι₁, 2 * d.form (d.vec (.inl i)) x *
          d.form (d.vec (.inr j)) (d.vec (.inl i))) =
          2 * ∑ i : ι₁, d.form (d.vec (.inr j)) (d.vec (.inl i)) * u (.inl i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp only [u]; ring
      rw [mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [d.one_sub_gramMatrix_inr_inr, zero_mul, Finset.sum_const_zero, add_zero,
        Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, zero_sub, neg_mul,
        Finset.sum_neg_distrib, gramMatrix_apply]
      simp only [u] at hcomm ⊢; linarith
  have hu0 : u = 0 := by
    by_contra hne; have hlt := (d.eigenvalue_abs_lt_one hne hu_eig).1; linarith
  rw [d.eq_sum_form_vec_smul_dualVec hx]; change ∑ k, u k • d.dualVec k = 0; simp [hu0]

/-- Characterization of `{x ∈ d.spanSubmodule | d.prodOp x = -x}` via `ker (1 - M)`. -/
theorem prodOp_eq_neg_self_iff_on_span {x : E} (hx : x ∈ d.spanSubmodule) :
    d.prodOp x = -x ↔ (1 - d.gramMatrix) *ᵥ (fun k ↦ d.form (d.vec k) x) = 0 := by
  set u : ι₁ ⊕ ι₂ → ℝ := fun k ↦ d.form (d.vec k) x
  constructor
  · intro hneg
    have hs₁₂ : d.involution₂ x = -d.involution₁ x := by
      have h1 := congrArg d.involution₁ hneg
      rwa [prodOp_apply, d.involution₁_involutive, map_neg] at h1
    ext k; cases k with
    | inl i =>
      have hi := congrArg (d.form (d.vec (.inl i))) hs₁₂
      rw [map_neg, d.involution₂_apply, ← d.form_involution₁_left, d.involution₁_vec_inl] at hi
      simp only [map_sub, map_sum, map_smul, map_neg, LinearMap.neg_apply, smul_eq_mul] at hi
      have hcomm : (∑ j : ι₂, 2 * d.form (d.vec (.inr j)) x *
          d.form (d.vec (.inl i)) (d.vec (.inr j))) =
          2 * ∑ j : ι₂, d.form (d.vec (.inl i)) (d.vec (.inr j)) * u (.inr j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [u]; ring
      rw [mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [d.one_sub_gramMatrix_inl_inl, zero_mul, Finset.sum_const_zero, zero_add,
        Pi.zero_apply]
      simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, zero_sub, neg_mul,
        Finset.sum_neg_distrib, gramMatrix_apply]
      simp only [u] at hcomm ⊢; linarith
    | inr j =>
      have hj : d.form (d.vec (.inr j)) (d.involution₁ x) =
          d.form (d.vec (.inr j)) (-d.involution₂ x) := by rw [hs₁₂, neg_neg]
      rw [map_neg, d.involution₁_apply, ← d.form_involution₂_left, d.involution₂_vec_inr] at hj
      simp only [map_sub, map_sum, map_smul, map_neg, LinearMap.neg_apply, smul_eq_mul] at hj
      have hcomm : (∑ i : ι₁, 2 * d.form (d.vec (.inl i)) x *
          d.form (d.vec (.inr j)) (d.vec (.inl i))) =
          2 * ∑ i : ι₁, d.form (d.vec (.inr j)) (d.vec (.inl i)) * u (.inl i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp only [u]; ring
      rw [mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [d.one_sub_gramMatrix_inr_inr, zero_mul, Finset.sum_const_zero, add_zero,
        Pi.zero_apply]
      simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, zero_sub, neg_mul,
        Finset.sum_neg_distrib, gramMatrix_apply]
      simp only [u] at hcomm ⊢; linarith
  · intro hker
    have hu : (1 - d.gramMatrix) *ᵥ u = (0 : ℝ) • u := by simp [hker]
    obtain ⟨_, _, _, _, hsa, hsb⟩ := d.involution_aVec_bVec hu
    have hx_eq : x = d.aVec u + d.bVec u := by
      rw [d.aVec_add_bVec]; exact d.eq_sum_form_vec_smul_dualVec hx
    rw [hx_eq, map_add, hsa, hsb]
    simp only [mul_zero, zero_smul, zero_sub, zero_pow (by decide : 2 ≠ 0), neg_one_smul, sub_zero]
    abel

/-- **Zero-eigenvalue (`λ = 0`) decomposition**: `ker (1 - M)` admits an orthonormal basis (with
respect to the standard scalar product `dotProduct`) split into pure-`ι₁` and pure-`ι₂` vectors
whose nonzero `aVec` / `bVec` images are mutually `B`-orthonormal, satisfy
`s₁ a = -a, s₂ a = a, s₁ b = b, s₂ b = -b, s a = -a, s b = -b`, and span
`{x ∈ d.spanSubmodule | d.prodOp x = -x}`. -/
theorem exists_zero_eigenspace_orthonormal_basis :
    ∃ (m₁ m₂ : ℕ) (U : Fin m₁ ⊕ Fin m₂ → (ι₁ ⊕ ι₂ → ℝ)),
      (∀ p q, dotProduct (U p) (U q) = if p = q then 1 else 0) ∧
      (∀ p, (1 - d.gramMatrix) *ᵥ U p = 0) ∧
      (∀ u : ι₁ ⊕ ι₂ → ℝ, (1 - d.gramMatrix) *ᵥ u = 0 ↔ u ∈ span ℝ (range U)) ∧
      (∀ a : Fin m₁, d.bVec (U (.inl a)) = 0 ∧ d.aVec (U (.inl a)) ≠ 0) ∧
      (∀ c : Fin m₂, d.aVec (U (.inr c)) = 0 ∧ d.bVec (U (.inr c)) ≠ 0) ∧
      (let g : Fin m₁ ⊕ Fin m₂ → E :=
        Sum.elim (fun a ↦ d.aVec (U (.inl a))) (fun c ↦ d.bVec (U (.inr c)));
        (∀ p q, d.form (g p) (g q) = if p = q then 1 else 0) ∧
        span ℝ (range g) = { x : E | x ∈ d.spanSubmodule ∧ d.prodOp x = -x }) := by
  let K₁ : Submodule ℝ (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :=
    { carrier := { u | (1 - d.gramMatrix) *ᵥ ⇑u = 0 ∧ ∀ j : ι₂, u (.inr j) = 0 }
      zero_mem' := ⟨by simp, fun _ ↦ rfl⟩
      add_mem' := fun {u w} hu hw ↦
        ⟨by rw [WithLp.ofLp_add, Matrix.mulVec_add, hu.1, hw.1, add_zero],
         fun j ↦ by simp [hu.2 j, hw.2 j]⟩
      smul_mem' := fun r {u} hu ↦
        ⟨by rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hu.1, smul_zero],
         fun j ↦ by simp [hu.2 j]⟩ }
  let K₂ : Submodule ℝ (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :=
    { carrier := { u | (1 - d.gramMatrix) *ᵥ ⇑u = 0 ∧ ∀ i : ι₁, u (.inl i) = 0 }
      zero_mem' := ⟨by simp, fun _ ↦ rfl⟩
      add_mem' := fun {u w} hu hw ↦
        ⟨by rw [WithLp.ofLp_add, Matrix.mulVec_add, hu.1, hw.1, add_zero],
         fun i ↦ by simp [hu.2 i, hw.2 i]⟩
      smul_mem' := fun r {u} hu ↦
        ⟨by rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hu.1, smul_zero],
         fun i ↦ by simp [hu.2 i]⟩ }
  set m₁ := Module.finrank ℝ K₁
  set m₂ := Module.finrank ℝ K₂
  let onb₁ := stdOrthonormalBasis ℝ K₁
  let onb₂ := stdOrthonormalBasis ℝ K₂
  let U : Fin m₁ ⊕ Fin m₂ → (ι₁ ⊕ ι₂ → ℝ) :=
    Sum.elim (fun a ↦ ⇑((onb₁ a : K₁) : EuclideanSpace ℝ (ι₁ ⊕ ι₂)))
      (fun c ↦ ⇑((onb₂ c : K₂) : EuclideanSpace ℝ (ι₁ ⊕ ι₂)))
  have hdot_lp : ∀ x y : EuclideanSpace ℝ (ι₁ ⊕ ι₂),
      dotProduct (⇑x) (⇑y) = inner ℝ x y := fun x y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hU_on : ∀ p q, dotProduct (U p) (U q) = if p = q then 1 else 0 := by
    rintro (a | c) (a' | c')
    · simp only [U, Sum.elim_inl, hdot_lp, Sum.inl.injEq]
      rw [← Submodule.coe_inner, orthonormal_iff_ite.mp onb₁.orthonormal a a']
    · simp only [U, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte, dotProduct,
        Fintype.sum_sum_type]
      have h1 := (onb₁ a).2.2
      have h2 := (onb₂ c').2.2
      simp [h1, h2]
    · simp only [U, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte, dotProduct,
        Fintype.sum_sum_type]
      have h1 := (onb₂ c).2.2
      have h2 := (onb₁ a').2.2
      simp [h1, h2]
    · simp only [U, Sum.elim_inr, hdot_lp, Sum.inr.injEq]
      rw [← Submodule.coe_inner, orthonormal_iff_ite.mp onb₂.orthonormal c c']
  have hU_ker : ∀ p, (1 - d.gramMatrix) *ᵥ U p = 0 := by
    rintro (a | c)
    · exact (onb₁ a).2.1
    · exact (onb₂ c).2.1
  have hker_split : ∀ u : ι₁ ⊕ ι₂ → ℝ, (1 - d.gramMatrix) *ᵥ u = 0 →
      (1 - d.gramMatrix) *ᵥ (fun k ↦ match k with | .inl i => u (.inl i) | .inr _ => 0) = 0 ∧
      (1 - d.gramMatrix) *ᵥ (fun k ↦ match k with | .inl _ => 0 | .inr j => u (.inr j)) = 0 := by
    intro u hu
    constructor
    · ext k; cases k with
      | inl i =>
        rw [mulVec, dotProduct, Fintype.sum_sum_type]
        simp [d.one_sub_gramMatrix_inl_inl]
      | inr j =>
        have hj := congrFun hu (.inr j)
        rw [mulVec, dotProduct, Fintype.sum_sum_type] at hj ⊢
        simpa [d.one_sub_gramMatrix_inr_inr] using hj
    · ext k; cases k with
      | inl i =>
        have hi := congrFun hu (.inl i)
        rw [mulVec, dotProduct, Fintype.sum_sum_type] at hi ⊢
        simpa [d.one_sub_gramMatrix_inl_inl] using hi
      | inr j =>
        rw [mulVec, dotProduct, Fintype.sum_sum_type]
        simp [d.one_sub_gramMatrix_inr_inr]
  have hU_span : ∀ u : ι₁ ⊕ ι₂ → ℝ, (1 - d.gramMatrix) *ᵥ u = 0 ↔ u ∈ span ℝ (range U) := by
    intro u
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · obtain ⟨hu₁, hu₂⟩ := hker_split u hu
      let v₁ : K₁ := ⟨WithLp.toLp 2 (fun k ↦ match k with | .inl i => u (.inl i) | .inr _ => 0),
        hu₁, fun _ ↦ rfl⟩
      let v₂ : K₂ := ⟨WithLp.toLp 2 (fun k ↦ match k with | .inl _ => 0 | .inr j => u (.inr j)),
        hu₂, fun _ ↦ rfl⟩
      have hv₁ := onb₁.sum_repr v₁
      have hv₂ := onb₂.sum_repr v₂
      have hu_sum : u = ∑ a : Fin m₁, (onb₁.repr v₁ a) • U (.inl a) +
          ∑ c : Fin m₂, (onb₂.repr v₂ c) • U (.inr c) := by
        ext k
        have h1k := congrFun (congrArg (fun x : K₁ ↦ (x.1 : ι₁ ⊕ ι₂ → ℝ)) hv₁) k
        have h2k := congrFun (congrArg (fun x : K₂ ↦ (x.1 : ι₁ ⊕ ι₂ → ℝ)) hv₂) k
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum,
          WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, U, Sum.elim_inl,
          Sum.elim_inr] at h1k h2k ⊢
        rw [h1k, h2k]
        cases k <;> simp [v₁, v₂]
      rw [hu_sum]
      exact add_mem (sum_mem fun a _ ↦ smul_mem _ _ (subset_span ⟨.inl a, rfl⟩))
        (sum_mem fun c _ ↦ smul_mem _ _ (subset_span ⟨.inr c, rfl⟩))
    · refine Submodule.span_induction (by rintro _ ⟨p, rfl⟩; exact hU_ker p) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [Matrix.mulVec_add, hx, hy, add_zero])
        (fun r _ _ hx ↦ by rw [Matrix.mulVec_smul, hx, smul_zero]) hu
  have ha_eq_vec : ∀ a : Fin m₁,
      d.aVec (U (.inl a)) = ∑ i : ι₁, U (.inl a) (.inl i) • d.vec (.inl i) ∧
      d.bVec (U (.inl a)) = 0 := fun a ↦ by
    have hb0 : d.bVec (U (.inl a)) = 0 := by
      rw [bVec_def]; exact Finset.sum_eq_zero fun j _ ↦ by simp [U, (onb₁ a).2.2 j]
    have ha := d.aVec_sub_smul_bVec (μ := 0) (u := U (.inl a)) (by simp [hU_ker])
    rw [zero_smul, sub_zero] at ha
    exact ⟨ha, hb0⟩
  have hb_eq_vec : ∀ c : Fin m₂,
      d.bVec (U (.inr c)) = ∑ j : ι₂, U (.inr c) (.inr j) • d.vec (.inr j) ∧
      d.aVec (U (.inr c)) = 0 := fun c ↦ by
    have ha0 : d.aVec (U (.inr c)) = 0 := by
      rw [aVec_def]; exact Finset.sum_eq_zero fun i _ ↦ by simp [U, (onb₂ c).2.2 i]
    have hb := d.bVec_sub_smul_aVec (μ := 0) (u := U (.inr c)) (by simp [hU_ker])
    rw [zero_smul, sub_zero] at hb
    exact ⟨hb, ha0⟩
  let g : Fin m₁ ⊕ Fin m₂ → E :=
    Sum.elim (fun a ↦ d.aVec (U (.inl a))) (fun c ↦ d.bVec (U (.inr c)))
  have hg_on : ∀ p q, d.form (g p) (g q) = if p = q then 1 else 0 := by
    rintro (a | c) (a' | c')
    · simp only [g, Sum.elim_inl, (ha_eq_vec a).1, (ha_eq_vec a').1, Sum.inl.injEq]
      have hdot := hU_on (.inl a) (.inl a')
      simp only [Sum.inl.injEq, dotProduct, Fintype.sum_sum_type, U, Sum.elim_inl,
        (onb₁ a).2.2, (onb₁ a').2.2, mul_zero, Finset.sum_const_zero, add_zero] at hdot ⊢
      rw [← hdot]
      have h_inl : ∀ i k : ι₁, d.form (d.vec (.inl i)) (d.vec (.inl k)) =
          if i = k then 1 else 0 := fun i k ↦ by rw [← gramMatrix_apply, d.gramMatrix_inl_inl]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        h_inl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · simp only [g, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte, (hb_eq_vec c').1,
        aVec_def]
      simp [map_sum, map_smul, d.form_dualVec_vec]
    · simp only [g, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte, (ha_eq_vec a').1,
        bVec_def]
      simp [map_sum, map_smul, d.form_dualVec_vec]
    · simp only [g, Sum.elim_inr, (hb_eq_vec c).1, (hb_eq_vec c').1, Sum.inr.injEq]
      have hdot := hU_on (.inr c) (.inr c')
      simp only [Sum.inr.injEq, dotProduct, Fintype.sum_sum_type, U, Sum.elim_inr,
        (onb₂ c).2.2, (onb₂ c').2.2, mul_zero, Finset.sum_const_zero, zero_add] at hdot ⊢
      rw [← hdot]
      have h_inr : ∀ j k : ι₂, d.form (d.vec (.inr j)) (d.vec (.inr k)) =
          if j = k then 1 else 0 := fun j k ↦ by rw [← gramMatrix_apply, d.gramMatrix_inr_inr]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        h_inr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨m₁, m₂, U, hU_on, hU_ker, hU_span, ?_, ?_, hg_on, ?_⟩
  · intro a
    refine ⟨(ha_eq_vec a).2, fun h0 ↦ ?_⟩
    have h1 := hg_on (.inl a) (.inl a)
    simp [g, h0] at h1
  · intro c
    refine ⟨(hb_eq_vec c).2, fun h0 ↦ ?_⟩
    have h1 := hg_on (.inr c) (.inr c)
    simp [g, h0] at h1
  · ext x
    simp only [SetLike.mem_coe, Set.mem_ofPred]
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun y _ ↦ y ∈ d.spanSubmodule ∧ d.prodOp y = -y)
        ?_ ⟨zero_mem _, by simp⟩
        (fun _ _ _ _ hy hz ↦ ⟨add_mem hy.1 hz.1, by rw [map_add, hy.2, hz.2, neg_add]⟩)
        (fun r _ _ hy ↦ ⟨smul_mem _ r hy.1, by rw [map_smul, hy.2, smul_neg]⟩) hx
      rintro _ ⟨a | c, rfl⟩
      · have hmem : g (.inl a) ∈ d.spanSubmodule := by
          simp only [g, Sum.elim_inl, aVec_def]
          exact sum_mem fun i _ ↦ smul_mem _ _ (d.dualVec_mem_span (.inl i))
        obtain ⟨_, _, _, _, hsa, _⟩ := d.involution_aVec_bVec (μ := 0)
          (u := U (.inl a)) (by simp [hU_ker])
        exact ⟨hmem, by simpa [g] using hsa⟩
      · have hmem : g (.inr c) ∈ d.spanSubmodule := by
          simp only [g, Sum.elim_inr, bVec_def]
          exact sum_mem fun j _ ↦ smul_mem _ _ (d.dualVec_mem_span (.inr j))
        obtain ⟨_, _, _, _, _, hsb⟩ := d.involution_aVec_bVec (μ := 0)
          (u := U (.inr c)) (by simp [hU_ker])
        exact ⟨hmem, by simpa [g] using hsb⟩
    · rintro ⟨hx_span, hx_neg⟩
      set u : ι₁ ⊕ ι₂ → ℝ := fun k ↦ d.form (d.vec k) x
      have hu_ker : (1 - d.gramMatrix) *ᵥ u = 0 :=
        (d.prodOp_eq_neg_self_iff_on_span hx_span).mp hx_neg
      have hu_mem : u ∈ span ℝ (range U) := (hU_span u).mp hu_ker
      have hx_ab : x = d.aVec u + d.bVec u := by
        rw [d.aVec_add_bVec]; exact d.eq_sum_form_vec_smul_dualVec hx_span
      rw [hx_ab]
      refine Submodule.span_induction (p := fun w _ ↦ d.aVec w + d.bVec w ∈ span ℝ (range g))
        ?_ (by simp [aVec_def, bVec_def])
        (fun w₁ w₂ _ _ hw₁ hw₂ ↦ by
          have ha : d.aVec (w₁ + w₂) = d.aVec w₁ + d.aVec w₂ := by
            simp [aVec_def, add_smul, Finset.sum_add_distrib]
          have hb : d.bVec (w₁ + w₂) = d.bVec w₁ + d.bVec w₂ := by
            simp [bVec_def, add_smul, Finset.sum_add_distrib]
          rw [ha, hb, show d.aVec w₁ + d.aVec w₂ + (d.bVec w₁ + d.bVec w₂) =
            (d.aVec w₁ + d.bVec w₁) + (d.aVec w₂ + d.bVec w₂) by abel]
          exact add_mem hw₁ hw₂)
        (fun r w _ hw ↦ by
          have ha : d.aVec (r • w) = r • d.aVec w := by
            simp [aVec_def, mul_smul, Finset.smul_sum]
          have hb : d.bVec (r • w) = r • d.bVec w := by
            simp [bVec_def, mul_smul, Finset.smul_sum]
          rw [ha, hb, ← smul_add]
          exact smul_mem _ r hw) hu_mem
      rintro _ ⟨a | c, rfl⟩
      · rw [(ha_eq_vec a).2, add_zero]
        exact subset_span ⟨.inl a, rfl⟩
      · rw [(hb_eq_vec c).2, zero_add]
        exact subset_span ⟨.inr c, rfl⟩

/-- **Acute-cone positivity identity**: for `0 < λ` and `h = c₁ • a_u + c₂ • b_u` with
`0 < c₁`, `0 < c₂`, setting `μ₁ = c₂ * (c₁ + λ * c₂) > 0` and `μ₂ = c₁ * (c₂ + λ * c₁) > 0` gives
`μ₁ • s₁ h + μ₂ • s₂ h = (λ * (c₁ ^ 2 + 2 * λ * c₁ * c₂ + c₂ ^ 2)) • h` with positive RHS
scalar. -/
theorem acute_cone_linear_combination {u : ι₁ ⊕ ι₂ → ℝ} {μ c₁ c₂ : ℝ}
    (hμ : 0 < μ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hu : (1 - d.gramMatrix) *ᵥ u = μ • u) :
    let h := c₁ • d.aVec u + c₂ • d.bVec u;
    let m₁ := c₂ * (c₁ + μ * c₂);
    let m₂ := c₁ * (c₂ + μ * c₁);
    let κ := μ * (c₁ ^ 2 + 2 * μ * c₁ * c₂ + c₂ ^ 2);
    0 < m₁ ∧ 0 < m₂ ∧ 0 < κ ∧
      m₁ • d.involution₁ h + m₂ • d.involution₂ h = κ • h := by
  dsimp only
  obtain ⟨hs₂a, hs₁b, hs₂b, hs₁a, -, -⟩ := d.involution_aVec_bVec hu
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hs₁a, hs₁b, hs₂a, hs₂b]
  simp only [smul_sub, smul_add, smul_smul]
  have eq_a : (c₂ * (c₁ + μ * c₂) * -c₁ +
      (c₁ * (c₂ + μ * c₁) * c₁ + c₁ * (c₂ + μ * c₁) * (c₂ * (2 * μ)))) =
      μ * (c₁ ^ 2 + 2 * μ * c₁ * c₂ + c₂ ^ 2) * c₁ := by ring
  have eq_b : (c₂ * (c₁ + μ * c₂) * (c₁ * (2 * μ)) + c₂ * (c₁ + μ * c₂) * c₂ +
      c₁ * (c₂ + μ * c₁) * -c₂) =
      μ * (c₁ ^ 2 + 2 * μ * c₁ * c₂ + c₂ ^ 2) * c₂ := by ring
  calc (c₂ * (c₁ + μ * c₂) * (c₁ * (2 * μ))) • d.bVec u -
        (c₂ * (c₁ + μ * c₂) * c₁) • d.aVec u +
        (c₂ * (c₁ + μ * c₂) * c₂) • d.bVec u +
        ((c₁ * (c₂ + μ * c₁) * c₁) • d.aVec u +
          ((c₁ * (c₂ + μ * c₁) * (c₂ * (2 * μ))) • d.aVec u -
            (c₁ * (c₂ + μ * c₁) * c₂) • d.bVec u))
      = (c₂ * (c₁ + μ * c₂) * -c₁ +
          (c₁ * (c₂ + μ * c₁) * c₁ + c₁ * (c₂ + μ * c₁) * (c₂ * (2 * μ)))) • d.aVec u +
        (c₂ * (c₁ + μ * c₂) * (c₁ * (2 * μ)) + c₂ * (c₁ + μ * c₂) * c₂ +
          c₁ * (c₂ + μ * c₁) * -c₂) • d.bVec u := by
        simp only [add_smul, mul_neg, neg_smul]
        abel
    _ = (μ * (c₁ ^ 2 + 2 * μ * c₁ * c₂ + c₂ ^ 2) * c₁) • d.aVec u +
        (μ * (c₁ ^ 2 + 2 * μ * c₁ * c₂ + c₂ ^ 2) * c₂) • d.bVec u := by
        rw [eq_a, eq_b]

end BipartiteSpace

/-! ### 2. Lexicographic coweight filtrations and rescaled regular bases -/

section CoweightFiltration

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- **Regular-coweight base theorem**: on a finite crystallographic reduced root pairing `P` with
an existing base `b₀ : P.Base`, every coweight `h̄ : N` satisfying `∀ i, P.root' i h̄ ≠ 0` cuts
out a base `b : P.Base` whose positive roots are `{i : ι | 0 < P.root' i h̄}`. -/
theorem exists_base_of_regular_coweight [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    (b₀ : P.Base) {hbar : N} (hreg : ∀ i : ι, P.root' i hbar ≠ 0) :
    ∃ b : P.Base, ∀ i : ι, b.IsPos i ↔ 0 < P.root' i hbar := by
  have : P.flip.IsReduced := P.flip_isReduced
  have : Finite P.flip.weylGroup := P.flip.finite_weylGroup_of_base b₀.flip
  obtain ⟨w, hw_dom⟩ := exists_mem_dominantChamber_of_finite_weylGroup P.flip b₀.flip hbar
  have hreg_flip : IsRegularWeight P.flip (w • hbar) :=
    (isRegularWeight_smul P.flip w hbar).mpr ((isRegularWeight_iff P.flip hbar).mpr hreg)
  have hw_open : w • hbar ∈ openDominantChamber P.flip b₀.flip :=
    mem_openDominantChamber_of_isRegularWeight P.flip b₀.flip hw_dom hreg_flip
  let g : P.flip.Aut := (w⁻¹ : P.flip.weylGroup).1
  let b : P.Base := (b₀.flip.map g).flip
  have hbar_open : hbar ∈ openDominantChamber P.flip b.flip := by
    have hmem : g • (w • hbar) ∈ g • openDominantChamber P.flip b₀.flip :=
      ⟨w • hbar, hw_open, rfl⟩
    rw [smul_openDominantChamber P.flip b₀.flip g] at hmem
    have hg : g • (w • hbar) = hbar := inv_smul_smul w hbar
    rw [hg] at hmem
    exact hmem
  have hsupp_pos : ∀ i ∈ b.support, 0 < P.root' i hbar := fun i hi ↦
    (mem_openDominantChamber P.flip b.flip hbar).mp hbar_open i hi
  refine ⟨b, fun i ↦ ⟨fun hi ↦ root'_pos_of_isPos hsupp_pos hi, fun hpos ↦ ?_⟩⟩
  by_contra hnot
  exact (lt_asymm hpos (root'_neg_of_not_isPos hsupp_pos hnot)).elim

/-- The `r`-th lexicographic coweight stratum
`Δ_r = {i ∈ ι | (∀ j > r, h_j(α_i) = 0) ∧ h_r(α_i) ≠ 0}`. -/
def coweightLayer {K : ℕ} (h : Fin (K + 1) → N) (r : Fin (K + 1)) : Set ι :=
  { i : ι | (∀ j : Fin (K + 1), r < j → P.root' i (h j) = 0) ∧ P.root' i (h r) ≠ 0 }

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp]
theorem mem_coweightLayer_iff {K : ℕ} (h : Fin (K + 1) → N) (r : Fin (K + 1)) (i : ι) :
    i ∈ P.coweightLayer h r ↔
      (∀ j : Fin (K + 1), r < j → P.root' i (h j) = 0) ∧ P.root' i (h r) ≠ 0 :=
  Iff.rfl

/-- The `r`-th lexicographic coweight sublevel `Δ̄_r = {i ∈ ι | ∀ j > r, h_j(α_i) = 0}`. -/
def coweightSublevel {K : ℕ} (h : Fin (K + 1) → N) (r : Fin (K + 1)) : Set ι :=
  { i : ι | ∀ j : Fin (K + 1), r < j → P.root' i (h j) = 0 }

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp]
theorem mem_coweightSublevel_iff {K : ℕ} (h : Fin (K + 1) → N) (r : Fin (K + 1)) (i : ι) :
    i ∈ P.coweightSublevel h r ↔ ∀ j : Fin (K + 1), r < j → P.root' i (h j) = 0 :=
  Iff.rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem pairwiseDisjoint_coweightLayer {K : ℕ} (h : Fin (K + 1) → N) :
    (Set.univ : Set (Fin (K + 1))).PairwiseDisjoint (P.coweightLayer h) := by
  intro r₁ _ r₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro i hi₁ hi₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hi₂.2 (hi₁.1 r₂ hlt)
  · exact hi₁.2 (hi₂.1 r₁ hgt)

omit [IsStrictOrderedRing R] in
/-- Whenever every root pairs nontrivially with at least one `h j`, every root belongs to a unique
stratum `P.coweightLayer h r`, and `P.coweightSublevel h r = ⋃ j ≤ r, P.coweightLayer h j`. -/
theorem mem_iUnion_coweightLayer_of_exists_ne_zero {K : ℕ} {h : Fin (K + 1) → N}
    (hcov : ∀ i : ι, ∃ j : Fin (K + 1), P.root' i (h j) ≠ 0) (i : ι) :
    ∃ r : Fin (K + 1), i ∈ P.coweightLayer h r := by
  classical
  let S := Finset.univ.filter fun j : Fin (K + 1) ↦ P.root' i (h j) ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hcov i; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  refine ⟨S.max' hSne, fun j hj ↦ ?_, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2⟩
  by_contra hne
  exact not_le_of_gt hj (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))

/-- **Existence of positive coweight rescalings achieving strict tail domination and chamber sign
compatibility**. -/
theorem exists_pos_rescaling_coweight_domination [Finite ι] {K : ℕ} (h : Fin (K + 1) → N) :
    ∃ c : Fin (K + 1) → R,
      (∀ r, 0 < c r) ∧
      (∀ (r : Fin (K + 1)) (i : ι), i ∈ P.coweightLayer h r →
        ∀ l : Fin (K + 1), l < r →
          |∑ j ∈ Finset.univ.filter (fun j ↦ l ≤ j ∧ j < r), P.root' i (c j • h j)| <
            |P.root' i (c r • h r)|) ∧
      (∀ (r : Fin (K + 1)) (i : ι), i ∈ P.coweightLayer h r →
        P.root' i (∑ j : Fin (K + 1), c j • h j) ≠ 0 ∧
        (0 < P.root' i (∑ j : Fin (K + 1), c j • h j) ↔ 0 < P.root' i (h r))) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hstep : ∀ m : ℕ, m ≤ K + 1 →
      ∃ c : Fin (K + 1) → R,
        (∀ r : Fin (K + 1), 0 < c r) ∧
        (∀ (r : Fin (K + 1)), r.1 < m → ∀ i ∈ P.coweightLayer h r,
          ∀ l : Fin (K + 1), l < r →
            |∑ j ∈ Finset.univ.filter (fun j ↦ l ≤ j ∧ j < r), P.root' i (c j • h j)| <
              |P.root' i (c r • h r)|) := by
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun r hr ↦ (Nat.not_lt_zero _ hr).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hc_pos, hc_dom⟩ := ih (by omega)
      let r₀ : Fin (K + 1) := ⟨m, hm⟩
      have hr₀_val : r₀.1 = m := rfl
      let Lset := Finset.univ.filter fun i : ι ↦ i ∈ P.coweightLayer h r₀
      let Ppairs := (Finset.univ.filter fun l : Fin (K + 1) ↦ l < r₀) ×ˢ Lset
      let fPair : Fin (K + 1) × ι → R := fun p ↦
        |∑ j ∈ Finset.univ.filter (fun j ↦ p.1 ≤ j ∧ j < r₀), P.root' p.2 (c j • h j)|
      let Mbound : R := ∑ p ∈ Ppairs, fPair p
      have hM_nonneg : 0 ≤ Mbound := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      by_cases hLne : Lset.Nonempty
      · let vals := Lset.image fun i ↦ |P.root' i (h r₀)|
        let mbound : R := vals.min' (hLne.image _)
        have hm_pos : 0 < mbound := by
          obtain ⟨i₀, hi₀, hm_eq⟩ := Finset.mem_image.mp (Finset.min'_mem vals (hLne.image _))
          change 0 < vals.min' (hLne.image _); rw [← hm_eq, abs_pos]
          exact (Finset.mem_filter.mp hi₀).2.2
        let c_new : R := (Mbound + 1) / mbound
        have hc_new_pos : 0 < c_new := div_pos (by linarith) hm_pos
        let c' : Fin (K + 1) → R := Function.update c r₀ c_new
        refine ⟨c', fun r ↦ ?_, fun r hr i hi l hlr ↦ ?_⟩
        · by_cases hrr₀ : r = r₀
          · subst hrr₀; simp [c', hc_new_pos]
          · simp [c', hrr₀, hc_pos r]
        · have hsum_eq :
              (∑ j ∈ Finset.univ.filter (fun j ↦ l ≤ j ∧ j < r), P.root' i (c' j • h j)) =
                ∑ j ∈ Finset.univ.filter (fun j ↦ l ≤ j ∧ j < r), P.root' i (c j • h j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_lt : j.1 < r.1 := (Finset.mem_filter.mp hj).2.2
            have hj_ne : j ≠ r₀ := fun heq ↦ by rw [heq, hr₀_val] at hj_lt; omega
            simp [c', hj_ne]
          rw [hsum_eq]
          by_cases hrm : r.1 < m
          · have hr_ne : r ≠ r₀ := fun heq ↦ by rw [heq, hr₀_val] at hrm; omega
            simpa [c', hr_ne] using hc_dom r hrm i hi l hlr
          · have hr_eq : r = r₀ := Fin.ext (by omega)
            subst hr_eq; simp only [c', Function.update_self]
            have hi_L : i ∈ Lset := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
            have hp_mem : (l, i) ∈ Ppairs :=
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlr⟩, hi_L⟩
            have hle_M : fPair (l, i) ≤ Mbound :=
              Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hp_mem
            have hm_le : mbound ≤ |P.root' i (h r₀)| :=
              Finset.min'_le vals _ (Finset.mem_image_of_mem _ hi_L)
            have hval : P.root' i (c_new • h r₀) = c_new * P.root' i (h r₀) := by
              simp [RootPairing.root']
            rw [hval, abs_mul, abs_of_pos hc_new_pos]
            have hprod : Mbound + 1 ≤ c_new * |P.root' i (h r₀)| := by
              calc Mbound + 1
                  = ((Mbound + 1) / mbound) * mbound := (div_mul_cancel₀ _ hm_pos.ne').symm
                _ ≤ c_new * |P.root' i (h r₀)| := mul_le_mul_of_nonneg_left hm_le hc_new_pos.le
            dsimp only [fPair] at hle_M; linarith
      · refine ⟨c, hc_pos, fun r hr i hi l hlr ↦ ?_⟩
        by_cases hrm : r.1 < m
        · exact hc_dom r hrm i hi l hlr
        · have hr_eq : r = r₀ := Fin.ext (by omega)
          subst hr_eq; exact (hLne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).elim
  obtain ⟨c, hc_pos, hc_dom⟩ := hstep (K + 1) le_rfl
  refine ⟨c, hc_pos, fun r i hi l hlr ↦ hc_dom r r.2 i hi l hlr, fun r i hi ↦ ?_⟩
  have hsum_split : P.root' i (∑ j : Fin (K + 1), c j • h j) =
      P.root' i (c r • h r) +
        ∑ j ∈ Finset.univ.filter (fun j ↦ j < r), P.root' i (c j • h j) := by
    rw [map_sum]
    have hsplit : (Finset.univ : Finset (Fin (K + 1))) =
        insert r ((Finset.univ.filter fun j ↦ j < r) ∪ (Finset.univ.filter fun j ↦ r < j)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and]
      refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
      rcases lt_trichotomy j r with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hnot_in : r ∉ (Finset.univ.filter fun j ↦ j < r) ∪
        (Finset.univ.filter fun j ↦ r < j) := by simp
    have hdisj : Disjoint (Finset.univ.filter fun j ↦ j < r)
        (Finset.univ.filter fun j ↦ r < j) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      exact lt_asymm (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
    nth_rw 1 [hsplit]
    rw [Finset.sum_insert hnot_in, Finset.sum_union hdisj]
    have hzero_gt : ∑ j ∈ Finset.univ.filter (fun j ↦ r < j), P.root' i (c j • h j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [RootPairing.root', hi.1 j (Finset.mem_filter.mp hj).2]
    rw [hzero_gt, add_zero]
  have hcr : P.root' i (c r • h r) = c r * P.root' i (h r) := by simp [RootPairing.root']
  by_cases hr0 : r = 0
  · subst hr0
    have hemp : (Finset.univ.filter fun j : Fin (K + 1) ↦ j < 0) = ∅ := by ext j; simp
    rw [hsum_split, hemp, Finset.sum_empty, add_zero, hcr]
    exact ⟨mul_ne_zero (hc_pos 0).ne' hi.2, mul_pos_iff_of_pos_left (hc_pos 0)⟩
  · have h0lt : (0 : Fin (K + 1)) < r := Fin.pos_iff_ne_zero.mpr hr0
    have hdom0 := hc_dom r r.2 i hi 0 h0lt
    have hfilt_eq : (Finset.univ.filter fun j : Fin (K + 1) ↦ 0 ≤ j ∧ j < r) =
        Finset.univ.filter (fun j ↦ j < r) := by ext j; simp
    rw [hfilt_eq, hcr] at hdom0; rw [hsum_split, hcr]
    set tail := ∑ j ∈ Finset.univ.filter (fun j ↦ j < r), P.root' i (c j • h j)
    have habs_tail := abs_lt.mp hdom0
    rcases lt_or_gt_of_ne hi.2 with hneg | hpos
    · have hcr_neg : c r * P.root' i (h r) < 0 := mul_neg_of_pos_of_neg (hc_pos r) hneg
      rw [abs_of_neg hcr_neg] at habs_tail
      have htot_neg : c r * P.root' i (h r) + tail < 0 := by linarith
      exact ⟨htot_neg.ne, ⟨fun hp ↦ (lt_asymm hp htot_neg).elim, fun hp ↦ (lt_asymm hp hneg).elim⟩⟩
    · have hcr_pos : 0 < c r * P.root' i (h r) := mul_pos (hc_pos r) hpos
      rw [abs_of_pos hcr_pos] at habs_tail
      have htot_pos : 0 < c r * P.root' i (h r) + tail := by linarith
      exact ⟨htot_pos.ne', ⟨fun _ ↦ hpos, fun _ ↦ htot_pos⟩⟩

/-- **Standard Levi theorem for lexicographic coweight sublevels**: if every root lies in some
`P.coweightLayer h q` and a base `b : P.Base` satisfies `b.IsPos i ↔ 0 < P.root' i (h q)` on each
layer `q`, then for every `r`,
`P.coweightSublevel h r = P.leviSet ((b.support : Set ι) ∩ P.coweightSublevel h r)` and
`b.IsStandardLevi (P.coweightSublevel h r)`. -/
theorem Base.isStandardLevi_coweightSublevel {K : ℕ} (b : P.Base)
    {h : Fin (K + 1) → N}
    (hcov : ∀ i : ι, ∃ j : Fin (K + 1), P.root' i (h j) ≠ 0)
    (hpos : ∀ (q : Fin (K + 1)) (i : ι), i ∈ P.coweightLayer h q →
      (b.IsPos i ↔ 0 < P.root' i (h q)))
    (r : Fin (K + 1)) :
    P.coweightSublevel h r = P.leviSet ((b.support : Set ι) ∩ P.coweightSublevel h r) ∧
      b.IsStandardLevi (P.coweightSublevel h r) := by
  classical
  let := P.indexNeg
  have heq : P.coweightSublevel h r = P.leviSet ((b.support : Set ι) ∩ P.coweightSublevel h r) := by
    apply Subset.antisymm
    · intro i hi
      have hpos_case : ∀ k : ι, b.IsPos k → k ∈ P.coweightSublevel h r →
          k ∈ P.leviSet ((b.support : Set ι) ∩ P.coweightSublevel h r) := by
        intro k hk_pos hk_sub
        obtain ⟨f, -, hf⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
          ((TauCeti.mem_posRoots P b k).mpr hk_pos)
        have hall_sub : ∀ s ∈ b.support, f s ≠ 0 → s ∈ P.coweightSublevel h r := by
          intro s₀ hs₀ hfs₀; by_contra hs₀_not
          let qOf : ι → Fin (K + 1) := fun u ↦
            (P.mem_iUnion_coweightLayer_of_exists_ne_zero hcov u).choose
          have hqOf : ∀ u : ι, u ∈ P.coweightLayer h (qOf u) := fun u ↦
            (P.mem_iUnion_coweightLayer_of_exists_ne_zero hcov u).choose_spec
          have hr_lt_qs₀ : r < qOf s₀ := by
            by_contra hle
            exact hs₀_not fun j hj ↦ (hqOf s₀).1 j (lt_of_le_of_lt (not_lt.mp hle) hj)
          let S_act := b.support.filter fun s ↦ f s ≠ 0
          have hs₀_act : s₀ ∈ S_act := Finset.mem_filter.mpr ⟨hs₀, hfs₀⟩
          let Qset := S_act.image qOf
          have hQne : Qset.Nonempty := ⟨qOf s₀, Finset.mem_image_of_mem qOf hs₀_act⟩
          let t := Qset.max' hQne
          have hr_lt_t : r < t := lt_of_lt_of_le hr_lt_qs₀
            (Finset.le_max' Qset (qOf s₀) (Finset.mem_image_of_mem qOf hs₀_act))
          obtain ⟨s₁, hs₁_act, hqs₁⟩ := Finset.mem_image.mp (Finset.max'_mem Qset hQne)
          obtain ⟨hs₁_supp, hfs₁⟩ := Finset.mem_filter.mp hs₁_act
          have hlhs : P.toLinearMap (P.root k) (h t) = 0 := hk_sub t hr_lt_t
          have hrhs_pos : 0 < P.toLinearMap (∑ s ∈ b.support, f s • P.root s) (h t) := by
            simp only [map_sum, map_nsmul, LinearMap.sum_apply, LinearMap.smul_apply]
            refine Finset.sum_pos' (fun s hs ↦ ?_) ⟨s₁, hs₁_supp, ?_⟩
            · by_cases hfs : f s = 0
              · simp [hfs]
              · have hs_le : qOf s ≤ t := Finset.le_max' Qset (qOf s)
                  (Finset.mem_image_of_mem qOf (Finset.mem_filter.mpr ⟨hs, hfs⟩))
                rcases lt_or_eq_of_le hs_le with hlt | heq_t
                · have h0 : P.root' s (h t) = 0 := (hqOf s).1 t hlt
                  change 0 ≤ f s • P.root' s (h t); simp [h0]
                · have hs_layer : s ∈ P.coweightLayer h t := heq_t ▸ hqOf s
                  exact nsmul_nonneg ((hpos t s hs_layer).mp (b.isPos_of_mem_support hs)).le (f s)
            · have hqs₁' : qOf s₁ = t := hqs₁
              have hs₁_layer : s₁ ∈ P.coweightLayer h t := hqs₁' ▸ hqOf s₁
              exact nsmul_pos ((hpos t s₁ hs₁_layer).mp (b.isPos_of_mem_support hs₁_supp)) hfs₁
          rw [hf] at hlhs; exact hlhs.not_gt hrhs_pos
        rw [P.mem_leviSet_iff, hf]
        refine sum_mem fun s hs ↦ ?_
        by_cases hfs : f s = 0
        · simp [hfs]
        · rw [← natCast_zsmul]
          have hs_mem : P.root s ∈
              span ℤ (P.root '' ((b.support : Set ι) ∩ P.coweightSublevel h r)) :=
            P.mem_leviSet_iff.mp (P.self_mem_leviSet ⟨hs, hall_sub s hs hfs⟩)
          exact zsmul_mem hs_mem (f s : ℤ)
      by_cases hi_pos : b.IsPos i
      · exact hpos_case i hi_pos hi
      · have hneg_pos : b.IsPos (-i) := (Base.IsPos.neg_iff_not b i).mpr hi_pos
        have hneg_sub : -i ∈ P.coweightSublevel h r := fun j hj ↦ by
          change P.toLinearMap (P.root (-i)) (h j) = 0
          rw [P.root_neg_index, map_neg, LinearMap.neg_apply, neg_eq_zero]; exact hi j hj
        have hneg_levi := (P.mem_leviSet_iff).mp (hpos_case (-i) hneg_pos hneg_sub)
        rw [P.root_neg_index, Submodule.neg_mem_iff] at hneg_levi
        exact (P.mem_leviSet_iff).mpr hneg_levi
    · intro i hi j hj
      rw [P.mem_leviSet_iff] at hi
      change P.toLinearMap (P.root i) (h j) = 0
      refine Submodule.span_induction (p := fun x _ ↦ P.toLinearMap x (h j) = 0)
        (by rintro _ ⟨s, ⟨_, hs_sub⟩, rfl⟩; exact hs_sub j hj)
        (by simp) (fun _ _ _ _ hx hy ↦ by simp [map_add, hx, hy])
        (fun z _ _ hx ↦ by simp [LinearMap.map_smul_of_tower, hx]) hi
  exact ⟨heq, b.isStandardLevi_iff.mpr ⟨_, Set.inter_subset_left, heq⟩⟩

end CoweightFiltration

end RootPairing

