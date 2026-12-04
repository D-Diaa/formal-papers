/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import PaperLib.Combinatorics.SpectralGraph.Nosal

/-!
# Matrix Neumann Series and the Graph Walk Resolvent

This module develops Neumann-series resolvent expansions and entrywise monotonicity for real
symmetric matrices, reachability characterizations for entries of the adjacency resolvent of a
finite simple graph, the total walk resolvent `SimpleGraph.walkResolvent`, and Cauchy–Schwarz
spectral lower bounds.

## Main declarations

- **Symmetric matrix Neumann series (`Matrix`)**:
  `Matrix.IsSymm.isSchurStable_inv_smul`, `Matrix.IsSymm.isUnit_smul_one_sub`,
  `Matrix.IsSymm.hasSum_inv_pow_smul_sub_inv`, `Matrix.IsSymm.smul_sub_inv_apply_eq_tsum`,
  `Matrix.IsSymm.smul_sub_inv_apply_nonneg`, `Matrix.IsSymm.smul_sub_inv_apply_anti`,
  `Matrix.IsSymm.smul_sub_inv_apply_pos_of_pow_pos`,
  `Matrix.IsSymm.smul_sub_inv_apply_strictAnti_of_pow_pos`,
  `Matrix.IsSymm.smul_sub_inv_apply_self_pos`,
  `Matrix.IsSymm.smul_sub_inv_apply_self_strictAnti`.
- **Adjacency resolvent reachability (`SimpleGraph`)**:
  `SimpleGraph.exists_adjMatrix_pow_pos_iff_reachable`,
  `SimpleGraph.adjResolvent_apply_pos_iff_reachable`,
  `SimpleGraph.adjResolvent_apply_eq_zero_of_not_reachable`,
  `SimpleGraph.adjResolvent_apply_strictAntiOn_of_reachable`.
- **Graph walk resolvent and spectral lower bounds (`SimpleGraph`)**:
  `SimpleGraph.walkResolvent`, `SimpleGraph.walkResolvent_def`,
  `SimpleGraph.walkResolvent_isEmpty`, `SimpleGraph.walkResolvent_bot`,
  `SimpleGraph.Iso.walkResolvent_eq`, `SimpleGraph.walkResolvent_eq_tsum_adjWalkCount`,
  `SimpleGraph.walkResolvent_pos`, `SimpleGraph.walkResolvent_strictAntiOn`,
  `SimpleGraph.walkResolvent_sum`, `SimpleGraph.walkResolvent_eq_sum_connectedComponent`,
  `SimpleGraph.two_mul_card_edgeFinset_div_card_le_adjSpectralRadius`,
  `SimpleGraph.card_div_sub_avg_deg_le_walkResolvent`,
  `SimpleGraph.card_div_sub_avg_deg_lt_walkResolvent_of_not_regular`.
-/

public section

open Filter Finset
open scoped Matrix Topology

/-! ### 1. Matrix Neumann Series for Real Symmetric Matrices -/

namespace Matrix

section SymmetricResolvent

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma inv_smul_sub_eq {A : Matrix V V ℝ} {lam : ℝ} (hlam : lam ≠ 0) :
    lam • ((1 : Matrix V V ℝ) - lam⁻¹ • A) = lam • (1 : Matrix V V ℝ) - A := by
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam, one_smul]

omit [Fintype V] [DecidableEq V] in
private lemma map_inv_smul_complex (A : Matrix V V ℝ) (lam : ℝ) :
    (lam⁻¹ • A).map (algebraMap ℝ ℂ) = (lam⁻¹ : ℂ) • (A.map (algebraMap ℝ ℂ)) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  rfl

/-- Scaling a real symmetric matrix `A` by `lam⁻¹` with `A.realSpectralRadius < lam` yields a
Schur-stable matrix. -/
theorem IsSymm.isSchurStable_inv_smul {A : Matrix V V ℝ} (hA : A.IsSymm) {lam : ℝ}
    (hlam : A.realSpectralRadius < lam) :
    (lam⁻¹ • A).IsSchurStable := by
  have hlam_pos : 0 < lam := A.realSpectralRadius_nonneg.trans_lt hlam
  rw [isSchurStable_iff_forall_eigenvalue_norm_lt_one]
  intro z v hv hmul
  rw [map_inv_smul_complex, smul_mulVec] at hmul
  have hmulA : A.map (algebraMap ℝ ℂ) *ᵥ v = ((lam : ℂ) * z) • v := by
    have h1 := congrArg ((lam : ℂ) • ·) hmul
    rwa [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hlam_pos.ne'), one_smul,
      smul_smul] at h1
  have hdet0 : (Matrix.scalar V ((lam : ℂ) * z) - A.map (algebraMap ℝ ℂ)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    have hmul_diag : Matrix.scalar V ((lam : ℂ) * z) *ᵥ v = ((lam : ℂ) * z) • v := by
      rw [Matrix.scalar_apply]
      ext i
      rw [Matrix.mulVec_diagonal]
      rfl
    rw [Matrix.sub_mulVec, hmul_diag, hmulA, sub_self]
  have hroot : Polynomial.IsRoot (A.map Complex.ofRealHom : Matrix V V ℂ).charpoly
      ((lam : ℂ) * z) := by
    change (A.map (algebraMap ℝ ℂ)).charpoly.eval ((lam : ℂ) * z) = 0
    rw [Matrix.eval_charpoly]
    exact hdet0
  let hH := isHermitian_iff_isSymm.mpr hA
  rw [Polynomial.IsRoot, Matrix.charpoly_map, hH.charpoly_eq, Polynomial.map_prod] at hroot
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and] at hroot
  obtain ⟨i, hi⟩ := hroot
  have hmu : (lam : ℂ) * z = (hH.eigenvalues i : ℂ) := sub_eq_zero.mp hi
  have hnorm_eq : lam * ‖z‖ = |hH.eigenvalues i| := by
    have h := congrArg norm hmu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos,
      Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hle : lam * ‖z‖ ≤ A.realSpectralRadius :=
    hnorm_eq ▸ hA.abs_eigenvalue_le_realSpectralRadius i
  have hlt : lam * ‖z‖ < lam * 1 := by
    rw [mul_one]
    exact hle.trans_lt hlam
  exact lt_of_mul_lt_mul_left hlt hlam_pos.le

/-- For a real symmetric matrix `A` and `A.realSpectralRadius < lam`, the resolvent matrix
`lam • 1 - A` is invertible (`IsUnit`). -/
theorem IsSymm.isUnit_smul_one_sub {A : Matrix V V ℝ} (hA : A.IsSymm) {lam : ℝ}
    (hlam : A.realSpectralRadius < lam) :
    IsUnit (lam • (1 : Matrix V V ℝ) - A) := by
  have hlam_pos : 0 < lam := A.realSpectralRadius_nonneg.trans_lt hlam
  obtain ⟨u, hu⟩ := (hA.isSchurStable_inv_smul hlam).isUnit_one_sub
  refine ⟨⟨lam • (u : Matrix V V ℝ), lam⁻¹ • (↑u⁻¹ : Matrix V V ℝ), ?_, ?_⟩, ?_⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ hlam_pos.ne', Units.mul_inv, one_smul]
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ hlam_pos.ne', Units.inv_mul, one_smul]
  · simp [hu, inv_smul_sub_eq hlam_pos.ne']

/-- **Symmetric matrix Neumann series**: for `A.IsSymm` and `A.realSpectralRadius < lam`, the
series `∑' k, lam⁻¹ ^ (k + 1) • A ^ k` converges unconditionally to `(lam • 1 - A)⁻¹`. -/
theorem IsSymm.hasSum_inv_pow_smul_sub_inv {A : Matrix V V ℝ} (hA : A.IsSymm) {lam : ℝ}
    (hlam : A.realSpectralRadius < lam) :
    HasSum (fun k : ℕ ↦ (lam⁻¹ ^ (k + 1)) • A ^ k) (lam • (1 : Matrix V V ℝ) - A)⁻¹ := by
  have hlam_pos : 0 < lam := A.realSpectralRadius_nonneg.trans_lt hlam
  have hS := hA.isSchurStable_inv_smul hlam
  have hsum := hS.hasSum_pow_inv_one_sub.const_smul lam⁻¹
  have hinv_eq : lam⁻¹ • (1 - lam⁻¹ • A)⁻¹ = (lam • (1 : Matrix V V ℝ) - A)⁻¹ := by
    symm
    refine Matrix.inv_eq_right_inv ?_
    rw [← inv_smul_sub_eq hlam_pos.ne', smul_mul_smul_comm, mul_inv_cancel₀ hlam_pos.ne',
      one_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_one_sub_ne_zero)]
  rw [hinv_eq] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [smul_pow, smul_smul, pow_succ']

/-- Entrywise Neumann series for `(lam • 1 - A)⁻¹` when `A` is symmetric and
`A.realSpectralRadius < lam`. -/
theorem IsSymm.smul_sub_inv_apply_eq_tsum {A : Matrix V V ℝ} (hA : A.IsSymm) {lam : ℝ}
    (hlam : A.realSpectralRadius < lam) (i j : V) :
    (lam • (1 : Matrix V V ℝ) - A)⁻¹ i j = ∑' k : ℕ, lam⁻¹ ^ (k + 1) * (A ^ k) i j := by
  have hhas := (Pi.hasSum.mp (Pi.hasSum.mp (hA.hasSum_inv_pow_smul_sub_inv hlam) i) j)
  simpa only [Matrix.smul_apply, smul_eq_mul] using hhas.tsum_eq.symm

private lemma IsSymm.summable_inv_pow_smul_apply {A : Matrix V V ℝ} (hA : A.IsSymm) {lam : ℝ}
    (hlam : A.realSpectralRadius < lam) (i j : V) :
    Summable (fun k : ℕ ↦ lam⁻¹ ^ (k + 1) * (A ^ k) i j) :=
  (Pi.hasSum.mp (Pi.hasSum.mp (hA.hasSum_inv_pow_smul_sub_inv hlam) i) j).summable

private lemma mat_pow_apply_nonneg {A : Matrix V V ℝ} (hnn : ∀ i j, 0 ≤ A i j) (k : ℕ)
    (i j : V) :
    0 ≤ (A ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih i m) (hnn m j)

/-- For a symmetric entrywise nonnegative matrix `A` and `A.realSpectralRadius < lam`, every
entry of `(lam • 1 - A)⁻¹` is nonnegative. -/
theorem IsSymm.smul_sub_inv_apply_nonneg {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) {lam : ℝ} (hlam : A.realSpectralRadius < lam) (i j : V) :
    0 ≤ (lam • (1 : Matrix V V ℝ) - A)⁻¹ i j := by
  have hlam_pos : 0 < lam := A.realSpectralRadius_nonneg.trans_lt hlam
  rw [hA.smul_sub_inv_apply_eq_tsum hlam]
  exact tsum_nonneg fun k ↦
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hlam_pos.le) _) (mat_pow_apply_nonneg hnn k i j)

/-- For a symmetric entrywise nonnegative matrix `A`, each entry `lam ↦ (lam • 1 - A)⁻¹ i j` is
antitone (nonincreasing) on `Set.Ioi A.realSpectralRadius`. -/
theorem IsSymm.smul_sub_inv_apply_anti {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) (i j : V) :
    AntitoneOn (fun lam : ℝ ↦ (lam • (1 : Matrix V V ℝ) - A)⁻¹ i j)
      (Set.Ioi A.realSpectralRadius) := by
  intro lam₁ h₁ lam₂ h₂ hle
  have h1_pos : 0 < lam₁ := A.realSpectralRadius_nonneg.trans_lt h₁
  dsimp only
  rw [hA.smul_sub_inv_apply_eq_tsum h₁, hA.smul_sub_inv_apply_eq_tsum h₂]
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    (hA.summable_inv_pow_smul_apply h₂ i j) (hA.summable_inv_pow_smul_apply h₁ i j)
  refine mul_le_mul_of_nonneg_right ?_ (mat_pow_apply_nonneg hnn k i j)
  exact pow_le_pow_left₀ (inv_nonneg.mpr (h1_pos.le.trans hle))
    (inv_anti₀ h1_pos hle) (k + 1)

/-- If a symmetric entrywise nonnegative matrix `A` has `0 < (A ^ k) i j` for some `k`, then
`(lam • 1 - A)⁻¹ i j > 0` for all `lam > A.realSpectralRadius`. -/
theorem IsSymm.smul_sub_inv_apply_pos_of_pow_pos {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) {i j : V} (hk : ∃ k : ℕ, 0 < (A ^ k) i j) {lam : ℝ}
    (hlam : A.realSpectralRadius < lam) :
    0 < (lam • (1 : Matrix V V ℝ) - A)⁻¹ i j := by
  have hlam_pos : 0 < lam := A.realSpectralRadius_nonneg.trans_lt hlam
  obtain ⟨k₀, hk₀⟩ := hk
  rw [hA.smul_sub_inv_apply_eq_tsum hlam]
  have hle := (hA.summable_inv_pow_smul_apply hlam i j).le_tsum k₀ fun k _ ↦
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hlam_pos.le) _) (mat_pow_apply_nonneg hnn k i j)
  exact lt_of_lt_of_le (mul_pos (pow_pos (inv_pos.mpr hlam_pos) _) hk₀) hle

/-- If a symmetric entrywise nonnegative matrix `A` has `0 < (A ^ k) i j` for some `k`, then
`lam ↦ (lam • 1 - A)⁻¹ i j` is strictly decreasing on `Set.Ioi A.realSpectralRadius`. -/
theorem IsSymm.smul_sub_inv_apply_strictAnti_of_pow_pos {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) {i j : V} (hk : ∃ k : ℕ, 0 < (A ^ k) i j) :
    StrictAntiOn (fun lam : ℝ ↦ (lam • (1 : Matrix V V ℝ) - A)⁻¹ i j)
      (Set.Ioi A.realSpectralRadius) := by
  intro lam₁ h₁ lam₂ h₂ hlt
  have h1_pos : 0 < lam₁ := A.realSpectralRadius_nonneg.trans_lt h₁
  have h2_pos : 0 < lam₂ := A.realSpectralRadius_nonneg.trans_lt h₂
  obtain ⟨k₀, hk₀⟩ := hk
  dsimp only
  rw [hA.smul_sub_inv_apply_eq_tsum h₁, hA.smul_sub_inv_apply_eq_tsum h₂]
  have hinv_lt : lam₂⁻¹ < lam₁⁻¹ := inv_strictAnti₀ h1_pos hlt
  refine Summable.tsum_lt_tsum (i := k₀) (fun k ↦ ?_) ?_
    (hA.summable_inv_pow_smul_apply h₂ i j) (hA.summable_inv_pow_smul_apply h₁ i j)
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr h2_pos.le) hinv_lt.le _) (mat_pow_apply_nonneg hnn k i j)
  · exact mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hinv_lt (inv_nonneg.mpr h2_pos.le) (Nat.succ_ne_zero k₀)) hk₀

/-- Every diagonal entry `(lam • 1 - A)⁻¹ i i` of a symmetric entrywise nonnegative matrix is
strictly positive for `lam > A.realSpectralRadius`. -/
theorem IsSymm.smul_sub_inv_apply_self_pos {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) (i : V) {lam : ℝ} (hlam : A.realSpectralRadius < lam) :
    0 < (lam • (1 : Matrix V V ℝ) - A)⁻¹ i i :=
  hA.smul_sub_inv_apply_pos_of_pow_pos hnn ⟨0, by simp⟩ hlam

/-- Every diagonal entry `lam ↦ (lam • 1 - A)⁻¹ i i` of a symmetric entrywise nonnegative matrix
is strictly decreasing on `Set.Ioi A.realSpectralRadius`. -/
theorem IsSymm.smul_sub_inv_apply_self_strictAnti {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) (i : V) :
    StrictAntiOn (fun lam : ℝ ↦ (lam • (1 : Matrix V V ℝ) - A)⁻¹ i i)
      (Set.Ioi A.realSpectralRadius) :=
  hA.smul_sub_inv_apply_strictAnti_of_pow_pos hnn ⟨0, by simp⟩

end SymmetricResolvent

end Matrix

/-! ### 2. Graph Walk Resolvent and Spectral Lower Bounds -/

namespace SimpleGraph

section WalkResolvent

private lemma adjMatrix_nonneg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ G.adjMatrix ℝ i j := by
  simp only [adjMatrix_apply]
  split_ifs <;> norm_num

private lemma adjMatrix_pow_apply_eq_zero_of_not_reachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : ¬ G.Reachable u v) (k : ℕ) :
    ((G.adjMatrix ℝ) ^ k) u v = 0 := by
  rw [G.adjMatrix_pow_apply_eq_card_walk]
  have : IsEmpty {p : G.Walk u v | p.length = k} := ⟨fun ⟨p, _⟩ ↦ h p.reachable⟩
  simp

/-- For a finite simple graph `G` and vertices `u, v : V`, some power of the real adjacency
matrix has a strictly positive `(u, v)`-entry if and only if `v` is reachable from `u` in `G`. -/
theorem exists_adjMatrix_pow_pos_iff_reachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} :
    (∃ k : ℕ, 0 < ((G.adjMatrix ℝ) ^ k) u v) ↔ G.Reachable u v := by
  constructor
  · rintro ⟨k, hk⟩
    rw [G.adjMatrix_pow_apply_eq_card_walk] at hk
    have hcard : 0 < Fintype.card {p : G.Walk u v | p.length = k} := Nat.cast_pos.mp hk
    obtain ⟨⟨p, -⟩⟩ := Fintype.card_pos_iff.mp hcard
    exact p.reachable
  · rintro ⟨p⟩
    refine ⟨p.length, ?_⟩
    rw [G.adjMatrix_pow_apply_eq_card_walk]
    have : Nonempty {q : G.Walk u v | q.length = p.length} := ⟨⟨p, rfl⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos

/-- For `G.adjSpectralRadius < lam`, the `(u, v)`-entry of the adjacency resolvent
`(lam • 1 - G.adjMatrix ℝ)⁻¹` is strictly positive if and only if `G.Reachable u v`. -/
theorem adjResolvent_apply_pos_iff_reachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} {lam : ℝ}
    (hlam : G.adjSpectralRadius < lam) :
    0 < (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ u v ↔ G.Reachable u v := by
  refine ⟨fun hpos ↦ ?_, fun hreach ↦
    (G.isSymm_adjMatrix (α := ℝ)).smul_sub_inv_apply_pos_of_pow_pos G.adjMatrix_nonneg
      (G.exists_adjMatrix_pow_pos_iff_reachable.mpr hreach) hlam⟩
  by_contra hnot
  rw [(G.isSymm_adjMatrix (α := ℝ)).smul_sub_inv_apply_eq_tsum hlam] at hpos
  simp [G.adjMatrix_pow_apply_eq_zero_of_not_reachable hnot] at hpos

/-- If `v` is not reachable from `u` in `G` and `G.adjSpectralRadius < lam`, then the `(u, v)`-entry
of `(lam • 1 - G.adjMatrix ℝ)⁻¹` vanishes. -/
theorem adjResolvent_apply_eq_zero_of_not_reachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : ¬ G.Reachable u v) {lam : ℝ}
    (hlam : G.adjSpectralRadius < lam) :
    (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ u v = 0 := by
  rw [(G.isSymm_adjMatrix (α := ℝ)).smul_sub_inv_apply_eq_tsum hlam]
  simp [G.adjMatrix_pow_apply_eq_zero_of_not_reachable h]

/-- Whenever `G.Reachable u v`, the `(u, v)`-entry `lam ↦ (lam • 1 - G.adjMatrix ℝ)⁻¹ u v` of the
adjacency resolvent is strictly decreasing on `Set.Ioi G.adjSpectralRadius`. -/
theorem adjResolvent_apply_strictAntiOn_of_reachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : G.Reachable u v) :
    StrictAntiOn (fun lam : ℝ ↦ (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ u v)
      (Set.Ioi G.adjSpectralRadius) := by
  rw [adjSpectralRadius_def]
  exact (G.isSymm_adjMatrix (α := ℝ)).smul_sub_inv_apply_strictAnti_of_pow_pos G.adjMatrix_nonneg
    (G.exists_adjMatrix_pow_pos_iff_reachable.mpr h)

/-- The **graph walk resolvent** `W_G(lam) = 1ᵀ (lam • I - A(G))⁻¹ 1` of a finite simple graph `G`
at scalar `lam : ℝ`. -/
noncomputable def walkResolvent {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  by classical exact (1 : V → ℝ) ⬝ᵥ ((lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ *ᵥ (1 : V → ℝ))

private lemma decidableEq_subsingleton {V : Type*} (d₁ d₂ : DecidableEq V) : d₁ = d₂ :=
  funext₂ fun _ _ ↦ Subsingleton.elim _ _

private lemma decidableRel_subsingleton {V : Type*} (r : V → V → Prop) (d₁ d₂ : DecidableRel r) :
    d₁ = d₂ :=
  funext₂ fun _ _ ↦ Subsingleton.elim _ _

/-- Definitional unfolding of `SimpleGraph.walkResolvent` with explicit `DecidableEq` and
`DecidableRel` instances. -/
theorem walkResolvent_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) :
    G.walkResolvent lam =
      (1 : V → ℝ) ⬝ᵥ ((lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ *ᵥ (1 : V → ℝ)) := by
  dsimp only [walkResolvent]
  have hd1 := decidableEq_subsingleton (Classical.decEq V) ‹DecidableEq V›
  have hd2 := decidableRel_subsingleton G.Adj (Classical.decRel G.Adj) ‹DecidableRel G.Adj›
  subst hd1 hd2
  rfl

private lemma walkResolvent_eq_sum_of_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : G.adjSpectralRadius < lam)
    {y : V → ℝ} (hy : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ y = (1 : V → ℝ)) :
    G.walkResolvent lam = ∑ v : V, y v := by
  have hu : IsUnit (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) :=
    (G.isSymm_adjMatrix (α := ℝ)).isUnit_smul_one_sub hlam
  have hdet : IsUnit (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hinv : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ *ᵥ (1 : V → ℝ) = y := by
    rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [G.walkResolvent_def, hinv, dotProduct]
  simp

/-- On an empty vertex type, the walk resolvent vanishes identically. -/
@[simp]
theorem walkResolvent_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    (lam : ℝ) :
    G.walkResolvent lam = 0 := by
  classical
  rw [G.walkResolvent_def]
  simp

/-- On any edgeless graph `⊥`, the walk resolvent equals `|V| / lam`. -/
@[simp]
theorem walkResolvent_bot {V : Type*} [Fintype V] (lam : ℝ) :
    (⊥ : SimpleGraph V).walkResolvent lam = (Fintype.card V : ℝ) / lam := by
  classical
  rw [walkResolvent_def, adjMatrix_bot, sub_zero]
  by_cases hlam : lam = 0
  · subst hlam
    simp
  · have hinv : (lam • (1 : Matrix V V ℝ))⁻¹ = lam⁻¹ • (1 : Matrix V V ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hlam, Matrix.one_mul (1 : Matrix V V ℝ),
        one_smul]
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp [dotProduct, div_eq_mul_inv, mul_comm]

/-- Isomorphic finite simple graphs have equal walk resolvents at every scalar `lam`. -/
theorem Iso.walkResolvent_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (lam : ℝ) :
    G.walkResolvent lam = H.walkResolvent lam := by
  classical
  rw [G.walkResolvent_def, H.walkResolvent_def]
  let M_G : Matrix V V ℝ := lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  let M_H : Matrix W W ℝ := lam • (1 : Matrix W W ℝ) - H.adjMatrix ℝ
  have hre : M_G = M_H.reindex e.toEquiv.symm e.toEquiv.symm := by
    ext i j
    simp only [M_G, M_H, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, RelIso.coe_fn_toEquiv,
      e.injective.eq_iff, adjMatrix_apply, e.map_rel_iff]
  have hinv : M_G⁻¹ = M_H⁻¹.reindex e.toEquiv.symm e.toEquiv.symm := by
    rw [hre, Matrix.inv_reindex]
  simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one]
  change ∑ u : V, ∑ v : V, M_G⁻¹ u v = ∑ u : W, ∑ v : W, M_H⁻¹ u v
  rw [hinv]
  exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦
    Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by simp

/-- **Walk-count Neumann expansion**: for `G.adjSpectralRadius < lam`,
`G.walkResolvent lam = ∑' k : ℕ, (G.adjWalkCount k : ℝ) / lam ^ (k + 1)`. -/
theorem walkResolvent_eq_tsum_adjWalkCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : G.adjSpectralRadius < lam) :
    G.walkResolvent lam = ∑' k : ℕ, (G.adjWalkCount k : ℝ) / lam ^ (k + 1) := by
  rw [G.walkResolvent_def]
  have hhas := (G.isSymm_adjMatrix (α := ℝ)).hasSum_inv_pow_smul_sub_inv hlam
  have hsum : HasSum (fun k : ℕ ↦
      ∑ u : V, ∑ v : V, ((lam⁻¹ ^ (k + 1)) • (G.adjMatrix ℝ) ^ k) u v)
      (∑ u : V, ∑ v : V, (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ u v) :=
    hasSum_sum fun u _ ↦ hasSum_sum fun v _ ↦
      Pi.hasSum.mp (Pi.hasSum.mp hhas u) v
  have hlhs : (1 : V → ℝ) ⬝ᵥ ((lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ *ᵥ (1 : V → ℝ)) =
      ∑ u : V, ∑ v : V, (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ u v := by
    simp [dotProduct, Matrix.mulVec]
  have hterm : ∀ k : ℕ,
      (∑ u : V, ∑ v : V, ((lam⁻¹ ^ (k + 1)) • (G.adjMatrix ℝ) ^ k) u v) =
        (G.adjWalkCount k : ℝ) / lam ^ (k + 1) := fun k ↦ by
    have hdot : (G.adjWalkCount k : ℝ) =
        ∑ u : V, ∑ v : V, ((G.adjMatrix ℝ) ^ k) u v := by
      have h := G.adjWalkCount_cast_eq_dotProduct ℝ k
      simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one] at h
      exact h
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hdot, inv_pow, div_eq_mul_inv,
      mul_comm]
  rw [hlhs, ← (hsum.congr_fun fun k ↦ (hterm k).symm).tsum_eq]

/-- On a nonempty finite vertex type, `G.walkResolvent lam > 0` whenever
`G.adjSpectralRadius < lam`. -/
theorem walkResolvent_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {lam : ℝ} (hlam : G.adjSpectralRadius < lam) :
    0 < G.walkResolvent lam := by
  classical
  rw [G.walkResolvent_def]
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hdot : (1 : V → ℝ) ⬝ᵥ ((lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ *ᵥ (1 : V → ℝ)) =
      ∑ u : V, ∑ v : V, (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ u v := by
    simp [dotProduct, Matrix.mulVec]
  rw [hdot]
  have hA := G.isSymm_adjMatrix (α := ℝ)
  have hnn := G.adjMatrix_nonneg
  have hself : 0 < (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ i₀ i₀ :=
    hA.smul_sub_inv_apply_self_pos hnn i₀ hlam
  have hrow : 0 < ∑ v : V, (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ i₀ v :=
    lt_of_lt_of_le hself (Finset.single_le_sum
      (fun v _ ↦ hA.smul_sub_inv_apply_nonneg hnn hlam i₀ v) (Finset.mem_univ i₀))
  exact lt_of_lt_of_le hrow (Finset.single_le_sum (fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ hA.smul_sub_inv_apply_nonneg hnn hlam u v) (Finset.mem_univ i₀))

/-- On a nonempty finite vertex type, `G.walkResolvent` is strictly decreasing on
`Set.Ioi G.adjSpectralRadius`. -/
theorem walkResolvent_strictAntiOn {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    StrictAntiOn G.walkResolvent (Set.Ioi G.adjSpectralRadius) := by
  classical
  intro lam₁ h₁ lam₂ h₂ hlt
  obtain ⟨i₀⟩ := ‹Nonempty V›
  rw [G.walkResolvent_def, G.walkResolvent_def]
  have hdot : ∀ M : Matrix V V ℝ, (1 : V → ℝ) ⬝ᵥ (M *ᵥ (1 : V → ℝ)) = ∑ u : V, ∑ v : V, M u v :=
    fun M ↦ by simp [dotProduct, Matrix.mulVec]
  rw [hdot, hdot]
  have hA := G.isSymm_adjMatrix (α := ℝ)
  have hnn := G.adjMatrix_nonneg
  refine Finset.sum_lt_sum (fun u _ ↦ Finset.sum_le_sum fun v _ ↦
    hA.smul_sub_inv_apply_anti hnn u v h₁ h₂ hlt.le) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact Finset.sum_lt_sum (fun v _ ↦ hA.smul_sub_inv_apply_anti hnn i₀ v h₁ h₂ hlt.le)
    ⟨i₀, Finset.mem_univ i₀, hA.smul_sub_inv_apply_self_strictAnti hnn i₀ h₁ h₂ hlt⟩

/-- Walk resolvents are additive across disjoint unions `G₁ ⊕g G₂` whenever `lam` exceeds the
spectral radii of both summands. -/
theorem walkResolvent_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {lam : ℝ} (h₁ : G₁.adjSpectralRadius < lam) (h₂ : G₂.adjSpectralRadius < lam) :
    (G₁ ⊕g G₂).walkResolvent lam = G₁.walkResolvent lam + G₂.walkResolvent lam := by
  classical
  let _ : DecidableRel (G₁ ⊕g G₂).Adj := fun u v ↦ inferInstanceAs (Decidable ((G₁ ⊕g G₂).Adj u v))
  rw [G₁.walkResolvent_def, G₂.walkResolvent_def, (G₁ ⊕g G₂).walkResolvent_def]
  let M₁ : Matrix V₁ V₁ ℝ := lam • (1 : Matrix V₁ V₁ ℝ) - G₁.adjMatrix ℝ
  let M₂ : Matrix V₂ V₂ ℝ := lam • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ
  have hM : lam • (1 : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) - (G₁ ⊕g G₂).adjMatrix ℝ =
      Matrix.fromBlocks M₁ 0 0 M₂ := by
    rw [adjMatrix_sum, ← Matrix.fromBlocks_one]
    ext (i | i) (j | j) <;> simp [M₁, M₂, Matrix.one_apply]
  have h1_det : IsUnit M₁.det := (Matrix.isUnit_iff_isUnit_det M₁).mp
    ((G₁.isSymm_adjMatrix (α := ℝ)).isUnit_smul_one_sub h₁)
  have h2_det : IsUnit M₂.det := (Matrix.isUnit_iff_isUnit_det M₂).mp
    ((G₂.isSymm_adjMatrix (α := ℝ)).isUnit_smul_one_sub h₂)
  have hinv : (Matrix.fromBlocks M₁ 0 0 M₂)⁻¹ = Matrix.fromBlocks M₁⁻¹ 0 0 M₂⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_nonsing_inv M₁ h1_det, Matrix.mul_nonsing_inv M₂ h2_det, Matrix.fromBlocks_one]
  rw [hM, hinv]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, M₁, M₂]

/-- **Connected-component decomposition of the walk resolvent**: for `G.adjSpectralRadius < lam`,
`G.walkResolvent lam` is the sum of `c.toSimpleGraph.walkResolvent lam` over all connected
components `c : G.ConnectedComponent`. -/
theorem walkResolvent_eq_sum_connectedComponent {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c]
    {lam : ℝ} (hlam : G.adjSpectralRadius < lam) :
    G.walkResolvent lam = ∑ c : G.ConnectedComponent, c.toSimpleGraph.walkResolvent lam := by
  classical
  let yComp : ∀ c : G.ConnectedComponent, c → ℝ := fun c ↦
    (lam • (1 : Matrix c c ℝ) - c.toSimpleGraph.adjMatrix ℝ)⁻¹ *ᵥ (1 : c → ℝ)
  have hyComp_sum : ∀ c : G.ConnectedComponent,
      ∑ u : c, yComp c u = c.toSimpleGraph.walkResolvent lam := fun c ↦ by
    rw [c.toSimpleGraph.walkResolvent_def]
    simp [yComp, dotProduct]
  have hyComp_eq : ∀ c : G.ConnectedComponent,
      (lam • (1 : Matrix c c ℝ) - c.toSimpleGraph.adjMatrix ℝ) *ᵥ yComp c = (1 : c → ℝ) := by
    intro c
    have hle : c.toSimpleGraph.adjSpectralRadius ≤ G.adjSpectralRadius := by
      rw [adjSpectralRadius_congr (Classical.decRel _)
        (inferInstanceAs (DecidableRel (G.induce c.supp).Adj))]
      exact G.adjSpectralRadius_induce_le c.supp
    have hdet : IsUnit (lam • (1 : Matrix c c ℝ) - c.toSimpleGraph.adjMatrix ℝ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ((c.toSimpleGraph.isSymm_adjMatrix (α := ℝ)).isUnit_smul_one_sub (hle.trans_lt hlam))
    dsimp only [yComp]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hyComp_cast : ∀ {c₁ c₂ : G.ConnectedComponent} (h : c₁ = c₂) (w : V)
      (h₁ : w ∈ c₁.supp) (h₂ : w ∈ c₂.supp), yComp c₁ ⟨w, h₁⟩ = yComp c₂ ⟨w, h₂⟩ := by
    intro c₁ c₂ h w h₁ h₂
    subst h
    rfl
  let y : V → ℝ := fun v ↦ yComp (G.connectedComponentMk v) ⟨v, rfl⟩
  have hMy : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ y = (1 : V → ℝ) := by
    ext u
    let c := G.connectedComponentMk u
    have hA_eq : (G.adjMatrix ℝ *ᵥ y) u = (c.toSimpleGraph.adjMatrix ℝ *ᵥ yComp c) ⟨u, rfl⟩ := by
      simp only [Matrix.mulVec, dotProduct, adjMatrix_apply]
      let s : Finset V := (Finset.univ : Finset c).map ⟨Subtype.val, Subtype.val_injective⟩
      have hsub : ∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) * y v =
          ∑ v ∈ s, (if G.Adj u v then (1 : ℝ) else 0) * y v :=
        (Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ by
          have hnadj : ¬ G.Adj u v := fun hadj ↦ hv <| Finset.mem_map.mpr
            ⟨⟨v, (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm⟩,
              Finset.mem_univ _, rfl⟩
          simp [hnadj]).symm
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun ⟨w, hw⟩ _ ↦ ?_
      have hadj : G.Adj u w ↔ c.toSimpleGraph.Adj ⟨u, rfl⟩ ⟨w, hw⟩ :=
        (ConnectedComponent.toSimpleGraph_adj c rfl hw).symm
      have hyw : y w = yComp c ⟨w, hw⟩ := hyComp_cast hw w rfl hw
      simp [hadj, hyw]
    have hrow := congrFun (hyComp_eq c) ⟨u, rfl⟩
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.one_apply] at hrow ⊢
    dsimp only [y]
    rw [hA_eq]
    exact hrow
  rw [walkResolvent_eq_sum_of_mulVec G hlam hMy,
    Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent y (fun x ↦ yComp x.1 x.2)
      (fun _ ↦ rfl), Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun c _ ↦ hyComp_sum c

/-- The average degree `2 * |E(G)| / |V|` is at most `G.adjSpectralRadius` on any nonempty
finite simple graph. -/
theorem two_mul_card_edgeFinset_div_card_le_adjSpectralRadius {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤ G.adjSpectralRadius := by
  classical
  let v : V → ℝ := (1 : V → ℝ)
  have hv_ne : v ≠ 0 := by
    obtain ⟨u₀⟩ := ‹Nonempty V›
    exact Function.ne_iff.mpr ⟨u₀, by simp [v]⟩
  have hvv : v ⬝ᵥ v = (Fintype.card V : ℝ) := by simp [v, dotProduct]
  have hAv : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = 2 * (G.edgeFinset.card : ℝ) := by
    have h1 := G.adjWalkCount_cast_eq_dotProduct ℝ 1
    rw [pow_one, adjWalkCount_one, Nat.cast_mul, Nat.cast_ofNat] at h1
    exact h1.symm
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine G.le_adjSpectralRadius_of_dotProduct_mulVec hv_ne ?_
  rw [hvv, hAv, div_mul_cancel₀ _ hcard]

private lemma walkResolvent_cauchy_schwarz_identity {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ}
    (hlam : G.adjSpectralRadius < lam) :
    let n : ℝ := (Fintype.card V : ℝ)
    let avg : ℝ := 2 * (G.edgeFinset.card : ℝ) / n
    let y : V → ℝ := (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ *ᵥ (1 : V → ℝ)
    let w : V → ℝ := G.walkResolvent lam • (1 : V → ℝ) - n • y
    w ⬝ᵥ ((lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ w) =
      G.walkResolvent lam * (G.walkResolvent lam * (n * (lam - avg)) - n ^ 2) := by
  intro n avg y w
  have hcard : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let M : Matrix V V ℝ := lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  have hM_symm : M.IsSymm := by
    ext i j
    simp [M, Matrix.one_apply, adjMatrix_apply, eq_comm, adj_comm]
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    ((G.isSymm_adjMatrix (α := ℝ)).isUnit_smul_one_sub hlam)
  have hMy : M *ᵥ y = (1 : V → ℝ) := by
    dsimp only [y, M]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = n := by simp [n, dotProduct]
  have h1y : (1 : V → ℝ) ⬝ᵥ y = G.walkResolvent lam := by rw [G.walkResolvent_def]
  have hy1 : y ⬝ᵥ (1 : V → ℝ) = G.walkResolvent lam := by rw [dotProduct_comm, h1y]
  have h1A1 : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    have h1 := G.adjWalkCount_cast_eq_dotProduct ℝ 1
    rw [pow_one, adjWalkCount_one, Nat.cast_mul, Nat.cast_ofNat] at h1
    exact h1.symm
  have h1M1 : (1 : V → ℝ) ⬝ᵥ (M *ᵥ (1 : V → ℝ)) = n * (lam - avg) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, h11, h1A1]
    have hmul : n * avg = 2 * (G.edgeFinset.card : ℝ) := mul_div_cancel₀ _ hcard
    linarith
  have h1My : (1 : V → ℝ) ⬝ᵥ (M *ᵥ y) = n := by rw [hMy, h11]
  have hyM1 : y ⬝ᵥ (M *ᵥ (1 : V → ℝ)) = n := by
    rw [hM_symm.dotProduct_mulVec_comm, hMy, dotProduct_comm, h11]
  have hyMy : y ⬝ᵥ (M *ᵥ y) = G.walkResolvent lam := by rw [hMy, hy1]
  dsimp only [w]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    sub_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    h1M1, h1My, hyM1, hyMy]
  ring

/-- **Cauchy–Schwarz spectral lower bound on the walk resolvent**: for `G.adjSpectralRadius < lam`
on a nonempty finite graph `G`, `|V| / (lam - 2 * |E(G)| / |V|) ≤ G.walkResolvent lam`. -/
theorem card_div_sub_avg_deg_le_walkResolvent {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : G.adjSpectralRadius < lam) :
    (Fintype.card V : ℝ) / (lam - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ≤
      G.walkResolvent lam := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : 0 < lam - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) :=
    sub_pos.mpr ((G.two_mul_card_edgeFinset_div_card_le_adjSpectralRadius).trans_lt hlam)
  have hW_pos : 0 < G.walkResolvent lam := G.walkResolvent_pos hlam
  let n : ℝ := (Fintype.card V : ℝ)
  let avg : ℝ := 2 * (G.edgeFinset.card : ℝ) / n
  let y : V → ℝ := (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ *ᵥ (1 : V → ℝ)
  let w : V → ℝ := G.walkResolvent lam • (1 : V → ℝ) - n • y
  have hquad_nonneg : 0 ≤ w ⬝ᵥ ((lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ w) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    have hray := G.adjSpectralRadius_dotProduct_mulVec_le w
    have hww : 0 ≤ w ⬝ᵥ w := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    nlinarith
  rw [walkResolvent_cauchy_schwarz_identity G hlam] at hquad_nonneg
  have hfac : 0 ≤ G.walkResolvent lam * (n * (lam - avg)) - n ^ 2 :=
    nonneg_of_mul_nonneg_right hquad_nonneg hW_pos
  rw [div_le_iff₀ hden_pos]
  exact le_of_mul_le_mul_left (by nlinarith : n * n ≤ n * (G.walkResolvent lam * (lam - avg)))
    hcard_pos

/-- **Strict Cauchy–Schwarz bound for non-regular graphs**: if `G` has two vertices of distinct
degrees and `G.adjSpectralRadius < lam`, then
`|V| / (lam - 2 * |E(G)| / |V|) < G.walkResolvent lam`. -/
theorem card_div_sub_avg_deg_lt_walkResolvent_of_not_regular {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnot : ∃ u v : V, G.degree u ≠ G.degree v)
    {lam : ℝ} (hlam : G.adjSpectralRadius < lam) :
    (Fintype.card V : ℝ) / (lam - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) <
      G.walkResolvent lam := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : 0 < lam - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) :=
    sub_pos.mpr ((G.two_mul_card_edgeFinset_div_card_le_adjSpectralRadius).trans_lt hlam)
  have hW_pos : 0 < G.walkResolvent lam := G.walkResolvent_pos hlam
  let n : ℝ := (Fintype.card V : ℝ)
  let avg : ℝ := 2 * (G.edgeFinset.card : ℝ) / n
  let M : Matrix V V ℝ := lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  let y : V → ℝ := M⁻¹ *ᵥ (1 : V → ℝ)
  let w : V → ℝ := G.walkResolvent lam • (1 : V → ℝ) - n • y
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hy_const : ∀ x : V, y x = G.walkResolvent lam / n := fun x ↦ by
      have hx := congrFun hw0 x
      simp only [w, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Pi.zero_apply, sub_eq_zero] at hx
      exact (eq_div_iff hcard_pos.ne').mpr (by linarith)
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
      ((G.isSymm_adjMatrix (α := ℝ)).isUnit_smul_one_sub hlam)
    have hMy : M *ᵥ y = (1 : V → ℝ) := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hdeg_eq : ∀ x : V, (lam - (G.degree x : ℝ)) * (G.walkResolvent lam / n) = 1 := fun x ↦ by
      have hx := congrFun hMy x
      let c : ℝ := G.walkResolvent lam / n
      rw [show y = Function.const V c from funext hy_const] at hx
      simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.one_apply, Function.const_apply,
        adjMatrix_mulVec_const_apply] at hx
      change (lam - (G.degree x : ℝ)) * c = 1
      linarith
    obtain ⟨u, v, huv⟩ := hnot
    have hc_ne : G.walkResolvent lam / n ≠ 0 := (div_pos hW_pos hcard_pos).ne'
    have hsub := mul_right_cancel₀ hc_ne ((hdeg_eq u).trans (hdeg_eq v).symm)
    exact huv (Nat.cast_injective (by linarith : (G.degree u : ℝ) = G.degree v))
  have hww_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  have hquad_pos : 0 < w ⬝ᵥ (M *ᵥ w) := by
    dsimp only [M]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    have hray := G.adjSpectralRadius_dotProduct_mulVec_le w
    linarith [mul_pos (sub_pos.mpr hlam) hww_pos]
  rw [walkResolvent_cauchy_schwarz_identity G hlam] at hquad_pos
  have hfac : 0 < G.walkResolvent lam * (n * (lam - avg)) - n ^ 2 :=
    pos_of_mul_pos_right hquad_pos hW_pos.le
  rw [div_lt_iff₀ hden_pos]
  exact lt_of_mul_lt_mul_left (by nlinarith : n * n < n * (G.walkResolvent lam * (lam - avg)))
    hcard_pos.le

end WalkResolvent

end SimpleGraph

end
